import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738222026805) (lf 15638241481) (lf 12886237248)) (node (lf 3556974613) (lf 1630279) (lf 843863) (lf 109964048269376)) (node (lf 88521357598865) (lf 132506252353737) (lf 3506485) (lf 88521357598865)) (node (lf 15906218125) (lf 140202699514015) (lf 109960827043856) (lf 15906218125))) (node (node (lf 13221601413) (lf 35738356244535) (lf 139104396091565) (lf 16107462768)) (node (lf 1253401) (lf 8560226109437932765320) (lf 139104999932092) (lf 2064451)) (node (lf 1351717) (lf 1777753) (lf 3457353) (lf 1351717)) (node (lf 35737416605737) (lf 123709890961569) (lf 109961363914776) (lf 35737416605737))) (node (node (lf 22541666230281) (lf 105015642808479) (lf 140203907735727) (lf 15771959336)) (node (lf 121508719730829) (lf 15906513101) (lf 3227907) (lf 1925206)) (node (lf 127005338443943) (lf 14967087323) (lf 3375457) (lf 127005338443943)) (node (lf 1387141674136010772) (lf 1062977070778040484) (lf 109961632350236) (lf 1387141674136010772))) (node (node (lf 7674638256168252850316) (lf 565315) (lf 132507192107241) (lf 16912908340)) (node (lf 35736342749213) (lf 16040845519) (lf 3490073) (lf 15772467302)) (node (lf 1433773) (lf 139103322218653) (lf 3457393) (lf 1433773)) (node (lf 1499317) (lf 62129454243881) (lf 109961766567966) (lf 1499317)))) (node (node (node (lf 1597573) (lf 11658617006051033448476) (lf 8855486620552901755048) (lf 704547)) (node (lf 1237015) (lf 127007486189767) (lf 17114833147) (lf 126456722931776)) (node (lf 88521223381137) (lf 8855378520966094717072) (lf 3375425) (lf 88521223381137)) (node (lf 7449468967) (lf 1843297) (lf 16912613392) (lf 7449468967))) (node (node (lf 7231862348606289805445) (lf 35738356211743) (lf 130307497500845) (lf 17046986878)) (node (lf 10330573015638421454856) (lf 1679555) (lf 140203773386943) (lf 13422477384)) (node (lf 88255274378863047984037892) (lf 53332287348809) (lf 3244363) (lf 88255274378863047984037892)) (node (lf 62126769446929) (lf 1013431976446263456) (lf 126454038577176) (lf 62126769446929))) (node (node (lf 79791760533807327459983364) (lf 7084410014100092207262) (lf 131407143362735) (lf 100067638165556)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3350935) (lf 125359358771296)) (node (lf 127005875298439) (lf 14698569883) (lf 3490145) (lf 127005875298439)) (node (lf 1387141674136010772) (lf 128108608413863) (lf 126454307012636) (lf 1387141674136010772))) (node (node (lf 14161240211) (lf 1859779) (lf 1085498367919390896) (lf 13087719478)) (node (lf 53328528793625) (lf 62128917192783) (lf 3227943) (lf 16108052592)) (node (lf 1925295) (lf 53332690034775) (lf 3252619) (lf 1925295)) (node (lf 1581237) (lf 57731139051561) (lf 126454441230366) (lf 1581237)))) (node (node (node (lf 1335443) (lf 139101174472885) (lf 1958123) (lf 15301640227)) (node (lf 17044108140551) (lf 99135754527527676485877828) (lf 17114816699) (lf 139650862661696)) (node (lf 123708011454609) (lf 6241689621) (lf 3506497) (lf 123708011454609)) (node (lf 16040468655) (lf 106390194929471084095537232) (lf 10200834072) (lf 16040468655))) (node (node (lf 13355786375) (lf 69823350956063) (lf 1957999) (lf 11274838056)) (node (lf 14563877001) (lf 1925327) (lf 140203706269886) (lf 15772221512)) (node (lf 125906229436549) (lf 5973286937) (lf 3391829) (lf 125906229436549)) (node (lf 8855301943827497320616) (lf 1876069) (lf 139648178307096) (lf 8855301943827497320616))) (node (node (lf 918828892453707908) (lf 11806492703664705601584) (lf 9372022478413690945710) (lf 109963242962996)) (node (lf 7010483411371519295630) (lf 6375989319) (lf 3383707) (lf 16913268832)) (node (lf 57727112224777) (lf 6510321741) (lf 3457381) (lf 57727112224777)) (node (lf 1499191) (lf 1071984270166999206) (lf 139648446742556) (lf 1499191))) (node (node (lf 1677893651) (lf 4899512325) (lf 2056403) (lf 125356540198966)) (node (lf 53330676293661) (lf 62128917192721) (lf 3457321) (lf 17047576702)) (node (lf 11879686309) (lf 53332690001951) (lf 3359103) (lf 11879686309)) (node (lf 1581209) (lf 128108608659657) (lf 139648580960286) (lf 1581209)))) (node (node (node (lf 4630814725) (lf 139100905971869) (lf 13429720636300764741676) (lf 1925155)) (node (lf 47830433718279) (lf 119310502125765) (lf 139105067049149) (lf 15033983072)) (node (lf 1351843) (lf 186922882859028) (lf 3227973) (lf 1351843)) (node (lf 16040583343) (lf 106390194929469984315408416) (lf 100065759117336) (lf 16040583343))) (node (node (lf 1122313) (lf 140200686117023) (lf 140203907735783) (lf 123156577386536)) (node (lf 102815008776339) (lf 6241755205) (lf 70926084087873) (lf 15033172054)) (node (lf 1368103) (lf 14564270233) (lf 3359063) (lf 1368103)) (node (lf 12282388627) (lf 1603338648727093284) (lf 98966515908636) (lf 12282388627))) (node (node (lf 97317584773257) (lf 11806492703664571285536) (lf 111225344864161882050265136) (lf 126455917625396)) (node (lf 8191210140627843072142) (lf 16040730831) (lf 3375385) (lf 15772450916)) (node (lf 10920940892388331913224) (lf 123709890977949) (lf 3285391) (lf 10920940892388331913224)) (node (lf 12282388647) (lf 62129454243941) (lf 98966650126366) (lf 12282388647))) (node (node (lf 29139004497941) (lf 125907571875973) (lf 137454121795762) (lf 131953610063926)) (node (lf 53330676293649) (lf 123709085573265) (lf 3260715) (lf 53330676293649)) (node (lf 12684992677) (lf 140202833862863) (lf 86871082516496) (lf 12684992677)) (node (lf 12819325107) (lf 15638257865) (lf 12080930868) (lf 12819325107))))) (node (node (node (node (lf 1106053) (lf 35738221977645) (lf 16175145161) (lf 1597603)) (node (lf 3557007381) (lf 47834058006599) (lf 843831) (lf 12885606464)) (node (lf 123705863954585) (lf 123709085524113) (lf 3522869) (lf 123705863954585)) (node (lf 1433647) (lf 1144037465621479630) (lf 9664380944) (lf 1433647))) (node (node (lf 11074183301) (lf 35738356244511) (lf 132507057627309) (lf 2064419)) (node (lf 84628054144109948558278664) (lf 8560262142083443753096) (lf 139104060407996) (lf 2064579)) (node (lf 29140078370853) (lf 6510288983) (lf 3490121) (lf 29140078370853)) (node (lf 35737416572945) (lf 1013431976714764496) (lf 10201251864) (lf 35737416572945))) (node (node (lf 40133852274697) (lf 140200551833775) (lf 132507191861423) (lf 131952670539816)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 3252619) (lf 16107044950)) (node (lf 127005875314855) (lf 14832853203) (lf 3408225) (lf 127005875314855)) (node (lf 169328817643556) (lf 1044961022799544484) (lf 10469687324) (lf 169328817643556))) (node (node (lf 7674638256168252850312) (lf 1614019) (lf 132507057856721) (lf 139650057355316)) (node (lf 53328528793629) (lf 16040714383) (lf 3522841) (lf 131956831289446)) (node (lf 1532077) (lf 139103053652125) (lf 3482023) (lf 1532077)) (node (lf 1581239) (lf 57731273269289) (lf 10603905054) (lf 1581239)))) (node (node (node (lf 1204359) (lf 139101174472891) (lf 893035) (lf 1335382)) (node (lf 17044108140563) (lf 127007083520135) (lf 16980599003) (lf 15772155968)) (node (lf 123705863938201) (lf 14698569875) (lf 3408193) (lf 123705863938201)) (node (lf 11879702695) (lf 53332690051153) (lf 139647641436176) (lf 11879702695))) (node (node (lf 2617319431) (lf 69823350956087) (lf 139104127393965) (lf 98967321215016)) (node (lf 10330573015638421438472) (lf 1794253) (lf 140204511707358) (lf 123158724870216)) (node (lf 125905692598437) (lf 53332287348761) (lf 3293515) (lf 125905692598437)) (node (lf 132503030849681) (lf 1013430876934635680) (lf 15771828248) (lf 132503030849681))) (node (node (lf 7379454317793297612932) (lf 9371810785588751548590) (lf 140203773255855) (lf 105565196386356)) (node (lf 122608365609119) (lf 15906480269) (lf 3416479) (lf 126458870415456)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3514795) (lf 6715398561535624495238)) (node (lf 12148170917) (lf 127008828350631) (lf 15771861020) (lf 12148170917))) (node (node (lf 1220629) (lf 1613893) (lf 1085498367650955440) (lf 109963377180726)) (node (lf 53330676293663) (lf 62128917192781) (lf 3309863) (lf 2064491)) (node (lf 1925307) (lf 69825498701915) (lf 3449251) (lf 1925307)) (node (lf 1482921) (lf 62129453998121) (lf 10604077086) (lf 1482921)))) (node (node (node (lf 1597587) (lf 139101174472877) (lf 1925347) (lf 15302156388)) (node (lf 30238650343447) (lf 99135754527523827993837576) (lf 16846119099) (lf 13423370312)) (node (lf 1335331) (lf 186923151458372) (lf 3522881) (lf 1335331)) (node (lf 12819226791) (lf 106389051217826615441096736) (lf 10939990040) (lf 12819226791))) (node (node (lf 13355835527) (lf 140200686117051) (lf 69826572574823) (lf 13087604776)) (node (lf 17044376608787) (lf 1794243) (lf 70927023743073) (lf 131954818023496)) (node (lf 6641602578041397330052) (lf 53332287234073) (lf 3473749) (lf 6641602578041397330052)) (node (lf 12550840499) (lf 59930162274341) (lf 86871887822876) (lf 12550840499))) (node (node (lf 96217938927759) (lf 11806492703664705601568) (lf 1974385) (lf 12080300084)) (node (lf 8191075032088930599054) (lf 7449731143) (lf 3178761) (lf 139653010145376)) (node (lf 10920940892388331929636) (lf 6510321693) (lf 3506533) (lf 10920940892388331929636)) (node (lf 34638307581975) (lf 1044962122311188646) (lf 10603487262) (lf 34638307581975))) (node (node (lf 29139004465171) (lf 97926681079912863791333380) (lf 2056371) (lf 126456051843126)) (node (lf 35736342700049) (lf 123709085573321) (lf 3506473) (lf 16913399920)) (node (lf 12685025453) (lf 69825498701855) (lf 3383707) (lf 12685025453)) (node (lf 1384601) (lf 16175145191) (lf 11274616867) (lf 1384601)))) (node (node (node (lf 11074084997) (lf 139100905906333) (lf 139104396091621) (lf 1335403)) (node (lf 47832447000599) (lf 119311039013063) (lf 139104127525053) (lf 15301640259)) (node (lf 1368227) (lf 1531274456746983444) (lf 3260741) (lf 1368227)) (node (lf 16040452239) (lf 123710025212121) (lf 105563317338136) (lf 16040452239))) (node (node (lf 22541666164743) (lf 105015911309471) (lf 132507192058063) (lf 125355600674856)) (node (lf 981886983952621714) (lf 7315497029) (lf 1729453183866896480) (lf 15301640278)) (node (lf 56628540153895) (lf 123159866572952) (lf 3178845) (lf 56628540153895)) (node (lf 6863008549520194945170) (lf 13134568226422339960868) (lf 100066027552796) (lf 6863008549520194945170))) (node (node (lf 6493974569610265067656) (lf 12953575613) (lf 111225898279995991998988336) (lf 12080472116)) (node (lf 8191210140077751713934) (lf 14966972615) (lf 3408153) (lf 131956697071716)) (node (lf 11879653543) (lf 139103053766813) (lf 3309935) (lf 11879653543)) (node (lf 12819292327) (lf 57731273498697) (lf 100066161770526) (lf 12819292327))) (node (node (lf 1946361877) (lf 918844288368394372) (lf 1040487) (lf 16912924726)) (node (lf 88521357631641) (lf 123709085556937) (lf 3309867) (lf 88521357631641)) (node (lf 11611185293) (lf 123710025097375) (lf 92368640737296) (lf 11611185293)) (node (lf 12819325083) (lf 15638257833) (lf 12214255651) (lf 12819325083))))) (node (node (node (node (lf 1204357) (lf 35738221977629) (lf 16175145129) (lf 13422362659)) (node (lf 3556941829) (lf 56630687899719) (lf 712759) (lf 123158187999296)) (node (lf 123705863954577) (lf 132505178546321) (lf 3359031) (lf 123705863954577)) (node (lf 3288719399) (lf 1008928926708908190) (lf 15771762704) (lf 3288719399))) (node (node (lf 13221666949) (lf 69823350956091) (lf 139104127590605) (lf 2064547)) (node (lf 10330573015638421454868) (lf 12175328519692063703106) (lf 2089087) (lf 17046683715)) (node (lf 55528894308389) (lf 5973401673) (lf 3539273) (lf 55528894308389)) (node (lf 62126769446953) (lf 1013431976714764448) (lf 123155503644696) (lf 62126769446953))) (node (node (lf 40134926016521) (lf 140200551833759) (lf 140203773452495) (lf 16912810024)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 3293443) (lf 2064470)) (node (lf 127005875364007) (lf 14967070931) (lf 3440993) (lf 127005875364007)) (node (lf 169328817643540) (lf 1062977070777794724) (lf 123155772080156) (lf 169328817643540))) (node (node (lf 7674638256168252833928) (lf 1630403) (lf 1085498367919587536) (lf 105565330604086)) (node (lf 18144022437905) (lf 1712209) (lf 3490077) (lf 16913317990)) (node (lf 1925293) (lf 1008927827197264028) (lf 3506545) (lf 1925293)) (node (lf 1499305) (lf 62129454227529) (lf 123155906297886) (lf 1499305)))) (node (node (node (lf 1335431) (lf 139100906021045) (lf 909419) (lf 15033172003)) (node (lf 30238247673875) (lf 927851487757353094) (lf 16980598971) (lf 131954281152576)) (node (lf 123705863938193) (lf 119860928987282) (lf 3440961) (lf 123705863938193)) (node (lf 12819243183) (lf 53332690051105) (lf 85772107743256) (lf 12819243183))) (node (node (lf 10134560903) (lf 35738356146207) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 14563877015) (lf 1695939) (lf 140204511707326) (lf 125357748158536)) (node (lf 125906229502117) (lf 6510288969) (lf 3342667) (lf 125906229502117)) (node (lf 132503030833297) (lf 15504023779) (lf 131951596797976) (lf 132503030833297))) (node (node (lf 86321394720901) (lf 1581121) (lf 8855513644349823500462) (lf 12080144436)) (node (lf 122608365592731) (lf 8707854109071898083468) (lf 3514795) (lf 15772418144)) (node (lf 8486285992611741450374) (lf 6510321755) (lf 3539297) (lf 8486285992611741450374)) (node (lf 12685058213) (lf 131407143297191) (lf 131951865233436) (lf 12685058213))) (node (node (lf 15944596496403) (lf 5167980613) (lf 1085497268139327664) (lf 12214517814)) (node (lf 35736342732825) (lf 62128917192777) (lf 3408169) (lf 2064619)) (node (lf 1053944579064430754) (lf 53332690001999) (lf 3187075) (lf 1053944579064430754)) (node (lf 1482905) (lf 132506789404901) (lf 131951999451166) (lf 1482905)))) (node (node (node (lf 873787397950718084) (lf 139101174472861) (lf 2056427) (lf 15435874339)) (node (lf 47830836387863) (lf 99135754527527676485877768) (lf 9372081034554964132026) (lf 704579)) (node (lf 303139) (lf 1531274456746983444) (lf 3547567) (lf 303139)) (node (lf 11745419407) (lf 106390194929471084095537184) (lf 92369177608216) (lf 11745419407))) (node (node (lf 13355901063) (lf 140200686117047) (lf 62129856700463) (lf 109962437656616)) (node (lf 102815008792731) (lf 1925339) (lf 70927023743041) (lf 16913072200)) (node (lf 8412526040113757855906) (lf 15101272265) (lf 3490133) (lf 8412526040113757855906)) (node (lf 12148170899) (lf 1603340847951945796) (lf 10940022812) (lf 12148170899))) (node (node (lf 113810124972175) (lf 96718788228421268288176160) (lf 111225898279995991999184976) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 14027448519) (lf 3358995) (lf 126459138850916)) (node (lf 10920940888539839889416) (lf 12839366271999406604316) (lf 3539301) (lf 10920940888539839889416)) (node (lf 1396149973036613654) (lf 1071984270166769830) (lf 10940039198) (lf 1396149973036613654))) (node (node (lf 3556941843) (lf 125907840344261) (lf 1859795) (lf 12214689846)) (node (lf 53328528744465) (lf 132505178595529) (lf 3522857) (lf 139654083887216)) (node (lf 11879686285) (lf 140202833862875) (lf 3539327) (lf 11879686285)) (node (lf 864791196094234776) (lf 132506789404873) (lf 11275624488) (lf 864791196094234776)))) (node (node (node (lf 13221568645) (lf 7084401006900703232156) (lf 132507057823949) (lf 1925283)) (node (lf 100615985488019) (lf 119310502125705) (lf 139105000063196) (lf 15302418532)) (node (lf 1466531) (lf 52232641372183) (lf 3408201) (lf 1466531)) (node (lf 1450033) (lf 123710025212113) (lf 10201096216) (lf 1450033))) (node (node (lf 40134925950983) (lf 140200551866551) (lf 132507192058031) (lf 126455112319016)) (node (lf 1286173) (lf 5167947789) (lf 3162371) (lf 15435874390)) (node (lf 56627600613383) (lf 1794139) (lf 3277149) (lf 56627600613383)) (node (lf 1482805) (lf 130307766132963) (lf 105563585773596) (lf 1482805))) (node (node (lf 7674566190327676371080) (lf 12953559217) (lf 111225898279995991730552880) (lf 15772057652)) (node (lf 1318945) (lf 16040714439) (lf 3424537) (lf 16913301604)) (node (lf 97318121824393) (lf 139103322218701) (lf 3408241) (lf 97318121824393)) (node (lf 12282290327) (lf 57731273498665) (lf 105563719991326) (lf 12282290327))) (node (node (lf 29138736029701) (lf 1026930679425286276) (lf 1040471) (lf 139650191573046)) (node (lf 88521357631633) (lf 132505178579145) (lf 3391797) (lf 88521357631633)) (node (lf 15906218149) (lf 140202833862815) (lf 100065222246416) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 16175145189) (lf 12215148598) (lf 9224227824150620029082))))) (node (node (node (node (lf 1335429) (lf 35738221912093) (lf 15638012073) (lf 13423108168)) (node (lf 810733705035423890) (lf 47833655336967) (lf 1900760) (lf 125357211287616)) (node (lf 123708011454623) (lf 132506252353681) (lf 3277117) (lf 123708011454623)) (node (lf 4228243495) (lf 1144036915530023070) (lf 131951059927056) (lf 4228243495))) (node (node (lf 13221798021) (lf 35738356211759) (lf 139104127590573) (lf 17046683683)) (node (lf 10330573011789929414664) (lf 1695949) (lf 14093889002892771967038) (lf 17047249022)) (node (lf 55528894275589) (lf 5973401625) (lf 3162443) (lf 55528894275589)) (node (lf 62125695639569) (lf 1013431976714698912) (lf 125354526933016) (lf 62125695639569))) (node (node (lf 40134926082057) (lf 140200551768223) (lf 140203773452463) (lf 139649252048936)) (node (lf 8117414155484147122316) (lf 13758931085) (lf 3326211) (lf 17046683734)) (node (lf 127005338427527) (lf 14967070875) (lf 3473761) (lf 127005338427527)) (node (lf 169328347742228) (lf 1892455) (lf 125354795368476) (lf 169328347742228))) (node (node (lf 1234000593027235859) (lf 1728707) (lf 1085498367919587504) (lf 12214362166)) (node (lf 35736342749209) (lf 53331750412361) (lf 3309861) (lf 139653412798566)) (node (lf 1532079) (lf 1826911) (lf 3539313) (lf 1532079)) (node (lf 1499289) (lf 62129454227497) (lf 125354929586206) (lf 1499289)))) (node (node (node (lf 1597575) (lf 139100906021021) (lf 1941739) (lf 15033720928)) (node (lf 47830433718291) (lf 1646665) (lf 17114816731) (lf 16913006656)) (node (lf 123705863905425) (lf 5973254165) (lf 3473729) (lf 123705863905425)) (node (lf 11879702671) (lf 53332555735073) (lf 86871619387416) (lf 11879702671))) (node (node (lf 11208302727) (lf 69823350956079) (lf 9298240007368015970476) (lf 105564391079976)) (node (lf 14563942553) (lf 1794255) (lf 140204511576254) (lf 126457259802696)) (node (lf 125905692565637) (lf 6510288921) (lf 3375445) (lf 125905692565637)) (node (lf 7084346957107568115856) (lf 8634112179769926238370) (lf 16912678936) (lf 7084346957107568115856))) (node (node (lf 112710479126669) (lf 11806208975238779502624) (lf 9372026984762365821102) (lf 13087703092)) (node (lf 122608365592719) (lf 1695823) (lf 3547567) (lf 131956428636256)) (node (lf 1384489) (lf 6241869853) (lf 3391845) (lf 1384489)) (node (lf 846776247694688404) (lf 1071984270166999238) (lf 16912711708) (lf 846776247694688404))) (node (node (lf 29138736029715) (lf 6778593349) (lf 2056419) (lf 123157516910646)) (node (lf 53328528777241) (lf 62127843385361) (lf 3424553) (lf 17046683755)) (node (lf 1417261) (lf 69825498701911) (lf 3416479) (lf 1417261)) (node (lf 1581225) (lf 15638257893) (lf 16912728094) (lf 1581225)))) (node (node (node (lf 1089541) (lf 139100905971885) (lf 1941613) (lf 15436374118)) (node (lf 30238247673863) (lf 99135754527527676485861384) (lf 139105067180253) (lf 1597526)) (node (lf 319523) (lf 186923151458324) (lf 3178821) (lf 319523)) (node (lf 16040452263) (lf 106390194929471083827036192) (lf 98966247473176) (lf 16040452263))) (node (node (lf 13356032135) (lf 140200686117039) (lf 110621361574202983892762670) (lf 11274993704)) (node (lf 120407194837147) (lf 1053962173398220994) (lf 70927023611969) (lf 139651399532616)) (node (lf 8412490009117514285188) (lf 15101272217) (lf 3539285) (lf 8412490009117514285188)) (node (lf 12550856883) (lf 1603340847951945764) (lf 92369446043676) (lf 12550856883))) (node (node (lf 97317584773261) (lf 11806492703664705503264) (lf 111225898279995991999184944) (lf 125356405981236)) (node (lf 8191210140627843104910) (lf 14966989007) (lf 3391763) (lf 15301697636)) (node (lf 10920940892388331929608) (lf 139103322218715) (lf 3309933) (lf 10920940892388331929608)) (node (lf 12819292339) (lf 1908841) (lf 92369580261406) (lf 12819292339))) (node (node (lf 15944596496389) (lf 112713432342661) (lf 1859763) (lf 15772074038)) (node (lf 53330676293657) (lf 114912858284177) (lf 3244331) (lf 17047715966)) (node (lf 15906250925) (lf 123710025195679) (lf 3342721) (lf 15906250925)) (node (lf 12819341499) (lf 132506789404841) (lf 12080021539) (lf 12819341499)))) (node (node (node (lf 11074117765) (lf 1564735) (lf 139104396091597) (lf 16107044899)) (node (lf 100615985488007) (lf 119311039013061) (lf 139105000063164) (lf 16107724912)) (node (lf 1859747) (lf 12617996333166656798742) (lf 3424585) (lf 1859747)) (node (lf 35737416622121) (lf 123709890961617) (lf 13087473688) (lf 35737416622121))) (node (node (lf 22541666164741) (lf 140200551866527) (lf 140203907735759) (lf 11275165736)) (node (lf 85837127663781805736230924) (lf 7315628109) (lf 3187075) (lf 876630)) (node (lf 88859811120685952352403462) (lf 6241869851) (lf 3318163) (lf 88859811120685952352403462)) (node (lf 33538661720085) (lf 1062977070778040516) (lf 13087506460) (lf 33538661720085))) (node (node (lf 7674638247921714299016) (lf 12953559201) (lf 111225898279994892218925104) (lf 131953475846196)) (node (lf 18144022470681) (lf 13893165199) (lf 3473689) (lf 139653278580836)) (node (lf 10994736881380318609442) (lf 123709890863261) (lf 3441009) (lf 10994736881380318609442)) (node (lf 855784546461073558) (lf 62129454243913) (lf 10603749406) (lf 855784546461073558))) (node (node (lf 1677893637) (lf 1026932878448541828) (lf 1040439) (lf 13087801408)) (node (lf 123705863954589) (lf 123709085556881) (lf 3473717) (lf 123705863954589)) (node (lf 15906349229) (lf 140202699612319) (lf 105562780467216) (lf 15906349229)) (node (lf 1548349) (lf 132506789388489) (lf 12885426211) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be626e856b0a89 0x8ce119823702d9 0x157411bc56f0a9d 0x134429c831e8a9f) (w 0x1bf605486fb89b2 0x1bfe1b8832b063d 0x14e2380c0810389 0x15cc28247038ae6)) (q (w 0x2383c4d90e0b 0xf42384c03b007e 0xc9c052470b88ee 0x122424e470d8136) (w 0x1c4619283168e1f 0x18ba37fc0950dfd 0x1c3c331471383e6 0xcdc35547158cc2))) (q (q (w 0xcd42d247178672 0x128238cc7170b42 0x15bc285471b8912 0x1c4e0f887128e3b) (w 0x1aac38fc3f9090d 0x15bc29847218d96 0x169a392c5430e47 0x1522393c5a10802)) (q (w 0x1ca628885498a96 0x95612a872b872e 0x93c396c71d09f9 0x71a0e0c1c10e5f) (w 0x166a398c4cb09fa 0x1c4e389859503de 0x1422399c489093d 0x1c1428447358ae6)))) (q (q (q (w 0x1c1619c86508a13 0x139239bc41b0945 0x14fc29544e5899a 0x1ce60af82a509f6) (w 0x13f239dc2190941 0x107c251473d8ade 0x152c280473f86c6 0x71c3a1c5350e83)) (q (w 0x14ca3a3c3190e8b 0xee418c85510ac6 0x1d2e39283988e93 0x15c23a6c23d02d9) (w 0x1cb412c45718e6a 0xc6e3a5831a8e6b 0x12823a7c54b0a69 0xd6c15b47518696))) (q (q (w 0x13ee27d815e8ea7 0x1aa23aac3610e75 0x1cd40e447578512 0x121a39ac125034a) (w 0x16623acc3210792 0x19223adc59703c2 0x1d6e3ad81e703da 0x1d7627e856f09d9)) (q (w 0x6941f381c302a6 0x15ac286475f824a 0xd1c1c1476189de 0x34606c80d105b6) (w 0x147a1a3c0eb0b1d 0x1d962a287638ad6 0x10ba3b3c4890955 0x1da61df83c302fa))))) (q (q (q (q (w 0x13ba3b5c21702d9 0x54c2af84ef8ad6 0xf0c20b812108be 0x8343b5476d877e) (w 0x1dbe2b485288ed7 0xf023b8c425077d 0x86c0b64773884a 0xd8c3a94775841e)) (q (w 0x1dde09283b88ea7 0x36406981fb0495 0x131e26484c68497 0x132626585310625) (w 0xe423bcc1b708f1 0x4940a9477b8a92 0x122c23c477d87ce 0xc5a1c1c383068a))) (q (q (w 0x5b23bfc3530106 0x122c24682b70856 0x1d4c3ba84a30942 0x16c423e85a28ea7) (w 0xe5439482528f03 0x1e1624285988f07 0x122425681db0b46 0x1e061e687810b5e)) (q (w 0x94a392c7250729 0x1e260e287878e5a 0x11923c5c2ed0731 0x52a3c6c46b02ee) (w 0x5b23c7c18b02b6 0x1e340b647918922 0x1e562a585228f27 0x55c14a879789e6)))) (q (q (q (w 0x1e660d283eb05da 0x2ac271c4cf09c5 0x1e7617883968f37 0x16e23cfc26f0625) (w 0x130400047a180f6 0x64c0a547a38986 0x1e9e29883168f4b 0x3523d4c3e90525)) (q (w 0x11c3d447ab816a 0x194413786568f53 0x19c4137866a8f5b 0x13d626784f48f5f) (w 0x1ec617683eb0529 0x2040e347b3808e 0x140e26785028f6b 0x1e9a3b2c7650731))) (q (q (w 0x9ac1e147b78102 0x57a3ddc1210f73 0xfa436d44f789ee 0x14a629482a48f7b) (w 0x151c2b0c5630ac1 0x1f061cc845f0f7f 0x1f0e13783e50521 0x5b40a5848d0ef1)) (q (w 0x11ac3c6818b02b6 0xbb43e147c58236 0x13f42b784da8f8f 0x14723e5c0ab0f93) (w 0x6943be47cd846e 0x1f4611b84ec8f9f 0x14823e9c7530b99 0x1f5626f85218ac6)))))) (q (q (q (q (q (w 0x2aa3d0c0810f41 0x143412b47d58faa 0x11c3ea87b08faf 0x130c26087088f63) (w 0x130e21383c08983 0xc62384c56f0f6d 0x16f23eac3c304d6 0x136a3ecc0f701de)) (q (w 0x1f7618c87db8e46 0x1f7e25f84bd0001 0x19ea3d3c4cb0f4d 0x1f8e0f087e1890a) (w 0x142c12c47e58d8a 0x158c27847e78996 0x1e4a3f5c4df0fd3 0x1bcc25683050922))) (q (q (w 0x12fc28b82730f9e 0x1ad42c48001097a 0x10401f808f06a2 0xc5c18c80470076) (w 0x13b429a80ab014a 0x140426584cd09b6 0x11f43da86f709fa 0x20435086230dda)) (q (w 0x76c322868f01ee 0x19ec0a1814503c6 0xf2409c811b090a 0x1f8225ec759079a) (w 0x1b7409286450286 0x121c19d82990786 0x1b141e583c90712 0x12f409087e50cc2)))) (q (q (q (w 0x1e0436287e50cc2 0x1a3c0f187e0897b 0x132e20a8790897f 0x133618b87db0149) (w 0x1a1a27ec1150f69 0x1e4609081250786 0x143426ec56b09b9 0x198a3f2c0a50f27)) (q (w 0x17423f6c65308fa 0x19f23f7c5bb08fe 0x1fce23e87f1890a 0x133e18b84cf0a6d) (w 0x144a3fac47f0d8d 0x122425644cf899e 0x64c23f86c70fef 0xdc08d81eb0296))) (q (q (w 0x1c0410f87868ff3 0x170c2448205095a 0x50423f87530d8e 0x1b043fc81f50ca6) (w 0xf3408d82650136 0x12f4243833b0512 0x3dc12683890792 0x1dfa3fcc4b90f02)) (q (w 0x19243fdc3530e4a 0x52c3a981eb0b76 0x12b4255819306ce 0x19dc23e867d0912) (w 0x99425c87f90cda 0x1d641e680370236 0x12f4243833b0512 0x1e0407b83890792))))) (q (q (q (q (w 0x1e3e08d878e8ff3 0x11ac361809b0cf1 0xf3401b87f90f1e 0x121c19d829b0f02) (w 0x1bd23fcc3890792 0x1eda3fec6c308fa 0x170c1a982050fce 0x1b0431b8753034a)) (q (w 0x14c23f3c4b901ee 0x1dfc12c85318e3a 0x1d4c0d285d1040a 0x1f9c23e86f10c8e) (w 0x9943fe84b90fda 0x17c238ec0f70236 0x1c223f3c6c70dfe 0x194c2e1850b06a6))) (q (q (w 0x1f9c25b847d04b2 0x7fc014805701aa 0xc2c2508015010e 0x4d423883430692) (w 0x106c3a987c5056e 0x6740d7840f083e 0x1c74235878d08ca 0x76c0ec87f70706)) (q (w 0x1fe40a1814503c2 0x46c14082650112 0x1d641e583cd006e 0xa2414c829d0536) (w 0xf2425e84870676 0x1e0407b824d0712 0x1c2426d40298a72 0x1e842e180a506a6)))) (q (q (q (w 0x5140f087530ca6 0x19b202bc6c10236 0x11f402b808788fe 0x35607b875904ca) (w 0x1fdc336821f03a9 0x15e09c86c700ae 0x1e842e883530999 0x1bc40a281e10ea6)) (q (w 0xd9c24287670cfa 0xa406a8057063e 0xa0413285050a72 0xa243ac83cd0236) (w 0xf2425e84870676 0xa63c080f70712 0x198c3a9877f0ba1 0x7840ed87f70de2))) (q (q (w 0x16ea02bc11b028a 0x12e43a9839506a6 0x1d9c33c819306ce 0x19f433b846b0fee) (w 0x15e08d80570f1e 0x1b0206ac47d0cd9 0x11f42e1413588fa 0xdbc3bf865283b3)) (q (w 0x1d4c0ec8353072a 0x3540a281e1026a 0x46c1328057096e 0xa6c3ac83cd006e) (w 0x12f4243833b0512 0x1e0407b83890792 0xa426885410a5e 0xe541a985c280af))))))) (q (q (q (q (q (q (w 0x1d9c0c983670ea6 0x46c36086c70fee 0x3dc1448265090a 0x121c19d847f0a82) (w 0x134402b83cd0712 0x1e0425e83c90052 0x64c3e940d58eb2 0x1bd438687f700f6)) (q (w 0x35425c86c30dd2 0x7443c7846b08fe 0xa426884d900ae 0xdc08d826501ee) (w 0xa2414d8781079a 0xf2425e84870676 0x1e943fb40298712 0x121434186c703de))) (q (q (w 0x19b202bc11b03a2 0x1fda06ac68303c6 0x78c0a5867d0326 0x1fda0ecc11b03de) (w 0x764348866503b6 0x2542ed405780ae 0x15c23e80d483b3 0x15c23f8037079a)) (q (w 0xf3401b84bd0052 0x15e17686c28053 0xa6609283e902a9 0x71202bc0570ead) (w 0xe5a14ec4e10e82 0x11c35443838a86 0x1e5c14c44718156 0x198a14cc0470f52)))) (q (q (q (w 0x198416d876708fe 0xce43ad81ed051a 0xf2401b8265090e 0x12f601480a1079a) (w 0x13462a585530775 0xa2282c0450f31 0x1f1c335452f83ce 0x13cc2a5852308fe)) (q (w 0x11fc31645238f9e 0x150623f86788a73 0x952384c1f30051 0x1fbc2ed82050462) (w 0x18c06e81090202 0xbb401c80450afa 0xdbc23f866b0f32 0x4060d284b7094a))) (q (q (w 0x17c3b6802104f5 0x11429185830d76 0x15c3cc83eb0072 0x15040d281010d52) (w 0xb5415382650502 0x62c23584b705be 0x4e4384814b0a72 0xf341e583c90236)) (q (w 0x14bc25e80290eb2 0xdc132828d05aa 0x7c423f866480af 0x15e297802900ae) (w 0x18c37a85050b15 0x2bc058864708d6 0x7c43c786b70d22 0x15c3b3848703e6))))) (q (q (q (q (w 0xa3416d82d505be 0xdc13282810272 0xa43ac83cd0792 0xce424340578a5e) (w 0xa41e48057015f 0xd4c3a5877e8053 0x40624286c480af 0x14bc01481098cf6)) (q (w 0xb7e3c381c28053 0xb6c24383390519 0x121a1e5c2650962 0x141636984bd866e) (w 0x64c0f381f30295 0xdc08d85050796 0xa3419a86d08797 0x1fdc25882db090e))) (q (q (w 0xd2c06e83a68a0b 0x14be24481088a47 0x194a298c53104ad 0x75229cc597064e) (w 0x121a284c2570a12 0xb6c1468541866a 0xf341e4852f0956 0x1ae2297c03704ca)) (q (w 0xa4297866f090a 0x14bc0ed85048a5f 0xf341e4803704ca 0x121436345058052) (w 0xa62297c5050cfa 0x106c37b429984de 0x148c055470988ca 0x158c2b784df0f6e)))) (q (q (q (w 0xfac0ab84f109da 0x1b7c38486f5034a 0xb5404080470532 0xcd414686b705b6) (w 0x78c34884870642 0x50c32381e10cc6 0x14142d886d30a5e 0x99414081390796)) (q (w 0xa41e683c9006e 0xa6616283c08287 0x36a1e4c7e504b1 0x2e611d809d0172) (w 0xfac0ab87eb0155 0xa2419d40db808e 0xfac02381568797 0x141603d85ba89e3))) (q (q (w 0xf4a051c7db0145 0x14be1f78523875a 0x37c03d80a30631 0x1c2613783188147) (w 0x160602380410b01 0x113a38ec37d095d 0xeb41e8474185ba 0x15ae2b5855e8e97)) (q (w 0xeaa2a7c54f08ad 0x1ba217dc35d05f6 0x154a358c6b10806 0xc9418c47538a96) (w 0x14d23abc28f0f5a 0x158c2a844d189a2 0x147e2b5851e8a6b 0x114177829708be)))))) (q (q (q (q (q (w 0x2d605a81fc8aa3 0x1bb22b1c41b093d 0x15ae20a840f093e 0xa5a3acc46f0959) (w 0xb041d5476d85de 0x131e26380008f03 0x1d3206cc05301b1 0x147c14a474d8486)) (q (w 0x1e1e21984568a3f 0x161e0d281a30b0d 0x1382289c5150a25 0x82c0b645158ea6) (w 0x1344189420b8426 0x12bc22084ca89a3 0x1dbc28c47538962 0x12ba28cc273054a))) (q (q (w 0x1dbe265816d047e 0x46400f817b026d 0x6ee08e81ba8f2f 0x114224ac4150929) (w 0x104422644518822 0x9a613483ae889b 0xc32146c2650519 0x98c13f426784ce)) (q (w 0x9ee131827a84ff 0x52a131c26304f9 0x46c0a6414b8236 0x9f6208844e829b) (w 0x10ba186c40f0859 0x46409b43af881e 0x46608c8132826f 0x1062099c4110e81)))) (q (q (q (w 0x45c09f44198816 0x9ce1308272827f 0x4a2216c40d086d 0xccc3d94129822a) (w 0x15e1918056885f 0x20d3c1a70aa1 0x13540334001898a 0x19e26b8066886f)) (q (w 0xa920afc4f902bd 0x14ac152444f8a4e 0xa9629682a4898b 0x19a21bc573086d) (w 0x152c27040678ade 0x113e2b6844e89ab 0x146a26bc56909d1 0x15640af44e18ab2))) (q (q (w 0x629f800082bf 0x52262c53f0989 0x99400a42ad855a 0xaa6154801484cb) (w 0x52159c2b30029 0x1a7400a44e98c66 0x146e349801489f3 0x52293c67f0029)) (q (w 0x1a9c00a452b8d46 0x14fe34f80148a5b 0x522a5c6970029 0x167c00a45518cd2) (w 0x15a634c80148ab3 0x522b6c64f0029 0x4c15b40158b7e 0x15be30182b68027))))) (q (q (q (q (w 0xada004c009056d 0x18742b7400f801e 0x9a608f8268856f 0x13e2274c5f509d1) (w 0x181c28d44f98c26 0x149e30085268a37 0x14b2295c6250a55 0x188429f452d8c52)) (q (w 0x152e305854a8a7f 0x15622a8c5fd0aa1 0x183c2b445598b26 0x15b62fc856c8ad3) (w 0x69a00ac5b50029 0x4940e341a787d6 0x15ce09281c28adf 0xde4007459f8e7a))) (q (q (w 0x5fc25045bf86ea 0x6641244603861a 0x18762448767095e 0x18ce36f826f0d6d) (w 0x10da301c6030939 0x14d41db40b38166 0xccc3c5443789fe 0xa5a327c4b901ee)) (q (w 0x1f6c18a466985da 0x1d9414b467f8156 0xecc27a81588d27 0x193c34987c10a9a) (w 0x11c0d284b901ee 0xbac3e0469385da 0x1ec26782588d2f 0x170c25c81a506a6)))) (q (q (q (w 0x84410c86830fb2 0xc62108c6c503fe 0x122425746998e46 0x1a7e21884568d3b) (w 0x1a8e17482eb0549 0x55a03bc0770155 0x9620e9c0a903a6 0x103422b46a7834a)) (q (w 0x4540a9440d8816 0x138c2b34153822e 0x13d427181d28e83 0x13142ab841883a7) (w 0x1c404b84c68833 0x25e05580a900fe 0x155e04680710149 0x25c01f803b098d))) (q (q (w 0x22c05240978aae 0x1e9c2a1408b80e2 0x1d961a58557872a 0x12823c5c0930999) (w 0x1540304799891a 0x8240af85068f4b 0x23403680a482bf 0x74c26084f680db)) (q (w 0x81c12b8221044e 0x13d40a9851304b2 0x1282036c4e300da 0x4c293408d8592) (w 0x117a0a9c009001e 0xbb414b81590766 0x3c29641d3808e 0xe62103c6f10012)))))))) (q (q (q (q (q (q (q (w 0x244054420985d6 0x91434e40918076 0xfc03f80aa8593 0x14a403887a28733) (w 0x73c23984a08983 0x149e20b849c8a0f 0xc5a14ac0470529 0x3c27c407180e2)) (q (w 0x29227cc0090026 0x1fac0ac452d89aa 0x1a2c0a947a98156 0x1ece21f876682a7) (w 0x85e10b84210e65 0x6860cf81a109f5 0x1ede21e814507a1 0x1b142e182190e35))) (q (q (w 0x3c2a547c586a6 0x1f1e36080130012 0x1d8612b876102ad 0x1f4e26e850d04a5) (w 0x15c612b8571094d 0xa5e26f8521052d 0xf4c1e7819702d9 0x1284210846f091a)) (q (w 0x14c418b47e58946 0x1f9e21e83d48a63 0x5b43b58421093d 0x22c1cc87a28fd7) (w 0x9ac149408b8122 0x12ac23783d08123 0xf3a3f6c3f30872 0x10e401484ab08de)))) (q (q (q (w 0x7523f6c3f30fda 0x81a0eac0a90e0e 0x752103c6f10026 0xe520eac2290126) (w 0x1cfa383c2570e52 0xfac3de47298432 0x12841a584c88f7b 0x15840e947ef8912)) (q (w 0x143428784ef0ec6 0x105425586f083a7 0x1e5c061450f8822 0x3c29f40c3839e) (w 0x52a29fc6e90026 0x1fe61e983cf032e 0x9a23ebc4dd0fad 0x12e437942698826))) (q (q (w 0x11323ffc68f0ffb 0x23439948018332 0x200e1c4833a811b 0x12b2402c4870142) (w 0x12b2403c441048e 0x1dac11f873308c2 0x7542f188070fd6 0x12240f0866d0276)) (q (w 0x1b041f986bd0d8a 0x11c19980f70c16 0x75634186a9100a 0x9640ff871b0d89) (w 0x12e434981d30696 0x3dc0ea86c3034a 0x1aa41f483330d06 0x78404341d38d76))))) (q (q (q (q (w 0x19b2043c1d30d8e 0x8c42b841d383c2 0x6743eb41d586e6 0x110c152846b012e) (w 0x1f1c0b682cf05ea 0x128c246848b0842 0x8ac39482190e76 0xd441a686c70b86)) (q (w 0x1b041a587c506a6 0x1afc34a86090c16 0xd0c23c409781ee 0x9a40d9871b0ae3) (w 0x10e43f5876b0f8e 0x11ac20f8441087e 0x68c2c1830508da 0x122430586c1033a))) (q (q (w 0x87c1b38706833b 0x1f1a349c7f70ece 0x1c6c04684790686 0x1fac3b582690366) (w 0x1a4c220843f0872 0x182c3608489033a 0x1a0c07b80970fea 0xcbc36281d3010e)) (q (w 0x6761a587c4812f 0x4dc02c80270541 0x1e2c03581cf0186 0x6bc2f181b303f6) (w 0x6341c082db0fd6 0x10fc3fb846b0ece 0x1cec1ad87c705ea 0x182c36087290432)))) (q (q (q (w 0x121c19082170912 0x2341bf836480b3 0x201c3b5876f0e36 0x170c03d878b0bc6) (w 0x85c190819d00b2 0x12dc36384870912 0x1b040a78389012e 0x21c34180f70c16)) (q (w 0x57a02cc6c503a6 0x95c12c8221044e 0x115c2b3851300da 0xd2c0b786930862) (w 0x2342508417061a 0x121c19082110e66 0x1a5430481bd0912 0x1b140e980f70d7e))) (q (q (w 0x12e40d286bb07ce 0x1fd434180590d86 0x120c35e405983a6 0x74c02c83f900db) (w 0x24c2f14059810e 0x1660f48058810f 0xcea049c2d904f9 0xb441cb40978142)) (q (w 0xc4a061c2e70522 0xf420afc5530e9e 0x12941e781438286 0xdec17983a8833b) (w 0x74e1338478839f 0x5320fdc41b0939 0x84601b8197079a 0x85e0d482f10f81)))))) (q (q (q (q (q (w 0x8863ef851704e5 0x1342113c26f0991 0x3c402b42d184de 0xf3c01483d080af) (w 0x3ac1b8839685e7 0xf361d683c08753 0x12961f783ad077d 0x13261f783ad05e5)) (q (w 0x1346196826f0629 0x11e228bc3d9076d 0x1e40524693875a 0x1ca607b80a48e0f) (w 0x1f1603d83530629 0x12aa3ebc7430389 0x20c0e248058872 0x202e0be81189013))) (q (q (w 0x203621f83810961 0x109c2448213093d 0x20462448754901f 0x201a409c4850d29) (w 0x91c38e48158912 0x100c24348178912 0x1f1619787c49033 0x121a40dc3f3090d)) (q (w 0x3ac12b481d87de 0x208607f83a4903f 0x12ba411c1cd0781 0x73c400c4ab1002) (w 0x20963c084a2839f 0x292413c0e704a5 0xc623eec2610fba 0x1cf40e248298fae)))) (q (q (q (w 0xe1e08183869057 0x1c02333c8130ccd 0x69422e470183fe 0x20b624485629027) (w 0x158a417c7db014d 0x11aa418c4890432 0x4841e2483385ea 0x20de1b88394906b)) (q (w 0x11d41e1880b077d 0x202e10f825088eb 0x149a41cc48903f5 0x1eca41dc3b50696) (w 0x135c09f47b386f2 0x5ee0bd811889af 0x77a41ec1e70ccd 0x120436a483f848a))) (q (q (w 0x1c32420c6bb0dab 0x64413e48438102 0x1dfc0718724908b 0x10e41ea40e386a6) (w 0x12ce259879c908f 0x5e43cec0270231 0x11bc1e08179877e 0x212620d8737093a)) (q (w 0x131a1a3c0f7068d 0x1562425c075010a 0x16ac004800f0026 0x21363a687f68ab3) (w 0x12740bf81f702d9 0x2429f484f8942 0x37c383453f8dd2 0x1f4e3e980a48e0f))))) (q (q (q (q (w 0x1d2a428c26f0771 0x104055474b828a 0x215609684c290a7 0x18240f084850bf5) (w 0x216621c87f690af 0xa320a0c1410fcd 0x1f9e1e882dd85ba 0x20ca41bc0e9106d)) (q (w 0x10e40ce4833887e 0x217628181c290b7 0x217e16581810619 0x1282104c3510411) (w 0x1cc4276486186c2 0xb5e16b83aa8e63 0x17ea05ac1b70169 0x962431c48503c6))) (q (q (w 0xcd430684b901ee 0xfbc27884870c0a 0x1cf430887e90a16 0x45c0e1875f09fe) (w 0x185442b85f7022a 0x6940f385910902 0x12142fd81e50be6 0xc5a08ac8630bfe)) (q (w 0x20419384fd0e86 0x4540ff84a10696 0x215c2fb86230912 0x79c2c8847d0c4e) (w 0x181208ac4850bf6 0xa0414d86fd008e 0x211c3c6809501ce 0x76c3a683670ba6)))) (q (q (q (w 0x11bc25684ab048a 0x10e4243819d0642 0x44c08a861f07e6 0x189c24086150c32) (w 0x17cc43185ff08fa 0x17ec0f3859103ca 0xfcc42d4113890a 0x11b416c8450822b)) (q (w 0x9c13d411788ce 0xb661ae8824804f 0x1672089c1130c11 0xfdc0a04451907a) (w 0x1ce03980b28283 0x1062046c4890119 0x3ac0ea40b38816 0xfde3ee845083ab))) (q (q (w 0x21220eac4b703a9 0xd44152441987fa 0x217c06444f1869a 0x49c0e344fd8946) (w 0x4f401d8154824f 0x5560898220827b 0x88621081ad08d9 0xc5c2c8c7430391)) (q (w 0x127c1a581ff0b3b 0x121433245d3893a 0x1a0c2fbc1e10be7 0x1407f80ba8bf7) (w 0x1e5c09b80c70192 0x122c1ad873a800b 0x31e14f84648177 0x128a09bc4850d05))))))) (q (q (q (q (q (q (w 0xb0c01342c5858a 0x13c2302c3c10bff 0x44c3cf83191096 0x183604d80a68c13) (w 0xd7427cc6d909f1 0x213c3a9461186ae 0xdd43b3844102fe 0x1c6c24e841f09f2)) (q (w 0x184c36c87b30c22 0xdc436346158912 0xdbc2f8461986e6 0xe9230cc6190bc6) (w 0x62422e42d785ae 0x8e438e4185830a 0x34e08280d28c3f 0x188e17f82f90011))) (q (q (w 0x189e30184270939 0x131a3afc1130fbd 0x44c3d144c78226 0x608980008f2f) (w 0x13da27dc11309f5 0x44c39c44f78226 0x68608981a08e73 0x1302045c1130115)) (q (w 0x44c42544c18226 0x1e8e11888268227 0x19b23c4c0810f11 0x1f7623f847d03ca) (w 0x18da3efc0810b31 0x1324412c6bb024a 0x11ec3ee82df0d7a 0x8c4253843108fa)))) (q (q (q (w 0xb7e0758373096e 0xb7c2ba851304a5 0x8c625b80eb0462 0x139a16fc75f09a5) (w 0x19ea094c1290002 0x11721b9c67d0ece 0xd342ab44a785da 0x12e437a44d386d2)) (q (w 0x12dc36744e78da6 0x15a2273c4e7096a 0x1b340098009001e 0x107c17e84648ad3) (w 0x1d7e26382a48aeb 0x1f761b1835b0ab1 0xb9e17382830521 0x1272162c2c30589))) (q (q (w 0x59c10e482788e6 0xda4294483d82c2 0x814404484986da 0x212e136875e9013) (w 0x215e2078415093d 0x216e33b82350de1 0xf42018c0310519 0x4940ac485f87da)) (q (w 0xf4401b83ce90c7 0x120c23d885a90cb 0x6ee0dd847890b7 0x15aa433c4ad0de1) (w 0x1d740e1425d84ba 0xefa3aec12502b2 0x1192434c3c10f3a 0x104417986cd060e))))) (q (q (q (q (w 0x6c40d78413081e 0xfcc0b4825d02ca 0x9740b481650362 0x21ae19a828c84bb) (w 0x10441fd815b07a1 0x19da0adc25d0826 0x11ec370425d8906 0x12616f804890db)) (q (w 0x56c37084810d81 0xb7e07b825682b7 0x19fa38ec2450e39 0x164023865d0102) (w 0x197636c826f01ee 0x532437c04702b1 0x9620aec02f02ba 0x21ac2434871837e))) (q (q (w 0xbcc0a483cf0d9a 0x76c25686f110da 0x104420982b1082a 0x121c1cd838490db) (w 0x12b412286ed093a 0x105423d86f10a1e 0x1b8420782b50562 0x1044209886d07a2)) (q (w 0x2c4060805a8563 0x3c42d585850b96 0x12e43c180f701f2 0x1b3434580cb019e) (w 0x87c12d82490642 0x12b424383670736 0x1ba40b581690ece 0xac4208815b08ce)))) (q (q (q (w 0x12741a5885703fe 0x1bc202dc415081e 0x19dc376805b08fe 0xdf4255405b8562) (w 0x13aa058c411082a 0x20434c40c18002 0x1f3414840cf8662 0xd8424e4291876a)) (q (w 0x972158c40f082a 0x1b8212ec5ab03ce 0x16c37483f310b6 0x12b412d856a856b) (w 0x104e20884150de2 0xd9c07b832f0f05 0x1044256821f0a1e 0x1ccc0ff84130d16))) (q (q (w 0x103c24e834b0de2 0x78410e44ab882a 0x2c605882b10492 0x59439984ab0d9a) (w 0x12b4207816b02d2 0x104c20884150de2 0x1214360421d8dda 0x8742d581e70cee)) (q (w 0x12741a5865c843b 0xccc345840f082a 0x87609a821c8957 0x105415a847b10cd) (w 0x1ba41f986e10822 0x1d8c14a42b580b6 0x12ac1c982850a8a 0xe7436680f70666)))))) (q (q (q (q (q (w 0xf5c20a849d0696 0xb941f986e107fa 0x56c207841108d2 0x190435882b50d16) (w 0xd9c02d86e9080a 0x19fa0adc50f0dda 0x3b403d826f0662 0xac424e85cb0696)) (q (w 0x56c25b86cd0dda 0x105402382b50d16 0x1904358821d081e 0x1ba41fe86d9080a) (w 0xfcc370825d00b6 0x104a02dc05b0dd2 0x2c43fb4135826a 0x1bb436686f10e66))) (q (q (w 0x59434584b9096a 0x103c0b581690822 0x16e09a805b043a 0x2c6040826f0d31) (w 0x4d60478099098d 0x13c20adc21f04a5 0xdf4164416585d2 0x5ae21c876682d3)) (q (w 0x19942ee81690d21 0x6940ab421d8d0a 0x19540b4866284bb 0x72214ac5d90cc2) (w 0x16ba158c125040a 0x16942d8858d1022 0x5a42c742b58b2e 0x5a435b43938b32)))) (q (q (q (w 0x15621cec66b0bc2 0xa0c3af440586ea 0x135c27b440f84e2 0x104e23b81de8823) (w 0x211a20ac14907a5 0x80c0e4446987ea 0xeb41e741238246 0x179a255c3ed0872)) (q (w 0x19c436486df02d2 0x1384141827289af 0xd5429d853d089e 0x85433242738572) (w 0x8d430042838b76 0x8d602d87f7109a 0xd5636483610b8d 0x113e35583610b81))) (q (q (w 0x88e111822d09ed 0xc5c18c82b902a9 0x1a1c41c868c845b 0xa1c20744e18d1e) (w 0xb24335426d84da 0x13ae2458206881f 0x202a27bc2c90b1d 0x7c0bd450f83fe)) (q (w 0x199416485dc803f 0xeb421c885e82f7 0xa1c01e82928a77 0x15ae23783be8a7b) (w 0xefa2c2c4470ecd 0x109c08c458f87da 0x163e1d6858e8b57 0x5b2119c05b0465))))) (q (q (q (q (w 0x16c3ba416d80b6 0x190602d87688b97 0x82a32ec05b0e99 0x16c3b5420b80b6) (w 0x1a2e02d876e8cef 0x3a004c05b0011 0x16c009400f80b6 0x16fe02d85be8027)) (q (w 0x1faa358c05b0fc9 0x16c42746c180b6 0x1b6602d884c8d9b 0x185a02dc05b0c45) (w 0x184c31486210a76 0x242b6453b8236 0x188e0d2845e8adb 0x16c20c3c1870821))) (q (q (w 0x4c2a843938726 0x4c29544118012 0x4c007856c8aa3 0x1b86242866e8adb) (w 0x13a6004801309d1 0x1542374c7df0c91 0x13ea2a8c009001e 0x195227dc2010406)) (q (w 0x1562376c5a50102 0x111c22286cd06ba 0x12242c987670d3a 0x16b4040865e8de3) (w 0x163404185968e9b 0x2042d3475f8f42 0x172c38d47698cae 0x1c1e04a87068ed7)))) (q (q (q (w 0x175a1c9c3930b5d 0x1dbe322862d02d2 0x8ee120823b02d9 0x1a743fb82e10709) (w 0x1e0e1ad81528eeb 0x127c23681910ced 0x1f3620f82fd0aea 0x1f7e1bf838102a5)) (q (w 0x24009800f0029 0x14162828598802b 0x15a23f2c6770941 0x176a3f5c37f0702) (w 0xd3c136480b86fa 0x8b600c822c84db 0x10421a7c00f09d1 0x80c0944411801e))) (q (q (w 0x105c1db40198032 0x13a6138884a8253 0x1eae11d87ab02d9 0xf4a408c41b0ad5) (w 0x120432c47e78fce 0x1efe3df845c9073 0xf42095c12b0985 0x20bc18c484b887a)) (q (w 0xc643ed870c909b 0x215e07684cc909f 0x212242dc42702d9 0xe1c1d147978f2e) (w 0xa9c15582c10756 0x159a1c3c603093a 0xc3439948498a26 0x57c1dc485f811a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec076884e82bf 0xd641af80128773 0x219e4248256909f 0xc4a11cc239095d) (w 0x1214324483b9076 0xa5e14b80a890db 0x1b32439c27b0c81 0x122434e87670332)) (q (w 0x7940f5886c90eb 0x21e60f3867c90ef 0xf1243dc4450ecd 0x45243ec41d04ea) (w 0x101c2a0487f875a 0xd5c1ae856c9103 0x221609a82a49107 0x1aba443c10b0b99))) (q (q (w 0x292444c3fb080e 0x1d0c404488b8f92 0x1a4a446c77f0e87 0x27c295488f84ce) (w 0x3bc3924891813a 0x77a392c77f06a6 0xa7405248938482 0x11b244ac09501ce)) (q (w 0x39c052489785fa 0x20a613788289133 0x14b604a80e70a59 0x1bda3cdc79b0a6d) (w 0x7943f0489b88fa 0x12042428672913b 0x20861be8820913f 0x19ea0e7c37d039d)))) (q (q (q (w 0xa1c30448a183ca 0x95a3e1c2e70f86 0x3e439580f90352 0x643da472b85e2) (w 0x2aa00cc081038a 0x8243cb48a381da 0x140c2a181270f2f 0x13c2093c5370e46)) (q (w 0x12e410b48a58226 0x111c12387f6842f 0x1dae1b0876a914f 0x1cca454c1ff0191) (w 0x19743ba48ab884e 0x212c0b648ad86b6 0x8ec0ef8477036e 0x1a6411681c888ef))) (q (q (w 0x1272116c73d0e46 0x15ae21282750ad6 0x3b440487c91085 0xd4c07784cc9087) (w 0x22be0f985989097 0x1ac60a085cb0d61 0x19ca458c1e70ce5 0x79445748b383ca)) (q (w 0x19f40b58678915f 0x10420b5c8b303ca 0x1614366835706ba 0x19cc244869d088a) (w 0x19f42fe866f06e6 0x12041b381e506e7 0x2262459c89d08fa 0x5a42f448b5812a))))) (q (q (q (q (w 0x19bc4058372916f 0x19a405c1e50cfa 0xa1c1398019067e 0xc6418f827104de) (w 0x1cf439187031012 0xfdc26684db09b2 0x20404a80e7116a 0x64240880a8033)) (q (w 0x21dc0a788af1166 0x19ca033c47d113a 0xcec24381e507f6 0xe2414788af0142) (w 0x19aa033c0670902 0x9c60f2866f1102 0x9ce1bf83810821 0x1c0c35882810dfd))) (q (q (w 0x133426c85bb0696 0x176c04a88b51096 0x19e421c857504e6 0x17f433e80f702d6) (w 0x49a0b5c1e50ce6 0xc5c266808f0132 0xd9c34e86cd0696 0x19f424485fd0cce)) (q (w 0x794335816b0972 0x20413880f71112 0x227423e8067115e 0x172c250412790ee) (w 0x155c143c5bb0696 0x17f407b81270e4a 0x5ac25c867d0912 0x9c444481e50cd6)))) (q (q (q (w 0x11f403388af0102 0x1f4a093c877113a 0x176c0ff821f012a 0x111c453885f0fee) (w 0x3dc1d8812702c2 0x12e422986730cfa 0x22240f2866b02d6 0x19c457808104e2)) (q (w 0x49e43b889d08fa 0x9cc2ab834b0ad5 0x9ce2fe868b06ce 0xdc407182870999) (w 0x4ac13985db012a 0x19c426483ad088e 0x12240b584b9024e 0x19f42fe86730cd6))) (q (q (w 0x9c407b888903ca 0x227423e80670102 0x19e24088af10ee 0x1bb43af85930ed5) (w 0x16141ab86cc81c7 0x164c244869d0de2 0x4ae1c0868a824f 0x128424f87dd0842)) (q (w 0x164c24488070b96 0x1f74213812a82d7 0x12242e584a1093e 0x1f742b5412b8b26) (w 0x1a741bf83810ab2 0x19a095c12b048e 0xd8c3c14067890a 0x11bc09087d484e3)))))) (q (q (q (q (q (w 0xa1e0f285f284e7 0x9bc3a3431f83de 0x854430433f824a 0xfde3a28316842b) (w 0x1ac616d82d5074d 0x92a057c3f9015d 0x92e22482e105c6 0x6640cd80d10a5d)) (q (w 0x19aa068c27d032e 0x1db2376c673015e 0x10043384045808a 0x78c3c246f18cd6) (w 0x1c0e24185988dff 0x74e008811d03a5 0x1c9613781250e91 0x1a2237fc1f10dfd))) (q (q (w 0x79c2f947458902 0x12b4170869c8be7 0x7e423c47498912 0x5b41a08343095e) (w 0x234250842702a6 0x54e24486010e66 0x1c9634087250d0d 0x17ce37f85f30b35)) (q (w 0x1fe2068c24b01a1 0x3d4429424b85ba 0x3d425986f905bb 0x12ce0f4862a81eb) (w 0x12941e0835d004d 0x14ba37cc41b0832 0x150237fc2810272 0xd5c1a7476d87f2)))) (q (q (q (w 0x11c41787568f07 0xec432486510136 0x14dc281856e8fa7 0xd2c141871a900f) (w 0x19c4403877f062e 0x105c21b48098cfa 0x78c404480b8392 0x17cc040847d090a)) (q (w 0x2341a084109013 0x1dfa417c4890942 0x20bc0ff82830fae 0x203c119869d0e92) (w 0x1214040867d0bfa 0x17cc23e880903c6 0x12140f1862c8507 0x15b2141c31f0506))) (q (q (w 0x78c324456d8682 0xa0c404c48503d2 0x21de0f1867c8507 0x138c26b870706a9) (w 0xd2c18b8537100e 0x227a1aac0810e36 0x17f4256820b088e 0x1c1e24481e304b6)) (q (w 0x10421aac87706aa 0x19bc11983570e92 0x23438d81e30bfa 0xd5443b880f0e0e) (w 0xa0c23e85f3090a 0x1c0438d43559012 0x1c8c39e83170696 0x1ec06f80a509b6))))) (q (q (q (q (w 0x175c04a82150b6e 0x12cc31c84890c3e 0x11f414183550c8e 0x1a3206fc5f3063e) (w 0x110429a86890a2e 0x72411a84ff088e 0x12840ff85cb0436 0x1dfc18b85bd0696)) (q (w 0x4942e98417100e 0x1d2210ac4890c02 0x158c13885cb0486 0x1224300868d09c2) (w 0x109424e42358d0e 0x111c2e5815286ab 0x18041d684c9088a 0x212c2de87450967))) (q (q (w 0xf141fe844c8c3f 0xb0c090883d094a 0x109424e85d304e2 0xe043ef84ad011a) (w 0x2542ee817b048a 0x122410a86870c3e 0x1214332847d0d22 0x2040de80df0c5e)) (q (w 0x15020bdc31f0be6 0x1db43a242158802 0x20431783b10e4a 0x5ec342831f0be6) (w 0x9ac3c8427181be 0xfbc1d687b50632 0x136c344873d0e46 0x1a0402380a70902)))) (q (q (q (w 0x18bc1388687042a 0x1a1418f85f30102 0x872053c0df02f6 0x11f4053809b012a) (w 0x29e06f85f302f6 0x37c05385f70c95 0x19dc455868a814f 0xf520bdc69d048e)) (q (w 0x9fc150421d8876 0x8ca138c003005e 0x1214316427f8842 0x1a2443f8686863f) (w 0xfac1f183e90d1a 0x121c38983390d02 0xf5c2cd847d0d22 0x19721f1c283014e))) (q (q (w 0x174c2a0c8590842 0x18bc1f381250d1a 0x204242866503ca 0x17de2448601014e) (w 0x17de2fb85fb0c95 0x18bc05581510391 0x14dc0f284e30a06 0x192c242877f0cca)) (q (w 0x1ec0a981ff0cee 0x1f642de8445088e 0x1a1c25983ad0992 0x54e05386010bee) (w 0xc5c3ec81510f35 0x7d404082350ba6 0x17ec20d834b0c96 0xf7434684e10d0e))))))) (q (q (q (q (q (q (w 0x1a24143862f07c2 0x11f4348848902a6 0x29c14183e30142 0x54e143862e82a3) (w 0x1be211ac68107d2 0x53c1f5868d0bf6 0x54c1d6868107ae 0x1a1419a82350d0e)) (q (w 0x29c0a883d7090e 0x29e06f874501be 0x37e2ca83390c69 0x54642c827f0e65) (w 0x54e1df85ab0785 0x15ba11ac4470fed 0x6443a5427f8e7a 0x84c11982348323))) (q (q (w 0x4942e9420b8416 0x24007851a8427 0x1f240e442338026 0x876144821c846b) (w 0x7d2141c2750ee1 0x15043994287815e 0xa1c2c985b107c7 0xd6c25044b3815e)) (q (w 0x93423e84b289c3 0xadc0b644b3814e 0x1234179843d0876 0x107c210846f0916) (w 0x14dc28187b4883f 0x81a2d5c3170a83 0x1b622dec4390876 0x2042d545f78872)))) (q (q (q (w 0x198a2d5c34b024a 0x16ac2fdc5f90bee 0x16ae210841f0942 0x138c11082dd0b15) (w 0x16f429b816d05fa 0x2041798317087a 0xd2c237848b091a 0x128c24f86290cc6)) (q (w 0xf8a2d5c5ab0e66 0xa1c2d586d30c1e 0x11f4053824d0eda 0x8142c844b38966) (w 0x113e1a5844f062e 0x128c2c8c42102d9 0x1284237848d0f6e 0xcec0fa8389089e))) (q (q (w 0x29c12680a10102 0x5b22d5c6510c0e 0x21644538421047e 0x1214335423f8e66) (w 0x187e2d081e70c03 0x194424381250b56 0xf8c36f44b38966 0x12cc309828708fa)) (q (w 0xf8e1f980a7049a 0xc1423b80290541 0xa62fb858b0be2 0x46c314883f0ba9) (w 0x2241358029023a 0x2ac05283190072 0x13543a782dd116a 0x49404081c90a02))))) (q (q (q (q (w 0xa62fd80a701ee 0x16f4331848b0425 0x11b423382fd0872 0x108410d81730f42) (w 0x1b4c30785f68427 0x1db40ff82130052 0x84e14d846a8053 0xa216ec1ab08d5)) (q (w 0xa6c234402988fa 0x1b64234c78d03b6 0x16c223bc43910b2 0x164c23b85ab88fa) (w 0x2bc24382870052 0xa61f980a7049a 0x17c6210817308cd 0x11dc2fbc47d0dbd))) (q (q (w 0xa43098487050e 0xfcc053824d07c6 0xf8e36c86008053 0x181c1f984390be2) (w 0x17ec23e86b68bf7 0xfcc01486ad0966 0x12ce24086e68053 0xe0415b80b502d9)) (q (w 0x12241648245102a 0x4413340b58e7e 0x1dd40eb865d08f2 0x1224250835b016a) (w 0x11e205ac7330842 0xd041a1869d03ae 0x128405a808d06ca 0xe2413484b30912)))) (q (q (q (w 0x17ee241866a83af 0x121c0fa83390d5e 0x75e053824d03ae 0x108423086d90bf5) (w 0x181c35786b70e66 0xcd436945fb8806 0xcd4365462f8d6e 0x22d42b784d68c97)) (q (w 0xc5c29b84e30a06 0x18bc24484a10696 0x74424387190102 0x1c5c0fa4687814e) (w 0x75c343868d890e 0xa4053824d0bf6 0xd941a0869c83af 0x10840fa80b50cba))) (q (q (w 0x2342508705066a 0x100c24484870e66 0x75c2fc86510cc6 0xa413480a7049a) (w 0x20407b8556816b 0x65c0c5846a83af 0x17ee0b6823b03be 0x1a1e243833903e9)) (q (w 0x22b205ac47d0169 0x16c40b585930436 0x126c2e980810ebe 0x1d3c3bf85c882d7) (w 0x72422085010b96 0x1b9c30b80810db2 0x1b6224dc1ff0b52 0x164c2e586918882)))))) (q (q (q (q (q (w 0x724040875f0b62 0xf741db85550a06 0x7fc20b84210936 0x5ac24e449b824a) (w 0x5ac24484b282d7 0x21041c481250936 0x86c348416b83ce 0xf741db449b8b96)) (q (w 0x192e32586ae8d23 0x13fc20b85350d21 0x4940e485d30df3 0x1c0430a86c88e03) (w 0x1c6424480810c96 0x1224380462f8c5e 0x1ab435786b70102 0x121c0f384030b42))) (q (q (w 0x7fc014816b0c5e 0xa444f847d016a 0x1b62014c0291072 0x5c423640b588c2) (w 0x21a41e0829f02d7 0xff41d684a5053f 0xd0443e83648c5f 0x174c24d82c90242)) (q (w 0x22d424487330bd2 0xcec31785a90dce 0x79c243841b014e 0xc5c29b84e307fa) (w 0x114c29d84190696 0x22d438c47078762 0x1c1c1c48215073a 0xff424381d1014e)))) (q (q (q (w 0xd2c18b853709c6 0x18bc2d447078832 0xdbc25b833b03ae 0xff40f384870712) (w 0xf04090844e8e27 0x1c4c32583ad0c5e 0xd2c20d80a70e0e 0x192e1fe84870832)) (q (w 0x2042d4862f0b41 0x106c24381e70c96 0x18bc302464b87fa 0xff41d684a5090e) (w 0xff414f83be8c0b 0x18be0ff81c4853f 0x192a383c2050389 0x181444f80290902))) (q (q (w 0x20e4014841b0832 0xa420d84190c0a 0x21a40b583c08053 0x18f6240863c82d7) (w 0x100c24385f508ee 0x11f432344778c6a 0xa418f84770c97 0x121c0f3833a8053)) (q (w 0x2d621080b488ef 0x10861f9833f1081 0x2d4389c4810c2d 0xe2423b83f30e66) (w 0xd141334717851e 0x1d9c008811d08f2 0x462448461016a 0x74a1a2c4810b91))))) (q (q (q (q (w 0x12741a2849b06b6 0x12cc24487170022 0xfcc13484210106 0x46147838908ee) (w 0x16a20e9c12505a1 0x11f4008426983ce 0xa3c23b83f31072 0x19c2008c3890052)) (q (w 0x108619f82d1890a 0x1d440e9c3e903a5 0xbca20fc417083e 0x11bc245873f0b7a) (w 0x107c399849f0ba2 0x107e210808305a2 0x74c259834b0e35 0x12ca23cc4170daa))) (q (q (w 0x107c23cc4790e66 0xeec42e8554883f 0xeee1f4812504de 0x14f426384f102bd) (w 0x167c205851d05ce 0xfa4092826f0776 0x57e03a80850cce 0xeee21081ff05a2)) (q (w 0xeec20f83f308f1 0x57e0af833e8777 0xa421ddc47d0775 0x211c17284170502) (w 0x6340c9846b08ce 0x21642f881f702da 0x21b2148c3f30872 0x4601480110776)))) (q (q (q (w 0x1d7c1ddc3610e35 0x1cca205c1e70b62 0x183c23b86d3016a 0x102e040840a816b) (w 0x102c19f86150dbd 0x16a205ac28f016a 0x1edc0b6440b9162 0x1e6a20fc46f091a)) (q (w 0x11f405a442181da 0x164c24d875e816b 0x20423e81e70b62 0x18542fb4479867e) (w 0x2d605a84790d92 0x128420b834b03a5 0x13aa0e9c4890e66 0x42c430873f05ae))) (q (q (w 0x1b4c2e8833706c2 0x9340fa44798b62 0xd161b083448937 0x2040e9847d08f1) (w 0x7d223cc33f0106 0x12f6053824d097a 0x13ae33e84830dcd 0xeac3fb80dd02b5)) (q (w 0x122424e846308c2 0xd143c2833709d6 0x12ec37084bd07e6 0x142c041808108a6) (w 0x147429e81130aee 0x9bc23c81ff0b3e 0xcfc00880b50cce 0x11f4053802907d2)))))))) (q (q (q (q (q (q (q (w 0x4401480b505a2 0x20e4148871a816b 0x17e433187b31106 0xa3c3d6847d0caa) (w 0x4405a865707d2 0xb1401340118052 0x158c23783bf0782 0x172013c3fd0836)) (q (w 0x8400e800905c6 0x6bc09083c504f6 0x119423685d302e6 0xe7c1d0875f107a) (w 0x79c1ae835706c2 0x106c053824d08ee 0x9c24c83fd090e 0x181444f80b58832))) (q (q (w 0x20e4147841b0832 0x4420d84190c0a 0xfcc31e40118052 0x56e147838908ee) (w 0x138c45a876f0c95 0xc640e880a70a6e 0x79c2ca826f0102 0x18ac18f815b0c72)) (q (w 0x18ec05a831e82b7 0xa3c008862b02b6 0x14f430440118052 0xfa43ca874f05ce) (w 0xfb41e6402984de 0x1adc05785b0816b 0x1564057851a82b7 0x6be0048013001e)))) (q (q (q (w 0xd1c0d284b904ad 0x12e440f42c58e9a 0x2bc35985e1034a 0x1c6439042c5858a) (w 0x1ab40578768868b 0x5640158048873f 0x2bc2d6402b8f9e 0x4941fb40498d66)) (q (w 0x16b40f38678879b 0x1b6422385ca88c3 0xbcc2ae869e88f3 0x6941f383f904fe) (w 0x1bd435b86d309ce 0x128420b846f0912 0x3dc39a44998946 0x12ee37a84e702b6))) (q (q (w 0xf9c39a838f0c45 0x8b4285438f8972 0x3dc2d8422d84b2 0x139c275873503ce) (w 0xe3c37144bd8dea 0x122424e8701082e 0x13fc2b083cd097a 0x115a1c7c1250392)) (q (w 0x32c06244bd8aba 0x1fdc3b38385019a 0x16c42418878818b 0x32e25084890dce) (w 0x1d2414481db07a9 0x19c427c83f9088a 0xfdc09286ad0dbe 0x3361a5835b06c6))))) (q (q (q (q (w 0x19e20edc4470db1 0x86c31086f508f2 0x122425d86d287ab 0xf9c1db8417093a) (w 0x7fc27f853507aa 0xfde0928499038e 0x11e6250821b08f1 0x184c36f86710912)) (q (w 0xe3a066c0cd07ee 0x12241a584a103fe 0x210436586e7079a 0x120424280a7019a) (w 0x13bc01540cd88fa 0xe0439582c50a1a 0x1d243b3821f06ce 0x114403a8085088a))) (q (q (w 0x49425c81a50102 0xd8c0d7402b87ce 0x10dc0e141af86b6 0x128424e81ff082e) (w 0xf9c244802b035e 0x2041cf815b024a 0x6be134889e8057 0x20423083450056)) (q (w 0x1214240847d019a 0x962015c0a70022 0x69425c820501e2 0x201c36d86c90b8e) (w 0x1732066c5370a26 0x1632134c6cf0efe 0x1cd42e080f7015e 0x171a162c4b90efe)))) (q (q (q (w 0xeda1c7c6c90efe 0x1b4c29a84890a4e 0x7fc0e482c509fe 0xe3c092849907ce) (w 0x33418b834b04d2 0xac008847d014e 0x17241a986ca84d3 0x29c06683170902)) (q (w 0x336015801104d2 0x2bc134c1e7113d 0xe3e3af85c1058b 0xae01580cd0106) (w 0x1dac10d844707c5 0x1db430386b70e36 0x7fc38040cd86c2 0x1bd437184890e36))) (q (q (w 0x140429685e8873f 0x71c20586e702d2 0x4942428481113e 0x33442080a7019a) (w 0x1272066c02b08fa 0x1224102844f1016 0x1adc2e083e7024a 0x29c3b686b30d5a)) (q (w 0x11343fb43e38712 0x20f410f82a707ef 0x122438d81c10c06 0x1724373820501da) (w 0x6940928481049a 0x29c1e6834b073e 0x79c2d8440b87c6 0x1c0409d84890cfa)))))) (q (q (q (q (q (w 0x13fc3f487cf035e 0x102c06581ff0392 0x4941e6834b073e 0xf8c42080a707c6) (w 0xac00880cd08fa 0x12743c086028197 0x1684244810b019b 0x6be1b0876d02b6)) (q (w 0x122408582fb0c05 0xd8435786e70b52 0x1c6400881af0902 0xac1c480cb0102) (w 0x6be23f866a8057 0x2043b685a103ce 0xe7e2a7851685f7 0x20c1c7847d0055))) (q (q (w 0xd9c43d402b8196 0xd6c1b18557069e 0x17d424484790696 0x165414380f70c96) (w 0x29c25c824d015e 0x32e31a86430c7a 0xd9c1b882c90bad 0x32c44685b6850f)) (q (w 0x1db431e40cb814e 0x73e08181ce871f 0x18d4065838f0c71 0x20416285948197) (w 0x4401586350196 0x1740c781b08057 0x3cc3d440cb80ca 0x20d42e9418f8082)))) (q (q (q (w 0xe3e2b584250586 0xb241bf83810a7d 0xd2c1ea84a087c7 0x212c26686e30b9a) (w 0xf8c2f680950902 0x7d407b8485071e 0x85419c86cf0b5a 0x1bd42008489090e)) (q (w 0xf8e053824d0d66 0x5b416781830e71 0x122c2468427040e 0x80c10084a10946) (w 0x1a94377822d03fe 0x142a205c3b10c52 0x8b412c82610d32 0x102c24484a103fe))) (q (q (w 0xec40538099011e 0x128413987b4845b 0x136c0ff873d0e46 0x15ac11680a50792) (w 0xf22139c0a70802 0x12740ff8425045a 0x9cc35b84890942 0x134c0eb834b06a2)) (q (w 0x1e5a139c0a701ee 0x23c27185430732 0x133429b87230132 0x123442d440b862e) (w 0x12842518183086f 0x8b41e481ff09f6 0xd2c1a8856b098a 0x18a435286ef0816))))) (q (q (q (q (w 0x12e407b84d3034a 0x102a116c36d014e 0x17542f586cd0696 0x7d412182450bbe) (w 0x100411684890d3a 0xd9c07b80a1049a 0x69425c827306e2 0x1214207422d814e)) (q (w 0xdc411686b70bc2 0x12e40d2827306ce 0x56c259422d814e 0xd1c095858c8487) (w 0x1004243833901e2 0x9ce24085a88257 0x172c1a3c6d9088e 0xd4c25086270b1a))) (q (q (w 0x7d409585570696 0xe3c24383390b26 0x93420082430912 0xf8c11680a70972) (w 0x4ae1f1822d0c3e 0x121c19c84f703e9 0x29c12684010486 0x1cca207c37106ce)) (q (w 0x223421385c10b96 0x178434e82470d16 0xdc420786070d6e 0x29c116812b06ce) (w 0x854369412b87c6 0xf8e3f582c8845b 0x29c12681d103e9 0x18bc250440f8142)))) (q (q (q (w 0x133439e834b089b 0x22d404a80e709b6 0x8541f185e5089f 0x8b424481f5071e) (w 0x284053824d0802 0xe74244844e845b 0x103c11686ab0d6e 0x1004243422d814e)) (q (w 0x4ac11687190c3e 0x1d22095c02b0022 0x127c3ee84270cba 0x8b62c984890942) (w 0x8b42e5821b068d 0xce43af85930dd2 0x19aa116c401090e 0x8b611685a103ce))) (q (q (w 0x12721a3c4010d0d 0x8b21cec42506c6 0x2041218081090a 0xd3a095c12b0056) (w 0x1a743a485d706fe 0x189c0ff865d112a 0x12242fa834b0942 0x75a116c081014e)) (q (w 0x12e41c7822d050e 0x37c31c8081063e 0x10042448487042a 0x4ac31a86430c8e) (w 0x11f401580a70022 0x197445387748057 0x16e40bf82ab0b96 0xd4c38a86030942))))))) (q (q (q (q (q (w 0x12042ab86590696 0xe2433184890bf2 0x29c07b865f0972 0xdc416485d881bf) (w 0x165c06f812b86ce 0x37e436866303ce 0xe541cb813502c9 0x13742a480a50732)) (q (w 0x12820b2c50d0a22 0x1a743a4808d0ada 0xb7c12c821f03fe 0x5920ebc0f70912) (w 0x7d407b81d70256 0x100424387050b2e 0x194412684b901be 0x197c0d2864d0cb6))) (q (q (w 0xac31586630022 0xcd40e740df814e 0x19543b688388257 0xac32880df02cb) (w 0xe54188883a81bf 0x144439182370a92 0x122407b81d70a16 0x165a0e7c0a70972)) (q (w 0x19441f381cf058a 0x73e32f80a7034a 0x4d4116c03b0151 0xd3417486a30982) (w 0x15241048395072e 0x1fc286851109ba 0x1c142cb80f703ae 0x73c32b8401090e)))) (q (q (q (w 0x694326865b0ca2 0x1fe32f80a70972 0x194424d80af1071 0xdc42ec82c9014e) (w 0x198c06f807f06ce 0x59401580110c56 0xae23e802b0ca2 0x19e203fc4810dc5)) (q (w 0xa3c1f78477090a 0x1b6c03f80df8712 0x20741394165867e 0xe24147833b0b4e) (w 0x18bc3a88710839f 0x159c2ae85030e46 0xd2c3bd850083af 0x105c399849d0c5e))) (q (q (w 0x1b7c24481d708be 0xbb40d283eb067e 0x92a0ebc0a70972 0x9ac0a982378006) (w 0x204c2ae87230632 0xeb426484770862 0xe2414781d707de 0x29c25c82ed07d6)) (q (w 0x1b9c244844c83af 0x1c8c38884810696 0x90e2b3855d0a06 0x91c12a80eb0bd1) (w 0x1fdc0ff85cb043e 0x1b9c2e486170e66 0x117420b84310902 0x15c0eb824308be))))) (q (q (q (q (w 0xfac17684b9034a 0x57a0b2c0a702ca 0x74c0ff83d503a2 0x1fc37a80df0db6) (w 0x4fa03fc0830b9a 0x5640c2803d0182 0xa427985650f9e 0x1b7c3778125090a)) (q (w 0x2042288075010a 0x69425c82ed07d6 0x10344524029814e 0x157429e82e70722) (w 0x7fc2cf851d0a86 0x204228826f03a6 0x69425c82ed07d6 0x229c2e540c1814e))) (q (q (w 0xd2c2f384fd01bf 0xe5c1c883a901ba 0x143c3fb413f8c26 0x57e20b84310e66) (w 0x144c2b0845f08ba 0x171c09f854d0a8e 0x20c03580290182 0x69425c82ed07d6)) (q (w 0x19d209fc3c7014e 0xb9c08984f1090a 0x15241c883110a7a 0x204c2af85650ec6) (w 0xfbc26484770862 0x11441c4828f027e 0x12e417683eb0102 0x30436a4113814e)))) (q (q (q (w 0x73a060c1130966 0x44c06083b104d2 0x1fe0b2808100fe 0x74c39984270db5) (w 0x223434585cd0436 0x1bd42f6869d048e 0xdc41b380a70c42 0x3ec05680d08183)) (q (w 0xfbc264833b08ee 0x1b7c2e88619103a 0xe3438840ad8712 0x1574289872304ae) (w 0x10c410f88130ace 0x2b4068c7670d3a 0xd9c147824d067e 0xbb402b81a507d6))) (w 0x3ee05380c10972 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,310374907631947240924395466014091417723028),(4,119860593524869),(7,119860593524871),(8,9335137967774550917207),(9,119860593524883),(10,981897982155915292),(12,144295676217191733985947020031278618763289),(15,98967322140813),(19,1139543212245450940),(20,23204159847254154215305246391679479840892957040661),(21,9334863241594842832968),(24,113263121064073),(34,812122821762932697843544432657),(36,1080990911678709784),(43,38689205287875585652465693),(44,8412530502476195242009),(45,1013429776952729733),(51,761166617048178753),(54,15435743287),(56,1531274456746631187),(57,15237249312708716838931),(59,84628054144112147782762501),(63,2821370968597405590293423641505768712838750249),(67,711616023815725079),(69,983009019246889179402557710361),(70,140204712763580),(72,99139185693987378546917384),(73,1144046262788169902),(75,123159866572825),(81,26598876928343399387545608),(83,139094127206464),(86,42207857216464706890541272805948514332),(87,15503794329),(88,15385039469419541471257),(89,32946918338680239438708780),(90,1085497268072390820),(92,8191196642473344655502),(93,139102919237789),(96,344405634719724210449989018925052071419945),(97,58492684761830381863098606585945554976),(98,42374274404601083984714829197982466188),(99,72846562344937563495145669),(101,4868293345967529398097962876371080),(102,626473226597592433227825086624),(103,1878041181351747609),(104,1563334789039062550849822130007347294193934342912917970964),(105,68010268423848631332905102),(106,5771886646),(108,67102393539577835217404049),(109,2292130184724220264900957787332628),(111,77078356093369335564984477),(113,631425891235246141933780926485),(122,2576145823432560149663351872585745),(125,2821370977070382130417781998282429496769716244),(128,2064439),(132,2064566),(138,140203907670242),(139,76775681939149551442460846),(140,810742502202318980),(145,11363487112520941248532),(147,77078356093389130800758808),(148,1603411766451937316),(149,631424986754742961525400789145),(153,1144046262788087982),(154,15089828501747556081668),(155,12885426231),(158,89464348038143194538647559),(160,1085494517078286505),(161,8781695141208057766014),(165,819750800968704134),(166,1035923583082487942),(168,77078356138428423663485090),(169,626467786025566774630070681732),(170,247610980104290664207699984388),(173,1144041307401420824),(174,1035925232752582793),(175,792358703498272831624874303536),(180,1148557008301383839),(181,596758434119231254397359390888),(182,102266259734690),(188,584377824689863841435209760933),(189,77078356084380279527194783),(195,262474118261451783078127394822),(199,2109588495873503591855074194915345),(200,8560329707621518287023),(206,1148548762434330850),(208,14905446628855839596585),(211,316946806196354540473571155985),(215,109963377631304),(221,75566202600093828680941714),(224,160950945671151468505186172948),(233,631425891530065249154420351017),(234,4685968444011913281567),(236,6715326459403781218327),(237,77078356093366037902622882),(253,1139548160853319900),(259,1144034165945630846),(260,106390195001530327132381216),(261,9408979015304142626978),(264,131404995559591),(265,72846562326914917574697136),(266,15369773257),(267,2292179711696774792755624393572369),(270,8892375605649040023718),(272,9335137996364538290321),(273,14610298723676822274079),(275,1878056576125435977),(278,84628054184646193696653319),(280,4685909879624235917343),(281,981897982156275784),(282,1265544484197007380),(283,591805464999363105426890883205),(284,1148555358832697503),(285,860288145685758111),(287,77078356138428423327727775),(293,591805464999363105426890883206),(302,89464680084053315413131272),(305,125357748953220),(306,896305396087570564),(307,14631461010),(308,15436292183),(310,2150165701131214266715997141704722),(312,574473094674898860917516460167),(313,126454038454296),(317,112163609419908),(318,1144046262788145326),(319,1878056573507805204),(321,9335097462319832735945),(326,113263121064070),(328,347130055983356630603047290637978786406468),(330,6752319048186298007582),(331,2109588500407897874208609993408520),(332,8560320698774472663204),(334,154485410668564),(335,596758434008537274207947882664),(338,15053020595190753755202),(340,923326993851793540),(342,932334193106534532),(344,93091014645392451370721300),(345,986377388634980484),(346,5608377704740800397336),(347,119860593524899),(356,1148557008100057247),(360,125356540198999),(363,1013430876934627488),(364,9335065929974206136480),(366,8892402627796626956433),(367,96718788372538105765691417),(371,812120101421584155593287475268),(377,1071984270166999137),(381,8523409141793791844373),(390,1080994217999302828),(397,316941969902780275446457303060),(399,100066833129512),(415,3726638659792269549588),(418,1008862398067048472),(419,8449514114849407664296),(423,981897982156013608),(426,1139548160047939789),(441,76472749264718430600953910),(449,125733008043305150622335008),(451,5152358512554121880115829651734681),(457,8301719449585515216920),(460,10330573020586693566469),(462,1139548160047816861),(463,2596428236965737314760591808004132),(468,871548476862200096563560718367),(471,1135039063399170220),(476,26599578071271179785838617),(477,1148557008301424797),(484,2596366326361586435410575623372820),(485,8523404687681248616600),(486,3726656682437116239892),(507,77078356133924275152732334),(514,77077323039681759478480920),(517,11693273235046782716820495956957723497703328129044),(520,981897982156128310),(521,1022421581300023446),(522,8560329705973257527431),(524,9335137994716076212392),(527,626473528865958842727098843298),(528,103064173041854030400356360),(534,13503584176538181550126),(535,99136086609449551411879961),(539,9335183035111000359074),(552,548888),(560,131948911968280),(564,42374031015688258422132834364802130093),(568,693306871537807974485215879188),(570,70126147096801536703266948),(571,127558382846135),(586,1144052860663316666),(594,129757876101316),(595,911162558709727164257830248496),(597,1148550411634647238),(601,139653412798551),(606,125733008115371542095659056),(607,16912146496),(609,9335097462319832473764),(611,1842008532686258180),(612,130857387728993),(613,1148555905367113890),(614,3394597243923630047252),(615,176477790994452),(616,12544240887017348079636),(617,38689205305894383684681748),(618,3514649),(619,76472970373431441928667166),(622,3449113),(624,1139548159376588957),(625,3547417),(626,3514653),(628,262470492037462823644113813510),(631,3449129),(634,3547433),(637,14905446628856040955950),(638,626470203840285489743847989396),(641,3547445),(642,819740904289386517),(643,9335043396581295685780),(644,316932297389270077608584019990),(649,3547457),(650,2924825),(652,2150183033198643116711202311913476),(655,111527244178577625526616072),(656,3481929),(657,1044962122512515238),(660,14610298737421724516418),(661,138548264091780),(663,127008962560166),(664,316940458597828211881936158740),(666,3481957),(668,98966247776308),(669,734156016010969188),(670,812120101089538250969568321543),(671,1080983771162443888),(672,187470289600537),(676,3514721),(677,80273342496854),(680,138553096519884),(683,38689205319407381657157652),(684,981897982155882520),(688,3481969),(689,1139548160853319868),(692,1008926177124515936),(695,1387164214124421140),(696,1126024166489415858),(697,1387164214594281513),(698,9335137999664684048585),(704,900799093062967305),(706,1148557008704356527),(707,1080943079768596521),(711,1085497268072390852),(712,9335137999111840972962),(718,3394597259318671998996),(719,1878056573977665577),(725,139648177987608),(735,1148541615004549255),(741,1139514621251829917),(761,5838995480),(765,40047699407087916004405884348144017558),(767,121509458256037),(768,109963377303624),(769,9335178533160573698252),(774,84628054391824420939399176),(776,9335079445721964462180),(782,77078356052838589796892830),(785,911162558709718157057434591273),(787,9335178533160036696237),(793,1144039663100477509),(798,126455112196136),(800,76171182117838041390874820),(807,106389641527147772022104089),(814,1148522920622260386),(819,1491011),(820,812122821762973238486863740936),(827,1139514621721690274),(831,27808540784355812424450056),(837,9408839372378203242655),(838,70124781907126896103784520),(840,13134568225872583925796),(841,1126026915805282482),(843,21269940112270350741253668589684523040),(846,140204712902846),(849,123314603042287727034376258),(851,96718788444595699669344288),(856,1013430876330582176),(864,76473782548131927001776290),(870,9335178522162974015650),(876,9408979019151762096290),(880,123157516910679),(884,819754098428919829),(886,819739251666649142),(888,1049438775446929462),(892,11401155247295816867876),(893,10367493556174091501590),(894,232759326963731751916120752136),(895,127008961519655),(897,100065759518744),(899,1387144422915022868),(900,1531279404549349396),(901,1071984270166614182),(902,10330568524683647590420),(903,140204713017564),(904,1531274456679915540),(905,15436374103),(906,1062970470419120180),(909,140204712886460),(910,1148555359033942175),(911,15503917257),(912,1008925070632681544),(913,3416405),(915,1049422282772512792),(916,84628386437726844896854036),(918,2629941),(919,11400380605617169367072),(920,163281033789460),(921,140204713017532),(922,2596428234244067602451461721817108),(923,1139543212245614780),(925,1139548159443640477),(926,3416373),(927,1139543210634739869),(928,3023129),(929,187471095046173),(931,396354154161012756),(932,140204712779966),(933,8781695141208258961583),(934,1080962876816883733),(935,3514709),(937,9408924967160610390178),(938,1139548159779184797),(939,102767107193236857987432468),(940,140203706310846),(941,3624304664),(942,31435797822528365793714184),(943,98966516727829),(944,2596405940442917354560615908376584),(945,3449161),(946,66797874337091978355015700),(947,140204713033950),(949,9408979012004332454045),(950,15503990985),(951,9408852879870630625310),(953,9335097462319832735908),(955,13134550210372348321833),(956,1126024165750956215),(958,89464680070535919931039782),(959,1531277205525930013),(961,76472860120867245636517928),(962,100065759387672),(963,911162559226249511320073068592),(964,38688024583653881635143705),(965,27808540725809017671327764),(966,1085498367650955437),(967,100067437764742),(969,2629913),(970,3514697),(972,139102986404027),(974,887308094182588581),(975,1531279404817907785),(977,96718788507646094452449305),(978,62871780364728738858016908),(979,229254349127700),(980,2109588490735310581555671108583432),(981,4503148070659668846165739286274198),(983,1026930678417629238),(984,2292152472179321693110489315483668),(985,1148557009375469775),(988,1044961022799282245),(989,1044961022798503973),(990,1080989261941514281),(991,106692426456441132325404720),(992,21269940112270350741253668589885849632),(993,254448167070265264233288025384440151053193739195924533),(994,1531277204183556121),(995,119860593524822),(997,11400484171913575432200),(998,626473226634503924777362038946),(999,89464680070542517336350758),(1000,2924841),(1001,33234391738859704193313301987605028884),(1002,102767254987942251570331668),(1003,187470759501844),(1005,2793753),(1008,16912924759),(1009,16912916567),(1010,9335178522162302927010),(1011,8560329705973391605894),(1012,3481897),(1014,1148550411634589793),(1015,15385733114479583625284),(1016,139650191573079),(1017,17047142487),(1018,17046356023),(1019,140204713033918),(1020,70126220951332925597876358),(1021,38689205319405180285091869),(1022,1135039056150536257),(1023,1135039060378656865),(1024,9408965509455546138830),(1025,119310434631777),(1026,1148555360108077278),(1030,1148550410023714975),(1032,9335183037310225391812),(1033,911162558709727164256689332265),(1035,1148557008301318303),(1036,16175005897),(1037,16175128792),(1038,15504023768),(1040,9408852908468805558429),(1041,8707908163813707849909),(1042,1026913079789002789),(1043,139104060407987),(1044,3726638659792739409940),(1045,229252201357332),(1046,1148557009375502524),(1047,77078356057349886139875382),(1048,9408979020804116619421),(1049,9408924972659309617328),(1051,871548476862218111512295497753),(1052,126455917502516),(1054,864795044384989340),(1056,15436906596),(1057,3210026233041367834649),(1058,1144046262788145329),(1059,9408924972660920205478),(1060,3023169),(1061,3579064683011458121748),(1062,3246933215492914184200),(1063,1013431426018943123),(1064,1603338648727134244),(1065,84628054184646193696636945),(1066,9335097462319832539309),(1067,27808540770843364274913300),(1068,1148557009375518910),(1071,9408979020254293754028),(1072,1139548159779242141),(1073,89464348029142593159110664),(1074,1071984270166999175),(1075,13614273622888241561632),(1076,71335183677961894102401192),(1077,1013429226996031622),(1078,100067638435892),(1079,89464347903039054343864345),(1080,792320313167186490822284804117),(1081,623994323909329235074046558340),(1082,1148557008100360354),(1084,139648245415990),(1085,1148557008704356559),(1089,9335065932723052249140),(1090,2150158273491163044391430960373764),(1091,8855450553817697746972),(1093,11400484171913575448596),(1095,9224412494277410963602),(1096,1135007722082852996),(1097,6752310067929776644246),(1098,217903743449150521265818378260),(1099,8892393620597171101872),(1100,84628054292732034997731348),(1101,17047715927),(1102,16912818263),(1103,15436529751),(1104,16912818230),(1105,84628054292730935486087176),(1106,262472608211071987804453117958),(1107,1148557008703971487),(1108,8117288054694178029629),(1114,84628054391829918900232212),(1115,77078356088885528555733022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93401483b10159 0x12e41768057051e 0x3ec1e380a70182 0x17ac213868a8053) (w 0xf4274861b0dae 0x1e7c189873302b2 0x9441c681ff037e 0x144c27a872304ae)) (q (w 0x2b640985670aba 0x1a742188447043e 0x1d422880290ece 0xdb41b380fb0102) (w 0xbb41f5837106d2 0x29c06081a50972 0x3ee07b87b08053 0x44e2d8848510f1))) (q (q (w 0x29c373828501f6 0xbb41f5836701a2 0x34605381a50972 0x2b2089c0810225) (w 0x1a74218821f0332 0x1d422881130ece 0x69401480d10102 0x3041f582ed0972)) (q (w 0xd9c1b6836906e2 0x1282014c0a700fe 0xea41a585d701be 0x1fe24485f50722) (w 0xbb41f2826f0f85 0x15143b185430e46 0xd3c2e584e0815b 0x13241ce8445088e)))) (q (q (q (w 0x18fc03f80ad0c76 0x16dc24486310bea 0x29c25c82ed00ae 0xb2418f40578c7a) (w 0x15c1b383710bae 0xa601486430c8e 0x173445a82050539 0x111c0b4876b0bda)) (q (w 0xcdc0ce85ad03ea 0x1b6c40e83ef075a 0x1884053824d067e 0x1fe160860280af) (w 0xd84085881d0199 0x20c3a685cd066e 0x1bd4367848900ae 0x11243a540578052))) (q (q (w 0x1094213820702da 0x1284251848b091a 0x18a41b085cb0c52 0xa0428f8458815b) (w 0x21a42978431082e 0xfbc0b081450e96 0x1ee406740c1875a 0x2ac3d484db0242)) (q (w 0x11c0d283eb01da 0x37e086806281a3 0xb9417780310b16 0x30429784490336) (w 0x2b40a2874b0322 0x7d402380d10ba2 0xfbc1d683370b62 0x93419f86df103a))))) (q (q (q (q (w 0x29c0d283eb051e 0x1474022858a815b 0x7fc103859f05fe 0x13f436f86330916) (w 0xb5c40e83870756 0x174419b83610216 0x1ac04080830b62 0xa414786d3015a)) (q (w 0xb42022c05707d6 0x1dac0b084470db2 0x1cc13640ad8c26 0x136426680a30dfa) (w 0x38402388b5012a 0x7440f384d70b4e 0xcfc36b869b014e 0x1b2405685c705a2))) (q (q (w 0x9ec23a4073867e 0xfbc08e80070d26 0x172c2708568800f 0x12241ce80070ed6) (w 0xeb40ce8447088a 0x11dc370400787de 0x1ea2051c3ef051e 0x254073884d0f76)) (q (w 0xfac2d9858d008e 0xd542ac40ad834a 0x34409383750736 0xcdc0fa8169015a) (w 0x67422280070146 0x1cc40e83ef075a 0x1224053828f049a 0x111c36c86e080e7)))) (q (q (q (w 0x183c0e985cb0436 0x76c07140a38d92 0xeaa060c1e70b26 0x1ba2071c3370216) (w 0x3040718113890a 0x1274301821b0582 0x1224051836110c2 0x12142dd40a38102)) (q (w 0x28c060c75f03ce 0xcdc2e2413f8106 0x207400381658ebe 0xa3c0398083027e) (w 0x1ce02280570052 0x1b2430986110d99 0xd5c1ae8014827f 0x28c2e285b50d9a))) (q (q (w 0x122409f833f0106 0xd2c3a18710802b 0x28e30785c50d9a 0x49c0b480d10159) (w 0x934051833703ea 0x111c34e8489014e 0x1c1d6881d0ece 0x592051c3ef051e)) (q (w 0x207400380a30106 0x1a742228447002a 0x11403983670ece 0x56014828f00ae) (w 0x172c25084370945 0x15e00a84b2808b 0x17a2039c4810d95 0x205c13988950902)))))) (q (q (q (q (q (w 0x7fc05387130ed6 0x6ea051c48910c2 0xef41ba801304ce 0x121c41082d70c3a) (w 0x127419b81e70216 0xe74430820f06c2 0x210405180ad8912 0x29c19f824d00e6)) (q (w 0x19cc44a88b68147 0x16a42e48485040a 0x1d241fb40d1814e 0x34624080d0824f) (w 0x34209fc34b0d99 0x28e051807304d2 0x34634e87490809 0x121a0b2c08104e5))) (q (q (w 0x59419b80ad0812 0x29c147824d00e6 0x28c04180c10146 0x56014801500ae) (w 0x58422386d9063d 0x4fa02bc5f50ed6 0xd9c266869d0b0a 0x3b43b78019012a)) (q (w 0x12242fa863f1086 0x29c31c80570b6e 0x2074414863a8033 0x81400c8595066e) (w 0x18e405380570b6e 0x5432380290c7a 0x15e03f849c8033 0x42c1b080ad0199)))) (q (q (q (w 0x20c2ca85b7066e 0x18e424480190102 0x93401480150c8e 0x5144494015814e) (w 0xa613d81528033 0x188a00ac47d0029 0x144c2b0881302be 0x1ce0d285370a66)) (q (w 0x1d6a051c3b10ead 0x33605080c1890a 0x42e1c4881d0676 0xfac14780730eae) (w 0x20e405384b905da 0x22d414a413f8cc6 0x138c06080a70fa6 0x28e14780a30a6e))) (q (q (w 0x1a7429785bf0519 0x1c543668139084a 0x111c076888301b6 0xcdc0ce8597088a) (w 0x20741f783ad0b72 0x20e40518657000e 0x17e4147813f0caa 0x18ac053865f034a)) (q (w 0xac00a86630912 0x111c06240078022 0xa9c15582cb0b96 0x1c5425086030b72) (w 0x195c3cf834b06a6 0x17e414780730216 0xe24331848907d6 0x197c41c84b905da))))) (q (q (q (q (w 0x1b6443640a3814e 0x1d7c3b58161088e 0x195441c80cd0bf2 0x198c003806b0146) (w 0xac00880150c56 0x461b08044800f 0x99a003c47d000d 0x7f400ac0690692)) (q (w 0x572022c1b70ef2 0xfd410e40698316 0x3061ee87768147 0x552062c32b106d) (w 0xca417340cd84c2 0x4fe13085188217 0x85a058c3310161 0xf641cf40f981f2))) (q (q (w 0x57619184d282ab 0x1a0afc40b0aad 0x9c43c7416583c2 0xbd414488330146) (w 0xcec08f823f070a 0xfcc2438115100a 0x1332051c08d0912 0x124367809b01ee)) (q (w 0x1cec1a580a30cf2 0x29c10c88610176 0x28a0c2c1ed0912 0x122440284a10682) (w 0x63410988468147 0x47c05186770326 0x10e408a88590676 0x28e0f683f3090e)))) (q (q (q (w 0x1b3c2e6809b1095 0x28c33c80490317 0x1db43004049830a 0x57a024c049030b) (w 0x12140afc6670cea 0x64605384b901ee 0x1e120cdc3810ecd 0x1cec1a586e10322)) (q (w 0x1c320ddc1ed0912 0x3dc16f815f0f26 0x14c20afc4b9034a 0x12e40af858d01e2) (w 0x26c42b415f834a 0x57c33785c50b4a 0xd941a0869d043e 0x29c04684a10696))) (q (q (w 0x229c33b415f8912 0x25404d85db0bfa 0x1e140ff80f70792 0x1b840dfc0a70972) (w 0x6940f681bb02be 0x161436641bb814e 0x6140dd41cf8d3a 0x14fa024c7f10092)) (q (w 0x23425081b30ae2 0xf1c29d867702da 0x1fe20c2c1150912 0x4c00482b704ca) (w 0xeb405d839d001e 0x6cc2b884108377 0x19dc0b6808d0942 0x5b20e9c4890bfa))))))) (q (q (q (q (q (q (w 0x1a74349811d03f2 0x12841b283410686 0x6742238489011a 0x19da08ec3ef075a) (w 0x215408e81bf0c1e 0xeb40ce844703da 0xd5c119411d87de 0x181c33b871b011a)) (q (w 0x6940dd811d0eda 0x6742228447030a 0xeb442a87f10912 0x29c02483b107de) (w 0x11c3064049863e 0x11c07b867e823b 0x1b6c2d686cf04de 0xcec1a5848707e6))) (q (q (w 0x61614787550e76 0xfcc33c818b0b59 0x20ba0c5c33b090e 0xdcc1f487b30522) (w 0x17f433887af0cf2 0x12141c4828f078e 0xa3c05381850316 0x19ba0c2c1ed0912)) (q (w 0x136a0c5c75b0322 0x64408e86c9044e 0xbb425c8072823b 0x4742d382b509a2) (w 0x1d5439d834b0316 0x12240de80a7017a 0xee2039c18507d6 0x1b242e285a504de)))) (q (q (q (w 0x6940af81bf0cde 0x76442640bd814e 0x16641b9804706fa 0x12141c4828f0f5e) (w 0x6141e38073017a 0x12140e9407383da 0x21540ce8445088e 0x1fc403983ef075a)) (q (w 0x1d5431c40738092 0x26c1dc87290b6e 0x7b42ca40bd814e 0x1c2429b84e3017a) (w 0x1e0a05ec48904de 0xcec33b871b011a 0x6740f68445088e 0x18ec1f783ad103a))) (q (q (w 0x18b432385f5017a 0x594024828f00e6 0x87c16f4049800e 0x59444f40738a22) (w 0x1c22024c47d0092 0x19d403340bd8842 0x121402480a703ca 0x128c24685908093)) (q (w 0x11aa033c5cb0942 0x2aa08ec2f50886 0x1f3a021c0f30086 0x4ec36781250e62) (w 0xd1c33784030d92 0x19542d281e70d1a 0x93431c86ab068a 0x127437c81c882bf))))) (q (q (q (q (w 0x4941dd836103fe 0x20f404641658912 0x70410f812701a2 0x5942c6820501c2) (w 0x16a42308393034a 0x121c3b681d10806 0x16c42d081f5024a 0xc9419085390b2a)) (q (w 0x1a32068c24d064e 0x20ba0c2c323064a 0x1a743a48127107a 0x81407081c1043e) (w 0x4ac2dd81a50bb6 0x122409281650cf2 0x1924376876d0806 0x934316866b0cfa))) (q (q (w 0x79c0c2848503ce 0x346126832501a2 0x1a32095c727090d 0x1bc20b2c1e7049a) (w 0x4ac0f38165090a 0xc94190815f01a2 0x11f40248323064e 0x57e0ff886081a3)) (q (w 0x5962d281f10d09 0x166c2d481e30e05 0x19920c2c049064e 0x7c4344418b83e2) (w 0x6140f3818b0906 0x3440b2876d01a2 0x59602483270646 0x59434081f10b41)))) (q (q (q (w 0x3440248327064a 0x16843b6827281a3 0xc8c2d2832502cb 0x7b4024c049064e) (w 0x7cc02440d181a2 0xb0c24e404981a2 0x8ec06c87aa81a3 0xa3c0f0802a81b3)) (q (w 0xbe01782a08057 0x1b4a0c2c47d0cf9 0xac3f9418b88fa 0xc9c19185a48057) (w 0x227a015c02b0323 0x153432741bb9036 0x2a414b84e30622 0x1bd41f5804705da))) (q (q (w 0x26c23e86470d6e 0x29c07b81bb030a 0xcec0f081910b56 0x64401580070316) (w 0x7b4003402b8092 0xc8c0c5402b8056 0xc94355402b8056 0x28c44f418b8646)) (q (w 0x1ec2da40a383c2 0x3f43d241bb8b26 0x1d24172857d0492 0x6941f387c101f2) (w 0x19e420880f70972 0x6040f085990ce2 0x105c0b0816302ee 0x1ccc046885f0696)))))) (q (q (q (q (q (w 0x122410c80bb0e76 0x78428240f9849a 0x29c051848501f2 0x110406340a38646) (w 0x6ec36083c50676 0x20c410681cd090e 0x122420d856307fa 0x176c1b3817a818f)) (q (w 0x14442a480c5072a 0x6943a4821f04ae 0x17f433c84110972 0x1cec1a5839d0176) (w 0x7842cc80f70912 0x1c05380490a0a 0x31c0f084850646 0xc8c00380490146))) (q (q (w 0xc8c00381ed0056 0x1c0f0831e8057 0x12c2015c02b0646 0x119c1b2818d0682) (w 0x7ec20d83ff0f9a 0x158c33b84411062 0x78437040a38912 0x672053c0070056)) (q (w 0x3161d683ef088a 0x4ec06087d10f9d 0x100433786cf0d92 0x79c32a86850806) (w 0x62c0f884870e42 0xc94187819103da 0xac31c80a70642 0x5f4002402b8092)))) (q (q (q (w 0x2ec2518507091a 0x161b087550432 0xe9a053c1e10309 0xbe41d340bb81fe) (w 0x31e10a85a08183 0x29e0038485014d 0x141207cc511049d 0x1d540f681e1090a)) (q (w 0x12400380a70912 0xbec32840078056 0x79c44f876d02b6 0x29e19383250b56) (w 0x4ee32480830b75 0x56e2e080830ca1 0x20e32c80830b91 0x20c0f384830275))) (q (q (w 0x122041c15b015e 0x29e003802b014e 0x594071846300fd 0x121c2448361093a) (w 0x1fc041875e80ff 0xc9c190802b014e 0x1fe0248007064a 0x1fc0f081ed0f09)) (q (w 0x1ada03fc007064e 0x31c0f38215035e 0xac03f8325064e 0x2b40ad4083800e) (w 0x20c095821503e2 0xc9c190802b0092 0x1fc1d88007064a 0x7b41d8812a8057))))) (q (q (q (q (w 0xc9c192807f0056 0x44a003c0070642 0xae003804903ca 0xaa024c33b090d) (w 0x1c0f5800703e6 0x19dc2208464800f 0x122405185630602 0x5e405a402b8836)) (q (w 0x1e640b6407f875a 0x222c0e340838cee 0x1bec05240a3811e 0xf9c13f84bc814f) (w 0x31e2458602815b 0xeb440d841b053d 0x24614080908227 0x1c6a095c7bf072d))) (q (q (w 0x6340b6413b8416 0x59627d81c482b7 0x5de244837d039d 0x5e608d814500cd) (w 0x56204cc0990459 0x1fa4288817b90e2 0x69405484df09aa 0x1acc1f386ac8153)) (q (w 0x8940d041818f7a 0x2a20c2c25904a6 0x5ea054c04707d6 0xe5a0bdc51309ea) (w 0x14942a6842f063a 0x3dc0d280a902f6 0x2a61f5804705da 0x5ee010801d00b9)))) (q (q (q (w 0x62e0d281a90af5 0x6360c585870c85 0x1fa0a8c20b02a1 0x92203fc41b07da) (w 0x66a0b1c16102c6 0x8d40554191887e 0x68610280790337 0x1cdc20c846f1045)) (q (w 0x6a61fe841b03f6 0xb720d7c37910f5 0x67c12b41bb8882 0x5cc0d8419f845e) (w 0x1de01f80768363 0x3ea03cc0790e0d 0x562054c3290152 0x69433486230766))) (q (q (w 0x158429087e905da 0x9643968572837f 0x292078c0f1040a 0x52a0e2c32f0102) (w 0x52e1e883cf006e 0xf6c1da85150085 0x1aec198807b04de 0x1aa42c185a30d7a)) (q (w 0x206c0fd86830b86 0x105c15582af0612 0x10e2458357093a 0x15a0e7c84908b5) (w 0x10c0e9c301042a 0x1c021c48b06ae 0x40c08380ff0746 0x40e1ab83a5020a)))))))) (q (q (q (q (q (q (q (w 0x4341848463090d 0xe8c1d282ab055e 0xc1c12f8042820b 0x10e24583570942) (w 0x11542b385130f45 0x1b1c1ef84b50866 0x207434188010d7a 0xc2418686c30222)) (q (w 0x105c0bf81050086 0x1aa4250849d03fe 0xaac15785e30b46 0xe8c17283a50916) (w 0x74c003810306ae 0x10e1ab83a30916 0xd5c1d1848b03a5 0x206c036866c8207))) (q (q (w 0x43c081830903ce 0xaac15780070086 0x10e1ab83a3074a 0x40e07980e70af1) (w 0x40c2ee80e50afd 0x40e003865281cb 0x1f1a082c27f09b5 0x12a413e4107800e)) (q (w 0xeb41f783ce8223 0x75e003866c83a7 0x18920ecc3ef0785 0x2d20edc60b000e) (w 0x343f340b58836 0x129a006c11f0236 0x1c2208dc4b910ce 0x6943d4411f8102)))) (q (q (q (w 0xcc408f41f981ee 0x214a08fc1250a82 0x1ac414641fb81e6 0xf3c0cb827c83fb) (w 0x1c295419787a6 0xacc15482ad0f8e 0x1f6c384420783b6 0x83e0048206841b)) (q (w 0x28e03781250145 0x5840b8817d022d 0x5f607681a0822f 0x20d0c3ad03b1) (w 0xaf4066406f80de 0xc54038803b008e 0x1d3c03b80ab017e 0x1c603d84d509ca))) (q (q (w 0x1de1d6814303a5 0x4aa05fc423112d 0x1982095c1a501ee 0x6640b641038206) (w 0x76617688128287 0x11b4235817f0285 0x1d64179414383ee 0x84e05b80d682ff)) (q (w 0x74c1e8803703f9 0x7f610a83ef075a 0xf3c1e880370f1d 0x85e2478800806f) (w 0x8601082c704f5 0x56e0fb817302b5 0xc6418b82b90199 0x7de145841482e7))))) (q (q (q (q (w 0x34a06fc2ff01bd 0x1b0a05bc0b706ee 0x168a069c63704ba 0x1c31b421b800e) (w 0x1ad40ec86d0843b 0x46a0ecc6f30c8a 0x59c24a411b81d6 0x17fc05a41338266)) (q (w 0x1da05ac41b0b1e 0x664088407787de 0x10e1ba80428223 0x3620a1c15b0285) (w 0xffc01540d981fa 0x3ee19980fa8057 0x4aa0adc1a3031d 0xfa40df412b8972))) (q (q (w 0x16bc040866082cf 0xd641bb80ba831f 0x66632e87528177 0xf0a0d1c0070d75) (w 0x1ad20dfc3f104f2 0x1af2112c6a9000e 0x7b40814227800e 0x19140f28108845b)) (q (w 0x8be1f488628213 0x3cc1d382ff0b11 0x2074372423381ba 0x8ee22384ca846b) (w 0x1b1411fc1e70fc1 0x91e40c86f28487 0x19ec124c1e10205 0x1b92129c10104a3)))) (q (q (q (w 0x97636282558902 0x123c2a8835f0465 0x39c2f7837d0e3a 0x40433d82430b5e) (w 0x48439187d48467 0x97e05587a909b6 0x97c07682330b9d 0x1bcc34783eb034a)) (q (w 0x19ec08a80c503c6 0x16bc08480470202 0x8ce1d683ef0486 0x2dc42280df0aa1) (w 0x524019803507a2 0x19ec0cb886b0062 0x8cc1d683ef0202 0x16bc129808104ba))) (q (q (w 0xc635a83210486 0x2ec2a8841d02d5 0x4240a78031060e 0x9741d683ef037a) (w 0x77406c403184a6 0xdec21d878d07a2 0x5ec13d403385f2 0xbe402a80330c82)) (q (w 0x173c2f78031054e 0x3cc07680e70b12 0x19ec12185af0c4a 0x9741d683ef0202) (w 0x78c347403181ba 0x71a01ac67b0067 0xc6413581a10242 0x2ac26d873d0e46)))))) (q (q (q (q (q (w 0x40412e80350062 0xc8408486b5008e 0x94c12185af0102 0xc419f86dc8063) (w 0x42419082530102 0xc635a82430b5e 0x40433d811f0491 0x90c2d781090d6a)) (q (w 0x13d411740358dba 0x2ee0f0818e816f 0xd436284810469 0xcd412340318062) (w 0xc9c45a40358062 0x56413f84ec81bf 0x1d1c13582a30072 0x6941f38125064e))) (q (q (w 0x5ae1fc82548293 0x56c2c483030292 0xd4193812507ce 0x42412185af066a) (w 0x40433d80330062 0xf843c340338d8a 0xcc10a86dc806b 0x40433d82490062)) (q (w 0xc4121818e8063 0xc6080867b03c2 0x2641cc808f0199 0x1c8c26e8319038a) (w 0xce191850b0a1a 0x5cc35187230705 0x2641cc808f026a 0x3360ae8323038a)))) (q (q (q (w 0x9ac25284290c81 0x33426d87230632 0x1a9c0ff804502da 0xc8c2ab83510066) (w 0xce07b83ad0762 0x824059838b08b5 0x15842a68123062e 0x137c271873d0e46)) (q (w 0x822066c1a509b6 0x5cc15287230a86 0x2641cc808f026a 0xcc1b680cd038a) (w 0x63c2d780f702ba 0x78412281e70cc2 0x8e434787ff0fc2 0xc8c31286a10dd6))) (q (q (w 0x111c21883b10c8a 0x1b4426484390de6 0x9d425240998062 0x132c24785510852) (w 0xca066c0c50c4a 0x1bac33081f5031e 0x1bcc32286250d42 0x1b443fe824d0b5e)) (q (w 0x4441b387e30062 0x33404c80af0872 0x1b4426484470d6a 0x26625f80c50062) (w 0x71401984d500e5 0x19ec0f08661031e 0x12fc3fe81a5090a 0x1bac2d7809501d2))))) (q (q (q (q (w 0x10e437986250d42 0x132422386b5019a 0x2bc01886d106e2 0xfac35a80990bde) (w 0x1b4426484390de6 0xce1eb86450062 0x1f8421c84690cb9 0x1ad440d843902fe)) (q (w 0x1b741f383e90de6 0xc436886250066 0x226c12a83d70c8a 0x1ce0f385ae8067) (w 0x1fe4153800310e5 0x1c2204cc3ad032e 0x942066c79f114a 0xfcc12a40e9890a))) (q (q (w 0x12ac2b786dc8203 0x136c37b86e50e7a 0x29423e84810502 0xc43688323014e) (w 0x44621c817e8213 0x154417e878d0bf5 0x12b41bf84730922 0x91440686250962)) (q (w 0x123c1bf84ae8247 0x844017814c826b 0x5b40d680be805f 0x162401781df036e) (w 0x4943a3815b04d6 0x52617e86450c4a 0x9d41df802f0825 0xbf40a486dd083a)))) (q (q (q (w 0x48c22081350aa2 0x100c122880d0222 0x2542f7889b0247 0x63c07b81090112) (w 0xc436883230b5e 0x6f4242867b0066 0x79c32284bf01d2 0xb3204ac4850cf6)) (q (w 0x5d426682770696 0x2fc21180891122 0x154407b812305fa 0x4d42d7818f101a) (w 0x1bdc0f382450332 0xd9c1b8836f0bde 0xc8c3128403012a 0x19ec01980310da2))) (q (q (w 0x12fc07481bd090a 0xc411f8048812b 0x1492024c101012a 0x25629e803d016e) (w 0x494299853510a1 0x13ec0c481d8816f 0x13d42cf85650efa 0x42c292851d0f2a)) (q (w 0x25400080b7019a 0x9bc3a3808500ea 0xc8c35086eb051e 0x1b4412687ff0066) (w 0x12437981a50062 0x191436e8125097e 0x2540b586b4812b 0x2a411f85ae812b))))))) (q (q (q (q (q (q (w 0x100437286b5050a 0x1bcc322809507de 0x12fc12680490ffe 0x19ec12480310da2) (w 0x148c36e4095890a 0xa1409c81670dca 0x3ec06d84df0502 0x9343ff83230156)) (q (w 0x25402486f3034a 0xc436884bf01ee 0x16bc05d8645008e 0x19ec0f384850cf6) (w 0x82444240a9890a 0x23c0008164816f 0x10d42a680a70a06 0xba4095839705a6))) (q (q (w 0xc8c35086eb06da 0x1243ff86f30066 0x1b4425f80f7049a 0xec07480810062) (w 0x131a047c645007e 0x28e09f82a50146 0x28c1a882bb0d2d 0x28e040815d0646)) (q (w 0x138c2a180b70389 0x28c18c85370e46 0x1bac01d803f011e 0x69401983230d42) (w 0x57432280a90de6 0x93402487ff0102 0xc436884bf01ee 0xeb412f408f81d2)))) (q (q (q (w 0x23c0fc81250dba 0x1b4419180f70102 0x1bcc0d280330062 0x12fc07480950092) (w 0x19ec03982550c8a 0x1b14019c89d090a 0x23e10680aa80e7 0x1fd204ac0470179)) (q (w 0x2542e182190776 0x7a40f086830cda 0x47c32983210d8a 0x28e14780a10676) (w 0x16435c80050d89 0x194c03583b1029e 0x1603d85c30102 0x1ae16b82d90f8d))) (q (q (w 0x1ee0238331011d 0x3743aa848b00d5 0xd8400280a300f6 0x1b1408f86530432) (w 0x47c0f4865280d7 0x1ec04a868280f7 0x16435c806b0b86 0x194c19883b1000a)) (q (w 0x22c1114005823e 0x14bc04881a080d7 0x55c43781390242 0x157c023876309de) (w 0xbb426484311026 0x77a03dc3eb034a 0xabc10b408f8e16 0xd5c1ae87c68123))))) (q (q (q (q (w 0xdd41bc87c6812b 0xce00380328147 0x1c37940a78d86 0x2ae10d80728153) (w 0x2de35c80070da1 0x120c35e81510fe9 0x78c00381d70c16 0x1b0c05480bb80e6)) (q (w 0x75c33d40a98176 0x2d605a81a88177 0x9ec1e0813110d1 0xa341538641075e) (w 0xf441e78161028e 0x96205ec3ad0296 0x1c06a40bf839e 0x2ec0f180cd8d1e))) (q (q (w 0x1c25c86c281b7 0x3ee08980b481d3 0x3a60f281e101d2 0x3a43fe81150ded) (w 0x2ec1d680db096e 0x67c27d818481b7 0x170c07e85e281d3 0x1ee199807a8203)) (q (w 0x426247830b0d25 0x68421481e50231 0x4240098275094a 0x4e0dc81e1018a) (w 0xbc40fd874108b5 0x1ac2f14109834a 0x144c27180fd05be 0x81410185670b86)))) (q (q (q (w 0x69434a80bf08b6 0xcbc084858301ee 0x22c080406b8102 0x1a54271850300f2) (w 0x1e429b831880f3 0xbac174813f0a52 0x2419e80cb00d6 0x9341c483cb0536)) (q (w 0x3dc34a8017051e 0x20419781090b06 0x7fc02240098862 0x9f405f848d047a) (w 0x51417282f702da 0x160c00483d30542 0x204197881d0212 0x87410d81a501ee))) (q (q (w 0x7c097801b082e 0xec413c81bf094a 0x1c0ed82f30862 0xeb403983ef0506) (w 0x170a004c1e10206 0x18401c80fd02fa 0xafc059401780be 0xbc4084836b0636)) (q (w 0x5c400b858301ea 0x5bc2618121003e 0xb8417180b902da 0x6413e8093059e) (w 0xcbc0ea85e3013a 0x1b1c0d280f70102 0xec410e821b0d2a 0x1c0ed8431075a)))))) (q (q (q (q (q (w 0x4c0dc81e10206 0x240a9820704d6 0x7dc03982f303c2 0x260f283ad07de) (w 0x87410d807b0d51 0x1cc003800903ca 0x1cc00386bf0d86 0x2ec0f380bb01b6)) (q (w 0x240f280fa8013 0x2605d81e100e6 0x7840f2807f004d 0x1a0c003868e8027) (w 0x2ea004c009002f 0x1b42004c00903c6 0x1bfc14940198062 0x33c276851d01a6))) (q (q (w 0x1b0c31b83eb008e 0x9e00480188037 0xe619b80070d71 0x6e354826b0035) (w 0x1cf41b088a90391 0x5f427680dd0b86 0x7c01181590f52 0x6c0d081530242)) (q (w 0x1aa4040804707d6 0x168c35c81a5066a 0x1c34186c30c6e 0x207419080270072) (w 0x78408183ef075a 0x6e05d800903c6 0x4e0f081130025 0x1a4a00fc47d0d05)))) (q (q (q (w 0x62011c4930686 0x2405d801b0026 0x2282004c0bb03ca 0xeaa009c1e503ae) (w 0xd84251401b85fe 0xe608f86a8804f 0x1aec3b680070206 0x2410d821d000e)) (q (w 0xc405d81e70026 0x1ae00385c2808b 0x2ec022c1e10089 0x87401c821a80f3) (w 0x1c01840398346 0x18dc003864480f7 0x40a045c01300ff 0x1b72049c1e10102))) (q (q (w 0x142a059c6bb000e 0x61c3e740b984fe 0x95c0e384ff0fd2 0x80435f81a50172) (w 0x3dc25c87350406 0xcbc1f381f90076 0x24c01988250d76 0x29c0098009078e)) (q (w 0x22c05d81e10206 0x2ac05d81e3019a 0x15ba01dc0bb03ce 0x164081408b8f96) (w 0x1e401d80b68127 0x53c00380488077 0x62024c03b0d72 0x79431c4079800e))))) (q (q (q (q (w 0xc2024c66f0092 0x124022804903ae 0x79c40d88030063 0x22a022c0bb0076) (w 0x15ba024c0f70102 0x10f4047408b8a02 0x1ac2e5814302f2 0xc5c1a583530942)) (q (w 0x13543a781c50112 0xc14110841f0116 0x3dc02480410b06 0x182c35d80d50102) (w 0x1cc003821b043a 0x40c0188009008a 0xc8400983f303c2 0x2ec01d81e71036))) (q (q (w 0x4e01986c68013 0x86a018c1f30155 0x1a0a01dc01903e2 0x8ac00c8045800e) (w 0x62024c0090026 0x4dc004408b8d3a 0xdf403c85e2811f 0x23c114808b014f)) (q (w 0x12405b821f0012 0x1cbc2b940498076 0xb62045c0e1040a 0x23e0ff8205110e) (w 0x3740878587049d 0x2ee23f80128173 0xd7408340bf8012 0x22c24286ba8197)))) (q (q (q (w 0x29c0c5821d00d6 0x15c1d580e3021e 0x207440d80cb10ea 0x12240d78009045a) (w 0x2e2045c3370086 0x15c39e83ab0a16 0x4941ae808f0386 0x22c32186db0a7e)) (q (w 0x2fc0d784890086 0xcdc40d881d045a 0xc402481db0032 0xec00b80ab016e) (w 0x5e0f880168077 0x5e00b85f30b45 0x672021c2990341 0x12600481d10496))) (q (q (w 0xa40a9842501a1 0x1cc001848903da 0xfbc40e83390092 0xa60598031075a) (w 0x2340d980230ab1 0x215433b87e502da 0x314244844703ea 0x16bc1d683ef0992)) (q (w 0x240e880290b4e 0x9340ed803b0062 0xa600480bb002e 0x1542024c4850c6d) (w 0x2bc0554057820e 0xcb4061842c8117 0x15cc0c186350236 0x1cf40ff85cb0462))))))))) (q (q (q (q (q (q (q (w 0x152428687630a16 0x8a407582570a22 0x105c39980ba811f 0x13d40ff85670c46) (w 0x5c0d2822f0eba 0xf9401d82ed0012 0xcb419f40a78052 0x69425c80f0815f)) (q (w 0xa4018821d045a 0x2e600b803b00e6 0x188a057c0af0d51 0x1ccc3f784170aba) (w 0x23c45385e2817f 0x42ad80bf0b96 0x1d4042803d0026 0x8b405780a708fe))) (q (q (w 0x2e4137832d00d6 0x1b0c17684b9034a 0x8740c080330d52 0xec0e88667078e) (w 0x24018801703b6 0x1cc40d80290762 0x5e23f80088003 0x7fc38d834b0f3d)) (q (w 0x154c281874f0ae6 0x4941f488510aaa 0x5c00983210052 0x1aa40188073043a) (w 0x2ac11680010066 0x26c04340018116 0x8ac0c685088053 0xee02c86368063)))) (q (q (q (w 0x18c02e817500a1 0x16624286c2807b 0x22007c00f041d 0xd640074063890a) (w 0x1aea007c35f109e 0x43400d4075800a 0x21603a86a88037 0x1c7c03183ef0002)) (q (w 0x2408181eb0092 0x2f411b88728093 0x1242434063875a 0x7ac05a80188093) (w 0xeb402140878206 0x4cc04c404387de 0x4b40e586930476 0x18c15582670086))) (q (q (w 0x7ac125800b001a 0x240e883ef075a 0xd740e684a28087 0x41a031c773084a) (w 0x20c25084490916 0xd5c24b888e8117 0x12940e581cd0116 0x2154031827b0342)) (q (w 0x92c00580030086 0x341d6800903a2 0xc2001c1eb07de 0x35c014801f01ca) (w 0x125c01e8693002a 0x400483610742 0x1d841f586a88017 0x16042c38059090a))))) (q (q (q (q (w 0xc2006c05100be 0x3408680ff0052 0x7f2006c0dd0456 0x6d400684a50016) (w 0x1dc103804b04f6 0x18c42a821d006e 0xf440ca81390326 0x21ac16d82d50296)) (q (w 0x1140e983ad10ca 0x28419d8003017a 0xfbc0f580490002 0x2e081800903a2) (w 0x1b0c35481a70b05 0x8400e805f000e 0xf040d0841704d6 0x65416a800b0262))) (q (q (w 0xf4401b821d10d6 0x2f40e988650296 0x240e881eb0006 0xfbc1d683210206) (w 0x12400080a10676 0xcd405b400b810e 0x18da005c0490016 0x1c354800503d6)) (q (w 0xcd408180010032 0x2c05b80b30092 0xcd405a8084800b 0x1c00086b90c6e) (w 0x12408181eb0032 0x12d400180768017 0x1aa431b86c300ea 0x434186b9066a)))) (q (q (q (w 0x140f5800b0092 0x40c0f480790206 0x12404b80008007 0x1614780030712) (w 0xc081803b0001 0x361fd83ef0017 0x5b402b81b30045 0xa0c06284470106)) (q (w 0xeb4264801310aa 0x1aa40f5800b002e 0x40c0398007001a 0xe0ed80050006) (w 0x96c29a81290e65 0x15bc1f384ff03ea 0x240e886bb104a 0x28400181bd000e))) (q (q (w 0x2043fb84c90002 0xc00386370026 0x1e2c2f140058002 0xd04035823901de) (w 0xd2c046805706b6 0x11140fa813b0416 0xc8400481d1000a 0x2840de80070102)) (q (w 0x12240ed80030002 0xd6c02b40058026 0x7fc102808d00d6 0x1a7443a821f0f12) (w 0x2e0ed80030002 0x234250834100ad 0x1fec035400d8912 0x2c1b3800d0b96)))))) (q (q (q (q (q (w 0x76c0018447088a 0x58a005c00101ee 0x7fc006885f0702 0x1fdc3b3821f0f12) (w 0x3dc25c800b0992 0x1c00481d10d06 0x7bc22980010006 0x160098321000a)) (q (w 0x1b340a1829b0281 0x178a005c4890e36 0xd043c581070322 0x15d407b800b0696) (w 0x1fb40fa82250d06 0x1b0c1f984390222 0x240e880050152 0x6f400380810642))) (q (q (w 0x76c00180010142 0xcd435c40058026 0x11fc0028007044a 0x1aec05880058012) (w 0x2e0008003000e 0x1414781ef0071 0x40508003000e 0x178c0148898802b)) (q (w 0x2c04a84db02ee 0x1a0c19d8081035e 0x2400b8013002a 0x182c002828f0642) (w 0x40508003000e 0x21d421280a28017 0x2ec009c60b0e1e 0x28419d80070012)))) (q (q (q (w 0x2c002828f0002 0x2540d780ba8017 0x1c004833b0016 0x1414780010142) (w 0xd6c1b18056800b 0x121c1fd81f48017 0x4050800903a2 0x260028003037a)) (q (w 0x1c0f7871f0071 0x1400080a10006 0x1cc0048005103a 0x121c19a86a88003) (w 0x1ec35440038066 0x322001c003080e 0x14c02a81b1001e 0x9400e817b00ca))) (q (q (w 0x31a002c04d01fa 0xdd404840098556 0x6f40fa400f8002 0x5e0de879c802b) (w 0x152a00cc02b0205 0x158a00ec09f013a 0x35200fc3fd1022 0x435e824d0906)) (q (w 0x1b0c06f85ec8043 0x70428081a509aa 0x81407681250562 0x1ac0af81c08047) (w 0x1b0c01180e7034a 0x49400380810bc6 0x1e001821d0912 0x155428180810391))))) (q (q (q (q (w 0x89c38784170d22 0x3402b81ff06ba 0x1c10f869d0e92 0x11410e81a3024a) (w 0x40f182490e3a 0xa3c001800f042a 0x403640038912 0x360108682800f)) (q (w 0x1b12007c1e70cd9 0x7fc10285c3004e 0x1af4241800e8047 0x1c336400f8002) (w 0x423d86bc800f 0x9e01681de804b 0x302014c65d0959 0x120c113402b86f6))) (q (q (w 0x1114093402d8002 0xc636c865d0896 0xff41e0846f093d 0x136c45140378836) (w 0xd2c1b087a70b86 0xe435481a9008e 0x121c19083350102 0x1fc00785a30492)) (q (w 0x19b40f1868303ca 0x100c042403b805a 0x79403f803b07fa 0x3c2d1802d0cda) (w 0x100c01c8092805b 0x53c01686b907fa 0x168a01dc00f0b46 0xf61d8800f00ea)))) (q (q (q (w 0x10e00780810b45 0x122c0d5811d0f8d 0x1cfc30584a100ce 0x1141a583cc808b) (w 0x1aa419081fb0b06 0xf401d84870086 0x168c0ff82050b86 0xf60218105001e)) (q (w 0xdc00f8117002d 0x1aea00bc001105a 0xec0ff8017007a 0xfc0cd401f829e) (w 0xc842ce403780fa 0x5c412801f090e 0xd2c040814f0076 0x72201ec00f0b46))) (q (q (w 0x140c074813d00de 0xedc2aa851309ea 0x128c3638417096e 0xf7401b803d0e36) (w 0x1afc00b86bb104a 0x3dc00086bd0d2a 0xc842d1802d0d72 0x3c0a7803b090e)) (q (w 0x9ac0174017803e 0x170c0db87c503be 0x1fdc00a85cb02da 0x88423d86c70376) (w 0x29418280890286 0x13543a785830d52 0x66c2808041008e 0x435e860b0392))))))) (q (q (q (q (q (w 0x168c01686b901ee 0x53c01d84870642 0x5c00f800f049a 0x1f5c18a40158086) (w 0x6a41e2834b04d6 0x5409088250836 0x121c190801f0086 0x1b1a00ac03b029e)) (q (w 0x121c19d847f0032 0x3c2d180930c16 0x924336802d0d72 0x1a00ac03b002a) (w 0x5403f801783ca 0xcbc2d1400d801a 0x1d240054015801e 0x7fc10f85c30e36))) (q (q (w 0x1c8c35382570efe 0x6942b3855d0a26 0x3436184b900fe 0x1a0c00785a301ee) (w 0x1a9a005c0150042 0x1c3c0ff834b099e 0xd9c3b240198e66 0xa43b3842b0c4e)) (q (w 0x6420b84570862 0x122400a80810016 0x3dc12480250d8e 0x1af41f0860b0972) (w 0x3436181a50002 0x3c2d180210d06 0x109c018400b80fe 0xcc40098019012a)))) (q (q (q (w 0x182c00186a90072 0x84341800d0d86 0x20400586b900fe 0x11c200ac00f0b46) (w 0x159c35d84e3042a 0x3c2d18035015a 0x6600086bd0866 0x204353882b0a15)) (q (w 0x1aa200fc00f0b46 0x6435d8331042a 0x7c0118417015a 0x20400a86c70866) (w 0x1b0c0d280010d7a 0x168c0108683001a 0x2c35c807f001e 0x168c0018038802b))) (q (q (w 0x2c35c800d001e 0x87c07c40038492 0x1d24198820500e2 0xd8404a86a90b86) (w 0xec400982150696 0x5425a86c70006 0x1a0c00686c3034a 0x1fc00785a30042)) (q (w 0xe124800b0d72 0x364109805b0039 0x14c0b0860b074e 0x9c02540138482) (w 0x174030800500d2 0x13c17f8827059a 0x4c1bb8057084a 0x85400880530482))))) (q (q (q (w 0xac00680010c16 0x178c07685c306c2 0x168c079858301ce 0x3740108683001e) (w 0x4600586b90006 0xb3419a800504c5 0x13c00d82ff082e 0x2094004805702aa)) (q (w 0x12d401580110d76 0xd840b486c70866 0x39c2c185c30bc6 0xc06e80f301da) (w 0x1af400586b90492 0x69400785a30002 0x1b0c03f80210d06 0x1b1400b8007001a))) (w 0x66 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h59 h62 h92 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1501,(R u124 Z2687 124),Z3988⟩,⟨(R u42 Z475 42),Z1765,(R u59 (R u57 Z3013 57) 59),Z4067⟩,⟨Z808,Z2054,Z3569,Z808⟩,⟨(R u85 Z1112 85),Z2428,Z3906,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1554,Z2794,Z4010⟩,⟨Z565,Z1867,(R (R Z3207 u122 122) u128 128),(R Z4099 u62 62)⟩,⟨Z883,Z2223,Z3656,Z883⟩,⟨Z1193,Z2474,Z3928,Z1193⟩⟩,⟨⟨Z158,Z1596,Z2841,Z4029⟩,⟨Z717,(R u101 Z1934 101),Z3321,(R Z4128 u107 107)⟩,⟨Z969,(R u101 Z2304 101),Z3758,Z969⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2589 u122 122),Z3949,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1666 1) 37),Z2886,(R Z4048 u62 62)⟩,⟨Z780,(R u101 Z1998 101),Z3437,Z4149⟩,⟨(R u85 Z1060 85),Z2371,Z3829,(R u85 Z1060 85)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z2654,Z3969,(R u124 (R u92 Z1424 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1525 u62 62),Z2696,(R Z3997 u107 107)⟩,⟨Z512,Z1797,(R u121 Z3132 121),Z4072⟩,⟨Z814,Z2060,Z3614,Z814⟩,⟨(R u21 Z1142 21),Z2435,(R Z3916 u62 62),(R u21 Z1142 21)⟩⟩,⟨⟨Z87,Z1559,Z2798,Z4016⟩,⟨(R Z590 u28 28),(R u101 Z1890 101),Z3257,(R Z4104 u107 107)⟩,⟨Z906,Z2228,Z3665,Z906⟩,⟨Z1202,(R Z2486 u128 128),Z3933,Z1202⟩⟩,⟨⟨Z163,Z1600,Z2851,Z4034⟩,⟨Z723,(R u101 Z1939 101),Z3328,Z4133⟩,⟨Z982,(R u101 Z2320 101),Z3762,Z982⟩,⟨(R (R Z1314 u28 28) u58 58),Z2630,Z3954,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 (R u65 Z1704 65) 101),(R Z2909 u128 128),Z4052⟩,⟨Z784,Z2019,Z3501,Z4155⟩,⟨(R u85 Z1068 85),Z2383,Z3854,(R u85 Z1068 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),Z2663,Z3974,(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1539,(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨Z517,Z1839,(R u121 Z3144 121),Z4078⟩,⟨Z823,(R u42 Z2135 42),Z3618,Z823⟩,⟨(R u85 Z1159 85),Z2456,Z3920,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1563,Z2806,Z4020⟩,⟨(R u92 Z611 92),(R u101 Z1896 101),(R (R Z3262 u123 123) u128 128),Z4109⟩,⟨Z929,(R u42 Z2238 42),Z3708,Z929⟩,⟨Z1230,Z2541,Z3939,Z1230⟩⟩,⟨⟨(R Z298 u69 69),(R Z1628 u28 28),Z2858,Z4038⟩,⟨Z771,(R u37 Z1969 37),Z3341,(R Z4139 u62 62)⟩,⟨Z1005,(R u42 Z2340 42),Z3780,Z1005⟩,⟨Z1341,(R Z2642 u123 123),Z3960,Z1341⟩⟩,⟨⟨(R u42 Z463 42),(R u42 Z1727 42),(R u121 Z2940 121),Z4057⟩,⟨Z793,Z2031,Z3512,Z4161⟩,⟨(R u85 Z1103 85),Z2389,Z3880,(R u85 Z1103 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),Z2676,Z3980,(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1545,(R Z2778 u62 62),Z4006⟩,⟨Z521,Z1846,Z3194,Z4086⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3635,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1170 85),Z2461,Z3924,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1589,Z2837,Z4025⟩,⟨Z656,(R u37 Z1910 37),Z3284,(R Z4124 u107 107)⟩,⟨Z936,(R u124 Z2269 124),Z3716,Z936⟩,⟨(R u121 Z1277 121),(R (R Z2565 u49 49) u58 58),Z3944,(R u121 Z1277 121)⟩⟩,⟨⟨Z396,(R Z1632 u28 28),Z2882,Z4043⟩,⟨Z775,(R u101 Z1987 101),Z3432,Z4143⟩,⟨(R Z1015 u28 28),Z2359,Z3823,(R Z1015 u28 28)⟩,⟨(R u92 Z1369 92),Z2648,Z3964,(R u92 Z1369 92)⟩⟩,⟨⟨Z471,Z1754,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4061⟩,⟨Z797,Z2046,Z3522,Z797⟩,⟨(R u85 Z1107 85),Z2416,Z3897,(R u85 Z1107 85)⟩,⟨(R u85 Z1484 85),(R u124 Z2681 124),Z3984,(R u85 Z1484 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1511,(R u124 Z2690 124),Z3992⟩,⟨(R u42 Z478 42),Z1770,(R u59 (R u57 Z3014 57) 59),(R Z4069 u107 107)⟩,⟨Z810,Z2055,Z3570,Z810⟩,⟨Z1129,(R Z2429 u107 107),(R Z3908 u107 107),Z1129⟩⟩,⟨⟨(R u65 Z69 65),Z1556,Z2795,(R Z4013 u62 62)⟩,⟨Z587,Z1870,(R (R Z3210 u122 122) u128 128),(R Z4100 u62 62)⟩,⟨Z894,(R u42 Z2224 42),Z3658,Z894⟩,⟨Z1199,(R Z2482 u128 128),(R Z3930 u107 107),Z1199⟩⟩,⟨⟨Z159,Z1597,Z2842,Z4030⟩,⟨Z718,(R u101 Z1936 101),Z3322,(R Z4129 u107 107)⟩,⟨Z971,(R u101 Z2307 101),Z3759,Z971⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2591 u122 122),(R Z3951 u107 107),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z404,(R u101 (R u65 Z1692 65) 101),Z2897,Z4049⟩,⟨Z781,(R u101 Z2000 101),Z3439,Z4150⟩,⟨(R u85 Z1062 85),Z2375,Z3830,(R u85 Z1062 85)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z2657,(R Z3971 u107 107),(R u124 (R u92 Z1427 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1530,(R u37 (R u21 Z2710 21) 37),(R Z3998 u107 107)⟩,⟨Z513,Z1801,(R u121 Z3137 121),Z4074⟩,⟨Z816,(R u121 Z2109 121),Z3615,Z816⟩,⟨(R u85 Z1156 85),Z2437,Z3917,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1560,Z2799,Z4017⟩,⟨(R Z591 u28 28),(R u101 Z1891 101),(R (R Z3258 u123 123) u128 128),Z4105⟩,⟨Z922,Z2230,Z3668,Z922⟩,⟨Z1218,(R Z2487 u128 128),Z3935,Z1218⟩⟩,⟨⟨Z191,Z1601,Z2852,Z4035⟩,⟨Z760,(R u101 Z1941 101),Z3331,Z4134⟩,⟨Z983,Z2329,Z3763,Z983⟩,⟨(R u92 Z1316 92),Z2636,Z3956,(R u92 Z1316 92)⟩⟩,⟨⟨Z459,Z1712,(R Z2910 u128 128),Z4053⟩,⟨Z787,Z2025,Z3505,(R Z4158 u62 62)⟩,⟨(R u85 Z1073 85),Z2385,Z3861,(R u85 Z1073 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),Z2666,Z3975,(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1541,(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z518,Z1842,(R u121 Z3150 121),Z4080⟩,⟨Z830,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3619,Z830⟩,⟨(R u85 Z1166 85),Z2457,Z3921,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1583,Z2811,Z4021⟩,⟨Z619,(R u101 Z1898 101),Z3272,Z4110⟩,⟨Z930,Z2241,Z3712,Z930⟩,⟨(R u121 Z1268 121),Z2560,Z3940,(R u121 Z1268 121)⟩⟩,⟨⟨Z334,(R Z1629 u28 28),Z2859,(R Z4040 u107 107)⟩,⟨Z772,(R u37 Z1970 37),Z3351,Z4140⟩,⟨(R Z1011 u28 28),(R u42 Z2342 42),Z3782,(R Z1011 u28 28)⟩,⟨Z1358,(R Z2644 u123 123),Z3961,Z1358⟩⟩,⟨⟨Z465,Z1735,(R u121 Z2941 121),Z4058⟩,⟨Z794,Z2042,Z3514,(R Z4163 u62 62)⟩,⟨(R u85 Z1104 85),Z2392,Z3881,(R u85 Z1104 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u124 Z2678 124),Z3981,(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1546,Z2790,Z4007⟩,⟨Z522,Z1849,Z3204,Z4087⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u42 Z2143 42) u58 58),Z3637,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1171 85),Z2462,Z3925,(R u85 Z1171 85)⟩⟩,⟨⟨Z149,Z1591,Z2838,Z4026⟩,⟨(R Z670 u69 69),(R u37 Z1911 37),(R (R Z3285 u60 60) u62 62),(R Z4125 u107 107)⟩,⟨Z945,(R (R Z2271 u106 106) u107 107),Z3742,Z945⟩,⟨Z1282,(R Z2567 u58 58),Z3945,Z1282⟩⟩,⟨⟨Z400,(R u92 Z1633 92),Z2883,Z4044⟩,⟨Z776,(R u101 Z1995 101),Z3433,Z4144⟩,⟨(R u92 Z1020 92),Z2365,Z3824,(R u92 Z1020 92)⟩,⟨(R u92 Z1372 92),Z2650,Z3965,(R u92 Z1372 92)⟩⟩,⟨⟨(R u42 Z472 42),(R Z1760 u106 106),(R u59 (R u57 Z3010 57) 59),(R Z4063 u62 62)⟩,⟨Z804,Z2048,Z3524,Z804⟩,⟨(R u85 Z1108 85),Z2417,Z3900,(R u85 Z1108 85)⟩,⟨(R u85 Z1487 85),(R u124 Z2682 124),Z3985,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1512,(R u124 Z2691 124),Z3993⟩,⟨(R u42 Z479 42),Z1773,(R u59 (R u57 Z3015 57) 59),Z4070⟩,⟨Z812,Z2056,Z3572,Z812⟩,⟨(R u21 Z1130 21),(R Z2430 u107 107),Z3913,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1557,Z2796,(R Z4014 u62 62)⟩,⟨(R Z588 u28 28),(R u37 (R Z1888 u5 5) 37),Z3211,Z4101⟩,⟨Z898,(R u42 Z2225 42),Z3660,Z898⟩,⟨Z1200,(R Z2484 u128 128),Z3931,Z1200⟩⟩,⟨⟨Z160,Z1598,Z2849,(R Z4032 u62 62)⟩,⟨Z719,(R u101 Z1937 101),Z3325,(R (R Z4131 u62 62) u107 107)⟩,⟨Z980,(R u101 Z2313 101),Z3760,Z980⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2593 u122 122),Z3952,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z405,(R u101 (R u65 Z1698 65) 101),(R Z2906 u128 128),Z4050⟩,⟨Z782,Z2011,Z3456,(R Z4152 u62 62)⟩,⟨(R u85 Z1064 85),(R Z2377 u106 106),Z3831,(R u85 Z1064 85)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z2659,Z3972,(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1533,(R u37 (R u21 Z2716 21) 37),Z3999⟩,⟨Z515,(R Z1813 u107 107),(R u121 Z3138 121),Z4075⟩,⟨Z818,(R (R Z2112 u106 106) u107 107),Z3616,Z818⟩,⟨(R u85 Z1157 85),Z2439,Z3918,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1561,Z2802,Z4018⟩,⟨(R u92 Z601 92),(R u101 Z1894 101),(R (R Z3259 u123 123) u128 128),Z4106⟩,⟨Z927,(R u42 Z2234 42),Z3670,Z927⟩,⟨Z1224,(R u121 Z2516 121),Z3936,Z1224⟩⟩,⟨⟨Z284,Z1606,Z2855,Z4036⟩,⟨Z766,Z1957,Z3337,Z4136⟩,⟨Z985,(R u42 Z2330 42),Z3764,Z985⟩,⟨(R u92 Z1325 92),Z2639,Z3957,(R u92 Z1325 92)⟩⟩,⟨⟨Z460,(R u42 Z1723 42),(R Z2911 u128 128),(R Z4055 u107 107)⟩,⟨Z789,Z2028,Z3509,(R Z4159 u62 62)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2387,Z3866,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),Z2674,Z3977,(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1542,(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z519,Z1843,Z3155,(R Z4083 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 (R Z2139 u41 41) 42),Z3620,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1167 85),Z2458,Z3922,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1586,Z2816,Z4022⟩,⟨Z647,(R u101 Z1901 101),Z3273,(R Z4112 u62 62)⟩,⟨Z931,(R u124 Z2266 124),Z3713,Z931⟩,⟨(R u121 Z1271 121),(R (R Z2562 u49 49) u58 58),Z3942,(R u121 Z1271 121)⟩⟩,⟨⟨Z335,Z1630,Z2880,Z4041⟩,⟨Z773,(R u101 Z1985 101),Z3401,Z4141⟩,⟨(R Z1013 u28 28),(R Z2353 u62 62),Z3783,(R Z1013 u28 28)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z2645 u123 123),Z3962,(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u42 Z469 42),Z1750,(R u121 Z2942 121),Z4059⟩,⟨Z795,Z2043,Z3515,Z4164⟩,⟨(R u85 Z1105 85),Z2411,Z3886,(R u85 Z1105 85)⟩,⟨(R u92 Z1441 92),Z2679,Z3982,(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1547,Z2791,Z4008⟩,⟨Z550,Z1853,(R (R Z3205 u122 122) u128 128),Z4088⟩,⟨(R u85 (R u65 Z873 65) 85),Z2188,Z3653,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1182,Z2463,Z3926,Z1182⟩⟩,⟨⟨Z151,Z1592,Z2839,Z4027⟩,⟨Z671,(R u37 Z1912 37),Z3317,(R Z4126 u107 107)⟩,⟨Z946,Z2276,Z3746,Z946⟩,⟨Z1288,Z2568,Z3946,Z1288⟩⟩,⟨⟨Z401,(R u92 Z1643 92),Z2884,Z4045⟩,⟨Z777,(R u101 Z1996 101),Z3434,(R Z4146 u62 62)⟩,⟨Z1021,Z2369,Z3827,Z1021⟩,⟨(R u92 Z1375 92),Z2651,Z3966,(R u92 Z1375 92)⟩⟩,⟨⟨Z473,(R Z1762 u106 106),(R u59 (R u57 Z3011 57) 59),Z4064⟩,⟨Z805,Z2049,Z3564,Z805⟩,⟨(R u85 Z1109 85),Z2418,Z3902,(R u85 Z1109 85)⟩,⟨Z1496,(R u124 Z2684 124),Z3986,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1514,(R u124 Z2693 124),Z3994⟩,⟨(R Z508 u106 106),Z1774,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4071⟩,⟨Z813,Z2057,Z3602,Z813⟩,⟨(R u21 Z1140 21),(R Z2434 u107 107),Z3914,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1558,Z2797,Z4015⟩,⟨(R Z589 u28 28),(R u101 Z1889 101),(R Z3235 u61 61),Z4102⟩,⟨Z903,(R u42 Z2227 42),Z3661,Z903⟩,⟨Z1201,(R Z2485 u128 128),Z3932,Z1201⟩⟩,⟨⟨Z161,Z1599,Z2850,Z4033⟩,⟨Z722,(R u101 Z1938 101),Z3327,(R Z4132 u107 107)⟩,⟨Z981,(R u101 Z2317 101),Z3761,Z981⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2594,Z3953,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R u101 (R u65 Z1703 65) 101),(R Z2907 u128 128),Z4051⟩,⟨Z783,Z2016,Z3495,Z4153⟩,⟨(R u85 Z1066 85),Z2382,Z3832,(R u85 Z1066 85)⟩,⟨(R u124 (R u92 Z1430 92) 124),Z2660,Z3973,(R u124 (R u92 Z1430 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1536,(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z516,Z1818,(R u121 Z3143 121),(R Z4077 u62 62)⟩,⟨Z821,(R u42 Z2132 42),Z3617,Z821⟩,⟨(R u85 Z1158 85),Z2450,Z3919,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1562,Z2803,Z4019⟩,⟨(R u92 Z610 92),(R u101 Z1895 101),(R (R Z3260 u123 123) u128 128),Z4107⟩,⟨Z928,(R u42 Z2236 42),Z3707,Z928⟩,⟨Z1229,Z2537,(R Z3938 u62 62),Z1229⟩⟩,⟨⟨Z288,(R Z1627 u28 28),Z2856,Z4037⟩,⟨Z770,Z1958,Z3339,Z4137⟩,⟨Z989,(R u42 Z2336 42),Z3776,Z989⟩,⟨(R Z1339 u122 122),(R Z2641 u123 123),(R Z3959 u62 62),(R Z1339 u122 122)⟩⟩,⟨⟨Z462,(R u42 Z1726 42),(R u121 Z2939 121),Z4056⟩,⟨Z790,Z2030,Z3510,Z4160⟩,⟨Z1076,Z2388,Z3875,Z1076⟩,⟨(R u124 (R u92 Z1438 92) 124),(R u124 Z2675 124),(R Z3979 u62 62),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨Z35,Z1544,Z2753,Z4004⟩,⟨Z520,Z1844,Z3192,(R Z4084 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3632,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1168 85),Z2460,Z3923,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1588,Z2832,(R Z4024 u107 107)⟩,⟨Z648,(R u101 (R Z1904 u69 69) 101),Z3274,Z4113⟩,⟨Z932,(R u124 Z2268 124),Z3715,Z932⟩,⟨(R u121 Z1274 121),(R (R Z2563 u49 49) u58 58),Z3943,(R u121 Z1274 121)⟩⟩,⟨⟨Z393,(R Z1631 u28 28),Z2881,Z4042⟩,⟨Z774,(R u101 Z1986 101),Z3403,Z4142⟩,⟨(R Z1014 u28 28),Z2358,Z3816,(R Z1014 u28 28)⟩,⟨(R u92 Z1368 92),Z2647,Z3963,(R u92 Z1368 92)⟩⟩,⟨⟨Z470,Z1751,(R u121 Z2943 121),Z4060⟩,⟨Z796,Z2044,Z3521,(R Z4167 u62 62)⟩,⟨(R u85 Z1106 85),Z2412,Z3892,(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),Z2680,Z3983,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1553,Z2793,Z4009⟩,⟨Z555,Z1855,(R (R Z3206 u122 122) u128 128),Z4096⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2192 u41 41),Z3654,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1187,Z2472,Z3927,Z1187⟩⟩,⟨⟨Z155,Z1595,Z2840,Z4028⟩,⟨Z697,(R u37 Z1913 37),Z3318,(R Z4127 u107 107)⟩,⟨Z962,(R u37 Z2285 37),Z3756,Z962⟩,⟨Z1305,(R Z2588 u122 122),Z3948,Z1305⟩⟩,⟨⟨Z402,(R u92 Z1644 92),Z2885,Z4046⟩,⟨Z778,(R u101 Z1997 101),Z3436,Z4147⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2370,Z3828,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1393 u123 123),Z2653,Z3967,(R Z1393 u123 123)⟩⟩,⟨⟨(R u42 Z474 42),(R Z1763 u106 106),(R u59 (R u57 Z3012 57) 59),Z4066⟩,⟨Z807,Z2052,Z3568,Z807⟩,⟨(R u85 Z1111 85),Z2424,Z3903,(R u85 Z1111 85)⟩,⟨Z1500,Z2685,Z3987,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
