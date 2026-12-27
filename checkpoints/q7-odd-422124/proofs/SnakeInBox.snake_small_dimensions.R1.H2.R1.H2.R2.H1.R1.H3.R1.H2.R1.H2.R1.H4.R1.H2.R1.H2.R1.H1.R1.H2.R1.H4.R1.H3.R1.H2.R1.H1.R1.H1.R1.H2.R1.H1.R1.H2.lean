import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446953) (lf 62129454243881) (lf 13087801408)) (node (lf 97316510998665) (lf 12819341499) (lf 712759) (lf 97316510998665)) (node (lf 119307280507017) (lf 47834058006599) (lf 3506473) (lf 119307280507017)) (node (lf 125906229469349) (lf 14698569875) (lf 16912613392) (lf 125906229469349))) (node (node (lf 11074084997) (lf 1387141674337476644) (lf 15638012073) (lf 17046683715)) (node (lf 14161207443) (lf 106115557138589) (lf 2089087) (lf 14161207443)) (node (lf 86322065875085) (lf 119311039013063) (lf 3522881) (lf 86322065875085)) (node (lf 127005875298439) (lf 5973286937) (lf 139648178307096) (lf 127005875298439))) (node (node (lf 1122313) (lf 101717107859607) (lf 8855504637150434525356) (lf 2064470)) (node (lf 86321931657349) (lf 106115691405495) (lf 1843393) (lf 86321931657349)) (node (lf 1318945) (lf 1053962173398220994) (lf 3473749) (lf 1318945)) (node (lf 8560118009301034107016) (lf 1144037465621479630) (lf 12080930868) (lf 8560118009301034107016))) (node (node (lf 110512261111941) (lf 31339638497305) (lf 13577312605488510795824) (lf 16913317990)) (node (lf 87421443301511) (lf 565315) (lf 3383707) (lf 87421443301511)) (node (lf 88521357631641) (lf 14966972615) (lf 3441009) (lf 88521357631641)) (node (lf 15906349229) (lf 1044961022799544484) (lf 16912810024) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 106114751766697) (lf 62129453998121) (lf 125357211287616)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 17114833147) (lf 7674638247921714299016)) (node (lf 6789122479188201341064) (lf 98531217785703672605851654) (lf 3244331) (lf 6789122479188201341064)) (node (lf 125906229436549) (lf 186923151458324) (lf 10939990040) (lf 125906229436549))) (node (node (lf 13221601413) (lf 103916265447589) (lf 1941739) (lf 125357748158536)) (node (lf 29138736029715) (lf 139100905971869) (lf 17114718399) (lf 29138736029715)) (node (lf 8117414155484147122316) (lf 8560226109437932765320) (lf 3227975) (lf 8117414155484147122316)) (node (lf 26940786647049) (lf 14564270233) (lf 109961632350236) (lf 26940786647049))) (node (node (lf 40134925950981) (lf 855785096552530086) (lf 69826572574823) (lf 15033262176)) (node (lf 702645114753925252) (lf 105015642808479) (lf 3195139) (lf 702645114753925252)) (node (lf 53328528793625) (lf 15906513101) (lf 3318163) (lf 53328528793625)) (node (lf 1532077) (lf 1585320401054597152) (lf 15033720928) (lf 1532077))) (node (node (lf 7379382255801213173892) (lf 101717107974297) (lf 16175177905) (lf 2064491)) (node (lf 100615985488007) (lf 1728707) (lf 3424537) (lf 100615985488007)) (node (lf 8265006124671624773784) (lf 16040714383) (lf 3539313) (lf 8265006124671624773784)) (node (lf 7449468967) (lf 131407277777063) (lf 12080300084) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 8855301943827497320616) (lf 132506789404873) (lf 16913006656)) (node (lf 1204243) (lf 35738222026805) (lf 17114816699) (lf 1204243)) (node (lf 87421711769747) (lf 927851487757353094) (lf 3473717) (lf 87421711769747)) (node (lf 1368103) (lf 1777753) (lf 109961363914776) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 846777897163571348) (lf 1941613) (lf 16913072200)) (node (lf 1946361877) (lf 1564735) (lf 2089213) (lf 1946361877)) (node (lf 10551816850933027127318) (lf 12175328519692063703106) (lf 3490121) (lf 10551816850933027127318)) (node (lf 89464347826477860678565896) (lf 14967070875) (lf 131951865233436) (lf 89464347826477860678565896))) (node (node (lf 84122371432583) (lf 855784546461073558) (lf 140203907735783) (lf 139653010145376)) (node (lf 47830433718291) (lf 1581121) (lf 3293443) (lf 47830433718291)) (node (lf 35736342732825) (lf 15906480269) (lf 3473761) (lf 35736342732825)) (node (lf 1532067) (lf 8634112179769926238370) (lf 2064547) (lf 1532067))) (node (node (lf 112710479126669) (lf 101717107875993) (lf 2056403) (lf 16913399920)) (node (lf 84628054144109948558278664) (lf 97926681079912863791333380) (lf 3522847) (lf 84628054144109948558278664)) (node (lf 1466531) (lf 62128917192781) (lf 3416479) (lf 1466531)) (node (lf 11879702671) (lf 1071984270166999238) (lf 105565330604086) (lf 11879702671)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 15638241481) (lf 15033983072)) (node (lf 10403094675) (lf 103916399665309) (lf 16980598973) (lf 10403094675)) (node (lf 120407060603027) (lf 99135754527523827993837576) (lf 3375425) (lf 120407060603027)) (node (lf 100616656707719) (lf 53332287348809) (lf 126454038577176) (lf 100616656707719))) (node (node (lf 11208351879) (lf 1499191) (lf 139104127590605) (lf 15435874390)) (node (lf 3556941829) (lf 35738356146207) (lf 2072817) (lf 3556941829)) (node (lf 8191075032088930599054) (lf 1695939) (lf 3342667) (lf 8191075032088930599054)) (node (lf 6789194545579406164104) (lf 6510321741) (lf 10603905054) (lf 6789194545579406164104))) (node (node (lf 84122371432581) (lf 35737953558553) (lf 140203773452463) (lf 16913301604)) (node (lf 47832447000599) (lf 12953575613) (lf 3449251) (lf 47832447000599)) (node (lf 35736342700049) (lf 7449731143) (lf 3391845) (lf 35736342700049)) (node (lf 15906250925) (lf 1603340847951945796) (lf 105564391079976) (lf 15906250925))) (node (node (lf 1171471) (lf 101716973658265) (lf 1040487) (lf 1171471)) (node (lf 84628054252200188107194376) (lf 1026932878649893058) (lf 3375401) (lf 84628054252200188107194376)) (node (lf 99517413531813) (lf 114912858284177) (lf 105562780467216) (lf 99517413531813)) (node (lf 16040452263) (lf 1071983720075411622) (lf 126456051843126) (lf 16040452263))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446929) (lf 62129454227529) (lf 109964048269376)) (node (lf 97317584773257) (lf 12685107355) (lf 1908953) (lf 97317584773257)) (node (lf 119307817394325) (lf 56630687899719) (lf 3522857) (lf 119307817394325)) (node (lf 125905424130181) (lf 119860928987282) (lf 139647641436176) (lf 125905424130181))) (node (node (lf 13221568645) (lf 1387141674337476628) (lf 8855486620552901755048) (lf 17047249022)) (node (lf 14161240211) (lf 139101174472885) (lf 210015244632126) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 119310502125705) (lf 3547567) (lf 6936696433977169445004)) (node (lf 6715398561535624495238) (lf 53332287234073) (lf 10940022812) (lf 6715398561535624495238))) (node (node (lf 22541666164743) (lf 105015642841255) (lf 9298240007368015970476) (lf 17046683734)) (node (lf 99516339658901) (lf 106115691372719) (lf 1144052859925168320) (lf 99516339658901)) (node (lf 35736342749213) (lf 6241755205) (lf 3490133) (lf 35736342749213)) (node (lf 10994736881380318609442) (lf 1843297) (lf 12886237248) (lf 10994736881380318609442))) (node (node (lf 92919001391241) (lf 35737953443865) (lf 13577312605488242360368) (lf 139653412798566)) (node (lf 100615985504407) (lf 581699) (lf 3211543) (lf 100615985504407)) (node (lf 88521357631633) (lf 16040714439) (lf 3457393) (lf 88521357631633)) (node (lf 15906218125) (lf 1062975421309026468) (lf 139649252048936) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 15638257893) (lf 12885778496)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 16980599003) (lf 7674638256168252850316)) (node (lf 7969822190145161576596) (lf 127007486189767) (lf 3309867) (lf 7969822190145161576596)) (node (lf 6641602578041397330052) (lf 186922882859028) (lf 98966247473176) (lf 6641602578041397330052))) (node (node (lf 11074183301) (lf 101716973625493) (lf 1958123) (lf 13422649416)) (node (lf 1677893651) (lf 139100905906333) (lf 17114587327) (lf 1677893651)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 3408201) (lf 8117414157133615890572)) (node (lf 89462576903014139050622984) (lf 123159866572952) (lf 10469687324) (lf 89462576903014139050622984))) (node (node (lf 22541666230281) (lf 855785096552530070) (lf 69826572574799) (lf 15772418144)) (node (lf 810733704834072708) (lf 140200551833775) (lf 3219847) (lf 810733704834072708)) (node (lf 53328528793617) (lf 14832738501) (lf 3375457) (lf 53328528793617)) (node (lf 1925293) (lf 12986944727638820388896) (lf 15436374118) (lf 1925293))) (node (node (lf 86321394720901) (lf 12416639157) (lf 16174948529) (lf 2064619)) (node (lf 711652314142883974) (lf 1859779) (lf 3473689) (lf 711652314142883974)) (node (lf 319523) (lf 1712209) (lf 3252619) (lf 319523)) (node (lf 7449600047) (lf 128108608413863) (lf 15772057652) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 8855301943827497320592) (lf 15638257865) (lf 139650862661696)) (node (lf 1543675923) (lf 35738221977645) (lf 16846119099) (lf 1543675923)) (node (lf 102815008792731) (lf 1035941177349128326) (lf 3506485) (lf 102815008792731)) (node (lf 88859811120685952352403462) (lf 6510288983) (lf 10201251864) (lf 88859811120685952352403462))) (node (node (lf 2617319431) (lf 828761849185206420) (lf 139104396091621) (lf 139651399532616)) (node (lf 1677893637) (lf 35738356244511) (lf 2089201) (lf 1677893637)) (node (lf 105014166282391) (lf 1695949) (lf 3539273) (lf 105014166282391)) (node (lf 97318121824421) (lf 14698569883) (lf 16912711708) (lf 97318121824421))) (node (node (lf 110510650499207) (lf 1515577) (lf 132507192058063) (lf 15301697636)) (node (lf 17044108140551) (lf 11806208975238779502624) (lf 3326211) (lf 17044108140551)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 3490145) (lf 53328528777241)) (node (lf 1053944579064430754) (lf 1876069) (lf 17046683683) (lf 1053944579064430754))) (node (node (lf 95118293049477) (lf 12416639145) (lf 2056371) (lf 139654083887216)) (node (lf 84628054252200188107210772) (lf 125907840344261) (lf 3211559) (lf 84628054252200188107210772)) (node (lf 1859747) (lf 62128917192777) (lf 3359103) (lf 1859747)) (node (lf 16040468655) (lf 1071984270166999206) (lf 109963377180726) (lf 16040468655)))) (node (node (node (lf 4630814725) (lf 12550856883) (lf 15638241449) (lf 1925315)) (node (lf 14161191059) (lf 139100906021045) (lf 16980484317) (lf 14161191059)) (node (lf 102815008776339) (lf 99135754527527676485877768) (lf 3408193) (lf 102815008776339)) (node (lf 127005875314855) (lf 53332287348761) (lf 15771828248) (lf 127005875314855))) (node (node (lf 11208417415) (lf 101717107957927) (lf 139104127590573) (lf 876630)) (node (lf 86321931657363) (lf 69823350956079) (lf 2072801) (lf 86321931657363)) (node (lf 8191210140627843104918) (lf 1794255) (lf 3359055) (lf 8191210140627843104918)) (node (lf 8560118009301034123428) (lf 6510321693) (lf 15771877406) (lf 8560118009301034123428))) (node (node (lf 92918464454789) (lf 31339772715033) (lf 131407143362735) (lf 139653278580836)) (node (lf 84023517546408279781031942) (lf 12953575601) (lf 3482023) (lf 84023517546408279781031942)) (node (lf 53328528744465) (lf 12322920481182758518798) (lf 3457381) (lf 53328528744465)) (node (lf 12684992677) (lf 1603338648727093284) (lf 11274993704) (lf 12684992677))) (node (node (lf 87420906365063) (lf 12416622761) (lf 1040471) (lf 87420906365063)) (node (lf 84122774184073) (lf 918844288368394372) (lf 3408169) (lf 84122774184073)) (node (lf 95119098552453) (lf 114912724066449) (lf 9664380944) (lf 95119098552453)) (node (lf 16040583343) (lf 1908841) (lf 15772074038) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 62129454227497) (lf 12885606464)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 1908921) (lf 6493974569610265067656)) (node (lf 119307280490633) (lf 47833655336967) (lf 3162411) (lf 119307280490633)) (node (lf 125906229502117) (lf 6241689621) (lf 85772107743256) (lf 125906229502117))) (node (node (lf 10000375941) (lf 1387139475112755220) (lf 893035) (lf 13422477384)) (node (lf 7748434236364146507923) (lf 103915996946589) (lf 17114816703) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 119310502109321) (lf 3178821) (lf 8117288054694580748428)) (node (lf 8486285992611741450374) (lf 15101272265) (lf 92369446043676) (lf 8486285992611741450374))) (node (node (lf 40134925950983) (lf 100617327796375) (lf 9298226494919463764140) (lf 125359358771296)) (node (lf 99516071190661) (lf 105015911309471) (lf 3162371) (lf 99516071190661)) (node (lf 53328528793629) (lf 7315497029) (lf 3539285) (lf 53328528793629)) (node (lf 1433773) (lf 1585320401323098192) (lf 704547) (lf 1433773))) (node (node (lf 110512261177481) (lf 106115288719541) (lf 13577312604388730732592) (lf 16107044971)) (node (lf 100615582834823) (lf 1614019) (lf 3375385) (lf 100615582834823)) (node (lf 88521357598865) (lf 13893165199) (lf 3482023) (lf 88521357598865)) (node (lf 3288719399) (lf 1062977070777794724) (lf 100067638165556) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 128108608659657) (lf 15772155968)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 16980598971) (lf 7674638256168252850312)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 3375413) (lf 7969822190145161576584)) (node (lf 8412490009117514285188) (lf 1531274456746983444) (lf 100065759117336) (lf 8412490009117514285188))) (node (node (lf 13221666949) (lf 103915996881045) (lf 1925347) (lf 15772221512)) (node (lf 3556941843) (lf 9298023808194401697964) (lf 140204578824383) (lf 3556941843)) (node (lf 1302559) (lf 8560262142083443769480) (lf 3424585) (lf 1302559)) (node (lf 89464347826477860678582308) (lf 1794139) (lf 125354795368476) (lf 89464347826477860678582308))) (node (node (lf 40134926016521) (lf 828762948696850582) (lf 62129856700463) (lf 131956428636256)) (node (lf 1237015) (lf 140200551833759) (lf 3227907) (lf 1237015)) (node (lf 53330676293663) (lf 15906480325) (lf 3408225) (lf 53330676293663)) (node (lf 1532079) (lf 15101272225) (lf 1925283) (lf 1532079))) (node (node (lf 95117487743109) (lf 106115288719529) (lf 8892402629997261095088) (lf 17046683755)) (node (lf 819738705199775878) (lf 1613893) (lf 3490073) (lf 819738705199775878)) (node (lf 1351843) (lf 53331750412361) (lf 3449251) (lf 1351843)) (node (lf 11879702695) (lf 127008828350631) (lf 16912908340) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 12282405043) (lf 15638257833) (lf 704579)) (node (lf 1812111379) (lf 35738221977629) (lf 16980599021) (lf 1812111379)) (node (lf 120407194837147) (lf 1646665) (lf 3522869) (lf 120407194837147)) (node (lf 100617059377319) (lf 5973401673) (lf 123155503644696) (lf 100617059377319))) (node (node (lf 10134560903) (lf 846776247694688404) (lf 132507057823949) (lf 15033172054)) (node (lf 3556974613) (lf 69823350956091) (lf 2089185) (lf 3556974613)) (node (lf 105014032031895) (lf 1679555) (lf 3244363) (lf 105014032031895)) (node (lf 128104984289447) (lf 1810525) (lf 139648446742556) (lf 128104984289447))) (node (node (lf 92919001325703) (lf 35737953558581) (lf 132507192058031) (lf 15772450916)) (node (lf 47830836387863) (lf 11806208975238511067168) (lf 3350935) (lf 47830836387863)) (node (lf 53328528777233) (lf 1695823) (lf 3514795) (lf 53328528777233)) (node (lf 11879686309) (lf 57731139018789) (lf 17046986878) (lf 11879686309))) (node (node (lf 918828891648401540) (lf 12416639129) (lf 1859763) (lf 17047715966)) (node (lf 84628054252196339615170568) (lf 125907571875973) (lf 3227943) (lf 84628054252196339615170568)) (node (lf 1351717) (lf 62127843385361) (lf 3383707) (lf 1351717)) (node (lf 12819226791) (lf 1044962122311188646) (lf 12214517814) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 12282388627) (lf 16175145129) (lf 2064451)) (node (lf 10403111059) (lf 139100906021021) (lf 16980484285) (lf 10403111059)) (node (lf 981886983952621714) (lf 99135754527527676485861384) (lf 3440961) (lf 981886983952621714)) (node (lf 127004935774343) (lf 6510288969) (lf 131951596797976) (lf 127004935774343))) (node (node (lf 13355901063) (lf 105015777091751) (lf 130307497500845) (lf 1925206)) (node (lf 99516071190675) (lf 69823350956063) (lf 2072769) (lf 99516071190675)) (node (lf 8191210140627843072142) (lf 1925327) (lf 3375445) (lf 8191210140627843072142)) (node (lf 8560118005452542083208) (lf 139103053766813) (lf 16912728094) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 35737953542185) (lf 9372026984762365821102) (lf 15435915366)) (node (lf 87421443301523) (lf 12953575585) (lf 3514795) (lf 87421443301523)) (node (lf 53330676293657) (lf 14027448519) (lf 3309935) (lf 53330676293657)) (node (lf 11611185293) (lf 1062977070778040516) (lf 125355600674856) (lf 11611185293))) (node (node (lf 113810124972175) (lf 12416622745) (lf 1040439) (lf 113810124972175)) (node (lf 119307280507029) (lf 1026932878448541828) (lf 3424553) (lf 119307280507029)) (node (lf 125905692598437) (lf 8855446076609906966728) (lf 125353990062096) (lf 125905692598437)) (node (lf 16040452239) (lf 62129454243941) (lf 16912924726) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 57731139051561) (lf 123158187999296)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 15571026104) (lf 7674566190327676371080)) (node (lf 119307817394313) (lf 47834057990151) (lf 3195179) (lf 119307817394313)) (node (lf 125905692565637) (lf 186923151458372) (lf 86871619387416) (lf 125905692565637))) (node (node (lf 11074117765) (lf 11363464596172608667668) (lf 909419) (lf 123158724870216)) (node (lf 1220629) (lf 139100905971885) (lf 17114718431) (lf 1220629)) (node (lf 8117414157133615939724) (lf 8560262142083443769540) (lf 3227973) (lf 8117414157133615939724)) (node (lf 1384489) (lf 15101272217) (lf 105563585773596) (lf 1384489))) (node (node (lf 22541666164741) (lf 105015642742935) (lf 1957999) (lf 126458870415456)) (node (lf 99516339626117) (lf 140200551866551) (lf 3187075) (lf 99516339626117)) (node (lf 35736342749209) (lf 14027432133) (lf 3359063) (lf 35736342749209)) (node (lf 1417379) (lf 1585320401323098144) (lf 1335382) (lf 1417379))) (node (node (lf 110512261243017) (lf 101717107974313) (lf 16175194349) (lf 16108052592)) (node (lf 100615985488019) (lf 1630403) (lf 3408153) (lf 100615985488019)) (node (lf 88521223381137) (lf 16040845519) (lf 3506545) (lf 88521223381137)) (node (lf 4228243495) (lf 1892455) (lf 105565196386356) (lf 4228243495)))) (node (node (node (lf 1335431) (lf 106114751733905) (lf 128108608659625) (lf 131954281152576)) (node (lf 7674638256168252833928) (lf 1548349) (lf 17114816731) (lf 7674638256168252833928)) (node (lf 7969822190145161560200) (lf 127007486173319) (lf 3391797) (lf 7969822190145161560200)) (node (lf 8412526040113556504708) (lf 1540279456911376406) (lf 105563317338136) (lf 8412526040113556504708))) (node (node (lf 13221798021) (lf 846777897163571364) (lf 2056427) (lf 131954818023496)) (node (lf 29139004497941) (lf 9298023808194401632412) (lf 1148555359906676926) (lf 29139004497941)) (node (lf 34636696838159) (lf 8560262142083443753096) (lf 3457353) (lf 34636696838159)) (node (lf 89464347826477860678582280) (lf 16846151899) (lf 15771861020) (lf 89464347826477860678582280))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 110621361574202983892762670) (lf 16913268832)) (node (lf 17044108140563) (lf 9371810785588751483038) (lf 3252619) (lf 17044108140563)) (node (lf 18143888220177) (lf 13758931085) (lf 3440993) (lf 18143888220177)) (node (lf 1925295) (lf 15504023779) (lf 2064419) (lf 1925295))) (node (node (lf 95118293082253) (lf 12953526455) (lf 2056419) (lf 17047576702)) (node (lf 1253401) (lf 6778593349) (lf 3522841) (lf 1253401)) (node (lf 1368227) (lf 62128917192783) (lf 3219847) (lf 1368227)) (node (lf 12819243183) (lf 131407143297191) (lf 139650057355316) (lf 12819243183)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 128108608430249) (lf 1597526)) (node (lf 10134659219) (lf 106115557187765) (lf 16980599005) (lf 10134659219)) (node (lf 102814874558611) (lf 99135754527527676485877828) (lf 3211583) (lf 102814874558611)) (node (lf 127005338443943) (lf 5973401625) (lf 125354526933016) (lf 127005338443943))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 132507057823917) (lf 15301640278)) (node (lf 3557007381) (lf 69823350956087) (lf 2089153) (lf 3557007381)) (node (lf 7010483411371519295630) (lf 1794253) (lf 3293515) (lf 7010483411371519295630)) (node (lf 101716168319113) (lf 6510321755) (lf 92369580261406) (lf 101716168319113))) (node (node (lf 110512261111943) (lf 35737953558569) (lf 140203773452495) (lf 131956697071716)) (node (lf 47830433718279) (lf 11806208974138999439392) (lf 3416479) (lf 47830433718279)) (node (lf 53330676293661) (lf 5436465223) (lf 3539297) (lf 53330676293661)) (node (lf 12685025453) (lf 59930162274341) (lf 100066832859176) (lf 12685025453))) (node (node (lf 918828892453707908) (lf 12953526453) (lf 137454121795762) (lf 918828892453707908)) (node (lf 84628054252200188107210760) (lf 125907840311429) (lf 3309863) (lf 84628054252200188107210760)) (node (lf 55528894308389) (lf 62128917192721) (lf 85771570872336) (lf 55528894308389)) (node (lf 11745419407) (lf 1071984270166769830) (lf 123157516910646) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 132506789159081) (lf 2064579)) (node (lf 12013723795) (lf 106115557138605) (lf 1139548160517701820) (lf 12013723795)) (node (lf 1286173) (lf 119310502125765) (lf 3506497) (lf 1286173)) (node (lf 127005875364007) (lf 6510288921) (lf 16912678936) (lf 127005875364007))) (node (node (lf 13356032135) (lf 105015777091735) (lf 139104127393965) (lf 16107044950)) (node (lf 99516339626131) (lf 96114251522628260181950494) (lf 1974465) (lf 99516339626131)) (node (lf 8191210140077751713934) (lf 1794243) (lf 3391829) (lf 8191210140077751713934)) (node (lf 8560118009301034123400) (lf 139103053652125) (lf 139648580960286) (lf 8560118009301034123400))) (node (node (lf 110511187370117) (lf 35737953542169) (lf 1974385) (lf 15772467302)) (node (lf 100615582834835) (lf 12953526449) (lf 3547567) (lf 100615582834835)) (node (lf 53330676293649) (lf 16040730831) (lf 3408241) (lf 53330676293649)) (node (lf 15906218149) (lf 1062977070778040484) (lf 15771959336) (lf 15906218149))) (node (node (lf 927837190414786694) (lf 12416524441) (lf 843863) (lf 927837190414786694)) (node (lf 119307817394327) (lf 1630279) (lf 3457321) (lf 119307817394327)) (node (lf 99517145063557) (lf 8855446076609906966672) (lf 15771762704) (lf 99517145063557)) (node (lf 1450033) (lf 62129454243913) (lf 139650191573046) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19de274856d0a9d 0x8da33cc2150495 0xca233dc0c702fe 0x15c42ac467d882e) (w 0x13842a3838e8ab3 0x1a0607b867f89ca 0x151a1cdc39b071d 0x11c00146838aea)) (q (w 0x7f403f46858086 0x1a1e23a83f280ff 0x1a2605e80c5002d 0x6de11a81b70461) (w 0x17ba1cdc0d50735 0x1a362f6868b8962 0x181e25e84bb0c0d 0x181c32784c10c21))) (q (q (w 0xea41d386268983 0x16441d28594874f 0x15c428d43a7874e 0x12dc25886108c0f) (w 0x19d425e86128d1f 0x15d42a546918d1e 0x1944258864e8a97 0x1a56166824e8d27)) (q (w 0x14fa34bc2cd0495 0x1a6e2a686998ae2 0x154a2a5c54b0a8d 0x1a7628f85538aaa) (w 0x143a34fc2d30792 0x15d428c46078c0e 0x1a860bc81d28aeb 0x74a351c3a90b51)))) (q (q (q (w 0x58409c42098412 0x1a9621084868273 0xb52353c2190461 0xb52354c51d0562) (w 0x4bc34ec3c90d3a 0x1aae0ea81d2825f 0x144a356c5710a1d 0xe2c11285430aaa)) (q (w 0x189212ac2550d5f 0x15942a046b18752 0x1ace1ed838b0ab6 0xfda35ac69b0795) (w 0xaa411846b78336 0x1aee16381d28d73 0xb5a2b9c5750ae5 0x15542a145758c0e))) (q (q (w 0x5b40b781bc8c0f 0x1afe1de83408d7b 0x6fa285c50b0385 0x1ae2360c417033a) (w 0x37c00b46b9842a 0x188c2ff86c381ca 0x1b1e18586248d8b 0x5dc1008575044d)) (q (w 0x1b2625e86408aeb 0x1b2e258847d0c85 0x9d42fa86cd8c82 0xe7c2c98391090e) (w 0x111423646cf87d6 0x162c135858c888b 0x9d413e85e488db 0x2ec00b446d88da))))) (q (q (q (q (w 0x15c427d45e58182 0x101411081ad0a1e 0x43a368c1770402 0xd3422146d38182) (w 0x1b3e1c986ce8dab 0x4dc1b083b10781 0x5342c343b1827a 0x161e2b6852c8783)) (q (w 0xf2418d86d78a9e 0xf840ef84428db3 0x77c0e046db87ba 0x74a36ec44303b2) (w 0x15b427e46df854e 0x1b7e14d86de89fb 0x129412546e18462 0x8ca252c21d08ee))) (q (q (w 0x15ac29a46a18d42 0x1b9610a82328dc7 0xc5c29f85710a55 0x1ba623d85a08dcf) (w 0xe1a375c59f0962 0x702376c3cb0d36 0x10e41ee46ef80b6 0x10e621c83de8de3)) (q (w 0xa7614e82ab03a5 0xd4a155c3bf0d7d 0x74c00b843f005a 0x45408980990682) (w 0xaac14e812b024e 0xaae26a84d28133 0x1b521a9c2190149 0x7041f081d908d2)))) (q (q (q (w 0xefe13d818107be 0x11a626b853f070d 0x8c416281db03a5 0x134e10a86790466) (w 0x11da26ac0bf002d 0x1bac2c946bf8436 0x1a9e05f86a68dab 0x1ae2375c67b002e)) (q (w 0x5dc0d646f3817e 0x86c0e946f5880a 0x1be606386b88def 0x164a37dc4b90b3d) (w 0x1bf625885a108f6 0x1bfe1dd80b70711 0xf2a380c69b078d 0x152c1e3470386e6))) (q (q (w 0x74a382c1490736 0x155429847078922 0xc6c385c5010e13 0x8042048373035e) (w 0x13be26f84ee8e1b 0xe1a387c3770791 0x1334001471185de 0xe2238ac4cf0e27)) (q (w 0x44c09d47178a7e 0x1c6602580f68227 0x5bc0cf86f70495 0x1c7610a822e8e37) (w 0x86c38fc28708ed 0x67c0b781d30e36 0x1c8e10a85ea8e43 0x5a281c4df0a05)))))) (q (q (q (q (q (w 0x65c0e947258432 0xdcc204831a8e4f 0x137e26f85148e53 0xf84011834d05f5) (w 0xefe0c083bf07be 0x1c3228ac26b0dc9 0x1b9c1c6472b84c6 0x196c201837305de)) (q (w 0x70a1c6c6330ce6 0x66c2ff45098a12 0x1b9e13182590bc6 0xcc2396c4070cad) (w 0xa5c0e9472f8a6a 0xa9414c81d2852f 0x8c40bf87248533 0xa642d34725846e))) (q (q (w 0xa1435047318c1a 0x158a350c42f08e6 0x15462a885638aca 0xc5a399c3cb08ca) (w 0xbbc20183cb0dae 0x100c18b473586e6 0x12c432d473785de 0x12cc33847398cb2)) (q (w 0x12e4339473b8962 0x1caa39ec73b0cea 0x15c4273472b809e 0x1564295473f8a1e) (w 0x1d0610086f48ab3 0x8c23a1c02b0461 0x2d4112474583b6 0x1d261dd87348e8f)))) (q (q (q (w 0x13ac297c5650a5d 0x4aa3a6c0f90e97 0x9ac38e474f80d6 0x13c3a687288ea3) (w 0x1d3613586788e53 0xe2a3a9c43b07bd 0x169a3aac3e105da 0x139a3abc15d02a6)) (q (w 0x131400147598d32 0x9ec375475b898e 0x17f40cd85e08dd7 0x1d7e26b87168ebb) (w 0xeec0a980f909ce 0x1d4405382990b66 0x1b3c0b7819f0a2a 0x17f23b0c66b0daa))) (q (q (w 0x19043b087638902 0x1d9628d82d68ec3 0x11ec29f869109ae 0x16cc1dd81530712) (w 0x1d44053828f0532 0x6a43b1819f0a2a 0x19ac367816f0bc2 0xeec1c4476782ea)) (q (w 0x1d8a3b4c0a70b66 0x1d843b3876b8336 0x1d8632086d502ea 0x2c411882990b65) (w 0x13523b3c66b014e 0xa643a882310056 0x19d226ac21504d6 0x25c252876d88f6))))) (q (q (q (q (w 0x8c401580170136 0x9ac10a83ed0ea2 0x1296173816f007e 0x80420284fb0359) (w 0x14fc348873d09ae 0x11da0d6c38908f6 0xa04142874d0142 0x6240c2801703a6)) (q (w 0x12940d6865907c2 0x1d9c26a85b30776 0x178424383ab063e 0x66c0cf826b042a) (w 0x6440b783c305ce 0x1b3c1f683eb007e 0x1d8433586410daa 0x13fa252c6410ec6))) (q (q (w 0x1d9e27587618aca 0x149417887410e75 0xee400184c5098e 0x13c021804701a2) (w 0x3e407983890716 0x137427384fb0a86 0x19d4287851309ae 0x18742e7847b0e8e)) (q (w 0x184426ec15d016a 0x17f40cd826f0bc2 0x144e36781910902 0x58c23b83af0275) (w 0x5c2d983810232 0xc2c17a82950682 0x6a4318858105ae 0x3e42de804f0096)))) (q (q (q (w 0x151c273851b0736 0x14f429f84e109ae 0xf7c176834d0716 0x17840bb865907c2) (w 0x66c120823d0476 0xb9c0ae84810bfa 0xfac01f816f05fe 0x2d433586cf07da)) (q (w 0x12942f6851302ea 0x1d8a08cc6d50c82 0x190408c861104de 0x4ee23d86908233) (w 0x149417881770e8d 0x34400184c5098e 0x3cc1c58043008e 0x1394286853d01f2))) (q (q (w 0x6a61dc815d016a 0x5d40bb83e10cb1 0x17840c884dc8477 0x1b3c24085fd0336) (w 0x17f40cd85e10476 0xeac18f813b0902 0x12942f68119090e 0x1b541f683eb0786)) (q (w 0x98c3ae41198c82 0x46423d869104b2 0x1c1a08cc6410daa 0x1d64079423b885e) (w 0x67c26a431f8712 0x98c2eb43af82de 0x96c2ec442f8be2 0x1a4212dc42f04b2))))))) (q (q (q (q (q (q (w 0x98c2ed442f8dce 0x12960cd847b0c0a 0x131612c847b0be9 0x1294262847b0c09) (w 0x10be25e84b1085e 0x12f4252c13b0c09 0x1c5a26ac119098b 0x15341e344dd816a)) (q (w 0x57436784dd09ae 0x1436380838889bb 0xcc40f5836f06b5 0x145c29a8079057e) (w 0x58c26584cf0762 0x1a142c184c9099a 0x34402582910562 0x3e416b82d5019a))) (q (q (w 0xbfc273851b01e6 0x174c336815d0786 0x1e62df82010c42 0x5d40bb83e10e71) (w 0x14fc1c582ed0e8e 0xe6c03c84d70a1e 0x6a4270853b0a8e 0x17fc0cd85e30e56)) (q (w 0x1cf42e986210b6a 0x12c41f683eb0322 0x13741db83b90776 0x1b3c05a842f0902) (w 0xe2a03cc47b05fe 0x1414263852505e2 0xad415d82930386 0x14f43a082d505ae)))) (q (q (q (w 0x80405a84f90a32 0x4541a041a9808e 0x58c04c812706f6 0x15b42744099853a) (w 0x3cc15ac51d03d7 0xaf406782d50577 0x5c03580990b72 0x36a035c63d0122)) (q (w 0x136427480f3025e 0xdbc1ad83c90a9e 0x138c29a83310896 0x132426684cb099e) (w 0x138429d806b0d0a 0x10c025857b0352 0x18ec23e80b505ce 0x8040ae86150b8a))) (q (q (w 0x1ae17f872b0c4a 0x74c08a821b0519 0x10e43a984950682 0x5d431b85b907be) (w 0x6ac3a082b1057a 0x136c28e84ff05aa 0x3e427484eb09b2 0x1cac10086c700d6)) (q (w 0x66c0cf85db053a 0x18fc2d5847d0bea 0xedc03c863d0c86 0x13741da83bb0772) (w 0x5bc17f82e7016a 0xfb41f5803f0322 0x12e4258842f0d9e 0x11ec2f7406b82ba))))) (q (q (q (q (w 0x5a048c5e900f3 0x16d204cc6f30df2 0xb9c135809908f6 0x17fa04cc03f02de) (w 0x4be23d80db8902 0x135403580910132 0x26636a81190962 0x5d40c281ad0cb5)) (q (w 0xb140e982a70ea2 0x178c18f80cd0e9a 0x17fc2df819b033e 0x1c14240847b0cde) (w 0xbfc04c83bb0162 0x2440ae819102de 0x10bc25884d500d6 0x26636786d50232))) (q (q (w 0xb540d4c75f0a35 0x1d342ed82b10402 0x1ac048815d0336 0x12c4367842f09aa) (w 0x46425c80990c7e 0x6ae36a80b10776 0x6ac0d6c47d0be9 0x46404c84b10c86)) (q (w 0x13642a783c68357 0x6ac06680f309d2 0x1b3c21784d502ba 0x1b5405883bb0232) (w 0x16ac1d781ac8357 0x26431e86430356 0x12c426a806b0122 0x1b5408c803f05ce)))) (q (q (q (w 0x24637f85b480d7 0x266302826f0be9 0x4660e984950d7d 0x1c920d5c3730c7d) (w 0x5bc0cb827b0dbe 0x68c10a86e0854f 0x62422242bf82de 0x86425780170986)) (q (w 0xc7e118823708e6 0xad616b82b501ed 0x5bc0cb82990dd5 0xd6e16684ae832f) (w 0x58c037820b011d 0x6ae0d586c68417 0xe6e1c7854b0791 0x17ba1d7c54d0791))) (q (q (w 0x9f42f684b108fa 0x10be03580ef08da 0x17a403cc4b100f1 0x1b2c2fa44398bda) (w 0xafc0cf84b1025e 0xea4188833d054e 0x5bc34483eb090e 0x1116173806b007e)) (q (w 0xabc2c081670119 0x1c3418f8041009a 0x7140e681ed03ea 0xf0c0c881a30bc2) (w 0xc7e168816f0d12 0x16cc32c81570e91 0x4ec18f8197077e 0xfac01f82e705fe)))))) (q (q (q (q (q (w 0x1ac36783ef07da 0x11f439e431f8c62 0xe0a18fc5fd063e 0xa1433c847701be) (w 0x8c40ed81d30502 0xfbe10a819f0a2a 0x1a242228641063e 0xd841ae83650872)) (q (w 0xc4419e83330676 0x5bc21784870752 0xfb41f5803f05ce 0x95c2f1431f80d6) (w 0x12c409d847b0bfe 0x181412b85f4885f 0xafc0cf842f0bb6 0xc4419e84bd054e))) (q (q (w 0xc7c12984870752 0x5bc21c868907d6 0xa9e173806b007e 0x1cd415fc47b0e79) (w 0x16cc32c83bb02ae 0x95c2f08197077e 0xcf436783ed05fe 0x10e401f82e70622)) (q (w 0xa9c32083a90c62 0xfac18f8253090e 0x19042fe813b00d6 0x10e434483ef054e) (w 0xea4188833d0676 0x5bc18f8253090e 0xfb41f5803f05ce 0x1db4320419780d6)))) (q (q (q (w 0xc7e2468491054f 0x176c1dfc47b0bc5 0x12c4262825d07df 0x178412e813a885f) (w 0x1812217c42f0c82 0x16ca222c5db04ba 0xdcc39e444b8776 0x14ac18b846d88f6)) (q (w 0x1a443a0873c898f 0x14c42aa850108f6 0x13261778407062e 0x1c342b580450e25) (w 0xcc4348873d0a6a 0xee405680b908f6 0x14fc1c3838b076e 0xafa263c4c70ae2))) (q (q (w 0x18742e784c70812 0xc7c23b44c78cd2 0x62c10d80070706 0xf741f0843703a6) (w 0x196426382ed0db6 0xbfc0b781910992 0x87c36783ed05ce 0x19041f5819f032e)) (q (w 0x21a263c19b0bc2 0x11b426344cb80b2 0xcec19986410c62 0xfc173831106aa) (w 0x11b60cb819b085e 0xf7c3a983830231 0xbe417d802f000e 0x1c1c184768233))))) (q (q (q (q (w 0x10ec0e9818b0436 0xbe61ee83e1092a 0x131e39c847b0c6d 0x1a8c2d883730991) (w 0x11ec1c644c98b4a 0xe3626480b70776 0x15ec264c04d0e19 0x1336358863f0c0a)) (q (w 0x11ec39e87350c65 0x58408e8129076a 0x133e0818141071a 0x182432b84c90af9) (w 0x22426684cf0c52 0x1c01881db03aa 0xc60e48103020e 0x1b4263838d0999))) (q (q (w 0xfbc390803100e6 0x121c1b2835d01fe 0xbe425884bd0972 0x9d423683330232) (w 0x87c0cf819105fe 0xcec003838302de 0x65c0cd842f0622 0xfac1f686cf00d6)) (q (w 0x176a018c03f05ce 0x131c1c68103899a 0xc7c0e9807300da 0x94084824508ee) (w 0x9d40b78191003a 0x9141d8811c804b 0x125c23b821b0486 0xa742f281230256)))) (q (q (q (w 0x1b601f82e702de 0x1b4039c38d098d 0xc401284cb0206 0xd741e180070706) (w 0x12f425c848706ca 0xccc08c82f90962 0x64417f827508da 0x10bc01f83110676)) (q (w 0x66c0cf86cf00d6 0xfac1f68197043e 0xb3a012c16f05ce 0x1ce2018c111022e) (w 0x11ec39e86330e6a 0x4a409183b50282 0x1cc14e85e50062 0xb9c17f816f0322))) (q (q (w 0x12c425e84b9007e 0x1cdc385874080db 0x18fc0d586050c6e 0x40e17f86b10bb6) (w 0x1c3439a814d0b6d 0x44623d8632820f 0xafc083870d0bb9 0x42402084c50222)) (q (w 0x1d424f8167076a 0xb3c23881c90882 0x17940188139014a 0x40c039806d053a) (w 0x1b0c00b821d0496 0x12c408c82f9004a 0x5bc23684b9097a 0xcec199819f043e)))))))) (q (q (q (q (q (q (q (w 0xc44243836506c2 0xfb4217803f05ce 0xbfc36781970336 0x1ac13a83eb0322) (w 0xc60a685bc804b 0x9d4036c3a9090d 0xc42035c3eb00d6 0xb9c0358025067a)) (q (w 0x11ec0d64025807e 0xaf434f406b804a 0x12c406d864280e7 0x1d8a035c06b004a) (w 0x960358641004a 0x1ae1dd86b50dfd 0x1d6145828908ed 0x43a052c2830559))) (q (q (w 0x40e1d4827f00ce 0xaba083c29f052d 0x12ec33a411183b6 0x4660128651022f) (w 0x193a08ec2bb05ad 0x464094c4b1096a 0x46c09f4119804a 0x3e208dc2c501ce)) (q (w 0x13c20481af0ece 0x65e18583aa827f 0x3e009800f01d5 0x6ae0e281c9059d) (w 0x102c0d6c3cf07e9 0x1c00280ea83b7 0x8543a187508487 0xa0e177838a848b)))) (q (q (q (w 0x41e151866b020d 0x8ba144c6df0c21 0xa2e0e48217031a 0x3c618d874b01e1) (w 0xfe01e803f0499 0xfca14bc36308b9 0x104c243429d879e 0x15b42b0429f874a)) (q (w 0x17e02f86d2855b 0x42a17cc5650ab5 0x121a18dc10d003e 0xa04088431f8816) (w 0x14b2088c2330462 0x67c12442ad855a 0xfae0f786aa871b 0x8ca1f6c475045d))) (q (q (w 0xaac001442f88ea 0x11b60d0824c8557 0x1aea24bc281059d 0x62411944c58596) (w 0x7e60fc82488993 0x85433c81f50499 0x125e33c849703eb 0x11da266c7450465)) (q (w 0x12d43b644cf850a 0x190226bc4bb09ab 0x148226bc4d70976 0x7dc09e44d98a46) (w 0x19e20fbc2c9049e 0x9c09544db898a 0x7d4269849689bb 0x11da269c2150462))))) (q (q (q (q (w 0x183414444e18136 0x138e01d82488513 0x10d621a82f307b9 0x149a274c52309e1) (w 0x13c617883310dc6 0x13e610a80e30d2d 0x13fe31882ef0cb1 0x141601381dd0319)) (q (w 0x141203fc36900fd 0xb9c189450582da 0xf4617583d08627 0xe0a188c2e70621) (w 0xb9417e438385d2 0xbee17282fa85fb 0x6920d1c16f0345 0x10ac22e41a582de))) (q (q (w 0x1106214844088bb 0x632221c4290885 0x5b40c5418d82da 0x63e0b6818e8317) (w 0xfaa27cc26909f1 0x10ac14b43eb82da 0x5ae0b58192852f 0xc220c9c2e105e1)) (q (w 0x109c22742e385c6 0xc2602b86c085e3 0x1cc2213c5d50d89 0x9ac122444f8b86) (w 0x143e12e8740848b 0xa2a289c4290db9 0xe4c035428b83a2 0x145e12e857480d7)))) (q (q (q (w 0xa28cc25d0da1 0x141c0e1400389a2 0x134629b83308387 0x13b2198c5390661) (w 0x15bc0e144ed8aaa 0x13d62b584f48387 0xa283c56b0a51 0x152426840038a92)) (q (w 0x148630d801689a3 0x5a19cc339002d 0xb9400b42e985d2 0xb9e173801685cb) (w 0x5a175c2eb002d 0xcfc00b4335866a 0x148e3008016867f 0x5a293c61f002d))) (q (q (w 0x185c00b45298c46 0x5e30c80168a5b 0xd0200ac0150681 0x441a0400b8016) (w 0xd062e685208023 0xbaa1e8c17307a1 0x170c291417382e6 0x14862e8852685d7)) (q (w 0x14b2291c5d50a51 0x172400b45278b8e 0x14a638d824e802f 0x14b607280df05d5) (w 0x16ca110c1770441 0x1ab41104531852a 0x14d60cd83f48443 0x84a29bc1110491)))))) (q (q (q (q (q (w 0xabc118453983de 0x12462398491099a 0x18ca29dc4c50495 0x1c0a29ec65b05de) (w 0x8ba29fc15d0746 0xa2c10b85438056 0x151e1b9831c8517 0xb5a2a4c3710e65)) (q (w 0x8041dd80b10352 0xaa430287570b56 0x6a6320828f0546 0x8c22a5c6990715) (w 0xcc2145c2170516 0xb5a2a7c36f06e2 0x13bc2b445558402 0x15962ab83c88ab7))) (q (q (w 0x2ae05580cf01e5 0x8d2067c75f0a99 0x3e40d880a702ea 0x148a2b5c4fd03d6) (w 0x15b6337800b0022 0x3da2b7c3710795 0x8c2069c04301a6 0x1b7a132c21504ca)) (q (w 0x5bc3378663033e 0x11c05980f88ae3 0xa8c15085b28167 0x99615182648aeb) (w 0x6c2017c02f05c9 0xba151c0f90ece 0x67c1f9402f82da 0x4429342e588aa)))) (q (q (q (w 0x115631e80150016 0x15f61e486d70639 0x128e16a85730945 0x15ce275852f0639) (w 0x9ac38e82450319 0x2ac05987148b4b 0xbb418c40ab81a6 0x125c0d585a481a7)) (q (w 0x4401744978e9a 0x19bc00a856c805f 0x16c6204872c8adb 0x3340d7876701ed) (w 0x85412486790322 0x5c40b6822e8b6f 0x173633b83c88b93 0x168e2d182a10b91))) (q (q (w 0x8c21e8c42d07a1 0xb241c645438a86 0x92401d8526871b 0x85424b81ab012e) (w 0x1ec042449784d6 0x175e37981630a4e 0x16ac2ecc3bb0a19 0x141405384970bae)) (q (w 0x9143a8823103aa 0x12e431f81a90b4a 0x18140ae81a70962 0x19042fa826b042a) (w 0x125e025857b0082 0x16da251c2bd0945 0x1014100856b0d52 0x125c25c863f0352))))) (q (q (q (q (w 0x18140ae86370c82 0xe7c2fa826b042a 0x11720d4c6c90d9a 0x654124435f86be) (w 0xfc408c83f2892f 0xd8418841198942 0x7403b4361807a 0x8c203bc08b011a)) (q (w 0xddc23245058186 0x594070810c8ad7 0x14940c945b780a2 0x13340c641938eb6) (w 0xbbc234418d8466 0x14960ab806a88d3 0xfca2ebc14d0791 0xfba012c3f1004a))) (q (q (w 0x12c42f143ef8962 0x102c1e783dc8bbb 0x17c61f785e08bcb 0x76a0fcc1fb03f1) (w 0x57428646018342 0x854271874c8c2f 0x102c1e7802489c7 0x186e17786b28c33)) (q (w 0x1b4a30fc3cf08ed 0x55c1e3462380ba 0xfc21e3c3930776 0x77c0c546858616) (w 0x1a2613f86a483bf 0x42213bc2770461 0x1a22351c16500c6 0x78c22146898752)))) (q (q (q (w 0x1aa61e783e08d4b 0x118a355c415090d 0x1d6407a46b18402 0x1aee0ce81bc81eb) (w 0x6f2360c275090d 0x12c431046c38336 0x1b1630a861d08f6 0x1b02363c19b0499)) (q (w 0x432360c3a90832 0x13d40b546c980ce 0x1b2e0ee818a89eb 0x1b92366c2670461) (w 0x6f2367c2670302 0x1902368c41700c2 0x1172369c631072a 0x85c11746d783e6))) (q (q (w 0x814104422f8302 0x1bfc0a28700840b 0xf3c29a41458776 0xf060ae83c08413) (w 0x1b7605680b90555 0x1b86015801f0371 0x822371c0c50999 0x12c42e74209881e)) (q (w 0xa1c27045cf8ba6 0x174e0eb86e089c3 0xf6a370c2c3092d 0x7c0de43db85de) (w 0x67c14e46e782fe 0x1bae02580f8853b 0xbea379c1850ea5 0xd8c1884703869a))))))) (q (q (q (q (q (q (w 0x1c1e29a870587e6 0x121a386c21b0491 0xee42b7471384e6 0x173e23d85ce8adf) (w 0x171238ac2ed0bc9 0xd4435245c58b9e 0x138e13584e286a3 0x1242036c41300d9)) (q (w 0x53425144918912 0xedc1dc83308947 0xbe00a802e8b9f 0x173a0c9c5c50325) (w 0x1714388838b0dba 0x1c5e062852c8d4b 0x16f238dc48908ed 0x167c2fe867509f2))) (q (q (w 0x9e428244f98bda 0x1540cc81bc84f3 0x7940f484628a0b 0x1b3610a86cc83cb) (w 0xa155c5c50555 0x171428540038b8a 0x14262e285088a17 0x2aa0e1c5c50385)) (q (w 0x171436e40ab8b8a 0x1540cc81be8b8b 0x1c8612e85f08dbb 0x24e04980950261) (w 0x1b204ac6870499 0x103c1f9413184ea 0x176a392c3cf0336 0xcc22edc63702ee)))) (q (q (q (w 0xdcc231472b8b8a 0x1cc61db850c8e5b 0x1cce1b68301062d 0x6ea39ac1770449) (w 0xfca39bc1bf0042 0x4aa39dc475082e 0x1c9a0f1c1e303c2 0x99c38e472782de)) (q (w 0x1bde0ca86f68e83 0x1d0e139824f0496 0x1bde12786f70a75 0x1d1606282690991) (w 0x19aa257c4c5095d 0xdc1884749897a 0x1d2e0bb81b0806f 0xb8e397850705c5))) (q (q (w 0x4360868097021d 0x922087c303062d 0x6c40c881770e46 0x12ec3354507835e) (w 0x85412447238c96 0x1d6e258866a8eb3 0x199e33384b90cd5 0x98c0ae83a30d39)) (q (w 0x1d7e0ae82d48ebb 0x1a8a1a0c0bb0681 0x4e23b3c0bb01ba 0x42409081370956) (w 0x1ee03d80e1010e 0xf92090c04f0361 0x197a09bc1b50366 0x10ac012813988fe))))) (q (q (q (q (w 0x12ec325863d085a 0x6d623c865e8367 0x19aa255c00309ed 0xe641e241b38366) (w 0x156418b44f786e6 0x10540da431787b2 0x1d6c33781b30bbe 0x197c23f863c836b)) (q (w 0x15660d9841307b3 0xac42b285030a0d 0x80423e85fb0eba 0x574027826306e6) (w 0x140c2b245078746 0x18b41fd85068acb 0xc74156872c8a0f 0xf8c32f82ed0892))) (q (q (w 0x5d428386550816 0x1d6c33785650362 0x98c027815d0746 0x6cc1fd842d0852) (w 0x1d2430681b50402 0x199c2ac862d06e6 0x64428785ea855b 0x16ec071824f0e9a)) (q (w 0xac415b82bd0bf6 0x199c0da87490c1a 0x1d6c33782ad0b36 0x159432a869d056f) (w 0x8042ac862d06e6 0x1d243068667036a 0x155c28182b6857b 0xdcc10083c90d3e)))) (q (q (q (w 0x195433385590c5a 0x9742f585a5051e 0x102c15e82570bf6 0x1d2430681b307b2) (w 0xe740da81a70396 0xd020e5c5590c5a 0x68c071810b0636 0x10ac2db831107f2)) (q (w 0x120c216833d039e 0x15640da81a70366 0x15fc0a082ad0b36 0x16bc0a685bb02be) (w 0x1d2430681cb02ae 0x6d40d381b30846 0x42e333855908be 0x6cc085840b0271))) (q (q (w 0x1cb2085c7230c7a 0x121408541398aa2 0x35c155410b8366 0x5bc26d41a381a2) (w 0x42c1348215049a 0x68405e80168367 0x6cc12686e3099a 0x191c3288269042a)) (q (w 0x30c13486b8802f 0x6d627a85088367 0x72e2da81b30bfd 0x74a0e7c1a107e9) (w 0x93416082c302de 0x17f212bc10b0496 0x1682134c59f04d2 0x9942c641cb8396)))))) (q (q (q (q (q (w 0xae428442ad8b16 0xd0c0c942b38566 0x1b2a15bc3890716 0x5bc12442bd804e) (w 0x11418c431b82e2 0x3942904319860a 0x5b426d80df063b 0x85437284c9099a)) (q (w 0x19642fe867504d2 0x9a608585ed0b3e 0x74a19ec43b0315 0x42c29441d38216) (w 0xa6608582988683 0xfaa1ecc10b0db5 0x42c26243e38216 0xfe608586de87d7))) (q (q (w 0x136a211c10b09a5 0x42c29d44298216 0x2e085800a8857 0x52008c10b0021) (w 0x42c10240158216 0xbe085802e840b 0x12ba216c10b0e85 0x42c39344498216)) (q (w 0x42e08586f68907 0x93a06ec0dd0a41 0x804232448581d2 0x6d60f381b488cb) (w 0x1aa2257c0150a41 0x44257440f881e 0xa4c28544af8016 0x5b411944c58522)))) (q (q (q (w 0xc2c33e423382e2 0x60420744d386f2 0x113c1f5849689b7 0xa962e18215054a) (w 0x81e103820d03a5 0x74a227c1810e81 0x198a162c2c9058a 0xfac08544f58412)) (q (w 0x141e0bc87408217 0xada18ec31d0bf9 0xd40dc45098036 0x14a610486608a17) (w 0x74a29dc21d0d8d 0x1ae42da45598582 0x14f22b2c0a70162 0xbfc18a830309ea))) (q (q (w 0x15fe10a86c689eb 0x105c36384750a69 0x163c156859e8b37 0x16be0cd8248855b) (w 0x74a242c1990909 0x81c0df45b7851a 0xb0e1618558840f 0x156610482970e49)) (q (w 0x1b1c191821b040d 0x81e20f819b0b36 0x44e162811303a5 0x107e0b886c70b95) (w 0x170229bc2150a6d 0xfd20b6c16d0a2a 0x121a2ddc4150e0a 0x118a1d2c421074a))))) (q (q (q (q (w 0x75c1f544638aa2 0x16820dcc2490372 0x109c2a8c5b50162 0x170605382390846) (w 0x1cec12781fb052d 0x166e0cd859b0d8e 0x65412482cb0ce9 0x85435c82310532)) (q (w 0x11dc05082e88597 0x9240cd85cb87a2 0x124421483eb09c6 0x1454266817f0b82) (w 0x29c10a86cf0596 0x5b423d868d05a2 0xa8430845df814e 0x17ae10a82310d72))) (q (q (w 0x39406f82650a41 0x95c21142658a5a 0x9922fdc215099a 0x169a132c51502fe) (w 0x99415680b10aea 0x85411885eb0bf6 0x1284053816d0472 0x179c25e85ec84cb)) (q (w 0xa94309426584ca 0x163a150c11f0542 0x169c21480b10a5a 0x1b8408342a58c26) (w 0x5fc15082a5055b 0x85428a8231099a 0x12dc2f742a1814e 0x177c13282a10bce)))) (q (q (q (w 0x141a132c0a702da 0xa8616482c50532 0x33e1e383bb019d 0x5fc0fa80df0639) (w 0x9e40b685150532 0x85411c80c30366 0x7bc28580ea84f3 0xa640ca82490542)) (q (w 0xbf426942a5842a 0xeac29c86d70666 0x121c0df83f70976 0x5b416543c7882a) (w 0x2fc11682a48597 0x11dc0ca823a8a17 0x148c0b982e90492 0x130a296c0e9058a))) (q (q (w 0xe9419481bf08d6 0x1acc31982ed0842 0x198a1d2c65b0c36 0xe9425c847f078e) (w 0x66401f803507d6 0x5e429680eb09c6 0x142c3a8844f02ea 0xe9606380bf042a)) (q (w 0x175400782cd0635 0x5e4214400f874a 0x66414c85230ea2 0x3c0fa824d02de) (w 0x11ec16580bf018e 0xb4410a826504f2 0xf4424c847684f3 0x65c19183108597))))))))) (q (q (q (q (q (q (q (q (w 0x121c0df83f70976 0x1a842e543a5882a 0xb121e3c1950336 0x11da123c2470ba6) (w 0x394248817305d2 0x85411c842701be 0xe9410a82ca8853 0xf8c29181f90142)) (q (w 0x14dc14083eb07f2 0x133411886cf0492 0x14540bf8429042a 0x85411886cf078e) (w 0x18ca0bfc51502fe 0x196c0df84210c36 0xd414083eb07c6 0x5d40bf84e30332))) (q (q (w 0x1b3c28a8231099a 0x148a01ac21502da 0x85406280fb0372 0x3aa07dc22d012e) (w 0x25c07d80c9048e 0x148c0bc83ea81f7 0x92407d82450ea2 0x198207dc097042a)) (q (w 0x5fe1fc816d88fe 0xd407d819b032a 0x9e423d826505a2 0xba438d852081f7) (w 0x3ec122852302e6 0x11ec01a8097042a 0x3ee13282d104f2 0x25c00280e50191)))) (q (q (q (w 0x172425882ae8373 0x3ec0e381d10baa 0xb4413280350372 0x44207dc47b04f2) (w 0xeaa088c23107f2 0xf9424381c1064a 0x5fa0e3c41b096a 0x7d4126816f0afe)) (q (w 0x1384291417f842a 0x5e41e8810b03a6 0x5fc1228751089e 0x9340b781990222) (w 0x3ec2bf874d03ea 0x854168827908f6 0x5fe0bc82c281f7 0x14b416184e301d5))) (q (q (w 0x1d440bc847b001e 0x2fc06182150a16 0x168c2e1400f818e 0x1d440bf82ea83a3) (w 0x7d412682990332 0x31c0e8800f0e9a 0x99408f85eb017e 0xd2007c0fb042a)) (q (w 0x654144403588f6 0x32412282470492 0x1c5c04b81b901d6 0x125a01ac215006a) (w 0x9dc26681070586 0x85415640bf842a 0x91425e8520818f 0x2fc04b81b9018e))))) (q (q (q (q (w 0xb642e44035806a 0xd601a85c30636 0xf4404d871f03a5 0x1d4422782eb02f2) (w 0x15fc0888289048a 0x6640b781f50e9a 0x95a05fc215049a 0x5bc05f80c70a0e)) (q (w 0x3ec0078035049a 0x1a32007c265042a 0x6fa007c00f08f6 0x74c1068207006e) (w 0x121c0fd829706c6 0x93c20a86870a6a 0xd6126821b08ea 0x1b2201bc4a90d0d))) (q (q (w 0x12ec36940bf8752 0xe4424384210c4e 0x3e00783950726 0x113c15282a90ba1) (w 0x12d408b40c78302 0xdec189832881f7 0x75c10984430666 0x66c0e0813707f2)) (q (w 0x1b9c030802d032a 0xeac0dc80c90012 0x1cf407e80c708be 0x6042278487012e) (w 0x3ec39c841b0d9e 0x70408281c68013 0xabc33a81d703c2 0x121c14083f90532)))) (q (q (q (w 0x106c3678181089e 0x7d4126816f0e72 0x2610a80090e9a 0xe2a007c273001d) (w 0xdcc35a40c781ea 0x1d4c0e940c98e22 0x3ee1a582fa81eb 0x3d207ec4170d75)) (q (w 0x7b41fc822f07da 0x1d8a07ac1bd0382 0x1542904107801e 0x1c0c1ef405580ba) (w 0xeec0ab80c88223 0x45e25885b48193 0x19ca08fc4b10c65 0x13642b441378962))) (q (q (w 0x65634d871082ff 0xf7a0ccc4bb0c4d 0x6e611b842f093a 0x3d60c086bd01e9) (w 0x12c40e0c47b0bfd 0xb438141c78902 0x3f20e8c3e107be 0xbf433e40fd80ae)) (q (w 0x7cc36b835f0666 0x674184830d07ee 0x5e40e9419d80ae 0x5e61188237042e) (w 0x3e00781c7020d 0x372083c57301ed 0x66c01a40dd81c2 0x71e0d1833081c3)))))) (q (q (q (q (q (w 0x167a0f6c03d0a41 0x66c2dd41f584fe 0x10b2106c3cf040f 0x188c2904217858a) (w 0x17540708662845b 0x93a117c47b08fe 0x66c3638037806e 0x95e39f80f2848f)) (q (w 0x91a132c03f05cd 0x57c36c4277882a 0x11d434485ba84f3 0x1b0c0bd83eb0492) (w 0x39406f8055063a 0x17f420a819b048e 0x11fc24086750cc2 0x1562e8827f08f6))) (q (q (w 0x1940ff856b0b01 0xf5c27f86c30376 0x158c3a3838b02ea 0x139c27586ad0d32) (w 0x9cc12380cd01e6 0x19842fe84150336 0x11fc24086750e7a 0x2d412f815d08f6)) (q (w 0x193c32c80550b3e 0x5b202ac4d5001e 0xa2636080e5041a 0x11fc330824701c1) (w 0x174402a841b0512 0x3a4290424784e6 0x5d43a3428981ce 0x11fc33083cf07c2)))) (q (q (q (w 0x1ab434c838b05da 0x2d406680f309ce 0x1db413b816c854b 0x167c12f815d054a) (w 0x106c0078273048e 0x15626a864f00aa 0x1d8a123c2ed0a95 0xe4c327405580aa)) (q (w 0x16ca02ac4d500aa 0x1c020a2c5bd028a 0x54e37f83bb02a6 0xa9610282db0e19) (w 0x94202ac0550275 0x51c07942ad8592 0x8bc07185a0828f 0x17e2157c27308f6))) (q (q (w 0xf8a164c47f0902 0xc8c0df42cb858e 0x93a16cc19b0a6a 0x66c392855903f6) (w 0xadc00d838a849f 0x6e3568699044a 0x89a15bc5c50b9d 0x1ab434c854b0a12)) (q (w 0xba623d865085b7 0xbae02a84b10976 0xe1a070c27301c1 0xc141808699056e) (w 0x175c1cd854d09ea 0xc0c13c4305829a 0x42433185830082 0x38c0b080e10d46))))) (q (q (q (q (w 0x175405383050b7e 0xdcc29285b504fe 0x1a4439e86890c66 0x154258800f05d6) (w 0x153427a854a84f3 0xc160a685d70736 0x9e418282af0b7d 0x1a2431983730d8a)) (q (w 0x1a4439e85a10bfe 0x154258847b05d6 0x8be066822e84f3 0x16842ff827f04f2) (w 0x9e602a84b108f6 0x9e2157c37700d5 0x11fc33142798902 0xc541d586ab060b))) (q (q (w 0x82c10b431384e6 0xdac1bb85bf0b06 0xf2406680d50082 0x13bc2a680f301f2) (w 0x82e2ea85450d32 0xe3c1e4836f05c5 0x139427786830aae 0x8bc10bc0f308fe)) (q (w 0x160a117c2730c42 0x5d41bb86c300ca 0x1ab42ab87470792 0x11fc27384ef0cc6) (w 0xee411780d701e6 0x18cc210820b0712 0x17fc2da82730626 0x574398847b0e7a)))) (q (q (q (w 0x12c425d825f0902 0x54c05a80ef00aa 0x4ec00782eb04f2 0x51e06a814680ab) (w 0x82e0bb82ef0d5d 0x8be0fe83b103b5 0x1c620cac1950789 0x56c375427982b6)) (q (w 0x56c387867705c7 0x98613085f085d7 0xed424d8715070d 0x44e1b381128627) (w 0x1172117c19f045d 0x44e162822f0226 0x8be1ee833d07c1 0xc6e17a818907c1))) (q (q (w 0x81635e8205037d 0x103a19ec45907e5 0xa721a5c2f50306 0x1f4043438783e6) (w 0xe9639f8226871f 0xcf60e984830679 0x1a121d8c2f30de1 0x2d430b43c788a6)) (q (w 0x122c1de849e87a3 0x123417281d2877b 0xc6435242e588de 0x101c38486070e66) (w 0xb6c28d43e385de 0xa5408b42db85ae 0x151426f8177044e 0xa540ab82d6844f))))))) (q (q (q (q (q (q (w 0x195c32285ad0402 0x89e2a284d9044e 0x21408a807d0ad9 0x110403781d9024e) (w 0x7c4108407d82c6 0x10fc047c08f010e 0x58c03e837b00e2 0x1174037838e80e3)) (q (w 0x1be0b1835f03a6 0x116c046837b0ad9 0x9403781fd03e6 0xef424f846f091a) (w 0x104c2ea816300e2 0x16fc06a821680df 0xc12038c66d0c42 0xed41dc807100de))) (q (q (w 0x10c025858307a2 0x145c151828f0082 0x1c84168815d0e62 0x101409d82010c66) (w 0x9d406d404b82ee 0x1be2d0830500da 0x1ce432886330096 0x12e25884bb0e7a)) (q (w 0x12a03ec2c50681 0x244328404b88f6 0x12e4025847b044e 0x12c425d813b0e42) (w 0x12c403786328097 0xefc025847b016a 0x152c28d404b8962 0x1be16d82d705c2)))) (q (q (q (w 0x160c00d84e705c5 0xf4c30c811302c6 0x3342ea86210ca2 0x13c200dc0d101ae) (w 0x1a04063846106ae 0x13ac00080430ac6 0x6c22380f3042e 0x19b431083d30c32)) (q (w 0x19440a985b50e62 0x35c068806e8037 0x10ec00d830480df 0x574100849f0862) (w 0xee41da84810bfe 0x6e328813b07a2 0x13c2037c06f0239 0x10c34080c7060e))) (q (q (w 0x16fc03880d50002 0x6398866d0c42 0x13bc05981a301e5 0xe2c1aa85450b9e) (w 0xf7c17682f3005e 0x11bc245849507ba 0xf441dc80010036 0x18cc20c866d0c42)) (q (w 0x19440ae806f051e 0x1cf410084bb0962 0x36a000c13b07a6 0x400dc5a10d82) (w 0x1c8425c84b10c66 0x18ca000c04b0276 0x405a84b10036 0x623d85dd0096))))) (q (q (q (q (w 0x1e200dc04301ed 0x12ac0b540018002 0x143c0d881e5008a 0x12041f185010ace) (w 0x2e432d866d02ee 0xdcc20486c5015a 0x1ca2017c13b0402 0x67c156404b82ba)) (q (w 0x6440ed866280df 0x12c09f82ff0606 0x1372038c20102ba 0xf840b0849d0182) (w 0xbb42df85e5045e 0x154c1c583130bae 0x1ac42af85670d32 0x102c1e78619088e))) (q (q (w 0x12ec328873d0276 0x1c42d083050962 0x1024390820b0cb6 0x1cf41b985250b6a) (w 0x12c425d86510276 0xc64399872a80e3 0xf141c283b9076e 0x15842b385870aa6)) (q (w 0xba03cc3730812 0x111c18283e70c32 0x80403880790e5a 0x1944310866d0812) (w 0x12ec09d87210e7a 0x12c41df847b0962 0x151a017c0010d16 0x11ec01740718e16)))) (q (q (q (w 0x1e622c829c805f 0xe0a046c0c10e9d 0xa34048c0a30766 0x1d12051c21b0d7e) (w 0x9c428240c7842a 0x45613886dc8227 0x2fa093c06509a5 0x10441e340bf84fe)) (q (w 0x64e170819282a7 0x9da0ecc3990e65 0x17240bc41f184e6 0x82e17084f082f3) (w 0xa92067c393019d 0x105c16c421185be 0x89e1198422842f 0x1a9a03dc16300f5))) (q (q (w 0xe4c39842778552 0x146028807a84ff 0x138c12680e9059d 0x169429181c50342) (w 0x1be410a828b0962 0x1ee13582a904ee 0x12c4291803f0c01 0x9ac37c827700f6)) (q (w 0x1d5c2ec407b842a 0x1b414f85a10ca2 0x1ec25886330b6a 0xa2e135813b05a2) (w 0xa8a146c4b10ba9 0xa961318151009e 0x12ec21380c9002d 0x16d410082a50b42)))))) (q (q (q (q (q (w 0x5d4258865b0ce6 0x9ac11c85430e3a 0xb4a00bc5b1042a 0x15142df84d90286) (w 0x9241c5838d0562 0x16d42b8853d07f2 0xa3c10a83e70baa 0x5c09b82010962)) (q (w 0x1ec13584b907ce 0xf2a00bc31505a2 0xeec1b984470272 0x102410081570c32) (w 0x12ec39e85b50ca2 0xb4403d80170962 0xbc09d828b0bba 0x1ee13e806c802f))) (q (q (w 0x5e00b84b101b5 0x36e28f82b10ebd 0x5c09bc4b10609 0x4e606785a8802f) (w 0x17fa00bc47b002d 0x9f613981438962 0xe2c35683d50e8d 0x3cc145c4e70d32)) (q (w 0x85a152c25f02ba 0x1c941e7855903e6 0x3342d082a50cb6 0x194407083a900aa) (w 0x19b42f786330bfe 0x12c425c828d0d56 0x4de09b813b04fa 0x1520f9c62b00a9)))) (q (q (q (w 0x12ec09b427d87f6 0x10840f94137802e 0x120409b41f387f6 0x17dc1d38712826f) (w 0xa9625d8594851b 0x3aa09bc47b026d 0x1be413b82a1033a 0x176408b42a18b36)) (q (w 0x198c0cd82490542 0x8540ae83d307fa 0x194400786730012 0x175431984b90bfe) (w 0x12ec258821f05a2 0x3bc09d81f304f6 0x127419283e48013 0x45e22780f50302))) (q (q (w 0x922004c47b0011 0x16642c2819b0542 0x45c2cb83fd019e 0x854389859d001e) (w 0x87c2c686fb0b12 0x33e344827b0962 0x17cc2c881b30271 0x12ec004828d019e)) (q (w 0x5c09b813b03e6 0xff432240098902 0x1c4c336827c819f 0x12ec1d541178962) (w 0xc540a18117026f 0x15208bc48101de 0x19b433981398806 0x83213ec4b10287))))) (q (q (q (q (w 0xffc33180e101ca 0x19cc32d85a100aa 0xc542ea866d0bfe 0x12e413e84b1041b) (w 0x5c00481170902 0x12e40a1400988f6 0x121c0828136802f 0x9ec07a81810372)) (q (w 0x11ec00b865a820b 0x1a4a082c315020a 0x11ec00483930976 0x3d4067800e8013) (w 0x108403386470c9a 0x66413d821f0976 0x33e35584b9054a 0x9ac374847b0ac9))) (q (q (w 0xc54000800901eb 0xe5c1c985948003 0x45c000812e822f 0xe142ab853e8003) (w 0xdcc07b810709de 0x18cc3398409009e 0x70406c847b0bc6 0xb4412d815d0972)) (q (w 0x3d408b86e90276 0x45c000802f05d2 0x11ec33140018012 0x3d6000813108fe) (w 0x4017807b0591 0xe4c174407b81ea 0x31c32d407b80f6 0x19cc0e585c10192)))) (q (q (q (w 0xb4411c80ef0c66 0x11ec05382330366 0xba413a813b0972 0x403d8009005e) (w 0xe4c1ca86268003 0xbc000812e805f 0x6c2000c4b100f6 0x115c08c407180e2)) (q (w 0x203dc3cf0816 0x2d42f740018976 0x11ec00484b10b42 0x3260008689018f) (w 0x12c431980170419 0x31c24080ef0972 0x5e23d80c90002 0xbc21084810519))) (q (q (w 0x5c1c983950976 0x5e00080c701de 0x67432d83fd0cc5 0x19ec11b85230302) (w 0x19cc1548277001e 0x87c00480a70aa2 0x400b84b104f6 0x12e400081f308f6)) (q (w 0x31e23d811e8013 0xeac24340098012 0x5c13d8009062a 0xfec00740098002) (w 0x400b821f0012 0x434480c68013 0x12c408280098012 0xc5a063c001002e)))))))) (q (q (q (q (q (q (q (w 0x194c1b9830305de 0x109432486650cba 0x105420d841d00aa 0x400480c707f6) (w 0xe5406740098976 0x241c883970726 0x6000801704f6 0x92a004c3f902f1)) (q (w 0x86c19e401788ea 0x66c1f5824908ea 0x3260fd8558818f 0x33e06882570449) (w 0x5aa07ac67f01e5 0x79c0e184f30066 0x162a019c2910526 0x41639085f104c6))) (q (q (w 0xf22069c2ff01a5 0x19dc079411788c6 0x93208cc0d50792 0x1f603e817102de) (w 0x9cc0f8841f0069 0x14d201ac19b07ce 0x47e20a8207007a 0x1c1a097c1ef03a5)) (q (w 0xa5411141378336 0x5cc17385348287 0xb140bd86c282d7 0x3a4073816b047e) (w 0x326064872481d3 0x6a0b8c4c50445 0x1014314401b81ae 0x14ea06bc5b10c5e)))) (q (q (q (w 0x14e20bcc27101be 0xe9407c41998356 0xbea0cec295015e 0xf720d9c22f0666) (w 0x6e61be8349068e 0x1c320a1c0af0285 0x1d620e0c2050582 0x6c20e1c19b04ce)) (q (w 0x8042a3846507ae 0x158c297876106e6 0x55c0af85768397 0x7ce110876483cf) (w 0x186a0d4c2630351 0x3ca102c177080e 0x1182079c39f016a 0x1a40df417f82fe))) (q (q (w 0xffc08740698e6e 0x81e00085f4821f 0x252106c40b07c1 0x7140cf834103f6) (w 0x9cc20a86c2838b 0x8e01185128437 0x6f4089805d02d5 0x1760bc82710336)) (q (w 0x1742070c1f101c1 0x149a0dec5c70002 0x80415141f18002 0x564375422382ba) (w 0x1154000852082b3 0x6f419f83350672 0x8de20d83d8845f 0x37e06f80e50a4d))))) (q (q (q (q (w 0x2a41308177019d 0x2600484c28153 0x672067c2590569 0xdb41cd415182a2) (w 0x25c04e8122833b 0xc340298328813b 0x494052812a80a7 0x4961e7820c814b)) (q (w 0x4ae100815d022d 0x1ac2083c0cd020d 0x83c377420d86e6 0xf841a68022847f) (w 0x1732011c18307be 0x60e0ad827906ee 0x127a125c1d5018d 0x7ec22e425788ce))) (q (q (w 0xa41a782fa84b7 0x7d60fa85e08053 0x4be14081d7025d 0x17a42c980af0b55) (w 0xe241a1819283af 0xc340e742678716 0xf7c0f08750839f 0x96c1f94271830a)) (q (w 0x28c118823d07d6 0x9041a94279842a 0x942120c2150462 0x9f60cf829d03f6) (w 0x54188843504f1 0xfd412883630502 0x4c0068215079e 0x28404d84710392)))) (q (q (q (w 0x8f411842798702 0x5211ec2150502 0xbec0a9c44302a6 0x8a41f083df069a) (w 0xf3c05186790536 0x28423881c9000e 0x9e41f942298702 0xf3c04d8229047a)) (q (w 0x5421a83108453 0xfd41f98363052e 0x11dc11d8493001a 0x4c1e782150452) (w 0x54a0e6c1c9039a 0x7441f083df069a 0x90404b86790456 0xa142498287039a))) (q (q (w 0x8a423b8075091a 0x1d610a83cf0392 0xf3c0cf827103a5 0x96a0a9c0750026) (w 0x8ac25683df086e 0x944126847703a6 0x85404b809b04fa 0xfd41b180750026)) (q (w 0x26e1e7815307e6 0x6141ef81e10469 0x74c13581f8830b 0x54c1f9809b030a) (w 0x8541e7801300ea 0xc6c0e884c88027 0xe0c26740758312 0x10dc19d823503a6)))))) (q (q (q (q (q (w 0xc6c1ef831103a2 0xf7204dc0050312 0x10cc172825701f6 0xc3c13e845d07f2) (w 0x6841fa83f3007a 0xf3c3798215039e 0xfd207dc01303e2 0x67c14e845b0622)) (q (w 0xc6c0e8823507f2 0xf3c07d80050312 0xa6c0e940fb842a 0xbdc0c282350886) (w 0x26c1f083df03a2 0x68417381890636 0xfcc1f8829d02de 0x26e0098215079e))) (q (q (w 0xfac04883f90b6d 0x3ec38d848908b2 0x26c10a83cf0de6 0xfd4135803e8123) (w 0x148410a83cf0342 0x1d2009c0910026 0x8541e7801304d6 0x10ac1134013837a)) (q (w 0x4a03ac215099a 0x83432740138816 0x24633885e10c62 0x179204dc601045d) (w 0xeaa07dc12503be 0x8bc04d830d096a 0x102c01b803e82a7 0xde01e81a104ea)))) (q (q (q (w 0xfe117809b02a6 0x3ea01bc037045d 0x2d42cf409b8026 0x190401785ed0d5e) (w 0x12d425883df02ea 0x4c1e782530816 0x26c18f834d05da 0x8bc186803f0022)) (q (w 0x6f401e80e1006e 0x59c0464011845e 0xde12f8150805f 0x67201fc26302b1) (w 0x8cc03a408d8602 0x12e1d1804a80eb 0x72a04dc1490231 0x97c0a140fb880e))) (q (q (w 0x167c05a85ec8233 0xb9c04f82488287 0x93c0cd80c9039e 0x27e0de83cf0412) (w 0x3261a881e30149 0x546161826d0b5d 0x4dc00680050021 0xcdc19983cf0412)) (q (w 0x136c0c08110800b 0xd7c193400d879e 0x104c012830b08b6 0x103417a83e08023) (w 0x189400086308223 0x1a442988518826f 0xb401583e10cb2 0x16433881090182))))) (q (q (q (q (w 0x14841f4845100fe 0x11cc10e81a506b6 0x1a5c0fb81910072 0xb3409e80170d2a) (w 0xe62f080e30cea 0x5942d982af0b01 0xe4327814102c2 0x19d413a84b50e7a)) (q (w 0x16605885b28073 0x3b407482730b5d 0xa0a003c0070486 0x1354320407f872a) (w 0x30601a87628163 0x1d52076c4070e95 0xa8c27381750d32 0x2d4102413d81f2))) (q (q (w 0x140c07641538742 0x50c135807481db 0x102c0b64159814e 0x51e1cb814682c3) (w 0x5b20b7c6ad0e69 0x56c2c041818826 0x3de020806501ee 0x42a0adc4b7054d)) (q (w 0xc74089811503aa 0x42e11c85d10a42 0x6c05980d10325 0x1a640f5838b01e6) (w 0x44e1c9851b0a3a 0x99c2a78699075d 0x6c05980d10346 0x6e13f839301e6)))) (q (q (q (w 0xbb42f2843d07b1 0x6c27386990716 0x155414780a303a6 0xe4c28683b90226) (w 0x6e0ae83cf07a6 0x17b40a181050b3e 0x1d8c00982cd0d82 0x187433484b70c22)) (q (w 0x19c422c85e10ba2 0x2c4327861908a2 0xbcc2f240b38c62 0x8ec24784af087a) (w 0x2cc082c07b0ba2 0x193c30c84590c62 0x13b406d40b38162 0x17b40a180f30036))) (q (q (w 0x98c24085fd0026 0x3540a4868f0402 0x174430e86690b3e 0x18c408284510ce2) (w 0x2c4327861908b2 0x6c36087628037 0x102431880b30b7a 0x193c30c84510ce2)) (q (w 0x6e1fd85e10162 0x6c32c84050e79 0x1cf200dc4a10bc2 0x128400d86610802) (w 0x130a00dc76d0bc2 0xadc14140b38162 0x117c15f40db8e22 0x44e1b98194820b))))))) (q (q (q (q (q (w 0x1db208ac68f0ed9 0xed401741498966 0x1140768532805f 0xbe41ed40ed8632) (w 0x2420c2c1770a82 0x159c37a84c503d2 0x14ac38485030442 0x61406d81d90a66)) (q (w 0x2e405680ed0006 0x19a418a82ef0d5e 0x193c00d83930c3a 0x41433882010162) (w 0x19640bb811504ba 0x60431840918bc2 0x1432048c1610122 0x167c05380c30896))) (q (q (w 0xe4c06680d500ea 0x17f421c826b05a2 0x193c08a814d0902 0x98c05540c38162) (w 0x24c15c82f082c3 0x134415582830aba 0x11402484e90d32 0x15341db83b90b9e)) (q (w 0x15f408b808d0aae 0x53406185d70226 0x6c1c9861d0cd2 0x196408a85e10402) (w 0x12042fe86610026 0x2c432783730872 0x41a022c1050ce2 0x1a5c131815d009e)))) (q (q (q (w 0xdcc02285bd09f2 0x4c209863109fe 0x9ac10a847f0cc2 0xe4c33a80910872) (w 0x6c2f080b10c9e 0x19c408a84810bfa 0x12842614049820a 0x4541688049011b)) (q (w 0x232024c0b1020a 0x45408280b105a2 0x19840d68658811b 0xbfc181819101f6) (w 0x3e4025813f09d6 0x41433882010726 0x4540ae82630092 0x178402780b10c9e))) (q (q (w 0x50c13584868097 0x2c42cf83ab0096 0xc5402484810bfa 0x11fc17780448097) (w 0x23410f84f904d2 0x246240804b01de 0x159c37a81e50989 0x14ac38485030442)) (q (w 0x36c00181d90a66 0xe4c177818501da 0x24e12e83730402 0x129c08b80390061) (w 0xc632c8619088e 0xe4c30e86690126 0x4542f082010036 0x2c432783730cea))))) (q (q (q (q (w 0x12042fe81050ce2 0x2b405c808d0096 0x5b405380910bda 0xc40c2807e8073) (w 0x1784100801b0726 0xdcc0468675022a 0x41433880b10c9e 0xe424085fd0096)) (q (w 0x112018c47f0cc2 0x10e427c801309fe 0x3bc23f86610062 0x12042fe83150096) (w 0x1a9c2904031811a 0xa3c02985b3048a 0x143408e836b0776 0x16040ae82010136))) (q (q (w 0x178413180d50306 0x9ac24383a90b3e 0x12424085fd0872 0x4541c980310c62) (w 0x41433880b10c9e 0x564121818c8073 0x11610a826b014e 0x51c01c824709cd)) (q (w 0x193c1c9812d008a 0x167c13182d10162 0x12413584870752 0x4542f080310c62) (w 0x10e424085fd0026 0xa6402c811c8073 0x3341448245051e 0xe42de838d0d2e)))) (q (w 0x19c410083930ba2 0x8540468675020a 0x167c0ae85e104c6 0x10e413584870752) (w 0x18c402484810bfa 0x2c432781150062 0x3982da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(1,1823994134176776196),(2,631419546256508787772532121769),(3,38552297555138740928982142557407461509),(4,42207857199131128194006553185926529172),(5,119860593524869),(6,70126220964844823924514948),(7,92915712581684),(8,5152326320370186254172037418877025),(9,127008962437301),(10,119860593524883),(11,1022421581367271574),(13,138549740249175),(17,623994323909329235072704127109),(18,1071984270166999137),(20,13423386765),(23,6936682920978659975261),(24,138549740101705),(25,2150187977402460415754767190777865),(26,127005875314838),(27,26598766346961997491544072),(28,138549740101684),(31,84628054292737532555853841),(36,138554102841431),(40,631412290967281878703436603527),(42,761166618121928791),(46,70126220757662197494333593),(47,65289410679057909577621637),(52,4706014259679983407852216439144582),(53,3579060207451256389661),(54,127007083397273),(55,8523220018653901873302),(56,153824911779821020458324547491185597644808),(57,2576106206630703310955231064621087),(58,7084378487253365866644),(59,515044718053547161499015979150),(60,9408884439714383716527),(61,140203236565199),(62,8523224525002106986646),(63,1531279404482240532),(71,4868293345967529398097962876371080),(74,71939646596753318401589398),(76,101710597455926),(78,6936696433976968110220),(79,42207857218949957509610924343670677636),(81,9224389954836784177335),(82,5111711971772587458231506138464396),(84,3407694903900994281742657531355155),(85,8052809885670516225224695043317785),(88,2064609),(89,139654890127552),(95,905316444572688534),(96,1135034111033000023),(99,631419546256306113692793381026),(100,5111761502976050173715964948095124),(103,1785012995462370749001016648318984),(105,99139259899807235830259720),(107,1080989268317118505),(110,1134994527540666500),(111,824242854582845526),(112,1040432130579251350),(116,4706091014078297540169694620868744),(120,17281748995341499459303909360840900616),(121,84628386293605060221018134),(122,217903743633599936059129643028),(123,46528091517395153736026444151757414422),(126,8523301086745326813319),(129,905316444572688532),(130,1974359),(133,5172638440835462553484366294696068),(134,7969822190145161552008),(135,812122821726039217393512292420),(136,8523427210626784854149),(138,16912146496),(140,1387144422915022873),(141,8191196642473344655502),(143,8523413685533043662999),(144,732891938021731965830582009881),(146,127008962543780),(147,8523328117690751852689),(148,2089056),(149,2292184663456931916257927434149913),(151,105016045478050),(152,127007083389081),(155,1638472),(156,51081285320315832734769225),(157,712768),(158,2587198179230452333467702600797886846823727112),(162,9297870667659155800117),(164,16913408087),(168,69822587350213886613987490),(169,454903698095939609),(173,2064577),(176,8052809885670516265757091689652249),(181,574474000446768720772995268740),(182,16913317975),(183,15385039451826013151252),(184,1000348642941700096957031497748),(185,124804368744580),(188,1040432130579177619),(191,11843318662559812943920),(194,12581147888161397317673),(197,810742502202318980),(199,1026919682631049348),(203,8523404687681248616600),(204,76775644847480476873769104),(212,68915449876284993033281561),(213,1144019871287582878),(217,5132024103121443067320130847703172),(218,262474118261451783078127394822),(219,6936791021115222950025),(220,594281345004146902877802709192),(222,163),(224,70124818809623892112752776),(225,1040435979809628329),(226,8560329682882506645654),(227,2150158273491163044391430960373764),(231,8560329705973458854023),(232,8560320698774136848533),(233,102266259734690),(235,810733705034907669),(237,127008962560166),(243,702640713217089569),(246,1135016517638963332),(249,250083535194077072818270707744),(250,138550880567320),(252,1076461478293684399),(259,16980033590),(261,262473514794756239832910438404),(264,7121267468501817540770),(267,571996610465446166234165280937),(269,1040432130579267720),(273,153824911779821018040030118843565664796680),(278,5111702065834015653545581921583238),(279,9798992004),(283,76171182104325591764861097),(285,1148555905367113890),(287,70124818809616195195641989),(289,86871620378757),(293,5172588922931659683374112156459170),(298,26598877081480082248466452),(301,1144046262788145343),(304,92362802372633),(306,60150848751903525773131908),(315,1139511872942481555),(319,436899197472735252),(321,1531279404549349396),(325,695754040107787248955564433428),(331,1144046262788087982),(335,127008694149304),(341,1842008532686258180),(345,14610298723676822274079),(349,97019543903250137147949076),(350,98967322140813),(351,917591),(354,860288145685758111),(357,1148522920622301349),(371,896305396087570564),(373,279803768576500777978368786449),(382,125358017388676),(388,8523301086745796616327),(392,113263121064070),(399,127008962707640),(408,15053020595190753755202),(421,1040457421494231173),(431,1144046262788169902),(432,122608969900183),(451,8560329707621518287023),(472,9335097462319832735945),(480,711652310518341665),(501,1148522920622260386),(503,16979918888),(534,7010587001310781128854),(540,1474612),(546,864783493203697717),(548,77078245444448234050519202),(558,1144046262788145326),(564,1878056576125435977),(566,8523224525002509566087),(578,7010591510957722427527),(593,38387453493345594139607071),(594,1572928),(608,786496),(611,1867876),(613,62870046267194771252543621),(614,828761849185280148),(619,225),(620,3547457),(623,3547445),(631,3547417),(635,12987016787981905879113),(638,3449129),(639,138553767559237),(647,89464680070542517336350758),(651,279804976653788186213557207060),(656,138548264091780),(660,9298190446328215314534),(666,8560329705973257527465),(676,2292179711696774792755625199009824),(682,96718234826097957221507104),(685,3023129),(695,12987016787981637361696),(707,3449161),(727,8523251547150365376681),(749,1026913079789002789),(754,129757876101316),(760,1376296),(780,130857387728993),(783,1126026915805282482),(835,1071984270166614182),(836,13490266265),(843,9408668240540568117398),(844,3416405),(851,846777897163399315),(853,127008090030249),(856,111225344864159681416273961),(859,8781695141206178586793),(863,1126024165750956215),(864,125907571761305),(865,70126220762173494038659208),(867,8523224525002509721750),(870,846777347407683732),(872,69822882502617717389164677),(874,1245208),(875,1144046262788145329),(886,3579082729849251987488),(894,16979787800),(895,1531277205525930013),(905,127557845835945),(912,92363339276341),(919,14610298737421724516418),(923,8560118009301034123397),(937,9335097462319832473764),(943,96717644530288698027540505),(944,3481897),(945,16912924759),(947,55616823417928518548480145),(948,12544920963000499445848),(949,1135034111033139287),(950,17047715927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5c2022c56f038d 0x3d426f80d10006 0xf241ac844d0aae 0x1874334836f0256) (w 0x414338801b0726 0x193c08a815d04ba 0x10c01c80b50162 0xaaa001c5e1008e)) (q (w 0x12e10583310152 0x12c1dc83450a91 0x12e05a827f0726 0x13bc2a6804501e5) (w 0x12c1c585450d32 0x19a402180470006 0x80400d83930c3a 0x178412e80310ce2))) (q (q (w 0x57408280b504fe 0xe4058864f022a 0x19641e7813c8007 0x2d4001822302ee) (w 0x2c4327839302ba 0x41433882010036 0x45401c825d0092 0x167a001c16d0bc2)) (q (w 0x18c40b680030262 0xe24085fd0062 0xc334839300a9 0x29200dc0b10c9e) (w 0x17941ef802902fa 0x17f2014c3cf0192 0x744085817504aa 0x302018c0a70176)))) (q (q (q (w 0x1bb201cc00301fe 0x87c0188029076a 0x7d401186110b3e 0x1d8a014c3cf034e) (w 0xa41768237000a 0x19641e7831f0072 0x18c41ff84030cc2 0xfec0d381f50726)) (q (w 0x130c327806b0b66 0xc0ad80b108be 0x8b2002c59f0036 0x1a240024029821a) (w 0x512002c0030b3e 0x193c1c9816702ca 0xb40f640318162 0xc408180bf021a))) (q (q (w 0x18c1d4832d065e 0xddc1b985810c62 0x6c1fd800506d6 0x7d42cf80b10c9e) (w 0x1615f8003034e 0x52c308820f0b01 0xec2de81bf029a 0x50402f802901ba)) (q (w 0x8fc2c0402980ce 0x55c0aa802b0c22 0x43401485b30196 0x10841d48103017e) (w 0x43a014c14100ce 0x19c433084ff06e6 0xe4c20e84150836 0x18c400180b10c9e))))) (q (q (q (q (w 0x12fc27b86708057 0x1bfc30886990a9a 0x18c41c983bb02ae 0x69c0fa80050052) (w 0x193c001821f0b3e 0x6e4028402d8162 0x1ec1e780230a42 0x130c33086590ece)) (q (w 0xffc20185810b7a 0x184402a815f029a 0xe4c334867102b6 0x69c0fa80290c62) (w 0x2c432780030b3e 0x1401685b30292 0xfec00d4005843e 0x1a6403f4005800a))) (q (q (w 0xac32c86310a56 0x6e001841b0842 0x5c10e80230a41 0x16f41668697090a) (w 0x14a200bc0cd01aa 0x5c07a847f05fe 0x12042fe82730986 0xe4c308825f02ba)) (q (w 0x6c00180b10c9e 0x56c32c8005016a 0x6e168813a802f 0x384066828b01e5) (w 0x12041fe85fd0cc2 0x184402a825f02ba 0x19a433880170036 0x2c432783930ba2)))) (q (q (q (w 0x52400280b50006 0xf3c011800c800b 0xffc20186610cb2 0x3633883fb0c62) (w 0x6fa00bc4b70ed9 0xfec21c827b0ed6 0x6e0018005001e 0x17f40e182cb0d85)) (q (w 0x3c1fd801b0902 0xc21c827b0986 0x6e0588017000a 0x8e0e184a90d6d) (w 0x6dc35386990ed1 0x33c07b828f09ce 0x8c2fe825901b2 0x8bc2c082190406))) (q (q (w 0x18402b832300ca 0xfec1c9801b0082 0x57426186ab0ce2 0x3c006806d0b3e) (w 0xc002843904f6 0x2c432780170c22 0x1904001c14902da 0x360cd81c0800b)) (q (w 0x492007c0ab0565 0x6440ba81db01a6 0x161c27e81af0242 0x111c3588561009e) (w 0x102410083730c32 0x6e0bd86d0802f 0x8e0e9823b0d7d 0xa014c4bd0009)))))) (q (q (q (q (q (w 0xae31f80038002 0xb631a80010c9d 0xb5a018c2070bf9 0x404c403982fe) (w 0x58c2dc403b8c22 0xe8c00b40458b56 0x11e08f8034802f 0x12624783810c3d)) (q (w 0x8c0c580a10859 0x1794092843d07d6 0x1e4024801505e6 0x4c20583cf00f6) (w 0x58c2d54015843a 0xe404285b9052a 0xdfc1c381fd0946 0xa5c321801106d6))) (q (q (w 0x10e4258832f0656 0x9422383c30026 0x10c41e780050762 0x1182008c40b0bca) (w 0x8041bb803f0ab6 0x1d7c00785b88047 0x16ac26c84ef02c6 0x118414a82930ad2)) (q (w 0x57410086150072 0x2d41cf80230af6 0x4640b08044801f 0xfe30a84ef09be) (w 0x1cbc01f85450715 0x3c1b8836f0416 0xc8400583ad011e 0xc5416883c3032e)))) (q (q (q (w 0x57430a80190e42 0x2d41cf80230af6 0xa3c051400b888e 0x117401c848d058e) (w 0x67c1b5837903a6 0x15ec00583f50652 0x2d41cf80110046 0xfbc37e820102ba)) (q (w 0xaf40c380210862 0xf4c17a81110bca 0x40de8025088e 0xf3c002840b0762) (w 0x2e00984390e42 0x1040b180370b55 0x15ea007c0890116 0xaf40ea800f05d6))) (q (q (w 0x46c0e9875302ea 0x11741af836706d2 0x128c2dc80e700de 0x190c10080b5073e) (w 0x111c1e783ef0dfa 0x10e43908001037a 0x8bc00a821d0026 0x140de80250016)) (q (w 0x2e1e7840b039e 0x9cc1a584b1013d 0x2e002840b0016 0x1892007c3cf008d) (w 0x1c841f786fd002e 0x421c800b001e 0x18ec31f8013000a 0x2e01880050002))))) (q (q (q (q (w 0x1d4c22e81870365 0x16e4071807d038a 0x18fc32182010946 0x3c1f780010e42) (w 0x2c13a86c10962 0x9422380130872 0xc4002840b079e 0xa425280050972)) (q (w 0x3e16884c08017 0x4631a80010985 0x3e094800f09ae 0x3a009c0b10c9d) (w 0x12e4009400f8016 0x86a005c00b001e 0xd8c19186d70496 0x6f429a83f3042e))) (q (q (w 0x3e0cd8273082a 0x6ac07e80e702e5 0x16bc0cd801b03aa 0xbf4093401388ea) (w 0x4c16282130486 0xccc0cd81bd0422 0x7e42d784a908ba 0x240c7401388ea)) (q (w 0x6aa004c1bd02a2 0x39c04b80090052 0x1cdc0dd830902e6 0x66c0fc84a90026) (w 0x16bc01a829f00da 0x1054389800f08ea 0x31c004401384e6 0x6fc04b81d503de)))) (q (q (q (w 0xc8c003816b0436 0x16bc00986b7061a 0xa7c01a800f08ea 0x10540de871300da) (w 0x11a003c19b04e6 0x12a4004c24908ea 0x22007c19b04e6 0x1d7a004c19b04e6)) (q (w 0x1822009c25f0576 0x183c30186050272 0x135c1d540158c16 0x105400580070e26) (w 0x77416e808a802f 0x9c26540198356 0x340df816b0332 0x38c07f810101ca))) (q (q (w 0x1b1c00b805d02f2 0xd7c1b4853508ea 0x3c0fd825b052e 0x1c4c0cd8273037a) (w 0x2c0038009082a 0x9c0438198801f 0x404132800d037e 0x1740bc80e301fe)) (q (w 0x4a006c19b037a 0xf04009c59303ae 0x135c26180110002 0x2415887130722) (w 0x1c0de821103fe 0x5421c819b082a 0x86c0418081013a 0x6ac04b86cd031e))))))) (q (q (q (q (q (w 0xe4412180eb0332 0x105410880cd0e26 0x240de812f0336 0x53c0784015800e) (w 0x15e420180af06ea 0x183c30186090b4e 0x79c00940178b1e 0x135c26180110002)) (q (w 0x13340918439002e 0x10400f805b003a 0x4cc07482c504ca 0x4bc00a80e7026a) (w 0x66c0de81ff0422 0x33417f82b10722 0xc441ae8365001a 0x1c3898009007a))) (q (q (w 0x2ca008c41504e6 0x4e139807704ee 0xf340b482770985 0x640a8818f0026) (w 0x6ec03482e701ce 0x6f400680110e6e 0xccc004819b04e6 0x1c4c188836506ba)) (q (w 0x3601e8007082a 0x6f417381790755 0x4600384150e26 0x44121817b00b9) (w 0x3422484b5059a 0x1a1c1b0803d08de 0x3c35b83f3012a 0x9cc0cd80070012)))) (q (q (q (w 0x1e20a81bd0016 0x1e00382070bfa 0x2f406f846d045d 0x12004c215018a) (w 0x1c2f8400d8962 0x9ac05a8438801f 0x4e0b7851a8023 0x14443b081b50a1d)) (q (w 0x80400982d5044a 0x145c14982910c76 0x1014111804302ba 0x176c31b839f0027) (w 0x2c1f380110006 0x10e4129802b000e 0xec007803104d6 0x9d436a803104de))) (q (q (w 0xcc0d8400f8062 0x13ec2aa82d50a1e 0x80420281770a36 0x54c00584c68023) (w 0xa3c0174015826e 0x53400881f308d2 0x42407180df0b72 0x29c05b85ab02ce)) (q (w 0x10402682830af6 0x11141008071030a 0x437e863b0c0a 0x131c0bb82ef000a) (w 0x4dc06b83e7073a 0xc4015800f002a 0x6014800b000e 0x98405a80130c09))))) (q (q (q (w 0x121c2c984bd0722 0x5dc20983e700da 0x2c003802b098e 0xc320800f0002) (w 0x1ca000c0070be2 0xdcc1ce85b9029a 0x1d4312828f01c6 0x164c004806d0462)) (q (w 0xa430281a90402 0x17c400182150c86 0x3c000800d0872 0xac01880070016) (w 0x12000c4d7005a 0x190a000c0010972 0x12c4000847d0006 0x12c43214001800a))) (q (w 0x423c8638800b 0x18641000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h47 h59 h62 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1200,Z2654,Z4066⟩,⟨Z391,(R u85 Z1475 85),(R u59 (R u57 Z3015 57) 59),Z391⟩,⟨Z600,Z1770,Z3514,Z600⟩,⟨Z924,(R u121 Z2109 121),(R Z3916 u62 62),Z924⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1310 u25 25) u58 58),(R u124 Z2693 124),Z4101⟩,⟨(R u65 Z447 65),Z1538,Z3211,(R u65 Z447 65)⟩,⟨Z702,Z1849,Z3619,Z702⟩,⟨Z982,(R u42 Z2238 42),Z3939,Z982⟩⟩,⟨⟨Z141,Z1375,Z2802,(R (R Z4131 u62 62) u107 107)⟩,⟨Z496,Z1580,(R u128 (R u124 Z3309 124) 128),Z496⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z3712,Z777⟩,⟨Z1041,(R Z2429 u107 107),Z3984,Z1041⟩⟩,⟨⟨Z183,Z1408,(R Z2883 u64 64),(R Z4152 u62 62)⟩,⟨Z543,(R u37 (R u1 Z1666 1) 37),Z3341,Z543⟩,⟨Z804,(R u101 Z1995 101),Z3828,Z804⟩,⟨(R u85 Z1111 85),(R Z2591 u122 122),(R Z4032 u62 62),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1219,Z2666,Z4071⟩,⟨Z402,(R u85 Z1490 85),(R u121 Z3132 121),Z402⟩,⟨Z612,Z1788,Z3521,Z612⟩,⟨Z929,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3921,Z929⟩⟩,⟨⟨(R u65 Z68 65),Z1325,(R u101 (R u85 Z2736 85) 101),Z4106⟩,⟨Z462,Z1545,(R u128 Z3246 128),Z462⟩,⟨Z722,Z1867,Z3645,Z722⟩,⟨Z1001,(R u124 Z2269 124),Z3949,Z1001⟩⟩,⟨⟨Z157,(R Z1389 u123 123),Z2811,Z4135⟩,⟨(R Z507 u106 106),Z1596,Z3319,(R Z507 u106 106)⟩,⟨Z784,(R u101 Z1934 101),Z3756,Z784⟩,⟨(R u85 Z1062 85),(R (R Z2460 u47 47) u64 64),Z4000,(R u85 Z1062 85)⟩⟩,⟨⟨Z189,Z1423,(R u128 Z2900 128),(R Z4158 u62 62)⟩,⟨Z555,(R u101 (R u65 Z1703 65) 101),Z3434,Z555⟩,⟨Z826,(R u101 Z2000 101),Z3832,Z826⟩,⟨(R u21 Z1142 21),Z2627,(R Z4040 u107 107),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1230,Z2679,(R Z4077 u62 62)⟩,⟨Z406,Z1501,(R u121 Z3144 121),Z406⟩,⟨Z645,(R Z1813 u107 107),Z3568,Z645⟩,⟨Z936,Z2223,Z3928,Z936⟩⟩,⟨⟨Z87,(R Z1337 u122 122),Z2753,(R Z4112 u62 62)⟩,⟨(R u42 Z472 42),Z1553,(R u128 (R u124 Z3291 124) 128),(R u42 Z472 42)⟩,⟨(R Z747 u47 47),(R u37 (R Z1888 u5 5) 37),Z3658,(R Z747 u47 47)⟩,⟨Z1015,(R u101 Z2317 101),Z3957,Z1015⟩⟩,⟨⟨Z172,(R Z1393 u123 123),Z2837,Z4140⟩,⟨Z516,Z1606,Z3325,Z516⟩,⟨Z789,(R u101 Z1941 101),Z3761,Z789⟩,⟨(R u85 Z1069 85),Z2537,(R Z4014 u62 62),(R u85 Z1069 85)⟩⟩,⟨⟨Z288,Z1428,(R u121 Z2940 121),(R Z4163 u62 62)⟩,⟨Z587,Z1735,Z3467,Z587⟩,⟨(R u85 (R u65 Z873 65) 85),Z2025,Z3875,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1158 85),(R Z2641 u123 123),Z4050,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R u124 Z2687 124),Z4086⟩,⟨(R u65 Z437 65),Z1532,(R u128 Z3188 128),(R u65 Z437 65)⟩,⟨Z651,Z1842,Z3614,Z651⟩,⟨Z970,Z2228,Z3933,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2796,(R Z4126 u107 107)⟩,⟨(R u42 Z479 42),Z1561,(R u128 (R u124 Z3301 124) 128),(R u42 Z479 42)⟩,⟨Z772,(R u101 Z1894 101),Z3670,Z772⟩,⟨Z1036,(R u42 Z2340 42),(R Z3971 u107 107),Z1036⟩⟩,⟨⟨Z178,Z1400,Z2850,(R Z4146 u62 62)⟩,⟨Z522,(R u128 Z1636 128),Z3333,Z522⟩,⟨Z794,(R u37 Z1970 37),Z3776,Z794⟩,⟨(R u85 Z1106 85),(R (R Z2562 u49 49) u58 58),Z4019,(R u85 Z1106 85)⟩⟩,⟨⟨Z300,Z1434,(R u59 (R u57 Z3010 57) 59),Z300⟩,⟨Z591,(R Z1759 u106 106),Z3508,Z591⟩,⟨Z920,Z2044,Z3903,Z920⟩,⟨(R u85 Z1168 85),(R Z2646 u123 123),Z4058,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1202,Z2659,Z4067⟩,⟨Z396,(R u85 Z1481 85),(R u128 (R u124 Z3095 124) 128),Z396⟩,⟨Z604,Z1773,Z3515,Z604⟩,⟨Z925,(R (R Z2112 u106 106) u107 107),Z3917,Z925⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1311 u25 25) u58 58),Z2696,Z4102⟩,⟨(R u65 Z450 65),Z1539,(R (R (R Z3235 u47 47) u61 61) u64 64),(R u65 Z450 65)⟩,⟨Z718,Z1853,Z3620,Z718⟩,⟨Z983,Z2241,Z3942,Z983⟩⟩,⟨⟨Z149,Z1378,Z2803,(R Z4132 u107 107)⟩,⟨Z497,Z1584,(R u128 Z3314 128),Z497⟩,⟨Z780,(R u37 Z1910 37),Z3713,Z780⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2435,Z3988,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z184,Z1411,(R Z2884 u64 64),Z4153⟩,⟨Z544,(R u37 (R u1 Z1672 1) 37),Z3424,Z544⟩,⟨Z805,(R u101 Z1996 101),Z3829,Z805⟩,⟨(R u85 Z1112 85),(R Z2592 u122 122),Z4033,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,(R u124 Z2675 124),Z4073⟩,⟨Z403,(R u85 Z1493 85),(R u121 Z3137 121),Z403⟩,⟨Z614,Z1797,Z3524,Z614⟩,⟨Z930,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3923,Z930⟩⟩,⟨⟨(R u65 Z69 65),Z1328,(R u101 (R u85 Z2742 85) 101),Z4108⟩,⟨(R u42 Z463 42),Z1546,(R u128 Z3247 128),(R u42 Z463 42)⟩,⟨Z723,Z1868,Z3653,Z723⟩,⟨Z1010,(R (R Z2271 u106 106) u107 107),(R Z3951 u107 107),Z1010⟩⟩,⟨⟨Z158,(R Z1390 u123 123),Z2814,Z4136⟩,⟨(R Z510 u106 106),Z1597,Z3320,(R Z510 u106 106)⟩,⟨Z786,(R u101 Z1936 101),Z3758,Z786⟩,⟨(R u85 Z1064 85),(R Z2461 u64 64),Z4004,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,(R u124 Z1424 124),(R u128 Z2905 128),(R Z4159 u62 62)⟩,⟨(R Z560 u107 107),(R u101 (R u65 Z1704 65) 101),Z3436,(R Z560 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3854,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),Z2630,Z4045,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1232,(R u124 Z2681 124),Z4078⟩,⟨(R u1 Z408 1),Z1511,(R u121 Z3150 121),(R u1 Z408 1)⟩,⟨Z647,(R Z1817 u107 107),Z3569,Z647⟩,⟨Z962,(R u42 Z2224 42),(R Z3930 u107 107),Z962⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u122 122),Z2790,Z4113⟩,⟨(R u42 Z474 42),Z1556,(R u128 (R u124 Z3295 124) 128),(R u42 Z474 42)⟩,⟨Z756,(R u101 Z1889 101),Z3660,Z756⟩,⟨Z1016,(R u101 Z2320 101),(R Z3959 u62 62),Z1016⟩⟩,⟨⟨Z174,Z1394,Z2838,Z4142⟩,⟨Z517,(R Z1630 u64 64),Z3327,Z517⟩,⟨Z790,Z1957,Z3762,Z790⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2541,Z4015,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z290,(R u124 Z1429 124),(R u121 Z2941 121),Z4164⟩,⟨Z588,Z1750,Z3500,Z588⟩,⟨(R u85 (R u65 Z875 65) 85),Z2028,Z3880,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1159 85),(R Z2642 u123 123),Z4053,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1274 121),(R u124 Z2688 124),Z4094⟩,⟨(R u65 Z441 65),Z1533,(R u128 Z3198 128),(R u65 Z441 65)⟩,⟨Z656,Z1843,Z3615,Z656⟩,⟨Z971,Z2230,Z3935,Z971⟩⟩,⟨⟨(R u65 Z128 65),Z1369,Z2797,(R Z4127 u107 107)⟩,⟨Z486,Z1562,(R u128 (R u124 Z3302 124) 128),Z486⟩,⟨Z773,(R u101 Z1895 101),Z3680,Z773⟩,⟨Z1037,(R u42 Z2342 42),Z3976,Z1037⟩⟩,⟨⟨Z179,Z1402,Z2851,Z4147⟩,⟨Z538,(R u128 Z1641 128),Z3335,Z538⟩,⟨Z795,(R Z1983 u47 47),Z3780,Z795⟩,⟨(R u85 Z1107 85),(R (R Z2565 u49 49) u58 58),(R Z4024 u107 107),(R u85 Z1107 85)⟩⟩,⟨⟨Z331,(R u124 Z1435 124),(R u59 (R u57 Z3011 57) 59),Z331⟩,⟨Z593,(R Z1760 u106 106),Z3509,Z593⟩,⟨Z921,Z2050,(R Z3908 u107 107),Z921⟩,⟨(R u85 Z1170 85),Z2647,Z4060,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,Z2660,(R Z4069 u107 107)⟩,⟨Z400,(R u85 Z1482 85),(R u128 (R u124 Z3096 124) 128),Z400⟩,⟨Z606,Z1774,Z3517,Z606⟩,⟨Z927,(R u42 Z2135 42),Z3918,Z927⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1312 u25 25) u58 58),(R u37 (R u21 Z2710 21) 37),(R Z4104 u107 107)⟩,⟨Z455,Z1543,(R u128 Z3241 128),Z455⟩,⟨Z719,Z1859,Z3632,Z719⟩,⟨Z985,(R u124 Z2266 124),Z3943,Z985⟩⟩,⟨⟨Z151,Z1381,Z2804,Z4133⟩,⟨Z499,Z1591,Z3317,Z499⟩,⟨Z781,(R u37 Z1911 37),Z3715,Z781⟩,⟨(R u85 Z1060 85),(R (R Z2456 u47 47) u64 64),(R Z3997 u107 107),(R u85 Z1060 85)⟩⟩,⟨⟨Z186,Z1421,(R Z2885 u64 64),Z4154⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z3432,Z546⟩,⟨Z808,(R u101 Z1997 101),Z3830,Z808⟩,⟨(R u21 Z1130 21),(R Z2593 u122 122),Z4034,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2676,Z4074⟩,⟨Z404,Z1496,(R u121 Z3138 121),Z404⟩,⟨Z616,Z1801,Z3563,Z616⟩,⟨Z932,(R (R u42 Z2143 42) u58 58),Z3924,Z932⟩⟩,⟨⟨(R u65 Z70 65),Z1331,(R u101 (R u85 Z2745 85) 101),Z4109⟩,⟨(R u42 Z469 42),Z1548,Z3252,(R u42 Z469 42)⟩,⟨Z724,Z1869,Z3654,Z724⟩,⟨Z1011,Z2276,Z3953,Z1011⟩⟩,⟨⟨Z160,(R Z1391 u123 123),Z2816,Z4137⟩,⟨Z512,Z1598,Z3321,Z512⟩,⟨Z787,(R u101 Z1937 101),Z3759,Z787⟩,⟨(R u85 Z1066 85),(R u128 Z2480 128),Z4008,(R u85 Z1066 85)⟩⟩,⟨⟨Z285,Z1425,Z2908,Z4160⟩,⟨(R Z562 u107 107),Z1712,Z3437,(R Z562 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2016,Z3861,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),Z2636,(R Z4048 u62 62),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1265 121),(R u124 Z2682 124),(R Z4083 u107 107)⟩,⟨(R u1 Z411 1),Z1512,(R u128 Z3186 128),(R u1 Z411 1)⟩,⟨Z648,Z1818,Z3570,Z648⟩,⟨Z967,(R u42 Z2225 42),Z3931,Z967⟩⟩,⟨⟨(R u65 Z116 65),(R Z1339 u122 122),Z2791,(R Z4124 u107 107)⟩,⟨(R u42 Z475 42),Z1557,(R u128 (R u124 Z3296 124) 128),(R u42 Z475 42)⟩,⟨Z762,(R u101 Z1890 101),Z3665,Z762⟩,⟨Z1022,Z2329,Z3960,Z1022⟩⟩,⟨⟨Z175,Z1395,Z2839,Z4143⟩,⟨Z519,(R Z1631 u64 64),Z3328,Z519⟩,⟨Z792,Z1958,Z3763,Z792⟩,⟨(R u85 Z1103 85),Z2557,Z4016,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u124 Z1430 124),(R u121 Z2943 121),(R Z4167 u62 62)⟩,⟨Z589,Z1754,Z3501,Z589⟩,⟨Z883,Z2030,Z3881,Z883⟩,⟨(R u85 Z1166 85),(R Z2644 u123 123),(R Z4055 u107 107),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1277 121),(R u124 Z2691 124),(R Z4099 u62 62)⟩,⟨(R u65 Z443 65),Z1536,(R u128 Z3199 128),(R u65 Z443 65)⟩,⟨(R Z670 u69 69),Z1844,Z3616,(R Z670 u69 69)⟩,⟨Z972,(R u42 Z2234 42),Z3936,Z972⟩⟩,⟨⟨(R u65 Z129 65),Z1372,Z2798,(R Z4128 u107 107)⟩,⟨Z488,Z1563,(R u128 (R u124 Z3303 124) 128),Z488⟩,⟨Z775,(R u101 Z1896 101),Z3707,Z775⟩,⟨Z1039,Z2365,(R Z3979 u62 62),Z1039⟩⟩,⟨⟨Z181,Z1405,Z2856,Z4148⟩,⟨Z539,(R u128 Z1642 128),Z3337,Z539⟩,⟨Z796,(R u101 Z1985 101),Z3824,Z796⟩,⟨(R u85 Z1108 85),(R Z2588 u122 122),Z4026,(R u85 Z1108 85)⟩⟩,⟨⟨Z335,(R u124 Z1436 124),(R u59 (R u57 Z3012 57) 59),Z335⟩,⟨Z595,(R Z1763 u106 106),Z3510,Z595⟩,⟨Z922,Z2058,Z3910,Z922⟩,⟨(R u85 Z1171 85),Z2648,(R Z4063 u62 62),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2663,Z4070⟩,⟨Z401,(R u85 Z1488 85),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z401⟩,⟨Z609,Z1783,Z3519,Z609⟩,⟨Z928,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3919,Z928⟩⟩,⟨⟨(R u65 Z67 65),(R Z1314 u58 58),(R u37 (R u21 Z2716 21) 37),Z4105⟩,⟨Z459,Z1544,(R u128 Z3245 128),Z459⟩,⟨Z721,Z1865,Z3635,Z721⟩,⟨Z989,(R u124 Z2268 124),Z3946,Z989⟩⟩,⟨⟨Z155,Z1384,Z2806,Z4134⟩,⟨Z502,Z1592,Z3318,Z502⟩,⟨Z783,(R u101 Z1932 101),Z3716,Z783⟩,⟨(R u85 Z1061 85),(R (R Z2458 u47 47) u64 64),(R Z3998 u107 107),(R u85 Z1061 85)⟩⟩,⟨⟨Z187,Z1422,(R u128 Z2887 128),Z4155⟩,⟨Z550,(R u101 (R u65 Z1698 65) 101),Z3433,Z550⟩,⟨Z814,(R u101 Z1998 101),Z3831,Z814⟩,⟨(R u21 Z1140 21),Z2594,Z4035,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1225,Z2677,Z4075⟩,⟨Z405,Z1500,(R u121 Z3143 121),Z405⟩,⟨Z617,Z1810,Z3564,Z617⟩,⟨Z934,(R (R Z2192 u41 41) u47 47),Z3925,Z934⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u122 122),(R u101 (R u85 Z2746 85) 101),Z4110⟩,⟨Z471,Z1550,(R Z3263 u123 123),Z471⟩,⟨Z741,Z1870,Z3656,Z741⟩,⟨Z1014,(R u101 Z2316 101),Z3956,Z1014⟩⟩,⟨⟨Z161,(R Z1392 u123 123),Z2832,(R Z4139 u62 62)⟩,⟨Z513,Z1603,Z3322,Z513⟩,⟨Z788,(R u101 Z1938 101),Z3760,Z788⟩,⟨(R u85 Z1068 85),(R u121 Z2516 121),(R Z4013 u62 62),(R u85 Z1068 85)⟩⟩,⟨⟨Z287,(R u124 Z1427 124),(R u121 Z2939 121),Z4161⟩,⟨Z565,(R u42 Z1726 42),Z3439,Z565⟩,⟨(R u85 (R u65 Z868 65) 85),Z2019,Z3868,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),Z2639,Z4049,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),Z2683,(R Z4084 u107 107)⟩,⟨(R u65 Z434 65),Z1527,(R u128 Z3187 128),(R u65 Z434 65)⟩,⟨Z650,Z1839,Z3608,Z650⟩,⟨Z969,(R u42 Z2227 42),Z3932,Z969⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),Z2792,(R Z4125 u107 107)⟩,⟨(R u42 Z478 42),Z1560,(R u128 (R u124 Z3297 124) 128),(R u42 Z478 42)⟩,⟨Z771,(R u101 Z1891 101),Z3668,Z771⟩,⟨Z1029,(R u42 Z2330 42),Z3963,Z1029⟩⟩,⟨⟨Z177,Z1399,Z2849,Z4144⟩,⟨Z521,(R Z1632 u64 64),Z3331,Z521⟩,⟨Z793,(R u37 Z1959 37),Z3764,Z793⟩,⟨(R u85 Z1104 85),Z2560,Z4018,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u124 Z1433 124),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z298 u69 69)⟩,⟨Z590,Z1757,Z3505,Z590⟩,⟨Z898,Z2031,Z3896,Z898⟩,⟨(R u85 Z1167 85),(R Z2645 u123 123),Z4056,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,Z2692,(R Z4100 u62 62)⟩,⟨(R u65 Z446 65),Z1537,(R Z3209 u122 122),(R u65 Z446 65)⟩,⟨Z671,Z1846,Z3618,Z671⟩,⟨Z980,(R u42 Z2236 42),(R Z3938 u62 62),Z980⟩⟩,⟨⟨(R u65 Z130 65),Z1373,Z2799,(R Z4129 u107 107)⟩,⟨Z491,Z1579,(R u128 (R u124 Z3308 124) 128),Z491⟩,⟨Z776,(R u101 Z1898 101),Z3708,Z776⟩,⟨Z1040,Z2375,Z3980,Z1040⟩⟩,⟨⟨Z182,Z1406,Z2859,Z4149⟩,⟨Z541,(R u128 Z1650 128),Z3339,Z541⟩,⟨Z797,(R u101 Z1987 101),Z3827,Z797⟩,⟨(R u85 Z1109 85),(R Z2589 u122 122),Z4029,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u124 Z1440 124),(R u59 (R u57 Z3013 57) 59),(R Z349 u69 69)⟩,⟨Z598,Z1765,Z3512,Z598⟩,⟨Z923,Z2061,Z3913,Z923⟩,⟨Z1182,Z2653,Z4064,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
