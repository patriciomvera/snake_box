import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139105000063164) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 117658213859356) (lf 53328528744465) (lf 53328528744465)) (lf 33539064504349) (lf 14698569883)) (node (node (lf 92918464454791) (lf 3244315) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (lf 105015642808479) (lf 59930430971941)) (node (node (lf 14161240211) (lf 3342663) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 127008023044231) (lf 2056427)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 11363716799950764785684) (lf 53331750395921) (lf 8389599349))) (node (node (node (lf 1089541) (lf 1148553160883421374) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 117658348077086) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 53332689936415)) (node (node (lf 112710479126669) (lf 3424553) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716705222823) (lf 12214362166) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1892455)) (node (node (lf 12147990677) (lf 3539287) (lf 12147990677) (lf 12147990677)) (node (lf 11745419407) (lf 139653412798566) (lf 11745419407) (lf 11745419407)) (lf 1695949) (lf 69826438291535)) (node (node (lf 85837127663781805736230924) (lf 3408255) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11437512784544503578646) (lf 15101206673) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3227907) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 1597475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 123710025097375)) (node (node (lf 96217938927759) (lf 3375413) (lf 96217938927759) (lf 96217938927759)) (node (lf 385069) (lf 126456722931776) (lf 385069) (lf 385069)) (lf 680003) (lf 57731273498665)) (node (node (lf 47832447049751) (lf 3408225) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 7315497029) (lf 16040960177)) (node (node (lf 86441664234464075638292494) (lf 123154966773776) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719541) (lf 14094467220) (lf 136905708339384))) (node (node (node (lf 10134610055) (lf 3293453) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 16912449571) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 8657838173)) (node (node (lf 6493974569610265067656) (lf 3350935) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094009381) (lf 1925315) (lf 4094009381) (lf 4094009381)) (lf 15369543813) (lf 16712016101)) (node (node (lf 2214797335) (lf 3178857) (lf 2214797335) (lf 2214797335)) (lf 1466419) (lf 6375989319) (lf 1007699)) (node (node (lf 18144022470681) (lf 15301640216) (lf 18144022470681) (lf 18144022470681)) (lf 4094124083) (lf 9076798001593970114710) (lf 16846119099)))) (node (node (node (node (lf 548883) (lf 69826438225983) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 15771861020) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 53332555816989)) (node (node (lf 9731907717) (lf 3490077) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707362447522) (lf 12080144436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7084410014100092207262) (lf 107598382910851810972958756)) (node (node (lf 29138736029715) (lf 3293515) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 14027382921) (lf 13429720636300764741676)) (node (node (lf 981886983952621714) (lf 3506553) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916265447589) (lf 1712335) (lf 8389566517))) (node (node (node (lf 4630618117) (lf 70927023841345) (lf 4630618117) (lf 4630618117)) (node (lf 811043) (lf 15771877406) (lf 811043) (lf 811043)) (lf 106115557138589) (lf 69825364451359)) (node (node (lf 112711552966797) (lf 3195179) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121808009) (lf 125356540198966) (lf 97318121808009) (lf 97318121808009)) (lf 106115557171361) (lf 108203214755541699262988326)) (node (node (lf 17044108140563) (lf 3277145) (lf 17044108140563) (lf 17044108140563)) (node (lf 8781505959783715618958) (lf 16913358972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1695939) (lf 13503584176538449985582)) (node (node (lf 103914654638229) (lf 3539327) (lf 103914654638229) (lf 103914654638229)) (lf 105015777091735) (lf 6107619411) (lf 16712130743))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 14362632278) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 140202699612319)) (node (node (lf 113811198697607) (lf 3506485) (lf 113811198697607) (lf 113811198697607)) (node (lf 1532077) (lf 138551351017536) (lf 1532077) (lf 1532077)) (lf 1728707) (lf 1621361843598311464)) (node (node (lf 100615985488019) (lf 3375461) (lf 100615985488019) (lf 100615985488019)) (lf 11879702673) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 122606352326811) (lf 10469212184) (lf 122606352326811) (lf 122606352326811)) (lf 136902151184567) (lf 6376054855) (lf 2056315))) (node (node (node (lf 13355901063) (lf 3457297) (lf 13355901063) (lf 13355901063)) (node (lf 56627600613383) (lf 98967321215016) (lf 56627600613383) (lf 56627600613383)) (lf 106115691405495) (lf 123710025113761)) (node (node (lf 7674638256168252850312) (lf 3473729) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 90673421238059478307602444) (lf 16913031292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 56630151012359) (lf 2040041)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 7449731087) (lf 111830139851395718072385586)) (node (node (lf 18144022437905) (lf 16643981336) (lf 18144022437905) (lf 18144022437905)) (lf 12819341499) (lf 8120967193) (lf 70926889492541)))) (node (node (node (node (lf 1335429) (lf 115457138711704186097745982) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 10603487262) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 68725987057693)) (node (node (lf 1155085) (lf 3522847) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 125356405981236) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 130307766132901)) (node (node (lf 29138736029701) (lf 3211601) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243471) (lf 15772450916) (lf 4228243471) (lf 4228243471)) (lf 127557309087940) (lf 15906676909)) (node (node (lf 51129237069845) (lf 3375485) (lf 51129237069845) (lf 51129237069845)) (lf 846777897163571364) (lf 14027448465) (lf 8121147495))) (node (node (node (lf 9463472261) (lf 70926889590881) (lf 9463472261) (lf 9463472261)) (node (lf 1859747) (lf 11274616867) (lf 1859747) (lf 1859747)) (lf 139101174472861) (lf 105784551419033653416149022)) (node (node (lf 17043571204103) (lf 3326251) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716705222793) (lf 136351656640566) (lf 101716705222793) (lf 101716705222793)) (lf 869299194305118384) (lf 9076870068535266394310)) (node (node (lf 47830836387863) (lf 3178845) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622097) (lf 139654620758136) (lf 35737416622097) (lf 35737416622097)) (lf 1925339) (lf 17114718415)) (node (node (lf 846764701413228684) (lf 85771570872336) (lf 846764701413228684) (lf 846764701413228684)) (lf 105015642742935) (lf 1761491) (lf 16577781975))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 15302156388) (lf 99517413499013) (lf 99517413499013)) (lf 35738356146207) (lf 140202699514015)) (node (node (lf 44533509398543) (lf 3424567) (lf 44533509398543) (lf 44533509398543)) (node (lf 1532067) (lf 15033172035) (lf 1532067) (lf 1532067)) (lf 1679557) (lf 15638257893)) (node (node (lf 118208171532423) (lf 3506533) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766673) (lf 13758931085) (lf 974965)) (node (node (lf 122606218076311) (lf 11274616856) (lf 122606218076311) (lf 122606218076311)) (lf 136901614280873) (lf 103367511432038389123694614) (lf 8523833435))) (node (node (node (lf 13745036271623) (lf 3293463) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 13087604776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372703) (lf 123709957996704)) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 14430101703) (lf 1925227)) (node (node (lf 50029859659795) (lf 3342703) (lf 50029859659795) (lf 50029859659795)) (lf 12550840499) (lf 14966972615) (lf 2023603)) (node (node (lf 53328528793617) (lf 10469269532) (lf 53328528793617) (lf 53328528793617)) (lf 12819325083) (lf 6376104027) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 100066161770526) (lf 123708011454609) (lf 123708011454609)) (lf 68723570745373) (lf 69825498701915)) (node (node (lf 9887797121270329483268) (lf 3227943) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10920940888539839889416) (lf 136351522422836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11806492703664705503264) (lf 1062977070778040484)) (node (node (lf 10537312403) (lf 3359063) (lf 10537312403) (lf 10537312403)) (node (lf 11879702695) (lf 15435915366) (lf 11879702695) (lf 11879702695)) (lf 127557309071496) (lf 139104127590605)) (node (node (lf 51129237020685) (lf 3506557) (lf 51129237020685) (lf 51129237020685)) (lf 846777897163456660) (lf 15101206733) (lf 8523800663))) (node (node (node (lf 11074117765) (lf 14167680482238421270592) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 12214255651) (lf 55528894308389) (lf 55528894308389)) (lf 139100905906333) (lf 123710025162959)) (node (node (lf 9961593105863934074886) (lf 3211569) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8560081976655523119240) (lf 13087801408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869298094524989600) (lf 9076870068535266164902)) (node (node (lf 30238650327059) (lf 3211615) (lf 30238650327059) (lf 30238650327059)) (lf 35737416572945) (lf 6241787981) (lf 140203773452463)) (node (node (lf 52229017165847) (lf 105562780467216) (lf 52229017165847) (lf 52229017165847)) (lf 9076653869361651925142) (lf 14430134419) (lf 2039929))) (node (node (node (lf 9597689991) (lf 3490055) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1335403) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 1843297)) (node (node (lf 82209907429036952849072136) (lf 3391803) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288703013) (lf 15435874371) (lf 3288703013) (lf 3288703013)) (lf 1613957) (lf 15638257833)) (node (node (lf 963857191810515078) (lf 3424615) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953460905) (lf 5436465223) (lf 1007735)) (node (node (lf 8191210140627843104918) (lf 548888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424628740264) (lf 999917328870719638) (lf 16980599003))) (node (node (node (lf 22541666164741) (lf 3473689) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 6913040483)) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 12684992653) (lf 136353804124246) (lf 12684992653) (lf 12684992653)) (lf 14430036103) (lf 1007723)) (node (node (lf 102815008792731) (lf 3506547) (lf 102815008792731) (lf 102815008792731)) (lf 6863008549520194945170) (lf 14966972559) (lf 1859795)) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 104576584825608357357961242) (lf 139105067180221))))) (node (node (node (node (node (lf 286725) (lf 16980476092) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 123155772080156) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 16846119067)) (node (node (lf 9731907719) (lf 3277083) (lf 9731907719) (lf 9731907719)) (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 59930162274341)) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 15033262176) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363716796102272647188) (lf 1513262256791076940) (lf 8121131109))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (lf 139100906021045) (lf 69825498701855)) (node (node (lf 112711552868493) (lf 3457321) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 13087719478) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 57731273252903)) (node (node (lf 12147925125) (lf 3178841) (lf 12147925125) (lf 12147925125)) (node (lf 16040452263) (lf 16643981419) (lf 16040452263) (lf 16040452263)) (lf 1679555) (lf 69826438291503)) (node (node (lf 88521223397525) (lf 3441023) (lf 88521223397525) (lf 88521223397525)) (lf 11437512780695877238806) (lf 1712273) (lf 17114800375))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1335363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 140202833862815)) (node (node (lf 113810124972175) (lf 3391797) (lf 113810124972175) (lf 113810124972175)) (node (lf 10994736881380318609442) (lf 12885778496) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 811075) (lf 66527500754985)) (node (node (lf 47832446984199) (lf 3490145) (lf 47832446984199) (lf 47832446984199)) (lf 11879702697) (lf 7315628109) (lf 15638077617)) (node (node (lf 86441664369572614550798358) (lf 15771762704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974313) (lf 14094467220) (lf 16712122552))) (node (node (node (lf 11208351879) (lf 3244303) (lf 11208351879) (lf 11208351879)) (node (lf 56628003282983) (lf 16912769148) (lf 56628003282983) (lf 56628003282983)) (lf 69823216607263) (lf 6510321697)) (node (node (lf 7674566190327676371080) (lf 3375425) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7315234853) (lf 16643981379) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 1908965)) (node (node (lf 1677910025) (lf 3260777) (lf 1677910025) (lf 1677910025)) (lf 3691421747) (lf 7449731143) (lf 1007667)) (node (node (lf 18144022470673) (lf 15435874328) (lf 18144022470673) (lf 18144022470673)) (lf 4228341787) (lf 8120967255) (lf 9372081034554964132026)))) (node (node (node (node (lf 9518817198302440767492) (lf 115457138711704186634747998) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954589) (lf 136349911810076) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 68725718605853)) (node (node (lf 11342520453) (lf 3522845) (lf 11342520453) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 13087703092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 107598678058756990325784612)) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 15637995657) (lf 13429788191944845393964)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 103916265447573) (lf 14027448465) (lf 7852564533))) (node (node (node (lf 2483200005) (lf 70927023808609) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 136350046027806) (lf 1351843) (lf 1351843)) (lf 139101174472885) (lf 69825364418639)) (node (node (lf 918828891648401540) (lf 3244331) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104984289445) (lf 126456051843126) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 108203214782563847118569510)) (node (node (lf 30238247673875) (lf 3293529) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 17046683755) (lf 1450033) (lf 1450033)) (lf 1794255) (lf 17114718439)) (node (node (lf 6936696433977169445004) (lf 3211649) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 135802505339063) (lf 5839151123) (lf 17114783975))) (node (node (node (lf 4764803079) (lf 3326211) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 15033172003) (lf 99517145063557) (lf 99517145063557)) (lf 35738356211759) (lf 140202699579599)) (node (node (lf 927828394321764486) (lf 3522869) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1925293) (lf 139650862661696) (lf 1925293) (lf 1925293)) (lf 1859779) (lf 1621361843598295080)) (node (node (lf 118208171532435) (lf 3391845) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 15906513101) (lf 130857723101360)) (node (node (lf 88521357582479) (lf 10603446296) (lf 88521357582479) (lf 88521357582479)) (lf 136901614297257) (lf 6376054807) (lf 8523849851))) (node (node (node (lf 13356032135) (lf 3522833) (lf 13356032135) (lf 13356032135)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 15101313232)) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686309) (lf 17046683715) (lf 11879686309) (lf 11879686309)) (lf 56630687883271) (lf 16712016041)) (node (node (lf 17044376608787) (lf 3211631) (lf 17044376608787) (lf 17044376608787)) (lf 3691405331) (lf 14027448519) (lf 2056439)) (node (node (lf 35736342749209) (lf 16912449560) (lf 35736342749209) (lf 35736342749209)) (lf 12685107379) (lf 189124053827670) (lf 68726792364093)))) (node (node (node (node (lf 1597573) (lf 115457138711701987074490430) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 10940039198) (lf 106113677893777) (lf 106113677893777)) (lf 33538661785629) (lf 68725718491165)) (node (node (lf 15944059559941) (lf 3178789) (lf 15944059559941) (lf 15944059559941)) (node (lf 26940786647049) (lf 126455917625396) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779502624) (lf 128108474179749)) (node (node (lf 29139004465157) (lf 3293521) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 114362498449544) (lf 16980484301)) (node (node (lf 51131384569883) (lf 3391869) (lf 51131384569883) (lf 51131384569883)) (lf 846777897163571348) (lf 15101206733) (lf 8121147479))) (node (node (node (lf 10000343173) (lf 70926889590849) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 11275624488) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 123710025195735)) (node (node (lf 25840603766799) (lf 3391789) (lf 25840603766799) (lf 25840603766799)) (node (lf 128105521225897) (lf 138550679928886) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305118368) (lf 9076870068535266394278)) (node (node (lf 30238247673863) (lf 3244381) (lf 30238247673863) (lf 30238247673863)) (node (lf 35737416605737) (lf 139654889193596) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173398220994) (lf 17114718383)) (node (node (lf 846763051944411276) (lf 86871082516496) (lf 846763051944411276) (lf 846763051944411276)) (lf 135802505322663) (lf 1794259) (lf 16577781943))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 15435874339) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 8265145767599913156766)) (node (node (lf 26939175837705) (lf 3473719) (lf 26939175837705) (lf 26939175837705)) (node (lf 1925307) (lf 15033983072) (lf 1925307) (lf 1925307)) (lf 15369609413) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 3539301) (lf 118209782210711) (lf 118209782210711)) (lf 12953460909) (lf 15906480269) (lf 1007733)) (node (node (lf 105014032031887) (lf 12080021528) (lf 105014032031887) (lf 105014032031887)) (lf 136902151184553) (lf 122609976533143) (lf 8523833403))) (node (node (node (lf 22541666164743) (lf 3375385) (lf 22541666164743) (lf 22541666164743)) (node (lf 88859811120685952352403462) (lf 117659019165736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117047) (lf 123709957996704)) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 893035)) (node (node (lf 10404369013426366930962) (lf 3482023) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12148170899) (lf 16040714439) (lf 2056419)) (node (node (lf 53330676293663) (lf 10940022812) (lf 53330676293663) (lf 53330676293663)) (lf 12550824091) (lf 6241869907) (lf 114852675792889672121417788)))) (node (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 1335443) (lf 1335443)) (node (lf 864779649745649808) (lf 105563719991326) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187765) (lf 53332690034719)) (node (node (lf 9887797121271134789636) (lf 3309863) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 10920940892388331929608) (lf 138550545711156) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 11806492703664571285536) (lf 1044961022799544484)) (node (node (lf 12147925139) (lf 3424599) (lf 12147925139) (lf 12147925139)) (node (lf 12819243183) (lf 15772467302) (lf 12819243183) (lf 12819243183)) (lf 647245) (lf 139104127590573)) (node (node (lf 51131384569877) (lf 3539325) (lf 51131384569877) (lf 51131384569877)) (lf 1499191) (lf 123709085556881) (lf 8523800631))) (node (node (node (lf 13221601413) (lf 3162371) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 12215148598) (lf 55528088969221) (lf 55528088969221)) (lf 7084401006900703232156) (lf 140202833862871)) (node (node (lf 87420906365063) (lf 3309873) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560118005452542083208) (lf 117660629778496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 9076870067985174806694)) (node (node (lf 47832446984211) (lf 3244383) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681343016) (lf 7315529805) (lf 140203773255855)) (node (node (lf 17044242358287) (lf 9664225296) (lf 17044242358287) (lf 17044242358287)) (lf 9076626847213796245654) (lf 14698569875) (lf 8658034793))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1925283) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 6510338141)) (node (node (lf 82209907429036952849055752) (lf 3522875) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094042157) (lf 15436636262) (lf 4094042157) (lf 4094042157)) (lf 15369543813) (lf 16712016103)) (node (node (lf 963870386419851410) (lf 3457383) (lf 963870386419851410) (lf 963870386419851410)) (lf 11879653521) (lf 6376005711) (lf 974931)) (node (node (lf 8191210140627843104910) (lf 1597464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1116998273120780456) (lf 1108007568553951382) (lf 16980598971))) (node (node (node (lf 22541666230281) (lf 3490073) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 11275165736) (lf 100616656707719) (lf 100616656707719)) (lf 105015911309471) (lf 15504023779)) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 15503777927) (lf 1941739)) (node (node (lf 120407194837147) (lf 3539315) (lf 120407194837147) (lf 120407194837147)) (lf 1482805) (lf 16040714383) (lf 1859763)) (node (node (lf 35736342732817) (lf 105563585773596) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026805) (lf 14967070931) (lf 16980590828))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 286727) (lf 286727)) (node (lf 53330676293649) (lf 125354795368476) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 1126021967331868826)) (node (node (lf 11342520455) (lf 3293467) (lf 11342520455) (lf 11342520455)) (node (lf 127005875298439) (lf 100067638165556) (lf 127005875298439) (lf 127005875298439)) (lf 140200551833759) (lf 107598678076773038304280644)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 15772418144) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 93091568025196665124454420) (lf 1513254010252525584) (lf 8121131061))) (node (node (node (lf 1409359877) (lf 70927023841401) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 125354929586206) (lf 319523) (lf 319523)) (lf 139100906021021) (lf 69825364451415)) (node (node (lf 112710479093893) (lf 3522857) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104984289447) (lf 117659958689846) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 108203214782563847118798918)) (node (node (lf 810733704834072708) (lf 3211609) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040583343) (lf 16644923512) (lf 16040583343) (lf 16040583343)) (lf 1794253) (lf 69826438094895)) (node (node (lf 103914654638235) (lf 3473791) (lf 103914654638235) (lf 103914654638235)) (lf 11437512784544503480342) (lf 15101206673) (lf 16712130791))) (node (node (node (lf 1006706695) (lf 3260675) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 1597603) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 140202699612375)) (node (node (lf 113811198713999) (lf 3424565) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433773) (lf 15772155968) (lf 1433773) (lf 1433773)) (lf 1614019) (lf 66527500738601)) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783057) (lf 7315496973) (lf 130857723298000)) (node (node (lf 86441664369572614550798350) (lf 136349106503696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297269) (lf 1605780) (lf 136905708339384))) (node (node (node (lf 13355835527) (lf 3293455) (lf 13355835527) (lf 13355835527)) (node (lf 30239321546759) (lf 17046683683) (lf 30239321546759) (lf 30239321546759)) (lf 96111964126363120197550110) (lf 8657838161)) (node (node (lf 7674638247921714299016) (lf 3408193) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7315365933) (lf 16644595832) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 15638241449)) (node (node (lf 2214797333) (lf 3309933) (lf 2214797333) (lf 2214797333)) (lf 3959857203) (lf 5302181903) (lf 811059)) (node (node (lf 35736342749213) (lf 876568) (lf 35736342749213) (lf 35736342749213)) (lf 8254906427) (lf 6510272537) (lf 2072701)))) (node (node (node (node (lf 1106053) (lf 115457138711704186634747966) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 138548935098396) (lf 106113677910161) (lf 106113677910161)) (lf 35738221912093) (lf 68725987057741)) (node (node (lf 11342585993) (lf 3359007) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 117659824472116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 107598678076771388835266596)) (node (node (lf 15944596496389) (lf 3490125) (lf 15944596496389) (lf 15944596496389)) (node (lf 3154436111) (lf 126459138850916) (lf 3154436111) (lf 3154436111)) (lf 15638077637) (lf 16980484325)) (node (node (lf 18143888236565) (lf 3187075) (lf 18143888236565) (lf 18143888236565)) (lf 101716973625493) (lf 15101206735) (lf 2023543))) (node (node (node (lf 4630683653) (lf 70927023808577) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (lf 106115557073053) (lf 69825364418591)) (node (node (lf 918828892453707908) (lf 3260715) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716168319113) (lf 12214689846) (lf 101716168319113) (lf 101716168319113)) (lf 106115288670369) (lf 108203214782563297027211302)) (node (node (lf 17044108140551) (lf 3391835) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737416622121) (lf 17047576702) (lf 35737416622121) (lf 35737416622121)) (lf 1925327) (lf 16040911055)) (node (node (lf 720662262378037388) (lf 3342721) (lf 720662262378037388) (lf 720662262378037388)) (lf 101717107859607) (lf 6107586579) (lf 17114783959))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 15033720928) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 122609976598687)) (node (node (lf 927837191354310790) (lf 3359031) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532079) (lf 14362001475) (lf 1532079) (lf 1532079)) (lf 1613893) (lf 15638257893)) (node (node (lf 118209782145171) (lf 3424613) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 14027432077) (lf 130857454665904)) (node (node (lf 122606352326807) (lf 286744) (lf 122606352326807) (lf 122606352326807)) (lf 106115288703145) (lf 5839052823) (lf 8389615707))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 105564391079976) (lf 56628540137479) (lf 56628540137479)) (lf 140200686117051) (lf 123709957996704)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 17047249022) (lf 12685025453) (lf 12685025453)) (lf 12027664488512300269574) (lf 1908905)) (node (node (lf 32437673631771) (lf 3244399) (lf 32437673631771) (lf 32437673631771)) (lf 92484965266054652776169490) (lf 14966989007) (lf 2023651)) (node (node (lf 53328528793625) (lf 17046683672) (lf 53328528793625) (lf 53328528793625)) (lf 12685107355) (lf 189124053745688) (lf 114852675792889672658419804)))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 92369580261406) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810925) (lf 12839366271999406604316)) (node (node (lf 24740957921293) (lf 3195173) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920688686960707141640) (lf 12080472116) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806492703664705601584) (lf 130307497435301)) (node (node (lf 10182728842672787832836) (lf 3227987) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468943) (lf 138553766936676) (lf 7449468943) (lf 7449468943)) (lf 127556637982856) (lf 16980484269)) (node (node (lf 51129505521685) (lf 3416479) (lf 51129505521685) (lf 51129505521685)) (lf 828761849185206420) (lf 1712333) (lf 8121147447))) (node (node (node (lf 11074084997) (lf 70926889394241) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 12080021539) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 140202833862875)) (node (node (lf 43432789811215) (lf 3457327) (lf 43432789811215) (lf 43432789811215)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305052832) (lf 8781695141208057757862)) (node (node (lf 47830433718279) (lf 3293533) (lf 47830433718279) (lf 47830433718279)) (lf 26941055115281) (lf 1679437) (lf 16040714415)) (node (node (lf 846764701413179532) (lf 9663963152) (lf 846764701413179532) (lf 846764701413179532)) (lf 7010591510958326464662) (lf 1728659) (lf 16577650871))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 125906229436549) (lf 15436374118) (lf 125906229436549) (lf 125906229436549)) (lf 69823350956063) (lf 9371954918371161129118)) (node (node (lf 82209907429028706310520840) (lf 3506487) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1053944579064430754) (lf 15301640259) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 13758931077) (lf 16712016103)) (node (node (lf 118209782145159) (lf 3359079) (lf 118209782145159) (lf 118209782145159)) (lf 11879686289) (lf 1062963875027648652) (lf 958547)) (node (node (lf 7010483411371519295630) (lf 12214255640) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 864792845495992488) (lf 135804653068439) (lf 8255135803))) (node (node (node (lf 13745036271621) (lf 3408153) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059377319) (lf 123156577386536) (lf 100617059377319) (lf 100617059377319)) (lf 106115691307167) (lf 15101198496)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 11611185293) (lf 14362173526) (lf 11611185293) (lf 11611185293)) (lf 13893165191) (lf 909419)) (node (node (lf 10404369013426501148690) (lf 3359091) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550856883) (lf 13893165199) (lf 2056403)) (node (node (lf 18143888220177) (lf 92369446043676) (lf 18143888220177) (lf 18143888220177)) (lf 16845856923) (lf 6241869851) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505680) (lf 10603749406) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557187741) (lf 69825498701911)) (node (node (lf 86321394720901) (lf 3375401) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920940892388331913224) (lf 139650057355316) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691421873) (lf 1062975421309026468)) (node (node (lf 99516339626117) (lf 3473751) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 85835946946058649289785356) (lf 3359103) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11437260579116744491030) (lf 14027432081) (lf 7986798679))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 12885426211) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 123710025162911)) (node (node (lf 96216999387271) (lf 3326257) (lf 96216999387271) (lf 96216999387271)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 565315) (lf 1908841)) (node (node (lf 30238650327047) (lf 3318163) (lf 30238650327047) (lf 30238650327047)) (lf 11215841098488869093392) (lf 5436448781) (lf 9372022478413690945710)) (node (node (lf 34636696870935) (lf 13087408144) (lf 34636696870935) (lf 34636696870935)) (lf 9076653869361651826838) (lf 1720516) (lf 13872528070710259515496))) (node (node (node (lf 11208302727) (lf 3178765) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 16643981347) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638307647519) (lf 53332690051105)) (node (node (lf 114910844559501) (lf 3211583) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702989) (lf 1925187) (lf 3288702989) (lf 3288702989)) (lf 15369609413) (lf 136904835915945)) (node (node (lf 963870386419851398) (lf 3506535) (lf 963870386419851398) (lf 963870386419851398)) (lf 12953460881) (lf 7449747535) (lf 974899)) (node (node (lf 8191210140627843072142) (lf 14362001432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1116998273120764072) (lf 1108003719927611542) (lf 17114816731))) (node (node (node (lf 9739988966106397196292) (lf 3522841) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 15771959336) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 8634112179769926238370)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 15906218125) (lf 139652339056726) (lf 15906218125) (lf 15906218125)) (lf 127008023109831) (lf 1958123)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 1712209) (lf 1728691)) (node (node (lf 53330676293661) (lf 10469531676) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 16846151899) (lf 139105000063164))))) (node (node (node (node (node (lf 286739) (lf 70927023726655) (lf 286739) (lf 286739)) (node (lf 88521357631633) (lf 126454307012636) (lf 88521357631633) (lf 88521357631633)) (lf 35738221977645) (lf 68725987057755)) (node (node (lf 92918464454789) (lf 3440925) (lf 92918464454789) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 105565196386356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551768223) (lf 107598678076773038304280612)) (node (node (lf 15944596496403) (lf 3244363) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719375) (lf 136354475212896) (lf 3288719375) (lf 3288719375)) (lf 13356277897) (lf 68726792429613)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 11363716799950764670996) (lf 15101206735) (lf 8389566565))) (node (node (node (lf 4630585349) (lf 70927023841377) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 126454441230366) (lf 417827) (lf 417827)) (lf 106115557138605) (lf 52232909938719)) (node (node (lf 112711552835717) (lf 3162411) (lf 112711552835717) (lf 112711552835717)) (node (lf 128105521160359) (lf 123157516910646) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 108203214782563847118798886)) (node (node (lf 1237015) (lf 3227993) (lf 1237015) (lf 1237015)) (node (lf 16040452239) (lf 16912449643) (lf 16040452239) (lf 16040452239)) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 103914386186381) (lf 3506559) (lf 103914386186381) (lf 103914386186381)) (lf 93696104730988573316399126) (lf 1728595) (lf 16712130775))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 14362001443) (lf 95119098552453) (lf 95119098552453)) (lf 35738356244511) (lf 122610245099679)) (node (node (lf 96217938911367) (lf 3473717) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417379) (lf 136352327729216) (lf 1417379) (lf 1417379)) (lf 1630403) (lf 1621361843598311524)) (node (node (lf 84023517546408279781031942) (lf 3539297) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460911) (lf 100344827939109294114897932) (lf 130857723297968)) (node (node (lf 86441664369572614550765582) (lf 139647641436176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288719529) (lf 1761367) (lf 16712007864))) (node (node (node (lf 11208417415) (lf 3326223) (lf 11208417415) (lf 11208417415)) (node (lf 56628540153895) (lf 17046986878) (lf 56628540153895) (lf 56628540153895)) (lf 96114251522628260181950494) (lf 106390194929471084095471648)) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7315234829) (lf 16912449603) (lf 7315234829) (lf 7315234829)) (lf 47834057990151) (lf 16712016101)) (node (node (lf 10330320810210796666888) (lf 3342701) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 7449862223) (lf 679987)) (node (node (lf 53328528793629) (lf 1925144) (lf 53328528793629) (lf 53328528793629)) (lf 94905178124558541550665754) (lf 8120885273) (lf 68727732019261)))) (node (node (node (node (lf 1204357) (lf 115457138711704186634616894) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 139648446742556) (lf 123705863954577) (lf 123705863954577)) (lf 68723839311917) (lf 53332555702301)) (node (node (lf 756683911430455428) (lf 3490079) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 107598678076773038304034852)) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 15301697636) (lf 7449468967) (lf 7449468967)) (lf 14027366537) (lf 15906676941)) (node (node (lf 51129505521691) (lf 3219847) (lf 51129505521691) (lf 51129505521691)) (lf 103915996881045) (lf 123709085573265) (lf 8523817079))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (lf 139101174472877) (lf 69825364353055)) (node (node (lf 1171471) (lf 3309867) (lf 1171471) (lf 1171471)) (node (lf 128105521160357) (lf 15772074038) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 128108608413863)) (node (node (lf 30238650343447) (lf 3490139) (lf 30238650343447) (lf 30238650343447)) (node (lf 26941189333009) (lf 138555109113976) (lf 26941189333009) (lf 26941189333009)) (lf 1794243) (lf 16040911023)) (node (node (lf 846764701413228692) (lf 9663873040) (lf 846764701413228692) (lf 846764701413228692)) (lf 135802102669463) (lf 12470404365078690807826) (lf 17114783927))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130181) (lf 15301640227) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956087) (lf 140202699579551)) (node (node (lf 1187857) (lf 3408183) (lf 1187857) (lf 1187857)) (node (lf 1925295) (lf 14362894422) (lf 1925295) (lf 1925295)) (lf 1459208065340948484) (lf 136904835916005)) (node (node (lf 100615985488007) (lf 3457381) (lf 100615985488007) (lf 100615985488007)) (lf 11879686313) (lf 15906480325) (lf 129757943038128)) (node (node (lf 87421577519247) (lf 1335320) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184565) (lf 52232641372183) (lf 8389615675))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 11274838056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 15101313184)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 11879686285) (lf 123159664394326) (lf 11879686285) (lf 11879686285)) (lf 12027736546106338197510) (lf 16712016041)) (node (node (lf 50029859676187) (lf 3285391) (lf 50029859676187) (lf 50029859676187)) (lf 12282405043) (lf 16040730831) (lf 2023635)) (node (node (lf 35736342749201) (lf 86871887822876) (lf 35736342749201) (lf 35736342749201)) (lf 16845873339) (lf 1794139) (lf 114852675792889672658419772)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (node (lf 123708011454621) (lf 98966650126366) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 1826911)) (node (node (lf 42333143965709) (lf 3211559) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940892388331929636) (lf 15772057652) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 11806492703664705601568) (lf 1062977070778040516)) (node (node (lf 99516339626131) (lf 3342675) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122137102) (lf 139653278580836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 127557309087880) (lf 15906480301)) (node (node (lf 51131384602653) (lf 3441021) (lf 51131384602653) (lf 51131384602653)) (lf 846776247694688404) (lf 14027432081) (lf 8523800679))) (node (node (node (lf 13221568645) (lf 70926620958785) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 12080930868) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 123710025195679)) (node (node (lf 43432789794823) (lf 3178801) (lf 43432789794823) (lf 43432789794823)) (node (lf 8560118009301034123428) (lf 12885450816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194036617376) (lf 9076843046387410583718)) (node (node (lf 47832447000599) (lf 3342685) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 5436448837) (lf 140203773452495)) (node (node (lf 1302559) (lf 10939924496) (lf 1302559) (lf 1302559)) (lf 9076653869361651925158) (lf 14698602707) (lf 9372063017957162926262))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6641602578041397330052) (lf 1925155) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 9371950412022486253726)) (node (node (lf 82209907429036952849072140) (lf 3522871) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1417261) (lf 15302418532) (lf 1417261) (lf 1417261)) (lf 1876165) (lf 1908967)) (node (node (lf 819742003734659206) (lf 3408231) (lf 819742003734659206) (lf 819742003734659206)) (lf 106114751733905) (lf 1695823) (lf 958515)) (node (node (lf 8191075032088930599054) (lf 12885426200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1116998273120780468) (lf 1108007568553951430) (lf 17114833147))) (node (node (node (lf 22541129293829) (lf 3424537) (lf 22541129293829) (lf 22541129293829)) (node (lf 96218610196615) (lf 125355600674856) (lf 96218610196615) (lf 96218610196615)) (lf 140200686117039) (lf 1859683)) (node (node (lf 10403094675) (lf 3293509) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 15772336214) (lf 15906218149) (lf 15906218149)) (lf 15503909063) (lf 876643)) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (lf 12282388627) (lf 16040845519) (lf 2056371)) (node (node (lf 35736342732825) (lf 98966515908636) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029082) (lf 6376087635) (lf 114852675792886373586534460)))) (node (node (node (node (lf 873787397950718084) (lf 1148555359906676926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1008911880453079196) (lf 13087522846) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472891) (lf 69825498701903)) (node (node (lf 95118293082253) (lf 3408169) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824421) (lf 105565330604086) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 1062977070777794724)) (node (node (lf 10537312389) (lf 3490135) (lf 10537312389) (lf 10537312389)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437512784544503578662) (lf 1843409) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3195139) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 12886237248) (lf 55528894275589) (lf 55528894275589)) (lf 9298023808194401632412) (lf 140202833862863)) (node (node (lf 113809185431687) (lf 3227955) (lf 113809185431687) (lf 113809185431687)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 581699) (lf 66527500755045)) (node (node (lf 47830836371463) (lf 3375457) (lf 47830836371463) (lf 47830836371463)) (lf 11215908654132681342992) (lf 6241755205) (lf 16040960209)) (node (node (lf 52228882915351) (lf 117657408552976) (lf 52228882915351) (lf 52228882915351)) (lf 9076653868811560468630) (lf 1720468) (lf 16712122600))) (node (node (node (lf 13355786375) (lf 3244301) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 16644333688) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 6510338081)) (node (node (lf 97317584773257) (lf 3277119) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315267629) (lf 1597547) (lf 7315267629) (lf 7315267629)) (lf 13758931077) (lf 15638257833)) (node (node (lf 1677910037) (lf 3539303) (lf 1677910037) (lf 1677910037)) (lf 7084346957107568115856) (lf 5436465167) (lf 1007715)) (node (node (lf 1318945) (lf 15033171992) (lf 1318945) (lf 1318945)) (lf 4228358203) (lf 1108007568553853078) (lf 17114816699))) (node (node (node (lf 9740061023700435124228) (lf 3162395) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774343) (lf 136350717116456) (lf 127004935774343) (lf 127004935774343)) (lf 140200551866527) (lf 1876069)) (node (node (lf 14161207443) (lf 3293511) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 125359358771296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 118211393151111) (lf 1925347)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 11363716799950764785700) (lf 53331750412305) (lf 1126035161941164210)) (node (node (lf 35736342700049) (lf 13087506460) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311931) (lf 14967070875) (lf 16980590780))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2cd60f2844d092d 0xed61da87710779 0x47412884330731 0x2cde1b783b8877b) (w 0x2ce608e824b0731 0x118459dc7cb101d 0xbd40d54b3d8f36 0x11dc16a4b3f85e6)) (q (w 0x1d84407446d88da 0x26544a5475b8eb6 0x2ae2a880aa9297 0x2d063d6864b0bad) (w 0x23325a1c99f1231 0x2d1e4398b45933e 0x2d2631188271679 0x25045a5c9951325))) (q (q (w 0x2b405f80e4969b 0x1dd440c40bf8a66 0xfb40c44b4f8ede 0xe825a8c1ad036a) (w 0x23545a9c80f0ec6 0x247c42888531346 0x18dc29948519236 0x1dd42df491b8c82)) (q (w 0xe825abc7fb16ab 0x2d6e0a08b5986c6 0x176a5aec7d70ff5 0x267c4ce4b5f8f5a) (w 0x6aa5b1c99116c3 0x177a5b2c177022e 0x13c42ecc5d90ede 0x13642e04b678c72)))) (q (q (q (w 0x1dd45b5c12316d3 0x2dbe087838096db 0x2dc63b387550812 0x1fea5b9c3d10f89) (w 0x8445164b758ed6 0xb525bbcb091592 0x1a92235c46b08ea 0x267c4bf4b798cf2)) (q (w 0x1f5c3ff4b7b933a 0x28ac1088ac696fb 0x26144434b7f960e 0x26544724887918a) (w 0x2e0e37487c69703 0x19aa5c2c98f1209 0x10ac5be4b878b3e 0x275c4f589ed1713))) (q (q (w 0x26744cf893e9717 0x215c4ba8768971b 0x2e3e3d287c492eb 0x20b44074b918db6) (w 0x2e5624382d49727 0x2d7a462c9851189 0x1b25cbc5b10c9e 0x11e440e406d89f2)) (q (w 0x2d144604b998c9e 0x2e7637787c69737 0x2e7e3d784850771 0x275a5d0c70d0d2d) (w 0x2e8e4ea89d1078e 0x230a4a1c9451285 0x2e5c5984ba59702 0x1ed41dc4b9795f2))))) (q (q (q (q (w 0x2ea627b85dc974f 0x27444eb83d313d1 0x27441e689d69757 0x2ebe26885bc975b) (w 0x177a5d8c7d70ff9 0x177e3d6864f09f2 0x9141268b1105a9 0x13e42ec4bb38456)) (q (w 0x2ede227880e976b 0x2ed25dcc3d11739 0x267c4714bbb8c76 0x2efe35f8afe977b) (w 0x238a5e0c59f0a2d 0x1dc41c94bc3968a 0x2f1e1a582d4978b 0xc36188830d073d))) (q (q (w 0xe7a188c4d10b89 0x167c33a4bc9919a 0x2f3605481b09797 0x20025e7c3630705) (w 0x1d5c1be4bd18e06 0x1e9c57e437d870e 0x1ea43e243878f46 0x200a5eac6ef17a7)) (q (w 0x21244384bd78e1a 0x214e42988889093 0x147c457893d1211 0x1e9c3e148718586) (w 0x2f6613d83ba9113 0xe4a5edc7a90f85 0x2f7e08d8bdd86e6 0x7a5f0c3590961)))) (q (q (q (w 0x9141cc4be389f2 0x2f9e21587fe97cb 0x22c25f4c3f90ffd 0x2602458c2c3109a) (w 0x16fa5f5c8c3132a 0x1ebc1dc4bed8b62 0x2fc63b2868a97df 0x2cc25f9c4370ffd)) (q (w 0x1f6c16a4bf58f32 0x199c5c68b3c97ef 0x14542a48516971b 0x2fee17582d497f3) (w 0x7a5fec9951185 0x200a572ca5f15ca 0x25144644bff8e26 0x300e27c85dc9803))) (q (q (w 0x301626881190b89 0x301e13e87b30d71 0xb52604c2750769 0x2ef44ce4c0b88fa) (w 0x1efa607c499181b 0x20bc4f68c118f46 0x304e4f487c71756 0x2f8a60ac68d13c1)) (q (w 0x1c0c4014be3898e 0x30664c28982982f 0x30763de8c1b91ce 0x18cc5da4c1f8932) (w 0x308e4cf89549843 0x1f444074c259292 0x30a63ec8604984f 0x1f0a457c8af0585)))))) (q (q (q (q (q (w 0x9fc15e4c2b8f46 0x15cc39e4c2d8dbe 0x30c62a78744985f 0x30ce2dd817d0c09) (w 0x30d638a834f0e9d 0x230c1d0884f119d 0x1e543c28bcf06c6 0x284c50f801e986f)) (q (w 0x30e63da83ba943f 0x30ee116822f1476 0x30f637683590579 0x265a61fcbc3092d) (w 0x1fc41c088c5918a 0x1e240878611082e 0x310e4c289969883 0x26fa622c6110fe1))) (q (q (w 0xf144ea4c478672 0x113c1cf4c4993a6 0x113c61f839e9897 0x2e044c94c4d8f36) (w 0x1efa627c4971703 0x1abe3578c518f4a 0x314e450898511cd 0x235c2e888551241)) (q (w 0x315e26b869a98ab 0x316626885950a31 0x25aa62dc1f31395 0x1c9c62ec51f170a) (w 0x3186119829698bf 0x318e0f984550931 0x2342632c7d71031 0xe7c468c9a3130a)))) (q (q (q (w 0x25f44204c67901e 0xb52634c00b1156 0x26144504c6b886a 0x31ae2118c6a9143) (w 0x31b642789930fe1 0x1a1a637c36306fd 0x5ec3024c718ebe 0x31d6227849898e7)) (q (w 0x38a63bc363073d 0x10e416a4c798142 0x21344254425884a 0x21361b981029097) (w 0xe4c23d82f305a9 0x31ee1b78b37072a 0x247a63ec3750efd 0x45c5ee491f928a))) (q (q (w 0x31fe11c829697bb 0x319a640c37505a9 0x1f643bf4c83889e 0x321e10489ca990b) (w 0x319a644c7030e89 0x209c3cd862308c2 0x11a42594c8b8f96 0x323e3878696991b)) (q (w 0x125a648cc4f0fe1 0x324e1c08ba5974a 0x1d1c2b587170a65 0x1d122b5c4c70e9a) (w 0x2d6a64ac74d05e2 0x325438e4b5b8f42 0x1f7c16a4c978e8a 0x326e5c087ee9933))))) (q (q (q (q (w 0x11aa43ec85510f9 0x82425c84b7085a 0x210c420800a993b 0x210e42b8bc89083) (w 0x215e18f83190961 0x1d1c3a6854b0e39 0x327e0bc81d89793 0x1fb2650c8b112e1)) (q (w 0x32041dc4ca38a82 0xe42640c22d0506 0x21544524ca586de 0x235e42a88d6914b) (w 0xb0a42ac8551195 0x94c65248cb98d2 0x22ae45582c298d3 0x147a653c765073d))) (q (q (w 0x106c16a4907920e 0x10cc21082d49953 0x1f743248c729957 0x32be3868698995b) (w 0xe4a658c94b113d 0xbcc1c94cb3807a 0x312e3cd8c4a996b 0x2cda65bc3c51949)) (q (w 0x1c6c34c4cb9878a 0x1e6c09783a49977 0x32fe3b1880e997b 0x20ee41e883b0015) (w 0x228a41ec4611979 0x1c0464c48a392e6 0x32f603d89be9933 0x14ca660c411092d)))) (q (q (q (w 0x261443b4cc382f6 0x33161ba83f690ef 0xe72663c7d71035 0x2a921cec3a50eba) (w 0x28621d2cabb0792 0xbec21d4cc98262 0x1c9c2248ca09997 0x3336405880f0626)) (q (w 0xe8a48ccbbd1231 0x4142df4bbd86c6 0x3346270869a999f 0x313422787571921) (w 0x5dc0d74cd38f96 0x335e04f80e699ab 0x33661c087630fe1 0x213e42788c31326))) (q (q (w 0xe0243fc98d10fd 0x39a461c87b1802 0x13842e2499386aa 0x16d41bb877e9803) (w 0x4640bb810299b7 0x337e23f882299bb 0x1e244cc88c919b1 0x320e3cd8c829333)) (q (w 0x6ba66cc99f1139 0x2e941bf4ce182f6 0x338e2d885da974b 0xfce1fa83f30efd) (w 0xfd628f8b851271 0x337a21ec3ed0879 0xce424d49398fbe 0x32a62138ca8970b))))))) (q (q (q (q (q (q (w 0xe0266fc2f3087d 0x2f0c1ce4ce59736 0x15d46614ce78932 0x131c48d81dd03b2) (w 0x330e31e866c8aeb 0x1702674c4cd0b89 0x7dc24d4ceb8b62 0x16e43bf4ced8822)) (q (w 0x33c64cf894899df 0x203a466c685119a 0x1a1a679c62d08aa 0x1d1a67ac3830eca) (w 0x1f1267bc74d0a96 0x5c0ac4cf98dd2 0x1a441c84cfb8036 0x1f0c3b587710ffa))) (q (q (w 0x1b843e04cfd8f8e 0x33fe1a384b68f83 0x21c2680c5a10a25 0x2672681c16d02de) (w 0x167c289499d99e2 0x34164c289a299e3 0x341e16282c90915 0x3426007800d02b1)) (q (w 0x2532685c09f0369 0x343e3f78d0d9886 0x32da688c6390bad 0x175a659c36f1966) (w 0x1772689c5b70c66 0x1ed40a68d158b72 0x34660a68ae49a2f 0x10b416a4d1b80ce)))) (q (q (q (w 0xd4c16a441d883a 0x34761a984b8885b 0xe42479c98f11e5 0x347e164837104b2) (w 0xeea690c2170971 0x21c2691c06900d6 0x1462692c7210e46 0x19ec3594d278b3e)) (q (w 0x34ae3168b3c9a53 0xe9a696c7670ba1 0x268c46988150ec6 0x25644ad898512e6) (w 0x12e4237841c874f 0x10746464d2f896e 0x34bc1a9834705aa 0x34c61a38ca8991b))) (q (q (w 0x19d268ec4271a39 0xe9c3534d338b26 0x25364c2894c874f 0x25624a8c94512a1) (w 0x246c50b4d059a0a 0x11aa48dca8b152e 0x34d625984b906a6 0x19ca4adc97312b5)) (q (w 0x18e43394d378b1a 0x33644aa4d398b1a 0x33660598d0292ab 0x5ac05880b31195) (w 0x78c0e181c702da 0x253e4b9894e8167 0xe541c983e919bd 0x34ee060832899bf))))) (q (q (q (q (w 0x12e4234846f0859 0xa0c1db442d8966 0x260e62189829a7b 0x310e33c84e30d51) (w 0xfda69fc46905a9 0x11cc1db417982f2 0x13343454d418f5e 0xcc01a83989a87)) (q (w 0xec403382869a8b 0x1c343fe4d47863e 0x352e3fe8b289a93 0x20325fdc31b17f5) (w 0x1dcc40d4d4d9342 0x33fa6a7c7ab0d76 0x1cac40c4d5188da 0x1b8c2cf874c9aa7))) (q (q (w 0x355e2a980ac9aab 0x340a425c84b0015 0x78c0cf81a1012a 0x356e1338b1c9ab3) (w 0x17626aec7ab0d65 0x1ec435b4d5f8c66 0xeea6b0c67b0d9a 0x11bc6544d63850a)) (q (w 0x7726b2c4b9096e 0x2ec0744d678182 0x35ae3cc8cf29ad3 0x302a6b6c3e90915) (w 0x9541ca4c0b8906 0x35c619183b69adf 0xdbc59b831f0775 0x1dac3ed82d5063f)))) (q (q (q (w 0x35d633c86a69ae7 0x2cda69ec7b31a79 0xc7c6b64d778f66 0x32d41ca4d6d966e) (w 0x2d7e31d8b5e996b 0x2cda476c8ef11d9 0xe40da4d799816 0x35f633c86a89af7)) (q (w 0xe4c18f8c7b1ad9 0xce44e24d7f86de 0x35e63d78d789b03 0x360e3e588290fe1) (w 0x361623987af166d 0x9626c3cc991035 0x36261ca85c109ae 0x145a6c5cc250d15))) (q (q (w 0x21ea6c6c59f0dae 0x18c070495192a2 0x540ad4d8f80ba 0x11ac25b415b82ba) (w 0x26144ac415d8422 0xb542378cfe92b3 0x1a5a4c2c42f083e 0x19ba67fc70f09a6)) (q (w 0x107c16a4d918c2e 0xb342204d93885e 0x1ddc40d4441858a 0x365e33d86b09b2b) (w 0x2032448c8ef1121 0x1e4c5fa4d998f96 0x366e27d8d8c97eb 0x27e2679c7cb19e5)))))) (q (q (q (q (q (w 0x32626cecab30822 0x367e410881d0e66 0x368658f8411140d 0x303e6798455181d) (w 0x1cac49c8b951b3d 0x34c42164b958f56 0x11fc40e4d319aca 0x20826b2cc9905aa)) (q (w 0x2cea40fc81f0ed6 0xbd412c48218c5a 0xec05540398072 0x351e1168d468157) (w 0xa2201cc22b0071 0x8bc1bc4289845a 0x1f8e38087e286f3 0x140a39ec6fd0e79))) (q (q (w 0x132c33e4503898e 0xa1e11682868cfb 0xa2a146c22d0519 0x1bec38e428b845a) (w 0x96611582588e3b 0x96a12bc22b04ad 0x8ac12e425b8456 0x30be37e8c2e84bb)) (q (w 0x1efa65cc7a91971 0xf046c24da38f4e 0x2fee1158bfa9b0b 0x1c22385c6f30e15) (w 0x89413747098de6 0x9ce112827284df 0xdb2138c22504e1 0x13042d7436d844e)))) (q (q (q (w 0x13b625f84ec8b5f 0x902277c4bf09dd 0x1bd439442418446 0x133e25e84ce8e53) (w 0x90a393c6f50e4d 0x1e145e742438446 0x177e0a885de979f 0x32ca616c0851859)) (q (w 0x1e3c5c94cb3878a 0x2ede3cd8bb69727 0x33ca5eac3cb17a9 0x1e644104cf38f32) (w 0x21463cd88509043 0x15aa640c7b31901 0x82c2ba456b8596 0x347e1688d1e8aeb))) (q (q (w 0x334a633c79b18cd 0x1e646074cd39052 0x349637a8d24981f 0xe9a63dc31f18f5) (w 0x6405f43a78f3e 0x211e423800a817f 0x2a41fc83f0015 0x216402b400b908a)) (q (w 0x211645382c280af 0xb0a42cc8a90585 0x22cc17442c3915a 0xc5e45a831685d3) (w 0xf9a1b6c8bf06d9 0x236c1f348a791b2 0x22a6481851e87cf 0x147a456c9050a3d))))) (q (q (q (q (w 0x242c28f48b39212 0x151e48685468a3f 0x16ba45ac9150b5d 0x24b42fc45af922e) (w 0x17e649785f8917f 0x1da246cc9770ed1 0x25e43b448db92f6 0x22364cf888c8ed3)) (q (w 0x229a174c99505d1 0x265445f48a7932a 0x23664ca88d8917f 0xc5a434c97310d1) (w 0x251443d431792e6 0x223e4a2888e90f7 0x151a02bc94500ad 0x25142fc4547928a))) (q (q (w 0x222e477888a8bf3 0xf9a435c8ef10d5 0x26344b443e791de 0x21164c6884491df) (w 0x2252454c98d1151 0x263c41f4895931e 0x21664c78858907f 0x2262456c98f1159)) (q (w 0x25f447a489992fa 0x23f64be88fc91eb 0xdb2481c97d124d 0x25f445a436d92fa) (w 0x24164b78962916b 0xb0a005c96f0015 0x24f443042c392de 0x219649e886490c3)))) (q (q (q (w 0x23da442c93d1109 0x24f447f48f7927a 0x242649e891291ff 0x24d2485c93d1255) (w 0x24f4423490d927a 0x22ce49e88b2908f 0x22f2433c8e110cd 0x2b8400f48bd91c2)) (q (w 0x14a6294801e91c3 0x7a264c4c9003d 0x290400f44c5898a 0x245656f801e9227) (w 0x7a25dc4bb003d 0x132c00f44c7898e 0x148e291801e8997 0x7a297c52f003d))) (q (q (w 0x2b5c00f491794e2 0x24ae55c801e924f 0x7a496cae9003d 0x2b3c00f492f95da) (w 0x24f6551801e926b 0x7a4a2cadb003d 0x2b4c00f496393b6 0x25be545801e92d3)) (q (w 0x7a4b9c9bd003d 0x74299401f93fe 0x25de5228532803b 0x14ca009c0130a65) (w 0x296c4bb40198032 0x238652d88e08a67 0x244a33ec2310cf9 0x296448a49138442)))))))) (q (q (q (q (q (q (q (w 0x12ee52184ba922b 0x245a265c2310995 0x294449349179466 0x24ae51f892a924f) (w 0x24ba496ca631259 0x292449a492f94ce 0x24f651d893c926b 0x258a4a2ca551289)) (q (w 0x29344b44963939e 0x25be51b896e92d3 0x7a4b9c9b712e5 0x20a4679401f93e6) (w 0x25e664083b492ef 0x2fa4bdc829181d 0x8e467a40bf801a 0x6400984c892fb))) (q (q (w 0x16d45a78731131b 0x265660e849a931f 0xdfa4cfc2390d1d 0x26324dbc23917e2) (w 0x1bec389898f0c7e 0x16fc5ab85b50b66 0x20b422a8c1e931b 0x16d426c84c8931f)) (q (w 0x28324dec5bf0b8a 0x232a4edc4090816 0x14624ffc36706ca 0x29062cf86e309ae) (w 0xe5465a803504b1 0x2ff44a589b6948b 0x7457249b78f16 0x296659280130032)))) (q (q (q (w 0x29c622681410741 0x9f4545c7b30d6d 0x2ae646b83a09547 0xd8c2308d2b1352) (w 0x2b3e41287930282 0x2b4e31a863f0031 0x2d6a56bc2fb0ffd 0x10fc1c94adb88c2)) (q (w 0x2b7e3bb87df196a 0xd8c3de8beb0701 0x2ba61b9839495c3 0x125a576cc0b17dd) (w 0x10244ca4beb9836 0x2fae5f587bc97df 0x145a5f8c82d08aa 0x1d1a607c59f0dda))) (q (q (w 0x122260dc6d90e56 0x1f5c632881d064a 0x307660e8b348913 0x27da60fc24b0729) (w 0x2c52640c40b0822 0x19aa679c7810f06 0x369631f8cf58b1a 0x369e3c187851521)) (q (w 0x2d40e18cd9038d 0x33945ad40b5838e 0x36a62268cd986c6 0x36ae395827d0d65) (w 0x12cc1a283511a7d 0x11bc25b43518972 0xd446c983451a7f 0xd4626685c2868b))))) (q (q (q (q (w 0xe426d6cd8f0775 0x347c1b88daf807a 0x8ec47884ce9a3f 0x1d7c3f64db19152) (w 0x1e1c4a58b4b0d0e 0x1ffc1788bf69b67 0x9a446542f19006 0x1f5c40e4bf784c6)) (q (w 0xf417b82589b6b 0x1ffc3bb83910726 0x347c1c94db79006 0x4ac4204d1f86e2) (w 0x36ee638880c9b73 0x1772613c619184d 0x99c6ba4dbd8eea 0x37061b881789b7f))) (q (q (w 0xa5a6e1c7c90ffd 0x31ca6e2c2250446 0x371e3ec86470b6e 0xdcc2dc814b0205) (w 0xe826e4c11702ee 0xee26e5c12b06d6 0xdbc1e0815308e2 0x37365588a2b0f6a)) (q (w 0x36d26e7c8a3130d 0x36d26e8c7ad0c9e 0xf046524dd38f5a 0x375e3228a589bab) (w 0x9626ecc7db0ffd 0x15440564ddb85d6 0x37760a985da8aa3 0x19e46efc2670d51)))) (q (q (q (w 0x46c09184ba9bc3 0x379609085be9bc7 0x29625a0c4f11681 0x176c6f3c64d0c8e) (w 0x16c45d787b502a6 0x37ae08388469bd3 0x4c00c801d1255 0x37be3b1839e9bdb)) (q (w 0x24ba6f8c2650745 0x37ce59680130032 0x37d604e808901d5 0x12d26b4c0831ad1) (w 0x27c0704df788f2 0xf041dc4df98176 0x37f622d880e9bf7 0x88c1148687149d))) (q (q (w 0x4ce0998db89bff 0xe826dcc155125d 0x5445da4e01825e 0x136408d8ae51c07) (w 0x38162d885bd0b7e 0x70a703c6231455 0x382e4d48e099122 0x24fc46b8b6116a5)) (q (w 0x1fbc593493f928e 0x1fb2706c6f30df2 0x5446014e0f8df2 0x1f3e3e787f09807) (w 0x1eb44114405880a 0x37d46b48ae49c23 0x381e7038b309c27 0x2e5c2ef814b15c9)))))) (q (q (q (q (q (w 0x2b922efcb3115f2 0x34625cbc14b02a2 0xc244064d1982aa 0xc244094e15860a) (w 0x1c7c3a54e17860a 0xe5c1b783da9c33 0x54c2ee4e1b8732 0x387e27f80189c3b)) (q (w 0x388619f8845116d 0x243e2c288a9121d 0x388e3d884f70bad 0x23e2385c2df0e15) (w 0xb4712c4cf1096 0x120469d44bd897a 0x389e2428db49a77 0x1a1a714c84b1201))) (q (q (w 0x109c6cf46f78dee 0x38ae1e084730962 0xe72716c7650d51 0x383a717c3050606) (w 0x88c14c4e0f8de6 0xffc3e74e31844a 0x8361068df68f9f 0x35d2029c0530d51)) (q (w 0x261a6fbc3090606 0x1440294e33929e 0x38d629b84ce80a7 0x1d3271bc443073d) (w 0x19e43424e398e56 0xf042158ca49c77 0x14fc2a1868e9c7b 0xe5c3bb87fe9c7f)))) (q (q (q (w 0x259a721c42b1c83 0x1c2e379870b1162 0x391637c86f51015 0x391e22487d31725) (w 0xc1e1828307038d 0x70a724c72b103d 0x13dc3584e4b82e6 0x393e33c80529c9b)) (q (w 0x1bda6bec7911af9 0xb6c3f746f78de6 0x112424b4e518e0e 0x39562d88de49ca7) (w 0x13126fdc36f1bf5 0x111c24b4e578082 0x31c47284e5987fe 0x1c5412c4c718e0e))) (q (q (w 0x396e01582989ca3 0xa7272ec72b1045 0x35d272fc23b00f2 0x373c14e4e618f22) (w 0x1eb439586b89b9f 0x395e1158e569cc7 0x37b2732c153077d 0x187c4074ded958a)) (q (w 0x39a63e9880c9ccf 0x3192735c12f0745 0x1c545d84e6d8e62 0x347c16a4e6f886a) (w 0x30c2c880e69ce3 0x39ce00e84c68b23 0x259645989650e11 0x17824b8c9710e4d))))) (q (q (q (q (w 0x206a73ac8231a8e 0x1ccc6354e7788da 0x394e1ff8e529cf3 0x39ee1968333115d) (w 0x39f639782830d65 0x11cc71583531b3d 0x6449a4e2b8f5e 0x39fe57b801d0026)) (q (w 0x1c9a740c0cd01c9 0x3a0e40788110f2e 0x1ac2233c8df08cd 0x13dc39585e10ef2) (w 0x2e0472948df8dae 0x314c14d47cf8f9e 0x9842258c538932 0x184472a8a0a9d0b))) (q (q (w 0x351c3b988229d0f 0x1cac73188df0d62 0x2712731c4f70f62 0xcac19c874f0b46) (w 0x1ed468c85da9d13 0x46c65a8d889d17 0x381a6c4cb6b06e6 0x175c2ec87ad02a2)) (q (w 0xf6c6c48ae509f2 0x2dac52f86171d16 0x5542ee4e078b62 0x16fa746c7b509f2) (w 0x3a345728e8f8236 0x144a748c5b116d6 0x16c52c859509a2 0x2d042eb85dd0c8a)))) (q (q (q (w 0x3a4e27c85b10f5a 0x1b5c58e86bd1b7d 0x15f43a58e890e3e 0x1fb4333832b0e06) (w 0x2d2c4ac89430932 0x26844d189a711da 0x1e6c2278bb71352 0x2b947498b310f96)) (q (w 0x3a4455883db1b12 0x16c45b58e871c0e 0x297c1478787106a 0x17a45638af91626) (w 0x3a2647684969d0f 0x302c6638e7916f9 0x2cbc5928a5f1cde 0x97c14c4e798f6a))) (q (q (w 0x11243e98e829d2b 0x3a0e456887112d6 0x1fea738cc6b1ce1 0x19143258a590e26) (w 0x39bc738873318ca 0x2c9452f87ad0fae 0x39c673c83db165e 0x204640987591021)) (q (w 0x71a409c499181a 0x3a446a80af111e 0x28ac10f812f107a 0x1762057cac7089e) (w 0x356a10fcb971bce 0x20c28b80af0dae 0xcac19c89c50b46 0x1d8c5db40af958e))))))) (q (q (q (q (q (q (w 0x356e5a28b610742 0x4bc057849911c6 0x2b9427c821f1456 0xf6c3cd844f1b12) (w 0x2dac6f28baf1562 0x20bc2d88e071d22 0x2b1c7438e711662 0x2be452f828f0cb2)) (q (w 0x1e7c6df40af8bd2 0x39c62368d9e9c0f 0xd4c1a3846d1b0d 0x1a2c65882989b0f) (w 0x203a73cc67904ce 0x188c5984e8796c2 0x297c5588dcd1c56 0x1b5c7314dcd8c2e))) (q (q (w 0x115c22e8e209cc7 0x36fc3818e189d2f 0x234c4a5895b0d0e 0xa4c74b839d119e) (w 0xa4e133879f0cf2 0x1cc43ee853514b1 0x117440f881d10e2 0x2c8c52e844308ae)) (q (w 0x128c0754e1995c6 0x1d2c3bb82fd0722 0x8cc38f8819103e 0x228c4ad82971b7e) (w 0x38641ce8e9791a6 0x4bc30d86210526 0x27142d1820d1456 0x2c8c52e806f00f6)))) (q (q (q (w 0xd4c21382d7091e 0x39c47378b2f0f0e 0x1e7c52f8b250c2e 0x29c2ef420d84ce) (w 0x229414c823305fe 0x36fc52c895f0e2e 0x207438f87310fba 0xd4c2138479103e)) (q (w 0x297c59287ad1ce2 0x398c58e82670f3e 0x373414786171662 0x2d3c2eb40a795f2) (w 0x36fc354871f09c6 0xe74469895b0bbf 0x4bc30d86211c32 0xb5c10680a71456))) (q (q (w 0x297c59287ad1ce2 0x2c74133879f0cf2 0xa3c30b8b311cc6 0x2c743608af91b9a) (w 0x2be41478b311cc6 0x343434240a78c2e 0x1e1c38285370fda 0x186e7028a2a841b)) (q (w 0x2c4c30b80a70c46 0x29e05785e915f2 0x165428980331489 0x174c68d8a5909aa) (w 0x36146a086450c96 0x297c1b783c11c56 0x36fc2b186a889ab 0x99c3cf86790d82))))) (q (q (q (q (w 0xdac22e88ca8ba7 0x4bc735839d06d2 0x168c1498e970c43 0x1e4039807b138a) (w 0x2b8c5918a5d00de 0xd4c21382d7091e 0x1e1c133879f0d82 0x2c947388e6f165e)) (q (w 0xe5a149c12f14be 0xa641b081050466 0x21f44528e6b02ce 0x177a5a7c12f11ae) (w 0x109c1498b4f12be 0x297c59287ad1ce2 0x99c3cf86790d82 0x186c1478e63163a))) (q (q (w 0x1b5c3958cf68527 0xa5c16f86868bbf 0x39ac3108757046e 0x255c46b88a51296) (w 0x17e43b4461b92be 0x1f3430381710f0e 0x22b4597836b0b5a 0x1d2c47d8713107e)) (q (w 0x1aa42e9871f09da 0x2c8c52e861b1b7e 0x1e7c33c853515c6 0x2c740b8c6c104ce) (w 0x1ec4e2835d0bbe 0x17e62ca807900e6 0x177e3958d870bbd 0x5c405b84e900ad)))) (q (q (q (w 0xa6c14c832b0476 0x174c4af895d114a 0x328202bc267025e 0xda422e8729046e) (w 0x39ac1ce8dbf0532 0x21e45a28c231146 0x99c3cf812f10e6 0x5c626885c0816f)) (q (w 0x13a60b381050b62 0x13a43608057016d 0x16542fc85df163a 0x192c5158a59025e) (w 0x2ac414986450c9e 0xa3c59887ad09aa 0x2c945918a5d14be 0x2bc2f48af91626))) (q (q (w 0x3a445584057814e 0xa4e2d88e22816f 0x24040e388670171 0x1c8c46a84ed111e) (w 0xe9c41e85d30d52 0x2c7433c82670c36 0x3814515829308c2 0x2b8c5918a5d02c6)) (q (w 0x29c05b879b1626 0x1e402b85e915f2 0x145a26ac07b00e6 0x1b0458e84e989ee) (w 0x27142d184d50d7a 0x2be4589806f00f6 0x138c2ec44d58bd2 0xc8c16a45df824e)))))) (q (q (q (q (q (w 0x1dcc3ed86b70d62 0x17e640187ff0e2a 0x13c0788e2909d9 0x59c0e381c30476) (w 0x21ec44782990d52 0x235439088a312b6 0x99c41e83a711a6 0x11840978b1d0cf2)) (q (w 0x29747028a2b0526 0x18863cd8af915c6 0x188436082931639 0x2be458980b709aa) (w 0x135602b80a70bd2 0x2052274c6d709d1 0x165452c46218e3e 0x23445a448678b12))) (q (q (w 0x379a650c83d169f 0x20fa686c5b1175e 0x70c47d8a0b02d6 0x1aa444784ed1bca) (w 0x20f430d88d50ba6 0x99c6868a2b08c2 0x13a458e86c10cf2 0x1ec0b189c50b46)) (q (w 0x2974037807900e6 0x16c43cd8ae31646 0x333c0b3416395f2 0x186e5a489a910fa) (w 0x186c597842b0bf1 0x17740938b971456 0x297c3d886d709ee 0x186e2d88b6b164a)))) (q (q (q (w 0x41c0b6804f1195 0x70c0e3823b046e 0x223c14c86a902ce 0x1c8c451895b10f6) (w 0x20f41d388d311aa 0x282c5158461025e 0x99c5d78de51bce 0x186c58e86c10cf2)) (q (w 0x2dc3cd85b102c6 0x2bc053805709aa 0x2c4c5718b2314ba 0x384a02bc5e915f2) (w 0x27146e4835d0b46 0x8045058ac71456 0x77c0fc820303da 0x15e2f48af900ae))) (q (q (w 0x1ff2053cc4f1b05 0xc946b240af8fb6 0x2de7378dd318ca 0xf146528cb304b1) (w 0x58e39786b8820f 0x32e46b68d07020d 0x7b600c8e56820f 0x80640c87730d61)) (q (w 0x13561cf88d712bd 0x324230dc4871b3d 0x313e41a86110822 0x3a12648cc9b092d) (w 0x18644834c9b865a 0x13cc35c46198c3e 0x210c44e4cb38e5a 0x38c4658868a9087))))) (q (q (q (q (w 0x37ca658c2230452 0x2032686cb2d003a 0x2d8459d4d1b8f36 0x367e43d81669adb) (w 0xe2c3ff4dbf91aa 0xd4c1a382d49b93 0x8bc11583909b9b 0x38161e788889be7)) (q (w 0x7a709c4e30bc1 0x270a70cc1210246 0x13e47394e2986ba 0x1e7c6ef4e6389e2) (w 0xe5c01c81aa9cdf 0x3a161a480e69ce7 0x157c2c28909115d 0x199c1b487050e0e))) (q (q (w 0xe840e38e0f0fda 0x235c4488b4b1286 0x9844d489a1134e 0x1f2c6508b3d044a) (w 0x118409786230f0e 0x2d141d045858f36 0x1e6c6ad490991c6 0x356e08d84c69943)) (q (w 0x383e22686231941 0x2daa49fc79b127d 0x2e0424d4e918b62 0x13c432685d69703) (w 0x3a6604185169d2f 0x328270cc11b1c31 0xc8c1434ca1889e 0x145a74dc6b70d62)))) (q (q (q (w 0x19f274ec0830b46 0xdc2884e9f8dfe 0x99c6734ea18a2e 0x3a9608d85c09d47) (w 0x131a6d7cdaf0725 0x16c427c85051d4a 0x16c28945059d22 0x3aa637487be9d4f)) (q (w 0x3ab602b8eab8f4e 0x3abe27c81550bb1 0x202a758c5b90991 0xf3c3e14eb38f96) (w 0x3ade3988c969d6b 0x206a75cc0a10369 0x1c4c5ae4ebb8e66 0xd2406080e69d7b))) (q (q (w 0x48465583929d7f 0x1ea41e28cf89d83 0x3ab402b8aa51d87 0xe43be83969d8b) (w 0x3b1e09081b50b7e 0x16cc26484f51cfd 0xa52764ca490b6a 0x1c14340887104c2)) (q (w 0x3a746238498852b 0x26a449a8ec911da 0x2edc2da84d109b2 0x113c32d85bf0b8a) (w 0x136476485be988f 0x168c28b851909a2 0x484037807b137e 0x2bc43c38c4f1402))))))))) (q (q (q (q (q (q (q (q (w 0x304457e87cb089e 0x2aec1018ec515f6 0x3b1a764c0571d5a 0x26fc2c28a21040e) (w 0x313c500828f0672 0x113c05383f90f96 0x20d457887871d8a 0x3ab455d820315f6)) (q (w 0x99472f88408b0b 0x228464d88ab18a6 0x1fb414a849911ce 0x22846e58c271cce) (w 0x239c5a28b611696 0x161424c88e311ca 0x1f3c76480a7081e 0x313c5008121188e))) (q (q (w 0x2bf43e5879b089e 0x2b3452380571822 0x20d4762820315ea 0x2bc457d87871576) (w 0x99602b86e91d5a 0xa563ff838b0b7d 0x1efc3e3876b0ede 0x99602b82650b0b)) (q (w 0x9921c3c3870f7d 0x1f1a132c0570dd2 0x15c13287cf879e 0x311e0978a2084cb) (w 0x99602b86e904c9 0x1ff46d78e510721 0x175a64dc76b0ee2 0x1262728c5b10a0a)))) (q (q (q (w 0x11341d04ead9bee 0x1542764ec5825e 0x3b262f48ac69d8f 0x4cc765c26d0745) (w 0x3b3645788ab108e 0x15662ae85590d49 0xe62767c96b0e51 0xc40734ed18242)) (q (w 0xcdc24d403181d2 0x3b4e32285d6866f 0x36aa120c2e30481 0x11341ce4dab8db2) (w 0x1e7c7664ed5825e 0x1ac435786b29d9b 0x3b5e20587ee8d5f 0x96276cc0fd0311))) (q (q (w 0x16043334edb89ae 0x3b7e3208d369dbb 0x140a770c8d91341 0x1ebc6634ee38ae2) (w 0x3b9e38687fa9dcb 0x358a216c9850859 0x1cac6c349858f66 0x1c143fa4d638f56)) (q (w 0x3ba6387874e8feb 0x2ec25a6cb4d0ccd 0x1ccc6c984b10e82 0xa041da4741998e) (w 0x1f2c63689a09763 0x31b630884171676 0x1f1a775c7151005 0x11b42594eed8dc2))))) (q (q (q (q (w 0x1a4c12c4eef9a3a 0x136476d46938082 0x3bc63a9880e9db7 0x3bce38882530d31) (w 0x2cea77ac67b0d31 0xc946b84ef78f32 0x3be62d885dc9ae3 0x245a76dcedb0b89)) (q (w 0xa2a77dc1230236 0x10c45be4efd80ce 0x1b3c33d86ae9dff 0x2dd43e046cf8f4a) (w 0x16c42de4f018e1a 0x20746b88c989e07 0x12c26b8cc0b103e 0x135c2de4f05868e))) (q (q (w 0x3c2676d83949e0f 0x1d3a785c3190515 0x34144064f0d8b3e 0xd1610c83449e1f) (w 0x35ba634c43318d1 0x55477c4f11823a 0x7340e881ac9e27 0x3c5e31c8cf49e2b)) (q (w 0xe7a78cc59f0ce5 0x25fa78dc225044e 0x13642de4f1d968a 0x29e41480a69e3f) (w 0x26a444884610385 0x12ea790cb490c46 0x180478f85bf01ee 0x3c96399881e9e47)))) (q (q (q (w 0x1712793c5e71599 0x2b42794c11f09b2 0x17a44ec4f2b8bd2 0x3cbe71986849e5b) (w 0x1ef2798c5ff170d 0x16943384f2f9e5e 0x39763d58e5c9e67 0x354a79ac4f30d61)) (q (w 0x38244904d538f56 0x2960528b509c13 0x174279bc7b11c99 0x382626084bf1c12) (w 0x207a79cc29f0d65 0x3cf63988f3b8c7e 0x3cfe00e80130975 0x10446c14f418b1a))) (q (q (w 0x3d163d885dc9e87 0x23647a3c9810f79 0x95a7a4c7cb104a 0x10c44014f4b85ee) (w 0x2ea63d88ba89e9b 0x377e26184bf1bbd 0x3d027a7c4310ffd 0x135c2e04f418b32)) (q (w 0x3d4e08085be9ea3 0x3d563988651103d 0x12ea7abcb550ffd 0x2fca7acc0f7023e) (w 0x2ae44904f5b8fae 0x3d4e07b8f529573 0x2b347aec5b11e3d 0x3d4c25d89d90bce)))))) (q (q (q (q (q (w 0x61c7ac89bc9ebf 0x3c7c3ba87ff07da 0x3d8679184bb1486 0x19ca7b1c3cf1b5d) (w 0x21544a94f658b1e 0x3da634683831ecf 0x17727b5c5e51599 0x2b343d38f6d89e2)) (q (w 0x1ba46084f6f8bca 0xe04443819e9ee3 0x25d44608380910f 0x3dd62d286749ee7) (w 0x38027bbc5e513b1 0x1b6c6284f7986c6 0x3d4e7a98f609ef7 0x1e2420b810f110d))) (q (q (w 0x2fb47b5488786c6 0x7e44438a891bc6 0x2b9c4fe8ad10c22 0x2baa443c9d902d2) (w 0x3d645b44f619822 0x12ec5508f53110e 0x12ec2d88f6a8977 0x276225dcad113b2)) (q (w 0x7408080fd1ede 0x3d6425d810102e2 0x3c8c5508add110e 0x2b447a98f5f15c6) (w 0x12ee48484968203 0x1a92443c3390931 0x2b747a04b698e3e 0x1f2c4148bb69e83)))) (q (q (q (w 0x2d6c3d08c549eb3 0x2874566844d0282 0x130425f86430c76 0x3b847ac4f6b8c2e) (w 0x3dac575879b0f96 0xd8c26184c10c2e 0x1e2446c4f6f8f12 0x2adc1e78a8906c6)) (q (w 0x255c4ad89a51eb2 0x1f2c3cd84c30982 0x2a247b78ab6934b 0x377c53783d107a6) (w 0x1f1c30b879b134a 0x1b543df49a58dd2 0x26947bd8ad89edf 0x17424d2cf410cd6))) (q (q (w 0x3c8c4d24f7d826e 0x2a840808f5f15c6 0x3df24d2cf5315ce 0x3de27bec4c1097e) (w 0x18f450e8f7f88c2 0x247c46b8f7d159a 0xd8c3c4876911b6 0x1f2c3cd84c30982)) (q (w 0x1e9c56647698c2e 0x2ada7c0cf7d0f7e 0x247c4d38f590f9e 0x185c3b48a891f02) (w 0x19aa7c0c6bd0f36 0x2b9c4d28f811e82 0x4044ec8f231ea6 0x4067af8ae31542))))) (q (q (q (q (w 0x2baa4d2c6e10f7d 0x2b8c0808f239ee2 0x83c33941019ebe 0x3d4e36a8ad89e83) (w 0x3d7e2eb80690bb5 0x3e062cc858d0031 0x300c33e83f30311 0x17fc00a86e70db6)) (q (w 0x3d4a33ec7a71ebe 0x16c433e4f539bbe 0x176233ec10115ba 0x126227fc15109fe) (w 0x3d7a7c1c44d03e6 0x23527c2c7a70b62 0x11340e18f87911e 0x368a7c4c12f1d8a))) (q (q (w 0x19c2ee467d8cfa 0x3e3636a8c109f17 0x85c704844d156d 0x38260a087a103be) (w 0x1a627c7c20b0cdd 0x166400c43898712 0x19bc33a85ff0ada 0x17fc70481849f23)) (q (w 0x2e1c50e81690c2e 0x2b4400a8add1f22 0xf3c5c14e09959a 0x3e4e37485849f23) (w 0x167c33a81c90cd5 0x40433e8ad11c12 0x17fc33741c99542 0x19f47bb8acc9c13)))) (q (q (q (w 0x18747ac41c98392 0xd8c3c483808cfb 0x3e5e08283809f2b 0x33aa7ccc4090701) (w 0x16c45d74f9b89ae 0x1f6c30181869f3b 0x3e862c485189f3f 0x2b8a7d1c6010b7d)) (q (w 0x19ba796c1c91e5a 0x179c4ec4fa58422 0x3ea60e48ae31f4f 0x19c42f0854b1c3d) (w 0x180c0c4863d02a2 0x543b587750fb6 0x85c21888030ffe 0x18f40c24e1f95ba))) (q (q (w 0xfb43ff4fab8bfe 0x3e7c7d281831f5b 0x387e70f80151f56 0x547cf8fad030d) (w 0x1dd47af4f319e62 0x6943ff4f9f8ed6 0x2b347988f9f0cde 0x4047968ad11f52)) (q (w 0x1d8c4d38bb6834b 0x20b40e18f89111e 0x2bac09781eb089a 0x185c31e863b143a) (w 0x276470f8ab7034a 0x2b8c3ca810102d2 0x3cb45688aa10392 0xe820d2cfa9159a))))))) (q (q (q (q (q (q (w 0x125a4d3c1c31f0e 0x68c4fe4e1f83ee 0x2fc42cf84110cda 0x287456a81eb0d7e) (w 0x2b647d18e031e0e 0x3d7c3d687b115d6 0x17fc4ec85e7159a 0x2b9c3c087950c02)) (q (w 0x30fc7bc41a395c6 0x7ac72a8a890816 0x180650e8185089a 0x180456ac63d1c05) (w 0x179c5668795002a 0x2b8c57389d91066 0x3cb456881a50346 0x68e55081010392))) (q (q (w 0x2b4a300c3630701 0x3cc633a866f0b26 0x2b4400a8e090309 0x3c9a7c3c1011e5a) (w 0x27647c381d11c06 0x74608081c915c6 0x8440ad8fab170d 0x68c55b801503a2)) (q (w 0x7460808f2d15a2 0x380a7c3cc211e4d 0x6142f38acd1f56 0x276400a81d11f0e) (w 0x7245718f2d15a2 0x2b5479341d18202 0x1da472a8a889e4f 0x13e45dd85d915d6)))) (q (q (q (w 0x2eee4ec85e7159a 0x2bac3b485930cd9 0x34e47988a890032 0x3cc610b8add1caa) (w 0x2b9a7c3c63b1e31 0x27640ad8e091e62 0x2adc0e88bbb042e 0x2b440d28ae70346)) (q (w 0x2a840e48ae31e5a 0x2b444ec8f270202 0x4040e48ae31e5a 0x68e0f584968203) (w 0x16c478341a5889a 0x74626b85c48393 0x2eee5b38c210031 0x2bac610c63b0cd5))) (q (q (w 0x99c4af88d7107a 0x1af456c8a6f1bbe 0x16c28b8d8d181e 0x13e456a8a1d1776) (w 0x16fc2de8de309a2 0x179c566859f0b62 0x2a843ca8add13b2 0x2eee2da85be95ab)) (q (w 0x3cfa6f1c5b11751 0x1c340574e098032 0x2b7656e8e08815f 0x29a704c31b0e95) (w 0x18e456e4f27889e 0x113c24a4f2d8c66 0x18d43ee86049e63 0x3e267af84c69e7f))))) (q (q (q (q (w 0x3d2626184c11e91 0x2b6a7d1c8d9119d 0x2b3462ac14118aa 0x18fc31c8a1d15d6) (w 0x12fc67a86170c82 0x3ea654487950982 0x2b343198f9d15b9 0x2a8456a8fa91f4e)) (q (w 0x3eb63ba87fa9f57 0x15242a58faf8b7a 0x2b742d98c289f63 0x179c7cf8acc9853) (w 0x27f408c89d90a5e 0x4144608381082e 0x1f242df8f1f12ea 0x130452185b30c0a))) (q (q (w 0x19aa521c7850986 0x290c56e8fb38b32 0x2a241b18fa91f56 0x404550879515aa) (w 0x3ed67ce8acc9487 0x290c5738c291f4e 0x2b540808fa91f56 0x13dc35c41019542)) (q (w 0x2b5636f8a438f62 0x1e9c614c6eb0f7d 0x3df409b8ab89f4f 0xf527d4c3631573) (w 0x3ea456688891f4e 0x3dac575879b089e 0x2b8c4ec837b091e 0x3dae30b8aa10202)))) (q (q (q (w 0x29bc7bc807b1b7d 0x222457583d30f36 0x3ea27d5c12f0c76 0x185c7d58acd0f42) (w 0x30ac2548b7c9f53 0x43c7d4846115d6 0x85c4dd8a1d13fa 0x3dac55b82190422)) (q (w 0x2764335867503be 0x26ee550810115c6 0x40457187691e45 0x26ec3358ae71542) (w 0x30ac32b476993b2 0x26ee1e782111112 0x29bc469895b1ea5 0x28741e886bd1d8a))) (q (q (w 0x1e9c31e88890f7e 0x1e6c2278ab9159a 0x113455c49fd8c2e 0x190c5668a1d0f42) (w 0x2adc4fe8aeb0c76 0x148433a86171376 0x2b624ddc9d90a4a 0x1efc7bd86bd1bbe)) (q (w 0x134453785bd0ede 0x3df448e895b1772 0x26ec3ae8fb513b2 0x1da4544866b0c2e) (w 0x1da60808ae31542 0x3d0248ec44f0741 0x315450e49bb8c86 0x18d431b89fd95d6)))))) (q (q (q (q (q (w 0x2ae630b84c1097e 0x2b74320863f13f9 0x185c26084bf1572 0x3d824fecf2d159a) (w 0x235c1ce86e9089e 0x99c09b8f7d1242 0xf3c53789d9156e 0x2b344fe8a8907a2)) (q (w 0x19ac3cf86171e5a 0x2b8c3b48f7b15b2 0x2b8c5c18aa10202 0x16dc7af41018202) (w 0x4062cf81008ed3 0xe82490c40b06fd 0x3ddc56849fd824e 0x2a267558acd0202))) (q (q (w 0x1812550c5890e99 0x4047954ab99f3e 0x1442080ca8915c6 0x1cd43a34a8989ae) (w 0x2b76279851695b3 0x276262ac1fd092d 0x16c45a041018202 0x3c8e13f82ba9bbf)) (q (w 0x176a795c443077d 0x1de434b4f2d8b6e 0x1a6c7a586969ea7 0xaea7b0c7791e97) (w 0x1ed41df4f6b84fa 0x3df63eb8ee69eef 0xeea7cfc25f0d51 0x149432a4fa984fa)))) (q (q (q (w 0x3ed637587c49f57 0x20627dbc6170cd9 0x18fc7364fb98c76 0x16ec0be81029cdb) (w 0x16ee388869882fb 0x3eee3d78485077d 0x125a7dec3c30725 0x4dc5d54fbf8816)) (q (w 0x163475b4bab953e 0x11fc6e04eb78a42 0xb5464c8cab1b83 0x3ac27e0c3550692) (w 0x1ec42ec85db0a02 0x3f0e05081ac9d63 0x1d1a5e3c341178d 0x200c212872f0686))) (q (q (w 0x3f1e3d983b69f8b 0x14642b9805f0a05 0x1eac3584fc98a22 0x150c2f8851e9f97) (w 0x31f63d98c7c9f9b 0x3f3e39587ab0d71 0x3f4622c845f10e1 0xbcc7e9c04104ad)) (q (w 0x1fec3b986990d2e 0x9ba7eac70d17ae 0x3f5e35286a9061e 0xe8262dc20318b5) (w 0x258a7ecc7570ea2 0x279c0098019003a 0x16d408d884c9fb7 0x61e1f881869fbb))))) (q (q (q (q (w 0xb52772cc0b1dc9 0x1ffc3fd82fb07d2 0x27fe4ff83809fbf 0x3b4e3d685b71da5) (w 0x31163e584171889 0x10541bf82e30fed 0x294a7f0cb4b17fa 0x28e43c6879f1ede)) (q (w 0x88c11389209edf 0x3f8e3d38ce29243 0x35aa490c7891241 0x3f963a988e316c2) (w 0x3f9e1c980f51225 0x244a7f4c1531421 0x14147488d171e26 0x8842f38a470f6a))) (q (q (w 0x141676189cd14ba 0x2f627f5c123183d 0x179c4e64bd982aa 0x291a7f7ca471fdb) (w 0x3fce0aa8ff18bce 0x3fd620881e517d5 0x27327f3cdaf1fcd 0x3fe652e8ff78bd2)) (q (w 0x46c7fdcfeb1225 0xf0c1b783bb04f6 0x92c01982ba9ffb 0x3ffc7f989129fff) (w 0x14147618a5d0762 0x3fce07a89cd0786 0x3fcc1db80671ff5 0xf0c1b78ffd01ea)))) (q (q (q (w 0x3fcc3da8ff09fe7 0x3fce4e68ec314ba 0x3b0c7fecfed14b9 0x40062f38a5c9fff) (w 0xc6c489824b056d 0x9d418f83b7029a 0x1ed41e18bd90a0a 0x5347fd500386de)) (q (w 0xdbc3da83c317b2 0x3faa7fdcfff148e 0xb52802c3c306de 0x16e408183f1196a) (w 0x3fec59b90051226 0x291c3da8bd92006 0xdbc52b82211ffe 0x125a1f8cff30786))) (q (q (w 0x3a444894ff383ca 0x179c5238155029a 0x34a27fdcec314ba 0x46c4894d298506) (w 0x293c27b8d60a007 0x17a452e4d618d8a 0x345c7508912a00f 0x291c6b084f7050a)) (q (w 0x294c282859f1ffe 0x28c47618a5d0d86 0x3fdc5254d6187e2 0x3b0c52e8d611fef) (w 0x3ffe3458a4e9ac3 0x1d5428c84cd09ae 0x398a3aac2290446 0x35f452950098c66)))))))) (q (q (q (q (q (q (q (w 0x402e11284e309ee 0x146428b84cd1b16 0x362e3c182290446 0x29746c585a11fed) (w 0x40366b085051d86 0x345c80589551c61 0x1bc04180891226 0x28c47618a5d201a)) (q (w 0x23a4aacd6107e2 0xfc474885b11d1a 0x338c8048514a017 0x292c26685931d22) (w 0x17a47fd807b1962 0x26d48058d8b139a 0x884527878312aa 0x14147618a5d14ae))) (q (q (w 0x1ed46b083f11462 0x3b0c52e8fef0392 0x1416009891287e3 0x36d24aacad3003a) (w 0x299422187ad0c76 0x89c1128c4b1e36 0x1df41ca4d618f2a 0x3c7678e87bc9fdf)) (q (w 0x4c00c801d1225 0xe8c09b8a469ff7 0x1e5411382251ac2 0x244c0428d9a9ac3) (w 0x1afc08d8a3114a6 0x3a4452785bf0d8a 0x27347f881c90b62 0x16f43c18d429fe3)))) (q (q (q (w 0x291c0e485b1149e 0x233c4a58ff10bce 0x273411482231ac2 0x28426a1c3f11472) (w 0x19ac32088d71cd6 0x1a247c0801912a6 0x46c2668a4f1226 0x16fc2de8f07175e)) (q (w 0x1c0c3ba87d916da 0x89c112880317ce 0x1e54114822314ae 0x10ac1f88a39139a) (w 0x1a267f88d43147a 0x2972628cc5114a5 0x29722c2c6890b0a 0x16162c286890dd2))) (q (q (w 0x2732344c1370745 0x350e2c28a4b0bca 0x1ba46a18da3148d 0x28442218dd09a87) (w 0x89c1128e6b1e36 0x29742c28ff69ac3 0x1eac66345859a86 0x312a6e8c72b1a87)) (q (w 0x291a7f8c227044a 0xe8c53281371ac2 0x3fde11382251896 0x3dba726c67b1c99) (w 0x23444064f6f87e2 0x141600c8504a013 0x293c62b838d1ea1 0x1bc5e0500b8d82))))) (q (q (q (q (w 0x402c3548e3109c6 0x1db43b787a514a6 0xf4451882290f7e 0xe8c469895b1146) (w 0x3aac52389cd026e 0xfc451c8f6f1706 0x2f063748227044a 0x38c611382250d11)) (q (w 0x29943e5861d1905 0x28e411382251822 0x1ba47558a4707e2 0x29845e08a4b106a) (w 0x1f3c51e4bc18b0a 0x3ff43e7c6e91782 0x1dd470986ac9783 0x1eb446f46ad8e3e))) (q (q (w 0x28445e08a470c9e 0x1e541d181271daa 0x3fc45328227044a 0x28e43e78a5d11ae) (w 0x237e4e6898b07e2 0x89440f86ad1039 0x291c32787ad0452 0x284478d84431782)) (q (w 0x1e541d181271daa 0x3fc45328227044a 0x28e43e78a5d11ae 0x262c4bf8c2307e2) (w 0x1ab446f8a528d5b 0x1f2c64146ad939a 0x89430b863b14ca 0x16145308833044e)))) (q (q (q (w 0xfc451c87cf14ba 0x400a46fcbc1148e 0x293c5208f51010a 0x294c36186bf1462) (w 0x16c474888df0526 0x1ab43de85e91496 0x20cc3c08795139a 0x1f3c52e858514c2)) (q (w 0x2f0452383f11472 0x58e13c81628d5b 0x28e43ca90091e35 0x1f3c52e882507e2) (w 0x237e2c28a610f96 0x284410885e91495 0x237c2218461095e 0x28f438f872b14ca))) (q (q (w 0x1f3c52e89cd0d5a 0x2ea246fc3f11472 0x1ac43bd87791fce 0x30b40b18ca911be) (w 0x1ec452b822106b2 0x1ab451e83cd09ee 0x19c6f146ad8dbe 0xfc43d886b71d36)) (q (w 0x237e36b86ad09ee 0x3634266806f1961 0x1b14525859f0a22 0x237c33d8a4f00ae) (w 0x13dc3568a310dae 0x29743c085c7139a 0x15e2c28a610f9e 0x291a356c7cf2001)))))) (q (q (q (q (q (w 0x362202bc0571782 0x72452348df8b6a 0x133a5e0c9cd0d5a 0x158c27688fb11e6) (w 0x1a2c35386a90e0a 0x25fc4a58c231bfe 0x89441287bd1302 0x8a411180050006)) (q (w 0x161453087810f2a 0x1afc1f88a390d5a 0x15c5298bc1149e 0x16f2001c7cf14ba) (w 0x39442eb8d8b0a0e 0x292c2cf863b0b62 0xc53287ad0bd2 0x1afc11086ad148e))) (q (q (w 0x15c5298bc1149e 0x32a2001c7cf14ba 0x167778d1d1aa2 0x28d2001c0031399) (w 0x244a02bc0031242 0x3d4452743f18032 0xf2480045858d8a 0x3d442668ffe8d5b)) (q (w 0x1e2411482230b82 0x31423e7c003146a 0x29747a88a4f0d82 0x1f1a2c2c6bd0b0a) (w 0x28c480088f387a6 0x4143e786bd0b0a 0x273402b8a3d0706 0x88c11388d90b4e)))) (q (q (q (w 0xc51a87890452 0x1a322c2c94b17fa 0x294c60d870319d2 0x88c7a88a4f0d7e) (w 0x28d43c483590452 0x28f43e58a650006 0x1cc455045a780ae 0x1c3c12783f08f9f)) (q (w 0x294c35f8a4f18ae 0x295c3a6874f0e56 0x1f3c2da85b30ef2 0x1654282424f8d7a) (w 0x295c1ac87cf049e 0x93e2da85b30d7a 0x93c2d381050705 0x88c1138057147a))) (q (q (w 0x29940018a350f12 0x15c51e424f8f96 0x29743d187c507a6 0x1af43e58a65049e) (w 0x1a5c3888e76849f 0x1eac39584d70cf6 0x1b0c3628a53149e 0x15c51e8c1114ba)) (q (w 0x295c110824f1462 0x1af43e58a650f92 0xfc635e87be849f 0xdfc3f386e71bfd) (w 0x28d43c48223044e 0x2994608824f0006 0x3ff45fe894b0f96 0x1ba43aa424f8b0a))))) (q (q (q (q (w 0xce403789b50b46 0x88c1128dc50532 0x2974463894f113e 0x8a411389750bce) (w 0x1e2449087cb1182 0x29941f88003146a 0x93c2f38a5d1ee2 0x29741e587a91462)) (q (w 0xfc63568a3d0bce 0x8941f886891471 0x273412788cf044e 0x8967f68a5d1706) (w 0x1f12127c375076d 0x28c21f8c7a90796 0xfe460b45058d8a 0x2d1471889cc8b0b))) (q (q (w 0xfe4082837d1182 0x1ea43ff85bf1472 0x88c3df876b0ede 0x8945308003146a) (w 0x169e3ba85c2844b 0x892344c10519d1 0x1ccc6c942258dd2 0x6060c081028d5b)) (q (w 0x1334381868d149d 0x1d562b686748d1b 0x1f9e4168455092d 0x1c4c31a8a5712a9) (w 0x302c7728db50aee 0x1ebc5be8b5d05f6 0x4002489ca570442 0x34a2112c9cd044a)))) (q (q (q (w 0x3e3452949218f66 0x29743cc8a650f3a 0x291a112c2250f26 0x23ca4aac2251d56) (w 0x11bc1da48f38dd6 0x2f0652b8ffa9543 0x1d3c60bc56f0e79 0x16946614c1b8e8e)) (q (w 0x7ec0f289b51422 0x28d4204849703be 0x26d61128a470006 0x1d3c39a85491781) (w 0x10412b83430e8e 0x10e421286990d2e 0x3b9c5eb87730fb2 0xc52b82210e1a))) (q (q (w 0x28c427b81629423 0x1afc36287b514a6 0x26047fb87bd1472 0x28f44608bfd168a) (w 0xfe4218842506fe 0x88c52b8221044e 0x27343c28225148e 0xc51a895514ba)) (q (w 0x3da20b1ca11149e 0x16fc2de8105099a 0x58c40187030b62 0x88c1138a11149e) (w 0x1e141128a470452 0xc51a895514ba 0x89c5f4837e82c7 0x255452e87850446))))))) (q (q (q (q (q (q (w 0x292a518c003146a 0x255452e85e91226 0x1e3c51c8a651227 0x29744e681630f2a) (w 0x244c4e6416392aa 0xf1c2828dfe9227 0x28442168703149e 0x292c51e82171e9a)) (q (w 0x244c532882b105a 0x29743c28a570442 0x58c0018a3512aa 0x244e10b8bca8a0b) (w 0x20ac4168a4b147a 0x58e0b1895514ba 0x1f5c6b08b9b1461 0x28e43ca816314ca))) (q (q (w 0x27341128a470a0a 0x2d520b1c95514ba 0x21541c18a31020a 0x88c113816312a6) (w 0x28d44aa8a5d0f0a 0x3d42ee41638006 0x16fc5d78e63024a 0x291c52b82211e3e)) (q (w 0x1dac0018163044a 0x401a110c7d90eea 0x1a343fd450592aa 0x8a42d885bd1e0e) (w 0x231c4a78225148e 0x255452e87850706 0x43c1108223044e 0xc51a816313e2)))) (q (q (q (w 0x14343354163939a 0x89452385b10b7a 0x27342828a4b02c6 0x18cc7ce8bc082c7) (w 0x8861128a470c72 0x58c11085051495 0x8862188bfe82c7 0x58e53081631399)) (q (w 0x291a282c9551ff1 0x292c2cf82251842 0x724527468d8a0a 0x291c3c887bd0d7e) (w 0x28d44198785044a 0x15c5fe89810006 0x27360b1895514ba 0x26d422a8fe91bc5))) (q (q (w 0x17cc45a89330c2a 0x1fbc4ba8a390a86 0x1e3c3e58ff11b06 0x291c1148007044e) (w 0x102c4198785044a 0x23045a28003146a 0x21544cd8bfd11ca 0x58c4aa8a5d00ae)) (q (w 0x273452985051496 0x1c3468a64800f 0x18cc2cc8bc0800f 0x291c69c866f0cea) (w 0x15e2828a4b044a 0x1fbc35e871f1911 0x1e3c3e587bd1016 0x185c31d8a65104a))))) (q (q (q (q (w 0x2d842cf8225148e 0x266c5fe89811182 0x27c420b837f10aa 0x14145258057042e) (w 0x88c0b18007147a 0x28d44aa8a5d0f0a 0x167c33582270006 0x37d2001c5051496)) (q (w 0x35f2003c2150b42 0x1afc73040578d7e 0x88e3d286ae82c7 0x3c4a112c7ab1b55) (w 0x1ed45ec42278f6a 0x141610a8fc28453 0x29c22f9c6f31f99 0x1e2c4cf468d8f42))) (q (q (w 0x24ce3eb8ade8d5f 0x394a46fc01b11bd 0x14b475b49559052 0x26d63c48c44933f) (w 0x2b824e6c3c11a61 0x7f462749f18f2a 0x83629c820c9423 0x3d2229cc82f1c1d)) (q (w 0x1e145f74a318f1e 0x28e63c78bf0946b 0x25f251ec7951839 0x1e3c4c7497d8f16) (w 0x291e3608e78931f 0x39d2525c2d918e1 0x209c6364a4f8f5a 0x295e3d78d7094a7)))) (q (q (q (w 0x3c22083c3c5020d 0x1b647e24a5d996a 0x1ad43b686b894c3 0x1ae63608e068d6b) (w 0x27c24dac8271369 0x1e0451849f18f0a 0x29963708fd49463 0x294a525c7871495)) (q (w 0x1eb405b4a538f12 0x41e3d48106816f 0x29c636186c51619 0x2b7e53f808d1389) (w 0x2b8653f808515c9 0x38f25e0c0f51a29 0x1e2c3454bd9848a 0x37aa5f7c6790472))) (q (q (w 0x7b2086c003021a 0x2d545f941ed803a 0x14c4654bf18242 0xdfc18283df01de) (w 0x31dc1d182970706 0xd8c46b88a510aa 0x232e00182670f3e 0x232c14b82db06fd)) (q (w 0x99c1b188a510aa 0xc4c42182969197 0x99c3cf86c11bee 0x3bc42348438d72) (w 0x1a2c1d1802d00a6 0x2ff44a58b450706 0xd8c3c5889f113a 0x1e7c33c839b0202)))))) (q (q (q (q (q (w 0xc13386c10472 0x232c012838297e7 0xe6c080836310aa 0x9c2a084ce9197) (w 0x232c4a9868b0d0e 0x22bc47b8bf30532 0x19e413386c10f16 0x1bd411c83631086)) (q (w 0x236a47bc0030d72 0x133a3eac7d50b5a 0x236e2a0890711ea 0x23dc46d87d51c49) (w 0x1a2c343854105be 0x4043c588cb12a6 0x1ae437a85d30736 0x1aa414c804b052e))) (q (q (w 0x19e43cf82670d82 0x8fc1c147d58006 0x9a4039829891b7 0x30762a7880291eb) (w 0x1e2c1c18f670d15 0x31163d78e269843 0xf861ef83e1073d 0xc14627cca70d4d)) (q (w 0x1e7458e4c518612 0x10d44014c6d8f26 0x1b145414c718e2a 0x32260918d5a9907) (w 0x16dc2f04ca78b7e 0xdac1d145e18f5a 0x1e54552413b8276 0x1e8457c4cb18f26)))) (q (q (q (w 0x25ca674ccb11562 0x270c00c8013003a 0x1d563aa866e92e7 0x3ef268ac94b12f9) (w 0x7fc19b4d2986de 0xd8c4848494866f 0x199a484c44f0f36 0x1440a24d3181a2)) (q (w 0x17620a2c3a1073e 0x1ef269cc05b00be 0x1e3c59e8b7b96f6 0x1ec427b8d129aa3) (w 0x11840a0839c9a27 0x189431588709ab7 0x163c0094d618006 0xc666458f8b36))) (q (q (w 0x2ce00180b2999b 0x3562681c0031a05 0xc6924d598006 0x2fde0018bf69a4b) (w 0x2a41dc0031075 0xc41f400b8006 0x212e001884a907f 0x211a420c0031081)) (q (w 0xc45748478006 0x2d600180b4915f 0x22aa458c0031161 0xc42248ab8006) (w 0x21660018858908b 0x3a0a161c0030585 0xc4384d718006 0x35f60018e7a90e3))))) (q (q (q (q (w 0x12f26c4c0031c41 0xc38544bd8006 0x4ce00181328e17 0x3f426c5c0031d99) (w 0xc4ff4d8d8006 0x27fe6d18a728007 0x29ca0d1c4550345 0x370c4074dab8bca)) (q (w 0x37162d88cce9b87 0x145265fc75d197d 0x7cc6494deb89b2 0x188c4078753197e) (w 0x27726fbc455105e 0x27a42f18dff97da 0x2be2703cdf7020a 0x17a42f285bf0b62))) (q (q (w 0x381e6fb81051c0e 0x315a707c6d11c99 0x135c5784e138dc6 0x8f45f685c51c43) (w 0x5cc18a88830586 0x17940af81c3038e 0x188c22a8109021e 0x389608286f503e6)) (q (w 0x24a2713c847115d 0x38c62f686cb120a 0x274437583f113a9 0x3bc07881c29c9b) (w 0x5cc43f886c81e3 0x8d4726487f822a 0x203c3e986f5108a 0x20440f981c7062a)))) (q (q (q (w 0x3946417862308aa 0x2e2729c7b90bd9 0x210443189070b02 0x248c72985d1009e) (w 0x21fc0c886671ca2 0x70c0e383150ad2 0xac37a875b0a72 0x38940f980f11686)) (q (w 0x1f4c4088c27111a 0x11544178623101e 0x8d43658fd68a73 0x1bd44558727047a) (w 0x1b1c14d46cb92da 0x258444982438486 0x8e436486848d8f 0xc2418786c70d93))) (q (q (w 0x1f436582c10e46 0x38d4483853b0b02 0x23c442d86f50aba 0x15a40e2458192c2) (w 0x199c3078191120e 0x2104423889b0b02 0x32fc34685cd027e 0x1d4c61388110dea)) (q (w 0x20bc40787d30ebe 0x7cc078886d022a 0x17b401584550c46 0x1f4c71287b91246) (w 0x20bc4088c27101e 0x90a2c0c4550c46 0xb0439183090d92 0x8d471880528487)))))))))) (q (q (q (q (w 0x90c4558727047a 0x24a44818895120a 0x14ec29b85ed124a 0x644333855d1152) (w 0x11c02681c510fe 0x23bc41d813f00a2 0x1d4c37a85390b02 0x308c01587b90ebe)) (q (w 0x2d1471281f301e2 0x1f4c4088c27111a 0x11544178623101e 0x22844a18e2513b2) (w 0x239c475888d1296 0x7cc24b88e311ca 0x203c3e98c271022 0x37dc22a882f0c46))) (q (q (w 0x32fc0f98ba51c0e 0x20bc311880f0ea6 0x8e45d2404788aa 0x1b4c359404d94fe) (w 0x2b52078c67b04fa 0x2c4c026813f84fa 0x2be458e8ab11c1e 0x1de46678c92809b)) (q (w 0x64641786dd0446 0x64455583cb1f69 0x1e5c3c7879b009a 0x11c3c687510f32) (w 0x188c65f88110e3e 0x64622a882f03e6 0x2bcc11c8f9b1619 0xeb435a41c594f2)))) (w 0x29ca121cde309ee 0x2e4229bcaf10472 0x121c6db0486 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,77077654945955001257967776),(3,1013406683718885509),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,7674638256168252850309),(28,125355601207437),(35,945824577762671780796691816479),(38,1520419677334451115720532706614095813189460993797339365408),(41,108203214755541699262603271),(43,13208413748962578186278),(54,7932847631706153353351),(82,539803820480350808250998997125),(83,314474553190408538990710325280),(85,108313439240333),(87,139103590383803),(89,389300641935207681905832873525591345864708),(90,3189150858733424164177580376726053472253952017),(91,631425893227710709316847943839),(95,38884340957047103400135936313234882695),(120,9076870067985376010409),(128,1491011),(131,5152348602382944499075917903282326),(134,14942159953224739758086),(153,14647012062339038109700),(157,11437512798288398827539),(159,1071983719337091241),(162,51513223638715148703515830934464299026),(173,117659959279767),(174,579423947584183263095757750431),(177,13208413752811003355174),(184,14094540948),(188,75564874335441879278280861),(190,8080475631340185878675),(192,63475505413779753958277267),(195,981889732597473426),(200,945837271815819127729798160415),(209,96718788507646094452449305),(210,96718788228420168440864793),(226,69519433400438769670594597),(228,1876183),(232,1876116),(246,8634058124478226407589),(256,77078097870501145153880262),(262,316950433490394291414177030221),(271,74961333834901890245099640),(272,139101979811997),(273,1121527164670107874),(274,1148544913740587177),(275,118210789040263),(276,7932928714643804070023),(288,10773389459995748507652),(289,1121527164602867895),(295,9076653871010986516646),(299,810742502202318980),(300,1026915284316102788),(301,1026919682362613892),(302,1026919682631049348),(306,8412530502476195242009),(311,10846928735012546469894),(312,10847144907794660253702),(313,10847144912193109417990),(323,819750800968704134),(324,1035927981531660455),(325,1035923583082487942),(326,1035927981531652230),(329,15503966423),(330,1139548158772584629),(353,1806001728584532012),(372,126034501461787381667758092),(376,9335106446975810519202),(387,86441664311034065799340054),(390,11437512780695877312527),(392,1679508),(395,128452426897000134244352014),(399,9076626847213997645974),(411,96718788228420167769726993),(418,626468390340754003970409906321),(424,14094073925),(438,14646976032994075500562),(444,837769598330101906),(446,1387141674136010772),(451,136904767946838),(452,71335183677961894706487477),(462,1396149973036613654),(466,9187442420738211446838),(467,21103725755664602793293956060455157782),(474,855785096552431766),(478,828761848849604741),(496,11437512783995016241190),(499,130870721258093759498174490),(504,136904768413865),(505,1108009767241474203),(506,12950091770787864870978),(514,114852675792886372512522269),(526,8633945525139679756445),(530,9335106447525364908189),(534,76473192036147686804832416),(542,9298023808193998979227),(544,1135011022027219100),(563,120897230824728158263427102),(565,8633945526239057166495),(566,9408893426020367302818),(580,631425893670432554441829171358),(605,2596440602764017399259205999001622),(606,342311506240749574),(610,887298196832829572),(611,896305396087570564),(612,950348591616016516),(613,124804368744580),(615,178125984538628),(618,13245293703768039637030),(628,127008023117960),(630,1468220762757849094),(631,1468229558850871302),(639,999917328669073543),(641,1035945575865442438),(642,8301958157414907936913),(655,15053020595190753755202),(657,923326993851793540),(660,932334193106534532),(663,986377388634980484),(665,119860593524899),(667,8412679160296561352741),(675,129661279064764051601522700),(680,887303695062114436),(684,108203214755541699263078479),(693,8781695134059420057773),(698,579423947990079194407487381654),(706,16979435581),(711,8634089656273022886021),(712,7637744768021773295756),(723,16845930644),(727,1837518131762454546),(733,1044961022799356068),(745,13208332683068297371689),(748,122060220711062),(751,122060219670551),(752,9408839397120100843670),(761,15053034108739421585474),(764,626472017450429907409703501986),(768,11363716799950899027988),(780,119688342092277903713206338),(781,77078097798412211074646175),(784,115461233888888550155075646),(830,115457101809195093984813111),(836,565269),(838,11437373174605322534943),(841,1049447026616762533),(854,77078356129422873676193954),(855,107598382910851808959569961),(858,1071984270166769830),(860,13208364209366676987945),(871,136905171460325),(891,13134604256868827963428),(900,1639370194458083372),(901,37480722140567033904218156),(910,1135037413527748780),(915,1648378493358686254),(916,1648386740299874350),(926,1144045712428351662),(928,631425893670486598187381883042),(938,15101190304),(941,14093889002891698135102),(948,1108007568822427783),(992,136905708314808),(999,140203303493808),(1002,59488956659663841706005026728650768388),(1009,1144052860663316666),(1011,96718751587136349269131295),(1018,940872213290279993158461399100),(1032,14093889002892771967038),(1033,316951037510537185169835950112),(1039,140203706269886),(1040,115457138711705833821421599),(1053,1751936540138848260),(1054,11437553313091718209561),(1055,1769950938648330244),(1056,1787965337157812228),(1057,886396201694677381888801579044),(1058,1751958533056086060),(1059,1823994134176776196),(1060,3318039),(1061,1842008532686258180),(1062,7748447747163028619411),(1063,1032480683002443303965184925716),(1064,103670111970446155260026902),(1065,3514653),(1066,3547445),(1067,869298094524981415),(1068,1769972931565568044),(1072,3318029),(1074,3318031),(1075,136354073288824),(1076,3481873),(1077,3547409),(1080,262470492037476332793191841836),(1083,3449113),(1085,3514649),(1086,3547417),(1090,3318043),(1091,96718788228421267012976657),(1092,16711868600),(1093,3547421),(1094,3383583),(1095,3514655),(1096,3547423),(1100,3252519),(1105,3481897),(1106,3547433),(1107,126035017979635242799349786),(1108,14352044320389790793794),(1109,1783483730447679532),(1110,14499618272979467206722),(1111,1819512527466643500),(1112,1842030525603495980),(1113,14942340130748496445506),(1114,1787978535861379090),(1118,3350833),(1119,126035018123768025208995866),(1121,10367592619970448998420),(1122,3121461),(1125,4828598639107266825844091419660092787478790153),(1126,93998262606108460088836164),(1128,3137847),(1131,3547447),(1132,126035018231867610875183154),(1133,93091568209844249846513669),(1135,101167217836179),(1136,129202415255684),(1142,3547457),(1145,16711688361),(1146,89464348038143194538647559),(1147,886396201694690895436865437737),(1150,3252551),(1151,3318087),(1155,14610298737421724516418),(1156,316951035850177090650483589142),(1157,3318105),(1158,3318109),(1159,32039854998555396720312336),(1161,15101075613),(1162,80273342496875),(1163,756685010740740136),(1164,2810177),(1165,8302039248048467902494),(1166,93696437024588977114857494),(1167,3514711),(1168,8781695141208258961583),(1171,1026900988382969956),(1173,864771401797632064),(1174,1134987379439861884),(1175,1143994578694602878),(1177,77078282130749907755303060),(1178,963850593599782998),(1180,9408947493956987871391),(1182,819735405523927094),(1183,106692426519482728196792342),(1185,3514721),(1186,1035908187637710950),(1189,3416421),(1190,3449189),(1191,3481957),(1192,2924825),(1194,11806488233050628382752),(1196,3449191),(1197,3481959),(1201,80273342496792),(1202,269902968788186869195566759980),(1204,1008886589873487968),(1207,810728206269186100),(1208,1837529677708247086),(1209,981897982155816976),(1210,124826092412252981700476978),(1211,14093884498192089227295),(1212,70730683699002957085638806),(1213,38388006850631808615448607),(1214,881506399244266231986032812052),(1217,3121529),(1218,8523224525002509566087),(1222,1148557008301211796),(1223,314473344264642967556124311583),(1225,7674624745369370738828),(1226,2596448046424512667958534423838752),(1228,129359785628248726321930260),(1230,3137893),(1231,9408974512256620175567),(1234,16712122597),(1235,2393557084698662332589892580884502),(1242,14020097521897922011165),(1243,126034354072493372836585513),(1245,1148541613997547665),(1246,10872848518),(1254,8633945521841614635168),(1261,1134992872366907445),(1272,38690090808141321588875284),(1278,11437661434119002185778),(1279,1121523861839069224),(1288,37783433390982034291671069),(1295,711649014467035166),(1304,4686036011203080773682),(1306,2596448046424069770453782051946525),(1308,314473344264642967556929617951),(1310,2596448045819606860650316225044509),(1312,15369773192),(1313,1071984270166909094),(1314,68915560935102388437680265),(1315,287233222680611878381157646344),(1317,940942028977764200924332826669),(1319,5172633490890096238072543470485671),(1321,314474553264218049226603929629),(1323,631420150387174527681011482786),(1324,1117012568181407864),(1326,828761849185239188),(1328,76473266007797403948957853),(1330,1139547610291798184),(1336,1035953266741813289),(1348,127558718456006),(1349,8560329705973257527462),(1360,7121271975400382447766),(1361,8560329705973257527465),(1372,8191340775257029165191),(1383,38388007003766291043885087),(1385,9408893443614701092999),(1387,139105000071341),(1388,1062977069301235887),(1389,11437553330685045284895),(1390,1044962121103302792),(1391,1116968032187777040),(1392,9150242661430939549736),(1394,1116972980930379896),(1396,828761848245551251),(1398,631420148985217471730276384918),(1434,96718788228420168440864797),(1435,9076653869361651949718),(1436,6936804533563372576901),(1437,115457138711705835902058558),(1438,115457138711705834291126303),(1439,6383316631413488566420),(1440,140202162667727),(1441,3383639),(1442,3383607),(1443,2547993),(1444,14093884498192760234015),(1445,3416445),(1446,115154907121677145612091424),(1447,11474446839726003904543),(1448,65892360838755939798630540),(1449,7748648030109607269857580502409238),(1450,2056340),(1451,16980476052),(1452,11437512784544503603222),(1453,11437373172956055117855),(1454,17114833132),(1455,1148541614467727510),(1456,3383679),(1457,3137917),(1458,56826191963905616159858828),(1459,123709488226454),(1460,108207678930658481849253958),(1461,14094344325),(1462,16845807749),(1463,93091568025196665124397081),(1464,11363568183911840456729),(1465,1121531562716209321),(1466,16980566252),(1467,9297884160865784561694),(1468,108203214782563847118823494),(1469,14130782487742193238120),(1470,17114833084),(1471,9150310206077084893214),(1472,14056995480657136582688),(1473,2039992),(1474,96718788228420167501348881),(1475,1843422),(1476,140204712665269),(1477,815220810108633112),(1478,21270224108092647469477738754936668191),(1479,136904768807096),(1480,16711999672),(1481,115457101795697489711996990),(1482,77077655117112677214994591),(1483,9150553421901131186296),(1484,9408965512753074151583),(1485,2548021),(1486,16711614633),(1487,9408668240540568117398),(1488,1139538264443338948),(1489,833201119059836952),(1490,2596435651003860257737006890909728),(1491,7932955736791659724950),(1492,127008023134358),(1493,475424894619898524779206213655),(1494,833265441161150488),(1495,1720525),(1496,7010591510958125006983),(1497,6863004042621361627236),(1498,122060220317831),(1499,115457138711704185023766583),(1500,16711590057),(1501,1212563),(1502,11437512780696078565398),(1503,8412724170455587283040),(1504,1108003719121903763),(1505,2629943),(1506,1112492474403037332),(1507,8633945523490613698722),(1508,76171108339870595208839340),(1509,1843360),(1510,7564011842069356322970),(1511,11363739315200122454036),(1512,139104999669869),(1513,136904768422071),(1514,16711606441),(1515,16980418748),(1516,9334921796642577686697),(1517,16711614647),(1518,846777897163399315),(1519,103366442524819),(1520,869299194305118377),(1521,968383332164452484),(1522,6936804533563641110676),(1523,139104999710901),(1524,16980590653),(1525,2596448046424512667958534558154784),(1526,1761428),(1527,107598235332395619655786537),(1528,16980025501),(1529,1002839641639843438053548269609),(1530,139654620700759),(1531,2150190453584585897409895756611588),(1532,127557107761288),(1533,1053947328648847525),(1534,3416373),(1535,16980222140),(1536,15369142405),(1537,1108003719927292039),(1538,13758603411),(1539,8781695141206178586793),(1540,7010591510958125162646),(1541,9408893424920318804130),(1542,3137857),(1543,123708347064456),(1544,17114800360),(1545,8559870280530370297880),(1546,881482221023039857332140146712),(1547,1144045712428376238),(1548,3449209),(1549,9372008966515296960686),(1550,139101979844796),(1551,6789217068525546537093),(1552,257522057164172478927826354196),(1553,3383655),(1554,2941285),(1555,115457138711701986202050622),(1556,16712122537),(1557,17114800312),(1558,1040432680804884615),(1559,1144045712428294318),(1560,1071984268623323333),(1561,1126021967331434643),(1562,1139538263033618601),(1563,36572293687334791498874900),(1564,7932928714643804045462),(1565,968375085894385718),(1566,869295894495019144),(1567,11474451310337933672480),(1568,316950433490362739825284718617),(1569,108206203191132585085149222),(1570,1148557008100057247),(1571,7895918079571503816727),(1572,1121498015665127448),(1573,11437553318590417354790),(1574,316951035850177090650282180640),(1575,7261870196599025378302320429162534),(1576,7261870196598804012843447135625254),(1577,2596405940442917354560615908376584),(1578,96718788372538105765789725),(1579,127558718603428),(1580,15570935944),(1581,86867928686625),(1582,13540387581146570522690),(1583,274854729019115366590001463342),(1584,10921215642752396894246),(1585,96718788507663686974177311),(1586,1148557009711120606),(1587,316951037953259041289128001574),(1588,8449437548707872874653),(1589,9335106447525834768546),(1590,136354877857879),(1591,11363716799950899028004),(1592,16980025517),(1593,9224371956382669463709),(1594,96718788507646094117044256),(1595,11437512784544503603238),(1596,62871706505693199774892168),(1597,4990052174054036508104200006320276),(1598,9224412492627606724791),(1599,89464348029142593159110694),(1600,810733703222796349),(1601,9371702663459204046949),(1602,9335160511064878760114),(1603,869283249304879128),(1604,896315842521899142),(1605,38388006895662307465281567),(1606,70729281719431206230294685),(1607,1044961022799618244),(1608,2596457951153752788629761435336736),(1609,2596435651003860257737006890876948),(1610,130857454665901),(1611,76171108339870595209101516),(1612,1148555905367113890),(1613,76473671809121789301661864),(1614,70729281719427357939589277),(1615,67102393593621030745907350),(1616,124826313813702166018711574),(1617,940873120095352198416701169733),(1618,846777897297813668),(1619,945865335302799494),(1620,8633945525140149616802),(1621,8633927506343123763357),(1622,1148538315596882077),(1623,1139538264443338916),(1624,117659958976631),(1625,1108013067185807526),(1626,828761849185280148),(1627,1121499673590669476),(1628,1121500773102297238),(1629,9335097462319832473764),(1630,7895855029175781105673),(1631,14093889002891697963059),(1632,96718788498638895331934237),(1633,1013428127618302111),(1634,9224227824150620070042),(1635,1148557009711120574),(1636,6715326459403781218327),(1637,8744621485983115149468),(1638,519972726879294643526573485491113964347436),(1639,1720341),(1640,1044961022799282309),(1641,314474552304843223513463832608),(1642,6936696435076882399379),(1643,62870636653085369849487502),(1644,287228385538451353318900097044),(1645,1126035161940942995),(1646,7748434239113395355795),(1647,623979815286658158755778363540),(1648,8080520668986331078804),(1649,135254830145686),(1650,11474397264393022095380),(1651,316932297389270077608584019990),(1652,136353804632183),(1653,14430011540),(1654,96718788498638894392385561),(1655,9224480046622352752787),(1656,123708347285640),(1657,138553766912117),(1658,15101313231),(1659,130857454641328),(1660,16712122552),(1661,117658684211351),(1662,9335174023510947725493),(1663,127558718603469),(1664,1013418780964036744),(1665,2150128559605231334346751075393563),(1666,3137895),(1667,1144019871287582878),(1668,117658348609669),(1669,6936754982421794029713),(1670,1144034165945630846),(1671,107901352330105554903859260),(1672,9076811512392852299974),(1673,127008694296791),(1674,1032535084037082625523725967380),(1675,118210789040275),(1676,9150553435095270719608),(1677,115457138711704186097483831),(1678,869295895300382880),(1679,8412562077158187901096),(1680,8301904131263823216797),(1681,9076694401758298259591),(1682,314470321470415540720478142508),(1683,127558449922184),(1684,846777347407683732),(1685,115457138711705833821364255),(1686,103367511432038388318232598),(1687,579414275845580449135289696413),(1688,7139725122455364574478527411396623),(1689,15101173920),(1690,70729281737446154495590559),(1691,123709957988512),(1692,122060220211335),(1693,71937838568131166416920721),(1694,8523251547150365376687),(1695,7121271975400449630368),(1696,9408708773487305965734),(1697,1148557009174192318),(1698,846777897163235461),(1699,105014636109975),(1700,139105000005820),(1701,1126029664986824828),(1702,125733008178428534619750462),(1703,9408911461310067622054),(1704,2596462903820788798352809651527711),(1705,140204511650014),(1706,130857253478576),(1707,1067447680156934276),(1708,3166850113202627131669033295454382120826470417),(1709,11437553330685045162015),(1710,9408911461862038323366),(1711,1013430327111630998),(1712,2576128491667288936085707345477676),(1713,9408893446911222489250),(1714,631423777607526361175199858847),(1715,67102393539577835217404049),(1716,7674638256169192398983),(1717,115457138711704184554004511),(1718,124826313813719212006031422),(1719,8449437547608159715461),(1720,4259616578594857141790073091914923799635935276),(1721,5132071146352543551689834926194838),(1722,108203214782563847118823462),(1723,8523251547150365401238),(1724,631420148985217473379543826582),(1725,6936718953624775065733),(1726,14905446628855839596585),(1727,42207978918347550889745713414492307604),(1728,9150233644881339097129),(1729,114852638899398225093468220),(1730,1148524020133961878),(1731,77078097870502242115002530),(1732,32038895664264827462058000),(1733,3456759802610970293228846808983953707041439748),(1734,2576128490155799620174094440783916),(1735,6494006103054195196039),(1736,15100805215),(1737,9335106449725394895010),(1738,1148553160883159219),(1739,9076870068535266418886),(1740,115457138711705835902189630),(1741,127008693616775),(1742,9297978754048064987190),(1743,15827450544176243048456),(1744,9298194926832661831741),(1745,16712007895),(1746,17114603727),(1747,125356406153333),(1748,287228385649131817761157406740),(1749,963862685743906841),(1750,40877493286893093070546677368456577159),(1751,846777897163571333),(1752,2150185509078721687470102641188901),(1753,1032480683002407281767987511332),(1754,1148557009710989502),(1755,9335079425378516115624),(1756,76774722469722402436710526),(1757,4259926916280068527172523943010285430474522660),(1758,1130538760830238870),(1759,11474018942780788867080),(1760,77078245219249011094184093),(1761,945862661508673457612233883710),(1762,1761301),(1763,1139531116677685405),(1764,1139548157094830229),(1765,11437512784544503373843),(1766,1053948428160475298),(1767,13909313432329279275016),(1768,140204712976574),(1769,1148557008100319422),(1770,869298094457921700),(1771,77078171589914098054824056),(1772,16980082875),(1773,1026918033095172228),(1774,9076798001593969991839),(1775,17114521807),(1776,886400735277397602011667947561),(1777,15503909014),(1778,14094344349),(1779,9150589481488032718968),(1780,1117010917370093688),(1781,127556637491333),(1782,981897982156210240),(1783,11437535333329435811878),(1784,93696104699460626541625351),(1785,103366442524835),(1786,7674638256169058181253),(1788,435807185773826451725500874887),(1789,9076667383459068944534),(1790,945824880326280696910781571103),(1791,9932816408),(1792,93696104730988573316341785),(1793,122060220391559),(1794,136903627645109),(1796,1071986467646464175),(1797,115758115495227372037423126),(1798,14020660473501886275644),(1800,9408965508355497582782),(1801,15369781412),(1802,115457138711704186634248239),(1803,115457138711701986000379951),(1804,99515802632220),(1805,74960485212607560323203220),(1806,9076766473646994022559),(1807,96718788228421268288020505),(1808,117660965437526),(1809,127008492937426),(1811,262463237744553761983627837444),(1812,129205569724432),(1813,9408839382824302059682),(1814,108203214755541697383784486),(1815,1396146124343336982),(1817,3088741),(1819,11437841578103627202598),(1820,1148545463832150192),(1821,107598678076773038438522948),(1822,1139516820879220900),(1823,107598678058756989990314020),(1824,1139514071965794452),(1825,1139516820744863892),(1826,14093889002893308944478),(1827,14093884495993535733819),(1828,140203236507838),(1829,389329884951174371177438968872876080545810),(1830,136892821864472),(1831,108203214755541699463929863),(1834,14429888669),(1835,108312969494662),(1836,96718788498638895130607647),(1837,89464347758918367367462917),(1838,1148555359436914878),(1839,89464348029139843910148101),(1841,70730204196258027511496836),(1842,74356870862035935812698271),(1843,945824880326280696910983061566),(1844,115457138711701987074228283),(1845,93696104699460626340372505),(1846,1148557009711014095),(1847,108202698242201285109932073),(1848,77078097852481246535712930),(1849,4624854909797813294788254985568404),(1854,9076843046387410460847),(1855,981902380337037398),(1856,4219251282054889266484086431613062),(1858,7674633752568625479820),(1859,124826313813717562738589758),(1860,15975456864323064266784),(1861,74961592138865116760277112),(1862,118211594346631),(1863,14094344339),(1864,14429888645),(1865,1148554258850832504),(1866,10921224649951181832200),(1867,1108003719927685279),(1868,1044949476047986823),(1870,127556637565063),(1871,15436906723),(1872,127557309087877),(1873,2596403464562838815329111993745430),(1874,115461875736723),(1875,936857587298787463),(1876,2040054),(1877,2040023),(1878,487337521147055890867025548293671013965856),(1879,122060220588167),(1880,8523395679379461947524),(1881,115457138711705835902189662),(1882,136905708019893),(1884,7564011834922329342097),(1885,1148555360443285679),(1886,17114833101),(1887,7674633752569565028492),(1888,70728949664524332602507421),(1889,16711606453),(1890,93696104744499372198453273),(1891,1468220762757849127),(1892,1116998267214233625),(1893,93696104915636158038458375),(1895,1765480330611507246),(1896,846777897163456669),(1897,140202431144134),(1898,11437274089914821238809),(1899,940873120095352198417774813237),(1900,981886983952621719),(1901,94569275629716),(1902,871548476862227120909902413841),(1903,123708950970527),(1904,115759148765143262890180658),(1905,1035950524204638342),(1906,77078356124919273377595554),(1907,16980590821),(1908,1044961021591658672),(1909,16980082861),(1910,16711983288),(1912,115457138711701987544252478),(1913,1044961022799421613),(1914,1062977070912282788),(1915,115457138711705834291388478),(1916,135254360244374),(1917,815243901531111464),(1918,1035923583082487959),(1919,140204712665245),(1920,139104932896952),(1921,1761476),(1922,869299194305118383),(1923,1876178),(1925,1035925232349929606),(1926,129757943177392),(1927,108505815248920068880187454),(1928,8449437547608159789189),(1930,8227964015537009361036),(1931,15101255887),(1932,15101313184),(1934,11474451341128017805416),(1935,1720453),(1936,314474552489265612859512143894),(1937,70126220762165797121491079),(1938,140202632265903),(1939,314474553190408538990576066592),(1940,1286277),(1941,9076622340864584368191),(1942,1108007568822427798),(1943,2596448046424512685994376161935428),(1944,96718788507646094452645936),(1945,123709957603473),(1946,9076870068535266394319),(1947,1071984270166999255),(1948,609138438975003871658112262309),(1949,1148548761964372158),(1950,140202833731774),(1951,1148541614736162970),(1952,1013431975908991121),(1953,114852638899398225093468189),(1954,1040449725517054102),(1955,15348267596607023644776),(1957,70126147164355531113824388),(1958,139104060186781),(1959,139104999710877),(1960,15369650324),(1961,1062977070777917636),(1962,140201625632927),(1963,16980082836),(1964,14093884498192558989367),(1965,140204712566941),(1966,1761413),(1967,1108007568553951367),(1968,70126147096801536703266948),(1969,9187347846801680384133),(1970,1013431975841890449),(1971,2924853),(1973,70126220762173494038659208),(1974,1108003719927685270),(1976,2089209),(1977,2474746160557239841457292339200020),(1978,15100805265),(1979,7932955736241568268438),(1980,93696104730988573517668377),(1981,2040039),(1982,17114833125),(1983,93696437024583479422345241),(1984,1053966022494265479),(1985,96718788372538105295929375),(1986,136904097587335),(1987,140202833797280),(1988,609133602644441524198700105860),(1989,9076766473646993891463),(1991,123709957595293),(1992,16711688373),(1993,16980582581),(1994,11363757332347545362452),(1995,11363865449525263376434),(1996,93091568047714663261249556),(1998,1761485),(1999,108205022599511867673821254),(2000,127557241962632),(2001,93998484012079937745469490),(2002,123709957873823),(2003,16711868585),(2004,74357461130824696754151574),(2005,9371954918370355814558),(2006,16980476115),(2007,16980476100),(2008,16980254925),(2009,15101313229),(2011,123709018079327),(2012,9408965512754617917655),(2013,9408663734191356371094),(2015,96718788498638895332106272),(2016,631420148874509976893289373841),(2019,8523251547150365376678),(2020,8818588628804915822788),(2021,9408911461862038323398),(2023,1148545463832068262),(2025,887308094182588581),(2027,59488916131983744046680402108340305926),(2028,1396180210076278806),(2029,119860593524760),(2030,99516138307731),(2031,9335178529859555410082),(2032,1032480683002443303964715139117),(2033,136904097587350),(2034,97021019962578340860665887),(2037,828761849185247365),(2039,950360688592978068),(2041,96718788228421268288036893),(2042,21270183533376267524117599657289572381),(2050,100617462030469),(2052,93998705413544518783713342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c53582391551 0x4140e286cf0a6e 0x1340c88c93174a 0x1e643cb878f0f36) (w 0x1c7c023878d0ea2 0x20bc22a8811197e 0x26a2023c1f30c46 0x1154023804d9d12)) (q (w 0x1d22023c1f3105e 0x216a0c8c2f705d6 0x1fe03f81c59076 0x90e455889904dd) (w 0x74009801912d1 0x1074690426f960a 0xe8c3b286a68a73 0x18fc7ed453b9846))) (q (q (w 0x117c8048c768b03 0x176a2f6c26b0e46 0x1b1e2dc87b5029a 0x331a364c2390705) (w 0x22c4b146ad8d5a 0x1b2e36f8c2d057a 0x1b3e15e8035056d 0x1b4e3c787911641)) (q (w 0x1b6e45489310c29 0x216e16282cd0875 0x1c9a431c3c31949 0x302c411487f8612) (w 0x226e5e18b34912b 0x3ea2450c44d0742 0xcc28948a98f66 0x23c626c85c511df)))) (q (q (q (w 0xd8c3d081370741 0x88e36a82229207 0x29f236ac4a11721 0x248e362890586b2) (w 0x249673f86d71e6d 0x1bec37e859f0e89 0x2abc2398b2c9253 0x3c63d980f09263)) (q (w 0x235c1d081271bc5 0xd8c3ca87bd1316 0x195414949618f0a 0x14c4296847308e2) (w 0x25b44b08aae92db 0x2c9422185e31cfe 0x149c296826f0daa 0x1c043fe49618a62))) (q (q (w 0x20c44b0496d8df6 0x14c4296852704de 0x25b459486d5164a 0x1b5c4944961893a) (w 0xd647e9496192c2 0x248c58886990d2e 0x1bec16589610d7a 0xdec36a8b250dfe)) (q (w 0x1bf41558f389247 0x1ac35842ab8dfe 0xaac34989618d66 0x1df41b985c11cae) (w 0xb2c1cc83930ee2 0x258256ac6ff0dfa 0x2bda4b0c6ff0dfa 0x351c2ee8d218bce))))) (q (q (q (q (w 0x13ec35d82a500d6 0x1bf43b8877d12c2 0x1b3412c4df78dfe 0xaae16582ab12c2) (w 0xe4415587b11a41 0x3f6c36a8b251bee 0x2384293852d0a62 0x127456a811b0246)) (q (w 0xaae4918a970942 0xe7236ac26718ed 0x38a2491c267025e 0x3e1c73f496180f6) (w 0x12942f485e7160a 0x149c29685311fb6 0x19cc2f4826e95ab 0x110c59d86170e86))) (q (q (w 0x14b42988fdb094a 0xaac58d87910a4e 0x2dec56a8b2d104a 0x1e0456a8b2d104a) (w 0x1af41558b1b0f22 0x127437d87011a96 0x1bec26b869695ab 0x24a45824d218dfe)) (q (w 0x3f6c56a85e91253 0x2b56293852d0a62 0x24c63cf87971261 0x2a5c7b182590721) (w 0x2d141cf86d506c2 0xb2c133829b113a 0x222473f4df794fa 0x37dc5ed8aae9113)))) (q (q (q (w 0x1ec33f89310886 0x18a4692493194fa 0x25ca6fbc80d1676 0xcac1ae83591262) (w 0x14b42988fdb0942 0x2c941558b1b0a4e 0x241224ec49d15aa 0xaac58d849d0d82)) (q (w 0xaac7768b108557 0xaae2508ad5164a 0x279a24ec6e31a41 0xedc55749058bd2) (w 0x1f02498c25f04ce 0x127458849738f4e 0x2b563d1881a893b 0x2bdc703c5e713cd))) (q (q (w 0x2c9440d87ad1c1f 0x1c0437e82ab15aa 0x3896133829a95ab 0x24c2714c1090979) (w 0x2aba498c7b506de 0x8e454b89311c4a 0x24c6360829d0536 0x279c4b0c96114f9)) (q (w 0x20943fd8b289c63 0x24c445189870f7a 0x1bec380832b1c62 0x1e5c53e86c10556) (w 0x14c473f8ad5165a 0x12743c185270a5a 0x8e41e08a968557 0x2294712829d155e)))))) (q (q (q (q (q (w 0x2ca441287bd1316 0x1b04195896112da 0x2b54596879714fa 0xaac253849d0f06) (w 0x100c45742ab93ce 0x1a1c5f9884305ca 0x2ff44a58c2306fe 0x8e414b889f113a)) (q (w 0x99c1b18b290f16 0xf3c557896d152e 0x1bc419583c9094e 0x29f424e86c10cf2) (w 0x116417288f6893b 0x1e5c1b186d506fe 0x22746118b4517fa 0x8e444f894b0d0e))) (q (q (w 0xee2253c6c10cf2 0x2222378c3b71dfa 0x1274293852d0a62 0xeda155c2ab164a) (w 0x210e1b78dfb1dfa 0xaae5928e070555 0x129c14b48899706 0x25862f38fda9263)) (q (w 0xaae444849d0555 0x1c042d887b50efd 0xaaa24ec36f0dfe 0x179c49242ab86b2) (w 0x14c429685270dfa 0x3dec58d48898dfe 0x2c6c4448b250556 0x1eac40d42ab8556)))) (q (q (q (w 0x1f2c41287ec924b 0x25c6458897092db 0x14b429882ab1fb5 0x1c043fd42ab8a4e) (w 0x3f4c34b45278df6 0x16ac46c452d8d32 0x2c9444489e68a63 0x2b562d287449113)) (q (w 0x1bfc37e82231111 0x12640f98a288447 0xfc07b84c69113 0x38c60f5898e97e7) (w 0x18ec31e8b2d1452 0x38d61558ac50656 0x1a62728c82d1e61 0xb4c1678b111766))) (q (q (w 0xe7a37fc6ff0df6 0x25fc46b8b61197e 0x102c6a5439f9316 0x279a6a5ca971767) (w 0x12641ad89c303fe 0xaac562832b089e 0x2eca729c98b11da 0x2ece37d870107f2)) (q (w 0x3986596864f1045 0xe7273ac36f076d 0x398451445cf8b9e 0x1c04221844d089e) (w 0xb943434e618dfa 0x1eb459642e585c2 0xcac7308e511cef 0x270a728c2ab158a))))) (q (q (q (q (w 0x39e64f381ff011a 0xfe447083730721 0x39e44ca80850116 0x2b1419582b10552) (w 0x88c58d87910556 0x39e627c8c888553 0x39ee2d885150b82 0x3986730844f1ced)) (q (w 0x12641fc8863155e 0xaac562832b132a 0x1e443de898b11da 0x282273bc2231636) (w 0x8cc73b81f71caa 0x252c73d84cd0d16 0x179c57b87bd1302 0x1e441558ac514b6))) (q (q (w 0x2c6c35f82a90cf2 0xaa637f87830446 0x37ac47046ff93ce 0x37ae6908b1094b7) (w 0x38d46ee4e778d7e 0x7ac3da8b051452 0x39444f38aaf0bd2 0x26544c588ed092a)) (q (w 0x16c45d98e770f7a 0x88c58d87910656 0x2b1437f8a970f0a 0x3ee237fce0f0556) (w 0x377637e87010f5a 0x2b1437f88371251 0x304459246ff8556 0xed271ac6ff1253)))) (q (q (q (w 0x149c5944e5182a6 0x1f1a293cac51052 0x39ee37f8b2507a2 0xcac09b8bb31211) (w 0x2bda484c2ab158a 0x2aba484c9091b46 0x149c4f3890907e2 0x1bfc5928e35165a)) (q (w 0x149e73d8a970556 0x1d142f285a51609 0x1bec37e87a715ee 0xb2c1af89e70f7e) (w 0x24c237fc2ab059e 0x1b0413382390f16 0xd941b38bf69213 0x38d63d487be9263))) (q (q (w 0x312a37fc5270dfd 0x235c3cb82671c5a 0x38b64bf8c231316 0x1bf437d8ad506bd) (w 0x149c58282cf0596 0x178c57b4e7b8556 0x39ec37f8b251d07 0x3a6e1b783dc9d13)) (q (w 0x279a75bcf77076a 0x3bbe24c8ecd8406 0x3ada6f5c7831bd5 0x110c2278aaf02a6) (w 0x28a44f382030932 0x1ef44c588ed18c6 0x1e5c1958e891bd6 0x2c6c2938a7d0d86))))))) (q (q (q (q (q (q (w 0x1bfc592882d0446 0x39ee73d82ab158a 0xcac22184851111 0x2b52444c2ab158a) (w 0x3bba56ac6fb0dfa 0xaac562832b1cc2 0x1f60e2807c9cc3 0x2b1441b8e611d05)) (q (w 0x241458241c58556 0xb2c293835f15aa 0x2cb449482ab059e 0x1eb474142cb9cf6) (w 0x22240e28aae8a4f 0x262c47685271036 0x1e4441b87830f7a 0x1ba43718b251622))) (q (q (w 0xaac56286fd0e02 0xb2c35e82231636 0x149e3c187bc838b 0x190c557844d1451) (w 0x110c40d881f0f5e 0x383a444c6fd0e02 0x3b4450449059bba 0xfe45d98411152e)) (q (w 0x2d745948833092a 0x2b14444832b0df6 0x241458248898556 0x2c920e2c1c5120b) (w 0x71616581c50dd2 0x2aba494c6e90595 0x11542278a291ca2 0x20b47294ad58886)))) (q (q (q (w 0xaac5628929164a 0x2c42594c1c5165a 0x2ca43de87830dca 0x2c6c3cb82cb0d7a) (w 0x714596882d0446 0xaac5628929164a 0x1b8c3c18b109653 0x1af42718e2d0f7a)) (q (w 0x88c58d87970596 0x2c940e28b2d105a 0xaac53e8ac51252 0x383e3b883909bbb) (w 0x37765948ddd0bb1 0x1ef43ab875318cd 0x394e30b8e51873e 0x2ca453e82671bba))) (q (q (w 0x2c6c3cb82cb0d7a 0x2cb4227882d0446 0x2b144948b25038a 0x3d744704b298556) (w 0x2386594814b02a2 0x29f430b8267073d 0x270c3a1835b0ce6 0x318c0ef81ef160a)) (q (w 0xcac4c588ed0932 0x88c58d87970596 0x714596844f105a 0xaac5628929164a) (w 0x99c3728a7c9653 0x12644718b451896 0x16c46f28a0903ca 0x1e143c18a971622))))) (q (q (q (q (w 0xcac59487bd0eae 0x2c6c3cb82cb0d7a 0x2cb4227882d0446 0x2b144948b25038a) (w 0x238451447578556 0x3b3458247578eae 0x77c16587431986 0x2c94416832b0932)) (q (w 0x2cb41558ac51252 0x1d0e4c588ed038a 0x1d0c51481eb13cd 0x2c94416832b0932) (w 0x7145968ac51252 0x1d0e155898b11da 0x28a40a98e9b077d 0x1d0c221845515aa))) (q (q (w 0x2cb41558ac51252 0x1d5c55787b5038a 0x1c041b78d4a8e87 0xfe41558ac50df6) (w 0xedc0a9848a8e03 0x2b5424a87010776 0x262c47687430566 0xb2c19582d3059e)) (q (w 0x2b144948b25105a 0x1ed40e28b2d0556 0x2a5a159c757155e 0x1ef2169c785093a) (w 0x1e5c16586bd0566 0x2b1441682231636 0xb4c0e28b2d0556 0x24a45928757155e)))) (q (q (q (w 0xe7c46b85ce838b 0x113c3cb898b1c5a 0x381c59242b384ce 0x7160e28af71252) (w 0x2a5c0ff8bb31329 0xaa473b8deb1386 0x71419582a506b6 0x20b41118b1b0f22)) (q (w 0xa22154c2ab158a 0x16c4154828b1d1a 0x88c16785e715ee 0xa2a154c9e7038a) (w 0x89a151c05d0546 0xa26145828900d6 0x296a165c06b1f15 0x222458242d39a2e))) (q (q (w 0xaac56287bd106e 0x25fc1118b1b0f22 0x15c4af8c2311da 0xb2c14682d309c6) (w 0x37ac73b8d211622 0xa2415282a1053e 0x97c58d87ad0b62 0xb3c11181c50546)) (q (w 0x24120e2c2a9165a 0x2cb40e28af70bc6 0x1bfc59241c58552 0x71459286e9038a) (w 0x88e61f8902838b 0x1d1a144c7cb0fdd 0xa7e0e286fb0dfa 0xdfa151c6071a49)))))) (q (q (q (q (q (w 0xa7a152c2390f16 0x17a4592429f8dd2 0x167c582429f853e 0x95a14fc74b053e) (w 0xf0442142a9807a 0x1a2c12086848557 0xb2e1b2837e8483 0xb3e30f87211015)) (q (w 0x16d41bb814919b9 0x9a4275805685a7 0x1bec37e829e893b 0x2cda0e2c9e7038a) (w 0x2dec59d429f8786 0x3efa2e7c7810f1e 0x216444b461f8406 0x1124457427184e2))) (q (q (w 0x47c60046fb88a6 0x142c283869e8dfb 0x142e3af86a68a0f 0x1bfe18583130d4d) (w 0x2e0a2800b10dd 0x5161b18f1d0741 0xa62380c7950a4d 0x1d0e11c86791196)) (q (w 0xa2a3abc6431889 0x210e0ee80630642 0x21be1058fbb090a 0x27e45078fbb13dd) (w 0x15c2b187289113 0x21be321886e8ac7 0x207a465c6431e65 0x23863958643090a)))) (q (q (q (w 0x3aca482c7070fdd 0x10ac6db4929904a 0x1ecc3d78b209387 0x10241be49e78776) (w 0x8f41be4a098472 0x103c4824a29880e 0x27247ad89ea920b 0x144252dc9d313da)) (q (w 0x1d3a53ec6d70b3e 0x3f6a54bc70d0dc6 0x98c4384aaf8c6a 0x7146b94ac589ca) (w 0x1ade14286b695ab 0x11a4237822d05a9 0x2bde0e283b90776 0x22aa582c0251cb5))) (q (q (w 0x1f4c6fe432f865e 0x2c6e16f829c9623 0xcba592c7af077d 0x1f414c432f866a) (w 0x2104455832f0606 0x100c165407d93b2 0x2fdc03e82968597 0x65406b407d93b2)) (q (w 0x18c14540d78332 0x8bc11683b69653 0x8d4209837c965b 0x30061b289749767) (w 0x207261fc72b1249 0x1aaa66ec7af08e6 0xb8c14e46ab84ce 0x352e3b986969a43))))) (q (q (q (q (w 0x35ce3d5873918c9 0x212c01780270531 0x1c6c12b4ddd8276 0x66c0ca849684af) (w 0x11b60e2846c8337 0x2fa16ac1c505a9 0x71423540bf838a 0x1c6e0e2897888d7)) (q (w 0x32724bcc1c518f5 0x7145e44c7b838a 0x10960e284249793 0x32a264ec1c51955) (w 0x71420e4ca9838a 0x15d60e28574883b 0x34ba64bc1c5192d 0x71469a4cab838a))) (q (q (w 0x2e560e28b949a5f 0x2fea4e6c1c51399 0x7146054bfb838a 0x5760e2815c9817) (w 0x31aa69ac1c51b25 0x7146b24c6b838a 0x35fe0e28d7e9acb 0x2bb26bcc1c51af1)) (q (w 0x7140094aed838a 0xbc60e282f08027 0x7200cc1c50031 0x714569401d838a) (w 0x2de0e280b695a7 0x361a2fcc1c50bf1 0x7147384d87838a 0x37ae0e28ec09b27)))) (q (q (q (w 0x37323a0c1c50e81 0x7140024dcd838a 0x358e0e28d62800b 0x3232216c1c50859) (w 0x7147314c8d838a 0x295e0e28a569bfb 0x3f7a1a2c1c50689 0x7147724e07838a)) (q (w 0x2f1e0e28bc69cb7 0x3f02530c1c514c1 0x7147c04e61838a 0x163e0e2858e9cc7) (w 0x14e20f6c1c503d9 0x71444a4539838a 0x7160e286ac912b 0xa5a356c3c113a9))) (q (q (w 0x272a738c2330656 0x25ba73bc9df0422 0x53c1da4e7b8026 0x4c00e893c9d07) (w 0x4c00e892c9d13 0x3a6e2c985871cc6 0x3ade2c985871a19 0x4c00e80191289)) (q (w 0x3b3636c8fce9d83 0x39ee00e80191cf5 0x245e009801d122d 0x12e42598469178d) (w 0x34d45e38d3e9da3 0x3c9269fced1083e 0x3bbe6358ee5890e 0x122277ec6790d0d)))))))) (q (q (q (q (q (q (q (w 0xdfa244c77106e2 0x101c4574f098ec6 0x10444fa4f1387f6 0x3c2678487f09e37) (w 0xe524d8c1ff1361 0x1a2a78ec22f0456 0x1bb4786468b8cf2 0x3bbe7778b7c9e63)) (q (w 0x3cde1ad86ed0579 0x3ce61168cfb0775 0x120c6058c9d17c9 0x3d260f789ae97cb) (w 0x3d6e1a1834f05a9 0x286a7b1c6ed0572 0x218a7b4c20b042e 0x11ec16a424d849a))) (q (q (w 0x19e47eb48638902 0x15c42b988189edf 0x15dc3294f818a06 0x7a7c3cdb5198e) (w 0x3e2e009801d0032 0x272408b811d12c5 0x3e6e3e688be9f1b 0x3ea6324865104dd)) (q (w 0x3ed62cf86ed0e99 0x3ee6203823d06fd 0x1b64395834f0e8d 0x245e00c89169f7b) (w 0xb52744c0191d11 0xdbc4544fbf88d2 0x3f0e38186869f83 0xd643768fc91f69)))) (q (q (q (w 0x8ac71e8a629f8b 0x3f3e13d8e829f9b 0x25a27dfc46f1f7d 0x30227e8c149029e) (w 0x190473d4fd58902 0x21fc24a4fdf8c6e 0x327c16a487f901a 0x385424a4c9f90c6)) (q (w 0x1b943868d4a9fcf 0x97415b4d4b9dce 0x11ec5fd4fe98d9e 0x3fc631b8fda9fdb) (w 0x12d27fbc4591155 0x85c6464ff99b9a 0x32ac1a0841c991b 0x5245724cab9da2))) (q (q (w 0x2bdc6bf4ed1829e 0x2e3a7fdc36f196a 0x92465d4b8f8dba 0x3cde0468f369977) (w 0x37027fec72f0d65 0x29626e0c2d51932 0x1c4c52c4fff8c82 0x1d2a800c8030fb2)) (q (w 0x2046fc50038e6a 0x1c3437286989bf3 0x3c8e36f8f22a00f 0x12ba805c5250cad) (w 0x1ac14642138426 0xda47708e68a01b 0x1d8c4064ee18fa6 0x3c8e0428f22a01f))))) (q (q (q (q (w 0xe641b8824505a9 0xd346fc50118726 0x404e3838d609bf3 0x296480ac7351f69) (w 0x1f643898f5b05aa 0x297c3ff88030fb6 0x405e376859f186a 0x3592799c2151e65)) (q (w 0x85c655461b8c36 0x1c3c269869e9957 0x18d431f8a588d3f 0x3f9e2298fe69acb) (w 0x296280cc17715c9 0x35d280dc5870b26 0xc641464d759e1e 0x40762c68a58851b))) (q (q (w 0x19f66c18b630cf9 0x1d3a5b1c481077d 0xf1c655501f8b2a 0x1e743d08aaa9957) (w 0x408e3218f8ea043 0x4096115822d056d 0x204a813c26d1c4d 0xd8c48e43318662)) (q (w 0x247638a82d49027 0x3ff416a50299006 0x1c547df84b09ffb 0x1ffa815c3c706b2) (w 0xfe46d4502d884a 0x8ac803502f9396 0x40c661187d4a00f 0x40c2819c31b05e1)))) (q (q (q (w 0x1a1c4a98949114a 0x40c61b186790472 0x33e281acf93150d 0x18dc74450378792) (w 0xf3c2158c9a9d13 0x34cc7ef866e9937 0x215c3784fdf8422 0xf2454246f1876e)) (q (w 0x21541be4857879e 0xdf42c2897ca073 0x40ee39686b492fb 0x39a81ec7d90ffd) (w 0x10ac7e9503f85ea 0x3f4e34b8699085e 0x1dac4f0870d1a92 0x84450a50418eda))) (q (q (w 0x4116396874ca087 0x95e34b82570d35 0x136e26d82550d35 0x134c0f685890e9d) (w 0x1a6434b87d91b9a 0x29d43628afea08f 0x1b146578a50a093 0x1af411582311466)) (q (w 0x2bc3b99046995f 0x2c5a6a4c70d1a92 0x1ce46a14c839906 0x411e36289e09a87) (w 0x1d0623987af0e81 0x35660d080971ab1 0x34d4217846d1a85 0x35263718d489a87)))))) (q (q (q (q (q (w 0x2a5a5eccbd91f7d 0x352457f4a978b3e 0x41362358ff8a097 0x3fa61e382751fd1) (w 0x40ea057c0af1b99 0x1c547de503b89e6 0x41162c490449f7b 0x1f6452c84f30bf1)) (q (w 0x40a22fcc76b14be 0x1ffc3b987db1cfa 0x11fe23f82d4a053 0x413e38a82ed0e8d) (w 0x396a79ac72d1e69 0x109421c8e5b8e66 0x3bf63608efc8873 0x303465f5051929e))) (q (q (w 0x113c626849720a7 0x415e0fb8a02a0ab 0x203c40584491a49 0x2ede5b08bb6a0b3) (w 0x1dcc3ed8e7d05a9 0x3bd63668ef4a0b7 0x41762c386410cd5 0x1fea622cfa91889)) (q (w 0x1dcc2964fa98e32 0xfa421d452d8ff6 0x41863e48be8a0bf 0x1a725b1c28316c5) (w 0x414c649506385e6 0x2d8e3d98b62a0a7 0x15420c4c5ff0311 0x19142f0403b8076)))) (q (q (q (w 0x17861e18fc08aa3 0x40ea34fc6e30d3d 0x1b045f74fc18dae 0x4ee3d0813a97df) (w 0x25b2494c78f1251 0x83c465496d8f02 0x40ee1058cc29197 0x401a409c79b1025)) (q (w 0x1e1430050078462 0x39f63d98e7c8c03 0x2da79ac6d71e69 0xb7c38540b78c9e) (w 0x236e3c588da8e17 0x2252712c6c31c49 0x1e7c36a48958f5e 0x318e4178c628dab))) (q (q (w 0x1aaa2e7c8250b9d 0x1e5c16746ab8f3e 0x3ee63c58fb8859f 0x370279cc22f1e71) (w 0x1e2476b4dc1993a 0x34fe1e38d3e9daf 0x3112808cdf32021 0x3c744bc47578eae)) (q (w 0x31163c48fe092f3 0xe7a2f6c79b0bd9 0xdbc244439f8f36 0x2f961e18be48913) (w 0x35426bfcf1d1afd 0x9ac6284d518f0a 0x3f86360903098a3 0x1f52770c4591dc1))))) (q (q (q (q (w 0x12fc56247d58472 0x2b167228ccc897f 0x416205ac1e30169 0x1df42df4ccd8f2e) (w 0x391621b81210726 0x129a6fcc2071bf1 0x20d430f44a78f16 0x35464128d508c3f)) (q (w 0x3f82628c79f18a1 0x1e6c7704fe18f16 0x36d46b98e069dc3 0x4174744866a9ae7) (w 0x36460ef8d909d13 0x2472818c6370cd5 0x24763ff88030fb6 0x1cd43a65059884a))) (q (q (w 0x414446350658b12 0x1d546998ff0a0a3 0x3aa27c7c20b1f1e 0x3f243a24ff18f52) (w 0x308c45187d4a0cf 0x40de3d49036a0d3 0x255c1d185cd0d55 0x1aa2835c267119e)) (q (w 0x233c4ab839d0b9a 0x1ddc1df506d8f3a 0x18dc7ff506f8ed6 0x218c6b38c9e9fff) (w 0x359e0bd81d8993f 0x125a838c4eb0ba1 0x80c4e45053a0a6 0x1c7c35c507383fa)))) (q (q (q (w 0x41de77e8b1ca0eb 0x41e61058fff0ce1 0x29c453b86bf14f1 0x274436189e2a0f7) (w 0x411e82389d0a0fb 0x302c38a904f0ff9 0x413e3eb8dd10e56 0x131a83fc6370cdd)) (q (w 0x3ef4605508189f6 0x8c41124fbd9ba2 0x1afc59042259f7a 0x1afc5494fbd962e) (w 0x2efc58050839522 0x401c3868a60977f 0x278435f89e2a10b 0x31ac6ec82d4a10f))) (q (q (w 0x422600e8a1e9bb3 0x8c4533872b1ab9 0x18d42c04d5d845a 0x7400984ca8b03) (w 0x1dcc3ff508b8032 0x13be47f84eea11b 0x1c2a847c7bf1661 0x252c4be509187f6)) (q (w 0xa4bec23917fa 0x1e2c514837d047e 0x34565fe8d148007 0x2c4a849c3f916f9) (w 0x12413950958f7e 0x126c1078d808093 0x2ff422a88e51456 0x40a41fc837d20a6))))))) (q (q (q (q (q (q (w 0x1e2c11c904f211e 0x2c1c52f87b3212a 0x19ac30b8ab103be 0x3dec583859f0cea) (w 0x29fa139c5e50dae 0x3dec54c4d819ef6 0x9ce6c08273209f 0x9ce1398f7b13d1)) (q (w 0x17126c0c5b314b1 0x315c12b9095807a 0x95e33d86d109ae 0x4645dd427384e6) (w 0x2a1481b8a868da3 0x350e6a18b7c9777 0x27a284bc72f0e99 0x425466850998bca))) (q (q (w 0x3dec84c509b89c2 0x34d42559096a13b 0x167c5e586d72052 0x428652f909f8f66) (w 0x28ac6998fff0cdd 0x3dd2851cb0716fe 0x429e4e290a58432 0x428c098816700f6)) (q (w 0x42a65638b0714fe 0x42ae56390a1160d 0x19d40f485a11389 0x42b60ef8b072146) (w 0x3dec558909d2155 0x1c4c299427384e6 0x1ecc36b90291e6a 0x1ffc3ec8803211a)))) (q (q (q (w 0x1f5c56b8b5ca157 0x8bc11683ba95af 0x3a5674a906ea15f 0x42c604e811f0369) (w 0x1904061c0c303b9 0x42d609285bea167 0x1f642d98cdb1e3e 0x12cc81984b8a16f)) (q (w 0x42e62f38272a067 0xdf411c825713c1 0x1ef412b9046a177 0x42f64e987850f26) (w 0x42f44c588552175 0x42e44e889d304e6 0x9cc1fc90aa84e7 0xfc2139d0b913aa))) (q (q (w 0xbdc12e50b98dba 0x119a85dc2b70d9e 0xc6c16a44678586 0x17945ea8b068637) (w 0x179455350bf84e6 0x2ebc52c50bfa17e 0x10ea860c7750fb2 0xdd45518baf0aea)) (q (w 0x218c1df877b0efa 0x43043ff87fb05f6 0x297c13e87b320ba 0x7345c34575a172) (w 0x68c59850c39796 0x1ecc814822507f2 0x35ac59850c594be 0x431e3ff8b7d0f92))))) (q (q (q (q (w 0x15d636f90c30ae9 0x11545b08ef120a5 0xfe45fa88e30c2e 0x8948628b87211e) (w 0x42e452f87b32052 0x414a778c1eb0dbe 0x18b422a81a31fca 0x3bc45154fe583d6)) (q (w 0x42e45638a990aea 0x2a8c78f90808aeb 0x3bc63bd877d06ee 0x3c7c28c85b32035) (w 0x1efa80dc4d90116 0x2ac436ec7a50dba 0x15d613990bf0aea 0x42e4840c5e5160d))) (q (q (w 0x423c85c90a0a11f 0x2e3e1e98b8ea11f 0x9cc2ba908f1562 0x132c2638aa28aeb) (w 0x218c1238f6a9547 0x53c0a48aa30752 0x423e2a785bc9ed7 0x10361fe840d115d)) (q (w 0x42862008413115d 0x3eb63898fad175d 0x1f5c3d586431ae5 0x15d62f385749ae7) (w 0x272a85cc1df1795 0x110c22a83bf2186 0x2e1c778861720a6 0x273c36c902907f2)))) (q (q (q (w 0x1e144ea827d0f66 0x9cc2ba89d32172 0x3bc411289ec9de3 0x15d44eb89d504e6) (w 0x3bc622a9052844b 0x277a814c3650701 0x15d411290bf8bc6 0x178c84f89de844b)) (q (w 0x15d44ea8225139e 0x8945ea89e8844b 0x896139857513aa 0x492139c5a10a31) (w 0x17143ba85b51e9e 0x25ba2bac4d71e0e 0x46466a496f8232 0x2b92861cae519ab))) (q (q (w 0x35cc59850c58232 0x1b74864ca5f1456 0xdf416c849aa197 0x13447ff50cd880e) (w 0x1b642d0866d0a32 0x16867bd8a2b138a 0x433e46b89a9101d 0x16825a3cb471205)) (q (w 0xa3c0ef81ff15be 0x430a2d0cb07158e 0xcac5058c2d0416 0x88c24c83f90812) (w 0xe6c1eb8a2b0b42 0x179458386df2036 0x204c5a288e3089e 0x89409b85e7158e)))))) (q (q (q (q (q (w 0x17442778f128b43 0x1d6c70b80450ad2 0x71c0b384991022 0x16840f58fe50c5a) (w 0x223c48f88e31352 0x23545a288d710f6 0x1e843508813089e 0x2b1c5918225026e)) (q (w 0x7ac11144ef8bce 0x432c8498223889a 0x2b1c58384ef1662 0x3dec2f285e7044a) (w 0x26a41fc8dc289df 0x1e2c2d0c8d719b2 0x18b42308b131206 0x406c8518b310aea))) (q (q (w 0x297c58386df1a86 0x1794277848f171e 0x13be2f382250f42 0x2a623adc5e5151d) (w 0x13be2f384ef0dba 0x2c4c364c78b0d91 0x1a3486446dd84ae 0x1b7256fc3631026)) (q (w 0x4dc56f88cf17fa 0x420436eca7f06c6 0xe6c1ea8b91158e 0x2b7e27785e7044a) (w 0x428c8548461168d 0x19646a18b31215a 0x179c8408a5f091e 0x3dec56f822509de)))) (q (q (q (w 0x26ba277c5e7209e 0x414c0ef81fb1eea 0x172c7c789c90812 0xd8c34688131396) (w 0x113c2f189df0f0a 0x3c7c6b58a1e95bf 0x1dd43e486d11f1e 0x8cc3ff89c91e46)) (q (w 0x18045e783f90812 0x233c46b8bfd1352 0x2b7e2f189df15be 0x273c6b9902f16f9) (w 0x2d1c56f89ec968f 0x2b7e3c285e313be 0x27844c588550d91 0x2b7c4e88257217a))) (q (q (w 0xd8c1cd89d707ae 0x13bc4e9822513d2 0x41fc6998fda95bf 0x2d1e4e58e771dbe) (w 0x11842d04b8f8cb2 0x27b45c78adb0c5a 0x8944e787a11a86 0x13bc4e989e90f0a)) (q (w 0x13bc4f490bf15be 0x3da44fd42259ef6 0x1686290900a89df 0x131256fc5e71415) (w 0x13742998019003a 0x13242e144dd89c2 0x1de473e905889c3 0x16fc5588a5f0dae))))) (q (q (q (q (w 0x43c0828adf0bce 0xd0c85d4adf844a 0x35ce10b9032985b 0x370e50584311ead) (w 0x2b7c70bc5e71531 0x298413c8c2c95bf 0x298636c908520b2 0x28ac3ec901d20f1)) (q (w 0xfe486387ff17fe 0x2c4c3c5823906fe 0x2c1c5308a7f04ae 0x235c5fe89a90bca) (w 0x282c5638813119e 0xd8c08785e714be 0x8941eb8e17026e 0x35ca12bcadf0736))) (q (q (w 0x179c6e14a618862 0x95c1128105021e 0x3b1212bcf7b1c2e 0x4dc6644adf86c6) (w 0x2cc44c68b06985b 0x4142f385e514be 0x194a12bc22504ae 0x95a329c5210a4a)) (q (w 0x21b408a42579ef6 0x3f6a08ac9d91076 0x1de42d984d11e6a 0x4142df85c50ede) (w 0x31da112c257044a 0x21c2436c45f04c2 0xdd4665460f8c1e 0x41bc1df87ff0ff6)))) (q (q (q (w 0x332e05d80e29993 0x15be2a4856f0031 0x16f20a1c1431be1 0xd426b9c4c9098a) (w 0xd464be89b7020a 0x1a264db868906f9 0x41326e1cfbf0e35 0x1ffc40187db0e2a)) (q (w 0x42c08988469be3 0xd8c1524ec5a142 0x3c8e6f88a2a9e27 0x42627abc5e32139) (w 0x201c8364f698bc6 0x19e41528bfd20d6 0x2fa413383630d82 0x278c4eb904113aa))) (q (q (w 0x1ea43c6876b13da 0xf52403c28f0f7e 0x304c1478807091e 0x1ba460887bf0f52) (w 0xdec2f185e51706 0x3d42403cf691eae 0x1c3426b86e31ea6 0x275c41789ec9827)) (q (w 0x2e0c37483cf1822 0x17944038f6913a6 0x3d4e08988da900f 0x3d5e1be83670979) (w 0x1f527b4c5b30b79 0x228c4ad86c90226 0xd8c46788d317fa 0x231c4518ddc9eeb))))))))) (q (q (q (q (q (q (q (q (w 0x20fc08988db1842 0x19e47ba81430276 0x99c1b182390d82 0x1cc43028a588287) (w 0x1f5c6da881f0ede 0x1b5c6ae48db9d7a 0x37761048df09b6b 0x37c63b7877d076d)) (q (w 0x3e3e598882f158d 0x3e3c41b882b1595 0x20146da8d429f1f 0x3f964be88749b6b) (w 0x381c16a83ed11b5 0xfb652f87d715ae 0x236e1ac83cd0961 0x402e1e682450721))) (q (q (w 0x4006215900117cd 0x407616282c90919 0x716217846d0389 0x8c429985b30efd) (w 0xfac3bf502f845e 0x3df456b8e9f0876 0x1f5c6e88f870b66 0x1c54176874a9f0f)) (q (w 0x1ffc8168f86a083 0x3e1e3eb8cc70e66 0x272a826c8c10d91 0x170a827c141026e) (w 0x4c00c84c9024a 0x1c6426e8533003a 0x1f5c2438e06a0d7 0x215458286c8a10b)))) (q (q (q (w 0x3f8477e8953114a 0xd8c3c586c10472 0xc0c6c44b0584ce 0x389e11e8e269fc3) (w 0x3b9c6a587d909b9 0x1f0c67e8c9a9a97 0x2a9a3e1c42b079e 0x2c040e28b050f5e)) (q (w 0x2a3c5268a7515fe 0x2df438184a91796 0x2f2a64dcdb516ba 0x424e3ff8cfd8952) (w 0x179c4f6509d8ed6 0x326c85ecb312143 0x4040a18a3a9937 0x3502861c9ad1356))) (q (q (w 0x294452a90c3045e 0x8b451b89f31466 0x50c3a08aa694a3 0x29d457f8b011406) (w 0x26ac5478ad1149a 0x740924143935a 0x3c7c40f86350e83 0x34d4236876f0e66)) (q (w 0x3bfc75e898d038a 0x2df45ae87151b4a 0x3bfc636814314a2 0x50e64d90bd1b6a) (w 0x20e40a18f7d2179 0x50e24788070fca 0x170c0e2c4cd0d5d 0x277a41cc7750e06))))) (q (q (q (q (w 0x2c1c40389ab8bce 0x179c4e849ad900e 0x1fea52aca7f14a3 0xa943ba87651f86) (w 0xd4611c894b06a2 0xfe440188390ffd 0x252c4be810506a2 0x1d06009874086a3)) (q (w 0x127403e80770531 0x26bc4f183650826 0xdf436489e51392 0x255c4a988550bce) (w 0x8e44be86af113e 0x179c4f040778d8a 0xa6203bc07700fb 0x1ec11c897d113e))) (q (q (w 0x271435e8b1313d2 0x41bc3a6825f00ee 0x195c07680f50aee 0x86425184ad024a) (w 0x244c5c390ab0422 0x414266859f1796 0x1f642df85bd1e3e 0x200c3ff87030eea)) (q (w 0x20142e38a5519fa 0x1de4d683d90286 0x127654c85e713a5 0x2e6c56d407780ee) (w 0x16f241cc36306fe 0x21541a84adb8eea 0xdf264dc98b1302 0x4143578db59ece)))) (q (q (q (w 0x1fec2df84cd0e06 0x8e43ec85b31ed2 0x254c08290388d5f 0x1c0c1408efd137a) (w 0x1cd42bc874b0652 0x427c4f186af0cae 0x2f2c5c389d5093e 0x179c5c788390b3e)) (q (w 0x20142e386c50472 0x107c6e68d3507f2 0x10bc6e6815d00fa 0x179c4e74839883e) (w 0x4140a08c369ecf 0x179c2df8b8f13aa 0x110c7df807d0472 0x1dd43ed8dcd0962))) (q (q (w 0x20e440187ff0e2a 0x42a241ccda71ece 0x57443d8a2b03c2 0x107c1be8dcd1192) (w 0x297c24783f9085e 0x2d6c5584fc3821e 0x21cc2218fbf168a 0x2dfc6e690a90962)) (q (w 0x40cc38a87db03be 0x43c7e188030ffe 0x27a453082391416 0x295441c8a5f1626) (w 0x26b424e8839891e 0x1de0a1880700ee 0x10bc38686e30a59 0x50e33f8a4d2096)))))) (q (q (q (q (q (w 0x127634e82a90b85 0x1d2c39a8f671a69 0x3d9c6e6452d8b1a 0x400a296c41f0a5a) (w 0x107e20f8d351b9a 0x163420f852d14bd 0x1dd43ec849d09ba 0x200c3fd842f0ee6)) (q (w 0x201c03b870d0286 0x1d5c6058f8680ef 0x50e75e8a4d0f5e 0x2d14842868d1445) (w 0xdfc58088c11ba2 0x50c5538363160a 0x171c56b8b5d0e06 0x2a3c11c8abd149a))) (q (q (w 0x20b4585878507f2 0x1ffc4038a8f157a 0x2c2c3eb8a7515fe 0x3df44038abd105a) (w 0x2c1c55e882d1616 0x2e1a0a1c077100e 0x1a76541852d8c6a 0x1a74357852d162d)) (q (w 0x18d46a9469d87f2 0x1a74641907b0eaf 0x746b9469d8ff2 0x428252ac0190026) (w 0x1c4c34e8a551b4a 0x29562bb90408d3b 0x1a725adcb5d2141 0x275a34ecb5b1ece)))) (q (q (q (w 0x320e4168b5b8bce 0x1a760a180770d3a 0x3af46d2852d1cf5 0x1a74543882d153a) (w 0x2ac234ec14300ee 0x2c7442d8b050872 0x296431a8d5307da 0x3af45ae8da50e06)) (q (w 0x2a6453f8a5f0fae 0x3d426543ed9626 0x1c6c7e38c7d00ce 0x10ec82f8ab107d6) (w 0x4140d48a2b1b52 0x2f2c2df8f1f2062 0x1abc3608b1d0b3e 0xfe40a185b307ba))) (q (q (w 0x1e2c03b8ac714fe 0xfae38a87f91532 0xd463c58bfd06a1 0x1b7455887b31e69) (w 0x3bf43438b1d0cee 0x43c1be88c7129e 0x1e2c56383f91416 0x10e653f8a990472)) (q (w 0x2714265c2151795 0x11540f584930672 0x27a421c90791456 0x29fc1fc835111ca) (w 0x10e62c68ac71532 0x145c18c80df06bd 0x2f2c7e084f3208a 0x10e435e86c1163a))))) (q (q (q (q (w 0x1c541f58a590b1a 0x50c03b87030e26 0x6a45ab40df94fe 0x1fec3ed843b1796) (w 0x2e1c52a90c086bf 0x37c3fd835f0b3e 0x1a7458983ed1662 0x428206fc14300ee)) (q (w 0x253c83b435f9906 0x43c1be88c71e6a 0x29fc11c878b0812 0x271403d816687d7) (w 0x2f2c2df8215020a 0x41e451581eb0262 0x21d44f483eb1416 0x2c721f5c58d14fe))) (q (q (w 0xd4477e86bd0bf2 0x1e2c11c83eb1296 0x2a645898ac714b2 0x1dd43ec835f14fe) (w 0x423438187130ed6 0x37c5be88030ffe 0x3c1a03bc14300ee 0x1dc06fcee70eea)) (q (w 0xf046d7825880ef 0x50e215836f1c7a 0x42821a8c6511dc9 0x179c5d6435f9712) (w 0x2e3a1f5c9c3091e 0xfb64f182671ab6 0x278c1f686791199 0x1d342de84cd0dae)))) (q (q (q (w 0x37646e6858d0e6a 0x270c4e786ad1fb6 0x2f9c3ec87db0eea 0xfac36287830e06) (w 0x31c421588030e26 0x390c34985c287d7 0xfaa1f6cbe70eea 0xd7c03e83eb8bce)) (q (w 0x3c8a03ec9ad00ee 0xd7e52f848f16fe 0x1b5c5a289231639 0x78423090a910e6) (w 0x1d341f6810506be 0x37646e6858d0e6a 0x282c80089e91562 0x1f452f8a7f1662))) (q (q (w 0x2e245f381430fb6 0x2fc4403848f0856 0x1f603b89ad18e2 0x3af46d2852d1fb5) (w 0x20b44eb414393da 0xd7e03e89ad0286 0x27541f6ce5b1bb1 0x10e663889ed139e)) (q (w 0x1ebc736902f07d9 0xfb675e87d718e2 0x10ee8378dc90769 0x29721afc5e706bd) (w 0x3922fcc5bf0efa 0xd2404180bd817a 0x2ebc7ff821b0cef 0x1a4e2cf85bd0076))))))) (q (q (q (q (q (q (w 0x1a761a4808301c9 0x3ffc52c821b0192 0x16cc3fd8713015a 0x2f2c5c386930eea) (w 0x46c0918ae50b3e 0x297c6ec83db0bf2 0x1a72357cbf118e2 0x417401d821b0af2)) (q (w 0x17143aa866b137a 0x1fec3898a590b1a 0x2fc42df87750b66 0x1f46388a5f1bb2) (w 0xee1af8077135a 0x1a4e5e58693170d 0x297c4318ed10875 0x1fec38980be8877))) (q (q (w 0x1dd42d983490106 0x167c5e586930436 0x48c57282810876 0x3764357803b0236) (w 0x2fc403e835f14be 0x37c03b89ad18e2 0x1de69a891c8077 0xb5203ec5890a2d)) (q (w 0x1f6c65d8f5b15b2 0xd7e372870d0ee6 0x11dc40f863512c1 0x428403b8ebd0e66) (w 0x1a7623b8f3a8877 0x1dc21d87352142 0x5407c89bc8877 0x1f642d9877f06f2)))) (q (q (q (w 0x1abe087860086f3 0x1cbc74f87b706f1 0x6dc5c38fb50cae 0x171c1cd85e7171e) (w 0x201403b82cd06b2 0xd643768fe886f3 0x179c4ea46dd858a 0x1dc36e83790e37)) (q (w 0xec4d6843b06f3 0x1f6438989608877 0x10ec2158be71006 0xec1ac8077202a) (w 0xf341c8443b935a 0x1ede115822f0856 0x207a21dcf670875 0x11dc52c87f98c6a))) (q (q (w 0x297c03b8ebd0e66 0xfe40878cd8919b 0x244c80b84611416 0x2cc44f4848f2146) (w 0x1dc36e8ab1119a 0x2c4c54c878b14be 0x297c03b8359202a 0x23342159016919b)) (q (w 0x26b401d88070876 0x27b475e8aae8877 0x6a43a048cd970e 0x3af45be898d0c6a) (w 0x24762f388cc8e83 0x24724c6c5e712c5 0x109410d491d9906 0xd0c1ad82f114ab))))) (q (q (q (q (w 0x15dc53382f19f6a 0x2f2c5c38da520ba 0x41742bb82f0955f 0x20b451f8bcb170e) (w 0x3a02178c91d155e 0x86c00a835b011a 0x6a42cf885b024a 0x46c3498ae4923b)) (q (w 0x6a4056891d1bb2 0x29647ff85b30b7e 0x406c61a87fb0e26 0x405c3768b872182) (w 0xbc452f859f1796 0x1a4e01d89ad0876 0x3ed41a1835b14a9 0x405c5c3905d0aee))) (q (q (w 0xbc452f86931796 0xbc64d6803b0876 0x401c773835f1a95 0xee01d82f106bf) (w 0x331a178c73b0d39 0x3d4092443b8e3e 0x3c1c67a8d808d27 0x240e67289028d3b)) (q (w 0xe224d6c3c11385 0x3c045eb8a650ee6 0xe26370870d1dce 0x1c0c7ba8f4d1405) (w 0xd8c1338b050746 0x1f0c547879d026e 0x2a9c7bd8b0114ea 0x2e0a3e1c8f3206e)))) (q (q (q (w 0x1f0c7c9839b07aa 0x201c01d8aff13be 0x29547f88aa694ab 0x3e5a52ac8070076) (w 0x2ff43ff85bf07f2 0x1e2c1b18813119e 0x1dac3b78b0b026e 0x1efc6088aa7151e)) (q (w 0x29543778bd51772 0x2bfc4ef87c3157a 0x2e823e1c8070076 0x135c37387bf0eda) (w 0x3923e1c03b0f86 0x1dac3df45798af2 0x13748358fae900f 0x299629984c894ab))) (q (q (w 0x1bf43ba8fa90032 0x137452a85bd0da2 0xa5484e83d494ab 0x2e0c3b5876f0f52) (w 0xa5601d87c31d52 0x24741ad808d0af1 0x15e60d4859f0436 0x15e482e86370039)) (q (w 0x2e1c0d48125015a 0x2ebc78f82fb1796 0x1dbc3ff87fb0b7e 0x2ee41e987bf0ed6) (w 0x1f0c5c182950dde 0x31c46ec403b8076 0x22941338742852b 0x3d541a8847e8af3)))))) (q (q (q (q (q (w 0x11fe2188ddc86a3 0x41123a1c7031df9 0x178c4d547c38dae 0x2f5c3b98fd2923b) (w 0xb5256cc70d1dce 0x3f441df4b578692 0x2e3e221844f154e 0xa74024c049052d)) (q (w 0x30d61428fc69743 0x28da56dcadb0ffd 0x6541be4c7d9be6 0x3d5c4db4197832e) (w 0x452641c239054a 0x162c56e4cbb8056 0x10ac5ec88da8b17 0xec11289e295bb))) (q (q (w 0x152c2a48696998f 0xa541a190968a93 0x336600984c88a97 0x27444f08c9b13a5) (w 0x2e2a64dcda70f7a 0x326c4eb89e107d6 0x24743c9803b0fca 0x2e2e83d83eb8bce)) (q (w 0x326a672c2b30f79 0x326e3c9803b0bce 0x8443ec90650cad 0x352e5f38b89068e) (w 0x50a6c0d07b1935 0x278c133803b20aa 0xfe438d85e713a2 0x2f2c0ef83db1b6e)))) (q (q (q (w 0x36042478b870c2e 0x37c48e87b91716 0x1276831849c9b03 0x419a6d3d04314d9) (w 0x372638684d70dc6 0x171c48e859f1716 0x1f9c8308d6a9717 0x40c47ed4dd18076)) (q (w 0x37444e58dd9a0ba 0x262c4bf88ed16c2 0x10e44f087830f7a 0x179c21cc7930076) (w 0x41ec5c58c9b1f5a 0x167c5e581df1b92 0x171c6c0839b123a 0x326e09b88129717))) (q (q (w 0x32b2206c10d0819 0x25f47a34cad8b66 0x17c2884d818f06 0x53c1df4dc98a32) (w 0x1d041bc90a09ba3 0x2f2c5c38d4b20ca 0x275c03b83590dda 0x2e2c3dc85c7139e)) (q (w 0x3fca1bcc5e7217e 0x2abc46647418812 0x3eb42cf8dd8919b 0x18b40a08ca0955f) (w 0x377609189629bb3 0xd0c1ad902d0435 0x35ac38f87c91f6a 0x2f2c247803b1022))))) (q (q (q (q (w 0x2dec22a8b870c2e 0x273c3c18aaf1396 0x1e4c01d88cd13c2 0x42fc1bc848f1716) (w 0x16540094379a10e 0x179c1bc48cd8b12 0xde41af8b8a86f3 0x2e2e2348cc486f3)) (q (w 0xde4662c03b0449 0x24742f381429be7 0x1ef46ec897e8287 0x10e43c189cb0286) (w 0x1e4c01d89e1155e 0x3eb42cf83eb1be6 0x50e48e8bcb03be 0x39f479a853318d5))) (q (q (w 0x1de42d983db1c82 0x16fc2fc8edb0ede 0xfae63886d71f5a 0x37420a1c5e70285) (w 0xb3414a4439850a 0x1edc51f45f985a2 0x1b7c2cf854a8f6f 0xf0c3d98e748a97)) (q (w 0x273c2a546df84fa 0x37cc0a1854b8bce 0x32220a1c91d06f2 0x1d3418c86b509f6) (w 0xa546a5872f07d6 0x32bc5e58b870b3e 0x37cc2a586bd0f72 0xde448e85c70286)))) (q (q (q (w 0x3be07781148287 0x2e9206fc0df0285 0x22da0a1c40903fa 0x274a1bcc33d108a) (w 0x37c4f443eb8bca 0x2a0c2278a6a8a97 0x2abe2058c90923b 0x25ce1e2897304c9)) (q (w 0x1ed42f48ea91645 0x322655689e515ea 0x24524c1c9830f79 0x16c47578caf9e3e) (w 0x2c0c31d8d4b8d8e 0x2cac5568af51912 0x4c00e89149913 0x16c42eb49158032))) (q (q (w 0x365e3968d969ba3 0x2bd26ecc15319c5 0x24526a5caad1a96 0x115455749159f3a) (w 0x18cc48a4aaf83d6 0x245657a8d4b0c72 0x29ea6a5c5e91645 0x352c57a897317aa)) (q (w 0x27924b9cb0313ca 0x352e48a8b030bd2 0x1bda67cc7b519f1 0x1b0411c8b79184a) (w 0x2c3a37bc6f50f16 0xf2c53d86f7134a 0x1e5c27187b519f2 0x32ba37bc4f71632)))))))) (q (q (q (q (q (q (q (w 0x16c437b8d171d1a 0x25cc54a8d4b1646 0x2ab457a8c89122a 0x24561e487c68def) (w 0x2104483860b0229 0x18dc336411593b2 0x2ab63208f6492e7 0x2c5204cc5450131)) (q (w 0x35d2587cb091482 0x2c663cd845f04d6 0x1acc358806b050d 0x1dac3b88178984b) (w 0x32263cd8f7e82f3 0x34bc0ae841b1b99 0xb440c1415d9a3a 0x28e62048a3885a3))) (q (q (w 0x26ca657c0df1575 0x26e24d9c1ff03d6 0x33e64d98a1b03d2 0xefa168c01b05a1) (w 0x10bc7754d2f80d6 0x35d63198b869a97 0xaf415a869104b9 0x34d477386dc8d23)) (q (w 0x37ce3ec8be70ffe 0xddc348808502b1 0x9d460483b71a12 0x10bc24f84ab1a6a) (w 0x1a465f387ff0ff6 0xedc0b383611185 0x230e6e18283024e 0x370e7838e9f216d)))) (q (q (q (w 0x1ec4618b870bf6 0x2be4539810f0f0a 0x2a3450089bf13ba 0x40dc10c81df17ce) (w 0xfe46ba82110d22 0x1ffc69a849f085e 0x16cc6e1442f8fb2 0x2f9c217803b044a)) (q (w 0x3c1c41c442f8fb2 0x196406f8a991662 0x36d471d469197ce 0x3c1c2668af10a6e) (w 0x1e1408786c30b7a 0x277457c8a7315e6 0x1c0c3488a8d1402 0x37cc3ff87fb07f2))) (q (q (w 0x10bc3b787af0f66 0x35d43ec8be7206e 0x1a4631a8cdc885f 0x297c41cc0df1491) (w 0x10be6ba9037085e 0x1f6421784a90ffd 0x10be3ec8f4f1796 0x230e5dd80df1531)) (q (w 0x2eee06f903714bd 0x1b7656e86dd00ed 0x10ac401869515b5 0x15c447846959c7a) (w 0x1a742ba858719bb 0x10bc34a8a550a42 0x3f9234ec0df206e 0x1b7453f90a90d82))))) (q (q (q (q (w 0x8944618b1d021e 0x85c505803b0736 0x1964247869d1626 0x2eec5e581df13d2) (w 0x12c2112d03701be 0x10ac5ec87db178e 0x8945f383c1135a 0x270a112cbbb0d3a)) (q (w 0xa2a34ac3c10d2a 0x2bdc1dd82c51bc6 0xddc00a87b5029a 0x97c55080768d3b) (w 0x227c0b38299024e 0x43c0fa897d10ea 0x2be450088c38d8a 0x14dc81b807b14c2))) (q (q (w 0x277453989bf15e2 0x1a54112869d151a 0x13c42eb469d868a 0x16c47ae90b4935b) (w 0x14dc03d88c29387 0x26fc5788af91402 0x270c54689dd14e6 0xd1434e903714c2)) (q (w 0x14ca1a2c695044a 0x10c410b8c1d0eaa 0x6c5248f031386 0x37f468b84c48d3b) (w 0x3c0c7ae8f9d1d1a 0x3a52461c42f0b62 0x128c4df87ff00f6 0x1d5444f82190952)))) (q (q (q (w 0x41407a8e7f12fa 0x2a3421785bf175e 0x2bc41e48af90d8a 0x136485a497d8b6a) (w 0x33f43ff8adb0eea 0x29cc29b897d1226 0xd144618a8d13ba 0x10bc11286950d3a)) (q (w 0x37443638f88868b 0x16c47ae8a550c72 0x23c42ba48c38f6a 0x15b667a85710ada) (w 0x200c3b987750939 0x137473f87190ff6 0x1a741a288c30ada 0xd16112842f0d2a))) (q (q (w 0x292436e449d86be 0x127624e8225068a 0x15b63f28fcd15b9 0x18e424f8c1d0039) (w 0xddc0a686c70772 0x1a746558d3f1386 0x12743da8f030ada 0xd141e38225085e)) (q (w 0x127c6048d34844b 0x142c4064345878e 0x12763c78afc885f 0x13222bac6391359) (w 0x15d475786c71d42 0x18e43da858709e2 0x13146fe8a7c8d2b 0x6400e80131d82)))))) (q (q (q (q (q (w 0x1b7637189e08d3b 0x29cc57c86c515e1 0x230e3b58dbc8e33 0x1fda4bec00d02ad) (w 0x19523f9c7f30ea6 0x17ee2ec85dd0bf6 0x1fde39b84fd1f95 0x26b60aa814d0989)) (q (w 0x2e9a357c4170d5d 0x1df40b849c388e2 0x2986303851e82e3 0x16e41bb814d0205) (w 0x131c26485d68207 0x2a8630b85ce8b73 0x238a56ec637170d 0x125c3a98ba79d0e))) (q (q (w 0x2f6620480469777 0x3732604c40b008d 0x91c15a4c1d86ea 0x33f607a81589957) (w 0x240a5c2c1ff1709 0x32a4808490386c6 0x191473d4dbd879a 0x37c5464dc38c96)) (q (w 0x38f63708f4a9be7 0x1e3c5bdcb7b1019 0x1b6a720c7810f96 0xfd43184e438a86) (w 0x158443843f58e42 0x8c41158e129cb7 0x231646289b49c27 0x31f651b842b18f9)))) (q (q (q (w 0x5c1178e190729 0x39945094e758456 0x6c2278455127a 0x8b400b8011045e) (w 0x3b1c352422f8886 0x23e42674e658d4e 0x230483488c69d03 0x8446614e8786c6)) (q (w 0x284c10589f29987 0x126424d844d0822 0x49c0b349f383be 0x54c23883be9d2b) (w 0x102c25d4eaf8f6a 0x190c0ac4ec186c6 0x295e1b78d7914ae 0x3d7a763c6391ebd))) (q (q (w 0x7bc4bd4edb8c66 0x25ee0f5897a9dcb 0xfa41628477087d 0xf0c13d82b49e03) (w 0xcd469087ee9e47 0x19c6a04d218832 0x3cee1b783c11b0a 0x3ab27a5c109107d)) (q (w 0x332a756c6790dfe 0x2d2c7844f558106 0x2ad41b18c209e13 0x3c265fe8f089eaf) (w 0xb1417582f71835 0x1efc3b785be9ecf 0x2a743748b83071a 0x10412d4f7f9662))))) (q (q (q (q (w 0x3c1a7c3c5c503a2 0x96c37384d71ec2 0x3e1e1bd8f87007a 0x2cc25dec2671779) (w 0x10484a4f879f0e 0x323e3708c8e9f13 0x2e927c9c6471e59 0x2cca7cbc7890816)) (q (w 0x9727d4c03b106a 0x1047a88faf9ece 0x3f0e3b7837b0b82 0x16f41bd84d71f5d) (w 0x2e741578fc3007a 0xabe614876f0f4a 0x1e960a58151125d 0x1706020803d0b81))) (q (q (w 0x2cc47bf82af1f0d 0x30a62f289ec855f 0xb52403c8070ffd 0x2c2a7bfcaf706ea) (w 0x15dc2ec4f878bd2 0x5346dc4faf8ae6 0x3f0e2f489ec9b73 0x34463d884fd1a21)) (q (w 0x34447ce8d131a19 0x3f2e2d88fc31616 0x3d40c18ab9125d 0x16c431985bf1caa) (w 0x3944e341838f4a 0x3adc69c806100f6 0x3d4266892f148e 0x2c5c2d885bf0b7a)))) (q (q (q (w 0x18e46dc8ab513da 0xbac7ce81831a1a 0x8cc12d82590592 0x2a0c01c8b170f06) (w 0x16c42e08fcb1642 0x17067e18b0a8307 0x3f0c15741838306 0x18cc5d781ec8f4b)) (q (w 0x46c4978bb50c72 0x3c0c020825b0b62 0xabc0c187a51616 0x60e2d885bf0392) (w 0x2c2c26886331bf9 0x96e4f68a670bd2 0x16c43da85dd0bb6 0x7b23d2c2af0082))) (q (q (w 0x134427c8b671abe 0x46c2f4892f1616 0x2fb40208a9d13da 0x19e47ab49c7855e) (w 0x2c5c1198b210f4a 0x7245f68105099a 0x96c2ee47a5938e 0x16c453387b11d62)) (q (w 0x96c7de87a484b7 0x96e15781c90082 0x2c2a3d2c6791841 0x1a402d85e9181e) (w 0x96c07a89ed125e 0x60c157804117da 0x14442cf8f8684b7 0xb146178190938f))))))) (q (q (q (q (q (q (w 0x291c752825c948f 0x24bc4e384f70a12 0x16c401a808513da 0x349c2e045098dda) (w 0x60c12d86ed0a12 0xdf20c1c2af0392 0x3a9212dc10f082e 0x179c57e45098b6a)) (q (w 0x60e15781830b83 0x6d2157cdcf0f79 0x373221ec1ad087a 0x60c4f649c79a3e) (w 0x99c7ba83a28307 0x7ec24d4a4786c6 0x8e43d24ab98822 0x2ed63198f2c8f4b))) (q (q (w 0xada26ec64709b9 0x29f2686c3cd06b2 0x3aac5984d1f89ee 0x27b46148afd0bd2) (w 0x34e62da8e8e9853 0x18cc07b876b0c09 0x3de2d88bed176a 0xd8c0fb810f1925)) (q (w 0x3d642b3880c9b9f 0x42c0288b61022a 0x12ec30988e30056 0x3c9c24b8f971926) (w 0x1e6c3e58363189a 0x1e24414844f1b9e 0x2e4458f41158822 0x3a3e0f788869723)))) (q (q (q (w 0x3c7c34980f70249 0x176a07bc5b70b7e 0x1c5c80f4ea58752 0x1b9e3738a889d6f) (w 0x37f66fe84f10025 0x2927abc8d11ab5 0xc9c06640a58a4a 0x1e5c78786b89eeb)) (q (w 0x3e1e22a80a69e1f 0xce47724f978822 0x4ec2d58fa29f7b 0xc9416a436b86d6) (w 0x1e6c6f78f0e9f47 0x1ae44af88d704ce 0x191c6fe85dc9bdf 0x54c2d88f9d19c6))) (q (q (w 0x3f2e7f883d49f87 0x3aac5468fdf0eb5 0x424a3adcfcb13a6 0x17944078a8f0f92) (w 0x20f431688d71352 0xec3ad8a1708c2 0x2a4c1338eab151a 0x215c7bd879b13a6)) (q (w 0x3dc454e8a9b1f96 0x201a3adcb8314d2 0x274c54381a307f2 0xec3ad86ef07a6) (w 0x2a747558a8d1536 0x328447148079ee2 0xf4c4038a871f97 0x285c0a0862d173a))))) (q (q (q (q (w 0x2f545428f71153a 0x3aac546803b0eb6 0x246c5c341419536 0x1bbc3df876f175e) (w 0x5060a081b70eb6 0xfae75583eb1519 0x16e20a0c141151e 0x16e675881510296)) (q (w 0x313a3adc00d0249 0x59a403c8d712b2 0x1b846084c4f90fa 0x2a1442b8bd28dc3) (w 0x3d4464a82a890af 0x26a440a871f18ae 0x1184316883d11ae 0x246c2698c8e8553))) (q (q (w 0xaa450b82111e32 0x274c0a087cb0b3e 0x26943b7876d10ae 0x1ba442b82670f2e) (w 0x3aac5468a9314d2 0x246c7d242a991e6 0x257c46b8d5b142e 0x2ebc64b871f0d72)) (q (w 0x1efc548876f0b3e 0x29a442b82670552 0x3aac54686e911e6 0xaa654981410fca) (w 0x1d3c3a682fb1f45 0x1ed46ec485787d2 0x1d141a3873c9237 0x2f4e78b8e7a9523)))) (q (q (q (w 0x59a60ecc1d0961 0x3dc454c4c8f820a 0x2a46548874e9bb3 0x2a62758ceab1519) (w 0x201c4d143eb87d6 0x201e3cd880d1352 0xfac5478f7b0551 0xaa654c8dd9153a)) (q (w 0x2ba1f5c5951dd1 0x39ea057c3471a6a 0x344468f8d1309a2 0x7248414d118b62) (w 0x17f43bf4d119a22 0x3d407c85db1a27 0x3ba62f489d281f3 0x34467748d11151d))) (q (q (w 0x3dd27d1c98312d9 0x320451e457b8af6 0x188c5c64c818f02 0x346e2278d1a971b) (w 0x360a7bac7a71ba1 0x3e963c0878f1306 0x39ea765c0531d95 0x2a3a7e6c6470c9a)) (q (w 0x50454c8df31aea 0x3e746f94fd38fca 0x3f7e3f281411532 0x31927d5c5211f55) (w 0x3ba454c4fe58f5a 0x3fce3f281411dd3 0x2f4a800cb111a49 0x37cc5478fd31fbe)))))) (q (q (w 0x3fcc3f281411532 0x1cc43258fe497a7 0x3f4e3d68d929be7 0x2faa7a2c5011e89) (w 0x5341dd4fdf889e 0x3ba27f2c7b506ee 0x3f327f9c4f91eea 0x173c2308a17175e)) (w 0x185c54e8a991a22 0x17742ec87ad0f4e 0x2a1427c8bd31536 0x7e6c5b11d1a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,9408708773487171616928),(3,1013406683718885509),(5,3456776133339973017135667135255494038388785156),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,7674638256168252850309),(28,125355601207437),(29,16979599447),(35,4685909879624235917343),(36,49187399129987718660769329979488239625),(38,14130782456952109105184),(41,108203214755541699262603271),(43,13208413748962578186278),(54,7932847631706153353351),(59,139101174349986),(62,127557241979016),(63,19948751844240868136501252),(76,9887945740058032709636),(82,61963351925008394980835461),(83,314474553190408538990710325280),(85,108313439240333),(87,1139536612759576738),(89,389300641935207681905832873525591345864708),(90,389300641935232441916208542080267184160785),(91,9408979006507244077215),(94,62870636662084321626095751),(95,4422080338314117699579800034803847),(97,67103020796430335752716433),(107,673467491848248150193405566990),(111,16979533911),(119,1033125767164584837124),(120,1071983720276615337),(123,1013430327111483548),(124,74357276821027540949966995),(128,1491011),(129,968374535534575763),(131,5152348602382944499075917903282326),(134,14942159953224739758086),(138,314474552821352054828417941533),(153,14647012062339038109700),(157,1396163716931960851),(159,1071983719337091241),(160,136901278269492),(161,2596435660675377504125681800609821),(162,2596448046424512667956884820893718),(173,117659959279767),(174,68009198625297191075578015),(177,13208413752811003355174),(184,13758783636),(188,9113547359708362563741),(190,8080475631340185878675),(192,63475505413779753958277267),(193,17047003262),(195,981889732597473426),(196,1004404982089474194),(200,1071984268623061157),(203,11363613213309903577117),(205,96718788354523707256053781),(209,96718788507646094452449305),(210,96718788228420168440864793),(226,107601666449312979251273769),(228,1876183),(232,1876116),(246,981897982156251301),(256,77078097870501145153880262),(262,316950433490394291414177030221),(265,58337681405931764137042065),(271,74961333834901890245099640),(272,139101979811997),(273,316938946591980944358736388121),(274,139103321989303),(275,118210789040263),(276,7932928714643804070023),(279,9076766447803705073727),(288,59156568563266547544185103954687098884),(289,262460819745340580137078677510),(294,1031427681043259561),(295,9076653871010986516646),(299,9335092931775592849433),(300,1026915284316102788),(301,11363757328497979400217),(302,1026919682631049348),(306,8412530502476195242009),(311,1008926177124515936),(312,262474118076930293647676858374),(313,1044958821762605192),(323,819750800968704134),(324,114852675801898521180602428),(325,1035923583082487942),(326,1035927981732978822),(329,15503966423),(330,139100369043618),(335,9076653868811761819798),(337,21104030009139818081447655068085469228),(338,11363649245956354228265),(340,106114952658996),(341,609136019684333933426464112808),(343,2596448046424512667949187299835912),(345,7646785371613968966628890531782697),(353,1806001728584532012),(357,11363757363134139375652),(359,115457138711704185628008527),(360,89620802142363),(361,100615985537171),(362,102266259734690),(370,107598678058756990325727277),(372,126034501461787381667758092),(376,1148541613930717359),(387,86441664311034065799340054),(390,11437512780695877312527),(392,1679508),(395,128452426897000134244352014),(397,860289795288826018),(399,9076626847213997645974),(407,14610298719827592028177),(408,2596462899286320620911296036208657),(411,96718788228420167769726993),(418,626455997522892336470261244054),(424,1148531715977003167),(431,16980418729),(437,302093037177397444332585533459),(438,14646976032994075500562),(444,32038674262801896899411984),(446,1387141674136010772),(451,136904767946838),(452,139104932896936),(462,1396149973036613654),(463,113945981437170503245029414),(466,9187442420738211446838),(467,21103725755664602793293956060455157782),(474,855785096552431766),(478,828761848849604741),(496,11437512783995016241190),(499,130870721258093759498174490),(501,127558718431408),(502,1148557008301383861),(504,136904768413865),(505,1108009767241474203),(506,172881887584468717800025651669693069017118),(514,114852675792886372512522269),(518,2150098845719558013830939430526982),(526,869298643609600157),(527,76473265890690621108625570),(530,1139514621251829917),(534,9334921797192467628192),(535,63477898218318878034925729630801870886),(540,74357461157846294518292615),(541,1148557009710727279),(542,623979814880775734392358338700),(544,1135011022027219100),(563,311992928758686608703401328670),(565,869299742987010207),(566,1148524020670759074),(575,1139516819469754525),(580,77078356052838589461323934),(590,1144031961217425494),(595,89767428043307229095829545),(605,2596440602764017399259205999001622),(606,342311506240749574),(607,17614360255194815450199064448174727207),(610,887298196832829572),(611,896305396087570564),(612,950348591616016516),(613,15100780689),(615,178125984538628),(618,13245293703768039637030),(621,1044961022799421573),(622,8449613206687204286623),(624,7231853341407437701252),(628,127008023117960),(630,1468220762757849094),(631,8301899612812734611484),(639,999917328669073543),(641,1035945575865442438),(642,8301958157414907936913),(643,1062975419496824969),(644,13154820243),(645,108203399286036679835312166),(655,15053020595190753755202),(657,923326993851793540),(659,13872528070710259417189),(660,932334193106534532),(662,17114603739),(663,986377388634980484),(664,1032478869355459468289835941907),(665,119860593524899),(667,8412679160296561352741),(668,68009198625294443101831325),(669,8377402724799867251619418779992086),(675,129661279064764051601522700),(676,1044961022799651021),(677,139104864624664),(680,1148538315932745878),(684,108203214755541699263078479),(689,7424248318090267637324368723689510),(693,8781695134059420057773),(694,1139516820879220905),(695,1076480171736342663),(698,1108009217821393103),(700,71951726661730808404745035325595099177),(701,131402243891334),(704,1148541615004549144),(706,16979435581),(709,1044962121035686024),(711,1013429776952729733),(712,7637744768021773295756),(720,1144036915261579422),(723,16845930644),(727,1837518131762454546),(732,74357461301979073706451076),(733,1044961022799356068),(736,1144031961552986137),(743,4686036011203080994878),(745,13208332683068297371689),(748,122060220711062),(751,122060219670551),(752,1040432131384615062),(758,38690312250158638896160815),(761,15053034108739421585474),(764,16980074677),(765,628947897159989211547749826710),(768,11363739317949035880468),(775,17614238568165740544017971682778382365),(780,119688342092277903713206338),(781,9408947485157539201183),(783,96718677692073663508422681),(784,115461233888888550155075646),(809,1008928926440464542),(827,936844939492425863),(830,2576175539736011340463570250334263),(836,1032535083889495139595179073572),(837,107598678058758090038738980),(838,11437373174605322534943),(840,9408965501208470495415),(841,810733704968315012),(842,8560302678328783331490),(846,68010121102126211715580006),(847,15369609380),(853,108202919607636518030991401),(854,869296445055221784),(855,93091900341310668878880793),(858,1071984270166769830),(859,74357498236005667501957255),(860,13208364209366676987945),(867,122060220588179),(868,11363649242107862130708),(869,69822255277290414245298200),(871,8560118009301034123397),(872,1286291),(873,139653412757623),(874,11437445230550093045801),(877,262472305979671133941301526556),(878,15637184536),(879,1040435979809628329),(880,17114800357),(883,136904567292102),(888,4990042273254063605149242020479144),(891,7181353014),(893,14905541226988472623148),(894,15369216133),(895,108203214755541699262930991),(896,13872528070709319868471),(900,1639370194458083372),(901,4575283464424686755886),(908,9150611998933997396054),(909,100063679012918),(910,1135037413527748780),(915,1648378493358686254),(916,1648386740299874350),(926,1144045712428351662),(928,96718788228421267818274845),(929,107603142224867123278454820),(938,15101190304),(939,1148555359436939483),(941,810733704834072711),(948,1108007568822427783),(978,257522661737762750684671057940),(987,1139510222869782592),(992,136905708314808),(993,15503843504),(999,140203303493808),(1002,7261835529744121302002566739337220),(1009,1144052860663316666),(1011,96718751587136349269131295),(1017,14020102025498287898684),(1018,940872213290279993158461399100),(1019,9408884439714182652111),(1020,1148548761964470462),(1027,2596462902913688551228468728619046),(1032,14093889002892771967038),(1033,11437553318590417379350),(1039,140203706269886),(1040,115457138711705833821421599),(1052,139102583545977),(1053,1751936540138848260),(1054,11437553313091718209561),(1055,1769950938648330244),(1056,1787965337157812228),(1057,569519520464782982939780833430),(1058,1751958533056086060),(1059,1823994134176776196),(1060,3318039),(1061,1842008532686258180),(1062,7748447747163028619411),(1063,1032480683002443303965184925716),(1064,103670111970446155260026902),(1065,3514653),(1066,3547445),(1067,8560226103939770482850),(1068,1769972931565568044),(1069,864795044384989340),(1072,3318029),(1073,860288145685758111),(1074,3318031),(1075,136354073288824),(1076,3481873),(1077,3547409),(1078,93696437024583479422476329),(1079,5172583969358076896419974768468118),(1080,262470492037476332793191841836),(1083,3449113),(1085,3514649),(1086,3547417),(1087,4259940559476237568243381470343512272650354748),(1090,3318043),(1091,96718788228421267012976657),(1092,440756830163169145189180882972),(1093,3547421),(1094,3383583),(1095,3514655),(1096,3547423),(1098,77078245444448234050519202),(1100,3252519),(1101,93998705134287252797775901),(1104,2596440602763943589762162969780246),(1105,3481897),(1106,3547433),(1107,126035017979635242799349786),(1108,8523224525002509721750),(1109,1783483730447679532),(1110,14499618272979467206722),(1111,1819512527466643500),(1112,1842030525603495980),(1113,14942340130748496445506),(1114,1787978535861379090),(1118,3350833),(1119,126035018123768025208995866),(1121,138003139313814),(1122,11400659863431165681693),(1125,140202833338513),(1126,14631444613),(1128,3137847),(1131,3547447),(1132,126035018231867610875183154),(1133,869299194305093801),(1135,101167217836179),(1136,1148544913673478303),(1142,3547457),(1143,936857587298771077),(1144,13960265861),(1145,16711688361),(1146,89464348038143194538647559),(1147,886396201694690895436865437737),(1150,3252551),(1151,3318087),(1153,287228385538451353318900047892),(1154,940873120095352198417305051181),(1155,14610298737421724516418),(1156,38387195256937462955900969),(1157,3318105),(1158,3318109),(1159,32039854998555396720312336),(1161,15101075613),(1162,136904768495799),(1163,981897982156013608),(1164,2810177),(1165,122060220588191),(1166,9371765736939972976680),(1167,3514711),(1168,8781695141208258961583),(1169,93695551328666361425813529),(1170,1148555359906750654),(1171,1026900988382969956),(1172,14093884498194371297374),(1173,864771401797632064),(1174,1134987379439861884),(1175,1143994578694602878),(1176,2150190453584401461496005454520324),(1177,77078282130749907755303060),(1178,963850593599782998),(1180,9408947493956987871391),(1182,819735405523927094),(1183,106692426519482728196792342),(1185,3514721),(1186,1035908187637710950),(1189,3416421),(1190,3449189),(1191,3481957),(1192,2924825),(1194,11806488233050628382752),(1196,3449191),(1197,3481959),(1200,981897982155628631),(1201,80273342496792),(1202,269902968788186869195566759980),(1204,1008886589873487968),(1206,14020097521899533074524),(1207,6641535013599545688116),(1208,33551602663459632861003820),(1209,1013430326641557663),(1210,124826092412252981700476978),(1211,14093884498192089227295),(1212,74355727132377067642077332),(1213,38388006850631808615440409),(1214,819742003734659205),(1217,14056995511447355031656),(1218,8523224525002509566087),(1222,657599221734514775),(1223,314473344264642967556124311583),(1225,7674624745369370738828),(1226,2596448046424512667958534423838752),(1228,129359785628248726321930260),(1230,3137893),(1231,9408974512256620175567),(1234,16712122597),(1235,2393557084698662332589892580884502),(1237,123153423269975),(1238,7932987261437885997188),(1240,5756032705080064180249),(1241,711647910324084761),(1242,14020097521897922011165),(1243,126034354072493372836585513),(1245,1148541613997547665),(1246,10872848518),(1249,64986884076261718724173974),(1251,564558995521734344775589757090),(1254,869295345544478880),(1261,1134992872366907445),(1267,55617340012335922936791142),(1272,38690090808141321588875284),(1273,6490928195455880534204174505009200),(1278,11437661434119002185778),(1279,1121523861839069224),(1284,93091014645392451370721300),(1288,37783433390982034291671069),(1295,711649014467035166),(1300,11363649248705133256724),(1304,4686036011203080773682),(1306,2596448046424069770453782051946525),(1308,2576165636215955190222519139557405),(1310,2596448045819606860650316225044509),(1312,15369773192),(1313,1071984270166909094),(1314,68915560935102388437680265),(1315,292184982837694851586086641686),(1317,940942028977764200924332826669),(1319,5172633490890096238072543470485671),(1320,92367097618472),(1321,314474553264218049226603929629),(1322,1139536614437535924),(1323,42373706437698969228822845855959761030),(1324,1117012568181407864),(1325,567521726259494936),(1326,828761849185239188),(1328,1010196854899879905402200621122),(1330,65894242622850078675615876),(1336,1035953266741813289),(1342,127008694124740),(1348,127558718456006),(1349,8560329705973257527462),(1352,76775497453693314849685697),(1355,139103590686896),(1360,8227819882754733834302),(1361,574474000446768720772995268740),(1366,1013423726350557329),(1367,21270224108100204067579118778065346585),(1372,96718788498638894392385553),(1378,63473233261632646914846908630484656172),(1383,38388007003766291043885087),(1385,1148541615004549255),(1386,626473526762809314453939830934),(1387,17114833069),(1388,1139538264443068584),(1389,16980148412),(1390,15101288607),(1391,93696104744499372399779865),(1392,9150242661430939549736),(1394,1116972980930379896),(1396,828761848245551251),(1398,77075810226508334890238102),(1403,74356059178275094828253334),(1410,3984960646211910934569),(1415,1134981881210372192),(1416,115457138711701986000461855),(1420,2596462902913688551228471345864751),(1421,89464532510089730620424200),(1426,9408695262138332397718),(1428,1035923583082487951),(1430,1107989974287311011),(1434,96718788228420168440864797),(1435,9076653869361651949718),(1436,6936804533563372576901),(1437,115457138711705835902058558),(1438,115457138711705834291126303),(1439,6383316631413488566420),(1440,140202162667727),(1441,3383639),(1442,3383607),(1443,1013416025473138712),(1444,14093884498192760234015),(1445,3416445),(1446,115154907121677145612091424),(1447,11474446839726003904543),(1448,65892360838755939798630540),(1449,7748648030109607269857580502409238),(1450,2056340),(1451,837766849014022289),(1452,11437512784544503603222),(1453,105561237151808),(1454,17114833132),(1455,1148541614467727510),(1456,3383679),(1457,8523220018653901873302),(1458,56826191963905616159858828),(1459,123709488226454),(1460,108207678930658481849253958),(1461,14094344325),(1462,16845807749),(1463,93091568025196665124397081),(1464,11363568183911840456729),(1465,1121531562716209321),(1466,16980566252),(1467,9297884160865784561694),(1468,108203214782563847118823494),(1469,2596462902914094442655635169148990),(1470,17114833084),(1471,9150310206077084893214),(1472,14056995480657136582688),(1473,2039992),(1474,96718788228420167501291537),(1475,1843422),(1476,140204712665269),(1477,9224241334949502181530),(1478,2596462903819903246537683779190815),(1479,40878304570894211339735576678628859967),(1480,1135044007644069990),(1481,115457101795697489711996990),(1482,9408879931163128643743),(1483,9150553421901131186296),(1484,9408965512753074151583),(1485,2548021),(1486,16711614633),(1487,9408668240540568117398),(1488,6004321182859828938082193601011748),(1489,833201119059836952),(1490,2596435651003860257737006890909728),(1491,97021019962581091720347710),(1492,127008023134358),(1493,475424894619898524779206213655),(1494,833265441161150488),(1495,1720525),(1496,7010591510958125006983),(1497,11363433064927097757716),(1498,1108009218089869462),(1499,124826313813717561127739447),(1500,16711590057),(1501,2596462901705020940973984493043744),(1502,93696104915636158239940630),(1503,8486529217774857560160),(1504,1108003719121903763),(1505,2629943),(1506,1112492474403037332),(1507,869296994543542434),(1508,9298230997419579277484),(1509,1843360),(1510,7564011842069356322970),(1511,11363739315200122454036),(1512,139104999669869),(1513,16980017204),(1514,16711606441),(1515,16980418748),(1516,4685909879623765975069),(1517,16711614647),(1518,846777897163399315),(1519,103366442524819),(1520,869299194305118377),(1521,968383332164452484),(1522,631407152995754114171500994708),(1523,139104999710901),(1524,16980590653),(1525,2596448046424512667958534558154784),(1526,1761428),(1527,13134545706772720951337),(1528,16980025501),(1529,7342691439533838475398),(1530,139654620700759),(1531,2150190453584585897409895756611588),(1532,127557107761288),(1533,105015844151461),(1534,3416373),(1535,16980222140),(1536,1022575349041176426090307477557),(1537,1108003719927292039),(1538,13758603411),(1539,8781695141206178586793),(1540,4686035998006323879967),(1541,1148522920622260386),(1542,3137857),(1543,123708347064456),(1544,17114800360),(1545,16980418708),(1546,881482221023039857332140146712),(1547,1144045712428376238),(1548,3449209),(1549,9372008966515296960686),(1550,58337681405931764606984354),(1551,6789217068525546537093),(1552,257522057164172478927826354196),(1553,3383655),(1554,609138438975003871658447847592),(1555,115457138711701986202050622),(1556,17046683745),(1557,17114800312),(1558,819741999438700567),(1559,1144045712428294318),(1560,1071984268623323333),(1561,1126021967331434643),(1562,8523251547150365376647),(1563,36572293687334791498874900),(1564,7932928714643804045462),(1565,968375085894385718),(1566,869295894495019144),(1567,140204511649982),(1568,316950433490362739825284718617),(1569,108206203191132585085149222),(1570,126035239624308495621701677),(1571,7895918079571503816727),(1572,1121498015665127448),(1573,11437553318590417354790),(1574,316951035850177090650282180640),(1575,15975024496765919461384),(1576,108210298305266000844955695),(1577,2596405940442917354560615908376584),(1578,96718788372538105765789725),(1579,127558718603428),(1580,15570935944),(1581,86867928686625),(1582,13540387581146570522690),(1583,274854729019115366590001463342),(1584,10921215642752396894246),(1585,11806488217657465503775),(1586,1148557009711120606),(1587,316951037953259041289128001574),(1588,8449437548707872874653),(1589,1139514621721690274),(1590,136354877857879),(1591,11363716799950899028004),(1592,16980025517),(1593,9224371956382669463709),(1594,96718788507646094117044256),(1595,11437512784544503603238),(1596,62871706505693199774892168),(1597,7121271971551219277981),(1598,1139516820946182196),(1599,89464348029142593159110694),(1600,29910794278009210254422578100170907677),(1601,8458527407222744255625150104674310),(1602,9335160511064878760114),(1603,869283249304879128),(1604,11437553313092724842521),(1605,38388006895662307465281567),(1606,8301904129064732737693),(1607,10330847735215691055112),(1608,2596457951153752788629761435336736),(1609,2596435651003860257737006890876948),(1610,130857454665901),(1611,9298230997419579539660),(1612,1148555905367113890),(1613,93696436884977388666396697),(1614,851279847053607069),(1615,4503148070054836992469201363058833),(1616,124826313813702166018711574),(1617,940873120095352198416701169733),(1618,846777897297813668),(1619,945865335302799494),(1620,869298644079460514),(1621,55617081735402543207481477),(1622,140202430685341),(1623,1139528366354800704),(1624,117659958976631),(1625,1108013067185807526),(1626,828761849185280148),(1627,1121499673590669476),(1628,1121500773102297238),(1629,1365185175439622160390),(1630,7895855029175781105673),(1631,14093889002891697963059),(1632,96718788498638895331934237),(1633,1013428127618572447),(1634,139103724535895),(1635,1139509668617052184),(1636,5132058754258650952861813956640918),(1637,62870046294216368882516103),(1638,519972726879294638992658886025393591558188),(1639,1720341),(1640,1044961022799282309),(1641,314474552304843223513463832608),(1642,846764701547470995),(1643,62870636653085369849487502),(1644,65894242622850079749456006),(1645,1126035161940942995),(1646,122609506836613),(1647,623979815286658158755778363540),(1648,8080520668986331078804),(1649,135254830145686),(1650,174245675812417329786539773494813264371753),(1651,316932297389270077608584019990),(1652,136353804632183),(1653,14430011540),(1654,96718788498638894392385561),(1655,9224480046622352752787),(1656,123708347285640),(1657,138553766912117),(1658,15101313231),(1659,130857454641328),(1660,864777999537676313),(1661,117658684211351),(1662,963857191810539654),(1663,127558718603469),(1664,1013418780964036744),(1665,2150128559605231334346751075393563),(1666,3137895),(1667,1144019871287582878),(1668,117658348609669),(1669,6936754982421794029713),(1670,8560158544446459527332),(1671,107901352330105554903859260),(1672,968372884052189236),(1673,9076816020391130185906),(1674,126034501659974902867107860),(1675,118210789040275),(1676,9150553435095270719608),(1677,115457138711704186097508407),(1678,869295895300382880),(1679,127008694264004),(1680,4237544503313436323884069804129357448800772104),(1681,9076694401758298259591),(1682,314470321470415540720478142508),(1683,127558449922184),(1684,846777347407683732),(1685,115457138711705833821364255),(1686,103367511432038388318232598),(1687,74356280566225577106915463),(1688,7139725122455364574478527411396623),(1689,15101173920),(1690,1139516821281816738),(1691,123709957988512),(1692,1482899),(1693,71937838568131166416920721),(1694,8523251547150365376687),(1695,9334921796641772290208),(1696,9408708773487305965734),(1697,1148557008704118946),(1698,846777897163235461),(1699,105014636109975),(1700,1139536612759666850),(1701,16980123821),(1702,125733008178428534619750462),(1703,9408911461310067622054),(1704,314474553374930038865783070751),(1705,140204511650014),(1706,130857253478576),(1707,1067447680156934276),(1708,3166850113202627106908418604445470220431294481),(1709,11437553330685045162015),(1710,127558852305022),(1711,1013430327111630998),(1712,2576128491667288936085707345477676),(1713,1148544911525945506),(1714,9408956494009484279928),(1715,67103463518288104782012566),(1716,7674638256169192398983),(1717,115457138711704184554004511),(1718,124826313813719212006031422),(1719,8449437547608159715461),(1720,4259616578594857141790073091914923799635935276),(1721,89070240841860),(1722,15101288663),(1723,8523251547150365401238),(1724,77075810226509984157679766),(1725,6936718953624775065733),(1726,14905446628855839596585),(1727,628947895979257966596365402260),(1728,5131766578948289617982846881046548),(1729,114852638899398225093468220),(1730,1148524020133961878),(1731,9408947493955041632418),(1732,32038895664264827462058000),(1733,3456759802610970293228846808983953707041439748),(1734,2576128490155799620174094440783916),(1735,6494006103054195196039),(1736,15100272673),(1737,9408947485158948569250),(1738,1148553160883159219),(1739,9076843046387611984070),(1740,115457138711705835902189630),(1741,127008693616775),(1742,9297978754048064987190),(1743,15827450544176243048456),(1744,9298194926832661831741),(1745,16712007895),(1746,17114603727),(1747,8301791526421677801502),(1748,287228385649131817761157406740),(1749,963862685743906841),(1750,40877493286893093070546677368456577159),(1751,846777897163571333),(1752,2150185509078721687470102641188901),(1753,1032480683002407281767987511332),(1754,1607818055877165076),(1755,9335079425378516115624),(1756,9371914363979785339006),(1757,4259926916280068527172523943010285430474522660),(1758,7121258459653295325332),(1759,11474018942780788867080),(1760,77075699505508196780597405),(1761,9408843898519966613556),(1762,1761301),(1763,1139531116677685405),(1764,127557309071495),(1765,11437512784544503373843),(1766,106115355779234),(1767,2596435651003860257738106603806745),(1768,135254830145734),(1769,1148557008100319422),(1770,869298094457921700),(1771,77078171589914098054824056),(1772,140199813120052),(1773,1026918033095172228),(1774,815233455969320984),(1775,17114521807),(1776,886400735277397602011667947561),(1777,15503909014),(1778,14094344349),(1779,9150589481488032718968),(1780,1117010917370093688),(1781,6789217068525882196125),(1782,981897982156210240),(1783,316951037510577737357691641897),(1784,950363987329343654),(1785,140204712845519),(1786,7674638256169058181253),(1787,34894779011852227190011069044398328064087014342687),(1788,6383334645262242160775),(1789,9076667383459068944534),(1790,981902929958592674),(1791,9932816408),(1792,93696104730988573316341785),(1793,122060220391559),(1794,136903627645109),(1795,1139548157497426082),(1796,1071986467646464175),(1797,115758115495227372037423126),(1798,14020660473501886275644),(1799,1112492474403037348),(1800,9408965508355497582782),(1801,1876131),(1802,115457138711704186634248239),(1803,1116991669473280025),(1804,99515802632220),(1805,74960485212607560323203220),(1806,9076766473646994022559),(1807,96718788228421268288020505),(1808,117660965437526),(1809,127008492937426),(1810,89464975227449398050234376),(1811,17614319630945720700304928369056727044),(1812,2804215876716876439558),(1813,9408839382824302059682),(1814,933445176853336168330711982121),(1815,1396146124343336982),(1816,314473344264642967556124303385),(1817,3088741),(1818,16712007863),(1819,11437841578103627202598),(1820,1148545463832150192),(1821,107598678076773038438522948),(1822,75264081897717705106325636),(1823,107598678058756989990314020),(1824,38690312263679337074327614),(1825,269902968640626434001976442908),(1826,139100570427549),(1827,14093884495993535733819),(1828,140203236507838),(1829,389329884951174371177438968872876080545810),(1830,136892821864472),(1831,108203214755541699463929863),(1832,2596462902611752244225042985443366),(1833,4523294292652238978202860016558118),(1834,14429888669),(1835,108312969494662),(1836,96718788498638895130607647),(1837,2150170653798176453410861072367660),(1838,1148555359436914878),(1839,89464348029139843910148101),(1840,77075699519013497903227025),(1841,123709689569415),(1842,7261909810680282510471119617310798),(1843,945824880326280696910983061566),(1844,115457138711701987074228283),(1845,93696104699460626340372505),(1846,1148557009711014095),(1847,108202698242201285109932073),(1848,10921269719486788083750),(1849,4624854909797813294788254985568404),(1850,101167217795100),(1851,869283245211238424),(1852,968383333439651989),(1853,981897982156111924),(1854,1044962122311065775),(1855,981902380337037398),(1856,224305472905220),(1857,7010591510957521100935),(1858,7674633752568625479820),(1859,93393320049403090404974596),(1860,8301971694054192439350),(1861,74961592138865116760277112),(1862,118211594346631),(1863,96718788228421267012968465),(1864,14429888645),(1865,1148554258850832504),(1866,10330856742414945779720),(1867,1108003719927685279),(1868,1044949476047986823),(1869,1135030815786934396),(1870,127556637565063),(1871,15436906723),(1872,127557309087877),(1873,2596403464562838815329111993745430),(1874,74357129229057802710229175),(1875,936857587298787463),(1876,2040054),(1877,2040023),(1878,59489443499396471053103704625692139552),(1879,7932969247040450379935),(1880,136901277958196),(1881,115457138711705835902189662),(1882,136905708019893),(1883,127557107581101),(1884,7564011834922329342097),(1885,1148555360443285679),(1886,17114833101),(1887,7674633752569565028492),(1888,2596457949942945193948532864974870),(1889,16711606453),(1890,262463237855265752723526688774),(1891,9076811512392852299911),(1892,1116998267214233625),(1893,7261870196598804012867087038300167),(1894,1148544911861424294),(1895,1765480330611507246),(1896,9150409306713055330424),(1897,140202431144134),(1898,11437274089914821238809),(1899,114852675792889672121196597),(1900,981886983952621719),(1901,9076811514592211124359),(1902,871548476862227120909902413841),(1903,123708950970527),(1904,316951037731970189791672623159),(1905,1035950524204638342),(1906,38388006850631808615440401),(1907,16980590821),(1908,136351522234420),(1909,16980082861),(1910,16711983288),(1911,9408979010355534774431),(1912,21270224085808818997920896526691065876),(1913,1044961022799421613),(1914,129757876101284),(1915,115457138711705834291388478),(1916,135254360244374),(1917,815243901531111464),(1918,107598678076772488547999780),(1919,140204712665245),(1920,9408974489714014150812),(1921,1761476),(1922,869299194305118383),(1923,1876178),(1924,1032480683002443303965184925732),(1925,1035925232349929606),(1926,129757943177392),(1927,2596462902913688546723769589620777),(1928,8449437547608159789189),(1929,11363649245956488470569),(1930,8227964015537009361036),(1931,15101255887),(1932,15101313184),(1933,6198808639032118452264),(1934,101167217795220),(1935,1720453),(1936,314474552489265612859512143894),(1937,55315034761450421757214855),(1938,140202632265903),(1939,314474553190408538990576066592),(1940,1286277),(1941,9076622340864584368191),(1942,1108007568822427798),(1943,2596448046424512685994376161935428),(1944,129757473013929),(1945,123709957578897),(1946,135255434215631),(1947,101166412513425),(1948,9076761955752708694174),(1949,1148524020133961863),(1950,140202833731774),(1951,1148541614736162970),(1952,1013431975908991121),(1953,114852638899398225093468189),(1954,1040449725516660871),(1955,15348267596607023644776),(1956,648554082684100632),(1957,118779396986059571631013892),(1958,139104060186781),(1959,139104999710877),(1960,15369650324),(1961,11363649242107862032389),(1962,7674566198024459092103),(1963,14130777965446639697951),(1964,14093884498192558989367),(1965,102266461036706),(1966,1761413),(1967,1108007568553951367),(1968,70126147096801536703266948),(1969,6862949995027451101320),(1970,1013431975841890449),(1971,1144041864137384101),(1972,1794244),(1973,4706091014078297540169694620868744),(1974,1108003719927685270),(1975,59488916131983744046693912907222417414),(1976,2089209),(1977,2474746160557239841457292339200020),(1978,136904097587398),(1979,7932955736241568268438),(1980,93696104730988573517668377),(1981,2040039),(1982,17114833125),(1983,609124836788429574634028155030),(1984,77078245480481431196590214),(1985,96718788372538105295929375),(1986,136904097587335),(1987,314474553190408538990575878175),(1988,1351813),(1989,981897982155915292),(1990,815233455163146264),(1991,1144050657679908961),(1992,16711688373),(1993,1108005919286091926),(1994,11363757332347545362452),(1995,314474553190408538988696821789),(1996,93091568047714663261249556),(1997,126035128804232467466305562),(1998,1761485),(1999,108205022599511867673821254),(2000,127557241962632),(2001,2596462903820788807366606915960924),(2002,316951038064061126013551648828),(2003,16711868585),(2004,9371527023072125837377),(2005,1144037465621373086),(2006,2072781),(2007,131406069620886),(2008,16980254925),(2009,15101313229),(2010,130856984641705),(2011,123709018079327),(2012,11363649248705133297709),(2013,9408663734191356371094),(2014,38388006850631808145678353),(2015,869299743725289634),(2016,15503843494),(2017,1108003718115377311),(2018,69521536626559029465325737),(2019,8523251547150365376678),(2020,8818588628804915822788),(2021,97021019962565695000469526),(2022,968372885998592052),(2023,7010591510957722427527),(2024,8264965591174996852832),(2025,9408839394919600980130),(2026,6789226074075533926550),(2027,59488916131983744046680402108340305926),(2028,1396180210076278806),(2029,119860593524760),(2030,99516138307731),(2031,21270224098195474827458447551658123296),(2032,32038895664264827327799312),(2033,136904097587350),(2034,968375087236694163),(2035,7748672788910392995490671335276591),(2036,4706083587042524787242653369860265),(2037,828761849185247365),(2038,860288146021327007),(2039,950360688592978068),(2040,2039991),(2041,8191322741612032565300),(2042,21270183533376267524117599657289572381),(2043,119688342092259209330933804),(2044,7121298999747663904928),(2045,628947895684105556716598509716),(2046,609136625549358421578226122914),(2047,9150598493085333971064),(2048,4259616578595100572799207846935554309153456159),(2050,100617462030469),(2052,93998705413544518783713342),(2053,7121289988699581685929),(2054,1035937327917416615),(2055,115457138711701987074228275),(2057,172884213794315999365151217887529065201710),(2060,74959267587872811111186552),(2062,1144019320927789214),(2064,126456051982423),(2065,140202833338525),(2066,1044936280432255139),(2067,17614360195764928077432756408097587204),(2068,11363716799951167463444),(2069,76473302716614328085455010),(2070,1139548156356477085),(2072,123709756670111),(2073,9334921799391557992608),(2074,1139547607807819828),(2075,16711688375),(2077,1013428127618293917),(2078,16980336828),(2079,62870636653088118829883534),(2083,1026913082138239000),(2084,8412724196295184293984),(2086,15200572009439448866836),(2087,86867257516055),(2088,93393799696300595745202212),(2089,21270224085808818997929907575645798420),(2090,316951036920110767672687640608),(2091,8264843959344669401113),(2092,139099899183261),(2093,626473529050426283464194359458),(2094,15101190303),(2095,7084410015749225414812),(2098,127557241798831),(2102,1029997548557217048855180664870),(2104,846786653983331404975054176263),(2105,85768417058849),(2106,13208945173718607781929),(2108,74961702787801061480702072),(2109,1035953269896061033),(2110,1035920281392979992),(2111,123709756276895),(2112,1117015860943970329),(2115,1035953266741813272),(2116,65894058146376852752597022),(2117,124809201172684),(2118,16980402364),(2119,15906521293),(2120,307042075775556673538286297134),(2124,136347495702615),(2125,127558718603397),(2129,1116958684728524830),(2130,15101075601),(2131,1117016415599001616),(2134,9150125545296075431961),(2135,1107986675685154966),(2136,846764701413154949),(2137,68009715161141307633746065),(2138,945854888264482948),(2139,76473634906643484990931100),(2140,1843233),(2141,586853704731351957705168593062),(2143,123153423196184),(2144,1139548711078707320),(2146,9150292207624044707960),(2150,792374717153412948367394471956),(2151,93998705413544518783582270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303c46b892314d1 0x3fcc3de8a8f1316 0x11843c08d11104a 0x175454e8a991526) (w 0x1e343d687a70f62 0x2a1427c8bd31536 0x16c4e985b11d1a 0x29a67e68151142e)) (q (w 0x2e2549cd110b9d 0x14742fa85eb1a62 0x2194442890b02e6 0x10442078307115e) (w 0x25546e581c70386 0x235c44884970932 0x328449f89a911c6 0x2a1c41481eb1eb2))) (q (q (w 0x1e6c2308a930552 0x2f4c54d85c7152a 0x274c7468a850086 0x3f340a88a17024e) (w 0x16c45348f5f0c2e 0x2a745d78dc28173 0x16c45348f5f0172 0xc1e23085ce8173)) (q (w 0x131a08fc11f12dd 0x3dd47c28fe301ea 0x17d67558ee88bd7 0x47a432c30f115d) (w 0x1d6a05cc9f70172 0x2fcc302411f802a 0xfc477475b8b7a 0x37f45b385870d26)))) (q (q (q (w 0x2a3c5f68a371cf6 0xfe0c58f9d0bea 0x2a3c01f818b01ed 0xfe5f680b90bea) (w 0xa2205cc59d01cd 0x18ec5c340f78f02 0x11e423981568513 0x381c1928c648beb)) (q (w 0x2fb2477c7d7103a 0x17ae2d88f1f0bd6 0x378a485c2150cd9 0x3d2a49fc4d9135a) (w 0xbb418d496f8222 0x165c7aa431b87d2 0x12765fa849c8b2f 0x27de4ee810f1401))) (q (q (w 0x9c2674a17951a 0x4a40968840946f 0x4b606f8ae68253 0x29a63d984fb0d6d) (w 0xdbc1c983ad1099 0x248419283be909b 0x72490c7b30506 0x2a2c359857319fe)) (q (w 0xdbc2da877f0fc2 0x21323f0c7b30cf6 0xfcc1f787e10236 0x19ec3d985b50efe) (w 0x3bcc16a43f386de 0xfcc00d867b0506 0xb541c685ba8fc3 0xdbc07a89210776))))) (q (q (q (q (w 0x19ec3f083f30036 0xbec1cb45bb8f66 0x16ec7fe82530d32 0x1ecc00d83f30fc2) (w 0x13121f9c36f0cf6 0x131c12a869b19a2 0x19ec35986b1050a 0x9563d98e1307e6)) (q (w 0x131c34b873f0a21 0x95453484db09ae 0x9561f9867b1c26 0xfce3d985010d6d) (w 0x952280c5b71909 0x179c4f542558d9a 0x10e63d984388b77 0x3efc65482531ba9))) (q (q (w 0x1ade0f589ee8d37 0x35fa39fc1551309 0x1f861b78cb515da 0x3002426c77d0b79) (w 0x22b442c84c10986 0x150c16f872712d6 0x38342b385f10612 0x203424a8d831dae)) (q (w 0x2d84472899b1726 0x20b44608bfd10aa 0x1f2c3c087e50f1e 0x17c462f44c18816) (w 0x2e4c40683090ace 0x262c476878f092a 0x1f94706897f16c2 0x20943e58ed70a86)))) (q (q (q (w 0x2d2c3c0840b1b06 0x46c6ee44c39302 0x248619c8ab88e4f 0x1fbc43f854318b9) (w 0x20943c787811f4a 0x1f2c3f885f10f96 0x26045a5898b11da 0x1e3c3de897f16c2)) (q (w 0x39042e785670f02 0x6c4b1487f9066 0x29324c2c0170022 0x26142f485f516be) (w 0x17d600b801b0b62 0x5c2fa898d1491 0x17d6236801b0022 0x8ac38686e30d31))) (q (q (w 0x18ec799422b8462 0x1d7c5b488228463 0xb7c3f746998f92 0x3aca411c40f092a) (w 0x33b2189cef70626 0x118463349859052 0x1ee424e498d86c6 0x2661738098893b)) (q (w 0x246a173c82f1f51 0x109c805491b8c7a 0x2a2e10790b294d3 0x270a348c7dd0d21) (w 0x1b346cb49c382a6 0x2a562db8eda9527 0x3da1f5c6e307d5 0x11bc34d40f7904a)))))) (q (q (q (q (q (w 0x95e01d82568d37 0x29254cc8251c81 0x1ec42dc40a5801e 0x215e18d88568b73) (w 0x1f524b8c6f512e1 0x3c747fd47d586c6 0x2b9e3b5905a9573 0x3fa2576c207193d)) (q (w 0x14cc34e4b5f858a 0x2da63c48f088d3b 0x1e921b5c7a106d5 0x20a47d247a58d82) (w 0x2e364138b8c97a7 0x32023f0cf1d0fc1 0x1e7c7654bf39066 0x15e636085789803))) (q (q (w 0x3562557c789155d 0x2ff464141e383c6 0x2c7c35f8b1498bb 0x319e2cf8e3898cb) (w 0x32061ac83c7056d 0x5f23abc7dd0ead 0x302c127417d86ee 0x27b43e78fda849f)) (q (w 0x30c66188c969907 0x1aca642cd631c71 0x1eac3b98c990632 0x3dc1718c6e993f) (w 0x262c42a8781082a 0x2c02668c9811696 0x1fc267fcaff17de 0x1f9a688c7cd0be2)))) (q (q (q (w 0x68a3f3c82d1f96 0x30364148977181a 0x34c609b90371551 0x2a605487170aa9) (w 0xeda2aac2d90d0d 0x2dba6acc3c11f7e 0x165a5b7c789082e 0x9461045978142)) (q (w 0x31bc14c8e87004e 0x19e41b18267094e 0x13468d40258472 0x221a013c1f7089e) (w 0x10a4259488783f6 0x16947424d7f879e 0x15742ad89289b2f 0x2bec31e8a2c8ab7))) (q (q (w 0x1cf26e1cc9b1912 0x3cc42bb871d058a 0x303c37382b1192e 0x1dbc5d7859f1ef6) (w 0x30c2373c6eb0f7e 0x349c52087610c42 0x138c771805f0ba2 0x185c402859f0dce)) (q (w 0x235c4d488d5123e 0x18863758f7b0b8e 0x1e6c09b844f173a 0xfec47b8b908ec3) (w 0x3bb458a8fb9054a 0x2cbc3b08a8107aa 0xd8c1cd848f0bce 0x234c4ad88cf17fa))))) (q (q (q (q (w 0x1d864f58a9b1b86 0x17aa47bcd9f1191 0x2a025c8c63b14c6 0xd8c6494b9d973a) (w 0x370e7d38a809b3f 0x30445998761170d 0x2bec1e883d31592 0x2e741e58ab31b86)) (q (w 0x2c7a3b0ca810dd6 0x1c7c64b4b9d9ef6 0x2c526e1c67f0d72 0x234c4ad8dc31e0e) (w 0x113c1338baf073a 0x167c5998b1f0ede 0x3dc47bd8ea90dd2 0x370e3b089eb026e))) (q (q (w 0x370e6e18eab15f5 0x234c03c895b0fa9 0x8e425383a30532 0x2a6c58a83630d82) (w 0x2e4470289a51666 0x370c56489eb0f4e 0x2e463b082670f3e 0x2ff436481110fa9)) (q (w 0x234c4ad88a3119e 0x377675a81408fab 0xd8c702c7d50745 0x27ac4d28b151bba) (w 0x99c3cf8dc31592 0xf3c0ae4e078ec2 0x28b45bb83630282 0x2b245318d5b0746)))) (q (q (q (w 0x99c3cf86591b86 0x2ccc5c88afb0ec2 0x38f25bbce070f46 0x2c3c7a884d70066) (w 0x2a6c1b187d5162a 0x1dbc5bb8b83079e 0xa3c32c8e070eda 0x370c56489eb0ec2)) (q (w 0x2ed474d8cc28ec3 0x4bc57d8a2d0f4e 0x27ac3b08127026e 0x1d865ce8dc31592) (w 0x1d863b08ff11565 0x2a6e1b783c3183d 0x3cc6e583e511b1 0x224c422883b06d2))) (q (q (w 0x38ec01582e30482 0x9064a586790d16 0x3921f2c5b31e0d 0xce46294327864e) (w 0x1f74324881c9127 0x27c02e80e0961f 0x30e25bbc06306aa 0x11845a94b9186de)) (q (w 0x2e76140832896a7 0x1e0c35f86791e5d 0x30e62308e00983f 0x3ed4230892314e5) (w 0x373439a8a21154a 0x32bc82e822500ee 0x2924415882d15de 0x38ec4a988d7183e))))))) (q (q (q (q (q (q (w 0x1f6c79a8af30d7e 0x1e0c381878f0ffe 0x3efc5e38caa8fb7 0xfc5464c5388d2) (w 0x154c38e4cab8bca 0xb9407b455385fa 0x356e5a5894b0e0e 0x3a626e1c61d0625)) (q (w 0xda425d4e0789f6 0x137c2e24e0d87fe 0x138c69683a089bf 0x185c373862110a2) (w 0x20a409b844f170e 0x2e0c54e8a8507aa 0x3aa46ec878d0f52 0xaa454381410fca))) (q (q (w 0x2d5a0a0c9d30f72 0x50475842a986aa 0xd5604585188283 0x2a3a310c6eb1821) (w 0x24120a0c1411956 0x1e1c20783331702 0x2a1e2278c54950b 0x50670b814113a5)) (q (w 0x264a547c2111795 0x5045464993813e 0x2a366b08ccc8283 0x1ebc0a9864f19c5) (w 0x2d5e05080e6953b 0xe7217ec2fd1aad 0x99c3618e2d0bbe 0x177e4c588d7089e)))) (q (q (q (w 0xfe4e9803f0281 0x506321820b0ce1 0x271a4e9c5331bf9 0x271e1ac842b015e) (w 0x1ff25c0cbd71b6d 0x2bc54b4c55883e 0x17a45e58aee815f 0x38045104a9793ba)) (q (w 0x34da655c44308f2 0x39c41f54d2d8c7e 0x248c510469f8d3e 0x309269bc44308f2) (w 0x1eac395867b0d9a 0xd7465e8e248cf7 0x32a401f46cd8656 0x1d343968af2984b))) (q (q (w 0x2ca65ec6bd0d7e 0x59c30b82e100ea 0x21ec4478b870c02 0x30dc46788d517fa) (w 0x1184097810f1912 0x2b6c26687da85c3 0x1c4c73f8803211a 0x200c3b587d915e2)) (q (w 0xfc2158be717ae 0x77c5668af505c2 0x8644df82171402 0x2a5c4ee82111442) (w 0x39fa170c225154a 0x3af423b87330ff2 0x1dc1708afd05e2 0x333c30042e19492))))) (q (q (q (q (w 0x1a92300c95310aa 0x17a44ee47db8ac2 0xb844a9caef0ff3 0x167c36b8c8485c3) (w 0x1ec6df8d36990b 0x2e1a6abc473154a 0x355c5398fb5102e 0x8644df8c8515e6)) (q (w 0x2a940978a49094a 0x28844128afd08e6 0x20c44ee8aef0422 0x2a5c0ef82e115f6) (w 0xa641338af29aaf 0x32ac46988a3190a 0x94c1b0807b0e32 0xe641c98a730466))) (q (q (w 0x355c0828a171b7a 0x11cc2368aa51962 0x292424f84a308ee 0x27744128afd0f72) (w 0x2bbc10c89bf042e 0x2a5c1708afb1062 0x17142688e7e84a7 0x285e5c386350c7e)) (q (w 0x2bbc4128afd020a 0x32ae1708afb1062 0x3b3a6abc59f1f89 0x2bc442c86a70ba6) (w 0x115c22e876505b2 0x39ac71282990d3e 0x2d1461188a31246 0x99c0b3887310f2)))) (q (q (q (w 0x13446ab8a7300f6 0x2e1c31a863f1cfe 0x2bd40978cab0f76 0x27744128afd03be) (w 0x8644df82111442 0xb8457d883115de 0xb663c886a1152e 0x8dc19a809505d1)) (q (w 0xb964a5870705ca 0x3cec08d82c514ad 0xaae3d783c10556 0x140c28988f1011d) (w 0x13446ab82ab023e 0x285c5c3863f1cfe 0x2a5c10c82171492 0x2a9434886a104a6))) (q (q (w 0x167c4128afd05b2 0xb8457d883115de 0x1d2c8478e7e8557 0x2494334863f0eea) (w 0x1d5c3958d631c92 0x2bbc12982ab15e6 0x2bec412883115fa 0x94e54b8a4905c2)) (q (w 0x3af42968da51cfd 0x2bec41b8aef0557 0x2aec4168afd1066 0xb665f5825384a6) (w 0x328a174c42b007d 0x18fc73f43358a7e 0x37c2dd453f8c6a 0x2a5476380188d3f)))))) (q (q (q (q (q (w 0x27ac2f48b0890f3 0x285e2f489ea924b 0x229a52bc5e715f5 0x229e3e9836908b2) (w 0x3afa54bc23b0165 0x30410381db034e 0x2ff40b28f949947 0x113c40984bb119e)) (q (w 0x102c1b188330f2a 0x36de2d280e89957 0x2cec406856712c9 0x11d623a841c9b7b) (w 0x375a682cd051cdd 0x24cc01f4dbf8c96 0x10ac4e384b89267 0x37667c8803e9baf))) (q (q (w 0x38126c4c07b1b11 0x1f5458b4e0584ce 0x4dc1338c570746 0x2c84541818306c6) (w 0x38f270bcab515fa 0x135c7a88c57007a 0xf846c44e258dd2 0xa6437982df10da)) (q (w 0x242425387d5004a 0x1e5c11c86c1160a 0x305a1f0c26706c6 0x12843a3874f064a) (w 0xd8c3ea86d48943 0x18660998618894f 0x2bca36ac78b07c1 0x21b67bd87bf0f4e)))) (q (q (q (w 0x1e2c7b883e11851 0x1ba44ff886d091e 0x389457849ff8bca 0x3aa46d1876d0ede) (w 0x368c1d24c178dd2 0x23cc5c18c1713fe 0xdec24785e50dd2 0x128425a49ff9bb2)) (q (w 0x94381832b07f2 0x27b43608b051212 0x27447bd8c1113c6 0x24544ea8b8311e6) (w 0x3892484c78b0dd2 0x24564d2876d0ede 0x23cc1bd890913c2 0x27fe6ec89ff1213))) (q (q (w 0x368c3b6878d1c2d 0x23cc7bd8ea91822 0x3764484839b0dd2 0x30441e48ab4982f) (w 0x305e60b86e91706 0x27fc81b8bcb154d 0x38b60f481669b13 0xe8c3ea891515fd)) (q (w 0x29d41b1837b04ce 0x3dec58047d5826e 0x1e6c7558aef0faa 0x23cc6c48bcb0fab) (w 0x305c6ec89ff1212 0x27fe5a78c889213 0x12a45a7c76b0ffd 0x240a60bcb831d52))))) (q (q (q (q (w 0xdec48a4d8988c2 0x1c0c828825a922b 0x8e410b8f0d13f2 0x1f563ea8aa69c7b) (w 0x39065138209140d 0x27d44fc83e1140d 0xf844364e71940a 0x17945528a7315e2)) (q (w 0x105c73882170faa 0x304470b848f0f12 0x3dec74f8ea90f1a 0x1ba45c183c91b46) (w 0x2c7c36a8ab290db 0x1f5236aca81162a 0x390451389b50422 0x21545a2899b1912))) (q (q (w 0x123c1f082a51182 0x2dba720c3630f12 0x85c4678a0517fa 0x179413387d50746) (w 0x39045788d31161a 0x1e346088e1706c6 0x368c7bd8e9f1d52 0x21b43748b830792)) (q (w 0x39062f287d49a63 0x2aa455583a51c7a 0x385c256848f1a62 0x3a7c754878d1822) (w 0x2e0c1e48da31ef6 0x1f521d2c7890dd2 0x123c73885e5042e 0x3aa43c68c111c2e)))) (q (q (q (w 0x29cc3c48f7b1d3e 0xf241d286e91b46 0x369c72047d59706 0x1f54087890308c2) (w 0x21b41d28a6b14e6 0x1e3470b86d50f12 0x30446d183c91d3e 0x24545c18f7b1d52)) (q (w 0x1ba4484848f182e 0x3dc44f643a591e6 0x35844c68c868dab 0x100c3f483011392) (w 0x1c140128c1b082e 0x2c1436087030e0e 0x1dbc1338e2513c2 0x3dec75489e30eda))) (q (q (w 0x27641bd87890f96 0x20144e886e913ca 0x12b41e489d50daa 0x24241d288f31706) (w 0x1dac5e88b048dab 0x331c6a48ea913c2 0x273c1bd86d513d6 0xf244ea84a913a2)) (q (w 0xe9448488f31706 0x1b546d189dc8dab 0xe966ec83a50dd2 0x381236ac8c504b5) (w 0x31ca3c6c3630f3e 0x314418b47d58c6e 0x117c186872304d6 0x19146198be2861b)))))))) (q (q (q (q (q (q (q (w 0x85c33743178fba 0x32244688b3c8fd3 0x1fac0e285c490db 0xe8c1859026838b) (w 0x23161b1879516b2 0x23ce3d686451e59 0xfa484c4f50a21 0xd9c29849158782)) (q (w 0x1ac02e85128a63 0x1bc660e86f0931b 0x260e07b88251305 0x305e36b84f71d41) (w 0x3e8a31cc6391ba1 0x105c4e44c1b904a 0x1e1420b8982983b 0x18cc7ce80129867))) (q (q (w 0x13c431c4c51970e 0x2bca31cc7b518a2 0x349a628c7930f22 0x171428180330dae) (w 0x1364006859f11e2 0x29f62798a7c98e7 0x29f40068ee3170d 0x167c47884d918e6)) (q (w 0x3cf44b046398c72 0xfa53ec4730d22 0x16c1da4c73939a 0x1cb483d4c8780ba) (w 0x1c1c36e472d992e 0x182c38f88710e8a 0x2d843f889290c26 0x116c4c0897f1696)))) (q (q (q (w 0x173c3de870308c6 0x1e044f289d91306 0x2a4a36ec7cb104a 0x41f482387b309e6) (w 0x1bc43b58b8a8e8b 0x12c40c286a11b9a 0x24a41e088df12e2 0x106420b8b61007e)) (q (w 0x118c1ef897f07f2 0x173c3de86dd0886 0x18b43c088250e8a 0x39dc4e789eb1392) (w 0x167c11286590422 0x6162ab87931226 0xf7e35e8a890e59 0x6164f681851795))) (q (q (w 0x133426b8c1f13c1 0x3f2438189e3104a 0x3cc43e18c8313d6 0x6141ac86ed1f6a) (w 0x167c11289610bce 0x32020c2ca7d0f26 0xb1417b873d04fa 0x1bb47da8f310e3a)) (q (w 0x42d220cc22506b2 0x145c04780151baa 0x27248238c328dbb 0xfc2f389eb13da) (w 0xbec36e84fb194e 0x1c0c38e82c705ee 0x8942d987931226 0x429429583e50832))))) (q (q (q (q (w 0x3ce46e646dd8b3e 0x3c3425584ad1716 0x19d453e87b30dba 0x17fc2fe8a8f0b3e) (w 0xb1438e46dd970e 0x325c36e873d1522 0x14ac53e859f044a 0x25c2a346dd87ca)) (q (w 0x184c19a8705041a 0x2d8449480979a4a 0x25fc4c48b4b1ab6 0x19e43de845b1302) (w 0x278c41287cb0b9e 0x27b44e489e1135e 0x179c4ec89cb13d6 0x185c36e86bd0dae))) (q (q (w 0x2e1c54790a519e6 0x29f40c285ef07ca 0x61648982250f26 0x1b5c5798679012d) (w 0x3484494871f192e 0x26244528b4b16c2 0x116c4c5898112fe 0x1c6403d85cf0f7a)) (q (w 0x185c51089bf14e6 0x429457884190f96 0x127457e8b87151e 0x17bc34883e513ba) (w 0x94c566859f0a56 0x2bec3c089131402 0x182c6d84097844a 0x306c77e8e3b0c26)))) (q (q (q (w 0x1c7c54c420d8f02 0xcac1da874b0886 0x1ec289829d00b6 0x24d44df84f5131a) (w 0xf044e688df0432 0x1334341825b007e 0x29241128afb0b3e 0x1c0c53989131402)) (q (w 0x1cd40648b9c8833 0x24d424f8ca90956 0xf044e688df194a 0x2fbc345803f0466) (w 0x3f22064ca731492 0x3ed43e18cbd1c42 0x2bca24fc59f06b2 0x29cc1ef86c309e6))) (q (q (w 0x325a1efc59f093e 0x13d42b9808f1482 0x324579449f8b3e 0x23c02e8af11f82) (w 0x144428b84cd09ae 0x127e2cf8225093e 0xd647da8577170d 0x26044a5849f09e7)) (q (w 0x1e0412983df0f7a 0x86424e822515f6 0x106410643df9796 0x229442a894b0192) (w 0x2bc4579898b1302 0x1b8c36b87bd14e6 0x2bf41ef86bd0dda 0x2b341cd86f7093a)))))) (q (q (q (q (q (w 0x1e044898a0104a6 0x27742ab822515f6 0x3242398f3c8193 0xe940c280971cfe) (w 0x131c28840978c72 0x3260aa814d135a 0x6400e84c50a21 0x1a540648bb51bfa)) (q (w 0x2ed46fe40c98f6a 0x6163da814d1a2e 0x55454a8b670031 0x4294047420d8f6a) (w 0x131437684c719e2 0x8342cf80c9030a 0x15d46ba85328193 0x1ed4064820d8b62))) (q (q (w 0x148a04bc639012e 0x3cec0ac40c9829a 0x2a3c07a86930cae 0x14844898fb30622) (w 0x38ac01f43df8a4a 0x4942da8bae8833 0xc4454786571b0a 0x3e741ef89131f66)) (q (w 0x18e404b85210a4a 0x15b42158b80812f 0xf1c5f043df8782 0x3dc171837c8857) (w 0x38642df42e3882a 0x132224ec5b11d1a 0x127e2df8d391f12 0x2ae227ac69f15f5)))) (q (q (q (w 0x3a344b18727029a 0x27743da85b11d22 0x201401f83c10bc6 0x3a444b445218bd2) (w 0x19c4d58aef029a 0x151e526836f1ab2 0xdbc1e080f50725 0x15ce2f38aee8adb)) (q (w 0x15b46d7896902aa 0xdbc1e08547084e 0x1ed42b9454793be 0x277c01f85470adb) (w 0xf045348af68a8f 0x338c577457386de 0x41242e786170c5a 0x11c434d8a230ae6))) (q (q (w 0x29342b68dfb0886 0x148458489df0a8e 0x3c2a290c03f012e 0x151e25888db1ac6) (w 0x194c044814d12d1 0x1b8c2a9871d01ca 0x8742d1874d0e96 0x32a425587330642)) (q (w 0x7342a38429084e 0x38ac6c28f3b1a82 0x29345858473000a 0x3222b6c36f0782) (w 0x1c7407286530112 0x1d343a586e30aa6 0x36140e6821d0b46 0x10a41e080051c56))))) (q (q (q (q (w 0xa0420d8dcd084e 0x8b465483230642 0x30a2064c56d1852 0xdbc1e080c91a82) (w 0x30a42b640c98ada 0x2cb42a3456d812e 0x1ebc2398f3b1a82 0x25c29080c90ada)) (q (w 0xf7c01f836f0782 0x3bac7df40c9807e 0xf7e415880c8783 0x273a170c03b05c1) (w 0xf02290ca4d0bd2 0x25c23785211a6a 0x278411c8efc8783 0x30a4585454793a2))) (q (q (w 0x15ce06f8af28adb 0x2bba31cc0df0ff1 0x18e631c865381be 0x194a341c7b51f85) (w 0x168c06546918ff2 0x1d341df81cb00c2 0xa0c3e1877b0652 0x1b5c3d98e7d0e5e)) (q (w 0x151c71985268197 0x27b44f089e31056 0x2f044b441cb93be 0x2fb478f8e8d1bfa) (w 0x2bbc3da85b1216e 0xdec04b85e901be 0x3fe40658e9f0192 0xf0403b8347059a)))) (q (q (q (w 0x151e40187131a92 0x41ec36987850395 0x1b4474689688397 0x1a562f485b11e3e) (w 0x18e234dc5e915fd 0x1c0c0e585470d2a 0xd1c7fc80cb1006 0x10ac6a48077059a)) (q (w 0x32e1e080c9012e 0x3da41378589083d 0x33fc77e84cd0e06 0xdf44638f9d129e) (w 0x2bbc5018239021e 0x17a406f8a751602 0x10c41fc87850d36 0x1ad427b86908783))) (q (q (w 0x1b5c3978283198a 0x34d41bd83c1083f 0x107e1bd841e8783 0xa5a0e5cd350396) (w 0xd9462e870b04d2 0x21544db82a50a82 0x149c4c58981114a 0x27844f1882b0472)) (q (w 0x1b4c4ef89ed13a2 0x37c57842a5a0f6 0x107c15281ca8857 0xfe43f280970782) (w 0x3240658d350602 0x72c3718ad88397 0x1b3c3498c128397 0x34fc1a2827516be))))))) (q (q (q (q (q (q (w 0xd1c0e583c70dda 0xdec06584311a6a 0x32e04b85210192 0xa8a0e5c5410979) (w 0x237423242a38c1a 0x191c7ed42a590b2 0xf063248d66868b 0x2c2220fc7631dad)) (q (w 0xbcc15b44658ec2 0x4140e242f385da 0x8e44a58db31a2a 0x12f620788b0838b) (w 0x245a20fc41f0701 0x2ff4344452189a2 0x11bc69e45478472 0x996132803e88df))) (q (q (w 0x3f9a31cc40b1819 0x7ac77846899052 0x1a5664e81b48d23 0x308217dc2fb0e39) (w 0x4a34dc3630472 0x102c7ca44df89be 0x11162228e0c8d3f 0x145435a856f0a2d)) (q (w 0x1b3e2b38c5e8adf 0x76a369c5b30b7d 0x37020edc0c1090e 0x6ae0ed81ab013e) (w 0x3362243c137188d 0x161e2c985871cc6 0x2a022c9c01314c9 0x19c2b746dd9e36)))) (q (q (q (w 0x3e247f7456f80b6 0x29b2385cb6b0246 0x104450046dd8dba 0xbbc056472d9576) (w 0x1fc2074c0e901c6 0x642c942ef8c0e 0x32245cd86c88b27 0x1fe646b8c888e8b)) (q (w 0x2ea42eb864702ad 0x20a44138abc91b7 0x1fd630687f491bb 0xe0246fc3d1007d) (w 0xd8c08a8d83032a 0x1cf24b0c4110f12 0xac410d8fb50c82 0x216c7718c0f011a))) (q (q (w 0x1ffc5e581a9023e 0x1efc3b5876f0b7e 0x2e0c3758f7b1b46 0x1c7478641a99772) (w 0x349a42dc31d058a 0x167c3a68c310562 0xac442d873c8563 0x15c45d780851482)) (q (w 0x368c373876f1dc6 0x3dec5c181a90f7e 0x2e1c1d286eb0c42 0xf4408d8ae88353) (w 0x113c4148ec08563 0x15c60fb89b087a3 0x18861b1844f1925 0x3c1c28c85b50b0d))))) (q (q (q (q (w 0x199a373c4d707ca 0x18cc48b485b83e2 0x1f643ad85be9357 0xc615480309363) (w 0xfa214c429007d 0xfbc3f143cf879e 0x23c67c088f087df 0x29fc4dbc5e913a1)) (q (w 0x36bc01f49cd874a 0x30e32880c29483 0x274414485e714e5 0x29fc54189cd14ea) (w 0x29445394651874a 0x29461d28a7f139b 0x41ec31985211a3d 0x29442d88f07170e))) (q (q (w 0x2a02290c3a514fe 0x11847d68fb31542 0x25c53585210ca2 0x330c50a83a514fe) (w 0x2e1a290ca510b3e 0x3c5c52885211356 0x26dc53a452194a2 0xe9453f85211357)) (q (w 0x290e36b8a42936f 0x1aba528cbad007d 0x319a532cf791736 0x2ebc48b4a698dae) (w 0x29f676985b11682 0x149a544c55709d9 0x27340e48a7720f6 0x3d7c3d88a7f0f36)))) (q (q (q (w 0x30642d886170bd6 0x238c4738a731942 0x27d436e8e1f181a 0xf4401f8efb0242) (w 0x1e6c3f28a33025e 0x2744414848f08c2 0x27d40f589d093eb 0x2a4672a803e93eb)) (q (w 0x26de4fa89b714d9 0x26dc4facf711505 0x18ec7af8efa9527 0x29cc01f85b10f5a) (w 0x1e5441985e71d82 0x4bc0f58a9314fe 0x1944536844d1506 0xfa549c9d1136e))) (q (q (w 0x2ff47ca8a7d1cf2 0x41451981a511ca 0x2a4c53a88351506 0x29f64db865114da) (w 0x102c54ac121007d 0x1b7653687e50dba 0x2a4c53a8a7d1b55 0x27444db86510dba)) (q (w 0x29b441489f48dbb 0x29cc1d2803b1502 0x3ecc48b49b79d56 0x2a0c6ba863b1be6) (w 0x29fc419882d1502 0x148453649f5936e 0x1944536452193ea 0x27d641988250ca3)))))) (q (q (q (q (q (w 0x2a0401d852114e5 0x14864db8a7f13ea 0x29d441b882b0ca1 0x382440d46518a42) (w 0x3aac53949b78e66 0x27d63288a7f0076 0x29b44fa88351501 0x29d43288a7f074a)) (q (w 0x193c30d45218a42 0x19463c4884e8c37 0x213e4e88eab1b55 0xfa4facd6d11c5) (w 0xdcc01f4a7d9972 0x486090869486e7 0x28440fe87631925 0x29fa34ac7890812))) (q (q (w 0x2c3a549c5e71d52 0x37c5934aa1890a 0x7dc08790cc95b3 0x10ce219803e95d3) (w 0xfa128c251007d 0xe4401f4245848a 0xe561ca803e8723 0xfa1dec3bd007d)) (q (w 0xe4c01f4af7966e 0xf161e2803e8727 0xfa20dc41b007d 0xe5c01f4427884e) (w 0xe661cc803e872f 0xfa593cb65007d 0xdec0924b379672 0x47608e803e824b)))) (q (q (q (w 0xfa08bc117007d 0xe2c01f411b8236 0x48e091803e8717 0xfa1c6c38d007d) (w 0x92c01f43cd879a 0xf0e1e1803e8497 0xfa1b7c36f007d 0x108401f437186e2)) (q (w 0x108e211803e8843 0xf7259ccb6d007d 0xdec1ec43dd86f6 0xf561bd83d487b3) (w 0x9721ebc37b07ad 0xe3c01f425d86f6 0x10de21b803e871f 0xfa21ac435007d))) (q (q (w 0x329401f4b5f96e6 0x2db665b803e96cb 0xfa4bcc979007d 0x347401f4b73993a) (w 0x2e2e6c2803e9703 0xfa5cecd45007d 0x337c01f4bad996a 0x2f06635803e9773)) (q (w 0xfa5f0cd79007d 0x35bc01f431f863e 0x11061bd8440981f 0xfa609cde5007d) (w 0x2dc01f4a45948a 0x306e70d803e816f 0xfa5b5cb6b007d 0x37ac01f4b899712))))) (q (q (q (q (w 0x30ce70c803e9843 0xfa083c107007d 0x1401f4c479ce6 0x317e634803e800b) (w 0xfa52eca5d007d 0x3c4401f4be797ce 0x31a67f5803e98cf 0x3d82635cfdd007d)) (q (w 0x3a4401f4c8186f6 0x3276730803e9907 0xfa638cc71007d 0x34a401f4ca5994e) (w 0x2fc65f8803e994f 0xfa654d005007d 0xa7c01f4cb59c1e 0x2b5656a803e853f))) (q (q (w 0xfa55ccab9007d 0x35dc01f46ad8d5a 0x1226244803e996f 0xfa65cceef007d) (w 0x178401f4cbd9f1a 0x330e6e0803e8bc3 0xfa5eecbdd007d 0x2f9401f424d849a)) (q (w 0x2f165e2803e97cb 0xfa663ce45007d 0xfb401f44db89b6 0x95e1bd825687db) (w 0x417a664c37b1991 0xdec85d4cd986f6 0x1b7e36f803e99bf 0xfa52ac37b14a9)))) (q (q (q (w 0x17e401f47b78f6e 0xa5614a803e8bf3 0xfa0aec15d007d 0x39d401f4cf19d86) (w 0x33161bd8cc49a2b 0xfa349c37b0d25 0xdec21e4d1d9a72 0x3436686803e887b)) (q (w 0xfa68fcf23007d 0x2f7c01f45098a12 0x348679d803e97bf 0xfa12ac255007d) (w 0x1c9c01f47e18fc2 0x47e1bd811e8e4f 0xfa1bdc37b17e5 0x356401f4bf39afe))) (q (q (w 0x2e465c8803e9a53 0xfa54dca9b007d 0x127401f4d319bae 0x127e24f803e893b) (w 0xfa4e3c9c7007d 0x1c2c01f41ab8356 0xac6158803e8e17 0x2bca01fc121007d)) (q (w 0x52449a41218cf6 0x1f2c620467b829e 0x85c699853e9883 0x1e1451c47e98fd2) (w 0x1de452786b49473 0x1fdc39b8c070ee6 0x422227ec4fd0c96 0x275239bc0190026))))))))) (q (q (q (q (q (q (q (q (w 0x30ac81b83cf160a 0x6a44e88f7b13c6 0x1e8e3d189a513c2 0x26965b98d0b1985) (w 0x142a527cbe50dbd 0xffc25e450b8eb2 0x6ac0ed8b72897b 0x16bc3908ee08357)) (q (w 0x1c1c303851f1b16 0x1f2c3f787f10fea 0x1fa0edc679104e 0x71c20980450166) (w 0x1167a9838102ce 0x209c3088b4d1369 0x1fd679490c48b5f 0x107a5a6c26719a5))) (q (q (w 0x107e3c48bfd1696 0x148a1aac4d906a9 0x612603cf290232 0x1a420c2c01b1f3a) (w 0x2cbc51589e91052 0x8342624cd39662 0x3a343da8f5d1e06 0x6167ce81850b62)) (q (w 0x3e7478b8d750d39 0x1a7678f8692841b 0x176400d875b0039 0x3c7c349812516ce) (w 0x1d6e7ce85b10ed6 0x55c5da89d30bb9 0x18122bac57510f2 0x2d9c16885330c66)))) (q (q (q (w 0x15d43b58157098a 0x2d9c6af801885a3 0x17545c3453389f2 0x16f416885338a66) (w 0x6142d885751e3e 0x1d6c79642d19f3a 0x3d45b3801d0c66 0x17567ce80151a3a)) (q (w 0x1754168863d170d 0x14ce7ce853285a3 0x28cc19586ed2049 0x24ac3d28a1f1c62) (w 0xd8c35f903b07ae 0x24bc3c5859f1226 0x249c49e84c515ca 0x16f4266853312c6))) (q (q (w 0x7242d887a70f5a 0x3ca4082820d030a 0x83616881191522 0x8342ba859f2075) (w 0x6142d882d10232 0x6162d885bf1f3a 0xd8c6448b9b16dd 0xb462768e6e841b)) (q (w 0x3cc2299c7cb1bed 0x2f4c4eb457586b2 0xfd22ead08713d6 0x2a642e783f58c16) (w 0x184c5e9460597a6 0x2e72302c4110c0a 0x218c7b58aa305e6 0x178436f8149029e))))) (q (q (q (q (w 0x3582179c27d0786 0x18ce3e58b3b1046 0x20622aac2df0aa9 0x1d6e3d687dd0c8a) (w 0x18c2283c5070bad 0x203c2fb88b51276 0x2aca2fbcb6112ea 0x2c245168afb1236)) (q (w 0x286c48d8cae8f4b 0x6145524879844a 0x1da43cc879116b 0x1e9443c8abd149a) (w 0x2b2404b8b088f4b 0x117c3d280df1566 0xc06180845308c6 0x2c6a3d2c7710729))) (q (q (w 0x1b8c34b4235846a 0x12ea269c4d30e1e 0x3d8a34bc3630812 0xb141668ee704ba) (w 0x97c75490590ed6 0x20bc4ee8203189a 0x3ca449a8afd010a 0x2bbc52486d11822)) (q (w 0xe9455d83630352 0xb3637783f1154a 0x2d2c42581db15f5 0x4ac08882cd168a) (w 0x238c472826d04d6 0x12ec6498a0114e6 0x373c2538497189a 0x1e5c5668af50406)))) (q (q (q (w 0x113c1b18f7b15e6 0x2bc44ee878b105e 0x1c22095cf7115fa 0x1e243f88ed70a86) (w 0x79c5c641db8816 0x99c2278806859b 0x1bbe1d28af887e3 0x1ee436181210e31)) (q (w 0x9142fa412194e6 0xf346128d0d0962 0x4240e5470986b2 0x1e0c3438bcf0d16) (w 0x26a0e5c6790d7e 0x159406c80d503ea 0xcec732851b0ab2 0x212c45d885f1202))) (q (q (w 0x24d407688471082 0x22c0468085137e 0x8f411f82b900de 0x1bb438481cb0466) (w 0x2de412f826b04da 0x21ac4a58c2302c6 0x262c4c0897f10aa 0x1e0c35f86790f7a)) (q (w 0x32c41298acd1492 0xd6414789dd154a 0x2bcc399871f1576 0x355c577409b8e56) (w 0x2bc44ee85e909ae 0x26e55d872b0136 0x27742f48fb515dd 0x26e55d83590136)))))) (q (q (q (q (q (w 0xc4403781e1191d 0x14fc2898a21090e 0x15c40f84e30c86 0x235c43e8c231a6e) (w 0x28044c5897f099a 0x1fa42938267183e 0x1b5c5778af115e6 0x1af438185e90dc6)) (q (w 0x32c4129874d0e96 0x35653989dd154a 0x27742f4859f15dd 0x2bc47be8afa8677) (w 0x15663de85270f02 0x2bcc36688a3130e 0x29241a38d630242 0x29cc5528cb104a6))) (q (q (w 0x156612985588acb 0x2e1c57883eb0a7d 0x15644bf8c230d72 0x1c7c3998af30242) (w 0xcec57780d5190a 0x2a946588a490bd2 0x26c4ee856514e6 0x25c4a9409b9576)) (q (w 0x2aec377809b1576 0x3b7c6998e7e8137 0x2bea06ac21120fe 0x30dc5328537015e) (w 0x354510848708c2 0x2bbc4898a0113ee 0x29241d28af90bd2 0x149a057caa50f36)))) (q (q (q (w 0x94c3dc8af10e32 0x486108815c81ab 0x57620b86110ca1 0x1a5229bc6090c1d) (w 0x209c6204559906a 0x6f60de81668acb 0x1de42da909b0249 0x1b8c26b85bd0b8a)) (q (w 0x2147d080188c13 0x16cc64084c909a6 0x16f437e86d10ef2 0x182437184d71c26) (w 0x642c4890889a7 0x183e2f48ae48c13 0x142470984c90b79 0x372234ac4d709a6))) (q (q (w 0x2daa304c6090b2a 0x1a5226dc4db0ef2 0x134c26d84d70c12 0x42fc4ee44d38dc6) (w 0x2c244128b0a89b7 0x20ac4188b328d2b 0x179c19d46958d2a 0x30b42438aa48677)) (q (w 0x1b3684c8af8890f 0x134e26b8f6909a5 0x164e2da85b30b25 0x164a371c0691a5d) (w 0x302c40d46ef9e6a 0x1c260c289cc8dfb 0x1642128c251072d 0x26aa2c8cc9d013a))))) (q (q (q (q (w 0x188c58847098e12 0x1fa63c28f988e1f 0x217e3848eab14fd 0x1364bb84550099) (w 0x29d44e8885f1b55 0xe2c2df486b970e 0x1dac3b788798ffe 0x2e0c75483d51177)) (q (w 0x1ea43848a7f074a 0x24063848a7f1d52 0x24741e881651205 0x102c1ea8c2b1506) (w 0x29e43ce83a514da 0x29fc4808a811ef6 0x29cc53581370e12 0x59a0b2c9d110be))) (q (q (w 0x133403782412172 0x1ba42cf85110a2e 0x1d9c2e884e30d46 0xe741d0826d04d6) (w 0x26a44d0887311ae 0x247477b8ca110a2 0x29bc2908a7b1506 0x29e43ce83a514da)) (q (w 0x29d443586171ef6 0x4dc3848a7f109e 0x274442f8a7314d6 0x2a0453b878702ca) (w 0x1b7418841659202 0x18fc31a8a15122e 0x21ac53581650c86 0x24044278a751502)))) (q (q (q (w 0x2a4a0b2c70914fe 0x1c2453f81650f52 0x134c4e8885f14e6 0x15602a824282cb) (w 0x6d2120c3fb2051 0x3992121c09d023a 0x203442c875f11f6 0x142a290c7971cd2)) (q (w 0x1a8e3cb8e150606 0x1b7663b805116b1 0x1c4c5ff89b70849 0xe9459844258b2a) (w 0x1c260c28afd01be 0x1dbc2da88f10991 0x3ec41888baf023e 0x34d429682f114b2))) (q (q (w 0x2df477f8b891a86 0xbc61d287d714be 0xbc42f3848f0135 0x2772178c1850e12) (w 0x1c0c3d1470981be 0xa2438489e916ba 0x27a2144c2f113da 0x6144ee80df074a)) (q (w 0x1c26007897c85e3 0x27144d4807b189d 0x18b42308219101e 0x42b401d81370eaa) (w 0x196457c8a592146 0xbc4144879b091e 0x13443ec87c9030a 0x1dac6ee82e915b6))))))) (q (q (q (q (q (q (w 0x1dd42df81050fca 0x28823aac16517ce 0x2d8430b848716a6 0x25fc67a905d11ae) (w 0x37c06a8e7f1316 0x1e6c1cd875505c2 0x1f640c282f10512 0x2b6c26b84d117ce)) (q (w 0x15dc00c40d585d2 0xd642628b871f6a 0x2ce426880d50f6e 0x34745f38adb0fb2) (w 0x3ed206ac48f05d2 0xf9452a42e186b2 0x34d41918cde8eab 0x4943ff801b0952))) (q (q (w 0x164c1aa87d90b7e 0x15d41ac82e10cae 0x244c5e58fad0dda 0x1d545c38a8f0b3e) (w 0x614144880509e6 0x1e3458e42e181aa 0x121c06f82571626 0xe6c54783a5015e)) (q (w 0x3540c282f10512 0x492057c2e102ca 0x161c67a8f4f19ba 0x7443aa87750b6a) (w 0x2bc7098f0707ca 0x1d4c5db40af81aa 0x18842e580d591c6 0x113c3d084bb092e)))) (q (q (q (w 0x212c74041d186c6 0x2f745208ae484af 0xdbc52f8fd516e6 0x2a6a144c3c31f9e) (w 0xa261448ed1023a 0x9144b18ad519dd 0x9345b28a411d3e 0x8a445489cf1782)) (q (w 0x9363da831f06de 0x8a6114814d12c5 0xdbc3d78be5076d 0x124451b829c85c3) (w 0x1fac71f868f0c66 0x252c4c588a511da 0x25fc5b089811696 0x20b43c787810f7a))) (q (q (w 0xbc625e88f907fe 0x1c1431984911741 0x59444c82f112da 0xe5c65388ab0466) (w 0xdbc1cd83f907fe 0x2d844c588a511da 0x26045a5890512fe 0x1e04416878f0f7a)) (q (w 0x178c30a42f18f96 0x35844868ac50a3a 0x21fc38284490df6 0x2a541788bd31306) (w 0x1a844f289d90316 0x27844c08b4b120a 0x25fc5b087cb04aa 0x20b43c787810f7a))))) (q (q (q (q (w 0x25cc7ed42f193ae 0x169410783558622 0x5943938921135e 0x22cc36f84390aae) (w 0x184c22186fb13be 0x2f4c43f86110c16 0x276417889c90822 0x23b4350836f13ca)) (q (w 0x26045a589051316 0x272c3e5825513c2 0x1ef44bf8b6112ee 0x275c416878f0f02) (w 0x12640ef866e85e3 0xc4c70a89df0c2e 0x2d8417884531b86 0x1ef44c5897f11da))) (q (q (w 0x1e044eb882d0f1e 0x2f7c36542f18f96 0x3b94026832b07f2 0x272c79b89af03de) (w 0x411c1e1827d05e6 0x273c12a82f10d7a 0x18ca026c9d7105a 0x262c476832d0922)) (q (w 0x25fc5b089811696 0x12f447c42f187fe 0xa7414b8a3704c6 0x594345833505e2) (w 0x2a541cb8ca70466 0x27641fc84111392 0x22943e5836f13ca 0x26045a5894b1316)))) (q (q (q (w 0xbce76f835485e3 0x277c4e4859f152a 0x24a466682a30c16 0x12540ef84491ac2) (w 0x20b44f289d90936 0x275c34489771396 0x258a151c78f0f96 0xb4c1038df51ad2)) (q (w 0x33341078fb68627 0x2724308860b13be 0x1f2c4ec85a30626 0x182c4aa8a8c8627) (w 0x3f3a1aac7cb03f6 0xb4c61089630902 0xf0c65483551392 0xc4c4d7833902ca))) (q (q (w 0x1a2438282a30656 0x272c17885d51306 0x23b46ad8b6112ee 0x1ef44c5898112fe) (w 0x134c4f090870cf2 0x1e3c4f289cf13b2 0x1e041b789d7105a 0x1344f189eb0f96)) (q (w 0x13606f89ed13d6 0x8a2151c4d3210d 0x8a61e185e11952 0xdbc1518255208e) (w 0x8a61b7822885e3 0x1344ee872717d9 0xc4c2d88e8c8627 0x27a2189c04d13ba)))))) (q (q (q (q (q (w 0xd5623990370196 0x185c3168ce313b9 0xeac4f490470b9e 0x110c1e483c70752) (w 0x11c44e5847313da 0x1b2a1d5c35513d6 0xf26843827d1fca 0x3f944b1808b18a5)) (q (w 0x310c4f143e5939e 0x97c1d8827d0bba 0x16c41e48e8d07ca 0x2f1c2f189dd0f6a) (w 0xeac4f089cf08d2 0x188c59d89a312b2 0x11c44e5809713be 0xd544f588250886))) (q (q (w 0xeae23989ed0f1e 0x188c1d590470b9d 0x110c4f4809713be 0x11c44e5847313da) (w 0xd5681b835513d6 0xd521d5c5e313d1 0x185c752435589a6 0x173c1c987b50b62)) (q (w 0x1341518a9513ba 0x104420589c906de 0x1e0422187f107f2 0x20141aa89d71066) (w 0x1a8415143c98f96 0x13454889dc87cb 0x104420589c908d3 0x132248c80513ae)))) (q (q (q (w 0x66c302833d1412 0x22f436d81e503f6 0x150c2f989650cba 0x12445f58983092a) (w 0x208c39083c90be2 0x21545a58a990e46 0x1ef44c5898111da 0x276435083e50b9e)) (q (w 0x20cc3c0844313ca 0x1f2c402835513ae 0x31840b2419b8f1e 0x385418782291836) (w 0x27244b889dd152a 0x103c4528b61009a 0x130c1fc841107fe 0x21fc2b3898b12fe))) (q (q (w 0x27642e78a990f7a 0x20cc3c087b913ca 0x1e3c3e5880513ae 0xbc44ee422993c6) (w 0xd6c4d742f1809a 0xdf42cf80d70e92 0x1b6c48890470b06 0x22b433f868113be)) (q (w 0x1c0c2a189650cb6 0x2e4c76b8d831a22 0x23a45b08b4b10d2 0x1c9424a88e311ca) (w 0x27641608309062a 0x1f2c419878113ca 0x35e38f840b0d7a 0x1c0c3408ef513c1))))) (q (q (q (q (w 0x6341f342c18466 0xb0476b8c911336 0x1e041b282cb0fd2 0x65a0c6c40b1066) (w 0x3b5c6c181db0d02 0x26844768b4b092e 0x159c4b38b931352 0x27940c689711162)) (q (w 0x278c3e588330f02 0x277a0c6c4c10816 0x2e4c30b865f0cde 0x32444c881df16c2) (w 0x20cc3c082c11dae 0x18520edc40b0f96 0x23b45b484970cc6 0x24dc5c989a91342))) (q (q (w 0x22c428d851d0ace 0x6340ed82cb12e2 0x278c3e5878113ca 0x20cc26080d70816) (w 0x25340788c14831b 0xccc16f899702ca 0x1b6a078c4951046 0x3b5c68885430ace)) (q (w 0x2d845a58b691726 0x133407888e311ca 0x1e044f289d90b8a 0x1c7c20587cb1066) (w 0x184c3678b9281e3 0x238c7c38b610c16 0x20cc3c0874103ca 0x3c216fc40b0f96)))) (q (q (q (w 0xdfc1be8765020a 0x272c60482df03b6 0x35c0c682d710c6 0x278c3c089e5139e) (w 0x8a417884c10816 0x27641aa89d7100a 0x6ba06bc19b0886 0x3f6c24585ff07d2)) (q (w 0x242c3a48577064a 0x26bc21e85a50142 0x275c0db81ef1a0e 0x167c17940f183be) (w 0x4144e480f11396 0x198c1be819713be 0xcac0ef87030582 0x125424b8ed71b06))) (q (q (w 0x26a44d088ed1696 0x102c26080d7101a 0x278c11486bd05e2 0x1e043f284430336) (w 0x20141aa89d71066 0x136a06bc78f0f96 0x3d6c7668a6909ee 0x134c4e7904704fa)) (q (w 0x35c4f6847d0546 0x20cc3c08ff481e3 0x16469680cc831b 0x169404f8cd701d6) (w 0x7bc19589df135e 0x2fac24a81df18b6 0x1e043de898b11da 0x272c0c689c91066)))))))) (q (q (q (q (q (q (w 0x16465e81b4832f 0x169410a8cd701d6 0x37f202cc9c9013e 0x3be454a83110da6) (w 0x178c61089dd0752 0x27244d7805913be 0xdbc1fc89cb031a 0x278c3c881970816)) (q (w 0x120c4e78c0b01e2 0x35c4f687af090a 0x1661aa89d70886 0x120c4e783c31841) (w 0x162075c36f1392 0x59474789af0552 0x6340cb840b01d6 0x1e443de898b11da))) (q (q (w 0x20cc3c0844313c6 0x11f4241835513ae 0x12144e589cf1816 0x16607880d713da) (w 0xe5c36b85a30321 0x59474789af152a 0x272407583f911da 0x1ef40c681971316)) (q (w 0x275c41987810886 0x12144e5848306aa 0x1cac07889cf1816 0x1641b780d713da) (w 0x3f6c2ca8c9481d7 0x13dc27e8d470aa2 0x302c36b813f1486 0x1e4c4ee872b139e)))) (q (q (q (w 0x35c4f680eb027f 0x4fc0cb40eb80b2 0x3c402c80eb0816 0x27b424284831816) (w 0x275c22189cf01ae 0x43c3f4405986aa 0x22ec3df40d786c6 0x2bcc57884a71706)) (q (w 0xe244ee86e91ef6 0xa3c0578abb089e 0x592075c6e9070e 0x2a92075c0eb0352) (w 0x1ba407580f19c6a 0x1f1c3d483d481d7 0xa3c247813f8f7e 0x134c13241918dd2))) (q (q (w 0x6440758aef13ba 0x1bac46f87c68323 0x66e0c8819782ca 0x97401e80410b4d) (w 0x2f5c3ff8b7d1ece 0x5943758f7b07f2 0x2bba0edc19b0322 0x2f5455280eb0256)) (q (w 0x66c0ed819102ca 0x66e0c8816506be 0x24d20edc82f150d 0x3d6c63482b704ee) (w 0xac42fc82950ee2 0x1bac52488df16be 0x3b9c1fc812a8453 0x3ac577876b0ffe))))) (q (q (q (q (w 0x66c1148bd5154a 0x1bac3df819102ca 0x2aea075c19102ca 0x3ae075812b874a) (w 0x64605782251549 0x108a0cdce0b101d 0x3ed41388f5b1f72 0x2044028871f061e)) (q (w 0x32845fe8e47197e 0x1b1435f871916c2 0xb6482a88e311ca 0x292457a83f9092e) (w 0x2aec22782530f72 0x8a657887830322 0x39fc60f8f350ae5 0x1c0c3b587d9099a))) (q (q (w 0x200c84687ff15b6 0x2e1c0ef86170452 0x94c5788bcb1f5a 0xaac57e87b919d2) (w 0x2dea114c4d3154a 0x1d3c3a586bd0e3e 0xa8e04d8afc84e3 0xe62155c2bf02c9)) (q (w 0xd640b242b18852 0xb061a384b8857f 0x339a16bc37107ed 0x1ddc1c942df84c2) (w 0xbce375816485e3 0x3e5218acc230af1 0x1fca192cbfd199e 0x5921acc4170c22)))) (q (q (q (w 0x30f40b242bb8576 0x1fdc3b98d5286bf 0x174c16843878c96 0x4bc4ef42d18cf2) (w 0x1a9c3d6843a8713 0x110c23087651616 0x194c1c4839d0746 0x255c46782670f2a)) (q (w 0x1934323826e8713 0xf9e2698afe8793 0x16c47ce89b11bf9 0x2ec80c43e989f2) (w 0x1ffa1fbc1dd03b2 0x11bc3784423a182 0x352c03b902b1f7e 0x10f62b389708877))) (q (q (w 0x11be3b18cbf1a36 0x3ba024c049055d 0x433c5ac402b8056 0x3dec57940ef8f36) (w 0xe6c3cf8ce9055f 0xedc13a8b728917 0x12461e1836f165a 0xfc06083190171)) (q (w 0x30c7ed80b98142 0x1ebc1b783bf0782 0x137a24ac485139e 0x12666568d3b0e76) (w 0x258c656859109bd 0x12540a78149197a 0x81462d89af20e6 0x12564e781df03fa)))))) (q (q (q (q (q (w 0x26bc83f858f1375 0x258c81189c903f6 0x277c0ef814f0292 0x210c1df449b892a) (w 0x190c242849b053e 0x277c3d781df06de 0x166c5ab449b892a 0x18d431f8fdb0953)) (q (w 0xa2c1918321103e 0x1ebc1b783bf1e16 0x27a41e283ba8973 0x12e424180590516) (w 0x12e64e487af06de 0x2db41e282eb1b59 0x164219809f13d2 0x12f63d7836f1816))) (q (q (w 0x3cf42d28c790031 0x326416a82d702fe 0x18c1408b7316ee 0x12e425e83bf00ba) (w 0x27244e787af06de 0xc74301889482ff 0x6b45a88ad3058a 0x5406e859b007e)) (q (w 0x2b4c79940dd952a 0x36dc06e80e30142 0xc76030805b01bb 0x26bc0bf89c9139e) (w 0x7944028a5b03de 0x12544ef849b1396 0x10cc68544b983be 0x38e2d280e2897b)))) (q (q (q (w 0x274260c6d112c5 0x365c5b940e381c6 0x130404e8035072e 0x273c4ef836f01c6) (w 0x32640628fda81c7 0x18ec44a80c58fba 0x2252052cd09014a 0x3f428280c50b02)) (q (w 0x38c2bd80a512c6 0x5fc25c8cbd097a 0x296c4ef89cf03be 0x7944e48495100a) (w 0x126c4e581ef135e 0x258c07e82d6814b 0x12f459b82f105aa 0xb8457b849104ea))) (q (q (w 0x27243d78cbd17ca 0x91468f40c58786 0x2041db8c0b069a 0x2941e180c504f6) (w 0x272c0f281ef135e 0x1ebc0ef836f0936 0x30459440a5939e 0x190c24281dd053e)) (q (w 0xe6c2b889ef1112 0x1ebc40281df06de 0x31605281f703d6 0x18d431f84a90e6d) (w 0x120c1908323103e 0xdbc437828b1e16 0x120c0ef803e81c7 0x7ac5098c0b013e))))) (q (q (q (w 0x77c0718b251366 0xdbc062886f1366 0x3cca01fc0a503d6 0x10cc04f81b10312) (w 0x21bc5098c0b08fa 0x372071c01506de 0x38c1df805d00c6 0x21bc4d98a13007e)) (q (w 0x7ac3d781df06de 0x287a01fc0c5014a 0x2f9413d83bd022e 0x2e7c85783bb17c2) (w 0x31401f83c3053e 0x2940f587af06de 0x30c05c826e807f 0x288c2428fbb0782))) (w 0xfc5018a4d1382 0x80c0ff81df06de 0xfe05281f703d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,9408708773485896532020),(3,1013406683718885509),(5,3456776133339973017135667135255494038388785156),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,2576153253188748146221171624812585),(19,2596462902913688375564443291197465),(21,1365185175439756402694),(24,62871005538427247334113413),(28,125355601207437),(29,16979599447),(31,77077507326947715824648225),(34,8503915432530470034240835445575998605901210401311329686275106099351945234),(35,4685909879624235917343),(36,27041058674410566818938282057508791501346979520548),(38,76773873919478515162841112),(41,108203214755541699262603271),(42,262464748901864310168371920935),(43,13208413748962578186278),(44,860288142531305496),(54,7932847631706153353351),(59,139101174349986),(62,127557241979016),(63,19948751844240868136501252),(75,123708011634809),(76,1207024624592855044),(77,140202094542912),(82,77077507326900985707896856),(83,314474553190408538990710325280),(84,936861435589664925),(85,108313439240333),(87,139103321989175),(89,389300641935207681905832873525591345864708),(90,389300641935232441916208542080267184160785),(91,9408979006505968984116),(94,62870636662084321626095751),(95,4422080338314117699579800034803847),(97,77076658808251026444042385),(100,106115153993780),(101,1144053406526529657),(106,97021019962578341330427959),(107,93091752515156500069720089),(111,16979533911),(116,515044717463179285298995593348),(117,139104932773974),(119,316951037953259041289128026134),(120,1121523864926076982),(123,14020097521899533074492),(124,74357276821027540949966995),(128,1491011),(129,968374535534575763),(131,5152348602382944499068770406547508),(134,14942159953224739758086),(138,314474552821352054828417941533),(139,86321663205428),(141,10000425012),(142,86321663090740),(143,85771907293237),(144,8301904129063323426868),(145,10000310324),(146,702643465285042229),(148,14647012049144898576388),(149,136903559659584),(150,68177841807427),(153,14647012062339038109700),(157,1396163716931960851),(159,1121523863450353717),(160,1148541613997547677),(161,2596435660675377504125681800609821),(162,2596448046424512667956884820893718),(173,117659959279767),(174,126035239624311244400599060),(177,13208413752811003355174),(178,1376296),(184,13758783636),(188,9113547359708362563741),(190,8080498149338322731155),(192,63475505413779753958277267),(193,17047003262),(194,1843415),(195,981889732597473426),(198,309521584181288422752305537053),(200,1139534415145738326),(203,16710533160),(205,21270224100671354094183299529998286870),(209,96718788507646094452449305),(210,96718788228420168440864793),(212,16711950505),(213,42373645461717139747662525823989194804),(222,693265463762203131503955836936),(226,8458081755155720452243351612596265),(228,1876183),(229,59156893094199304132117123171017236486),(232,2596462892333927224449057102757908),(237,96718751479049958212427805),(241,386578382959305066761281567924922548912145),(246,981897982156251301),(256,77078097870501145153880262),(262,38388006706510022328950809),(265,58337681405931764137042065),(271,74961333834901890245099640),(272,139101979811997),(273,316938946591980944358736388121),(274,139103321989303),(275,118210789040263),(276,9335065928873150455894),(277,16980418723),(279,9076766447803705073727),(280,1148541614467293329),(282,89464532510094128935411720),(288,11363716802699946532884),(289,6936696433976565342260),(290,95119098552372),(293,92919806599220),(294,626462646430432776192820412440),(295,631423775873361286408464285858),(296,6936777507566152359988),(297,117656402206806),(298,127008962437172),(299,2804215883863232135172),(300,1026915284316102788),(301,11363757328497979400217),(302,1026915284114505781),(306,8412152194057900466201),(311,1008926177124515936),(312,39216445052646161938814514609758568510),(313,1044958821762605192),(323,819750800968704134),(324,614075690214249837972197146676),(325,1035923583082487942),(326,1035927981732978822),(329,15503966423),(330,139099899183156),(337,117656200593472),(338,262462633466165444101101944862),(340,102266460979345),(341,8560118009300698333224),(343,136903559790678),(344,7121271964953813876788),(345,7646785371613968966628890531782697),(349,8560118003803140194344),(351,12953460776),(352,869298094524981408),(353,1806001728584532012),(357,11363757363134139375652),(358,314474552489432272435614572573),(359,115457138711704185628008527),(360,7261909806448783873882737955119110),(361,100615985537171),(362,102266259734690),(364,35559303350997453409726818239994363936),(367,2596309380212900475774468698144790),(369,940927521831035346569444827156),(370,69288544868722721246115820953237954577),(371,1143985230362370113),(372,139101174472756),(375,940873120095352198417036828732),(377,16712015912),(381,1135037413527748797),(382,130302598029444),(384,4686031507602916499503),(387,38388007003775639509983263),(390,70622499146272975151635090492348579887),(392,1679508),(393,9371810781186341896216),(394,8783305931916382960170389622661161),(395,77077101642720226835669124),(397,105016045478050),(398,347125402508820781895414332806011825479732),(399,9076626847213594787892),(402,15385530382119017570357),(403,72240992360238507778736264),(407,14610298719827592028177),(408,2596462899286320620911296036208657),(410,114852675792889672658165829),(411,96718788228420167769726993),(413,117661770915865),(418,8228216244057733849112),(424,1148531715977003167),(426,106115691372568),(428,114852675792881974801506333),(431,869295894293446696),(437,36876517584271886373928979),(438,14646976032994075500562),(439,12282388532),(440,12550823988),(441,12013690932),(444,32038674262801896899411984),(445,3164365419753325190078576009142301),(446,1387141674136010772),(451,1148545463832207567),(452,69124987785079060706895622349951148063),(453,103916265185332),(454,101715899752500),(455,103914923008052),(456,846777896962129972),(457,846777896961998900),(458,828760198978109492),(459,846774597487591476),(460,846777896022474804),(462,1396149973036613654),(463,113945981437170503245029414),(466,2040001),(467,21103725755664602793293956060455157782),(469,136345952116760),(474,855785096552431766),(478,828757449729155124),(480,77077101530108795473338518),(481,101717107875892),(482,136901614297140),(484,8265145765949974241376),(486,106115288604724),(487,136902151184436),(488,314474553264073912597447180310),(490,864792845495894069),(491,1116998273120780341),(492,1116994424628641845),(494,1116998273120665653),(495,945824577910353848917839061054),(496,2576153252886442737705284366835737),(498,66527500754968),(499,15033204832),(500,1139532765945454754),(501,15369609392),(502,1148557008301383732),(503,1144052860663316669),(504,2596462902913688551228468929945641),(505,8560329705974398378119),(506,11602063193991935350354824634216382410221104119837),(507,41210571034729980558852987841370161272),(514,114852675792886372512522269),(518,2150098845719558013830939430526982),(524,9408839382824301903924),(525,106115557187636),(526,869298643609600157),(527,1032480683002407260324758986772),(528,103916399468596),(529,1139547058992545912),(530,77078356178969067452121245),(531,106115557072948),(532,106115556941876),(533,1139536064412590180),(534,9334921797192467628192),(535,63477898218318878034925729630801870886),(537,103915459944500),(538,139100905906228),(539,139100905775156),(540,8523251546600273862791),(541,5132058767859177126511032730534050),(542,4095636603756207259692),(544,1135011021691519029),(546,316950433342644675346402902038),(562,138555176222816),(563,311992928758686608703401328670),(564,76773873919498308653842456),(565,869299742987010207),(566,1148524020670759074),(567,519972726879245109905111448727969100841004),(570,7121303503895436451997),(575,1139516819469754525),(579,963870386418819095),(580,77078356052838589326934068),(581,117655730831415),(584,74355948520328650103693364),(588,42372854482409452162593620318225571973),(590,118209781334044),(591,743183008891191348),(592,76775497453693313842929849),(595,31133566376633007601950745),(605,2596440602764017399259205999001622),(606,6383294111765480218676),(607,17614360255194815450199064448174727207),(608,86320656449560),(610,887298196832829572),(611,896305396087570564),(612,950348591616016516),(613,15100780689),(615,178125984538628),(617,229),(618,13245293703768039637030),(621,123159664599064),(622,8449613206687204286623),(624,7231853341407437701252),(628,127008023117960),(630,1468220762757849094),(631,8301899612812734611484),(634,138552827412601),(639,999917328669073543),(640,9335160511064878801074),(641,1035945575865442438),(642,8301958157414907936913),(643,609137834401373061459521863817),(644,13154541620),(645,13208422760010325221414),(655,15053020595190753755202),(656,34897343598911519742936420233286181957614268956716),(657,923326993851793540),(659,13872528070710259417189),(660,932334193106534532),(662,17114603739),(663,986377388634980484),(664,1032478869355459468289835966483),(665,4259616578595242566997593294432965046781181983),(667,2150175606465101724096830399414301),(668,68009198625294443101831325),(669,8377402724799867251619418779992086),(671,9408852910117939150934),(675,15385052987364376748073),(676,1044961022799651021),(677,139104864624664),(681,138554371768461),(682,107598678058756990325628973),(684,37782510824075525559132180),(685,14093884498194371059791),(689,7424248318090267637324368723689510),(690,38388006895661207953580057),(693,8781695134059420057773),(694,17047486590),(695,8560329701575210754183),(696,702640711069343769),(697,1139537163924217958),(698,129757473153193),(701,131402243891334),(706,16979435581),(709,1044962121035686024),(712,5172527005074839474195088094044212),(713,14161658060),(715,7563885733583007129735),(720,1144036915261579422),(727,314474552489441279634735104029),(732,8523395679379462021252),(733,138546787590231),(736,1144031961552986137),(743,4686036011203080994878),(745,13208332683068297371689),(748,122060220711062),(751,7647018130938571280943393435738153),(757,136904097587362),(758,38690312250158638896160815),(762,1148524020670759033),(763,309054983652805452205241936930002121487032315684306962),(765,628947897159989211547749826710),(768,13171921091074848120885),(772,127557980160135),(775,9150242659781671919641),(780,21103644608692608973194863281422131204),(781,9408947481309248503967),(783,96718677692073663508422681),(784,2596462901098639416655118619377684),(796,38388006850631808950984729),(808,126035239624308496091488276),(809,1139533865389334624),(827,936844939492425863),(829,7896030709700805820502),(830,2576175539736011340463570250334263),(833,118209782235295),(836,7748672788608087753610719203393583),(837,107598678058758090038738980),(838,11437373174605322534943),(840,21270224085808818997920896526623907860),(841,702644564997996597),(842,1144052858850648185),(843,2596440602764017376740107142537238),(844,59488125434957518210115935308151054406),(845,257522057164172480027539349524),(846,945841693789429813),(847,11363757335096324431892),(849,7748766872353378630340674108923951),(853,108202919607636518030991401),(854,869296436532379672),(855,93091900341310668878880793),(858,1071984270166769830),(859,5829873724570430832665),(860,13208364209366676987945),(867,122060220588179),(868,11363649242107862130708),(870,136353804124257),(872,1286291),(873,1794196),(874,38388006895661207014055961),(878,11437512784544503603207),(880,17114800357),(881,9076694405056833142919),(883,1044961022732157064),(887,1108012517094482124),(891,7181353014),(893,14905541226988472623148),(894,77078245480485827162505378),(895,108203214755541699262930991),(896,13872528070709319868471),(900,100066162565253),(901,12349120564),(903,115457138711701986201788447),(909,100063679012918),(910,1135037413527748780),(915,81922609283096),(916,1648386740299874350),(918,7896071240446439505981),(923,981897982155931678),(926,1144045712428351662),(927,8523364137141049639047),(929,107603142224867123278454820),(930,2576116100176383390432318338572308),(939,140203236532443),(941,140203706245335),(944,138555177050236),(948,1108007568822427783),(966,31133566345106709893292054),(978,1112490274037334068),(992,136905708314808),(993,15503843504),(999,140203303493808),(1002,9224385467181551575197),(1005,886400735498763035597200941135),(1008,74356022284786945529905204),(1009,1144052860663316666),(1011,2576165629565424313787410708422678),(1012,93091752515155400356765716),(1018,1116979029250982008),(1020,15975452355225274540057),(1027,2596462902913688551228468728619046),(1032,14093889002892771967038),(1033,11437553318590417379350),(1039,140203706269886),(1040,115457138711705833821421599),(1041,7708107969703015867665382482886701),(1052,139102583545977),(1053,1751936540138848260),(1054,11437553313091718209561),(1055,1769950938648330244),(1056,1787965337157812228),(1058,1751958533056086060),(1059,1823994134176776196),(1060,3318039),(1062,1605811),(1065,3514653),(1066,3547445),(1067,1044949475578585250),(1068,1769972931565568044),(1069,871548476862227120910103732241),(1072,3318029),(1073,860288145685758111),(1074,14905469169393964777511),(1075,136354073288824),(1076,3481873),(1078,316951038063939501882960240665),(1080,262470492037476332793191841836),(1083,3449113),(1084,1139548158772584500),(1085,3514649),(1086,3547417),(1087,21104030033899525819814915468903825468),(1090,3318043),(1091,96718788228421267012952081),(1093,3547421),(1094,3383583),(1095,3514655),(1096,3547423),(1097,2596405940442917323033768846565384),(1101,93998705134287252797775901),(1104,2596440602763943589762162969780246),(1105,3481897),(1106,3547433),(1107,15385156547615750807578),(1109,1783483730447679532),(1110,14499618272979467206722),(1111,1819512527466643500),(1112,1842030525603495980),(1113,14942340130748496445506),(1114,123707272642614),(1119,126035018123768025208995866),(1121,138003139313814),(1122,3456780220052196516919280683034774613589639172),(1125,140202833338513),(1126,14631444613),(1128,3137847),(1131,3547447),(1132,126035018231867610875183154),(1133,4990044756993082439695455248072838),(1134,1008911878305341565),(1135,136901614182452),(1136,1148544913673478303),(1142,3547457),(1143,1148557009710989474),(1145,140202431144086),(1146,89464348038143194538647559),(1147,11400231966485950660616),(1150,3252551),(1151,3318087),(1153,287228385538451353318900047892),(1154,940873120095352198417305051181),(1155,14610298737421724516418),(1159,32039854998555396720312336),(1161,15101075613),(1162,106115288719412),(1164,2810177),(1165,123709488029855),(1167,3514711),(1168,96718788498638893922623505),(1169,93695551328666361425813529),(1170,138553498501241),(1172,14093884498194371297374),(1174,1134987379439861884),(1175,1143994578694602878),(1176,2150190453584401461496005454520324),(1177,77078282130749906077515828),(1178,963850593599782998),(1180,9408947493956987871391),(1182,819735405523927094),(1183,1040449724644516002),(1185,3514721),(1186,1035908187637710950),(1189,3416421),(1191,3481957),(1192,2924825),(1193,123159664599126),(1194,11806488233050628382752),(1197,3481959),(1200,7708078258839841491549495354630173),(1201,80273342496792),(1204,1008886589873487968),(1207,14499438108649850052614),(1208,4095636594410358423596),(1209,1013430326641557663),(1210,124826092412252981700476978),(1211,14093884498192089227295),(1212,74355727132364972410175540),(1213,38388006850631808615440409),(1217,314474553374993101358751350844),(1218,96718751605150746973282329),(1222,114362363994247),(1223,314473344264642967556124311583),(1225,7674624745370176069774),(1226,2596448046424512667958534423838752),(1228,129359785628248726321930260),(1230,3137893),(1231,9408974512256620175567),(1234,5172445301032246639096944953270324),(1235,2393557084698662332589892580884502),(1238,7932987261437885997188),(1241,711647910324084761),(1242,14020097521897922011165),(1245,1148541613997547665),(1246,10872848518),(1249,7932969247590541836447),(1251,9334921797192064974900),(1261,1134992872366907445),(1267,55617340012335922936791142),(1272,38690090808141321588875284),(1273,6490928195455880534204174505009200),(1274,97021019962582740987789374),(1275,963856087936049173),(1278,11437661434119002185778),(1279,38388006895662307666550809),(1284,93091014645392451370721300),(1288,37783433390982034291671069),(1291,138546787590241),(1295,711649014467035166),(1300,11363649248705133256724),(1304,4686036011203080773682),(1306,2596448046424069770453782051946525),(1307,178125984538633),(1308,314473343821745462803484106781),(1310,2596448045819606860650316225044509),(1312,846777896961876020),(1313,130857387614374),(1314,68915560921586090655162420),(1315,292184982837694851586086641686),(1317,940942028977764200924332826669),(1319,631419242253896213419093295156),(1320,833201118925619224),(1321,314474553264218049226603929629),(1323,1135024762164027417),(1324,1117012568181407864),(1325,567521726259494936),(1326,828760199246544948),(1328,1010196854899879905402200621122),(1332,140203236532400),(1336,1035953266741813289),(1342,1121500773102043188),(1346,316950433490380760820528521248),(1348,1468287283748200454),(1349,8301967182756440096913),(1351,15101075615),(1352,14429691956),(1354,10537312308),(1355,26125523844275107789719531484160421034704033202193),(1356,4686036011203483729982),(1358,140202162446495),(1360,1148553159608033439),(1366,1013423726350557329),(1367,2596462903820825655790716823265305),(1372,76775866172376164510892084),(1383,38388007003766291043885087),(1385,1148541615004549255),(1387,17114833069),(1388,68177841971287),(1390,15101288607),(1391,93696104744499372399779865),(1392,9150242661430939549736),(1394,1116972980930379896),(1395,76473819401112416920371362),(1396,792374717153412948367394447385),(1398,549700692145365843257385468049),(1403,9076653869361651695668),(1410,3984960646211910934569),(1415,1148553159608090783),(1420,2596462902913688551228471345864751),(1426,9408695262138332397718),(1427,56825417196149820548546612),(1434,96718788228420168440864797),(1435,6936804526965497307188),(1437,115457138711705835902058558),(1438,115457138711705834291126303),(1439,6383316631413488566420),(1440,140202162667727),(1441,3383639),(1442,3383607),(1443,1013416025473138712),(1444,14093884498192760234015),(1445,3416445),(1446,2576175535806817837663254319800352),(1447,16980566204),(1449,7748648030109607269857580032450582),(1450,2056340),(1452,11437512784544503603222),(1453,105561237151808),(1456,3383679),(1457,8523220018653901873302),(1458,846777897297674292),(1462,1121499673590530100),(1463,11363757328498918924313),(1464,11363568183911840456729),(1465,851275997957562420),(1466,16980566252),(1468,108203214782563847118823494),(1470,17114833084),(1471,9150310206077084893214),(1472,869295894763405364),(1473,2039992),(1474,96718788228420167501291537),(1475,1843422),(1477,1148524020133707828),(1478,314474552489432272435614580767),(1479,40878304570894211339735576678628859967),(1480,7932928714642998607924),(1481,115457101795697489711996990),(1482,9408879931163128643743),(1483,9150553421901131186296),(1484,9408965512753074151583),(1486,846777894210412596),(1489,833201119059836952),(1490,2596435651003860257737006890909728),(1491,97021019962581091720347710),(1492,127008023134358),(1493,475424894619898524779206213655),(1494,828760199582089268),(1495,1720525),(1496,7010591510958125006983),(1497,11363433064927097757716),(1500,623979815286658157105034461236),(1501,2596462901705020940973984493043744),(1502,93696104915636158239940630),(1503,8486529217774857560160),(1504,1139514621251829812),(1505,2629943),(1506,1112492474402766900),(1508,9298230997419579277484),(1509,1843360),(1510,7564011842069356322970),(1511,11363739315200122454036),(1512,139104999669869),(1513,38388007003775639375847484),(1514,16711606441),(1516,4685909879623765975069),(1517,16711614647),(1518,846777895552704564),(1519,103366442246196),(1521,968383332164452484),(1523,139104999710772),(1524,16980590653),(1525,2596448046424512667958534558154784),(1526,1761428),(1527,13134545706772720951337),(1528,16979828788),(1529,9187347847899782553652),(1530,139654620700759),(1531,2150190453584585897409895756611588),(1532,127557107761288),(1533,105015844151461),(1534,3416373),(1536,886458763716739102561779728391),(1537,1108003719927292039),(1538,13758603411),(1539,923326994590113926),(1540,4686035998006323879967),(1541,1148522920622260386),(1542,38388006850631809420746777),(1543,8449437545956878884916),(1544,17114800360),(1545,14094147636),(1547,127008023117957),(1548,3449209),(1550,702630265440608280),(1551,38690090871218107872747588),(1552,6789203555527171481652),(1553,3383655),(1554,869298643609600052),(1555,115457138711701986202050622),(1556,17046683745),(1557,17114800312),(1559,1144045712428294318),(1560,9298230997419579539653),(1561,81922609283100),(1562,8523251547150365376647),(1564,93696437024583479221018649),(1565,968375085894385718),(1567,140204511649982),(1570,126035239624308495621701677),(1571,4624854908890749959165362425724980),(1572,1121498015665127448),(1573,11437553318590417354790),(1576,126458199482487),(1578,76473782525626025237815458),(1579,127558718603428),(1580,15570935944),(1581,86867928686625),(1582,1032473428561901739074327486470),(1583,8449437548707335872564),(1585,11806488217657465503775),(1586,9298194966416557285481),(1587,8449437545957482864692),(1589,84672462872628),(1590,136354877857879),(1591,11363716799950899028004),(1592,16979959860),(1593,869295344269393972),(1594,96718788507646094117044256),(1597,7121271971551219277981),(1598,1139516820946182196),(1599,89464348029142593159110694),(1601,14429495348),(1602,1148544913673560226),(1603,855785096552194183),(1604,11437553313092724842521),(1605,38388006895662307465281567),(1606,8301904129064732737693),(1608,2596457951153752788629761435336736),(1610,130857454665901),(1611,9298230997419579539660),(1613,93696436884977388666396697),(1614,77075551877505264414498868),(1615,631425288912419899384035377314),(1616,124826313813702166018711574),(1617,549708248595942827329437540497),(1618,945865334027501620),(1620,100616656429108),(1621,314474553374754377039704432662),(1622,140202430685341),(1625,1108013067185807526),(1626,1112492474402897972),(1627,8523251547150365147188),(1628,9408979010354259681332),(1629,1365185175439622160390),(1630,671110015247155224),(1631,14093889002891697963059),(1632,96718788498638895331934237),(1633,77075441242078467832651828),(1634,139103723774005),(1635,139100570230836),(1636,5132058754258650952854116704108597),(1637,62870046294216368882516103),(1638,519972726879294638992658886025393591558188),(1639,1720341),(1640,113945944534689999508381741),(1641,345768760503969510758868172816940760735764),(1642,846764701547470995),(1644,7084410015748688412725),(1645,1126035161940942995),(1648,8080520668986331078804),(1649,135254830145686),(1650,174245675812417329786539773494813264371753),(1652,136353804632183),(1653,14430011540),(1654,96718788498638894392385561),(1656,16711606324),(1657,138553766912117),(1659,130857454641328),(1660,864777999537676313),(1661,117658684211351),(1662,963857191810539654),(1663,881482829618542753614930550825),(1664,1013418780964036744),(1665,2150128559605231334346751075393563),(1666,115758484614792717451845673),(1667,1144019871287582878),(1668,117658348609669),(1671,107901352330105554903859260),(1673,9076816020391130185906),(1674,101166008926236),(1675,118210789040275),(1676,9150553435095270719608),(1677,115457138711704186097508407),(1678,1204276),(1680,1148524020133584948),(1681,9076694401758298259591),(1682,314470321470415540720478142508),(1683,127558449922184),(1684,609124836751513567388557918260),(1685,115457138711705833821364255),(1688,9334921797191058325556),(1689,15101173920),(1690,1139516821281816738),(1700,1139536612759666850),(1701,16980123821),(1702,125733008178428534619750462),(1703,9408911461310067622054),(1704,314474553374930038865783070751),(1706,130857253478576),(1709,8458079279276121550873565743300653),(1710,127558852305022),(1712,2576128491667288936085707345477676),(1714,9408956494009484279928),(1717,115457138711704184554004511),(1720,4259616578594857141790073091914923799635935276),(1721,89070240841860),(1725,6936718953624775065733),(1726,14905446628855839596585),(1728,5131766578948289617982846881046548),(1729,114852638899398225093468220),(1731,9408947493955041632418),(1732,2576153248049226785699225850290196),(1733,3456759802610970293228846808983953707041439748),(1734,2576128490155799620174094440783916),(1735,6494006103054195196039),(1736,15100272673),(1737,9408947485158948569250),(1738,1148553160883159219),(1739,8301823051074750234764),(1740,115457138711705835902189630),(1741,127008693616775),(1742,9297978754048064987190),(1743,2596435651003860257738106603831316),(1744,9298194926832661831741),(1746,17114603727),(1748,287228385649131817761157406740),(1754,1607818055877165076),(1756,9371914363979785339006),(1757,4259926916280068527172523943010285430474522660),(1758,285858029665093445140570692476059773077381537992261676),(1759,9408956492909435781240),(1762,1761301),(1763,1139531116677685405),(1764,127557309071495),(1765,11437512784544503373843),(1766,106115355779234),(1769,1148557008100319422),(1773,1026918033095172228),(1775,17114521807),(1776,886400735277397602011667947561),(1777,15503909014),(1779,9150589481488032718968),(1780,1117010917370093688),(1782,981897982156210240),(1783,316951037510577737357691641897),(1784,950363987329343654),(1785,140204712845519),(1786,7674638256169058181253),(1788,6383334645262242160775),(1790,981902929958592674),(1791,9932816408),(1792,93696104730988573316341785),(1793,122060220391559),(1795,1044962121102794887),(1800,9408965508355497582782),(1801,1876131),(1802,115457138711704186634248239),(1806,9076766473646994022559),(1807,96718788228421268288020505),(1809,127008492937426),(1811,17614319630945720700304928369056727044),(1812,2804215876716876439558),(1814,84625951183758698876117000),(1815,1396146124343336982),(1816,314473344264642967556124303385),(1819,11437841578103627202598),(1820,1148545463832150192),(1821,107598678076773038438522948),(1825,269902968640626434001976442908),(1828,140203236507838),(1829,389329884951174371177438968872876080545810),(1830,136892821864472),(1831,108203214755541699463929863),(1832,2596462902611752244225042985443366),(1833,4523294292652238978202860016558118),(1835,108312969494662),(1836,96718788498638895130607647),(1837,2150170653798176453410861072367660),(1838,1148555359436914878),(1839,89464348029139843910148101),(1842,7261909810680282510471119617310798),(1843,945824880326280696910983061566),(1845,93696104699460626340372505),(1846,1148557009711014095),(1847,108202698242201285109932073),(1851,869283245211238424),(1857,7010591510957521100935),(1860,8301971694054192439350),(1861,74961592138865116760277112),(1862,118211594346631),(1863,96718788228421267012968465),(1865,1148554258850832504),(1866,10330856742414945779720),(1867,1108003719927685279),(1870,127556637565063),(1871,15436906723),(1872,127557309087877),(1873,2596403464562838815329111993745430),(1875,936857587298787463),(1876,2040054),(1877,2040023),(1878,59489443499396471053103704625692139552),(1879,7932969247040450379935),(1881,115457138711705835902189662),(1883,127557107581101),(1884,7564011834922329342097),(1885,1148555360443285679),(1886,17114833101),(1887,7674633752569565028492),(1890,262463237855265752723526688774),(1892,1116998267214233625),(1896,9150409306713055330424),(1897,140202431144134),(1898,11437274089914821238809),(1899,114852675792889672121196597),(1900,981886983952621719),(1902,871548476862227120909902413841),(1903,123708950970527),(1905,1035950524204638342),(1907,16980590821),(1910,16711983288),(1916,135254360244374),(1918,107598678076772488547999780),(1920,9408974489714014150812),(1921,1761476),(1922,869299194305118383),(1925,1035925232349929606),(1926,129757943177392),(1927,2596462902913688546723769589620777),(1929,11363649245956488470569),(1930,8227964015537009361036),(1932,15101313184),(1935,1720453),(1936,314474552489265612859512143894),(1938,140202632265903),(1939,314474553190408538990576066592),(1940,1286277),(1941,9076622340864584368191),(1950,140202833731774),(1951,1148541614736162970),(1952,1013431975908991121),(1953,114852638899398225093468189),(1954,1040449725516660871),(1955,15348267596607023644776),(1956,648554082684100632),(1958,139104060186781),(1959,139104999710877),(1961,11363649242107862032389),(1963,14130777965446639697951),(1964,14093884498192558989367),(1966,1761413),(1967,1108007568553951367),(1970,1013431975841890449),(1971,1144041864137384101),(1972,1794244),(1974,1108003719927685270),(1975,59488916131983744046693912907222417414),(1976,2089209),(1977,2474746160557239841457292339200020),(1979,7932955736241568268438),(1980,93696104730988573517668377),(1981,2040039),(1983,609124836788429574634028155030),(1985,96718788372538105295929375),(1987,314474553190408538990575878175),(1989,981897982155915292),(1991,1144050657679908961),(1993,1108005919286091926),(1994,11363757332347545362452),(1995,314474553190408538988696821789),(1997,126035128804232467466305562),(1998,1761485),(1999,108205022599511867673821254),(2003,16711868585),(2005,1144037465621373086),(2006,2072781),(2007,131406069620886),(2009,15101313229),(2013,9408663734191356371094),(2014,38388006850631808145678353),(2015,869299743725289634),(2016,15503843494),(2019,8523251547150365376678),(2020,8818588628804915822788),(2024,8264965591174996852832),(2025,9408839394919600980130),(2027,59488916131983744046680402108340305926),(2028,1396180210076278806),(2029,119860593524760),(2031,21270224098195474827458447551658123296),(2032,32038895664264827327799312),(2034,968375087236694163),(2038,860288146021327007),(2040,2039991),(2043,119688342092259209330933804),(2047,9150598493085333971064),(2048,4259616578595100572799207846935554309153456159),(2052,93998705413544518783713342),(2054,1035937327917416615),(2055,115457138711701987074228275),(2057,172884213794315999365151217887529065201710),(2062,1144019320927789214),(2064,126456051982423),(2065,140202833338525),(2068,11363716799951167463444),(2070,1139548156356477085),(2072,123709756670111),(2073,9334921799391557992608),(2074,1139547607807819828),(2078,16980336828),(2079,62870636653088118829883534),(2086,15200572009439448866836),(2087,86867257516055),(2089,21270224085808818997929907575645798420),(2090,316951036920110767672687640608),(2091,8264843959344669401113),(2092,139099899183261),(2094,15101190303),(2098,127557241798831),(2102,1029997548557217048855180664870),(2104,846786653983331404975054176263),(2105,85768417058849),(2106,13208945173718607781929),(2108,74961702787801061480702072),(2111,123709756276895),(2112,1117015860943970329),(2115,1035953266741813272),(2117,124809201172684),(2118,16980402364),(2120,307042075775556673538286297134),(2131,1117016415599001616),(2135,1107986675685154966),(2136,846764701413154949),(2143,123153423196184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304031ca4501c1 0xeb4785828b18ce 0x27408e814f06de 0x327424c40b99fa2) (w 0x2dcc12840c5823a 0xdbc05c80c51986 0x2e67e8811d149a 0x2e41e18491166d)) (q (w 0x27045118fd1090a 0x408c05cc7af1406 0x80c0f581f7007e 0x3160ef80a503fe) (w 0x3cfc39b863f1ec9 0x33f407e80ff0a0a 0x284c18e8d09143e 0x2e406289b30462))) (q (q (w 0x80c0f581f7007e 0x3160ef80a503fe 0x3142b888cb13dd 0x7ac0fb803f0172) (w 0x77c05281ff0406 0x2b4a052c8e1007f 0x20642198ed9179a 0x353c3b98c0b08fa)) (q (w 0x56403380690d76 0x77c395875719f6 0x1a6052803f0f5e 0x302c5b98b3f0731) (w 0x272a05cc3a90906 0x742828cf91e92 0x1ce440f86350c7e 0x293c05c8c4716e6)))) (q (q (q (w 0x1a400d80f501fa 0x9540ef848f06de 0x272a034c0a5007e 0x272205cc1f703ca) (w 0x1a4062c0b90d6e 0x1ce440f4069814a 0x16406ec24316e6 0x27a44b18a5b135e)) (q (w 0x77c0f581ef139e 0x18ec01f8f7b100a 0x31405c8155029a 0x37205cc0a500d2) (w 0x26cc08e84bd1816 0x2e44e58a13143e 0x18ec0a68155018a 0xfc0ef80a500d2))) (q (q (w 0x288c0f589de80d3 0x2e60a980a598b6 0x1644018859d04dd 0x39740d587df039e) (w 0x27408e8cad1e2a 0x80c4e08a4d1fa2 0x29424281df03fe 0x27a2018c03f00d2)) (q (w 0xfc7bd803109b6 0x27ba018c0690172 0x277a05cc1fd03e6 0xc406ed07320ae) (w 0x238406e403180d2 0x26ca034c03f018a 0x38601f88e10996 0xa0c5b990b10981))))) (q (q (q (q (w 0x1644d783bf050a 0x27a44e58a5b03de 0xdbc47080e1139e 0x3dec3d7880503be) (w 0x1a40c5803f0062 0x8144d289ae81c3 0x77c0c589df197a 0x47475c40e3814a)) (q (w 0x27c1378b2712d2 0x7fc10189c10186 0x8b46618b7301c6 0x10e45b18fbb0782) (w 0x1a407080a5090a 0xfc01881df06de 0xfe3d48ab88063 0x7ac247803108d1))) (q (q (w 0x2a442f38a2080d3 0x1a603489cb0187 0x120472b814f1761 0x308416985c30f4a) (w 0x62c1b78a951a2a 0x1344ee40e18ede 0x3860708068809b 0x127a071c05d1995)) (q (w 0x34541ca8979029e 0x1a40c5836f152a 0x80c4e0406981c2 0x8144ef40e1935e) (w 0xc6403140ff83fe 0xedc6108ca90182 0x303c1de809d10c6 0x363a0bfc11d00c7)))) (q (q (q (w 0x27c4b48b6d17f6 0x11ec08e811716e6 0xfc1dd831f10c6 0x293458387a914fa) (w 0x376c5b6418986de 0x317c04f8df91b1e 0x218c08e8cbd16e6 0x29f401f83bb063e)) (q (w 0x80c4e789e90f52 0xc40ef836f0312 0x38405280690316 0x1ea4031418981fe) (w 0x273c4f48cbd12c6 0x5fa031c18b06de 0x29345838fd10f52 0x53c0a480630406))) (q (q (w 0x29407f80e10312 0x18e03481df06de 0x276060809d1b2d 0x5fe04e8b831da1) (w 0x297a0c4c36f1841 0x5fe0bf81891706 0x62651581eb13d1 0x1a4031817f17b6)) (q (w 0x2e0c4f4417f83be 0x2f6c4e241ab80d2 0x1a40bf81ab03fe 0xfe54a803e82ff) (w 0x1a401881ff138a 0xfc4f441cf82fe 0x5fc0348031039e 0x41c01c80e2807f)))))) (q (q (q (q (q (w 0x16945ea87c10516 0xeec18f8b7316da 0xdbc7bd87a9215e 0x18c01881df091e) (w 0x332a01cc03f02fe 0x2bb46438fff0142 0x297c05d899310c6 0x28452c41078b4a)) (q (w 0x1dbc14587d51d7e 0xed454582890ed6 0x41c2d28af7196e 0xef45ee8ae4839f) (w 0x73c240886316e6 0xe45158a5f020e 0x5fc01f81ab03d6 0xe60ef806900c6))) (q (q (w 0xfe50581f713d1 0x28c0738bfb16c9 0x61c0eb86411f16 0x5c431814f002a) (w 0x40fa031c0bb08f6 0x1741dd8cb505d6 0xdbc031852501d2 0x5c431814f001a)) (q (w 0xbe407340638176 0x2ec2d2806305da 0x3740ef81f70ae2 0xe4062801710c6) (w 0x1a648d804c80c7 0x374018848f00c6 0xfa031c039018a 0x18e01c806317b6)))) (q (q (q (w 0x7dc051c5e71401 0x29f43da803f009a 0x123c0a7806315ee 0x18e01c80c50062) (w 0xdbc1478c3314b9 0x524654801e81cf 0x7c0c0843e81d3 0x30cc6548bad178a)) (q (w 0xdbc0748af70ede 0x7c0738164803f 0x18c062848f0fca 0x280200fc03903ee) (w 0x54c57b40e781be 0x7c50680e70f6a 0x7e0fb8039018a 0x246c0738c331771))) (q (q (w 0x123c1b781f7003e 0x18c01c80dd018a 0x29042dc828a803f 0x1644f58bc1049a) (w 0x18f45c8831f15ee 0x273c02687b502a6 0xc4247836f003e 0x18c01c80dd018a)) (q (w 0x7c5c1803e803f 0x246c06e401f8072 0x1c1419a8c1e8073 0xe4051404d8f02) (w 0x7c1e2803f03ee 0x123c06e803f00d2 0xe600f83c50062 0x27a424780310625))))) (q (q (q (q (w 0xe2031c01f078a 0x2a4401c406997e2 0x2bb421982428147 0x38c57240e787ee) (w 0x28475f8b730486 0xdbc1df80e71ffe 0x74c0d840e38b4a 0x218c5b9809f1326)) (q (w 0xb52073c5a50902 0x264c0bc80a11d7e 0xfdc05d80e31ffe 0x16941218ae51da2) (w 0x2847ff40bb81ce 0x2dcc65180c11b2e 0x45c0d740e38b4a 0x38c05d80e982ee))) (q (q (w 0x6ba05dc9c501ce 0x2a2c00c40e3952a 0x131427040e7829e 0x2a540da80a101ce) (w 0x3a412180e302f6 0x27c54a81b481c7 0x1dfa071c0e310c6 0x75400e84c9075e)) (q (w 0x28400c908b07de 0x2743208637034e 0x218c65180c11b2e 0x16941b7843316e6) (w 0x7c01c806901c6 0x26fa018c03103be 0x77c05d80310bce 0x7fc01c801f078a)))) (q (q (q (w 0x2922018c0a300c6 0x28c0188a5f0bce 0xc6031801f078a 0x62c2f3849d15dd) (w 0x7c1e28b070072 0xc603182030062 0x18c0f580c30189 0x7c1e280310312)) (q (w 0x16c41f485d6803f 0xe60c28b0a8063 0x40f432a40638bd2 0x2762f4896880d3) (w 0x258c2f4818512d1 0x24d2050ceab15ca 0xcac4f940a38bce 0x185c38f8f190e9a))) (q (q (w 0x238c4d48f59101a 0x113c1ce8b4511ae 0x3dc449787cb1052 0x1ba44a28a3f04ce) (w 0x28c52f8f7b074a 0x24d409b87a10b3e 0x24f2051c4c502ca 0x131205dc225015e)) (q (w 0x28c4e740c19c26 0xe945728097127a 0x24b4060871d0aea 0x61426282c70176) (w 0x3fc452f40c189a2 0x24d40518a3b0bce 0x28e26289cf030a 0x6a4061c5e715c9))))))) (q (q (q (q (q (q (w 0x273c0c289350146 0x4fc43c40a3898a 0x1ba40d4876b0ede 0x37c52f8ea91706) (w 0x61449a80a314c6 0x274051c4c50182 0x2747558a5e813b 0x59204ec935098a)) (q (w 0x2744e740c19f4e 0x273c262409d898a 0x28c4b4809d0bca 0x28e3da8f2a813b) (w 0x38e754876f0b79 0x28404e883914be 0xe9430740e7925a 0x3f6c49680bb12d2))) (q (q (w 0x39c291852f0a52 0x3a641b87008177 0x592083c0e71ae5 0x1e8424541178dda) (w 0x53e01d80ea827f 0x14fa073c01b01cd 0x193427f41798c76 0x5fe0a9867a82f7)) (q (w 0xf220c0c7af1541 0x3fc07041878c7a 0x3fe1158d4881c3 0x2fca0d3c79516b1) (w 0x81c2cb41a9842e 0x6be63e89c68357 0x2ab20d8c7890595 0x11dc78241cf841e)))) (q (q (q (w 0x75623b8eba83a7 0x34a20ebc7871209 0x1e4460f41dd86de 0x81e3c783de840b) (w 0x186a115d0af1efd 0x1e5436e422d8f5a 0x90e3d786fc8463 0x3e2126c7231631)) (q (w 0x1e0c6ad40f981f6 0x9463c7898281f7 0x1b9a12ac18b06f5 0x79451c42839c26) (w 0xa1618486a283cb 0x2aba144c40b083d 0x1d6434c429f8f96 0x963608024858f))) (q (q (w 0xb92165c7cb0d11 0x1e6c5a942d78f0e 0xb963cb830c85c3 0x5920e2c1c50a8d) (w 0xd3c0b242eb8696 0x91e123816485db 0x592122c24502c9 0xd5c0b242f18682)) (q (w 0xc36372816485f3 0x592189c6d902c9 0xf4c0b2431d8796 0xc861e38164863f) (w 0x5921a0c3cd02c9 0xd0c0b2434b86b6 0xa8615081648687 0x592046c08d02c9))))) (q (q (q (q (w 0x2040b24087810e 0x21604281648103 0x592125c24b02c9 0xa9c0b2434d8786) (w 0x9d613a8164854f 0x59213bc27702c9 0x9fc0b2427984f2 0x9f613e816484ff)) (q (w 0x592124c24902c9 0xab40b2408b8116 0x9ee13d8164855b 0x5921a7c8df02c9) (w 0xad40b242b7856e 0xaf615e8164856b 0xa1a0b2c2b902c9 0xa3c1454287851e))) (q (q (w 0x96614782588517 0x23a15cc28f07b5 0xa3c1ee408f851e 0xd6e14783d886af) (w 0x14ca147c28f07a9 0x1e3c138437b8f2e 0xea63798dbc84e3 0x81a1d6c2bf0579)) (q (w 0x2d8461187230dfe 0x36541db42078f1e 0x131c70e43af8f5e 0x3c9c1178a1f127a) (w 0x41e08380a71f0e 0xa7414c8a4b1fc1 0xa7613a841c845f 0x11c461d83b5095e)))) (q (q (q (w 0xef61cd832102a6 0x258c061809d01c5 0x12da04ec0a1126a 0x38541bc40c38642) (w 0xda4187846e81c7 0x346c0eb83a1073a 0xaaa1bcc7cb089e 0x2cba1e0c2bf022e)) (q (w 0x5921e1c46509ea 0xf161a5827d0626 0xd41568fe50141 0xab619083ac806b) (w 0xeb659183a51585 0x230c58e874318a9 0x134c5898a5f1bc6 0xcc02d80ba878f))) (q (q (w 0x1334675851301ea 0x8e459783c717de 0xf1e3ec8f4e8177 0x2de21e4c3410961) (w 0xbb415543cb8e42 0xbb41a182d4879b 0x2cbc2058cd287a7 0x16fc74687f487ab)) (q (w 0x322455883d98b62 0x2f6450589a911ae 0xac654a82b087b7 0x2721eec0df13d5) (w 0x91c15a43df8232 0xfe4789827887df 0x290c358908d00ee 0x205434a8abd0e3e)))))) (q (q (q (q (q (w 0x1e3c402880f1726 0x1b5c27b87b1149a 0x24c471486c884f3 0x144c03782350532) (w 0x33fc77e84cd0a82 0x229442a894b11ea 0x2c0c568898b1302 0x8e45df8b010f06)) (q (w 0x32c55e423595fe 0x8d43de8695105a 0x305c7508bbf022e 0x345c0aa809d0042) (w 0x2bfc3c1878f100a 0x2ff46e286c8846b 0x1b4450143f7919e 0x7a40b3810f083f))) (q (q (w 0x21404681571382 0xfdc08b851700de 0x288c64488d510f6 0x2a9c1b1812713be) (w 0x2c043c6811682af 0x54404e8c171d42 0x8d455381570296 0x55e4ef8aff024e)) (q (w 0x7a61f0844f094d 0x388a219c1571df1 0x16240c3826f0b6e 0x322451184330b2a) (w 0x2c043d8836307ee 0x2bfc3c189df03d2 0x1e0c0f48b0109ee 0x95a0f4c9df15fe)))) (q (q (q (w 0x171212bc6c51cbe 0xf7e2d88e8d07be 0xfde08483670705 0x22c4b480f50b89) (w 0x9ba07ac515010a 0x10ce5858ddf1da6 0x61c5538a2310da 0x3d426c84d1135a)) (q (w 0x378c71184f70c2e 0x1af43628bbf0f76 0x179c57785b1149a 0x10e62f484d315fe) (w 0x2a9c51183070865 0x136426889ad030e 0x185c27b8de3149a 0x1712219c5b11c46))) (q (q (w 0x168c02d808f0066 0x10cc288851501ea 0xce36b8de309ee 0x17a42f38f5d15dd) (w 0x3d67818aee811f 0x25a2061c4730185 0x37f2219cc830a12 0x3be474f83771a26)) (q (w 0x26b449f85db12d2 0x1ed452684d909a2 0x144221fc5b11d1a 0x3da46fe826f0b12) (w 0x362a234ca4d1f3a 0x2c0c56885f708b2 0x372c2d68d8c88df 0x322402683cb08de))))) (q (q (q (q (w 0x1f2c2f68cd111b2 0x17a45818ad10bce 0x30040e5823f1696 0x235c1b1897f1846) (w 0x252c4c588550cf2 0x1e543c187bd1302 0xf2e08b8bf88397 0x2a5418886d304dd)) (q (w 0x3ca418b8ed288df 0xc5c7ce826e862f 0x29342f38aef1bbe 0x20cc2a38f4688ef) (w 0x11ee36287830816 0x2faa23bc47713bd 0x11346cf4481889a 0xa6e039829a8917))) (q (q (w 0x1762248ceab160d 0x29346fe826f0c96 0x3dc4583449591e6 0x384223bc4770933) (w 0x39bc38f87651c6e 0x1e7c5a28c230d56 0x9fc35a449b84ce 0x2f8c77c449d89f6)) (q (w 0x3b4c5d7826e893f 0x3292254cddf0b62 0x16c452684a909f2 0x13e402d8ef88953) (w 0x125434e8bec896f 0x12a42d884771f3a 0x2bbc2f3849888ef 0x2c1a23bc9df08ee)))) (q (q (q (w 0xe9455e4495874a 0x12e63b58be68953 0x40742958589017d 0x12dc6018069043a) (w 0x12c404e84b90062 0x34c40d78f9d17be 0x11dc5268cc705d2 0x288a018cc830b62)) (q (w 0x300c30b81af860e 0x12f623b8b0b1ebe 0x12f4260cd1d12d1 0x12f65848c830b62) (w 0x1d3c3a59075022d 0x1d1c83a82aa8987 0x16f4261850d0a1e 0xe3c1288dcd0e06))) (q (q (w 0x308c3c183f90836 0xe3e3cb852712fe 0x8cc34584cd0b79 0x12f42df838f196a) (w 0x1a5429389811296 0x1e5c52680311612 0x2bbc2d884771616 0x2a9c3508bbf0bce)) (q (w 0x134c57f87830192 0x185c0c381ae871f 0x2c1c1c78abc835f 0x52c4b4438f8952) (w 0x3d220dce030bb2 0x138c20d818709a2 0x308c41e8e6f1446 0x149c4c5897f11ae)))))))) (q (q (q (q (q (q (q (w 0x11dc58587970d2a 0x1a845df85e715de 0x99c2698aff0cf2 0x20fc2aa8e5e81eb) (w 0x5ac16888fb10b2 0x71c0e1804f02da 0x228c4ad888f1cde 0x234c46a894b0e46)) (q (w 0x78441e8389074e 0x61c5118461025e 0x2bbc5818ad10c2e 0x13e13387830cf2) (w 0x13c1f484b90bad 0x3d46098f9d1406 0x2bfc5df838f0682 0x293406484d3154e))) (q (q (w 0x1a8455e84771616 0x179c5778c830b62 0x380207ac4a9160e 0x25fc46b8b61201e) (w 0x3f62168c4611316 0xb443de87532012 0x10ca168c461025e 0xc641434389887e)) (q (w 0x14ac7e087c30ade 0xba401880690682 0x1b5c14984f708ee 0x2bbc55e8de30192) (w 0x2c047bd8b070bce 0x46c46d403181ea 0xaf42df826f010a 0xafc41e825f1966)))) (q (q (q (w 0x26a436288d70682 0x2c2434a8b3d060e 0x2c2c0c38a230062 0x13dc2d887b108ee) (w 0x2bfc36b82930c2e 0x2af40648aa709a6 0x3dec58385e715de 0x10ca018c0f51602)) (q (w 0xc429284d10ade 0x2bbc6f184f70dae 0x2c047bd8b070bce 0x1a4c5f6403181ea) (w 0x9e43e58b09078e 0x233c46b8bfd1352 0x2a9c38484611912 0xe9458384d315fe))) (q (q (w 0xa4c30b8de3157a 0x10e401940c99446 0x9bc06480cb1612 0x55c2ca8589030e) (w 0x2c2c6f184f70526 0xe9458384d308ee 0x3aca019c031157a 0x3e4c30b8a232002)) (q (w 0x23c4b4814d0d8e 0x3a343da8ad10bde 0x2d8433c80fb0b62 0x26045a5804d12fe) (w 0x1f2c5808bbf0a4e 0x2c2c3c784d315fe 0x8d47b6404d88ee 0x29341378dfd0b12))))) (q (q (q (q (w 0x3263da84771616 0x3eac2718f9f1d5d 0x25a43638d1706ee 0x308c02680c9011e) (w 0x2c2434a852712fe 0x1e3c2d88e8d0196 0x2c1c5df84771616 0x2bfc5808679074a)) (q (w 0x1fe4511404d89a6 0x6bc293841b1316 0x11dc585878f104a 0x38ec4a881668193) (w 0x1c0c08781f5024e 0x1d343a78a031f5e 0x2344b489c10da2 0x3a84266806f010a))) (q (q (w 0x37f42c485110a2e 0x2bfc3c58a4d04de 0x2c2c0f482bf022e 0x1345538f9d08ee) (w 0xcc58084d3177e 0xc455e83a5160e 0xfe43008e3a81eb 0x13343fd87ff0e06)) (q (w 0x55e3c58f690fb2 0x72c271808f0191 0x3d40ab8b090d2a 0x2efc0268aa71f3a) (w 0x2bfc58380331602 0x11dc58584d3074a 0xc62d88031157a 0xc457785e70929)))) (q (q (q (w 0x1f2018c9df157a 0xce526826f1bfa 0x235c5a58b6106f1 0x1364c5898112fe) (w 0x280a03ec325119d 0x11bc4e0814f110e 0x3d642c485a31612 0x39bc27185c90a2e)) (q (w 0x235c4ad88e31352 0x1b041ce88d3168a 0x11dc585844f04ce 0x33c455381370062) (w 0x2bfc33c86e913be 0x3dec5808aef09a6 0x182c3838d24811f 0x9c0538c910c26))) (q (q (w 0x1e1c3e5844f0822 0x23e04781968193 0x23a07ac2f30f89 0x13c2ef408f9d56) (w 0x1e3c29385e715de 0x11dc5858031105a 0x1f645e88204809f 0x45c2348033099a)) (q (w 0x1e0c5f583f9009e 0x113c2698aff177e 0x11dc585882d0f1e 0x3e7401880dd1406) (w 0x23c58385e715de 0xe22019c6a113be 0x13e2d88e8d09a6 0x13a41fc858900d1)))))) (q (q (q (q (q (w 0x61c0938a230fce 0x2c047118de30c2e 0x11dc5858f9d0066 0x2bbc0278aa70b62) (w 0x277c0478b070bce 0x1272019c03101ba 0x2bfc5df809d0d8a 0x1c7c35e81c91a3a)) (q (w 0x1e04208802717d6 0x3740198b090f96 0x320c416878f1406 0x2bbc0278aa7089e) (w 0x277c0478b070bce 0x304c01884771616 0x2c1c2f38aef0b62 0x1242019c9df011e))) (q (q (w 0xc423b8b0b105a 0x37f40c3841a809f 0x2c246e38f9d1e52 0x58405280dd1956) (w 0xc423b8b0b149a 0x1a64ef84910066 0x25fc3de81c9177d 0x17640938b59168a)) (q (w 0x13c526829307d2 0x11dc585844f0f36 0x124401987850062 0x7a424e8bbe811f) (w 0x7244b486bd0e3e 0x1b4479487bd1022 0x235c501897f1352 0x4bc56f86971942)))) (q (q (q (w 0x23c30b81871446 0x113c3cd804f1f3a 0x1e1401884771616 0x1a44ef84910066) (w 0x102c21c8bea811f 0x1e14034808f1612 0x2c2c3cd844f0922 0x277c018803308ee)) (q (w 0x10fc2de4069809e 0x2a9c2d8808f89a6 0xc7407a406980d2 0x179c7f88b0682af) (w 0x277c034816195de 0x39417a825c830f 0xd2c032806b02ca 0x19600685a31d3a))) (q (q (w 0x3aa424b83f9169d 0x1e641e88b09029e 0x2d144718137089e 0xc40c38aa71936) (w 0x179c58384771616 0xcc4ef806915de 0x65e368896880d7 0x168c1a580651bea)) (q (w 0x1ac0ef80e101ba 0x134c57f84a70dd2 0x2c040c38aa7089e 0x2bbc2f38b071ef6) (w 0xcc23b8b0b00d2 0x1302019c9df0062 0x57c25d40659906 0x1a61b1844f0c42))))) (q (q (q (q (w 0x3840348409083d 0x135c4b481e9011a 0x2c2c3c78033006e 0x1e144ef803108ee) (w 0x16f47558b0700ca 0x23c55340378b62 0x224a01bc5b1006e 0x99c36189c101c2)) (q (w 0x2a9c22780850106 0x3d1402f8b01044e 0x3aac583803700b6 0xc423b8b0b0b62) (w 0x13c01bc03300de 0x23740a78b08809f 0xc424784771616 0x13c0b0405f809e))) (q (q (w 0x113c25383e680cb 0x11dc5858065154e 0x2c1c7bd8b010062 0x1960278aef0bce) (w 0x387c0b384eb0819 0x280c06e8e6f0e46 0x2fc433c86c11bde 0x21ec47184d315fe)) (q (w 0x234c46a8b4512b6 0x113c09b8267073a 0x2c240328cf1154e 0x11dc5858b0315a2) (w 0x2c04018803300de 0x179c583805f1ef6 0x1aa2032c04f15de 0x2bfc2e486790d82)))) (q (q (q (w 0x256c4d484d31eb2 0x99c1ce88d311ae 0x2c2c3cc844f026e 0x3dec580803108ee) (w 0x13c57785e7160e 0x37424b406980ca 0x25a41bb82d3171e 0x270412f80830112)) (q (w 0x239444f8b850532 0x1bc36082390a8e 0x17c7bd8b010066 0x102c6068a230f52) (w 0x2c1c0348aa719e2 0x1940278aef0bce 0xf9c23b8b0b0062 0x234019405f93be))) (q (q (w 0x65c501406580be 0x111406480850116 0x2b444ef80e1026e 0x13c57787990066) (w 0x2c2c46e806500be 0x1a6018848f08ee 0x179c5808f7b160d 0x13c57789df00d2)) (q (w 0xd3c3e3406987ce 0x25a43688a030d2e 0x4dc042808b05e6 0xec58389df01c2) (w 0x113c0348b0901be 0x2bbc3cc80330062 0x17c23b8b0b009e 0x1ea40ab403180ca))))))) (q (q (q (q (q (q (w 0x277c2f38b070067 0x2a9c02f804f15de 0xa3415d40318062 0x113c43f404f8556) (w 0x9f418982bc80bf 0x1a63628c7e80cb 0x93a035c4032051 0xc6c15b408f8f5e)) (q (w 0x1bfc72d40c9876e 0x34944068b791d66 0x3863e587970cf2 0x1e24383823d0d0d) (w 0x10543838d0f02af 0x19c145415f8f12 0x37341a9808f0456 0x11cc25881d3057e))) (q (q (w 0x309413a81dc811f 0x19144774161884e 0x39a0cbc7ad030f 0x37b2073c011002e) (w 0x37cc3d68ebd030e 0xc84047418781ce 0x19146a58fd2811f 0x2740c38ebd003a)) (q (w 0x4a0c3c0e71be6 0x37cc32281af9d7a 0x6be6f981ae8397 0x72c0d783e91da5) (w 0xec129883101ce 0x45c045851881cf 0x94c0738186835f 0xc441b88310076)))) (q (q (q (w 0x64322876881cf 0x39c6f987ad1d7a 0x25fa073c03b04a6 0xab20c3c98b062a) (w 0x72e042811704f6 0xc40738831142d 0x77612282b681cf 0x7a63998275075d)) (q (w 0xc2102c4d318c9 0x11040e942278bd2 0xbfc2a6874a83a7 0x39c61442358e2e) (w 0x94a073c0311056 0x93e073803b030a 0x94a137c18501cd 0x93c419826f0b76))) (q (q (w 0x9bc5ad825284f3 0x325464f426f84f2 0x278c3578a0684f3 0x1dd40ea4287963e) (w 0x1d2c2a785bd0ede 0x3c9431a86691fb6 0x3cf44e78c250e66 0xa3631a86708517)) (q (w 0x7400c80130139 0x38e467b858d0027 0x1cac3ab8313057e 0x166438b874a8033) (w 0x4400b809c803b 0xddc09281708023 0x4600d8010802f 0x93c4f5882513d9))))) (q (q (q (q (w 0x5c669980128037 0xbfe83f86410025 0xa34339863f0025 0x39a146cd330b3e) (w 0x14b400943159796 0x1d347e484d10633 0x321408b82bf0f9e 0x9bc07381850b3e)) (q (w 0x291c4f043798022 0x413c2f389c913c6 0x134c3c980970e36 0xde40c28253190a) (w 0xc5410882170022 0x94a18ac0e704de 0xc5400d81850bce 0x30945ef431581ce))) (q (q (w 0x174191808b013a 0x60c53382b70556 0x45c15f874d06f2 0xd0427a88250b3e) (w 0x61418a826f049e 0x1c6c129405d81ce 0x9bc0738097030a 0x340c30588be8647)) (q (w 0x14d42e884e510e2 0x117422b87630ece 0x18d41ce83a30026 0x235c16b891f0c2e) (w 0x257c4ab895d170e 0x279438f87310d4e 0x134c4f0867904ce 0x17d414584b086f3)))) (q (q (q (w 0x18fc31a80130e2e 0x9bc18a874b170e 0xa2e073828d0b3e 0x18d45d781ed0b79) (w 0x3cf440f876f196a 0xa2c2528d870956 0x39c146831504de 0x1dd440d41ed939e)) (q (w 0x18d40098baf0ede 0x7b2145cf3d103e 0x26bc1bc828b0946 0x1e4c4f18e771392) (w 0x19641e18219042e 0x413c04b8101049e 0x134c02e8a710646 0xa34108818504a6))) (q (q (w 0x94c2f380e704de 0x321202ec0e7030a 0x201402e86d71aba 0x6a02ec26f01ce) (w 0x614129805d0bce 0x9145b2401b81ce 0x9ec0aa8b9080bb 0x10d402e40e7869a)) (q (w 0x3af4009405d869a 0x23c0f4841c83db 0x1094009408f88e6 0x1eb43eb8df3032e) (w 0x7a612283cc832f 0x8461d8831b0569 0x84a127c6450025 0xa7415e421385f2)))))) (q (q (q (q (q (w 0xc8417c808d0426 0x1e443ca8aaa84a7 0x1c4428382aa84df 0x19142db8fd30492) (w 0xafc3e783eb0026 0x4a124c7ad022e 0x11e41168b0f1d6e 0x1d3a14ec7ad0f9e)) (q (w 0x168c04680e50aa6 0xa7412480cd043a 0x92608b82bf0f9e 0x4c2d186490439) (w 0x2f2467b874d1aaa 0x309478087331e4a 0x10a417487cf000a 0x5241df42f9884e))) (q (q (w 0x5e4176801c8293 0x1acc3b988190486 0xc4c39587ab04fa 0x1d6c1c38012803b) (w 0x1d6c00942438e56 0xe42176cdf31d7a 0x9fc0b2431586e2 0x8063d582008637)) (q (w 0x1cac1898cf70485 0x39b40f64243857e 0x8041e9856a83db 0x1eac3218939172a) (w 0x8063ab83130e56 0x11f460583d303b9 0xdbc1a6827d1f8e 0x138c24d41dd8626)))) (q (q (q (w 0x1eb42ed85d90eea 0xe5a191cbbd024e 0x93a08ec11d1af6 0x93e6e98df31d7a) (w 0x30fc53486d704f1 0x26ba13cc59f0e56 0x23ba1bcc9cb1196 0x95450143878f5a)) (q (w 0xe262f48aa684ab 0xde00d85e9006d 0xc5c5f18c051bf9 0x28f21c7c0111e52) (w 0x2b245168a0d13b6 0xe9e3c2801b1566 0x27bc20580b90901 0x1e1400d89fb13f2))) (q (q (w 0x2aac51e8a26875f 0x2d2c61187f1058e 0x2fac4c0897f0886 0x1e1400d80b90f7a) (w 0xb1e308841704de 0x2d2c62284051189 0x42c4c5898111ae 0xd8c4f885270226)) (q (w 0x2a7c5618ac1157e 0xebc20b8611058e 0x9bc3c281010036 0x2af412a8a22858f) (w 0x9561d382c7154e 0x22c02782470459 0x9540a583d717c6 0x175c09384e3071e))))) (q (q (q (q (w 0x45c2698ce31ebe 0xe1c2d887ad0f72 0xe244ea404f8022 0x20742218145048f) (w 0x175c0938dfd0fba 0x364c08b8ce31d6e 0x6c137804f057e 0x443c285b10f5a)) (q (w 0x32942eb404f8526 0x442d887ad1ebe 0x421a027c04f028b 0xe1c10284d30872) (w 0xa4c0a28011009e 0x17a402c881c809f 0x1f7449284770f5a 0x13640458519119a))) (q (q (w 0x45c7af86c7013a 0x13c1c385b10f5a 0xa1a027c1850022 0x235c42a82470646) (w 0x1e143de897f1316 0x13c1c3826f0036 0x175c538838f0022 0x16c43d6829309a6)) (q (w 0x3c7c04e404f809e 0x1eb40278f5f0d8e 0x13e0c281450b62 0x192c3228f9d0025) (w 0x79c50d404f809e 0x1a4a05cc0b913f6 0x15bc04585bf180e 0x16c427b8de30a2a)))) (q (q (q (w 0x4a0a2c01109a2 0x346c37b41e78bde 0x272a102c6f90dea 0xbc40f8822b02a6) (w 0x84c25789af05d6 0x2e8c4ea87b506aa 0x34d20f8c9d703be 0x28c65f421384ea)) (q (w 0x14c0a340a386c2 0x1cd42a4801280a7 0x51e3a787470ee6 0x1eb44778ebd1b7d) (w 0xc244b8422b8022 0x9562c48422848f 0x1e2c310851707f2 0x4145708be31562))) (q (q (w 0x45c1ec8b130da2 0x2cc42698bed1e52 0x3e3c143c0110456 0x27a4101848f0456) (w 0xfa410f42c78182 0xc267ce8f1f1bce 0x8ac5988bd91456 0xc8e00885b11416)) (q (w 0x122c09787511141 0xe26087840906c6 0x3e2163c2c70645 0x3e740e480131d3e) (w 0x16c434981251eda 0x76c06a862081f3 0x30416340d58812 0x1fd41888a58824b))))))))) (q (q (q (q (q (q (q (q (w 0x16c47498b41062e 0xc8e59882c78022 0x49459786111416 0x20d44fa861e874f) (w 0xa8439e8cf6875f 0x3ddc1dc8275054e 0x44430c42a18f6a 0x1e6c31083d1075e)) (q (w 0x1e242058835089e 0xb4c04e42a78406 0xa9c5588e8d075f 0x30245158f2913d2) (w 0x18345718b23074e 0x2cbc2d886111416 0x122c5584125824a 0x3be41888d19020a))) (q (q (w 0x2d041c7831714b2 0x11c0f98b310f5a 0x1f1a0f9c0110b62 0x3040924317863a) (w 0xb541ba83b8824b 0x127a1bac01110c6 0x9455887b505a6 0xb1c6f18b31163a)) (q (w 0x2c4c0f98a2b172e 0x20d450584d31e52 0x7ce00887890816 0xe3e11c8db517dd) (w 0x2ad408c8e8d0139 0x20d4604848b141e 0x4142d887890816 0x2a144ce8ccc874f)))) (q (q (q (w 0x287451287cb17de 0x4a1e6ca2f144e 0xf3474b83d18c8e 0x13342688f71074e) (w 0x2fb478f81c90c2e 0x20d42d885eb1e06 0x80c00887a71ef6 0x1844306860703e6)) (q (w 0x193426e41c9824a 0x1b844f68c091396 0x4144f1838f13c2 0x17ac7818bed099a) (w 0x7240088f7b0816 0x726092861103e6 0x49c1b18ca12099 0x378c58981051562))) (q (q (w 0x3e3c2698bed07b2 0x123c30b822b1662 0x282c0e48b2f024a 0x72658e8293163a) (w 0x1b0433c84cd0d35 0x2c4c0828ab10b7a 0x7242698bed07b2 0x7262d881251416)) (q (w 0x7ce5f6869d1bc5 0xf360c583a78b62 0x2c4c2de84cd071d 0x43c1e68b1d09a6) (w 0x4942d881c90812 0x65e0088196824b 0x496755812513d1 0x6720e4cba7092d))))) (q (q (q (q (w 0x11540e4419d82ea 0x3aac0c28b06879b 0x1e241ea4125824a 0x341c66c43d3965e) (w 0x1a443a88bba87ab 0x1a742df43d788aa 0xbcc18f87c687cf 0x3b9c386814687d3)) (q (w 0x2c142c28024828f 0x2d8407043eb8f16 0x1344009440d9846 0x3c7c49f80f88837) (w 0xf6407ccbed0b7a 0x4475585b10f6a 0x118433080ee883f 0x3be5158623025e))) (q (q (w 0x3d3c81987c90412 0x2c72212c0110862 0x134c58983eb03e6 0x107c558835b084a) (w 0x27a40928ac7160e 0x3e20f9ceab0b62 0x3e600887b50b62 0x3d3421883210875)) (q (w 0x447a787770ed6 0x1f2423f80ee86b7 0xd6c55880111e9e 0x3be5838125158e) (w 0x3b9c18687d9028d 0x2b1c0088077057e 0x16c41844147824a 0x64c1c043098022)))) (q (q (q (w 0x118446789a717fa 0xd8c3cd8c89025e 0xc245158623021e 0x3e4558419383f2) (w 0x282c583819301f3 0x51c589878b01de 0x3be75589e903e6 0x3aac077822b1661)) (q (w 0x335423a81d881df 0x44104814b02ee 0x51c5f185d8828f 0x31620a3c0111e52) (w 0x51c6f38c0515c2 0x52e7948117172e 0x29620bbc2090779 0x1fd42688f6d02fa))) (q (q (w 0x3a341ef8d190142 0x28ac4ff8ab10f6a 0x4945638f290296 0x2cbc2d886111416) (w 0x5f46fe4193960e 0xf841ef8ab082fb 0x378c6f38b1d09a2 0x4945638b97028e)) (q (w 0x1fd4268817c824b 0xf7c68c85dd0142 0x27fc55887b51d1a 0x3ca458981251456) (w 0x1e244f4819309a6 0x2cbc2d886111416 0x447558b0701de 0x4960b481c08143)))))) (q (q (q (q (q (w 0x2cbc30882c71415 0x2845988b0701de 0x89455840a19d56 0x18bc43840af815e) (w 0x2860c280a081df 0x3db42ed85ff14b1 0xbac1788374828f 0xc843da817702a6)) (q (w 0x379c323814482ef 0x1120bec2930626 0x2ff443d888f02d6 0x118446788d5134e) (w 0x43c0fc8c890c46 0x116097878b06c6 0x1145988dbf070d 0x2c8c7ce83091456))) (q (q (w 0x442698b1315c6 0x362c04a807e808b 0x115c0b581670046 0x684097826b04da) (w 0x28ac7358f79033e 0xa745a2887b10a6 0x2dbc59888c11192 0x11459784170aca)) (q (w 0x2841b1879f022e 0x7e415f8ae31646 0x8e0088a0b021e 0x1fe1da82130961) (w 0x44190815308e2 0x44190807e8327 0x1fc6a58fbe80ff 0x33aa03fc011057e)))) (q (q (q (w 0x9d415a803d0082 0x21c19082bf1a6a 0xf6008807f1a32 0x12c47df83b107dd) (w 0x1fc68c8087007a 0x8740088321057e 0xc8421682bf0326 0x13440d7403d8022)) (q (w 0xddc52c886717c6 0x270c74b8f931df2 0x16c419087b502a6 0x78c48740418022) (w 0x684167816f0a7a 0x222c5b08463033e 0x266c4c885af14a6 0x26d43e587970c46))) (q (q (w 0x92203fc417104e 0x1fc59880c303a6 0x2cbc0e580411456 0x8c5588321007a) (w 0x2b8c59180a1163a 0x43c58381f9057e 0x8e00889e91416 0x20401a403d82fa)) (q (w 0x19421682b7043a 0xc4c15f832104fa 0x1e6c02240418022 0x2c1c01e80411562) (w 0x90c59889e91416 0xd8439f403d8046 0xadc1198035070a 0x2ac4190827d00ca))))) (q (q (q (q (w 0x26d44cd88551f2a 0xf45978789082e 0x8c12183131662 0x2c1c4f48a0b021e) (w 0x419482c4023857e 0x10c400881170846 0x22aa01ec2bf0046 0x8a020c403082a)) (q (w 0x27fc19140458296 0x2c1c4f480451456 0xf601e8b2f0046 0xc843da8243011d) (w 0x3ca474540458022 0x40a032c5b11f56 0x346404e81470232 0x72c2d880651e52))) (q (q (w 0x2ac43da8177008a 0x2cba011c023007a 0xf641a8f8f0456 0x11620587891e4d) (w 0x20d47c78197165d 0x110c1b082a080ff 0x2cbc6f385590aca 0xc243da8ce31eda)) (q (w 0x28ac558815302fa 0x80c5988bd90c42 0x134c589878b0b62 0x8c5638409160e) (w 0x119a040c9e9021e 0x24c0b381330252 0x211445b833d01a6 0xc141f182dd1156)))) (q (q (q (w 0x214c676819f0342 0x5744cc88e510ea 0x20141158b2f0ab2 0x284204810f0102) (w 0x2b1c1018ae31646 0x2064f48b070046 0x1ed474682d3020d 0x3c9c7c38ab11456)) (q (w 0x2cc41438b2f0816 0x2045058f29058e 0x8c56382030142 0x134c589878b0b62) (w 0x2b1c01e89e9160e 0x2c72011cb070046 0x379c558829307c2 0x134c589878b1bd2))) (q (q (w 0x13c405d40819f3a 0x118c211808792e2 0xfe42be857f1016 0x1d743b18365197e) (w 0x2ecc364837d0cce 0x2ff44a58b61128e 0x28443a887310fa 0x134c58982390f16)) (q (w 0x8ac59886230fca 0x27a409780f8811f 0x108c2ae80868187 0x32fc1fc880b08c6) (w 0x168c3ae876306ca 0x2ecc364837d0cce 0x252c5b08947138a 0x21cc43e808f17fa))))))) (q (q (q (q (q (q (w 0x8e43c580a110ea 0x188c3f284d31626 0x3e2043c22b1662 0x168c2748b1d0f1a) (w 0x59c037807b138a 0x28ac0618087011f 0x7e40118ac70102 0x2c4c4f4810f160e)) (q (w 0x8ac5988a0b09a6 0x28ac6f48ab0810f 0x21c2048bd90c42 0x2c1c0fc822b1662) (w 0x2c4c3c589e9021e 0x2e62043ca0b09a6 0x15fc33340d38f5a 0x59c09481bf120e))) (q (q (w 0x3e60fc807b0126 0x1d3c03786bd045d 0x27142d1835d01ca 0x34c51580cd01f2) (w 0x2b8c5918ac703aa 0x5d2048c0910f5a 0x2640008079037a 0x33b46be8861110a)) (q (w 0x1f3404885591242 0x1fc42a287030f92 0x67c0d0840506b2 0x377c749894f1336) (w 0x2cc4463885510a6 0x239443a889f1282 0x57436a825b1332 0x8e40438b2f082e)))) (q (q (q (w 0x43c2698b130f16 0x2c8c0508a0b03f2 0x60118b0713d2 0xb4c7468f290139) (w 0x3ca45cb40878b62 0x2ac41f08b1d1bc6 0x134c589878b010e 0xd1c3e18b1c8123)) (q (w 0x2ac482c83eb0846 0x2c4c56383d90862 0x441638b3109a6 0x1fd4081809c819b) (w 0x1943da81471e52 0x3462032c5b11d1a 0x27fc55880651e52 0x24451580cd165e))) (q (q (w 0x2c1c4f482c71662 0x24600080658046 0x2ac40228309165d 0x2ac2066c0a1010e) (w 0xf6c1ec8cbf0e8a 0x33451584550c46 0x134c1638b131662 0x2c1c4f480910406)) (q (w 0x16c466780010046 0x346460b8b1c8003 0x13c42c48f6d0176 0xfe455884230f6a) (w 0x252c5a2837d1912 0x16c443a887317fa 0x134c58982390f16 0x23c1158b310fca))))) (q (q (q (q (w 0x2cc40408a2b0186 0x43c0fc80230456 0x2c1c2698b131416 0x2c72040cac713d2) (w 0x29641a987170986 0x8b47248ab110ce 0x11e454e864f161e 0x443d684d31626)) (q (w 0x6ec19780d8811f 0x1ec04981670252 0xa45fb409182da 0x1b041c781570532) (w 0x49c6f18b1d0cf2 0x8e45718b2302ce 0x3bf2014c4d31626 0x20ec58e885d0132))) (q (q (w 0x1bc03c807309d2 0x2444e285a30052 0x23c515816d02d6 0x21ec429819f0342) (w 0x308c43488a3129e 0x230446388c91682 0x105c413825b1662 0x2845638081165e)) (q (w 0x43c0fc8ae31646 0x16c400086651416 0x134c58982390f16 0x8e01189e9160e) (w 0x2c1c011848f0079 0xa603280238002 0x8c014848f00fd 0x3e52000cb070002)))) (q (q (q (w 0x8e20b810f11ee 0xb52014c01108d9 0x44235403d8022 0x1ce0088c7a80cb) (w 0x107203cc0111849 0x44639407f8022 0x23e0088c0a8103 0x26f2048c0111781)) (q (w 0x4429440938022 0x28600880b68133 0x308205bc0110831 0x446e640bb8022) (w 0x1600880048187 0x32e2066c0110a71 0x4443140d38022 0x41e0088c8c81f3))) (q (q (w 0x1da094c01115cd 0x4481640778022 0x51e00882948267 0xaa20a5c01110ad) (w 0x44341415d8022 0x5d60088c8482d7 0x2f8a090c0110241 0x441a8417d8022)) (q (w 0x65e00882528327 0x8420cfc01105f1 0x440b041a18022 0x32600880c882c3) (w 0x80200ec0110039 0x440ee41af8022 0x4600882788377 0x8a0dec07b1c59)))))) (q (q (q (q (q (w 0x395c69341bf825e 0x45c04e808b0556 0x60c280008383 0xd8c08581130015) (w 0x74e03284b28017 0x7560be8bf9043d 0x4e609e81391081 0x17ea09ec27f0579)) (q (w 0x26a47e088d713fa 0x1ec46458b4904be 0x766230879b09ee 0x1cc10482eb03a5) (w 0x2660bd809883a7 0x9ca0eec40903b5 0x246c51341e3811a 0x20f9cb011556))) (q (q (w 0x3ffc7a040019d56 0x84600086cc8403 0x2b1c1088a8f160d 0x59480685168427) (w 0x78455881bf00de 0x14ac3f18cda837f 0x70423983b30e7a 0xc840e584b1056e)) (q (w 0xb1416482f7037e 0x3a7c268871d05f6 0x2cbc1098a2b1f92 0x244c50584d3015e) (w 0x167c15f874d1e1a 0x45c5638211160e 0xada0dfc9e90002 0x3624558832104fa)))) (q (q (q (w 0x195c292871d05ee 0x5d43e18b31170e 0x45c15f8f0d037e 0x134c3c482131456) (w 0x244c5058417021e 0x2cbc4f4800115f2 0x2b1c1088b07015e 0x21ec0de90a6837f)) (q (w 0x6fc11c825b1192 0x244c5898a0b021e 0x2c1c0578b2f09a6 0x84c51581310422) (w 0x27a40008af9158e 0x360c72187ee837f 0x42020e0c8290f96 0x27a40008af9170e))) (q (q (w 0x1e2c34842138c2e 0x3ffc5898b311456 0x2e1c7d684d31aca 0x84c0008af90076) (w 0x282c08781bf0812 0x8761088b0713d2 0x4d443884e70ba1 0x2ba400187050c16)) (q (w 0x19445a188eb16e2 0x21cc43d8bfd0512 0x87e087840910ea 0x1d2469286d71639) (w 0xcac309860b0e06 0x360c0eb8ed70e3e 0x23944cd8eb3130a 0x23045fe885516c2))))) (q (q (q (q (w 0x844583859f15c6 0x2be45fa84d31626 0x414c22487cb0002 0x2cbc3c48b311052) (w 0x6fc204803f043a 0x84c4f48a0b021e 0x174448c8cec844b 0x59c038804b067a)) (q (w 0xc4228135116e 0x8945b88a291412 0x414c2298449043e 0x2b8c5988bf51052) (w 0x102401f82131646 0x1e24505810f037e 0x134c589821d165e 0x12e4f4800115f2))) (q (q (w 0x3b8a09ac11703c5 0x1bc28c8d010dae 0x2824464887b02ce 0xc440988135023e) (w 0x3594515821b09a2 0x12c1468b870c86 0x2c1c2cf84d31626 0x282c01f810f0422)) (q (w 0x6fc247800115f2 0x1c8c198404b93d2 0x210442388ab0df6 0x14c40b3811f80ea) (w 0x35ac4d489a110fa 0x101c1fd87ff0f92 0x10c098869107f2 0x27144d98b311456)))) (q (q (q (w 0x132c6b29079013a 0x2e1c7d68f290da2 0x19e41088b070b3e 0x31b42698b130f16) (w 0x2cbc01d8cc5163a 0x457c8b2315c6 0x12c10989e9037e 0x45c1ab83b483c7)) (q (w 0x3ffc2688609131a 0x19c44b98ed115ca 0x2ac42218f2905a6 0x1e24247862120a6) (w 0x2cc4414859f0816 0x6fc10983d30416 0x2c1c02581e30fca 0x3ca41d7421d8422))) (q (q (w 0x6ac3fa8310843f 0x8740ff89c50402 0x84c0df89e907a6 0x167c0f187e50096) (w 0xeda0d5c211160e 0x26343d7811706ae 0x2ac40478dc9109a 0xc446d480a90fea)) (q (w 0x5046b28a2b09a2 0x2c1c2cf81ab170e 0x78c3c4840b0422 0x6fc247800115f2) (w 0xcdc37d40a98096 0x1c408f4141892e 0x1f443e98e4a80e3 0x115447181c9111a)))))))) (q (q (q (q (q (w 0xfe444081410262 0x21044238a2b138a 0x10c7ff84cb0ffe 0x2b8c01d8093170e) (w 0xc440c58af91646 0x18e4597403b96aa 0x41e451581890076 0x844583859f0622)) (q (w 0x457c8b3117ea 0x4140258213037e 0x27a405481090222 0x12e6b28b868077) (w 0x84458381098622 0xee05481050076 0x1cc0e982f100fd 0x211c432881080e7))) (q (q (w 0x42c02887d316c2 0x724471823f047a 0x50c06a90550d2e 0xd8c0fe840903ba) (w 0x722028c78b089e 0x102c3e5867d0cc6 0x189c0b78f9a80ff 0x3560fd81148153)) (q (w 0x4461bf8ec50705 0x27b44ea89e50229 0x47e0758afa822b 0x50604580850139) (w 0x2aea0a1c9730025 0x6ae01d800107d2 0x80c153860d0089 0x1140198aa4808b)))) (q (q (q (w 0xec08f8af5159a 0x3d62019c0010356 0x23944d084971b22 0x1ea4552844f064a) (w 0xcc57787bf0ede 0x47c20582f31052 0xce00081ab0076 0xbcc0198c1115f9)) (q (w 0x4aa019c03b0002 0x2bc2022c03b0002 0x30ac7768afd004a 0x3dec579839b051e) (w 0x401d811f0f12 0x6ae69982fe804b 0x102c0128ff11549 0x47c0198045091e))) (q (q (w 0x2af2012c0010076 0xec01283a50bca 0x417481880128067 0x1e2c6c48a1b008b) (w 0xfe455f859f020a 0x16fc54f8acb175e 0x1dac3b787ff1dce 0x1efc18e831f1822)) (q (w 0x9401987611706 0xea0dfc03b05e6 0x6ac33741d387d2 0x77650d84ef0357) (w 0x362c44080950339 0x7d401180751082 0x23045a28417021e 0xd8c5b788c910a6))))) (q (q (q (q (w 0x26e41078bca8047 0x2d141d1826d0046 0x116422f85a90b56 0x240c7b988c11436) (w 0x43c20b8b6f1b12 0x1e745618ab70f12 0x2052011c3630f96 0x18b42308c8911a2)) (q (w 0x19e438f802303ba 0x134c5d78abf192e 0x2eac54f87cb0b3e 0x1f1c3b787a91596) (w 0x2b043df879d1822 0x6fc3f2803303a6 0xec17980251ef6 0xce2f280308047))) (q (q (w 0xd0c13b825d02c9 0x4cc0a0809d058a 0x1d62698f290da2 0x1efa04ac0330049) (w 0x1f464d413396ea 0x4174009407d8816 0x7440228a2e833b 0x167c5e5822303be)) (q (w 0x1ffc389810507f2 0x8c01281330b7e 0x1dac6088001029e 0xbcc3b087bf0ede) (w 0x30ba022c0950076 0x6fe28b81650686 0x5040b386d10ae1 0x97c0df806f011a)))) (q (q (w 0x23245a2887b0746 0x325c667869f1182 0x60c62b859f175e 0x30443b6876f00fa) (w 0x408401182f30f7e 0xd8c04a803b1ef6 0x1143f28025026e 0x185c1eb8a18808b)) (q (w 0x2f2c5c38e8903be 0x1c4c08283f90b3e 0x53c09985bf0ffe 0x1dbc3b580230002) (w 0xbcc6088ab50f7e 0x6f8076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,51177428023221085793878941840464576518),(2,1148524020200898612),(3,1013406683718885509),(5,3456776133339973017135667245935961229827940358),(8,140203236532414),(9,14631420108),(11,7563989327369485713461),(12,1148544913673560104),(13,1056889),(14,9408879932813133660200),(15,100609676443681),(17,540467143213645849),(18,65976469463065),(19,2596462902913688375564443291197465),(20,140200686117036),(21,1365185175439756402694),(24,1835104),(25,15033098265),(26,64986515060305552884154408),(27,123159731707929),(28,139652406165600),(29,16643981365),(30,12483674284),(31,1116978477548445729),(32,14610384314609596538926),(34,6715155305025688109081),(35,4685909879624235917343),(36,27041058674410566818938282057508791501346979520548),(37,1148554259522486392),(38,62642465764267981188646744037108670486),(39,17114521721),(40,1427420575756618841136429421203792480136765469),(41,487330542497219261398660118514996592435218),(42,262464748901864310168371920935),(43,13208413748962578186278),(44,860288142531305496),(46,1139511322648936488),(47,21104030033899525819814915468903809079),(49,1144032511308800025),(50,106115691282591),(52,89464975218441099283865638),(53,11363757363134139375636),(54,7932847631706153353351),(55,626465668670911046465966374937),(56,95792573155444075166372134549932660070433518839275529),(57,869295893823856680),(58,9335178528757761089576),(59,16980123822),(60,106115557081140),(63,1427420576919936763501675808695694864515784757),(64,106115154313268),(66,9195020328),(67,118209782210717),(69,9195003944),(70,9731907624),(71,140200551833772),(72,139100905914420),(73,1212550),(74,123153355808793),(75,123708011634809),(76,968387730009636996),(77,140202094542912),(78,9798992004),(80,1148557007630098484),(81,7748412838126312057478134301966387),(82,123155906043937),(83,314474553190408538990710325280),(84,1032479775090480891390486372381),(85,108313439240333),(87,1139547060267655288),(89,389300641935207681905832873525591345864708),(90,389300641935232441916208542080267184160785),(91,1148539963723669556),(92,864778000343506977),(93,828760199649271860),(94,62870636662084321626095751),(95,4422080338314117699579800034803847),(96,16711868456),(97,12953534641),(98,86871888109601),(100,4990047223805073543605530114949160),(101,1144053406526529657),(102,8301904129064263073949),(105,1148557008099860532),(106,314474552821352054828417916945),(107,93091752515156500069720089),(110,123155771826209),(111,16979533911),(112,285879038762283172226437646647798217747787434057744428),(113,519972726879294643526573287307989066514448),(115,968374534258720808),(116,113643491624270873227698231),(117,139104932773974),(119,21103644603739337658778825546034151455),(120,1121523864926076982),(122,136905707946024),(123,14020097521899533074492),(124,105015642783903),(125,1032480380771010924905849700397),(127,139103590424764),(128,1491011),(129,968374535534575763),(131,1013416031379972253),(132,1148554259522027640),(134,14942159953224739758086),(136,51177630859696522260670086447704023046),(138,628928550693744426818577080344),(139,1908776),(141,10000425012),(142,6936777500419930759220),(143,136903559970902),(144,1013416031379775540),(145,10000310324),(146,86443915016464795191918606),(148,9335183032362355581100),(149,136903559659584),(150,68177841807427),(154,123708212650024),(156,14647012062339440762884),(157,1396163716931960851),(158,70126220762169643533131816),(159,14362271799),(160,9799016488),(161,8301971695155180470431),(162,70126220915313475970310184),(163,16979968052),(164,74355948493304303359090835),(165,127557309030589),(167,139104932774017),(171,107599010100150317097590829),(173,117659959279767),(174,12483698833),(175,316950433490394291414176800813),(176,9076667382909312073768),(177,13208413752811003355174),(178,8560081975006121230376),(181,14429905055),(184,123709689544864),(186,140203236532417),(187,7932969247039175237672),(188,1148541615004549206),(189,118211392823431),(190,118210855846020),(191,824246153117728854),(192,140202430881951),(193,17047003262),(194,1843415),(195,933441852381119221437078872105),(196,1116979577060073505),(198,309521584181288422752305537053),(200,1139534415145738326),(201,140201625485471),(203,70124818836645489071497256),(205,21270224100671354094183299529998286870),(206,123709689528479),(207,77077581158981455400271924),(208,472950223541218124266982146088),(209,96718788507646094452449305),(210,96718788228420168440864793),(211,11437526295343385714710),(212,9187491964739139117108),(213,15100805279),(215,1148544913673281576),(216,1387177408666705956),(221,1148544910853832744),(222,84626320145663420233056273),(224,4237314471934754689756865842931546928125018140),(226,1032480683002407281767987191849),(228,2596462902913983654076761086853152),(229,106115154108456),(231,123708950962321),(234,614088385115902369151434391672),(235,114852675792889671651434541),(236,345765270793843881516741497837791062933535),(237,96718751479049958212427805),(242,38387859353240412939870237),(243,13826097243),(244,8560118007649551155240),(246,1148557009711014106),(248,4361183577693797820616581507719192),(249,8486470603907814309918),(256,74961702787801061480603768),(258,14093889002892570574913),(259,8376949639954820450423059371532335),(262,38388006706510022328950809),(271,100615985537158),(272,139101979811997),(275,15033376793),(276,9335065928873150455894),(280,11437526295343385714695),(282,8781573520375263109284),(288,11363716802699946532884),(290,95118829191208),(291,4095636594410358448172),(293,90718635196456),(294,316951037953304099828477124655),(295,140204712845502),(296,38388007003782237519675452),(298,1139547059193872504),(299,402914429056538945304408870666864053862406),(300,1026915284114505769),(302,1026915284114505781),(306,8412152194057900466201),(311,126456051998839),(312,4787163702715595939796693677932606),(314,100617059360808),(315,96218475716648),(317,100616522227752),(318,127005875298344),(319,127004801294376),(321,127558718595208),(322,945894393597824536537905635375),(325,140203706294462),(326,17114603680),(327,864792845494951977),(329,15503966423),(333,89464347790445215167488007),(335,316951038064002557775301566489),(337,117656200593472),(338,262462633466165444101101944862),(342,8560158545545769582632),(343,136903559790678),(344,869295894159401012),(345,7646785371613968966628890531782697),(347,8560118009300832780328),(348,1116998273120780329),(349,8560118003803140194344),(350,8560118009300832550952),(351,12953460776),(352,869298094524981408),(353,1806001728584532012),(357,945882908765635709908103430191),(358,314474552489432272435614572573),(359,115457138711704185628008527),(360,2596462902611752271252137837846553),(363,8458074321168365905515481684746257),(364,35559303350997453409726818239994363936),(367,2596309380212900475774468698144790),(368,945879886487989155487029649430),(369,940927521831035346569444827156),(370,8620910540316525224013882622099503),(371,1143985230362370113),(372,139101174472756),(374,140204713033943),(375,940873120095352198417036828732),(376,106114751782952),(377,16712015912),(382,130302598029444),(384,4686031507602916499503),(387,38388007003775639509983263),(390,15638241320),(392,1679508),(393,15638257704),(394,846779546632224820),(395,136904768413736),(396,140202833723596),(397,70126220726134249444401192),(398,136901614297128),(400,106115288719400),(402,15385530382119017570357),(403,72240992360238507778736264),(410,114852675792889672658165829),(413,117661770915865),(416,106115287646248),(417,11879702568),(418,8228216244057733849112),(421,11879456808),(422,101717106917416),(423,136901613223976),(426,106115691372568),(431,869295894293446696),(437,36876517584271886373928979),(438,14646976032994075500562),(439,12282388532),(440,12550823988),(441,12013690932),(444,1148541602051063824),(445,519972726879302066632230407426301267116063),(446,1387141674136010772),(452,316932297131006644580832747545),(453,103916265185332),(454,101715899752500),(456,846777896962129972),(457,846777896961998900),(458,828760198978109492),(459,846774597487591476),(460,846777896022474804),(462,1396149973036613654),(463,113945981437170503245029414),(466,2040001),(467,127008022691893),(468,34894779011852227190011070858672609295657010184236),(469,136345952116760),(470,8053940288),(474,855785096552431766),(480,869295894159228968),(481,138552827412576),(482,8523220010955307024424),(483,139102919336093),(484,7121298999746991915048),(485,112713230516264),(486,2596462902913983654076760952406047),(487,136902151184436),(488,1004420928229703839),(490,76773873955544700342730805),(494,68177841807384),(498,66527500754968),(499,115459191136309),(502,1148557008301383732),(504,2596462902913688551228468929945641),(505,8560329705974398378119),(506,11602063193991935350354824634216382410221104119837),(507,11363716796101333032979),(518,37726438434180851269477492429181854281590840442924),(525,14631420101),(528,103916399468596),(531,106115557072948),(532,106115556941876),(533,1139536064412590180),(535,63477898218318878034925729630801870886),(539,139100905775156),(542,4095636603756207259692),(546,316950433342644675346402902038),(562,138555176222816),(573,37783396506503285150490665),(579,963870386418819095),(580,77078356052838589326934068),(581,2596435651003786448242712707850260),(588,140202765910112),(592,76775497453693313842929849),(603,135254359744647),(607,17614360255194815450199064448174727207),(613,15100780689),(615,178125984538628),(617,229),(618,13245293703768039637030),(630,1468220762757849094),(640,9335160511064878801074),(641,1035945575865442438),(645,13208422760010325221414),(655,15053020595190753755202),(656,34897343598911519742936420233286181957614268956716),(659,13872528070710259417189),(664,1032478869355459468289835966483),(667,2150175606465101724096830399414301),(669,8377402724799867251619418779992086),(675,15385052987364376748073),(677,139104864624664),(681,138554371768461),(685,14093884498194371059791),(689,7424248318090267637324368723689510),(694,17047486590),(697,1139537163924217958),(701,131402243891334),(709,1044962121035686024),(713,14161658060),(720,1144036915261579422),(736,1144031961552986137),(743,4686036011203080994878),(745,13208332683068297371689),(751,7647018130938571280943393435738153),(762,1148524020670759033),(784,2596462901098639416655118619377684),(809,1139533865389334624),(827,936844939492425863),(837,107598678058758090038738980),(838,11437373174605322534943),(840,21270224085808818997920896526623907860),(847,11363757335096324431892),(854,869296436532379672),(860,13208364209366676987945),(868,11363649242107862130708),(872,1286291),(873,1794196),(881,9076694405056833142919),(887,1108012517094482124),(891,7181353014),(893,14905541226988472623148),(901,12349120564),(903,115457138711701986201788447),(910,1135037413527748780),(915,81922609283096),(916,1648386740299874350),(918,7896071240446439505981),(927,8523364137141049639047),(939,140203236532443),(944,138555177050236),(993,15503843504),(1002,9224385467181551575197),(1005,886400735498763035597200941135),(1008,74356022284786945529905204),(1011,2576165629565424313787410708422678),(1012,93091752515155400356765716),(1027,2596462902913688551228468728619046),(1032,14093889002892771967038),(1033,11437553318590417379350),(1040,115457138711705833821421599),(1041,7708107969703015867665382482886701),(1054,11437553313091718209561),(1056,1787965337157812228),(1058,1751958533056086060),(1059,1823994134176776196),(1060,3318039),(1066,3547445),(1068,1769972931565568044),(1069,871548476862227120910103732241),(1076,3481873),(1080,262470492037476332793191841836),(1083,3449113),(1086,3547417),(1087,21104030033899525819814915468903825468),(1094,3383583),(1095,3514655),(1096,3547423),(1101,93998705134287252797775901),(1106,3547433),(1107,15385156547615750807578),(1109,1783483730447679532),(1110,14499618272979467206722),(1111,1819512527466643500),(1112,1842030525603495980),(1113,14942340130748496445506),(1114,123707272642614),(1121,138003139313814),(1131,3547447),(1142,3547457),(1146,89464348038143194538647559),(1150,3252551),(1151,3318087),(1159,32039854998555396720312336),(1161,15101075613),(1162,106115288719412),(1167,3514711),(1168,96718788498638893922623505),(1169,93695551328666361425813529),(1172,14093884498194371297374),(1177,77078282130749906077515828),(1185,3514721),(1189,3416421),(1193,123159664599126),(1194,11806488233050628382752),(1197,3481959),(1200,7708078258839841491549495354630173),(1207,14499438108649850052614),(1208,4095636594410358423596),(1209,1013430326641557663),(1210,124826092412252981700476978),(1211,14093884498192089227295),(1212,74355727132364972410175540),(1213,38388006850631808615440409),(1223,314473344264642967556124311583),(1226,2596448046424512667958534423838752),(1231,9408974512256620175567),(1242,14020097521897922011165),(1245,1148541613997547665),(1267,55617340012335922936791142),(1272,38690090808141321588875284),(1275,963856087936049173),(1288,37783433390982034291671069),(1300,11363649248705133256724),(1304,4686036011203080773682),(1306,2596448046424069770453782051946525),(1307,178125984538633),(1310,2596448045819606860650316225044509),(1312,846777896961876020),(1320,833201118925619224),(1323,1135024762164027417),(1328,1010196854899879905402200621122),(1332,140203236532400),(1336,1035953266741813289),(1346,316950433490380760820528521248),(1348,1468287283748200454),(1351,15101075615),(1354,10537312308),(1355,26125523844275107789719531484160421034704033202193),(1356,4686036011203483729982),(1372,76775866172376164510892084),(1383,38388007003766291043885087),(1387,17114833069),(1388,68177841971287),(1390,15101288607),(1392,9150242661430939549736),(1396,792374717153412948367394447385),(1426,9408695262138332397718),(1434,96718788228420168440864797),(1437,115457138711705835902058558),(1442,3383607),(1443,1013416025473138712),(1444,14093884498192760234015),(1445,3416445),(1446,2576175535806817837663254319800352),(1450,2056340),(1456,3383679),(1458,846777897297674292),(1468,108203214782563847118823494),(1470,17114833084),(1471,9150310206077084893214),(1472,869295894763405364),(1473,2039992),(1475,1843422),(1477,1148524020133707828),(1478,314474552489432272435614580767),(1486,846777894210412596),(1490,2596435651003860257737006890909728),(1492,127008023134358),(1494,828760199582089268),(1495,1720525),(1500,623979815286658157105034461236),(1505,2629943),(1506,1112492474402766900),(1509,1843360),(1511,11363739315200122454036),(1513,38388007003775639375847484),(1518,846777895552704564),(1519,103366442246196),(1523,139104999710772),(1524,16980590653),(1525,2596448046424512667958534558154784),(1526,1761428),(1527,13134545706772720951337),(1528,16979828788),(1534,3416373),(1536,886458763716739102561779728391),(1538,13758603411),(1540,4686035998006323879967),(1542,38388006850631809420746777),(1544,17114800360),(1545,14094147636),(1548,3449209),(1550,702630265440608280),(1553,3383655),(1555,115457138711701986202050622),(1556,17046683745),(1560,9298230997419579539653),(1562,8523251547150365376647),(1564,93696437024583479221018649),(1572,1121498015665127448),(1573,11437553318590417354790),(1576,126458199482487),(1580,15570935944),(1582,1032473428561901739074327486470),(1585,11806488217657465503775),(1589,84672462872628),(1590,136354877857879),(1591,11363716799950899028004),(1592,16979959860),(1594,96718788507646094117044256),(1604,11437553313092724842521),(1608,2596457951153752788629761435336736),(1611,9298230997419579539660),(1613,93696436884977388666396697),(1616,124826313813702166018711574),(1625,1108013067185807526),(1629,1365185175439622160390),(1631,14093889002891697963059),(1632,96718788498638895331934237),(1634,139103723774005),(1636,5132058754258650952854116704108597),(1639,1720341),(1645,1126035161940942995),(1648,8080520668986331078804),(1649,135254830145686),(1650,174245675812417329786539773494813264371753),(1652,136353804632183),(1657,138553766912117),(1662,963857191810539654),(1664,1013418780964036744),(1666,115758484614792717451845673),(1668,117658348609669),(1676,9150553435095270719608),(1677,115457138711704186097508407),(1678,1204276),(1680,1148524020133584948),(1681,9076694401758298259591),(1683,127558449922184),(1685,115457138711705833821364255),(1702,125733008178428534619750462),(1704,314474553374930038865783070751),(1712,2576128491667288936085707345477676),(1714,9408956494009484279928),(1720,4259616578594857141790073091914923799635935276),(1726,14905446628855839596585),(1728,5131766578948289617982846881046548),(1729,114852638899398225093468220),(1740,115457138711705835902189630),(1741,127008693616775),(1742,9297978754048064987190),(1744,9298194926832661831741),(1746,17114603727),(1756,9371914363979785339006),(1757,4259926916280068527172523943010285430474522660),(1763,1139531116677685405),(1764,127557309071495),(1765,11437512784544503373843),(1776,886400735277397602011667947561),(1777,15503909014),(1784,950363987329343654),(1785,140204712845519),(1791,9932816408),(1793,122060220391559),(1795,1044962121102794887),(1802,115457138711704186634248239),(1807,96718788228421268288020505),(1811,17614319630945720700304928369056727044),(1815,1396146124343336982),(1816,314473344264642967556124303385),(1821,107598678076773038438522948),(1830,136892821864472),(1831,108203214755541699463929863),(1832,2596462902611752244225042985443366),(1833,4523294292652238978202860016558118),(1836,96718788498638895130607647),(1842,7261909810680282510471119617310798),(1843,945824880326280696910983061566),(1846,1148557009711014095),(1857,7010591510957521100935),(1860,8301971694054192439350),(1862,118211594346631),(1863,96718788228421267012968465),(1865,1148554258850832504),(1866,10330856742414945779720),(1867,1108003719927685279),(1871,15436906723),(1873,2596403464562838815329111993745430),(1875,936857587298787463),(1876,2040054),(1877,2040023),(1878,59489443499396471053103704625692139552),(1886,17114833101),(1892,1116998267214233625),(1896,9150409306713055330424),(1898,11437274089914821238809),(1899,114852675792889672121196597),(1902,871548476862227120909902413841),(1903,123708950970527),(1918,107598678076772488547999780),(1926,129757943177392),(1927,2596462902913688546723769589620777),(1935,1720453),(1936,314474552489265612859512143894),(1939,314474553190408538990576066592),(1940,1286277),(1950,140202833731774),(1953,114852638899398225093468189),(1961,11363649242107862032389),(1963,14130777965446639697951),(1964,14093884498192558989367),(1966,1761413),(1971,1144041864137384101),(1975,59488916131983744046693912907222417414),(1976,2089209),(1981,2040039),(1985,96718788372538105295929375),(1987,314474553190408538990575878175),(1991,1144050657679908961),(1995,314474553190408538988696821789),(1998,1761485),(2006,2072781),(2009,15101313229),(2014,38388006850631808145678353),(2016,15503843494),(2019,8523251547150365376678),(2020,8818588628804915822788),(2027,59488916131983744046680402108340305926),(2029,119860593524760),(2031,21270224098195474827458447551658123296),(2038,860288146021327007),(2040,2039991),(2043,119688342092259209330933804),(2047,9150598493085333971064),(2057,172884213794315999365151217887529065201710),(2062,1144019320927789214),(2065,140202833338525),(2072,123709756670111),(2074,1139547607807819828),(2087,86867257516055),(2090,316951036920110767672687640608),(2094,15101190303),(2098,127557241798831),(2102,1029997548557217048855180664870),(2104,846786653983331404975054176263),(2115,1035953266741813272),(2120,307042075775556673538286297134),(2143,123153423196184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c3ea905d02e1 0x167c5d78e8880fb 0x11942058c0d1432 0x8c012865900de) (w 0x1efc3b78c11156a 0x254022803b05e6 0x8e01d82f3062e 0xec1d2828f1705)) (q (w 0x6aa011c023004b 0x6ac51240458416 0x3fc4011406f95fe 0x32ec63740238076) (w 0x27aa04ac3630702 0x2782099c9cb1812 0x1d44e4417189a6 0x27b43df80510ed6))) (q (q (w 0xec17989d913ca 0x401189dd05ce 0x6ae1d289d680a3 0x6fe75e8e6d0631) (w 0x2f2c08281df0c41 0x40a78be90b7e 0xc946a6414f8076 0x102c41487cb0e3e)) (q (w 0x2ebc0a78465192e 0x1e2c227876b0ede 0x27b43df84d30b3e 0xc417989d702e2) (w 0x4fc01d83a50046 0x3fc44ea414f8002 0x8c0d5803a83a3 0x113c03f89ea83a7)))) (q (q (q (w 0x5c4726878b00a2 0x74c01882e70c3a 0x3dec4f1879d13da 0x401189dd0076) (w 0x275432c814e8003 0xbcc00087c7063a 0x742000c0230076 0x8c01d80250736)) (q (w 0x372428140018002 0x3dc400040238a22 0x15cc58f40018076 0xee0c88aba804b) (w 0x14635280550d4d 0x2bea02ac275076d 0x13c55a403b8076 0x1dec39f407f954a))) (q (q (w 0xab415b803507e6 0x9f418982bf0642 0x2c840278af2806b 0x2ccc0278afa829f) (w 0x105438380f68323 0x13c51740f78002 0x13c55d41d39442 0x13c58541dd9596)) (q (w 0x13c57541e395de 0x1e1412041f5959a 0x8c401541fb8002 0x204c4b0869f18de) (w 0x102c0008785089e 0x21c432e89548057 0x1f2c16786071ae2 0x6c33c815e83ff))))) (q (q (q (q (w 0xc2c54c415f8002 0x229470a8069061e 0x1ef44bf8b611316 0x400d87850f1e) (w 0x10041c040698f96 0x846000878506ca 0x2bc201dc03b15dd 0xea109cb17009e)) (q (w 0x42f48031030a 0x88e0c28024843b 0x2bf2112c18515f5 0x614018406380c6) (w 0x8b600085e90457 0x1d41ea83e71991 0x4c3ec90310ffe 0x9f43d98cb30b26))) (q (q (w 0xcec08b8fad0452 0x17a40188805045a 0x8a203ac48f0002 0x1d4031804f003a) (w 0xc410e8223044a 0x4a03ac0010bd2 0x3e7479486d10132 0x51400940999b8e)) (q (w 0x516149864d0c8e 0x366a10ec5e90001 0x3ca4368809d0282 0x42f380748447) (w 0xc443bc86ee80eb 0x8a2117c1050b7e 0x3602118c0010736 0x6c2698af10d8a)))) (q (q (q (w 0x1ecc11780010f1e 0x17a40188231154a 0x8b40128cc500ea 0x6fc01840758002) (w 0x1d457e87ab0bd2 0x41168025198a 0x1d6000822d14ae 0x2bd20dfc4d315e1)) (q (w 0x37c01d422f95b2 0x8fe000822b0463 0x1c8c1318301085d 0x90636187910036) (w 0x2024038805302cd 0x1bec07180511092 0x1d8c3b28367050a 0x7941088a35092e))) (q (q (w 0x7dc06b8ae90fd2 0x21f4476810f0812 0x814611898b10aa 0x1e143de897f16c2) (w 0x14e000801b0f22 0x1484408875f0fb5 0x1c622782051a36 0x3f5c06bc72109d9)) (q (w 0x225c45788ff00a2 0x23f449d405190b2 0x1a942b08e650c62 0x2044718875f0fa2) (w 0x1c8c1428453101a 0x1ef44bf8b611846 0x43c8801b0f0a 0x816514805081c7)))))) (q (q (q (q (q (w 0x235c1cd8c9b0451 0x6c3c287bd1316 0xa0a108c0010f22 0x7ec1024243861a) (w 0x25fc611898b10aa 0x1e4400d87850f7a 0x3dba0fdc6790002 0x225c47d85931512)) (q (w 0x4144b785bf0622 0x10c1218af103f6 0x1b447948141013a 0x25fc61180531402) (w 0x1e4400d87850f7a 0x43298211045e 0x14e00085e7047e 0x8fc02980df01c5))) (q (q (w 0x1d410e822d0002 0x38e269842a80a7 0x402986bf045a 0x614566405380ea) (w 0x40968ad103f7 0x411580e2825b 0x3174848825681c7 0x23d41fb8efd0a82)) (q (w 0x8fc071823917de 0x262c42a88a5025a 0x2d8412089811296 0x1b0c3de897f1846) (w 0x43c8801b0f0a 0x1d410e812d00a6 0xe6027803880a7 0x167c3358ebd02f1)))) (q (q (q (w 0xe432980df15fa 0x14e10e80530002 0x2c24000818514ad 0xf42029c053043a) (w 0x13c50040758c9a 0x183453040e3941e 0xe45478aee825b 0x7ce0f98af2840b)) (q (w 0x2d542c987d50025 0x2882108c3111dbe 0x614115cabb151e 0x8140e9422d8062) (w 0x87411641dd83ba 0x2102c0010bce 0x1c1471d422d8bce 0xafc3a6422f866a))) (q (q (w 0x9060c28aba847f 0x26a46cc871f047e 0x6c2308c8911ae 0x167c08b80010f1e) (w 0x22d404b82408487 0x401882430483 0x816102821d00a6 0xa8c121c04f00c5)) (q (w 0x106a102c001040a 0x812124c0230c6a 0x842102c0010bce 0x110c00842118416) (w 0x288410889f684a7 0x70212bc105030a 0x7245a586290c5e 0xa7c22a88e50de6))))) (q (q (q (q (w 0x1e1400d81eb0346 0x43c7810f0816 0x5e45c3410f8f96 0x96e01c8afd0622) (w 0x8b40fd810f04ad 0x96c029821d040a 0x414116821d0002 0x702087c21d0062)) (q (w 0x18a43178b4b03f6 0xa7c34888e50de6 0x43c2801b0346 0x31640a141c18816) (w 0x3b7c0a081170b3e 0x2884108820b0232 0x7040a1c1851402 0xb8c34083a88383))) (q (q (w 0x2d845fe8b4b06fa 0x238c47285430c52 0x115434881e51f0e 0x1e1400d81a3053e) (w 0x1f2c000878f0816 0x5c1df41e583ee 0x110c62c808b02fe 0x185c31b81c90026)) (q (w 0x2e1c000878f0036 0xc4c13e87b31f82 0x22d40c587cb03e6 0x6c3c281f70c42) (w 0x614510840b0002 0x7ec10e81c103ca 0x14c102810f045a 0x25fc224840c802f)))) (q (q (q (w 0xb640af860b0c26 0x6c35f8bd30f7a 0x43c7840b0f0a 0x61400b81bf0f96) (w 0x7dc31086f703f6 0x6c3c2821d0382 0x814205810f0002 0x874018822d00a6)) (q (w 0x22e3218b86802f 0x61457e81c183a6 0x5c000821d03c6 0x13440bc41e5845a) (w 0x267c5c3801d0046 0x61408b859f09a6 0x7941c4801d80fe 0x1f9400d818515fa))) (q (q (w 0x8b400b81e300a6 0x8140fb8001043a 0x7ac245801c82f3 0x61457e90231442) (w 0x102c3f287850036 0x78c0bc80e30002 0x814116810f002e 0x5e0298001043a)) (q (w 0x43c7847b037d 0x5c115801d830a 0x902087c18500a6 0x5c00e8001041a) (w 0x2802087c10f00a6 0x7455d810f1226 0x7600b8053030a 0x289455481531bc5))))))) (q (q (q (q (q (q (w 0xa92087c6c514e2 0x8e40348b3b0362 0x21c6718a050c2e 0x21543c7801b02a6) (w 0x43c4bf8b611316 0x22ca043c7b50002 0x22bc3828c271cce 0x1a40e281b1054a)) (q (w 0x21c51281538472 0x26043e5878f0036 0x25fc5b0898b10aa 0x2aa2043c001021e) (w 0x1e3c00d808702a6 0x262c42a89810f96 0x4087897f16c2 0x400e8226810f))) (q (q (w 0x4a00ec0010bce 0x6042428fb31e7a 0x54e031810f8c86 0x61457e89bb137d) (w 0x11ec10941798b3e 0x77401c8ce909a6 0x74c32c87b902a6 0x7400b80530002)) (q (w 0x31441298ba482a7 0x84c11c847b0eba 0x26c269840b03d6 0x1e1400d80630072) (w 0x14c0a980010cb2 0x4113801d002e 0x7fa00bc0010bce 0x25fc4768b61040e)))) (q (q (q (w 0x1ef40af860d1316 0x278c843867917a6 0x4cc0b884d3028a 0x27944ec87850036) (w 0x1f2c3f281170f1e 0x277c000804f13da 0x1ef200ec017030a 0x6c2698145210e)) (q (w 0x13c4f6878f0f0a 0xe600b81170002 0x27244da89971832 0x5c000804f13da) (w 0x25d4079809480a7 0x235c42a8c231802 0x262c4bf867913e2 0x51401c89e3210e))) (q (q (w 0x27541b1817109a6 0x6c029818b02ee 0x1f2c08b878f0f0a 0x277c000804f13da) (w 0x5c00e89d7030a 0x27541b181d880a7 0x402789ed006a 0xd600b89cb13be)) (q (w 0x308c5b082ef01c1 0x25fc382845b1696 0x57c12885cf1302 0xd44f190870f7a) (w 0x27944ec87850036 0x272c31187cb0f1e 0x402789ed13be 0x61400b84d302e2))))) (q (q (q (q (w 0x14c00b801d13ae 0x16542c481e6803b 0x1c0c382874901c2 0x4b473287ed0e3e) (w 0x10445882cf11fa 0x19e45a58c2316c2 0x421c4c0897f049a 0x51401c89d513c6)) (q (w 0x27643c2801b02ee 0x1f2c08b878f13ca 0x44ee804f13da 0x105c4e48403082a) (w 0x5c420589d7057e 0x40a020c01709a6 0x393c0588119024a 0x65c028809d135e))) (q (q (w 0x118c4488c230396 0x25fc4ea81f10886 0x1ef46a885cf1316 0xd44f190870cf2) (w 0x1e3c4f287850036 0x134c0b889d7022e 0x277c4e586231e52 0x44ee804f13da)) (q (w 0xfe44ef8041002e 0x27242058403082a 0x61400e8017082e 0x3f7a00ec01713ba) (w 0x5ac0a289d5210e 0x1e3c3c2801b09a6 0x5c08b804f13da 0x11c4e580dd0002)))) (q (q (q (w 0x277c000804f13da 0x11c4e58099002e 0x27ac000804f13da 0x277400e818513be) (w 0x8f47fb4035802e 0x31bc17288410016 0x308c089810b1802 0x19e44f888d710aa)) (q (w 0x421c4c5897f130e 0x134c0a2803913c6 0x27643c2801b02e2 0x13c4f6878f13ca) (w 0x5c08b800113ba 0x27544e481b706c6 0x27ac01a89d70196 0x5c4ee804f003a))) (q (q (w 0x1c54250400b8002 0x4c25a87c300ca 0x10c46e3820900e6 0x2774027800b0442) (w 0x275c15f81170002 0x5c00e89eb006a 0x31bc3878e268017 0x21545b0826b04da)) (q (w 0x25fc1cf81130216 0x421c3de89f11316 0x5c426983a713c6 0x27643c2801b1392) (w 0x1184311878f13ca 0x5c000804f13da 0x1dc83280128083 0x272c0208221078e)))))) (q (q (q (q (q (w 0xafc06589d50016 0x4027803513ae 0x6144ef89eb022e 0x2e00b89dd003a) (w 0x97c0b180d700ad 0x2104076814102ca 0x2164455823311f6 0x30047a982e50222)) (q (w 0x19e446b88551846 0x421c4c5897f130e 0x1e140a2803913c6 0x13c4f689e513b2) (w 0xafc08b800113ba 0x10041b1801713c2 0x27541fc80ff0826 0x272420489d70196))) (q (q (w 0x13c00e89eb0016 0xd6000801713ba 0x69c7a981391155 0xe7c46b885504d6) (w 0x278c84387bd1316 0x272c3118461074e 0x27544f08363006a 0x104c4eb80cb01fe)) (q (w 0x6c4e484010812 0x1e3c4f289d90f0a 0x27ac000804f13da 0x277400e818513be) (w 0xd600583f9002e 0x162400987d917d1 0x1b440a0817d0a2e 0x27ac08b8f9d1e52)))) (q (q (q (w 0x740058035002e 0x522005c01713ba 0x136404e401d86ee 0x45c0a08d271b36) (w 0x9f402c801c806b 0x3164009401d8f66 0x26bc4b9808d0b16 0x279408a80d503be)) (q (w 0x27542cf8805022e 0x33144f58035003a 0xe600b80010016 0xe44e481190421) (w 0xd40db8b4713ae 0xf1201cc01713be 0x26bc04f808d04ba 0x77c0f780c5035a))) (q (q (w 0x102c0e48cfd01fa 0xddc4eb83bf08aa 0x25c3d9827d00b2 0x272c3168acf13aa) (w 0xd400780150072 0x171c00d89df09a6 0x27ac3e580010f26 0x178c00b800b198a)) (q (w 0x86a007c00b0002 0x4c146834b180a 0x5d45348035133e 0x134c08b8757035e) (w 0x3c4f690bf002b 0x5c0058001198a 0x1ac0ca8954801f 0x1e1400d860b01c2))))) (q (q (q (q (w 0x5c4f289d90002 0x10c08280028073 0xe44e4821f0422 0x360c76b89cb0e0a) (w 0x275c4bb840b0596 0x23b44f289d9012e 0x308c5a5898b10aa 0x252c0ab897f16c2)) (q (w 0x6c3c287bd1302 0xf743e586790f26 0x252001c001002e 0x2d1c4eb840b12c2) (w 0x27541b18d2b1802 0x27943e585310006 0x235c0b8867907ba 0x26045a5898b10aa))) (q (q (w 0x1ef44bf8b611846 0x1e1400b89df07ca 0xe00087930036 0x27b45c3899f0491) (w 0x167c06f84d30006 0x2c2e3800113be 0x5c00789e3022e 0xe000800b0bc6)) (q (w 0x2e00b818513bd 0x26044898c1d0a8d 0x1b1423d87bd13ae 0xc3c2801b02e2) (w 0x2c4ee83dd0f26 0x2e00b89df0002 0x1242ad885b067d 0x26244a188a512e2)))) (q (q (q (w 0x216444b8845116e 0x26045a580f700d2 0x8e44c588550362 0x188c494801713ca) (w 0x1ef44bf8b610016 0xc00d87850d8a 0x28a007c0010f1e 0x274364825f029a)) (q (w 0x28dc010802d0532 0x188c0078bef099e 0x3a3404387050fd6 0x16c423d8547038a) (w 0x2d844a588a513b2 0x23e400589b512fe 0x6c44f280691162 0x3dc11c898b10aa))) (q (q (w 0x1b143de89811696 0xc00d878513c2 0x5c02789ed0f1e 0x4a007c39b0002) (w 0x16c41888ce11d2e 0x275c4e587b10412 0x2d244f1810507f2 0x61c5e78c6f0056)) (q (w 0x26d44e4800f13aa 0x235c11c800b13ca 0x26045a5898b10aa 0x1b143de897f16c2) (w 0xc00d878513c2 0x277402789ed0f1e 0xe0a007c001002e 0x11543118cbf199e)))))))) (q (q (q (q (q (q (q (w 0x32c0b589d71396 0x27b400587850036 0x16c400b8001009e 0x27546678bce8043) (w 0x215411c85b10042 0x1ef44bf8b611316 0xc00d87850d8a 0x5c02789ed0f1e)) (q (w 0x278400789eb0002 0x178c269801713ba 0xaf2000c00b0002 0xe1da82bb1fda) (w 0x2e00084371001 0x2bec4f58225006d 0x304c3be8396801f 0x5e0008a95086e))) (q (q (w 0x454a8b550015 0xd8411983968017 0x25c41308c4b052e 0x208c1fc83ff048e) (w 0x235c4528b4b10fe 0x262c4c082b311da 0x40454c87bd0dea 0x20a43cd87cb0736)) (q (w 0x860008781089e 0xae2d4860b0151 0xb61b9811b0729 0xe600083410561) (w 0xb2020c89b1da9 0x188c1e6402d8002 0x11e0008c128087 0xb32024cb450a75)))) (q (q (q (w 0x394c2ef40518c22 0x14e22786c304ce 0xc5202bc17d0a2d 0x272032c0010842) (w 0xe42034c0830112 0x41ca406b8002 0x1de000839280e7 0x2452043c001079d)) (q (w 0x421340898002 0x2660008396812b 0x2a5204dc0010731 0x408d409f8002) (w 0x2a6000838a8147 0xe32058c0010245 0x41b740c58002 0x35600083708197))) (q (q (w 0x294206bc00105d1 0x45b240dd8002 0x3ce000897881db 0x1e207bc0011891) (w 0x45c040798002 0x3fe0008b8a81fb 0x202081c0011739 0x45d640818002)) (q (w 0x4460008bb88217 0x24ca048c0010121 0x41b641138002 0x28600080a0822b) (w 0x99205bc001016d 0x405d41198002 0x1600080048177 0x2f9a08dc0011481))))) (q (q (q (q (w 0x463541238002 0x4b60008c70824b 0x40d2099c00117e1 0x455c41398002) (w 0x52600086ac828b 0x34a0a9c0010911 0x45e240d38002 0x57e0008bdc82af)) (q (w 0x51a0b2c00107d9 0x468e41478002 0x5de0008bde82d7 0x1f820c0c0011a41) (w 0x439341878002 0x65600081a88317 0x10a20cbc0010e15 0x409041a78002))) (q (q (w 0x6a6000834e8243 0x92a0d6c0010681 0x400f41af8002 0x6c6000834c803f) (w 0xf220dbc0010489 0x40cf41bf8002 0x176000805c833f 0x39a0e2c00103d1)) (q (w 0x40b040e78002 0x476000811c82c3 0x2082000c0010375 0x21c09041bb9eae) (w 0xffc207843c83b3 0x77643f85cf1532 0x113c0d18bc31245 0x79e0d48b8283cb)))) (q (q (q (w 0x30e20f4c1ad0241 0x119459741ef8f36 0x1d8c26a850a83e3 0x2be20f9c79b100e) (w 0x1f2413841fb855e 0x2408a8a3083ff 0x45604f8dfe8013 0x22e429b8edd0679)) (q (w 0x216461387211166 0x250c1358071115e 0xb6c1fe8c2316c2 0x28f44bf8989073e) (w 0x1e0c074898f0c46 0x272c15c89c9089e 0x27a44f0908713ca 0x45405c810113aa))) (q (q (w 0x1e5c35088051f1e 0x50415e407189a6 0xfe408b825f02ee 0x28f41958053073e) (w 0x1e0c4c780e90c46 0x421c4e589c9089e 0x1c44ea89e913c2 0x20147c781150172)) (q (w 0x275c26987970d42 0x1e3c3cd8ab080a7 0x504062831a80e3 0xcac0b585bf013a) (w 0x49c65088e318c6 0x3e3c02989e31752 0x188c4ea85b1100a 0x272c4eb81171eba)))))) (q (q (q (q (q (w 0x1e1c7a140b98572 0x1b14042813c822b 0x3e0c074809d0656 0xfe4471897f02ee) (w 0x1b5c09387e71942 0x3d7402989e31752 0x27844e580a50c46 0x2e44ea89d713d2)) (q (w 0x134c2d888051f1e 0x2cba029c03113ba 0x181c5c640a58bd2 0x220c19e817301a2) (w 0x71c42282c3116e 0x224463a8dcb1c5e 0x26a420788e311ae 0x284479084451942))) (q (q (w 0x1e1c3118b490086 0x2c4c515844f025e 0x1f2c01b8ab11646 0x10e269820300e2) (w 0x5f457082550a2d 0x45c7ae816b00e3 0x328447181a507f2 0x2ac4515812f0c46)) (q (w 0xde02180a5006e 0x5dc7ae811700e1 0x134c08c80368087 0xdc2f48af8806f) (w 0x14c4028f8f1d92 0x380c04e40378062 0x5ec1a240539eba 0x3e74051818b00a6)))) (q (q (q (w 0x14a038c9dd17da 0x2fb47ce80a300ea 0x2be2052c03700eb 0xdc03880a5044e) (w 0x1c60c585be806f 0x272052c5b11d1a 0x29205cc1770236 0x46c12c40a5844e)) (q (w 0x28c058809c81a3 0x2c40d7807281d3 0x27405181868237 0x6c4073811b1a32) (w 0x1ed405289e90232 0xde26980370196 0xde01b895315f1 0x274051814d030d))) (q (q (w 0x32c0d880e70236 0xdc01840a58f6a 0x3540688064806f 0x45c15e406589a6) (w 0xf41788277096e 0x1dc0ab809d01aa 0x69c0db81af02ee 0x3460d6809f0072)) (q (w 0x5dc0be88c30245 0x48e7ae81ad01ae 0x19c09ec1ad06bd 0x3d740a0809d0246) (w 0x6b44f580d702ee 0x26e0d7809a80cf 0x48e0bb818b013a 0xfe40bb814100ad))))) (q (q (q (q (w 0x15f45a581170fe2 0x1f2c5a480511342 0x4a02bcf5d0c22 0x14c0bd86470796) (w 0x5dc091814102fa 0x9dc09e40539eba 0x16c40384123810a 0x9dc063806c80e3)) (q (w 0x1e4038808502a2 0x2e2029c1ad00a6 0x32c3da80e702c2 0x15c4e5406d835a) (w 0x1e0c0d6801b00a6 0x19c06889c913c2 0x14e269806d13aa 0x15e04e80b10135))) (q (q (w 0x3540db81230079 0x6bc04e809f00ee 0x6b40d3815f0072 0xdc11380528073) (w 0x14e0bb8056807b 0x278a01ec03d0061 0x394409382671bc6 0x235c311846105c2)) (q (w 0x1ef44bf8b611316 0x272a02bc01b0f1e 0x1e0c362805700ea 0x15e269811913c2) (w 0x5540a68f5d0139 0x32c3da83550772 0x46402b89d50292 0xc4269803d006e)))) (q (q (q (w 0x21413f813c807b 0xf601e895280af 0x1c1c38280b5121d 0x2d2c0e387ed0abe) (w 0x26a44d0816f1122 0x11845a480511e42 0x1e1c3e58623025e 0x14630881f9104e)) (q (w 0x19e7ae8ae103a9 0x28ac03380a30b7d 0x45c01c8a0b00a2 0x2cbc5898b2315c6) (w 0x27a40368ab10b62 0x2be401b84d3160e 0x27a45838119007a 0x10a01cc4d3007a))) (q (q (w 0x2c1c08c80d7035a 0xe401e89e915f2 0x30401bc4d3006e 0xfe40ab80f48073) (w 0x80c41781a90392 0x7ec3cb811f0f96 0xf63dc89dd089e 0x1f1479383f902ad)) (q (w 0x6a404f803d0cb6 0x2bc408f87870406 0xdc17984d313ba 0xbcc01c8abb01e2) (w 0x9ec074403d806e 0x5fc07980438776 0x3c2028c0cb0236 0x360c4cd88ed03b6))))))) (q (q (q (q (q (q (w 0x280439687870c22 0xe455d811f15e2 0x134c01b82f3007a 0xdc0608aee8073) (w 0xe601b83a50072 0xfd201bceab006d 0x7940f990550e0a 0x1e1c2088c91169a)) (q (w 0x113c36088290f96 0x4644ee403d84ce 0x134c01b8aef0072 0xe62a589ea806f) (w 0xdc2f283ab006d 0x6c413d8e8280cf 0x9ec048805280db 0x502038c1b104ea))) (q (q (w 0x51c1a182bd02d6 0x79c0334075822e 0x278408a89c88123 0x341465f409b89a6) (w 0x113c1ce8c4b0b9a 0x1c5412c40b184ce 0x134c794800b002e 0x5e08582588017)) (q (w 0xfe404c8f6704b1 0x1dbc3b890551e3e 0x278c3748ea904ce 0x7f42698f7b100a) (w 0x1874417800b1392 0x1dac05487fe816b 0x74205ccea91706 0xdc4f580b9016a)))) (q (q (q (w 0xdc01980670122 0x2d409c8ac8816b 0x1b0405840b580ce 0x134c4f089e30cf2) (w 0x3dec7ac89a911ae 0x24401b861d03a2 0xcc05a882700ce 0xcc4eb4091806e)) (q (w 0x26201bc0370122 0x17143be80ab05ea 0x19a048c09f008e 0x2c5201bc037074a) (w 0x19e2698b130856 0x51201bc0370061 0x404a021c0cb0086 0x61401b40ab8c26))) (q (q (w 0x2d62698af10163 0x3063ff80a90b7d 0x2e0c754876b0ede 0x2c5405a85c700ce) (w 0x1b0c672406789a6 0x5c2063c01b0f32 0x2812068c0b50bce 0x1f40ef88e31982)) (q (w 0x1dbc512806f168a 0x3aa40dd839d0ed6 0xdc32c81e704ce 0x113c4148f7b161a) (w 0x2c4c2698171026e 0x134c03380b501a2 0x19c7f88aa880cf 0x19e26980d11626))))) (q (q (q (q (w 0x2c4c03383a5157d 0x8a2033c4d301a2 0x6c117406f830a 0x277203ec6bf0f06) (w 0x1ff205ac037030a 0x21c2068c01b03fe 0x18a40ee80d780fa 0x2a642e78e150ace)) (q (w 0x2d844a58455131e 0x262c476895512fe 0x1ef44c08b4b03ae 0x1f2c00d878f0f06) (w 0xda41bd40e780ce 0x6e402683a100fa 0x252c4c588d701ce 0x1f2c4c08b4b03ae))) (q (q (w 0x25fc5b08f59089e 0x1e3c03387830f7a 0x40740df404d8036 0x25c4ea407d812a) (w 0xdc037800e81e3 0x24455400f8736 0x38c472c80e71c2a 0x2d844c588ed03d6)) (q (w 0x26045a581d712fe 0x6c3c787830f7a 0x25c2004c0670f96 0x1d941b480fb01ae) (w 0x1bd43178629061e 0xb44183883d03de 0x262c46b839b0202 0x1ef44c08b4b1296)))) (q (q (q (w 0x6c3c780670f06 0xb04066406f8f96 0xafc0d68217034e 0x28043968e1e819b) (w 0x262c51088ed008a 0x2d401b87bd009a 0x19c3c1878f0036 0x2aec2278af5159a)) (q (w 0x39e0b5803481af 0x35c35f86c515e6 0x2c40078067006e 0x15c03c8052801f) (w 0x8fc57981ad0e5e 0x1bc35e86bf0d8a 0x19c2cf8a8f1442 0x3c247803b016a))) (q (q (w 0x3e05880370cb2 0x1c0c38f82331b75 0xfe4786874d01da 0x115471881a30656) (w 0x262c47680370b3e 0x25fc5b089811296 0x6c3c787830f7a 0x24a01dc1b1022e)) (q (w 0x3e4036805781d2 0xee02e803b1442 0x1ffc04185fd017d 0x3eb402b8715170e) (w 0xcac1fc89bf01a2 0x115471881a31d1e 0x262c47680370b3e 0x1e3c3c187bd0266)))))) (q (q (q (q (q (w 0x672037cafb0036 0x1bc5108add1f5a 0xdc57d8aa50076 0x3f1c0a587fe8077) (w 0x1740d8827d0252 0x1af435f86c5004a 0x2a94065859f0076 0x19c05a803715f6)) (q (w 0xda012c0b1001e 0x1b404e403b8286 0x2fac08d844302d6 0x6c0d8803b0822) (w 0x7c06587830f1e 0xda01dca21154a 0x24510806f808a 0x3c0128af5016a))) (q (q (w 0x1b5c62c40938162 0x4c5798069017f 0x73c070816b12e6 0x26fc309860b041e) (w 0x2804396892117a6 0x25540eb803b0126 0x23b45a58c2316c2 0x262c4c0897f1442)) (q (w 0x6c05a87bd0012 0x2b3403387830f1e 0x3c552801f15ea 0x2c455d80250f96) (w 0x442004c0370b3e 0xedc01a82230146 0x2bcc0d887b304fa 0xdc00486bf0d8a)))) (q (q (q (w 0x3c55280cb00ce 0x2c455d80250fca 0x2c40078aa5012e 0x9640354009806e) (w 0x9609c8ac6801f 0x7c405880eb15f1 0xd600480370cb2 0x182c383830f01dd)) (q (w 0x10401381c90c26 0x224083403b9922 0x3e5c222803a8083 0x1e1c3e588290822) (w 0xee230812f03c2 0x2405881e715f1 0xce426589be80d7 0x20a40f5806b1d46))) (q (q (w 0x7ec01a80b5006e 0x1ae23080090162 0xb0407e80650919 0x85c0d380cd032a) (w 0x121c0358abb010e 0x2be405a8805154a 0x2c451080370012 0x2457c8ff1008a)) (q (w 0x4aa032c0370162 0x19c01a8a210076 0x7ec3cb8af5159a 0x2457c8ff1154a) (w 0x2c40328a01016a 0x19640fb803c80d7 0x76455d403d806e 0x280403581e7007a))))) (q (q (q (q (w 0x2b34033803500ca 0x3fc455281fb15ea 0xdc05a800915f2 0x63c45340098162) (w 0x2fac43f80e1006b 0x272404d84110c26 0x308c5b0882300de 0x272c31288ed1696)) (q (w 0x173c4c5898112fe 0x27643cc87bd009a 0x279403387830036 0x3740d889d5089e) (w 0xf600483dd0f96 0xf4026c0e7210d 0x272a01ec4d3006e 0x2d841ee897700de))) (q (q (w 0x6c3cc87bd12fe 0x2fac01a8d6080cb 0x184c4c0844f1eb2 0x262c47684110596) (w 0x6c3de897f16c2 0x744f140358f32 0x2554036809d01c2 0x32c00f80590236)) (q (w 0x184c305803513aa 0x272c03289c90136 0x27943e5897703ae 0x23b401e89d907ba) (w 0x308c4c08b4b1316 0x1e0c3de897f16c2 0x6c004879900ce 0x272c69580f0803b)))) (q (q (q (w 0x741ee89d703d2 0x1e643de897f16c2 0xdc03387830036 0x134c026401d8012) (w 0x764f48037003a 0xd600e85e70011 0x3ffc10d82fd064d 0x3c343a6800d010a)) (q (w 0x3eb402b8b871796 0x4cc1a1859f022e 0x24201ec1ad028e 0x27c19e81b3019e) (w 0x282c42c81691172 0x66c18183f9081e 0x303401d81bb088a 0x28ac0c4862d12f6))) (q (q (w 0x2b8c591879900ce 0x1f2c2278009026e 0x2ac0e4404d9052 0x10442228f271922) (w 0x243cc8a0b007e 0x1f2c2278ae31646 0x19641480670f0e 0x1ae58e80e7006d)) (q (w 0x1942088723004d 0x4dc01b80451416 0x1ac41487cb0012 0xf45978027809a) (w 0x2ac40d68ac7006e 0x13600e80350362 0x51c02b827700e9 0xdc32c81f100d7))))))))) (q (q (q (q (q (q (q (w 0xd4026802700db 0x27c5054027803a 0x1be1fc841100ee 0xa03ac0e90b7d) (w 0x45c03a827b010a 0x28ac76880430ede 0x32c08d806f181a 0x1b440280271562)) (q (w 0x2400e8035009a 0x1c742d08b868007 0x20142cf81170e9e 0x1f400ec4d3006e) (w 0x1f942e388050736 0xdc0f482bf00da 0x7404a8052804f 0xafc01b81e90396))) (q (q (w 0xc56380271562 0xd4026806d0fca 0x22001c0090b8e 0x7600485e707ba) (w 0x2d847ac862b0041 0x1e0c36287bd12fe 0x6c004879900ce 0x25cc05f8fda8043)) (q (w 0x83c0e7806913c6 0x182c4d7816b01c2 0x272404d89210c26 0x23b401b859f008a) (w 0x1f2c0eb8c231316 0x27944ec89811696 0x2d8400e89771396 0x1e0c36287bd12fe)))) (q (q (q (w 0x2400d879900ce 0x2752013c01f12aa 0x17a010c09f0042 0x27544e480c70822) (w 0x19c3c186c50042 0x9c4f289d90012 0x1ef400e898b11da 0x19c3c180030d8a)) (q (w 0x179c004801b0f32 0x8c41e1401d8012 0x2401b85c70cb2 0x28dc3454021803a) (w 0x23e4423823b0532 0xae2013c8b1115e 0x4844eb4035951e 0x275469589cb006a))) (q (q (w 0x1ef44bf8b61006e 0x19c3c180030d8a 0x8400d80090f32 0x25c4eb4021803a) (w 0x7600e8021006e 0x47404c82f504b1 0x86269809f036a 0x7201ac0890241)) (q (w 0x27a400ec0090bce 0x86c05686768087 0x2e1c5e581971ffe 0x4cc2cf8fad00ae) (w 0x381a026c147025a 0x2c74092809d0dae 0x99c0b480070b4a 0x66c19589c51416))))) (q (q (q (q (w 0x25ec7de803b0376 0x28ac0c4815b0c5a 0x2b8c591879900ce 0x20a43e5844f026e) (w 0xc15c804d165e 0x171c0218ab1091e 0x1e00e80370012 0xfc032832d05bd)) (q (w 0x1c0228829089e 0x123c15c804d165e 0x2ac409b8003006e 0x1e0048043003a) (w 0x2ca01dcbcb006d 0x223c71d8efd005e 0x41b446a894b05ae 0x2c7433c82671246))) (q (q (w 0x1d2c35e86d70e06 0x4dc5718b230e9a 0x65c007402f8f0e 0xd4c25584ad01aa) (w 0x6f2007c4d30186 0x16cc43e85bf020a 0x15dc40a86571352 0x2e1c007802f0e3e)) (q (w 0x1e642e38067100a 0x2cbc3e58043026e 0x1184004862d015e 0xc4898a0b1562) (w 0xec10c89c50b3e 0x1c56380371456 0x1c5638a8f003a 0x82003c037003a)))) (q (q (q (w 0x3ef41fc89c5042a 0xdc0058b2f181a 0x2b403480bc8017 0x5ac006821b0692) (w 0x15c33a8147025a 0x3032006c59f1f5a 0x282c0068b2f0822 0x2b1c51580370016)) (q (w 0x134c00b80728017 0x3bf411b8a96801b 0x1d2c36b8703163a 0x2d8440a871f0e9a) (w 0x21d4439894b111a 0x3c0068105037a 0x2b8c5918799032e 0x1f2c04481310c5a))) (q (q (w 0x19c0578b2f0f0e 0x282c0408219138a 0xc065800b0082 0x167c00e8a2b000e) (w 0x5e01b80090086 0x1c1435384bf16f1 0x13341948e3b0e3e 0xac61185bd00c2)) (q (w 0x37c41da82d71296 0x19e4360887510e6 0x1e458e81bd0502 0x342588c35020a) (w 0x5ac0cb800f013a 0x22409880cb1646 0x110c22d87870102 0x2cbc3cc8067002e)))))) (q (q (q (q (q (w 0x20410c89c5015e 0x32c00580411416 0x10c01b80070006 0x2e00e80091456) (w 0x3e7d68fff170d 0xce406d819902cd 0x24444e2858300f6 0x22b443b8869041e)) (q (w 0x1c1447388e90cda 0x185c31586250b96 0x72464880a7092e 0x2c8c3cc80370cb2) (w 0x1e1c3e5800915c6 0x5e208882900ce 0x202c2ae856901b1 0x182c309851f1ac2))) (q (q (w 0x2d845a588690fe2 0x248447188e511d2 0x1f2c3cc807b0672 0x8645884111052) (w 0x144c074876f0dc5 0x1a418884d1175e 0x2714065816b0402 0x110c22984490042)) (q (w 0x1e1c4148a85002e 0x282c0078b2f0f96 0x24033859f008a 0x10c5718b230006) (w 0x2c01a8ac7003e 0xe003801d006e 0x2e42df400783ce 0x20a438f83f08017)))) (q (q (q (w 0x2c3b08c970f96 0x278c3b786c1175e 0x167c3748ea901ee 0xc7bd80671706) (w 0x2e2698007006e 0x2e00581ab0005 0x281c6d088ed1c3d 0x113c68d8f0f1352)) (q (w 0x30347448a18801f 0x20a438f800f1b3a 0x3043b08c970f96 0x1dac3b78047175e) (w 0x2e0c2cf86e91d52 0x1c7bd800900ce 0x134c01b80030016 0x35848388026801f))) (q (q (w 0x1c1422f84590ece 0x38ec1ce83a3046e 0x252446b891f0d16 0x13344af895d113a) (w 0x1c7c7e486b90092 0x325c3e5878706d6 0x19e43608267026e 0x2b0454f8baf0ec2)) (q (w 0xe941d6876f004a 0x19c2cf86e91d52 0x3dec00487990b8e 0x2c08080070f72) (w 0x134c01b8003001e 0x8a001c0031fe2 0x179c109400789a2 0x2c4c0b8800309a6))))) (q (q (q (q (w 0x13c4f6400989a6 0x158c0b1400b93ba 0xc005400f8006 0xe400bc9e90017) (w 0x4c0a98500803b 0x93c6f98ebd102e 0x3a7c24787ad05da 0x18a010cb310d42)) (q (w 0x74c0d283f916fa 0xc00d819100fe 0xc12140238bce 0x4c32480d2804b) (w 0x2bf475e8ad70326 0xc0c88003004a 0x262c47680230bce 0x1afc350826f0a4e))) (q (q (w 0x8e00e80090036 0xc57c8021165d 0x2cbc59880a109a6 0x86001802315f2) (w 0x1794583803d00d5 0x8c5978021003a 0x862f48016803b 0x11c1888da50b25)) (q (w 0x61457e8023813e 0x2cd40e040258006 0x2bf401280e30e5a 0x262c476848f030a) (w 0xc00d86bf0a4e 0x24350826f003a 0xc01081e300fe 0x16c474980748043)))) (q (q (q (w 0x960018b3115f2 0x1d3c2bd855301c9 0x23409a834b1862 0x134c2cf81170436) (w 0x8601080248057 0xc40098da513d9 0x27c2f186d30622 0x2722017c0210006)) (q (w 0x272a01ac44d031a 0x1afc01a89ed0116 0xbc2f180310006 0x1a840108c6d003a) (w 0x842f389d50012 0x3722017c9e90013 0xa340158d6509a2 0x123c2cf8b87022e))) (q (q (w 0xc3f28b310046 0x2cc400e80330116 0xc0108009005e 0x27ac06f800a8013) (w 0x2740898cda803b 0x9ec05d818b0043 0x27b43d783b704ea 0x32c0d8811b00b2)) (q (w 0x123c00e802b8006 0x134c00486a11d3e 0x1ebc04783b6805f 0x64457e805d00e2) (w 0x179c00181b10196 0x2424780a5005e 0x32c2418054806b 0x8201bc7af0362))))))) (q (q (q (q (q (q (w 0xedc13d802181d2 0x2ec071818d0886 0x1ebc02881d3006e 0x3a7c1098afd0d7e) (w 0x123c05287910d42 0xc06581b10236 0x1ebc010403b89a6 0xd42f3803a8043)) (q (w 0x3b2017c02f0012 0x16c04781b70342 0x8413d83bb076e 0x6c4065811b0176) (w 0x2cc4010c0370f5e 0x1a8474f8009005e 0x262698003091e 0xbe00180630015))) (q (q (w 0x179c01ac00313d9 0x54018402f805e 0x244f180df0bc6 0x52005c02f0016) (w 0x17a40f1804f0452 0x240a7802f0016 0x2e00585e70006 0x2c012402f93d2)) (q (w 0x942f2802e804b 0x1d5c0f68014804b 0x2cc40048b1d0f56 0xc0058025160e) (w 0x134c74f802a8017 0x9f402c8fc6802b 0x6c4065801d002a 0x3a7c0108b20802b)))) (q (q (q (w 0x40a00ec4d30006 0x32c0d782bb0192 0x8613e87b30362 0xc4c0108db90b81) (w 0x9f44f380030002 0x5400e81b10196 0xc005848f0012 0x2cc40008b1c802b)) (q (w 0xc004800b002a 0x6b41e0400183ce 0xc0008acb0282 0x2b2c0d68183005a) (w 0x17d2004c0030002 0x14c0df8085038a 0xafc0d68117033e 0x13c2f182a28017))) (q (q (w 0x5600180010012 0x6fc04281c50051 0xafc08b819f00a6 0x400a8ac7035a) (w 0x50462c40158012 0x18fc31a801302d6 0x455e8b87022e 0x2e00480150016)) (q (w 0x167c6b2863f000d 0x240c28b87022e 0x2c5638b070032 0x79c00a80090002) (w 0x1e001856c8003 0x3dc401883ab002d 0x1df40064007800e 0x27c0238f290572))))) (q (q (q (q (w 0xde2004c0011226 0x42088921166a 0x1c7c221828a8017 0x99c024839d002b) (w 0x5d454789e3209e 0x244e4800b13ae 0x23b44bf803913aa 0x1b143de898b11ae)) (q (w 0x27743c989e10f06 0x3dc44f4801b030a 0x562005c4d30002 0x4c59284d11d4e) (w 0x190c31a825f09c6 0x19ac33c81630d4a 0xa2c4f1871f02d6 0x32c02c8f3d0022))) (q (q (w 0x1ef44bf8c230016 0xe400d86c50f06 0x3dc44ee89e90f26 0xd44f081850b3e) (w 0x1e2698001000e 0x1702005c0031851 0x9a009c003030a 0xda4225832b0536)) (q (w 0x4ec1d1839d0e9e 0x235c11b87030e0a 0x22744a4868b0d0a 0x1ae402484cd12be) (w 0x325c3c3871f1f92 0x99c0608baf0ec2 0x1dac3b786c10cf2 0x3aa43748b211596)))) (q (q (q (w 0x2cc47bd83a51706 0x2ad409f81370026 0x2c5c5758b2b000e 0x2c2c0c28afd0b3e) (w 0xc26980010016 0x4c7f88b30802f 0x1c0058b0b002e 0x89c003400b8006)) (q (w 0x426981188027 0x4c24c80070066 0x3ab400740138016 0x3e00086c50036) (w 0x7340068f5d1a11 0x60405b800501d2 0x3dc4563808901fe 0x2882002c0010196))) (q (q (w 0x265451e833902f2 0x1b143c181910822 0x8a45788a010036 0x61467488b515f2) (w 0x3626980010006 0x2414681df0bce 0x5b442c40179ee2 0x172439481c312d6)) (q (w 0x223c6f086b90ba6 0x248c46988d512b6 0xcb45348b1d0d82 0x2c4c591832b0666) (w 0x4001844d026e 0x3a4088401989a6 0x2c7400886d71c0e 0x2d14346892306c2)))))) (q (q (q (q (w 0x113400c849311c6 0x77c2cf8a2b0436 0x1345978411051a 0x47b88a0b091e) (w 0x3400b8ab10116 0x33a415c800903be 0x2c0038f71051a 0x42478013030a)) (q (w 0x367b881088013 0x2d1402480151245 0x3408281bd10e6 0x2c744e286c104ce) (w 0x2b1c09b81750432 0x179c5588b1316fe 0xa8c7b8828d19d2 0x196400580070012))) (q (q (w 0x134c0008013030a 0x43474a40098006 0x97c1348291164a 0x2164579896b001e) (w 0x23b443e8c230022 0x114422383331afa 0x26544c5897f0886 0x7c06587bd031a)) (q (w 0xe6c37b81f50036 0x134c0008af10d8a 0x11f40ae40018006 0x4628801114d2) (w 0x1cb45008a210436 0xc6798191091e 0x61400385e709a6 0x43c011828d02ca)))) (q (q (w 0x600580130012 0x12a006cff10211 0x57411a400f89a2 0x2a40628d65102e) (w 0x348c5c3847d011e 0x20c0078d010dc6 0x86c000800d01d2 0x32c1468023021e)) (q (w 0x2c0048ff10f5e 0xa8a000c48f0026 0x2400080050bce 0x4c0058007030a) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h44 h76 h100 h106 h110 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3209 u110 110) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z3951,Z795,Z795⟩,Z1506,(R u101 Z2320 101)⟩,⟨⟨Z173,Z3445,Z173,Z173⟩,⟨Z979,Z4032,Z979,Z979⟩,Z1596,Z2554⟩,⟨⟨(R u65 Z450 65),Z3651,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1129,Z4134,Z1129,Z1129⟩,Z1811,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z656,Z3859,Z656,Z656⟩,(R Z1311 u28 28),Z2026,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z35,(R Z3262 u128 128),Z35,Z35⟩,⟨Z830,Z3971,Z830,Z830⟩,Z1532,Z2391⟩,⟨⟨Z288,Z3510,Z288,Z288⟩,⟨Z1020,Z4051,Z1020,Z1020⟩,Z1637,Z2594⟩,⟨⟨(R u106 Z504 106),Z3724,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u85 Z1167 85),Z4153,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1889 101),Z2823⟩,⟨⟨Z697,Z3882,Z697,Z697⟩,(R Z1364 u28 28),(R u100 Z2055 100),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,Z3990,Z904,Z904⟩,Z1551,Z2417⟩,⟨⟨Z334,Z3563,Z334,Z334⟩,⟨(R u21 Z1044 21),Z4072,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2651⟩,⟨⟨Z531,Z3759,Z531,Z531⟩,Z1213,(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨Z746,Z3909,Z746,Z746⟩,Z1421,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,Z4013,Z941,Z941⟩,Z1572,(R u44 Z2447 44)⟩,⟨⟨Z400,Z3613,Z400,Z400⟩,⟨(R u21 Z1081 21),Z4094,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u106 Z1758 106),(R u120 Z2684 120)⟩,⟨⟨(R u44 Z572 44),Z3793,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1235,(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z778,(R Z3932 u76 76),Z778,Z778⟩,(R u21 Z1452 21),Z2222,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z806,Z3956,Z806,Z806⟩,Z1512,Z2333⟩,⟨⟨(R u100 Z180 100),Z3456,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z984,Z4036,Z984,Z984⟩,Z1600,Z2564⟩,⟨⟨Z462,Z3668,Z462,Z462⟩,⟨(R u21 Z1133 21),Z4139,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u100 Z1851 100),(R Z2776 u56 56)⟩,⟨⟨(R Z670 u69 69),Z3863,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1325,(R u120 (R u100 Z2043 100) 120),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3268,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3976,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1538,Z2398⟩,⟨⟨Z293,Z3519,Z293,Z293⟩,⟨Z1027,Z4057,Z1027,Z1027⟩,Z1644,Z2618⟩,⟨⟨Z513,Z3729,Z513,Z513⟩,⟨Z1180,Z4159,Z1180,Z1180⟩,(R u101 Z1894 101),(R Z2830 u56 56)⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1373,(R u57 Z2076 57),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z3998,Z922,Z922⟩,Z1557,Z2424⟩,⟨⟨Z345,Z3569,Z345,Z345⟩,⟨(R u85 Z1062 85),Z4077,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,(R u120 Z1218 120),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨Z754,(R Z3918 u76 76),Z754,Z754⟩,Z1427,(R u44 Z2175 44),Z3105⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z946,Z4017,Z946,Z946⟩,Z1580,Z2470⟩,⟨⟨Z404,Z3617,Z404,Z404⟩,⟨Z1102,Z4100,Z1102,Z1102⟩,Z1784,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,(R u57 Z1248 57),(R u37 Z1974 37),(R u57 Z2929 57)⟩,⟨⟨Z782,(R Z3937 u76 76),Z782,Z782⟩,(R u85 Z1475 85),(R u44 Z2242 44),Z3173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z813,Z3961,Z813,Z813⟩,Z1516,Z2345⟩,⟨⟨Z247,Z3467,Z247,Z247⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1608,Z2580⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨(R u21 Z1143 21),Z4143,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R (R u100 Z1865 100) u108 108),(R u120 Z2792 120)⟩,⟨⟨Z678,Z3873,Z678,Z678⟩,(R Z1336 u122 122),(R u120 Z2047 120),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3276,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3981,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1542,Z2404⟩,⟨⟨Z305,Z3525,Z305,Z305⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,(R Z1654 u128 128),Z2641⟩,⟨⟨Z519,Z3742,Z519,Z519⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,(R u101 Z1901 101),(R u120 Z2840 120)⟩,⟨⟨(R Z721 u110 110),Z3896,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1384,(R u121 (R u106 Z2093 106) 121),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,Z4002,Z926,Z926⟩,Z1561,Z2428⟩,⟨⟨Z363,Z3575,Z363,Z363⟩,⟨(R u85 Z1069 85),Z4085,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u106 (R u100 Z1749 100) 106),(R u100 Z2676 100)⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,Z1222,(R u101 Z1938 101),(R u57 Z2914 57)⟩,⟨⟨Z763,(R Z3922 u76 76),Z763,Z763⟩,Z1435,Z2196,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z146,Z3428,Z146,Z146⟩,⟨Z959,Z4021,Z959,Z959⟩,Z1585,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3632,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1106 85),Z4125,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u100 Z1796 100),Z2700⟩,⟨⟨Z631,Z3825,Z631,Z631⟩,(R u121 Z1268 121),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z786,Z3941,Z786,Z786⟩,(R u85 Z1487 85),(R u37 Z2278 37),Z3181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z823,Z3965,Z823,Z823⟩,Z1520,Z2385⟩,⟨⟨(R Z270 u5 5),Z3501,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1013 u28 28),Z4047,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1631 u28 28),(R Z2589 u122 122)⟩,⟨⟨(R u106 Z492 106),Z3716,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1156 85),Z4148,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R (R u100 Z1870 100) u108 108),Z2796⟩,⟨⟨Z689,Z3878,Z689,Z689⟩,(R Z1340 u122 122),(R u120 Z2051 120),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3288 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z3985,Z898,Z898⟩,Z1546,Z2413⟩,⟨⟨(R Z323 u5 5),Z3546,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1038,Z4066,Z1038,Z1038⟩,(R Z1658 u128 128),Z2645⟩,⟨⟨Z524,Z3752,Z524,Z524⟩,Z1199,(R u37 Z1907 37),Z2850⟩,⟨⟨Z731,Z3903,Z731,Z731⟩,Z1390,(R u121 Z2106 121),Z3052⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3347,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,Z4007,Z932,Z932⟩,Z1566,Z2435⟩,⟨⟨Z378,Z3591,Z378,Z378⟩,⟨(R u21 Z1077 21),Z4089,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u106 (R u100 Z1753 100) 106),(R u120 Z2680 120)⟩,⟨⟨(R Z560 u76 76),Z3787,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u120 Z1226 120),(R u37 Z1959 37),(R u57 Z2919 57)⟩,⟨⟨Z773,(R Z3926 u76 76),Z773,Z773⟩,(R Z1444 u76 76),(R Z2218 u108 108),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z155,Z3436,Z155,Z155⟩,⟨Z969,Z4027,Z969,Z969⟩,Z1589,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z440 65),Z3641,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1110 85),Z4130,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u100 Z1800 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z647,Z3840,Z647,Z647⟩,Z1282,(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨Z790,Z3945,Z790,Z790⟩,Z1500,Z2299,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z3952,Z796,Z796⟩,Z1507,(R u101 Z2322 101)⟩,⟨⟨(R u100 Z174 100),Z3446,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z980,Z4033,Z980,Z980⟩,Z1597,Z2560⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,⟨(R u21 Z1130 21),Z4135,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1817,Z2753⟩,⟨⟨(R Z665 u69 69),Z3860,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1312 u28 28),(R (R Z2032 u36 36) u56 56),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3972,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1533,Z2392⟩,⟨⟨Z289,Z3512,Z289,Z289⟩,⟨Z1021,Z4052,Z1021,Z1021⟩,Z1638,Z2604⟩,⟨⟨(R u106 Z505 106),Z3725,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u85 Z1168 85),Z4156,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1890 101),Z2824⟩,⟨⟨Z698,Z3883,Z698,Z698⟩,(R Z1365 u28 28),(R u120 (R u100 Z2056 100) 120),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z88,Z3322,Z88,Z88⟩,⟨Z906,Z3991,Z906,Z906⟩,Z1553,Z2418⟩,⟨⟨Z335,Z3564,Z335,Z335⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4073,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2656⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,(R u120 Z1215 120),(R u37 Z1913 37),(R u120 Z2904 120)⟩,⟨⟨Z747,Z3913,Z747,Z747⟩,Z1422,(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z943,Z4014,Z943,Z943⟩,Z1573,(R u44 Z2448 44)⟩,⟨⟨Z401,Z3614,Z401,Z401⟩,⟨(R u21 Z1083 21),Z4097,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1765,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u44 Z574 44),Z3797,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u57 Z1239 57),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z779,(R Z3933 u76 76),Z779,Z779⟩,(R u21 Z1461 21),(R u44 Z2229 44),Z3155⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3232,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z807,Z3958,Z807,Z807⟩,Z1513,Z2339⟩,⟨⟨(R u100 Z183 100),Z3458,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z985,Z4037,Z985,Z985⟩,Z1603,Z2565⟩,⟨⟨Z465,Z3670,Z465,Z465⟩,⟨(R u21 Z1140 21),Z4140,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u100 Z1854 100),(R Z2777 u56 56)⟩,⟨⟨Z671,Z3864,Z671,Z671⟩,Z1326,(R u100 Z2044 100),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3270,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3978,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1539,Z2399⟩,⟨⟨(R Z296 u69 69),Z3521,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1028,Z4058,Z1028,Z1028⟩,Z1646,Z2619⟩,⟨⟨Z515,Z3730,Z515,Z515⟩,⟨Z1182,Z4160,Z1182,Z1182⟩,(R u101 Z1895 101),(R u120 Z2837 120)⟩,⟨⟨Z718,Z3888,Z718,Z718⟩,Z1374,(R u57 Z2080 57),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,Z3999,Z923,Z923⟩,Z1558,Z2425⟩,⟨⟨(R Z348 u69 69),Z3570,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1064 85),Z4078,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,Z1219,(R u101 Z1934 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z755,(R Z3919 u76 76),Z755,Z755⟩,Z1429,(R u44 Z2177 44),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z954,Z4018,Z954,Z954⟩,Z1582,(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨Z405,Z3618,Z405,Z405⟩,⟨(R u85 Z1103 85),Z4101,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1785,(R u120 Z2691 120)⟩,⟨⟨Z619,Z3820,Z619,Z619⟩,(R u57 Z1251 57),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨Z783,(R Z3938 u76 76),Z783,Z783⟩,(R u85 Z1478 85),(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z817,Z3962,Z817,Z817⟩,Z1517,Z2349⟩,⟨⟨Z258,Z3488,Z258,Z258⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,(R Z1627 u28 28),Z2583⟩,⟨⟨Z476,Z3694,Z476,Z476⟩,⟨(R u21 Z1144 21),Z4145,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R (R u100 Z1866 100) u108 108),(R u120 Z2793 120)⟩,⟨⟨Z681,Z3874,Z681,Z681⟩,(R Z1337 u122 122),(R u100 Z2048 100),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3277,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z3982,Z883,Z883⟩,Z1543,Z2409⟩,⟨⟨Z308,Z3528,Z308,Z308⟩,⟨Z1033,Z4063,Z1033,Z1033⟩,(R Z1655 u128 128),Z2642⟩,⟨⟨Z520,Z3745,Z520,Z520⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120)⟩,⟨⟨(R Z722 u110 110),Z3897,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1385,(R u121 (R u106 Z2096 106) 121),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3337,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4003,Z927,Z927⟩,Z1562,Z2430⟩,⟨⟨Z365,Z3577,Z365,Z365⟩,⟨(R u85 Z1073 85),Z4086,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u100 Z1750 100),Z2677⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,(R u120 Z1223 120),(R u101 Z1941 101),(R u57 Z2915 57)⟩,⟨⟨Z764,(R Z3923 u76 76),Z764,Z764⟩,Z1438,Z2214,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z149,Z3432,Z149,Z149⟩,⟨Z962,Z4024,Z962,Z962⟩,Z1586,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u1 Z415 1),Z3633,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1107 85),Z4126,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u100 Z1797 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z643 u5 5),Z3830,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z1271 121),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z787,Z3942,Z787,Z787⟩,(R u85 Z1490 85),(R u37 Z2281 37),Z3182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z824 u76 76),Z3966,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1527,Z2386⟩,⟨⟨(R Z272 u5 5),Z3505,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1014 u28 28),Z4048,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1632 u28 28),(R Z2591 u122 122)⟩,⟨⟨(R u106 Z495 106),Z3719,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1157 85),Z4149,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1873 37),Z2797⟩,⟨⟨Z690,Z3879,Z690,Z690⟩,Z1341,Z2052,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z3986,Z899,Z899⟩,Z1547,Z2414⟩,⟨⟨Z331,Z3550,Z331,Z331⟩,⟨Z1039,Z4069,Z1039,Z1039⟩,Z1659,Z2646⟩,⟨⟨Z528,Z3753,Z528,Z528⟩,(R Z1204 u56 56),(R u37 Z1908 37),Z2852⟩,⟨⟨Z735,Z3904,Z735,Z735⟩,Z1391,(R u121 Z2109 121),(R u44 Z3069 44)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,Z4008,Z933,Z933⟩,Z1569,(R u44 Z2436 44)⟩,⟨⟨Z379,Z3596,Z379,Z379⟩,⟨(R u21 Z1078 21),Z4090,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u100 Z1754 100),(R u100 Z2681 100)⟩,⟨⟨(R Z561 u76 76),Z3789,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u120 Z1227 120),(R u37 Z1960 37),(R u57 Z2921 57)⟩,⟨⟨Z774,(R Z3927 u76 76),Z774,Z774⟩,(R Z1445 u76 76),(R Z2219 u108 108),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z158,Z3437,Z158,Z158⟩,⟨Z970,Z4028,Z970,Z970⟩,Z1591,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z441 65),Z3644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1111 85),Z4131,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u100 Z1801 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z648,Z3841,Z648,Z648⟩,Z1288,(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨Z791,Z3946,Z791,Z791⟩,Z1501,(R u101 Z2313 101),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z797,Z3953,Z797,Z797⟩,Z1510,(R Z2325 u110 110)⟩,⟨⟨(R u100 Z177 100),Z3447,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z982,Z4034,Z982,Z982⟩,Z1598,Z2562⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨(R u21 Z1131 21),Z4136,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u100 Z1847 100),Z2770⟩,⟨⟨(R Z666 u69 69),Z3861,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1313,(R (R Z2034 u36 36) u56 56),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3265,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3973,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1536,Z2394⟩,⟨⟨Z291,Z3515,Z291,Z291⟩,⟨Z1022,Z4055,Z1022,Z1022⟩,Z1640,Z2615⟩,⟨⟨(R Z506 u76 76),Z3726,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u85 Z1170 85),Z4157,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1891 101),Z2826⟩,⟨⟨Z700,Z3884,Z700,Z700⟩,(R Z1366 u28 28),(R u120 Z2057 120),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3323,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z3992,Z920,Z920⟩,Z1554,Z2420⟩,⟨⟨Z336,Z3566,Z336,Z336⟩,⟨(R u85 Z1060 85),Z4074,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2662⟩,⟨⟨Z534,Z3763,Z534,Z534⟩,Z1216,(R u37 Z1915 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z748,Z3915,Z748,Z748⟩,Z1424,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z944,Z4015,Z944,Z944⟩,Z1574,(R u44 Z2452 44)⟩,⟨⟨Z402,Z3615,Z402,Z402⟩,⟨(R u21 Z1085 21),Z4098,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1782,(R u120 Z2686 120)⟩,⟨⟨(R u44 Z578 44),Z3816,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u57 Z1242 57),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨Z780,(R Z3934 u76 76),Z780,Z780⟩,(R u21 Z1462 21),(R u44 Z2230 44),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3233,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z3959,Z811,Z811⟩,Z1514,Z2343⟩,⟨⟨(R u100 Z186 100),Z3460,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z988,Z4040,Z988,Z988⟩,Z1605,Z2566⟩,⟨⟨Z470,Z3677,Z470,Z470⟩,⟨(R u21 Z1141 21),Z4141,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u100 Z1856 100),(R u120 Z2790 120)⟩,⟨⟨Z672,Z3866,Z672,Z672⟩,Z1328,(R u120 Z2045 120),Z2999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3271,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3979,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1540,Z2401⟩,⟨⟨(R Z298 u69 69),Z3522,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1029,Z4059,Z1029,Z1029⟩,Z1649,Z2620⟩,⟨⟨Z517,Z3735,Z517,Z517⟩,⟨Z1187,Z4161,Z1187,Z1187⟩,(R u101 Z1896 101),(R u120 Z2838 120)⟩,⟨⟨(R Z719 u110 110),Z3892,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1375,(R u57 Z2083 57),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z4000,Z924,Z924⟩,Z1559,Z2426⟩,⟨⟨(R Z352 u69 69),Z3572,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1066 85),Z4083,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1712,(R u120 Z2674 120)⟩,⟨⟨Z554,Z3778,Z554,Z554⟩,Z1220,(R u101 Z1935 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z757,(R Z3920 u76 76),Z757,Z757⟩,Z1431,(R u44 Z2179 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z139,Z3412,Z139,Z139⟩,⟨Z956,Z4019,Z956,Z956⟩,Z1583,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z406,Z3619,Z406,Z406⟩,⟨(R u85 Z1104 85),Z4102,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R Z1787 u36 36),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z621,Z3821,Z621,Z621⟩,Z1256,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨Z784,(R Z3939 u76 76),Z784,Z784⟩,(R u85 Z1481 85),(R u44 (R (R Z2247 u36 36) u42 42) 44),Z3179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z818,Z3963,Z818,Z818⟩,Z1518,(R Z2351 u42 42)⟩,⟨⟨Z261,Z3489,Z261,Z261⟩,⟨(R Z1010 u28 28),Z4044,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R Z1628 u28 28),Z2586⟩,⟨⟨(R Z481 u42 42),Z3701,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u21 Z1145 21),Z4146,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R (R u100 Z1868 100) u108 108),(R u120 Z2794 120)⟩,⟨⟨Z684,Z3875,Z684,Z684⟩,(R Z1338 u122 122),(R u120 (R u100 Z2049 100) 120),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3280,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z3983,Z894,Z894⟩,Z1544,Z2411⟩,⟨⟨Z309,Z3540,Z309,Z309⟩,⟨Z1036,Z4064,Z1036,Z1036⟩,(R Z1656 u128 128),Z2643⟩,⟨⟨Z521,Z3747,Z521,Z521⟩,Z1194,Z1905,(R u120 Z2842 120)⟩,⟨⟨(R Z723 u110 110),Z3898,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1388,(R u121 (R u106 Z2100 106) 121),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z929,Z4004,Z929,Z929⟩,Z1563,Z2432⟩,⟨⟨Z376,Z3578,Z376,Z376⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4087,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1751 100),(R u120 Z2678 120)⟩,⟨⟨Z558,Z3784,Z558,Z558⟩,(R u120 Z1224 120),(R Z1957 u110 110),(R u57 Z2917 57)⟩,⟨⟨Z771,(R Z3924 u76 76),Z771,Z771⟩,(R Z1441 u76 76),Z2215,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z152,Z3433,Z152,Z152⟩,⟨Z967,Z4025,Z967,Z967⟩,Z1587,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3635,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1108 85),Z4127,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u100 Z1798 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z644 u5 5),Z3833,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u121 Z1274 121),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨Z788,Z3943,Z788,Z788⟩,(R u85 Z1493 85),(R u37 Z2285 37),Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z825 u76 76),Z3967,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1529,Z2388⟩,⟨⟨Z284,Z3508,Z284,Z284⟩,⟨(R Z1015 u28 28),Z4049,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1634,(R Z2592 u122 122)⟩,⟨⟨Z502,Z3721,Z502,Z502⟩,⟨(R u85 Z1159 85),Z4151,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1879 37),Z2804⟩,⟨⟨Z692,Z3880,Z692,Z692⟩,(R Z1362 u28 28),(R u120 Z2053 120),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z3987,Z901,Z901⟩,Z1548,Z2415⟩,⟨⟨Z332,Z3551,Z332,Z332⟩,⟨Z1040,Z4070,Z1040,Z1040⟩,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,(R Z1205 u56 56),(R u37 Z1909 37),Z2858⟩,⟨⟨Z736,Z3905,Z736,Z736⟩,Z1392,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R Z3074 u28 28)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,Z4011,Z934,Z934⟩,Z1570,Z2439⟩,⟨⟨Z395,Z3608,Z395,Z395⟩,⟨(R u21 Z1079 21),Z4092,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u106 Z1755 106),Z2682⟩,⟨⟨(R Z563 u76 76),Z3791,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u120 Z1228 120),(R u37 Z1961 37),(R u57 Z2922 57)⟩,⟨⟨Z775,(R Z3930 u76 76),Z775,Z775⟩,(R Z1446 u76 76),(R Z2220 u108 108),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3439,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z971,Z4029,Z971,Z971⟩,Z1592,Z2537⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1112 85),Z4132,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z651,Z3854,Z651,Z651⟩,(R Z1309 u28 28),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z793,Z3947,Z793,Z793⟩,Z1503,(R u101 Z2316 101),(R (R Z3206 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z805,Z3954,Z805,Z805⟩,Z1511,Z2332⟩,⟨⟨Z179,Z3454,Z179,Z179⟩,⟨Z983,Z4035,Z983,Z983⟩,Z1599,Z2563⟩,⟨⟨Z460,Z3665,Z460,Z460⟩,⟨(R u21 Z1132 21),Z4138,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u100 Z1848 100),Z2771⟩,⟨⟨(R Z669 u69 69),Z3862,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1314 u28 28),(R u100 Z2042 100),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3267,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z3974,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1537,Z2395⟩,⟨⟨Z292,Z3517,Z292,Z292⟩,⟨Z1024,Z4056,Z1024,Z1024⟩,Z1643,Z2616⟩,⟨⟨Z512,Z3727,Z512,Z512⟩,⟨(R u85 Z1171 85),Z4158,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z705,Z3885,Z705,Z705⟩,Z1367,Z2064,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,Z3997,Z921,Z921⟩,Z1556,Z2421⟩,⟨⟨Z343,Z3568,Z343,Z343⟩,⟨(R u85 Z1061 85),Z4076,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z538,Z3764,Z538,Z538⟩,(R u120 Z1217 120),Z1931,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z749,Z3917,Z749,Z749⟩,Z1425,Z2170,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3390,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z945,Z4016,Z945,Z945⟩,Z1579,Z2459⟩,⟨⟨Z403,Z3616,Z403,Z403⟩,⟨(R u21 Z1086 21),Z4099,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1783,(R u100 Z2687 100)⟩,⟨⟨(R Z586 u28 28),Z3817,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u57 Z1245 57),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z781,(R Z3935 u76 76),Z781,Z781⟩,Z1470,(R u44 Z2233 44),Z3167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,Z3960,Z812,Z812⟩,Z1515,Z2344⟩,⟨⟨(R Z188 u76 76),Z3465,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z989,Z4041,Z989,Z989⟩,Z1606,Z2567⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,⟨(R u21 Z1142 21),Z4142,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u100 Z1857 100),(R u120 Z2791 120)⟩,⟨⟨Z675,Z3868,Z675,Z675⟩,Z1331,Z2046,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z3980,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1541,Z2402⟩,⟨⟨Z300,Z3524,Z300,Z300⟩,⟨Z1030,Z4060,Z1030,Z1030⟩,Z1653,Z2630⟩,⟨⟨Z518,Z3739,Z518,Z518⟩,⟨Z1188,Z4165,Z1188,Z1188⟩,(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨(R Z720 u110 110),(R Z3895 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1377,(R Z2086 u42 42),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3331,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z925,Z4001,Z925,Z925⟩,Z1560,Z2427⟩,⟨⟨Z353,Z3574,Z353,Z353⟩,⟨(R u85 Z1068 85),Z4084,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R (R Z1734 u36 36) u42 42),Z2675⟩,⟨⟨Z555,Z3780,Z555,Z555⟩,(R u120 Z1221 120),(R u101 Z1937 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z761,(R Z3921 u76 76),Z761,Z761⟩,Z1433,Z2188,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨Z957,Z4020,Z957,Z957⟩,Z1584,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨(R u1 Z408 1),Z3620,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1105 85),Z4124,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R Z1788 u36 36),(R u100 Z2693 100)⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,(R u121 Z1265 121),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨Z785,Z3940,Z785,Z785⟩,(R u85 Z1482 85),Z2276,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z819,Z3964,Z819,Z819⟩,Z1519,Z2382⟩,⟨⟨Z262,Z3500,Z262,Z262⟩,⟨(R Z1011 u28 28),Z4045,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1629 u28 28),(R Z2588 u122 122)⟩,⟨⟨Z491,Z3706,Z491,Z491⟩,⟨Z1154,Z4147,Z1154,Z1154⟩,(R (R u100 Z1869 100) u108 108),(R u120 Z2795 120)⟩,⟨⟨Z687,Z3876,Z687,Z687⟩,(R Z1339 u122 122),(R u100 Z2050 100),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z896,Z3984,Z896,Z896⟩,Z1545,Z2412⟩,⟨⟨Z318,Z3545,Z318,Z318⟩,⟨Z1037,Z4065,Z1037,Z1037⟩,(R Z1657 u128 128),Z2644⟩,⟨⟨Z522,Z3749,Z522,Z522⟩,Z1196,(R u37 Z1906 37),Z2849⟩,⟨⟨Z724,Z3899,Z724,Z724⟩,Z1389,(R u121 Z2102 121),Z3050⟩⟩,⟨⟨⟨Z113,Z3341,Z113,Z113⟩,⟨Z930,Z4006,Z930,Z930⟩,Z1565,Z2434⟩,⟨⟨Z377,Z3579,Z377,Z377⟩,⟨Z1076,Z4088,Z1076,Z1076⟩,(R u106 (R u100 Z1752 100) 106),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z559 u76 76),Z3786,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1225,Z1958,(R u57 Z2918 57)⟩,⟨⟨Z772,(R Z3925 u76 76),Z772,Z772⟩,(R Z1443 u76 76),(R Z2217 u108 108),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z153,Z3434,Z153,Z153⟩,⟨Z968,Z4026,Z968,Z968⟩,Z1588,Z2488⟩,⟨⟨(R u65 Z437 65),Z3639,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1109 85),Z4128,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u100 Z1799 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z645,Z3835,Z645,Z645⟩,(R u121 Z1277 121),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨Z789,Z3944,Z789,Z789⟩,Z1496,(R u37 Z2287 37),Z3184⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3261 u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z826 u76 76),Z3968,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1530,Z2390⟩,⟨⟨Z287,Z3509,Z287,Z287⟩,⟨Z1016,Z4050,Z1016,Z1016⟩,Z1635,(R Z2593 u122 122)⟩,⟨⟨(R u106 Z503 106),Z3722,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u85 Z1166 85),Z4152,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z694,Z3881,Z694,Z694⟩,(R Z1363 u28 28),(R u120 (R u100 Z2054 100) 120),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,Z3988,Z903,Z903⟩,Z1550,Z2416⟩,⟨⟨Z333,Z3557,Z333,Z333⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z530,Z3758,Z530,Z530⟩,(R Z1206 u56 56),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨Z737,Z3908,Z737,Z737⟩,Z1393,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4012,Z936,Z936⟩,Z1571,(R u44 Z2442 44)⟩,⟨⟨Z396,Z3610,Z396,Z396⟩,⟨(R u21 Z1080 21),Z4093,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u106 Z1756 106),(R u100 Z2683 100)⟩,⟨⟨(R u44 Z569 44),Z3792,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1229,(R u37 Z1962 37),(R u57 Z2923 57)⟩,⟨⟨Z777,(R Z3931 u76 76),Z777,Z777⟩,(R u21 Z1449 21),(R Z2221 u108 108),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3441,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z972,Z4031,Z972,Z972⟩,Z1595,Z2541⟩,⟨⟨(R u65 Z447 65),Z3649,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1128,Z4133,Z1128,Z1128⟩,Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z654,Z3858,Z654,Z654⟩,(R Z1310 u28 28),Z2020,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z794,Z3948,Z794,Z794⟩,Z1504,(R u101 Z2317 101),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
