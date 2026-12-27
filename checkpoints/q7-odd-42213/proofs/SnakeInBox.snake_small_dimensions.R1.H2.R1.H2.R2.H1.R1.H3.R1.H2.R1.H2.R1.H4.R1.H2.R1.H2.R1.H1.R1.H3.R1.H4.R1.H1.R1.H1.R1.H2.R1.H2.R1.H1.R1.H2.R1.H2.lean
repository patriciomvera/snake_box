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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 123156577386536) (lf 1859747) (lf 1859747)) (lf 35738356244535) (lf 140202833862815)) (node (node (lf 92918464454789) (lf 3522881) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 14362173526) (lf 101716168319113) (lf 101716168319113)) (lf 680003) (lf 16712016103)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 15906513101) (lf 958515)) (node (node (lf 6936696433977169445004) (lf 92369446043676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653869361651925158) (lf 135804653068487) (lf 16980599003))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 12080472116) (lf 125906229502117) (lf 125906229502117)) (lf 96111964126363120197550110) (lf 15101321425)) (node (node (lf 918820095555379332) (lf 3293515) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1532079) (lf 138553766936676) (lf 1532079) (lf 1532079)) (lf 1630279) (lf 876643)) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 14027448519) (lf 2056371)) (node (node (lf 87421577519247) (lf 92369580261406) (lf 87421577519247) (lf 87421577519247)) (lf 1116998273120780468) (lf 6376087635) (lf 16980484285))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 1062977070778040516)) (node (node (lf 927837191354310790) (lf 3293529) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685025453) (lf 14027382921) (lf 15906480301)) (node (node (lf 963870386419851410) (lf 100065222246416) (lf 963870386419851410) (lf 963870386419851410)) (lf 12148170899) (lf 14027448465) (lf 8523800679)) (node (node (lf 53328528793617) (lf 12080021539) (lf 53328528793617) (lf 53328528793617)) (lf 35738222026781) (lf 1843405) (lf 1148553160883421374))) (node (node (node (lf 11208417415) (lf 3506485) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 15301640259) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389105) (lf 9076870068535266164902)) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (lf 3154436111) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 87421711769747) (lf 12214255640) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 6107586579) (lf 2039929)) (node (node (lf 123708011454623) (lf 15436374118) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 53332689936415) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 15771959336) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 140202699579599)) (node (node (lf 756683911430455428) (lf 3227973) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1728707) (lf 1908965)) (node (node (lf 10537312389) (lf 3539315) (lf 10537312389) (lf 10537312389)) (lf 26941055115281) (lf 1679501) (lf 1007715)) (node (node (lf 34636696870935) (lf 10469531676) (lf 34636696870935) (lf 34636696870935)) (lf 9076653868811560468630) (lf 999917328870719638) (lf 16846119099))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 6913040483)) (node (node (lf 25840603766799) (lf 3227987) (lf 25840603766799) (lf 25840603766799)) (node (lf 1053944579064430754) (lf 136354877866086) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14430101703) (lf 1925347)) (node (node (lf 47830836371463) (lf 3539325) (lf 47830836371463) (lf 47830836371463)) (lf 12953460905) (lf 16040714439) (lf 1126035161941164210)) (node (node (lf 8191210140627843104910) (lf 10603749406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4094124083) (lf 1827035) (lf 70927023726655))) (node (node (node (lf 4764803079) (lf 3260715) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 123158187999296) (lf 100616656707719) (lf 100616656707719)) (lf 9371806279240076607646) (lf 1892455)) (node (node (lf 82209907429028706310520840) (lf 3211615) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11611185293) (lf 127557309087940) (lf 69826438291503)) (node (node (lf 2214797335) (lf 117657408552976) (lf 2214797335) (lf 2214797335)) (lf 33538661834773) (lf 15101206733) (lf 7986798647)) (node (node (lf 53328528777241) (lf 12885426211) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 15101173917) (lf 70927023841345))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929636) (lf 1925187) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115557171361) (lf 57731273498665)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 7449468943) (lf 1794243) (lf 16040927409)) (node (node (lf 120407194820755) (lf 14362001432) (lf 120407194820755) (lf 120407194820755)) (lf 11437512784544503578646) (lf 1728659) (lf 136905708339384)) (node (node (lf 123708011454609) (lf 16643981347) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 69825364418639) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 100067638165556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956063) (lf 9371954918371161194702)) (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 15772418144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1679557) (lf 15638241449)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 11215908654132681342992) (lf 6376005711) (lf 679987)) (node (node (lf 86441664234464075638292494) (lf 125354795368476) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719529) (lf 9076798001593970114710) (lf 70926889492541))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 106115691307167) (lf 59930430971941)) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702989) (lf 16644923512) (lf 3288702989) (lf 3288702989)) (lf 14430036103) (lf 68726792429613)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 16040714383) (lf 8389566565)) (node (node (lf 18144022470681) (lf 125354929586206) (lf 18144022470681) (lf 18144022470681)) (lf 12685107355) (lf 16846151899) (lf 115457138711704186097745982))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 15772155968) (lf 127005875364007) (lf 127005875364007)) (lf 35738221944865) (lf 108203214755541699262988326)) (node (node (lf 6493974569610265067656) (lf 3408225) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 127557309087880) (lf 16040911055)) (node (node (lf 10330320810210796666888) (lf 138548129792016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716796102272647188) (lf 14027432081) (lf 16712130775)) (node (node (lf 53328528744465) (lf 1597603) (lf 53328528744465) (lf 53328528744465)) (lf 35738221912093) (lf 2072733) (lf 70926889590881))) (node (node (node (lf 13745036271621) (lf 3522875) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121824421) (lf 16644595832) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118384) (lf 1621361843598311464)) (node (node (lf 15944596496403) (lf 3178857) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 5436448837) (lf 130857723297968)) (node (node (lf 1286173) (lf 876568) (lf 1286173) (lf 1286173)) (lf 101717107957911) (lf 1613973) (lf 2056315)) (node (node (lf 1335331) (lf 17046683683) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 123710025195735) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 117659824472116) (lf 99517145063557) (lf 99517145063557)) (lf 34638307647519) (lf 1843297)) (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433773) (lf 126459138850916) (lf 1433773) (lf 1433773)) (lf 1613957) (lf 16712016041)) (node (node (lf 30238650343447) (lf 3539321) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 7449731143) (lf 2023635)) (node (node (lf 88521357582479) (lf 138548935098396) (lf 88521357582479) (lf 88521357582479)) (lf 136902151184565) (lf 8120967193) (lf 14020102025499227553852))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 12214689846) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 107598678058756990325784612)) (node (node (lf 113811198713999) (lf 3178841) (lf 113811198713999) (lf 113811198713999)) (node (lf 7315365933) (lf 17047576702) (lf 7315365933) (lf 7315365933)) (lf 127008023044231) (lf 15906676941)) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 53331750395921) (lf 8523817079)) (node (node (lf 18144022437905) (lf 138549069316126) (lf 18144022437905) (lf 18144022437905)) (lf 16845856923) (lf 15101288605) (lf 1148555360443678942))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 14362001475) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806492703664705503264) (lf 9076870068535266394310)) (node (node (lf 7674638256168252850312) (lf 3375461) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 12175328519692063703106) (lf 16040714415)) (node (node (lf 50029859676187) (lf 286744) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571364) (lf 15101206673) (lf 17114783927)) (node (node (lf 106113677910173) (lf 15033720928) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810925) (lf 69825498701915) (lf 3162371))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 17047249022) (lf 101716168335497) (lf 101716168335497)) (lf 869298094524989600) (lf 15638257893)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 5167947789) (lf 129757943038128)) (node (node (lf 10478020867438799912972) (lf 17046683672) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 135802102669463) (lf 6376054855) (lf 8523833435)) (node (node (lf 811043) (lf 105564391079976) (lf 811043) (lf 811043)) (lf 7084401006900703232156) (lf 140202833862871) (lf 3178765))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 140202699612375)) (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160357) (lf 15772336214) (lf 128105521160357) (lf 128105521160357)) (lf 811075) (lf 136904835915945)) (node (node (lf 10537312403) (lf 3359091) (lf 10537312403) (lf 10537312403)) (lf 26941189333009) (lf 1679557) (lf 1007735)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (lf 9076653869361651925142) (lf 122609976533143) (lf 16980598971))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 15772057652) (lf 125906229436549) (lf 125906229436549)) (lf 96114251522628260181950494) (lf 15101321377)) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1925295) (lf 139653278580836) (lf 1925295) (lf 1925295)) (lf 56630151012359) (lf 1007723)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (lf 12953460909) (lf 14966989007) (lf 1859795)) (node (node (lf 7010483411371519295630) (lf 98966650126366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1116998273120780456) (lf 6376087579) (lf 139105000063164))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 12885450816) (lf 100617059377319) (lf 100617059377319)) (lf 140200551768223) (lf 1062977070778040484)) (node (node (lf 44533509398543) (lf 3391835) (lf 44533509398543) (lf 44533509398543)) (lf 11879686285) (lf 15637995657) (lf 9298226494919463764140)) (node (node (lf 963870386419851398) (lf 105562780467216) (lf 963870386419851398) (lf 963870386419851398)) (lf 12550856883) (lf 15101206735) (lf 8523800663)) (node (node (lf 53330676293663) (lf 12080930868) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 2072801) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 15302418532) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 9076870067985174806694)) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 1695939) (lf 16040960233)) (node (node (lf 102815008792731) (lf 12885426200) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 12470404365078690807826) (lf 8658034793)) (node (node (lf 106113677893777) (lf 1925155) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 69825498701855) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 136350717116456) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956087) (lf 122609976598687)) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1859779) (lf 15638241449)) (node (node (lf 12147990677) (lf 3252619) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 15906480269) (lf 1007699)) (node (node (lf 52228882915351) (lf 13087506460) (lf 52228882915351) (lf 52228882915351)) (lf 106115288719541) (lf 1108007568553951382) (lf 9372081034554964132026))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 15504023779)) (node (node (lf 43432789811215) (lf 3277139) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 2056427)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 11879653521) (lf 13893165199) (lf 8389599349)) (node (node (lf 8191210140627843072142) (lf 13087522846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341787) (lf 2056411) (lf 115457138711704186634747998))) (node (node (node (lf 4764852231) (lf 3309867) (lf 4764852231) (lf 4764852231)) (node (lf 127005875314855) (lf 125357211287616) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 61029942616103)) (node (node (lf 82209907429036952849072136) (lf 3244383) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218149) (lf 114362498449544) (lf 13503516619794991923246)) (node (node (lf 1677910025) (lf 123154966773776) (lf 1677910025) (lf 1677910025)) (lf 11363464594523139899412) (lf 1712333) (lf 7986667575)) (node (node (lf 35736342732817) (lf 12886237248) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977645) (lf 16980385949) (lf 70927023808609))) (node (node (node (lf 13745036271623) (lf 3473719) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940888539839889416) (lf 1597547) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115557105825) (lf 66527500754985)) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 1925339) (lf 15906513073)) (node (node (lf 981871590655615122) (lf 15033171992) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512780695877238806) (lf 14698602707) (lf 16712122552)) (node (node (lf 864779649745649808) (lf 16644333688) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557138589) (lf 69825364418591) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 8265145767599913156766)) (node (node (lf 9887797121270329483268) (lf 3227975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369609413) (lf 2040041)) (node (node (lf 17044108140563) (lf 3449251) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 7449747535) (lf 111830139851395718072385586)) (node (node (lf 86441664369572614550798358) (lf 126454307012636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 8120967255) (lf 14020102025499227619436))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 30239321546759) (lf 123157516910646) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117039) (lf 59930162274341)) (node (node (lf 113809185431687) (lf 3473751) (lf 113809185431687) (lf 113809185431687)) (node (lf 7315267629) (lf 16912449643) (lf 7315267629) (lf 7315267629)) (lf 15503777927) (lf 13429720636300764741676)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 8781650092566125265038) (lf 8389566517)) (node (node (lf 18144022470673) (lf 126454441230366) (lf 18144022470673) (lf 18144022470673)) (lf 16845873339) (lf 14967070875) (lf 115457138711701987074490430))) (node (node (node (lf 79187223900077411688054791) (lf 3178801) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 127005875298439) (lf 136352327729216) (lf 127005875298439) (lf 127005875298439)) (lf 11806208975238779502624) (lf 108203214782563847118569510)) (node (node (lf 7674566190327676371080) (lf 3490145) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 127557309071496) (lf 16040911023)) (node (node (lf 1269787) (lf 139647641436176) (lf 1269787) (lf 1269787)) (lf 93091568025196665124454420) (lf 1843409) (lf 16712130743)) (node (node (lf 53330676293657) (lf 14362001443) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 16980222109) (lf 70926889590849))) (node (node (node (lf 22541666164741) (lf 3211583) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716705222823) (lf 16912449603) (lf 101716705222823) (lf 101716705222823)) (lf 869299194305118368) (lf 1621361843598295080)) (node (node (lf 29138736029715) (lf 3260777) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 7315529805) (lf 1071986469257216176)) (node (node (lf 18143888236565) (lf 1925144) (lf 18143888236565) (lf 18143888236565)) (lf 105015777091735) (lf 14094467220) (lf 8523849851)) (node (node (lf 303139) (lf 17046986878) (lf 303139) (lf 303139)) (lf 139101174472861) (lf 140202833862875) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 6510338081)) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417379) (lf 15301697636) (lf 1417379) (lf 1417379)) (lf 15369543813) (lf 1925227)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 11879702673) (lf 5302181903) (lf 2023603)) (node (node (lf 105014166282391) (lf 139648446742556) (lf 105014166282391) (lf 105014166282391)) (lf 136901614280873) (lf 189124053827670) (lf 14020088513050675347516))) (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137479) (lf 15772074038) (lf 56628540137479) (lf 56628540137479)) (lf 140200551866527) (lf 107598678076771388835266596)) (node (node (lf 96217938911367) (lf 3211609) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315234829) (lf 138555109113976) (lf 7315234829) (lf 7315234829)) (lf 8486466157489704943750) (lf 15906676909)) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (lf 3691405331) (lf 1513254010252525584) (lf 8121147495)) (node (node (lf 35736342749209) (lf 139648580960286) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150620029082) (lf 2072795) (lf 1148555360443678910))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806492703664571285536) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 1695949) (lf 140203773452495)) (node (node (lf 50029859659795) (lf 1335320) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163571348) (lf 1728595) (lf 16577781975)) (node (node (lf 123705863954589) (lf 15301640227) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810909) (lf 53332690034719) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 123159664394326) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 16712016103)) (node (node (lf 29138736029701) (lf 3244399) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 7315496973) (lf 974965)) (node (node (lf 12684861595) (lf 86871887822876) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 6376054807) (lf 8523833403)) (node (node (lf 1351843) (lf 11274838056) (lf 1351843) (lf 1351843)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3244301))))) (node (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 122610245099679)) (node (node (lf 11342520453) (lf 3178821) (lf 11342520453) (lf 11342520453)) (node (lf 101716705222793) (lf 136353804124246) (lf 101716705222793) (lf 101716705222793)) (lf 1614019) (lf 15638257833)) (node (node (lf 12147925139) (lf 3391859) (lf 12147925139) (lf 12147925139)) (lf 35737416622097) (lf 15906480325) (lf 974931)) (node (node (lf 52229017165847) (lf 100066027552796) (lf 52229017165847) (lf 52229017165847)) (lf 9076626847213796245654) (lf 135804653068439) (lf 17114816731))) (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 15101206689)) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 1532067) (lf 15435915366) (lf 1532067) (lf 1532067)) (lf 56630687883271) (lf 1941739)) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 16040730831) (lf 1859763)) (node (node (lf 8191075032088930599054) (lf 100066161770526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1116998273120764072) (lf 6107586587) (lf 2089087))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 13087801408) (lf 96218610196615) (lf 96218610196615)) (lf 7084410014100092207262) (lf 1044961022799544484)) (node (node (lf 26939175837705) (lf 3440987) (lf 26939175837705) (lf 26939175837705)) (lf 15906250925) (lf 14027366537) (lf 1957999)) (node (node (lf 18143619768341) (lf 9664225296) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 123709085573265) (lf 8523800631)) (node (node (lf 18143888220177) (lf 12214255651) (lf 18143888220177) (lf 18143888220177)) (lf 33539064504349) (lf 1843357) (lf 70927023841401))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 15435874371) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 1908841)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (lf 4228243471) (lf 1794255) (lf 16040960209)) (node (node (lf 120407194837147) (lf 548888) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 1761491) (lf 13872528070710259515496)) (node (node (lf 123705863938193) (lf 1335403) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665309) (lf 69825364451415) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 35738356146207) (lf 140202699579551)) (node (node (lf 15944059559941) (lf 3342661) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 16712016101)) (node (node (lf 12147925125) (lf 3375481) (lf 12147925125) (lf 12147925125)) (lf 11215908654132681343016) (lf 1695823) (lf 1007667)) (node (node (lf 52231030431771) (lf 117658213859356) (lf 52231030431771) (lf 52231030431771)) (lf 101717107974313) (lf 1108003719927611542) (lf 2072701))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 8634112179769926238370)) (node (node (lf 43432789794823) (lf 3359063) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (lf 13893165191) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460881) (lf 16040845519) (lf 8121131109)) (node (node (lf 8191210140077751713934) (lf 117658348077086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94905178124558541550665754) (lf 1794203) (lf 115457138711704186634747966))) (node (node (node (lf 2617434119) (lf 3326251) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 126456722931776) (lf 127004935774343) (lf 127004935774343)) (lf 35738356260913) (lf 108203214782563847118798918)) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (lf 12684992653) (lf 1044949476048404616) (lf 13503584176538449985582)) (node (node (lf 2214797333) (lf 15771762704) (lf 2214797333) (lf 2214797333)) (lf 11363716799950764785700) (lf 15101206733) (lf 17114800375)) (node (node (lf 53330676293661) (lf 1597475) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 2072781) (lf 70927023808577))) (node (node (node (lf 22541129293831) (lf 3506487) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940892388331929608) (lf 1925315) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115288670369) (lf 66527500738601)) (node (node (lf 7748434236364146507923) (lf 3506535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 1053962173398220994) (lf 15638077617)) (node (node (lf 981886983818403986) (lf 15301640216) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437512784544503480342) (lf 14430134419) (lf 136905708339384)) (node (node (lf 1008894837821505680) (lf 16912449571) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139101174472885) (lf 69825364353055) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 12080144436) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705591) (lf 9371954918371161129118)) (node (node (lf 9887797121271134789636) (lf 3293511) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 385069) (lf 138553498501216) (lf 385069) (lf 385069)) (lf 13758931077) (lf 16712016041)) (node (node (lf 30238247673875) (lf 3473785) (lf 30238247673875) (lf 30238247673875)) (lf 11879702697) (lf 5436465167) (lf 2056439)) (node (node (lf 86441664369572614550765582) (lf 15771861020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 6510272537) (lf 114852675792889672658419772))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 107598678076773038304280644)) (node (node (lf 96217938927759) (lf 3490135) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009381) (lf 16913358972) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 13429788191944845393964)) (node (node (lf 100615985488007) (lf 3539327) (lf 100615985488007) (lf 100615985488007)) (lf 3959857203) (lf 1712209) (lf 7852564533)) (node (node (lf 35736342749213) (lf 15771877406) (lf 35736342749213) (lf 35736342749213)) (lf 12819325083) (lf 1843419) (lf 115457101795695841518534718))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 138551351017536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806492703664705601584) (lf 108203214782563297027211302)) (node (node (lf 7674638247921714299016) (lf 3514795) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 647245) (lf 17114718415)) (node (node (lf 17044376608787) (lf 10469212184) (lf 17044376608787) (lf 17044376608787)) (lf 11363716799950764670996) (lf 15101206673) (lf 17114783975)) (node (node (lf 53330676293649) (lf 14362632278) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311901) (lf 1135030266031079580) (lf 70926889394241))) (node (node (node (lf 22541666230281) (lf 3277119) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 16913031292) (lf 97318121824393) (lf 97318121824393)) (lf 869299194305052832) (lf 15638257893)) (node (node (lf 29139004465171) (lf 3342701) (lf 29139004465171) (lf 29139004465171)) (lf 11745419407) (lf 5436448781) (lf 130857723101360)) (node (node (lf 85835946946058649289785356) (lf 16643981336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 135802505339063) (lf 1761367) (lf 8389615707)) (node (node (lf 319523) (lf 98967321215016) (lf 319523) (lf 319523)) (lf 103915996946589) (lf 123710025195679) (lf 3490055)))) (node (node (node (node (lf 1089541) (lf 3293467) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 125356405981236) (lf 125905424130181) (lf 125905424130181)) (lf 69823216672799) (lf 8657838161)) (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532077) (lf 15772450916) (lf 1532077) (lf 1532077)) (lf 15369609413) (lf 893035)) (node (node (lf 30238247673863) (lf 3219847) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766697) (lf 7449862223) (lf 2056419)) (node (node (lf 122606352326807) (lf 10603487262) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184553) (lf 189124053745688) (lf 14020102025498824900668))) (node (node (node (lf 13221798021) (lf 3424553) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 136351656640566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015642808479) (lf 130307766132901)) (node (node (lf 113811198697607) (lf 3227993) (lf 113811198697607) (lf 113811198697607)) (node (lf 90673421238059478307602444) (lf 139654620758136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15637995717) (lf 16980484301)) (node (node (lf 819742003734659206) (lf 9663963152) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282405043) (lf 15101206735) (lf 8121147479)) (node (node (lf 53328528793625) (lf 11274616867) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 1794205) (lf 1148555360443547838))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 1679555) (lf 140203773452463)) (node (node (lf 10404369013426366930962) (lf 11274616856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 828761849185206420) (lf 6107619411) (lf 16577781943)) (node (node (lf 106113677910161) (lf 15302156388) (lf 106113677910161) (lf 106113677910161)) (lf 68723570745373) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 9731907719) (lf 3440961) (lf 9731907719) (lf 9731907719)) (node (lf 97318121808009) (lf 125358687682646) (lf 97318121808009) (lf 97318121808009)) (lf 565315) (lf 1908967)) (node (node (lf 29139004465157) (lf 3285391) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 14027432133) (lf 1007733)) (node (node (lf 10805813397) (lf 10469269532) (lf 10805813397) (lf 10805813397)) (lf 135802505322663) (lf 5839052823) (lf 8255135803)) (node (node (lf 1368227) (lf 13087604776) (lf 1368227) (lf 1368227)) (lf 9298010295745849426076) (lf 140202833862863) (lf 3293453))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 11275165736) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 140202699612319)) (node (node (lf 11342585993) (lf 3195205) (lf 11342585993) (lf 11342585993)) (node (lf 128105521225897) (lf 138552827412566) (lf 128105521225897) (lf 128105521225897)) (lf 1630403) (lf 16712016101)) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 1941709) (lf 974899)) (node (node (lf 17044242358287) (lf 105563585773596) (lf 17044242358287) (lf 17044242358287)) (lf 9076653869361651826838) (lf 1108007568553951430) (lf 17114816699))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 123709957996704)) (node (node (lf 17043571204103) (lf 3293521) (lf 17043571204103) (lf 17043571204103)) (node (lf 1925307) (lf 15772467302) (lf 1925307) (lf 1925307)) (lf 12027664488512300269574) (lf 1958123)) (node (node (lf 30238650327047) (lf 3506557) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 14966972615) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 105563719991326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358203) (lf 12765696389844703002650) (lf 70927023726687))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 1062977070777794724)) (node (node (lf 44533509398541) (lf 3490139) (lf 44533509398541) (lf 44533509398541)) (lf 12684992677) (lf 15637979273) (lf 69826438291535)) (node (node (lf 1677910037) (lf 13087408144) (lf 1677910037) (lf 1677910037)) (lf 1482805) (lf 14027448465) (lf 7986798679)) (node (node (lf 35736342732825) (lf 12215148598) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 16980385997) (lf 70927023841377))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920688686960707141640) (lf 15436636262) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115557171377) (lf 66527500755045)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 1925327) (lf 16040927441)) (node (node (lf 102815008776339) (lf 1597464) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503578662) (lf 1794259) (lf 16712122600)) (node (node (lf 123708011454621) (lf 1925283) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 69825364451359) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 139649252048936) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956079) (lf 140202699514015)) (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 15033262176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1459208065340948484) (lf 136904835899561)) (node (node (lf 810733704834072708) (lf 3408249) (lf 810733704834072708) (lf 810733704834072708)) (lf 11215841098488869093392) (lf 5436465223) (lf 811059)) (node (node (lf 86440483642843358226989070) (lf 123155772080156) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136901614297269) (lf 1108007568553853078) (lf 68727732019261))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 13087719478) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 1876069)) (node (node (lf 9961593105863934074886) (lf 3408215) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094042157) (lf 16643981419) (lf 4094042157) (lf 4094042157)) (lf 15503909063) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 7084346957107568115856) (lf 14966972559) (lf 8121131061)) (node (node (lf 1318945) (lf 123155906297886) (lf 1318945) (lf 1318945)) (lf 12819341499) (lf 14967070931) (lf 115457138711704186634616894))) (node (node (node (lf 4764917767) (lf 3391789) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 12885778496) (lf 100617059360903) (lf 100617059360903)) (lf 35738356260897) (lf 108203214782563847118798886)) (node (node (lf 97317584773257) (lf 3375457) (lf 97317584773257) (lf 97317584773257)) (lf 15906349229) (lf 127556637982856) (lf 17114718439)) (node (node (lf 2214797321) (lf 136349106503696) (lf 2214797321) (lf 2214797321)) (lf 11363716799950764785684) (lf 123709085556881) (lf 16712130791)) (node (node (lf 35736342700049) (lf 1335363) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311925) (lf 1679517) (lf 70927023611969))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920940892388331913224) (lf 16643981379) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7121298999747529801888) (lf 1621361843598311524)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1679437) (lf 130857723298000)) (node (node (lf 981886983952621714) (lf 15435874328) (lf 981886983952621714) (lf 981886983952621714)) (lf 93696104730988573316399126) (lf 14698569875) (lf 16712007864)) (node (node (lf 1008911880453079196) (lf 16912769148) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557073053) (lf 105784551419033653416149022) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 13087703092) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 9371950412022486253726)) (node (node (lf 86321394720901) (lf 3342663) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318609442) (lf 139653010145376) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1876165) (lf 1908905)) (node (node (lf 17044108140551) (lf 3506553) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783057) (lf 6375989319) (lf 2023651)) (node (node (lf 105014166282395) (lf 136349911810076) (lf 105014166282395) (lf 105014166282395)) (lf 106115288703145) (lf 8120885273) (lf 14020102025499227619388))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 56627600613383) (lf 126456051843126) (lf 56627600613383) (lf 56627600613383)) (lf 105015911309471) (lf 107598678076773038304280612)) (node (node (lf 113810124972175) (lf 3539287) (lf 113810124972175) (lf 113810124972175)) (node (lf 7315234853) (lf 17046683755) (lf 7315234853) (lf 7315234853)) (lf 118211393151111) (lf 16980484325)) (node (node (lf 118208171532423) (lf 9663873040) (lf 118208171532423) (lf 118208171532423)) (lf 3557187603) (lf 53331750412305) (lf 2023543)) (node (node (lf 53328528793629) (lf 136350046027806) (lf 53328528793629) (lf 53328528793629)) (lf 12550824091) (lf 16980386011) (lf 140203773386943))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 139650862661696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 11806492703664705601568) (lf 128108608413863)) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 745551) (lf 17114718383)) (node (node (lf 32437673631771) (lf 10603446296) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 1712273) (lf 17114783959)) (node (node (lf 88521357631633) (lf 15033172003) (lf 88521357631633) (lf 88521357631633)) (lf 33538661785629) (lf 1826911) (lf 70926620958785))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289447) (lf 17046683715) (lf 128104984289447) (lf 128104984289447)) (lf 869299194036617376) (lf 136904835916005)) (node (node (lf 15944596496389) (lf 3162479) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 7315497029) (lf 130857454665904)) (node (node (lf 10478020867438799962132) (lf 16912449560) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107859607) (lf 6376054867) (lf 8389615675)) (node (node (lf 417827) (lf 100066832859176) (lf 417827) (lf 417827)) (lf 139100905971885) (lf 123710025162959) (lf 3178761)))) (node (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 126455917625396) (lf 99517413499013) (lf 99517413499013)) (lf 69823216607263) (lf 12987084341976450596896)) (node (node (lf 112711552835717) (lf 3260747) (lf 112711552835717) (lf 112711552835717)) (node (lf 1925293) (lf 136354743648356) (lf 1925293) (lf 1925293)) (lf 15369543813) (lf 909419)) (node (node (lf 47830433718279) (lf 3375485) (lf 47830433718279) (lf 47830433718279)) (lf 97318390276241) (lf 7449731087) (lf 2056403)) (node (node (lf 105014166282383) (lf 10940039198) (lf 105014166282383) (lf 105014166282383)) (lf 864792845495992488) (lf 1794139) (lf 16980599021))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 128108474179749)) (node (node (lf 927828394321764486) (lf 3277145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 13356277897) (lf 16980484269)) (node (node (lf 963857191810515078) (lf 10939924496) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550840499) (lf 1712335) (lf 8121147447)) (node (node (lf 35736342749201) (lf 11275624488) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026805) (lf 16980336797) (lf 1148555359906676926))) (node (node (node (lf 11208351879) (lf 3473717) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (lf 106115691421857) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 1794253) (lf 140203773255855)) (node (node (lf 10404369013426501148690) (lf 12080021528) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846776247694688404) (lf 5839151123) (lf 16577650871)) (node (node (lf 123705863954577) (lf 15435874339) (lf 123705863954577) (lf 123705863954577)) (lf 106115557187765) (lf 69825498701903) (lf 3227907))) (node (node (node (lf 11342520455) (lf 3506497) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289445) (lf 126458199326806) (lf 128104984289445) (lf 128104984289445)) (lf 581699) (lf 15638257833)) (node (node (lf 10182728842672787832836) (lf 3342703) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450033) (lf 1712333) (lf 958547)) (node (node (lf 12684861581) (lf 10940022812) (lf 12684861581) (lf 12684861581)) (lf 7010591510958326464662) (lf 103367511432038389123694614) (lf 17114833147)) (node (node (lf 1466531) (lf 117659019165736) (lf 1466531) (lf 1466531)) (lf 1564735) (lf 123710025097375) (lf 3211535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b060da840908ad 0xdfe1bf871b070d 0x41c10f83f506c1 0x2b0e19e8382870f) (w 0x2b16083821906c1 0x1074563c7730f5d 0xb240c04ac98e8a 0x10cc1544acb858e)) (q (w 0x1c2c3d744298852 0x248c46d47058e0a 0x1d5c304858691b7 0x2b3e49688ac959b) (w 0x2b22568c92d10c9 0x2482569c5e30f8e 0x2b5e4688ad59246 0x13b405180b301a9))) (q (q (w 0x1c6438f87b895b3 0x1ebc386836895b7 0x1fbc498886d15bb 0x1fb645888b50fda) (w 0x22c62ff85f509d9 0x4ac56fc33306d1 0x2b8e3ab858a95c3 0x247c572c92d1255)) (q (w 0xd7c140835a95cf 0x162438c858e95d3 0x2bae2fb84a90b13 0x15ca576c37906b5) (w 0x2bc60868aef8932 0xf34579c0f9069d 0x2bde38886ff15eb 0x2a5452a81e11371)))) (q (q (q (w 0x109c21882a895f3 0x10c6314864c884f 0x243240fc923103d 0x294a57dc92b125a) (w 0x2bf654989b703c2 0x1dba57fc92310f5 0x247444d4b018d26 0x24ac49688ce9607)) (q (w 0x1fcc4818712960b 0x1a043a7876c9207 0x2c263e687ae960f 0x2172585c4430551) (w 0x1834571485d9226 0x12c40334b0d8aca 0x183421a87bc80cf 0x2c465688858961f))) (q (q (w 0x1902589c6990edd 0x2c5e24b8b158d6e 0x25844ae839112c5 0x234e46a88d29633) (w 0x114c58dcaff10b5 0x2c3455e4b1d8696 0x1d7c1c14b0d950a 0x2c86257858c963f)) (q (w 0x25744b1839d12e9 0x25741cb89629647 0x2c9e3bf87a2964b 0x1d5c30684b10b1d) (w 0x86c54e82a88b1f 0x1622594c1fb0426 0x102c3d74b2b8962 0x2cbe1cd8b12965b))))) (q (q (q (q (w 0x2a2a598c92d10f1 0x154c2684b338cce 0x2cde5688878966b 0x1c0443e885d06a9) (w 0xd6a58ecb1d08a6 0xc741544b398e36 0xb9417083669677 0xb96432836685c3)) (q (w 0x108a432c33306a1 0x2cf638683350f56 0xd2e1aa87010695 0xd563a687511511) (w 0x1a6459fc7530ed9 0x1fbe3f788229683 0x136442588cd1141 0x1d443b54823852e))) (q (q (w 0x2d1612483849687 0xd6a5a3c7530ed5 0x2d2e0828b498682 0x6a5a6c32908e1) (w 0x84c1b04b4f8962 0xa5c3f4884c96a3 0x216c491890e909b 0x2d563ac838296a7)) (q (w 0x2af25abc70f0c71 0x2c145644b598e86 0x13f42684b058c3e 0xafc1544b5b899e) (w 0x2d7e491885a96bb 0x29c64f58a710035 0x19825b0c4b10b19 0xdfa5b1c24b0eba)))) (q (q (q (w 0x10e41544b658486 0x24ae598892a96cf 0x1d343b34b6988b2 0x2c8c3e7897916d7) (w 0x2d3a5b6c9750ede 0x7f41474b4f890e 0x244c4884b6f83f6 0x1d945b9c87d16e3)) (q (w 0x23925bbc45916eb 0x2dee46c8b79925a 0xa5a3bcc7790f5d 0x1d343b5484b9096) (w 0x1a14126829096fb 0x2e0629486e096ff 0x13b2282c5050ddd 0x189c29385a90a06))) (q (q (w 0x2e1619486f69707 0x216c1b487eb10cd 0x1cfc39788650666 0x267c4d5801a970f) (w 0x2e263af83849357 0x2e2e0fe81ff138e 0x2e3634b83290521 0x24925c7cb3708ad)) (q (w 0x2e4e1a78b9190ba 0x1ccc07c83db0f2e 0x2e5e4898924972b 0xd2c5cccb910f2d) (w 0x2e762d587289737 0x25825cfcad1123d 0xd9a5d0c95f071e 0x2e3c1b34ba38816)))))) (q (q (q (q (q (w 0x24825c7c7450816 0x2e9622b8aff95fe 0x195c5d3c74f0ecd 0x216c491883a8caf) (w 0x20f4489887c9753 0x18462d986109757 0x21bc2bf87f1116d 0x2ebe24b8644975b)) (q (w 0x2ec6101820912da 0x2ece248854b09a5 0x1ccc1ed8b990699 0x2ede0d68956976b) (w 0x9a25dcc1c312ad 0x104422c4bbb8406 0x1dfc3dc4bbd8386 0x24c44898868977f))) (q (q (w 0x2f063d7836710d3 0x1c423890b0fbd 0x2f161fb82a89787 0x2f1241ec9131079) (w 0x24843cb4bc587ce 0xccc1a64bc78fd6 0x2f2e38486369793 0xd9a5e6c40b08b1)) (q (w 0x2f463a28bcf8666 0x3b23f3c7e90fcd 0xb1c15447e98682 0x2b0c1ae835b086e) (w 0x235445a4bd3867a 0x2d260808b48916b 0x2f425eac20904d1 0x102c5e04bd18816)))) (q (q (q (w 0x2f663c0872897af 0x1bba5edc1d912ad 0x10745e04bdd8d5a 0x1dcc3e387450bc6) (w 0x2f8648f879697bf 0x1e5a5f1c6b90c81 0x2c6c22b4be5974a 0x13b25f3c34f1637)) (q (w 0x1bdc37885210d82 0xb143774be9890e 0x1d2c57042c58dee 0x1bbc16286c295c3) (w 0x2fb63c382a897d7 0x116c5f7caff0f29 0x205a5f8c3cf0e66 0xfbc21348178fe2))) (q (q (w 0x2fce0ec847908ee 0x1f7e3f087df000d 0x11c2172c7f305c9 0x1b0a3f0c2f305da) (w 0x1fce37886f70a02 0x23fa5fac163034d 0x13dc3c94bf7909a 0x2fee19e835897f3)) (q (w 0x21ba420c7f11081 0x1fc4431486f8fe2 0x218e5e182968fe3 0x2fea5e1c6ad0f25) (w 0x211c14b4bfd8442 0x2ffe3878366908f 0xaa244ec89d09b1 0xf941544c0187be))))) (q (q (q (q (w 0x236c41d43e587ea 0x301601c835a9807 0x2e8a603c2c706b5 0xe3c5fd4ba38e8a) (w 0x302e1c78ac29813 0x30363a2811906d9 0x1a607c70d0f5d 0x30323ecc7db0fb2)) (q (w 0x240441f47db883a 0x2fb63558bec907f 0x115a606c0751291 0xd0c1dd4c1187aa) (w 0x30563bf87ba9827 0xd961b6870706c9 0xdb652383931461 0xdaa456cb311159))) (q (q (w 0x127c3224b318666 0x102c3808be4982f 0x35a60cc773171e 0x1c343cb4c1b8132) (w 0x248460fc34f183b 0x35a3f5c7eb10b6 0xd14394485b864a 0x58407649218ad2)) (q (w 0x10ec3e14c218206 0x249c4308c1e9847 0x1d145eb49278e66 0x307e496883897af) (w 0x162a612cb1b0699 0xedc3944c278aca 0x2c0c46443b78772 0x1e1c61143b989b2)))) (q (q (q (w 0x2c0e185845a9193 0xfea600c3e91801 0x2c441a74c23858e 0x30ae2e2899a9853) (w 0x116a616c5650ae5 0x1ca2617c3d5038e 0x10443d74c318ada 0x14043784c338bd6)) (q (w 0x1a4c3b64c358dee 0x11cc18b8c00986f 0x18f41ac431788ee 0x1dac38a871b0f46) (w 0x1a1c3b4463d8ede 0x30e618c84768ed3 0xcf45fd803915d9 0x30ee05a80d895db))) (q (q (w 0x30f60ab81591045 0xb4a61fc5530995 0x24c2620c3230dc6 0xa742234c439226) (w 0x2409f4c458532 0x2e5c46e4c478016 0x161a624c79511bb 0x30146044c4b8bee)) (q (w 0x17c42c34c05867a 0x15b42c64c4d8ad6 0x31463af8133189f 0x184629c13314e1) (w 0xf841f782a898ab 0xfbe19182a887c3 0x221a62bc32308f1 0x89c1ac4887923a))))))) (q (q (q (q (q (q (w 0xe1262cc29d067e 0x208a62dc06300ca 0x134a62ec6c70d92 0x18ac32d4c5f8aa6) (w 0x318e2d6816c98c3 0x15fa632c5eb1591 0x1c341b74c678e22 0x2404498886b0f6a)) (q (w 0xdbe47488eb1226 0x315a634c3191801 0xdbc3274c5787d2 0x1e6c46e863686df) (w 0x237639886b1040e 0x1e8a470c8d511c1 0x310c4744c6b8d5a 0x288c45889a29887))) (q (q (w 0xc8c21348b1942e 0x23aa636c47308f2 0x150c31348eb9202 0x31c62fd862698df) (w 0x189a46ec3dd11b9 0x2392639c5430bee 0x2a461e48e5983e 0x29c0548862983f)) (q (w 0x64c0ca815702aa 0x240446f40a98366 0xd6c1d78c2291bf 0x2d417e4c2386ba) (w 0x109421583ee98eb 0x24421f7c47308f2 0x2e5e3cb8911972e 0x31de31484a10ca1)))) (q (q (q (w 0xe021ddc1630775 0xd8263cc759085e 0x95263dc02f0062 0x31f6179837b00c2) (w 0x2ad263fc6b70f45 0xbbc5ae4c818f46 0x320e49787ac96bb 0x1ee2642c4291871)) (q (w 0x154c37b4c878d9e 0x1f9c0034c898d12 0x5e40478c3c8fcf 0x2aa2645c1b302ee) (w 0x17c42c44c8d846a 0x19d43ad865e991f 0x94c1c24c918c56 0x11dc2158c009927))) (q (q (w 0x2d40d54c9588f2 0x326605880d8992f 0x2d9a64dc3af088d 0xa841fd4b67887e) (w 0x327e111835c993b 0xcf456182f30709 0x1c543c182a905e7 0x328e314864e9943)) (q (w 0x326a652c75d1585 0xd7264dcac305e6 0x17e45714c07980e 0x24cc45a857e994f) (w 0x220644188809953 0x326a655c6290ca1 0xcf41ad82f317a6 0x1dcc3e4879697a7))))) (q (q (q (q (w 0x10bc3ac8ac2995b 0x32c65f687ba995f 0xd742b98497044d 0x32d65bd86389967) (w 0x32de2a9867d09a1 0x342470c8e11029 0x50265cc05900be 0x11da0a0c1430022)) (q (w 0x23a20a1c1e1084e 0x10ac61c48e99226 0x244e1f883e30552 0x30e635c84930c81) (w 0x32ee1f883e30551 0xff614c82a107f9 0x196265ec7210f75 0x220c4154cbf8c56))) (q (q (w 0x33063b987ac9057 0x32da5acc73d16b1 0x1dcc6194cc38966 0x28fc1ea89849867) (w 0x1ef436b8bec998b 0xf544c94cc78f82 0xffc3de4cc99556 0x30cc2088b689997)) (q (w 0x23245858cc696d3 0xfba585c7550d9e 0x1ef2634cc9518d2 0x32565f682a90876) (w 0x1efe3df87150f81 0x89a3e0c5eb158d 0x31f201bc0370592 0x7ec01b4c7d83fa)))) (q (q (q (w 0x95e0fe8256806f 0x1b823c5c6ab0f15 0x121c25d46e18d4e 0x18b6245862c8977) (w 0x96a12ac1fd04a9 0x7f412c425b83fa 0x1b0e35286c284b3 0x892113c1fb044d)) (q (w 0x7ec114422583f6 0x8ae0fd822a8453 0x302a5c0c6a71701 0x1d443b34c0b8ea6) (w 0x333e3a8876c999b 0x2d72657c38b195d 0x1a7435a4b5d83f6 0x1ace34e86b28d6b))) (q (q (w 0x90211ec1f50479 0x7d411f424183ea 0x158e2408562847f 0x1b32253c47f094d) (w 0x11f424746cd8d3e 0x1b2e34f86ca891f 0x2192108c1f30421 0x4dc2c748658e5e)) (q (w 0x2dfe03f8b7e8b1f 0x2bb2602c38f1809 0x1ce4584437986f2 0x2c263a28b2c95db) (w 0x30ca596c3951681 0x1d0c3e04b418e86 0x1fb63a287ec8f83 0x2fa25c1c4851705)))))) (q (q (q (q (q (w 0xa9462c4be9853e 0x2f063a28bc0854b 0x2da260cc7c91831 0x1a7c62e4b698e86) (w 0xdbe3a4836e9867 0x2cf256cc01515b1 0x1f940034b3d8666 0x1f763ee80068fcb)) (q (w 0x14a003c7e3000d 0x210c14b40538fea 0x1fd642282968fc7 0xaf214bc849052d) (w 0x214417542bd909e 0xeb643883ac85d7 0x1362421c89909b1 0x227c26c48459136))) (q (q (w 0x213e45084d89093 0x158a26cc8a309b1 0x22ac2b148519152 0x21c646185a68ac7) (w 0x169a44cc8c70b4d 0x241438945a7918a 0x227e48487129137 0x209a389c9070e25)) (q (w 0x248c15e4827925a 0x21c64918870857b 0x201a44dc9231135 0x240417548079202) (w 0x205646a881485d7 0x14a414c8d51051 0x235444c405391aa 0x209644188249133)))) (q (q (q (w 0xeb2404c8831011 0x246c44743ad9106 0x223e48d88f69107 0x210a3f1c91b0fc5) (w 0x247441748439236 0x1f7648e87dc905f 0x21123fac91d0fe9 0x242c4184845923a)) (q (w 0x20d648588349063 0x224a444c90b1111 0x242c45e48939216 0x214648588509143) (w 0x1a451c8fd11e5 0x23f414b400791fa 0x212647e8848852f 0x200a3fec8cd0ff9))) (q (q (w 0x233440e4803919a 0x222e466888a903b 0x229a44ac8cd1129 0x233446048a7919a) (w 0x1f9646687e49153 0x2012427c8cd109d 0x29b400d480590ee 0x138e271801a90ef)) (q (w 0x6a244c4890035 0x273400d4485890a 0x22f6535801a9157 0x6a23dc47b0035) (w 0x122c00d4487890e 0x137626e801a8917 0x6a274c4e90035 0x298c00d48c193fa))))) (q (q (q (q (w 0x2316522801a9187 0x6a463ca750035 0x296c00d48cd94f2 0x23ce517801a91ab) (w 0x6a47bca670035 0x297c00d48fd92ce 0x241650b801a9203 0x6a483c9470035)) (q (w 0x64276401b9316 0x24264e884ec8033 0x13b2007c00f09d9 0x279c4844015802a) (w 0x21de4f3887689db 0x22aa316c2010c59 0x279445e48ab83e2 0x11ee4e7847a917b))) (q (q (w 0x2302245c2010915 0x277446148c1937e 0x23164e588c49187 0x2332463c9ef118d) (w 0x275446a48cd93e6 0x23ce4e388f291ab 0x23f247bc9e111ed 0x276448048fd92b6)) (q (w 0x24164e189049203 0x6a483c93f120d 0x1f245a0401b92fe 0x242e3e48b689213) (w 0x2cf248dc00915b1 0x2dd422d491d8e0e 0x8245ab834c9247 0x1f342088b76925b)))) (q (q (q (w 0xf341e78998927f 0xcdc19a8862928f 0x1a2424b84d292cf 0xc4113498b8aa6) (w 0x24b24e6c35d180e 0x24b639a8b5f11b6 0x3c00a801914e1 0x4ac1b449d19562)) (q (w 0x1d7432f49fd8812 0xda2517c24b142f 0x1074632893510de 0x1f1439e812b0666) (w 0x17cc2fe8014948b 0x297e20e8ae094b7 0xccc3b28b53069d 0x299e1a0835c94c7))) (q (q (w 0x115a535cb6716a9 0x1342536c76516e6 0x1bc253ac5530d2e 0x111253cc67f0d9e) (w 0x1dfc5df87bd05f2 0x10442048a40888b 0x2b865ba8ac095b3 0x260a59ec21906b9)) (q (w 0x2a825a0c3cf07aa 0x6525a9c72b0e5a 0x6540558193183e 0x2d5621584768157) (w 0x1d7c09d8cb90709 0x2da601c835896af 0x1e4a152c2a5067e 0x236c56a86370e12)))))))) (q (q (q (q (q (q (q (w 0x8dc4314b738e62 0x1dfc3de4b758462 0xcfc152835a96ef 0x307e08a87de854b) (w 0x16323bcc5d90ef1 0x8d46514c598e3e 0xeee19f83ba98bb 0xd9c105833910c5)) (q (w 0x7cc1344cd184d6 0x4c40764cd383ea 0x5841a08cd58ada 0xcec1b441618202) (w 0x10b41c14cd7822a 0x1d7c19e838b0272 0x245266cca3d136e 0x1d5c5bb4cdb907e))) (q (q (w 0x18d43568b2696ef 0x11f42418a6114ee 0x337e1c58bfa99bb 0x2ddc296860313a1) (w 0x89a670c757182a 0x4e42c54ce3857e 0x339e11a865099cb 0x43423d4ce98c52)) (q (w 0x12b42654ceb820a 0x33be28189d099db 0x3386593850719c1 0x2742678c4a91599) (w 0x162c679c60b0c0a 0x15942e6875f0272 0x33de07887e499eb 0x3c00a80191189)))) (q (q (q (w 0x33e63868366918b 0x2ae400780151199 0x25c04180da99f7 0x326603e8c9899fb) (w 0x34267fc43508e9 0xe0a680c0b10132 0x105c3d74d038716 0x7e431b89da9a0b)) (q (w 0x47460f4d0783e6 0x307e09d88cc823b 0x2caa684c11906d1 0x178c4db4d0b826e) (w 0x24d441581929a1b 0x21bc5728adc9a1f 0x1e4a688c8d7119e 0x4dc5b04d138d46))) (q (q (w 0x1dde3bb879696c3 0x1d5c3e143c98792 0x33f464c8a709a2b 0x34366868abc9933) (w 0x2c342c7813114e1 0x2c3603481508b1f 0x163e55e858f1509 0x345e098813714e1)) (q (w 0x1eb2629c13b18a5 0x1bd268cc2d905ba 0xcf41d14d1b8d8a 0x163268ec36106be) (w 0x1f8c4294d1f8272 0x210c4524d218622 0x12bc2c348a58a76 0xacc35a4d238eb6))))) (q (q (q (q (w 0x123c3f3888c8d6b 0x349e23e80291a4b 0x34a619e838b06b5 0x225a63ac43d18e9) (w 0x1a8431b4d2b8fce 0x11c41f48cc68d43 0x1942696c38b085e 0x4cc4634d2f8e1e)) (q (w 0xb5c1b24d318276 0xb641b34d3385b2 0x344e34e8d129a6b 0x34de0fa81f304d5) (w 0x33fa3bbc3c30eed 0x13c3284cff83ba 0xb7416b8ca2809f 0x34ee46f89149a73))) (q (q (w 0x13a69ec3ed1a51 0x13c4247404f809a 0x35061ff83669a7f 0x18d26a1c6cf0ded) (w 0xfb45fd4d458c52 0x213447a4d478716 0x1eaa35ac69d0d6a 0x6526a4c6a30d3e)) (q (w 0x1efa16dc2d905b6 0x12bc32c4d4b8d9e 0x353e314804e9a9b 0x1a82655c73b1955) (w 0xabc3ca46a18d3a 0x101422b4d518d62 0x340e19e8d029aa7 0x35426aac03d0909)))) (q (q (q (w 0x89a5e5c6b11796 0x9c1354d518d7e 0x6400a88c29aaf 0x1b3c3e14d59801e) (w 0x82c039826e9ab7 0x357e39d8ca29abb 0x9b26b0c10d118d 0x9ba6b1c813107e)) (q (w 0x1b3c3304cdb99b6 0x7ec6aa4d658eae 0x359e09c83889aab 0x1eba462ca511189) (w 0x1dec3d64d698bbe 0x35b608c836a9ad7 0x35be2b985030ba9 0x2c9a6b8c8eb1229))) (q (q (w 0xaa21fbc3f70d7e 0x151c06b4d73854a 0x642434d75816e 0x23fe47f86ca9aef) (w 0x35e63e18c7d0b21 0x2f126bdc4290f75 0xf0c6a94d7d8dae 0xc04183884a9aa7)) (q (w 0x1b4c128865a9aff 0x34b41918cc69b03 0x2352696c759085e 0x2a0c00c800f002a) (w 0xe2c21584709b07 0xe2c21684709b0b 0x108e43a84229b0f 0x1b3c2c887230cb1)))))) (q (q (q (q (q (w 0x354a43ac67d095e 0x9b26c4c77715fe 0x101c5d5c4591756 0x1c743e14d8b845e) (w 0x359443a865918fa 0x3596257875b0d9e 0xc2c37c8557129d 0x314c2c54d8d85fe)) (q (w 0x301c6594d8f8ebe 0x32ce5788341020a 0x16243ab81371a19 0x32cc53884b10b0e) (w 0x27ac2eb8d8f0746 0x1632686c56515e2 0x36463af84b10276 0x15cc2d984a919dd))) (q (q (w 0x4cc08280ed18a2 0xcf46c78d9114e2 0x132a6c9c56515e2 0x27446cac54b0922) (w 0x161c2c6860300ae 0x12c42b2875719e2 0x2aa43328c5c9b2f 0x1bd46c686c50cfa)) (q (w 0x187c17f86ad0a6a 0x23a446984590f26 0x24c4499888115aa 0x102c5848935125e) (w 0x365c55e87730e8a 0x28f41d18cb314e2 0x15945788d0d1b26 0x27ac12e87310faa)))) (q (q (q (w 0x16645298a85153e 0x366644084569b1b 0x2d9c60a8d7d19c1 0x2aec55889eb07ee) (w 0x2f146b94ce18ebe 0x1af427f86f49ae7 0x180c30482ef13a2 0x35cc36b8bbf0f76)) (q (w 0x27ac3ab877f07ee 0x115a6b9cabb1562 0xe8c6b94d7d90fa 0x1c0c3d84ce199c2) (w 0x4e44db47b18f66 0x29441481948f67 0x4643ed80d910da 0x294c20589b703de))) (q (q (w 0x345c679858883df 0x7bc33e8c8c9ae7 0x253c2ab807d09a2 0x7be52982ff0616) (w 0x2b941b4870d1611 0x116443c8c8d95a2 0x35cc4db811903de 0x102c6598a710962)) (q (w 0x173451e83a30e8a 0x34346c98af10ba2 0x338455e87cf0aca 0x18645298d8d1576) (w 0x166454289eb04ba 0x33863a48c5c83df 0x9b2686c429198d 0x10a46584d8d91ca))))) (q (q (q (q (w 0x9aa658c3230632 0x18a411a86391806 0x367657287ae9b37 0x336469685e31579) (w 0x33662eb89eb147a 0x34826b2c67d1ac9 0x346a6cfc4130832 0x18dc62e8da18d5a)) (q (w 0x219c43588db11d6 0x18a41318d9f06ca 0x2742131c2350e92 0x208c36a878509de) (w 0x104c20c87bf0f7a 0x29bc55789e907fe 0xd6423180da9b3f 0x1efc37a872105a2))) (q (q (w 0x317410186c50f72 0x21ac41f88eb04d2 0x98c6cf83651b47 0x26dc08c85db0bc2) (w 0x1d44a7855719fe 0x112c55789e900d2 0x1cc419183e90556 0x175c68683f71576)) (q (w 0x8d43a489eb1562 0xb4c04f858e99ff 0x1b04420826b0406 0x1e1462e89d111de) (w 0x1efc3de86c50daa 0x343419183e9086a 0x1d244f58ab10eae 0x2af46b28aa9046a)))) (q (q (q (w 0x2a1466c825d0bae 0x128456d8586813f 0x163e62e86510d8a 0x367c1b2886b11d6) (w 0x26dc08c85db0bc2 0x34341558cff013e 0x18a44f58ab10eae 0x359455482350e92)) (q (w 0x336412e85d7157a 0x35945548669150a 0x175c542825d157a 0x176e20a884a813f) (w 0x3b42b985ad19dd 0x12a42588a71020a 0x345c61385890e36 0x26dc2f0c56515e2))) (q (q (w 0x175c04f85e319b3 0x7bc2cc8a85153e 0x132c01789cc813f 0x31544e884950a96) (w 0x31e430186090b06 0xcf41c58d2d195e 0x14643284c5593d6 0x1d24314866918ba)) (q (w 0x10644314cef846a 0x35b41b283390676 0x98c6d18cff8232 0x1bc03a894f0aae) (w 0x2abc4f4806900e6 0xfa4155844b14de 0x8d43a486690646 0x34341fb8abb0e62))))))) (q (q (q (q (q (q (w 0x98e08c89eb1562 0xcc4077820306bd 0x21046b6815104d6 0x367e08c886f102e) (w 0x98c6cf88ef0b1d 0x2ac43ab8d0d07d2 0x1d24314866913d6 0x9746b28aa9046a)) (q (w 0x1b3c61a426399b2 0xacc31b458f8cfa 0x33fc380820704d2 0x21bc42088db1ada) (w 0x1c4a66cc8ef11ce 0x1dd40ad87311132 0x211455d833b0ac2 0x1bd444886bd0fba))) (q (q (w 0x194467786c5094e 0x2abc4f48cd918ba 0x1d2431484ef14de 0x2aa40adc669046a) (w 0x1d44a7832d0b1e 0x13be2a5807300de 0x163e3678cb10b1d 0x56c05684a300a5)) (q (w 0x9b413582ff0416 0x33bc47788ed1082 0x2fda029c2350232 0xce420c86cd040e) (w 0x35b41b28c5d04d6 0x204c5688b79107e 0x8d43a48119101e 0x56e2488572815b)))) (q (q (q (w 0x10660a880ef0aca 0x106433480530159 0x152c277858f1552 0x18244db89d10232) (w 0x28f413186030c1a 0x97455e875718aa 0x2ac455789e913d6 0x7bc2cc8a85153e)) (q (w 0x364c51e4053813e 0x98e2b28d22815b 0x225c0ca8805015d 0x1b2443684a71052) (w 0xdbc3ed8cef0ca2 0x2aa4314823519b2 0x17844db8263083a 0x29bc55789e90296))) (q (q (w 0x27c0568745153e 0x1cc0298599150a 0x134220cc07500de 0x19a455484a3895e) (w 0x253c2ab84190cca 0x2a1454f806900ea 0x12842c444198b32 0x34ac25344ef8222)) (q (w 0x64c105804b01c2 0x9ac3288151032a 0x20fc47588151052 0xdbc435886d0d8e) (w 0x2aa431482350fb6 0x26dc131841d0232 0x2a1453789e90bc2 0x98c55445e18e8a))))) (q (q (q (q (w 0x2b420c85e10cd2 0x27c2cc8a85153e 0x19f4251441980a6 0x1c4e36287b48bc3) (w 0x201629f854b13a1 0x1f6c409c86915a5 0x77428480da908b 0x5543ee41dd99e6)) (q (w 0x17440c98891132e 0x194455d8829094e 0x3364422886d19de 0x7744db841d0fb6) (w 0x2aa43348629046a 0x253c19685570bc2 0x1cc03780750296 0x29bc55789e900d2))) (q (q (w 0x18520eeca850e8a 0x198436888998b52 0x1e9430c8845045a 0x1bdc196808897ef) (w 0x18542f0852d00ae 0x2fdc55d85bb100a 0x12bc2c68d17136e 0x1e9430c875b0cfa)) (q (w 0x176a5fbc56515e2 0xc0c1058cd10fca 0x21bc420826d04d6 0x33bc25345db8e8a) (w 0xf24364884b112a 0x23bc4948c5d0ca2 0x237439882350e8a 0x31563b986690c52)))) (q (q (q (w 0x205c2ed811502a1 0x132c03e894f18aa 0x29c446e80410962 0x173c0778105132e) (w 0x33cc40284910ae6 0x1dcc42289b70c0a 0x29bc55789e90f8e 0x19a4542856515e2)) (q (w 0x218a08ac2350c52 0x81c07881570096 0x5440c981950416 0x2054414826b0ca2) (w 0x21b4364883f11d6 0x4643ed836f10d6 0x33cc4cb89b7083a 0x45455d85cd0ba2))) (q (q (w 0x2aa43348629046a 0x2b43a281dd17ee 0x7bc04f80530832 0x29bc55789e904ba) (w 0x14e2cc8a85153e 0x58419685571931 0x265c52989b7129e 0x7240e981bd03a2)) (q (w 0x16645428053035e 0x17540eb80d280a7 0x27e27280b70a8e 0x1e8a056cba51959) (w 0xbe464a40f18f06 0x4561fb8b77177e 0xe3c5fd8c05044d 0x776369866083a3)))))) (q (q (q (q (q (w 0x2f140f7c6bf0f45 0x31140e844198552 0x35520e8cc0b1936 0x1c7432c45db802a) (w 0x21bc4774ba58f72 0x30162218cc697ef 0x2f963ea83d517c9 0x213a5f7cbef08ad)) (q (w 0x362a2ecc5df0bb2 0x12ac3304c458602 0xb9441c4c558da2 0x34dc601863885cb) (w 0x33ea601c1f303f2 0x1eb262ecab90032 0x1b143d84c998e8a 0x8d46c686509937))) (q (q (w 0x334633486290e92 0x21b466cc81502a1 0xc8c18c82a899f7 0x7fc0fd835899ff) (w 0xfde1fb84289a57 0x16426b2c3991685 0x1c8c32f4d8b8942 0x43400d4d8d8b22)) (q (w 0xcb44a64d938216 0x12a42588d769b3f 0x368e3a48ce69aef 0x36961af80370301) (w 0x212a6d3c31b01ad 0x1ac428a853b114e 0x1e4c30f83390d5e 0x234c1b481951a26)))) (q (q (q (w 0x24cc437882b15aa 0x7d41178935125e 0x1cc43b988451592 0x1d1420e81190bc6) (w 0x21e456883688a77 0x229e3a28c8c908b 0x229a499c105090d 0x3442646c4090bc6)) (q (w 0x15945784d118e8a 0x125624a84d29a27 0x36a6254860b0b0d 0x364a6d5c07d09a1) (w 0x102c4534d93820a 0x196417b8254914f 0x1aa43164dad8cbe 0x134401984c88c5b))) (q (q (w 0x36c656883649b5f 0xd6a6d9c1050ae5 0x36cc2434b6996d2 0x344c2b284b1097a) (w 0x36d602b84ca897b 0x1d446dbc6930ecd 0x16226ddc0531b73 0x12226dec4b10276)) (q (w 0x1dcc3d54dbf8ada 0x370e1cc876a9b83 0x1eea6e2c6d517d5 0x2d406b4dc78dae) (w 0xf941ad4dc98636 0xe3c61b4dcb8216 0x14c5188dcd8ea6 0x8bc1334dcf9b76))))) (q (q (q (q (w 0x99e35786311046 0xdc6e8c34106bd 0x12b404f88d502fe 0x124424c85bd1b06) (w 0x155c4d684d109a6 0x1a403a89490a76 0x2634085825d0c32 0x102c53e873117ca)) (q (w 0x1f545b58a890ee6 0x291c0e98dcf150e 0x235204fc0531b76 0x35c03e80371ba2) (w 0x16f46c180b701b2 0x26b40eb8cfd0b9e 0xc2c4a4853b0aae 0x2634085825d05fe))) (q (q (w 0x2b41de877317ca 0x29f43988dcf0816 0x291c0e98a870faa 0x35743ef417f9b76) (w 0x31144238bab0466 0x99c22c887d107a 0x335c3bc8d690f26 0x2b445728ad5107a)) (q (w 0x116443c887b10fa 0x27c05683d302fe 0x1dcc3a2840b1b12 0x274c0298b6b1512) (w 0x373c0e98a8114b2 0x2a1c3988a470faa 0x14c3498dbb14fa 0x13242b8835e813f)))) (q (q (q (w 0x1afc3d08529044e 0x2bc438d86f90dee 0x5fe29f87670e32 0x2eac43c814b1b61) (w 0x360c0bf82ff08b2 0x29fc2dd8669046a 0x2a243a7840b0b9a 0x29f412e8b6b0ece)) (q (w 0x373c6dd8a4703a6 0x1d9a04fc053013e 0x14c04f87cf06aa 0x14c3498dbb148e) (w 0x52e1cc876e813f 0x14c3498053013e 0x2da46a88358813f 0x5fe38a871b0f46))) (q (q (w 0x99e2b284bd0b0d 0xda229dcd3908b1 0x129a622c1190812 0x16645294d5180a2) (w 0x36c611d836a9b13 0x212c42387e5023a 0x144c287864c9b77 0x373e08583608a1f)) (q (w 0xb606c802d01ad 0xd926e8c6030b0d 0x36ea6e9c1190812 0x195c32d4dbb8e92) (w 0xf3c3ca46578cb2 0x39c00784869bab 0x18c2b985c10b6a 0x376624b82269baf))))))))) (q (q (q (q (q (q (q (q (w 0x31ba6edc5390c3d 0x149c25d4ddd8bfe 0xfbe48983ee9bbf 0x32c2489c75d1925) (w 0x1e5a649c7550d9e 0x1ae437c4de1877a 0x2b5e56b861e9bc7 0x2b1c3b98bc7125d)) (q (w 0x1a1c3b74de587b6 0x315c21484729bcf 0xf431f82269bd3 0x376624c8dd88c7f) (w 0x37ae1ae8c07044d 0x190a6f6c6fd0f5d 0x190a6f7c6bb0442 0x1d0c5634df18c56))) (q (q (w 0x37d62b2858c9be7 0x195a6fbc06104b1 0x19de3a786770c56 0x9626fcc31908e1) (w 0x37f61bf8dfb85da 0x1eb26ffc5530df1 0xfd45fe4e019886 0x380e0838c9e97fb)) (q (w 0x2baa702c13b1be9 0x170400a853d1b6a 0x381e25885b50ae2 0xd9a704c5530c4d) (w 0x2432705c1f503ee 0x18ac3944e0d95a2 0x2b63e480ac9c1f 0x24d4415841d0325)))) (q (q (q (w 0x3552708cad30bc6 0x384e1b0835b0682 0x4ac48485eb1951 0x32a63a5848108fe) (w 0x297270ac6d70f7d 0x34ec31a4e178b32 0x1d546ad4e198eca 0x273c70a84189ab7)) (q (w 0x196220cc77f14d2 0x1d546434e1b8956 0xf3c4818be0990f 0x2f8624184810666) (w 0x196a70ec75b1a99 0x17f43df4e1f84e2 0x170c5394e218daa 0x64007847a9c47))) (q (q (w 0x32b2713c5431c4b 0x1cac7114e2987aa 0x38ae69d86389c47 0x1d92716c75b0b19) (w 0x1f1444d8e2f921e 0xb2c1124e318ee6 0x2c863ad8b209c67 0x339e241847f19cd)) (q (w 0x11ea713c54d1c4d 0xd6c1b083410432 0x38d624b857288f7 0x38de2cb8d1314b1) (w 0x165c71a856514b1 0x38ee3158bae9c73 0x189a71ec39916d1 0x1fc44714e3f8a8a))))) (q (q (q (q (w 0x390e254858c9c83 0xd3a722c69316d5 0x2592723c90310b2 0xccc6844e498b2a) (w 0x39363408ba69c97 0x115a727cb6b14ed 0xc2c22c4e51908a 0x3956362864c9ca7)) (q (w 0x2c22713ca691c4d 0x332a72bc7730f92 0x19ec3b34ccb8ee2 0x11fc090857e9cb3) (w 0x10747254e5b8902 0x397e34387669cbb 0x162a730c1df0c4d 0x52731c58700c6))) (q (q (w 0x1622732c54d0a86 0x399e09b84b7896e 0x39a620481c308b1 0x39ae3a885651cc5) (w 0x1632736c82910d9 0x19ec5b54e6f80c2 0x39ce1cc8b009ce3 0xd3a73ac5dd1cad)) (q (w 0xd3a73bc3330e66 0x125c6164e79879a 0x39f62cb89649cf7 0x39fe3b28d710c99) (w 0x39b60c98e6d06d1 0x342a740c1c708ad 0xccc1a74e838bf6 0x3a1e2fc8e089d0b)))) (q (q (q (w 0x1024744c1bb08ad 0x389e00a8e269d17 0x3892746c5651641 0x1adc0784e25802a) (w 0x150c5348e2681e3 0x4ac2bf4e2789fe 0x31cc2ff8a591352 0x3a3e2eb848108fe)) (q (w 0x189a712ca691c49 0x3a3e7138e251d1e 0x1ab4532867d0ddd 0x236c475863519ce) (w 0x389445788b30a5a 0x1cfc241847d1d1e 0x389c313866d1c46 0x28b42e088af8b6a))) (q (q (w 0x23bc43787da9167 0x2b34673823514ee 0x15946bb8e2514ca 0x29642da85c104c6) (w 0x25944d485971c6e 0x273c459862303c2 0x19b4516873f14d2 0x38de17786f49167)) (q (w 0x2f141f386d50832 0x29dc2db8cdd1c4a 0x1ab43e987cd14e6 0x236c48686350eca) (w 0x29a44e788e716f2 0x2984711848308fa 0x29621f3c6230c4a 0x29944b2859704c6)))))) (q (q (q (q (q (w 0x1cfc31183e719ce 0x22bc53089fb0cda 0x290c2e08a6113f6 0x298451689fb1166) (w 0x106673e8a5887cf 0x16d42e08e2518e6 0x29943688bea915f 0x102c05648b38cce)) (q (w 0x1b541ea8a7719bb 0x29cc5f58e251312 0x170c2da85c50b82 0x15c423d4ce794d2) (w 0x300453a84c900fe 0x290c36c8529072e 0x17046738beb1c4a 0x273c34b85c30b6a))) (q (q (w 0x18940d78e2314d2 0xf9e51683e7115e 0x16c6758e3912c9 0x154c4c584970992) (w 0x38d21f3c3e70d12 0x17dc712447b8ad2 0x102c22a48af8be2 0x339e2548418939f)) (q (w 0x132424b88b314c1 0x38942e18a6919ce 0x22ce33285c10b6a 0x298624184811c61) (w 0x1dc4534c89b10cd 0xffc3dc811106d2 0x17dc3df8757194e 0x106424184810aca)))) (q (q (q (w 0x22cc5308a770daa 0x16d42e08a731c4a 0x1cbc199873f0b86 0x10642da8e268833) (w 0x4ac5d68a5e8833 0xf9c20c8a148907 0x12bc33043e7945a 0x22ce34284198eb6)) (q (w 0x1d4452fc6950ecd 0x2eb60f3839e94c3 0x3982673c40b06d1 0x120c4d44ceb8c02) (w 0x17cc2fa848394ee 0x388e2eb848108fe 0x38942ff85fd0905 0x175c240847f1c46))) (q (q (w 0x393a23fc8af14b2 0x21bc1b286930816 0x8d40908e5b116e 0xe644fd89651486) (w 0x296423f8a150736 0x11fe3a485d7115e 0x26a41ea81db1311 0x170c5398ca91832)) (q (w 0x2dac6668a7714b2 0x27ec52182350d26 0x12060d7839b0732 0x1d46b6811919f5) (w 0x26244a289a901f2 0x2eb411a81e903c2 0x6bc3a489fb073e 0x25945168a150666))))) (q (q (q (q (w 0x1dcc3e48be08907 0x2dac5398a770e66 0x120c1ce8a430b86 0x28543a483e714de) (w 0x189c2408693145a 0x17047268a6508fe 0x2c0451683e714de 0x398a1f3c3e714de)) (q (w 0x154c1f3447f8ad6 0x12061e7834c87cf 0x2972241c11106d1 0x36e452c83e71c92) (w 0x22de29f86f6915f 0x22bc53783e71c2d 0x22be24b84c887cf 0x2516254853f0d12))) (q (q (w 0x115a4c4c4ab09a1 0x148c26549a9839a 0xf9e1f38964945b 0xe22532c56519e1) (w 0x15ac2c54bad87fe 0x32a6391864097c3 0x385e3228e330c81 0x92c1474e238e46)) (q (w 0x389e35d86469c4b 0x1942718c75f0711 0x92c1c24e33845a 0x392626f86149c73) (w 0x1ee2727c6950ed9 0x1aec3214e5b8bf2 0x1d6422083889cc3 0x3a3e1c6835a9cfb)))) (q (q (q (w 0x2c8a748c0830995 0x3712591ca2b0242 0xeea6e2c4db0a86 0x2fb41f283bb8876) (w 0x10ee192831b0552 0x16242c584b91b7d 0xc4c59d4dbf8eb6 0x3a4e3ae83809677)) (q (w 0x134c294805b0975 0x1d5432c4e958992 0x1b3c3aa86609d2f 0x105420d88229d33) (w 0x3a7601e82249d37 0x3a7e3218641058e 0x193432882e30479 0x2ee60e98bb89d43))) (q (q (w 0x3a8e38086fb06d1 0x3c00a801911f9 0x4143f44ea592e6 0xed40b64ea78ad2) (w 0x259e4b3834e9d53 0x37463ab856b1ba1 0x3aae3b983db0f2d 0x3ab638e83f30f45)) (q (w 0xf641a682b70f39 0x277a757cad516be 0x271439b87491cb2 0x7cc0fb84809cb3) (w 0x1ccc1e78b1b0903 0x1d446134b1b9382 0x120639984809d63 0x3ace1ad80e71155))))))) (q (q (q (q (q (q (w 0x22aa75ac10d1155 0x12f46898c511c0a 0x7c42cb89d30ebe 0x12f66e6895913d2) (w 0x2d1275bc10d1679 0x165c4ac4b458276 0x274a75dc9d31d73 0x3afe09d8ebd8b2e)) (q (w 0x3b061ea81b514d9 0x2562759cb691d65 0x3b164f48ec38b32 0x414763ceb71155) (w 0xe3419e83850492 0x864017828e9d93 0x3b2c75f88aa9d97 0x12f46e689e906f6))) (q (q (w 0x3afe0738959071a 0x3afc1c080611d8d 0xe3419e8ec901ce 0x3afc3af8ebc9d7f) (w 0x3af64ac8dcd13d2 0x373475fceb913d1 0x3b2e2cb89e89d93 0xbbc45582190515)) (q (w 0x90c17983810266 0x1d7c1c68b45097a 0x4cc7634ecd867a 0xcf43af838d168a) (w 0x3ada763cec913a6 0xaa275bc38d067a 0x15b407683b5180e 0x3b1c5618eb71156)))) (q (q (q (w 0x274c3af8b451d9a 0xcf44f181f11d92 0x22aa1dacebd071a 0x274c09d81331a26) (w 0x3af66e689e90b2e 0x22aa630c25118c1 0x12bc6484ec7820a 0x22aa648c66d13b6)) (q (w 0x12bc1298c511b5e 0x154c76489d31922 0x27a433589df097a 0x32461da89bd1b9a) (w 0x3244761cec313ad 0x276a648cdcd13d2 0x123424b8ec98c72 0x7e40f986ff09a6))) (q (q (w 0x3b362f88d768dff 0x12842578cab13bd 0x123465a8ecf83ea 0x7e40f984d309a2) (w 0x15547614cb58e5a 0x12f46e689e9196a 0x239469b4ed19922 0x20c4558c511d9e)) (q (w 0x27a4768806900fa 0x32441da89bd1b9a 0x15946c8808891cb 0x133a767c3b51a26) (w 0x15246898c271d9a 0x1d460189d7091a 0x32d44ac85991d7a 0x1cb4472893d1d9e))))) (q (q (q (q (w 0x27a44f181f113b6 0xed44de84bd1b9a 0x134a1dac75f1922 0x275c61384970c42) (w 0x37344f485991d7a 0x25641da875f097a 0x314425f8db2876b 0x1f404188ab0ada)) (q (w 0x27a475d83b51d9e 0x3c45543b59b9a 0x188635e8b26897b 0x22aa472ce0d0ec9) (w 0x2c9e00780150032 0xdaa5d3cba713bd 0x16544ac4c918242 0x3af62e18ebb93ae))) (q (q (w 0x1a4c75e8ccd13a5 0x27a42e18ec29d7b 0x7d45d14ebd9d7a 0x18ac6a64ec383ee) (w 0x158e42485629a9b 0x1eb2424c3b51cb1 0x5425e4e5990d2 0x2ebc1ab8e34897b)) (q (w 0x2cd2766c66913b6 0x194469b84a100d2 0x1c643a789df1d9a 0x26f40fc87670e2e) (w 0x21ac475883f0736 0x274c4ac812106d6 0x27144248b011b72 0x1a4c0fb81f5076a)))) (q (q (q (w 0x1dcc2ee8bd69093 0x7dc0fa8b6b13e2 0x36e44e983b5138a 0x21244eb87d50d26) (w 0x2722424cebd13da 0x52e34988490296 0x362c32a48499d7e 0x21d232ac6c50e3e)) (q (w 0x21244e9860d0eae 0xdac0888dd3133a 0x27c40fb81f50e7e 0x52c4f4886f1d86) (w 0x256448c83b5138a 0x1efc32a87bc90eb 0x18343ab81f903ea 0x382c1ff884913a6))) (q (q (w 0xdac0888dd3133a 0x27c40fb81f50e7e 0x52c4f4886f1d86 0x24345bc83b5138a) (w 0x21d44ef46559232 0x2f5a32ac9590caa 0x175c2fc89f10ee6 0x27b43e981f703ea)) (q (w 0x27140a589e91d7a 0x21d642489d3076a 0x262c71a807f1d8d 0x19ac33389bd13b6) (w 0x344c43a826313be 0x1d942cc89d70aca 0x1cac39f89590caa 0x27a475e89ed0fa6)))))) (q (q (q (q (q (w 0x274c1da89c50296 0x91c0ee46559092 0x1cfc72c8e0a83bb 0x27a43e283b5138a) (w 0x3af44f687730296 0x7842cc89d6848f 0xffc20e846f133a 0x1b1436789f1048e)) (q (w 0x27a44ac86551392 0x91e1da89c50296 0x1c943918eb31641 0x77460082470cb2) (w 0x278c0f8832916fe 0x27241cb84af0eb6 0x3a320eec6850caa 0x1d6c32f8dad00c2))) (q (q (w 0x19f40ee84af076a 0x12340348c02848f 0x275c2a984c9196e 0x18ac4ed80530cda) (w 0x7744de867d048e 0x1cac2ba8959095e 0x3af44f6814b13d2 0x7760a58eca80a7)) (q (w 0x14e029884913a5 0x3ad2123c5691965 0x381c4eb4655820a 0x274c32a89e30b32) (w 0x39ec0a589e903ba 0x19564ac81dd13a6 0x129c4488887091d 0x193c32886af0a32)))) (q (q (q (w 0x236c5bc8d070c72 0x1f143b2890f121a 0x7cc002800303ea 0x27b4395873f03f2) (w 0xed44e281dd1d7a 0x277c32a89db0cce 0xe0a589e900a6 0x33c465a84bf1bad)) (q (w 0x159461382670b0e 0x16644eb85530bf2 0x274c00189f10eae 0x199c4f181f103ba) (w 0x14c4ef865513b6 0x3002001c14b13d2 0x166f48c57190a 0x2702001c00312b1))) (q (q (w 0x22aa029c0030902 0x16f4593414b802a 0x276a0eec9e30b9e 0x3b2a133c66d1c6a) (w 0x123476443b58726 0x7e40f985731c6a 0x195600189c10e66 0x38d44ed8669174d)) (q (w 0x99e332826713d2 0x3b2c424c39d0edd 0x19543328267137a 0x14c4e4835101de) (w 0x7dc44d855b12b2 0x270439981f903e6 0x99e46d8b5f0006 0x1b3c37b853f03b9))))) (q (q (q (q (w 0x38d44ed866713be 0x1dcc4f883290cca 0x7dc1a683db12fa 0xc4e0873303e6) (w 0x22da0eec0531392 0x8740a5455b8daa 0x199c4ed8baf0d72 0x1bdc37c86cf13be)) (q (w 0x15a42b3872313c6 0x12f20a5c6650ab6 0xca42ad814b0a96 0x15a42b3866513c6) (w 0x77407783508297 0x7dc02989c90296 0xc4e0873303e6 0x27220a5c77313e2))) (q (q (w 0x1d343b6839d00a6 0x1dcc4f8814b13d2 0x1aec6bd414b8cca 0x1b3c24b862b0c82) (w 0x19b44ef89db0eaa 0x27245b589e90cd6 0x7c40a589bd00a6 0x1dcc4f8877113c6)) (q (w 0x19943b3414b8cca 0x1e3c3468d0683bb 0x1ccc0f981f7069a 0x2dac0a580031382) (w 0x2d7c46d877313e2 0xa4a0a5c2671d7e 0x1a4c37f41f1842a 0xc2c034893d0aae)))) (q (q (q (w 0x7cc0fa8cd304d6 0x27a442f88df1076 0x7e40fb89030b2e 0x1ccc240877310b2) (w 0x27c40ee80031382 0x52c2cb89e91c8a 0x27a41ca8753137a 0x7761da89c90b2e)) (q (w 0x7d40ee8c911389 0x25640a5886703ee 0x52e75c89e91602 0x1db20eec3430701) (w 0x27b20fcc753072a 0x52e75d814b0b86 0x115a0b3c16701d9 0x3182133c7cd0822))) (q (q (w 0x39c44ef43b58eba 0x27a43a189f10e8e 0x2c6a0a5c14b0e7a 0x36e44e944818006) (w 0x1a5442444bd8296 0x1bfe4f18b268cab 0x1be43c7c5250dc1 0x3af44f648498de2)) (q (w 0x221e25e8ec490eb 0x6bc2408ccb0f2d 0x274c3ab85f91c12 0xf3c3e9872f0296) (w 0x1fc449480031382 0x21d425e89e900a6 0x27c2240c88713ae 0xf3c3978481195a)))))))) (q (q (q (q (q (q (q (w 0x1fc449480031382 0x21d425e89e900a6 0xf3c3978cac80a7 0x17042da86fe8903) (w 0x52c4e98c730dff 0x2f72455c88713ae 0x1eac3ca86650d8a 0x1f1439c87730eca)) (q (w 0x274c2eb85f913e2 0x216457285530296 0x1fc44948b5f121e 0x79c4be83db069a) (w 0x272444389d71156 0x1cbc0f9887500a6 0xc4e084bd13d2 0x1d7c4e248b783ee))) (q (q (w 0x1cec2548d6d0b0e 0x22dc13189df0dfe 0xd342b2885915a2 0x25644be899d07b6) (w 0x275c45581e703c2 0x7cc0fb81f5110e 0x27a4397814b13a6 0x21d400189c1097a)) (q (w 0x33f2001c0531392 0x32aa029c1e50aaa 0x199c6af414b8cce 0x7d63a7865683e7) (w 0x2d120fbc75f1c09 0x1d2c4fe44bd8ebe 0x91e00b82468caf 0x371237fc7c91aa5)))) (q (q (q (w 0x1ccc755487589ce 0x22ae1c58c68910f 0x2f9245bc73f14c5 0x1d542c7493d839a) (w 0x25663e78c8c8b1f 0x24fa4bec73f15c1 0x19a46cd493f8e72 0x26f61568bca933b)) (q (w 0x37924e0c7571af1 0xe3c0e849c58f8e 0x197438b866083a3 0x19863348ce08cbb) (w 0x22da443c7c7110d 0x13842c748b78e5e 0x26f639889bc8b1f 0x4524e2c7331389))) (q (q (w 0x1d4c0e841158eae 0x19ac3368a9883a3 0x282c03f8a709393 0x275e0738c4e93a7) (w 0x18e24edc2131a8d 0x277e31482090e6a 0x278e00180f719ed 0x218a2edc0190bb5)) (q (w 0xb641d380df009e 0xdac1348351069a 0x21bc42087f1179e 0xc11a87490666) (w 0x9a4157834c90c7 0xccc42087f110c6 0xb941344863846a 0x1d243348d3905ce))))) (q (q (q (q (w 0x1f92172c661046a 0xdac014804f01be 0x236c56883510c72 0x1cd441d883916be) (w 0x18a41b183e70666 0x8d433482090e92 0x841a849e98006 0xf9c19987f110c6)) (q (w 0x13dc247486386c6 0x238c31c86370046 0x222c4f4826b10c6 0x8d433487351096) (w 0x82419982e50c52 0x222e00186610d3e 0x1df63be8561113d 0x227e44e8889091d))) (q (q (w 0x1df469249ed89ee 0x13dc159888b13da 0x218c47186390c6e 0x33bc1b183e70e6a) (w 0x12413486610d3e 0x8d4334865104d6 0x1df600186290e92 0x9aa4f6c20f06a1)) (q (w 0x1be24f8c23700de 0x291a4fec6bf064a 0x170c6668a490b2a 0x18e2531c9630d26) (w 0x2b8639a83511c82 0xea61d383a906cd 0xb6458dcbff0c9d 0x2a746ac4b2785ba)))) (q (q (q (w 0x24ce0868932966b 0x2d163ab856b0b21 0x496092833b06d5 0x2e9e39e873f1461) (w 0x2e9c51e874b1509 0x3c00c89069797 0x3a3a483c94d002a 0xf4c3cb4bd7867a)) (q (w 0xccc422845497bb 0x187a422c40b0e8a 0x1340964be58186 0x1622096c36906ce) (w 0x1d925ffc05700b6 0x1ce45648afb95f6 0x1d6c2578c4c9807 0x10740958364989b))) (q (q (w 0x318624c8e90989f 0xc2f285e91045 0x153c2a2800e98d3 0x2a600180a88a8b) (w 0x322a2a7c0031879 0xc6194c3d8006 0x2dd60018b749867 0x1a3ecc0030fb1)) (q (w 0xc3ee40078006 0x1f9e00187e68fbb 0x1f923efc0030fbd 0xc42547e58006) (w 0x2ae00180aa9097 0x211a426c0031099 0xc3f148478006 0x1fd600187f48fc7)))))) (q (q (q (q (q (w 0x208a14bc003052d 0xc6bf48238006 0x322e0018d20990b 0x1ad2646c0031a4d) (w 0xc08e46b58006 0x32460018dba823b 0x259a655c0031d35 0x33344ff40038006)) (q (w 0x32ce2088e8892cf 0x280265ac59513fd 0x17444c04ccb8b86 0x334e1e783cd141a) (w 0x32b2670c87b1966 0x1cd45068cf7879e 0x38d44c08a030ba2 0x338456a80ef01f2))) (q (q (w 0x16544ff85650f9e 0x303e3838c0e99fb 0x303c1a786fb1bd9 0x334c659887915ca) (w 0x2d7c2f1841119fa 0x7e2669c7cf19c2 0x1264267468f8d1e 0x303c0e18be699c3)) (q (w 0x1f3c2f187af0dfa 0x20dc11f4cfd8822 0x49c171864b0fca 0x1f3c4538bd101be) (w 0x28da11fcad10bc6 0x3142325ca350cce 0x23f4752896f096a 0x25b424c85bb0cce)))) (q (q (q (w 0x17346c88e350ae6 0x341e4b089690aca 0x1d942c9823f12ee 0x2b1c3d8896512ea) (w 0x3bc2f187af0dfa 0x2dc443c802704ba 0x104467e845710fa 0x265a11fc7cf0386)) (q (w 0x3e42cc8abb0ba2 0x178c563823f1a43 0x8fe67e87cf0822 0x1bf411f885d0699) (w 0x10442f18c0f0f5e 0x1f3c0e18d7d0f9e 0x149c44c423f8822 0x38ec53f4d258b1a))) (q (q (w 0x38d45504d2794fa 0x2f3c69385651a0e 0x164c332866b04be 0x97e10482030eca) (w 0x2eba683c6791a99 0x97c4ba4d278d12 0x1ebc37e8ac712ba 0x3bc20887cf0bc6)) (q (w 0x21f45b8887915a2 0x21ec5af834d1a42 0x303c0e1823f08ae 0x178c3d786fd158e) (w 0x8fe67e84110f9e 0x264212fc49714f9 0x1a3e2e889850d1e 0x2a1c1ca8699199d))))) (q (q (q (q (w 0x814669868f147e 0xba440d8297041a 0x392c0c9819502ba 0x3cc07c8595028e) (w 0x1a7c0e185e30822 0x206e3f2884a8d1f 0x167433988a3117d 0x1a540fc896099a7)) (q (w 0x64a69bc95d1a43 0x34da06fc0df01c2 0x1dec34f87e3040a 0x70c0ca82e90f5e) (w 0x1f3c2f184110f62 0x34e63b0859c81c3 0x200444e8539015d 0x34e42bf804b0fbe))) (q (q (w 0x147c30f80e11172 0x1c144ac819505d2 0x37c56780270d3e 0x209c568868f0386) (w 0x1ebc3bd87b10ef2 0x10443e785e3158e 0x8143398ea081c3 0x1a7c42386cb041a)) (q (w 0x19bc136467391f6 0x23c4416866f8422 0x82433886348e0b 0xb7417187050ce3) (w 0x1dc33982950d92 0x34fc44e84f30a72 0x22143fb869f0a26 0x1f9441b861f11e2)))) (q (q (q (w 0x195c2be81290fbe 0x1bf43bc87b1181e 0x1f3c3d7877b0e12 0x10442f181c301be) (w 0x1d8445c859d004e 0x1de43d7877b0d1e 0x178c3e787b1158e 0x19c433740778822)) (q (w 0xa5614a86c905ba 0x8341028cd3009d 0x228c14a88470d96 0x22ec45f88a1105e) (w 0x210c27984f10b3a 0x134022861f0a26 0x1dc44787d90252 0x1c2437e869f01c2))) (q (q (w 0x37c5bc80270ec2 0x209c568868f0386 0x1ebc3bd87b10ef2 0x10443e785e3158e) (w 0x20f4469868f12ca 0x21fc4138ad111b6 0x115c43c887b10fa 0x1de456387b10386)) (q (w 0x1f3c2f187af0ef6 0x309411f8cfd0822 0x1ebc37e8c0f0386 0x11620887cf0bc6) (w 0x1de50582091849 0x1dc06fc24b1165 0x2aa451e8d07153e 0x2b451f4077950a))))))) (q (q (q (q (q (q (w 0x258407c89850ba2 0x1f3c34181f917ce 0x28dc1ca8e4e81c3 0x1ce43a2807701c2) (w 0x1cdc37d87430e82 0x303c3d886c5008a 0x10443e781c30bc6 0x82473d8a9881c3)) (q (w 0x1972094ca0514fe 0x8fe74684af06ee 0xa5653e820913fd 0x8fe340823f160d) (w 0x8fc4fb82091469 0x3bc0948677052a 0x1dc0708be7184a 0x1d0c3a087390e8a))) (q (q (w 0x1b1402287370df6 0x1f3c20887b1181e 0x24d2022c1c30bc6 0x104402280779b32) (w 0x1bca022c1c30f9e 0x1fda070c2cb057e 0x8f203cc0790fb2 0x2efa094c847106a)) (q (w 0x1d3c556423d8e9a 0x5448042958e9a 0x13c65488019001e 0x193a279c7e709b1) (w 0x14e65bc836b0e1e 0x2f3a2cecd710cc1 0x8e4364841b1cb2 0x1d7c099858a8cdf)))) (q (q (q (w 0x8241a846718ada 0xbc27f84ca8ce7 0x208a33bc49102b6 0x21447e46818d5e) (w 0x1a0e3428b7f0522 0x1a1614880310515 0x1a3e39c873b1559 0x38e2365c38d17f5)) (q (w 0xbc26547058eba 0x1d2c09083688fef 0x19ec0fa48018666 0x19ee2308b0683eb) (w 0x19b4416c3291411 0x360c33e8e1c905f 0x1a9c2a986ee906f 0x10bc55c483d8d4a))) (q (q (w 0x44474648439476 0x1d9448c886f06d2 0x21f639783330e7e 0x10bc216861504c5) (w 0x28ea43fc4eb09ce 0x164c6c1887f10fa 0x13c433d8ab107fe 0x21f627584e109ce)) (q (w 0x21fe35286ab0f45 0x138427887d110f9 0x19ec55884eb09ce 0x21f622e887f156a) (w 0x21f643e867d1079 0x190c32083291d39 0x21f4332882f153a 0x2ac435486a5053e))))) (q (q (q (q (w 0x387a417c3470cf6 0x9fe35486a704fe 0x21f632d80650cb1 0x15cc6aa827f0c7e) (w 0xd6c38d87270682 0x1aa4353829f06c2 0x1aa4353887c8c7f 0x22162cb8a8290fb)) (q (w 0x9dc0328c7d0b1a 0x1c9c43e84b30cc6 0x223e35486a70e36 0x9fc43e8675044d) (w 0x1d6c442427f853e 0x2ac4447835904fe 0x139c2758ea50cf6 0x414086887709c2))) (q (q (w 0x288c230845d0c7e 0x1c6c5b4427f905e 0x19ee11a8bce8c7f 0x20be11a811906c9) (w 0x360a43ec0751b3d 0x16642cb8a911d0e 0x139c2758ea508ca 0x1664278488589c2)) (q (w 0x2b1c2eb86ed0c4e 0x13ac752846507fe 0x2a9c39d84e109ce 0x221455c87c504fe) (w 0x221455c87c515f6 0x9fc553873b0e56 0x1a943558c810cca 0x125c320488588ba)))) (q (q (q (w 0x2a42447c6a90d4a 0x22142cc883d907a 0x138427384eb1d4a 0x1d243a08842910b) (w 0x38f411383589087 0xd9c33d83311446 0x8d4136883915a2 0x360a450ca09053e)) (q (w 0x2d1c51d48a39686 0x18bc42183ff1142 0x30ca421ca0900ea 0x22863d68ac70bce) (w 0xcb41948843120d 0x13ac752846105fe 0x9fc55384e109ce 0x117622e88851562))) (q (q (w 0x2a9c22e86691059 0x379c54e427f84fe 0x11844428ab104fe 0x11765cb876484ff) (w 0x1a24447482d8ee6 0x22162cc89729087 0x8b411a83811475 0x22fe3a887689167)) (q (w 0x1eea421c8431539 0x165c4b948f18e9a 0x1d5c483ca8311f7 0x9fc4788ab10f76) (w 0x9b2478c6ab0d4e 0x3cc6464959846a 0x82443e826e959f 0x27c48c8a231082)))))) (q (q (q (q (q (w 0x1f2c7528b7f8eca 0x2824334862f05fe 0x13ac4788ab90e82 0x210c39684e109ce) (w 0x1d7c19e88b2972f 0x22cc4ac8a3a9167 0x9bc13682091446 0x21f450448b38cd2)) (q (w 0x2ad2640c97310fb 0x1d943e28cd38b86 0x3204459883f122a 0x9fc17f8b971522) (w 0x2ae43a08a090cd2 0x139c2758d8311e2 0x9fe421872d09c2 0x28ec104838b1445))) (q (q (w 0x2464420895904de 0x170c55a87c50eca 0x282433482ff10fa 0x1cb44788ab90e82) (w 0x1f2c5bf487d9086 0x18bc17f887d09e2 0x2ae43a08a090cd2 0x138427384eb11e2)) (q (w 0x25cc13f88430e5a 0xae41e3884a84ff 0xd3431b89e905ca 0x20e45af88db16f2) (w 0x1cd410482691076 0x288c11a8333156a 0x119c1cc8a3b10fe 0x18a434d82ff0726)))) (q (q (q (w 0xb9650488430cd2 0xd3420a82b91115 0x2d7c3a083330cf6 0x18dc41c8b7915a2) (w 0x18a4104883b11b6 0x37dc1c144678cd2 0x13ac451469b8702 0x2ac417284e109ce)) (q (w 0x9fe55888fb04fe 0x119c13448439602 0x228e2cb8ea490fb 0x9fe42182e504fd) (w 0x1aac2b2875f0e51 0x9fa172c33d0d52 0x165c41b427f8652 0x13ac27384e10d4e))) (q (q (w 0x393455348378d52 0x2a9c41b8ab104fe 0x2ea4137427f84fe 0x22ce3aa87ba9087) (w 0x23c63b987c50f25 0x3a9247fc84d11fd 0x138427384eb04fe 0x2ad42e8899484ff)) (q (w 0x190c74e864089c3 0x13ae2af889a89cf 0x25ca4f4c06104a9 0x1bba41bcab1106e) (w 0x7d441b4b7f8ab2 0x26d20fac6a90d4e 0x24fa41bc4590386 0x17ec55c89b50376))))) (q (q (q (q (w 0x9fc52882ff0bf2 0x273e3e689ce972f 0x7545d4c32b1299 0x2a7459486429903) (w 0x1aa435282a70546 0x2b9460783668d53 0xd9e48c890d10de 0xf3455a85cb1329)) (q (w 0x2a42594ca23079e 0x320613f8a511902 0xcac4a681cf12e5 0x294417f840b08b2) (w 0x33f648c888104fe 0x13825d4c1cf1751 0x1f0a270c3cd079e 0xe02683cab90c1a))) (q (q (w 0x341c4da4d39867a 0x1aac1ff84090816 0xae431b4d078d4e 0x1d5c55c42b5856a) (w 0xbfc68389cf1a7f 0x25324e7c27f14a2 0x35364b981cf010e 0xef443b834106b1)) (q (w 0x3534491807f010a 0x294417f828504fa 0x7d4553873b04fe 0x15cc25889329a9b) (w 0x34fa6a9c565099e 0x28ec683cd070816 0x248c22c83bd0d96 0x220413f8a5105fe)))) (q (q (q (w 0x2a9c39d87651232 0x17144ca4d3f83ea 0x18e41018d3f038e 0x243c46d8d53091a) (w 0x16645418a910eca 0x9fc52889e70b2e 0x199c6a686290e76 0x1aa439681f5154e)) (q (w 0x21da4f3c9730d53 0x223c54e487799c2 0x339269fc66719c3 0x1d7c54889b5172e) (w 0x25cc51d85990376 0x24644408455139e 0x138469f87651246 0x2a9c39d82ff0aca))) (w 0x279c511872f03ea 0x273e483827f14a2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,77077654945955001257967776),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,7674638256168252850309),(27,125355601207437),(34,4685909879624235917343),(39,108203214755541699262603271),(41,1013406683718885509),(51,7932847631706153353351),(59,14130782456952109105184),(60,19948751844240868136501252),(79,8412530502476195242009),(84,389300641935207681905832873525591345864708),(85,3189150858733424164177580376726053472253952017),(86,38388006981236198748946464),(111,1071983719337091241),(112,1071984268623061157),(120,139103590383803),(138,631425893227710709316847943839),(142,14647012062339038109700),(146,11437512798288398827539),(148,262460819745340580137078677510),(150,51513223638715148703515830934464299026),(160,117659959279767),(161,579423947584183263095757750431),(165,13208413748962578186278),(173,14094540948),(176,968373436358566035),(179,63475505413779753958277267),(191,76473671809121789301661864),(232,5152348602382944499075917903282326),(238,9076653871010986516646),(247,139104999669933),(248,70124486732196270763475077),(249,13208413752811003355174),(250,1925351),(251,118210789040263),(252,136904768413865),(264,10773348923201055662084),(274,810742502202318980),(275,1026915284316102788),(276,1026919682362613892),(277,1026919682631049348),(286,1148557009912447198),(287,1121527164602867895),(288,10847144912193109417990),(291,101167217836179),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981531652230),(303,117660965437526),(305,15503966423),(307,96718751587136349269131295),(319,15772164273),(330,136905774579814),(331,1806001728584532012),(338,8412562077158187901096),(346,107598678058756990325727277),(350,126034501461787381667758092),(354,130857454665901),(365,86441664311034065799340054),(368,11437512780695877312527),(370,129207046168757),(373,128452426897000134244352014),(377,9076626847213997645974),(395,579414276066945884368210755729),(421,1387141674136010772),(426,136905774579798),(434,1396149973036613654),(435,933445479933408866566993797158),(438,9187442420738211446838),(439,21103725755664602793293956060455157782),(444,9113538349759926034565),(447,855785096552431766),(451,828761848849604741),(468,11437512783995016241190),(470,130870721258093759498174490),(474,8781695141208258961583),(475,1108009767241474203),(476,12950091770787864870978),(477,77078245219249011094184093),(484,14020102025498824499229),(496,8633945525139679756445),(498,8633927506343123763357),(499,1491011),(503,76473192036147686804832416),(507,77078356106882335416688802),(510,1135011022027219100),(524,1071984270166909094),(529,120897230824728158263427102),(531,8633945526239057166495),(532,9408893426020367302818),(536,108203214782563847118823494),(541,631420148874509976893289373841),(546,631425893670432554441829171358),(558,316950433490470861954899312700),(563,735374771010397199157640470569),(573,15369142419),(575,1108007568822427783),(576,14020097521899532722229),(577,11437661434119002185778),(578,887298196832829572),(579,896305396087570564),(580,950348591616016516),(581,124804368744580),(583,178125984538628),(586,1044949476517675141),(593,1044962121573073032),(595,1468220762757849094),(603,999917328668999815),(605,1035945575865442438),(606,7932928714643804070023),(620,15053020595190753755202),(622,923326993851793540),(624,129196978839605),(625,932334193106534532),(627,71335183677961894102401192),(628,986377388634980484),(629,1032478869355459468289835941907),(630,119860593524899),(631,122060219670551),(632,1008926177124515936),(633,262470492037476332790507159556),(642,1071984268623323333),(647,108203214755541699263078479),(668,8377402724799867251619418779992086),(669,487337521147055890867025548293671013965856),(674,8634089656273022886021),(679,2150128559605231334346751075393563),(685,140203303493808),(689,262470492332655769768214151186),(708,122060220711062),(711,1148544912331382946),(718,13909340484167639949353),(723,15495814512753716641818),(748,122408425186410819356295234),(749,8634058124478226407589),(752,127008023117960),(776,9371954918370892693659),(784,140204712763580),(790,15436906723),(798,9335174023510947725493),(799,1112492474403037317),(805,8486529194685113376822),(810,16711688361),(811,11437373174605322534943),(814,1071984270166769830),(816,13208364209366676987945),(823,316951037953367150220173287471),(824,122060220588179),(825,93091568209844249846685716),(827,115462479855749),(829,93696104915640006664953897),(832,20771398479259925572409333558976823340),(833,69822255277290414245298200),(834,8560118009301034123397),(839,139653412757623),(845,609136019573626447386241253544),(848,13134604256868827963428),(852,581901942840184962428947079193),(857,1639370194458083372),(858,37480722140567033904218156),(865,1135037413527748780),(869,846777347407683748),(870,1648386740299874350),(880,1144045712428351662),(895,11806488233050628382752),(898,8523224525002509721750),(905,115461233888888550155075646),(948,136905708314808),(955,14020102025498824548411),(956,115457138711701986202050622),(958,59488956659663841706005026728650768388),(965,1144052860663316666),(967,1144045712428376238),(984,14093889002892771967038),(985,9150553435095270621214),(991,140203706269886),(992,115457138711705833821421599),(1004,1751936540138848260),(1005,11437553313091718209561),(1006,1769950938648330244),(1007,1787965337157812228),(1008,869298094524981415),(1009,1751958533056086060),(1010,1823994134176776196),(1011,1842008532686258180),(1012,7748447747163028619411),(1013,126035239624321690231021588),(1014,103670111970446155260026902),(1015,3514653),(1016,3547445),(1017,76171108339870595208839340),(1018,1769972931565568044),(1019,936857587298771077),(1022,3318029),(1024,11437373172956055117849),(1025,3318031),(1026,136354073288824),(1027,3481873),(1028,3547409),(1033,11474446839726003904543),(1034,3514649),(1035,3547417),(1037,262463237744553761983627837444),(1038,3318043),(1039,3416349),(1041,262470492037476332793191841836),(1042,3547421),(1043,3383583),(1044,3514655),(1045,3547423),(1046,316951038064061133711743975484),(1047,93695551328666361425813529),(1048,3252517),(1050,3252519),(1051,792352655364293376774651756592),(1054,15772483680),(1055,3481897),(1056,3547433),(1057,11400556238304780255240),(1058,316951035850177090650483589142),(1059,1783483730447679532),(1060,9372008966515296960686),(1061,1819512527466643500),(1062,1842030525603495980),(1063,14942340130748496445506),(1064,1787978535861379090),(1069,7674624745369370738828),(1070,3449141),(1073,4828598639107266825844091419660092787478790153),(1074,11363739315200122454036),(1076,3137847),(1079,3547447),(1080,15385134048311459332122),(1082,9408974512256620175567),(1083,8671014658618489372806),(1086,172882718311401265674824244039521663238180),(1087,16980467900),(1088,3547457),(1089,3187015),(1090,15771574369),(1091,14020097521897922011165),(1092,3252549),(1093,886396201694690895436865437737),(1095,15772483813),(1097,3252551),(1098,3318087),(1100,1144037465621381278),(1101,126035018231867610875183154),(1102,14610298737421724516418),(1103,32039854985043497856811012),(1104,34894779011852227190011069044398328064087014342687),(1105,981897982155628631),(1106,32039854998555396720312336),(1107,124826313813702166018711574),(1108,3318105),(1109,8633945521841614635168),(1110,2810177),(1111,127558718456006),(1112,8302039248048467902494),(1113,1148555359906750654),(1114,3514711),(1115,38690090808141321588875284),(1118,80273342496875),(1119,136904567349432),(1120,756685010740740136),(1121,1026900988382969956),(1122,981897982156210240),(1123,1134987379439861884),(1124,9408947493956987871391),(1126,1143994578694602878),(1129,3514721),(1130,963850593599782998),(1133,3416421),(1134,309521885896220999687650746397),(1135,3481957),(1136,2924825),(1138,11474451341128017805416),(1140,3449191),(1141,3481959),(1144,14020097521899533140076),(1145,819735405523927094),(1147,1035908187637710950),(1149,15771574359),(1150,80273342496792),(1151,33551602663459632861003820),(1152,1008886589873487968),(1153,124826092412252981700476978),(1154,810728206269186100),(1155,15772336249),(1156,14093884498192089227295),(1157,38388006850631808615448607),(1160,3121529),(1161,8523224525002509566087),(1165,38884340957047103400135936313234882695),(1166,63477086921929593147719996805176737822),(1168,1126035161940942995),(1169,2596448046424512667958534423838752),(1171,15790989456571183308820),(1173,3137857),(1174,126034354072493372836585513),(1177,896315842521899142),(1182,37783433390982034291671069),(1183,314473344264642967556124311583),(1186,15369691343),(1187,1134992872366907445),(1196,89464348038150891925479432),(1203,1121523861839069224),(1214,2596448045819606860650316225044509),(1220,1044962121103302792),(1221,15369773192),(1230,287233222680611878381157646344),(1236,96718788372538105765789725),(1237,711649014467035166),(1246,940942028977764200924332826669),(1248,5172633490890096238072543470485671),(1250,314474553264218049226603929629),(1252,1035953266741813289),(1254,68915560935102388437680265),(1255,8671014647075160719481),(1256,1117012568181407864),(1257,9150242661430939549736),(1259,1108003719121903763),(1261,9334921796642577686697),(1263,107598235332395619655786537),(1265,14942159953224739758086),(1268,819750800968704151),(1270,93091568209844249846513669),(1272,89464348038143194538647559),(1278,1139538263033618577),(1291,8560329705973257527462),(1302,1004416529646256264),(1303,8560329705973257527465),(1314,38388007003766291043885087),(1325,9408893443614701092999),(1327,16712122537),(1328,16711868585),(1329,139104932593728),(1330,17114521807),(1331,828761848245551251),(1332,93998484012079937745469490),(1333,631420148985217471730276384918),(1334,2596448046424512667958534558154784),(1336,1116972980930379896),(1338,123708347064456),(1340,1148547662855143593),(1376,96718788228420168440864797),(1377,9076653869361651949718),(1378,6936804533563372576901),(1379,115457138711705835902058558),(1380,115457138711705834291126303),(1381,6383316631413488566420),(1382,1148536116574019782),(1383,2804215876716876439558),(1384,3383607),(1385,14093884498192760234015),(1386,3416445),(1387,14056995498251604590624),(1388,1144014365272825887),(1389,140203706269907),(1390,7748648030109607269857580502409238),(1391,11437512784544503603222),(1392,257522057164172478927826354196),(1393,1148539965200285846),(1394,3383679),(1395,3137917),(1396,6936791021115222950025),(1397,123709488226454),(1398,115457101795697489711996990),(1399,14094073989),(1400,14094344325),(1401,93091568025196665124397081),(1402,93091568047714663261249561),(1403,11363568183911840456729),(1404,9297884160865784561694),(1405,14130782487742193238120),(1406,9150310206077084893214),(1407,3121473),(1408,2039992),(1409,96718788228420167501348881),(1410,2596462903819903255544883033931807),(1411,16711999672),(1412,115457138711704185023766583),(1413,77077655117112677214994591),(1414,10330793692020162609172),(1415,9408965512753074151583),(1416,2548021),(1417,16711614633),(1418,1139538264443338948),(1419,139103792046306),(1420,833201119059836952),(1421,7261870196599025378302320429162534),(1422,160950945671151468505186172948),(1423,7932955736791659724950),(1424,127008023134358),(1425,475424894619898524779206213655),(1426,833265441161150488),(1427,7261870196598804012843447135625254),(1428,1058469619570319421),(1429,122060220317831),(1430,16711606441),(1431,16711590057),(1432,11437512780696078565398),(1433,8412724170455587283040),(1434,1026940575633997924),(1435,2629943),(1436,1112492474403037332),(1437,8633945523490613698722),(1438,6789217068525546537093),(1439,136904768422071),(1440,810733703222796349),(1441,16711868600),(1442,9408839397120100843670),(1443,16711614647),(1444,846777897163399315),(1445,103366442524819),(1446,869299194305118377),(1447,968383332164452484),(1448,6936804533563641110676),(1449,138553766912117),(1450,7121271975400449630368),(1451,4361173682034490242070852326752391),(1452,139654620700759),(1453,127557107761288),(1454,1053947328648847525),(1455,3416373),(1456,1108003719927292039),(1457,8781695141206178586793),(1458,7010591510958125162646),(1459,9408893424920318804130),(1460,846777897163571333),(1461,17114800360),(1462,8559870280530370297880),(1463,1044936279962443912),(1464,3449209),(1465,126035239624317295137693732),(1466,2150190453584585897409895756611588),(1467,1148557008100319422),(1468,3383655),(1469,2941285),(1470,17114800312),(1471,1071986469257355409),(1472,1144045712428294318),(1473,8634089650774794084512),(1474,1071984268623225001),(1475,36572293687334791498874900),(1476,7932928714643804045462),(1477,968375085894385718),(1478,869295894495019144),(1479,316951035850177090650282180640),(1480,3121461),(1481,14056941434712359321620),(1482,38690238463154855931519001),(1484,11400664367032471289916),(1485,316950433490448312066696839188),(1486,1108009767845642418),(1487,3121463),(1488,1121498015665127448),(1489,11437553318590417354790),(1490,77078097870501145153880262),(1491,117659958976631),(1492,8670766944690628730905),(1493,2596405940442917354560615908376584),(1494,9076622340864584368191),(1495,127558718603428),(1496,8560307092856827584536),(1497,15570935944),(1498,38690238463154855931576349),(1499,67102393444996744342650904),(1500,86867928686625),(1501,10921215642752396894246),(1502,96718788507663686974177311),(1503,1148557009711120606),(1504,316951037953259041289128001574),(1505,14020592919508079820916),(1506,9335106447525834768546),(1507,15385161086953734438972),(1508,11363716799950899028004),(1509,136353804632183),(1510,96718788507646094117044256),(1511,11437512784544503603238),(1512,11437553318590417379366),(1513,42207978918347550889745713414492307604),(1514,89464348029142593159110694),(1515,846777347407683732),(1516,9335160511064878760114),(1517,869283249304879128),(1518,114852675792889672658067501),(1519,38388006895662307465281567),(1520,1108007568822427798),(1521,1044961022799618244),(1522,871548476862227097267382394895),(1523,2596435651003860257737006890876948),(1524,8781695134059420057773),(1525,76171108339870595209101516),(1526,1148555905367113890),(1527,2596457951153752788629761435336736),(1528,316950433490412286018457042976),(1529,70729281719427357939589277),(1530,67102393593621030745907350),(1531,2941239),(1532,114852675792889672658165829),(1533,846777897297813668),(1534,8449437548707872874653),(1535,122060220211335),(1536,8633945525140149616802),(1537,2596462903820788798352809651527711),(1538,77078097798412211074646175),(1539,828761849185280148),(1540,1121499673590669476),(1541,1121500773102297238),(1542,7895855029175781105673),(1543,14093889002891697963059),(1544,96718788498638895331934237),(1545,9224227824150620070042),(1546,1148557009711120574),(1547,1044961022799282309),(1548,38388006751549868504039456),(1549,62870636653085369849487502),(1550,14020102025498824507443),(1551,76774722469722402436710526),(1552,7748434239113395355795),(1553,623979815286658158755778363540),(1554,2596435651003860257737006890909728),(1555,135254830145686),(1556,11474397264393022095380),(1557,139653077254172),(1558,14430011540),(1559,96718788498638894392385561),(1560,9224480046622352752787),(1561,314470321470415540720478142508),(1562,130857454641328),(1563,16712122552),(1564,127558718603469),(1565,62870636662092569238446216),(1566,386578382675346380550001040468561434411025),(1567,123708347285640),(1568,72241914774010535626440844),(1569,3137895),(1570,93696104744499372198453273),(1571,117658348609669),(1572,107901352330105554903859260),(1573,9076811512392852299974),(1574,127008694296791),(1575,11437553330685045162015),(1576,118210789040275),(1577,9150553435095270719608),(1578,1108013067185807526),(1579,869295895300382880),(1580,1130538760830238870),(1581,9076694401758298259591),(1582,1144034165945630846),(1583,127558449922184),(1584,114362498031749),(1585,102265051635858),(1586,115457138711705833821364255),(1587,103367511432038388318232598),(1588,2576128491667288936085707345477676),(1589,139104999669869),(1590,70729281737446154495590559),(1591,123709957988512),(1592,1013428127618302111),(1593,123709488226464),(1594,71937838568131166416920721),(1595,108206203191132585085149222),(1596,9408708773487305965734),(1597,846777897163235461),(1598,105014636109975),(1599,139105000005820),(1600,1058469069614030881),(1601,125733008178428534619750462),(1602,14905446628855839596585),(1603,140204511650014),(1604,130857253478576),(1605,32038895664264827462058000),(1606,342311506240749574),(1607,1013430327111630998),(1608,3456759802610970293228846808983953707041439748),(1609,9408893446911222489250),(1610,631423777607526361175199858847),(1611,67102393539577835217404049),(1612,115457138711704186097483831),(1613,14094388903002306756670),(1614,9298023808193663434908),(1615,8449437547608159715461),(1616,5132071146352543551689834926194838),(1617,108203214782563847118823462),(1618,8523251547150365401238),(1619,1148541614467727510),(1620,1062977070777917636),(1621,2576128490155799620174094440783916),(1622,14020097521899197177916),(1623,1148524020133961878),(1624,77078097870502242115002530),(1625,96718788507646094452449305),(1626,963862685743906841),(1627,127008694124680),(1628,6494006103054195196039),(1629,9335106449725394895010),(1630,1148553160883159219),(1631,9076870068535266418886),(1632,115457138711705835902189630),(1633,127008693616775),(1634,9297978754048064987190),(1635,9408947485158747242658),(1636,9298194926832661831741),(1637,139099495989288),(1638,16712007895),(1639,136904768676024),(1640,31133566412661804285370376),(1641,15772426364),(1642,7932901679850289528979),(1643,11437512784544503373843),(1644,15827450544176243048456),(1645,13909313432329279275016),(1646,38388006981236198614687776),(1647,869298094457921700),(1648,15772483684),(1649,1026918033095172228),(1651,93696437024588977114857494),(1652,886400735277397602011667947561),(1653,1148541613997547665),(1654,936862535100989575),(1655,13208332683068297371689),(1656,140202162667727),(1657,9150589481488032718968),(1658,9335169512214403211384),(1659,14020097521899197177909),(1660,11437535333329435811878),(1661,11474018942780788867080),(1662,113949929265623494573416503),(1663,1053948428160475298),(1664,435807185773826451725500874887),(1665,9076667383459068944534),(1666,945824880326280696910781571103),(1667,1058464114294644791),(1668,93696104730988573316341785),(1669,122060220391559),(1670,77078097852481246535712930),(1671,115758115495227372037423126),(1672,106692426519482728196792342),(1673,14429888645),(1674,9408965508355497582782),(1675,9150553421901131186296),(1676,115457138711704186634248239),(1677,129756332163183),(1678,74960485212607560323203220),(1679,9076766473646994022559),(1680,136900539498520),(1681,127008492937426),(1682,628947897160025245293376422038),(1683,15369781412),(1684,869298094457921684),(1685,103366442524835),(1686,9408839382824302059682),(1687,108203214755541697383784486),(1688,9298127387684947132540),(1689,1396146124343336982),(1690,93696104699460627078701094),(1691,136892821864472),(1692,9076653869361651949734),(1693,3088741),(1694,1139516820879220884),(1695,1058473463901921383),(1696,11437841578103627202598),(1697,1148545463832150192),(1698,107598678076773038438522948),(1699,1139516820879220900),(1700,14093889002893308944478),(1701,140203236507838),(1703,108203214755541699463929863),(1704,1468220762757849127),(1706,108312969494662),(1707,89464347758918367367462917),(1709,1148555359436914878),(1710,89464348029139843910148101),(1712,9297974246605583335548),(1713,10367538570177045381128),(1714,136903627645109),(1715,74356870862035935812698271),(1716,945824880326280696910983061566),(1717,115457138711701987074228283),(1718,93696104699460626340372505),(1719,9298167939327006572692),(1721,74961333834901890245099640),(1722,7637744768021773295756),(1723,70730204196258027511496836),(1728,9076843046387410460847),(1729,981902380337037398),(1730,7121289989799294664879),(1731,7121289989799294664863),(1732,1116998267214233625),(1734,609136625549340423124380074134),(1735,74961592138865116760277112),(1736,118211594346631),(1737,99515802632220),(1738,13758939272),(1739,1148554258850832504),(1742,124826313813717562738589758),(1744,114361021358189),(1745,108202698242201285109932073),(1746,4624854909797813294788254985568404),(1747,7674633752568625479820),(1748,1108003719927685279),(1749,1044949476047986823),(1750,609136625549358428175966994566),(1751,127557309087877),(1752,93696104915636158038458375),(1753,115461875736723),(1754,936857587298787463),(1755,2040054),(1756,2040023),(1758,122060220588167),(1759,8523395679379461947524),(1760,115457138711705835902189662),(1761,136905708019893),(1763,1148555360443285679),(1764,7674633752569565028492),(1765,70728949664524332602507421),(1766,16711606453),(1767,846777897163456669),(1768,140202431144134),(1769,11437274089914821238809),(1770,940873120095352198417774813237),(1771,579423948211471653439678988439),(1772,108313439436965),(1773,106390194929471083088445457),(1774,123708950970527),(1775,1035950524204638342),(1776,14020376746725966037108),(1777,1044961021591658672),(1779,16711983288),(1781,68915560935102388437680260),(1783,1044961022799421613),(1784,1062977070912282788),(1785,115457138711705834291388478),(1786,135254360244374),(1788,869299194305118383),(1789,1035925232349929606),(1790,569509848836932696514374058118),(1791,129757943177392),(1792,108505815248920068880187454),(1793,8449437547608159789189),(1796,15101313184),(1798,3088695),(1799,9224480049372071608498),(1800,314474552489265612859512143894),(1801,7268863942938726662278),(1802,140202632265903),(1803,70126147164355531113824388),(1804,2596448046424512685994376161935428),(1805,9076870068535266394319),(1808,140202833731774),(1809,70126147096801536703266948),(1810,70126220762173494038659208),(1811,1044961020786090148),(1812,14020097521899197177885),(1813,113945538611733793492992036),(1814,1040449725517054102),(1815,15348267596607023644776),(1816,7932955736241568268438),(1817,108205022599511867673821254),(1818,15369650324),(1819,1071986467646464175),(1823,1013431975841890449),(1824,2924853),(1825,1108003719927685270),(1826,2089209),(1827,2474746160557239841457292339200020),(1828,9371954918370355814558),(1829,93696104730988573517668377),(1830,2040039),(1832,2596440602764017399259205999001622),(1833,96718788228421267012976657),(1834,108207678930658481849253958),(1835,14093884498192558989367),(1836,93998705413544518783713342),(1837,9408965512754617917655),(1838,93696437024583479422345241),(1839,16712122597),(1840,1044961022799356068),(1841,1108007568553951367),(1842,1053966022494265479),(1843,999917328669073543),(1844,96718788372538105295929375),(1845,136904097587335),(1846,2393557084698662332589892580884502),(1847,9076766473646993891463),(1849,16711688373),(1850,115457101809195093984813111),(1851,11363757332347545362452),(1852,93091568047714663261249556),(1853,15369691284),(1854,9408663734191356371094),(1855,2596448046424512695001575550894150),(1856,96718788228421268288020505),(1857,123709487833223),(1858,11363716799950899027988),(1861,96718788228420168440864793),(1862,15503909014),(1865,8523251547150365376678),(1866,8818588628804915822788),(1867,9408911461862038323398),(1868,1148545463832068262),(1870,887308094182588581),(1871,71335183677961894706446504),(1872,59488916131983744046680402108340305926),(1873,1396180210076278806),(1874,119860593524760),(1875,99516138307731),(1876,981889732597473426),(1878,1139540463332106397),(1879,126035239624321689761234989),(1880,136904097587350),(1883,100617462030469),(1888,21270183533376267524117599657289572381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c35587571cb5 0x273c3eb883c93cf 0x2ac241ec27f14a2 0x2e5e41e89cf96d6) (w 0xfe2672c13906fd 0x2ad41cd887f0b96 0x1f3c3e4876f1522 0xfe652882a7053e)) (q (w 0x20f4558839b0edd 0x484270884490ff 0x353613f8a5105fe 0x35366a68ccd1505) (w 0x25cc6a681f91475 0x2ac45cb8ab907f2 0x21fc511827f107a 0x16542ac8a9083f3))) (q (q (w 0x1a9c3a88a830dde 0xcbc4b987670d4a 0xfe613f82a3053e 0x8d4104873510f9) (w 0xcdc5ba483d8cd2 0x1d4c3b3487d866a 0xfe60fc83f890ff 0x1d0411a8d2f1745)) (q (w 0x24345bc891910de 0x1a945bf832e972f 0x2a44151829f0d4e 0x2a0a697c27f03f2) (w 0xfe45588d4d8b26 0xcf41d24d539a5e 0x3566718837f074b 0x11646afc1d312e5)))) (q (q (q (w 0x33863968ce09ae3 0x102c51d81391ab1 0x25cc0e9845907fe 0x24644408bbd136a) (w 0xbfc6a98ce10eca 0x7e4504866b0e82 0x2ac43e681f5154e 0x34bc13f8a5107f2)) (q (w 0xffc22088369a5f 0x20de13f8a5105fe 0x2dfe35286a716fd 0x294417f8d071ae1) (w 0x29443eb8d4d04fe 0x22145484d0784fe 0xa7c0fc832f16fe 0x2ae44e7827f0546))) (q (q (w 0x1d5c6a641f99a5e 0x20dc6838a3a853f 0x2464440829f0f76 0x1cec3eb872d0eca) (w 0x1a4c3448ab1153a 0x9fc52886a70d56 0x7e433281f5154e 0xcbe3968764853f)) (q (w 0x180451d84091369 0xffc3dd87bf0eb2 0x241a355c6a70d56 0x373c4ca483793ce) (w 0xef427083d51446 0x170c55a87d308aa 0x9fc52886ab05fe 0x20de41b8a908d57))))) (q (q (q (q (w 0x1a4c558429f853e 0x7e214fc1f9053e 0x339451d48858d26 0xffc208840b136a) (w 0x2ac43e68cfc920f 0x2ae413f8a51110a 0x1a2c54e4995853e 0x19944ca87650e5a)) (q (w 0x7d4553874103f2 0x2ac414f8ab90f9a 0x265613f8a51110a 0x1d94344872d1539) (w 0x7e433284a1172e 0x1f340fa8aa70e82 0x2214558829f1572 0x273e13f8a0914a2))) (q (q (w 0x16224f3c71b06b1 0x2f024e7c995139e 0xd9c3b287010dfa 0x273c55ac5d70e03) (w 0x19944ca8a09046a 0x7d4553874103f2 0xa7c55c840b0f9a 0x9fc52888851562)) (q (w 0x25640a78458932b 0x21ac568883f10f2 0x2a420a7c23506ca 0x1d942cc872b19a6) (w 0x22045d48458939f 0x53c50489cf1232 0xbfc4ca811112e6 0x2a9c3a081f90cca)))) (q (q (q (w 0x2ae420587cd03ea 0x29444428ab1053e 0x357c548414f84fe 0x6bc0fc86ed18e2) (w 0x2ac43e682ff08b2 0x2ae413f8a51110a 0x1bb648c8881053e 0x1bb44da81bb12e5)) (q (w 0x2ac43e682ff08b2 0xa7c55c8a51110a 0x1bb613f89191102 0x26d409c83a50711) (w 0x1bb41ff8411120e 0x2ae413f8a51110a 0x53c51d875f053e 0xcf45948c80874b))) (q (q (w 0x111a376c27f14a2 0x1bb41c283810272 0xa1c483845908aa 0xa8c48c8881074a) (w 0x1f340fc82ff054e 0x9fc52888851562 0x28ec3af829f1572 0xb945114287829e)) (q (w 0xa1c3b242a78e5e 0x2a9c3a081f90cca 0x9fc52887cd03ea 0x28ec153829f1572) (w 0x53e4428ab1029e 0x2a0c44288fb1561 0x1384491414f829e 0x33844a68a23039e)))))) (q (q (q (q (q (w 0x9dc19586a91a7e 0x2a9c39d814f05fe 0x9fc52887cd03ea 0x9646c8825683f3) (w 0x165c541856503f2 0x25cc0a781f50546 0x16413a825883f3 0x95c03281f684eb)) (q (w 0x194737425784b2 0xa7e6288876850f 0x1d943eb86ab1521 0x2a9c39d827f14a2) (w 0x2de4440890d03ea 0xa7c250814b11de 0x223c54e828704b6 0x9cc1388ce11a7e))) (q (q (w 0x1d5c2b2825704ee 0x53c13a822d154e 0x7e455c82a303ea 0x2a0c2c98836829f) (w 0x53e0fc8ab9029e 0x1a4c0a783f91561 0x1e520a7c14f1562 0x1a9c37841f58ee6)) (q (w 0xd320fcc14f0d4a 0x7e212bc2090e6a 0x166455841f98d26 0x154c54841f983f2) (w 0x8920fcc6f503f2 0xcd41a642758072 0x177c36387aa84ef 0xd140978c2084ff)))) (q (q (q (w 0x1a9c0fc429f8ad2 0x53e4b9814f0d4a 0x1f7a0fcc4051ad5 0x2b0a119c8470466) (w 0x2bec56342a3871a 0x212a153c72b0e72 0x191a172c40f080a 0x193a1d2c4c3097e)) (q (w 0xb9c32743f98e12 0x1c406444785be 0x23941b44007825a 0x1cfc197412d8666) (w 0x18a4431826a89c3 0xbd412c45df8412 0x25ea352c1ab00be 0x1a9e4c2899b1cfa))) (q (q (w 0x14660a585190d99 0x1b3c30084410f7d 0x1aae35887948d53 0xd2a376c7c51b81) (w 0xd2a406c209079a 0x1aaa41bc3cb041a 0x172c4bb46ab87a6 0x13222e5c96b12aa)) (q (w 0x1322431c67d0aa6 0x326c32e48778cfa 0x223e0a78ca0910b 0xaa247dc2530cbd) (w 0xe14212842b03fa 0x355a483c14f0706 0xc0c423494d8042 0x25ce3bd8d048607))))) (q (q (q (q (w 0x29524cac2b304dd 0xe224dac7cd0f8a 0xc2418149cf8eb2 0x1adc34486468607) (w 0x9de1e382769413 0x288e201840d108d 0xe0251dc05f04b1 0x9b2528c1ff03fa)) (q (w 0xf5c1a54a8380d2 0x1b3c4594a91840a 0x1d6421787bc9167 0x194e11a8652953b) (w 0x1902553c5290ddd 0x10a2558c62b0cea 0x53c1544429829e 0x246e0a7891a8553))) (q (q (w 0x109a55cc14f1705 0x53c5f94427829e 0x1fce0a787f29653 0x30021f2c14f07c9) (w 0x53c1f04b7f829e 0x2e0e0a78bea87c3 0x2c2a5d4c14f18d9 0x53c4554b0b829e)) (q (w 0x2d760a78b5c9157 0x50a5b3c14f16cd 0x53c65d4143829e 0x2f160a78bc497d7) (w 0x2f4a5f9c14f1929 0x53c18b4bd3829e 0x29ae0a78a6a862f 0x52007c14f001d)))) (q (q (q (w 0x53c00c4015829e 0x296e0a78a5a8033 0x32c208ac14f0229 0x53c6864c01829e) (w 0x31b60a78dca9843 0x375a640c14f19fd 0x53c0024c95829e 0xfde0a783f6800b)) (q (w 0xfba649c14f1925 0x53c6bb43ef829e 0x2cee0a78b3a9937 0x399221dc14f0875) (w 0x53c2a24ca1829e 0x53e0a785da8a8b 0x255a2edc38b12c1 0x2412658c96b03c2))) (q (q (w 0x4d41bf4cbb801e 0x3c00c88f299a7 0x339600c88c699c3 0x152429e8ca1001e) (w 0x152429e8c5c9943 0x6400a88f68a93 0x19fc74c4cfd801e 0x6400a8cba99ff)) (q (w 0x1a2c10b8e609977 0x1a2c10b8e269a0b 0x3c00c88c09a0f 0x11cc2128b3a9a1b) (w 0x2cec5aa4d2f88f2 0x2d5669783e317d6 0x1112697c6290c6d 0xd32222c71b067e))))))) (q (q (q (q (q (q (w 0x546724d3f8e1a 0xf544c04ce5801e 0x34fe69f87969a9b 0xd7249cc1cf1271) (w 0x18e26a9c1ff03f6 0x1a5c6ff4d578c52 0xcac34b82909ab3 0x2d9c1f28b509abf)) (q (w 0xc841544b51887e 0x58c1544d71862a 0x86e10d86ca82c7 0x1b2e21e84370551) (w 0x3c00c80150035 0x40408388fc9aef 0x1dd44384d7992aa 0x154c34b86f690e3))) (q (q (w 0xf2c106834c9af7 0x343600a8d0c8797 0xaa2670c01519c1 0xcf43824d7d884a) (w 0x1a5c74a8d7a9aff 0x351c4f74d8b8652 0x9246694d9983f6 0x35f62158d7c99a7)) (q (w 0x366e09781351201 0xaa26cfc43d16c9 0x11525fac6cb17ea 0x8ac1454dbb9a32) (w 0x10dc5ae4dc58d0a 0x373e20a88469b97 0x29c26ebcc8108e9 0x2f4a6f2c135025e)))) (q (q (q (w 0x37a619e8c07120e 0x196a6afc0871abd 0x2fb41dd4ded8da6 0x17fc4e843bb8552) (w 0x381636c86f49bef 0x190a680c07b1a01 0x11ba345c6b70d16 0x19412d41e383c6)) (q (w 0x382e43383689c0f 0xaa270ec70d0f59 0xd6c1b0833f0426 0xc7e18f8d009c3f) (w 0x191a602cc0517e5 0x2742680c6b90926 0x36ea713c5f30bfa 0x148425d4dbb881e))) (q (q (w 0x191271cc4cf09a6 0x38046514e3b8e2e 0x316e62d84869c7b 0x288a12dc2ed04b5) (w 0x2b9c73a4a238fbe 0x152c37c4ae7995a 0x1d1c3a58a369c9f 0x399611d881a9cb7)) (q (w 0xaa2673c33319cd 0x35f42384ded9bda 0x39be1c883290d7e 0x23644208b790ef9) (w 0x18a4104863711c6 0x1ba46004e718666 0x30061c98c368dd3 0x39d61cc83ed02fd))))) (q (q (q (q (w 0x1a6e1c087e10d35 0x1f861cc83931421 0x35a73ec6d10cb9 0xfb474e42c98592) (w 0x31fc320864307e2 0x1c5c38a896d0d6e 0x3a260f089a09d0f 0x1912747c6d10ded)) (q (w 0x197a24dc49b0446 0x14fc37c465f80c2 0x1e046408493029e 0x2a2a748c6430c82) (w 0x3a4a74cca010cda 0x2cec1484e938686 0x1c747484b6f96de 0x3a4635b8c7f01e2))) (q (q (w 0x30f274dc66d12d9 0x3a4261ec1790122 0x276c6be4e918d12 0xe441218dc493b7) (w 0x3c60788c809b8b 0x3a3a73ec4ab1cf9 0x1b4462e4e8f8a7e 0xc6c61d4e9d8d9e)) (q (w 0x386e3688e1a9877 0x34ba755c2ed0de1 0x3ace46f8d2f8cd2 0x3aaa75ac6d90ddd) (w 0x24ac6074eab85ee 0x102c5c784571d73 0x1c5c74f8c7e971f 0x3a7e34386b70e2a)))) (q (q (q (w 0x2c2275dc1c7131d 0x36041544b0995ca 0x37c275ec71d0f06 0x3ae45f34df18cea) (w 0x2d163018b449d73 0x34026bfc38d1afd 0x19f473e4d018d12 0x277e33489de9cfb)) (q (w 0x1bb2092c74b0249 0x1cac47846ed8e72 0x339e3a28ce691e3 0x3602742c72f1d09) (w 0x19f470d4d818eba 0x45630681149c37 0x27b235ac2b30d69 0x19ac4ac49ed8e6a))) (q (q (w 0x36363ad8d8c92b3 0x2ef233dc7490cf5 0x1f141534bbd8f9e 0x194e3a48652854f) (w 0xf2a13fc74104fd 0xf941dd43cb8e6a 0x37563998dd48777 0x387a5aac39116a9)) (q (w 0x1ccc7574e1f9a56 0x19be3a2866e9d5f 0x11121b3c74506cd 0xe345a84445867a) (w 0x2f4e6a98bd296a3 0x2c9a601c72f1805 0x19a47384b278472 0x1df6104877c9ce3)))))) (q (q (q (q (q (w 0xc7a055c1b30155 0x1cd4233431f83ae 0x300e3e28c0288cf 0x39c2593c749164d) (w 0x1b6437b4e718e6a 0xe544b04ebf8a7e 0x3ace759885e9d87 0x1df2762c7531b6d)) (q (w 0x3002763cb79107e 0x15f43294c018ea6 0x8d443388e706d6 0xd942be86509d93) (w 0x3b2e3a3886711ce 0x2fd22fac5f51bed 0x69a64bc6cb192e 0x12942bf4df782ca))) (q (q (w 0x3ae675c84569d9b 0x3b3e0e681d312a9 0x2aa2768c6c50cc1 0x199c5024ed38c52) (w 0x2a3276ac9c91406 0x25ba76bca010cd6 0x257276cc95d0cd6 0x199c50f4e9b9d36)) (q (w 0x2ccc5464edb943a 0x25b4333896e9667 0x277433389e09dbb 0x3b7e00c89aa93bb) (w 0x5400c800f0915 0xd2c10780029dc3 0x902001c735106e 0x170c5494047808e)))) (q (q (q (w 0x3b8e2ca8e4d0483 0x3b8e7718e4d12e9 0x25d2120c5950481 0x3b9e7268ee58b2a) (w 0x3ba60ff81fd0709 0x3b8a775c5d112a9 0x2dc0d54eed8b26 0x2eba778c5ff1ddf)) (q (w 0x36233cc62b0cf2 0x3bce05b81ab0a46 0x25aa771c5971dc5 0x3b8c7768ef58b86) (w 0xa5e14b84229dc7 0x108e2dd85cd13a1 0x542177c2ef0551 0x39bc37c457b8af6))) (q (q (w 0x16545494e6f8652 0x122c2438a2e9ddb 0x1b2c10a8e24945f 0x4d40978a2f06e6) (w 0xf041e8884a9c4b 0xf141eb884a87a3 0x3be619a834e9def 0x3bd277dc59312d5)) (q (w 0x40c4824ef58b26 0x19ce39a86729dfb 0x121277acef512e9 0x127427680150032) (w 0x165c512449d893e 0x8f6307823c893f 0x184e26d84df0c25 0x25943ec880b01fd))))) (q (q (q (q (w 0x106c1178bce81ff 0x2f3e39a8be69017 0x5277fc0b101a5 0x1f9227ec4fd0a4a) (w 0x149677b80f501fa 0x3b9a77bc33304ad 0x164c7724ee78b26 0x3c0e5bd888a9e03)) (q (w 0x2d7c76487a91d95 0xccc334862904ae 0xf1478147a9846a 0x174435689551a5e) (w 0x1ea415783bd0f46 0x3a1c4b08735107a 0x25e44b789631762 0x1d4c39b87170e2a))) (q (q (w 0xe7a3d4c25d0ece 0x2db412e87a90896 0x1a4c5b587670ea6 0xd1c2c985951602) (w 0x38d23d4cf011dce 0x1adc24b86891952 0x258c3e7897896db 0x2c04349839916d6)) (q (w 0x16543d48f0112be 0x27b607e89ec8f53 0x2ec61a583371919 0x23ac33980fd0ef9) (w 0x219c4358b5f107e 0xddc17e4ca98666 0x2af43e78a529d0f 0x1f5c3e58a569d93)))) (q (q (q (w 0x18440d54ec99d92 0x68e05a8ef30346 0x1846194839708e1 0x3b9e1cb821306b1) (w 0x112614c829d0891 0x4ae095812112ad 0x19ca11ec6d50479 0x238c42087f1129a)) (q (w 0x19a41048e711a5e 0x253611a83330e6a 0x206a16bc2d71915 0x16ec752481b841a) (w 0x2fde5fb86609ce3 0xe643b5863d1ce9 0x165c4b5463d87da 0x1ea454987a90ed7))) (q (q (w 0x3bce2cb895c9ceb 0x1bd2720ce410695 0x32047024f018a5a 0x321a1f1c3e317d6) (w 0x165c4b14f038be6 0x3c1e3b58a929e0b 0x134273ac5c31ce9 0x17342784f098a7e)) (q (w 0x3e47424f0b8b76 0x3c362cb89609d0b 0x13ca787c59711f9 0x3052279c15902aa) (w 0x39c0874c158d8a 0x200661488009e23 0x32a4614c5d1131d 0x484199823506d6)))))))) (q (q (q (q (q (q (q (w 0x280431e8a1b0e8e 0x30045198e4d151a 0xbfc541463d8caa 0x3c2c29f86f709a2) (w 0x328c32886c50942 0xd94435883f11d6 0x1a4c5b58a970816 0x280409082350c52)) (q (w 0x1d1c4b5863d1492 0x39d45458e4d151a 0x3b145194a838f52 0x2a0e3d48e751506) (w 0x2d7c2e88af5131d 0x1cd41998ce710ce 0x286c54b8af58242 0x2cb45978b6b1466))) (q (q (w 0x18f45248a830d32 0x1ea473a8a8b12d6 0x1d9c38b8b148c7b 0x39d431e84970d1a) (w 0x286c57a8a488c7b 0x2804597839d12d6 0x1dbc5b58a970cd2 0x19943b387531466)) (q (w 0x2a0c58b8a8a9507 0x39343b38a8d0e2e 0x39d43d4863d0cca 0x1ea637086f48c7b) (w 0x18f2541c4ed0911 0x8d42ef463d8b86 0x1ab469745df9082 0x2c5633e8e8e95eb)))) (q (q (q (w 0x12442784b1785fe 0x39d62c9876a9947 0xe22747c31b0551 0xffc2058a331b36) (w 0x11e02382689e27 0x2dc0d44f1584de 0x34ae69589c29e2f 0x82412b8bb11259)) (q (w 0x9e01380fe9763 0x133207fc5411311 0x1842266c691092e 0x2eba4c4c3ed13b6) (w 0x3b8c4b746918d22 0x2dbc2128e9293b7 0x3a4e2e18e7496df 0x339a744ce8913f1))) (q (q (w 0x278c1e84f198242 0x134c02d84c887a3 0x3c7608688fc9e37 0x3c7e29f854b001d) (w 0x304a790c28109a5 0x1d7469c4c13884a 0x309269cc24b071a 0x214a791c3cd039a)) (q (w 0x257a792c30f0fc6 0x102c4fb4f278b2a 0x17e42c34f29941e 0x22fe45f809e9e57) (w 0x36dc5574f2d871e 0x25c4540875f0b32 0x24443b24f2f9472 0x325624c8c949223))))) (q (q (q (q (w 0x3cac6de84a9117a 0x17e43388565184e 0x1d7c4f28f2f151e 0x3cbe55b8a391502) (w 0x5400780191179 0x3cce2b285869e63 0x2a3a73fc66b1cfd 0x1f143e58ab30b86)) (q (w 0x3cd46dc8aae9e6b 0x3cde2548f329e6b 0x3cda65fc6d1197d 0x4e46134f378ebe) (w 0x28e479b8a809e73 0x15944f28c949e6f 0x309c7998e63117a 0x2a04338875f0aca))) (q (q (w 0x3cc24f2cf371472 0x27942fb85f10b82 0x166455749e59502 0x3cb45968a06992b) (w 0x2a3c4b88c951502 0x2a3c2cc8970992b 0x1d7c61b4f2d93ca 0x10c45bd86a09e63)) (q (w 0x1a7c39a86690412 0x1a8472f8a9a8d43 0x1d7c7988395140e 0x12bc55287410942) (w 0x24bc56a87928d43 0x1a742c385d71a92 0x1ccc3af86a10d46 0x148c3fb4a9b8aca)))) (q (q (q (w 0x12642dd800f0ae6 0x36442c388bd0b9a 0x314454d8ab30aca 0x2262350c6a10ebe) (w 0x3a3411f81390a5a 0x1a843a08aa504c6 0x32545108f2d155e 0x3cbc3d28f3513ca)) (q (w 0x1dba11fca391502 0x1b8407046a18726 0x22f614c84db0a96 0x3752119c22f0465) (w 0x13ec04949e58d5a 0x2a544c58aa08127 0x106c11c8e3c9537 0x19412a4aa58e8a))) (q (q (w 0x39725bdc65b0cb2 0xf7c6404c958e8a 0x50e62b8ba90286 0x24ea5d4c39116c9) (w 0x2a7262bc1cf0376 0x12a42c34d498be6 0x1e346cc89889c7b 0x117c5b28bea9313)) (q (w 0x14a437a4b658722 0x397639c8a889b33 0x122271ec5f71c79 0x38f46de86711b5e) (w 0x17dc3af853d0952 0x121464d88629b7b 0x5400c800f19fa 0x2a143368a7c9e5b)))))) (q (q (q (q (q (w 0x153465d4f2f93fe 0x38fe2fb8e3e9e63 0x3162795c7571e55 0x1bf43ce4c598e2a) (w 0x16bc30a47998f32 0x3a5a2d7c5890b1a 0x121230ac6db096a 0x3a123cec13b0266)) (q (w 0x2cdc7514e8587b6 0x102c3e480ad08ae 0x3a5e0f480d8966f 0x56a58fc42d163d) (w 0xec41fd4f358e4e 0x4cc076417b82f6 0x161a076c56d068a 0x161a1d8c71b0e4e))) (q (q (w 0x21e279bc4870912 0xf340224d9d9b3a 0x3cf61e780449e77 0xa2279fc3431901) (w 0x73c5814f41842a 0x1c344f286469607 0xf3c1a5834f0406 0x2006199880093cb)) (q (w 0x387e1cb8b7f1c3d 0x3d0e30486031975 0x211a70bc6871c2d 0x27ba7a2c4a71126) (w 0x1f144ec8f478b86 0x2bec3d64f498f96 0x2bee39587730e72 0x208a1dcc3b90bdd)))) (q (q (q (w 0x7ec6934f4b8a2e 0x2e444434d278402 0x270c1f68d2a9e9b 0x23cc6b3899e9a57) (w 0x7fc00b840b0822 0xffc0fe8013001a 0x193c6a8864c83ff 0x2164763885e9aa3)) (q (w 0x7846384d678666 0x267c0ed897e98e3 0x116422d840907aa 0x4440a84ec7835e) (w 0x17042da84ec9e9f 0x4e421683889ea3 0x4e464b4f538ebe 0xccc1e78e509eab))) (q (q (w 0x3d662fb8e629eaf 0x242a7adc5f11cc5 0x6ec4854f5d837e 0xa6421983fa9217) (w 0x18463c4f5f875e 0x3d8619e838b195e 0x14ee31484470a75 0xe7c4998e351705)) (q (w 0x1d9c3b787190ea6 0x3d8e3c6844b13e6 0x3d9643d8ad50f31 0x12b429486931ec5) (w 0x16d42e0854918ba 0x34fe56a8d3e9ec7 0x2d7c56a8c1d04ad 0x34fe5af8d3e983b))))) (q (q (q (q (w 0x3d9e55e8b2f1451 0x16545448e7b013d 0x28a41ab8a0f12f2 0x3dae03484d09ed3) (w 0xa6415f82cb1091 0x165445f8a889edb 0x3d9c7b48a0f12f2 0x3daa45fcabd1452)) (q (w 0x2a8c398899d0a92 0x2afc24685b51ec6 0xa542e185731c6a 0x29043b38a0f0e32) (w 0x2c04101838f06ae 0x2a5c3498e7314ae 0x2af45148f67117e 0x36bc24b8228852b))) (q (q (w 0x15243498f630992 0xd1c2e18abf0b6a 0x3d8e0f08ddc917f 0x1d2411a8d6d1376) (w 0x2b445208aad0666 0xd2c42c8c011c9a 0x3e445f83db14ae 0x170c62e899b157e)) (q (w 0x80c2e085b50b8a 0xd5245fc979141e 0x2a5c4bc8db70b2a 0x8d45984355917e) (w 0xd561aa8abc917f 0x1bc2598c4971c45 0xb2c15f8f6d1d3a 0x2f8e3438be29d3b)))) (q (q (q (w 0x2f82598cb311c69 0x3c7c2694f678c0a 0x18f43ea8abe9ed3 0x3dbe7b6822a9ed7) (w 0xd1c2b9803d1c6a 0x125c7b74f718e32 0x16f462e4f6f868e 0x4425684ff021e)) (q (w 0x3dbc71c84cf09a6 0xa0c1408f710072 0xd1c3a8874f1626 0x4dc466428394be) (w 0xe42b9474f8262 0xd527b7c03d14bf 0xa0e55e82950506 0xaa214ac59512f1))) (q (q (w 0x4f21aac9070686 0x1d3c073875f00ae 0x15245758e3d0996 0x17042da8c9b18ba) (w 0x2a5a3a7c56513e6 0x25e43a78f718b32 0xa0c73d84970072 0x14a429685889ee7)) (q (w 0x307e0998c1e9eeb 0x25e232fc65f1b59 0x3dbc1144dad8b32 0x173c2de800e9eef) (w 0x1d6c25a8c4a9ef3 0x3dee2da800e9897 0x312c2e08c4d18b9 0x3df62b28dad152e))))))) (q (q (q (q (q (q (w 0x36a3a7c5710e9d 0x1a403a895303d2 0x123459c899d0746 0x1d3c2b98e3d0a92) (w 0xb1c2e085b518ba 0x89c4bc8a41057e 0x1d841018c1f0452 0xdc551872d0aca)) (q (w 0x3dbc7be8aad141e 0x36b454b45498aca 0xa0a2a4c5490e9f 0x159452f4c1f9b5a) (w 0x23342fb84b694bf 0x17042da810518ba 0x159452f82290ae6 0x17c42e0814e896f))) (q (q (w 0x4144668b2b0bee 0x2a5c25b803d0452 0x3dcc1418549183e 0x16d4575814e8453) (w 0x2a5c25b822902b6 0x15941418549183e 0x18a4715414f9ee6 0x12de2da8f708453)) (q (w 0x3a7413e86c31ab1 0x2a5c2e1869714ea 0x124425b8c9b0b32 0x53c01e89f312f2) (w 0x3dc225bc2831ee6 0x3822a4c4c90aa6 0x8aa52fc2991702 0x12bc2608a5f1b66)))) (q (q (q (w 0x1fc4bc88cd0a92 0x8ae34b85650062 0x1a5c1158c5f0e9d 0xa0c7b9814f096e) (w 0x39c0758180829f 0x3e41ed834a8457 0x5be2d6816e896f 0x2a222a4c5691b65)) (q (w 0xa0c0a7874f8b2e 0xa0e66d8764829f 0x25e2152c2a51901 0x32a41b5414f829e) (w 0x116a52fc333046a 0x2f82595c3d50396 0x2b544f245f18be2 0x279648c890f0fe2))) (q (q (w 0x307e1cb83290515 0x2af266dc4af10c5 0xa5454485991b72 0x1c8c322429592f2) (w 0x36b624b868d1c6a 0xf546d9c73319b9 0x2c1e5838aaa9c57 0x162a74ec1bf1ca5)) (q (w 0x1b047274f6f86e6 0x136c27285d49ee3 0x3df634688ae9ee7 0x326e64d84a9001d) (w 0x16a429184ff1975 0x3e062da8cba9eff 0x3027c1c869189d 0x380433042fb85f6))))) (q (q (q (q (w 0x10440564e018e82 0x3d727c3c3d51f0b 0x157c5344f898616 0x380219dc33b024a) (w 0x21bc11a874519f2 0x1632534c66111de 0x309c3028cf99936 0x3e2e09c85650b9a)) (q (w 0x16547c6c5c31435 0x289c4af8db91432 0x3e4645388789f1f 0x3c9e6dc8f271431) (w 0x36fc09b81311e6d 0x3e4e004810e9b7f 0x2c6e43788e91635 0x20ba798c5431e61))) (q (q (w 0x1f8459f4bf797ee 0xb1413a47e19422 0x1ed43628baf1c6a 0x17ac3ed886f126a) (w 0x124c5f14275883a 0x268c0f08e091162 0x3e3c3b9855304ea 0x1c6438b87e112be)) (q (w 0x1f8411a87411cbe 0x286450f89f50d26 0x382213ac6551b72 0x313c4d188b103c2) (w 0x1b1433088ef10de 0x28742a985c11706 0x27d43f0823504ea 0x36e450c86930caa)))) (q (q (q (w 0x9d650f8f8f0f1a 0x11c23f0c75f1e71 0x391451248b19e7e 0x2f8e6dc8a18967f) (w 0x24c2793cf271449 0x1d143d689351636 0x286c72682749637 0x289459f8a291e4e)) (q (w 0x378e2a58de284eb 0x3c618c8beb01e1 0x336c62684911975 0x3e0266dc5651896) (w 0x3b6c4a28f278b82 0x16c43944cdb99b6 0x3b6e35c8ab08b63 0x286a79cc59912bd))) (q (q (w 0x23c266dcf3919b6 0x14c417d4f3f9222 0x14c62da8f3085f7 0x3cc63958b4112f9) (w 0x286a582c5e31609 0x3e0679c85318a62 0x2dac3a686e70f71 0x3dfc7c08a250b56)) (q (w 0x1b9e2058c988b57 0xba43bb8bdd11fd 0x1ec437d87410a3e 0x2b545728195158e) (w 0x235c46888cf1056 0x1f542f184110c3e 0x16f45a0451f8ee6 0x268c09c8a11166e)))))) (q (q (q (q (q (w 0x1d445f081110a3e 0x28a47bf85351442 0x74c5128f8f0b56 0x3e0413a8a130a62) (w 0x16ae2ca8a188a3f 0x147e4af85310a3e 0x16ac37dc7511e65 0x147c65d852112be)) (q (w 0x289429884ff1efe 0x1aec558451f9f02 0x13e0278db08a63 0x32ea2d5cbeb1d21) (w 0x24123bbc6050c16 0x155467548cf8262 0x241626d8e488aab 0x2892558c757177d))) (q (q (w 0x1e347c78bdd9e72 0x36c64b98c329933 0x2ac264ccc991f19 0x3d52558c6d50c12) (w 0x147c3134e4983ae 0x168407185629e73 0x3d563ab8c208ac7 0x29b2716c4b91c59)) (q (w 0x4cc1c24f7f8816 0x13327c0c75f068a 0x2f72266c07f095a 0x43a7c6c4b10df6) (w 0x268c3bb815b0b9e 0x289466d82a7083a 0x1d5c3a885d71452 0x3264513858d0b12)))) (q (q (q (w 0x284425880090022 0x27d23bbc5651b22 0x246453a886f105e 0x1f147c687651436) (w 0x287c20e872b19b6 0x1d6c2c28a29144a 0x289c39b87570ea2 0x364450884b11932)) (q (w 0x268c02b895f0aca 0xa9a2c2c777026e 0x2f9405749f599b6 0x22a40ae84d70b36) (w 0xb6c4258803103a 0x6540c983d507a6 0x115c22c86ff19ae 0x24d443c886f1056))) (q (q (w 0x6ec72b88a71a22 0x27d413a8a130f92 0x15d45108745083a 0x28440208c99144e) (w 0x268c088895f1b22 0x398c2eb8777026e 0x132a0aec5650b0a 0x28a47a184910a3e)) (q (w 0x15c2c28e6302ba 0x5762b284b10eee 0x3bf216dc41d054d 0x39c24344598212) (w 0x135e37d8e6b1d62 0x233a28fcdb917b9 0x166450d4585826e 0x36e4512895f0eef))))) (q (q (q (q (w 0x233e171884a9007 0x179c36482b90d01 0x2bec6a287970792 0x107446d8ad513ea) (w 0x16143b289a3121e 0x15cc508848d0932 0x39ec575875f143a 0x14346258a1f1c7a)) (q (w 0x17142da89831976 0x1ce466d8a21142a 0x36e451287c50e56 0x200c2e18a270ee6) (w 0x17043bb42b98aca 0x36e4512895f0572 0x16162e088028573 0x5764c1815d08b1))) (q (q (w 0x1fda22cc0111f25 0x2bac29e8f110076 0xae44e18cbb1936 0x5c42c2851f1436) (w 0x57428f8a1b0b6a 0x5a466a403b8572 0x7d639581f482bb 0xae621a842f0279)) (q (w 0x257c2cc8f271435 0xec514856519e2 0xec7228a288a3f 0x3a3228fc51f144a) (w 0x35c22c2c4990f3a 0x1a0637b87b90f0e 0xbbe1d782c105dd 0x39721d7c4c30b19)))) (q (q (q (w 0x3e44c644c396b2 0x1fde50c877792d2 0x288a401c023091d 0x1f7a4c1c113022e) (w 0x38d2089c113022e 0x3df438c84ad1266 0x54c75341179cbe 0x294059818f118e)) (q (w 0x318437d85330282 0x198432886c50942 0x21ac43688eb1052 0x29542048dd30232) (w 0x6bc0ef81e91372 0x16d467286250c46 0x1d2411a86290b82 0x28343348dcd147e))) (q (q (w 0x2cbc4bb8e4d1556 0x102c3df8abe8167 0x4842998365033e 0x1bec3308a870d8a) (w 0x20e42508ad116f2 0xc2c0f5826d19a2 0x1d433482350896 0x29524d1c97712a2)) (q (w 0x283405989a31ce6 0x17146e68b2f147e 0x16d467286250c46 0x2ce7268aab0b82) (w 0x1d2465483331ad9 0x28344bb8a3f046a 0x295457c86551802 0x210c40649a38c32))))))))) (q (q (q (q (q (q (q (q (w 0xc2c10480f900ea 0x3934555866912ee 0x3e420588009087 0x33344bb8abf150e) (w 0x2cb434c8a3f16d6 0x13ca4e1c3cd141a 0x5e40bb802509f2 0x237c3f789f113be)) (q (w 0x203442f8861107e 0x77c4bb89b901f2 0x19a4104884312a2 0x1cd44d183cd1386) (w 0x39340598aab144e 0x26640d78a731566 0x16d4672850d0b8a 0x12cc47d40b38b82))) (q (q (w 0x15bc5ce44f38eba 0xd6c1bb87e889f3 0xbe41c4456f867a 0xed63ae8251076a) (w 0x196c2948c390031 0x15a43948789142e 0x1fa63ae862b067a 0xecc3f481050add)) (q (w 0x1d742b48729076e 0xaa21dbc33d0c56 0x5c31582511bde 0xd5c730456f876e) (w 0x39c1da83850552 0x15bc1db8017067a 0xd7a1dac75d0c56 0x37b41108643059e)))) (q (q (q (w 0x5c1db856f076a 0xed619e862b0eba 0x88c3228c170909 0x196c32c8253090e) (w 0x1d7469383b50c56 0x190437284c884a7 0x13cc24d8497090e 0xed43158d2704a6)) (q (w 0x1d7425c88fa84a7 0xede2b58bd8876b 0x94a01fc107007d 0x165c4bb42538cea) (w 0x2dfc1108cde8973 0x6ec4bd456f9afa 0x196609d89128c8b 0xcf46038a6b17a5))) (q (q (w 0x127624e86408fd3 0x159c2b985bd08b1 0x1fc44948cac9087 0x244e1e7872b11f7) (w 0x12064878ad50901 0x16d44d1c5c11a19 0x27d60828f1c9387 0x14c250ac30b1655)) (q (w 0x7a471f4531892e 0x1bf44728ba2943b 0x287e39c87cd0e1a 0x10743b28e0d06c9) (w 0x288639f872b0f8a 0x1f4c39587391059 0x3400b88fc9447 0x329c4ec4a258026))))) (q (q (q (q (w 0x159451285990572 0x275215cc013002e 0x3400982b91e1e 0x190a15cc429002e) (w 0x8040fd86b70d12 0x1c2472a87c283f7 0xacc3ca42018ee2 0x3702321c3d308aa)) (q (w 0x2742173cdf305ce 0x30ba512c5b50b82 0x10745e04a6b8f92 0x1d842614b9d8666) (w 0x2f062e18f0a8987 0x3daa049c2bb0125 0x17ec3f042bb8f9e 0x2ea62158ba88fc3))) (q (q (w 0x3bc25e9c3e91dcd 0x1e146a44bd983be 0x2c7e09c8b1e97bb 0x3d6a5f2c675197d) (w 0x1a246f14c178ad6 0x7d63e281f49873 0x2bea2b7c42b0add 0x1d6c6df4afb8f8a)) (q (w 0x23fe34f88fe9933 0x37a23bec3330ef9 0x1c5475e4ca79aa6 0x75e0eb8c969977) (w 0x3cb264bc2991b89 0x1ccc69f44ed89da 0xcee3a5833a997f 0x1fa2582c7c71609)))) (q (q (q (w 0x1cec73f47e99aa6 0x30763988c1c99a3 0x13a66dc7d31e61 0x19a42ef404f8e92) (w 0x6ce0d98c3c8bbf 0x2a825d8cb5f1761 0x350a61ecaab0cce 0x124c76d4d118aa6)) (q (w 0x35263c28f029a7f 0x772663cb67198d 0x156c75241dd96ce 0x1d646634dbf92f2) (w 0x2a843368a0c998f 0x14162828b829b8b 0x196a6e9cc931a85 0x1d5438e8bed05da))) (q (q (w 0x2fb62a185328cb7 0xf640fa82b71791 0x2b5448c87f10e56 0xa6464e42b7921e) (w 0x2a2c4ef8a8c993b 0x1f347c882669bc7 0x24244958cb284cf 0x300451a492b8f92)) (q (w 0xab431b4cb38242 0xe2c6be83809bd3 0x34d669a82689bdb 0x2bce39983db15e5) (w 0x359c011802115c1 0x8d42338bc904d6 0x8610486290666 0x8e3ab85f91cc5)))))) (q (q (q (q (q (w 0x369a6b3c1cb1ca5 0x1c646db4da78ab2 0x144c28886ec9bdf 0x341668282a88a23) (w 0x3412706c13b1c61 0x3392682c7250686 0x17ec4dc4e3f8b6a 0x394e78c8c95150e)) (q (w 0x14b436182990dc1 0x3df41428b831ab2 0x17042a98e4d14ea 0x1c4c2824e558d2a) (w 0x15fc62f898b0e16 0x39542508ddf00b6 0x22d42eb87a50aa6 0x15d4437893510da))) (q (q (w 0x2c4c385c6951c9a 0x39763a281210816 0x95c1df888b160d 0xe7c6f38aa10796) (w 0x165c55d8e5d141a 0x2d7c19983630896 0x394c43588eb10ce 0x21821dfc977144e)) (q (w 0x16d464d43cb99b2 0x27bc37d85c11117 0x2c4c50646fb8bf2 0x33665308a0c960f) (w 0x2a8454d82810d21 0x2afc1df8e090166 0x29543b38b6b0e2e 0x3364543839b073a)))) (q (q (q (w 0x18645838395147e 0x2aaa059ca0d0d2a 0x1b145c143bf9c9a 0x38fa348c62f0cc2) (w 0x23ac3488aa1022e 0x8d42e0836510d6 0x154c55f8aab0816 0x4847228e4d0d26)) (q (w 0x2c041cf897713de 0x2cc12e83630896 0x45c6dc8a86822f 0x1cc475877c822f) (w 0x119c1b5826b10d6 0x2a8419986690412 0x359472f8abf144e 0x29544bb87510df6))) (q (q (w 0x2cc11a8749022e 0x19cc07d877c8d23 0x23ac41f886716be 0x370c7c746fb90d6) (w 0x2c1e37d836a8efb 0x397c550877d0666 0x1d2408b8a5512ee 0x50a3bec0b3046a)) (q (w 0x2be41998f8f0732 0x27bc627836b1372 0x1d2430c811714aa 0x1a4454380b3046a) (w 0x1a463be874d157e 0x38d424b802f1c2d 0xccc37d8aa11536 0x1a445808399144e))))) (q (q (q (q (w 0x18643be87170e32 0x29544bb80b304ba 0x328463840b3822e 0x2a1c4dc87510be2) (w 0x2cc08881210232 0xefc08b8a5512ee 0x45e1c787e88167 0x28fa1dfcab918bd)) (q (w 0x2cf2059c0b31d8a 0x7c2348c33d071a 0x87414941f1810a 0x1d361858baa843b) (w 0x1df63c286070f79 0x1cbc5e4852510c9 0x1e242b38e0e944f 0x386c1548ce50686))) (q (q (w 0x18ac4f7875d1b02 0x3a3432f8d3f0a62 0x2a1c3ad84af0c56 0x37143358aab0972) (w 0x132a298ca0d0cca 0xcf45c4465f9e3e 0x2a6e20e8adc8f13 0x386256ec24f05f9)) (q (w 0x2cf639686670c52 0x2dba5c4c41d1a11 0x2cec7a04b6f8496 0x116a5d5c4251afa) (w 0xc1c1e986b11eca 0x286401d8a28989f 0xee2cc8595167e 0xb46168850b0d85)))) (q (q (q (w 0x236c35882b503e9 0x1774173450b95aa 0x12ce2598daa85cf 0x33661e183391ca1) (w 0x1fb42508c6706d1 0x1c2e2eb8e550e16 0x6bc2e28b41166d 0x484205870b1e72)) (q (w 0x28a4508839f0f92 0x2cfc39b87531602 0x284c7c7878d1b6e 0x9d64af876104ea) (w 0x2b9437786c503f1 0x115c5f788790d5a 0x10141e187c90ee6 0x1c2e1928e8e83f3))) (q (q (w 0x2f8a508c5291705 0x214269427584ea 0x125604284949427 0x286a514c69516d5) (w 0x2eba01dc2750076 0x9d63918e230062 0x257a4d4c40b1351 0x216a01dc49f0076)) (q (w 0xec50c449f8132 0x4e43068c268077 0x34141c1485b8eb2 0x21410e4a199752) (w 0xca433f8d42843b 0x2e5c27783649437 0x21bc20582350cd6 0x147c01d44ef9232))))))) (q (q (q (q (q (q (w 0x3c4152403b92be 0x2ed2078c32907da 0x14846c142a58ee6 0x21bc4208d348a3f) (w 0xf8c3d1422f845e 0x1f142fe8a8892bf 0x170c2da8a871b06 0x29ec2a985c10c4e)) (q (w 0x26b259fc9690b32 0x2e5e1ff84351a12 0x1bd25d4c6d51b05 0x1b542a187bf05de) (w 0x16dc2e38d830bfa 0x1dfc4ea86b718fe 0x10d441789ac85df 0x19d45bd4bb587fe))) (q (q (w 0x18ae3aa86cf0c56 0xbfc1968c0d12b1 0x25665bf803a8ceb 0x199c37b86d114fd) (w 0x145c3264b7b8cca 0x2f8e2cc89688a2f 0x319e2e18c0d94f6 0x31fe2a9867d1ba5)) (q (w 0x28c403a8cfb1769 0x16d46c14cfb885e 0x35ec6ac86d50d82 0x31fc53f8cfb13fe) (w 0x10a423281e91292 0x10bc518811913aa 0x7844d687c51512 0x2a1c3e8896914f6)))) (q (q (q (w 0x33ee59f81af18ce 0x31fc135823514fd 0x3cbc5cb886b107e 0x80c110833100ea) (w 0x387c1b0835b13fe 0x2e9c67d80ef0fee 0x10cc21784291462 0x1d844ea845f08c6)) (q (w 0x79c4b487c51512 0x1f4453d81e91292 0x88659f8c67150e 0x17043df85b51751) (w 0x1f1454486230fef 0x2a1c3e88a7b0442 0x362a110cb3f18ce 0x23c15e4b3f8aa6))) (q (q (w 0x1ac415a82070612 0x170c53d42b591b6 0x291c3e98a870fae 0xfb401d42218442) (w 0x17cc2fe8d82857b 0x16d42a18d828613 0x2c6a5cbc5c10c4e 0x287e2058235143e)) (q (w 0x2ea62da8ca10995 0x2a52633c1051ac1 0x12e455d80b30b2a 0xf46164ca192ee) (w 0x4ec6988c6706ba 0x319a01eca87067a 0x32bc1c28ca7050e 0x2a1c2b2875f007a))))) (q (q (q (q (w 0x28fc1c5833d1942 0x17046478ce4807b 0x166454a84b115d6 0x25dc6338597150e) (w 0x30b424b8dea850f 0x2a1c647c56515e2 0x33ee4bb8ca18b2e 0x38fa682cdd91751)) (q (w 0x34141ac845f18e6 0x2a5401185c10892 0x15c03183630b32 0x165c54381370aca) (w 0x33ec1438c6712ee 0x170400a4023807a 0x2a545438c171eb2 0xa1e4bb85990b2e))) (q (q (w 0xa1c67dcaf1118d 0x8c38d87270682 0x1c9c1a08cfa8047 0xa1e4bb8c671942) (w 0x1c9e2da8f590029 0x15942e08c8f0e36 0x166454a8597150e 0x7a418b4c8f92ee)) (q (w 0x20540a8807512a2 0x1d6c555882f10da 0x107464780ef0e4e 0x170455f81190362) (w 0x159479589991372 0x2a1c2e28e830962 0x27bc2cc8597152a 0x8c4bb8a0d007a)))) (q (q (q (w 0xa444f4023850e 0xc5e2cc8a94850f 0x16644bb472792ee 0x323e2cb8a86913f) (w 0x32864cc85c50e4d 0x16d42e08c7319c9 0x33ee4bb8c8f062e 0x2a5457585c11c7d)) (q (w 0x34164bb8575013e 0x2afc698c41d105d 0x326c1318f2b1556 0x27bc43785b50c46) (w 0x2a269ac5650b82 0x20a469782ab0416 0x1bd443686ad0d86 0x10743ed87a70aa6))) (q (q (w 0x12843628f2b157e 0x2acc11a814b0cc2 0x29ce5a98aa114e6 0x2aac6258c4d19c9) (w 0x23bc48c832f14e6 0x25442e08d3511c6 0x2a5457c811103d2 0x2a1c04f85651a0a)) (q (w 0x25dc2258aa10b2e 0x2ffc5d448e38e7e 0x17046338c9b0c46 0x27bc73d85b5092e) (w 0x11b44718977062e 0x14c46508cfb0046 0x25dc6478a0d007a 0x8c7398aba8047)))))) (q (q (q (q (q (w 0x2d7c0a68e768047 0x102c6738e5110ce 0xf3c19987d30e7e 0x2a2c2ca8a7c807b) (w 0x14c66218da2862f 0x1e6409084fb0771 0x2b5440f8b3702f2 0x21e45728e5710f6)) (q (w 0x1f2420583d508ae 0x21e45728e570b46 0x1f2420583d508ae 0x168e7a28da28773) (w 0x11e61f680f108f1 0x322a311ce730075 0x42457748e380ea 0x254611a8b068213))) (q (q (w 0x2ebc1b586fb1545 0x53c1998121046a 0x29045448aad141e 0x2ebc01c8e1694e7) (w 0x2ace34984971c6a 0xacc40583a911c5 0x1bec010826b0d3a 0x19a44a6883d08ce)) (q (w 0x8d419987410412 0x1be417c878e8753 0x19ea17cc4610de2 0xea2230c3330df6) (w 0x1d4453f44678e6a 0xa52378ce4d0ece 0x112c39a8e450752 0x165434989670de2)))) (q (q (q (w 0x1c645598a7c8f1f 0x1a4c6db8ccd0e2e 0x1e3c666836c9017 0x1a4c32a8b011016) (w 0x188c1a3844b0b2a 0xef417c84749017 0x20f401086ad05fe 0x25bc4bc8669129a)) (q (w 0x19544ae8e4d16d6 0x1a4c35089611602 0x1c6455946a18e6a 0x25b441ece5f0e2e) (w 0x1a8632a83470d42 0x317a405c6231016 0x154c55c8ddf00b6 0x1c5c39b8a7291c7))) (q (q (w 0x39346db8b6b199a 0x1a841b186930caa 0xe4c52049678c46 0x259c3498b0116d6) (w 0x170c7be8b8292cf 0x1704670852d0a4e 0x28cc2a98e090b52 0x2ae64058c010d26)) (q (w 0x343459a83a919f9 0x3df439985050a5a 0x170c47180b30992 0x154c2d486931c9a) (w 0x170432a844b1c12 0x2be60dc815091c7 0x238e3498ccd11c5 0xdac37d883d1515))))) (q (q (q (q (w 0x28041998347046a 0x393454646fb8242 0x1d146dc8a7b0df6 0x195455c88e30df7) (w 0x259c311880b0d42 0x202e4098c948d43 0xdb23c7c78f0df5 0x112c3c78a330b2a)) (q (w 0x2c0418b8c011b72 0x18b439b8b6b14e6 0x1a4c6008db91c9a 0x30da18bc5c31b6e) (w 0x7ec74f8e9108d2 0x200218bc347062e 0xd1c41e478f883a 0x1ab475984b69027))) (q (q (w 0x8240f38dff130a 0x1bee37d8a32907b 0x238e4d981d91325 0x26044c283a91325) (w 0xea437849679322 0x165451889ff14fa 0xf6c4b381e70df6 0x2dac539844b0e66)) (q (w 0x39343168db70e6e 0x1a4c5808393199a 0x2aac2338a3e8de3 0x1bea233ca0d1542) (w 0x238c4d9888703c2 0x1fc45688929192a 0x112c1d4825710b2 0x2bca471c3330e66)))) (q (q (q (w 0x79c433899116be 0x165411a86fb06d6 0x238c53e8cb31532 0x1cdc5b58a730666) (w 0x3334726862d1b6e 0x1bc43498b010726 0x2ae62ca86fa91c7 0x28d451b836d107a)) (q (w 0x29cc236844b11c6 0x18b46db873716d6 0x2c041c98ccd1c9a 0x1bea1b6c7330d26) (w 0x112c4b3859503ce 0x36dc39b8b6b14e6 0x27fc3998e4d0c5a 0xe4c1b68693199a))) (q (q (w 0x3a2455c46fb9602 0x1bec07c8801083a 0x1bc41b689f713fe 0x1cdc53984670e66) (w 0x2dac66683930c5a 0x204c5808e4d1b6e 0x1a4c350844b062e 0x39144bc43178caa)) (q (w 0x31a45ce8bda86db 0xf1c3c882d512aa 0x1abc010884907b6 0x253433486ad0d62) (w 0x1c6411a8ab312da 0x39346db896f0e2e 0x25941a387330ee6 0x1e944ae869312e2)))))))) (q (q (q (q (q (q (q (w 0x11b41c9896106da 0x1a8418b86551602 0x1c54635894c86db 0x276c7488db712da) (w 0x25744ad836d12ee 0x2c041c9896108d2 0xdb618b86a10caa 0x1a4c1b68ccd12d1)) (q (w 0x12da18bc623062e 0x1d244a8436d9e9a 0xf6c45b44678666 0x8e459382ea8c47) (w 0xb8620d82e10d92 0xbae64a88691591 0x2b7c1b582df1cc9 0x2f82350c3330e7e))) (q (q (w 0x1322378c7570c06 0x15742d346fb895a 0x1e461c5803a8b4f 0x132a275c33709d5) (w 0x1b0a032c06500b2 0x37fc10e849503e2 0x170c1c883290d2e 0x22c434d41f18aa6)) (q (w 0x7d43e28910892b 0x20f628386c28d37 0x21a633e84af1b5d 0x14ca458c5f71e65) (w 0x3cfa299c4a90bee 0xf6c4aa48e38f8a 0x1cbc1ed869a9223 0x25362e08f7a8d37)))) (q (q (q (w 0x2534458c4a91161 0x1cec53f494d8ebe 0xc8c7b849518e7a 0x2f74710800e92cf) (w 0x12ac43149db885e 0x11942368dfc90c7 0x2a1c4718a8894e7 0x238c4bc4ab38986)) (q (w 0x2d4c559859712ee 0x1bd464486650d5a 0x7846238a730dee 0x154c6ef85290c4e) (w 0x170c4ed84c30012 0x12647bd886303e2 0x208c2a785a694e7 0x105c20f86af16e2))) (q (q (w 0x238c314876511ba 0x17ac3e28773054e 0x25b44ab897912de 0x25c44ae896912aa) (w 0x2d4c261896512ee 0xec1c58c7a8b4f 0x2a2441683bd07b6 0x130c5438221131a)) (q (w 0x20b42cb85a6905b 0x1a247b185c316a6 0x29cc6d784cb0cca 0x7c47bd850d10c6) (w 0x276c2a985c50932 0x169e2d4862683e3 0x7c64a685c103e1 0x10bc5ee8e211145))))) (q (q (q (q (w 0x2536455803a905b 0x276e02c805706fd 0x29ce5c186d11da9 0x1dcc3e2872b08b9) (w 0x1d742558be49567 0x304a55cced91d36 0x192464084950e2a 0x91c47f847102d6)) (q (w 0x2b9401d86ed0716 0x24341de83dd07b6 0x2acc1ff841f074e 0x1f1455c82a70eca) (w 0x25dc4aa85eb0e56 0x18640f08cb112b6 0x143439e85c50b86 0xe2c488803a874f))) (q (q (w 0x2b543cb83bd08e6 0xa9c3b283ff121e 0xf763b987c50e56 0x22be33288af14e5) (w 0x149c45783dd12ed 0x25e41d386270bae 0x1cf42e285530b86 0x125c59e896c874f)) (q (w 0x1ab44b787c5091a 0x2c546df89771d2a 0xca434b8d7b1ab2 0x170c4518597074e) (w 0x16d4416873d0aa6 0xf7639588e2874f 0xffc416c6c515f5 0x15c17f837f0dea)))) (q (q (q (w 0x19403a84cb04de 0x7a446a8949095a 0xec1c588ab048e 0x154c2468633096e) (w 0x26344ea85c3150e 0x19635689ff0b8a 0x11ac36c80bd15b9 0x2fec46a845f16fe)) (q (w 0x80c1c588ab048e 0x27544ef8d570076 0x2e1445740bd93fe 0x24945b887650cca) (w 0x149c01d83db0f2e 0x154c5cb88ab0a5a 0x17144c689d50442 0x2a243b984c30e56))) (q (q (w 0x3a5222fc5c3150e 0x35ec58a8b7b04be 0x29fa12fc5530652 0x27fc457866b0956) (w 0x2e0a12fc55304be 0x12b429480891316 0x2f453f46338aa6 0x22402c8a7d1cfa)) (q (w 0x1324268848d092e 0x18ce2a985c30c66 0xca46ac86ad11c5 0x1d9448788db0c66) (w 0x2a1c395822104be 0x7a454484c30b86 0x1941ee425f88be 0x21043f888db017a)))))) (q (q (q (q (q (w 0x29f453f8919121e 0x1a5c344867d0eca 0x130c544825f0cca 0x170c543872b0442) (w 0x10bc710406592d2 0xe9c2da8d8300ca 0x121c264406583e2 0x2f609d81330f3a)) (q (w 0x5400c84850991 0x36f405e85f11936 0x17c464d40bd8ebe 0x97e3af813318a2) (w 0x4ec60b8aeb0029 0xef460e43a78ebe 0x22ac48784750076 0x7a4196832f07fe))) (q (q (w 0x233404487c5054e 0x175c2fc8c3f0e76 0x230c24388f71182 0x1a2433e8f37118e) (w 0x97c24286650d2e 0x1d7c2a985c3017a 0x38f47a840bd874e 0x1943af80bd0aca)) (q (w 0x1b043d4406583e2 0x10946be842b1902 0x4cc26e41f189b6 0xf76696803a874f) (w 0x19222fc32d1d2d 0xe445a640658b82 0x27d40998ca68987 0x15946898d9111fa)))) (q (q (q (w 0xe2c2c989690ebe 0x17c62cc87a50076 0x29ec0998d131201 0xcf46f680610ed6) (w 0x39c1ad463393b2 0x29ea3d4c33d0716 0x240409d88a38b2e 0x18cc1f487a916d2)) (q (w 0x18ce4b5833d0716 0x18cc3d4c75f1145 0x241a319c96b0076 0x228e19e838b17a6) (w 0x175c2f58c2714f5 0x26bc4518e99054e 0x340c1ff842d0ade 0x25ac31989d90f52))) (q (q (w 0xec03285f1152a 0x18446498dfa8adf 0x4cc48045f188e2 0x1b0c06a86130106) (w 0x1bdc37a868905a2 0x1b5c17a81ed0aae 0xfac1f48b7f08d6 0x3d8463c819d0be2)) (q (w 0x10bc0028d2d195e 0xcf41c589d9152e 0x184c04183a68c23 0x1a2416886c301aa) (w 0x7b42ab86f70dea 0x146968caf033a 0x32041f483eb0716 0xbdc17a824f07be))))) (q (q (q (q (w 0x184414a81fd16fe 0x7f463c829483fb 0x7f6308833d0716 0x93e03282950c21) (w 0x3d8463c8a510be1 0x7f41278759085e 0xcf41c580650ade 0x19f40f841fd8076)) (q (w 0x7c6217854b1ee2 0x19f403e84e30dc1 0x155c37a89fd0996 0x1afc5a581ed18b6) (w 0x15c40bf8227085e 0x11c46c28d8702fa 0x11e40788b691d22 0x26241f68d471a7a))) (q (q (w 0xe2c19e81fd1a56 0x15ca0bec0650076 0x303201ac499006a 0x5fe12c84e31f02) (w 0x30320fec13b1819 0x14b40bf81fd184e 0x2842ab86f50dc2 0x19f47bb82d3006a)) (q (w 0x32046be81f10856 0xd638f8715084a 0xd437c855703d9 0x10ac2d5842d07de) (w 0x3a4c3d184251902 0xd66be86bf0ba2 0xd41b98cf91819 0x109464081f11d26)))) (q (q (q (w 0x1e8c3c0871f0e2a 0xd1c0328d7d0d7e 0x3ab40f6403582fa 0x2dbc12584c1142e) (w 0x2d5473788490aae 0x1afc01a83910d2e 0x10940328d7d1902 0x256a01ac42b085a)) (q (w 0xd20bfc9d90b32 0x194215817f17d6 0x25b41048d2e806b 0xcb449b41f192ba) (w 0x7f60d781c108ea 0x3144127c02f09c5 0x364464d8ea50996 0x15942e685730b76))) (q (q (w 0x12340fe861f0a6a 0x255c4b689df0bc6 0x236c469859912ba 0x1f2c3b2890f122e) (w 0x3b54347817d0e5e 0x7f674880350986 0x1e0c3cf8c810de9 0xdc42c387290a5a)) (q (w 0x2f0429f8e430952 0x25ba17bc75f0aca 0x125417b81fd0b32 0x130c748862d0ebe) (w 0x125417b8295006a 0xd4261862d0ebe 0xa5454b41fd9d22 0xdc67498be285ef))))))) (q (q (q (q (q (w 0xdc41c5ce9314f5 0x7f603281fd06e3 0x3e2a1d3c59317c5 0x7f41b883df8ebe) (w 0x3ac0b541fd80ca 0x16b474685d107be 0xfb65f1838a82d7 0x5ae7718c1302d6)) (q (w 0x5ae0b581ef0551 0x64278859911f9 0x13cc70d8967001e 0x5ac38e87811976) (w 0x1940fe867d0eba 0x1742ab80be82d7 0xbf437b83890332 0x1b4c1288b150e4a))) (q (q (w 0x2fe33e875d1b02 0x2e436c8e871c85 0x1d7c2cc85651782 0x7c469d832e8173) (w 0x25e44b6896f0f96 0xfb405c81ef92d6 0xc6401a872f00ca 0x5f47498ed50d1e)) (q (w 0x7c62e68e708173 0x1b640f885991781 0x155c05c86ad0dea 0x130c18c80bf08e2) (w 0x17440f640b9806a 0x19405c837107be 0xd40b582a11bae 0x1cbc0f740b99d22)))) (q (q (q (w 0x2a2a05fced50d1e 0x14fc1f1416b8b32 0x34bc35685bb09e2 0xd2c42f85cd11be) (w 0x2a344c7820901f2 0x1cbc0b585991402 0xfb20b5c3f3077a 0x944771865d095e)) (q (w 0x5ac0f7c67d0da6 0x7bc05f416b97d6 0x8dc13440bf97d6 0x13dc19a8bb10d6a) (w 0x21043f8892d04ae 0x8241978919121e 0x25744b6896f0f96 0x3b54347896b12f2))) (q (q (w 0x1940b581ef017e 0x2fac16a83bd0f1a 0x3a05fc17d0172 0x3834099848b0b76) (w 0x1c5c392838906e2 0x30e475f84e71d56 0x19405f86890d6e 0xfc401a817d068e)) (q (w 0xd605c8beb0632 0x325c3428f1116d9 0x1a5c5aa8b650486 0x2fac18c80350722) (w 0x5f41a380b907e6 0x323201ac06502fe 0x21cc21040b989ee 0x181475240bf8fea))))) (q (q (q (q (w 0x5fe3038df682d7 0x2fc20f7c0b31529 0xb1c14541f18f92 0x17144c241fd8582) (w 0x8245b9425195e6 0xb1e09b8e2c84af 0xea17ec3d31099 0x5bc0c0409f813e)) (q (w 0x17242dc800e86e3 0xefe2a983be87db 0x23ea1f8c7c91b75 0xb3c3614421879e) (w 0xd04082835e8857 0x130e1e78e76892b 0x1342200c40119b1 0x139e267865d09fa))) (q (q (w 0x3632279c5cf1d49 0x339c5e88111045a 0x15be2e8898c89fb 0x110e05a84430351) (w 0x110c0c080990775 0x17c60078a828b57 0x139a308cd4d1419 0x27e2273c05700c2)) (q (w 0xf544c646118c22 0xb0c0514613948e 0x17c2051c0d901a6 0x21bc64a40d3802a) (w 0x161c302813c81b3 0x1f1c52442c39642 0x2e4473b45f18f92 0x3e41ed87330f2a)))) (q (q (q (w 0x1a161cd803a8c67 0x1a3e1ea87331959 0x37fa0f8c77303e1 0xbc617882990d86) (w 0x1bdc282828518bd 0xbc437042858aa6 0x170403f898b050a 0x333472a8ddf0a4e)) (q (w 0x28a47268b010b86 0x38ac4aa42858d2a 0xec2e185c50166 0x2c4c59781af1d86) (w 0x195414289631c12 0x317a178ca2912f2 0x284462e46b58d32 0x154c53a85b50b86))) (w 0x1ad424884970d32 0x6b59452 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,9408708773487171616928),(3,3456776133339973017135667135255494038388785156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,2576153253188748146221171624812585),(17,1135013221117526140),(19,1365185175439622160390),(22,7674638256168252850309),(26,1144053406526529657),(27,125355601207437),(29,1474612),(30,314474553374754377039704432662),(31,59244043621148172366184581),(34,4685909879624235917343),(35,49187399129987718660769329979488239625),(39,886458763716739102561779728391),(41,1013406683718885509),(50,123708011634809),(51,7932847631706153353351),(59,14130782456952109105184),(60,19948751844240868136501252),(73,1207024624592855044),(79,8412152194057900466201),(81,515044717463179285298995593348),(84,389300641935207681905832873525591345864708),(85,389300641935232441916208542080267184160785),(86,38388006981236198748946464),(89,138555177050236),(92,490930293943975942),(94,557138004968366287440512581753),(95,262462633466165444101101944862),(105,981900731069595794),(108,15975452355225274540057),(111,1071983719337091241),(112,1071984268623061157),(118,968374535534575763),(120,9334921797192333533346),(127,1044962121035686024),(132,14094147717),(137,14647012049144898576388),(138,9408979006507244077215),(139,75264708933886677141864596),(142,14647012062339038109700),(146,1396163716931960851),(148,262460819745340580137078677510),(149,86867257516055),(150,2596448046424512667956884820893718),(160,117659959279767),(161,68009198625297191075578015),(165,13208413748962578186278),(167,17047003262),(173,14094540948),(174,8080642276071874658451),(176,968373436358566035),(177,6420241645857945133211),(179,63475505413779753958277267),(181,8228216244057733849112),(183,102265185853586),(189,1135012671898615963),(190,106115153993780),(191,77077101530108795473338518),(209,345764107516461582118808967110381446242440),(217,47189743978921096183509524786616369169),(232,5152348602382944499075917903282326),(235,549700692145365843257385468049),(238,631423775873361286408464285858),(241,58337681405931764137042065),(247,138555176222816),(248,38388006945207401125904416),(249,13208413752811003355174),(250,14020097521899533074492),(251,118210789040263),(252,4706034049491537246821556085547040),(253,16980418723),(254,8560140531697485947046),(255,9076766447803705073727),(256,59488125434957518210115935308151054406),(264,10773348923201055662084),(269,1031427681043259561),(270,8560320675682782093445),(272,117656402206806),(274,810742502202318980),(275,1026915284316102788),(276,113945538611734893205946404),(277,6936696433976968110220),(279,1072091741169988442425332670500),(281,2150098843603716459575852614696964),(286,1148557009912193183),(287,7181353014),(288,1139547053220356121),(291,101167217836179),(295,7637681711578803675270),(296,762639072992325394703006973977),(297,127008962437301),(298,819750800968704134),(299,1032480683002407281767987191849),(300,1035923583082487942),(301,1035927981732978822),(303,8302003219251651166355),(305,15503966423),(307,2576165629565424313787410708422678),(314,70126147096801536703266953),(315,11363757363134139375652),(319,115457138711704185628008527),(321,2596448046424512667949187299835912),(322,136904298979497),(323,32039854985043497856811029),(330,17046683745),(331,311992928758686608703401328670),(335,100615985537171),(337,9076653868811761819798),(338,38690312263641949651894301),(339,4686036011203080994878),(340,102266259734690),(346,69288544868722721246115820953237954577),(347,113945944534689999508381741),(348,1148524020670759033),(349,1143985230362370113),(350,139101174472756),(353,4990044756993082439695455248072838),(354,130857454665901),(355,1040449725516734599),(356,62870636653088118829883534),(360,138554371768461),(363,32038895664264827327799312),(365,38388007003775639509983263),(368,70622499146272975151635090492348579887),(370,14905541226988472623148),(371,945824880326294207709865238575),(373,316951038063939501882960240665),(375,9408979014206778687574),(376,136904298536984),(377,9076626847213997645974),(379,17047486590),(380,76775497453693313842929849),(381,131402243891334),(382,123617277219031559224901678),(385,14610298719827592028177),(388,9408852910117939150934),(395,2040001),(399,6383334645262242160775),(407,13872528070710259417189),(413,36876517584271886373928979),(421,1387141674136010772),(426,609124836788429574634028155030),(434,1396149973036613654),(435,113945981437170503245029414),(438,38388006895661207014055961),(439,21103725755664602793293956060455157782),(440,465521675725584822268471689356),(444,9113538349759926034565),(447,855785096552431766),(451,828761848849604741),(453,1139533865389334624),(466,1062975419496824969),(467,14362288225),(468,2576153252886442737705284366835737),(470,130870721258093759498174490),(471,9076847541189870796937),(472,122060220711091),(474,8560329705974398378119),(475,9335160511064878801074),(476,95044101629416455944657294607261976236796273777385492),(477,77075699505508196780597405),(479,1044958821964054664),(484,14020102025498824499229),(485,11400231966485950660616),(488,2150098845719558013830939430526982),(494,9408839382824301903924),(495,1139528915506970783),(496,869298643609600157),(497,76473265890690621108625570),(498,851279847053607069),(499,1491011),(502,123708883837061),(503,9334921797192467628192),(504,7748672788608087753610719203393583),(507,9408978994413287415970),(508,108203399286036679835312166),(510,1135011022027219100),(512,316950433342644675346402902038),(524,1071984270166909094),(528,11400659863432440848437),(529,139104865599608),(531,869299742987010207),(532,1148524020670759074),(533,1135037413527748797),(536,108203214782563847118823494),(541,77075699519013497903227025),(545,77077212143019243320066193),(546,77078356052838589461323934),(547,108203214755541699262930991),(548,1144019320927789214),(556,98966516703367),(558,316950433490470861954899312700),(559,8301971688004395319432),(560,31133566376633007601950745),(563,31133566345106709893292054),(572,9334921797192333410464),(573,15369142419),(575,1108007568822427783),(576,13909417057457275412533),(577,11437661434119002185778),(578,887298196832829572),(579,896305396087570564),(580,950348591616016516),(581,124804368744580),(583,178125984538628),(586,103366241058963),(589,1044961022799421573),(590,8707908163813708087502),(591,7674624745370176069774),(593,1044962121573073032),(595,1468220762757849094),(601,1044962121102794887),(603,11363757328497979400217),(604,138546787590231),(605,1035945575865442438),(606,7932928714643804070023),(609,11363757335096324431892),(614,1031438677770051719),(619,9187478466033005797508),(620,15053020595190753755202),(622,923326993851793540),(624,13872528070709319868471),(625,932334193106534532),(627,8560329701575210754183),(628,986377388634980484),(629,1032478869355459468289835966483),(630,8302016736099391078502),(631,7647018130938571280943393435738153),(632,1008926177124515936),(633,119860593139736),(636,1108009767845380243),(638,51512290927688938728386912515430735925),(642,9298230997419579539653),(645,8458079279276121550873565743300653),(647,108203214755541699263078479),(648,14093884498194371059791),(651,886400735498763035597200941135),(652,7424248318090267637324368723689510),(655,8043744301370278731862),(658,262463237855265752723526688774),(664,115758484614792717451845673),(665,8781663607213365256334),(668,8377402724799867251619418779992086),(669,59489443499396471053103704625692139552),(674,1013429776952729733),(676,13154820243),(679,2150128559605231334346751075393563),(682,140202833338513),(685,140203303493808),(689,262472003489930288054682533909),(695,139102582915100),(701,84628312646228808489402376),(706,1040449724644516002),(708,122060220711062),(711,1148544912331382946),(718,13909340484167639949353),(721,32702281216349055355279171538537095610681709109254),(723,123709756670112),(725,347124904149781452896249896242654462771345),(727,628947897159989211547749826710),(728,9076816020391130185906),(741,68176163602456),(748,122408425186410819356295234),(749,869296445055221784),(751,8783169758512061568340150718996521),(752,127008023117960),(760,1008911878305341565),(762,9150598493085333971064),(776,9298023796647515365416),(777,7896071240446439505981),(778,9408884439714182652111),(784,140204712763580),(785,316950433453500777974970163220),(789,9408879935012090527912),(790,15436906723),(793,316950433490412280520898748441),(798,16979599447),(799,1112492474403037317),(801,7708107969703015867665382482886701),(802,5829873724570430832665),(805,8486529194685113376822),(809,108202919607636518030991401),(810,16711688361),(811,11437373174605322534943),(812,8523364137141049639047),(813,631425288912419899384035377314),(814,1071984270166769830),(815,981893583572369541),(816,13208364209366676987945),(823,38690312250158638896160815),(824,122060220588179),(825,11363649242107862130708),(826,49185776757595423351162303276212625433),(827,115462479855749),(828,15504023716),(829,11437445230550093045801),(832,631423777755145376151845019810),(833,69822255277290414245298200),(834,136901614182452),(837,1139536614974103716),(839,14020097521895774527517),(840,824258248953725061),(845,314474553374993096960435986461),(848,3456780220052196516919280683034774613589639172),(850,569519520464782982939780833430),(851,440756830163169145189180882972),(852,1148544913673478303),(853,940873120095352198417305051181),(857,1639370194458083372),(858,1121520013615890558),(865,1135037413527748780),(869,860288145685758111),(870,1648386740299874350),(880,1144045712428351662),(883,115457138711704186097508407),(884,9408947491206262562978),(886,14093884498194371297374),(888,140202431144086),(893,1044949476652384391),(895,11806488233050628382752),(896,2596462902611752244225042985443366),(898,8523224525002509721750),(901,102266460979345),(905,115461233888888550155075646),(915,138553498501241),(934,2596405940442917323033768846565384),(935,1144031961552986137),(948,136905708314808),(949,123153423269975),(955,963856087936049173),(956,115457138711701986202050622),(958,1148553159608090783),(964,7932928714644005372054),(965,1144052860663316666),(967,2576153248049226785699225850290196),(968,106115288719412),(972,1711438235534458940),(974,7932987261437885997188),(984,14093889002892771967038),(985,9150553435095270621214),(991,140203706269886),(992,115457138711705833821421599),(1004,1751936540138848260),(1005,11437553313091718209561),(1006,1769950938648330244),(1007,1787965337157812228),(1008,123709488029855),(1009,1751958533056086060),(1010,1823994134176776196),(1011,1842008532686258180),(1012,74356022284786947610296468),(1013,126035239624321690231021588),(1014,103670111970446155260026902),(1015,3514653),(1016,3547445),(1017,9298230997419579277484),(1018,1769972931565568044),(1019,9408852909568183222358),(1022,3318029),(1024,287228385538451353318900047892),(1025,178125984538633),(1026,136354073288824),(1027,3481873),(1028,3547409),(1029,38388006895662307666550809),(1030,93091014645392451370721300),(1033,136904566964277),(1034,3514649),(1035,3547417),(1037,17614319630945720700304928369056727044),(1038,3318043),(1039,3416349),(1041,262470492037476332793191841836),(1042,3547421),(1043,3383583),(1044,3514655),(1045,3547423),(1046,8818115693113439486014),(1047,93695551328666361425813529),(1048,3252517),(1050,3252519),(1051,11363649248705133256724),(1054,138554371768492),(1055,3481897),(1056,3547433),(1057,120409678053511),(1058,316951035850177090650483589142),(1059,1783483730447679532),(1061,1819512527466643500),(1062,1842030525603495980),(1063,14942340130748496445506),(1064,1787978535861379090),(1069,140202162446495),(1070,3449141),(1073,127008694198468),(1074,11363739315200122454036),(1076,127008023117957),(1079,3547447),(1080,15385147559110341443610),(1082,9408974512256620175567),(1083,127007553274052),(1086,2150190453584401461496005454520324),(1087,16712007863),(1088,3547457),(1089,3187015),(1090,7748454942595938259461342417895486),(1091,14020097521897922011165),(1092,3252549),(1093,1013428127350186146),(1095,626473526762809314453939830934),(1097,3252551),(1098,3318087),(1100,1144037465621381278),(1101,126035018231867610875183154),(1102,14610298737421724516418),(1103,138546787590241),(1104,34894779011852227190011069044398328064087014342687),(1106,32039854998555396720312336),(1107,124826313813702166018711574),(1108,3318105),(1110,2810177),(1112,135255031472335),(1113,140204511649982),(1114,3514711),(1115,38690090808141321588875284),(1118,9371990951015598104741),(1119,93696104915636158239940630),(1120,756685010740740136),(1121,1026900988382969956),(1122,981897982156210240),(1123,1134987379439861884),(1124,9408947493956987871391),(1126,1143994578694602878),(1127,14905469169393964777511),(1129,3514721),(1130,963850593599782998),(1133,3416421),(1134,309521885896220999687650746397),(1135,3481957),(1136,2924825),(1137,38388007003783337568206952),(1138,11474451341128017805416),(1140,3449191),(1141,3481959),(1144,1711437685778751596),(1145,819735405523927094),(1147,1035908187637710950),(1149,11400659863432440848444),(1150,80273342496792),(1151,4095636594410358423596),(1152,1008886589873487968),(1153,124826092412252981700476978),(1154,1144037465621373086),(1156,14093884498192089227295),(1157,38388006850631808615440409),(1160,702630265440608280),(1161,11400659863432776392757),(1165,4422080338314117699579800034803847),(1166,63477086921929593147719996805176737822),(1168,1126035161940942995),(1169,2596448046424512667958534423838752),(1171,15790989456571183308820),(1173,38388006850631809420746777),(1177,896315842521899142),(1180,5756032705080064180249),(1182,37783433390982034291671069),(1183,314473344264642967556124311583),(1186,15369691343),(1187,1134992872366907445),(1190,869295344269393972),(1192,126458199482487),(1196,869298643609600052),(1199,76473782525626025237815458),(1203,127557107720365),(1209,115457138711701986000461855),(1214,2596448045819606860650316225044509),(1217,2150098845719631791801134525636612),(1221,15369773192),(1226,89464532510089730620424200),(1230,287233222680611878381157646344),(1233,1013429776751591464),(1236,792320315454780923693266034717),(1237,711649014467035166),(1242,1135012667871715449),(1246,940942028977764200924332826669),(1248,5172633490890096238072543470485671),(1249,123708883927080),(1250,314474553264218049226603929629),(1252,1035953266741813289),(1254,68915560935102388437680265),(1255,9408695262138332397718),(1256,1117012568181407864),(1257,9150242661430939549736),(1259,1108003719121903763),(1261,855785096552194183),(1262,1035953269560516713),(1263,13134545706772720951337),(1265,14942159953224739758086),(1266,62644575387427987778925042810472538132),(1267,1112492474403037348),(1268,819750800968704151),(1270,11363649242107862032389),(1272,89464348038143194538647559),(1274,99515802632216),(1284,139103590449316),(1289,1044949475913965701),(1290,96718788498638893922623505),(1292,4990039797373985016373743017279638),(1293,1148544912532709545),(1294,1013428127551463569),(1295,2596462902611457096324811636269097),(1296,314474553374930017424165298198),(1297,4686036011203080757308),(1298,136354543026296),(1299,51177732271744540592822693277680771078),(1300,17114800297),(1302,1004416529646256264),(1303,574474000446768720772995268740),(1309,1035923583082487951),(1314,38388007003766291043885087),(1320,1107989974287311011),(1325,1148541615004549255),(1327,292184982837694851586086641686),(1328,16711868585),(1329,139104932593728),(1330,17114521807),(1331,828761848245551251),(1332,316951037510577737357691641897),(1333,96718751605150746973282329),(1334,2596448046424512667958534558154784),(1336,1116972980930379896),(1338,123708347064456),(1340,1148547662855143593),(1352,11363433064927097757716),(1357,7748648030109607269857580032450582),(1358,1148555358832697527),(1362,2596462902913688551228471345864751),(1363,1062977069368598727),(1368,140204712845519),(1370,4523294292652238978202860016558118),(1376,96718788228420168440864797),(1377,9076653869361651949718),(1378,6936804533563372576901),(1379,115457138711705835902058558),(1380,115457138711705834291126303),(1381,6383316631413488566420),(1382,1148536116574019782),(1383,2804215876716876439558),(1384,3383607),(1385,14093884498192760234015),(1386,3416445),(1387,14056995498251604590624),(1388,1144014365272825887),(1389,140203706269907),(1391,11437512784544503603222),(1392,257522057164172478927826354196),(1393,1148539965200285846),(1394,3383679),(1395,314474553190431069083676409911),(1396,6936791021115222950025),(1397,123709488226454),(1398,115457101795697489711996990),(1399,14094073989),(1400,14094344325),(1401,11363757328498918924313),(1402,107603142224867123278454820),(1403,11363568183911840456729),(1404,84625951183758698876117000),(1405,4686036011203483729982),(1406,9150310206077084893214),(1407,3121473),(1408,2039992),(1409,96718788228420167501291537),(1410,38388006895676051696123935),(1412,124826313813717561127739447),(1413,9408879931163128643743),(1414,10330793692020162609172),(1415,9408965512753074151583),(1416,2548021),(1417,16711614633),(1418,15503843504),(1419,15503843377),(1420,833201119059836952),(1421,2596462902913688551228468728619046),(1422,160950945671151468505186172948),(1423,7932969247590541836447),(1424,127008023134358),(1425,475424894619898524779206213655),(1426,833265441161150488),(1428,7121271971551219277981),(1429,96718788498638894392385553),(1430,16711606441),(1431,16711590057),(1432,8560320673483221794948),(1433,8486529217774857560160),(1435,38388006751549868503990294),(1436,1112492474403037332),(1437,869296994543542434),(1438,38690090871218107872747588),(1439,8486515701483451195561),(1440,810733703222796349),(1441,16711868600),(1442,1148538315932745878),(1443,16711614647),(1444,846777897163399315),(1445,103366442524819),(1447,968383332164452484),(1448,631407152995754114171500994708),(1449,138553766912117),(1451,4361173682034490242070852326752391),(1452,139654620700759),(1453,127557107761288),(1454,105015844151461),(1455,3416373),(1456,1108003719927292039),(1457,8781695141206178586793),(1459,1148522920622260386),(1460,846777897163571333),(1461,17114800360),(1462,16980418708),(1464,3449209),(1466,2150190453584585897409895756611588),(1467,1148557008100319422),(1468,3383655),(1470,17114800312),(1472,1144045712428294318),(1473,9298230997419579539660),(1475,36572293687334791498874900),(1476,93696437024583479221018649),(1477,968375085894385718),(1478,869295894495019144),(1479,316951036920110767672687640608),(1480,3121461),(1481,14056941434712359321620),(1482,38690238463154855931519001),(1484,11400664367032471289916),(1485,316950433490448312066696839188),(1487,3121463),(1488,1121498015665127448),(1489,11437553318590417354790),(1490,77078097870501145153880262),(1491,117659958976631),(1493,3914978002217119378890358059499653),(1494,9076622340864584368191),(1495,127558718603428),(1497,15570935944),(1498,51512757381011095783039947850805223449),(1499,67102393444996744342650904),(1500,86867928686625),(1501,10921215642752396894246),(1502,11806488217657465503775),(1503,1148557009711120606),(1504,16980230240),(1505,14020592919508079820916),(1506,1139514621721690274),(1507,15385161086953734438972),(1508,11363716799950899028004),(1509,136353804632183),(1510,96718788507646094117044256),(1511,2596398512802681696328759917150228),(1512,11437553318590417379366),(1514,89464348029142593159110694),(1515,846777347407683732),(1516,8301967182756440096913),(1519,38388006895662307465281567),(1521,117655865139286),(1523,2596435651003860257737006890876948),(1524,8781695134059420057773),(1525,1139516821281816738),(1526,8781663611061588770958),(1527,2596457951153752788629761435336736),(1529,77078097798411661318832287),(1530,4503148070659668846165739286274198),(1531,272377942209160293484603891737),(1532,114852675792889672658165829),(1533,846777897297813668),(1534,8449437548707872874653),(1535,122060220211335),(1536,16711688375),(1537,314474553374930038865783070751),(1538,9408947485157539201183),(1539,828761849185280148),(1540,1121499673590669476),(1541,1121500773102297238),(1542,123159664599126),(1543,14093889002891697963059),(1544,96718788498638895331934237),(1546,1148557009710727279),(1548,38388006751549868504039456),(1549,62870636653085369849487502),(1550,126035239624313443893813289),(1551,8560158544446459527332),(1552,9408947485158948569250),(1553,623979815286658158755778363540),(1554,2596435651003860257737006890909728),(1555,135254830145686),(1556,139103254085660),(1557,139653077254172),(1558,14430011540),(1559,96718788498638894392385561),(1560,9224480046622352752787),(1561,314470321470415540720478142508),(1562,130857454641328),(1564,15369609392),(1565,7674633752569565028488),(1566,9298194966416557285481),(1568,72241914774010535626440844),(1570,93696104744499372198453273),(1571,117658348609669),(1572,107901352330105554903859260),(1573,1040455223410835663),(1575,38690238368585860491059232),(1576,118210789040275),(1577,9150553435095270719608),(1578,1108013067185807526),(1579,711647910324084761),(1580,138003139313814),(1582,1144034165945630846),(1583,127558449922184),(1584,114362498031749),(1585,102265051635858),(1586,115457138711705833821364255),(1588,2576128491667288936085707345477676),(1590,6789217068525882196125),(1591,123709957988512),(1592,1013428127618572447),(1593,123709488226464),(1594,71937838568131166416920721),(1595,108206203191132585085149222),(1597,846777897163235461),(1598,105014636109975),(1599,1148544913673560226),(1600,106115355779234),(1601,125733008178428534619750462),(1602,14905446628855839596585),(1603,140204511650014),(1604,130857253478576),(1605,32038895664264827462058000),(1606,342311506240749574),(1608,3456759802610970293228846808983953707041439748),(1609,1148544911525945506),(1610,11437553313092724842521),(1612,8523395679379462021252),(1613,981902929958592674),(1614,1135012671898640540),(1615,8449437547608159715461),(1617,1008926177124458592),(1618,8523251547150365401238),(1619,76775866172376166591283348),(1620,93997782959210404992327709),(1621,2576128490155799620174094440783916),(1622,14020097521899197177916),(1623,1148524020133961878),(1624,869283245211238424),(1626,963862685743906841),(1627,127008694124680),(1628,6494006103054195196039),(1630,1148553160883159219),(1631,15385161086949573173284),(1632,115457138711705835902189630),(1633,127008693616775),(1634,9297978754048064987190),(1635,1148539963052490914),(1636,9298194926832661831741),(1637,139099495989288),(1638,16712007895),(1639,136904768676024),(1640,316949224343240770597763465257),(1641,7010591510957722427527),(1642,7932901679850289528979),(1643,11437512784544503373843),(1645,3651220003732954158389372244975645),(1646,38388006981236198614687776),(1647,869298094457921700),(1648,981897982156128310),(1649,1026918033095172228),(1650,1135026966690889852),(1652,886400735277397602011667947561),(1653,1148541613997547665),(1654,936862535100989575),(1655,13208332683068297371689),(1656,140202162667727),(1657,9150589481488032718968),(1658,9335169512214403211384),(1659,14020097521899197177909),(1663,1148544911861424294),(1664,15369609380),(1667,125907236135081),(1668,93696104730988573316341785),(1669,122060220391559),(1670,981897982156013608),(1671,115758115495227372037423126),(1672,1148545463832289456),(1673,14429888645),(1674,9408965508355497582782),(1675,9150553421901131186296),(1676,115457138711704186634248239),(1677,129756332163183),(1678,74960485212607560323203220),(1679,9076766473646994022559),(1680,136900539498520),(1681,127008492937426),(1682,628947897160025245293376422038),(1683,1876131),(1684,869298094457921684),(1685,1139516820946182196),(1687,107598678076772488547999780),(1688,93696436957029484206481433),(1689,1396146124343336982),(1691,136892821864472),(1692,1040435979809628329),(1696,11437841578103627202598),(1697,1148545463832150192),(1698,107598678076773038438522948),(1700,140203236532443),(1701,140203236507838),(1703,108203214755541699463929863),(1704,7261909810680282510471119617310798),(1705,101167217795220),(1706,108312969494662),(1707,107598678058758090038738980),(1708,129757473013929),(1709,1148555359436914878),(1710,89464348029139843910148101),(1711,101166412513425),(1713,10367538570177045381128),(1715,96718788228421267012952081),(1716,945824880326280696910983061566),(1717,115457138711701987074228283),(1718,93696104699460626340372505),(1719,9298167939327006572692),(1720,102266461036706),(1721,74961333834901890245099640),(1722,7637744768021773295756),(1723,981897982155915292),(1724,815233455163146264),(1725,130856984641705),(1726,869299743725289634),(1727,1040432131384615062),(1729,981902380337037398),(1732,1116998267214233625),(1735,74961592138865116760277112),(1736,118211594346631),(1737,99515802632220),(1738,13758939272),(1739,1148554258850832504),(1740,1062963875161890992),(1741,8264965591174996852832),(1742,97021019962581091720347710),(1743,6789226074075533926550),(1744,114361021358189),(1745,108202698242201285109932073),(1746,4624854909797813294788254985568404),(1747,8301823051074750234764),(1748,1108003719927685279),(1750,136904566931604),(1751,127557309087877),(1752,4259616578595100572799207846935554309153456159),(1753,38388006751549868504162336),(1754,936857587298787463),(1755,2040054),(1756,2040023),(1759,8560271147081996943384),(1760,115457138711705835902189662),(1763,1148555360443285679),(1764,7674633752569565028492),(1765,860288146021327007),(1766,16711606453),(1767,119688342092259209330933804),(1768,140202431144134),(1770,114852675792889672121196597),(1773,106390194929471083088445457),(1774,123708950970527),(1775,1035950524204638342),(1776,14020376746725966037108),(1777,881482829618542753614930550825),(1778,9150409306713055330424),(1779,16711983288),(1780,881448370804924729788666880045),(1781,68915560935102388437680260),(1782,609124836751527081486377599138),(1783,2040019),(1784,129757876101284),(1785,115457138711705834291388478),(1786,135254360244374),(1788,869299194305118383),(1789,1035925232349929606),(1791,129757943177392),(1792,2596462902913688546723769589620777),(1793,8449437547608159789189),(1794,1062963875161702575),(1795,1035937327917416615),(1796,15101313184),(1797,15348222528170928521238),(1800,314474552489265612859512143894),(1801,7268863942938726662278),(1802,140202632265903),(1805,135255434215631),(1806,115457138711701987074228275),(1807,7121258459653295325332),(1808,140202833731774),(1809,70126147096801536703266948),(1810,4706091014078297540169694620868744),(1811,9408956494009484279928),(1812,14020097521899197177885),(1813,38388006751547119590703133),(1814,1040449725516660871),(1815,15348267596607023644776),(1816,7932955736241568268438),(1817,108205022599511867673821254),(1818,15369650324),(1819,1071986467646464175),(1820,8560325195776425787526),(1821,1112516666678870180),(1822,1108009217821393103),(1824,1607818055877165076),(1825,1108003719927685270),(1826,2089209),(1827,2474746160557239841457292339200020),(1828,549710363957796167558068674705),(1829,93696104730988573517668377),(1830,2040039),(1831,129757943013552),(1832,2596440602764017399259205999001622),(1835,14093884498192558989367),(1836,93998705413544518783713342),(1837,126456051982423),(1841,1108007568553951367),(1843,999917328669073543),(1844,96718788372538105295929375),(1846,2393557084698662332589892580884502),(1850,15033376855),(1851,11363757332347545362452),(1852,93091568047714663261249556),(1853,15369691284),(1854,15503843494),(1856,96718788228421268288020505),(1857,123709487833223),(1858,93091900341310668878880793),(1861,96718788228420168440864793),(1862,15503909014),(1864,1139536612759666850),(1865,16979533911),(1866,8818588628804915822788),(1868,8412724196295184293984),(1869,1026913082138239000),(1870,96718788228421267012968465),(1872,59488916131983744046680402108340305926),(1873,1396180210076278806),(1874,119860593524760),(1875,99516138307731),(1876,981889732597473426),(1879,15385161086949103386669),(1880,136904097587350),(1882,1062977069368598703),(1883,100617462030469),(1884,21270224085808818997929907575645798420),(1885,8264843959344669401113),(1888,21270183533376267524117599657289572381),(1890,2039991),(1891,6490928195455880534204174505009200),(1892,1144050657679908961),(1893,1029997548557217048855180664870),(1894,846786653983331404975054176263),(1895,85768417058849),(1896,13208945173718607781929),(1897,1117019159478968419),(1898,1035953269896061033),(1899,8486511172590022500448),(1900,1035920281392979992),(1902,1035953266741813272),(1903,65894058146376852752597022),(1904,124809201172684),(1905,16980435031),(1906,136347495702615),(1908,1107986675685154966),(1909,16978771992),(1910,1117015860943970329),(1911,67103020796430335752716433),(1913,92367097618472),(1914,139104864624664),(1915,11363649245956488470569),(1916,11363716799951167463444),(1917,123153423196184),(1919,62870046294216368882516103),(1920,1062972121566273712),(1922,105561237151808),(1923,136354475016279),(1924,127557241979016),(1926,100063679012918),(1928,810733704968315012),(1929,40878304570894211339735576678628859967),(1930,6004321182859828938082193601011748),(1931,67103020796430335752749201),(1932,93696436884977388666396697),(1933,127557309071495),(1935,14631444613),(1936,8560226106688281059493),(1937,2596435660675377504125681800609821),(1938,32038674262801896899411984),(1940,9371765736939972976680),(1941,1148541614467727558),(1943,9150611998933997396054),(1946,13758783636),(1949,4685909879623765975069),(1950,4686035998006323879967),(1954,262469283111634195767028449286),(1955,15100829820),(1956,89618855747705),(1957,2150170653798176453410861072367660),(1959,10330856742414945779720),(1960,15101182115),(1961,7932969247040450379935),(1962,9408839394919600980130),(1963,2596457949942945193948532864974870),(1966,38388006850631808615440401),(1967,9408974489714014150812),(1968,1148524020133961863),(1971,1108005919286091926),(1972,1044954973471834245),(1974,1144041864137384101),(1975,74357129229057802710229175),(1976,127557107581101),(1977,138553499181212),(1978,131406069620886),(1980,13825712261),(1982,136904567292102),(1983,21270224098195474827458447551658123296),(1984,968375087236694163),(1985,14130777965446639697951),(1986,38388006981236198614499359),(1987,38388006981236196735442973),(1988,38388006850631808145678353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6e1cd810514cd 0x4440908eb11511 0x1e062e181ee8db3 0x5444088b5f1cee) (w 0x266c1e680f90db2 0x53c1cd803b0b8a 0x1fc4a988cd039e 0x1ad40348085010e)) (q (w 0x295c17882850c32 0x29021cdca290caa 0xe6e514839b165a 0x1ad620587c91ead) (w 0x2cdc36cc1c71271 0xccc2058be68f07 0x31a4362891c8f2b 0x1fd40488d7b10e6))) (q (q (w 0xab40bc894105fe 0x12dc07c81df185e 0x2694440882515ca 0x247c51c8a31130a) (w 0x103c20882511252 0x7e4210879719ba 0xf9c3e48b41015a 0x1ccc0d785530ee6)) (q (w 0x2a9c53a41f98076 0x5443cd80690d5a 0x21843f888151252 0xccc1ed80f915e6) (w 0x28ac4c38b23118a 0x1cdc39981f9148e 0x6bc2e285b50076 0x154c59787670b82)))) (q (q (q (w 0x1d843b98e091626 0xe6c178865504ba 0xa1434c8ccd165a 0x187a0fcc6190f02) (w 0x3c8468042518382 0xb2142c54b0926 0xfac01d42ad8e16 0xe661cc803a85e3)) (q (w 0x1e2a1cdc54707c5 0x1d4445843b38766 0x2b342948bbe87c7 0x25721f5c7570c12) (w 0xc5c50586558b32 0x1bd43b88bc28d33 0x2da401d47518f72 0x1e7e3078eee8f03))) (q (q (w 0x270a3d4c71f0ae5 0x27fa424c7571162 0x28044ae88490b2e 0xc5c5058a0f0d32) (w 0x212677989fe8d33 0x63a439c3171416 0x14cc2a7882b014a 0x1b2435786b11232)) (q (w 0x2bec47187650d8a 0x28145068b530f8a 0x251413185c31406 0x107439c8a0713f6) (w 0x1a642a98c711342 0xc5c505806513ee 0x4440d785f70a1a 0x31cc0f3898115d6))))) (q (q (q (q (w 0x222052c8731386 0x19946d784d117fe 0x28742fb84a9014a 0x2962a988731386) (w 0x63e4a282631da9 0x29432ac6551401 0x1062439c3171416 0x2c9401d44198cfa)) (q (w 0x22ae07c86229147 0x22be7258b111d09 0x3442458c1310b11 0x391450748e38cfa) (w 0x42e085803a920f 0x203c37a8ae50e25 0x27e43e489068e27 0x27fc18b863d141a))) (q (q (w 0x171c686491d9b72 0x283450785b71562 0x247450587d30f9a 0x16dc05289f88b6f) (w 0x16de34c89f8814b 0x27fa2e3c7d30f8a 0x171c506863d014a 0x16da052c91d1416)) (q (w 0x29450087d70f96 0x1b5c71b87ba8b6f 0x18f46dc89fe8b8f 0x283234cc5b71416) (w 0xc5c4fc86990faa 0x29450085b71416 0x1a663068c04814b 0x45a3ddc7330fd5)))) (q (q (q (w 0x44409089f70ea6 0x36e465a4117862e 0x302c01d47eb92ba 0xd061a0803a923b) (w 0x24f40e6870d17cd 0x282a496c733079a 0x1df249cc5971b6e 0xf5446249538882)) (q (w 0xea462cd7719ca 0x87c01d43f587ea 0x84e109803a843f 0xea1acc3590075) (w 0xe1c01d435d86ba 0x2626561803a870f 0xea1adc35b0075 0xfa401d438f871e))) (q (q (w 0xd7e1af803a87d3 0xea1b0c3610075 0xd1c08749fd958a 0x41e083803a821f) (w 0xea080c1010075 0x43401d4105820a 0xd5e1ab803a821b 0xea1cbc3970075)) (q (w 0x2ba401d42198432 0xe361c6803a9407 0xea19ec33d0075 0x88c01d433f867e) (w 0xe7e1a3839e8447 0x8921d0c3470741 0x2fec01d4225868e 0x285e604803a9423)))))) (q (q (q (q (q (w 0xea1f2c3e50075 0x32bc01d437986f2 0x299e63d803a9453 0xea539cc070075) (w 0x2f1401d4a839846 0xbce179803a954f 0xff2559cc9f0075 0x58401d43fd868e)) (q (w 0x27364e6803a82c3 0xea08ac1150075 0x347401d4ab999be 0x2b16694803a9587) (w 0xea123c2470075 0x31b401d4acd95e2 0x2ba66c9803a95bb 0xea0e8c1d10075))) (q (q (w 0x1401d4af19b4a 0xfde1fb803a800b 0xea583cbfd0075 0x380c01d4b259c26) (w 0x2cbe753803a964f 0xea59ac3471c45 0x10ec01d4b419a26 0x2d365eb803a8877)) (q (w 0xea499c9330075 0x279c01d4b559d6e 0x18fe31f803a93cf 0xea151c2a30075) (w 0x329c01d488f911e 0x176e2ed803a96cb 0xea5b4cca50075 0x35e401d4445888a)))) (q (q (q (w 0x2dce6bf803a96df 0xea1ddc3bb0075 0x86c01d4b499692 0x2d465a8803a8437) (w 0xea59ccb390075 0x126c01d4b7b9aa6 0x2dfe69c803a8937 0xea0a1c1430075)) (q (w 0x373401d4b859c3e 0x2e761a38f10972f 0xea5d4cdeb0075 0x152401d4bb1983e) (w 0x2d2e5a5803a8a93 0xea5dfcf610075 0x1fa401d425384a6 0xfe01f803a8fd3))) (q (q (w 0xea421c3471085 0xd1c22c49f593ea 0x2f0e1a38cda88b3 0xea5e2cded0075) (w 0xd1c13a47898f12 0x1a46348803a84eb 0xea23cc4790075 0x3c401d4495892a)) (q (w 0xd1e1a38b3081e3 0xea011c0230075 0x45c01d45ab8b56 0x45e3158a7e8077) (w 0xc22315c7731729 0x270432e4b318b82 0x1b6c5b1871d0e46 0x197625a86090c2a))))) (q (q (q (q (w 0x270600a800f1dbd 0x1e6c10183bd06bd 0x2d465a88b7e8f37 0xbf21fcc70307f1) (w 0x110c1f242fd8786 0x2a403c45ab8b56 0x5440ca83d70086 0x18aa021c9ed069e)) (q (w 0x221a5b1c7c70666 0x306256bc7c715ae 0x12645094b95846a 0x2774248888a9427) (w 0x262c2518c5f09a2 0x37d2251c5530cca 0x107457d488b9b6a 0x1a7443786a097a7))) (q (q (w 0x1d9459e83c71232 0x834107872f116e 0xccc314866715c2 0x1a41e58e848d3b) (w 0x16dc3e28a751336 0x119c31381af0d3a 0x1f144728c948b6f 0x16dc07c899b12f6)) (q (w 0x1e5a2dbc6670e5e 0x1f143b98adf173e 0x25544bc841d07b6 0x16de39785b712ae) (w 0x283440a8b0d14e9 0x6c423380f910da 0x2afc4bb8999192a 0x22ba2dbc5b71372)))) (q (q (q (w 0x26444b68aa1083a 0x16de2db8aa31362 0x1a763b287bb121d 0x1f14472c0f907b6) (w 0x192c4c28961147e 0xf9c39785b71482 0x32545888af28b6f 0x26dc55d8ae18666)) (q (w 0x25d451e8997157a 0x129c6d145b78b6e 0x1994441806f161b 0x29d426888b91416) (w 0x18640a880690b36 0x21b440a886b11d6 0x1ed4174854e9107 0x1abc2b18e6d032a))) (q (q (w 0xba620e87730d62 0x236c398879b0c75 0xba444d456395aa 0x2282174c7310ee6) (w 0x2e14505463b8ee6 0x1e9c411866105aa 0x28744a780a90bce 0xce431d87c914a6)) (q (w 0x24d444180f705d2 0x21b443788eb1052 0x14f4286857510d6 0x18a45578aeb0222) (w 0x1abc358841d0362 0x208c2f3887085ab 0x1c4419c82390a9e 0x1abc16a83690fb6))))))) (q (q (q (q (q (q (w 0x14341f385630d62 0x15cc24685b70762 0x312c0888e3d0e6e 0x326c29e85f70aca) (w 0x265c4ba8aaf01ba 0x39ec54f86290b8a 0x170c55d877301ce 0x2bac09889b7083a)) (q (w 0xf8c51e8a65157a 0x170412f85b50032 0x1f7445d42d5802e 0x1a40a8859b01ee) (w 0x20bc11d8a0b14ea 0xb5443388110fb6 0x326c06e85750c32 0x265c0d8811107ce))) (q (q (w 0x26dc20e89750b8a 0x299455e8aeb0262 0x16d400c83e3147a 0x3de00b85c104be) (w 0x258a16ac3291ab1 0xba676e89771446 0x10ac16a81eb0c4d 0xec453a80871406)) (q (w 0x1cdc2b9848d0b6e 0x312c08881311c7a 0x299429e85f70aca 0x171406e8c9b07c6) (w 0x6457580e71cf6 0x170400b825f0b6a 0x1d44ce454f8b86 0x28844d889571276)))) (q (q (q (w 0x11a424a8203029e 0x287401182350c4e 0x91c0c783a310e6 0x15cc24685b70a9e) (w 0x4440988e3d0e6e 0x14f42fb85651896 0x97c64d83e314ca 0x2d4c2e280dd002e)) (q (w 0x2bac0738e7b01ee 0x170c2e085b50032 0x80c1148764848f 0x2ea2114c48d092a) (w 0x11a6313846905aa 0x28ac4408ad908ad 0x10ac3cb84691252 0x1dcc0d88229077a))) (q (q (w 0x25844d28a3f0f8a 0x290451a864b130a 0x16dc07b8b53048e 0x37400585c50b86) (w 0x14f453283e304be 0x4c408883b11896 0x123473d8e3d0e6e 0x5c64d85f70ae6)) (q (w 0x16d400c8aeb01ce 0x293207bc5650b82 0xef42158b3708d2 0x332466e42299556) (w 0xb2c68d42479556 0x63c1138ce315f6 0x12541238a4d072e 0x10744578229164a))))) (q (q (q (q (w 0x26cc4b787310362 0x2aa45568a99146e 0x170c07b8aab1326 0x97c008800b0b8a) (w 0x312c29e8a6507c6 0x1cdc09881110762 0x17dc2b98e7b1c7a 0x2bac07380171936)) (q (w 0x15942e085b50032 0x132c5ff824e8017 0x2f4c4d840f78ae2 0x1074416418f9542) (w 0x1744d984a30a66 0x126447b8e8300ae 0x28dc4f080f70ae6 0x170c5558aa9155a))) (q (q (w 0x29946dc85530016 0x12a42fb8c4b15d6 0x8a62b28e3d0ebe 0x10743b2859d1341) (w 0x26d2123cafb0f8a 0x10742338a690046 0x63c12389b9141a 0x3d14668402396a6)) (q (w 0x1f1446e8417083e 0x27dc314877315f6 0x28d44c289a5147e 0x8e5a98023047e) (w 0xd7c0c7c4690745 0x53c50784671752 0x93e2a98a411546 0x26dc505841d17ed)))) (q (q (q (w 0x93c0118a3d153e 0x25dc5a982468047 0x25d44b6896112f2 0x14cc33286e30046) (w 0x17407b8a7509a2 0x4c004804100ae 0x17142e18575027a 0x14346dc85530016)) (q (w 0x2bac088894514ca 0x1cdc38d84a90bee 0x8a42b28e3d0ebe 0xd7c361818e8047) (w 0x23f4233829b16f6 0x355446084851186 0x132c53a84990ae2 0x63e2a985c10b86))) (q (q (w 0x22450f8a1d1395 0x91e0068f49137e 0x159407b8aef09c5 0xb544e540f78952) (w 0x63c57d82470816 0x12a457581111b72 0x8a471e875f0e36 0x170c14d86c313de)) (q (w 0x3a0c07b89dd0b82 0x2c2a985f70046 0x27ac4a285651896 0x3a0c07b89c713e6) (w 0x36e42a9800b0046 0x38f43af85f714ca 0x6646ee40238aca 0x1b145f6805d027a)))))) (q (q (q (q (q (w 0x17dc575800b0046 0x159471e875f0952 0x8d43ed89c08047 0x2f46708c711d4a) (w 0x21bc56a8797118a 0x270c3b28919121e 0x199434b87730f8a 0x1cac79584c918ba)) (q (w 0x339439d8487090a 0x13b400a8f51001e 0x154c6dc8023144a 0x16d42e085c50016) (w 0x299a005c5650b86 0x1b2c7128a2f03fa 0x2dcc5bf812f026a 0x31a2011c24b071a))) (q (q (w 0x1763b98ac70c86 0x1ee205ec2b31bd1 0x3de3ab87850c06 0x33720c7c3a50b0d) (w 0x232c2f74199877a 0x240c3d785a110a2 0x2c51841fd95ca 0x81610289948453)) (q (w 0x124c35c86890c81 0xccc1e68e50848f 0xe41658224849f 0x1c6471d86410ae6) (w 0x15bc543425f8e2e 0x3df214dc3cf079a 0x141c00a853f095a 0x159c111864111aa)))) (q (q (q (w 0x1a3471a8dad0e46 0x1d9a111c4970a92 0x379c1ab82b39c76 0x88e24b868d0446) (w 0xace24b868d0565 0x133c42184ff0a3d 0x39341408e3909a6 0xacc24b88130eda)) (q (w 0x6dc58242238446 0xb563448f688567 0xe9611a840b1635 0x3cba1d8c3171509) (w 0x27fc3b0866b022e 0x11c410982b8822f 0xca41cb89591762 0x355c07980b887c7))) (q (q (w 0x199c396863710ca 0x71404a40b98c52 0x143c28d80cb0192 0x225c1868d5109aa) (w 0x1f7c3f388570ff6 0x252446a80dd0fca 0x1a4042808700fe 0x80c106820f051a)) (q (w 0x8ec34b83e30172 0x7cc218822d0472 0x1fc440488db16f2 0x1d9448c890f121a) (w 0x275439686670c52 0x28c45d3822114b2 0x291c194825d12d2 0x1b3c53f86d70d8a))))) (q (q (q (q (w 0x125c59f8a7a812b 0x25453e89690b32 0x29ea04aca470d9e 0x2544b485991af6) (w 0x1efa04aca470652 0x24644378bb51662 0x29ec53e8a7f065e 0x19942cc86890cfa)) (q (w 0x28c45d382210dee 0x29ea064c9ff12d2 0xc364b485990aa6 0x29f454382ef14f5) (w 0x1d94197872b0b32 0x29fc33a883f122a 0x275418c8c93022e 0x27fc5188ba70442))) (q (q (w 0x29f41778a868633 0x8843b2832f0e56 0x29f461c830885df 0x2de45da86610fee) (w 0xbbc48c890d10de 0x1b1436b8a7f022e 0xc3453d80c918fe 0x28c45d389d50b32)) (q (w 0x2544b4831913fe 0x1946064095948e 0x291c1d88095148e 0x3260f08142812b) (w 0x1eea08bc4ff0ba9 0x1504676414387b6 0xc263ea892c85df 0x175477086b70939)))) (q (q (q (w 0xec63b58a7a8633 0x165454243a7874e 0xe9c1f1c9751526 0x1a245d782811626) (w 0x2b9c14a44178aa6 0xc5c7228d2112c6 0x25d44aa873307b6 0x2a12234c59512ee)) (q (w 0x337451942238446 0xf6c0e28a49152e 0xc5c7228b2d0e66 0x2a544c7894b12d6) (w 0x1a2411184691526 0x28ca234c5570aa6 0xe9c2344493953a 0x2e742c484170e2e))) (q (q (w 0x16ec71a802f0112 0x14fc18c85670b52 0x132427f85530aae 0xe9e3448497099e) (w 0x1664152833312c1 0x16644aa42a58f96 0x53c44f82a5082f 0x43c5ce86f10ce2)) (q (w 0x175401c8be30b52 0x91c71a82030d6e 0x1c5c38c8e3b0c82 0xa9630c8689092e) (w 0x35f410e8b9d1431 0x341c3448d270722 0x36fa10ec329092e 0xa546108c390b52)))))))) (q (q (q (q (q (q (q (w 0x39dc3f88929110e 0x349c194821d12c2 0x341c1ed80ef0d12 0x2e44432421d892e) (w 0x8440c682970f32 0x23430f85d90d66 0x215418780c70122 0x211c3fa88f51062)) (q (w 0xac41d5884b109a 0x24b40bc817705b2 0x8744b18ecf08b6 0x1fbc3b2866b1db2) (w 0x249c43d88d1121e 0x25c44b7873b0286 0x1f442cc83db12ca 0x31e077872f0c5e))) (q (q (w 0x1a242e685bb0631 0xca4112418d928a 0x340461c89670072 0x63444f42118d12) (w 0x39ec2578417018e 0x164c1528be30c32 0x170c1c540c7874e 0xa9606383b0843b)) (q (w 0xffc4c181ad1359 0x6b652c8a8108ae 0x2340d68b3f148d 0x7140a88179011e) (w 0x252423d80e901ce 0x27fc5098087090e 0x21ec48787650cd6 0x254453f88150fde)))) (q (q (q (w 0x149c29589270f76 0x2a1c6c183db10c6 0x349c3bb8221131a 0x154c3978689092e) (w 0x6b64c580690b6a 0x7a471a802f0111 0x377c59f862704ea 0x262c2a98689092e)) (q (w 0x189c06786f68763 0x8742cb81ac819f 0xe9c15285c1018e 0xbc13a8e34835b) (w 0x2eda13ac497010a 0xc1422b81b307fe 0x21c49b8b2b0396 0x1d943f7887b1db2))) (q (q (w 0x1f4c4f289270f76 0x1cf41ed83b112c6 0x143443185270a56 0x25dc4b8895501de) (w 0x39c00c896512d2 0x121c0d6847b01d2 0x262c2da85c104ea 0x125c693821d054a)) (q (w 0x31c39783a70d12 0x1dcc356863281d3 0x28cc54b86410f8a 0x309c3388ae30e2e) (w 0x2c4b58565092e 0x87613e8224835b 0x17546808c39057e 0x121c5ce81ad0b52))))) (q (q (q (q (w 0x39ec3448d2704ea 0xe9c4c7818d152a 0xa9606380e90016 0x6b673d80e70359) (w 0x28cc14983770519 0x1dcc34d86331dae 0x1b9407b8a970f8a 0x191c61386ad0dd6)) (q (w 0x6b427480391c76 0xa9426981170b52 0x263c4b58a8d0e76 0x2c257818d152a) (w 0x349c06380e91cf6 0x31e1d38689092e 0x18cc2f187b31479 0x7243e3877315ae))) (q (q (w 0x2aec5498997157a 0x1b9466680f712ea 0x191c29a8c270d5a 0xe416a84d31c76) (w 0x39ec3448497005e 0x1f1c31540e98016 0x28f45b18abc835b 0x25d455d8a93132e)) (q (w 0x2e7426b867115c6 0x39ec69380e9090e 0xdb2074c5650016 0x542152cd010406) (w 0x1f5449681898312 0x2084529881502ee 0x12dc42e821110c2 0x53c722860d136e)))) (q (q (q (w 0x39ec07781c9054a 0x1a42ea8d010406 0x6342d4811709a6 0xf6c24b86890016) (w 0x22f414282248423 0x34043448e450eda 0x265c1088a92850b 0xc414289751576)) (q (w 0x175408b8d0109a6 0x63407485a90b02 0x1a2424b800b095e 0x35ea074c0c7074e) (w 0x14a4070822504fa 0x12ec26082751ee6 0xe9c34484971c72 0x2894776418d81d2))) (q (q (w 0x25d41d3818d0956 0x63607480c7150a 0x38e4070821d0de5 0x3b8c40280390a52) (w 0x16ec5b686b70846 0xe9c3448497031a 0x63607480c7150a 0xbfc0f886811579)) (q (w 0x1bdc06780890d5a 0x14a41d88a53038e 0x2aec26082751ee6 0x191c71c8ddf0976) (w 0x63471d86791412 0x125c6938975132e 0x3a406383a70d12 0x7e412f8db6818f)))))) (q (q (q (q (q (w 0x1bba0c6c689092e 0x14a40c68f730d6e 0x393471c84bb0982 0x125c1d380e9018e) (w 0x262c2ea40c78d12 0xd1c391807f048e 0x11644218e3516da 0x1a2424b80c70012)) (q (w 0x122429f84cc818f 0x349c2b480d3166a 0x1bea074c689092e 0x29c20c6c0150a7e) (w 0xa0458081f18b32 0x13245d785570112 0x23f42458901099e 0x3a471a8103090e))) (q (q (w 0x16f40c685c51a4e 0x125c34480c70b9e 0x3a413a82d481d3 0x1a2424b80c70b7a) (w 0x63424d84e2818f 0x38d42de872301a6 0x1a24693810b0b9e 0x34e24b80c70a92)) (q (w 0x138c26485530631 0x1a24693848709ba 0x34c24b80c70a92 0x6342a58f1a81a7) (w 0x126c3918acc81d3 0x125c07480d2831b 0x34e34480c7031a 0x25d2108cefb12d1)))) (q (q (q (w 0xc3210ec2231dda 0x16d410e82239cea 0x13a438b8e631e36 0x15246938689031a) (w 0x159c24b80c70b52 0x1f1454b421d81a6 0x1f4455f4225952a 0x872112c2250f96)) (q (w 0x87634487170ece 0x91e2588bff099d 0xf8a12fcee51509 0xd5c58082470446) (w 0x16a478d821d175e 0x16d42b384e91c6a 0x31c2a4818d01a6 0x31e34484971a4e))) (q (q (w 0xbba069ceb5154d 0x358c0a8418d80fa 0x212210ec121046a 0x87c1af42238016) (w 0x10ec04b8d7484eb 0x88e111865484fb 0x39e2142c5e312e5 0x36e450542a58e5e)) (q (w 0xee44fb42d58446 0x207c3dd8177172e 0x27e44fd80a5140e 0x3b1479442ef862e) (w 0x294177887b08ae 0x1e9430c831713f2 0x27da177c2231416 0x3e401d8b970f06))))) (q (q (q (q (w 0x77c4ae82ef01de 0x150c4c08627035e 0x27e44e185c50a1a 0x282c16a89ff062e) (w 0x184201dc1830446 0x282c18b803b0b8a 0x282a01dc78d0446 0xee01d8223120e)) (q (w 0xec177c5c30165 0x1da01dc2231416 0x241c03bc9090822 0x28344c08611036a) (w 0xec4d085c30b8a 0x282c18b89f9014a 0xee16a89ff0446 0x2574182c2d51969))) (q (q (w 0x332a01dc03b1402 0x270a182c95d060a 0x154c26485050a5a 0x1c442bf84a10d26) (w 0x1fb449a886f06d2 0x2945078f291be6 0x28143a3831713f2 0x280401d85d71c9a)) (q (w 0x4841118a0b0fd6 0x257416a89ff13ee 0x268a052c305141a 0xec05285fd0be6) (w 0x88c50587eb1402 0xec3a989388077 0xb544ff82231416 0x4a201dc0c712ba)))) (q (q (q (w 0x22446a8405180a2 0x35ac3d687f50e12 0x80c6ab40a58e82 0x21e437e8b088253) (w 0x2d243c08a708447 0xcf44f58d9f07ca 0x1a4216ac38d19a6 0xb5616a8de5020e)) (q (w 0x84c47e888f1861 0x86c50887810c5a 0x12f4382895b154e 0x86e3af82f3067a) (w 0xc1625e813311f9 0x1abc02e844d1e29 0x80c01d883511e2 0xf0c1af8b4d108e))) (q (q (w 0x220419e8363077a 0x243457289191082 0x1d944878ad50d56 0x1dcc39587cd0e72) (w 0x25c44b2810b1446 0x258c129896d0c92 0xc661ea8a22861b 0xc364b1830d12aa)) (q (w 0xf541a3c5c512a9 0xc3417383f112d6 0x2464486888115ca 0x258c3e687390eca) (w 0x1a0a173c7730e56 0x1dc17f83bd1696 0x357c49b81bf1eba 0xe34125802312ae))))))) (q (q (q (q (q (q (w 0x94c17386651d36 0x8e4b187cd12b6 0x2204180844d00b9 0x2b944878ad51232) (w 0x223202ec3c3121a 0x9a4401823105fa 0x355c5fc805d04de 0xd7c5a682030076)) (q (w 0xef41ea89550216 0x1dcc19e897112ca 0x2b5446d89191082 0x3b743b282e9121e) (w 0x1f3439c80c712da 0x25bc4bb872b12c6 0x3a4c4bc89770046 0x1760638edc8047))) (q (q (w 0xe345b98b550609 0x1741298e9b00ef 0xcf403b4269867a 0x16ec64d8c5080ef) (w 0x30b40ad8499090a 0x8c4b4856512b6 0x15946c842e793ea 0xb9e011896905ce)) (q (w 0x25d2174c02f1859 0xbf62178c01006a 0x175c2f58c2712d1 0xdd44ba8e9b054e) (w 0xffc1c9839106e6 0x10b44ab842f12f2 0x1a0a182c2fd12ee 0xc3676e824b1f02)))) (q (q (q (w 0x3e0447e80851755 0x31dc4b7435792b6 0x8b41bd824b0b1a 0x15941868d9106ae) (w 0x2cec2c989690ebe 0xc144b6895b084a 0x178c563893111d2 0x10b44ab806512d6)) (q (w 0xbf44bb87c507fe 0xc1621789790e72 0x178c1828e9b054d 0xffc4ba806512d6) (w 0x10b44ab842f12f2 0xbf660082fd12ee 0xbf2182c59312e9 0x175c7b742fd818e))) (q (q (w 0xa9c1ad875f0aca 0x8c02e810b12d2 0xf541e78955067a 0x1cac1ff8797077a) (w 0x1e9417e89630fa6 0x192402e430d8ee6 0x243c56a830c86af 0x1cac32483570eca)) (q (w 0x1ce417e89630fa6 0x2b0c5dd803a861b 0x42c68c82e300ee 0x8c4aa88ff12d2) (w 0xf0c1e9884115ca 0x243424083bd07aa 0x1d94511851d1232 0x1cac3b082a715f6))))) (q (q (q (q (w 0x1dcc3d289630fa6 0x25a203bc96f0e72 0x32b2134c02304d2 0x115443d837595aa) (w 0xf3c3e9872b05ba 0x18c46f8896c85bb 0xeb21c9c2030d5a 0x37545f7892902e6)) (q (w 0xcd413b82a50726 0x5ce1e787d30e56 0x2bb4152c375125d 0x1cac0b988ff0a3a) (w 0x244c1e7896f0ee6 0x186c2e2896a82e7 0x2fbc48f8ae515da 0x1f4c39583931baa))) (q (q (w 0x24ba1bac3cf0ee6 0x23fc28e8aed197e 0x5cc4aa837504ee 0xf3c4b787730e56) (w 0x5ce3e9891305ba 0x3e1216ec34712d5 0xb741e7872b036a 0xaac36589571e7a)) (q (w 0x1dc134895b02e6 0xffc17e89630f4a 0xa943d64173861a 0x1dc13483cf02e6) (w 0x1f4c39583ff061a 0x1dcc3d282fd12c6 0x12bc10840778e72 0x92c6b88cff11c6)))) (q (q (q (w 0x174063895b1d36 0x17603b89790872 0x5ce3e9872b1d81 0x30417d85fd0ea1) (w 0x15660d80db00aa 0x25ac49b85590132 0x6bc5dc81bf05fe 0x24644408a6d08aa)) (q (w 0x1cac3b2890f15aa 0x255c0b989550fa6 0x15640f2805481b7 0x326a02ac9550132) (w 0x37d40f2c5cf0b7a 0x164c56e896906e6 0x2b5449b805512d6 0x1f4c3958765121e))) (q (q (w 0xcf44ab817312aa 0x25bc39d80db079e 0x10fc4ad8b6700ba 0x1dc4bc87590882) (w 0x15617e896307fe 0x10fc4ad838d15b9 0x152134c33d12aa 0xec74e89370e16)) (q (w 0x5cc06d83cf04d2 0x1cec3b289191102 0x1f4c39583ff12de 0x10fc3ac82fd12c6) (w 0x255c4ad8b670872 0x17403b89790882 0x19f42ab80e080ab 0x3a7449b810b06be)))))) (q (q (q (q (q (w 0x9a41de88810076 0x5cc06d891912aa 0x1f4c39583ff0eca 0x10fc3ac82fd12c6) (w 0x256c5b3844112ae 0x1dc4bc86cf00ba 0xb12070c055067a 0x31f45a28ea50a96)) (q (w 0x37c20c84af0cba 0x1b3c4ad8b670cfa 0x38406fc73d12d2 0x38602a807712f2) (w 0x3841e780df01b5 0x10fc5b3805d00aa 0x1dc4bc87590882 0xbf44b183ff12b6))) (q (q (w 0x17643f8a3080ab 0x1d9c3b78753073d 0x1de349825d0896 0x27a06dc7170ecd) (w 0x170c53d8969018e 0x1a143b7407780ee 0x1dc06fc03b0d2a 0x26a2134c29b01c3)) (q (w 0x8f454482a58f9e 0x2b4443d8c45135a 0x360c1a5885916be 0x17342dd8777131a) (w 0x38419982690ba2 0x1d242e18a7b0406 0x2cb45188e4d14fe 0x3864b480770076)))) (q (q (q (w 0x36e34a80db0d15 0xccc14d8777179d 0x2a2434287cf0816 0x29ec0e98b6b1626) (w 0x2cb451886950b86 0x36c53e85d112d2 0x1de03b803b01c2 0x1dc06dc317148d)) (q (w 0x38668787ae80ef 0xea11ec0951511 0xbc41b042698526 0xa6e392835a8527) (w 0x266a155c3290075 0xb764bd898505b6 0x177a17dc6950075 0x1ccc5e3430d96f2))) (q (q (w 0xdd61ed87988653 0x3a62dd857101d1 0x2a52147c28f0075 0x521c9c2250c46) (w 0xea1d3c5cd0b76 0x1c7464343ad971a 0x13c41d8c6090c2a 0x29e450d867f0a02)) (q (w 0x1b3c07b89d91926 0x16444f486628773 0x2b6c219842f0e3a 0x182425a8d4b190e) (w 0x13c21f1c7550d9e 0xee407b83e30b1e 0x3c1a1dcc9d90d9e 0xee61dc8a7b1c9a))))) (q (q (q (q (w 0x3e431c870f0ce5 0x17442b9898f091a 0xf8e39a82090aca 0xfc63148cef1619) (w 0x305220bc11912d5 0x1c3c54b864f0eae 0xd941b583ff083a 0x8d439f838b082e)) (q (w 0x13c220bc8e710ce 0x2a2a20cc60b0c0a 0x16ec64d4425818e 0x147447f444d8b9a) (w 0x1c3460786e708ab 0x11e023828288b3 0x2f2c22dce4d14fd 0xf92234c3630e92))) (q (q (w 0xcf452883810486 0x1e7c279447b871a 0x122e220817f0903 0x126e63a86df1ef1) (w 0x3de224ec60f1ef1 0x4d409788fd04fa 0x2ee449b8ecf0916 0x122e4ad81af03aa)) (q (w 0x24dc2da854519d5 0x23f42e289550396 0x122c4b58135025e 0xa8c35283888947) (w 0xcf430084410946 0x122c4b58759035e 0x255c0da83468947 0x122e245896b0946)))) (q (q (q (w 0xfd404c822b06e1 0x2d451d422b853a 0x180422081ab0546 0xd8c36c897b0d4e) (w 0x1d643d281af067a 0x171424581c70376 0x1e7c2e784f08547 0x26bc220817f06e3)) (q (w 0x6bc151898f1296 0x71c0dd81d3039e 0x273406842a38916 0x96459380b501a3) (w 0x4d419e83771bf6 0xdde6cd8097020e 0x9d221dc43b0935 0xddc21d83bb07ca))) (q (q (w 0x366c08389d9067a 0xe3423d89fc86ef 0x26bc6cd844106ee 0xdde3ac898f1296) (w 0x6ec0e382a30b8a 0x6bc24581cf03a6 0x25fc3ac8bf28777 0x5b478b443b8c02)) (q (w 0xa742e085b51aee 0xa84631844282db 0xa840b6843a8543 0x25ec09784410c02) (w 0xa8c1bb83bb0db2 0x73c0e981bb038e 0x1aa40b6c1af0916 0x1ee42e48a5a8543))))))))) (q (q (q (q (q (q (q (q (w 0x18403186630e3a 0x5b43ac86cf027e 0x2b2c1b040638542 0xdcc21f8b6707ca) (w 0x17f42e48018827f 0xf9436e87bf0be6 0x3ac5a8813f15e2 0xcf4031801701ce)) (q (w 0x18e0b68253035e 0x3ae0e381b512ad 0x4fe075864512a9 0x1f0a031c2a100c6) (w 0xfb40b786db0f0e 0x1efa0b7c0970302 0x5be0b783e50dba 0x172c5b7893700aa))) (q (q (w 0x6fc4ad897511fa 0x39343ac81af0376 0x4cc2fc861902da 0x18c09f80eb0276) (w 0x2d9c0b740eb8542 0x26ac62b81070456 0x4fc0758957133e 0x18c2fc81330276)) (q (w 0x5b43ac81af0542 0x26bc0dd896a80c7 0x5be09c80eb9772 0x9f4156855109e1) (w 0x356c2d587870342 0x366c08385bd093a 0x73c0e9894b13b2 0x18c0758441035e)))) (q (q (q (w 0x8444ba418182da 0x5bc0b68e4d0302 0x70c4bd418180c6 0x3aec4b541a1839a) (w 0x18c0c081b59d9e 0x4fc35481b480c7 0x6062e2816d82da 0x25ac0ea8481126d)) (q (w 0x6fe07581af02fe 0x73c0e983711295 0x3ac220817f037e 0x18c0d7816d0302) (w 0x5b63a98b6480c7 0x25a20bfc5c501d5 0x16477f40238046 0x24dc0e9894a8303))) (q (q (w 0x73c0ea896a837f 0x7561928b568387 0x2402108c33d11fa 0x26410881d303aa) (w 0x3ba44c486cb070e 0xcf43af813902c2 0x70c0df80eb035e 0xbcc56e41d58b8a)) (q (w 0x342108c9d9067a 0x2b745aa80b505da 0xe1c04b86cb0702 0x8ae08380d19566) (w 0x276419e82111b36 0x9f61de8a228423 0x2acc1bc86911daa 0x1d7419e8d9b020e))))) (q (q (q (q (w 0xdfc17681a28543 0x1a4436583e5139a 0x41c55983870c7e 0x276c0d142a3867a) (w 0xa7c18d843d1202 0xa84151833d15ba 0x2a5c108838b152a 0x112c01181d313b2)) (q (w 0x3ac0e181bf03aa 0x68e0d780630b8a 0x240450b8b5d1971 0x41c08083e50132) (w 0xe1417986cb086e 0x2a4c3a9891d02da 0x285a080c33d13b2 0x26418f8cb919c6))) (q (q (w 0x41c5b783e5160e 0x5b41c282f30d96 0x256c4ba8753123a 0x6bc19e810103a6) (w 0x3ac0d1817100c6 0x342080c1c3037e 0x25d45b788fd0ea6 0x3460b8833d12b6)) (q (w 0x2a4c6cd87530455 0x4bc06881d313b2 0x70c0df8101026a 0x68c0d7833d01d6) (w 0x2d404b8da681a3 0x25c5808de4812f 0x2d619e8adc812f 0x25c05a8b0113d5)))) (q (q (q (w 0x26dc0dd8974812f 0x34404b8b47016b 0x25d204bc1af0346 0x253a080c1a31602) (w 0x25c08081cf168e 0x42c0b640978346 0x18c0e7894f020f 0x25d20b6c0970346)) (q (w 0x68c031816d020e 0xdc0c04107812e 0x2cb43b4825903a2 0xbcc1f28a170ab2) (w 0x39343a98ee9070a 0x18c0d7844b067a 0xde083809701a2 0x276c2fa809b1dfd))) (q (q (w 0x2c424f86cb03ae 0x27420b6c55913d6 0x9642dc8dc90136 0x2da41bf8bd905aa) (w 0x29c204dc16d0ab2 0x1b2c1f283871692 0x27ac0b6809b087a 0x4040dd8037136e)) (q (w 0x68c0688097020e 0x71c4ba4037835e 0x2d745084097932e 0x17fc6bb809d01ae) (w 0x4d40088ea9034a 0x2c421b80130d96 0x279c15f82c88023 0x137c0518059070a)))))) (q (q (q (q (q (w 0x4d4004833d0022 0x2605880130d96 0x2416082cd01ad 0x71c36c80b10ab2) (w 0x4c36581b5035e 0x8a004c037027e 0x112c00480118fc2 0xdc09f81b500c6)) (q (w 0x245a380968013 0x165c4c64009806e 0x25c01181c700b3 0x244c4891d0ebe) (w 0x4fc031844b026a 0x19ac5114009806e 0x2d5400d409b9326 0x59c1fd409d825e))) (q (q (w 0x2d545398b390036 0x2744c4871915d2 0x2ba459c409d867a 0x26241bf8259193a) (w 0x1e041de809a8163 0xcf4058812f0036 0x112c3c6809d0076 0x6c13e87808137)) (q (w 0x2da44c8812f0cda 0x27401d809b04a6 0x4fc225833d0f1a 0xdc0e3899b0012) (w 0x3a4c4c6401b80c6 0x1d7c09c89888137 0x4fc00d89990136 0x2a0a00dc1c7006e)))) (q (q (q (w 0x6c3f0809b15d2 0x4fc225833d038e 0x6e0048037036a 0x86c3c08c9904b1) (w 0x262402a8977154e 0x4e42fd878905e6 0x6c4ad80230ebe 0x4fc031844b067a)) (q (w 0x260048037036a 0xdc0048b01012d 0x6e3f081b48013 0x1cac3578bf91679) (w 0x71c00d8058806f 0x44004838f012e 0x18c22581b5012e 0x2fd2008c009071e))) (q (q (w 0x2dbc47e83e504ea 0x17ec0d5805f05ea 0xcf4718816102e2 0x33401f401b8272) (w 0x87c283850305a6 0xfd404c88fd1d4a 0x392402f80b702ca 0x38c40b081ab034e)) (q (w 0x13ca01fc139067a 0x6fc01f86050c16 0x6bc02a801b0386 0xe3c4ba802312b6) (w 0x4422580630012 0x6c17389768037 0xe3c4ba844b00c6 0x1714008401b8012))))) (q (q (q (q (w 0x6a41b981a48047 0xa9c2278a22807f 0xe3c5498063152e 0x6c0e980230012) (w 0x2a541ef838a80b3 0x241c78a9300b2 0x6c0e9802313b2 0xe2c4ec83de80b3)) (q (w 0x174c278405f952a 0x392404c83251aea 0xe3c549838b0b7e 0x30ec0b1409993b2) (w 0x2dc034849f007e 0x80c27882830a8e 0x114456185cf0b7a 0x1cac511810b077a))) (q (q (w 0x1642eb8099152a 0xe3401d81af0896 0x27640e781bf0022 0x18c54b87390f9a) (w 0x241c780231526 0x3b5a008c01b03a6 0x2a4c0088e9904a6 0xe3400d81d30046)) (q (w 0x4fa004c009071e 0x161a004c00902fe 0x2a5a008c565089a 0x8e2cc801b8016) (w 0x240201fc5991201 0x29c447e85990016 0x165c46a40599b72 0x1bdc17f8ec680c7)))) (q (q (q (w 0x1eb42eb86c51c12 0x21bc43c89351cae 0x1f24205836515a2 0x8d472288cd0ee6) (w 0xc5c34988f71396 0x154c03189eb1c9a 0xec46a81210e96 0x3b144f54099890a)) (q (w 0x235404c89c70b2e 0x266242895b0016 0x2640fc859714e1 0x12144ad800b11aa) (w 0xfc04cc4851e8e 0xfc6dc89ea807f 0xea01fc8d5090a 0xfc4ad409b94c2))) (q (q (w 0x256c242403f890a 0x264480803f0b2a 0x2662ca8900807f 0x26204ec75f1759) (w 0x1644ad88d50b86 0xc5c0f840b1918e 0x33646385c31202 0x3a92068c09f0075)) (q (w 0x137427484e3019a 0x1f5c27040cd8162 0x23f42ca8bc081af 0x40605884e3118e) (w 0x3442b985d1021d 0x7c466686870d2a 0x2404058848911fa 0x2354463803f0b86))))))) (q (q (q (q (q (q (w 0x1a5c01d40d18202 0x41e3a584688203 0x2c209ac63d00ed 0x182c73340b1802e) (w 0x58e3ac8952827f 0x6fa0b2c5fb0831 0x7ec74841678386 0x5fe39f8ade82db)) (q (w 0x3c20c0c55908bd 0x1ccc13b40f19a56 0x6962198df88347 0x1aaa0d3c4331b8d) (w 0xcf45e241a98e62 0x6fe77483548357 0x2a920e1c7570d31 0x1cb428541cf8d92))) (q (q (w 0x75623e828683a3 0x22ba0ebc1711785 0x1c0c10041f18e7e 0x86334802083f3) (w 0x33a0fdc7310569 0x1d1454d40cf8ab2 0x34e3d080d28403 0xea108c74105c1)) (q (w 0xc8401d421b863a 0x85610a803a843f 0xea109c2130075 0xc9c01d422b8626) (w 0x9d633f803a84a7 0xea13bc3950075 0xe4401d427d873a 0xa1e1cb803a8507)))) (q (q (q (w 0xea150c32b0075 0xc5401d427184e2 0x9ce139803a8547 0xea043c0870075) (w 0x1ec01d40818102 0x1fe03f803a80f7 0xea10cc2190075 0x9ec01d42ad871a)) (q (w 0x90e121803a84f7 0xea122c2450075 0x92c01d424d849a 0x85e10b803a8497) (w 0xea042c0850075 0xa0401d427984f2 0x926124803a8503 0xea15ac6850075))) (q (q (w 0xa2401d428b8516 0xa46148803a8513 0x95201dc28d0075 0x97412c425584ba) (w 0x89e12e822684b3 0x222146c25d0745 0x9741cf408984ba 0xafe3a0863a84bb)) (q (w 0xa42160c7330841 0x32f41c042c98556 0x171408742cd8eb2 0x347a169c03f185a) (w 0x7fc4d588f3090e 0x3440568f8519ba 0x16646dc8a7081a3 0x7fe47e82d31202))))) (q (q (q (q (w 0x9bc13589bd05ad 0xb5612183e085a7 0x10b45c5837f08de 0xb5e1b182830272) (w 0x165c5388def0ae5 0x235447e803f021e 0x11da170c5c503fe 0x165447e42e78506)) (q (w 0x23f4170809885e7 0x33a04cc1ff11aa 0x3a5426480891bbe 0x2c042a982b509a6) (w 0x393404c803f0d26 0x29c42ba82f31202 0xbec15a876c807f 0xfc6dc88d48113))) (q (q (w 0x3464792403f94e2 0xce41718458819f 0x18a0ffc36906ca 0x18e01f88fd00b2) (w 0x102c37381a903fd 0x40413441ff8ee6 0x3e0402c42e18556 0xb22018c0310502)) (q (w 0xc5c52740598506 0x2bd44af42c9955e 0x27ac7468c591552 0x332179c0c7153e) (w 0x132c073802f00ae 0xbcc4ef848d185a 0x11c2066c2091576 0x1b1c21842f3850e)))) (q (q (q (w 0xc4e10f826885eb 0x87e10f82a30551 0x3cf418ac5d11575 0xa4e08582928637) (w 0xa2218ece9312ed 0x17047524289842a 0x2b3c339431f8b6a 0x1a4102826b10fa)) (q (w 0x34bc24684f70996 0x1fc446d89f11bc6 0x297448c890f1082 0x2ccc546872d151e) (w 0x2922102ca8b0412 0x1d9411287cd006a 0x36bc5998101040a 0x4ec031801d10d2))) (q (q (w 0x1cb439c87a518a2 0xf8c11242059516 0x19b4339876501de 0x219c46d8b5f0e5a) (w 0x2b22190cad1121a 0x263c2e88a95044a 0x161c0a885d701f2 0x4f44a5856d0372)) (q (w 0x1344034807f010e 0x205449a83210202 0x26bc64a886d10de 0x4444b587390f4a) (w 0x40209eca330666 0x21a46d78a8d08ce 0x4f4098813700c6 0x2a2c08882051466)))))) (q (q (q (q (q (w 0x102c230413d92d6 0x4f46fa41b98752 0x13c42b58d22864f 0xc9c2a5853f02ca) (w 0xccc1908c95135e 0x2a343ad87a50e72 0x2a2c396896b0372 0x1cb40dc8a8d095e)) (q (w 0x4f20dcc96b1516 0x29942c38a970a46 0x16ec5e08c9b1c86 0x1d7c4ec85cd0aca) (w 0x13c2190ca330716 0x13242a5853f0b52 0xcae6e884f0864f 0xbac1aaca9714ca))) (q (q (w 0x1e740b28a33135e 0x175c19384990922 0x1d8c7468d23095e 0x15944ec86651666) (w 0x1664063859714f6 0x26bc16d835485d7 0x12443ce81651466 0x12bc74689d90932)) (q (w 0xc9c2b28d230bae 0x159433e8d23095e 0x159433b84f086ab 0x263c077839286e3) (w 0x1d7c08485731466 0x37442dd85a90b0e 0x29ec2b28b4106e2 0x34c2084c5990b2e)))) (q (q (q (w 0x24644d7810110de 0x18c3b28137048e 0x28cc5e080e7044a 0x1d5c3af8573152e) (w 0x16242c38a8d0e6e 0x165c53d856504c6 0x16640638a8b0e5a 0x225402083f081cf)) (q (w 0x15244258b7900c6 0x105420d88dd121a 0xa9c3b987650726 0x1d7c54b82251466) (w 0x1cb453d8a8f0eae 0x91e314873b152a 0x37d44eb805700c5 0x13244c78101048e))) (q (q (w 0x13c427f85cf0996 0x15942b985a901de 0x175c0638a8b14f6 0xb9e21782e6848f) (w 0xdc65a085491201 0x1cb41b882eb11c9 0x28cc6c880c71516 0x165c2cc8a7b0aca)) (q (w 0x16c464d43738e72 0x24046fa862d068a 0x12443ce85850b16 0x36443af89d90932) (w 0x14fc26443778aca 0x17342dd8c9b09e2 0x8941b9437993b2 0xddc1bc8a95152e))))) (q (q (q (q (w 0x29ec08080c71466 0x23921b9c5990b2e 0xbac1aa8a8d0e76 0x15945198d9106e2) (w 0x29ec0638a8b0e5a 0x22aa1bcc5990b2e 0x12c425783711666 0xe162cc859714f6)) (q (w 0xde41c283270b0d 0x165c53d85650eae 0xde62cc8101018e 0x3e41ed82eb116d) (w 0xe14267807f06e2 0x165c53d837906e6 0xde62cc8101018e 0x29740fe84151921))) (q (q (w 0x158465541fd951e 0xdc17a81fd19ae 0x19bc15b889b192a 0x2a3c52e85970ee6) (w 0x2e41078ad50b32 0xccc4868b79009e 0x24643f8862910de 0x1cb43b2890f11b6)) (q (w 0x4045ad40b98e7e 0x173c2de84f083fb 0x165c53d8a65056f 0x1f4c60e8e2e85eb) (w 0xe16336872d079e 0x29b217ac2f512d5 0x1bc13643878812 0xe2e6dc8a9284db)))) (q (q (q (w 0x326c27886090b11 0x2d0a1c6c6f113b2 0x3914549438f84fa 0x368a17ac2f50723) (w 0x2b445bc836b0afa 0x2f021c9c2350e8e 0x15941ed8a9507d6 0x3bdc1c98858872b)) (q (w 0xe4e33486290666 0x34521cbc72f0d39 0x368c362870f1a82 0x1d245688b790ca6) (w 0x45c265439d846a 0x374427885cd0922 0x18b427c439f94ca 0x2f041a08d6f095e))) (q (q (w 0x12c45a78933018e 0x1d5c4ec8acd073e 0x26ba1cfca650aca 0x28cc1ff843503e2) (w 0x16ec54e87bd152a 0x2ecc27886030f0a 0x25ac4c7839f0202 0x29241c78a930eae)) (q (w 0x141c1c641f194ca 0x23bc40b81510222 0x1be437b86c50862 0x71403484a10982) (w 0x2a2c08080871296 0x263c07c873b018e 0xc9a1d1c96b05ea 0x1d5c6e885871946)))))))) (q (q (q (q (q (q (w 0xc9e0808a650aca 0xc9c25f83a306e1 0xaac0638a8d1666 0xe3c549807f0772) (w 0x124425f832a864f 0xc9c0f8432b94ca 0x2dd20f8ca4905ea 0x544012815701ca)) (q (w 0x26bc0d8817902ee 0x2f411a8a3310b6 0x1fbc137826b1aae 0x218441f88df102a) (w 0x824314834b10be 0x31c54689c91516 0x3e41ca872f0772 0xc5c5498a8f14ba))) (q (q (w 0x37d2072c0691492 0xdc4193c4b100ae 0x1d5c19580e5071f 0x10c46d08d2e81cb) (w 0x216442f8b7911be 0x2a2c37482090696 0x27640638bb30a96 0x128439d866b0697)) (q (w 0xe34590858d151a 0x3e407285650eae 0xc5c549872f072a 0x119c24943a39492) (w 0x31c2788a8b0f0a 0x2a3439d866b0696 0x1d5c25084af0b06 0xe5407c80e514ca)))) (q (q (q (w 0x292418b8a930e5e 0x13c21a5c3a30222 0xe7c1a58dd11b2a 0x7c44c78a6501ca) (w 0x25aa072c96b05ea 0x7c67228a9305d6 0x263c063837706f1 0x3943e9896b05ea)) (q (w 0x1f4c0f888b71466 0x3941e6896b01f2 0x391454982f5131e 0x7c45e08a9483e3) (w 0xcac1b841f194ca 0xbd40f8839f00fe 0xe7c195838e83e3 0x1cec1c2432b8eae))) (q (q (w 0x31c5498a8b0697 0x2a3454a8379999a 0xe3459083af0b9a 0x2e721c6c5650eae) (w 0x20345458e7b005e 0x4440a8881116be 0x3e40e38069071a 0xbe4c7832b12d6)) (q (w 0xde4349834b1525 0xde62ab85e1151a 0x2a4a1c6ca651781 0x9bc3e98665199a) (w 0x252c03a830b1606 0x21ec1c68a9506f2 0x203442f8b5f107e 0xbc0638a8b0412))))) (q (q (q (q (w 0x7c419580f9079a 0x25ac17a898f01ca 0x29ec2cb8390805f 0x2a4a017c96b005e) (w 0xc5c52440e5862e 0x63409f81ec83e3 0x174459c83a70ae2 0x2d0415e8b4b00c6)) (q (w 0x139429f891a831b 0x2d8444c81ed0892 0x18c0c68011064e 0x3c42e68b4b08e2) (w 0x27642e882bd08f2 0x465a08565005e 0x175c078c2db135d 0xbc54b8e6316c2))) (q (q (w 0x13e41d98728831b 0x63448083411696 0x2a545a08565005e 0x1234094835c831b) (w 0x2d044808371020a 0x9be6f0835a8253 0x1be437a8ed10201 0x1dcc3968de085eb)) (q (w 0x1d04197890f15aa 0x3dcc12380e68657 0x279c1018d57091a 0x12c4137810b0656) (w 0x2b540c6871b0252 0x1dcc197890f11b6 0x1d040088a95044a 0x29ec5a0802f152e)))) (q (q (q (w 0x1924599862d0b2e 0x2a2c396817d1466 0x59407840e7818e 0x39c52440f18bae) (w 0x2402073c1f11526 0x4a668585890262 0x5943058491048d 0x368c4d784a10252)) (q (w 0x24344378b790fb6 0x1d04112832f1232 0x165c53d802f152e 0x2a2c31486491666) (w 0x35720c6c235018e 0x22443fa87dd017a 0x12c0ab815507e2 0x20a46d181950326))) (q (q (w 0x236c364883f11d6 0x105c1b7886b10da 0x107408c81b10fb6 0x29742eb8165135e) (w 0x1cb43148a7b151e 0x2ffc265404b846a 0x14fc6a2848d06e2 0x105c5e086ad11b6)) (q (w 0x4a438a89af0f46 0x263c025844d0b0e 0x6342e882bd0b9a 0x2ccc39680e7050e) (w 0x5f40638a331516 0x29240178a9713b2 0x29ec5a085650c92 0x2f60f88a930b2e)))))) (q (w 0x21bc5728e1d1a11 0x39e20e8919121a 0x1d9437e8e591d45 0x39e20e811901ce) (w 0xd0466a85ad1945 0x24041b884a91266 0x2d044ec8d0b0252 0x31b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,9408708773485896532020),(3,3456776133339973017135667135255494038388785156),(4,100609676443681),(5,1843415),(7,119860593524869),(8,626465367657270085923214458932),(10,119860593524871),(12,119860593524883),(13,139652406165600),(16,314471832627739589806016340009),(17,1144032511308800025),(19,1365185175439622160390),(22,7674638256168252850309),(23,17114595424),(24,64986515060305552884154408),(26,1144053406526529657),(27,7707632599821125231961909515558989),(29,8560081975006121230376),(30,314474553374754377039704432662),(31,80273342496888),(33,8503915432530470034240835445575998605901210401311329686275106099351945234),(34,4685909879624235917343),(35,27041058674410566818938282057508791501346979520548),(37,1551053124428015650445788760605132706893717566183979589657),(39,886458763716739102561779728391),(40,262464748901864310168371920935),(41,1013406683718885509),(42,860288142531305496),(44,8560158545545769582632),(46,1121523864926076982),(47,8264965591173184823392),(49,9798992004),(50,123708011634809),(51,7932847631706153353351),(59,139104932773974),(60,19948751844240868136501252),(61,79723788034088),(63,9195020328),(64,79723788017704),(66,9195003944),(67,9731907624),(68,136905706864680),(73,1207024624592855044),(74,140202094542912),(75,1116978477548445729),(76,80273342496821),(77,16711868456),(78,7932924208294592167999),(79,8412152194057900466201),(81,515044717463179285298995593348),(82,34897343598911519742936420233286181957614268956716),(84,389300641935207681905832873525591345864708),(85,389300641935232441916208542080267184160785),(86,38388006981236198748946464),(88,89619191332988),(89,138555177050236),(90,1116979577060073505),(92,2497857707911323346244215014342740159616163865),(94,8264605268564351811609),(95,262462633466165444101101944862),(99,229),(100,8301904129063323426868),(102,266413482112570223871165193379018217364453631153578025),(103,519972726879294643526573287307989066514448),(104,334873576312257703424252493143263655985184),(105,76473118316738031163555892),(107,113643491624270873227698231),(108,15975452355225274540057),(109,136903559659584),(111,16710533160),(112,21270224100671354094183299529998286870),(114,123158255304800),(115,2596462902611752271252137837846553),(116,139103791390855),(117,123155906043937),(118,968374535534575763),(120,37222907391695135559361013422500872247),(123,140203706245335),(127,1044962121035686024),(128,1908776),(130,10000425012),(131,14362271799),(132,554659404585353948398896349209),(133,10537312308),(134,10000310324),(135,702643465285042229),(137,14647012049144898576388),(138,9408979006505968984116),(139,1135030266031120540),(142,14647012062339038109700),(146,1396163716931960851),(148,67708037221170743031660640),(149,86867257516055),(150,2596448046424512667956884820893718),(154,139104932774017),(158,334875736591875446456653471423745730805813),(159,118211392823431),(160,117659959279767),(161,15385161086949103214612),(165,13208413748962578186278),(167,17047003262),(173,14094540948),(174,8080642276071874658451),(176,968361341596360756),(177,140202430881951),(178,1004420928095117408),(179,123154966519841),(181,8228216244057733849112),(182,139103590424764),(183,8265109719557211693089),(185,309521584181288422752305537053),(189,1135012671898615963),(190,106115153993780),(191,11437526295343385714710),(192,1013416028762390664),(196,693265463762203131503955836936),(198,8265141262347326455860),(199,609137834401373061459521863817),(204,57126431012799680189227040),(208,711654509541597217),(209,1387177408666705956),(210,1148524020469530799),(211,1148555360443310255),(212,114852675792889671651434541),(213,74356059173765447081541684),(214,38388006895661207953580057),(217,47189743978921096183509524786616369169),(218,123155771826209),(220,4624944051754629529292503628816425),(223,74356059178275094559817878),(225,1148536114023514271),(231,316951037953304099828477124655),(232,1032480380771010924905849700397),(234,3911115110478942609429),(235,309521583664603942804808523805),(238,631423775873361286408464285858),(241,58337681405931764137042065),(242,118210855977117),(247,138555176222816),(249,13208413752811003355174),(250,14020097521899533074492),(251,118210789040263),(252,7261734061884462672133291944763462),(253,8458074321168365905515481684746257),(254,112713230516264),(255,4259959613627250146067097272556493242584457238),(256,945879886487989155487029649430),(258,2542589881360473817195078183214859933953990681),(264,8620910540316525224013882622099503),(265,95118829191208),(266,95118829854760),(267,125905692565544),(268,90718635196456),(269,106114751766568),(270,17282053248811273806551123588829839368),(271,102266460979240),(272,117656402206806),(273,97021019962578341330427959),(274,1144052858850648185),(275,1026915284114505769),(276,123707272642614),(277,106114751782952),(279,1072091741169988442425332670500),(281,2150098843603716459575852614696964),(286,117656200593472),(287,7181353014),(288,1139547053220356121),(289,100617059360808),(290,96218475716648),(292,100616522227752),(293,127005875298344),(294,127004801294376),(295,2596440602764017376740107142537238),(296,106390194929471083289763857),(297,106114751537192),(298,819750800901324841),(299,1032480683002407281767987191849),(300,1035923583015108649),(301,1035927981732978822),(302,864792845494951977),(303,136353804124257),(305,15503966423),(307,2576165629565424313787410708422678),(308,8560118009300698333224),(310,89464347790445215167488007),(311,7707771265124751566667414636494900),(312,97317987590184),(313,101716705206312),(314,15638257704),(315,136901614297128),(316,101716033871912),(317,128105521143848),(318,136902151184424),(319,115457138711704185628008527),(320,101715899654184),(321,106115288719400),(322,115457138711701986201788447),(323,106115287646248),(324,55617081735400891926749224),(325,8560118009300832780328),(326,1116998273120780329),(327,8560118003803140194344),(328,8560118009300832550952),(329,869295894159401012),(330,17046683745),(331,311992928758686608703401328670),(333,1022420481855356980),(335,100615985537171),(336,11879456808),(337,11879702568),(338,96718751479049958212427805),(339,4686036011203080994878),(340,102266259734690),(341,12953460776),(342,101717106917416),(345,38388006895676051696115741),(346,136901613223976),(347,123159128023136),(348,1148524020670759033),(349,1143985230362370113),(350,139101174472756),(351,519972726879302066632230407426301267116063),(352,1391682112234987573),(353,4990044756993082439695455248072838),(354,130857454665901),(355,1040449725516734599),(356,8053940288),(358,9408911438769139671206),(360,138554371768461),(361,284382280271215619081372325560741014688171195080245256),(362,58337644489916271792726056),(363,532372554315810976548017905704),(365,38388007003775639509983263),(366,5152182697260149988047995743748124),(368,869295894159228968),(370,14905541226988472623148),(371,9408708772937080242216),(372,118210654445701),(373,8264704361502800781337),(375,16711950460),(376,106115556941876),(377,7121298999746991915048),(378,108207568655557588473913399),(379,17047486590),(380,76775497453693313842929849),(381,16712015912),(382,106115691372568),(385,14610298719827592028177),(386,136345952116760),(388,37782510824075525559132180),(390,8783305931916382960170389622661161),(393,8560118007651430891560),(394,136349978951800),(395,2040001),(396,4686036011203080757277),(397,614065714509981970553259859999),(398,68177841807384),(399,15101181976),(400,76472970814795750283067445),(403,135254359744647),(404,15385161086953733980213),(407,13872528070710259417189),(413,36876517584271886373928979),(414,12282388532),(415,12550823988),(416,12013690932),(419,15099723800),(421,37783396438949290739933225),(426,69823731192432504200822880),(427,66527500754968),(428,846777896962129972),(429,846777896961998900),(430,828760198978109492),(431,846774597487591476),(432,846777896022474804),(434,1396149973036613654),(435,113945981437170503245029414),(438,38388006895661207014055961),(439,21103725755664602793293956060455157782),(440,8265109726702896676916),(441,76775054231839218883338265),(442,14020102025498287579165),(443,8412724222138808459360),(447,855785096552431766),(450,37783396506503285150490665),(451,21270102396309607775916314000556818463),(453,123159731699808),(456,140202765910112),(457,31133566489225747199598633),(459,316950433453563855308258189332),(460,136902151184436),(461,76473265886179324631203985),(462,68626567915882336072864278090709655593),(464,1116998273120780341),(466,2596462902913688551228468929945641),(468,2576153252886442737705284366835737),(470,869295894293446696),(472,1148545463832207567),(474,8560329705974398378119),(475,9335160511064878801074),(479,1044958821964054664),(484,14020102025498824499229),(485,11400231966485950660616),(488,2150098845719558013830939430526982),(494,9408839382824301903924),(495,1139528915506970783),(496,869298643609600157),(499,1491011),(500,106115557072948),(503,9334921797192467628192),(507,9408978994413287260212),(508,13208422760010325221414),(510,1135011021691519029),(512,316950433342644675346402902038),(529,139104865599608),(530,15033204832),(531,869299742987010207),(532,1148524020670759074),(533,1135037413527748797),(536,108203214782563847118823494),(546,77078356052838589326934068),(547,108203214755541699262930991),(548,1144019320927789214),(550,139102650949794),(554,4095636603756207259692),(557,136903559790678),(558,316950433490470861954899312700),(560,31133566376633007601950745),(563,31133566345106709893292054),(575,1108007568822427783),(577,11437661434119002185778),(583,178125984538628),(586,103365100068916),(595,1468220762757849094),(601,1044962121102794887),(603,11363757328497979400217),(604,138546787590231),(609,11363757335096324431892),(620,15053020595190753755202),(625,932334193106534532),(627,8560329701575210754183),(629,1032478869355459468289835966483),(631,7647018130938571280943393435738153),(632,1008926177124515936),(636,1108009767845380243),(638,51512290927688938728386912515430735925),(648,14093884498194371059791),(651,886400735498763035597200941135),(652,7424248318090267637324368723689510),(658,262463237855265752723526688774),(664,115758484614792717451845673),(668,8377402724799867251619418779992086),(669,59489443499396471053103704625692139552),(676,13154541620),(682,140202833338513),(685,140203303493808),(701,84628312646228808489402376),(708,122060220711062),(711,1148544912331382946),(721,32702281216349055355279171538537095610681709109254),(723,123709756670112),(727,628947897159989211547749826710),(739,9408965512754483560623),(749,869296436532379672),(752,127008023117960),(760,1008911878305341565),(777,7896071240446439505981),(778,9408884439714182652111),(784,140204712763580),(790,15436906723),(798,16979599447),(811,11437373174605322534943),(812,8523364137141049639047),(813,631425288912419899384035377314),(815,981893583572369541),(816,13208364209366676987945),(824,122060220588179),(825,11363649242107862130708),(829,11437445230550093045801),(839,14020097521895774527517),(848,3456780220052196516919280683034774613589639172),(858,314474553264073912597447180310),(865,1135037413527748780),(869,860288145685758111),(870,1648386740299874350),(876,702640711069343769),(880,1144045712428351662),(883,115457138711704186097508407),(886,14093884498194371297374),(895,11806488233050628382752),(896,2596462902611752244225042985443366),(901,102266460979345),(905,5699941469195298534517823649857598),(915,138553498501241),(934,2596405940442917323033768846565384),(935,1144031961552986137),(955,963856087936049173),(956,115457138711701986202050622),(958,1148553159608090783),(960,846777896961876020),(964,7932928714642998607924),(965,1144052860663316666),(967,2576153248049226785699225850290196),(968,106115288719412),(970,2596462901098639416655118619377684),(980,16845930644),(984,14093889002892771967038),(989,15385161086949573173268),(991,140203706269886),(992,115457138711705833821421599),(1004,1751936540138848260),(1005,11437553313091718209561),(1007,1787965337157812228),(1008,123709488029855),(1009,1751958533056086060),(1010,1823994134176776196),(1011,1842008532686258180),(1012,74356022284786945529905204),(1015,3514653),(1016,3547445),(1017,9298230997419579277484),(1018,1769972931565568044),(1022,3318029),(1024,287228385538451353318900047892),(1025,178125984538633),(1026,136354073288824),(1027,3481873),(1029,38388006895662307666550809),(1030,93091014645392451370721300),(1034,3514649),(1035,3547417),(1037,17614319630945720700304928369056727044),(1038,3318043),(1041,262470492037476332793191841836),(1042,3547421),(1043,3383583),(1044,3514655),(1045,3547423),(1047,93695551328666361425813529),(1051,11363649248705133256724),(1054,138554371768492),(1055,3481897),(1056,3547433),(1058,316951035850177090650483589142),(1059,1783483730447679532),(1061,1819512527466643500),(1062,1842030525603495980),(1063,14942340130748496445506),(1069,140202162446495),(1076,127008023117957),(1079,3547447),(1082,9408974512256620175567),(1083,127007553274052),(1086,2150190453584401461496005454520324),(1088,3547457),(1090,7748454942595938259461342417895486),(1091,14020097521897922011165),(1092,3252549),(1093,9076766472547482501255),(1097,3252551),(1098,3318087),(1100,1144037465621381278),(1101,126035018231867610875183154),(1102,14610298737421724516418),(1103,138546787590241),(1105,833201118925619224),(1106,32039854998555396720312336),(1107,124826313813702166018711574),(1108,3318105),(1110,2810177),(1112,999917328065093779),(1113,140204511649982),(1114,3514711),(1115,38690090808141321588875284),(1119,93696104915636158239940630),(1124,9408947493956987871391),(1127,14905469169393964777511),(1129,3514721),(1133,3416421),(1134,309521885896220999687650746397),(1135,3481957),(1136,2924825),(1137,140203236532400),(1141,3481959),(1149,11400659863432440848444),(1151,4095636594410358423596),(1152,1008886589873487968),(1153,124826092412252981700476978),(1154,1144037465621373086),(1156,14093884498192089227295),(1157,38388006850631808615440409),(1160,702630265440608280),(1168,1126035161940942995),(1169,2596448046424512667958534423838752),(1171,15790989456571183308820),(1173,38388006850631809420746777),(1177,896305396288897076),(1182,37783433390982034291671069),(1183,314473344264642967556124311583),(1187,1134992872366907445),(1190,869295344269393972),(1192,126458199482487),(1196,869298643609600052),(1203,127557107720365),(1214,2596448045819606860650316225044509),(1250,314474553264218049226603929629),(1252,1035953266741813289),(1255,9408695262138332397718),(1256,1117012568181407864),(1257,9150242661430939549736),(1263,13134545706772720951337),(1265,14942159953224739758086),(1267,1112492474402897972),(1270,11363649242107862032389),(1274,81922609283096),(1290,96718788498638893922623505),(1297,4686036011203080757308),(1298,136354543026296),(1299,51177732271744540592822693277680771078),(1300,1148524020133707828),(1302,1004416529646256264),(1314,38388007003766291043885087),(1325,1148541615004549255),(1327,292184982837694851586086641686),(1329,139104932593728),(1330,17114521807),(1332,316951037510577737357691641897),(1333,96718751605150746973282329),(1334,2596448046424512667958534558154784),(1336,1116972980930379896),(1337,828760199582089268),(1345,623979815286658157105034461236),(1352,11363433064927097757716),(1358,1148555358832697527),(1363,1139514621251829812),(1368,140204712845519),(1370,4523294292652238978202860016558118),(1372,869298094457782324),(1376,96718788228420168440864797),(1378,869298094457651252),(1379,115457138711705835902058558),(1380,115457138711705834291126303),(1382,14093951028),(1384,3383607),(1385,14093884498192760234015),(1386,3416445),(1387,314474552489441279634735104029),(1389,140203706269907),(1392,38388006706510022328950809),(1394,3383679),(1395,314474553190431069083676409911),(1396,81922609283100),(1401,11363757328498918924313),(1402,107603142224867123278454820),(1403,11363568183911840456729),(1404,84625951183758698876117000),(1405,4686036011203483729982),(1406,9150310206077084893214),(1407,3121473),(1408,2039992),(1409,96718788228420167501291537),(1410,38388006895676051696123935),(1413,9408879931163128643743),(1415,9408965512753074151583),(1418,15503843504),(1419,15503843377),(1420,833201119059836952),(1422,160950945671151468505186172948),(1423,7932969247590541836447),(1424,127008023134358),(1425,475424894619898524779206213655),(1426,7268863942936511954996),(1428,7121271971551219277981),(1431,84672462872628),(1433,8486529217774857560160),(1436,1112492474402766900),(1440,14429495348),(1444,846777895552704564),(1445,103366442246196),(1447,968383332164452484),(1449,138553766912117),(1452,139654620700759),(1453,127557107761288),(1455,3416373),(1456,1108003719927292039),(1461,17114800360),(1464,3449209),(1466,2150190453584585897409895756611588),(1467,1148557008100319422),(1468,3383655),(1470,17114800312),(1472,1144045712428294318),(1473,9298230997419579539660),(1475,36572293687334791498874900),(1476,93696437024583479221018649),(1479,316951036920110767672687640608),(1481,14056941434712359321620),(1482,314474552710671593135073992736),(1483,16711606324),(1484,11400664367032471289916),(1485,316950433490448312066696839188),(1488,1121498015665127448),(1489,11437553318590417354790),(1490,77078097870501145153880262),(1495,127558718603428),(1497,15570935944),(1502,11806488217657465503775),(1503,1148524020133584948),(1504,16980230240),(1507,15385161086953734438972),(1508,11363716799950899028004),(1509,136353804632183),(1510,96718788507646094117044256),(1512,11437553318590417379366),(1514,89464348029142593159110694),(1516,8301967182756440096913),(1519,38388006895662307465281567),(1524,8781695134059420057773),(1525,1139516821281816738),(1526,8781663611061588770958),(1532,114852675792889672658165829),(1537,314474553374930038865783070751),(1542,123159664599126),(1543,14093889002891697963059),(1544,96718788498638895331934237),(1550,126035239624313443893813289),(1552,9408947485158948569250),(1554,2596435651003860257737006890909728),(1555,135254830145686),(1556,139103254085660),(1557,139653077254172),(1559,96718788498638894392385561),(1561,314470321470415540720478142508),(1562,130857454641328),(1564,15369609392),(1566,9298194966416557285481),(1568,72241914774010535626440844),(1571,117658348609669),(1572,107901352330105554903859260),(1575,38690238368585860491059232),(1576,118210789040275),(1577,9150553435095270719608),(1578,1108013067185807526),(1583,127558449922184),(1584,114362498031749),(1586,115457138711705833821364255),(1588,2576128491667288936085707345477676),(1591,123709957988512),(1599,1148544913673560226),(1600,106115355779234),(1601,125733008178428534619750462),(1602,14905446628855839596585),(1603,140204511650014),(1604,130857253478576),(1605,32038895664264827462058000),(1606,342311506240749574),(1608,3456759802610970293228846808983953707041439748),(1610,11437553313092724842521),(1613,981902929958592674),(1620,93997782959210404992327709),(1622,14020097521899197177916),(1624,869283245211238424),(1627,127008694124680),(1632,115457138711705835902189630),(1633,127008693616775),(1634,9297978754048064987190),(1635,1148539963052490914),(1636,9298194926832661831741),(1639,136904768676024),(1646,38388006981236198614687776),(1652,886400735277397602011667947561),(1653,1148541613997547665),(1654,936862535100989575),(1655,13208332683068297371689),(1656,140202162667727),(1657,9150589481488032718968),(1658,9335169512214403211384),(1659,14020097521899197177909),(1668,93696104730988573316341785),(1669,122060220391559),(1675,9150553421901131186296),(1676,115457138711704186634248239),(1681,127008492937426),(1682,628947897160025245293376422038),(1687,107598678076772488547999780),(1689,1396146124343336982),(1691,136892821864472),(1697,1148545463832150192),(1698,107598678076773038438522948),(1700,140203236532443),(1701,140203236507838),(1703,108203214755541699463929863),(1704,7261909810680282510471119617310798),(1706,108312969494662),(1707,107598678058758090038738980),(1715,96718788228421267012952081),(1716,945824880326280696910983061566),(1718,93696104699460626340372505),(1719,9298167939327006572692),(1721,74961333834901890245099640),(1726,869299743725289634),(1732,1116998267214233625),(1735,74961592138865116760277112),(1736,118211594346631),(1739,1148554258850832504),(1740,1062963875161890992),(1742,97021019962581091720347710),(1745,108202698242201285109932073),(1748,1108003719927685279),(1751,127557309087877),(1752,4259616578595100572799207846935554309153456159),(1753,38388006751549868504162336),(1755,2040054),(1756,2040023),(1760,115457138711705835902189662),(1765,860288146021327007),(1767,119688342092259209330933804),(1768,140202431144134),(1773,106390194929471083088445457),(1774,123708950970527),(1778,9150409306713055330424),(1779,16711983288),(1786,135254360244374),(1791,129757943177392),(1792,2596462902913688546723769589620777),(1794,1062963875161702575),(1795,1035937327917416615),(1796,15101313184),(1797,15348222528170928521238),(1800,314474552489265612859512143894),(1802,140202632265903),(1805,135255434215631),(1808,140202833731774),(1811,9408956494009484279928),(1812,14020097521899197177885),(1813,38388006751547119590703133),(1814,1040449725516660871),(1816,7932955736241568268438),(1817,108205022599511867673821254),(1824,1607818055877165076),(1825,1108003719927685270),(1826,2089209),(1827,2474746160557239841457292339200020),(1829,93696104730988573517668377),(1830,2040039),(1831,129757943013552),(1832,2596440602764017399259205999001622),(1835,14093884498192558989367),(1837,126456051982423),(1841,1108007568553951367),(1844,96718788372538105295929375),(1846,2393557084698662332589892580884502),(1851,11363757332347545362452),(1853,15369691284),(1854,15503843494),(1856,96718788228421268288020505),(1858,93091900341310668878880793),(1861,96718788228420168440864793),(1862,15503909014),(1865,16979533911),(1866,8818588628804915822788),(1872,59488916131983744046680402108340305926),(1879,15385161086949103386669),(1884,21270224085808818997929907575645798420),(1890,2039991),(1892,1144050657679908961),(1893,1029997548557217048855180664870),(1894,846786653983331404975054176263),(1897,1117019159478968419),(1902,1035953266741813272),(1905,16980435031),(1909,16978771992),(1914,139104864624664),(1915,11363649245956488470569),(1916,11363716799951167463444),(1917,123153423196184),(1920,1062972121566273712),(1922,105561237151808),(1924,127557241979016),(1926,100063679012918),(1929,40878304570894211339735576678628859967),(1932,93696436884977388666396697),(1935,14631444613),(1937,2596435660675377504125681800609821),(1946,13758783636),(1949,4685909879623765975069),(1950,4686035998006323879967),(1957,2150170653798176453410861072367660),(1959,10330856742414945779720),(1961,7932969247040450379935),(1962,9408839394919600980130),(1967,9408974489714014150812),(1971,1108005919286091926),(1974,1144041864137384101),(1976,127557107581101),(1978,131406069620886),(1980,13825712261),(1983,21270224098195474827458447551658123296),(1985,14130777965446639697951),(1986,38388006981236198614499359),(1987,38388006981236196735442973),(1988,38388006850631808145678353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9520f8c37706e1 0x39f458a84e705da 0x4444c828709ca 0x19f413184af005e) (w 0x29ec5248e8d02fa 0x2a347268a930b2e 0x4141614011817a 0xa4413784f100fe)) (q (w 0x3424116833118aa 0x2b5414382ab0fb6 0x24d4497866d10de 0x8943b98ac905b6) (w 0x26bc20e8011152a 0xbc54b873902ca 0x175c25785650eb6 0x2a2c396867d04c6))) (q (q (w 0x29240be8a33018e 0x3934549859714f6 0xdc2008c0bd151a 0x4426f849109ce) (w 0x29ec74684af0cfa 0x2a347268a930b2e 0x59444c4011817a 0x1d6c09e854b0a7e)) (q (w 0x2a5c74684af04c6 0xc5c54980c7005e 0x2bca05ec0111492 0x263c328837310fa) (w 0x740848f790942 0x2a5c39c8a8f14ba 0x2a343148b33005e 0x370209ec0c71516)))) (q (q (q (w 0x3d9c2eb89af1b62 0x4f448081330ce2 0xd8c52e84e50b3e 0xddc2b28d910ebe) (w 0x18a40e889190fe2 0xdc4868ae516f2 0x2ccc197890f15aa 0x31c5458773151a)) (q (w 0xde0178a970e72 0x326c29f82051c85 0xbc54b89d909e2 0x38cc7a9417d8ebe) (w 0x31441a289050942 0x136c09e89010ce2 0x7445bc803702fa 0x2464487890d0fe2))) (q (q (w 0xddc54a8225065e 0x15941b18d91006a 0x2ccc0178a970e72 0x2a3431483171526) (w 0x2e209ec0c71516 0x2a5411284c90942 0x2a2c2e684910a96 0xbc54b81b90202)) (q (w 0x3644d74205818e 0x3c419781291232 0xbc54b87390f8a 0x3514470815081b3) (w 0x1ab407c81c50222 0x1bdc37c898f1eea 0x252c06c8a950ba2 0x36bc2468069010e))))) (q (q (q (q (w 0x326c29f84c909a2 0x2a2c39a89d909e2 0x2a5c0dc82ab0202 0x4f45198205005e) (w 0x2f454680c71666 0x4452483171526 0x36424c81088253 0x2a5411280b90942)) (q (w 0x81409484e50b76 0x2a34599813d1466 0xc5c5458a93017a 0x29240178a97018e) (w 0x165c07240118022 0x25ac524801114f6 0x13c464d8f088023 0x2b940ff40b993b2))) (q (q (w 0x243c486886f15aa 0xca443340bd9232 0x4d46b3898e81b3 0x155c54a82b71296) (w 0x15e42688e570a7e 0x21e449a8da30942 0x21ac568886f11d6 0x102c11a866906ca)) (q (w 0x484008802f152e 0x1a4c4b58b971466 0x29ec0638a8b0c52 0x2b2072ce4d151a) (w 0x4a6205810987aa 0x39406f413d8e62 0x39617d876c81bf 0x13ba06fcdb901bd)))) (q (q (q (w 0xcbc2cb8a7b0096 0x2a5c00887cd0e72 0x16ec05c404b805e 0x2a2c599804b0202) (w 0x29ec2e6898f018e 0x25ac06f8a930b2e 0x31c0f8404b8c92 0x22620dcc5651b22)) (q (w 0x348c0b285e10a7e 0xbc2e6804b151a 0x29ec0dc8a330aca 0x25ac06f8a930b2e) (w 0x2a5439581088097 0x102c4c781b50096 0x165c53d81b91466 0x2a5c4b580df1526))) (q (q (w 0x1782025c011005e 0x29ec2b28d230a46 0x2a4c02582b70b2e 0x2e2084c96b01be) (w 0x3c419784ef0202 0x2a2c0848a8d1666 0x173c2e88e7b152a 0x28cc025810b0b7a)) (q (w 0x1ce43e68a7b0372 0x2a5c06f8a930b2e 0x12e4b58011005e 0xbc54b87cd0715) (w 0x174454a40df8022 0x5240da803d01e3 0x12c008802f152e 0x30a201ec96b0716)))))) (q (q (q (q (q (w 0x16240888109849e 0x1d1406f89d9089a 0x440178a970816 0x4220f8c03d0096) (w 0x7c40b289af0232 0x102c3a280df0b9a 0x12c008802f152e 0x29b20f8c03d12d6)) (q (w 0x7c454a83cf05d6 0x102c1c5872f007a 0x12c0178a970e8a 0xf606f896b0022) (w 0xdc0808bb302f9 0xbac5458355070a 0x2a5c39c8565018e 0x25ac008804b005e))) (q (q (w 0xde01e8a3301be 0x9dc62782e50159 0x31c3498a8b199e 0x440178a97151e) (w 0x15d42cd88a901be 0x441e7803d1466 0xdc549804b0e66 0x16ec0be41f1952a)) (q (w 0x2a4c2b285cd018e 0x28cc025896b1b72 0x9dc072417d807a 0x5f60be81f081cb) (w 0xf4519803700bd 0xde008817d01d6 0x2a4c3498bb30171 0x3ac0b78f67006e)))) (q (q (q (w 0xf4519875f02fa 0x3b1454940378022 0xdc01eca7b0b2e 0x4d4084405f92d6) (w 0x102c3a186b5152a 0x4402f8a330242 0x165c549802f152e 0x12c4b5803714f6)) (q (w 0x6d426180f08173 0x219c5af80b9029a 0x29ec02f8a331e32 0x12c0178a97006e) (w 0xba201bc96b0022 0xa3414040338066 0x2f02025cb2506be 0x3ac0568a9501a6))) (q (q (w 0xbc54b840b13b2 0xef4545872d0022 0x17c0b2818c80bf 0x124408283410096) (w 0xdc448084c7098a 0x442258b41018e 0x12e1b18a93006e 0x102c3ca81471ca1)) (q (w 0x3c44c7405f8666 0x2e600883cf079a 0x211445b8265010d 0x5240a68167170e) (w 0x12c39780b900be 0x2a4c39c803712d6 0xbc54b840b1b72 0xc8454a404b8022))))) (q (q (q (q (w 0x1ce40088a8b070a 0x28cc0dc802f152e 0xe0c13c8e3080bf 0x3a345998a6d07fe) (w 0x24040b38133068a 0x17c05c8085010e 0x1d7c0dc872f018e 0xdc008804b1466)) (q (w 0x2a5c6dc8a930e72 0x59c3a6404b805e 0x1f411a866b1296 0x7dc519840b00fe) (w 0x15c716805b151a 0x15946dc8a930096 0x1a4008802f152e 0x15e06f804b806e))) (q (q (w 0x2a5c2f881351529 0x15c008844b005e 0xf602b803c80b7 0x28cc20584610849) (w 0x440178a97007a 0x165c5498e4d151a 0xf4201ec05714f6 0x1b247408151094a)) (q (w 0x29a44c781b51b46 0x2a2c2e886290cd2 0x23ac40a8879018e 0xd94435886d15a2) (w 0x28cc2058121046a 0x297454a803d172e 0x1a40178a97151e 0x39345468011006e)))) (q (q (q (w 0x29ec2cb8a9300b6 0x19a4328403d80ae 0x395c54585790c52 0x21bc4758935018e) (w 0x48411a836510d6 0xbc54b87430816 0x2a4c7268a8d0022 0xf402b8a7b0b2e)) (q (w 0x3c4c0da845680bf 0x20c4808345053e 0x9ac4a5822d00fa 0x307443d883b1606) (w 0xdc03486690412 0x1d4c02d8e4d151a 0x2e5c1e7892b135e 0x165c549805f1466))) (q (q (w 0x4401e805714f6 0x25ac212802f152e 0xf40438036807b 0x2ba40cc8b3880b7) (w 0x4f403f8089056a 0x165c0908a930d6a 0x1d0c01b896b02ce 0x16c01e805714f6)) (q (w 0x1cc4008802f152e 0xad43b74037884a 0xbec2e8898f049e 0x2a4c4b581670242) (w 0xdc54a8e930c7a 0x29ec3a180110816 0xf40178a9700ae 0x1d4c072401180b6))))))) (q (q (q (q (q (q (w 0x29ec4b585971526 0x44519803d00ae 0x9a412d828e8023 0x92c13a8290806f) (w 0x15e3368bd4807b 0x77202dc3c71df1 0x111c7a5405f8eb2 0x30cc3d684311b82)) (q (w 0x20e3b987410c52 0x1ccc358820d0c6d 0xf643588c490113 0x14846cc40b98e66) (w 0x151c780859081a7 0x1b464540d381a6 0x3d41198bd504d6 0x8bc1eb83c5144e))) (q (q (w 0x210477b82090ce6 0x1b619987f113da 0x17c0df806104b1 0x6941558c810646) (w 0x6aa02fc42f08e2 0x37e1f489590486 0x188455384ff0b8d 0x2c2072c77f0d7a)) (q (w 0x17a058c00d0026 0x16ec00c405f8506 0x3c655880630b9a 0x42655885cd001d) (w 0x2c4084844d1ba1 0x2c631e82210fa2 0x426080808509a5 0x18f411080b101e1)))) (q (q (q (w 0x180c23f40b18022 0x2ac43ab85cd002a 0x2c631e82210162 0x3c648c830d1219) (w 0x1fc080824900b1 0x2c43e8889e826b 0x90c16640b18022 0x31c61e413d8dae)) (q (w 0x5262cc8010828f 0x393a0a6c3fd0349 0x2c414a41658202 0x882058c0110f96) (w 0x59e058863d0016 0x8820b7c00b0161 0x59c3e9816f0972 0x5bc782822082fb))) (q (q (w 0xb1432d416f82fa 0x6363678d4302fb 0x2aac4b78e851325 0x696710831e8333) (w 0x28452d8c410f71 0x5400780628143 0x4c04c400f8032 0x43c79a4015801a)) (q (w 0x5c00a4019868a 0x26e420e867a802b 0x43e55f8aab147e 0x59c4bb87c512f1) (w 0x28fc3e28a408357 0x17fc00741b982ce 0x17f400741dd8b6a 0x17042a985b50c4e))))) (q (q (q (q (w 0x3a0fbc0b103e3 0x170470485a70a5a 0x5bc08082ab0dee 0x2a820ffc0b10aa6) (w 0x26640878aab1952 0x2ab41ed8392821f 0x43c3e282dd1546 0x14b45c186650cfa)) (q (w 0x169c2eb81dd001e 0x38242e280c70442 0x6e40ff800b0b82 0x2c40fb855300ca) (w 0x3a087c16f02ce 0x1bdc74a84910b6a 0x31fc08082ab0ab6 0x5bc058800b0aa6))) (q (q (w 0x297c4b641b9802a 0x4ac2cb895512de 0x31c39e80651e1a 0x6e4005822118fe) (w 0x43c0f081e7002a 0x88200ac0b102de 0x540d5800b0b2e 0x142400740158162)) (q (w 0x1efc3de8c410f0a 0x6e6437882e821f 0x2820fbc6d5063d 0x18c4f383590e42) (w 0x10ac56682cb1696 0x79c2e08adb107a 0x28606381f103d2 0x3c36082b90349)))) (q (q (q (w 0x1bd405085fd0be6 0x154c0b7801502ce 0x11940d240158162 0x2c40f8816f002a) (w 0x2862e0800e802b 0x59e71087bf0be6 0xae423180150589 0x7c42a981f702ce)) (q (w 0x8842cb80b102de 0x185a00ac0b10016 0x169c5c181dd0a5a 0x6aa0b7c5c10c4e) (w 0x2c11080150b2e 0x8641ae40158162 0x92409d87888163 0x4f41f041ab855a))) (q (q (w 0xc4a02fc42f00be 0x180c007413d8426 0x78e12981e283cf 0x21c0f182d50521) (w 0x28da0fbc28304a6 0x9a20ffc73b0e7e 0x3d5410b86bb031e 0x30e400786030ad6)) (q (w 0x1d5c08082ab0ab6 0x1df47b8800e831f 0x1d5c2ad84350386 0x35416886f8840b) (w 0x3040f68557010e 0xaac2ad8205031e 0x181c0f6418f8202 0x1bdc644800f0aae)))))) (q (q (q (q (q (w 0x1b5c70a87f3186a 0x156c00289591ebe 0x85e1f482f1057a 0x3a097c12f0711) (w 0x1c740c686150a9a 0x6366a485f9190e 0x1b3c07b83b1001d 0x39407b800e8443)) (q (w 0x1d545d240f79562 0x9d461a8220844b 0x2fa2110c2ab0d9e 0x23245858225043e) (w 0x9d436787550c02 0x12841ce421f9a92 0x1d5c2c585890e3e 0x79a112c8bf0222))) (q (q (w 0x1d5c5bb8ab101ca 0x238c33e817c83cf 0x5f62a986cf1166 0x8be4ab8555126d) (w 0x2ac4119c5bb001d 0x75c4c742478b9a 0x34009806284a7 0x1664519400d802e)) (q (w 0x542cc804a8027 0x12e00681e4802f 0x26e44cc894712f9 0x1cbc00a8a3f14aa) (w 0xf3c0d0838683cb 0x544c3898512f6 0x25f44d942558e5e 0x2de43cb81f9146e)))) (q (q (q (w 0x243c48683ff15aa 0x540d0876514da 0x7e61ed81ff0e5e 0x2b5475783c90d41) (w 0x3d448c890f10de 0xccc45b832f01fa 0x28ac5278a4d1496 0x5412a83db03f2)) (q (w 0x7e60ff872f07ce 0x28cc5248253135d 0x70a0f2c1e503f2 0x2d3c0428037042a) (w 0x12c0f281310742 0x398c2c381110942 0x1d8408080c7184e 0x3412385650eae))) (q (q (w 0x4e0098960806f 0x1e143de83ff025a 0x3dc42c381111936 0xaac6108101184e) (w 0x1d5c00a81ff006e 0x98c006872f0aca 0xd0427c8d6e806f 0x18b45a789330096)) (q (w 0x31c5a08e630b0e 0x3412385650eae 0xde1318037025b 0x51c06382eb1db9) (w 0xde0968037048e 0x4c606385991db9 0x1ef201bc263006d 0xbc3ab859900aa))))) (q (q (q (q (w 0x134c78f87850e4e 0x19c404c8499010a 0x15943ab81011cc6 0x16420a3c037048e) (w 0x342b287e91266 0x18c08680b083cb 0xab40d581e50266 0xdc0a383dd067a)) (q (w 0x63201bc00d0eae 0xda058c00d04ea 0x8940cc40378016 0x246443787f10026) (w 0x543978765121a 0x12c01b824703fe 0x98c06385871392 0x51e01b85650eae))) (q (q (w 0x25bc4b1834b12d9 0x1c1c5c9418d8b32 0x43c1de83970f2e 0x326c07780391766) (w 0x1dc43c287a90066 0x634610842f153a 0x19c404c84990e4e 0x31c0988e630b0e)) (q (w 0x540a38a6504c6 0xdc39785650eae 0xbe017800d048e 0x2c01782630259) (w 0xce2e68976805f 0x644e782790705 0x75c0b9801307fe 0x3b744b789550e76)))) (q (q (q (w 0x132425785830096 0x152c08480c71766 0x255c4b181010922 0x18342fc87570066) (w 0xbc3048603001e 0x180c019800e8027 0x59200cc02f0c12 0x4044b380c7107a)) (q (w 0x4c00c878d0556 0xbc3048603001e 0x6625788768027 0x644b6834b12dd) (w 0x1244019854b018e 0xbc3048603001e 0x255201bc01312c6 0x243c60e83db0b9e))) (q (q (w 0x25bc4b6873b0eca 0x1cbc00a858f018e 0x3c01980370026 0x3401786090c06) (w 0x19ac2c7896e8067 0x3c00980370066 0x3401786090c06 0x261c0db89a68027)) (q (w 0x45c44540338342 0x152408589f5169e 0x2d042e6849102b6 0x17e42b287570026) (w 0xbc3048603001e 0x17e400b4013801a 0x1322009c013005e 0xbe24884af09fe)))))))) (q (q (q (q (q (q (q (w 0x8fa01bc59f001d 0xe6351869f0dce 0x7040df813912ad 0x11bc49b821b0456) (w 0x25843af82fd03c6 0x12e4b181af1632 0x303a04cc24317d5 0x108a04ec331013a)) (q (w 0x88c3ca410f8a7e 0x30d208bc3cd054a 0x90c13d82730dc2 0x4b63af8e310706) (w 0xe0a098c2770edd 0x3436582a90686 0x82472089de828f 0x596302800e82b7))) (q (q (w 0x5d20c6cd9d08ad 0x10440c6417582be 0xbec13e876e8333 0x6de0ec82d68343) (w 0x27420dfc1530321 0x706721858b0b66 0x4e410d822b028d 0x51e141875f036e)) (q (w 0x98c13a802f19e5 0x20146d78d72836f 0x17342dd844d03af 0x55402141e3801a) (w 0x39b45af88151052 0x178c20e886710da 0xccc07c81c9192a 0x2af2021c1190e6a)))) (q (q (q (w 0x78c4db8043048e 0x2a7c0808a6f155e 0x23c03c4043818e 0x5540a8801f1922) (w 0x46411c823b0826 0x35b4725817702f2 0x2b4440a87ef136e 0x2af442c8861040a)) (q (w 0x2aec1ed81ad15e6 0xccc3a481010086 0x7241558a6f155e 0x7e006899701f2) (w 0x1e61bf809908e1 0x341418139085a 0x3414180788133 0x1afc069842280f3))) (q (q (w 0x1d7c15580791afa 0xe6a03cc00d0aca 0x34e00684230f42 0x11c46be837b0511) (w 0x1e4629808101a6 0x7b400682830556 0xa0c1f782ab0132 0x12440844079801a)) (q (w 0xd144e88805169e 0x2c7c6d48f671bea 0x1594141875f0272 0x6cc4524081801a) (w 0x5e413f815909ea 0x2094572841f02ee 0x24a448f8ad7138a 0x221c3b987410bc6))))) (q (q (q (q (w 0x63a04cc3db0f8e 0x26455e82e7029a 0x2aec09a8081136e 0x7c51e828300f2) (w 0xaac5378aaf1552 0x265c07c8a930392 0x6dc00fc00d12ea 0x7b403d803080f3)) (q (w 0x92c01e83ef0516 0x3413a82ab0506 0x28f43a2804280f7 0x265c549807900f6) (w 0x7c1108abd12ea 0xd4c19886588087 0xf414582030062 0x39dc51e82830496))) (q (q (w 0xf6c44389290fe2 0x2af40218abb0e66 0x3e400f822104ea 0xaac5498975132e) (w 0x39da01ec5d1003f 0x3a021c7331732 0x75a03cc5cf0b7a 0x4042e785bd1936)) (q (w 0xf64423407b801a 0x1ec00f4081878e 0x266532807880f7 0x1ec4db880b157a) (w 0x2aec00f8a9312ea 0x88402f403d807a 0x17e00682830ebe 0x136c4828f791b1d)))) (q (q (q (w 0x12a432f407b8aca 0x3de4042849909ca 0x70408180ec81a7 0x1ec0698c53007e) (w 0x51c02f81350aca 0x7c01e8a3d0ebe 0xf65588422803f 0xfe3ea8ec91576)) (q (w 0x4b202fc3cf1b65 0xc240d683ff0662 0x309c7218abb19e6 0x4e40db81e30ebe) (w 0x3cec3ca89b7147a 0x1cd42b281d3157a 0x2a4c08080c7153e 0x3e400f8a53079a))) (q (q (w 0x44c14b410992ea 0x3140468151023a 0x211c3f18853061e 0x5e416c83ab0562) (w 0x20443f78c2f02ee 0xc240a1892710f6 0x4243d2803d1576 0x29bc55783cd01f2)) (q (w 0x2a4c00f8a5303a6 0xa7c06840c592ea 0x28f44db875f1b22 0x2aec1e78cdd1f0a) (w 0x34c04c8abd0ba2 0x294c0e980c5132e 0x2a7c39a8565003e 0xfc4ba8a93018e)))))) (q (q (q (q (q (w 0x7e549801f14a6 0x28f413183a91551 0x2a7c39a8cf519e6 0x332062c5cd018e) (w 0x108c068c8ff0952 0x14d429b87ab083e 0x1c1c3868335181e 0x235c54886730c3e)) (q (w 0x205c5af88db15ca 0x2a7c39a8811101e 0x2af42f1878d018e 0x390c2114109807a) (w 0x44408c8a3d0ebe 0x34208ec56512ea 0x1eac20f84230a26 0x1c1c3868335181e))) (q (q (w 0x2a44339861f0aae 0x236c57288d7129e 0x203c40b810916be 0x31c54f87351022) (w 0xf455e85e30f1a 0x390c6308c5281a3 0x1d7c2dd84231936 0x17845548467147a)) (q (w 0x1a403a894f0aae 0x474068810982a2 0x7c52980c5136e 0x3e454981c90aca) (w 0x17340638a9f12ea 0x3401e8abd132e 0x26dc67a8a3c81a3 0x3441e68f3b0f2a)))) (q (q (q (w 0x2a4c0e4803d157a 0x2a7c39a897501f2 0x2c3a068c997018e 0x14dc30f412d8eae) (w 0x544089818b113a 0x5360e48075011a 0x1be4034866505a5 0x253c2ab832d01aa)) (q (w 0x4b44db80c1029a 0x29bc5578a53034e 0x57a045c08b0eae 0x24c00080730312) (w 0x30bc64287fd103a 0x1dd40458309142a 0x1e5c27d86ad0ee2 0x5dc0bc83c906ea))) (q (q (w 0x29946cb88df1252 0x2af442f87f10fde 0x21ec408883b11a2 0x50c1b684b7124e) (w 0x8240688abb07b6 0x3e40638a9f0e6a 0x25d455789970392 0x18a000c01f1526)) (q (w 0xa7c6c88da91ef2 0x345a045c5650ebe 0x1d6c7468da91ef2 0x22c51e83a91552) (w 0x31c54f87350aca 0x390c00e8c528183 0x22244ef89d1091e 0x208c04088ff0b3e))))) (q (q (q (q (w 0x1abc20f85371b82 0x1e4c607861f0e0e 0x2b5457288d70ce6 0x203c40b8b5f11b6) (w 0x15945378aaf1022 0x2e6c1ec83c70bc6 0x1d7c39a82090ee6 0x1d7c6928c2681a3)) (q (w 0x3440a840d58aca 0x132c6308069129e 0x3de424c84a90a7e 0x1ec06a811118a6) (w 0x174455d880b147a 0x2af406089b7037a 0x25d40638099153e 0x1ee000801f1526))) (q (q (w 0x22c51e805f0629 0x34418d89b681a3 0x3460e98099157a 0x4549897500f6) (w 0x9ac1428b7480f7 0x4b63a0883b125e 0x169441c88270321 0x323444d826b014e)) (q (w 0xd243578b7503aa 0x307412b81a313be 0x2e40968b5f11b6 0x2aa44a787410c52) (w 0x64630866500d2 0x12a429f84c90cbe 0x3de424c84e50a1a 0x28f406a811118a6)))) (q (q (q (w 0x26dc0de85e31016 0x1cd410480c10ee6 0x174454f8abd1576 0x29bc55780c70132) (w 0x34407980fb1526 0x2a4c4ba800100f6 0x21a45544001803e 0x14fc72180cd18a6)) (q (w 0x28f4211875f0952 0x203c46d8ad1192a 0x2a7c39a85651022 0xf455e878d018e) (w 0x3144db811d0212 0x7c2e6803d157a 0x15944cb80f90392 0x25d454980c7153e))) (q (q (w 0x2aa200cc00d14a6 0x274419186c105ea 0x70c6a58a3d100a 0x10d442d860d0efa) (w 0x343ab80c7153e 0x61c18180ca807b 0x1d404681510226 0x945ba407b82ae)) (q (w 0x19a40ad808904d6 0x4447468aa90c52 0x8245378aaf02a2 0x34ba012c0c7153e) (w 0x1f6455487f90126 0x1a4039806f0bc2 0x1ec4a78557004a 0xf44db815702aa))))))) (q (q (q (q (q (q (w 0x20543f7817702f2 0x2de4403883f11be 0x216442f886119e2 0xf6c3e384b7157a) (w 0x2abc52980191576 0x265c07c81c914de 0x1cd42b280010c3a 0x2a4c0638a9f0412)) (q (w 0xfa00cc01f12ea 0x454980190896 0x2aec3e38abc8033 0x454985d10132) (w 0xf2c73b40018032 0x10a200cc3db01f2 0x34154401f801a 0xf60068426804b))) (q (q (w 0x256201fc00d1651 0x341f0406f801a 0x1ee006894c80e7 0x452044c00d09c5) (w 0x341ee408d801a 0x2e60068c808127 0xfda002c00d0009 0x3464d40c1801a)) (q (w 0x32e0068932818b 0x1c2a066c00d198d 0x341ef40d1801a 0x3ce0068c7e81ab) (w 0x2d3a064c00d0191 0x3407240fb801a 0x42600681f681cb 0x37a089c00d042d)))) (q (q (q (w 0x3407b40df801a 0x456006821e81ef 0x5f208ec00d03cd 0x1d457c400d801a) (w 0x50e08c8018825b 0x2141348d5518bd 0x20a6c10100c6 0x3f400340018016)) (q (w 0x11ca003c33301ea 0x2d6c6b94155807a 0x48c3ef415b81f6 0x9341484123824e) (w 0x21bc24185ae824f 0x2b4c11689351cfa 0x1d14257875b17be 0x86c0aa415f883a))) (q (q (w 0x2220aac03f03b2 0x5147054089827e 0x17c20580430652 0xf3c19987730e8a) (w 0x17e1e682a48087 0x2a3451b87e11365 0x66dc8000828b 0x7c40b7417784be)) (q (w 0x28920b7c553018e 0x5dc5498afd1bba 0x381c268417d8306 0x28f40a180690076) (w 0x1e2c49041438362 0x10bc1be86e109ca 0x4d4238828b029a 0xa7416581430506))))) (q (q (q (q (w 0x1244361842b0532 0x5f44db8e950c5a 0x265c06385c31576 0xaac37b8dff0b8a) (w 0x294c0bb8a930aa6 0x50e4ba80010202 0xaac0a18b151449 0x50e52981771526)) (q (w 0x7a4704852f1449 0x4b4034894f0302 0x12dc430881502a2 0x3e40d881430412) (w 0x31c2e28a9f132e 0x5dc54985c31576 0x294c0be89b70236 0x50e4ba8001150a))) (q (q (w 0x20443998ad519ed 0x249c3f78178829b 0x136404883cf0f92 0x28c05b8a248123) (w 0x242051c94f03be 0x2462f485e50fce 0x29c47238cc31da5 0x50c1e680dd066e)) (q (w 0x2420bcc97501f2 0x5342bd806b00e2 0x5e4051809181f2 0x125c2488499153e) (w 0x26dc3a1857718be 0x1dcc39985530bd6 0x2aec0a6857b00d2 0x2abc2ee8a930b86)))) (q (q (q (w 0x25c4cb80f914de 0x454289750286 0x2a7c1048b9a8147 0x1f2405186890202) (w 0x170c55d87330ee6 0x454285dd1526 0x265c07c8143079a 0x90454240a392ea)) (q (w 0x1bd20a6c9750002 0x217c17f88df15ea 0x8244068b1d1552 0x5e61ff867d0202) (w 0x1b547108875153e 0x2a4c2a98a25018e 0x53455d87330b2a 0xf3407c80a3157a))) (q (q (w 0x45428997012e 0x2a4a051c9750286 0x28e05181770b8a 0x3e41e687bb1021) (w 0x1ccc47d8abc82fb 0x50c1e6814d1576 0x22b46174181932e 0x1ac024830f0afe)) (q (w 0x1f8c08f885302a2 0x2bdc41b880d0006 0x103c202817d0302 0x2af45ac87c91d72) (w 0x25c0518aaf14de 0x265c07c8143079a 0x2a7c0a68abb0e66 0x25d40008a85018e)))))) (q (q (q (q (q (w 0x38840bc88748007 0x50c1e680970daa 0x1ccc2a9899701f2 0x31c54f814d1576) (w 0x5dc549800312ea 0x17140bb8a93144a 0x1ca001c1771526 0xfe01f81550456)) (q (w 0x2b943f288cf0f61 0x83407a804d0ef6 0x93c0c68879041e 0x17c7918117171e) (w 0x102c19981cd079a 0xf3c57340498e6a 0x17e2e18aba809b 0xd42035c1cb1c55))) (q (q (w 0x28d2039c34d0a4a 0x1dc54340a3818e 0x21403f806280ef 0x40d08a46810b) (w 0x10c51841178006 0xbec3e487670ea6 0x408b800300ee 0x10c5b58a888087)) (q (w 0x10e001800105f6 0x45e001800101b5 0x379c544802114f9 0x29fc1b1825d16fa) (w 0xc03b87331c9a 0x3b1451840218002 0x45c22583cf0042 0x400180770086)))) (q (q (q (w 0xc5c2ca8a488043 0xbbc021c0030042 0x68400141178006 0x50e2e28986823f) (w 0x324440c808f02e9 0x71400c80710fbe 0x216456883db01f2 0xccc57988610fde)) (q (w 0x77c1df84d08033 0x8ec00c8943010e 0x15742af8ad106d6 0x21644d384150836) (w 0x2bcc3c788011c8e 0x290c39980f907b6 0xccc3b98747149e 0x292c31481430aa6))) (q (q (w 0x295c5918a2b018e 0x1d9c5b5876f0ea6 0x45c021811f149a 0xc17d80211c9a) (w 0x10e2ca80108033 0x1dcc06c40718042 0x23e1e78f190f92 0xa06cc0f91855)) (q (w 0x2e0208bc07105de 0x47e268803b0546 0x21c0a885c50db1 0xdac116811f00d2) (w 0x21644308ad1102a 0x17045c180d90986 0x23c0a78baf0aa6 0xbec3b38b6b0e2e))))) (q (q (q (q (w 0xc7268e5b0032 0x84090833300e2 0x33a034c1170f1a 0x24bc6178dc10122) (w 0x1b1419b87bb10f6 0x2e0c579883700b6 0x31c05185c10582 0x393472d83e70aa6)) (q (w 0x1dcc3e487331472 0xf3c2e2898501f2 0x8430c85c303de 0xbec5b58a410032) (w 0x17144c281c70006 0x4c400c807100d2 0x3a00cc00305f6 0x17042da81dd18de))) (q (q (w 0xc5c12e8b008043 0x6600c805b8006 0x26c2034c1db0041 0x62038ca8b0042) (w 0x2f2200cc0031d8a 0x9e199834f004e 0x23e4ab8f3d12ed 0x3baa048c0c712d9)) (q (w 0x25944b889790092 0x400c89690576 0x28e18b89628093 0x1dcc36283291905) (w 0x7bc5c183cf0f92 0x154c20585c10b86 0xbec4b18979018e 0xc18b80190022)))) (q (q (q (w 0x2582067c001020e 0x28c00140d99d8a 0x1344bb40f98032 0x24469b87350092) (w 0x25e407c80110bba 0xc726896f0e8e 0x6000801912d2 0x9dc4b08619019d)) (q (w 0xc17d80010ede 0xd8c06c40018032 0x400c800300b6 0x193a000c0031c8a) (w 0x2a1a001c64d00a2 0x1c9432c40198b86 0x1641458031076a 0x92c13a82ab0506))) (q (q (w 0x2ab40098a7e8063 0x2afc0098a868093 0xf6435881f4809b 0x4c4dd40518002) (w 0x4c5234059935a 0x4c54b405b94ae 0x4c53b40cf94f6 0xb7c57d40f994b2)) (q (w 0x210468c805705c6 0x1d944868ae51232 0x400a872f0e72 0x173411940578ee6) (w 0x6600c8a7a822f 0x47e551801314f9 0x1664008800b0031 0x2a1a0a1c0010263))))))))) (q (q (q (q (q (q (q (q (w 0x8c544414d8016 0x1814017800e8047 0x2212017c2630c16 0x2f4427e822d0bae) (w 0x21bc00080150816 0x5464868ae51232 0x50a0aac5990001 0x29f20a1c0010b2e)) (q (w 0x1c2428b4175818e 0xe437380a50f62 0x1b1c25340398816 0x22540018ea1014b) (w 0xe3fa88331096 0x1eaa00dc0130035 0x5de364823107f2 0x820b2c60b02c9))) (q (q (w 0x6c53d817983c2 0x5160a28a7e82fb 0x26b408081e102dd 0x1e34008800b148e) (w 0x16c0be80588303 0x5540c0814280b7 0x20bec0010b2e 0x1abc6a241818b2e)) (q (w 0xaac37b418797f2 0x62e0058a468313 0x24d466086c50312 0x5420e8c9510de) (w 0x154c08080010e72 0x8a4032818a831b 0x4008818d0317 0x5f60be81550286)))) (q (q (q (w 0x5f411e80130045 0x5f600085970002 0x1dda0c6c3ff0019 0x440c0800b0b8a) (w 0x17144c6418f82aa 0x3e120d0c00b0323 0x71c00083cf0e5e 0x2862da80a0834f)) (q (w 0x8a40a2824b1cfa 0x5439781c70f2a 0x6840d383cf0002 0x5f40c7818102aa) (w 0x199c51141458286 0x5140ba8001079e 0x6040a1817d0016 0x2820a2c1550022))) (q (q (w 0x28608080c710ea 0x2c54481430f1a 0x5140008155019e 0x28454441458302) (w 0x5d20aac78d0016 0x2c0008739070a 0x291c0bc89ac82eb 0x2c0a1814502ea)) (q (w 0x4570818a82fb 0x5f40a1814502ea 0x3a320bac00b0322 0x27244d88a350272) (w 0x68c05f417d8cda 0x175c1048057158e 0x4e40458c271322 0x24643f88739002a))))) (q (q (q (q (w 0x40be890d15ca 0x35a442741818ebe 0x2fc42586af0ef2 0x82402b82570346) (w 0x540c089b1017f 0x1fc448787730e72 0x5f44868ae51232 0x2fc51a41818002)) (q (w 0x1dcc39c80150302 0x2b9448c87f1121e 0x2fe000817d121a 0x165c00081750291) (w 0x388400741758002 0x58e0b184410b82 0x33ac4a4417d8046 0x6062a9800b1512))) (q (q (w 0x2f2c0638385023d 0x1d840be805b0036 0x50c00080590c32 0x309202cc175028a) (w 0xe143838951031a 0xf3c0dd811f0412 0x8c00d8095018e 0x430c872f002a)) (q (w 0x5d40a2814300b2 0x42cb80010292 0xbc76e8a228037 0x1e34080808f018e) (w 0x25ac000801312f2 0x1d9202cc01b0016 0x54063802f1dba 0x4c4bc87390e5e)))) (q (q (q (w 0x16e00d81010002 0x2554443892516e2 0x6c000801312f2 0x240c0718026811f) (w 0x21bc3f88b79009e 0x24644868629116e 0xbc02d896f1dba 0x25841998091018e)) (q (w 0x540478171028e 0x1dcc08087390e5e 0x25ac000801312f2 0x6c02c89630016) (w 0x2584199815e811f 0x400989790062 0xc600d895712d6 0x540188edd08b9))) (q (q (w 0x25e43b987390e5e 0x6c06380010026 0x6c02c89630016 0x14fc01b4059811e) (w 0x1abc37980830a96 0x35443c986c50d5a 0x2b94040827f1126 0x73c3148ad516f2)) (q (w 0x25bc76e890f121a 0x51c017805b12c2 0x25c44b2872f002a 0x25e43b981010e72) (w 0xf6400089690026 0xaac1ed8955078e 0x31c04883cf12c6 0x6fc07640378036)))))) (q (q (q (q (q (w 0x24dc6a780a70206 0x4d4084800300c6 0xffc20f882b16f2 0x246448689610096) (w 0x18a43b28c03054e 0x54018896f1dba 0x40439c89710e5e 0x34c063809112c6)) (q (w 0x25e44b589570bc6 0x6c00089690026 0xf641de896b006e 0xf6c4aa83cf078e) (w 0x25a400580590036 0x3b747bf40038036 0x31c06a802f12c2 0x25e439c872f002a))) (q (q (w 0x400d81010026 0x25e40228957036a 0x6c4b580010026 0xc00589770ba2) (w 0x373a018c01b12d2 0x8443ef8007041a 0x3f407a804f1792 0x22dc43787f116f2)) (q (w 0x246448689150c52 0xbc02d896f1dba 0x1cbc00a8091018e 0x25e439c897112ca) (w 0x40400089690026 0x25540c183330036 0xc44b1803512c2 0x25a4009800312ee)))) (q (q (q (w 0xbe2003c0010036 0x11d458a803d0d7e 0x16fc0ec803f001e 0x4c00385d307e6) (w 0xaac080800112d2 0xc4bb803112c6 0x2c5408b40078036 0x2f24142881a806f)) (q (w 0x1fc457282390476 0x24341b380fd01ea 0x3b743b288b71232 0x244063803712de) (w 0x2594397801512aa 0x10742f1873912e2 0x6c000801312f2 0x258400389570ba2))) (q (q (w 0xc44b182ab006a 0x25ac4bb80010026 0x6c4b480030016 0x7cc052814a800f) (w 0x374042803b045a 0x211c10188910fbe 0x27b410880730fea 0x21bc3f88b79009e)) (q (w 0x246448689150c52 0xbc02d896f1dba 0x25e44b889650e5e 0x40400089690026) (w 0xccc00d896d0556 0xef40b683d7078a 0xf344b1803512c2 0xc4bb800712aa))))) (q (q (q (q (w 0x400d89690026 0x27b40918846805f 0x21bc3f8823902fe 0x3b743b2891906ce) (w 0x178c20e803712de 0x25b4199802f12ae 0xaac01a816d12c2 0xf141e683d712c6)) (q (w 0x2594397801512aa 0x4c4bc873912e2 0x2c4b589770002 0xef400d89690006) (w 0xc4bb85d1000e 0x22c403140038036 0x1264062860b027e 0x15942b985bb022e))) (q (q (w 0xbe1a2812e800f 0x317c661849900c5 0xba018c101010a 0xbe3ae824b00aa) (w 0x21c07f8bb3001d 0x40403589370b6a 0x25dc018802f12c2 0x6c00080031dc6)) (q (w 0xde658816e805f 0xdc4b1802f068d 0x15d477181010306 0xbe00d896b0006) (w 0x25841258e7d063d 0x25ac0178957148a 0xc77189770002 0xc00085930036)))) (q (q (q (w 0xa842e781ea805f 0x238c43a800f03e2 0x4046a4811501e6 0x25e477d803b818e) (w 0xc0008ee3005e 0x33dc4b1402f8036 0x1d944878ad500ca 0xc7439e80150e5e)) (q (w 0x9a01ec0010036 0xdc4b183cf0d1e 0x25841998c65009e 0x3a4c3b984eb007a) (w 0x21bc0488629063a 0x243c56a89190fe2 0x1d944868ae516f2 0x6c2ba896b06ae))) (q (q (w 0x439e80150e5e 0xde0508978804f 0x44b58e93004e 0xbc4b781010006) (w 0x400185930036 0x6c005896a8007 0x17144888c1c804f 0x2443368765121e)) (q (w 0x1cf4001872f002a 0x40138969063a 0xc42013c01b12d6 0x23fc023851104a2) (w 0x214c48b88d31082 0x15c3fa88330fc6 0x68c4878ad500a2 0x25c410489190fe2))))))) (q (q (q (q (q (q (w 0x9c2f186ed0036 0x19b43b2890d15ca 0x1ce400180150e5e 0x4cc04e402f8002) (w 0x9ac0318673045a 0x123c401801d0052 0x1abc2f1802f13be 0xe1412b8d91017e)) (q (w 0x236c42089650aca 0x9c443890d15ca 0x25c402b884d111a 0x82448c87f10346) (w 0x1d944878ad500a2 0x54397896d0cda 0x4c4bc87390006 0x761b180010036))) (q (q (w 0x173c2de8da9001d 0x25bc4ab875b0aca 0x744b080f115a6 0x9c4b8888712aa) (w 0x2434572890f15aa 0x1cbc4b6866d0eca 0x25e439c8003002a 0x400d89690026)) (q (w 0x255c79d8eea803b 0x9c01a80d512c6 0x6c000801312f2 0x54403689548053) (w 0x25bc257867d0ba2 0x2594014896101e2 0x19b43b2891912e2 0x1ce400180150e5e)))) (q (q (q (w 0x400d801312f2 0x25a44b6801d12ee 0x42c980c70036 0x372c1484001804e) (w 0x1a001c37f051e 0x53400b40078b9a 0xd7200dca8712ee 0xa4a00ec341020a)) (q (w 0x72013c001050e 0x178c0cc401d8002 0x58404480788053 0x2b4429c402f8002) (w 0x8d455a84ee806b 0x134201ec40b0cd6 0x41ae403f81f6 0x11e000835a808b))) (q (q (w 0x1e42025c0010731 0x41f4404f8002 0x15e000835e80a3 0x42a02cc00106c1) (w 0x4082405b8002 0x1b6000810c80d7 0xcf2039c0010681 0x419f40818002)) (q (w 0x21e00082bc8107 0x2e82044c0011145 0x4037408f8002 0x2560008a2880df) (w 0x29ca03dc00100f5 0x4541409d8002 0x236000808c814b 0x2b12053c0011571))))) (q (q (q (q (w 0x404940bf8002 0x3160008acc8127 0x1204fc001013d 0x43c040058002) (w 0x30600080c081a7 0x2d0206ec001165d 0x406540e38002 0x3b600085da8197)) (q (w 0x2ce2078c0010889 0x45a440f58002 0x3fe0008b4a81fb 0x27d2081c001177d) (w 0x424a41058002 0x42e00082f08213 0xad2064c0010191 0x4143410d8002))) (q (q (w 0x47e000829a822b 0x22091c0010431 0x415640098002 0x50e0008212825f) (w 0xbca072c00101c9 0x408941458002 0x4f6000813c8227 0x37a0a3c0010355)) (q (w 0x408e40df8002 0x600080f6823b 0x32207bcf830f81 0xf4c22a404b8096) (w 0x288c1538afb0786 0x5360868b008297 0x2e220a8c1150191 0x7bc55d415f8e8a)))) (q (q (q (w 0x5b622d8a8482c3 0x213c42a8ddb061d 0x212c3fa87790d8e 0x2b9446982390072) (w 0xd9c15783c116f2 0x178c4be890d122e 0x102c39680d7127e 0x25c44ab828d12aa)) (q (w 0x25844ba896d1dba 0x3b242e8803307ce 0x31c3a086490f4a 0x3fc04282908073) (w 0xd9c1de8101045a 0x178c4be82ff007a 0x102c396893f01ae 0x25b476e895712aa))) (q (q (w 0xcc01c896112ea 0x19243d28ec90ba2 0xce4b180c70e82 0xe639c87451479) (w 0x14fc62a82790bc1 0xcc4b7875b022e 0x2ef201ec28d0202 0x25544408079162e)) (q (w 0xa9c49e89351dba 0xf44bb877315a6 0x255c205872d0bc6 0x25844b1897512da) (w 0x1cc4714403d818e 0x1e408f8e1a82eb 0x25541de875b00b6 0xa9c49e80291dba)))))) (q (q (q (q (q (w 0x178c4b6872d0ee6 0x1fc093411f818e 0x35c03182ff0cda 0x21e448680ff1cd2) (w 0x44413388a7077a 0xcc4b78b210cfa 0x178c071811f12ee 0x25b44ab840b01d6)) (q (w 0xf44b0896312ea 0x15943d28ec90072 0xce0088969018e 0x2c1201ec5991575) (w 0x1f8c429830f0186 0x20ac5e68d33032a 0x24d41e9887910de 0x2b4c0148401114e))) (q (q (w 0x26dc20581190bc6 0x1dcc00b8a3d155e 0x1342014c1d30072 0xe607d89d3021e) (w 0x1344140810913a5 0x404211853f0952 0x21e474583bd01c6 0x26dc08c85e3114e)) (q (w 0xa401e8017147a 0x38c08080388187 0x3a2c1de803981fe 0xa4453803d10f2) (w 0x28f44db81190bc6 0x31c04f80c3002e 0xa42cc8a848053 0xcc3d28ec91b12)))) (q (q (q (w 0x342c03140298022 0x4fc0b5403381c6 0x173403581050066 0x38c017403d800e) (w 0x1dcc49e8955005f 0x25b4396803d12ee 0x25d44b080c70816 0xca01ec96312d2)) (q (w 0x1c2e6806b02ca 0x1dcc398893c800f 0xbc00389971576 0x28f420580c7153e) (w 0x30e014803d002e 0xf406181491509 0x5c52340c38052 0xa401e80c314a6))) (q (q (w 0x349433840178022 0x38c6c880630266 0xa62b287a50ebe 0xf607f80d300c5) (w 0x22c5b080cb1add 0x1d7c7b38df501aa 0x18a045c5650272 0xa2061c06b00da)) (q (w 0x48c02240298116 0xa400b408b80da 0x5c6068a84802f 0xc9c0808290802f) (w 0x20c012822b048a 0x3fc02380f500c6 0x9c08581430246 0x45a014c11500b6))))) (q (q (q (q (w 0x162407a8571145a 0x3fc07d80851bea 0x32e0718115010e 0x18406ac1150759) (w 0x38c04280630196 0x4544bb808701fe 0x21c155814480c3 0x35e09180588197)) (q (w 0x3ae07f810500c6 0xef407f8085007d 0x14d456a81010f2e 0x1dcc56982b3125e) (w 0x7f4007403f81c6 0x3ec019813f0c0a 0x38c07f80eb010a 0x1fc12280d48067))) (q (q (w 0x35bc039815c81d7 0x3ee2b2810500c6 0x4dc12280bb00cd 0xcc03780fb00fe) (w 0x1843c68029022a 0x37c01e403381c6 0x454040875f028e 0xcc01f8956807b)) (q (w 0x25b43968115002a 0x2584030802912aa 0x35ba014c0c7007a 0x1b406b403382d2) (w 0x3ac012403f80c6 0x16c02380830286 0x3f4013812300c6 0xa2012c1150216)))) (q (q (q (w 0xfa013c0170292 0x9c008402981fe 0x2b4c0178956804f 0x2b944aa85d112ee) (w 0x1ce43368765121a 0x31c00a896d0e5a 0x8d4746896e805f 0x107410087010222)) (q (w 0x2b9448c886f0bc6 0x5439c8765121a 0xfc0038956807f 0x27c4b6872d0cda) (w 0x5dc2d14007818e 0x175c4b78cef0c52 0x3ec0208d0b058e 0x2de42b2897101c6))) (q (q (w 0x19b43b2890d15ca 0x1ac400a872d0e72 0x25dc3b987930792 0x5c401f8957000e) (w 0x1d944878ad5005e 0x19b43968739002a 0x1e063809f12da 0x4ec09980e300c5)) (q (w 0x2043af82fd0706 0x27c003896101da 0x440638027002e 0x1fc12680d4800f) (w 0x1e0038c0c804f 0x1ac435780ab1149 0x2b540ca87930a2a 0x24d449781591056)))))))) (q (q (q (q (w 0x107456982b31c22 0x1cc43b985e30232 0x56a017c1c90f8e 0x37201fc0e313a6) (w 0x345c01f806b0066 0x944cb802f136e 0x2a7c5578a6f0202 0x28f407185651576)) (q (w 0x31c5498975007a 0x27c0038a85002e 0x31c00389751526 0x21c08a8038804b) (w 0x25d45428a93013e 0x31c00b8025000e 0x3d200bc09b000f 0x16c3b68cdd077a))) (q (q (w 0x1dc39881d3021a 0xbec063896914fa 0x5c523805d000e 0x172012c00705f6) (w 0x32b44948881054a 0x29f44c686130e62 0x9400b8a4700ee 0x5e063800705f6)) (q (w 0x5c003809b14f5 0x1a00bc007062e 0xf545ca40079b72 0x5c04f8968804b) (w 0x1e063800714f6 0x25da00bc4ad00c5 0xc14003402f9dea 0x534019c0070b2a)))) (q (q (q (w 0x25b40ba89548073 0x14c4607403d818e 0x102c1b28ba30afa 0x274113403f846a) (w 0x15c7b682268083 0x1c6c5c780c5077a 0x1a4c6db82350e32 0x31c72687a512de)) (q (w 0x1f3c2e88955039a 0x1a4c074405d8bba 0x17406c40618186 0xe4003897700c2) (w 0x17600380430066 0xcc02e8a6314a9 0x18a4334803e80bb 0x21bc063896d12de))) (q (q (w 0x3647268e57126a 0xcc01c80070bba 0x1c021805d0f8e 0xe402189628073) (w 0xc5c0194007800e 0x2c003c011000e 0xe60638a7d0067 0x31c00385c31541)) (q (w 0xe42cb8090807f 0x21e4608899080bb 0x1c456885c5035e 0x53411a80f706ca) (w 0x393454c80070c32 0x244090840b0f92 0xe402e8a9f018e 0x1cc0c7007e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1148557009711120599),(1,574459795568374736432311369768),(2,140200686059680),(3,1835135),(4,12281454625),(5,1843415),(6,140203236532414),(7,14631420108),(8,1835104),(9,17114521721),(10,1056889),(11,113812809334916),(12,117656066457686),(13,138546787590230),(14,12349374611),(15,140200686117036),(16,15100805279),(17,1143983582705532953),(18,314474552710671590385355325469),(19,127006546124840),(20,103366442139688),(22,7674638256168252850309),(23,136347764056088),(24,127008693698600),(25,1761407),(26,1022574139820154865833218457622),(27,1135030809611534360),(28,69825699782711),(29,1148556458948567080),(30,14020228127388506529816),(32,68915560921584441387679785),(33,15033098265),(34,101167016476820),(35,103366442500244),(36,1035897191648772182),(37,136904298733727),(38,1134976383652405334),(39,12953526455),(40,12953559213),(41,1013406683718885509),(42,860288142531305496),(43,103366039732372),(44,103366442385556),(45,1286293),(46,8523817060),(47,136354542354552),(49,9798992004),(50,123708011634809),(52,15100797085),(53,1220755),(55,12953559214),(57,1466515),(60,1687709),(61,12953510048),(63,9195020328),(64,1499315),(65,1532083),(66,9799016488),(68,101709120864280),(69,101167016222760),(70,140204712845471),(71,136901613240344),(73,140202632290487),(74,140200686051478),(75,1116978477548445729),(76,17114521757),(78,101167016550548),(79,1026874047126118425),(80,140204645818408),(81,16710631448),(82,76169411045734638318485652),(83,106115490046116),(84,389300641935207681905832873525591345864708),(86,38388006981236198748946464),(88,1148544913673740328),(89,138555177050236),(90,1116979577060073505),(92,12953534641),(94,62642465764267981188646744037108670486),(95,106115490046100),(96,140204712665279),(97,1220742),(98,1720453),(99,229),(100,123708011643039),(101,139101174480936),(102,140202632208556),(103,1008875593884500054),(104,12483698833),(105,103366442500229),(109,136903559659584),(110,10335994003),(112,21270224100671354094183299529998286870),(113,1761413),(114,140204713099469),(115,2596462902611752271252137837846553),(120,9408979010356273111198),(121,140203236532417),(123,316951038063907980533993619487),(124,69277353427011),(128,1908776),(129,140200686051463),(131,14362271799),(137,9408884418820978442416),(138,12953526312),(142,140204712845502),(146,1396163716931960851),(148,38388006981236198278955037),(149,86867257516055),(150,84626320145663420233056273),(151,12416639016),(152,68177841799193),(154,106115154108456),(158,1044936280230658088),(160,117659959279767),(162,869299194305052712),(164,15033376793),(165,314474553374930043264500744238),(166,2039848),(167,17047003262),(168,123708011438120),(170,1013379193780224040),(175,11437553313092523515929),(176,138546787582048),(177,140202833535135),(179,140203706294462),(182,117655798071382),(183,1135034664547434656),(185,309521584181288422752305537053),(188,15101075615),(189,1135012671898615963),(192,1013397335789191184),(195,63145550654552837448050096844082815053),(196,1071984268623224872),(208,15100198940),(210,140202833592344),(212,114852675792889671651434541),(220,130870020281816208548028441),(232,1032480380771010924905849700397),(248,17114603680),(249,13208413752811003355174),(253,8458074321168365905515481684746257),(270,17282053248811273806551123588829839368),(275,1026915284114505769),(276,123707272642614),(279,1148541602051063824),(286,117656200593472),(287,7181353014),(288,1139547053220356121),(292,100616522227752),(293,127005875298344),(310,89464347790445215167488007),(312,97317987590184),(316,101716033871912),(326,1116998273120780329),(330,17046683745),(339,4686036011203080994878),(341,12953460776),(348,1148524020670759033),(351,519972726879302066632230407426301267116063),(356,8053940288),(365,38388007003775639509983263),(368,869295894159228968),(379,17047486590),(386,136345952116760),(395,2040001),(396,4686036011203080757277),(398,68177841807384),(399,15101181976),(413,36876517584271886373928979),(434,1396149973036613654),(439,21103725755664602793293956060455157782),(456,140202765910112),(466,2596462902913688551228468929945641),(475,9335160511064878801074),(499,1491011),(533,1135037413527748797),(548,1144019320927789214),(601,1044962121102794887),(636,1108009767845380243),(652,7424248318090267637324368723689510),(669,59489443499396471053103704625692139552),(723,123709756670112),(777,7896071240446439505981),(790,15436906723),(811,11437373174605322534943),(816,13208364209366676987945),(870,1648386740299874350),(883,115457138711704186097508407),(895,11806488233050628382752),(905,5699941469195298534517823649857598),(935,1144031961552986137),(1005,11437553313091718209561),(1010,1823994134176776196),(1018,1769972931565568044),(1025,178125984538633),(1034,3514649),(1035,3547417),(1041,262470492037476332793191841836),(1044,3514655),(1047,93695551328666361425813529),(1054,138554371768492),(1061,1819512527466643500),(1062,1842030525603495980),(1079,3547447),(1088,3547457),(1114,3514711),(1133,3416421),(1134,309521885896220999687650746397),(1137,140203236532400),(1141,3481959),(1151,4095636594410358423596),(1156,14093884498192089227295),(1157,38388006850631808615440409),(1169,2596448046424512667958534423838752),(1173,38388006850631809420746777),(1183,314473344264642967556124311583),(1192,126458199482487),(1214,2596448045819606860650316225044509),(1255,9408695262138332397718),(1265,14942159953224739758086),(1290,96718788498638893922623505),(1298,136354543026296),(1329,139104932593728),(1330,17114521807),(1333,96718751605150746973282329),(1368,140204712845519),(1376,96718788228420168440864797),(1384,3383607),(1386,3416445),(1389,140203706269907),(1394,3383679),(1405,4686036011203483729982),(1406,9150310206077084893214),(1407,3121473),(1408,2039992),(1409,96718788228420167501291537),(1449,138553766912117),(1468,3383655),(1473,9298230997419579539660),(1507,15385161086953734438972),(1509,136353804632183),(1516,8301967182756440096913),(1526,8781663611061588770958),(1571,117658348609669),(1586,115457138711705833821364255),(1588,2576128491667288936085707345477676),(1602,14905446628855839596585),(1622,14020097521899197177916),(1627,127008694124680),(1634,9297978754048064987190),(1636,9298194926832661831741),(1646,38388006981236198614687776),(1652,886400735277397602011667947561),(1654,936862535100989575),(1655,13208332683068297371689),(1676,115457138711704186634248239),(1687,107598678076772488547999780),(1698,107598678076773038438522948),(1707,107598678058758090038738980),(1719,9298167939327006572692),(1739,1148554258850832504),(1768,140202431144134),(1778,9150409306713055330424),(1792,2596462902913688546723769589620777),(1794,1062963875161702575),(1808,140202833731774),(1811,9408956494009484279928),(1826,2089209),(1830,2040039),(1835,14093884498192558989367),(1854,15503843494),(1856,96718788228421268288020505),(1865,16979533911),(1866,8818588628804915822788),(1890,2039991),(1893,1029997548557217048855180664870),(1894,846786653983331404975054176263),(1902,1035953266741813272),(1959,10330856742414945779720),(1987,38388006981236196735442973),(1988,38388006850631808145678353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2a7c01c8ec51469 0x292a01cc0c700ba 0x17454f8039062e 0x540c34039818e) (w 0x25a201fc6670e5a 0x208a02ec0070016 0x179c0a58061807e 0x2bec1538d190a3a)) (q (w 0x2b9446d8411127e 0x246444086ff121a 0x1d944878ad50352 0x1dcc00a87390e5a) (w 0xce415f40678072 0x61405e8369007e 0x236c48c886f00ce 0x1dcc4878ad50352))) (q (q (w 0x24345728e570816 0x1ce401c872d0eca 0x11240a2403f802a 0x1944b0406780a2) (w 0x1c2e1801a80db 0x74403088fe8037 0x179c171870f0672 0x1f6c0af869f0bda)) (q (w 0xd8c1f380e705b6 0x2b5446d891910de 0xe43968765121e 0x1863b980150e72) (w 0x263430981c719b9 0x1cb402e80070b8a 0xcc523801b0072 0x9c03780288037)))) (q (q (q (w 0x62453f81150da6 0x18433286670cda 0xe42a98179135a 0x186400d801900ba) (w 0x1a00cc033000e 0x6e0198a870b86 0x9e18c81a1000d 0x6a030c069000d)) (q (w 0x9e0198a47004e 0xc42e2806b0149 0x4bc3ae824b0702 0x9c333866d14fe) (w 0x28c40408039000e 0xcc00d878d0032 0xcc00c8a3100ca 0x298c5294019800e))) (q (q (w 0x6c43988f86804f 0x1de2e2800680e3 0x6c4d6807101b5 0x17400c8a850072) (w 0x21e0198077131a 0x291a012c1c70049 0x21c0a680250096 0x5b400d8077131a)) (q (w 0x645428ec51462 0x66019800700ba 0x255c56a80610079 0x1d0c3b2803f121e) (w 0xe4396801512ca 0x224097896112e2 0x32da00dc019063a 0xc7c73e84ab04f2))))) (q (q (q (q (w 0x31c003801b1dba 0x242403089568037 0x1d944868ae5063a 0xc7401e80150e86) (w 0x963b2890f15aa 0x643a180390e5a 0x31940364033802a 0xc744b1815112ae)) (q (w 0x1d944868ae50066 0xe439680150e86 0x1bca019c019000e 0x20f43688e7d04e2) (w 0x1ac00e809d063e 0x1e342a9803100e6 0x31c332831d1dba 0x64003801b0066))) (q (q (w 0x165c00c401b92ea 0x17144cb40318036 0xe400389b700e2 0x265c04b81288067) (w 0xf603480390e62 0x170c55d8033000e 0x4545298033800e 0x6c018812f147a)) (q (w 0x18642e18160807f 0xc4019404b800e 0x16c4cb40338036 0x16e1de83d5008e) (w 0x18c04e817b01b9 0x17604580290186 0x174124807f0005 0x26dc6f280810202)))) (q (q (q (w 0x204045805b1256 0x112c3c68033147a 0x6c018803f0096 0x20f437c40038032) (w 0x31c00385530202 0x1e941b180670037 0x544155804b0f1a 0x1440144033800e)) (q (w 0x28f415581350036 0x1e340018a530066 0xe018803f0096 0x642cb831d0031) (w 0x1cb433680248037 0x6400a87430072 0x9600c85970006 0x82c13588031aad))) (q (q (w 0x2134425888d0fca 0xce0bc828c8063 0x255c01980c912c5 0x2b94003896118ca) (w 0xc3368765121a 0x643a180390e5a 0x6e012801b002a 0x6c003806512c5)) (q (w 0x13c064401b804a 0x642cb801a804b 0x12ca019c9750037 0x2aa406e80630cfa) (w 0x8d40a980530ab2 0x38417f894f132e 0x242c7c4807101ee 0x26dc05a81410bd6)))))) (q (q (q (q (q (w 0x102c09087430072 0x170c55d87c90ee6 0x15d40198a3d0006 0xf400d80070032) (w 0x28f400385c31576 0x4b4057403d8036 0x1fd442587ff13c6 0x64c0ca84a502ae)) (q (w 0x23ac40a882919d2 0xdbc435886d0d92 0x18a411a882f11ba 0x19f40078aa90a1a) (w 0x5bc2e085a70cca 0x2abc3a185750072 0x2aec3b9812114de 0x107400c85eb0b86))) (q (q (w 0x17144cb81b1147a 0x154c019801b0006 0xac054403f800e 0x7ec4148d451a5e) (w 0x20bc765886d11b6 0x1ab45548629046a 0x1bdc37a86650cfa 0x1cc40908a6f155e)) (q (w 0x2aa4077821c8057 0x199433e8083008e 0xbfc05c846b08da 0x6c455d802b1706) (w 0x24d2015c0c700ea 0x1b443da8aa90372 0x1704512802b0d8a 0x1dcc01987430072)))) (q (q (q (w 0x642f585c31576 0x17144cb8a3d083a 0x7a44a785530006 0x294c00389b7007e) (w 0x294c0bc801b007a 0xae003801b007a 0x170c55d83d51255 0x26dc0038077132e)) (q (w 0x104022403d94a6 0x10ac702403f818e 0x106063806f08d6 0xc8c16587130259) (w 0x2fc069822701de 0x17045128041014e 0x13c08d85eb0e86 0x253c2e18abb0ee6))) (q (q (w 0x20401e807b03d2 0x6c4db802b0006 0x1c00c80330aa6 0xc8c1134045818e) (w 0x10405380d308e2 0x1141ff85c1144a 0x1ec2e1804f0aa6 0xac0018081007a)) (q (w 0x6c00c8033000e 0x1cc4056403d818e 0x21ea022c3d50072 0x1f243b98a15178e) (w 0xbfc535404787aa 0x24a46f28881005a 0x289465680b717b2 0xffc023894f03be))))) (q (q (q (q (w 0x2aec39883d5008a 0x154c03489970b86 0x2401980030072 0x1c01e802514a6) (w 0x534001c02b0036 0x1f2436283a48037 0x170c0598b830ee6 0x23c4b786690b82)) (q (w 0xe458085530d26 0x6c00380031c9a 0x28c0014025818e 0x22047404025804a) (w 0x380449a89931992 0x2c0a015c40b0dce 0x77c4a08cad15fe 0x331449589a50042))) (q (q (w 0x1cc43e486c50056 0x170c0598b830ee6 0x154c34985c50b82 0x6c72680190072) (w 0x31c0038003004a 0x31a476680308043 0x1abc20d84150e22 0x35141b2836b040e)) (q (w 0x236443788b51aae 0x123447788ed1072 0x1b1474a8661006a 0x2e0c3b987310676) (w 0x18a433482350242 0x293451585c10166 0x1a4c18b82c9004e 0x1d0c2ba80390aa6)))) (q (q (q (w 0x6c3b08e4d0032 0xc010802507ce 0xc76280c7000e 0x25a400989788007) (w 0xc28c81f2800f 0x1e00180068033 0x86017801b92ea 0x1edc00780f1076d)) (q (w 0x408e8ab101ca 0x1924316844b0eae 0x165c098400f957a 0x3c55d40258042) (w 0x2340638003150a 0x945428abb157a 0x904010400f8006 0x3e0128abb001e))) (q (q (w 0x552010c5990035 0x84067800f0006 0x1cc27c40218006 0x365c06180631ade) (w 0x38c2b28a6500f2 0x2a143ab878d0016 0x19243168003157a 0x860638021001e)) (q (w 0x44001878d006d 0x165c010800f0b26 0x9e4ba80258042 0xc3c680a11579) (w 0x94013800f0086 0x8c003400f8042 0xc4bc40218006 0x8601085970047))))))) (q (q (q (q (q (q (w 0x3a4c2c9803b0021 0x84003800f12de 0x962e1803a800f 0x840038599019e) (w 0x165c001800f0092 0x864ba8007800e 0x1c55e80991509 0x30c6b740278006)) (q (w 0x42578d971ba2 0x159455e87550d9e 0x2a1405880270006 0x3c0038aa9157a) (w 0x165401040018006 0x9455440018002 0x45498abd001e 0x60a68003000e))) (q (q (w 0x295c042811505c1 0x53c00e80030002 0xc0008a57022a 0x1fc09e82b8800f) (w 0x4040898029028a 0x8f2007c2ab022a 0x400380130b26 0x4f400f401d8006)) (q (w 0x44c014814500fe 0x294c08a82ab0202 0x760038001003a 0x2922010c0c10195) (w 0x7400780010142 0x1c009823d1d26 0x282007c0030002 0x1c0008a530042)))) (q (q (q (w 0x600e800f1526 0x1e3128ced1449 0xbda000c14d0001 0xc1400d400f8006) (w 0x3e0078e450022 0xf5450a8ac1045d 0xffc0b340118002 0xd41b280138d8a)) (q (w 0x5e44b7812b046a 0x2554008896301e6 0x243401789610b8a 0x1d9448c886f1102) (w 0x1cf44b6872d0cda 0x25d400a800b12d2 0x4606380011c8a 0xbc00880550349))) (q (q (w 0x2c722896912ea 0xa52007c00f0046 0x2c3a740118006 0x9b4018401b8006) (w 0x1be419c840705fe 0x1abc092836b06ca 0x18d443782070d5a 0x23bc41c88d91aae)) (q (w 0x3a543308035091a 0x2cc5c187310d8a 0x18a411a85c30b82 0x1a4c5568a570cd2) (w 0x6c55e8e4d062e 0x3c52081070242 0x154c5518a77156e 0x4454b800b1512))))) (q (q (q (q (w 0x7600180c70002 0x7400d8ec51579 0xc0078011152e 0x6e0a4800e8023) (w 0x10c00080c7013d 0x4400d8391001e 0x5429d80188037 0x311a00cc0010cda)) (q (w 0x30c0ce803f01c6 0x2540818093000a 0x2047228a53009e 0x6044d640058002) (w 0xf54491897d0616 0x54336872d009a 0x2a142e18a7d131a 0xc0058bcb0452))) (q (q (w 0x165c00ec0c70002 0x39142e281f1035e 0x23e40ab87f48043 0x33bc2bc86cd0326) (w 0x23ac4148ce90cc2 0x19a4417886b10da 0xc1c18088e31552 0x48454f8aaf05fe)) (q (w 0x31c00080030812 0x12cc06180a48047 0xcc4554800d0cfa 0x21e45688657105e) (w 0x7ac204802308a6 0x7c40d78553136e 0x112c2e18abb07aa 0x8e0008e45132e)))) (q (q (q (w 0x2fb406e80c5002d 0x66c0cf819715b6 0x18045128e210daa 0x28f401181f11c8a) (w 0x17140d7801d0042 0x39140f88bcb051a 0x6c0058011001e 0x16200bc0010896)) (q (w 0x118c23286f50596 0x388436a8041003e 0x154c72285c1144a 0x4c417401d83e2) (w 0x4b44078ad1006a 0x19a411a801d01de 0x3cc0f48aa9129e 0x17c52981210f1a))) (q (q (w 0x165c51e8a9f15fa 0x8f472281f11796 0x1864008800f002e 0x31c000801b0016) (w 0x278c7a740138006 0x8b411b8261139e 0x1fd453f88f90032 0x220440b8b79001a)) (q (w 0x10342018307190a 0x248c48c890d07fe 0x24040876502e6 0xd8c11f80f9002a) (w 0x31c0008a7d0cda 0x10e406840018006 0x44a8800d11c6 0x184c4c689ad03d6)))))) (q (q (q (w 0xc5a9804d0896 0x2c0078597018e 0x58c2e281f10b86 0x6008801b0026) (w 0x1bd416582cf00ad 0x33451283250daa 0x3b1404085c11c4e 0x15c400340098aa6)) (q (w 0x400480c300fa 0x7c42e2816303d6 0x6c00880131d8a 0x165c11e40018896) (w 0x2c0098001000a 0xc00d8011001e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4025,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1554,Z2418⟩,⟨⟨Z179,Z3619,Z179,Z179⟩,⟨Z1029,Z4127,Z1029,Z1029⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2681 100)⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,Z1187,(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨Z718,Z3943,Z718,Z718⟩,Z1389,Z2213,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z4044,Z927,Z927⟩,Z1574,(R u110 Z2463 110)⟩,⟨⟨(R Z295 u69 69),Z3668,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1066 85),Z4146,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1765,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,(R u120 Z1221 120),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z761,Z3963,Z761,Z761⟩,(R Z1443 u76 76),(R u37 Z2287 37),(R u110 Z3204 110)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z962,Z4064,Z962,Z962⟩,Z1598,(R Z2588 u122 122)⟩,⟨⟨(R Z352 u69 69),Z3730,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1104 85),(R u100 Z1851 100),(R u120 Z2795 120)⟩,⟨⟨(R Z561 u76 76),Z3902,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u121 Z1271 121),(R u100 Z2044 100),(R u57 Z3010 57)⟩,⟨⟨Z786,Z3983,Z786,Z786⟩,Z1503,(R u110 (R u106 Z2366 106) 110),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z4087,Z995,Z995⟩,Z1637,Z2645⟩,⟨⟨(R u1 Z411 1),Z3782,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1141 21),(R u101 Z1892 101),Z2858⟩,⟨⟨Z645,(R Z3924 u76 76),Z645,Z645⟩,(R Z1340 u122 122),(R u57 Z2083 57),Z3052⟩,⟨⟨Z813,Z4004,Z813,Z813⟩,Z1529,Z2391,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4029,Z898,Z898⟩,Z1559,Z2425⟩,⟨⟨(R Z188 u76 76),Z3635,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1036,Z4132,Z1036,Z1036⟩,(R u101 (R u65 Z1703 65) 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u106 Z503 106),Z3841,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1194,(R u110 (R u101 Z1940 101) 110),(R u57 Z2923 57)⟩,⟨⟨Z736,Z3947,Z736,Z736⟩,Z1393,(R Z2218 u108 108),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4049,Z933,Z933⟩,Z1583,(R u57 Z2490 57)⟩,⟨⟨Z308,Z3701,Z308,Z308⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4151,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3879,Z530,Z530⟩,(R u120 Z1226 120),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z774,Z3967,Z774,Z774⟩,(R u21 Z1452 21),(R u110 (R u101 Z2304 101) 110),Z3220⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,Z4070,Z970,Z970⟩,Z1605,Z2594⟩,⟨⟨Z376,Z3752,Z376,Z376⟩,(R u85 Z1108 85),(R (R u100 Z1865 100) u108 108),Z2824⟩,⟨⟨(R u44 Z572 44),Z3908,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1294,(R u100 Z2048 100),(R u57 Z3014 57)⟩,⟨⟨Z790,Z3987,Z790,Z790⟩,Z1510,(R u110 Z2370 110),Z3268⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R Z1011 u28 28),Z4092,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1644,Z2651⟩,⟨⟨(R u65 Z437 65),Z3787,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1145 21),(R u101 Z1898 101),(R u120 Z2892 120)⟩,⟨⟨Z657,(R Z3930 u76 76),Z657,Z657⟩,(R Z1364 u28 28),(R u121 (R u106 Z2100 106) 121),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z823,Z4011,Z823,Z823⟩,Z1537,Z2399,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z4034,Z906,Z906⟩,Z1563,Z2429⟩,⟨⟨Z262,Z3644,Z262,Z262⟩,⟨Z1040,Z4136,Z1040,Z1040⟩,(R u106 (R u100 Z1749 100) 106),(R u100 Z2689 100)⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨Z746,Z3953,Z746,Z746⟩,Z1425,Z2222,Z3173⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z4055,Z943,Z943⟩,Z1587,Z2554⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨(R u21 Z1079 21),Z4157,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u100 Z1800 100),Z2771⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,Z1235,(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨Z778,Z3973,Z778,Z778⟩,(R u85 Z1481 85),(R u101 Z2316 101),Z3235⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4074,Z980,Z980⟩,Z1620,Z2618⟩,⟨⟨Z400,Z3759,Z400,Z400⟩,(R u85 Z1112 85),(R (R u100 Z1869 100) u108 108),(R u120 Z2838 120)⟩,⟨⟨(R Z586 u28 28),Z3916,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1312 u28 28),(R u120 Z2053 120),(R u121 Z3028 121)⟩,⟨⟨Z795,Z3992,Z795,Z795⟩,Z1514,(R u110 (R u106 Z2374 106) 110),Z3276⟩⟩,⟨⟨⟨Z152,Z3596,Z152,Z152⟩,⟨Z1016,Z4098,Z1016,Z1016⟩,(R Z1654 u128 128),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z460,Z3793,Z460,Z460⟩,(R u85 Z1159 85),(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z671,(R Z3934 u76 76),Z671,Z671⟩,Z1370,(R u110 (R u106 Z2161 106) 110),Z3105⟩,⟨⟨Z830,Z4015,Z830,Z830⟩,Z1541,Z2409,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,Z4040,Z923,Z923⟩,Z1570,Z2435⟩,⟨⟨Z287,Z3661,Z287,Z287⟩,⟨(R u85 Z1060 85),Z4141,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u106 (R u100 Z1753 100) 106),(R u100 Z2693 100)⟩,⟨⟨Z518,Z3864,Z518,Z518⟩,(R u120 Z1217 120),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z755,Z3959,Z755,Z755⟩,Z1433,(R u44 Z2242 44),(R Z3182 u46 46)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z4059,Z954,Z954⟩,Z1592,Z2565⟩,⟨⟨Z336,Z3725,Z336,Z336⟩,⟨(R u21 Z1085 21),Z4161,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1811,(R u120 Z2791 120)⟩,⟨⟨Z557,Z3896,Z557,Z557⟩,(R u57 Z1248 57),Z2026,(R u57 Z3000 57)⟩,⟨⟨Z782,Z3979,Z782,Z782⟩,(R u85 Z1493 85),(R u110 Z2359 110),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z4083,Z985,Z985⟩,(R Z1631 u28 28),Z2641⟩,⟨⟨Z404,Z3775,Z404,Z404⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120)⟩,⟨⟨Z622,(R Z3920 u76 76),Z622,Z622⟩,(R Z1336 u122 122),(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨⟨Z806,Z4000,Z806,Z806⟩,Z1518,Z2385,Z3317⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3614,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z4102,Z1023,Z1023⟩,(R Z1658 u128 128),(R u100 Z2676 100)⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,(R u85 Z1170 85),(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z697 u46 46),(R Z3939 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1377,(R u44 Z2175 44),(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4019,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1547,Z2414,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,Z4026,Z883,Z883⟩,Z1556,Z2420⟩,⟨⟨(R u100 Z180 100),Z3620,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1030,Z4128,Z1030,Z1030⟩,(R u37 (R u1 Z1678 1) 37),Z2682⟩,⟨⟨(R u106 Z492 106),Z3833,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1188,(R u110 (R u101 Z1936 101) 110),(R u57 Z2919 57)⟩,⟨⟨Z724,Z3944,Z724,Z724⟩,Z1390,Z2214,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z4045,Z929,Z929⟩,Z1579,(R u110 Z2465 110)⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1068 85),Z4147,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1784,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z524,Z3875,Z524,Z524⟩,(R u120 Z1223 120),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z771,Z3964,Z771,Z771⟩,(R Z1445 u76 76),(R u37 Z2291 37),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z4065,Z967,Z967⟩,Z1599,(R Z2589 u122 122)⟩,⟨⟨Z363,Z3735,Z363,Z363⟩,(R u85 Z1105 85),(R u100 Z1854 100),Z2804⟩,⟨⟨(R Z563 u76 76),Z3903,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u121 Z1274 121),(R u120 Z2045 120),(R u57 Z3011 57)⟩,⟨⟨Z787,Z3984,Z787,Z787⟩,Z1504,(R u110 (R u106 Z2367 106) 110),Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,Z1638,Z2646⟩,⟨⟨(R u1 Z415 1),Z3783,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1142 21),(R u101 Z1894 101),(R u120 Z2886 120)⟩,⟨⟨Z647,(R Z3925 u76 76),Z647,Z647⟩,Z1341,(R Z2086 u42 42),(R u44 Z3069 44)⟩,⟨⟨Z817,Z4006,Z817,Z817⟩,Z1530,Z2392,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z4031,Z899,Z899⟩,Z1560,Z2426⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨Z1037,Z4133,Z1037,Z1037⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120)⟩,⟨⟨(R u106 Z504 106),Z3854,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1199,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨Z737,Z3948,Z737,Z737⟩,Z1421,(R Z2219 u108 108),Z3155⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4050,Z934,Z934⟩,Z1584,(R u121 Z2516 121)⟩,⟨⟨Z309,Z3703,Z309,Z309⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,(R u120 Z1227 120),(R u101 Z1997 101),(R u57 Z2947 57)⟩,⟨⟨Z775,Z3968,Z775,Z775⟩,(R u21 Z1461 21),(R u110 (R u101 Z2310 101) 110),Z3232⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,Z4071,Z971,Z971⟩,Z1606,Z2601⟩,⟨⟨Z378,Z3753,Z378,Z378⟩,(R u85 Z1109 85),(R (R u100 Z1866 100) u108 108),(R Z2829 u56 56)⟩,⟨⟨(R u44 Z574 44),Z3909,(R u44 Z574 44),(R u44 Z574 44)⟩,(R Z1309 u28 28),(R u120 (R u100 Z2049 100) 120),(R u57 Z3015 57)⟩,⟨⟨Z791,Z3988,Z791,Z791⟩,Z1511,(R u110 Z2371 110),Z3270⟩⟩,⟨⟨⟨Z146,Z3577,Z146,Z146⟩,⟨(R Z1013 u28 28),Z4093,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1646,Z2656⟩,⟨⟨(R u65 Z443 65),Z3789,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,(R u101 Z1901 101),(R u120 Z2901 120)⟩,⟨⟨(R Z666 u69 69),(R Z3931 u76 76),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1365 u28 28),(R u121 Z2102 121),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z824 u76 76),Z4012,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1538,Z2401,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4035,Z920,Z920⟩,Z1565,Z2430⟩,⟨⟨(R Z270 u5 5),Z3645,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,(R u100 Z1750 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,Z1213,(R u37 Z1961 37),(R u57 Z2929 57)⟩,⟨⟨Z747,Z3954,Z747,Z747⟩,Z1427,(R u44 Z2229 44),(R Z3179 u46 46)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z944,Z4056,Z944,Z944⟩,Z1588,Z2560⟩,⟨⟨Z333,Z3721,Z333,Z333⟩,⟨(R u21 Z1080 21),Z4158,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u100 Z1801 100),(R Z2776 u56 56)⟩,⟨⟨Z554,Z3885,Z554,Z554⟩,(R u57 Z1239 57),Z2009,(R u57 Z2953 57)⟩,⟨⟨Z779,Z3974,Z779,Z779⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3236⟩⟩,⟨⟨⟨Z113,Z3545,Z113,Z113⟩,⟨Z982,Z4076,Z982,Z982⟩,(R Z1627 u28 28),Z2619⟩,⟨⟨Z401,Z3762,Z401,Z401⟩,Z1128,(R (R u100 Z1870 100) u108 108),(R u120 Z2839 120)⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1313,(R u120 (R u100 Z2054 100) 120),(R u121 Z3029 121)⟩,⟨⟨Z796,Z3997,Z796,Z796⟩,Z1515,(R u110 Z2375 110),Z3277⟩⟩,⟨⟨⟨Z155,Z3608,Z155,Z155⟩,⟨Z1020,Z4099,Z1020,Z1020⟩,(R Z1655 u128 128),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z462,Z3797,Z462,Z462⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨⟨Z672,(R Z3935 u76 76),Z672,Z672⟩,Z1373,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4016,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1542,Z2411,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4041,Z924,Z924⟩,Z1571,(R u44 Z2442 44)⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,⟨(R u85 Z1061 85),Z4142,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u100 Z1754 100),Z2700⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,(R u120 Z1218 120),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨⟨Z756,Z3960,Z756,Z756⟩,Z1435,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z956,Z4060,Z956,Z956⟩,Z1595,Z2566⟩,⟨⟨Z343,Z3726,Z343,Z343⟩,⟨(R u21 Z1086 21),Z4165,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1817,(R u120 Z2792 120)⟩,⟨⟨Z558,Z3897,Z558,Z558⟩,(R u57 Z1251 57),(R (R Z2034 u36 36) u56 56),(R u57 Z3001 57)⟩,⟨⟨Z783,Z3980,Z783,Z783⟩,Z1496,(R u110 (R u106 Z2361 106) 110),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z4084,Z988,Z988⟩,(R Z1632 u28 28),Z2642⟩,⟨⟨Z405,Z3776,Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1889 101),Z2849⟩,⟨⟨Z631,(R Z3921 u76 76),Z631,Z631⟩,(R Z1337 u122 122),Z2064,(R u121 Z3039 121)⟩,⟨⟨Z807,Z4001,Z807,Z807⟩,Z1519,Z2386,Z3318⟩⟩,⟨⟨⟨Z173,Z3615,Z173,Z173⟩,⟨Z1024,Z4124,Z1024,Z1024⟩,Z1659,(R u120 Z2678 120)⟩,⟨⟨Z473,Z3821,Z473,Z473⟩,(R u85 Z1171 85),(R u37 Z1915 37),(R u57 Z2914 57)⟩,⟨⟨(R u110 Z707 110),Z3940,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1384,(R u44 Z2177 44),(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4020,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1550,Z2415,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z4027,Z894,Z894⟩,Z1557,Z2421⟩,⟨⟨(R u100 Z183 100),Z3632,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1032,Z4130,Z1032,Z1032⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2683 100)⟩,⟨⟨(R u106 Z495 106),Z3835,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1190,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z731,Z3945,Z731,Z731⟩,Z1391,Z2215,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,Z4047,Z930,Z930⟩,Z1580,(R u110 Z2476 110)⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R u85 Z1069 85),Z4148,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1785,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,(R u120 Z1224 120),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z772,Z3965,Z772,Z772⟩,(R Z1446 u76 76),(R u37 Z2294 37),Z3211⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z4066,Z968,Z968⟩,Z1600,(R Z2591 u122 122)⟩,⟨⟨Z365,Z3737,Z365,Z365⟩,(R u85 Z1106 85),(R u100 Z1857 100),Z2806⟩,⟨⟨Z566,Z3904,Z566,Z566⟩,(R u121 Z1277 121),Z2046,(R u57 Z3012 57)⟩,⟨⟨Z788,Z3985,Z788,Z788⟩,Z1506,(R u110 (R u106 Z2368 106) 110),Z3265⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,Z1640,Z2647⟩,⟨⟨(R u1 Z417 1),Z3784,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1143 21),(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨Z648,(R Z3926 u76 76),Z648,Z648⟩,(R Z1362 u28 28),(R u121 (R u106 Z2093 106) 121),(R Z3074 u28 28)⟩,⟨⟨Z818,Z4007,Z818,Z818⟩,Z1532,Z2394,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4032,Z901,Z901⟩,Z1561,Z2427⟩,⟨⟨Z258,Z3641,Z258,Z258⟩,⟨Z1038,Z4134,Z1038,Z1038⟩,Z1712,(R u100 Z2687 100)⟩,⟨⟨(R u106 Z505 106),Z3858,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1204 u56 56),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z740,Z3951,Z740,Z740⟩,Z1422,(R Z2220 u108 108),Z3158⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4051,Z936,Z936⟩,Z1585,Z2537⟩,⟨⟨Z318,Z3716,Z318,Z318⟩,⟨(R u21 Z1077 21),Z4153,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1798 100),Z2753⟩,⟨⟨Z534,Z3881,Z534,Z534⟩,(R u120 Z1228 120),(R u101 Z1998 101),(R u57 Z2948 57)⟩,⟨⟨Z776,Z3971,Z776,Z776⟩,Z1470,(R u110 (R u101 Z2311 101) 110),Z3233⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,Z4072,Z972,Z972⟩,Z1608,Z2615⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,(R u85 Z1110 85),(R u100 Z1867 100),(R Z2830 u56 56)⟩,⟨⟨(R u44 Z578 44),Z3913,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1310 u28 28),(R u120 Z2051 120),(R u121 Z3026 121)⟩,⟨⟨Z793,Z3990,Z793,Z793⟩,Z1512,(R u110 (R u106 Z2372 106) 110),Z3271⟩⟩,⟨⟨⟨Z147,Z3578,Z147,Z147⟩,⟨(R Z1014 u28 28),Z4094,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1649,Z2662⟩,⟨⟨Z455,Z3791,Z455,Z455⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120)⟩,⟨⟨(R Z669 u69 69),(R Z3932 u76 76),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1366 u28 28),(R u121 Z2106 121),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z825 u76 76),Z4013,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1539,Z2402,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4036,Z921,Z921⟩,Z1566,Z2432⟩,⟨⟨(R Z272 u5 5),Z3649,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1044 21),Z4139,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1751 100),(R u120 Z2691 120)⟩,⟨⟨Z515,Z3862,Z515,Z515⟩,(R u120 Z1215 120),(R u37 Z1962 37),(R u121 Z2935 121)⟩,⟨⟨Z749,Z3956,Z749,Z749⟩,Z1429,(R u44 Z2230 44),Z3180⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z945,Z4057,Z945,Z945⟩,Z1589,Z2562⟩,⟨⟨Z334,Z3722,Z334,Z334⟩,⟨(R u21 Z1081 21),Z4159,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1808,(R Z2777 u56 56)⟩,⟨⟨Z555,Z3886,Z555,Z555⟩,(R u57 Z1242 57),Z2011,(R u57 Z2955 57)⟩,⟨⟨Z780,Z3976,Z780,Z780⟩,(R u85 Z1487 85),(R u110 (R u106 Z2356 106) 110),Z3237⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,Z4077,Z983,Z983⟩,(R Z1628 u28 28),Z2620⟩,⟨⟨Z402,Z3763,Z402,Z402⟩,Z1129,(R u37 Z1873 37),(R u120 Z2840 120)⟩,⟨⟨Z619,(R Z3918 u76 76),Z619,Z619⟩,(R Z1314 u28 28),(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨⟨Z797,Z3998,Z797,Z797⟩,Z1516,(R u110 Z2379 110),Z3280⟩⟩,⟨⟨⟨Z158,Z3610,Z158,Z158⟩,⟨Z1021,Z4100,Z1021,Z1021⟩,(R Z1656 u128 128),(R u120 Z2674 120)⟩,⟨⟨Z465,Z3817,Z465,Z465⟩,(R u85 Z1167 85),(R u37 Z1909 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z692,(R Z3937 u76 76),Z692,Z692⟩,Z1374,Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4017,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1543,Z2412,Z3347⟩⟩⟩,⟨⟨⟨⟨Z35,Z3447,Z35,Z35⟩,⟨Z925,Z4042,Z925,Z925⟩,Z1572,(R u44 Z2452 44)⟩,⟨⟨Z289,Z3665,Z289,Z289⟩,⟨(R u85 Z1062 85),Z4143,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z520,Z3868,Z520,Z520⟩,Z1219,(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z757,Z3961,Z757,Z757⟩,Z1438,(R u44 (R (R Z2247 u36 36) u42 42) 44),(R Z3184 u46 46)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z957,Z4062,Z957,Z957⟩,Z1596,Z2580⟩,⟨⟨Z345,Z3727,Z345,Z345⟩,⟨Z1102,Z4166,Z1102,Z1102⟩,(R u100 Z1847 100),(R u120 Z2793 120)⟩,⟨⟨(R Z559 u76 76),Z3898,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u121 Z1265 121),(R u100 Z2042 100),(R u57 Z3002 57)⟩,⟨⟨Z784,Z3981,Z784,Z784⟩,Z1500,(R u110 (R u106 Z2362 106) 110),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z4085,Z989,Z989⟩,Z1634,Z2643⟩,⟨⟨Z406,Z3778,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z1890 101),Z2850⟩,⟨⟨(R Z643 u5 5),(R Z3922 u76 76),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1338 u122 122),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨Z811,Z4002,Z811,Z811⟩,Z1520,Z2388,Z3319⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3616,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1027,Z4125,Z1027,Z1027⟩,(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z476,Z3823,Z476,Z476⟩,Z1180,(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨(R u110 Z710 110),Z3941,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1385,(R u44 Z2179 44),(R u57 Z3124 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4021,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1551,Z2416,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3395,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4028,Z896,Z896⟩,Z1558,Z2424⟩,⟨⟨(R u100 Z186 100),Z3633,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1033,Z4131,Z1033,Z1033⟩,(R u101 (R u65 Z1698 65) 101),(R u120 Z2684 120)⟩,⟨⟨Z502,Z3840,Z502,Z502⟩,Z1193,(R u110 (R u101 Z1939 101) 110),(R u57 Z2922 57)⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,Z1392,(R Z2217 u108 108),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4048,Z932,Z932⟩,Z1582,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z305,Z3694,Z305,Z305⟩,⟨(R u85 Z1073 85),Z4149,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,Z1225,(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z773,Z3966,Z773,Z773⟩,(R u21 Z1449 21),(R Z2299 u46 46),Z3219⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z4069,Z969,Z969⟩,Z1603,(R Z2593 u122 122)⟩,⟨⟨Z369,Z3739,Z369,Z369⟩,(R u85 Z1107 85),(R u100 Z1860 100),Z2823⟩,⟨⟨(R u44 Z569 44),Z3905,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1288,(R u120 Z2047 120),(R u57 Z3013 57)⟩,⟨⟨Z789,Z3986,Z789,Z789⟩,Z1507,(R u110 Z2369 110),Z3267⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨(R Z1010 u28 28),Z4090,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1643,Z2649⟩,⟨⟨(R u65 Z434 65),Z3786,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),(R u101 Z1896 101),(R u120 Z2891 120)⟩,⟨⟨Z656,(R Z3927 u76 76),Z656,Z656⟩,(R Z1363 u28 28),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z819,Z4008,Z819,Z819⟩,Z1533,Z2398,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4033,Z903,Z903⟩,Z1562,Z2428⟩,⟨⟨Z261,Z3642,Z261,Z261⟩,⟨Z1039,Z4135,Z1039,Z1039⟩,(R (R Z1734 u36 36) u42 42),Z2688⟩,⟨⟨(R Z506 u76 76),Z3859,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1424,(R Z2221 u108 108),Z3167⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z4052,Z941,Z941⟩,Z1586,Z2541⟩,⟨⟨(R Z323 u5 5),Z3718,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1078 21),Z4156,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u100 Z1799 100),Z2770⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,Z1229,(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨Z777,Z3972,Z777,Z777⟩,(R u85 Z1475 85),(R u101 Z2313 101),Z3234⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4073,Z979,Z979⟩,Z1609,Z2616⟩,⟨⟨Z396,Z3758,Z396,Z396⟩,(R u85 Z1111 85),(R (R u100 Z1868 100) u108 108),(R u120 Z2837 120)⟩,⟨⟨(R u44 Z583 44),Z3915,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1311 u28 28),Z2052,(R u121 Z3027 121)⟩,⟨⟨Z794,Z3991,Z794,Z794⟩,Z1513,(R u110 (R u106 Z2373 106) 110),Z3274⟩⟩,⟨⟨⟨Z149,Z3579,Z149,Z149⟩,⟨(R Z1015 u28 28),Z4097,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1653,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z459,Z3792,Z459,Z459⟩,(R u85 Z1157 85),Z1905,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z670 u69 69),(R Z3933 u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1367,(R u121 Z2109 121),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z826 u76 76),Z4014,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1540,Z2404,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4037,Z922,Z922⟩,Z1569,Z2434⟩,⟨⟨Z284,Z3651,Z284,Z284⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4140,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u106 (R u100 Z1752 100) 106),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z517,Z3863,Z517,Z517⟩,Z1216,(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨Z753,Z3958,Z753,Z753⟩,Z1431,(R u44 Z2233 44),(R Z3181 u46 46)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z946,Z4058,Z946,Z946⟩,Z1591,Z2563⟩,⟨⟨Z335,Z3724,Z335,Z335⟩,⟨(R u21 Z1083 21),Z4160,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1809,(R u120 Z2790 120)⟩,⟨⟨Z556,(R Z3895 u76 76),Z556,Z556⟩,(R u57 Z1245 57),Z2020,Z2999⟩,⟨⟨Z781,Z3978,Z781,Z781⟩,(R u85 Z1490 85),(R u110 Z2358 110),Z3257⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,Z4078,Z984,Z984⟩,(R Z1629 u28 28),Z2630⟩,⟨⟨Z403,Z3764,Z403,Z403⟩,(R u21 Z1130 21),(R u37 Z1879 37),(R u120 Z2841 120)⟩,⟨⟨Z621,(R Z3919 u76 76),Z621,Z621⟩,Z1328,(R u120 (R u100 Z2056 100) 120),(R u121 Z3037 121)⟩,⟨⟨Z805,Z3999,Z805,Z805⟩,Z1517,Z2382,Z3283⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3613,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1022,Z4101,Z1022,Z1022⟩,(R Z1657 u128 128),Z2675⟩,⟨⟨Z470,Z3818,Z470,Z470⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z694 u46 46),(R Z3938 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1375,(R u44 Z2171 44),(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4018,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1544,Z2413,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4043,Z926,Z926⟩,Z1573,(R Z2459 u46 46)⟩,⟨⟨Z292,Z3666,Z292,Z292⟩,⟨(R u85 Z1064 85),Z4145,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z521,Z3873,Z521,Z521⟩,Z1220,(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨⟨Z758,Z3962,Z758,Z758⟩,(R Z1441 u76 76),Z2276,(R u110 Z3192 110)⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨Z959,Z4063,Z959,Z959⟩,Z1597,Z2583⟩,⟨⟨(R Z348 u69 69),Z3729,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1103 85),Z4167,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u100 Z1848 100),(R u120 Z2794 120)⟩,⟨⟨(R Z560 u76 76),Z3899,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u121 Z1268 121),(R u120 (R u100 Z2043 100) 120),(R u57 Z3003 57)⟩,⟨⟨Z785,Z3982,Z785,Z785⟩,Z1501,(R u110 Z2365 110),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4086,Z993,Z993⟩,Z1635,Z2644⟩,⟨⟨(R u1 Z408 1),Z3780,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u101 Z1891 101),Z2852⟩,⟨⟨(R Z644 u5 5),(R Z3923 u76 76),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1339 u122 122),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨Z812,Z4003,Z812,Z812⟩,Z1527,Z2390,Z3321⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3618,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1028,Z4126,Z1028,Z1028⟩,(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120)⟩,⟨⟨(R Z481 u42 42),Z3825,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1182,(R u110 (R u101 Z1933 101) 110),(R u57 Z2917 57)⟩,⟨⟨(R u110 Z717 110),Z3942,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1388,Z2196,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4024,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1553,Z2417,Z3384⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
