import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2751003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 15637815465) (lf 122610110881991) (lf 679987)) (node (node (lf 15944059559941) (lf 125355600674856) (lf 15944059559941) (lf 15944059559941)) (lf 1405189057927249944) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 117110136316053) (lf 15772336214) (lf 117110136316053) (lf 117110136316053)) (lf 56629748359175) (lf 9371950412022486253726) (lf 3309875)) (node (lf 14966595743) (lf 13758931085) (lf 16712016103) (lf 3506533))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 53332287332425) (lf 8523800679)) (node (node (lf 43433863667727) (lf 15772057652) (lf 43433863667727) (lf 43433863667727)) (lf 68723570810909) (lf 123709890928797) (lf 3326211)) (node (node (lf 84628054144109948558278664) (lf 15435915366) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 57729796874311) (lf 141302345474257) (lf 3547567)) (node (lf 2214830097) (lf 14966972615) (lf 1925227) (lf 3342703))) (node (node (node (lf 1543577607) (lf 13087522846) (lf 1543577607) (lf 1543577607)) (lf 3288719377) (lf 123709622509721) (lf 68727732019293)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1597507) (lf 69825498701911) (lf 3227927)) (node (lf 10404369013426366930962) (lf 7969930299079227113608) (lf 13134568226422340206660) (lf 3391821)) (node (lf 1008894837821505680) (lf 14027432137) (lf 16980484269) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 14227767331) (lf 84122371432583) (lf 84122371432583)) (lf 4094074917) (lf 9150593986187708924056) (lf 141304358887647)) (node (node (lf 29139004465157) (lf 136352864600136) (lf 29139004465157) (lf 29139004465157)) (lf 97926681115943859833552900) (lf 123710025162959) (lf 3178789)) (node (lf 88521223348365) (lf 1053962173398220994) (lf 16040911047) (lf 3539287)) (node (lf 99517413499013) (lf 48933972254741) (lf 17248690353) (lf 98965710602256)))) (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 876603) (lf 122060287959238) (lf 2040021)) (node (node (lf 86321394720901) (lf 136350717116456) (lf 86321394720901) (lf 86321394720901)) (lf 12685107355) (lf 51132995575837) (lf 17249050873)) (node (node (lf 17044108140551) (lf 125359358771296) (lf 17044108140551) (lf 17044108140551)) (lf 98531217785703672605851654) (lf 106390194929471084095537232) (lf 3506485)) (node (lf 1318945) (lf 6376005711) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 48933972287513) (lf 8658034793)) (node (node (lf 113810124972175) (lf 13422362691) (lf 113810124972175) (lf 113810124972175)) (lf 139100906021021) (lf 139103053717709) (lf 3514795)) (node (node (lf 119307817394313) (lf 139653412798566) (lf 119307817394313) (lf 119307817394313)) (lf 99135754527523827993837576) (lf 141302345375905) (lf 3227975)) (node (lf 53328528744465) (lf 1712209) (lf 1007723) (lf 3539315))) (node (node (node (lf 9666409158693288476679) (lf 123155906297886) (lf 9666409158693288476679) (lf 9666409158693288476679)) (lf 11215841098488869093392) (lf 123709622493385) (lf 14020102025499227553852)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (lf 811075) (lf 69825498701855) (lf 3408153)) (node (lf 102814874558611) (lf 8560262142083443753096) (lf 13134568226422339960868) (lf 3342673)) (node (lf 1351717) (lf 15101206729) (lf 1957999) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 11363464594523139899412) (lf 6376087579) (lf 2105473)) (node (node (lf 83417800140907063963435012) (lf 123159530176596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 125908377215173) (lf 123710025097375) (lf 3375401)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 57731273498697) (lf 3318163)) (node (lf 1384583) (lf 12544182333624451366932) (lf 1153052362329948336) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 48934106603593) (lf 2072757)) (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 8389107771) (lf 105181121517887267174711324) (lf 3162371)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 118210990497927) (lf 106390194929471083827036192) (lf 3391803)) (node (lf 53328528793629) (lf 7449731143) (lf 15638241449) (lf 3178861))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 66526963769369) (lf 17249018073)) (node (node (lf 44533509398543) (lf 14362001475) (lf 44533509398543) (lf 44533509398543)) (lf 851282596235411612) (lf 9298167940976811344028) (lf 3522823)) (node (node (lf 118757524668552) (lf 16913358972) (lf 118757524668552) (lf 118757524668552)) (lf 110514274869385) (lf 9445746397716005126304) (lf 3457353)) (node (lf 88521357631633) (lf 12396576851988690042896) (lf 68726792429645) (lf 3424633))) (node (node (node (lf 1171591) (lf 15771877406) (lf 1171591) (lf 1171591)) (lf 11879653521) (lf 136903762026649) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 46734412161093) (lf 69825364418639) (lf 3293467)) (node (lf 981886983952629915) (lf 1679555) (lf 61029942616135) (lf 3473749)) (node (lf 55528894275589) (lf 5839167571) (lf 13503516619794991923246) (lf 3441023))) (node (node (node (lf 92919001325701) (lf 17046683683) (lf 92919001325701) (lf 92919001325701)) (lf 991285) (lf 122060556427418) (lf 70927023808609)) (node (node (lf 117108257235091) (lf 15772319828) (lf 117108257235091) (lf 117108257235091)) (lf 8412634141899923931268) (lf 140202699612319) (lf 3260715)) (node (lf 1302559) (lf 7315628109) (lf 57731273269289) (lf 3473761)) (node (lf 1384489) (lf 990910679573102740) (lf 974947) (lf 136349106503696)))) (node (node (node (node (lf 106662426886276) (lf 86871887822876) (lf 106662426886276) (lf 106662426886276)) (lf 3288702989) (lf 66526963769431) (lf 1135043460841767092)) (node (node (lf 17043571204103) (lf 123157382692916) (lf 17043571204103) (lf 17043571204103)) (lf 8389107765) (lf 139103053766869) (lf 3252619)) (node (node (lf 18143619768341) (lf 15772450916) (lf 18143619768341) (lf 18143619768341)) (lf 8486466157489704943750) (lf 123710025113761) (lf 3440961)) (node (lf 53328528793617) (lf 14027448519) (lf 16712016041) (lf 3211631))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 136903762043093) (lf 8389615675)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 17114292383) (lf 53332690034775) (lf 3178773)) (node (node (lf 17044376608787) (lf 139654620758136) (lf 17044376608787) (lf 17044376608787)) (lf 128107668971721) (lf 1876069) (lf 3244363)) (node (lf 88521223381137) (lf 15101206735) (lf 16980484325) (lf 3539321))) (node (node (node (lf 40133315338247) (lf 11274616867) (lf 40133315338247) (lf 40133315338247)) (lf 1482805) (lf 136903761928345) (lf 14093889002893577470046)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (lf 55530236715013) (lf 105785658228184424664121374) (lf 3359007)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 13208400242012188368966) (lf 3408215)) (node (lf 125905692598437) (lf 1744981) (lf 1144045712696983758) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 109962437656616) (lf 110511187435657) (lf 110511187435657)) (lf 335897) (lf 68725718605909) (lf 8658067577)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 47834058006599) (lf 8265145767599913156766) (lf 3244337)) (node (lf 10551960966121102983182) (lf 14027432133) (lf 66527500509225) (lf 3375461)) (node (lf 11879653541) (lf 103366625961301253300994070) (lf 1007699) (lf 10200834072))))) (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 15637749897) (lf 122060287959238) (lf 13651140118577370775602)) (node (node (lf 24740957921293) (lf 126455112319016) (lf 24740957921293) (lf 24740957921293)) (lf 1531963) (lf 53332555767837) (lf 17249067257)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 56630687948871) (lf 1843297) (lf 3375413)) (node (lf 10671579279) (lf 14832738445) (lf 15638257865) (lf 3539301))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (lf 7315365933) (lf 66526963769429) (lf 8523800663)) (node (node (lf 9961593105863934074886) (lf 136351522422836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570745373) (lf 139103322218701) (lf 3350935)) (node (node (lf 88520954912905) (lf 15772467302) (lf 88520954912905) (lf 88520954912905)) (lf 57729796874309) (lf 123709890896033) (lf 3178821)) (node (lf 53328528777233) (lf 16040714439) (lf 893035) (lf 3482023))) (node (node (node (lf 1543626759) (lf 109961766567966) (lf 1543626759) (lf 1543626759)) (lf 3288703017) (lf 136903762043081) (lf 70926889492573)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 565315) (lf 53332690001951) (lf 3277079)) (node (lf 87421711769747) (lf 8560226109437932765320) (lf 13134568226422340206628) (lf 3359055)) (node (lf 303139) (lf 114912724066449) (lf 15906480301) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 4094074901) (lf 1794139) (lf 17249067231)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 117111747322053) (lf 140202833862871) (lf 3227941)) (node (lf 121506840682637) (lf 1679437) (lf 130857454854342) (lf 3178845)) (node (lf 810742502202318980) (lf 51132995510293) (lf 1153052362330144976) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 14899929286) (lf 2039989)) (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 1532059) (lf 68725718556701) (lf 17249050849)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 98531217821735768159698950) (lf 106389051217826615441096736) (lf 3522869)) (node (lf 18144022470681) (lf 7449747535) (lf 128108608430249) (lf 3457383))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 66526426865689) (lf 8121032793)) (node (node (lf 113259362508934) (lf 13423370312) (lf 113259362508934) (lf 113259362508934)) (lf 103915996946589) (lf 121510330736797) (lf 3547567)) (node (node (lf 87971199090824) (lf 16643981419) (lf 87971199090824) (lf 87971199090824)) (lf 99135754527527676485877768) (lf 9445746397716005191888) (lf 3375433)) (node (lf 6509830169) (lf 53331750412361) (lf 1941739) (lf 3252619))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (lf 97318390276241) (lf 123709622493337) (lf 14020102025499227422780)) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (lf 1614019) (lf 69825364451415) (lf 3162395)) (node (lf 120407060603027) (lf 745549) (lf 15369543845) (lf 3375445)) (node (lf 55528894308389) (lf 14027399313) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 103366241058964) (lf 14967087323) (lf 70927023841401)) (node (node (lf 83418980732527781374738436) (lf 125358553464916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 117111478853765) (lf 140202833862815) (lf 3162411)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 57731273498665) (lf 3375457)) (node (lf 1892521) (lf 12544200348022960848916) (lf 1153052362061512880) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 15704998060) (lf 66526426882133) (lf 1876181)) (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860061) (lf 123709890978005) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 138553498501216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 127008023109831) (lf 106390194929469984315408416) (lf 3350935)) (node (lf 2214846489) (lf 7449862223) (lf 136904835899561) (lf 3195245))) (node (node (node (lf 11074117765) (lf 15771861020) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 66526426767385) (lf 140754200363224)) (node (node (lf 44533509398541) (lf 14362894422) (lf 44533509398541) (lf 44533509398541)) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 3178765)) (node (node (lf 118757994471560) (lf 17046683755) (lf 118757994471560) (lf 118757994471560)) (lf 119311039013063) (lf 9445746397715736690848) (lf 3490121)) (node (lf 123705863954589) (lf 123709085573321) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 97318323159184) (lf 136904298930377) (lf 2089087)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 55530505183301) (lf 52232641437727) (lf 3326235)) (node (lf 981886983952621714) (lf 1794253) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 88253503491431971867082756) (lf 6107603027) (lf 17114718439) (lf 3473791))) (node (node (node (lf 110511187370117) (lf 98967321215016) (lf 110511187370117) (lf 110511187370117)) (lf 3557105689) (lf 1810525) (lf 8658083961)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 8412670170696942895236) (lf 140202699579599) (lf 3309867)) (node (lf 52228882915351) (lf 6241755149) (lf 66527500738633) (lf 3490145)) (node (lf 3288670245) (lf 1761367) (lf 974931) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 53332287348761) (lf 8523817079)) (node (node (lf 25840603766799) (lf 125356405981236) (lf 25840603766799) (lf 25840603766799)) (lf 4094009373) (lf 121510733455517) (lf 3260675)) (node (node (lf 13745439023113) (lf 136354743648356) (lf 13745439023113) (lf 13745439023113)) (lf 1646665) (lf 141302345490593) (lf 3473729)) (node (lf 6509830175) (lf 14966989007) (lf 15638012073) (lf 3244399))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 119311441764505) (lf 8523833435)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 2089119) (lf 69825498701915) (lf 3293461)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 119311039013001) (lf 59930162520133) (lf 3260747)) (node (lf 123705863938201) (lf 123709085573265) (lf 15906676941) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 12080021539) (lf 40133852209159) (lf 40133852209159)) (lf 3557187621) (lf 9150593986187843240136) (lf 14093889002893577404510)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 55531042086981) (lf 123710025195735) (lf 3408159)) (node (lf 85837127663781805736230924) (lf 1925327) (lf 13208400242012121219142) (lf 3424599)) (node (lf 99517145063557) (lf 51133264076883) (lf 16040960209) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 991273) (lf 51133398294557) (lf 8658067553)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 56630151028807) (lf 9371954918371161194654) (lf 3309873)) (node (lf 10551960966121102950414) (lf 14832771277) (lf 13282196222757368004648) (lf 3391845)) (node (lf 11342749833) (lf 103367511432038939215151126) (lf 1007667) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (lf 1044931881915941000) (lf 14899937495) (lf 2072825)) (node (node (lf 42333143965709) (lf 11275165736) (lf 42333143965709) (lf 42333143965709)) (lf 11585104750433446281242) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 7822230220957683957892) (lf 138552827412566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 47834057990151) (lf 53332690051161) (lf 3391797)) (node (lf 14966579343) (lf 8707854109071898083468) (lf 15638257833) (lf 3359079))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 53332287332377) (lf 7986798679)) (node (node (lf 87420906365063) (lf 138550545711156) (lf 87420906365063) (lf 87420906365063)) (lf 103916399665309) (lf 123709890863261) (lf 3416479)) (node (node (lf 119307817394325) (lf 136354877866086) (lf 119307817394325) (lf 119307817394325)) (lf 99135754527527676485877828) (lf 123709622460577) (lf 3227973)) (node (lf 6509830173) (lf 13893165199) (lf 909419) (lf 3359091))) (node (node (node (lf 4764852231) (lf 116558836432926) (lf 4764852231) (lf 4764852231)) (lf 3288702993) (lf 119311441666201) (lf 68726792364093)) (node (node (lf 1543675923) (lf 1925315) (lf 1543675923) (lf 1543675923)) (lf 581699) (lf 69825498701903) (lf 3293463)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 13134550210374361710628) (lf 3178833)) (node (lf 417827) (lf 15101206733) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (lf 3557072917) (lf 6376104027) (lf 17114718431)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 125907840344261) (lf 123710025162911) (lf 3309861)) (node (lf 6936696433977169445004) (lf 5436448837) (lf 1908841) (lf 3277149)) (node (lf 1026915284316102788) (lf 12544200349672429731908) (lf 1153052362330144944) (lf 109960827043856)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1777753) (lf 2072805)) (node (node (lf 112710479126669) (lf 139649252048936) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 68725718491165) (lf 17249018081)) (node (node (lf 47830433718279) (lf 15033262176) (lf 47830433718279) (lf 47830433718279)) (lf 118211393167559) (lf 106390194929471084095537184) (lf 3227961)) (node (lf 18144022470673) (lf 5436465167) (lf 16712016101) (lf 3506535))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 66526963769417) (lf 13872528070710259417176)) (node (node (lf 113260302033030) (lf 14227767363) (lf 113260302033030) (lf 113260302033030)) (lf 139100905971885) (lf 139103053652125) (lf 3358983)) (node (node (lf 972865490711117960) (lf 16644923512) (lf 972865490711117960) (lf 972865490711117960)) (lf 99135754527527676485861384) (lf 8302034753247350751392) (lf 3408201)) (node (lf 6509830161) (lf 53331750395977) (lf 1958123) (lf 3375481))) (node (node (node (lf 1122439) (lf 126454441230366) (lf 1122439) (lf 1122439)) (lf 11879686313) (lf 136903762026697) (lf 14020088513050138345532)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 1630403) (lf 52232909938719) (lf 3244315)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 1062977070777794724) (lf 3391829)) (node (lf 55528088969221) (lf 15101206673) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 16643981347) (lf 92918464454789) (lf 92918464454789)) (lf 434217) (lf 14832853147) (lf 70927023841377)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 125907571875973) (lf 140202699612375) (lf 3195179)) (node (lf 8117414155484147122316) (lf 6241755205) (lf 66527500755017) (lf 3408225)) (node (lf 1892487) (lf 12544200349672429617172) (lf 1153051262549885104) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 48934106603545) (lf 1876149)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094074925) (lf 139103322218715) (lf 3195139)) (node (node (lf 10256777027746147745798) (lf 139653010145376) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7896134315035445444742) (lf 123710025179345) (lf 3375425)) (node (lf 53328528793625) (lf 7449731087) (lf 128108474212521) (lf 3309933))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 123709622509781) (lf 8523849851)) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532063) (lf 9298167940976408625308) (lf 3244303)) (node (node (lf 972865490711117960) (lf 17047576702) (lf 972865490711117960) (lf 972865490711117960)) (lf 114912455598217) (lf 9445746396616225063072) (lf 3162443)) (node (lf 88521357598865) (lf 14027448521) (lf 13429720636300764741676) (lf 3473785))) (node (node (node (lf 1630343) (lf 138549069316126) (lf 1630343) (lf 1630343)) (lf 3959857203) (lf 123709622395033) (lf 115457138711704186634747998)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 55531042054213) (lf 69825364418591) (lf 3440925)) (node (lf 1286173) (lf 1925325) (lf 13208400242012188368994) (lf 3539285)) (node (lf 99517413531813) (lf 5704933395) (lf 17114718415) (lf 3506559))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 8120606761) (lf 53332555817045) (lf 8658083937)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 8412670172895966150788) (lf 122609976598687) (lf 3326251)) (node (lf 10551681742394114621454) (lf 7315496973) (lf 66527500738601) (lf 3514795)) (node (lf 3288670217) (lf 52232641372183) (lf 974899) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 4094009381) (lf 66526426882121) (lf 8121147495)) (node (node (lf 43432789811215) (lf 126455917625396) (lf 43432789811215) (lf 43432789811215)) (lf 8389107757) (lf 139103053766813) (lf 3293443)) (node (node (lf 1677910037) (lf 138553766936676) (lf 1677910037) (lf 1677910037)) (lf 44535120453701) (lf 123709890961617) (lf 3506497)) (node (lf 2214830105) (lf 16040730831) (lf 136904835670185) (lf 3260783))) (node (node (node (lf 7231862348606289805445) (lf 98966650126366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 123709622509769) (lf 8523833403)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 17047175326) (lf 53332690034719) (lf 3326229)) (node (lf 50029859676187) (lf 128107132035209) (lf 59930162520101) (lf 3293515)) (node (lf 123705863938193) (lf 14027448465) (lf 15906676909) (lf 3219847))) (node (node (node (lf 40134925950983) (lf 1597475) (lf 40134925950983) (lf 40134925950983)) (lf 3557187605) (lf 8265118743802991411352) (lf 14093889002893308969054)) (node (node (lf 46730922074117) (lf 13422649416) (lf 46730922074117) (lf 46730922074117)) (lf 55531042021381) (lf 140202833862875) (lf 3440927)) (node (lf 88521223397525) (lf 1794243) (lf 16040927463) (lf 3473751)) (node (lf 125906229469349) (lf 51133264076869) (lf 16040927441) (lf 86871082516496))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 991257) (lf 68725718605853) (lf 8658034785)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 56630687899719) (lf 9371954918371161129118) (lf 3227955)) (node (lf 10805829787) (lf 14832738501) (lf 13282196222757233557544) (lf 3424613)) (node (lf 15637749925) (lf 103367511405016791359471638) (lf 811091) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 876591) (lf 14497276102) (lf 2040037)) (node (node (lf 9887797121270329483268) (lf 15771959336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548475) (lf 68725718556749) (lf 17249067233)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 56630687883271) (lf 53332690051153) (lf 3424565)) (node (lf 999887088878043278) (lf 5436465223) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 66526426865737) (lf 2039929)) (node (node (lf 113809185431687) (lf 139650057355316) (lf 113809185431687) (lf 113809185431687)) (lf 139100906021045) (lf 139103322218653) (lf 3449251)) (node (node (lf 119307280490633) (lf 138553901154406) (lf 119307280490633) (lf 119307280490633)) (lf 99135164195684672269221896) (lf 141302345441441) (lf 3211591)) (node (lf 2214797329) (lf 16040714383) (lf 876643) (lf 3391859))) (node (node (node (lf 4764917767) (lf 117658348077086) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 136903762043033) (lf 14020102025499227553884)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 680003) (lf 53332689936415) (lf 3326231)) (node (lf 120407194837147) (lf 8560262142083443769480) (lf 13134568224772871192612) (lf 3211601)) (node (lf 811043) (lf 14027432081) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 15301640227) (lf 92919001325703) (lf 92919001325703)) (lf 33538661720085) (lf 8255168603) (lf 140754603065566)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 112713432342661) (lf 140202833862863) (lf 3326245)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 66527500755045) (lf 3211615)) (node (lf 1026919682631049348) (lf 12544200349672429731860) (lf 1071986469257216176) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 53332287348821) (lf 2072789)) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (lf 4094124085) (lf 105181121531399715726917660) (lf 1157564759124410592)) (node (node (lf 47830836371475) (lf 15772418144) (lf 47830836371475) (lf 47830836371475)) (lf 127008023060679) (lf 106390194929471084095471648) (lf 3309881)) (node (lf 2214846493) (lf 6375989319) (lf 15638241481) (lf 3260777))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 53332287234073) (lf 17249018089)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 118757994471572) (lf 16912449643) (lf 118757994471572) (lf 118757994471572)) (lf 128106595147973) (lf 9445746397716005191840) (lf 3424585)) (node (lf 88521357631641) (lf 53331750363153) (lf 1941613) (lf 3408249))) (node (node (node (lf 13355786375) (lf 10604077086) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 119311307448473) (lf 14020102025498287898684)) (node (node (lf 10335977619) (lf 17046683715) (lf 10335977619) (lf 10335977619)) (lf 1613893) (lf 69825364451359) (lf 3277083)) (node (lf 837756402579759250) (lf 1695949) (lf 1892455) (lf 3424597)) (node (lf 55528894341157) (lf 8265082710607389065360) (lf 61029808201775) (lf 3408255))) (node (node (node (lf 110510650499205) (lf 16912449571) (lf 110510650499205) (lf 110510650499205)) (lf 434201) (lf 14967070875) (lf 8658083965)) (node (node (lf 99516071190675) (lf 14227955796) (lf 99516071190675) (lf 99516071190675)) (lf 7822338331541218279556) (lf 122610245099679) (lf 3244331)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 66527500754985) (lf 3440993)) (node (lf 15436415110) (lf 121510330671253) (lf 1007735) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 53332287348809) (lf 1745077)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074909) (lf 123709890977949) (lf 3227907)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 8486430125394151096454) (lf 123710025179297) (lf 3408193)) (node (lf 2214846481) (lf 100949364644900102929432590) (lf 16712016073) (lf 3342701))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 119311441764553) (lf 8389615707)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2089147) (lf 1826911) (lf 3457297)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 128107668906181) (lf 6913040483) (lf 3195211)) (node (lf 123705863954585) (lf 114912858284177) (lf 13429788191944845393964) (lf 3506553))) (node (node (node (lf 1122313) (lf 139648580960286) (lf 1122313) (lf 1122313)) (lf 11289668610479358230546) (lf 136904298930329) (lf 14093889002893577470062)) (node (node (lf 46731190509587) (lf 123158724870216) (lf 46731190509587) (lf 46731190509587)) (lf 46734143692805) (lf 69825364353055) (lf 3522845)) (node (lf 51129237069845) (lf 1695939) (lf 13208400238713586335814) (lf 3359063)) (node (lf 95119098552453) (lf 6107619411) (lf 140203773452495) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 8120606745) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 1630279) (lf 140202699579551) (lf 3211569)) (node (lf 10551960966121102983190) (lf 100344827939109294114897932) (lf 57731139051561) (lf 3539297)) (node (lf 10920940892388331913224) (lf 103367511432038939215151174) (lf 1007715) (lf 86871619387416)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 3020201997) (lf 66526426882073) (lf 8121147479)) (node (node (lf 43432789794823) (lf 12080472116) (lf 43432789794823) (lf 43432789794823)) (lf 8389107741) (lf 123709890928845) (lf 3318163)) (node (node (lf 1677893641) (lf 139653278580836) (lf 1677893641) (lf 1677893641)) (lf 57729259987013) (lf 141302345474265) (lf 3522881)) (node (lf 53328528777241) (lf 14027448463) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 136904298930391) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 15436636262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1441222253529661472) (lf 53332690001999) (lf 3211543)) (node (lf 32437673615379) (lf 8560262142083443769540) (lf 59930430971973) (lf 3342667)) (node (lf 123705863905425) (lf 123709085556937) (lf 16980484301) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 13422362659) (lf 40134926016521) (lf 40134926016521)) (lf 29140480991253) (lf 9150562459341049888920) (lf 14093884496544902529118)) (node (node (lf 46732801155093) (lf 15772221512) (lf 46732801155093) (lf 46732801155093)) (lf 97926681079912863791333380) (lf 123710025195679) (lf 3522847)) (node (lf 103914654638235) (lf 1925339) (lf 15638257863) (lf 3490135)) (node (lf 125905424130181) (lf 51133264076821) (lf 16040927409) (lf 92368640737296))) (node (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8120508441) (lf 53332555767885) (lf 17249067261)) (node (node (lf 117108257235077) (lf 14362173526) (lf 117108257235077) (lf 117108257235077)) (lf 47833655336967) (lf 9371954918370892693662) (lf 3277107)) (node (lf 122606352326811) (lf 15906480325) (lf 15638257893) (lf 3457381)) (node (lf 11879653513) (lf 103367511432038939215052822) (lf 811059) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f6216842311a5 0x24fe17e841707ed 0x250618184bf07ed 0x250e473841911d1) (w 0x250c211841311f1 0x18403580189287 0x784155826a928b 0x76c13549478206)) (q (w 0x18d432c49498206 0x25361e883fa9297 0x253e115822d02c9 0x254632385f907c9) (w 0x254e2f985f90cb1 0x255603480730031 0xfe24abc7c30ef5 0xbd21fcc3ff0be6))) (q (q (w 0x100a1ffc6150c2e 0x1f343ab495989e6 0x1f024aec72b12b7 0x25863b6895f8f86) (w 0x5b24b1c50d0c8e 0x84a4b2c38106fa 0x1944154c2a9055e 0x574066814e92cf)) (q (w 0x5bc1448152829f 0x10441f3415d82ce 0x3f400c496987a2 0x1f343e5496b81de) (w 0x192c32c87bf12db 0x18d431184d512df 0x1384186840892e3 0x25d6308893692e7)))) (q (q (q (w 0x6dc09949778c16 0x25ee29b855292f3 0x228c449844d1129 0x114422c88d292fb) (w 0x238422788f292ff 0x1134402497f92fe 0x11364bf88131006 0x260622c845711ad)) (q (w 0x2604488845511c1 0x200c22988089303 0x22524c1c9811026 0x1eb24c2c893089e) (w 0x22924c3c7cb0f9a 0x262e45189898c0a 0x26363ab87cd0e95 0x263e43d844b10fd))) (q (q (w 0x1f2c4c8c7cd0ed5 0xfa24cac5111327 0x26661fb8997931a 0x180a4cdc3d10826) (w 0x1442357c6af0f4a 0x19623d2c67d0832 0x13dc202499d8ce6 0x267e44b883d114e)) (q (w 0x268646b844511f1 0x2684220845511a9 0x1e2c3d1875c9343 0x26962ce86329347) (w 0x1d324d3c5fd0a89 0x26ae3b689a98f86 0x1d5a4d6c2bb102d 0x26be28589919322))))) (q (q (q (q (w 0x1dca4d8c99107ed 0xc3c20349b38eea 0x26de3d9874e936b 0x26e60ad83eb0daa) (w 0x10224ddc4e50809 0x246410949bd8622 0x266a4dfc1d503ba 0x159c484499b8c3e)) (q (w 0x270e1e483469383 0x44a4e2c7cd0f7d 0x165c31949c78d7e 0x207c08088269393) (w 0x224c22c88a29397 0x273e17183f0939b 0x14d24e8c1af030d 0x115441549d38792))) (q (q (w 0x182c4c449d5904a 0x228c08088f293af 0x276e2fb854493b3 0x4c234fc69f0d89) (w 0x183c47946c58202 0x22524efc60513bb 0x278e30889e18c1e 0xd3437987690e79)) (q (w 0xc4400c49e58416 0x27a60ea826a93cf 0x1bd610586a30de9 0x4aa4f5c311080d) (w 0x188c49c49ed81da 0x27c60d7812c93df 0x2252360c7ab0d81 0x272e4e580f901f6)))) (q (q (q (w 0x27ce1a28379068d 0x84a363c6a30d8d 0x1f0c38249f5844a 0x27de46480188e0b) (w 0x19424fcc6210ab5 0x27f625689fb8b7e 0x27fe3a987750e11 0x280622284591205)) (q (w 0x2804470844711a9 0x1dfc3d187509403 0x28162a283e91407 0x84a503c9ab0a25) (w 0x281c1f64a09856e 0x28363ba87529417 0x21224f3c2cd13cd 0x1ec2507c1bb035e))) (q (q (w 0x26a43d74a118f66 0x285626d89bc9427 0x1e1250bc4e50811 0x286e3bc8a198f9a) (w 0x14aa50ec63b0cb1 0x1bcc1054a1f8946 0x28861d185d88de7 0xd82511c37f0bc5)) (q (w 0x14d41d0846b06fa 0x284c3164a258a66 0x28a61268204944f 0x28ae2e0824d0bd9) (w 0x1792420c8410031 0x28b62cd8205045e 0x192a517c7b30f89 0x7ac43e4a31890a)))))) (q (q (q (q (q (w 0xc3c305889704da 0x238c21088f49467 0x224c2108894946b 0x28e62f7864a946f) (w 0x201251dc683102d 0x28da51ec8030842 0x28fe305860904da 0x290607b80ed0031)) (q (w 0x21ea51fca33147d 0x18240f588790842 0x4c2519ca33147e 0x3dc09a4a3f81a2) (w 0x2916136887a9487 0x291e305889503d6 0x28ce3048a33081e 0x1d6a524c19b0fed))) (q (q (w 0x29363e88a4b8f66 0x1ecc3974a4f87ee 0xcac528c76f0e5f 0x1eac34b4a538a22) (w 0x295e00586ef14ab 0xa9e15382ad0425 0xd340058a550e71 0x1a943e0864a855b)) (q (w 0x29664b0864a94ab 0x1eac39c4a5b8a26 0x297e26083f694bb 0x12742384a618c46) (w 0x72c2a24a63828e 0x29964c986588397 0x1a82533c4c90a22 0x17f42a046a18d46)))) (q (q (q (w 0x1a943a6877b07ca 0x1dee4ad87be8d47 0x252a3afc7750ebd 0xfdc3ad86a70fa2) (w 0xf9a534c3d10c46 0x144a535c48301ca 0x7ac3fd496192c2 0x29b630587fd04da)) (q (w 0x29be33384010c65 0xd824d8c9b10a19 0x17ac2f283990b86 0x29642864a71859a) (w 0x17ac11485e294b3 0x171a53ac21314e7 0x1cca539c5e314e6 0xb541f247338eea))) (q (q (w 0x29e606d881e94ef 0xf9a53dc9b70f89 0x1d4c53ec64b0bf2 0x1c2435386a90f8a) (w 0x1a5c00546a98e0e 0x1d3c1f346978d32 0x263452f46998d4e 0x1a9e1e8862307ce)) (q (w 0x2202383c3a90bc5 0x182c45347538c0e 0x224c16a889a94bf 0x2a061b7864694ff) (w 0xbca541c3a90bcd 0x7ac4394a858076 0x9bc544c279150f 0x1c2a536ca6d0c16))))) (q (q (q (q (w 0x295c10546ab8d56 0x295e52885128e17 0x82a545c683114d 0x29ec1f346ef8dde) (w 0x2a3e0f58878951b 0xd32548c5f70a81 0x72413547398e72 0xa941094a938a8a)) (q (w 0x17e43254a958556 0x1d343e083e5152f 0x294419246a58d4a 0x17f45494a998a26) (w 0x1a0c344893a9527 0x13c40a384709537 0x2a762418a0a89e3 0x1cc254fc6890bd5))) (q (q (w 0x37c53c47318f46 0x2a862fd865894f3 0xf92364c9a90d91 0x1a440054aa388fe) (w 0x120c28646918d26 0x29a62608a688d27 0x20ea364c6c907cd 0xf445304aa58576)) (q (w 0x2aa6341888c954f 0x2f2555c4b70809 0x1eec3654aad8116 0xfe44c885108d97) (w 0x2ac612780bc955f 0x2232015c02b0031 0x33a559c87d0982 0x3d607a8ab58286)))) (q (q (q (w 0x222a55bc7cd0e55 0x9b443e4ab984da 0x7ac3028ab89577 0x52415e4ab993ae) (w 0x1a2447a4abd8286 0x2b0603b80be957f 0xf442418a0714d5 0x2b0e0da8132940f)) (q (w 0x2904562c1af025d 0xa640cd8a58958f 0x4bc06883e69593 0x2b2e25b818112a6) (w 0x1d3c56584051575 0x1f143e187b30f9e 0x1204534864b0f82 0x9b44464acb8532))) (q (q (w 0xbdc5228acb159b 0x2b2e31886090cd2 0x2b2e56586351599 0x5b2567c6a904d1) (w 0xa2c14380cf0056 0x209c5208131057a 0xae2398481090a 0x5b6150819114b1)) (q (w 0x19a4166802b1591 0x132431a86310c12 0x9b441d402b959a 0x1540f58acb0056) (w 0xae55c8a6d1466 0xfda520c0570255 0x1f409a4ac99496 0xaa568c4591597))))))) (q (q (q (q (q (q (w 0x69452c402b8d06 0x2b1c25b881f053e 0x254c1f24ac7880a 0x1dd43e187d50e9a) (w 0x66c28687730eda 0x29fc563883d0992 0x19a402a82cd0c0e 0x182c45386350902)) (q (w 0x22523b9c683088e 0x182c3b987758c12 0x2ae45368a33061e 0x29a454547738056) (w 0x2ae43348a3305ee 0x1dcc44b8609112a 0x944560402b8056 0xae305802a8ee7))) (q (q (w 0xd6c1a7839914e5 0x181c2238459062a 0x157c02a82cd0c66 0x2ae431f8a6d0ac2) (w 0x19b4534402b8056 0x29a622b86329467 0xe8418a4a6d922a 0x18cc53784590cce)) (q (w 0x29b602a8a6d059a 0x1ff444a8415112d 0x243c15b8a749573 0xe8418a833308a6) (w 0xb343198a6f0cce 0xac2b0855f00aa 0x22341398a5e94df 0x29b4537881703d6)))) (q (q (q (w 0x9ce01585610abe 0x14b22b0c4e50a59 0x1a3448a4a5f8732 0x1de2536c2730056) (w 0x1a0c5364a6f8f9a 0x135432c427384e6 0x29d653d864a94db 0xa84072848b12d2)) (q (w 0x154c2fb865e9583 0x2b1e24583e68cbf 0x2b4e09d813d13c9 0x1f4256ac3c90681) (w 0x83415e4ad78f66 0x2b6e517877c95b3 0x2b7616a89a707d1 0x15762f4855d0bd9))) (q (q (w 0x2b7e4a6898d07cd 0x1e12090c6c90241 0x2a3432546c9938a 0x1e1a546c48b138b) (w 0x17344f24ae18f86 0x17f42ab4ae38b96 0x2b9e1e4834895cb 0x18ca574c4531391)) (q (w 0x25741944aeb8b02 0x2bb6026813292bb 0x2bbe203805503dd 0x4cc09881bb0209) (w 0x7bc009800d009a 0x25a44c683fc95e3 0xf4431282fd0822 0x2bd6346863295e7))))) (q (q (q (q (w 0xefc29a4af788ae 0x29ec3264af98946 0xb6c2d88afb87d6 0x1df63d9877c95fb) (w 0x56257fca030a81 0x2b5c3c44b01827a 0x1e2e3d1878a95af 0x155c570cae10e99)) (q (w 0x29fc20883e89607 0x14ca582c31b07a2 0x234a583c3b909c2 0x1cc5214b098b2e) (w 0x2c3604d8ad29617 0x2152587c4b71295 0x2c46482893b09aa 0x7da2afc55f080d))) (q (q (w 0x7de3e587cd0dd2 0x4bc026802d00fd 0x1e8c3bf46e98266 0x4cc016812e8eff) (w 0x2bae3468aea8f97 0x4cc09780ef1289 0x28bc3d84945837e 0x28be316864b0f63)) (q (w 0x1eb2589c6350cd6 0x261c3164b1592b6 0x18b458a83fa930f 0xd0258ac41307a2) (w 0x261c4a54b17859e 0x10124c3c61b0cd6 0xbc1354b19886a 0x284c1f3402d805a)))) (q (q (q (w 0x15bc46d4a138c5a 0x11040994b1b8af2 0x15145378756963b 0x14dc17e82d507fa) (w 0x3e4563883494df 0x187c58a4b1f81a2 0x2b544f982f4962b 0x2c8e2e986669643)) (q (w 0x2b4a350c6a10015 0x6340ac815b0106 0x2c9e2718408964b 0x26c56982a31649) (w 0x1b740bd8177013a 0xcb2151c18d0daa 0x3bc4aa4b2580be 0x4bc09989450dd2))) (q (q (w 0x255605280be8dd3 0xaf2594c62314d9 0x2cb63298b2b850e 0x163c295837d05e9) (w 0xd042f485ed0cca 0x5cc0ac4b2f8792 0x1ecc3ac86d507ee 0x2cc63a6874f0f86)) (q (w 0x1044579896905fa 0x18941e88b2f11c2 0x2c9c49282331206 0x1540f6848b0566) (w 0x4044b589d9050e 0x96409880d101fa 0x24e4429863f1192 0x6ec41a829f165a)))))) (q (q (q (q (q (w 0x199a599c189036e 0x174c11985e90a32 0xa1c02681ef0566 0x7c459689391666) (w 0x2cce0dd81b70c7e 0x79259ac66f12e1 0x9ac0988615005e 0x2ce6245864a966f)) (q (w 0x1f0456c8b3713b2 0x19bc15f87170f86 0xa7c12c86530c6a 0x7bc1e4855c8f83) (w 0x784117804d00fe 0xffa0f0c26b0262 0x2cbe5978ad50b86 0x23844b482fd1605))) (q (q (w 0x246c29b8b2f1677 0x249431288c90c2a 0x7b42458b271206 0x48c4b589d900aa) (w 0x78406880fd0202 0x1f0449c82b70426 0x24b412c81f11666 0x20d40db81891192)) (q (w 0x2382597c1bf0376 0x174c1e489250ae2 0xacc11985e50bda 0x18fc5968939050e) (w 0x2cce2b281bb036e 0x24942b889c311c1 0x48c4b5805503da 0x24e415b821303c2)))) (q (q (q (w 0x2cbc2b28b330f82 0x624464892d03e2 0x6ec41a81bf036e 0x15c6113825283c3) (w 0x43c1c8813d0559 0xa8c2aa855702b2 0x1f0c3d987870daa 0x1d343a78081096e)) (q (w 0xfac4dc83630cce 0x2c8416783ff0bbe 0x231c464892b15aa 0x1894245861710da) (w 0x185448d89250a6e 0x189429b8b3b07a2 0x2c9c49289030ad6 0xfc02a81ed0916))) (q (q (w 0x48c4b589d91236 0x9ac30a80d101fa 0x1f0449c82b713ea 0x9640f881e10ae2) (w 0x214c0c488c9125a 0xa7c0df87f1036e 0x29d2040c1bb106a 0x1ba2091c6350cde)) (q (w 0x20646481f10102 0xfa41f2815702ed 0x1f343d9874b0dba 0xb541fd87570eb6) (w 0x25da0f0c3d10822 0x25143f840818102 0x2064648081048e 0x2b1a151c5370aa9))))) (q (q (q (q (w 0xffe1e88413144e 0xbf4579817307ed 0x15c626e8b2282e7 0x18b22efc4e30809) (w 0x9ec04046e98f5e 0x2b6459b40818c16 0x1d5e09781b71656 0x1014026851b0265)) (q (w 0x187c1ff475b92d6 0x270e343893887ff 0x289e4e186530ead 0x1a2c49b8b2d0f81) (w 0x3e441a81a1036e 0x1fc40f88247144e 0x25ac57688c9128a 0x1f0646481f1144e))) (q (q (w 0x25a41f58b1711c1 0x1c5c29487c30e9a 0x122c02682bf0266 0x1a0449b8055053e) (w 0xf440d087c11272 0x3e44b589d9106a 0x1fc41238a2701a2 0x19a412c81f1128a)) (q (w 0x177c3ab47c19192 0x23243e089030eb6 0x1d5e04081f104f6 0x2cd20fbc05f03ed) (w 0x1d5a3adc29f0916 0x1c7a040c0810d1a 0x1f5c15f871f8e42 0x157428a86668eaf)))) (q (q (q (w 0x14dc2ab45158ba6 0x4aa3e0c2fd0abb 0x29341fd45258a4a 0x18d433784d514da) (w 0x29d41f249458c46 0xa3454a88350916 0x91c0fb49d9925a 0x6fc42987f114da)) (q (w 0x2f20fbc623036e 0x8b40678183079a 0x1fc4fb8ad9044a 0x4ac017804d03ca) (w 0x276413581c903ee 0x7c432986350cde 0x185448d857705aa 0x18943e0407f87a2))) (q (q (w 0x7de34385148307 0x1f0c3c38183124a 0x20d424583e50e9a 0x103454a82270466) (w 0x246c16a83d1125a 0x13429245158c2a 0x7dc2cf81ef0bda 0x8bc22a84570d0e)) (q (w 0x282428a826b044a 0x246c2bb807f1272 0x115420681f10c2a 0x45c2818983125a) (w 0x23cc4bb84411206 0x192a03fc44b08ae 0x5ca0fbc6350cde 0x63c49281590c4a)))))))) (q (q (q (q (q (q (q (w 0x24e415d885303da 0x1d643e286d503ee 0xa7c24587c30f66 0x2c7c41a874d0e9e) (w 0x1fc06880f912d6 0x23cc48183d112ee 0x110413d88c91306 0x20420684570896)) (q (w 0xca203fc503022e 0x2adc194408185fa 0x60c16a81738f0a 0x14963d987888a2b) (w 0x9ec13c860b1025 0xf44563407f80fe 0x39456346d58826 0x1d3e1e88ade8e9b))) (q (q (w 0x1e161fb82fd1249 0x2b223c4c2fd07ed 0x228a3d9c7d109aa 0x232613d807f04da) (w 0x25ae3048aeb15e1 0x232422b807f03e2 0x18d43ab8a6c9193 0x1c8436f47578c46)) (q (w 0x157e2af8aee8dbf 0x1ff24ecc6350cad 0x1fc4648a2784f2 0x187c4f7407f84da) (w 0x27be31a8a6c9193 0x2936493829f105d 0x29b6471829f1049 0xb7c1a68a5d0e49)))) (q (q (q (w 0x1c9615c821285bf 0x297647182d51239 0xce019822d03c9 0x1762028c0510159) (w 0xb3418c45d98b5a 0xc5e16683168633 0xbd218ac2cd0629 0xb2c17742f58596)) (q (w 0xbc616582f085df 0x25ca179c2cb05e5 0x16ac2e34973887a 0x28862d68a208b8f) (w 0x2ba253ac2cb1509 0x168c2db4a858d1a 0x16d62d185b48b6f 0xb8212bc1c504ad))) (q (q (w 0xb1418542e18586 0xc2616283088617 0x17420e9c1c303a5 0x103c55345d18b4a) (w 0x60e2b48182954f 0x250249fc625127d 0x186c4ce49418c4a 0x2ade22189ea933b)) (q (w 0x2c4a4f7c62313dd 0x9345164ac98c36 0x28961658a24945b 0x29c2353c40f0d4d) (w 0x103c5034a71841e 0x2b562438afc940f 0x28ca533c67514cd 0x12140b64a33881e))))) (q (q (q (q (w 0x197e310865e82db 0x29ba56fc5a515c5 0x1a740054a6f8c4a 0x1a5634a800a8d3b) (w 0x122005c69b0015 0x1ac4024469b8d5a 0x1ab6375820a8093 0x82a358c6ed0415)) (q (w 0x1bf412b420b8de2 0x1bb637f82568dd7 0xa1212bc70104ad 0x1cd41a642858e22) (w 0x1bf639b834c8de3 0xd3237fc73b0699 0x1cfc1a647018e7a 0xdde3a08376869b))) (q (q (w 0x180a1cbc743072d 0x1ea430147118f4e 0x1b663e686d88c07 0xe5a34dc7cd0d35) (w 0x1f0c14243978f9a 0xdde3e18376850b 0x1ada388c7c30e21 0x1c8436b46b78f46)) (q (w 0x12639080488daf 0x1bc2356c7bb0d59 0x1ef43c946f18f76 0x1a563de86948e43) (w 0x1bf2358c7bd0d61 0x1eac37146fd8f7a 0x1c363d5870c8dc7 0x1baa394c7ab0e51)))) (q (q (q (w 0x1e7c3ce46eb8f56 0x1cde3cf878e8e6b 0x82a005c79f0015 0x1e7c37f420b8f3e) (w 0x1aee3b486ba8dff 0x1a72368c7690da1 0x1da4380469d8ed2 0x1b9e38986e68e03)) (q (w 0x1af2369c7130da5 0x231400c46bd8e26 0xd5e1ab80188e27 0x62165c2cb0031) (w 0x230c00c473b90ba 0xb0616080188e7b 0x62166c2cd0031 0xd7400c435186a2))) (q (q (w 0x1cfe43b801886bb 0x623a0c8bb0031 0x22bc00c47439156 0x1e3e46680188ed3) (w 0x623c9c8d10031 0x22fc00c479d9166 0x1e8e40080188f3f 0x623d3c8b70031)) (q (w 0x1f8c00c47a99122 0x6641180188f57 0xd8200bc01706c1 0x541b040118022) (w 0xd8633789ee802b 0x29ba3ddc19b14cd 0x15d446c47bd8ad2 0xba41a447c38af2)))))) (q (q (q (q (q (w 0x27da174c3c90b1e 0x24b40088015002e 0xf2417683488f9b 0x2cc457942ed8b1e) (w 0xf4407282a10e9a 0x523f1c48b05fa 0xd1a400c4dd09ce 0x234a411c3c90b36)) (q (w 0x227242ec413083a 0x179243bc89305fa 0x2292448c5850ba6 0x22ae316867904e2) (w 0x22be26984cd0e01 0x22ce48f82d511c9 0x22de42585731085 0x15cc2b38a8f11b5))) (q (q (w 0x23ac2b988d29177 0x19e4339893a917f 0xa6414f881e9187 0x23361dc852a918b) (w 0x15cc44d48d189ce 0x15cc4714a679126 0x18943f14a6f923a 0x2c340bd47e38822)) (q (w 0x2a3e0bd809d02ee 0xce135803302dd 0x2b8e1ea83d30559 0xcb2574c0db07d9) (w 0x3445494a5794ae 0x26a44ab83ed07ca 0x2bae25b840a9527 0x143250ec4bb1439)))) (q (q (q (w 0x12dc3334af3897a 0x298a586c5c915fb 0x3cc55a4a6389de 0x28744c9850c9627) (w 0xf9258bc4750976 0x12ec2864b1f88ea 0x11d45794b2188ea 0x25b44a983e695e7)) (q (w 0x14343b6876b1352 0x2cbe1c08096965b 0x302598c30d12b1 0x543c94b338112) (w 0x30259bc9350022 0x2552037c08900de 0xe9c056408980ca 0x2cf624085129677))) (q (q (w 0x102259fc5a90c8d 0x18e43254b4189ea 0x27da149c2931687 0xf92037c06f0112) (w 0x16da044c2c70586 0xda45a2c6f10f22 0x2d125a3c5a30436 0x2d2610d8b458b46)) (q (w 0x1d161d886f10e89 0x10125a5c30f0805 0x19fc3334b4d886e 0x2cfe2d18b3e969f) (w 0x1c42375c6eb0e21 0xb6c3514b518a6e 0xa445a14b538b62 0xd9454886469687))))) (q (q (q (q (w 0x11c2ab4a918b62 0x2d5e11c82a296ab 0x15021c9c3930aa5 0xdc45a44b598a6e) (w 0x2d7631e899c96b7 0x23d25afc3710a81 0xc3c2b14b618c2e 0x187429b8b5496c7)) (q (w 0x2d9e1e5834296cb 0xb2a5b4c61d0ab9 0x14dc3574b6b8076 0x2d863088b6096db) (w 0x10225b7c7330f6d 0xda43514b71896e 0x17543334b7386ca 0x1ed63c587b496eb))) (q (q (w 0x16d25bbc0170599 0x17425bcc7010f2a 0x16bc2f64b7b8f42 0x1c2e14e870a96fb) (w 0x8fe11f82430de5 0x5c00880150f39 0x294419642439202 0x18842e84a518a22)) (q (w 0x1ba5bfc6590cb6 0xc3c205406f8362 0x2e0e4af81f69703 0x27943cc863d16fd) (w 0xf4c1f24b7f8dfa 0x19742f7865a970b 0x1f3232ec96d0cb7 0x196a5c3c4ad093a)))) (q (q (q (w 0xf043e64ad795ae 0x18d452c4b89876a 0x2e3600a8b6a9717 0x1c025c7c6831645) (w 0x2cb25c8c4c50976 0x2c7a5c9c48301b6 0x5c59b4b1f87a6 0x19743b54b37926a)) (q (w 0x2e56357874a8cbb 0x14325cbc4811659 0x199c49a4b99890a 0xa343524b9b8b5a) (w 0x255c2a04b9d9526 0xc341888b76973f 0x27cc17a834496ef 0xd1c018833e9743))) (q (q (w 0xcfe17a833e9747 0x14345d2c9ab07cd 0x14344c98654974f 0x2eae17a83409753) (w 0x1c925d6c6350ca9 0x17545394baf849e 0x2ece05280b69763 0x17aa5dac5250e31)) (q (w 0x174c4414baf975e 0x2ee604488ac976f 0x26a42d882db12a1 0x14fc4b1495192be) (w 0x2ef626385109777 0x158a5dfc22103a5 0x28ba5e0c5d30b06 0x18b2517c5f30bf2))))))) (q (q (q (q (q (q (w 0x29643b785ef1422 0x9cc2b14bc38a1a 0xa6432442738ca6 0x12d41a984b0978b) (w 0x12d64d987b68963 0x694349c4230d25 0x18cc19e8534978f 0x13a41d98532867b)) (q (w 0x2ae055818689d3 0x284a5e4c6051115 0x1cfa509c41307a2 0x4bc09980ef00d2) (w 0x1cc07e81349797 0x115413888731796 0x4ba5e5ca851112 0x9c44394bcd88aa))) (q (q (w 0x18b429f86a4979f 0x22342ef887d0826 0x192c0fb864f0bde 0x1c5c38c895f1422) (w 0x122c14f867908aa 0x1225e8c1bb103a 0x15c04f8111060a 0x4c434e87010f72)) (q (w 0x35c37986370c5a 0x193c29f82dd01a2 0x1a9436a8b430c96 0x19e44d4895f12a2) (w 0x104c30f848b053e 0x159c5db85ea8093 0x1243d7862d0aca 0x104c4b8888d0d0e)))) (q (q (q (w 0x221443a88590c3e 0x126245829f0cf2 0x12443e89b515dd 0x91412083c908aa) (w 0xa7c5e882bf047a 0x222c440887b0cf2 0x222430886150c2e 0x20740df87df150a)) (q (w 0x6240db883b0376 0x2a14444827110e6 0x15b431640499796 0xc161388888813f) (w 0x1b5630888730c0a 0x25c63f185811105 0x21cc4b8855f10f9 0x21e422b86330c16))) (q (q (w 0x62436a888b0092 0x6ec40e81b71076 0x18b43e38a3892e3 0xf9451cc7af141a) (w 0x109c51782d5173a 0x28e64d48a38976f 0x2edc5e5c6151101 0x15cc5e54bd18916)) (q (w 0x19e44398bcb97a2 0x21e44b8888904e2 0x6ec40e829f0092 0x21ca4b8c6d51116) (w 0x25c443d82710c2e 0x2f4c304888897a7 0x21ea4b8c97110f6 0x15cc5e88bd38c2e))))) (q (q (q (q (w 0x9c443986151102 0x25c4334868d1112 0x21e40dd881d053e 0x25c636a888b0092) (w 0x4ba5eacbd310e5 0x2f445ebc81d01f2 0x2f4414f8bd697a3 0x15cc439867917aa)) (q (w 0xca5e8c8791102 0x122c068881d152a 0x26a45ce83e908e6 0x187c1e8862d0f5e) (w 0x11044c7887d05aa 0x22042b98bd1081a 0x19e443c8503110e 0x9c4439861510e6))) (q (q (w 0x25c436a888b0092 0x25c630588728093 0x25c412c845712d5 0x2bea024c0491112) (w 0xfaa4b5c5f70bfa 0x15042fc8781141a 0x18b2326c96b0c9a 0x13c18b496b884e)) (q (w 0x263e202840709c2 0x9a24ddc4411375 0x4c257dc1c90d56 0x26441fd4bd1809a) (w 0xbf44d84bd58a1a 0x2f66203887c97af 0x12dc261840510f9 0x12141508bc297b7)))) (q (q (q (w 0x2f7e068826897bb 0x252c31a8a550f9d 0x194252ac4850542 0x12d43164be18b82) (w 0xc16304830497c7 0x1d3415085f914b1 0x1204286876d1352 0x2f962618aa48e9b)) (q (w 0x2fa643e8be79566 0x2f225f5c06b0269 0x1a0c3194bed8cf6 0x2f225f8c58117df) (w 0x2fce210850d0902 0x2f24240829914f9 0x1db44af89a90842 0x2fd65f6819b17e6))) (q (q (w 0x120435282d50ea5 0x2fd413186051116 0x21ec2108bf30eda 0x9c44448bed060a) (w 0x2fce024887f0336 0x2aa652c86351551 0x2fd6203802b15dd 0x18cc554840f10fa)) (q (w 0x21ec14c85970902 0x9c44448bed060a 0x21e4024887f0336 0x9c44448bc917e6) (w 0x2aa6024887f17b6 0x120c0d28b2d1119 0x1cfc076881d0576 0x4cc097804d01a2)))))) (q (q (q (q (q (w 0x103c5f68be90f96 0x2fbc5594bc990fa 0x1db443c850d0b2e 0x29ac50389a9075e) (w 0x6d440e87df0906 0x103c5e48189035e 0x20ec5fa887d07a2 0x9c44448bed1552)) (q (w 0xc1443d804910fe 0x1a7416e8b84860b 0x26c04e86f313ca 0x5e40bb8b430086) (w 0x1b7c4d4895f12a2 0x8543bb876d026e 0x79428680c3019e 0xb41358bdb0e7e))) (q (q (w 0x13454a883b0fbe 0x4c40c481af0372 0x120433b8423025e 0x1844305888b1112) (w 0x221443a8859110e 0x21cc07c804910fe 0x185443d8881060a 0xc5a0f2c30510e6)) (q (w 0x101c2028a078742 0x2b0e0308ac29553 0x2f0a4b8c30512e1 0x2f6c308888b053e) (w 0x1ac0984b85834a 0x2f263e580fd0382 0x20ec24184231709 0x2aca5c2c87f103a)))) (q (q (q (w 0x2fce15d84b7080a 0x25b4308894b1115 0x186c5f986930ed6 0x2f625f9c2bb111a) (w 0x15406883e707a2 0x22ec4404bd197a2 0x70403c86151177 0x1cfc077812f0262)) (q (w 0x1a4c3b689a917a2 0x20ec21181a517b6 0x21fc40e84831792 0x25c44448bf3170a) (w 0x69443d830510e6 0x79440e804910fe 0x19f45f6888883cb 0x796024887f03ca))) (q (q (w 0x220a4b8cbe30d25 0x4ba5c2c8790ada 0x185c0f24bc98312 0x158a182c30510e6) (w 0x22344418bd18ba6 0x18d42b2856705ee 0x187c52c8bc31362 0x1cc0954bd98cee)) (q (w 0x5c41e581c097b7 0x1ae407481550226 0x1a5434883430d7e 0xb3c5f6c0c50aca) (w 0x28441f283e70c5a 0x1dbc17b80471352 0x2f5428689b10eda 0x103408b887510b2))))) (q (q (q (q (w 0x187c227887b07a2 0x19f412c844510fa 0x21fc18284591112 0x624039801b0092) (w 0x12443f8be717b6 0x2f6e182844510fa 0x12045f3c6111115 0x12443f8bdb17e7)) (q (w 0x2f6e182844f10f6 0xc142278bf310f5 0xd0a5f9c04910fe 0x1a40954bf58752) (w 0x25864b0864e97ef 0x18b4167802717d9 0x26a450883e507ce 0x1db43b782f7008e))) (q (q (w 0x21645ea850d1362 0x187c1e8887f10ea 0x103408b81290312 0x1164444844f10f6) (w 0x2f62094c44510fa 0x18544458881053e 0x1a4435c80e90c22 0x26a41f283e7004e)) (q (w 0x14344d8876d008e 0x30c3ef81ad17aa 0x2fdc095873f00f2 0x2f6c5f98be90252) (w 0x103408b887510b2 0x187c227887b07a2 0x19f412c844510fa 0x21fc18284591112)))) (q (q (q (w 0x2fa428641298092 0x26a43b6867d034a 0x3e440e848307ce 0x1164444804910fe) (w 0x21ec222887d07a2 0x103409480d1089e 0x11644448bcf060a 0x12d42844129860a)) (q (w 0x1cfe30f84c30c5a 0x21ca5e7cae5127d 0x9942a24bd98c22 0xac2b14bdb87d2) (w 0x26a44ab8bda97d3 0x66c261851097b7 0x2fce5ed875897db 0x2fde49f898d14ed))) (q (q (w 0x16042c688831102 0x2a545e5881c97f3 0x15125e5c887051a 0x29dc0e487510efe) (w 0x3e42f885f304d6 0xa7c3d7881d0c5a 0x15cc16a8bb7173a 0x12045e586151102)) (q (w 0x21cc4458bd30cf6 0x2f4e4ad83fa9797 0x103444482711795 0x1b540948879060a) (w 0x26c25e5c04910fe 0xc8c2ab4bfb8336 0x22340cd8aa497fb 0x2a9644182fd1466))))))))) (q (q (q (q (q (q (q (q (w 0x22345528be51361 0x220c31282fd1466 0x12041e8867b081a 0x111c43e845110f6) (w 0x1b544458bcb060a 0x12443f812910f2 0x3dc035812a9107 0x220c5c78ab2954b)) (q (w 0x2f2c1828447096e 0x1d4a559c04910fe 0x252a3a9c9a914ee 0x1a0c5d74be58c46) (w 0x2fe45f2888d0ba6 0xebc0cd87df1076 0x1f3c284850d0752 0x220c55987530eda))) (q (q (w 0x21f443d83d10902 0x19ec5e5844708a2 0x4a443c86d51116 0x12443f8305081a) (w 0x18944a64049910e 0x1dac2fc8bd28253 0xc1631185110f76 0x9f4439860b1111)) (q (w 0x12602487fb04de 0x17a236aca190305 0x2ba23a9c5af0752 0x299428647bb85aa) (w 0x21f61108b4490f3 0x281222ec60908b9 0x220e29b856905aa 0x47e52b811f1415)))) (q (q (q (w 0x1eea532c3c90bd9 0xb541f647bb8852 0xf242994ab38842 0x22f25d7c43d15d3) (w 0x1c45214bcb83d6 0x16742c483169487 0x2fe6240808897a7 0x19d424181a50a19)) (q (w 0x2225ffc40f0982 0xf342984c018916 0xbb603982ec9807 0x9aa602c6b3010d) (w 0x138452f4c0783ba 0x246048815c94bf 0xb020aecb6f0651 0x295a5b7c0170022))) (q (q (w 0x1f40984c09875e 0x30365b488bc9817 0x303e45e89b51151 0x2a9a19fcba3067d) (w 0xf94458874b12b6 0xb1c162840d088e 0xb0c0e54ba38586 0xe8420341cb8592)) (q (w 0x1dc0954c11880a 0x66c2864c13836a 0x1a0c4e44c158cf6 0x306603f8874982f) (w 0xca260dc59910e9 0x1a3445a4c1d8e66 0x30862108bf8983f 0x9ca29ac3c50a69))))) (q (q (q (q (w 0x308e2c082738ba6 0x309617a83b50691 0x1432613c3a90a11 0x19a42954c29832a) (w 0x30b61f488ac9857 0x52617c0ef019d 0x14aa50ac973142a 0x545b74c3189c6)) (q (w 0xefc1a04b6f9182 0xb040348311142a 0x285646080fd01de 0xb0c162815d0c59) (w 0x30d626e84709867 0x18ca61bc07d068d 0x18d43574c398b32 0x30f607882c09877))) (q (q (w 0x30063c389a91801 0x196a61fc68d1871 0x3fc61e4995932a 0xf1c04680c0987b) (w 0x310e1da85ea9883 0x26c2622c4c30a19 0x1f45774c478986 0x232a625c9b51893)) (q (w 0x4046164c4d8c0a 0x313e0f58874985b 0x7ac0f24c51917a 0x79630e88bd04f6) (w 0x231c1388615111d 0x20fa62ac60718a7 0x130426188cf0576 0xb1c0688c2c907f)))) (q (q (q (w 0x1a40994c2d8586 0x316622a88a898af 0x4aa62dc5bd0a99 0x28642ab4c5d81a2) (w 0x318631687ad18bf 0x1844631c271111d 0x232a632cbf91196 0x3032633c8cf1466)) (q (w 0x15d46274c0d83d6 0x256c3d6867d0c5a 0xb1445e883f07ee 0x20fe20c861f058e) (w 0x159c1628a1916d1 0x1eb433e862c98d3 0x106441f856718d2 0x2fe4626483f8c3e))) (q (q (w 0x1d2c30488ad189b 0x31ae12f871098d3 0xb241628c5f18d1 0x18244564c698c4a) (w 0x319a637c40f18db 0x26943028c678d06 0x22a443a88ad08b2 0x31a42b4856b0c12)) (q (w 0x18ca634cc6f058a 0x22b4162860518ce 0x319e45e85810c12 0x12045d18273119d) (w 0x22b463386051196 0x31a445e85810c12 0x315445c883f118e 0x30f462481309747)))))) (q (q (q (q (q (w 0x22a4624c9eb136a 0x1034211842d115a 0x3122638cba31162 0x31265d188b10876) (w 0x19dc5ee84ab1041 0x11ac0c488cb16de 0x31c41f8812f0c1e 0xe8425b8617111e)) (q (w 0x22c421d8405080e 0x312445485731746 0x30f25b7cc551172 0x10ec2038b6f00aa) (w 0x303a5b7cba31162 0x18b25eec5730ace 0x26a43d7867d03ca 0x7964568bdd18ca))) (q (q (w 0x2da45eec7b50c59 0x21d40f588bd0c3a 0x19f42b982c504f6 0x79422288a9181f) (w 0x2e8c4588c7116de 0x309a5b7cc551172 0x1f43b683490cd2 0x7bc4d4859d134a)) (q (w 0xac5fc8481062e 0x232c25b83a100aa 0x111c3028405080e 0x2e8c4588b6f118e) (w 0x18244634bf9915a 0xfaa61ecb6f184f 0x624068850f1356 0x19a409981310752)))) (q (q (q (w 0x269403e84810692 0x2bbc46584b70b3a 0x22a43028405136a 0x30f44568bf90842) (w 0x22c45b788c7088e 0x2dbe16182c71746 0x2bde5b78af71169 0x15457b8bd30abd)) (q (w 0x115c202840709c2 0x4ca57bcb6f116a 0x208445481bb067a 0xfa4239848b0822) (w 0x115c16182c707d6 0x306a19ec6051196 0x2e8e2b288b90396 0x39409781bb1041))) (q (q (w 0x283422b833d01a2 0x22d43178ba30f02 0x2bdc4588c5516de 0x1824456860b111e) (w 0x2dbc45a845715ea 0x18be03e8348867b 0x15d445488750792 0x22d462a88b90ae6)) (q (w 0x2bde19e88c716de 0x231a5d1c07d1831 0x306e19e8bf984e2 0x30f619e8679118d) (w 0x232a57bc56515ed 0x306c4478c3d0c22 0xfa424580e8987b 0x1aec4568bb91196))))) (q (q (q (q (w 0x74c37286170c22 0x255c2a085450442 0x2400282c71352 0x22e408b82c90586) (w 0x1660d888f18aa 0xcf4463861d1795 0x231c00286e88013 0x21d40048c3d067a)) (q (w 0x22a450a8c0a800b 0x22d420984271162 0x223c19e88c716de 0x22b2004c40d1836) (w 0x306c44780090c2e 0x15cc62c8af68013 0x2dbc45a8c551172 0x12164c33d118e))) (q (q (w 0xb245b788b500fe 0x140048c18800b 0x4c2002cb6f116a 0x4c2004c0310072) (w 0xb0420380ef0662 0x22c445489eb0012 0x185c4568413084e 0xb06631840d000a)) (q (w 0x198c164c35309f9 0x1824319818105ea 0xcbc18681330c0e 0x2420384050662) (w 0x231c2068005065f 0x31bc45843318582 0x22d416088c70662 0x22a42108c6c8663)))) (q (q (q (w 0xb0446388b50662 0xcf61608c268663 0xcf43038a8505e5 0xcc420680050012) (w 0x3032160c2c1118e 0x9c46134331858a 0xcf430b888e867b 0x1aee41f88b0867b)) (q (w 0x1ba6004860705e5 0x22d241fc33d000a 0x283441f8457189a 0x21d619e88ad0582) (w 0x223c63481cb18a1 0x1e0430388b90c16 0x115c41f41cb90ea 0x22e20e5c1cb116a))) (q (q (w 0x111c374483f98d2 0xcf400281cb1162 0x1422c832e8397 0x1ba60e58a85065f) (w 0x22c243aca850395 0x21d445a86e9107e 0x21d66338c1e907f 0x161c31986e91162)) (q (w 0x1164303883f117a 0x21d431941cb8396 0xbca2c3c1cb0aca 0x161c45889b50012) (w 0x181c19e8005117a 0xcbc63488b08b0f 0x15a4454868d116a 0x18cc30388b90b0e))))))) (q (q (q (q (q (q (w 0x22e2197c1cb0aca 0x313a2c3c5690c0e 0x161c45e88b90aee 0x72c19784591152) (w 0x1f409941cb8c0e 0x2fe22c3c455065f 0x20fe44786e98396 0x22d243ac1cb18a5)) (q (w 0xbcc0048441181e 0xcf416080050636 0x187c45888751172 0x22d250ac1cb118e) (w 0x111418781e5164e 0x233c45e8a151152 0x187c30d861d1162 0x72c463833d0582))) (q (q (w 0x792458c8751172 0x231c19e82c1088a 0x1aec43a88b90396 0x21d445c81cb118e) (w 0x159c2ba8c5083cb 0x26a43d786790c5a 0x72c46382c1185a 0x232c45888751172)) (q (w 0x2e8c09846bb8c22 0x79445a84550d76 0x300419841e5907e 0x22b416081bb1042) (w 0x72c46388a90ae6 0x79430888cb1172 0x4aa198c33d10ea 0x79417980390062)))) (q (q (q (w 0x1aee002833d10ea 0x20fc35d83311831 0x1aee0dd812a8663 0x308424086771471) (w 0x9ac14686111196 0xcc445a86e9111e 0xbcc53a85730072 0x21d445c81e51152)) (q (w 0xb0400281cb118e 0x199a002c33d115a 0x52c06741cb89c6 0x1413e87fe8297) (w 0x241420888f483cb 0x189448b42c191c6 0xee45d8433191f6 0x1da219ec687069e))) (q (q (w 0x23c400a8011002e 0x3bc07e87688dd3 0x3b407b87689043 0x21d61818aa6907f) (w 0xfbe01c83ef05e9 0x22a624086351751 0x22b60d6819b0fb9 0x1a82458c1ab1491)) (q (w 0x1a9245cc0d901ce 0xa1c10948bd8902 0x19f420c850c919f 0x18d41508a30942b) (w 0xebc0cc85109463 0x4bc03c845a9493 0x11042044a758256 0x2dbe346886495ef))))) (q (q (q (q (w 0x29623dec3d10f79 0x21c25d1c485053e 0x58405d4ba99876 0xbf42ab4161817e) (w 0x2ee614f8ac89763 0x21b25e5c61710c1 0x2bda5fcc60b04f6 0x166c42c4af789c6)) (q (w 0x18744344c0197f2 0x255c3d7862d0b0a 0x185443382d50a8a 0x19e42b281c70386) (w 0x21b4600885f084e 0x15125e5cbcb0c16 0x71c0e18c0185aa 0x303e13e87f8981b))) (q (q (w 0x21b45e5827b10b1 0x18444374bcb8c16 0x2fe442c4bcb9796 0x81411388ce97f3) (w 0x21ac0ed807104d6 0x81403e885e9833 0x19e42458227176e 0xa1c437881b0566)) (q (w 0x2184308828d152a 0x2f2c435861704d6 0x219c0f588690ace 0x206e305886d0c2a) (w 0x754109828b019d 0x21ac60c873b1036 0x1cea40dc1e91796 0x7a440d80ef01fa)))) (q (q (q (w 0x1cee305886d181e 0x2fe240dc3c90bcd 0xdbc192473b8e76 0x2b5e56b855490d7) (w 0x1922575c2f715d5 0x1ebc4b54bb78b6a 0x2f2e16a8573173a 0x4aa5fcc3af0a25)) (q (w 0x9bc42d4c0f80ce 0x306e3fc8c198e76 0x307e39d827110b5 0x216a610c5d51885) (w 0x812613c73b04da 0x307c4364c2d83ae 0x30f643086091877 0x18d4434827310e1))) (q (q (w 0x1d2c50c86af0306 0x1164433885f14ee 0x71c0e286330c0e 0x30f4207848107a2) (w 0x60c50d8c0c84e7 0x160442f886710d2 0x16362b285970b1a 0x216c0e181c5159d)) (q (w 0x16345344a1b8e76 0x29a6334867b10ca 0x9ca567c58d0c65 0x2b3c22b88650b1a) (w 0x9ce60f886d187a 0x29dc3a586831751 0x2dbc0e381c50902 0x21b461e83d10822)))))) (q (q (q (q (q (w 0x21620e3c273183e 0x286c068826d1816 0x1a344328481081e 0xa640e3885f08b2) (w 0x21b4534873b10b6 0x71e1398c3d183e 0x21b40e3860710cd 0x274a0e3cc1b183e)) (q (w 0x1154565427388aa 0x4ac03e845a8b1b 0x280c53b485f825e 0x21bc3028c3a90cf) (w 0xd9c24841c7838e 0x189461188688923 0x187c436862310e2 0x111c3fc41c7838e))) (q (q (w 0x1cec42d826f0c66 0x2162434c1c710c6 0x21a2436c599184e 0x21a24e9c86d0d06) (w 0x7ac18b486990da 0x1014203807d0742 0x1fe406881e90262 0x309c60c826910b2)) (q (w 0x120432587c90d56 0x21a4318868d10ca 0x274c43886350cde 0x1814430886f0532) (w 0x216c0e181c50c12 0x70e0e388630e76 0x17b20e2c057147d 0x26d20e3c5bf078a)))) (q (q (q (w 0x70c61d473b888a 0x1600287fe8387 0x20821bec37d07dd 0x112417443ef8202) (w 0x1fe634388d085d3 0x2d923ffc56716d1 0x115417648218ace 0x2166243895085db)) (q (w 0xcf242dc0131551 0x10443de433d86b6 0x218630f8a128f7b 0x29523abc66f0ead) (w 0x67c5c948638cda 0xc162608304833f 0x13fa432c4271795 0x12227dc4fb06b2))) (q (q (w 0x19b451844ff84f6 0x21b62438b5290d3 0x2a42437c36716e5 0x10940cf487186ce) (w 0x234633b8bc2833f 0x2e82182c6750609 0x2e5a4a8c3450072 0x188456b49d38cda)) (q (w 0x11d423f834c9407 0x286e00b8b8c9427 0xfa2518cb1b1709 0x2c341fb4a5598d6) (w 0x1e1c3ac82fd0aa6 0x175c273866694d3 0x2a4634086668baf 0x60a565c6871805))))) (q (q (q (q (w 0x2b5e53b8acf95c2 0x284a586c41107a2 0x70c53b83e91172 0x192c53d8ac69637) (w 0x24925a9c5fb0c02 0x154a5b2c61f0c4a 0x14aa5b4c53705fa 0x21525b7c3c90892)) (q (w 0x2e1649d8b738576 0x2e3631684b50a25 0x416009800d0209 0xfdc08383030559) (w 0x1362156c1c30252 0xff25c9c6fd0ece 0xf925cbc62505fa 0x257c4d484871502))) (q (q (w 0x192c013870a9503 0x257c4d483e707ca 0x1ae4074470b8386 0x2faa5d4c1c30d22) (w 0x3bc0974bc381fa 0x132426189069797 0x211c260885697d7 0x26441fc4beb97d6)) (q (w 0x1ed63da87fe87f3 0x300e3ee81a31031 0x300c0c881990fb5 0x150411085b69807) (w 0x1eaa606c5fd0a8a 0x1fbc00a8011002e 0x306e271840a9833 0x307e1e284a50a61)))) (q (q (q (w 0x233a613c29d0c95 0x59e0b381690462 0x19600680651755 0x1fc467c32f0091) (w 0x13444f24bab88aa 0x143261dc1c30996 0x2b4a61ec51106ce 0x70c56f4ad38386)) (q (w 0x1a460e1869095bf 0x1a52005c1c30015 0x70c57146958386 0x1a860e186a095c7) (w 0x1a7234bc1c30d2d 0x70c379469d8386 0x2a3e0e18a8e8de7 0x1bba37ac1c30de9))) (q (q (w 0x70c35646ef8386 0x1ac60e186b08d5b 0x2dfa105c1c30415 0x70c4f24b7f8386) (w 0x8fe0e1823e93cb 0x2a820e1c1c31171 0x166454f45f58bea 0x204c21d89029173)) (q (w 0x10e42288806953f 0x182449b4a9f953e 0x181c52e4aa18c1e 0x22e4621c8f507d2) (w 0xc745fe4c498636 0x2a8462488f307d2 0x1e6412283b10ba2 0xe2c37e89e50e8e)))))))) (q (q (q (q (q (q (q (w 0x17242888c3d0752 0x8f400285f70b4a 0xec0f347998472 0x8141a485b90b82) (w 0x27da550c59b0bce 0x7a401b81c101da 0x166c55082050796 0x238403e81310266)) (q (w 0x8f42e485030842 0x24dc4ee8aa1881a 0x196c4a581711026 0x249a5fec6750992) (w 0x79a624c60517d2 0x4c401b8c4d95b2 0x205451a807d040a 0x103430286090c0e))) (q (q (w 0x2ff4628c599189f 0x1c5c15f823d0f32 0x1c1450c8a0d1366 0x5c432987030e12) (w 0x252c32d89530336 0x132432c863d143a 0x194c62847038cea 0x19d4264894b02e2)) (q (w 0x111c4024705847a 0x1724624470991ce 0x1e66264894b0cb6 0x314e226893f11cd) (w 0x314a62aca131659 0x2afa629c451088e 0x201255fc6330c12 0x1134629893f153e)))) (q (q (q (w 0x1dac4ad8c55157e 0x1e642e58adf187a 0x28744a589530336 0x1bd4137800504e2) (w 0x18f432d85a50472 0x166433a84c90cb2 0x1c0c13482170e0a 0x9c4137826d0092)) (q (w 0x19d426485f504b2 0x1e662cc80488e0b 0x181447a4c5384da 0x252c62cc60918ab) (w 0x310a631c6750992 0x10341ec881508b2 0x1c5c4d4826f0c0a 0xfaa621c675057e))) (q (q (w 0x1bd44f28a1305b6 0x1a24303891d039e 0x18cc62485cb0b9a 0x16942e489531886) (w 0x18f450e894b0cb6 0x26a432c826f000a 0x166433a82bf0e2e 0x1c0c134870518c6)) (q (w 0x9c4137826d0092 0x13242fa82590336 0xdc428747058cea 0x279416983ad0a82) (w 0x246c2e585cd039e 0x166c2c8892511c2 0x1c744ab89b30b0a 0x169433a82bf0e2e))))) (q (q (q (q (w 0x2ff45244c438aca 0x2772631c4c90cea 0x255c2a0837107d6 0xb4c631876d1352) (w 0x2494470891b15be 0x9242c2859b0b22 0x142fb8a1d12a6 0x1bdc2b2894b126e)) (q (w 0x196c11c85a50d62 0x19d426486590c7a 0x287432d8c43042e 0x9a4002863d0bee) (w 0x96413680490e06 0x1964138870504de 0x19d40cd84c90bea 0x33c0938aa885a7))) (q (q (w 0x24fc48182bd0516 0x2494631876b12b6 0x7ac4fb87f111c2 0x814038807700fa) (w 0x254c0b88653047a 0x204c0f484c90cea 0xdcc10f89e487d7 0x23841d7850f016a)) (q (w 0x277205ac05700fa 0x27da1b9ca490842 0x704621c0ed01ee 0x2804631c1310266) (w 0x319e2818c6298cb 0x11c08780290d2d 0x29841fd83e90e72 0x319c206844d187a)))) (q (q (q (w 0x173405a837318ca 0x132428181710b96 0x204c0f480050b4a 0x9441024029815e) (w 0x249401487f100ee 0x26a435b89b303d6 0x1c5c38d871d12b6 0xb4c1f582bf0e2a)) (q (w 0x7243828813126e 0x9b4024870304d2 0x66c12c827104de 0x252c32d85f512a6) (w 0x132432c863d143a 0xdcc47040298cea 0x2be03b807d0fe2 0x1a8205ac2650051))) (q (q (w 0x3540bb81790086 0x5e206ac0e102ae 0x504070c1770086 0x124406c82d38386) (w 0x1bc4369876301aa 0x144461e838b069a 0x1c5436c85a50a1a 0x4c21b9c71d1366)) (q (w 0x26cc0578373081a 0xfae49b80d10e3a 0x23cc2108c0b11c1 0x5e22fac40d0c1e) (w 0x1b4434e81410132 0x1ddc37986df0d6f 0x6e43f88a49048a 0x66c098812b1402)))))) (q (q (q (q (q (w 0x9143f846d1906a 0x4ac34b81b90dde 0x20d436883fb0222 0x91435b86f28e07) (w 0x1dc3bb87f10dbe 0x3640738703015e 0x1ade068819b01ca 0x10c2e8893f0229)) (q (w 0x1a7c0bb8179072a 0x1bd437981370f42 0x1b7c0618245019e 0x1ddc4fb87f111c2) (w 0x1c4033807700fa 0x204c2d2819b015e 0x7ac49240438472 0x2a7c226893f0d3f))) (q (q (w 0x1adc47980430262 0xfac15f82390bea 0x292c1388813126e 0x196c2d289530336) (w 0x34431e8a1d1296 0x196413780050052 0x5da021c6750992 0x70c0a086d10222)) (q (w 0x35424880d901ce 0x1bfc1a687630d9e 0x144461e838b0de2 0x24dc5fe80af0a1a) (w 0xafc11c82711026 0x10c38c86dd0ede 0x66c12c826f000a 0x28744a5865b0b4a)))) (q (q (q (w 0x19d426486590c7a 0x122021c02901a2 0x10e02180af84da 0x31e06280c702ed) (w 0x3ac0a086cb0d71 0xd3436982d281ab 0xfae303891c85a7 0x1bfc1b485470c0a)) (q (w 0xf84367850f0716 0x169406a814107be 0x166455f40d5800a 0x354248c0e507c3) (w 0x31c206800101c2 0x17d638e89b30992 0x1afc08ac11502ed 0x103c073869501aa))) (q (q (w 0x26cc2fa849107c2 0x28744a5865b0e3a 0x1034021863d0bee 0x2d4057826f000a) (w 0xa406386750cb2 0x45205ac4c90336 0x1a5436686bf0282 0x28d2063c0050d2e)) (q (w 0xf6462786050b3a 0xf8411e817104b2 0x252c32980b5057e 0x2bc137840d0086) (w 0x13240cd86d90cea 0xafc11e8c50816b 0x194c3c1871f01ab 0x13244a5819b02e2))))) (q (q (q (q (w 0x1c5406a41158cea 0x9bc0578115016a 0x66c0b8865304b2 0x10c33a84c91296) (w 0x30f41c582d2816b 0x256c36f876b0a22 0x36407285a50ec2 0x174434b879a81ab)) (q (w 0x24fc530839105fe 0x14441c58a12822b 0x31c36c876b0a1a 0x39400285a50386) (w 0x15ea063c0e701b2 0xcac193873705aa 0x5ec0a080410d9e 0x1dbc36f872f01c2))) (q (q (w 0xe2c2e585110eee 0x5de2648391072a 0xeb416883770ed9 0x284c10d8219187a) (w 0x1b3c369820b0dfe 0x151c45c83ea8417 0x14441f18b5b0752 0x1b644ab876b0a1a)) (q (w 0x82c0a080e10db6 0x254c08a80c702ee 0x8f431385a50b92 0x39c06c80e50472) (w 0x132432d800501aa 0x1d1412289e4822b 0x82e2888c3d02ef 0x2d542ab804502f5)))) (q (q (q (w 0x17441f282db0afa 0x1cd439b86ff1426 0x3840a086cf0da6 0x1dac36f89a91432) (w 0x66c10587770eda 0x2052022c2390b4a 0x172c62440e18c0a 0x189c2fb80c7008a)) (q (w 0x18f400280d901ca 0x17240cd8a1d0cb2 0x13244a589530cb6 0x28c0bc40458cea) (w 0x1bbc36f8141048a 0x1a5c3bb86b50d9a 0xfec1c880470416 0x166408a804514c2))) (q (q (w 0x17dc4a585a512a6 0x39c06c80e50472 0x196431e800501aa 0x13240cd865b143a) (w 0x4441fd40458cea 0x189c54f87088147 0xafc0228c58818f 0x1413680af06e6)) (q (w 0x252c32d819b04de 0x132432c863d143a 0x2d402180290cea 0x3122014c02904ca) (w 0x7ac47640438b32 0x1884057869f0c12 0x1e7a022c0290c36 0x19c03e807110b6))))))) (q (q (q (q (q (q (w 0x274c02140b5888e 0x111c05a813101a2 0x17240f588fd101a 0x9bc31086230cb6) (w 0x66c2648029008a 0x16245f440438cea 0x10e02180ae808b 0x35649281eb015d)) (q (w 0xa430d86210086 0x109430488ec8087 0x143c11e8a82822b 0x171c38f89b3057e) (w 0x192c1a987c90f8e 0x12042028ad909fa 0x25446248605061a 0x236c098859d0c0e))) (q (q (w 0x20344768421016a 0x11447e81150c12 0x35420685ef0a06 0x188c310861b0086) (w 0x132432d85c90052 0x194c0b886750336 0x1f41024029815e 0x2d242a040438b3a)) (q (w 0x116579848105aa 0x120405ac6091009 0x313a06ac26f01c2 0x19d4329850d03ee) (w 0x4560f5880c81c3 0x2bc62980d501c1 0x1c7c15f823d04de 0x1f544d986750fae)))) (q (q (q (w 0x66c01487cf12be 0x35612c81710992 0xbd4510837f0bcd 0xd241a381eb0076) (w 0x1164303807d0086 0x6e44f6421b8c12 0x120c1d788370fe6 0x181447a878f11c6)) (q (w 0x194c1d4821b0c12 0x112169c23d03d2 0x24741d585690a6e 0x181447a88e3124e) (w 0x8140f582d303be 0x9bc070800512ae 0x9640b887cf12be 0xea410d8c3d0c12))) (q (q (w 0x13243ea89b30a22 0x8f40578c5301aa 0xa43eb871f057e 0x11632986750336) (w 0xb4e47183af0fe5 0x86c02280770c0a 0x1f544d985110752 0x2bc62980d50992)) (q (w 0x1f5c38f82bf047a 0x194c33a819b0052 0x2fc1d38050808b 0x1f9c2f380770372) (w 0x209c46985af075e 0x18d40b684810c92 0x14441d4821b008a 0x9bc05780e10ca6))))) (q (q (q (q (w 0x1f544d982bf047a 0x5c426487cf12be 0x314c06a860904b2 0x66c01487d70e3e) (w 0x7ac55440458cea 0x105c473816d83d2 0x4c210dc40d11a6 0x86c03e81e9107e)) (q (w 0x313c2408485104e 0x3543048045081a 0x194c12c8c5301c2 0x1f3c4af84c902e2) (w 0xafc11e87d51366 0x1f5c38f80af04de 0x11633a819b0052 0x4c42a7804f140d))) (q (q (w 0x240c34f8407080a 0x3ec60588e1082e 0x7dc41a848111e6 0x356206881310d2) (w 0x101c202854f140d 0x238420b89030d3e 0x3c460540e1881a 0xd242078b6b11e6)) (q (w 0x103418683991206 0xedc631437380fa 0x10342818373068e 0x334238437380fa) (w 0x101c239813109f6 0xea45b58a1b0a1e 0x140c1a3834513e6 0x2a842ff855a819b)))) (q (q (q (w 0x27dc07888f304d2 0xbdc09880d1006e 0x24943108373019a 0x1f410281c903d6) (w 0x103406a893701c2 0x24b433a865304b2 0x33611e881303d2 0x5841c0822d012d)) (q (w 0x4c41a480bb006e 0xc6c1f9844518ca 0x3560e1834c812f 0xf4443a830707d2) (w 0x11341678b17154e 0x240c18c83470686 0x1428180ad012e 0x188418d88131256))) (q (q (w 0x152c17a4097924a 0xd1c1a1844f0076 0x4c20b0c81300fa 0x29844bf860117be) (w 0xbdc1868903154e 0x7ac04b834f02c2 0xc6c03e82050392 0x192204bc81303d2)) (q (w 0x24dc347863516fa 0x18340f341618ca6 0x151418e855686e7 0x1f3c4ab85690a6e) (w 0x179a1bbc7d10a4a 0x77c1b9438b8bb2 0x5841bb891b03b2 0x7240f589250c42)))))) (q (q (w 0x29243f88077040a 0x30f41d4809711c2 0x5c412c80cd0a22 0x26a435584c90a06) (w 0x149452587cf12be 0x8f43ea89b30fa2 0x11440980af057e 0x1f5c38f826f04e2)) (w 0x25e33a819b0052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,118760477499525),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,14093884482797114400799),(21,136904701436001),(22,103366240837765),(25,564567155771003225575670390932),(33,9187383869000824160409),(34,9187050559190373670943),(36,1376296),(40,13825720463),(50,4624924243810295344893577338691719),(55,5030552625516973389041000359534712),(63,1843241),(64,812120101642945084477399400456),(68,1531274456747122755),(72,4462669916623847844076646281920645),(75,8559861260684248915999),(79,113643749955258445078397001),(81,846786653651262990050518097927),(85,67102983767833649421090950),(87,1376309),(90,136899398893592),(99,1121515609998917656),(106,2150158272886700134584118252052486),(112,74960780274918505010962521),(122,117108659953811),(130,954862087519248519),(138,92918933930008),(143,174241853795087236320540427932793177374745),(144,1866199586675566982899421140910088),(145,1535797300311064636),(148,103366958029716727928627222),(165,120407060545683),(167,837758051981418645),(174,113945095817803035383988232),(179,8634067106385559240852),(182,118761685844137),(185,108504929629537204097810440),(187,17614096561584327188257083268694155310),(193,1612345298226176073),(207,38690312137563702422642713),(225,15089819494550180372486),(226,118757523628041),(227,9445872504003465158832),(229,1153061708313141463),(233,10773132750418941878276),(240,19608161693956502602547355574788661270),(242,991299),(251,1711437685778513980),(261,263409364281494835454429460633451760292392660738883616),(269,7822320300093566820436),(287,1819512527466668073),(289,981902380337037398),(299,1819486138784964626),(313,9445746396615218036889),(322,15385134029617613914138),(329,14020102025497213886493),(337,13208400242012188368997),(339,139103925936309),(340,139103925936285),(342,2096542207671053905721006649448592403062715895584928088068),(352,9298122900031526633561),(356,9371954918370355814558),(357,108311694327940),(358,109411205955716),(361,9298059812248247607377),(367,2150183033198643116711202311913476),(368,11953940565911115702276),(372,1031448024021803144),(374,1031448023216103557),(375,954875284611965060),(376,1026932878649892996),(377,1026937276696404100),(378,1026937276964839556),(386,314466089676631058704939343894),(388,12027736546106405347334),(389,12027736550504854511622),(394,963883583378350214),(395,1035941177416278150),(396,1035945575865442438),(407,972888031773327513),(408,1035953272983052388),(414,9408974512256620175567),(415,574473094970082798742581878982),(422,15053020595190753755202),(424,112709740839044),(427,113809252466820),(430,120406322233476),(432,1720444885033213983),(443,115759001123628431325077540),(446,125359158239381),(453,76775497453693314849685680),(457,886400735277397600364078424134),(459,124825649582289029129879566),(503,815235655193903188),(508,13023824702788266934294),(511,316950433453500795569303691284),(550,977347095474798616),(558,9187487474335262245016),(600,1135030266232471708),(602,3088737),(628,77379554463060768935116959),(632,1148538865956675741),(639,1376377),(650,2109625644956490476513404620685320),(658,3449191),(666,9445746396616225038496),(686,13208400238713586360390),(687,128107601911976),(688,68010194893611054251901087),(696,1153061707843379419),(707,1013420428419661977),(710,8301940149613870915732),(730,1639370194458083372),(731,1639378441399271468),(747,1153061707843379407),(748,139654017630414),(751,140202833805527),(769,15938536383717355175986),(791,70125667467947571225632921),(806,63140865368410444705342629295335899156),(813,1720445434923434078),(814,1589841045729689694),(815,945894393560854487196821602374),(840,1751936540138848260),(841,871548477747684348346891501597),(842,1769950938648330244),(843,1787965337157812228),(844,15532572889613377093652),(845,15237325868953573064711),(846,1823994134176776196),(847,136350784225382),(848,1842008532686258180),(849,1032474637598514425730978979908),(850,1032480683002335215376782622780),(851,38386973855493776128655380),(852,765085634516693075998571724820),(853,3547445),(854,1751958533056086060),(855,15237560108916392214578),(856,1769972931565568044),(861,1013396238090010760),(862,3350805),(864,3252503),(866,972894629648343176),(867,3350807),(868,3121511),(873,3350811),(874,1860043277731553353),(875,3547421),(879,3547423),(881,3252517),(883,3350821),(884,981901280825409620),(885,8458747765990530529969706325409810),(886,1801471740275482642),(887,1783483730447679532),(888,14352044320389790793794),(890,1842030525603495980),(894,14499618272979467206722),(895,14794766178158820032578),(896,14942340130748496445506),(899,1153052362330144849),(901,312048138983758394188863664055882422053210266865385478),(902,3252537),(904,15385134061506068627506),(905,129202415255684),(911,3547457),(912,3219821),(914,140203437424799),(916,3252551),(919,3449161),(920,3481929),(921,3514697),(924,14610298737421724516418),(925,127008023060633),(926,80273342496875),(927,2596448042192571269001982016880671),(928,1026900988382969956),(929,900800198816596040),(930,262470492148165809933201719312),(934,2596457943597154669238087837810717),(935,292182262422707962826025254932),(937,1153052358302605393),(939,38388006850629059836379167),(941,4686035992510107738141),(943,3514711),(948,954843394345042004),(953,7674606730971398152334),(954,136901277941812),(957,3121495),(958,3449189),(959,3481957),(962,56829527426875549380621244218919764041),(964,846786653983331405525146026057),(965,3481959),(967,1134987379439861884),(969,1143994578694602878),(972,16712015912),(974,963850593599782998),(975,1035908187637710950),(977,684627416702812184),(978,106389936675054051826204704),(979,1008886589873487968),(980,810728206269186100),(981,657604719426961424),(984,3121529),(985,948300457841202021045948170271),(986,1697923586885197894),(989,102762421323924269040902169),(990,31133566489239492302766102),(992,108203214755541699464454217),(993,1026930674324283433),(997,118757994471557),(998,1117012568181407864),(1009,2535556242401824443232662807896093),(1020,1148541614803321039),(1023,1612355193965158470),(1024,9408893443614701092999),(1037,8781713156156255969456),(1040,13208413748962577801223),(1041,8302007721203017785480),(1056,711649014467035166),(1068,126035239624313445773123661),(1069,1035946675981058195),(1070,954873080286224471),(1071,614085967227608355171911016596),(1072,38690090808158915922665492),(1073,38388006990260992337158173),(1074,3671433088694405910588113621262409),(1075,107900356057288093106585673),(1076,14020097521897922011165),(1077,812121612837113087063264665670),(1078,126035128849273411341033549),(1079,126034354072504369630814285),(1080,940942028977764200924333088845),(1082,103367843513969610435764303),(1083,8486403092793753395252),(1084,2596462902913983667603504901062688),(1086,37480722203628425615786021),(1089,255046176716743414041964478484),(1096,9445881513402145570985),(1108,21270224108098994920349051613742800928),(1109,113648325013502753336262744),(1110,86871083065377),(1111,122407650373614628820762655),(1112,86871619936289),(1113,9371972920119111884869),(1115,8412616104406569263134),(1117,8412616109904127402024),(1118,1032480683002357733374919475260),(1119,8412670170691841892436),(1121,139654889218169),(1122,98966516506685),(1124,139654620700759),(1126,9445746397716005191887),(1127,972888031169290280),(1128,2535600813381616266739538607964192),(1182,954873080286290009),(1183,103366958043230825345597513),(1184,103366958043227526810714191),(1185,1008923978503233625),(1186,38388006855147505152417814),(1187,99517413433477),(1188,846776247090651269),(1189,14093889002893778796638),(1190,103367511432038939215175702),(1191,6383316631413488566420),(1192,574473094970082794893888102536),(1193,1720445434923302995),(1194,62870636594538024132477063),(1195,3416421),(1196,1148536666665377990),(1197,3383639),(1198,103669226351078687398985736),(1199,3416445),(1200,2596457946921811371658809914654752),(1201,2596457951153457591200931113533472),(1202,7564052382712138514580),(1203,9445872506203092517021),(1204,12544200349122673844244),(1205,113643749955258445145481289),(1206,3383679),(1207,316951038064065637309894852668),(1208,21270102396305980740333672865468776477),(1209,123709488226505),(1210,136351589564536),(1211,12147720312),(1212,1013428674085724296),(1213,108203214782563847118823494),(1214,8006697641899207491636),(1215,977365239832674376),(1216,977365239832772680),(1217,977347096280104984),(1218,8006697660041149349940),(1219,4686036011203080994904),(1220,136901278269492),(1221,98964368982068),(1222,2810197),(1223,8486515702584237949065),(1224,2892119),(1225,3137889),(1226,316951037510550711913381756960),(1227,12654862798066708676628),(1228,2393557092557860909359176994029588),(1229,36573474423088291454156820),(1230,1720444884832165982),(1231,7969804157050457325598),(1232,977365238222078024),(1233,2941271),(1234,1153058408301666473),(1235,13134550210373355077668),(1236,3416405),(1237,2892117),(1238,87421375987736),(1239,103668968123693699798007840),(1240,21270041497080665636292930020198367264),(1241,3514721),(1242,127008090284233),(1243,3449173),(1244,1866192158128120523177374324523020),(1245,123709487833241),(1246,999917878962102407),(1247,837769047835975780),(1248,8412724170455587283040),(1249,1157561458776588408),(1250,2596457951152867254853227287904276),(1251,14462382474972792766470),(1252,140754200232137),(1253,689132662241525788),(1254,8006697660043565269044),(1255,8117540287063462060180),(1256,8191070527389791625358),(1257,314474552489441284034929098772),(1258,8006589573650897764380),(1259,16711122996),(1260,14093889002893778796654),(1261,13134635780416750518308),(1262,139104864895060),(1263,16979525716),(1264,139100301197364),(1265,16979230772),(1266,262470492037476332793191841836),(1267,968384434159108228),(1268,846776247359185044),(1269,118761685852295),(1271,14093889002893778542623),(1272,7969709598505209856136),(1273,8560262140434176327816),(1274,128655344148645),(1275,1116972980930379896),(1276,13208440774408767553606),(1277,1153060607593390268),(1278,1153060606586618013),(1279,2793781),(1280,977365239832690760),(1281,38690312196115996345122910),(1282,2109620692289638961272484285153300),(1283,1035950523265114246),(1284,17114677420),(1285,2596388617443576038981975849304084),(1286,3514709),(1287,725165861937872926),(1288,3449209),(1289,123314344747336099095494722),(1290,106389936675054052161806368),(1291,1013428677844189343),(1292,3383655),(1295,77380587521269540660576461),(1296,139654017630407),(1297,9445804950007913750725),(1298,633896030576569881606447734944),(1299,98966247473193),(1300,1044930232648499336),(1301,9445872504002324045993),(1302,9445804932963134414984),(1303,316950433453500798318284529724),(1304,1035937876733272169),(1305,4686035998007800537158),(1307,7822320306140880773172),(1308,844313797031088026777872433212),(1309,1157562003633455128),(1310,7822320290747717984280),(1311,118757524570133),(1312,87971199090697),(1313,7969754636151019479173),(1314,116559507521589),(1315,136904701542484),(1316,871548476862227118710610714641),(1317,3449175),(1318,1135033560404377661),(1319,115759001083088888255889478),(1320,21269757543346214365297005674463756296),(1321,21269757543346214365297005674597974024),(1322,567647482688692371098211988829132670017573),(1323,21269757543345609902387198359876403208),(1324,2596457951153051749319410840993824),(1325,2596457951153051740310012026126368),(1326,9298185943824139460677),(1327,68010194893611054185111712),(1328,103367843486943064869191750),(1329,1139531116677685405),(1330,9445795942809799827632),(1331,8412616116501197168692),(1332,566272399024613354727307357104507089207369),(1333,102762273731957281459183645),(1334,1135017067729715261),(1335,9298185943824139755625),(1336,77380034150470326601253037),(1337,633901471222454571343560704204),(1338,614085967227608350223638888593),(1339,102762421323925919114084425),(1340,810733700538114069),(1341,3121493),(1342,7708157487304587147752997806112788),(1343,8412616116498780954676),(1344,1032480683002470323365603852365),(1346,16711950537),(1347,127005673029672),(1348,127005673029657),(1349,1157562005512503348),(1350,2596457951152719667388187985289236),(1351,389300641935232441915544405250418111856657),(1352,1148557009174143198),(1353,8458230324885248585012813404741700),(1354,128655545507997),(1355,14020102025497214083132),(1356,21269757543345609902387198360010915872),(1357,141303955308668),(1358,2596388616234539516378306794725396),(1359,977398225181523992),(1361,102762273731957281459380292),(1362,720662262310903941),(1363,12618144956902162473030),(1365,14497275999),(1366,62870636653085369849487502),(1367,2596388618048038957796489825615894),(1368,7674624745369370738828),(1369,102762421346446116274118676),(1370,87421711712403),(1371,136903627710599),(1372,7896161325634938413108),(1373,117659019165749),(1374,139648514089107),(1376,316950433490317721422740758557),(1377,972864940955279495),(1378,972864941223780500),(1379,102763306749625409193877524),(1380,38388007003775639376035900),(1381,9408852909568585629841),(1382,139649252048949),(1383,1535784104560877641),(1384,9187383865151929393300),(1385,2150128559605231334346751075393563),(1386,309521885785468468857410125844),(1387,255046176864330880180107755593),(1388,17047068830),(1389,3121509),(1390,7221379649562506678158902086107156),(1391,314470321470415540720478142508),(1392,2941269),(1393,262468981064678267941168398340),(1394,13208400238713586212934),(1395,8560302678878136598664),(1396,9445746397715736633504),(1397,14429184071),(1398,118757994471559),(1399,126458334470312),(1400,69521536635568426669375641),(1401,871548476862213607912533917727),(1402,136904768757976),(1403,1148541614467629209),(1404,77380587521266241387438240),(1405,15975623494759893843988),(1406,140754603065439),(1407,12581165904211053658180),(1408,703177750965524787600768081940),(1409,12581210940207461580870),(1410,841868142126996347231526092820),(1411,9445746394417134690464),(1412,1121524414547656776),(1413,7969898751339095335045),(1414,3800484193329906098249),(1415,14094316845408269082742),(1416,9372081014208897974367),(1417,99516473909395),(1418,38690090808160015434293270),(1419,316951037805698615443467182112),(1420,123709958054101),(1421,31058091870267404045425355146334599523536998932486),(1422,1013428124397019272),(1423,12544222869320035377220),(1424,871548477969045275582340440096),(1425,140754603008222),(1426,812120101089506725772176728081),(1427,1148541614534877382),(1428,14093889002893577216031),(1429,17047199902),(1430,2596462895357311828775237358714900),(1431,887303695062114436),(1432,1148536666665377993),(1433,62870636594536924620849285),(1434,4686035995259021262879),(1435,1144034165945630846),(1436,114852675792889670577651741),(1437,131402243891334),(1438,871548477895258297638033424416),(1439,1711438235534450780),(1440,972895730905170079),(1441,1711438235534327867),(1442,37480722203628425615786028),(1443,37480722203630075017445425),(1445,1040453574210543817),(1446,122060220833993),(1447,140204713033950),(1448,126035018231860464250929202),(1449,2596457942085776020266373943107604),(1451,108203214755541699464142895),(1452,13134568226422474448964),(1454,1720444884764835899),(1455,107598235323386772811522116),(1456,12147720276),(1457,1071984270166909129),(1458,136354877857879),(1459,8560194582591139094664),(1460,886400735498763035597402202185),(1461,108312969494662),(1462,124826092412245835076223026),(1463,9445746397716005167305),(1464,118761685827679),(1465,140204644991006),(1466,140754602934479),(1467,70730204196258027646017668),(1468,269902968788186869195566759980),(1469,1837529677708247086),(1471,519972726879255022191171031727895971479596),(1472,127008492937417),(1473,1878070871991222332),(1474,138546921832478),(1475,9335169515514481582200),(1476,1117012568382709880),(1477,2596462903819903255551482318520352),(1478,2596448046424069914590413289291808),(1479,140204444541150),(1480,122408425186410819356295234),(1481,2555846082366163931527589801771038),(1482,12581228962302216781874),(1483,103366958002694580072947734),(1484,871548477895258300936769241117),(1485,140753260757118),(1486,69289680713377433653755666482873409604),(1487,15385071003414905503812),(1488,574473094970082794893887996036),(1489,316950433490362762367823249437),(1490,13023815695588878073876),(1491,2596388618048186536255428713775124),(1492,163423802254450952530827460612),(1493,123708548317337),(1494,115457138711705835902189662),(1495,9445746397715669524640),(1496,108203214755541699263127625),(1497,53198639737299335484866695),(1498,2941249),(1499,7708216908426472981120778250977324),(1500,38388007003775639376035869),(1501,174245343525668602186471679578310405824544),(1502,871548476862200092715202641951),(1503,10773389459995748507652),(1504,140203236335814),(1505,7969808679346279424133),(1506,14020102025499227553845),(1507,106390195037559124554063901),(1508,118757524668449),(1509,972877036053012627),(1510,1013420427815624852),(1511,59489889687644719326856261173129060422),(1512,140203303690438),(1513,9187528000683587739782),(1514,21270041497080665636292930020198055958),(1515,174244180065786698759267905817051402936352),(1516,139099495628840),(1517,8458022326779910829354518493823029),(1518,13245338772204134662232),(1520,1153060607593250989),(1521,13023977843319620042840),(1522,14093889002893778600023),(1523,99517077618728),(1524,1121527164670107745),(1525,1144031963700273247),(1526,106390194929467785225043999),(1527,140204444549336),(1528,140204444541144),(1529,6957124016109687217982421898657845),(1530,8560194582591139020881),(1531,17115859209289541455071325853751853129),(1532,871548476862218111511355981841),(1533,21270041497080665636292930020198367263),(1535,12987079838376353505309),(1536,107598235323386772274618404),(1537,711654512695975969),(1538,14315015698960621871108),(1539,1031427680908943508),(1540,21269757543345609902355670411289698312),(1541,972888031773270164),(1542,901327947572963502295234478148),(1543,761196308224704647),(1544,14497276111),(1545,761195758468890769),(1546,106390084249006641838227487),(1547,140204444418249),(1548,981897982155816976),(1549,140202833797318),(1550,129661131472793214655168520),(1551,9445746397714998100125),(1552,9445881511201511907504),(1553,17114800359),(1554,4706083593994918282795631124742276),(1555,14020102025499227422765),(1556,871548476862227120910640603161),(1557,8302034753247350751361),(1558,8560081978854747472005),(1559,99516138332307),(1560,77380661308244735987212496),(1561,316949224417000717046822494216),(1562,1148541614803345562),(1563,70125667467947571359850649),(1564,140754200232105),(1565,2576128491667288936085707345477676),(1566,106390194929471083827011616),(1567,136904298922153),(1568,7563957791726800871560),(1569,9150292209824074612856),(1570,871548476862218111512295505951),(1571,21270041497080061025804663766722543647),(1573,972895730502148233),(1574,9371972909126613450884),(1578,136903425753172),(1579,972888031169290375),(1581,1044961020786090148),(1582,87971198992405),(1583,15237542086821637013574),(1584,316949224417000725294837596230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751003,get4 s2751003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1614492862106ed 0x2382066c5911236 0xa12066c0cd0b36 0x1ac42db8639027e) (w 0x1be434b85410e42 0x924180831d0dee 0x188429b8b570aae 0xebc1d68585124a)) (q (w 0x85c0e8859b11c2 0x164448d80cd04b6 0x1f4429287cf12ae 0x382066c5651256) (w 0x334288859b03d2 0x2bc0028045012e 0xafc138826f04da 0x1f5c3ea871f1366))) (q (q (w 0x66c26486750052 0x8bc11285e68053 0x13042078b2c808b 0x3365ed8786812f) (w 0x38625c8475174d 0x290c4fb80670265 0x4400a87a6827f 0x178a0b0c90f002e)) (q (w 0xd320efc5bf0782 0xbe419242178d42 0x6945cc42258756 0xdce20e83f68603) (w 0xdde219842911e5 0x8d611a823302dd 0x186c26882f906e5 0xede34a89c6874f)))) (q (q (q (w 0x2b8a1f0c0c51751 0xb5c5c683e70756 0x109c47343eb85a2 0x85a219c85d11aa) (w 0x120460a449185a2 0x3fc22783f089f7 0x4bc40842eb85d6 0x178a2a5c0d101be)) (q (w 0x15ee2d585ad0792 0x20422bec54d1231 0x1fc487458981f2 0x1ce439483088b8f) (w 0x3e41ff88328ba3 0x133c56f45f581a2 0xf92267c6571296 0x19ac323463d9352))) (q (q (w 0x1bd45bd46958c6a 0x1ad607b812a8d63 0x1ade07780fd0e25 0x246235fc07f0091) (w 0x3c409846cb85aa 0x1a341e685e28d9b 0x16ac2d68be9121e 0xf4430b88f08d9f)) (q (w 0xb3c16a857c8da3 0xaec428457d8b56 0x3b416646d98986 0x4b60dc812d01ee) (w 0x1b3c36dc4ff1259 0x1b6a367c20f04a6 0x1fba2c0c6cf0b02 0x20ca367c1ad04a2))))) (q (q (q (q (w 0x7ac2c045898b12 0x1f422a89788b03 0x1b3e367890e8de7 0x246237bc27d1021) (w 0x88c2a146f98c2a 0x184c48c421d843a 0x22822a1c5670447 0x16b40e5470384e2)) (q (w 0x1c1613788108397 0x24c2384c68d121d 0x2d4c5ca47198c0a 0x1c6e14f8ac70916) (w 0x1c762228079068d 0x1c62390c2fd179d 0x6942c447198902 0x1cd60768c128b13))) (q (q (w 0x1cde31b84790c8d 0x1e0e13886151141 0x2bc3cdc60b1141 0x243c0d588108f43) (w 0x9aa41fc43d088a 0x228408086110566 0x23c409981bb04e2 0x83c2168427121e)) (q (w 0x9f4408840d0422 0x217627f81f903fe 0xc62362c6c50e05 0x1064487882300aa) (w 0x10342c0835b1202 0x217446f84ff03fe 0x15ec28d84049173 0x1b144788423121e)))) (q (q (q (w 0x217446f88b90266 0x204427f820103fe 0x72a362c40d04fa 0x7fc0f741cb8d0e) (w 0x15420341ff809a 0x217418b840690bb 0x271e2c0835b1173 0x271e4e3843b0ded)) (q (w 0x1c864ad8a190e41 0x1604491861d0c59 0x1b6439049ed8d8a 0x187433e89ed0f5a) (w 0x286e2c089230ada 0xdcc25b86870ccd 0x256c50c85570bfa 0xbf42b6861d0b5a))) (q (q (w 0x286c48785811246 0x19e430789309437 0x286c3d689ed143b 0x237c2b689c71202) (w 0x88a4e3c5811246 0x27b43d68a190306 0x15b44e389350ce6 0x88e2c0892311be)) (q (w 0x183c2018b0f1261 0x2bbc1ad81e9062e 0x25b430e8581086a 0x24d433989ed0f5a) (w 0x248c46f856d138e 0x88e11189010b02 0xf3c2f1860f0d1d 0xd542d6820104a2)))))) (q (q (q (q (q (w 0x88c31385ab06b6 0x208a111c4ff138e 0x28643ff89c785ee 0x112450e89ed0f5a) (w 0x248c2a1822303fe 0x13fc30989190b02 0x2d1432282be9437 0x1444110846506e2)) (q (w 0xea42a28541171a 0x23041a28347059e 0x88c36281ff047a 0x255c3dc871f0a6e) (w 0xe443db89b30f5e 0x1ffc17b861d0546 0x19f44f687ad1432 0x184c48c82010a86))) (q (q (w 0x6b42c0892309fe 0x150e50d890f0fde 0x88c2a1844f0ded 0x7ba111c4ff04a2) (w 0xbdc411825300ca 0xd5410785390ffe 0x88c2c081ff1246 0x146c2a540658792)) (q (w 0x1be420283e91142 0x1542ab83190bfa 0x2b9c1a382cf05ee 0x19448c858f0af6) (w 0x18740ff835b0792 0x23c436285811246 0x15418b42538446 0x150e3c1891886ab)))) (q (q (q (w 0x150c0c184071201 0xd6c12988df06aa 0x1ebc4d485811246 0x19cc4f687ad1432) (w 0x152e2b3854284a7 0x94e2c0892304a6 0x16042a5c54b1245 0x240417e88de8c8b)) (q (w 0x1bdc50dc44108aa 0x160449185430ffe 0x27b43d68a1904a6 0x30aa129c6730c8a) (w 0x25ac23983a9096e 0x1eb453b832506e6 0x28644d487330ebe 0xf4417e87870f1a))) (q (q (w 0xb5459389010306 0x18741ad88df06aa 0x24d411188f10d8a 0x228437c856704a6) (w 0x94e2c0892304e2 0x1eb44f686690af5 0x159c12980651432 0x80413888a10df2)) (q (w 0x1962c0892309fe 0x8841c486791689 0xdcc4b5846506e2 0x29dc2a28541064a) (w 0x255c399875f0f5a 0x1e1c3c68a191352 0x237c3ff83d105aa 0x110422a8a1b1202))))) (q (q (q (q (w 0x1be42b3853700ca 0x187446082711142 0x23c436285811246 0x19648786f70446) (w 0x204441980f910bd 0x6240d581a5107e 0x237c1a285030c4e 0x7e411188f10afa)) (q (w 0x1eb450c87ff05ee 0x19433e856713da 0x80449187831232 0xafc167858103fe) (w 0xa343088931117a 0x20440f486b704d6 0x9c413e81f91142 0x1ee43d7871f09fe))) (q (q (w 0x1e0c48c856713da 0x88c47880650cfa 0x1604491823d0d8a 0x194305892c80cb) (w 0x94e0d585888447 0x150e240840f0a19 0x19449684570d9d 0x6242c081ff0266)) (q (w 0x198c0c082bc8af7 0x8442238133080a 0x194496858103fe 0xafc5da81828b13) (w 0x8f4098895111be 0x182433481ff1246 0x162418c89010af6 0x24641ad858103d2)))) (q (q (q (w 0x181449882990c0e 0x2284032892d0402 0x19449686310446 0x24fc57e893483ff) (w 0xf943a5895b154e 0x1c641e882fd0afa 0x243c478890111be 0x115c228844708b2)) (q (w 0x16b40ff8633081a 0x19449685811246 0x228438281f90402 0x24b43cd80af0446) (w 0x16b42f2406580ca 0x1a240fcc0650b56 0x80634181f883ff 0x12dc26084051201))) (q (q (w 0x1efc4b686310cb2 0x1824478848103ee 0x188430588a10532 0x19a410089350c6a) (w 0x248c0ff893103f2 0x7e438485ad17d2 0x7fe0e4820483f3 0x221a100c4c10a11)) (q (w 0x13e20fcc1f90b32 0x7c43d042238576 0x29ec53b41f983f2 0x15ee029831689f3) (w 0x21922bec2d507d1 0x2efc2a045818902 0x172c32a45898a8a 0x1ab43c84645898a))))))) (q (q (q (q (q (q (w 0x1b1601285448d5b 0x20440fc827d1259 0x158621e85608d9f 0x46658a811910c1) (w 0x41e083810d0d41 0x2e6a37bc1eb1245 0x24d41af835b0446 0xa1612a82848447)) (q (w 0xd6e26086d91269 0x1be21afc47f0a25 0x1b660fc892d0ffe 0x23c237cc3d11501) (w 0x7e449681010bea 0xc41f845f58d9e 0x248c17e86d88063 0x25ac3d681eb1432))) (q (q (w 0x115422588df11e2 0x24b4339861b0d9e 0x19c35b46d983f2 0x1c16367812f0266) (w 0x84438281b70579 0x194c36c87098d9e 0x240422087088db3 0x1afc32986cf0db2)) (q (w 0x243c0fc892d0e06 0xea434385e88db3 0x185448c82d5065a 0x1942d585ad00ae) (w 0x149c28b86668e13 0x1c2409545178b5a 0x18b42fa87b70e66 0x237c47889310cf2)))) (q (q (q (w 0x115422585170c22 0x24b430f86cf081a 0x7ec135451783f2 0x1adc30881310566) (w 0x83c38281bb03d2 0x1afc28b86cf0422 0x1c0c36c8935121e 0x208a107c1f9125a)) (q (w 0x72c480421180fa 0x243c36c8935041e 0x15b440d88de8397 0x24b403285ab0b5a) (w 0x72c2b2890f03f2 0x72e2e388870dee 0xf2c3d281ad0fdd 0x72c0fc892d0752))) (q (q (w 0x2c845a2420f8bce 0x16b42cd820e8567 0x1bda107c0650b56 0x83c46f8953127e) (w 0x13040fc892d0ce2 0x1eb44b6895b0396 0x13fc31687b71366 0x24b433884190c3e)) (q (w 0x145e0e5893503f2 0x1b6a107c20f11bd 0x24fc107452783f2 0x1eb43db895b1366) (w 0x1b440f5862d1246 0x7e449684190c3e 0xfcc111866906b6 0x72c28185170ca6))))) (q (q (q (q (w 0x7e449687030a4e 0x88e03886b4841f 0x1340358b130e25 0x4ac42888330fde) (w 0x66c0d281ad04a6 0x94e0e586cf0312 0xd6e24086111261 0x18b43db89b30a1a)) (q (w 0x13fc0f589230c3a 0x185c478842304a6 0x7e449681cb0cfa 0x145e07f813084a7) (w 0x7e449682530e05 0x171e2228c0a84a7 0xebc30a86cb0659 0x1b3c02b80770fde))) (q (q (w 0x72c0fc892d0846 0x7ac30e89228beb 0x7e4496867d0c5a 0x4042e346b58396) (w 0x10b421188df11e2 0x72c0fc892d0d6a 0x1ad6367820f1202 0x269a365c445065d)) (q (w 0xd6c28946d185aa 0x6240dc87ef075e 0x1ccc4d985f50256 0x3e42e387b711be) (w 0x83c48086cf0d6a 0x24b433e84230a4e 0x24b438181cb03f2 0xc441a0435b83f2)))) (q (q (q (w 0xb3c1f588df088a 0xfb401f80670be6 0x168406886b707ce 0x83c48086cf1182) (w 0x72c0fc892d0846 0x2e743c88c0c87d7 0x12f416a8a770de2 0x304c2c888511232)) (q (w 0xeb41d787ef0bce 0xe241f585c711be 0x255c4d985130752 0x1ad43d787b71352) (w 0x23042d585a10b5a 0x83c48086cf00ca 0x19f4211852704a6 0x120c0d281f9125a))) (q (q (w 0x1c0c0e5835b1066 0x1012032c1f9125a 0x19447881cb8876 0x12dc10789010d9e) (w 0x7ac2a5406584a6 0x149c0fc892d00ca 0x7e602383e080cb 0x41c350830707f9)) (q (w 0xb6c5af83e4841f 0x82437686ae84a7 0xc0c1c942098b52 0x1a5c1048739055a) (w 0x28644ad83d10016 0x1bfc3b2848e8413 0xe940528318855b 0x1ce21adc343017e)))))) (q (q (q (q (q (w 0x30f450a838708ea 0xf4430f87a507ee 0x19221c9c67d0826 0x19ac5d643eb8b66) (w 0x9fe13f8048897b 0x2eda247c763091d 0x1bc44f287910c72 0x123e378848f08f2)) (q (w 0x20f4293c2bb114d 0x18d437c834c8a97 0x19ac2d0c4cb09a2 0xa741f545ab8826) (w 0x32c5b6830887d7 0xd3439c86a10e52 0x25b425e86350722 0xaec42440cb808e))) (q (q (w 0x16b60328a08897b 0xca2fac2bb1085 0x183444d40338556 0x123a35ac8a50c73) (w 0x123e23c89e50522 0x1ade16b82f9042d 0x44a367c6111029 0x284c16f86c70006)) (q (w 0xe23a836d000a 0x38c23d8489042d 0x1b6e168834c8db3 0xe44376c63b0699) (w 0xab237bc65b0cb2 0x267432d863b0722 0x15fc5e846ff8ce6 0x9ce0dd82728aff)))) (q (q (q (w 0x1c0e24384790e71 0x229236dc6db07c9 0x9c0fc47058c1a 0x26a44ad83e507ee) (w 0x18b458a87af0f5a 0x1420983d10c3e 0x1c260cd83b683f3 0x1ada389c2bb1095)) (q (w 0x70a38cc2d105fe 0x1c641a683fd0222 0x133406c83d105a2 0x129c139476389a6) (w 0x1d960db881884e7 0x1e0e33f8b231099 0xff23c8cabd019d 0x44c1fe479b8222))) (q (q (w 0xd34361838f09a6 0x141e881c30016 0x2262005c0d901ce 0x1e6c26c46c38d16) (w 0x1bf416f876705fe 0x185448e44d98002 0x2f323cdc8a50ecf 0x35c36c47a1836e)) (q (w 0x1fbe15d883c8db3 0x84a408c01f0659 0x1944b3421380ca 0x208e0328a249037) (w 0x2a52154c0650551 0x194539483380ca 0x214603289f4907f 0x1c92153c065054d))))) (q (q (q (q (w 0x194008472580ca 0x5603280148023 0x200200bc065002d 0x1945bb480180ca) (w 0x1960328166910f 0x144a0b3c3671021 0x1a840d2834d06ca 0x204601380051752)) (q (w 0x22864978677167d 0x230600280c5076d 0x3a246fcacb0fc1 0xb7c35e8b97018a) (w 0x23c60138005069a 0x1ea2480c4bd1229 0xaec41c490f8022 0x4441f049199032))) (q (q (w 0x18544844923800a 0x24c60f884fe925b 0x24d607c883304d5 0x20244b3c8991056) (w 0x269e36c83e8933b 0x244c58887a111c5 0x1b3c3fe47a1902a 0x27d600b878e93db)) (q (w 0x1fee498827f0ff5 0x27a641989e90b59 0x38c06b83070d2d 0x256c1f3873907fa) (w 0x1ebc3d689a910da 0x21b6209861f07a2 0x2e5a06ac0d507cd 0x166c573498d931a)))) (q (q (q (w 0x11546054a0980fa 0x2b9c1be852a9437 0x243a1bec59b0792 0x212a50ec017002a) (w 0x28d62618a258c2a 0x290e2c881d918b5 0x29ce17780710409 0x2a42540c1d50b59)) (q (w 0x176e29886510bb6 0x176e2ed82af0b59 0xaec541c27d0fed 0xbdc2ae4a958986) (w 0x166c0f58343109a 0x28d453b85f500fa 0x24c41d482bb1076 0xb3c3d68a190986))) (q (q (w 0x18b43d789a907ca 0x104c1e8861f0cfa 0x29d43ef483b952a 0x144c0c481ad10be) (w 0x24c41f983d91076 0x18b43db89b301a2 0x19f443084130c3e 0x1f7e54a85030c4e)) (q (w 0x20ee26182710fdd 0x20ea51ac2990c9d 0x208440847df8fbe 0x24a441c80d710da) (w 0x247c42f81eb035e 0x223440b8beb0c2a 0xf6412c8b850fbe 0x140c498862707e6)))))))) (q (q (q (q (q (q (q (w 0x286443080d10986 0xf943db89b30f5a 0x1ebc4d4808907a2 0x104c30f867d0c5a) (w 0x12fe25f84b904fa 0x1f7c408c271114d 0x9f440a44bf897e 0x4400a89f48fbf)) (q (w 0x9ac1198a649043 0x1a1c2d681d5049a 0x202c53b88030b36 0x9f430a8809102e) (w 0x34425f883b8ff6 0x18b43d789a910c2 0x104c1e8861f0cf2 0x21b4540899c93eb))) (q (q (w 0x96404481eb1216 0x1ebc4d48413022e 0x1d0c4a385ac952b 0x209406181bb181e) (w 0x45c12c80d101d2 0x21b459188da9543 0x2a5450d86871542 0xe3c1fa834d0d7a)) (q (w 0x9c04484bf096e 0x29dc4fa84ff07ca 0x18b43d789a907a2 0x104c33c886101a2) (w 0x286c46d438f8c3e 0x7ac3ff890b10db 0x1eb450c84bf071e 0xf4453b89f509fe)))) (q (q (q (w 0x34431687af1352 0x187c209867910c2 0x245450d88e4871f 0x12fc1e88a77071e) (w 0x1ebc4d4886101a2 0x187c20986790c5a 0x245a1c7c9f509fe 0x1a5c06b88f103d6)) (q (w 0x212c269873909b2 0x18541c7891f0576 0x1eb44ad84bf09fe 0x26a41f280270112) (w 0xf4430f862d0f5e 0x96433c88610826 0x16321c7c9f5022e 0x23644168a958376))) (q (q (w 0xa7c49686151102 0xb6c168836f0c9e 0x12fc49889f5071e 0xf944af886101a2) (w 0x19e431687af1352 0xe3e20983d10c3e 0x1ebc4d483d11075 0x34430f84130c5a)) (q (w 0x212a41dc67910c2 0x22cc15d85f510ca 0x246448081bb0b1a 0xa7c30a883b09fe) (w 0xe3c26684670c96 0x257c43080d1097e 0x18b43d789a907ca 0x104c1e8861f0cf2))))) (q (q (q (q (w 0x9f413887fc871f 0x1ff241dc38f08cf 0x286c53f488184fa 0x12413885391132) (w 0x2a860f5889c93eb 0x136434b80d711e2 0x104c30f83d10e72 0x6ec46248f1804e)) (q (w 0xdbc449864f0b1a 0x134c26688f105a2 0x22445388990fde 0xf941c789f5022e) (w 0x1eb44ad83d11352 0x104c31687af12be 0x19e443080d10c3e 0x20ec27f8931097e))) (q (q (w 0x19a41be438f84e2 0x1f450d80d110c2 0x24c44458a5d08aa 0x23c60f589269077) (w 0x1ffc49349f585fa 0x11541084aa983d6 0xbdc4fa88e30423 0xf943a58a191552)) (q (w 0x14e413e88151076 0x222c25b841307a2 0x12fc1c789131262 0x2aa60f4878e9077) (w 0x20ee1c7883b0ecd 0x163442a876311c5 0x205441b81bb0576 0xf9406880df01ca)))) (q (q (q (w 0x1eb44d4895b07ce 0x20ec45588a50f5e 0x222c465893b1226 0x187c1e884bf071e) (w 0x15321c7c9310826 0x163225fc5910b72 0x20644128763836e 0x282622a8a089077)) (q (w 0xdf255ec5370a89 0x18441c7437d88aa 0x1fd407287fc957f 0x1d944154a7994f2) (w 0x18343894765941e 0x17242ac4afd85b6 0x1e0c33f83070cce 0x1fbc57e800b0576))) (q (q (w 0x218425c84c3096e 0xf943d68a1912b6 0x187c31687af1352 0x19f413e841307a2) (w 0xf945708b688017 0x187c1e88a7f1126 0x29923c1c5390826 0x22743c18afd8b36)) (q (w 0x16b42e985c1049a 0x24c443988990d6a 0x9c42e4867f0c7e 0x2afc005867f0cce) (w 0x812005c4b7071e 0x2c408438f847a 0x18445b9400b957e 0x1e0e00584810986)))))) (q (q (q (q (q (w 0x222c489858d11c5 0x2c4613e8808957f 0x18444894b218f06 0x2a044ce848b164f) (w 0x24c443f8b21022e 0xca4cec7830016 0x6ec2d680338c2a 0x1fec40ec81d01f2)) (q (w 0x9f43fa4b219262 0x9f40f487a2967f 0x2c844f480f30206 0x267400584730916) (w 0x2cfe005848b167e 0x302a5a4c0f913d1 0x1ffc17e882513aa 0x185441681eb105e))) (q (q (w 0x3f40f4801896ab 0x28645aa8b5b81de 0x187c33c862d0f5a 0x122c5908b3f1692) (w 0x1e0c00584730826 0x24c45f34b21933a 0x2d563088836967f 0x74a4f6c27d13d9)) (q (w 0x255c1f4854501c6 0x29740c187871352 0x16b410a8a1b11c6 0xf440f589270a6e) (w 0x1e6c30a89310826 0x3bc07e8aa896bf 0x22bc3728b5f16db 0x2cfc0dd8b550912)))) (q (q (q (w 0x45c3088b85000a 0x2c4ce8b2113da 0x1e3402b8c1c933b 0x249c0c182fd0256) (w 0x1e6c55f82d503d6 0x26745b689310826 0x2c8459f89ed0c22 0xbdc10847838f06)) (q (w 0x1fba590c877133b 0x2dce3c18b5f8986 0x21da5bbc7831101 0xea41928b7b83d6) (w 0x163444986870a62 0x2dec1fe453190e6 0xb5c26c86a1021e 0x1634449853105aa))) (q (q (w 0x21cc23984b707a2 0x1eb44ad81bb1262 0x2ddc45587b70e66 0x18fc44c848b103e) (w 0x2e4c1a6861f0826 0x2c5b9848708ca 0x1ea226cc783111e 0x3b407b853183d2)) (q (w 0x1364269883c96fb 0x207c5bb8b7d0576 0x24c4439800b0916 0x2640ba44d98f06) (w 0x26636c81570222 0x2642a0877d0db9 0x26a4534409987c6 0x187c1e88b0502af))))) (q (q (q (q (w 0x5d644d85370826 0x2640ba8afd1125 0x934591889d0a6e 0x21cc44785b70b82) (w 0x226c10a86811262 0x26624488a50c1a 0x1f8424488af0f2a 0x6240dd81bf103e)) (q (w 0x5d6269888f096e 0x237a2dbc6810bb5 0x63c45787950132 0x5d42db881f0912) (w 0x152c26985ad1102 0x2dcc44c84d9114a 0x11cc25b8783111e 0x3dc3d340998016))) (q (q (w 0x934109417581da 0x176e0e183e889b3 0x84a04cc2710131 0x1f044944783856a) (w 0x1854472891f03d6 0x205c0dd80f90b1a 0x18b43d68a1904fa 0x104c30f88a70cf2)) (q (w 0x120448a8931111a 0x264005848b1072 0x1f060f589288017 0x2042005c2710015) (w 0x264005893b0c22 0x1f41be8a1a8017 0xdf6308893a8133 0x9c02381190e11)))) (q (q (q (w 0xf9404483f7142a 0x3144d4895b1366 0x21843d787ad0f6e 0xf4433e862d162a) (w 0x27b208cc4130c3e 0x46600581190902 0x462384c0e71181 0x6940fc411984e2)) (q (w 0x104c1e883e7142a 0xe8c33348af8cfa 0x217a46fc3190742 0x26cc28689ed8312) (w 0x18b443087b701a2 0x187c31383f307b2 0x206a57ec5030826 0x25ea5b9c67f0b82))) (q (q (w 0x1d241d84b778b92 0x70c1b28387063a 0x14241f288af035a 0x26a40028a1510c2) (w 0x11c3db89b30f5e 0x18b43d6895b07ee 0x2c541e8861f0826 0x2d2445241c38cfa)) (q (w 0x28aa1b2c88b106e 0x2924449867f0b36 0x1e9441e87e10752 0x19f40c481af0372) (w 0x22be07685308e93 0x16b43a48b7d10bd 0x189c1f983d90c22 0x207a3a4c4130a06))))))) (q (q (q (q (q (q (w 0xd945ec87490c22 0x6b41e587e086cb 0x5400c47498686 0xd9250ac011002e) (w 0x18b43db89b31262 0x120433e861f0826 0x46408b81c30906 0x8ac32841198016)) (q (w 0x166c12685c1040a 0x9c408c422b8cfe 0xd9649688988233 0x2062496c14300c9) (w 0x2c540fc810b13d2 0xaec5c9c86101a2 0x36c3674b958ff6 0xafa5cac861172a))) (q (q (w 0x202c406818f16ae 0x1bbc06d829f1182 0xaec0f582151726 0x1fec5a185ad0c2a) (w 0x28644af87b90e3e 0x256c1fb80470d2e 0xf9401380c50f5a 0x26a4044886107a2)) (q (w 0x104c30f862d0f5e 0x2c5ca800b162a 0x215408588148113 0x1b3e13e86ce9183) (w 0x2260448b578cf2 0x1fd407981030f45 0x2e563fa89e91727 0x251c4f480f31081)))) (q (q (q (w 0x7a45ca810b1032 0x1fec24585ad0576 0x184446047fb962a 0x2d5c58a87fb0576) (w 0x226440800b0112 0x1fee43f81eb1215 0x1fec27f81eb10d9 0x26a41e883e701a2)) (q (w 0x104c33c862d0f5e 0xd34181861f1262 0x192c1b786370d6e 0x38c14f86a10c9e) (w 0xf9c1f280c503f2 0x257c4d48117000a 0x256c1fb80470f5e 0x187c209862d0f5a))) (q (q (w 0x7e633c8b1507a2 0x1ade43f8b491055 0x7ac41282fd105d 0x24c440e8a1b1692) (w 0x21b407c8b5a90db 0x122c2398931103a 0x1dc30a87ec903b 0x24c440e86b68fdb)) (q (w 0x18b43d6895b07ee 0x19e41e8861f0826 0x2dea35bc1f90916 0x20764398b7d1436) (w 0x1c403381430f51 0x207a032c12b00ca 0x122c35b8899103a 0x1eb44ad83f703f2))))) (q (q (q (q (w 0x187c1e886790c5a 0x29720fcc9310826 0x238a35bc6150c22 0x256c1fb861113ea) (w 0xf4435b83e50e96 0x207650d84130c3e 0x3f40f486110f1d 0x2cfc40e886d81de)) (q (w 0x46404481f9164e 0xb3c504481d8016 0xf4453b86b490ff 0xfda460c8930826) (w 0x23043a5895b16f6 0x21cc209861f07a2 0x271c1fb48c19262 0x3441f3874b12b6))) (q (q (w 0x230403e8a1b08aa 0x21cc209861f07a2 0x7e440e88991262 0x207600581190112) (w 0xdce3c6875f06e5 0x7ac493818305fa 0x184430f879b11c6 0x2c9c27f83d11436)) (q (w 0x224005811903f2 0x2240fc84ff10da 0x8aa3c6c00b0232 0x1c644d3479b80fa) (w 0x11ec20983d105f2 0x21dc1b9818290db 0x1e6c44e861f1126 0x170412686b51122)))) (q (q (q (w 0x24c443983d10b5a 0x1e3444c88a50d02 0x2240fc881d08e6 0x290a044c00b0232) (w 0x7ac46f4119859e 0x7e650d81050422 0x1a0425382351035 0x174c12685e4846b)) (q (w 0x161c47143738b0a 0x22613880888d6b 0x1e36240867715f9 0x1e6e044827d102d) (w 0xfdc47282fd0f81 0x24543d6895b1436 0xf4433c878d0c5a 0x1e6c00584130c3e))) (q (q (w 0x3444988089111a 0xdf240ec08906fa 0xdf6498888d0f1a 0xf44448c99d07ed) (w 0x223447284130c3e 0x1e6c1be89151262 0xfa2460c0890016 0x23043ac89a910fe)) (q (w 0x223420983d111ca 0xdf448a881d1262 0xdf6044800b0f36 0x77431684bf1185) (w 0x256c16788b30f5a 0xc6c17e83f71336 0x20740f5892906fa 0x2c209861f07a2)))))) (q (q (q (q (q (w 0x2e4988089111a 0xc2ca8bf517d9 0x224005881086fb 0x2260f5879e8017) (w 0x19ac20981070b41 0x2c2098986897f 0x1b6435086da8b2b 0x217a36dc0e301ae)) (q (w 0x315a3cdc3f307b2 0xb5c248481188aa 0x207641989488923 0x223600584c11621) (w 0x22ce06980dd0d41 0x14ec35780c904ad 0xf8c16f8b430d2a 0x1c0431a8673004e))) (q (q (w 0x1e8c40e87f484af 0x20740f5882e85bf 0x37410780898112 0xf9424582df01a6) (w 0x104c30f83d104ae 0xb1426884cb12b6 0x15040128bbe841f 0x202c40685370a8a)) (q (w 0x6cc41981688a77 0xc1c107882f0286 0x122c29d88b3007e 0xf4412b83e508e6) (w 0x255c4d487ad1262 0x223426884cb12be 0x168437386350df2 0x19cc31687af058a)))) (q (q (q (w 0x1854209861f0016 0xb7a107c4ff03d6 0xc1c35080c303d2 0xb14405880d05ba) (w 0xffc13e81eb0c2a 0x13fc4d4820f07d2 0x256c1fe82c50b42 0x18b43d783d10f5a)) (q (w 0x104c30f800b0ce6 0x245c459857c841f 0x83c5cb82ff101a 0x13fc4d4861503d6) (w 0x256c1fe82c50b42 0x18b43d783d10f5a 0x104c30f800b0ce6 0x83e00584d51506))) (q (q (w 0x1b3a16fc6111239 0x1b9c29d420f841e 0x142d082570a77 0x255c3d6893107a2) (w 0x1be426884cb12be 0x104c339862d0f5e 0x207600586350c3e 0x207406e81e5097d)) (q (w 0x104c339862d0f5e 0x7ac30a800b0c3e 0x14ea0f2c4ff041e 0x1440585a105aa) (w 0x18b43d789571262 0x187c209800b0ce6 0x37461984be8a77 0x1ebc0f2853b0236))))) (q (q (q (q (w 0x104c00586730c5a 0x83c0f586150c3e 0x157440641e589fe 0x5144df453b9016) (w 0x6cc419816904d6 0x51630a882d1096 0xb0c29d84bf05ba 0x21841f483ff08e6)) (q (w 0x1ebc4d483d103ca 0x19cc31687ad1432 0x2c26a861f0826 0x7ac30a83f5111a) (w 0x79636784ff041e 0x2e4a107c5cd091d 0x3441ff827d03d2 0x794367800b0ce6))) (q (q (w 0xb542da41e589fe 0xf8c12b8c270d2a 0x1e544af861f07a2 0x104c33986f90e02) (w 0x163446c42578c6a 0x2d4418443f586ca 0xc22064c0070192 0x3a40008025157a)) (q (w 0x255c30a83f50192 0x30c04440c9822e 0x2134496879e8113 0x3a400d81eb105e) (w 0x3245cb8c0f0112 0x1c9c31a895b07fa 0x45c00284d10dfa 0x130426a87650996)))) (q (q (q (w 0x44c00080e88113 0x11cc2458089018a 0x1eb41e8825707ca 0x132c26a84ff1352) (w 0x1af431a86f909a2 0x45c00285a10d8e 0x19cc31687af03ca 0x226209861f0016)) (q (w 0x32616a814506c9 0x20ec421892d0e85 0x4ac03880670192 0x11cc3b2885f1436) (w 0x22443083e907fe 0x189c1e883f307b2 0x19cc31687af1352 0x1354260861f0826))) (q (q (w 0x2260f284ff0016 0x1edc3998a410659 0x32630f84130c5a 0xd9c0648611157d) (w 0x144988765055a 0x10419440c9822e 0x1eb44ad82ff07fa 0x1e82020c7b70e66)) (q (w 0x1b6402081458c22 0xf441f983e30192 0x104c339862d0ca6 0x132c26a84c10c3e) (w 0x45c002800b09a2 0x1ada12bc08903ca 0xf9404482ad8636 0x18b43d789a904ae))))))))) (q (q (q (q (q (q (q (q (w 0xf4430f800b0ce6 0x194c1f981450826 0x79408b800b0982 0xab40a242578112) (w 0xfcc044825707d2 0x1ebc4d4865307a2 0x187c20986730c5a 0x79408b800b0982)) (q (w 0x85416a820e8113 0x1e0c412882f0cae 0x206400c881103d6 0x18d41ff87651056) (w 0x143d6896d12be 0xf441f4836d022e 0x187c31687af1352 0x2c33988610826))) (q (q (w 0x83e3088766828b 0xf4406882ad07d1 0x19cc31687af1352 0x1ad212bc4130c3e) (w 0x1844156c913036e 0x212450488428613 0x51412b83098612 0x3bc07e83e9059e)) (q (w 0xf4404480d101f2 0x19cc31687af1352 0x1354260861f0826 0x79427f800b09a2) (w 0x236450d89088113 0x20944ea832e83cb 0xd2c37b43f58eca 0x38c36383e50192)))) (q (q (q (w 0x26a41db811305ae 0x11c162896d0f5e 0x2c54062859507ee 0x1eb44ad83d1074e) (w 0x187c20986730c5a 0x32604481170016 0xf941f081670dfd 0x2ca431d84910db6)) (q (w 0x25b43d789a90192 0x11c16287b70e66 0x2c54062859507ee 0x1eb44ad83d1074e) (w 0x187c20986730c5a 0x32604481170016 0xebc59489db0fd9 0x7c0128a510226))) (q (q (w 0xf8c36381310312 0x284c22d885f07c2 0x3242818bff0386 0x189c1f983d9018a) (w 0x26cc4b687af12ae 0xfdc02382c50f6e 0x13fc08b8089162a 0x256c1e883a70636)) (q (w 0x104c339862d0f5a 0x1d02064c00b0c3e 0x4ac60780710c2a 0xedc0618a25036e) (w 0x21b437f4167822e 0x59c1a5c361021e 0x59e02382c506ca 0x59c28189ed0f49))))) (q (q (q (q (w 0xdb416b82d5063a 0xf64064886107d2 0x1ebc4d4862707e6 0xfdc3db89b312da) (w 0x18b43d6895b07a2 0x22458a861f0826 0x32627f800b0ce6 0x256c1d3814504ad)) (q (w 0x3f407780f90f5a 0x19cc31683d101a2 0xd2c209861f0016 0xfdc02382c512da) (w 0xdb458a87ad12b6 0x1ebc4d483d107d2 0x2184209861f0c5a 0x516005867301a2))) (q (q (w 0xb540a2878d041d 0x26a406480d107d2 0x18b41e880890f5e 0x187c209800b0ce6) (w 0x165455f40c989fe 0xedc07187650c22 0xfdc02382c51262 0x18b43d6895b07a2)) (q (w 0x31408b861f0826 0x5160058673162a 0x1b120b3c61503c9 0x94c1a686a1004e) (w 0x18ec32d839102ce 0x26a40a28b290bee 0x13fc4b687af12ae 0xf441fb8047058a)))) (q (q (q (w 0x104c31687ad12b6 0x2c5406280c90c3e 0x51600586730112 0xafc1468c0705bd) (w 0x5e42a280b103cb 0x2ca40a083b10bee 0x1bf408986d30e8e 0xe4c1c386c11426)) (q (w 0xf8c0c480250f4a 0x11fc23a885f07c2 0x140c5ff81c30f1a 0xfcc1ec80c5028a) (w 0x1ee436f871f0c4e 0x1edc4d987af12ae 0x11c162896d16ba 0x1eb44ad83d107ee))) (q (q (w 0x2c5430f84130c5a 0x45c00586730112 0x32a058c0c909fe 0x2152065c2c508f2) (w 0x1bda089c611055a 0x44c08781418d42 0x19cc0b382dd0196 0xfdc02382c512da)) (q (w 0x256c1e8861f0826 0x87415f40cb86da 0x196c2e68adf0416 0x255c00181138a6e) (w 0x792001c47506da 0x196c08985cd0416 0x6243d283870ba2 0x140c3c6847510be)))))) (q (q (q (q (q (w 0x21841f4836d0196 0x189c1f983d90162 0x255c4d487b90e3e 0x2d743db89b30f5e) (w 0xfdc02382c512da 0x18b43d6895b07a2 0x22458a861f0826 0x32427f800b0ce6)) (q (w 0xfd424583088163 0x51630886b48197 0x1f920b3c1e90f4d 0xbdc0a281bf0422) (w 0xa6c15f824502ce 0xe440c785d115be 0x2ca431d865b0dfe 0x1ee438f80cb06c2))) (q (q (w 0x11c162896d16ba 0x1eb44ad83d107ee 0x2c5430f84130c5a 0xdb4167800b0ce6) (w 0x2ffc3c68b548197 0x3f443083e90196 0x2c406880f901de 0x26cc3d789a90192)) (q (w 0xf4404484ff0f6e 0x104c00586730c5a 0x14dc12940b18c3e 0x1b3a064c9571352) (w 0x22604485950162 0x2292032c06510e5 0x22cc29785ab0d86 0x6cc03287fd08be)))) (q (q (q (w 0xc6c02086db103e 0x223c31383f307b2 0x134426584b71262 0x135441e84c11132) (w 0x11cc1f480d10112 0x18b43d789a907ca 0xf4430f800b0ce6 0x1d8c44040418826)) (q (w 0xfa406880411126 0x18b43d789a907a2 0x21cc30f84130ce6 0x20f426088991262) (w 0x106044800b09aa 0x161c53f8a430f05 0x22644988873036e 0x2c26a883d0982))) (q (q (w 0x220402082cf0112 0xc6c5bd40418112 0x256c1fb808910e6 0x187c31683d10f5a) (w 0x2c33980410826 0x44c31c40659262 0x62443a847f08ea 0x286c095889d1132)) (q (w 0x194449807d03d6 0x26cc4ab87b90e3e 0x24c4439888f0f6e 0x1eb44ad896d16ba) (w 0x26a41f283e901a2 0x2c339862d0f5e 0x229420983d10c3e 0x220404480410b2a))))) (q (q (q (q (w 0x2bf444c40658112 0x21cc06883e31436 0x1d2400140b19262 0xb74350810f0b36) (w 0x26cc3dc871f0f5e 0x45c0238b5d0f6e 0x84444c8a1300fa 0xc0c4b682cf0636)) (q (w 0x2c5417b81eb113a 0x2dec0588861111e 0x1eb44ad83d107ee 0x21cc30f84130c5a) (w 0x22402080651262 0x226a001c00b0ce6 0x84444c800306fa 0x227418180b110c2))) (q (q (w 0x26cc08b807d03d6 0x2c5402382f70f6e 0xfdc5bd831b059e 0x18b43d6895b07a2) (w 0x187c209800b0ce6 0x194044893110e6 0x9c404488810082 0x3943b2812a8007)) (q (w 0x1a5c381400b81a2 0xfa41f280d901ce 0xbf44ae83f68083 0x22610a8ade80cb) (w 0x2482058c3670649 0x169c2d281eb0aaa 0x187c31687ad1432 0x24c400188850826)))) (q (q (q (w 0x19e4308892e8197 0xe001889f0196 0x16da065c0f91529 0xa06cc4a70376) (w 0x8d42d6400384e2 0x1c455a89f68227 0x303c097812b08ae 0x182c41e41458376)) (q (w 0x5160a2816790a6 0x18540fb84f91235 0x20d4451848b053e 0x6ce08b84571306) (w 0x59c0e1c1b7025d 0x22620a2c1450366 0x5140f2c9110c16 0x9ac0ea8782828b))) (q (q (w 0x268c0c1420b9066 0x2a14449420f972e 0x181c107889a843b 0x16843964235913a) (w 0x46c08384910652 0xf4417e8235021a 0xc45184d10996 0x227406e80d3111e)) (q (w 0x5143fe81eb043a 0x228c1e884c109aa 0x34e00180d10416 0x36e41a80db1025) (w 0x59c0698a790c16 0x34426084d5028a 0xc0f283d10006 0x25dc4c540d38982))))))) (q (q (q (q (q (q (w 0x34e00180d3020f 0x24e2086c20b0a4d 0x516305811b93d2 0x114c4d242358006) (w 0x6ec22b812e84a7 0x7ac107889c84af 0x226c12b87fd0216 0x1a1412988930c0e)) (q (w 0x8d445188a7107a 0x4361e88003021a 0x229c14dcb5f1131 0x516001810d028a) (w 0x60c16a86a50f0d 0x286c0f588e1124a 0x184449b848b053e 0xc41a891b01b6))) (q (q (w 0xab630580d10c2a 0x244415d84c310a5 0xc156860b1272 0x4c4101863285af) (w 0x228c068868508ae 0x229c14d8a790006 0x344069814505ae 0x255c55e892481a7)) (q (w 0x1f3c0f582dd004a 0x2514594810b1246 0x55430a891b07a2 0xc30889370c6a) (w 0x5161058166804b 0x1db406282910e15 0x150c5ea8a590b9a 0x18d431183d11152)))) (q (q (q (w 0x31651983070902 0xc06880250289 0x4c40d98976804b 0x238416a806500ae) (w 0x249431185031436 0xc48d83d103d6 0x25b40a041b38c2a 0x1dac4d880470192)) (q (w 0x2ffc2418bd50eda 0x6cc42f89110312 0x38c06b81eb124a 0x246c012883501b6) (w 0xf441f983d9118e 0x185431180d30006 0xfda012c60b01a2 0x1f445428a4b10ee))) (q (q (w 0xf4431181eb17ca 0xc01288a301a6 0xc01288a31312 0x6ac56887fc8283) (w 0x227443b80c50312 0x7ac519888f01a2 0x34c0a088991312 0x9600180251146)) (q (w 0xd32062c15714ed 0x7ac35089251282 0x192c2f786370146 0x1db44af88c7053e) (w 0x694286876b12b6 0x26a41f282db12ee 0x694429850d0eda 0x38c06b82bb0906))))) (q (q (q (q (w 0x24e448d88351222 0xab4305861507a2 0x28e0688003046a 0x2272086c0d10219) (w 0x273460541419846 0x1dac31287211126 0x152c0f584fb113a 0x55e00188a313ae)) (q (w 0x6ce086889901a2 0x152a094c1291541 0x1dac4ad81290216 0x1ff40d589d70a86) (w 0x228c08688990366 0xc06980250146 0x1a1422b8c38821b 0x2262094ca791146))) (q (q (w 0x43453c812902ae 0x34c01280a3114e 0x192012c00301a2 0x238426a805705aa) (w 0x6ec2c681450256 0x185448d862307a2 0x28e00181eb124a 0x217c2408189012d)) (q (w 0xfcc1ec80a31222 0x28e0018611126e 0x25a069c10b1289 0x51204bc1ab0902) (w 0x24dc051881301a6 0xc01283d10c22 0x4360f489f68147 0x28c094c0f30206)))) (q (q (q (w 0x120c5d240a38006 0x1c6a0a2c3d117fe 0x249429b89770c6a 0xf4430a891b03d6) (w 0x55e00188350c46 0x6ce07e80ef0219 0x82e31a829f1519 0x122416d80851371)) (q (w 0x9405181568537 0x28c094811a8147 0xc0c56941578006 0x155c327823906ea) (w 0xafc0ac815b0546 0x1c7c36b8a190f8e 0x2b1c3aa874b141a 0x24944bb85370916))) (q (q (w 0x16b40f5821516ca 0x63c46383d1051a 0x185448d82bb10a6 0x2a0441a826b0006) (w 0xab600181b30006 0xdd400e83070411 0x56c1fe864f0272 0x1b5c4ad87c702b2)) (q (w 0x1d543a58a0d099a 0x122c56381210e9e 0x25dc29b829f07a2 0x214c08586151236) (w 0x7ac15d8b65124a 0x20d41568813033a 0x231c051893902ae 0x7630580250006)))))) (q (q (q (q (q (w 0xd82051c68504a5 0x2b3c58241578f66 0x116419742099136 0x1ff416bc189055b) (w 0x2264260809713a6 0x275c1048893150a 0x227400188a30c0e 0x25e00e81eb004a)) (q (w 0x130c2408ba509f5 0x82444980a31132 0xf4430389d70a96 0x7ac44e8097114e) (w 0xc00e88a3004a 0xc0d98a1a803b 0xc409891111c2 0x1054208840f0c16))) (q (q (w 0x25e0dd8132804b 0x20f4453875b103e 0x1f44c586f30146 0x228c55c88991126) (w 0x10342078411004a 0xc1f983d9003a 0x9624b87cc803b 0x2f520d9c1ad17f1)) (q (w 0x1db2104c4c30336 0x263453b42df8192 0x1c44fb430987a2 0x84218ecc0f0256) (w 0xd4c280432f80aa 0xf2429582f50742 0xd2e3458a090422 0x28241a584a305e9)))) (q (q (q (w 0xd9627c864a8697 0x1e3a1bec457187d 0x30921c3c07100ce 0xe9e18c8393869e) (w 0x1c1a1d8c9a316d1 0xbf45b483250b92 0x6560ca8bd4876f 0x5a1f1c3d1041d)) (q (w 0xf921fac497094a 0x130c0ca43fd95fe 0xffe3958224832b 0x28342fb87c70c8d) (w 0x16c416d83e507fa 0x3e4337811a88bf 0x197a08dc48b106a 0x1d743af878b0faa))) (q (q (w 0xc0c26885cb07ee 0xc08d89768913 0x14dc1e880c48237 0x84419788de818b) (w 0x2d9449280c511c2 0x24e430a891b03d6 0xc33483f30cde 0x204c488811b12ee)) (q (w 0x46e00e860b0006 0x19bc094c1290469 0x8d6001848b106a 0x16b2094c0030251) (w 0x48402b832f9452 0xaec429448f87a2 0x123a268c10b097f 0x20d406d819d1502))))) (q (q (q (q (w 0xc24470859b0252 0x18540f5891b124a 0xc49c84d1022e 0xc4bb82350cde) (w 0x46e00e811b0c16 0x8440f581e911bd 0x25d4334866f1272 0x182c409891111c2)) (q (w 0xfcc08d84150822 0x24e208dc01d0006 0x19ec4bb41298cea 0x46e00e811b0006) (w 0x3145348643173d 0xb5433483d10a6e 0xedc2d783fc818b 0x1d2c50c82d50a6e))) (q (q (w 0xf4453b87510e62 0x962528024846b 0xede2dd82e50a99 0xf8e47183e31239) (w 0x3121fec4591349 0x226c611889d0c4a 0x28c44984110c0e 0xc451866f114e)) (q (w 0x28c33d88988147 0x7608d801d114a 0x7400186051145 0x128c50e401d8236) (w 0x26a452a40a3892a 0xf445cb87bd0eb2 0x31629b82d50822 0x1c441f4825f0a89)))) (q (q (q (w 0x60a08dc9a912ae 0x14dc08d825f8f0e 0xb54208801d07a2 0x13461378812891f) (w 0x214c0dd875b1069 0x204c27cc6f30b0e 0x1f404b4501882a 0x25e47085031302)) (q (w 0xd141a483990631 0xc76496831c8a77 0x4322aec1d90f05 0xc742cac0ed01ee) (w 0x7ac52587848b43 0x188c26a83610fa2 0x147c2d045ab91c2 0x3b40e145a18376))) (q (q (w 0x16ac42985a1027e 0x238456088350376 0x13e431a866907a2 0x1686137801c827f) (w 0x24dc00e813f09a1 0x63c3f1413f8006 0xc09f89c28b57 0x1404470413f8d1a)) (q (w 0x2a5441a45018822 0x270a2e8c0d101ca 0x4fc34689370a02 0x60c492413f8006) (w 0xf6430c450183d6 0x238231dc01d04b2 0x15c03e872d0102 0x7641678205117a)))))))) (q (q (q (q (q (w 0x16b4492824d1486 0x1644207800303d6 0xa64409863b0103 0x24dc488868f04de) (w 0x4fc334801d0006 0x24544a288488c77 0x66c2f78a588c87 0x1dec4a6464f8412)) (q (w 0x215c311865f83ee 0x190c2408beb0c9e 0x197a321c3d107e6 0x1d92327c4810982) (w 0x1f4099800b0416 0x242c06288d71306 0x242448a81eb0c6a 0x190c0b8811707a2))) (q (q (w 0x13640ff40c58532 0x20e45a986a904d2 0x4c40d780d1056a 0x239422c807d0266) (w 0x247c0f589290612 0x166406284810c9e 0x31633482990c86 0x7fe31186250f81)) (q (w 0x1f409881e902e9 0x20ac24788d71306 0x82e08b80030916 0x26dc03e800b07cd) (w 0xd9459a87c511ae 0x18d4485820b03ee 0xf44484891503d6 0x82e0ff801d0532)))) (q (q (q (w 0x1e1c0f581831251 0xd9416a8635117a 0x1a62184c3d10902 0x7dc02387c50e12) (w 0xa641e88a330052 0xbdc58146438902 0x14dc068895107ce 0x239422c807d0262)) (q (w 0x7fc1e883d90612 0x247c0f589290902 0x7fc062820b0c86 0x7414c86690006) (w 0x193a062c599022e 0x4fc06241ff8c86 0x1544a840c58c76 0x167403e813102ea))) (q (q (w 0x82e08b88d71306 0x2fea184c4c31829 0x1a0c06246438986 0x9bc40440c58c76) (w 0x31400e813f0c9f 0x7fe14c81fe8cbf 0x1a1600e826f1476 0x9bc34286231475)) (q (w 0x18ec00e80c50cbe 0xb545f9893e818b 0x197e48e853707a2 0x6bc32f82ad11c5) (w 0x197e260802910aa 0xb321d8c3b1127d 0x254407b80ed00aa 0x238c22c807d0262))))) (q (q (q (q (w 0xa541478adf0762 0x11fc23a88370cbe 0x232c1e883d90906 0x5121d8c4c1123a) (w 0xf445fb465f81ca 0x254417b86a68d0b 0x116403e813101a2 0x249c1d8868511c6)) (q (w 0x24ec2cc84c103d6 0x4fc489801d07b2 0x1a5e31d80c5123a 0xe4c1cc80090691) (w 0x1a0c34b46998632 0x189447846978c76 0x24fa34bc0c50d2e 0x1ad61e882d5132e))) (q (q (w 0x31434b85a11029 0x88a062c63b0c0e 0x9bc40a4697835e 0x254408286988d6f) (w 0x181c0f5820b0262 0x96400183f307b2 0x1f42ce840d003a 0x1054404841111ae)) (q (w 0x4fc31d80c5081e 0x4fe35685b4818b 0x432105c96d1295 0x88c095810d81da) (w 0x1a66488863b8376 0x19c4fb80ed1569 0x24440dd82230d32 0x2384560883510a6)))) (q (q (w 0x19bc31a891109f2 0x10234cc003126e 0x292c1fb82f90e32 0x1f3c3e884791352) (w 0x135459a810f0222 0x238434c894506c2 0xa6446383d109f2 0xc488801d126e)) (w 0x19042a040418c46 0x16ac31d883489f3 0x16ae00181eb124a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,548888),(4,118760477499525),(5,46246430547039911959314453),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,6235476935654773530676),(18,9150598491985956544632),(20,572010483016966175),(21,136904701436001),(22,103366240837765),(24,8117540287059636330629),(25,66497598579374392717058196),(32,343045835352281374619601201256542080000085),(33,9187383869000824160409),(34,1071984268623061157),(36,1376296),(40,13825720463),(50,19608222563470349995623340293432573960),(55,5030552625516973389041000359534712),(63,1843241),(64,2843682610973219506916136001254840965580628028),(68,428365641083155444199657586746),(72,4462669916623847844076646281920645),(75,74961702612134837087043656),(76,77379665184065854176043161),(79,113643749955258445078397001),(81,9335065932723052249140),(85,67102983767833649421090950),(87,1376309),(88,812120101274010197505650245700),(90,136899398893592),(98,77682781830419692210806869),(99,1121515609998917656),(100,1032473428635801320755160563789),(101,8301940156211544694937),(102,7281642569768113944765577919234101),(105,38388006855147505152417817),(106,3791270978761727998263581379426798868959240198),(108,9408979012007553638553),(109,9150287705672744869909),(112,2596388617141344593088267528962068),(122,117108659953811),(130,954862087519248519),(131,8322482228),(134,74959636522753186797224056),(137,9408979012003392888980),(138,92918933930008),(140,125905692598341),(141,567611261144642932312032000848149011267637),(143,174241853795087236320540427932793177374745),(144,1866199586675566982899421140910088),(145,1535797300311064636),(148,1144050653451976801),(150,65289336770480575704268934),(159,32947139744644019507281964),(160,1148554806257565748),(162,38386973837479377618837524),(165,120407060545683),(167,837758051981418645),(171,314474553264177512983009214495),(174,113945095817803035383988232),(176,1008926177124515936),(179,86869472083998),(182,118761685844137),(185,108504929629537204097810440),(186,8264848494286016135264),(187,17614096561584327188257083268694155310),(193,1612345298226176073),(202,21270041497080061025804663764105240598),(207,38690312137563702422642713),(217,106390194929469984315351057),(225,1013428674085724308),(226,118757523628041),(227,9445872504003465158832),(229,122060220833945),(233,10773132750418941878276),(239,9445872507302469804233),(240,19608161693956502602547355574788661270),(242,123153356161076),(251,1711437685778513980),(252,42540468436703942140975248588842172569),(255,2576175540340474232256487670325272),(256,871548477969045276132096270416),(260,2596440612436530886939045869641750),(261,15237587135463770996830),(263,31133566493744192046047254),(264,1013420430365892761),(265,1523884),(267,262470492037476332790507159556),(269,7822320300093566820436),(270,1121520014353563700),(273,761196308493181061),(274,812120101421584155593287475268),(277,77078356043836337471955080),(282,348487693732500605039444789296974095097929),(287,1819512527466668073),(289,981902380337037398),(297,1153058408905646249),(299,1121520012810723476),(303,1873554076613664841),(313,9445872500153563455641),(319,11275280409),(322,15385134029617613938714),(329,14020102025497213886493),(333,2048733844561317598386226358026257),(337,13208400242012188368997),(339,16980091061),(340,16980091037),(342,1121506819476553881),(345,32154463441856617801156364006309754832849589338144),(352,9298122900031526633561),(356,9371954918370355814558),(357,108311694327940),(358,109411205955716),(361,9298059812248247607377),(363,1121506819476496417),(367,874017103607272645568072663117),(368,11953940565911115702276),(372,1031448024021803144),(373,990909029500002437),(374,1031448023216103557),(375,954875284611965060),(376,1026932878649892996),(377,1026937276696404100),(378,1026937276964839556),(384,106390195055573523063570461),(386,314466089676631058704939343894),(388,106390084249005542058156063),(389,12027736550504854511622),(394,963883583378350214),(395,1035941177416278150),(396,1035945575865442438),(398,5030582326405919385440206305001592),(407,1148545459671040136),(408,1035953272983052388),(414,9408974512256620175567),(415,574473094970082798742581878982),(421,2832539043856275085585767484291417324775481476),(422,15053020595190753755202),(424,112709740839044),(426,126457663258823),(427,113809252466820),(429,315820256148460409418912161102249963167880),(430,120406322233476),(431,871548476862200095464049188896),(432,1720444885033213983),(434,21270183535847008782439235897457713212),(441,9445881513402145546409),(443,1117009261793714201),(446,136904298537113),(451,9297920205609078169724),(453,76775497453693314849685680),(455,1044928033289470001),(457,574473094970082798192624205956),(459,124825649582289029129879566),(467,315820256432433954840263435291243008016516),(472,103679292520219358141342164432647067583542181765051376724291002421),(475,1044961021390299300),(496,163423802254450953630540414980),(497,5111731781229001317420945998782486),(501,14020102025499227496493),(503,815235655193903188),(506,1013431426018943123),(508,13023824702788266934294),(510,1153058407294771353),(511,1020094028021528041776340344900),(537,963886881912594521),(550,977347095474798616),(558,9187487474335262245016),(559,2596457945713033125996770752086093),(563,12080840825),(580,314472437127551907862588047439),(583,28082416157113882961840871886784471113),(584,2150158272886700121074969509773318),(600,1135030266232471708),(602,3088737),(606,140202765713438),(607,140204376522782),(615,4259616578595242576905648076708780280992071711),(616,136349643374645),(620,12483698857),(628,77379554463060768935116959),(632,1148538865956675741),(636,881451091441421184915596877892),(637,106390084249006641569767455),(639,1376377),(640,108208011201744185575792713),(650,2109625644956490476513404620685320),(651,972894627769155717),(658,3449191),(659,98966717841460),(664,810740851458211892),(666,9445746396616225038496),(669,574473699433001609407595872390),(673,871548477895258300936702566432),(677,98964502642718),(686,125905424130207),(687,128107601911976),(688,68010194889103605864071327),(696,1153061707843379419),(701,1035941177416278159),(702,102762421305909871135760404),(703,140203236565190),(704,3671433088694405910588113956806729),(707,1013420428419661977),(708,7221260807318735326679160785797124),(710,8301940149613870915732),(714,9150346255218894872696),(720,6235476935654773530649),(725,2765598686831071070550726078423892663583809567),(726,2089132),(730,1639370194458083372),(731,77078356066365883634942109),(739,968384432145899668),(744,5030594715478050810511372172304405),(747,1153061707843379407),(748,139654017630414),(749,8296347353719751609328286917107718),(751,140202833805527),(762,140201154904094),(769,15938536383717355175986),(791,70125667467947571225632921),(796,139100301328436),(798,15384998937023700680772),(801,2596440612436530886939045869961247),(802,945824880326280696911385862223),(806,63140865368410444705342629295335899156),(807,123155503644725),(813,1720445434923434078),(814,1589841045729689694),(815,38386973837479377619034141),(834,2089338282383977228402261456756809),(840,1751936540138848260),(841,871548477747684348346891501597),(842,14020097521899533074524),(843,761195758737367173),(845,15237325868953573064711),(846,1823994134176776196),(847,136350784225382),(848,1842008532686258180),(849,1032474637598514425730978979908),(850,1032480683002335215376782622780),(851,38386973855493776128655380),(852,765085634516693075998571724820),(853,3547445),(855,15237560108916392214578),(856,33551602663459632861003820),(858,2089338282383977210387313057144852),(859,138548666662965),(861,1013396238090010760),(863,1843368),(865,1157564204535513140),(868,3121511),(869,968384432145957017),(870,972894627769245832),(872,107598235323379625314820132),(874,1860043277731553353),(875,3547421),(879,3547423),(881,3252517),(883,3350821),(884,981901280825409620),(885,8458747765990530529969706325409810),(886,123315119627687931564097602),(887,1783483730447679532),(888,14352044320389790793794),(889,1013420428419653785),(890,1842030525603495980),(896,14942340130748496445506),(897,119688268305299409180672066),(898,125906161991732),(902,3252537),(904,15385134061506068627506),(905,140203034181662),(910,70125630574459423940616337),(911,3547457),(912,1022574139598789430053159231561),(914,17114169503),(916,3252551),(919,3449161),(920,3481929),(921,3514697),(922,6235715655576511996049),(923,14020102025498287890517),(924,14610298737421724516418),(925,127008023060633),(926,80273342496875),(927,2596448042192571269001982016880671),(928,1026900988382969956),(929,900800198816596040),(930,262470492148165809933201719312),(934,2596457943597154669238087837810717),(937,1153052358302605393),(939,38388006850629059836379167),(941,4686035992510107738141),(943,3514711),(946,725163659088871452),(948,954843394345042004),(953,7674606730971398152334),(954,136901277941812),(958,3449189),(959,3481957),(961,1409183),(964,846786653983331405525146026057),(965,3481959),(967,1134987379439861884),(968,139648514031763),(969,1143994578694602878),(972,16712015912),(973,614085965567167192560529236053),(974,963850593599782998),(975,1035908187637710950),(977,684627416702812184),(979,1008886589873487968),(980,810728206269186100),(981,657604719426961424),(984,3121529),(986,1697923586885197894),(989,102762421323924269040902169),(990,31133566489239492302766102),(993,1026930674324283433),(997,118757994471557),(998,1117012568181407864),(1007,138548666663033),(1009,2535556242401824443232662807896093),(1015,140199812562974),(1020,1148541614803321039),(1021,123152148201512),(1023,1612355193965158470),(1024,1148541615004549255),(1037,1153060608667254941),(1040,1135026966690889852),(1041,77379554463061318557016224),(1049,12685058205),(1055,77380550686333686760734924),(1056,711649014467035166),(1064,12483698853),(1068,126035239624313445773123661),(1069,1035946675981058195),(1070,14497276039),(1071,614085967227608355171911016596),(1073,38388006990260992337158173),(1074,3671433088694405910588113621262409),(1075,107900356057288093106585673),(1076,14020097521897922011165),(1077,812121612837113087063264665670),(1079,126034354072504369630814285),(1080,940942028977764200924333088845),(1083,8486403092793753395252),(1084,2596462902913983667603504901062688),(1086,37480722203628425615786021),(1087,1013420428419604549),(1088,98966248038452),(1089,255046176716743414041964478484),(1091,8043748802220925706372),(1096,56829060859668953746319891544708669522),(1104,14020660469652991516764),(1108,21270224108098994920349051613742800928),(1109,113648325013502753336262744),(1110,86871083065377),(1111,54407897589304490827218996),(1112,86871619936289),(1115,8412616104406569263134),(1116,1035946675981107400),(1117,8412616109904127402024),(1118,1032480683002357733374919475260),(1119,8412670170691841892436),(1122,98966516506685),(1124,139654620700759),(1126,9445746397716005191887),(1127,972888031169290280),(1128,2535600813381616266739538607964192),(1144,138549807513702),(1152,123153758814238),(1159,65894058146388948185825332),(1164,85770362929180),(1169,215417284015135404566960578564),(1178,99516809453721),(1182,954873080286290009),(1183,103366958043230825345597513),(1185,1008923978503233625),(1187,99517413433477),(1189,14093889002893778796638),(1190,103367511432038939215175702),(1191,6383316631413488566420),(1192,574473094970082794893888102536),(1193,1720445434923302995),(1194,62870636594538024132477063),(1195,3416421),(1196,1148536666665377990),(1197,3383639),(1199,3416445),(1200,2596457946921811371658809914654752),(1201,2596457951153457591200931113533472),(1202,7564052382712138514580),(1203,8264880019479850287132),(1204,12544200349122673844244),(1205,113643749955258445145481289),(1206,3383679),(1207,316951038064065637309894852668),(1208,21270102396305980740333672865468776477),(1209,123709488226505),(1211,12147720312),(1212,1013428674085724296),(1213,108203214782563847118823494),(1214,8006697641899207491636),(1215,977365239832674376),(1217,977347096280104984),(1218,8006697660041149349940),(1219,4686036011203080994904),(1220,136901278269492),(1223,8486515702584237949065),(1224,2892119),(1225,3137889),(1226,316951037510550711913381756960),(1228,2393557092557860909359176994029588),(1231,7969804157050457325598),(1232,977365238222078024),(1234,1153058408301666473),(1236,3416405),(1237,2892117),(1238,87421375987736),(1239,103668968123693699798007840),(1240,21270041497080665636292930020198367264),(1241,3514721),(1242,127008090284233),(1243,3449173),(1245,123709487833241),(1246,999917878962102407),(1248,8412724170455587283040),(1250,2596457951152867254853227287904276),(1252,140754200232137),(1253,689132662241525788),(1254,8006697660043565269044),(1255,8117540287063462060180),(1256,8191070527389791625358),(1259,16711122996),(1260,14093889002893778796654),(1262,139104864895060),(1263,16979525716),(1264,139100301197364),(1265,16979230772),(1266,262470492037476332793191841836),(1267,968384434159108228),(1268,1148517422124474516),(1269,118761685852295),(1271,14093889002893778542623),(1272,7969709598505209856136),(1273,8560262140434176327816),(1275,1116972980930379896),(1276,13208440774408767553606),(1277,1153060607593390268),(1278,1153060606586618013),(1279,2793781),(1280,977365239832690760),(1281,38690312196115996345122910),(1282,2109620692289638961272484285153300),(1283,1035950523265114246),(1284,1013420430231675033),(1285,2596388617443576038981975849304084),(1286,3514709),(1287,725165861937872926),(1288,3449209),(1289,123314344747336099095494722),(1290,981897982155915292),(1291,1013428677844189343),(1292,3383655),(1293,1013420428419604628),(1294,981897982156111924),(1295,77380587521269540660576461),(1296,139654017630407),(1297,9445804950007913750725),(1299,98966247473193),(1300,1044930232648499336),(1301,9445872504002324045993),(1302,9445804932963134414984),(1303,316950433453500798318284529724),(1304,1035937876733272169),(1305,4686035998007800537158),(1306,14020102025498287898677),(1307,7822320306140880773172),(1308,844313797031088026777872433212),(1310,7822320290747717984280),(1311,118757524570133),(1313,125907236135081),(1314,116559507521589),(1315,136904701542484),(1316,871548476862227118710610714641),(1317,3449175),(1318,1135033560404377661),(1319,115759001083088888255889478),(1320,21269757543346214365297005674463756296),(1321,21269757543346214365297005674597974024),(1323,21269757543345609902387198359876403208),(1324,2596457951153051749319410840993824),(1325,2596457951153051740310012026126368),(1326,9298185943824139460677),(1327,68010194893611054185111712),(1328,103367843486943064869191750),(1329,1139531116677685405),(1330,9445795942809799827632),(1331,8412616116501197168692),(1332,566272399024613354727307357104507089207369),(1333,102762273731957281459183645),(1334,1135017067729715261),(1335,9298185943824139755625),(1336,77380034150470326601253037),(1337,4706043976286440924873786215661721),(1338,614085967227608350223638888593),(1339,102762421323925919114084425),(1340,810733705034899477),(1341,3121493),(1342,7708157487304587147752997806112788),(1343,8412616116498780954676),(1346,16711950537),(1347,127005673029672),(1348,127005673029657),(1349,1157562005512503348),(1351,389300641935232441915544405250418111856657),(1352,1148557009174143198),(1353,8458230324885248585012813404741700),(1355,14020102025497214083132),(1356,21269757543345609902387198360010915872),(1357,141303955308668),(1358,2596388616234539516378306794725396),(1359,977398225181523992),(1361,102762273731957281459380292),(1362,720662262310903941),(1363,12618144956902162473030),(1364,1135000024628887676),(1365,14497275999),(1366,62870636653085369849487502),(1367,2596388618048038957796489825615894),(1368,7674624745369370738828),(1369,102762421346446116274118676),(1370,87421711712403),(1371,136903627710599),(1372,7896161325634938413108),(1373,117659019165749),(1374,13134550211474074664996),(1376,316950433490317721422740758557),(1377,972864940955279495),(1378,972864941223780500),(1379,102763306749625409193877524),(1380,38388007003775639376035900),(1381,9408852909568585629841),(1382,139649252048949),(1383,1535784104560877641),(1386,309521885785468468857410125844),(1387,255046176864330880180107755593),(1388,17047068830),(1389,3121509),(1390,7221379649562506678158902086107156),(1391,314470321470415540720478142508),(1392,2941269),(1393,262468981064678267941168398340),(1394,13208400238713586212934),(1395,8560302678878136598664),(1396,9445746397715736633504),(1397,14429184071),(1398,118757994471559),(1399,126458334470312),(1400,69521536635568426669375641),(1401,871548476862213607912533917727),(1402,136904768757976),(1403,1148541614467629209),(1404,77380587521266241387438240),(1405,15975623494759893843988),(1408,703177750965524787600768081940),(1411,9445746394417134690464),(1412,1121524414547656776),(1413,7969898751339095335045),(1414,3800484193329906098249),(1415,14094316845408269082742),(1417,99516473909395),(1419,316951037805698615443467182112),(1420,123709958054101),(1421,31058091870267404045425355146334599523536998932486),(1422,1013428124397019272),(1423,12544222869320035377220),(1424,569520426790217308335617138740),(1425,140754603008222),(1426,812120101089506725772176728081),(1428,14093889002893577216031),(1429,17047199902),(1430,2596462895357311828775237358714900),(1431,887303695062114436),(1432,1148536666665377993),(1433,62870636594536924620849285),(1434,4686035995259021262879),(1435,1144034165945630846),(1436,114852675792889670577651741),(1437,131402243891334),(1438,871548477895258297638033424416),(1440,972895730905170079),(1441,1711438235534327867),(1442,37480722203628425615786028),(1443,37480722203630075017445425),(1445,1040453574210543817),(1446,122060220833993),(1447,140204713033950),(1452,13134568226422474448964),(1456,12147720276),(1457,1071984270166909129),(1458,136354877857879),(1459,8560194582591139094664),(1461,108312969494662),(1462,9297974257601169498236),(1463,9445746397716005167305),(1464,118761685827679),(1465,1148557007965757597),(1466,140754602934479),(1467,108207678930658481849278534),(1468,269902968788186869195566759980),(1471,519972726879255022191171031727895971479596),(1472,127008492937417),(1473,1878070871991222332),(1474,138546921832478),(1475,9335169515514481582200),(1476,1117012568382709880),(1477,2596462903819903255551482318520352),(1478,2596448046424069914590413289291808),(1479,140204444541150),(1480,122408425186410819356295234),(1481,6678405983748827086872),(1483,103366958002694580072947734),(1488,574473094970082794893887996036),(1489,316950433490362762367823249437),(1491,2596388618048186536255428713775124),(1492,163423802254450952530827460612),(1493,123708548317337),(1494,115457138711705835902189662),(1495,9445746397715669524640),(1496,108203214755541699263127625),(1497,53198639737299335484866695),(1500,38388007003775639376035869),(1501,174245343525668602186471679578310405824544),(1502,871548476862200092715202641951),(1504,140203236335814),(1505,7969808679346279424133),(1506,14020102025499227553845),(1507,106390195037559124554063901),(1508,118757524668449),(1509,972877036053012627),(1513,9187528000683587739782),(1514,21270041497080665636292930020198055958),(1515,174244180065786698759267905817051402936352),(1518,13245338772204134662232),(1520,1153060607593250989),(1521,13023977843319620042840),(1522,14093889002893778600023),(1525,1144031963700273247),(1526,106390194929467785225043999),(1527,140204444549336),(1528,140204444541144),(1536,107598235323386772274618404),(1537,711654512695975969),(1538,14315015698960621871108),(1540,21269757543345609902355670411289698312),(1541,972888031773270164),(1543,761196308224704647),(1544,14497276111),(1545,761195758468890769),(1546,106390084249006641838227487),(1547,140204444418249),(1548,981897982155816976),(1549,140202833797318),(1551,9445746397714998100125),(1552,9445881511201511907504),(1553,17114800359),(1555,14020102025499227422765),(1556,871548476862227120910640603161),(1558,8560081978854747472005),(1559,99516138332307),(1560,77380661308244735987212496),(1562,1148541614803345562),(1563,70125667467947571359850649),(1564,140754200232105),(1565,2576128491667288936085707345477676),(1567,136904298922153),(1568,7563957791726800871560),(1569,9150292209824074612856),(1570,871548476862218111512295505951),(1571,21270041497080061025804663766722543647),(1573,972895730502148233),(1574,9371972909126613450884),(1578,136903425753172),(1579,972888031169290375),(1582,87971198992405),(1583,15237542086821637013574),(1584,316949224417000725294837596230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc16a81730a01 0x17b41e282ee82e7 0x5cc48d85bd1486 0x7ac492820305fa) (w 0x9342d5805700e2 0xaec42985ad07b2 0x24dc00e831b0006 0xc48880411272)) (q (w 0x308418c4173818a 0x166c10881eb0b57 0x25c50d8105049a 0xf642d6817311c2) (w 0x74062825907e6 0x204c02089391222 0x208c50440418006 0x24e204bc3c90422))) (q (q (w 0x18620b9c8c903fe 0xc49b83d90102 0x19ec00e829904b2 0x1040b98003126e) (w 0x7400189371026 0xbf434f40418b42 0x2063a5895b07ee 0x204c20681b7012d)) (q (w 0x23842078911082a 0x7e449c41738822 0x25c0dd88350eb6 0x244412c83f307b2) (w 0x740b98853126e 0x2384207840d018a 0x10420a88130822 0x123c08a40418006)))) (q (q (q (w 0x202c40b86230c6a 0x115c13780031306 0x742818607187e 0x114c57440978082) (w 0x123c4ab84f8822b 0x189411a853714d2 0x202c401880d05aa 0xf4430382531846)) (q (w 0x1041be8599018a 0xdf435b85a1012e 0x242a04bc041003a 0x7431a81ff091e) (w 0x24a4240823482e7 0x24a20b9c173122a 0x5ce0b986230c4a 0x120445e876d0611))) (q (q (w 0x7e6485884d0cf6 0x29a44ab84f90235 0x7e431282350a6e 0xb540f581730576) (w 0x166400e829907a2 0x35208dc041018a 0x1db418186371352 0xc2408889b114b2)) (q (w 0x130c0cd80d58412 0x7fc47282bb1086 0xf440f588db0c4a 0x120433d8299000a) (w 0x7e631181fe82e7 0x1fdc45884c301a9 0x308c40686250576 0x5cc1fe81f9102e))))) (q (q (q (q (w 0x260c33d848108be 0x1400183d10236 0x1664319801d0532 0x190a06ac0c50082) (w 0x245c198884b05fa 0x247c46c81eb0576 0x19ec24081f907fa 0xfcc06a89091016)) (q (w 0x104303801d07a2 0x3562d08097018a 0x130434285990761 0x247447180971226) (w 0x7ac49386250c0e 0x74062804107fa 0x1c841ff411b81aa 0x26a426181111636))) (q (q (w 0xf8c15d8a6910aa 0x232c04b891307a2 0x14dc3128a5d11c6 0x741fe81eb124e) (w 0x3140208607123a 0x205406a811b1276 0x25e00e826f01aa 0x10602080c51871)) (q (w 0x3161838303042d 0x10604b840d0081 0xc020868b1221 0x1ad40e28064812f) (w 0x130431182d507a2 0x46e33f893881ab 0xc47080d50d3d 0xf641f9850308b6)))) (q (q (q (w 0x204c02080970236 0x1a2c02040978006 0x5ce306891a81ab 0x25e00180970082) (w 0x43642f82230219 0x8ec5bf41c5835e 0x1f540bd865b071a 0xd9c3b0875f0dbe)) (q (w 0xf441828209129a 0x188c0cd8b170982 0x5244b282f483f3 0x27dc2f084d90686) (w 0x166c03e81e9040a 0x14e43298c4c83ff 0x26c423f8ade842f 0x85c0ff82f71406))) (q (q (w 0xc46383d107b2 0x19a458b84c10a72 0x14320ffc5370c46 0x1a84509834d05be) (w 0x122409281ff0036 0x13041e881eb124a 0xa34311819b162e 0x4340878111051e)) (q (w 0x214c014829503f2 0x20d44638669038a 0x96406a89110cbe 0xf641f98003003a) (w 0x4942ca8130824b 0x244432f883500fa 0x35606a8003003a 0x49617b82cf1331)))))) (q (q (q (q (q (w 0xc02080d502e5 0x204c02080970236 0x25e00e826f0006 0x35613287bd0d3d) (w 0x24e426a831d10a5 0x6ec25384b70b6e 0x14bc06a89828237 0x39441a84a70376)) (q (w 0x204c04b8041003a 0x3560018911096e 0x1d2c4ad8b970d3d 0xf4447082d507d2) (w 0x26625b85390132 0x7fe50285ff04d1 0x244440980970131 0x20d204cc0d50006))) (q (q (w 0x35606880e50236 0x46e24a84a30f99 0x14cc24a839d0f99 0x23844c18af90a5e) (w 0xc06a42179222 0xfa44ff81fe81ab 0xd3435082dd03a2 0x13342698111021e)) (q (w 0x1fc442982970536 0x6ec0df81b7106a 0xc46383d10312 0x1d2c50c8500846b) (w 0x161c47082d507d2 0x244406a82df87a2 0x1f32181c0031026 0x2be429784e9092a)))) (q (q (q (w 0xc0a183c8e11306 0x244404c80d5046a 0xc4098041003a 0x35615d89388133) (w 0xc26188530982 0x19449240998132 0x206a032c05703d6 0x20d413285490b5e)) (q (w 0x1d644ab800301ca 0x163447082d5129a 0x129c06880971192 0x39441a81bb0082) (w 0x8d60018911003a 0x8d4089c1bb0225 0x7406880e5106a 0x244404c88130082))) (q (q (w 0x282447042358006 0xfa4181c2cf05aa 0x23244a687591352 0x2d92184c00307a2) (w 0x2a4410b81e11646 0x214c06c8835031e 0xc2402080970576 0x204c04c8911046a)) (q (w 0x174c5b241e18006 0x2a3c36e8a4b129a 0x7840df87f10536 0x16b414b818f042a) (w 0xf4406c8a91106a 0xaec42988c7003a 0x26411a83090082 0x36600189111026))))) (q (q (q (q (w 0x2444470898315f1 0x25340f58b6483c3 0x85e1f4874b12b6 0x85a18ec3d105aa) (w 0x41418c421787a2 0xd241a08a1b0b16 0xefc0dd8217059e 0x23844c181e100fa)) (q (w 0x139c26e87cd063a 0x9641f983d901b2 0xc2404b8041003a 0x204c04c8911046a) (w 0x19409540d98006 0x34404c83d11192 0xb5407288350376 0x204c48885d111c2))) (q (q (w 0x20d40898003003a 0x10400e80d101ca 0x19600189111026 0xf4416a808107d1) (w 0x256c44840819192 0x23241e883e90e96 0xc04088e110fe 0x13a426f87cc8227)) (q (w 0x2640898812842f 0x44e03280031222 0x139c26e85c50f99 0x129c0dd85b71036) (w 0x19416f42358b5a 0xb7e00189111026 0x31409e847b02b1 0x7ac5b2892507ee)))) (q (q (q (w 0x1b5c4ad81ff03a2 0xfa43aa874b0d56 0xc463801d07a2 0x6fc3f8829b0606) (w 0x20d414b818f05be 0xaec429810f046a 0x204c04b801d07a2 0x36400189110132)) (q (w 0x196020811300ca 0x7e206cc5c10425 0x1e6a089c029052a 0xa20e8c0d10a06) (w 0x20d40d7885304c6 0x34442f89390cbe 0x140c0fcc3f307b2 0x20d20ffc003003a))) (q (q (w 0x7449c865f021a 0xf641f985030006 0x14dc56f8a02821b 0x11fc46381eb124a) (w 0xa414a828f165a 0x6240d780e110a6 0x19d441a81ff021a 0x741e889390cbe)) (q (w 0x7f42f2410d8006 0x12743e682370baa 0x170412689fd02c6 0x7442d682af16e6) (w 0x10400e80e5106a 0x58e08680970006 0x17241f38ae10545 0x1f41158a2d08e6))))))) (q (q (q (q (q (q (w 0x2d9449286b511c2 0xf442d685c106e6 0x43404b80410006 0x204c04c806502c6) (w 0x10400181730006 0x204c0db830680cb 0x78410b40979222 0x6dc4708983012e)) (q (w 0x16b204bc9111026 0x4361d480999456 0x19600e826f00c9 0x1020b1c0410d12) (w 0x24fa020c0650c0a 0x11644e441d19322 0x7f65068a6a83c3 0x12420ffc3af1649))) (q (q (w 0x87444c42178586 0x8d603489f6843b 0x26a43b6810d0a15 0x226c2ba8872821b) (w 0xa6e0768792846f 0x2442157c54d1235 0x15a434f42c38d7e 0xc0e2e0837285bf)) (q (w 0x8d2183c1d91451 0x534238423580e6 0x228c1368888829b 0x18943c443098c0a) (w 0xac614382b0863b 0xaa410985c50ca1 0xd0623781528663 0x102a01ac035165d)))) (q (q (q (w 0x163c1db434389da 0x71e34581c686cf 0x9ca1b9c43b0d99 0x1a3408a42738d16) (w 0xb1e1638ae2822b 0xc021c6c0051751 0x105c11243018cf6 0xec600283e0844b)) (q (w 0x248a1dbc6210c89 0x66c18243bf8216 0xf863128720860b 0x1a120a2c40f0289) (w 0xb1406243e3881e 0xb1633688a8818b 0x1602070c3d701c1 0x106c0ca43d78cee))) (q (q (w 0xd2e22a834a832b 0x652070c40f01c1 0x120c28941958216 0xffe567857c87fb) (w 0x1532229c1af1081 0x15a4020445f85de 0x315c0ba812e88f7 0x2a144044489941e)) (q (w 0x181426888a2891f 0x20d432f80d48923 0xfcc1ec8911038a 0x124418486051146) (w 0x71616f817281ab 0x354379849591c2 0x24ac18480650922 0xb7406240d58c0a))))) (q (q (q (q (w 0x26a452583e914c2 0x2b7c32d87cf0fa2 0x44c08781eb124a 0xa54070892b118e) (w 0x2e9c23f8029051e 0x19d426a83d10336 0x214c45189111272 0x386184860501aa)) (q (w 0xf4410881251411 0x1244070808111c2 0x24e426a88c90612 0x5cc30280d510a6) (w 0x17545c340818c0a 0x16b433f8a2d0456 0x120c0868a6a81c3 0xf4403e80e1106a))) (q (q (w 0x24ac03285651146 0x214c488819b0986 0xc24248860501aa 0x238206ac0810cfe) (w 0x19406a810d85be 0x5cc18486051256 0xf2404c40d58c0a 0x246c08680998d02)) (q (w 0x20406a85650c1a 0x1814495830900ca 0x103c16140818c22 0xd2a06ac6050102) (w 0xfcc04b8a090012 0x103c488840d07b2 0x204c20888e101aa 0x14e43028081082a)))) (q (q (q (w 0x20420789110d16 0x25e30281730c0a 0x238406a859b0131 0x103c4888411012e) (w 0x2022040c6050102 0x235a04bc415081e 0xafa04cc40f0822 0x184418440d5847e)) (q (w 0x200400b890e821b 0x382089c4e709ba 0x39441a810d00fa 0x181404080df1026) (w 0x37c0fc881281c3 0x238408680e11222 0x184430280811146 0x4340e2806481c3))) (q (q (w 0x38630280e11256 0x1252092c6111145 0x24ac03281bb0b1a 0x43407080e5106a) (w 0x20406f881301a2 0x184430288a30c0a 0x20d4072812480cb 0x2444470858d0376)) (q (w 0x105420784111026 0x344086860500ca 0x1f0c45d40658102 0x37e27f80648103) (w 0x38633f83030b59 0x43648f85671251 0x71644d85671139 0x270448541f984e2)))))) (q (q (q (q (q (w 0x7e40f580de8457 0x37e30680650006 0x1f40fcc3070b59 0xb0e2a883f6847f) (w 0xb7e40585671019 0x236a06fc61101bd 0x245a181c5730ace 0xc0e18188d90ada)) (q (w 0x122183c0171081 0x27f2184c0af144e 0x12a450e43e98552 0x1ae407544918932) (w 0x1e9a075c0050d22 0x2e224ac0f101fe 0x19f40944499814a 0x170411385e88253))) (q (q (w 0x12a620e88d6894f 0x278a266ca451129 0x23cc06f84d384e2 0x137e30280df0c1e) (w 0x3112254c4190951 0x18409544e98336 0x14064a9831c89f3 0x20622a4c0ff0f51)) (q (w 0x14022c0c7db1826 0x302a280c95b12da 0x841704587889e 0x1e4a010c32b064a) (w 0x15b444942e181fe 0x17e418e458b913a 0x25b44ad8b2909aa 0xed41e080108b1b)))) (q (q (q (w 0x244420b88e08b2b 0x6940d687da8b43 0x17060f584fe8b6f 0x111c20345c59242) (w 0x248461189328ba3 0x23ba2ffc5c51256 0x109449586198c12 0x198c202463b8862)) (q (w 0x19062a78aef134a 0x190446e84210c31 0x1cc28b4641881a 0xdcc07f873c8c8b) (w 0x9ec442807d0b8e 0x108c46e88ef13d6 0x203c320892b085a 0x17fc49988ff0c76))) (q (q (w 0x10342ef463b881a 0x24cc47f863b121a 0x1d42cd8c2c8c77 0x197e21f85de8c83) (w 0x24ac137860b113d 0x10d4201468184fa 0x1a06340880e886b 0x227a342c271113d)) (q (w 0x181449582710c22 0x1a7e22085de8d33 0x12042ad86c91141 0x72c20488ef05ee) (w 0x187449785a70b4a 0x23bc30b86848d43 0x168c0cd89630902 0x13dc42786770b52))))) (q (q (q (q (w 0x243449786a1096e 0x120430c46858d3e 0x213c0cd89628c33 0x16a42d184b709ee) (w 0x24ac20286190cf6 0x1a7c486892f0d0a 0x18b43d888a08c33 0x15b4240861d0cee)) (q (w 0x111c46e88ef1256 0x243430c84450876 0x1a0434c892f0d3e 0x23fc49985ff0c76) (w 0x18665e2889e8bff 0x15b446e8445080d 0x16942ad855505ee 0x1f4429285c50b4e))) (q (q (w 0x186c2d285a90cae 0x182c30c45a78ce6 0x168c32d87cf12be 0x181449785a50b52) (w 0x16962238aab0cd2 0x101c42e83a117a5 0x1694319855f080a 0x169c495455f888e)) (q (w 0x30fc35f455f8abe 0x10f420245a5887e 0x17fc2af86808b4f 0xa8452c455f91fe) (w 0xf042ec80448b53 0x1a3448945c5869e 0xebc10d85128bff 0x11c400b421b91a6)))) (q (q (q (w 0xe4c0c0817d0ed2 0x1f40f581d70b8a 0x11640218607055a 0x12143e389b30436) (w 0x23d425881e910d2 0x194c3028599049a 0x6943c188e902aa 0xa5c4748029108a)) (q (w 0x22544318c548087 0x6bc0f4882707de 0x23b431081330262 0x14420bec4c103d6) (w 0x14043b581d7835a 0x1dc46987e7075e 0x23b4260817d00fa 0x216c3b4417d83d6))) (q (q (w 0x86e038807d00ce 0x101420384f5062d 0x209c02188948c33 0x6bc0f483ef0fce) (w 0x86c0998131036a 0x7ac474817d11ce 0x1f9c4bc804282fb 0xfbc44a8827036a)) (q (w 0x4cc0d7813103d2 0x10e4bc88e90cea 0x10c31dc2bb11ed 0x23a4282817c8087) (w 0x1f4c1be864b17ca 0xa643c3878b12be 0x23ac47a81830c6a 0x181c44a86050cd2)))))))) (q (q (q (q (q (q (q (w 0x23dc101860b0c66 0x86c46988e70576 0x7ac476804300fa 0x5f62cc8bee8087) (w 0x10141388611112d 0x109c401421b81be 0x181448145058856 0x86c06f84050d03)) (q (w 0x1a161be86be8437 0x86c269468d9206 0x1f7210dc21b13be 0x225a269c1a70326) (w 0x277a34cc89501be 0x2382032c90300ca 0xdde1ec842b06ee 0x17a2350c2d516b1))) (q (q (w 0x186c48343a38746 0x1ad61e28a1c8d5b 0x13c235bc4db0435 0x185418144f18936) (w 0x30ea360c1eb0d7b 0x15fa148c29d0522 0x9043a2429d80aa 0x1b1e14b80288d8b)) (q (w 0x18ea364c2990051 0x7c4522463b8982 0x23aa366c60b112a 0x23b452985690c0e) (w 0x18ec42246cf948e 0x6d459d463b8986 0x11411680c10176 0xebc3f38077040a)))) (q (q (q (w 0x76447540458752 0x1dac02b86d5040a 0x23b417e85110d9e 0x11431d8417148e) (w 0x1b3443d859903d2 0x211439a87e6808b 0x6940cd81ad104e 0x23dc01488448d9f)) (q (w 0x182c44a85ad0f06 0x209c11187688da7 0x1b3e0c481a50d9e 0x1b4c367824d0089) (w 0x182c44a867b0532 0x1b3443d81e918aa 0x115c1be8af0808b 0x6bc62b81ee8d9b))) (q (q (w 0x218c42288270086 0xa6434188f70052 0x234c2268b090c66 0x189c312863b008a) (w 0x31544768895022e 0x182c52386cd11d2 0x113630584cc808b 0x10c47b86c91089)) (q (w 0x114063844d02fa 0x45c62a86cd11d2 0x10e523860b112a 0x2fb426183e10ed5) (w 0xd3c1bc838a808b 0x178401c83488717 0x2872226c075040a 0x1a62266c4f309da))))) (q (q (q (q (w 0x1a0c0f0463b8c1e 0x1b3646281f68d33 0x101a058c36d0161 0xdb621d81cb140e) (w 0x61a367c2fb0649 0x2ae20480ab074a 0xc5a369c3170815 0x28bc1f343178732)) (q (w 0x1b6e2208a168db3 0x192a36ec4f70815 0xb34205447988f2 0x47e217811e8def) (w 0x2c8a37cc4db0809 0x7ac47e46fd8d0e 0xadc26c46ff8c3a 0x23542cd832e8e0f))) (q (q (w 0x24d4414848b10ca 0x184447389050cf2 0x1bfc30b81db00e2 0x9c444b861511f6) (w 0xcbe27f827d100e 0xf5c102859b11a9 0x24d40e0890500ee 0x23ec30881d5049a)) (q (w 0x3bc30a85ad10be 0x239c47c86ff0c4e 0x7a43ce47098576 0x264c27d47098e12) (w 0x211c30889051296 0x9c444b86ff17d6 0x239c47c867d09fe 0x2ee2385c6531286)))) (q (q (q (w 0x24142b388290902 0x217c30888fd035e 0x185447d870b03d6 0x9f440384ff0c4e) (w 0x239c47c8271112e 0x3f43ce470b9286 0x201c385871981de 0x7a4138889704fa)) (q (w 0xcbc384470b89fe 0x201c27f870b120e 0x185c138889704fa 0x7da384c271112e) (w 0x1514245829f15b6 0x28241a582cf120a 0x1bcc47388fb120e 0x185c21980cb1052))) (q (q (w 0x23ec0f588fd0a6e 0x13fc0e481dd03b6 0x9c444b827d100e 0x1c621a5c62b0e12) (w 0xe3a315c26b03d2 0x1f2438f82bf0b36 0x1844482848b03ee 0x20a40c7862b051a)) (q (w 0x1bcc03e80cb108e 0xd2c30b88e70866 0x225c13e880709fe 0x241c339870904e2) (w 0x122c2b38ac88697 0x32c0f5882911fa 0x18ac146861711ce 0x1844482861511f6)))))) (q (q (q (q (q (w 0x122c4198828871f 0x24141c788d510ca 0x1bfc30a861111f6 0xe3e315861711ce) (w 0x241a315c0f90d75 0xb54473438f871e 0x1aee281844b1342 0x239c6008a0911a9)) (q (w 0x7ec35d81310202 0x1ebc4ab8545059e 0x23f42b385370c5a 0x7240ee88fb03d6) (w 0x241c339834b071e 0x201c13888970dfe 0xd2e38484ff04fa 0x19e41c7c48b10c9))) (q (q (w 0x184446a8829120a 0x185450d88fb13d2 0x185c3ce88e701de 0x1c241a581e9065e) (w 0x9c440388970dfe 0x1e72197c27d09fe 0x27121a5c06700e2 0x1aa413485fb0c02)) (q (w 0x12042078a3f0bf7 0x239403e84590532 0x1aa6453826f102e 0x2cdc07684ef0381) (w 0xc3c2e28793080a 0xe4c0f38ab7055a 0x241c30385c71742 0x167422c83d90d52)))) (q (q (q (w 0x229c137881700fa 0x4c21c9c50311ca 0x1f422c8393006e 0x2394453826f102e) (w 0x79c2e282f48727 0xd241a3803b0056 0x1f41c986070796 0x205c22c83d90b3a)) (q (w 0x79e47288a704de 0xf921c9c40f09d1 0x1aa64d489570da2 0x2da35dc60911ed) (w 0x10121cfc0c1073e 0x127c29a46d189de 0x1c2633b8b8c8dff 0xd2385c4490a59))) (q (q (w 0x2b344534035845a 0x79e0e481e6845b 0x171c004829b0381 0xd2403e87830266) (w 0x2174128824d0bc2 0x8b403e81e7040a 0x784305893b0cd2 0x24e448385970c0a)) (q (w 0x1084211840f11ca 0x2bba0f3c40d0a06 0xdcc170422d8e76 0x27ac116807d0b8e) (w 0x106440b88e5120e 0x1aec49c8431085a 0x205a116c40d11ee 0x79e116842503ce))))) (q (q (q (q (w 0x5ca116c4a10e15 0x1a43d441738c0a 0x19b42608b8a8537 0x12862128b3c85c3) (w 0x1aee443830d0021 0x11ac1cd837b1439 0x226c586889c8737 0xd4c25280908e17)) (q (w 0xd4e1de8a1c8123 0x287238dc27910e5 0x1adc58380a30a6a 0x1ad61dc86b48a6b) (w 0x28342aa85f314ed 0x1a8435187810f0e 0x17ac2f685c90b5e 0x2e9a2aac5370ad2))) (q (q (w 0x5022f5c48107a2 0x181c00e889b0ad2 0x308c3854141913e 0x454449470b8c0e) (w 0x299c4da81c4822b 0x184c53347218c26 0x1012390c721086e 0x9ec4394727899a)) (q (w 0x1d1e1e4858a8e7b 0x112c44b80031129 0x184c17847498882 0xbc61f88379066a) (w 0x229a19ac4470809 0x1d3e33486710cce 0x100a3aec3bd0fc1 0x1114204475f8876)))) (q (q (q (w 0x10223b0c1a90ffa 0x14d23b1c63b081a 0x14d6290851d0a46 0x158c2c547678c76) (w 0x6b43ae45638aca 0x1d8c23983a9171a 0x1d3c1cc83b50ac6 0x149a3aec39b073a)) (q (w 0x14d444c45278c36 0x149e31d85270eba 0x11cc1d4819b1719 0xe641da85630ec6) (w 0xe743b388990e9e 0x170444e439d8736 0x20f21cec39d0c3a 0x18e21cec39d0a4e))) (q (q (w 0x1db42f989a914ee 0x224c0d28513171a 0xea4202840b0666 0x207c31d839b08e6) (w 0x108c1bd8a1d093a 0x28c44c8491112a 0x19f444c43b5873a 0x1012293c39d0146)) (q (w 0x158e1cd8535888a 0x183453346398c76 0xed629383b50c72 0x189c1cd84610809) (w 0x28c1da84910c76 0xccc202439d873a 0xe6c31d839d0816 0xe762bc8a868667))))))) (q (q (q (q (q (q (w 0x225c39d83b59126 0x149e30e861f113a 0xe76449839d0b15 0x7142bcc1eb046d) (w 0x20f44568c468c73 0x15fc17b83cb0576 0x229444c867708e6 0x1d3e1ce86390666)) (q (w 0x22742b7823f10e5 0x225c1e886390e9e 0x15941cd839d0a6a 0x8fe29388990846) (w 0x9c023c0470761 0xf9c1f283f7129a 0x1db43b589a912b6 0x18e61e884c10a12))) (q (q (w 0x18e444b85350739 0x11cc1d4823f114e 0xccc45286770736 0x45c0aa88990846) (w 0xa7418a423f8a4e 0xa762c58a670afe 0xccc258823f1101 0xed41e4823f912a)) (q (w 0x1ad211fc23f0e8e 0x184c0e243158926 0x8fe11f839d8b82 0x225c44a839b0395) (w 0x10c420c84230ffa 0x149e18a8898876b 0x2ebc449457f876a 0x22540018427112e)))) (q (q (q (w 0x226429085230afe 0xed611f839b076a 0x1f8444c81a90e11 0x158c3fe83cb0792) (w 0xccc45284730752 0x170444e861d047e 0x2940c341a9876a 0x20f42058187862e)) (q (w 0xef450e846d0336 0x6240d4837b0736 0x170444e861d171a 0xed423983a9047e) (w 0xe643af84ae8a43 0x1ff429083cf06b2 0xdec1cd850304fa 0x10120d4c1a90666))) (q (q (w 0x148644c839b0a3a 0x19dc29041a98352 0x6a619988a50352 0x1f8440f84f106a5) (w 0x1cfc0d681a5107a 0xdec23983a9171a 0xed42e0889d0c3a 0x6a444b8003112a)) (q (w 0xccc4528679047e 0xc44a83151132 0xd4e11f81a9112e 0x1edc4d982010a4d) (w 0xd4c453866b0c5a 0x6a444b8003112a 0x170444e861d076a 0xea419988a5047e))))) (q (q (q (q (w 0xf444e241a988e6 0x125c44a88c514f2 0x1a1423986b50926 0x228c4c4866f0c6a) (w 0x101444b42018352 0x14741cd8201047f 0x224c21488948403 0xcce1cc83b3086a)) (q (w 0x124c44a84290229 0xdec1cd8333143a 0x228c34287fd0a46 0x2ae208ac2010352) (w 0x1a141008115062a 0x87208ac1a91146 0x225444c86bf0282 0x226408a88a70926))) (q (q (w 0x226435a81a91146 0xe6c44c851d047e 0x18cc2ee8666822b 0x5061cd81a91146) (w 0x111c100c70b112d 0x6a44518473139a 0x17bc0ca87ee862b 0x741f2853f0c8e)) (q (w 0xcce33d889f07a2 0x2e3c44e8569023d 0x225c221889314fe 0x257c13c88730666) (w 0x6ac250876d1352 0x226c44a83150ffa 0x50420686070c12 0x19ec1cd84730752)))) (q (q (q (w 0x6a44518989022a 0x17940f585d88283 0x16bc184859904a2 0xf3c3b6895f0c8e) (w 0xea420684430a26 0x19ec281837b08e6 0x504453863506b2 0x4540d581171312)) (q (w 0x1ac218ac1a91146 0xe5411d8b43184e 0x5ec4a5865b0c42 0x1dac36f895f12da) (w 0x132428787770eda 0x10120bdc6350cf6 0x1daa11dc39b062a 0x188c260850f0416))) (q (q (w 0xea40d5823b112e 0x229c08a867b08e6 0x6a445189890282 0x19ec2608be48417) (w 0x8ee3b5896d1312 0x144c11d8335112d 0xc563fe89890cf6 0x225c260823b0a1d)) (q (w 0x19ec18a840d080a 0x103c11f423b9312 0x188c31c423f881a 0x225411f8335112e) (w 0x8ec0d2881f0936 0x504453820b0ffa 0x19ec1cd84730752 0x6a44518989022a)))))) (q (q (q (q (q (w 0x82e21c84028283 0xdec0a08609095d 0x262408a85030c7e 0x2a2a0a0c1a91146) (w 0xf9429f86470c6a 0x181c1e881631136 0x11cc44f8609112a 0x504184841b1312)) (q (w 0x1db44af89a9022e 0xea4239841b0a26 0x262408a867b0356 0x18e211dc1a91146) (w 0x2254258840f02aa 0x1a0c45386090c46 0x18fc23983a90476 0x262408a867b0a06))) (q (q (w 0x5560a081a91146 0xd641cc820b095d 0xac0c3420b86f6 0x11b41e784b10362) (w 0x82c50e86090816 0x262431f81150a06 0x6a4451837b0736 0x2cb2015c155112e)) (q (w 0x20f4264817b023a 0x101422387fd0056 0x28dc33d8473113e 0x1a0c4538609112a) (w 0xe6c0aa88970282 0x6a445189890752 0xcd43fe402b822a 0x110c202411d8356)))) (q (q (q (w 0x55444b811d0056 0xe6c0d488a3022a 0x4560e584668057 0x18ba0a0ca390db1) (w 0x51c40f41558b36 0x13242418471107a 0x19c42888513096e 0x133459141478846)) (q (w 0x61e277883c82f7 0x228a0d4c1990ec2 0x183431f89890af2 0x18fc4c488a30c5a) (w 0x174c0ef817a8417 0x5ee31d85650cfe 0x1edc0d489b3028d 0x1654211820b0fc2))) (q (q (w 0x22641d4802b0796 0x84403e83471742 0x1c8444a8565088a 0x186c31d830f046e) (w 0x228c0e2817b114e 0x18a4440863f1312 0x5ee31f89891146 0x2872105c4c90cb5)) (q (w 0x1ada11bc4ef09ea 0x8ee31d8899087a 0x228a0bdc60d02f5 0x18fc4c4823f89fe) (w 0xcce35d8408862b 0x3182164c34f0591 0x226421183358cfa 0x187417b817b0ac2))))) (q (q (q (q (w 0x226c187889d0a6e 0x12b430788950c1a 0x18ec53186bb0782 0xd4e31f89891146) (w 0x228c1a981af08cd 0x119a1a9c63f1312 0x2624451863b0a6a 0x28c29543958c7e)) (q (w 0x226436183c9087a 0x12dc1ca439b8c76 0x228c21189e08767 0x25ea1dac63f1312) (w 0x2d3c2e4867d17ba 0xbdc306889b02f6 0xed4187889d0c3a 0x228c31d830d0736))) (q (q (w 0x27821e7c63f1312 0x18b43db89b30d26 0xed41e788a70ce2 0xc340bd839b0346) (w 0x18ec187889d0c3a 0xf3e31f89891146 0x68c1da867112e1 0x183c44c88a7112a)) (q (w 0xecc1e784e509ee 0x18740bd8353103e 0x228c31d830f113a 0x68e3f0863f1312) (w 0x5ec1da867118c1 0x227429b861d05ee 0x18ec306889b061e 0xd4e31f89891146)))) (q (q (q (w 0x166c51582730561 0x16fc32886bf08ce 0x8ec1e480a30d76 0xc341a988990d86) (w 0x18fc4c488a30c76 0x5ec33e89708147 0x18ec187889d0c3a 0xed431f89891146)) (q (w 0x9cc1f4881e84e7 0x183c44c88950332 0x229c33f84e3099a 0x1f8431d84b70146) (w 0xcd2051c1a3107a 0x14dc30e82f702f6 0x183444d830f113a 0xc34051839b076a))) (q (q (w 0x18fc4c488a30c76 0xc3433e839a8147 0x18fc4c488a30c76 0x5ec1cd83b518c2) (w 0x14dc30e830d05ee 0x228c31d830f113a 0x183444d863f1312 0x16bc33485ec8347)) (q (w 0x255c3d68b590c5a 0x18743ff87871432 0x9ce128859b0796 0x226411d81c70d75) (w 0xd241678273076a 0x5ec2cd825100f6 0x227417b860d1136 0x100405183cb061e))))))))) (q (q (q (q (q (q (q (q (w 0x2624451863b0346 0x119a051c3150c7e 0x226405186bf0422 0x68e31f89891146) (w 0x1274328814d01b1 0x36615489fd143a 0x1a4c239881b103d 0x18b43db89b30a1a)) (q (w 0x77c2e9889d0c3a 0x108c2df867f02f6 0x228c0d1860f112a 0x13fa0a6c63f1312) (w 0x66c0a681c78b36 0x13dc266883d0cfa 0x18ec4538395096e 0x68c31f89891146))) (q (q (w 0x119c2228b70829b 0x119c45141df978e 0x30da139c9890477 0xc542cd8273088a) (w 0x28c31f863b0782 0xcfc222846684e7 0xf64051863b0b36 0x18fc4c488a30c1a)) (q (w 0x18fc4c488a309fe 0x225421b8406862b 0xc5618a863b0146 0x278c2118be3028d) (w 0xea41e587e10352 0x186c051817b062a 0x228c31d81a30ce2 0x77a0a3c63f1312)))) (q (q (q (w 0x108c31687b71366 0x124424e8895103e 0x186c051817b0c76 0x2624451814d0ce2) (w 0x9cc50e81a30c7e 0x5341398a1d028e 0x51e13e88a28147 0x30420a6c63f1312)) (q (w 0x18ec0a687fd088a 0x13cc5a740a38146 0x32443e414d8baa 0x3264ab8c010d42) (w 0x196a0bdc2d11545 0x13141d583250722 0x224c216888f168a 0x262445186710146))) (q (q (w 0x2bac19241a38c7e 0x68c23f886f0a12 0x18ec60085410442 0x1ccc3d6896d12ae) (w 0x26a458f87b71366 0x186c338862d0f5e 0x28c449842d0ae6 0x68e31f89891146)) (q (w 0xc2c19285070cb1 0x1ae439480e9000e 0xc92003c6f10e72 0x13141d586550722) (w 0x7c185832881d3 0x1ce400387290002 0x29dc2be848301d2 0x17dc2fe853702f6))))) (q (q (q (q (w 0x223c53f8b1f0346 0x26a431d83f3113e 0x1ccc3d6896d0f5e 0x186c338862d0f6e) (w 0x224c216889b0ae6 0x18fc4c488a30146 0x1e08b89e30003 0x101c00fc1eb06a9)) (q (w 0x1c44c87490d7e 0x226c05188930ae6 0x18fc4c488a30c76 0x3a6271821a800f) (w 0x2624451863b0e92 0x38444e41a38c7e 0x21cc508896b0c3a 0x2944288805f0ede))) (q (q (w 0x10b41d483c70fc2 0x183c44a80a31126 0x18fc4c488a30cfa 0x101c00f84fe81c3) (w 0x2624451863b0146 0x2d14351401f8c7e 0x2e343d783ad0756 0x85433e81a50c5a)) (q (w 0x118c238828b0426 0x224c2168573111e 0x2c8c44e861d0146 0x18fc4c488a30cfe) (w 0x2c7c5a341a98906 0x1c7c4d486a3057e 0x2e343dc87af0756 0xa3433e81a50c5a)))) (q (q (q (w 0x6a450e85bf0ca2 0x36430e881f0906 0x15cc4478b23113a 0x28c449842d0cfe) (w 0x6a631f89891146 0x19fc2d68665094d 0x13dc41e819b01c2 0x194431d84cd096e)) (q (w 0x29fc0d484cd0b7e 0x18ec00f843b112a 0x229c0d188990cfe 0x28c4498573000e) (w 0x18fc4c488a31136 0x29dc2f9896a803f 0x1db43b789a91422 0x38621685730a1a))) (q (q (w 0x12b440f81910cfa 0x12dc27b84cd107a 0x229c31d80a31126 0x18fc4c488a308e6) (w 0x1aa458f887c8323 0x1ebc1d689a90d46 0x3843168b8d0712 0x187440f867d034a)) (q (w 0x644591889d01b2 0x11cc248889514fe 0x68c44c842d003e 0x223c00388a70cfe) (w 0x226c05188930ae6 0x1e31f89891146 0x7e26283ab0a11 0x14ba06cc06d1665)))))) (q (q (q (q (q (w 0xf92015c5330056 0x220206ec0dd058e 0xf440ca41918372 0x11bc35d41958902) (w 0xb8c2038b4d019e 0xc20d4c43707e2 0x7ac35f403181fe 0x4520efc43b131e)) (q (w 0x86e41e849109ea 0x88621d82370809 0x2b2411084ab1189 0x20f42398721085a) (w 0x229421d83f3133e 0x312c449421b8436 0x231446842218876 0x287445284ab0336))) (q (q (w 0xc4c25b846b0922 0x11cc1b681cb080e 0x10b418d87210876 0x1dc39e42738442) (w 0x1cc43b88a490fc2 0xbdc25b86770652 0xb3c2038405114a 0x3c413983f10c1e)) (q (w 0x1c8402b843b0f52 0x101a139c221085a 0xb4621d82c7809e 0xbdc25b867714a5) (w 0x6642038405114a 0x1ac3f0860f075e 0x88421682d104e6 0x66639080570876)))) (q (q (q (w 0x1be4203849f0d75 0x1cc3d480f10352 0x66444c81df00d2 0x26ec41e40738876) (w 0xbdc0ae419980e6 0xfc416784070c5a 0x3c416387a882bb 0x10b410d803102ba)) (q (w 0x66444c82210ce2 0x1c84039899f0c36 0xc602b843b07e6 0xc4039c6091145) (w 0x576309889a8063 0x6661b985490261 0x27c20d4c43b10b9 0x6620efc81f1396))) (q (q (w 0xc621d80310352 0x66630488a31102 0x30a20d4c49f1439 0x13c24c421b8992) (w 0x136c2708a1c8443 0xb1e1d58bbc84e7 0x16a20d4c4930351 0xb4631a84850cda)) (q (w 0x6ec00780f70121 0x1fe417484b2801f 0xc641a78359067a 0x200a048c3c9068e) (w 0xc2e449882501f2 0xc5614382270425 0x1ab218cc1051435 0x6945d143359192))))) (q (q (q (q (w 0x1f442928182867f 0x256c57283f686a7 0xa7c41343739432 0xe4627f88128713) (w 0x21221cac1931031 0x228a1cdc7eb032e 0xc44b43b38e92 0x240a1dac8951146)) (q (w 0x7021e7c8f301be 0x113c32244018176 0x6f60de8aca885b 0x21aa06ec0dd07d9) (w 0x257c058869506d2 0x18b43db87330f5e 0x4ca058c66b0c36 0x1921b4c1b708ae))) (q (q (w 0x189c19a44358c0a 0x10de25485a0866b 0x82a235c4e51631 0x1a141d9420b8cea) (w 0xcc625683308767 0xe2a0bdc42102f5 0x103c2f5438b86fe 0x124616a86a888e3)) (q (w 0x113219fc67b067d 0x81c362444d8b36 0x124e25b86f6840f 0x7e2022c4170089) (w 0x81c0bb41f98b22 0x81e360889282ef 0x15b40f586bd1139 0x6ec5d54207840e)))) (q (q (q (w 0x37c452875b103e 0x126e0f582de8933 0x212a103c271040d 0x2472253c84d0ace) (w 0x27ba255c9270ace 0x242256c4d5149e 0x12ac256810d03d2 0x32c10882f7094e)) (q (w 0xf4430f81eb038a 0x9c431485650826 0x81c379845500fa 0xfcc00180df0d7e) (w 0x1f40fc88a68123 0x185441e84990197 0x81c13886f30122 0x2b1a048c0030d7e))) (q (q (w 0x119a091c48b0246 0x9f4048849b0c2a 0x290a048c6bf0006 0x15c2103c1d914e6) (w 0xb0c5d644998d0e 0x126e511883e8587 0x1bb41a684cb0cb1 0x12c61668406895b)) (q (w 0x133631b84650c95 0xe121afc3ad06bd 0x4c36943858b86 0x13c627088cc89df) (w 0x18ca284c4f70a69 0x10fc2cc85030bfe 0x17fc129450f9116 0x94e281856911c6))))))) (q (q (q (q (q (q (w 0xd2418c8009074d 0x286c29481bb12a2 0x18cc40a82ad00fa 0x10420684150582) (w 0x25dc497854f04a6 0x23d4303891d0c4e 0x241444585990c12 0x94e44588f10a1e)) (q (w 0x94a160ca5d0659 0x255c56e425380fe 0x11145a543199352 0x94c0488936865b) (w 0x14762e089368a1f 0x12ac13886151149 0x12ae49b80030a3a 0x1476445826d13ae))) (q (q (w 0x3440768145106d 0x4ac290c50f1226 0xdc0954523902a 0x205403b8251040a) (w 0x2aa4255851d0b32 0x205428e80770a46 0x12b2291c4ab1536 0x2a9c17c831f0bb6)) (q (w 0x26a44ad896d02f6 0xebc288876d0ed6 0x1304311840f07a2 0x249c0e88510895b) (w 0xab40f588e305a6 0x143c489840f07a2 0x1304291851d0956 0x143c48986691536)))) (q (q (q (w 0x3220e8c4ab102a 0x11d43958759044a 0xf8c36a893f0ad2 0x247452e89270a6e) (w 0xf44465860703d6 0x14742878913081e 0x142a064c8e30956 0x256c3b68aa70642)) (q (w 0x1304207874b1352 0xc8c4d78aa6844b 0xf4411283e5063e 0x322112c4c1081e) (w 0x78428789130982 0xab640a84ab03a2 0xc7e48e847b124d 0xab449d86071846))) (q (q (w 0x24bc0e881e111c6 0x20542878913081e 0x238a0e8c4ab0a3a 0x1a643038c23063e) (w 0x143c489840f125e 0xab6255851d102a 0x24bc0b181e10191 0x12ac28e8815081e)) (q (w 0x244c156893b0982 0x44425640c98a1e 0xb4c42a8675060a 0x20dc0dc81af0fe6) (w 0x24bc47182250906 0x143c489840f1196 0x20dc07b8aa882c7 0x4c40688521028a))))) (q (q (q (q (w 0x147440a850f1226 0x3240b1807d08b2 0x12ac0e882ad1276 0x1472064c8150a3a) (w 0x157448e414583d6 0x238c0a289270ad2 0x104255881505ae 0x2154207892f0a3a)) (q (w 0x143c48980c90336 0x1fcc03b8251040a 0x244c28e8815035a 0x12ac2cc80c90a1e) (w 0x12ac4eb826f0a3a 0x326187871c8083 0x249c30e87b5013d 0x102c17b84ff03d6))) (q (q (w 0x185448e80e1096e 0x194c5c2819b0846 0x185c47a8041120a 0x3e44f484fe81c3) (w 0x185c47a8483106e 0x24145b685c6828b 0x58e30b88f50082 0x51407088e309fe)) (q (w 0x51630a8a6e81c3 0xb4c07c81b902d1 0x1434288883708e6 0x185c47a8423178e) (w 0x28440a2896a83a3 0xa2c14381d10ede 0x23d418d8ad90426 0x66c0b8861b0c2e)))) (q (q (q (w 0x746070893b0992 0x7860b188e30cfa 0x10140bf846f02a1 0xe1c067828902be) (w 0x23d402089050262 0xe1a0afc26b0c2e 0x57e0af81351796 0x5fe30d867112d5)) (q (w 0x19f4112c0e11275 0xb4c30a82c08513 0x109c0a2805700ee 0x185c47a816311c6) (w 0x5fc3db87330256 0x238c30b88f50512 0x20da144c163028a 0x304c0d782d307fa))) (q (q (w 0x78442a42ad8312 0x58c4718427055a 0x786144861711ea 0x1dbc508817f0449) (w 0x1104489867d03c2 0x514020890502be 0x185c47a816311c6 0x5fc25a82ac82bf)) (q (w 0x3840e8893b10aa 0x58c4718427028a 0x38633e861711ea 0x57c07081fb0255) (w 0x11040fd813081c3 0x24140af80e11226 0x38630b88f50082 0x2db4070860b126d)))))) (q (q (q (q (q (w 0xf4c1ea821681c3 0x315a0a2c3ed07ce 0x13fc4bb415f888a 0x1cc44a40e181c2) (w 0x187c1ce862c80e7 0x272c0984163912e 0x1f405188a5090a 0x13a43f7417f90e6)) (q (w 0x5fc0b187b71366 0x28c4528677112a 0x1cf20b1c41907e6 0x1ce039889300fa) (w 0x1ff444a8031112d 0x74621884230832 0x162c44d86071145 0x7862a7831b0ad2))) (q (q (w 0x15b42fe861d1761 0x6dc275802a842f 0x1bfc089802a844b 0x1c1c2cf402b8d0e) (w 0x16bc2e485e90bc6 0x17f432486130aa6 0x153c17e831d0bf2 0x24444a861f0d0e)) (q (w 0x1a14451841d0636 0x178c2c286be8227 0xa242e185ac8513 0x2864089889d0ba6) (w 0x1ebc3d6895f12b6 0x12dc343841d1156 0x139c26e8a1d0a32 0x19e446288970c3e)))) (q (q (q (w 0x138c31d88a50376 0x44e44c86851146 0x224c1718a090d7d 0xa740894289912a) (w 0x287404882890636 0x138c26e84e7112e 0x44e44c86851146 0x1ce44a807305d1)) (q (w 0x55444b82e50e4d 0x1cc22a88730122 0x1d1c0e281e10ade 0x228c37e889d0b16) (w 0x1a1c5ba41e18d0a 0x1a1c5b742899132 0xab60d584a0853b 0xb0624081991129))) (q (q (w 0x226c0f585691139 0x225400e8607043a 0x1afc281889f0c12 0x8742d28896843b) (w 0x4740cd8186843b 0x61e0be88a6823b 0xb4e0cd84c910f1 0x1ff441e8697103d)) (q (w 0x22640d5819b034a 0xc43fe42d7843a 0xb8e4498a37085e 0x87444c82c11311) (w 0xba60f586188583 0xb4c3b685f30c79 0x18d4174883d0436 0x19ec3198683114e))))) (q (q (q (q (w 0x2624160821d1132 0x342cc860714fe 0x1f1c0fb81868437 0x3dc55988c5141a) (w 0x1ff4038813101a2 0x87444c88930436 0x262416086071136 0x12dc31088788437)) (q (w 0x19ec4da8405113a 0x18d4160821d1132 0x61e16b81871312 0x61e0c3821b0ee9) (w 0x1ff42e380370899 0x26943048895084a 0x87444c818705c6 0x1bbc1e986ea806f))) (q (q (w 0x27e42d885cd15be 0x14945a18647184e 0x19643e787d112be 0x198c45386350c42) (w 0x101c20282f7096e 0x22743d485370186 0x226c44a81eb13d6 0x227c30389a50c12)) (q (w 0x87444c867b111e 0x5b401b82c11312 0xdc2e88308806f 0x5b601b83088187) (w 0x61e01b8bf115dd 0x86e31a867b10f1 0xe0c0b242d78c42 0x1ea40a180ed02d2)))) (q (q (q (w 0xa3446281af1616 0x317c3df42e99312 0xb8c18882e903ee 0x188429b856b05ae) (w 0xdc43982c11132 0x229c06182f7096e 0x874164816d1312 0x1741c642c9830e)) (q (w 0x2acc0e6832907aa 0x26a4248872f14ee 0x143419f876d0ede 0x224c1718a7f0aee) (w 0xb0410e88990cf6 0x2b7a02ec5391312 0x309c323897b0b62 0x1f444af85251686))) (q (q (w 0x1aec231894b0f9e 0x2274310856b0592 0x19ec447805d061e 0x21cc160821d1132) (w 0x30c17b84b7006e 0x229c0cc88950c6a 0x5b408b8989030e 0xc4403c812c80bb)) (q (w 0x1a941468164839b 0x1ea4396814301da 0x4b402b806b0652 0x262410e88990cf6) (w 0x29fc2bb822105ee 0x2340e6889305c6 0x13f43f0881f078e 0x4740d681a5143a)))))))) (q (q (q (q (q (w 0x226429c805d0312 0xdc43982c1043a 0x66444a80c30742 0x226a01bc16d030e) (w 0x101401b805d8c0e 0xd3c1ac84ae806f 0x18d42608bba8187 0x5f430388a71136)) (q (w 0x120420d81ab0cf6 0x7410e88991312 0xdc44b8609112a 0x47644f827910e6) (w 0x13041f289ab0a85 0x2254453848107a2 0x262433d860902fa 0x87444c841b0356))) (q (q (w 0x1c6c08e8037112e 0x120401b8200823b 0x229c10e88991312 0x47434c87fc825b) (w 0x253416e804682cb 0x26a452583e507ce 0x120420783d11466 0x2f9444a87cf0fa2)) (q (w 0x188c08e867b0c12 0x225c10e88990982 0x229c023c989006e 0x17602e889302ca) (w 0x11c08ec12d1129 0x181c02e889b0c12 0x130c1fc84e8808f 0x1824170811c80bb)))) (q (q (q (w 0x11c242829f034a 0xdc44b84171312 0x229a08ec21d1132 0xdc44b82e102ca) (w 0x11c242829f034a 0x224c10e88991312 0x103c3ba4047823a 0x226401b8897008e)) (q (w 0x1c2c4494037843a 0x22542408447112e 0x22644c4803708a2 0x9c1d84047843a) (w 0x292c4b483e507f6 0x19643e787d11352 0x1304519833f05fe 0x103433d86350c46))) (q (q (w 0x262424081171126 0x22541e8821d1132 0xdc223889708a2 0x9c02388a6804f) (w 0x11e54487fc804f 0x11a08ec76d06bd 0x18c42aa412d804e 0x1e0c2cc83a9049a)) (q (w 0x29fc2b48309023e 0x224c01387fd0356 0x1204169883d1136 0x1034096889d0c42) (w 0x262433d8635006e 0x47208fc21d1132 0xd4c5f2411d90b2 0x22540cc88970982))))) (q (q (q (q (w 0x87444c867b023e 0x4b444e88931312 0xbec54c411f9136 0xfcc22e41658756) (w 0x5b610e8027006e 0x1db402d89a901b9 0x6ac33d82ad14ae 0x1664128855481bb)) (q (w 0xea41d787e10612 0x474341816501ba 0x10e4160889514fe 0x47c453816d112e) (w 0xdc206867b113e 0x226401387fd0356 0x226c2b48989043a 0x9e096889d1126))) (q (q (w 0x9a06ecaeb0a19 0x16d439b40278c0e 0xb1208ec797069a 0x18942608a330aa2) (w 0x18940ca854a823f 0x10340d5811f0cf6 0x1ff413c8873003a 0x87444c898908b2)) (q (w 0x225c313831b12fa 0x227c01b80270886 0x9c22c8046825b 0x9e096889d006e) (w 0x22c5584037828e 0x19ac30d8b0e808f 0x8fa096c0271146 0x119a0a3c1eb004e)))) (q (q (q (w 0x2264051858b0346 0x19cc33e88a5114e 0x9c45181470cf2 0x61e013823a82db) (w 0x119c0d1c4410809 0x1a0e6c0271146 0x138409688a50e0a 0x27a003c4e3114e)) (q (w 0x78a096c61d084e 0xb9417685c51412 0x126a0f1c58f06ce 0x55428d82f716ee) (w 0x1afc5d582110b36 0x28c0f1889b038a 0x2844292812d1126 0x61c22080070fa2))) (q (q (w 0x138c26d82730d6a 0x51c44e861d039a 0x1e01388a302da 0xb4c52185ad114d) (w 0x2e9c1f685f9059e 0x13fc0e285c701a2 0x1dbc4d48a110c5a 0x227430e84fb0eda)) (q (w 0x228c0e8816d028e 0x2294240819b004e 0x2aac00388990146 0x9c4518467088a) (w 0x2ab 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626466575291520329982048370712),(1,66527433515093),(2,548888),(3,1013428125738639412),(4,118760477499525),(5,46246430547039911959314453),(7,8301958157964865118341),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,6235476935654773530676),(15,871548477969045276132096204873),(16,54504919585414888494128214616442478662),(18,9150598491985956544632),(19,16711581748),(20,572010483016966175),(21,77077323008160408767037492),(22,103366240837765),(24,968391029953863732),(25,66497598579374392717058196),(26,108312969576589),(27,12080021529),(32,138546787311701),(33,136903425990740),(34,316944085928833506914865848351),(35,7674624745370176069774),(36,1376296),(40,13825720463),(46,316941969902780279294882209814),(50,139104865665144),(55,5030552625516973389041000359534712),(57,567044547486459338477319815220),(63,1843241),(64,1026930677478531177),(68,428365641083155444199657586746),(72,123703179010133),(75,1008889885388103765),(76,1008916273667170389),(79,113643749955258445078397001),(81,139101711269940),(85,549710667369788647087642116230),(87,1376309),(88,314474553374930035568724746310),(90,136899398893592),(97,1135030266232471759),(98,262474421489161483201370275844),(99,1121515609998917656),(100,70126220901798828529885329),(101,69218419574796003419602996),(102,7281642569768113944765577919234101),(105,38388006855147505152417817),(106,1000352270531000329871856836640),(108,62870636635070971340005509),(109,9150287705672744869909),(110,871574772142515382464065101856),(111,16979255381),(112,138550613057660),(116,1148557008301654231),(117,25388475337673277540712452),(122,117108659953811),(130,954862087519248519),(131,8322482228),(134,9371981942711529709673),(137,77077249059025938228707380),(138,999917329071898745),(140,125905692598341),(141,9335169517714511872120),(142,555403963741229302193649400949251403956268),(143,2576175536411686719970773903777824),(144,1866199586675566982899421140910088),(145,314474552157359355011298205716),(146,139104864895028),(148,139654620782689),(150,13872528070709252628553),(159,32947139744644019507281964),(160,2596457950851078539823387001716756),(162,6896281736338437305702642129993734),(163,15503622196),(165,120407060545683),(166,140204712845519),(167,837758051981418645),(170,7933005274181959843871),(171,314474553264177512983009214495),(174,117110068772916),(175,968384431541919879),(176,1008926177124515936),(177,347123907492453460455216143705794230517800),(178,21269757558202401678696264630700376096),(179,86869472083998),(182,12080652340),(185,16979525732),(186,8264848494286016135264),(187,2150158271677774314972788484948017),(189,12544222866021097775177),(190,140204444418217),(191,4381498180691860557688280493490216),(193,1612345298226176073),(195,12080840756),(200,6641553032396839788596),(202,316950433342788805929654804505),(204,118211795648564),(207,38690312137563702422642713),(209,123709958054041),(212,8302030245798761365556),(217,106390194929469984315351057),(222,9408852909568585605265),(225,1013428674085724308),(226,8486529193585601749044),(227,15638012025),(229,122060220833945),(232,810714459890458676),(233,10773132750418941878276),(235,106390194929471083827036177),(239,534844504499920678024336801820),(240,77077323035163862777012276),(242,123153356161076),(243,139646433239129),(251,1711437685778513980),(252,140203101855880),(254,129660873218382780596396061),(255,812120101421584147895967621137),(259,4706086068665775854495779962298521),(260,2596440612436530886939045869641750),(261,1720444884026662943),(263,31133566493744192046047254),(265,1523884),(267,13208413748961638768713),(269,314474553264218049228617482272),(273,761196308493181061),(274,633902377437122843013767438388),(277,8486529217774857560160),(278,68010268667072701447536797),(282,9150490368207477612664),(283,8228216242956611608628),(289,981902380337037398),(297,138555177050236),(299,1121520012810723476),(303,1873554076613664841),(319,11275280409),(322,15385134029617613938714),(324,9408839390520681431092),(328,2576175536713622981926657091674158),(329,14020102025497213886493),(333,60755163952632667999076404),(334,9408852909568586064073),(337,13208400242012188368997),(339,16980091061),(340,16980091037),(342,106390195055573522459525145),(343,74962108724252676436459620),(344,103915929829532),(345,32154463441856617801156364006309754832849589338144),(353,4259907860467520971950334822447436180967055442),(355,871548476862200092165044174879),(357,108311694327940),(358,109411205955716),(360,314474552489441284032781615133),(361,316951037953367146924121718815),(367,8486529178192438960152),(368,314474552489432276835808804896),(373,990909029500002437),(375,954875284611965060),(376,66498890031626076663390340),(377,1026937276696404100),(378,1026937276964839556),(384,12987070831177568550941),(385,1035953272043544681),(387,65894058146376852752597022),(389,7379368705414207340568),(394,1548465),(395,1035942826683719814),(396,1032473428561955796015093415956),(398,103366958029716727928602697),(406,1040453574143320217),(407,14362288214),(408,1153060606586601629),(409,8191336272207493562569),(410,139652339015799),(414,9408974512256620175567),(415,4612235510914550005789),(416,1004404982089474194),(417,140202431144134),(421,7895967656007152246870),(422,15053020595190753755202),(424,112709740839044),(426,126457663258823),(427,113809252466820),(429,315820256148460409418912161102249963167880),(430,120406322233476),(431,871548476862200095463847829536),(432,1720444885033213983),(434,21270183535847008782439235897457713212),(436,1121520012944941192),(438,8486470664937689784454),(441,1022574139598789428403489136710),(443,1117002664724045849),(446,136904298537113),(450,8117504253867792375948),(452,954848891298807869),(453,9371990951015598301360),(455,3671433088694405910588113151402013),(456,136350717378584),(457,106390194929469984248340511),(458,711654505246326809),(459,124825649582289029129879566),(461,1008893187614048289),(463,7637744768020833730696),(465,9445795929614452318384),(467,315820256432433954840263435291243008016516),(473,8302012213254752632884),(474,9150548947440507879476),(475,115457138711704185628008527),(479,26296055177628833498177540),(487,1139547059529613432),(491,448172077617814162800781205577),(496,124825428261901888117203017),(500,140754468577437),(501,14020102025499227496493),(503,815235655193903188),(506,1013431426018943123),(511,255046176716752422891090944020),(512,4543774787472993519448473048547464),(534,117111478493317),(537,963886881912594521),(538,16980295800),(539,1117015866312695895),(553,48665057206258985411313694),(559,584377824689800799288105926788),(563,12080840825),(565,123709488275615),(568,316950432568012044034971533332),(572,114852675792889670980509756),(580,67707815797168923342536734),(583,1121506818335178776),(584,1032473428561973812063675949092),(585,968354193227153503),(586,8265100695865148883040),(588,140203236532443),(595,8486529181490973843486),(596,1008916275814670423),(600,972895726811005060),(606,140202765713438),(607,140204376522782),(614,14020102025497415475260),(615,4259616578595242576905648076708780280992071711),(616,136349643374645),(617,86871082541081),(620,12483698857),(623,2072663),(628,106390194929469984315465759),(631,8486502191234996043923),(632,9445746396616225120463),(636,720660062952104071),(637,106390084249006641569767455),(639,1376377),(640,1022577162761888692367065276489),(642,900803496478711893),(644,1148536115969646745),(650,2109625644956490476513404620685320),(651,972894627769155717),(658,3449191),(664,810740851458211892),(666,122060220735641),(669,574473699433001609407595872390),(677,98964502642718),(687,876630),(701,1035941177416278159),(704,51082871952001188873076752),(707,959377232891158676),(708,7221260807318735326679160785797124),(709,8486403092796035375156),(710,1022577162761888689068463169567),(722,16711950551),(723,123709958054089),(725,5192928278081047176273927941259398),(726,2089132),(731,85771571437601),(736,1892473),(744,136903627686041),(747,1153061707843379407),(748,139654017630414),(751,140202833805527),(762,140201154904094),(765,2596457942085776020266374077382676),(769,15938536383717355175986),(789,1013409432498020488),(797,139102583685172),(800,905320293735932037),(801,2596440612436530886939045869961247),(806,63140865368410444705342629295335899156),(807,123155503644725),(813,1720445434923434078),(814,1589841045729689694),(815,140204444491991),(832,139102583193686),(834,16711950489),(838,1013427574171172950),(840,1751936540138848260),(841,871548477747684348346891501597),(844,140204444295321),(845,15237325868953573064711),(846,1823994134176776196),(847,140202833797273),(848,107598382910852910686052425),(849,1032474637598514425730978979908),(850,1032480683002335215376782622780),(851,38386973855493776128655380),(853,3547445),(855,15237560108916392214578),(858,1013429776953016372),(859,1139534415481471191),(861,981902929958609095),(863,1843368),(867,572010482547023901),(868,572025878662783007),(869,968384432145957017),(870,14020336229722616733788),(871,812120101642945080629511397444),(872,120411020517535),(874,1860043277731553353),(875,3547421),(877,1013428126947205273),(878,140202162569375),(879,3547423),(881,3252517),(883,3350821),(884,981901280825409620),(887,1783483730447679532),(888,14352044320389790793794),(889,1013420428419653785),(890,1842030525603495980),(892,123709756735703),(896,14942340130748496445506),(897,119688268305299409180672066),(902,3252537),(904,15385134061506068627506),(905,140203034181662),(908,7896021699202881994838),(911,3547457),(914,17114169503),(919,3449161),(920,3481929),(921,3514697),(922,6235715655576511996049),(925,127008023060633),(928,1026900988382969956),(929,900800198816596040),(930,262470492148165809933201719312),(934,2596457943597154669238087837810717),(937,1153052358302605393),(939,38388006850629059836379167),(941,4686035992510107738141),(946,725163659088871452),(948,954843394345042004),(953,7674606730971398152334),(958,3449189),(959,3481957),(961,1409183),(967,1134987379439861884),(968,139648514031763),(969,1143994578694602878),(972,16712015912),(974,963850593599782998),(975,1035908187637710950),(977,684627416702812184),(979,1008886589873487968),(981,657604719426961424),(989,102762421323924269040902169),(997,118757994471557),(998,1117012568181407864),(1007,138548666663033),(1009,2535556242401824443232662807896093),(1020,1148541614803321039),(1021,123152148201512),(1023,1612355193965158470),(1040,1135026966690889852),(1049,12685058205),(1056,711649014467035166),(1064,12483698853),(1069,1035946675981058195),(1070,14497276039),(1074,3671433088694405910588113621262409),(1075,107900356057288093106585673),(1076,14020097521897922011165),(1080,940942028977764200924333088845),(1083,8486403092793753395252),(1084,2596462902913983667603504901062688),(1089,255046176716743414041964478484),(1109,113648325013502753336262744),(1110,86871083065377),(1111,54407897589304490827218996),(1112,86871619936289),(1115,8412616104406569263134),(1116,1035946675981107400),(1118,1032480683002357733374919475260),(1119,8412670170691841892436),(1127,972888031169290280),(1152,123153758814238),(1164,85770362929180),(1178,99516809453721),(1182,954873080286290009),(1185,1008923978503233625),(1187,99517413433477),(1189,14093889002893778796638),(1191,6383316631413488566420),(1192,574473094970082794893888102536),(1194,62870636594538024132477063),(1195,3416421),(1196,1148536666665377990),(1197,3383639),(1199,3416445),(1200,2596457946921811371658809914654752),(1203,8264880019479850287132),(1205,113643749955258445145481289),(1206,3383679),(1207,316951038064065637309894852668),(1209,123709488226505),(1212,1013428674085724296),(1215,977365239832674376),(1218,8006697660041149349940),(1219,4686036011203080994904),(1225,3137889),(1226,316951037510550711913381756960),(1236,3416405),(1238,87421375987736),(1240,21270041497080665636292930020198367264),(1241,3514721),(1242,127008090284233),(1243,3449173),(1245,123709487833241),(1246,999917878962102407),(1253,689132662241525788),(1255,8117540287063462060180),(1256,8191070527389791625358),(1260,14093889002893778796654),(1262,139104864895060),(1263,16979525716),(1265,16979230772),(1266,262470492037476332793191841836),(1267,968384434159108228),(1268,1148517422124474516),(1269,118761685852295),(1273,8560262140434176327816),(1275,1116972980930379896),(1276,13208440774408767553606),(1277,1153060607593390268),(1280,977365239832690760),(1285,2596388617443576038981975849304084),(1290,981897982155915292),(1292,3383655),(1293,1013420428419604628),(1295,77380587521269540660576461),(1296,139654017630407),(1303,316950433453500798318284529724),(1304,1035937876733272169),(1305,4686035998007800537158),(1306,14020102025498287898677),(1308,844313797031088026777872433212),(1310,7822320290747717984280),(1311,118757524570133),(1313,125907236135081),(1316,871548476862227118710610714641),(1318,1135033560404377661),(1321,21269757543346214365297005674597974024),(1323,21269757543345609902387198359876403208),(1324,2596457951153051749319410840993824),(1325,2596457951153051740310012026126368),(1327,68010194893611054185111712),(1329,1139531116677685405),(1330,9445795942809799827632),(1333,102762273731957281459183645),(1334,1135017067729715261),(1336,77380034150470326601253037),(1338,614085967227608350223638888593),(1339,102762421323925919114084425),(1341,3121493),(1342,7708157487304587147752997806112788),(1343,8412616116498780954676),(1346,16711950537),(1353,8458230324885248585012813404741700),(1355,14020102025497214083132),(1357,141303955308668),(1358,2596388616234539516378306794725396),(1359,977398225181523992),(1362,720662262310903941),(1366,62870636653085369849487502),(1367,2596388618048038957796489825615894),(1368,7674624745369370738828),(1369,102762421346446116274118676),(1370,87421711712403),(1371,136903627710599),(1373,117659019165749),(1374,13134550211474074664996),(1376,316950433490317721422740758557),(1377,972864940955279495),(1378,972864941223780500),(1380,38388007003775639376035900),(1386,309521885785468468857410125844),(1387,255046176864330880180107755593),(1388,17047068830),(1389,3121509),(1391,314470321470415540720478142508),(1395,8560302678878136598664),(1398,118757994471559),(1401,871548476862213607912533917727),(1402,136904768757976),(1403,1148541614467629209),(1405,15975623494759893843988),(1408,703177750965524787600768081940),(1413,7969898751339095335045),(1415,14094316845408269082742),(1417,99516473909395),(1419,316951037805698615443467182112),(1422,1013428124397019272),(1424,569520426790217308335617138740),(1429,17047199902),(1432,1148536666665377993),(1434,4686035995259021262879),(1436,114852675792889670577651741),(1440,972895730905170079),(1441,1711438235534327867),(1442,37480722203628425615786028),(1452,13134568226422474448964),(1456,12147720276),(1457,1071984270166909129),(1458,136354877857879),(1459,8560194582591139094664),(1461,108312969494662),(1465,1148557007965757597),(1468,269902968788186869195566759980),(1472,127008492937417),(1473,1878070871991222332),(1475,9335169515514481582200),(1476,1117012568382709880),(1478,2596448046424069914590413289291808),(1480,122408425186410819356295234),(1481,6678405983748827086872),(1488,574473094970082794893887996036),(1497,53198639737299335484866695),(1504,140203236335814),(1505,7969808679346279424133),(1506,14020102025499227553845),(1507,106390195037559124554063901),(1508,118757524668449),(1509,972877036053012627),(1514,21270041497080665636292930020198055958),(1515,174244180065786698759267905817051402936352),(1520,1153060607593250989),(1522,14093889002893778600023),(1527,140204444549336),(1536,107598235323386772274618404),(1537,711654512695975969),(1538,14315015698960621871108),(1540,21269757543345609902355670411289698312),(1543,761196308224704647),(1544,14497276111),(1545,761195758468890769),(1546,106390084249006641838227487),(1547,140204444418249),(1548,981897982155816976),(1549,140202833797318),(1551,9445746397714998100125),(1559,99516138332307),(1560,77380661308244735987212496),(1562,1148541614803345562),(1568,7563957791726800871560),(1569,9150292209824074612856),(1582,87971198992405),(1583,15237542086821637013574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc06c88af0255 0x119c27f819104a2 0x144440f87e10752 0x26cc0cd86931492) (w 0x554449809f0f6e 0x7440a3889d0c3a 0x228c0b680071132 0x46444d40d9804e)) (q (w 0x228c0e88ab307da 0x7e444d4119804e 0x207c07181d30922 0x464068812b0322) (w 0xebc28387e100ee 0x26a401388a303a2 0x207a08cc5ad042a 0x120424188a516e6))) (q (q (w 0x16b408c851308e6 0x1ebc233827b09fe 0x187404f87b71366 0x5b40e88147113a) (w 0x132445380271146 0xb1c1a686e701b2 0x1edc4d98af306be 0x554449858b013e)) (q (w 0x1c44c81d10336 0x227430e888f113e 0x9c451816d028e 0x47c06587fc800f) (w 0x2264439819b032a 0x1042c5856f038a 0x18ec1da80910826 0x227430e8007112e)))) (q (q (q (w 0x5b401388a3028e 0x32e2a5800787b2 0x9c1ec84050769 0xc94347875281b3) (w 0x226c53f80010d42 0x228c44c81d10ca6 0x81a000c893004e 0x42c88a430716)) (q (w 0x227415a878309b2 0x288417b811707b2 0xed420581470ca6 0x111427f802707b2) (w 0x1edc4ab873301b2 0x22640e8862d0f5e 0x5b40a3889d0c3a 0x32c003883d1146))) (q (q (w 0x26ec01383d9076a 0xf641da8007107a 0x28c4494001804e 0x144424083af114a) (w 0x228c0e881ad0a1a 0x94427f40cb804e 0x2f206cc0271146 0xf1c04680d9030a)) (q (w 0x207c0d780cb0fc2 0x18b43db89b3178e 0x139411b889903a2 0x18741da8001096e) (w 0xf640b68147113a 0x1c41e80271146 0xd439a8b6a8003 0x294060820506b6))))) (q (q (q (q (w 0xf2c3b982510d96 0x101201ac07d036a 0x225c22286cb0302 0x1f840d6854b023e) (w 0x1bcc44c81d1006a 0x15bc0518873114a 0x228c00085650b16 0x20f40a3889d004e)) (q (w 0x9c4518467000e 0x10b407885308003 0x9c45184ff1436 0x224c003c001112a) (w 0x225c20f841d0ffa 0x228c00088950332 0x1c2334035804e 0x187401a862d0b16))) (q (q (w 0x228c0b68147113a 0x11cc3664007804e 0x227430e8656806b 0x66431d88a50c6a) (w 0x25b401388a3112a 0x5b400080070f5a 0x85c18e408d828e 0x28e01388a3083a)) (q (w 0x14b41d481830041 0xdc3fe83b3036e 0x1bc40fb872308e6 0x28c25b84cb0522) (w 0x162c43b841d0162 0x20f4447889f1126 0x228c31d88a506c2 0x22540cc8897004e)))) (q (q (q (w 0x22742e585cd0002 0xd42964021828e 0x61a01ac449045a 0x2f9425b8035036e) (w 0x18ec4528361107a 0x841e48199112e 0x28644b68733011a 0x1eb43db895f12b6)) (q (w 0x444a80070f5e 0x2c2c14d400782da 0x6bc44a844f03be 0xf843d64021903e) (w 0x84449858b013e 0x18741b0883d01ea 0x1ff40b68147113a 0x130419f881f04fa))) (q (q (w 0x22940e88635112e 0x444a81990c76 0x162a010c0271146 0x187431684ff0b0e) (w 0x9c45181d1113a 0x1eb44b68020806b 0x1ff419f89cb006a 0x51c0e8827d0982)) (q (w 0x229431a889702da 0x444a81990c76 0x2262010c0271146 0x5fa003c021000e) (w 0x60c0ae402184f6 0xd644a8031112e 0xd2046c0070a95 0x187404f87ad1432)))))) (q (q (q (q (q (w 0xd601388a303a2 0x1edc4d9802109d1 0x228c0e8861d0c5a 0x22540188897004e) (w 0x842b781628043 0x23401a8893130a 0x228c3fe8031112e 0x5b40a3889d004e)) (q (w 0x1c4538001112a 0x1562010c899006e 0x53c1f840358472 0x1ad41928c35059e) (w 0x14ac39988930752 0x6a410687b7053a 0xac2d682251156 0x2c8434381e10512))) (q (q (w 0x13fc08a844b112e 0x51c44e861d08ce 0x8425b89e30a06 0x444a8007114e) (w 0xcf201bc0271146 0x1cc14e81a9038e 0x224c01388a3112a 0x107c20e87fd00e7)) (q (w 0x278c01b8199112e 0x225401388a3096e 0x8400388a70002 0xac0898072806f) (w 0xc444b863b083a 0x444a80271146 0x842818007114e 0x66444b408d881a)))) (q (q (q (w 0x228c04687fd083e 0x2360008895004e 0x112c28181130055 0x27c1b987ac8057) (w 0x1874015807303c2 0x1c453816d113a 0x225c27f8b21006e 0x61c018863b011a)) (q (w 0x840a380271146 0x15ea000c001112a 0x153447d4007874a 0x9e24188f48043) (w 0x18b2015c68b143d 0x296a018c61f083a 0x26a41508a6b0bf2 0xde24085130eda))) (q (q (w 0x21e2039c48107cd 0x19b426086230c6a 0x13b4202408d8902 0x28e24f89ce813f) (w 0x2c64148091104d 0x32e12180910dd1 0x10f420386f90d75 0x28e22480a281b3)) (q (w 0x44e47e809111d9 0x209a08ac0e11029 0x208cc481090a 0x10c40240af815e) (w 0x53e3a68838828f 0x23e20aac2531225 0x182c000415d81be 0x7ac30580ae82c7))))) (q (q (q (q (w 0x51e3048146815f 0x1041e8840f00e5 0x574474416d81be 0x7fc248872c82bb) (w 0x60631a82d282ff 0x1204549828d1179 0x61e0d28a9c830b 0x646212842f11a5)) (q (w 0x5120ccc65d0a19 0x12ca0d4c9a9098a 0xd3c29585330376 0x25b416141c586b2) (w 0xf920e3c62112b6 0x7361e8840f0902 0x29c42f485bd0b3d 0x2d020e8c3990626))) (q (q (w 0x13c18b41d3861a 0x1c0458aad016e 0xae1e2802a809f 0x60205bc0f90001) (w 0x11dc52c40f98c42 0x26a40bd41818c6e 0x285414f882083bf 0x1d543e48a7c83c3)) (q (w 0x78c36b815a83c7 0xaac00041f98916 0x7560ea800083ff 0x2100c9470001) (w 0x9ac00041018202 0x40e0818000840f 0x2079c0f30001 0x3f400040ef81de)))) (q (q (q (w 0x846308800081fb 0x210bc6170001 0x76c000421d8c2a 0x886152800083b7) (w 0x20eec1dd0001 0xb400042259066 0x8b61538000805b 0x211bcb130001)) (q (w 0x2d8400042399526 0x8fe61780008477 0x2121c3ef0001 0x2f0c00042539796) (w 0x9ce432800084d7 0x2082c2590209 0x2e4c000428987ae 0xce01980008523))) (q (q (w 0x214dc9e90001 0x964158429d926a 0xa96315800084b3 0x2070c0e10001) (w 0x45400042a7871e 0xaae38c8000822b 0x4ba000c1850001 0xde42a64105820a)) (q (w 0x304a0c2c5bb0bda 0x4418342b181a2 0x11b40a842c1802a 0x2d6456d864c8587) (w 0xb262fc833e858b 0x1824078827109a1 0x28e10b80d90146 0x134216bc271042d))))))) (q (q (q (q (q (q (w 0x85c16b89f705d6 0x28c21e89eb0c12 0xb8e31a84ce8147 0x28e051849f01b1) (w 0x2ce2020c0df0081 0x2c441a40df8542 0x3dc07683508163 0x9341c582f485cb)) (q (w 0x1b2442387830012 0x241429d817d120e 0x1f40b1843503d2 0x2804303859d0c12) (w 0x1a3447c80af11aa 0xac43f442e99206 0x1db44db81b31566 0x192c42386a50f8a))) (q (q (w 0x1b24240842105aa 0x182448388e70c6a 0x181c47d82e902fa 0x1a3447c867b1206) (w 0x1814482417d8532 0x5f6481817d0563 0x19ec175c1c90bf5 0x16641288905040a)) (q (w 0x120c14b80e50c0a 0x72462e85fa85db 0x81433d82990902 0x18142cc8251120a) (w 0x1dc17688290372 0x5f42068117018e 0xbb6481868d11f2 0x45c06384810561)))) (q (q (q (w 0x240c0be868d11f2 0x29dc16780208563 0x16bc3b689a90d4a 0x296c4b081b30bf2) (w 0xebc0d6867b0532 0x29dc47d859303b2 0x1db448389a90b5a 0x296c0d985f90c6a)) (q (w 0x1a04482867b0532 0x5f4063840d0562 0xebc0d681171206 0x23e417482ed0fd2) (w 0x8648181630d1a 0x58a0bec77f1579 0x8648180211576 0x75a13fc27f0721))) (q (q (w 0x1d6c02041d7875e 0x51601f81448563 0x27ea174c6bb12b1 0x136c3e642ed8946) (w 0x14141bb881285eb 0x15a40be875085ff 0x101a0becab305aa 0x172419785e70676)) (q (w 0x1ffc151800305ee 0x8140f5880d05be 0x202c13881d5049a 0x2e0c3c342a38b36) (w 0xbdc2718557102e 0x108c20384051012 0xa7c2458141081a 0x9c430e80d10522))))) (q (q (q (q (w 0x27c0a843058cf2 0x18b440b89ad081a 0x28644af87ad03ee 0xa9c40182a30f0e) (w 0x89411987f50916 0x84c0ea8207051a 0x14dc18280cf0516 0x874402880b05be)) (q (w 0x7ac406861d042e 0x84440a867903d2 0x8ce313827f04e2 0x84c15386411005) (w 0x89414383150fea 0x166c57388088547 0x504401840d0846 0xa4414f848b054e))) (q (q (w 0x81c01680d10072 0x187440582df0546 0x8740ed8679101a 0x8cc3d18217100a) (w 0x7ac0f48211102a 0xb6138862704fe 0x201201cc2710439 0xe416f8003042e)) (q (w 0x9fc0f5802d100e 0x11e2016c2710c4e 0x9c41b41418c6e 0x2740bc40278232) (w 0x814024409d89ae 0x7760ee804882f3 0x247c47b8a7711c9 0x8ce5648a39145e)))) (q (q (q (w 0x11140af825313ed 0xb541d78a0a84ff 0xb540bf42918842 0x1020bfc5770842) (w 0x130c5eb41cd839a 0x20ac0c687ea8547 0x1a9a0c6cc031092 0x12216fc0410232)) (q (w 0xdf4024406780ce 0x111c057885a860b 0x8dc27c89f6860f 0x2132184caa5016e) (w 0x1114097430d8576 0xc14488471086 0x874422884b094e 0x2dc15d861d042e))) (q (q (w 0x2464108811502ce 0x59e18686530576 0x66c0b382bb1161 0x204a0b3c189034a) (w 0xc4e016830f82c6 0x20ac00e8b1d1051 0x211a18ec8271062 0x213c422801d163a)) (q (w 0x159418e818f1092 0x7541028217053a 0x16b403b81890496 0x81618982bb02ce) (w 0x62407e80710255 0x1eac0cb8840863b 0x85c058845a863f 0x4bc03e829b02c6)))))) (q (q (q (q (q (w 0x11040c643218256 0x3bc097829b0642 0xaec0c4831d063e 0x63c3ee418d83d2) (w 0xaec102818d0342 0x244429418d8626 0x115c102c847108a 0x1545768af70896)) (q (w 0x63c42482bb03de 0xc4c15d81670312 0x115c058431d831a 0x2dc080882b15ee) (w 0x13402a8aed0256 0xc4c0c6831d03de 0x206202ac18902ce 0x1540ce81930576))) (q (q (w 0xeec0538ab0831b 0x22c24b84a5002a 0x5ac1a081bc814f 0xadc0ff808b014e) (w 0x7bc00982bb0b5a 0x1540c482bb09a6 0x3cc4204013831a 0x16b414d81e90402)) (q (w 0x64c0c680130576 0x64c0d584bd00aa 0xf141c2401380aa 0x63c3fb40558126) (w 0xe543fa4093833a 0x112c13540938126 0x68404887dd108a 0x246442988471082)))) (q (q (q (w 0x2022053c0930312 0x5ae45888490326 0x6363d381a50031 0x6f60d2819b1031) (w 0x6f4480818f1055 0x24e15d809284d7 0x93c60d81d10581 0x138c2d68b81183e)) (q (w 0x1a1c24c85d3015e 0x24410b884483a3 0x134c42981d1108e 0xaec0f580af0326) (w 0x204a0e8c1890026 0x2bc0e8829b805a 0x5aa049c0930026 0x2402049c0930576))) (q (q (w 0x2ab445687eb032e 0x11b402884af06f6 0xcc428894f0186 0x84405b8217053a) (w 0x7ac329818904d6 0x24c2d6820d0576 0x175c1fa416b8026 0x253c24b851f02a6)) (q (w 0x2dc14e8033025e 0x16b410682bb03d6 0x2c40c780a68067 0x4bc06782170882) (w 0x7b415d80af0ca6 0x4c049816b0066 0x63c42040a78312 0x6607e80ef0032))))) (q (q (q (q (w 0x64053849902a1 0x16b4106816b0066 0x4c04982bb03da 0x63c10240138312) (w 0x112c22b84410162 0x2f2457680188067 0x1f9a00cc1890066 0xce3f487f10122)) (q (w 0xf44049c29f0245 0x48e0f486be814f 0x11044fb80910555 0xda407e80ef0486) (w 0x1f320a9c12b0266 0xd740b182ab0122 0x90c1a883570962 0x49e07e80ef024e))) (q (q (w 0x6840198c130d7d 0x112c22b84410162 0x48c0a981270386 0x1da200cc1890032) (w 0xd2c1118091181e 0x112c15281890d7e 0x2dc55a81c30882 0x8043c141238032)) (q (w 0x2ad4091804d13ee 0x6405b8257054a 0x211c45b801c8247 0x65c4278853108a) (w 0x48c10e80770066 0x110422a844b04ae 0x62400c80b7025e 0x6405b812b0d7e)))) (q (q (q (w 0x22b41cd40198312 0x1fac0d0882a803b 0x1ac017829d0b6e 0x640c480fd0256) (w 0x13455a87a6805f 0x792019c0b70256 0x6843f58c1309fe 0x62401780331056)) (q (w 0x29c070406b8032 0x29e474815d11f2 0x111c091c4ff1221 0x2b0c20680a703d2) (w 0x34408080ef031a 0x20ac0d087eb00d6 0x62442489150066 0xce01780190026))) (q (q (w 0x4b44c381a90f5d 0x57c0f4830b1462 0xfc41880d1022e 0x272c05b81ed105e) (w 0x5b40e3874a807f 0x20a400183d10982 0x20bc4e580d1007e 0xb7a01fc0b703da)) (q (w 0x1164414830b05fa 0x9c01f8835088e 0x20bc206821101c2 0x63433a81ed1586) (w 0x272c0de85b71072 0x34405b810101de 0x6408b80130312 0x20d201fc1a5005e)))))))) (q (q (q (q (q (q (q (w 0x6b40d2858109fe 0x1ae019803f02c6 0x29e42983090fe1 0x2043c98493130d) (w 0x1dc53a821d0f22 0x1034095807900c2 0x8440708163025e 0x13455a87aa80c3)) (q (w 0x85c0538061003a 0xfc095816300d6 0x4c0c48033035a 0x48a009c02f0032) (w 0x2dc095816300ee 0x63c0cd801d1056 0x62400c801302e2 0x6613e802c8027))) (q (q (w 0x6ac3f5402f8026 0x6b440440338fb2 0x6ac187403f834e 0x186009802f03ca) (w 0xbc0d381630fe1 0x1ae0178013061e 0x1e60178013061d 0xf3405280470f05)) (q (w 0x80411b89f6808f 0x58c42980470f06 0x18403580790326 0x204a023c189005e) (w 0xbc0b18835033a 0xbb2009c013008e 0x1a1c618402f8d16 0x18630287cc808f)))) (q (q (q (w 0x182035c59b0091 0xd443c7835d04e2 0x64451e406186ae 0x20622281d280f3) (w 0x102019c03f0065 0x6e4552403f9466 0x48e5608040814f 0xd7a093c4710081)) (q (w 0x654020412d8842 0x57633d82ac82a7 0x10209fc5a3027d 0x19d4169415f8fc6) (w 0x5b62d18b7882d7 0x47a07cc67b01f1 0x234020411f881e 0xf4420781fc811b))) (q (q (w 0x18d433680df0f8e 0x104410740df8082 0x92c024418d87a2 0x64e12680488323) (w 0x1220cac1d50091 0x1644024419d8b3a 0x6a62c28048834f 0x1220dec2510091)) (q (w 0x1ec024407780ee 0x1f603e804880f7 0x122038c0710091 0x18c024406d80da) (w 0x71e0ed804880c7 0x1220e8c2030091 0x76402441d383d6 0x1d603a804883ab))))) (q (q (q (q (w 0x1220ecc1fb0091 0x7c40f7404983d2 0x7a631082e283b7 0x8420f5c4410961) (w 0x13ea030c78f00c2 0x1f41a241ed896e 0x1ec5b341ef888a 0x9f43d1407b80d6)) (q (w 0x1d0c03581ef03e3 0xd120f7c2cd0596 0x2e820fdc07d00d6 0x7b442041fd88b2) (w 0x111436e84031366 0xc316879d0f6e 0x1e7c30e80610cee 0x7b621182cd1782))) (q (q (w 0x7b42b3821d0e81 0x9c41668bc10f3e 0x85c13a81fa83db 0xb2c0f68769089e) (w 0x12c43ce41ed859a 0x219c2a242038c3e 0xb542b985f10be6 0x114a102c4230512)) (q (w 0xcd40b7863502d6 0x1ec0f680950f26 0x1d04102874303de 0x81c0e4819503ba) (w 0xb2c14681e1016e 0xd442578357059a 0x108c030863f06ba 0x25616b87690f4e)))) (q (q (q (w 0x1e4c3ce81ad05c1 0x1ec0f681ef0f56 0xb3403082cb0636 0x77616b87690846) (w 0x15cc2f98a3907c9 0x7743a1828905aa 0x1da43d38423012a 0x1d04030867905ae)) (q (w 0x80c1394095843a 0x25406581ef0882 0x18433c82d70ed2 0x1d041ab835d06a2) (w 0x7ac0654095843a 0x1da404a84810f4e 0xd741a8806105ae 0x2aca04ac27b06ae))) (q (q (w 0x26a424888bd04ce 0x252065c2d50902 0x344175409584e2 0x1dc0da813502f2) (w 0x26cc0d98c19037a 0x19ec14c81f70f8e 0x21040b184210902 0x1a0c210879301f2)) (q (w 0x1e7c0fd86330e86 0x12043cc8357059a 0xb2c1a886090ed2 0xc143d380af06ba) (w 0x4d6030809513ee 0x58c2b480cb04bd 0x1e743a186070e82 0x4d4206844708b2)))))) (q (q (q (q (q (w 0x1e9c304867b0ed2 0x2bc3cf8061060a 0x58c136809513ee 0x1e8a030c09513ee) (w 0x18ca04ac06104de 0x58c4fb40cb8f32 0x10f42ef4135812a 0x4d403081f083bb)) (q (w 0x20d406d8b0083c3 0x7b60c9817883d7 0xcca0f7c1930425 0xd3c1f988e11402) (w 0x120451a41f186b2 0x80e0248c4283f7 0x81603e84450262 0x83e03e806b068d))) (q (q (w 0x88e24582d50589 0xfa2125c4e105e9 0x12c05e424d8cfe 0x19c0f0404b8182) (w 0x30607681e0817b 0x94609787cb15da 0x30212bc0770265 0x306099812f009a)) (q (w 0x10ac4748277042d 0x76a135c43104cf 0x1f403482738e76 0x52406740698262) (w 0x179c33085ec8293 0x784202814903de 0xd2417282e706fe 0x1f44f983c10622)))) (q (q (q (w 0xba40b0427780d6 0xc441728068854b 0x9de13d82768557 0x9dc152c09f0549) (w 0x202420682d71286 0x9d410b426784ce 0xab60f785e684ef 0x109c160c2d711d1)) (q (w 0x22e2133c26711ae 0x99c4888c11015e 0xaac0b042c5881a 0xaae598809f080e) (w 0x5d60988ab702e9 0xaae20682ab0589 0x99c488840d182d 0xb2e4de81da858b))) (q (q (w 0x23a4166c6091221 0xb1446b842905a7 0xaae13382ab1012 0x26416fc60911d1) (w 0xb1415588f905c3 0x2442133c2671222 0xaae136816304f6 0x1f413881010261)) (q (w 0x1dc0e04101859a 0x145a162c131025e 0xf1c05d42e380e2 0x16b40e08191011e) (w 0x19c02981918266 0x101c0b082c5092a 0x5c40e584ed09e6 0x40416684a911f2))))) (q (q (q (q (w 0x103413382ab097a 0x10343cc8bee80a7 0xe0405d41018556 0x1ac0de834900a2) (w 0x4cc0e083c3069e 0x109c46b807d054a 0xaac20681011222 0x99c25e88e902e2)) (q (w 0x1a64488410180a6 0x40447c89430132 0x2022029c05311d2 0x1824488805304d6) (w 0x244460b88d68133 0x264474842b0852 0x14e20680531012 0x3f407780490f4d))) (q (q (w 0x9c413d840d0262 0x32e34480ca8133 0x1744080c3a106a9 0x5e20b0c0af080a) (w 0x9540f7860315f6 0xec1a242678506 0x5e44fc82f71742 0x6f400e82be8077)) (q (w 0x12240b8803b047a 0x96c55e856911ae 0x1f444ab87110a4a 0x99c56f86570f9e) (w 0xf741ed81411056 0x1824474848b07be 0x14e429b83eb0f32 0x242c310840d116a)))) (q (q (q (w 0x9b404c8911015e 0x19bc5e283710532 0x7602989150c6a 0x2b7c12d85b30a8d) (w 0xf741ed82670d5e 0x1964232848707be 0x1f144b6877d13b2 0x188445a801d0f7e)) (q (w 0x23a431a866f0a6e 0x181c48487990c12 0x2bc4858053122a 0x264488826d0532) (w 0x1e0c56a8088803b 0x1abc424825504ba 0x23e41e884d50996 0x276432c84b7080a))) (q (q (w 0x14dc31088b512da 0x182447486350cde 0x245420686071212 0xa64057890b00a6) (w 0x1efc00e81f68113 0x14c48a80890e2a 0x7614c80991222 0x9b400e80cb1225)) (q (w 0x7604c8911081a 0x22607e81c7040d 0x264488801d02c5 0x58c13e8910803b) (w 0x9bc00e88090133 0x244200ec01d1012 0x720a0c60905ae 0x9b40b1404d809a))))))) (q (q (q (q (q (q (w 0xc1c09a807104ab 0x7446b84271222 0x4d6026814111d2 0x7409a827300f9) (w 0x9bc0b1404d809a 0x134404842b1222 0x792026c14111d2 0x250a09ac62704da)) (q (w 0x13409a891104ee 0x1f41708436826b 0x4d402688f9003a 0x25c20f82d2803b) (w 0x7402688f91012 0x182428a88e8803b 0x15a417e801d00ae 0xffa026c0af1216))) (q (q (w 0x741e8813101a2 0x242402680af1216 0x4d646b82df0c0e 0x1de20a0c18f02bd) (w 0x14dc0e48c0118be 0x1e640f6418f8ad2 0x2424026818f03cb 0x55c48a85ad0c0e)) (q (w 0xbf4312801d1092 0x104057890b11ae 0x4d422888e907a2 0x1343038908831f) (w 0x63a026c8d703ca 0x2422026c04d0f06 0x6540ea800b1106 0x1340e481d90f06)))) (q (q (q (w 0x242c00e818f02e2 0x23a41e888d7015e 0x1e0a005c13508a2 0x2429d404d83ca) (w 0x1f405783f3001a 0x260058459033a 0x12430483a703f9 0x67403e80af0c0e)) (q (w 0xfcc005800908b2 0xb02005c2550013 0x3600589110006 0x153c00680390455) (w 0x363fd800b1222 0x15d4001821711d1 0x2444006821d1212 0x244400682750016))) (q (q (w 0x1dc095400b8016 0x20241378098801b 0x18c5d940998016 0x5c62e689d8826b) (w 0x18d43108adf0cad 0x7961cc83a2831f 0x40620381010809 0x4400a801703c1)) (q (w 0x5613882108023 0x26d200bcbe10b59 0x9c407041fd887a 0x19e43ef80150cf2) (w 0xee40e2422b802a 0x19c0388094838b 0x8a41178178812b 0x14e49e80528453))))) (q (q (q (q (w 0xafa117c00b11f1 0x1bd417b829f006a 0x4742058917105a 0x8540ca829d043a) (w 0x2d0c28684b70b5a 0x1c7c4af8a191366 0x1eb43db83ad0756 0xa245c687b90f5e)) (q (w 0x45c002822b12d6 0x84407084810abe 0xd61388003065e 0x8745268365122d) (w 0x18742d68195053a 0x8ac01a85ef0be6 0x9c410880e10902 0x21c42638176806b))) (q (q (w 0xa4c18084cd057e 0x255c4af89b311b2 0x8744128a6d0e3e 0xa743dc87af0f6e) (w 0x16b43168b8d032a 0xd446d85f50c3a 0x9c410880e10902 0x157c08b80050456)) (q (w 0x59a01ac0530006 0xd601a811704e2 0x6401a80390605 0x1ffc08c80dc806b) (w 0x4c4758195053a 0x9c4115821d0b5a 0x1eb43db8a191366 0x8ac00a88f50c5a)))) (q (q (q (w 0x23b42b6861d00a6 0x23aa00ac03511a6 0x1eb4138821d0daa 0x54473862d0073) (w 0x15b430e80530456 0x6401a88d311da 0x6541538966802b 0x8ac10e85ad1212)) (q (w 0x1874138821101c2 0x23a446b80191216 0xd634f8015802a 0x62029c0a90021) (w 0x2441978035806a 0xe40184015802a 0xd4473856d0456 0x5600a88d311da))) (q (q (w 0x42018c5bd08bd 0x127400b4035813e 0x53412682a90022 0x6ec46740178cfe) (w 0x6540f6403988aa 0x37617b840a8153 0x26a44af8a9700e5 0x2a42d640738902)) (q (w 0x54035827100fa 0x8bc40440158032 0x560e980148153 0x1c02070c3c50021) (w 0x466579812d058e 0x4fa00ac27b0029 0x374194411d86de 0x22f45a1811c825b)))))) (q (q (q (q (q (w 0xa644af848103f6 0x3261e580c8823b 0x18209fc2d70029 0x3dc3c9406181fe) (w 0x37419540ff81da 0x14c05f40dd80ae 0x6f4029c1b11882 0xef4008416780ee)) (q (w 0x14e0de8c4100a6 0x50c04a417794c6 0x1dc0bb416982d2 0x6c656f865a82ef) (w 0x7b630282051025 0x4ca117c08b0e49 0xc1c04a824d835e 0x1fc40bb885284ab))) (q (q (w 0x5de0c481ad0336 0x13141d585cb1329 0x310c0b4812a84b7 0x5a60d782a90092) (w 0x1f3c0b982630631 0x98414a828f0362 0x5a442984c90052 0x9bc40981d3124a)) (q (w 0x108400b8939118e 0x11d423f860511c2 0x5dc40941b188e6 0x9bc0f641778356) (w 0x4a20d8c1b103db 0x6c60d88605002e 0xea41d781670fe1 0x9760e9892482cf)))) (q (q (q (w 0x6c40b982618ad2 0x5cc0f688e082e7 0x5ce30289dd0c0a 0x5cc41a848313bd) (w 0x21741b641738c0a 0xfcc4798a9f1026 0x204c0e982050363 0x1204242826f106a)) (q (w 0x2fba0f6c173126e 0x182447b826f018e 0x12040f6879907e6 0x2014063825484c7) (w 0x1824013884504de 0x5cc1f982630d92 0x932063c48103da 0x2114137880500fa))) (q (q (w 0x98c3648609004e 0x5cc24080c70886 0x111c0b040c783da 0x98e137881504ab) (w 0xf042e18a210559 0x1b4400882b50f06 0x1e6405784071822 0xbdc2ad42678886)) (q (w 0x149401d85e1041e 0xa3c56f820b0fa2 0x188442a8029052a 0x93423a847f0a6e) (w 0x9c47a891d1536 0x1824303863300fa 0x98c221826f102a 0x1e6406388cb124e))))) (q (q (q (q (w 0x9b40b981ed015e 0x31e21f8af48077 0x5d20b9c03b0c9d 0x9b4223816100fa) (w 0x2bd20b0c03b02e6 0x5ce136843f0f32 0x5cc327416182c2 0x9b418241738076)) (q (w 0x32a0f6c2df02eb 0x20ac245815504da 0x5cc0f68175088e 0x1344065c03b02c2) (w 0x297c37c80e082c3 0x110427286db0a5a 0x3c06040e18376 0x68c0dd84410496))) (q (q (w 0xec488816101c2 0x962007c0cb08e6 0x13c400840c195b2 0xae345802b0d6e) (w 0x139412580c1005d 0xae32984410056 0xaa017c1bf04ad 0x24440b0800f08e6)) (q (w 0xd52060c03b0196 0x101c051807f03a6 0x244427080e18882 0x122c47981610076) (w 0x3c41a80c1126e 0x23cc0b081cb0196 0x20d406089370916 0xd2007c0cb001e)))) (q (q (q (w 0x24e402387f9078a 0x24440b08441001e 0x3e239803b0196 0xd600383170171) (w 0xee493848111d9 0x56a023c19d0c65 0xeb41d786f1180a 0x296c25d84c50dae)) (q (w 0x21a431a82d10f92 0x2b9a05cc2a10cda 0x78403a817916d6 0x93c05d40c180d6) (w 0x32e07880948177 0x277a0b0c4f303e1 0x2a7c42e417387b2 0x13441b683f3022e))) (q (q (w 0xeb41598b5882eb 0x282c0b2877f0eda 0x15a40e787511352 0x10840be8ab305aa) (w 0x1c41c582ee82cb 0x64c0ea81790a9a 0x5f62dc81a70f06 0x18fc0be81651235)) (q (w 0x23cc49288e1118e 0x8c05c41659272 0x24dc0fc85fb043e 0x1b1c429826d02ca) (w 0x231c49589390252 0x108407281a5052e 0x1b3a05cc8e111e6 0x4f41ba8b450756))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc0ac815b16b2 0x1d543a886d70e62 0x246c55982d50ad2 0x18fc15d88530c1a) (w 0x24444708421118e 0x1bc209ec5ad042a 0x21c0ac86b308d2 0xeac1d780230dae)) (q (w 0x17ec3a681e3075a 0x24dc33d803703f2 0x24ac2d68215027a 0x6944928297118e) (w 0x2384479842101ca 0x20d448881750172 0x46a011c00f09a2 0x3a449c802b1822))) (q (q (w 0xde26880230882 0x13442208c1101c1 0x19bc09d81e8810f 0x6dc08280aa8173) (w 0x21405c885309ca 0x5640ad81370106 0x1f243df86d712da 0xa5c463800f03ee)) (q (w 0x1fc40d084d10882 0x20e41a88f301ca 0x1a1c57b81c506a9 0x21c041893909c6) (w 0x24940178037126e 0x8e26880230882 0x8a015c11b0055 0x179a011c26d03a6)))) (q (q (q (w 0x1e0c2ec85c30326 0x1f34136808100d6 0x214c04086d11712 0x8c22289390052) (w 0xde41a829709a2 0x27c02881910f99 0xc6c03e850902c2 0xdc2688023088a)) (q (w 0x8c39d826d1222 0x25cc015403789a2 0xae011803709a2 0x1344222802f0105) (w 0x24dc01180370146 0x249449c826d0056 0x1cec01b84d10d3e 0x2742011c4d10046))) (q (q (w 0x1e0a1840b000e 0x24ac06881451885 0x4bc07680948057 0x45c0d8402f8266) (w 0x264c00f403789a2 0x15a406e401f876e 0x34448d84f50256 0x5a40b2817d170e)) (q (w 0x59c289876f0e5e 0x2494007817714c6 0x10ec206812911c2 0x2062688023035e) (w 0x12dc09580070129 0x25b44db894b0056 0x7dc00f87bf0f8a 0x20449b82990c6a))))) (q (q (q (q (w 0x2384011800f035e 0x249449c86210252 0x134421d88f3081a 0x17340ef89e4803f) (w 0xa3c12d85f90eda 0x2c5c2868199052a 0x66c264802902d6 0x9b400f402b8c42)) (q (w 0x10ec479802b10a6 0x24ac463800f081a 0x24e409488e109a2 0x2b14429401f924a) (w 0x183c07d89370d92 0x942040c02309a2 0x10840158853035e 0x231c007808111e6))) (q (q (w 0x238401184d11256 0x249449c8129003e 0x298c19887cc803f 0xd2015c14d0cfe) (w 0x14c1178343026a 0x1ca01ac2b903de 0x1fc40d9876d18ba 0x24dc33d8299006a)) (q (w 0xae400380950056 0x8c00781af09ee 0x23cc206801f11c2 0x24da003c4d10876) (w 0x131c1cb4017802e 0x5b404d85cf05f6 0x26a40bd8a77023a 0x1db43b585f90c6e)))) (q (q (q (w 0xebc0d98a5b12c2 0xae14c867b0336 0x31041a1839f0f99 0x1dc0dc804f0116) (w 0x8540c9802b0fe2 0x1c42980170b5a 0x249401188c7001e 0x23cc206801f11c2)) (q (w 0x1e13684d10876 0x8c26881af005d 0xd633d8936805f 0x6e410a802b0fe1) (w 0x108400b82510b5a 0x3c0178853006e 0x249401184d1118e 0x9b4003801f11c2))) (q (q (w 0x81426840079222 0x1e003826d0046 0x5e0b0809f0f99 0x134422081bb04a1) (w 0x9b40e980070046 0xfb41328abc800f 0x7dc3e289b70efa 0xb5430288150532)) (q (w 0x15a4304880500f2 0x7e057880d1006 0x202c00f80c71011 0x181c3cc826f102e) (w 0x7e003800f04da 0x18c036835d0021 0x175411485c309de 0xea42d686670bda)))))) (q (q (q (q (q (w 0x22c427d8513096e 0x1f640de82bb0fee 0x19ec352876d0366 0xb5430288150532) (w 0x1a0c3cc86071016 0x1e44028803015e 0x2022008c26d0c12 0x7c13780110cbe)) (q (w 0x99a008c007001e 0x205c36487f704da 0x9bc2478605102a 0x110c5f780070022) (w 0x4600380110b2e 0x7e07680f713cd 0x249c36482671099 0x8e30280af1252))) (q (q (w 0x2154363801f106d 0x24ec13385d10262 0x7e03e8605088e 0x1efc4b68b0f0a69) (w 0xae334862103ee 0x8c22385970c66 0x8e12a801f0532 0x62425b80ff029d)) (q (w 0x27ac09985350262 0x10c00f802303ce 0x1f431986090cd2 0x7e12a8597088e) (w 0x7c0578ab703b5 0xac485401f84aa 0x2bc1828633122a 0x55414c8597088e)))) (q (q (q (w 0x9b412a8605003e 0x1c00882550d32 0x8a45324007801e 0x1a1c2d6806b0326) (w 0xf2c0de806e801f 0x7e04a812a8023 0x294011c0f100c1 0x6d403b80bf0256)) (q (w 0x144411e87f10752 0x1c543b582bf03ae 0x24e426081290a02 0x2494281843711c2) (w 0x37c42988f303a6 0x24e40d282970d8e 0xae26880071206 0x3ec0d780f5003d))) (q (q (w 0x1fc40dc800c803f 0x16343b581d7001b 0x23cc07d801f10a6 0x130409482fd007e) (w 0x240c21b88e11272 0x20d42688503000e 0xae136825d0056 0x4c4078804913ed)) (q (w 0x23cc4bf842d005f 0x240c49c81ad011a 0xac03e831b000e 0x3b4008403789a2) (w 0x4cc4bf80df106a 0xdc3f881b50256 0xc6c49c80071206 0x46268802b00fa))))) (q (q (q (q (w 0x23cc4bf80fb0261 0x66c363808d106a 0x240c03e801110a6 0xc6c49c84d1000e) (w 0xba008c26d0056 0x1034015807d05c6 0x240c008840f11e6 0x4613684d1000e)) (q (w 0xd2015c9df126d 0xaec008402f89be 0x121416489b0806b 0xbf40af802b034a) (w 0x23840e9892516ca 0x130c0d28503086e 0x240c017803510a6 0x112015c26d000e))) (q (q (w 0x2af201ac1790aca 0x246c075856905b2 0x45c0e481d504d2 0x15a4157403789a2) (w 0x7441938a53059e 0x16bc01b803500ae 0x64c30085f90c92 0x256c39785ad07ee)) (q (w 0x444355895712be 0x1db43b5876f021e 0xebc5248aaf0eee 0xf642818437005e) (w 0x2d940b989370532 0x440e9892505fa 0x7c42984c311c2 0x240c268802b106a)))) (q (q (q (w 0x20d407d800d000e 0x3613684d10056 0x24945b282a310a5 0xbc00881d30576) (w 0xf44281843711c2 0x3447980410902 0x3613680071206 0x44006819b097d)) (q (w 0x7e0248022801b 0x113c03e80238262 0x3613684d1001a 0x257c352836f03f5) (w 0x1db408780e7018a 0x82409381811362 0x214c0cd84c309f6 0x74c4928b650576))) (q (q (w 0xf4401780111256 0x10414c8481081e 0x1c481800d11e6 0x32c099400d84da) (w 0x4622581b70386 0x34488844b0045 0xa144f2402389a2 0x90412286df013a)) (q (w 0x1f5c3e7847d091a 0xd8459a86350eae 0x14aa015c299032e 0x54416184dd05e2) (w 0x24e434385ad041a 0x4dc0dd88350056 0x183c067812f126e 0x1c403b80f10fe2))))))) (q (q (q (q (q (q (w 0x444298023012a 0x240c49588c70896 0x13440068911000e 0x8e101812a8023) (w 0x55c0918765106a 0xf44006866f0c6a 0x4447984110082 0x74c49282fd16ca)) (q (w 0x2384003890309a2 0x20d40dd80228057 0x24e415d88530282 0x24440e989250056) (w 0x4447984d1001a 0x8e003890311c2 0x20d40a18c43019d 0x18d40ab812310a6))) (q (q (w 0x104402083d10cde 0x2d94033801111e6 0x2540e9892505fa 0x1c48184d10046) (w 0x614018402b91c2 0x9402a87cc8063 0x52c01882f3067a 0x7640a088351886)) (q (w 0x16b40e888530326 0xac49c86870576 0x19c03881d3124a 0x23cc1e78023012a) (w 0x1c48188e10022 0x46268800d1222 0x24e4158801f11e5 0xe441a80071206)))) (q (q (q (w 0x1154098897910a6 0x3448884d100fa 0x64c2d5401f8022 0x7c34385ad0092) (w 0x83c035800703a6 0x134400884550792 0x244403f800d1222 0x12c056400d801a)) (q (w 0x247a008c08b155a 0x1164023401f8c0e 0x8601088068047 0x602012c6071015) (w 0x9bc0a3402b8972 0x181c0064031801a 0x24a41c9830c806b 0xd9445e86350eda))) (q (q (w 0x2bc01a891705aa 0x19ec006848107a2 0x8401880410532 0x247a01bc00704de) (w 0xdc17e803f006a 0x1c018826f0042 0x10c30387128087 0x189417e8643001a)) (q (w 0x104240867b006e 0x9bc010803107a2 0x22f412f4043800e 0xa6401b804305aa) (w 0x9bc01080410cf6 0x60a01bc031000e 0xb5429b8569019a 0xc1440680351016))))) (q (q (q (q (w 0x8401883d1015e 0x1c13780370152 0xdc054807f001a 0x73201ac00704de) (w 0x1f1403d89b7059e 0x2340fb82f70066 0x200c0548481007e 0xc402080350532)) (q (w 0x2a14003826f0042 0x3413780248067 0x200c0198816804b 0xce006803504de) (w 0x16c40e68a7b03f5 0xde020867b05b6 0x49c08780e70189 0xac26182090c86))) (q (q (w 0xaec45887f70057 0x2a4240867b006e 0x2034312880f07a2 0xc40208299015e) (w 0x94003826f0042 0x200c542800d0066 0x9b4137800d006a 0x2bc3038916804b)) (q (w 0x181c46c4033801a 0x13044b740438d32 0x19ec14c84810c6a 0x9bc01080310082) (w 0x10c00f8045800e 0x8400680330c4a 0x9401a800704de 0x9bc01080250016)))) (q (q (q (w 0x2544562401f800e 0x37c17b884d105e 0x116403e803f0052 0xf6405788db1252) (w 0x14e4012800b006a 0xc40208299003e 0x1e64003826f0042 0x1140054029801a)) (q (w 0x9bc0108625004a 0xe4c42b4033800e 0x1cc0e4876d009a 0x19ec14c84810bf6) (w 0xd4472807d0082 0xc4012800b001a 0x28fc003826f0042 0xd4472845900fa))) (q (q (w 0xa40198025001a 0x66c015402984da 0x237431282bb1086 0xf44057802311b6) (w 0x19ec14c8481006a 0x9400580370082 0x9bc0108031003e 0x340148683000e)) (q (w 0x34012868504da 0x2c04b80b48017 0x1c1378021001a 0x1e64005840d15ea) (w 0x103c0a3401f801a 0x3400f83050012 0x2c003826f0042 0x2452003c27104da)))))) (q (q (q (q (q (w 0x4fc48f4009827e 0x3609f88e48017 0xaf200fc01511ed 0x1c10b40218292) (w 0x9600381628047 0x5a014c0070439 0x92200bc4450636 0x130410d402b8df6)) (q (w 0x7fa018c1ab084a 0x1c1004033800e 0xde0038206806b 0x3f201fc00701dd) (w 0x1c1404043800e 0x11e0038210808b 0x41a025c0070441 0x1c112404d800e))) (q (q (w 0x14e003822c809f 0x8e202ac007046d 0x1c11d4061800e 0x1b6003823e80c7) (w 0xa22037c00704a5 0x1c1df4079800e 0x206003829c80f7 0x1622041c0070249)) (q (w 0x1c1534085800e 0x2360038114810f 0x90a04ac00701e5 0x1c0004097800e) (w 0x26e00380b68003 0x9fa04ec0070205 0x1c0e3409f800e 0x4e00380128147)))) (q (q (q (w 0x222052c0070329 0x2740f04007800e 0x200c34288e08113 0x2ae0aa89368153) (w 0x244200fc01f11e5 0x5448340098012 0x108c00e40b59206 0x76212801c816f)) (q (w 0x20d205cc67b02a5 0x34404d80938126 0x24e06d8092817f 0x25a062c5830191) (w 0x1ac09889510622 0x1ae014844500fa 0x12404bc00703c1 0xa1c145806d04f6))) (q (q (w 0x643298ad90426 0x9c1c48232818f 0x22fc49e808111ea 0xa403580a5008e) (w 0x64329878304f6 0x23ca035c0c70046 0x194c094806b0046 0x31e197890280d7)) (q (w 0x8c474406b80d6 0x1b94042406b80d6 0x18614680608193 0x1a8c34e853d0191) (w 0x35c02c89570922 0xa4452b876d01c6 0x69424183af0366 0x255202cc2d50842))))) (q (q (q (q (w 0x10c0c381e10752 0x6d409580d1007e 0x25a03bc1bd00ee 0x6404d8791009e) (w 0x78204bc0490ca6 0x1f4098803f0086 0x84a064c049088a 0x1b401b828b014a)) (q (w 0x1b600381e1007e 0x14c04680270465 0x324181806d051a 0x12404b801903a6) (w 0xa411583d90ca6 0x111419682ca804f 0x2dc13d8026812f 0x78401a8782804f))) (q (q (w 0x9a01ac04900aa 0x232013c06b04fa 0x13c029882b010e 0x124064806d11ae) (w 0xa440489090456 0x13e43c881e080a7 0x15604d81b9014e 0x9f4029c27b00a5)) (q (w 0x9e035861b004e 0xaf402c80770fe1 0x108416a8569106a 0x2494470804f050e) (w 0x1240e980c900da 0x204c094891b118e 0x8d409840598052 0x1e440bf88e11402)))) (q (q (q (w 0x2340e487f10902 0x11c04d808100aa 0xa402c88131236 0x1fc4062892480ab) (w 0xafc4a582470c42 0x1f243df871f12da 0x12dc026829f03ee 0x1de4098013012e)) (q (w 0xafc3be81f31801 0x7dc38b85fd0f8a 0x18d414f800106ca 0x108416a8577009a) (w 0x20d4241807711c2 0x246c009805900aa 0x601486530252 0x29dc0d48b6311c1))) (q (q (w 0x17cc2e489a9124a 0x86c0cc876d01f2 0x24dc26484fb0902 0x4c01a804710a6) (w 0xaa026c0291236 0xafc0b88b910166 0x296c38b87cf06d6 0x18d414f807303f2)) (q (w 0x11c49289370c42 0x214c3c181d3042a 0x36c241819f0992 0x7413c804d106a) (w 0x4c0948001022e 0x157c01388c71222 0x6063806b0ca6 0xd92013c0950111)))))))) (q (q (q (q (q (q (w 0x94000402b853e 0x13603086a48003 0x261a02ac0470119 0x16620c84c10ace) (w 0x23aa030c11f0005 0x4c030806b8046 0x86a02cc02900b2 0x18fc26086230076)) (q (w 0x8c00981d30832 0x103c10d403b80b2 0x188c01188f30902 0x15401d80130982) (w 0x19449b403b8002 0x401d83f304fa 0x18613e803a80b3 0x8c47984810061))) (q (q (w 0x188c01d805900c2 0x23ca018c0250002 0xc4020802304f6 0x8d422d403b8002) (w 0x6bc097812b156a 0x5ac19f8853106a 0xf44240840f017e 0xfcc13d88f31026)) (q (w 0x18d400084c10c46 0xc401d802304f2 0x2640004031804a 0x11c48e40018062) (w 0x169448d40318052 0x8cc245882c8077 0xc0c146804f084e 0x124064806d11b2)))) (q (q (q (w 0x19bc000854f00fe 0xa4329802311d6 0x1642e0891680b3 0xc440580251236) (w 0xec13e802911f6 0xc6014800111f6 0xc4000809100d5 0x9448d40318052)) (q (w 0x2f2018c0290062 0x6dc03781330f96 0x74c181403b8882 0xda02cc0290192) (w 0x7840f780a30096 0x9c01080270182 0x421e80490ca6 0x9c01081e08097))) (q (q (w 0x13c01b40218092 0x84051809d00c3 0x86000807f0ca6 0x1960248b2b00d9) (w 0x403f86530536 0x1be02380aa80d7 0x249406c8363031d 0x86409d88e103fa)) (q (w 0x7ac0ad81590f76 0x1b5c4b689b7057e 0x1f243df87c50e3e 0x19bc14f848b0c96) (w 0x45c01188f301b6 0x18d441a818b118e 0x214c000850300de 0x84035827d00ef))))) (q (q (q (q (w 0xec00c40218062 0x102200cc00100fe 0x1eec17b88e1087a 0x14dc50c89b70aae) (w 0x24943df87c50c42 0x122c14f81d303ee 0xd403788f3106a 0xec00c881308d6)) (q (w 0xc4281802109ca 0x94063800100fe 0x403f80588033 0x8600c827d005a) (w 0x194c409803b00c9 0x238202cc00100fe 0x1fc01a804b04c2 0x2382025c0770002))) (q (q (w 0x74c49285690b4e 0x8402c804b09ca 0x64000807f0062 0x2352010c0010b4a) (w 0x2bc54288fd0ad2 0xc400c8021018e 0x98405440198002 0x214c15888350072)) (q (w 0x6440980310002 0xae245802a8043 0xcc01b8049004d 0xac0584033814a) (w 0x12e02080628057 0x14940e987ff11d9 0x24442283610fa2 0x83c17b80190062)))) (q (q (q (w 0x1fc03e89790792 0x214a02cc00108aa 0x12c02c88f30562 0x115403e80b112f2) (w 0x1fc00c83f30072 0xe614d80230002 0x12e00c84df0119 0x1eb450c82fd0ffd)) (q (w 0x6431180310c5a 0x1640e9811280b3 0x24445f843311a6 0x403f801907e6) (w 0x13202cc0290cde 0x55c3e782f90e06 0x188c429802106c2 0x19bc002800100fe))) (q (q (w 0xc416a84111256 0xaa002c01907a2 0x1c403381e1156a 0x2fc00281b70256) (w 0x23cc208870d07a2 0x19bc02c80a9008a 0xa6c01c804b0c6a 0x1fc00c83f30062)) (q (w 0x214a002c0230002 0x105404980d3006a 0x9f4479804107a2 0x640118005022e) (w 0x6012800100fe 0xec006807900a5 0x5405a80650192 0x2c0168023003e)))))) (w 0x16014800100aa 0x7c00a810d0005 0x18742a780050046 0xe13e80010052))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,136347562860584),(3,103364361756712),(4,136354475262048),(7,1148541613527597096),(8,515045322516461472413365018769),(9,33),(10,17114497145),(11,77078171553879253385945208),(14,123151275696153),(15,136353669955668),(17,213),(18,249),(19,10537312390),(20,229),(23,1116963634141732951),(25,11611119656),(27,12617810068),(31,10268876947),(32,8322211925),(33,10268876933),(34,171531867324440),(35,253),(36,1105960),(38,8458081755155572864775017063948356),(39,1548445),(40,13825720463),(46,316941969902780279294882209814),(48,11007139988),(52,972895730502148244),(54,103364361764904),(56,84121834528808),(57,1032480683002357733374919409684),(58,110510113595432),(61,3209873095808616931332),(62,110511187370024),(63,1843241),(64,11007139993),(65,16980574328),(66,881501563393400308432514646020),(70,16912449560),(77,10537345173),(79,74961333821370200239407224),(81,11074052136),(82,11611185192),(90,1117010369560166486),(92,37783285731455555479003161),(93,7674624737122832187528),(97,1135030266232471759),(100,118210990121000),(106,1000352270531000329871856836640),(109,9150287705672744869909),(128,126458334470344),(140,551315923040145748984515081891478914727967),(144,1866199586675566982899421140910088),(147,38689205319404632676761620),(150,812155769086766446692786536456),(159,2089081),(174,12987070831176964505625),(176,77078171553880899431891016),(188,1044931881580167208),(198,3800484190580992712726),(201,11879686184),(230,1531277205459083332),(233,1892392),(238,140202833797321),(240,9798992004),(242,1153051260872089776),(245,386601978054487695099226113023435073650719),(252,2596457940876739407581917187571724),(273,20771378191899166632367094494142898196),(282,9150490368207477612664),(302,136347495743528),(383,1117002668951937109),(394,1548465),(457,106390194929469984248340511),(512,4543774787472993519448473048547464),(607,140204376522782),(628,106390194929469984315465759),(631,8486502191234996043923),(637,106390084249006641569767455),(726,2089132),(751,140202833805527),(840,1751936540138848260),(845,15237325868953573064711),(846,1823994134176776196),(847,140202833797273),(850,1032480683002335215376782622780),(875,3547421),(881,3252517),(887,1783483730447679532),(888,14352044320389790793794),(911,3547457),(930,262470492148165809933201719312),(959,3481957),(989,102762421323924269040902169),(1199,3416445),(1236,3416405),(1280,977365239832690760),(1387,255046176864330880180107755593),(1401,871548476862213607912533917727),(1441,1711438235534327867),(1458,136354877857879),(1504,140203236335814),(1514,21270041497080665636292930020198055958),(1540,21269757543345609902355670411289698312),(1546,106390084249006641838227487),(1549,140202833797318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751003 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1db408c870f0089 0x108424082d50d4a 0x24470828d0cf6 0x204c34f80c900da) (w 0x246c463892b0026 0x214c0248023003e 0x24e402389370576 0x1601480010006)) (q (w 0x449c80a50b59 0x3601380608017 0x6620685df0039 0x131c1b580b30e89) (w 0xafc27d8af302ba 0x1cc0fc87170eda 0x22010c29f0cf6 0x6418d802103ba))) (q (q (w 0x79427740198002 0x138c60d86870326 0x15a411184610b5e 0x16b400c88e10202) (w 0x231c495801303c2 0x36c15d88531236 0x20d414f8005022e 0x24dc024800b001a)) (q (w 0x8c00f80b5008e 0x42a780031272 0x1d400740198052 0x1408b82ff003a) (w 0x64011801f016a 0x7600080031272 0x1d4010800f0011 0x231c49580130636)))) (q (q (q (w 0x7c06d82bb10a6 0x3441a8005022e 0x11c49b80490016 0x24e400c8023016a) (w 0x26000801d0006 0xbec084805b0d35 0x1bbc37886910142 0x4e409d86e10dc6)) (q (w 0x1dfc0f58159010a 0x1d2c3a885b10dae 0xb543dd82230eaa 0x85400488e10ad2) (w 0x231c49580130b5a 0xaec429891b0a6e 0xa7c002811701b6 0x2c00688350916))) (q (q (w 0x2d402389370092 0xc49c8023003e 0xa400080190036 0x115419c8400800b) (w 0x1f4098812b02f2 0x23842088ad68013 0xd6405680090017 0x122c113823102a2)) (q (w 0xfc41a8037019e 0x12405281e10102 0x10448d85ad056e 0xaec011801f07a2) (w 0x2601480011272 0x8c40bc83370079 0x10c2d68131062a 0x24051800700e2))))) (q (q (q (q (w 0xc49c80051026 0x20d4245800b0002 0x204c0048007009e 0x141e880411236) (w 0x40018023003e 0xcc2d640078052 0x2600080031272 0x122c0908057001d)) (q (w 0x2384004883501b6 0x2e40858911031a 0x246c00982bb10a6 0x45c1e8804116ca) (w 0x8c00f8007082a 0x142a780031272 0x24a2001c0290002 0xc0e98001027e))) (q (q (w 0xe012800304ba 0x40118025003d 0x1e13c8002800b 0x4001827b1271) (w 0x108402f8c088003 0x2ea004c0050006 0x8d40e0808f0786 0x10c01f8051013e)) (q (w 0x1a400b81610136 0x204c50082bb0b5a 0x544708903000e 0x2d92005c0230002) (w 0x1745ea82f71782 0x10424083d1081e 0x352006c0050986 0x1ec087829f0d3a)))) (q (q (q (w 0x2d0c16e800d0222 0x1c7c4d4895f039a 0x13a409387770eda 0x24ac15d88530986) (w 0x4c00a891b118e 0xc0208481081e 0x23840118029000a 0x400a89110016)) (q (w 0x2444005802f0046 0x2e0118001002a 0x22c0b780c30021 0x8c04d81b9009e) (w 0xafc0fa812c801b 0xea40068835053e 0x3054289824f096e 0x1c5c396876d0fe2))) (q (q (w 0x24dc240804d0012 0x15dc16a80130106 0x16b448884211236 0x1c40982bb10a6) (w 0xc00280151206 0x400580290046 0x1db41c984be8013 0x1040e684811352)) (q (w 0x2c48d82d50012 0x1400080151222 0x232002c0290046 0x1433d80070106) (w 0x8c00080151222 0x12800300fe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h75 h81 h91 h96 h120 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u19 := (R u83 Z936 83)
  have u87 := (R u95 (R u85 (R u83 Z1166 83) 85) 95)
  have good : Claims4 f s2751003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u83 Z1022 83),Z2201,(R u57 Z2928 57)⟩,⟨⟨Z258,Z4026,Z258,Z258⟩,(R u28 (R Z1418 u27 27) 28),Z2341,Z3293⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,Z1775,Z2434,Z3560⟩,⟨(R u95 Z760 95),(R u101 Z1938 101),(R u120 Z2678 120),Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2234,(R u57 Z3010 57)⟩,⟨⟨Z320,Z4045,Z320,Z320⟩,Z1519,Z2368,Z3327⟩,⟨⟨Z587,Z4148,Z587,Z587⟩,Z1824,Z2475,Z3620⟩,⟨(R u32 Z791 32),(R u101 Z1995 101),Z2700,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3968,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1190 32),Z2256,Z3166⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,Z1659,Z2388,Z3425⟩,⟨(R Z643 u5 5),Z1866,(R Z2562 u58 58),Z3672⟩,⟨(R Z827 u96 96),(R u120 Z2049 120),(R u120 Z2794 120),Z3874⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R u28 Z1299 28),Z2275,Z3245⟩,⟨⟨Z476,Z4111,Z476,Z476⟩,Z1737,Z2413,Z3488⟩,⟨Z708,(R u101 (R Z1904 u69 69) 101),(R u83 Z2639 83),Z3724⟩,⟨Z926,Z2132,(R u120 Z2905 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1057 21),(R (R Z2221 u75 75) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z284,Z4031,Z284,Z284⟩,(R u85 Z1481 85),Z2347,(R u120 Z3301 120)⟩,⟨⟨Z517,Z4133,Z517,Z517⟩,Z1788,Z2456,Z3569⟩,⟨Z777,(R u37 Z1960 37),Z2682,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2238,(R u28 Z3070 28)⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,Z1536,Z2372,Z3337⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1842,Z2481,Z3645⟩,⟨Z795,Z2011,(R u37 (R u21 Z2720 21) 37),Z3841⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3972,(R Z113 u19 19),(R Z113 u19 19)⟩,(R Z1205 u56 56),Z2260,(R Z3180 u58 58)⟩,⟨⟨(R u1 Z414 1),Z4098,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2392,Z3433⟩,⟨Z650,Z1870,(R Z2567 u58 58),Z3696⟩,⟨Z883,(R u120 Z2054 120),Z2806,Z3879⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3264⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,Z1752,Z2417,Z3508⟩,⟨Z720,(R u37 Z1908 37),Z2650,Z3756⟩,⟨(R u91 (R u83 Z970 83) 91),(R Z2141 u58 58),(R u120 Z2909 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z2225,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z291,Z4037,Z291,Z291⟩,(R u32 Z1504 32),Z2354,Z3317⟩,⟨⟨Z530,Z4138,Z530,Z530⟩,Z1800,Z2460,Z3591⟩,⟨Z781,(R u37 Z1970 37),(R u120 Z2686 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2242,(R u122 Z3090 122)⟩,⟨⟨Z363,Z4083,Z363,Z363⟩,(R Z1547 u96 96),Z2378,Z3349⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4159,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1848,Z2485,Z3656⟩,⟨Z805,(R Z2034 u56 56),Z2770,Z3860⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3976,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,(R u120 Z1227 120),Z2265,(R Z3208 u125 125)⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,Z1723,Z2399,Z3447⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),Z2600,Z3712⟩,⟨Z903,(R u57 Z2067 57),(R Z2829 u56 56),Z3883⟩⟩,⟨⟨⟨Z181,Z4015,Z181,Z181⟩,(R u32 (R u28 Z1407 28) 32),(R (R Z2325 u105 105) u125 125),Z3270⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,Z1761,Z2424,Z3522⟩,⟨Z724,(R u37 Z1913 37),Z2657,Z3761⟩,⟨Z989,(R Z2165 u105 105),(R u57 Z2920 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3940,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1079 21),Z2229,(R u122 Z2998 122)⟩,⟨⟨Z305,Z4041,Z305,Z305⟩,(R u32 Z1513 32),Z2361,Z3322⟩,⟨⟨Z566,Z4143,Z566,Z566⟩,Z1817,Z2470,Z3616⟩,⟨Z786,(R u101 Z1985 101),(R u120 Z2691 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2252,(R u57 Z3112 57)⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,(R u95 Z1595 95),Z2383,Z3412⟩,⟨⟨Z619,Z4166,Z619,Z619⟩,Z1861,Z2541,Z3665⟩,⟨Z814,(R u120 Z2045 120),(R u120 Z2790 120),Z3864⟩⟩,⟨⟨⟨Z148,Z3981,Z148,Z148⟩,Z1288,Z2269,(R Z3234 u31 31)⟩,⟨⟨Z469,Z4106,Z469,Z469⟩,Z1728,Z2406,Z3460⟩,⟨Z694,(R u101 Z1895 101),(R Z2619 u19 19),Z3718⟩,⟨Z922,Z2117,(R Z2858 u87 87),Z3895⟩⟩,⟨⟨⟨Z185,Z4022,Z185,Z185⟩,(R u32 (R u28 Z1411 28) 32),Z2335,(R u32 Z3277 32)⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,Z1770,Z2430,Z3547⟩,⟨(R Z748 u31 31),(R u101 Z1932 101),Z2667,Z3775⟩,⟨(R u83 Z1016 83),Z2192,(R u57 Z2924 57),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u83 Z1025 83),(R (R Z2217 u105 105) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z261,Z4027,Z261,Z261⟩,Z1447,Z2342,(R u120 Z3295 120)⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,Z1782,Z2435,Z3563⟩,⟨(R u95 Z764 95),(R u101 Z1940 101),(R u120 Z2679 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3948,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1085 21),Z2235,(R u57 Z3011 57)⟩,⟨⟨(R Z323 u5 5),Z4047,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1520,Z2369,Z3328⟩,⟨⟨Z602,Z4149,Z602,Z602⟩,Z1830,Z2476,Z3632⟩,⟨Z792,(R u101 Z1996 101),(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3969,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1193 32),Z2257,Z3172⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R u37 (R u1 Z1666 1) 37),Z2389,Z3427⟩,⟨Z645,Z1867,(R Z2563 u58 58),Z3680⟩,⟨(R u21 (R u1 Z836 1) 21),Z2050,(R u120 Z2795 120),Z3875⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u28 Z1300 28),Z2276,(R u95 Z3247 95)⟩,⟨⟨Z477,Z4112,Z477,Z477⟩,Z1749,Z2414,Z3491⟩,⟨Z712,Z1905,(R (R Z2641 u113 113) u123 123),Z3742⟩,⟨(R Z930 u81 81),Z2135,(R u120 Z2906 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2222 u75 75) u105 105) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,(R u95 (R u85 Z1487 85) 95),Z2348,(R u120 Z3304 120)⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,Z1791,Z2457,Z3570⟩,⟨Z778,(R u37 Z1961 37),Z2683,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2239,(R u28 Z3072 28)⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z4080,(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,Z1543,Z2373,Z3339⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4156,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1843,Z2482,Z3652⟩,⟨(R u32 Z796 32),Z2016,(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1220,Z2262,(R Z3181 u58 58)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2394,Z3441⟩,⟨Z651,(R u37 Z1875 37),(R u122 Z2587 122),Z3707⟩,⟨Z898,(R u120 Z2056 120),Z2823,Z3880⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R (R Z1335 u89 89) u92 92),(R u101 Z2304 101),Z3265⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,Z1753,Z2418,Z3517⟩,⟨Z721,(R u37 Z1909 37),Z2651,Z3758⟩,⟨(R u91 (R u83 Z971 83) 91),(R Z2142 u58 58),(R u120 Z2910 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87),Z2226,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,Z1510,Z2356,Z3318⟩,⟨⟨(R Z533 u27 27),Z4139,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1808,Z2461,Z3613⟩,⟨(R u32 Z783 32),(R u37 Z1972 37),Z2688,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2243,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z369,Z4084,Z369,Z369⟩,(R Z1550 u96 96),Z2380,Z3372⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4160,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1849,Z2486,Z3658⟩,⟨Z807,Z2042,Z2771,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1229 u87 87) u96 96),Z2266,Z3211⟩,⟨⟨Z463,Z4103,Z463,Z463⟩,Z1724,Z2400,Z3449⟩,⟨(R Z670 u69 69),(R u101 Z1891 101),Z2615,Z3713⟩,⟨Z904,(R u57 Z2070 57),(R u120 Z2837 120),Z3884⟩⟩,⟨⟨⟨Z182,Z4017,Z182,Z182⟩,(R u28 Z1408 28),Z2329,(R u32 Z3271 32)⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,Z1762,Z2425,Z3524⟩,⟨Z737,(R u37 Z1914 37),Z2661,Z3762⟩,⟨(R u28 Z1000 28),Z2170,(R u57 Z2921 57),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u21 Z1080 21),Z2230,(R u57 Z3000 57)⟩,⟨⟨Z308,Z4042,Z308,Z308⟩,(R u32 Z1514 32),Z2362,Z3323⟩,⟨⟨Z567,Z4145,Z567,Z567⟩,Z1818,Z2471,Z3617⟩,⟨(R u32 Z787 32),(R u101 Z1986 101),(R u120 Z2692 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),Z2253,(R u57 Z3117 57)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,(R u95 (R u91 Z1598 91) 95),Z2385,Z3418⟩,⟨⟨Z621,Z4167,Z621,Z621⟩,Z1862,Z2547,Z3666⟩,⟨Z816,Z2046,(R u120 Z2791 120),Z3866⟩⟩,⟨⟨⟨Z150,Z3983,Z150,Z150⟩,(R u28 Z1290 28),Z2270,(R Z3235 u31 31)⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1729,Z2409,Z3462⟩,⟨Z697,(R u101 Z1896 101),(R Z2620 u19 19),Z3719⟩,⟨Z923,Z2118,(R u120 Z2888 120),Z3896⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,(R u32 (R u28 Z1412 28) 32),Z2336,(R u32 Z3280 32)⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,Z1771,Z2431,Z3550⟩,⟨(R Z749 u31 31),(R u101 Z1933 101),(R Z2669 u56 56),Z3776⟩,⟨(R u83 Z1018 83),Z2193,(R u57 Z2925 57),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3929,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u92 92),(R (R (R Z2219 u75 75) u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z262,Z4028,Z262,Z262⟩,(R Z1470 u31 31),Z2345,Z3296⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,Z1783,Z2436,Z3564⟩,⟨(R u95 Z770 95),Z1957,(R u120 Z2680 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z2236,(R u57 Z3013 57)⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,Z1532,Z2370,Z3331⟩,⟨⟨Z604,Z4151,Z604,Z604⟩,Z1839,Z2479,Z3635⟩,⟨(R u32 Z793 32),(R u101 Z1997 101),(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3970,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1196 32),Z2258,Z3178⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2390,Z3428⟩,⟨Z647,Z1868,(R Z2565 u58 58),Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2051 120),Z2799,Z3876⟩⟩,⟨⟨⟨Z174,Z3999,Z174,Z174⟩,(R u28 Z1302 28),(R u37 Z2278 37),(R u95 Z3257 95)⟩,⟨⟨Z478,Z4113,Z478,Z478⟩,Z1750,Z2415,Z3495⟩,⟨Z718,(R u37 Z1906 37),Z2647,Z3746⟩,⟨(R Z932 u81 81),(R Z2138 u58 58),(R u120 Z2907 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2223,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z288,Z4033,Z288,Z288⟩,Z1500,Z2349,(R u120 Z3307 120)⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,Z1796,Z2458,Z3583⟩,⟨Z779,(R u37 Z1962 37),(R u120 Z2684 120),Z3791⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2240,(R Z3073 u58 58)⟩,⟨⟨(R (R Z352 u69 69) u87 87),Z4081,(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,Z1544,Z2375,Z3340⟩,⟨⟨(R Z613 u75 75),Z4157,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1844,Z2483,Z3653⟩,⟨(R u32 Z797 32),Z2022,(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3974,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,(R u120 Z1221 120),Z2263,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2395,Z3445⟩,⟨Z654,(R u37 (R Z1888 u5 5) 37),(R Z2590 u113 113),Z3708⟩,⟨Z899,(R u120 Z2057 120),Z2824,Z3881⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2311 101),Z3267⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,Z1754,Z2420,Z3519⟩,⟨Z722,(R u37 Z1910 37),Z2655,Z3759⟩,⟨(R u91 (R u83 Z982 83) 91),(R Z2143 u58 58),(R u120 Z2911 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2227,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1511 32),Z2358,Z3319⟩,⟨⟨(R Z536 u27 27),Z4140,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1813,Z2466,Z3614⟩,⟨Z784,(R u37 Z1974 37),Z2689,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2250,(R u57 Z3106 57)⟩,⟨⟨Z379,Z4085,Z379,Z379⟩,(R u95 (R u91 Z1591 91) 95),Z2381,Z3385⟩,⟨⟨(R Z617 u92 92),Z4161,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1857,Z2487,Z3661⟩,⟨Z808,(R u120 Z2043 120),(R Z2776 u56 56),Z3862⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3979,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u57 Z1242 57),Z2267,Z3232⟩,⟨⟨Z465,Z4104,Z465,Z465⟩,Z1726,Z2401,Z3454⟩,⟨Z671,(R u101 Z1892 101),(R Z2616 u19 19),Z3715⟩,⟨Z920,(R u57 Z2074 57),(R u120 Z2840 120),Z3885⟩⟩,⟨⟨⟨Z183,Z4020,Z183,Z183⟩,(R u28 Z1409 28),Z2330,(R u32 Z3274 32)⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,Z1763,Z2426,Z3525⟩,⟨(R Z745 u31 31),(R u37 Z1915 37),Z2662,Z3763⟩,⟨(R u28 Z1006 28),Z2188,(R u57 Z2922 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1081 21),Z2231,(R u57 Z3001 57)⟩,⟨⟨Z309,Z4043,Z309,Z309⟩,(R u32 Z1515 32),Z2365,Z3325⟩,⟨⟨(R u28 Z568 28),Z4146,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1819,Z2472,Z3618⟩,⟨(R u32 Z789 32),(R u101 Z1987 101),Z2693,Z3822⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,Z1182,Z2254,(R u57 Z3118 57)⟩,⟨⟨Z403,Z4089,Z403,Z403⟩,(R (R u95 (R Z1603 u87 87) 95) u96 96),Z2386,Z3420⟩,⟨Z622,Z1863,Z2548,Z3668⟩,⟨Z818,(R u120 Z2047 120),(R u120 Z2792 120),Z3868⟩⟩,⟨⟨⟨Z151,Z3990,Z151,Z151⟩,(R u28 Z1291 28),Z2271,(R Z3236 u31 31)⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,Z1732,Z2411,Z3463⟩,⟨Z698,(R u101 Z1898 101),(R u83 Z2627 83),Z3721⟩,⟨Z924,Z2128,(R u120 Z2891 120),Z3897⟩⟩,⟨⟨⟨Z187,Z4024,Z187,Z187⟩,(R u32 (R u28 Z1413 28) 32),Z2339,(R u32 Z3283 32)⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,Z1773,Z2432,Z3557⟩,⟨(R u95 Z753 95),(R u101 Z1936 101),(R Z2673 u56 56),Z3778⟩,⟨(R u83 Z1019 83),Z2194,(R u57 Z2926 57),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R (R (R Z2220 u75 75) u105 105) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z270 u5 5),Z4029,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u95 (R u85 Z1475 85) 95),Z2346,(R u120 Z3298 120)⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,Z1785,Z2437,Z3566⟩,⟨(R Z772 u75 75),(R u37 Z1959 37),Z2681,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z2237,Z3052⟩,⟨⟨Z333,Z4049,Z333,Z333⟩,Z1533,Z2371,Z3333⟩,⟨⟨Z606,Z4152,Z606,Z606⟩,Z1840,Z2480,Z3644⟩,⟨(R u32 Z794 32),(R u101 Z2000 101),(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),Z2259,(R Z3179 u58 58)⟩,⟨⟨(R u1 Z411 1),Z4097,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2391,Z3430⟩,⟨Z648,Z1869,(R Z2566 u58 58),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2053 120),Z2804,Z3878⟩⟩,⟨⟨⟨Z175,Z4001,Z175,Z175⟩,Z1305,(R u37 Z2290 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,Z1751,Z2416,Z3496⟩,⟨Z719,(R u37 Z1907 37),Z2649,Z3752⟩,⟨(R Z934 u81 81),(R Z2140 u58 58),(R u120 Z2908 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z2224,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R u32 Z1501 32),Z2353,(R Z3313 u96 96)⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,Z1799,Z2459,Z3586⟩,⟨(R u32 Z780 32),(R u37 Z1969 37),(R u120 Z2685 120),Z3797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2241,(R u122 Z3089 122)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,Z1546,Z2376,Z3341⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4158,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1847,Z2484,Z3654⟩,⟨Z804,Z2029,Z2753,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1224 120),Z2264,(R Z3184 u58 58)⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z4101,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,Z1712,Z2398,Z3446⟩,⟨(R Z665 u69 69),(R u101 Z1889 101),Z2594,Z3710⟩,⟨Z901,Z2059,Z2825,Z3882⟩⟩,⟨⟨⟨Z180,Z4013,Z180,Z180⟩,(R u32 (R u28 Z1406 28) 32),(R u101 Z2317 101),(R u32 Z3268 32)⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,Z1760,Z2421,Z3521⟩,⟨Z723,(R u37 Z1911 37),Z2656,Z3760⟩,⟨(R (R u83 (R Z985 u81 81) 83) u87 87),Z2161,(R u57 Z2919 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2228,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1512 32),Z2359,Z3321⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,Z1814,Z2468,Z3615⟩,⟨(R u32 Z785 32),Z1983,(R u120 Z2690 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2251,(R u57 Z3111 57)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R u95 (R u91 Z1592 91) 95),Z2382,Z3395⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1858,(R u57 Z2490 57),Z3663⟩,⟨Z810,Z2044,(R Z2777 u56 56),Z3863⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R Z1256 u27 27),Z2268,(R Z3233 u31 31)⟩,⟨⟨Z466,Z4105,Z466,Z466⟩,Z1727,Z2402,Z3458⟩,⟨Z678,(R u101 Z1894 101),(R Z2618 u19 19),Z3716⟩,⟨Z921,(R u57 Z2076 57),Z2849,Z3886⟩⟩,⟨⟨⟨Z184,Z4021,Z184,Z184⟩,(R u28 Z1410 28),Z2332,Z3276⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,Z1765,Z2427,Z3546⟩,⟨(R Z747 u31 31),Z1931,Z2663,Z3764⟩,⟨(R Z1012 u19 19),Z2191,(R u57 Z2923 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1082 21),Z2233,(R u57 Z3002 57)⟩,⟨⟨Z318,Z4044,Z318,Z318⟩,(R u32 Z1516 32),Z2366,Z3326⟩,⟨⟨(R u28 Z579 28),Z4147,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1821,Z2473,Z3619⟩,⟨Z790,(R u101 Z1988 101),Z2697,Z3823⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u32 Z1187 32),Z2255,Z3158⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,(R u32 (R Z1630 u31 31) 32),Z2387,Z3424⟩,⟨Z630,Z1865,Z2553,Z3670⟩,⟨Z821,Z2048,(R u120 Z2793 120),Z3873⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z1296,Z2273,(R Z3237 u31 31)⟩,⟨⟨Z475,Z4109,Z475,Z475⟩,Z1735,Z2412,Z3467⟩,⟨Z700,(R u101 Z1901 101),(R u83 Z2630 83),Z3722⟩,⟨Z925,Z2130,(R u120 Z2892 120),Z3900⟩⟩,⟨⟨⟨Z190,Z4025,Z190,Z190⟩,(R u28 Z1414 28),Z2340,(R u120 Z3292 120)⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,Z1774,Z2433,Z3559⟩,⟨Z754,(R u101 Z1937 101),(R u120 Z2674 120),Z3780⟩,⟨(R u83 Z1021 83),Z2195,(R u57 Z2927 57),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
