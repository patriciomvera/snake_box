import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (lf 3288702989) (lf 5302181903) (lf 1941613)) (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 103366241058964) (lf 1777753) (lf 8121147497)) (node (node (lf 270345) (lf 14362894422) (lf 270345) (lf 270345)) (lf 106115691307167) (lf 123709890928797) (lf 3383707)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 7896134315035445444742) (lf 1013431976714764448) (lf 3342663))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 53331750412305) (lf 69826438094895)) (node (node (lf 927837190414786694) (lf 17046683683) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124059) (lf 8120901717) (lf 14020102025499227553884)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (lf 869299194305052832) (lf 53332690001999) (lf 3244315)) (node (lf 88255274378863047984037892) (lf 119310502125705) (lf 1892455) (lf 3391829))) (node (node (node (lf 1122439) (lf 136349106503696) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 123709085556881) (lf 130857723297968)) (node (node (lf 1220755) (lf 105565196386356) (lf 1220755) (lf 1220755)) (lf 95507501207548606221221916) (lf 1117015867454570708) (lf 140203773386943)) (node (node (lf 10551960982613844549646) (lf 123159664394326) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 46734143692805) (lf 140202833862871) (lf 3506473)) (node (lf 127005338443943) (lf 1679555) (lf 57731273498697) (lf 3408225))) (node (node (node (lf 4899282953) (lf 136349911810076) (lf 4899282953) (lf 4899282953)) (lf 106114751733905) (lf 12544200348022960848916) (lf 2040037)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 139100905906333) (lf 53332555767885) (lf 14167680482238421270592)) (node (node (lf 53328528793617) (lf 15772450916) (lf 53328528793617) (lf 53328528793617)) (lf 56630151028807) (lf 70925010329681) (lf 3506485)) (node (lf 128104984289447) (lf 5167947789) (lf 16712016101) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 14027448519) (lf 13429720636300764741676)) (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 8120705077) (lf 5973401685) (lf 16712007896)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 17114325179) (lf 121510330736797) (lf 3244303)) (node (lf 864779649745649808) (lf 1646665) (lf 6913040483) (lf 3457353))) (node (node (node (lf 10000375941) (lf 3244417) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 53331750363153) (lf 16040911055)) (node (node (lf 44531361882121) (lf 13087604776) (lf 44531361882121) (lf 44531361882121)) (lf 12685107355) (lf 8120901705) (lf 14020102025498287898684)) (node (node (lf 103914654638235) (lf 136352864600136) (lf 103914654638235) (lf 103914654638235)) (lf 106115624206496) (lf 53332689936415) (lf 3440925)) (node (lf 125905692598437) (lf 119311039013001) (lf 108203214782563847118798886) (lf 3539285))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 15101206673) (lf 129757943038128)) (node (node (lf 3557007381) (lf 116560312827956) (lf 3557007381) (lf 3557007381)) (lf 103916399665309) (lf 1794139) (lf 140203706269886)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 97926090784102505085681668) (lf 140202699612375) (lf 3244331)) (node (lf 11745419399) (lf 1794255) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 1761367) (lf 2072789)) (node (node (lf 954848892909928580) (lf 125357211287616) (lf 954848892909928580) (lf 954848892909928580)) (lf 69823350956079) (lf 68725987057693) (lf 3227907)) (node (node (lf 6509830173) (lf 15435915366) (lf 6509830173) (lf 6509830173)) (lf 56629748359175) (lf 106390194929471084095471648) (lf 3178813)) (node (lf 1044928033423917192) (lf 14832738501) (lf 128108474212521) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 16040714439) (lf 15906676909)) (node (node (lf 25840603766799) (lf 14227767331) (lf 25840603766799) (lf 25840603766799)) (lf 532521) (lf 66526426882121) (lf 8523833435)) (node (node (lf 120407194837147) (lf 16644595832) (lf 120407194837147) (lf 120407194837147)) (lf 17114325151) (lf 8265136760400524181660) (lf 3522835)) (node (lf 319523) (lf 48933703852101) (lf 59930430971973) (lf 3244363))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 7449468943) (lf 14027448521) (lf 140203773452495)) (node (node (lf 114909770817673) (lf 123156577386536) (lf 114909770817673) (lf 114909770817673)) (lf 68723570860085) (lf 123709622509769) (lf 70927023726655)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 581699) (lf 69825364451359) (lf 3522847)) (node (lf 99517413499013) (lf 8560262138234951729288) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 5704933395) (lf 1007715)) (node (node (lf 5704687637) (lf 126455917625396) (lf 5704687637) (lf 5704687637)) (lf 106115557138589) (lf 14967070875) (lf 70927023841345)) (node (node (lf 8191210140627843104910) (lf 126458870415456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125908377215173) (lf 122609976598687) (lf 3359023)) (node (lf 2751782949) (lf 1053962173398220994) (lf 66527500509225) (lf 3457381))) (node (node (node (lf 756683911430455428) (lf 13087522846) (lf 756683911430455428) (lf 756683911430455428)) (lf 29140480991253) (lf 12618104422856315822162) (lf 1745077)) (node (node (lf 1761427) (lf 136352327729216) (lf 1761427) (lf 1761427)) (lf 11732417495893935505438) (lf 123709890978005) (lf 3318163)) (node (node (lf 6509830161) (lf 16643981419) (lf 6509830161) (lf 6509830161)) (lf 98531217785703672605851654) (lf 123710025212065) (lf 3244351)) (node (lf 876589) (lf 8707854109071898083468) (lf 136904835670185) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 8781650092566125265038) (lf 9298226494919463764140)) (node (node (lf 87420906365063) (lf 15435874339) (lf 87420906365063) (lf 87420906365063)) (lf 1405189058732654632) (lf 66526963769429) (lf 68727732019293)) (node (node (lf 981871590655615122) (lf 17047249022) (lf 981871590655615122) (lf 981871590655615122)) (lf 96718788228421268288176160) (lf 1826911) (lf 3424537)) (node (lf 55528088969221) (lf 99135754527527676485877768) (lf 13134550210374361710628) (lf 3490127))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 123709085556937) (lf 16040927441)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311901) (lf 136904298930389) (lf 115457138711704186634616894)) (node (node (lf 1302559) (lf 15772319828) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 123710025195735) (lf 3211559)) (node (lf 56628003282983) (lf 745549) (lf 1071984270166769830) (lf 3391835))) (node (node (node (lf 40133315338245) (lf 125354795368476) (lf 40133315338245) (lf 40133315338245)) (lf 11879686313) (lf 51132995510293) (lf 811059)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472861) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 8412634141899923931268) (lf 9371954918371161129118) (lf 3277107)) (node (lf 3288670217) (lf 7315529805) (lf 15638257865) (lf 3408231))) (node (node (node (lf 15944059559941) (lf 123155906297886) (lf 15944059559941) (lf 15944059559941)) (lf 33538661720085) (lf 14967054551) (lf 8523800679)) (node (node (lf 1761415) (lf 13423370312) (lf 1761415) (lf 1761415)) (lf 140200686117051) (lf 121510733455517) (lf 3416479)) (node (node (lf 106113677910173) (lf 17046683755) (lf 106113677910173) (lf 106113677910173)) (lf 127008023060679) (lf 123709890961569) (lf 3547567)) (node (lf 1532079) (lf 7449747535) (lf 876643) (lf 3506547))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (lf 4094009381) (lf 7449862223) (lf 68726792429645)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 1564839) (lf 53332287348821) (lf 8658034793)) (node (node (lf 1261056276323008520) (lf 15033983072) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 140200686117039) (lf 139103322218701) (lf 3178761)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 1013431976714698912) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 927837191354310790) (lf 98967321215016) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228341811) (lf 66526963769417) (lf 14020102025499227553852)) (node (node (lf 51131384602653) (lf 126457259802696) (lf 51131384602653) (lf 51131384602653)) (lf 106115624304816) (lf 69825498701911) (lf 3277083)) (node (lf 88255274414894044026257412) (lf 128106595147913) (lf 61029942616135) (lf 3424597))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 14027432081) (lf 1071986469257216176)) (node (node (lf 1269907) (lf 12080144436) (lf 1269907) (lf 1269907)) (lf 106115557187765) (lf 1117012018962530504) (lf 17114710238)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 55530236715013) (lf 123710025162911) (lf 3522857)) (node (lf 11342766215) (lf 1794253) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 138548935098396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953460905) (lf 12544200349672429617172) (lf 2040021)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 9298023808194401697964) (lf 68725987057749) (lf 3162371)) (node (node (lf 53330676293663) (lf 136354743648356) (lf 53330676293663) (lf 53330676293663)) (lf 43435608825863) (lf 106390194929471084095537232) (lf 3522869)) (node (lf 792726454291169416) (lf 7315496973) (lf 15638241481) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 7315234829) (lf 14966989007) (lf 13429788191944845393964)) (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (lf 434217) (lf 53332287348809) (lf 8523849851)) (node (node (lf 10404369013426366930962) (lf 876611) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866527) (lf 139103053717661) (lf 3375377)) (node (lf 1008894837821505680) (lf 48933166964805) (lf 1876069) (lf 3490121))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 12396644407632502292552) (lf 16040911023)) (node (node (lf 82209907356971112272592904) (lf 109962437656616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 104466222637210) (lf 123709622509781) (lf 139104060407996)) (node (node (lf 121506840682637) (lf 138551887888456) (lf 121506840682637) (lf 121506840682637)) (lf 106115489988768) (lf 69825498701855) (lf 3522845)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 108203214755541699262988326) (lf 3359063))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (lf 11215908654132681343016) (lf 8265082710607389065360) (lf 1007735)) (node (node (lf 5704491029) (lf 117659824472116) (lf 5704491029) (lf 5704491029)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 10671579279) (lf 138552827412566) (lf 10671579279) (lf 10671579279)) (lf 97926681079912863791333380) (lf 122610245099679) (lf 3260715)) (node (lf 15503581351) (lf 1925327) (lf 66527500738633) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (lf 3959840787) (lf 52232641470535) (lf 2072757)) (node (node (lf 954862087049461892) (lf 126456722931776) (lf 954862087049461892) (lf 954862087049461892)) (lf 69823350956063) (lf 68725718556749) (lf 3252619)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 56630687948871) (lf 106390194929471083827036192) (lf 3309885)) (node (lf 1044931881915957384) (lf 15906480325) (lf 16712016073) (lf 3244399)))) (node (node (node (node (lf 106662426886276) (lf 3416479) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 16040845519) (lf 16980484301)) (node (node (lf 43432789811215) (lf 14362001443) (lf 43432789811215) (lf 43432789811215)) (lf 8120705065) (lf 5973401673) (lf 8523833403)) (node (node (lf 102814874558611) (lf 16912449603) (lf 102814874558611) (lf 102814874558611)) (lf 140200551768223) (lf 9298167940976811344028) (lf 3227925)) (node (lf 417827) (lf 99135754527527676485877828) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 15101206735) (lf 9372022478413690945710)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570860061) (lf 136904298930391) (lf 70927023595583)) (node (node (lf 8117414157133615939724) (lf 125358553464916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 680003) (lf 69825364418639) (lf 3178789)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 130857454854342) (lf 3490135))) (node (node (node (lf 1140924423) (lf 116558702215196) (lf 1140924423) (lf 1140924423)) (lf 12953460911) (lf 6107619411) (lf 1007699)) (node (node (lf 29139004465157) (lf 12080472116) (lf 29139004465157) (lf 29139004465157)) (lf 139101174472885) (lf 122060556427418) (lf 70927023808609)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 117111478853765) (lf 140202699579551) (lf 3408175)) (node (lf 22542605918217) (lf 1679437) (lf 15638257893) (lf 3506533))) (node (node (node (lf 900799099506311300) (lf 109961766567966) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094074917) (lf 12618104419557713788998) (lf 8523817079)) (node (node (lf 1302663) (lf 138551351017536) (lf 1302663) (lf 1302663)) (lf 11732696719620923932718) (lf 139103322218715) (lf 3326211)) (node (node (lf 6510092321) (lf 16644923512) (lf 6510092321) (lf 6510092321)) (lf 98531217821735768159698950) (lf 123710025179297) (lf 3309887)) (node (lf 876603) (lf 1695823) (lf 9150634525732254580904) (lf 3482023)))) (node (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 1712209) (lf 1957999)) (node (node (lf 96217938927759) (lf 1925155) (lf 96217938927759) (lf 96217938927759)) (lf 1531963) (lf 6510288981) (lf 68727732019261)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691421857) (lf 53332690034775) (lf 3473689)) (node (lf 55528894341157) (lf 99135754527527676485861384) (lf 13134568224772871192612) (lf 3539279))) (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 12819226791) (lf 14027432137) (lf 16040730801)) (node (node (lf 7674638256168252833928) (lf 136350717116456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570810925) (lf 136903762026697) (lf 115457138711704186097745982)) (node (node (lf 34636696870927) (lf 136353669906516) (lf 34636696870927) (lf 34636696870927)) (lf 46734412161093) (lf 140202833862875) (lf 3309863)) (node (lf 56627600613383) (lf 745551) (lf 130857387475110) (lf 3440987))) (node (node (node (lf 4899020805) (lf 126454307012636) (lf 4899020805) (lf 4899020805)) (lf 106114751766673) (lf 12544200349672429731908) (lf 679987)) (node (node (lf 117108525670547) (lf 139650057355316) (lf 117108525670547) (lf 117108525670547)) (lf 103915996946589) (lf 68725718605909) (lf 70926889590849)) (node (node (lf 2214846481) (lf 139653010145376) (lf 2214846481) (lf 2214846481)) (lf 8412670172895966150788) (lf 9371950412022486253726) (lf 3309875)) (node (lf 7046832169) (lf 5436448781) (lf 15638257833) (lf 3424615))) (node (node (node (lf 24740957921293) (lf 125354929586206) (lf 24740957921293) (lf 24740957921293)) (lf 11363464594523139899412) (lf 14564384967) (lf 8523800663)) (node (node (lf 117658348568710) (lf 14227767363) (lf 117658348568710) (lf 117658348568710)) (lf 12953575599) (lf 139103053766813) (lf 3449251)) (node (node (lf 123705863954589) (lf 17047576702) (lf 123705863954589) (lf 123705863954589)) (lf 118210990497927) (lf 123709890896033) (lf 3178821)) (node (lf 128655344124076) (lf 5436465167) (lf 1007723) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 7449731087) (lf 68726792429613)) (node (node (lf 112709673787525) (lf 139648580960286) (lf 112709673787525) (lf 112709673787525)) (lf 1556646) (lf 48934106603593) (lf 13872528070710259417176)) (node (node (lf 17044376608787) (lf 15301640259) (lf 17044376608787) (lf 17044376608787)) (lf 140200686117023) (lf 123709890863261) (lf 3178765)) (node (lf 123708011454621) (lf 8486466154191170060422) (lf 1013431976446263456) (lf 3408201))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 44535388905489) (lf 13503584176538449985582)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (lf 3959840795) (lf 6510288969) (lf 14020102025499227422780)) (node (node (lf 85837127663781805736280084) (lf 13422649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115624304800) (lf 53332690001951) (lf 3326235)) (node (lf 99517413531813) (lf 128107668906181) (lf 61029808365639) (lf 3473749))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 15101206729) (lf 130857723101360)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 106115557187741) (lf 1117015867454570696) (lf 17114710206)) (node (node (lf 122606352326811) (lf 126458199326806) (lf 122606352326811) (lf 122606352326811)) (lf 55531042086981) (lf 140202833862863) (lf 3162411)) (node (lf 15503532199) (lf 1925325) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 139648446742556) (lf 110510650499207) (lf 110510650499207)) (lf 11879653521) (lf 14832804037) (lf 2039989)) (node (node (lf 117110136283269) (lf 117660629778496) (lf 117110136283269) (lf 117110136283269)) (lf 9298010295745849426076) (lf 53332555767837) (lf 3187075)) (node (node (lf 2214830097) (lf 138553766936676) (lf 2214830097) (lf 2214830097)) (lf 56630687899719) (lf 106389051217826615441096736) (lf 3309881)) (node (lf 1044931881915957412) (lf 14832771277) (lf 15638241449) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 16040730831) (lf 16980484325)) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (lf 8120606761) (lf 66526963769431) (lf 8389615707)) (node (node (lf 87421711769747) (lf 1597547) (lf 87421711769747) (lf 87421711769747)) (lf 12819226783) (lf 139103053652125) (lf 3440913)) (node (lf 1008911880453079184) (lf 57729796874311) (lf 59930162520133) (lf 3162443))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 12396576851988690042896) (lf 17114718415)) (node (node (lf 82209907429036952849072136) (lf 116559507521576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1548349) (lf 119311441764553) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 139651399532616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1597507) (lf 69825364451415) (lf 3408159)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 106114751783081) (lf 5839167571) (lf 974931)) (node (node (lf 3556941829) (lf 123157382692916) (lf 3556941829) (lf 3556941829)) (lf 139100906021021) (lf 14967087323) (lf 70927023841401)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 117111747322053) (lf 140202699612319) (lf 3309867)) (node (lf 1035923583082487942) (lf 1794243) (lf 66527500738601) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 105563719991326) (lf 110512261111941) (lf 110512261111941)) (lf 11289668610479358230546) (lf 103367511432038939215151174) (lf 1876181)) (node (node (lf 1302675) (lf 12885778496) (lf 1302675) (lf 1302675)) (lf 69823216705567) (lf 51132995575837) (lf 3260675)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 56630687883271) (lf 106390194929469984315408416) (lf 3326269)) (node (lf 1044931881915941000) (lf 15906611405) (lf 16712016041) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 14966972559) (lf 16980484269)) (node (node (lf 43433863536647) (lf 15033172003) (lf 43433863536647) (lf 43433863536647)) (lf 991297) (lf 8120901719) (lf 2072701)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 9298154428528259072156) (lf 3375385)) (node (lf 811043) (lf 99135164195684672269221896) (lf 13134568226422340206660) (lf 3342667))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 123709085573265) (lf 16040960233)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723839311925) (lf 136903762043081) (lf 115457138711704186634747998)) (node (node (lf 8117414155484147122316) (lf 126458065109076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1614019) (lf 69825364418591) (lf 3227941)) (node (lf 1026919682631049348) (lf 8560262142083443753096) (lf 130857454854310) (lf 3539287))) (node (node (node (lf 4899020807) (lf 117658213859356) (lf 4899020807) (lf 4899020807)) (lf 11879702673) (lf 5839151123) (lf 1007667)) (node (node (lf 46732801187861) (lf 15772057652) (lf 46732801187861) (lf 46732801187861)) (lf 106115557073053) (lf 1810525) (lf 70927023808577)) (node (node (lf 2214846493) (lf 15772418144) (lf 2214846493) (lf 2214846493)) (lf 117111747289221) (lf 140202699514015) (lf 3244337)) (node (lf 3288670247) (lf 5436448837) (lf 128108608659625) (lf 3539301))) (node (node (node (lf 900812293645844612) (lf 116558836432926) (lf 900812293645844612) (lf 900812293645844612)) (lf 4094074901) (lf 12618104422856315822150) (lf 8121147495)) (node (node (lf 14429708423) (lf 139650862661696) (lf 14429708423) (lf 14429708423)) (lf 12953575611) (lf 123709890977949) (lf 3350935)) (node (node (lf 53330676293649) (lf 16912449643) (lf 53330676293649) (lf 53330676293649)) (lf 118211393167559) (lf 123710025113761) (lf 3350935)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 893035) (lf 3359091)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 16643981347) (lf 113810124972175) (lf 113810124972175)) (lf 4228358203) (lf 66526426865737) (lf 70926889492573)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 106115691323553) (lf 69825498701915) (lf 3490073)) (node (lf 55528894275589) (lf 110514274869385) (lf 13134568226422339960868) (lf 3178833))) (node (node (node (lf 4765048839) (lf 125353990062096) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 114912724066449) (lf 15906709713)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 68723570810909) (lf 136904298930377) (lf 115457138711701987074490430)) (node (node (lf 10551960966121102983182) (lf 138552693194836) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 55530505183301) (lf 123710025195679) (lf 3408169)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 1908841) (lf 3318163))) (node (node (node (lf 2751602697) (lf 10469859356) (lf 2751602697) (lf 2751602697)) (lf 12953460909) (lf 12544200349672429731860) (lf 13651140118577370775602)) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 51133398294557) (lf 70926889394241)) (node (node (lf 4362346527) (lf 126459138850916) (lf 4362346527) (lf 4362346527)) (lf 1630279) (lf 1843297) (lf 3391797)) (node (lf 89464347790445215167578120) (lf 6241755205) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 42333143965709) (lf 126454441230366) (lf 42333143965709) (lf 42333143965709)) (lf 12685058197) (lf 14967038151) (lf 7986798679)) (node (node (lf 270357) (lf 14228676692) (lf 270357) (lf 270357)) (lf 12953575583) (lf 123709890928845) (lf 3514795)) (node (node (lf 106113677910161) (lf 138555109113976) (lf 106113677910161) (lf 106113677910161)) (lf 127008023109831) (lf 1013431976714764496) (lf 3342661)) (node (lf 1417261) (lf 6375989319) (lf 1941739) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 100949364644900102929432590) (lf 68726792233005)) (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 532533) (lf 66526426882133) (lf 16712016089)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 12819325087) (lf 139103053717709) (lf 3244301)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 1013430876934635680) (lf 3424585))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 3288719375) (lf 53331750395921) (lf 17114718439)) (node (node (lf 44531361898505) (lf 11274838056) (lf 44531361898505) (lf 44531361898505)) (lf 12819341499) (lf 8120967257) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736230924) (lf 15772221512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 869299194305052832) (lf 69825498701903) (lf 3391773)) (node (lf 95119098552453) (lf 119310502109321) (lf 108203214782563847118798918) (lf 3490133))) (node (node (node (lf 1171591) (lf 86871887822876) (lf 1171591) (lf 1171591)) (lf 1450033) (lf 14027399313) (lf 130857454665904)) (node (node (lf 5704425491) (lf 109963242962996) (lf 5704425491) (lf 5704425491)) (lf 139101174472891) (lf 1117015867454554312) (lf 17114579134)) (node (node (lf 12819112095) (lf 14362173526) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 140202833862815) (lf 3195179)) (node (lf 127004935774343) (lf 1695939) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 10603487262) (lf 110512261111943) (lf 110512261111943)) (lf 12953460881) (lf 990910679573102740) (lf 2072805)) (node (node (lf 810733704834072708) (lf 123158187999296) (lf 810733704834072708) (lf 810733704834072708)) (lf 1564735) (lf 68725987057741) (lf 3195139)) (node (node (lf 4362346525) (lf 139653278580836) (lf 4362346525) (lf 4362346525)) (lf 47833655336967) (lf 106390194929471084095537184) (lf 3326265)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 136904835899561) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 14966972615) (lf 15906676941)) (node (node (lf 17043571204103) (lf 13422362659) (lf 17043571204103) (lf 17043571204103)) (lf 991285) (lf 6510288983) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16643981379) (lf 102815008792731) (lf 102815008792731)) (lf 17114325167) (lf 9298167940976811344076) (lf 3522833)) (node (lf 303139) (lf 44535120453641) (lf 59930162520101) (lf 3195211))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 123709085573321) (lf 17114718383)) (node (node (lf 82209907429036952849055752) (lf 117659019165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723839311931) (lf 136903762043093) (lf 70927023726687)) (node (node (lf 8117288054694580748428) (lf 117661971955796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 565315) (lf 52232909938719) (lf 3440927)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 6107603027) (lf 974899)) (node (node (lf 5704425477) (lf 125356405981236) (lf 5704425477) (lf 5704425477)) (lf 106115557138605) (lf 14832853147) (lf 70927023841377)) (node (node (lf 14966579343) (lf 125359358771296) (lf 14966579343) (lf 14966579343)) (lf 112713432342661) (lf 140202699579599) (lf 3326251)) (node (lf 1384489) (lf 1925339) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 110512261177481) (lf 10603749406) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 12617996333166656897094) (lf 1876149)) (node (node (lf 14429708435) (lf 15772155968) (lf 14429708435) (lf 14429708435)) (lf 69823216607263) (lf 68725718556701) (lf 3293443)) (node (node (lf 4362346513) (lf 139653412798566) (lf 4362346513) (lf 4362346513)) (lf 98530627489893313900199942) (lf 123710025212121) (lf 3211583)) (node (lf 483373) (lf 15906480269) (lf 15638012073) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 11611185293) (lf 16040714383) (lf 15906480301)) (node (node (lf 9961593105864873598982) (lf 15301640227) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 991273) (lf 53332287332425) (lf 70926889607229)) (node (node (lf 837756402579759250) (lf 17046683715) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356260897) (lf 9298167940976408625308) (lf 3408153)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 13134568226422340206628) (lf 3440975))) (node (node (node (lf 2617319431) (lf 116557896908816) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 14027448465) (lf 16040960209)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723839311917) (lf 123709622493385) (lf 115457138711704186634747966)) (node (node (lf 8117414157133615890572) (lf 14227955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1630403) (lf 69825364353055) (lf 3260709)) (node (lf 1368103) (lf 647245) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 1140924421) (lf 123155772080156) (lf 1140924421) (lf 1140924421)) (lf 106114751766697) (lf 1744981) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 136351522422836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139101174472877) (lf 53332555817045) (lf 70927023611969)) (node (node (lf 18144022470673) (lf 136354475212896) (lf 18144022470673) (lf 18144022470673)) (lf 125908377182341) (lf 8265145767599913156766) (lf 3227955)) (node (lf 3288670245) (lf 6241787981) (lf 16712016103) (lf 3359079))) (node (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (lf 3557072917) (lf 122610110881991) (lf 8121147479)) (node (node (lf 1761439) (lf 13422362691) (lf 1761439) (lf 1761439)) (lf 106115691405471) (lf 139103053766869) (lf 3391749)) (node (node (lf 88521357631633) (lf 16913358972) (lf 88521357631633) (lf 88521357631633)) (lf 127007486189767) (lf 123709890961617) (lf 3522881)) (node (lf 1433773) (lf 6376005711) (lf 909419) (lf 3391859)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408255) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218125) (lf 44535523123217) (lf 69826438291503)) (node (node (lf 927828394321764486) (lf 16912449571) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094124083) (lf 5973385289) (lf 70926889492541)) (node (node (lf 33537319477275) (lf 123158724870216) (lf 33537319477275) (lf 33537319477275)) (lf 106115557105825) (lf 53332690034719) (lf 3522841)) (node (lf 88253503491431971867082756) (lf 119311039013063) (lf 1062977070777794724) (lf 3375445))) (node (node (node (lf 9597689991) (lf 15771762704) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 15101206733) (lf 130857723298000)) (node (node (lf 10109185075051814354963) (lf 139649252048936) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 68723570745373) (lf 1008925627905638600) (lf 115457101795695841518534718)) (node (node (lf 10551960982613844549658) (lf 139652204838996) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 55531042054213) (lf 123710025162959) (lf 3457321)) (node (lf 11745435815) (lf 1695949) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 4899086345) (lf 15771861020) (lf 4899086345) (lf 4899086345)) (lf 11879686289) (lf 12544182333624451366932) (lf 2072825)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 68725718605853) (lf 70926620958785)) (node (node (lf 6509830175) (lf 15301697636) (lf 6509830175) (lf 6509830175)) (lf 47834058006599) (lf 53332690051153) (lf 3424565)) (node (lf 92919941079177) (lf 7315497029) (lf 128108608430249) (lf 3506535))) (node (node (node (lf 9887797121270329483268) (lf 10604077086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148056213) (lf 122060287959238) (lf 2039929)) (node (node (lf 172041) (lf 14362001475) (lf 172041) (lf 172041)) (lf 17114341567) (lf 139103322218709) (lf 3547567)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 127008023044231) (lf 8302034753247350751392) (lf 3227975)) (node (lf 4094042157) (lf 7449731143) (lf 1958123) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260e25184991235 0x37c0d882db0501 0x37c0d58280930b 0x262634586b8930f) (w 0x4b24c5c44d08e1 0x116a4c6c215042e 0x7ea4c7c6a10ca6 0x1ae217cc2f90606)) (q (w 0x1f324c8c64d0ca6 0x193423749939026 0x1494247846f88ea 0x26562a7847e88eb) (w 0x1e0c4cbc81d0f55 0x17241cb846f1333 0x204c408499b86ca 0x1a844cfc7c1133b))) (q (q (w 0x180c27389a18ace 0x28612180a09347 0x4bc09b82a90235 0x269e4cb8714934b) (w 0x26a6327865b08e1 0x26ae226848508b9 0x25f24d6c81d1035 0x220a4d7c6650cd6)) (q (w 0x26c64ac88f302fe 0xbde17b830103f5 0x2322180c5890b4d 0x26ce46b88c70976) (w 0x1ff2393c8130e4d 0x1e7a4dac81b103a 0x23c24dbc7ab103a 0x26e64ab888102fe)))) (q (q (q (w 0x1efa4ddc4450af9 0x206e40d89bd903a 0x19724dfc9b708bd 0x1ec23fac7010fea) (w 0x1b124e0c7dd0fe6 0x17c434449c38c4e 0x271e32b8598938b 0x1f044e4c8130f41)) (q (w 0x26f64de87aa9397 0x1f124e6c1c50b6d 0x200c3d147c58f8e 0x274632986b4939f) (w 0x1a224e9c5bf129d 0x95c0fd49d58bd6 0x27661a6846693af 0x23624edc2630655))) (q (q (w 0x277e33289dd8cbe 0x197c4f0c6691275 0x279633488c893c7 0x6b40f649e78cd6) (w 0x1d343de8792835b 0x235a4f4c1f5077a 0x27b633589eb8cbe 0x27be4948665118d)) (q (w 0xc8a4f8c0dd0025 0x69414049f384c6 0x7d437a874e93eb 0x27de33d897e8e9f) (w 0x1d724fcc20d03f5 0x2444009475d9026 0x143430986aa93f7 0x1f443f987a48a1b))))) (q (q (q (q (w 0x27fe4e5856c93fb 0x118a500c30903f5 0x1f1c3d349ff93fe 0x281613181ec9407) (w 0x1ffa503c8031001 0x20743eb4a099392 0x1ae2506c7cb1417 0x28342d54a0f8d22)) (q (w 0x28463a681f4941b 0x14e41e846f18de2 0x177c0e381ea9427 0x285e2088632942b) (w 0x1a1250cc3eb0c7d 0x9640f64a1b9412 0x95c0d281ec943b 0x28861318328943f))) (q (q (w 0x49a438c8710025 0x8643204a2389d2 0x11ba512c5ef03da 0x98c0f54a27891a) (w 0x200c40a4a298bde 0x27c607289f09457 0x2322516c4e90d49 0x1a92517c8c7092e)) (q (w 0x16bc3444a318c96 0x200c3d74a338902 0x1e1a51bc821146b 0x28ee3e18a399006) (w 0x1ba251ec56b0732 0x143a48a3f8ff6 0xb2c16e81fa9483 0x1451f87908597)))) (q (q (q (w 0x204435242dd877a 0x267c3524a3f8df2 0x11b2522c56d1487 0x292633d8a478a46) (w 0x292e3d088130f09 0x134a526c06903d9 0x7ea527c11109f6 0x1ae2166c2cd05c2)) (q (w 0x1bd437942e19036 0x1c14405878c8de7 0x195c2ca46f5877a 0x1be43d087cd08b6) (w 0x1ece3e387b28e0b 0x159c35283171311 0x1bec3df880f1042 0x11b43d587af0e02))) (q (q (w 0x138c345844d0cf6 0x139406a845c862f 0x2946300863e8f5f 0xc92529c41b0c8d) (w 0x106c5284a5585ea 0x1b0c23b868894a3 0x23a419f88e094af 0x296e226845c94b3)) (q (w 0x159a52ec6170c7d 0x84c31f4a439486 0x26f42b34a5f8c8e 0x298e52f81fa94c3) (w 0x12fc2ab839f079e 0x103c23b83090622 0x72c34486c30d8a 0x16c42d7855d08ae)))))) (q (q (q (q (q (w 0x18fc52f861894cb 0x1a24330839f14cf 0x155c1c083c3079e 0x13c19b86c3081e) (w 0x7ec52e83d0879f 0x1a24331839f1272 0x1b0c207854d0702 0xcdc11d83cf0616)) (q (w 0x11a434a804f0aba 0x29942d885af0d8a 0x295c331892e879f 0x16c42d78a65079e) (w 0x29763e3878a879f 0xbda38fc6ff0e3d 0x5e4195832905aa 0xa2c0e288ac94cb))) (q (q (w 0x29a633286631192 0xcfc465837913dd 0x29ae22e8463089a 0x212a536c33f08b5) (w 0x106c2b64a6f8196 0x29ce4e7881494e3 0x29d6352865308b9 0x1bec37e88150f4e)) (q (w 0x1237ec75f0ec2 0x22fa375c6eb0dd2 0x1d7e1e781c50516 0x19ec22e89b7148d) (w 0x8d41914761889a 0x106c31f47a78476 0x20bc0b8856c94ef 0x190431f82670836)))) (q (q (q (w 0x1a8415a8601114a 0x1bec3e088150d4a 0x118c3d087a30df2 0x29e606884e3067e) (w 0x29e453dc6611165 0xa2c45783791156 0x1d7c367868b0ec2 0x16c42d7835d01a2)) (q (w 0x29a40e284e31466 0x29ac52583968ebf 0x233c030833f0b9e 0xd7433f86651146) (w 0x191c1f3861894d7 0x19845354a798c82 0x29a40e284e31466 0x199446d4a6b8ebe))) (q (q (w 0x29fe2e7839694fb 0x180431f80fd14e1 0x1bec40887c30d42 0xe5c3c287870df2) (w 0x173c367868b067e 0x228c46d88cf00c2 0xd7453586650cc2 0x138c51985b10b5e)) (q (w 0x1d7c1e78a69038a 0x1efc07e85668df7 0x1d8452387ab0e02 0x232c226867b0a46) (w 0x27bc46d83790d9e 0x28cc1ae867f0cca 0x29a43af86fb09c6 0x18453f43cf879e))))) (q (q (q (q (w 0x231c19f88ce8df7 0x1d7e1ef86a08e03 0x1d0a3b0c4291061 0x7040fd47438dfe) (w 0x291e17386b69467 0x2ea37fc6ff0ec5 0x29040fa476384c2 0x29a651d856c9483)) (q (w 0x1172535c74903e9 0x2a063508a7f94e6 0x203c22e86530d41 0x1e441de4a838f3e) (w 0x2a1616181fa8f23 0x1664543c1970501 0xb6c16481fa9513 0x2a36477884d1517))) (q (q (w 0x116c547c6530d49 0x2a4637c87a11022 0x2a4e2b68a3b0725 0x134a544c6571511) (w 0x1e1254ac54d0222 0x32c4284a979326 0x2a6e3f987889533 0x3445374a9d8e36)) (q (w 0x1be43d0846294df 0x5cc0b4884c8df3 0x2a864e48716953f 0x1b8e37286e30009) (w 0x277c14581c51179 0x2a8e17e83208dcb 0xf3e1e7865f0dc9 0x1b12372c4e50acd)))) (q (q (q (w 0x148c18b4aa585fe 0x2a9e550845c862f 0x2922554c8030e31 0x1cca524c52314c2) (w 0x26f42b54a619016 0x148c45f4aab88de 0x7144524aad915e 0xaf40ac8a42955f)) (q (w 0x2a161678a849563 0x2ace46484891195 0x255411d830914c5 0x103c1c0839f097a) (w 0x1a2452b86c50d86 0x16c42d7804f066e 0xa2c53e439f879e 0xe7e1cf81c5117e))) (q (q (w 0x1ae252bc81d0f95 0x1a92531c53505d6 0xf9c3204a7d94e6 0x8f405143e78c8e) (w 0x2ade25e89d4956b 0xd9428c847f1195 0x207c55cc6fb0d7e 0x2ae255dc6790f0a)) (q (w 0x207440187831042 0x7442d487d70fb6 0x2aec40987cd0b32 0x19e42c485c90516) (w 0x29bc16a82209573 0x1c6c057810300ee 0x56c40187f30e1a 0xe6c41887870f12))))))) (q (q (q (q (q (q (w 0x65c322841b0892 0x127c2ca85990c02 0x185c509470d84ba 0x232c322847f0a7e) (w 0x1bec1cd83650836 0x1c343e688130f0a 0x1a1c12e8ab90c36 0x18446a8701118a)) (q (w 0x172433188c9093e 0x233c2c4829713de 0x1a2c33288d10cc2 0x266a343c28b13be) (w 0x1a2425988cb0a6a 0x21ac0fd88db0d0e 0xbd417d849f05fe 0x234403082e705fa))) (q (q (w 0x232438088d51182 0x198c33289ef050a 0x2adc14b828b0cc2 0x16640e885aa8d0f) (w 0x1e2c3e387d30fbe 0x1c0446783970b12 0x11ba386c8c70b92 0x1c6e24983650a6a)) (q (w 0x1e1e23986570b4d 0x266e06584ef1355 0xca24d3c9a70205 0xbf41424a1384a6) (w 0x2a1417d82849573 0x13bc22e4abb92e6 0x218455fc0cb157b 0x2b0612e832b030a)))) (q (q (q (w 0x1eac40e879f135e 0x7ec4bf853508e2 0xa1417a82fb05fe 0x25cc22684891576) (w 0x23c455c88810cfa 0x2aee22286449573 0x2b0e083810913d1 0xa5c145867111ad)) (q (w 0x2b1e22283ac958b 0x25ac55c8ac51275 0xa5c343828b11ae 0x2b162588ac69573) (w 0x118c550caa10205 0x18424f833f158f 0x24ec2778ac51252 0x314011803112c6))) (q (q (w 0x5544d7866f0ce2 0x26140d888610502 0x22044fd8a8503f6 0x3dc07882f505f6) (w 0x2ae44a4828501f2 0x1a1c4b988f111ae 0x882343c2970516 0x16dc2dd825d0c6a)) (q (w 0x27ec0d882810052 0x7ec54280f901e2 0xa1417a897305f6 0x262c51b86be8c6b) (w 0x1a2c49d861b0912 0x19ec4d786710b76 0x25fc31a89490a6a 0xb9c17e82ff1102))))) (q (q (q (q (w 0x18d647888d7050a 0x26004800701f5 0x117a525ca4b0735 0x2ae60aa80cb1542) (w 0x1a8c564ca2b0f9d 0x2b3629f847e9597 0x1a1c31a85d70b6d 0xb9231ac2970516)) (q (w 0x8d43d38329030a 0x175c0e681f703f2 0x1a24343c04b0506 0x199446088cb0966) (w 0x18d414581cf0cbe 0x68c5308744959f 0x41c102833f03ea 0x49c09281dd08c6))) (q (q (w 0x204c39487410f42 0x1c7438b88030f8e 0x172424f81030e32 0x11fa0d1c15500c2) (w 0x10e41e887198a72 0x298625883ad085e 0x2b46078804b13f5 0x2b4e19f89c708bd)) (q (w 0x4da56ac0f113f5 0x32c26a8861030a 0x166432b845f08b6 0x1fcc40987a50f9a) (w 0xcfc0ee873f0e7a 0x24a403085cf093e 0xcc012802b14c2 0x24444b98281032e)))) (q (q (q (w 0x81430e8ac28e7f 0x7742d48127024a 0x1de439e87d90e56 0x1a9c40888191026) (w 0x2b1402886450c02 0x19e422283d3069e 0x14fc4bf83d10d16 0x12c423f85410a72)) (q (w 0x22040aa81a313de 0x25ac07b85890b86 0x8d40e580cb09de 0x2a144308223047e) (w 0x25c40db82ad05a2 0x2274487891112e6 0x24ec3378963135e 0x235c56880150ce2))) (q (q (w 0x1cf60b281028347 0x1b1a562c2671082 0xc8a56bc2ff0a82 0x204c38b8ac50506) (w 0x127c19f84630f42 0x2984277892900c2 0x37c011803110c2 0x2b440d1873f018a)) (q (w 0x19bc33889631276 0x23c446b8949135e 0xa2c56789731222 0x68e31a81b7052e) (w 0x1eac40e879f1581 0x1134244898b0e7f 0x19ec4d786711276 0x2b160fd8ac18a6a)))))) (q (q (q (q (q (w 0xbd4542888112fe 0x25cc11d82fd05fe 0x2b3e14b828b11ae 0x19bc0d9820d0645) (w 0x2407d80c10502 0x6cc0bf83248367 0x14d44bf41b38096 0x146419486c91372)) (q (w 0x1e8440987ad1316 0x13bc4b5845d0cfa 0x8fc11a81cb0196 0xb44542897d10c2) (w 0x113424481b305a6 0x23c44b984690aba 0x2b46338893a8367 0x117256cc1cf0366))) (q (q (w 0x2b6256dc98b136e 0xa2c47888d7159e 0x2b3e0d18635052e 0x13bc40e879f08b9) (w 0x11344c58a6f0f56 0x11a433188c91566 0xb5c46c8add9096 0x7ec33d853505aa)) (q (w 0xbfc17a886b11b6 0x7ea56fc8d505fa 0x236a570c2c505aa 0x2b8e28c85350d8e) (w 0x2b7433d89c311b5 0x73c0e689df15c6 0x1b1a571c8d515c2 0x8cc3784ae58a8e)))) (q (q (q (w 0x5441de808d0f26 0x1abc35986030c0a 0x1a9c28c852d0a66 0x1d4c40a8add0d4a) (w 0x1e843d188131006 0x113453784ef08ba 0x198c46788c91566 0x230c44484690cc2)) (q (w 0x1a2c33d884b11a6 0xb1c46c8ae511b6 0x83c0fd829b0552 0x2b8c435817f0652) (w 0x2b8456f82ad036e 0xa2c025866511aa 0x1ace38f8102811b 0xca40c2865f05c9))) (q (q (w 0x7dc0fc82350476 0x7ea046c665011a 0x13d408d46f184ba 0xcac108812d026e) (w 0x12c0e6411b830a 0x1d4e12e832a8423 0x19ec4ef8add030a 0x21ac46d81fb0a6a)) (q (w 0x235417e82ff05ea 0x2a9e55381028f47 0x2acc277844d14de 0x17433189df1192) (w 0x6140c3884b1062 0x1e9c3d1832502a6 0x11a41458665011a 0x2b8e52c845e811b))))) (q (q (q (q (w 0x13bc53fca7f0d49 0x2b9e33288c095cb 0xa2c0d18acf011a 0x61419541a38c6a) (w 0x103c2a083868c6b 0x12c11f81cb0d92 0x25fc0fd82ff050a 0xb3c161866512e6)) (q (w 0x232a567c337052e 0x2341424ae995ae 0x235c46d82ff15d2 0xa5c1458acf15d3) (w 0xa2c5744acf8346 0x16c43624ae9852e 0xa140258235039a 0x19944bf82ff0646))) (q (q (w 0x68c14b81cf15d2 0x2a7408145b1959e 0x27ea567c399153b 0x13bc43080d901be) (w 0x2182574c0c508c6 0x61422f8aeb8196 0x8342cc832b0cae 0x7ec5428281032e)) (q (w 0x2bb64b982f505f6 0x72c0ee8a85150d 0x2ba45768285036e 0x1fcc3a087d30f4a) (w 0xe5c3c587890f8e 0x24ec2e7833f093e 0x26bc337867112c6 0x134332897306ba)))) (q (q (q (w 0x19c428a45cf80c2 0xb4c168847b0afa 0x1d0602681cd0f4e 0x46c3c4c5150af9) (w 0x27b433881fb150a 0xbd417d80f108f6 0x25cc3a0828505fa 0x15f406f85148237)) (q (w 0x30423d89ed13f6 0x46c19b804d13e2 0xefc1e4840f0812 0x73c2e78383070a) (w 0xe240268665066e 0xe1654b83968237 0x46e14b828b0235 0x1f3c2d581d10b2d))) (q (q (w 0x205440988030fb2 0x14562e185891022 0x143578105027d 0x1cb43ec86e90b4e) (w 0x1f343a488130ff6 0x6e40dd859703ea 0x170c2c4867903a2 0x187430f89e88b9f)) (q (w 0x7d404880ac8dd3 0x1ef43ce874d0856 0xef43c687931016 0xd1437486bf0a6e) (w 0x1c2c3e588210b2a 0x1f5c3ed881d1006 0x1a9c15985cf0b56 0x17426485150d42)))))))) (q (q (q (q (q (q (q (w 0x180430b884107a2 0x9742228221016a 0x8c0aa84ef0b86 0x261414088610052) (w 0x19e42c480150362 0xdd44b589fb0146 0x2b044a4837901e2 0x19c434589631276)) (q (w 0x2a140fe89af0cde 0xbd417d888103f6 0x157414282e705fa 0x25cc4b8833706ba) (w 0x24a4026889d121e 0x10ae14b86650236 0x1a2c35386011575 0x145415687a68a2b))) (q (q (w 0xc822e7c23f046a 0x13bc430818505a2 0x203c338893b0b9e 0x8d42d587d7103a) (w 0x19e42c485c305f6 0x19940e7896b039a 0x11ca2e7c1b7052e 0x122417a81fb0e7e)) (q (w 0x25cc54281b3089a 0xde44a48ad10cf6 0xed2385c35d0396 0x19bc4b1472d888a) (w 0xd740e7870b0b9e 0x199408d8929009a 0x68c2d8842b052e 0x1c3208dc297135e)))) (q (q (q (w 0x198433188c9093e 0x231c030829711ae 0x234433c8ab70516 0x235c0d185b106ba) (w 0x10ae14b828b0236 0x16c617d8adf0f45 0x173e25985d70d11 0x1c2e14285b11196)) (q (w 0x16bc46584b30d11 0x46c46b81a3011a 0x1c2c21582970516 0xa2c08d88d70856) (w 0x26641cb408d852e 0x23457388f08237 0x16a2046c28b052e 0x26dc23941a3836e))) (q (q (w 0xd9424289ab0857 0x2b822d7c44d0cfa 0x1c2e194832b05f6 0x94c0fd8ae114a9) (w 0x614386c70b04ba 0x1d0616787528e7f 0x11843a4ca730d4d 0x1d4e40187ce8e9b)) (q (w 0x16523c5c7c70fa5 0x42409247a393fa 0x1f5e3f987dc8f9b 0x16123eec5430b09) (w 0x2902408c4330a7e 0x41c082808f0122 0x26660ab813f0282 0x26ae0fd825b0e15))))) (q (q (q (q (w 0x1f2c22d869d0b39 0x1fcc3e849f18f3e 0x1fce26a84668fa3 0xc94195825b05ed) (w 0x2a5e04d824494ab 0xcac17a82fb0de1 0x72c14246f1864a 0x200651588009577)) (q (w 0x1b34515c6850d4a 0x265c3fe4ac18d16 0xd94342846f15bf 0x26d43424ae78922) (w 0x1a1456f8470936b 0x2ba6243844d15bf 0xaaa576c2f503f5 0xbfc1424aef821e))) (q (q (w 0x1b344da898895e3 0x9414049b58ce6 0x282422e4af38046 0x171c4914a098d0a) (w 0x1b3449e4af58ba2 0x166452b87aa95ef 0x16241b2833f08e6 0x27e611b89f88f57)) (q (w 0x2ba252bc0450b6d 0xbe45094ae98cee 0x2bee31386c295f3 0x2b0a379c6f30009) (w 0x55c092812700f6 0x24456182bf15fb 0x1cbc0a0813f0126 0x16da048c1570e52)))) (q (q (q (w 0x200434247298ba6 0x200617d8a128e5f 0x284e4008a850de1 0xa1431786270399) (w 0xc3c5004aff8d8a 0x2c0627786a49403 0x2c0e34586d114f9 0x1b14582c23f0509)) (q (w 0x16a2584c30f160f 0x286c55e4b0b8b12 0x2bea50dc44d090e 0x19dc50d4b0d8a76) (w 0x1dde3bc87769437 0x16aa587c4490175 0x2c4e1b28b118b12 0x14d45318a3708e1))) (q (q (w 0x298e33d868b0da2 0x1a92589c67d1625 0xc8a58ac68b0da2 0x2a141914b17848e) (w 0xa5c33288f09633 0x2b6617d8ad89637 0x200c30087cf0b2d 0x145422288150c8a)) (q (w 0x16242778a790be6 0x19bc33889631276 0xa140e5823f12d6 0x25f44308a8505f6) (w 0x76c0eb866512e6 0xb3c16882d3055a 0x23412382971636 0x6cc1424515839e)))))) (q (q (q (q (q (w 0xbec56288808367 0x25cc0d982fd05ea 0x165a0d9c1cf15a2 0x25ac33c8589141a) (w 0x25cc530835d06f2 0x1e2c38e47cf9222 0x127c19f81030b3a 0x88430087cf1252)) (q (w 0x32c0aa80310052 0x26140d888610502 0x19c457989631276 0x3c444080130cde) (w 0x6cc4a480f901ee 0xbec0fd8911048e 0x19944b98b1705ea 0x76c0eb81d90a2a))) (q (q (w 0x2c6c14b808d03aa 0x1b242a089488363 0xc8c542823f15b2 0x25cc4bf82ff15e2) (w 0x91c58d81b10cca 0x24a20d8c297011a 0x1e2c2cc41b38926 0x2ae408186570e3a)) (q (w 0xbdc19441d582aa 0x12144c5451582fe 0x1e2e40187da8e3b 0x2af20d8c2910361) (w 0x7ea3e7c487089a 0x1f6e16b82c71002 0x200e16b82c703f5 0xb92488c0d51579)))) (q (q (q (w 0x2b6a0fcc1f703f2 0x1de43984a0d889a 0xa2c14b88d68e63 0x231c4cd89de94c3) (w 0x1c5c40987a1156e 0x6144258a6f0206 0x230404681d902a6 0x1e8624481b10522)) (q (w 0x23412385b10651 0x6c453082911182 0x298433188c90f42 0x127c0ea45b18362) (w 0x2adc0eac8c70e02 0x614435884b14de 0x76c0eb81d902fe 0x230433188c9011a))) (q (q (w 0x1e860d888cf0522 0x29bc43585eb03a9 0xca438582fd1096 0x198434488cf0f42) (w 0x23242d888cb0966 0x7640eb81db0cc6 0xa4404688c1048e 0xa2c0d88a6111aa)) (q (w 0x6c633b89f6811b 0x7560fd830b0d8d 0x75e495833f12c9 0x2820ecc5351311) (w 0x12455a40a1882e 0x76e2ff86328093 0xe0a185c337070d 0xcdc1c04383866e))))) (q (q (q (q (w 0xd6e19a835a8703 0x18621acc33506b1 0x17fc50b43878bfa 0x182e2fa860a8b63) (w 0x6f2304c5f50c11 0x64c13641918322 0x9b6197834a837b 0xdca1a5c33106dd)) (q (w 0xcc41b8436f8662 0x67e0c7819e86e3 0xd221b9c5f70c49 0x17dc3114349865e) (w 0x6860c781a08c33 0x2c4a311c0671429 0x19cc56046258b82 0x76633d81d88c67))) (q (q (w 0xc5a3d0c2591449 0x5f452a43178906 0x27de2748ab09337 0x1ba250ac67d15cd) (w 0x199456e46e98bee 0x26ae0c089aa942f 0x123d5c67d0f55 0x1b9c00246ef8dde)) (q (w 0x1637680048dcf 0x2fa00fc6f7003d 0x1d140fa40bf8e22 0x1bde3a381f48ddb) (w 0x8ca0fac74b03e9 0x1d5c0de42338ea2 0x1d163ac81bc8e23 0xef20dec75b0379)))) (q (q (q (w 0x1e3c1de47478f1a 0x1d463c983bc8e97 0x101a1dec7950779 0x1e6c20347578f32) (w 0x101e3cb84068eb3 0x132a3adc7b70995 0x1eec265478d8f72 0x1e3e3fb865c8997)) (q (w 0x8ca32ec7f90cb9 0x20743ad4233903a 0x7e409801e8eb7 0x1e3a3c6c8130f19) (w 0x1f1c3ab478f9026 0x1cae3bc872a8eaf 0x2fa387c7790e1d 0x202c37640bf8ef2))) (q (q (w 0x1d1e40587468ddb 0x1bda373c80d0dcd 0x20343a546f7901a 0x1c4e3fd87128e97) (w 0x1dfa39ac7fb0e69 0x1fec38847798ff6 0x1cde3f687368e23 0x7d2002c7ed0009)) (q (w 0x1ef437741f58fda 0x1d463de87508ddf 0x1db2392c7750e49 0x1dd43b3476d8eea) (w 0xf1e1e380128ecf 0x4a19ac3350025 0x24340094775911a 0xcb619680128eff))))))) (q (q (q (q (q (q (w 0x4a19bc3370025 0xf3400943c18782 0x1e4e4548012879b 0x4a3cac9070025) (w 0x23f4009479791f2 0x1e6e46f80128f33 0x4a3dbc9150025 0x240400947b99232)) (q (w 0x1ef648480128f77 0x4a3e3c9030025 0x20d400947ed918a 0x4e42780128fef) (w 0xf42008c01107a1 0x3c1e8400b8016 0xc5e36b8316801f 0x277a1e8c5c51429))) (q (q (w 0x17043d547f9942e 0x17442e689208f57 0x3c00889fa8ff7 0x6d2405c9730016) (w 0x177c31181e9041a 0x17bc1d94623838e 0xd94468480d888a 0x189c3204813918e)) (q (w 0xd9c375481d8bb6 0x20d6238846f08aa 0x213e4b3833f1259 0x223643d85cb10e5) (w 0x22a636d86d51301 0x231633b84871315 0x237e15a82b91095 0x233a47cc4330af9)))) (q (q (q (w 0x27e247ec8c70b96 0x7ac0f482850612 0x16d2480c1c50bb6 0x2bb2481c627038a) (w 0xcac192825104b6 0x242617d8328920f 0x241e483880304a2 0x1a82486c49b1275)) (q (w 0x264c4ce85970ca2 0x114422782dc922b 0x2466065846285bb 0x285627280cb13fd) (w 0x2a2250bca690735 0x264c231845b018a 0x6ec5204a259392 0x9440fd41b98372))) (q (q (w 0xb9c19041bb84b6 0x283e28e8a0e84b7 0x159a520c0d90f31 0x1464361451f8a3e) (w 0x152c5274a558c36 0x29a640d8566949f 0x116a544c0f71101 0x14742b34ab189ae)) (q (w 0xbfc4424ab589ae 0x135c28f4ab985fa 0x26b44c8845c8a3f 0x159c3e087bf1392) (w 0x2b062a4880a9323 0x1b1a562c58d0fe9 0x443cd4ad1860a 0x1ae256cc00b001e))))) (q (q (q (q (w 0x3dc4364adb85da 0x2b9e07c87b895bb 0x15b2576c9ad0e29 0x1a8c4ba4b1389c6) (w 0xb0258bc5f50bf6 0x1a3c3524b1b8ed2 0x2b5258ec2b30d1f 0x8a435b4ad581f2)) (q (w 0xcbc22d4225844a 0x186c3224b1f8666 0x1f8c3054b218d6e 0x1e72591c5f50e8e) (w 0x11fa216c42d0e8e 0x1bcc3be479d86f2 0xd26197801d0692 0x1b1a54bc30d152d))) (q (q (w 0x17e42cb4b258622 0xa8c3888a6a964f 0x1c4617f86c68547 0x29ae07c80f10f6d) (w 0x1c1214fc29f0f1d 0x1a3a594c603068a 0x1f44402468f855e 0x100e20185a6900b)) (q (w 0xb444314b2b87fa 0x189c3234b2d85a6 0x2cc62c48594965f 0x1ad2599c2ff0645) (w 0xd2259ac5fb0bee 0x189c364434988b2 0x2ce6338893c966f 0x7bc179810b027d)))) (q (q (q (w 0xbce1bc85b283df 0x2c4259dc447075d 0x1841cc4b118cea 0x15ac1fc86b4967b) (w 0x17d45934b3f8a4e 0x2d060198334964f 0x2ce25a1c4290735 0x23bc56c4b398cd6)) (q (w 0x1b7c36c88f295b3 0x17d42fc8594968b 0x2d2631686c2968f 0x1062523c61b148d) (w 0x27421b862906fa 0x4419b44198aa2 0xf541ec898e9697 0x1d443f28608969b))) (q (q (w 0x2d3e3f886188fcb 0x16d25a8c41b0765 0xc8a5a9c62b0396 0x28ec1cd4b5585f6) (w 0x29425acc56b16af 0xd341d64a518c36 0x2d7650086c696b7 0x1aee35e864b0d75)) (q (w 0xbe436346bd935a 0x2d8632886a696bf 0x2d8e12e82f90d89 0x16525b2c343072d) (w 0x180c1ea86a11592 0x1e76256879c96cf 0xab45b4c2e70645 0x17641bc83b296d7)))))) (q (q (q (q (q (w 0x10c421d880a96db 0x2dc6534898896df 0x2dce441852b1301 0x290a5bac339072d) (w 0x14ac3678b778d16 0xc4e18986c696f3 0x14743c84b7b9516 0x32c4c84b7d8a4e)) (q (w 0x113c5584b7f89ca 0x1af635e87be9563 0x159a51dca3b0ac9 0xb441914b8189c6) (w 0x97412981fa9707 0x2d5e5ab8562970b 0x2e1e51282ad1521 0x38e07180e50025))) (q (q (w 0xcaa072c9930b29 0xdec5a54b8984ce 0x8641c34b4b86ea 0x2e3612a80b69717) (w 0x38a5c7c34f0769 0x9c1d540dd81ba 0xd6c1d540e38766 0x159c4e5845c8767)) (q (w 0x2e4e4d686b69723 0xeb25cac7c50acd 0x2e5e035834f087a 0x1f825ccc61b1615) (w 0x206c35a4b9b8e3e 0x1a2c35a4b9d8ace 0x2e863168a66973f 0x95612a809b016d)))) (q (q (q (w 0x2d0a5d1c30d1575 0x180c2ca4b4380be 0x1294494433d867a 0x2cac2b54ba5894e) (w 0xd2e01e834a9657 0x27243018345131d 0xfd42d3498f933a 0x2cae5958ba787f2)) (q (w 0x2da5d4c7e906e5 0xa125d5c0b90042 0x152423f4bad837e 0x2ec6103819e975f) (w 0x240a5d9c1ab03d9 0x33c23149038bb6 0x194c5154bb5868e 0x281c3424a2b8c9a))) (q (q (w 0x159c52187c30c96 0x16cc1cf85b4976f 0x10441c1439f8d5a 0x11f41c045ad8b5a) (w 0x144a5dcc04d081e 0x2a92289c5170786 0x1f1440345178c4e 0x15aa5dec5671777)) (q (w 0x1b925dfc1710852 0x11c05146e58932 0x103c1854047882a 0x121c2268a08882b) (w 0x2f062e286849413 0x22d23edc7db0de1 0x205c5184bc38bae 0x27243ff8a030d0a))))) (q (q (q (q (w 0x194432b874c9463 0x1f4c50184608e9b 0x1d3435385950ca6 0x2f1624e868488c3) (w 0xca25b1c62716c5 0xcfc1cb4bc785fe 0x10e0218a569793 0x11ba52bc60f0c91)) (q (w 0x267c2b44bcb86ca 0x159c4de8470933f 0x2f3e4cb8470979b 0x2f46578804b15fd) (w 0x27de295868b13ed 0x26243458a3f103d 0x1aaa51fc4e9057a 0x2eec3424bd38c2a))) (q (q (w 0x2f5e33d8bcc97ab 0x1e4e0208af30f25 0x2f663a082f90649 0x1a125edcbd50dc9) (w 0x267450386a10c96 0x22d25eec7c10f86 0x9b25efc8ab0b8a 0x158a5f0c6e30ef6)) (q (w 0x14945f1c6851776 0x265c38e4be58cee 0x18241db86188e3b 0x117c13b859897cf) (w 0x16cc1e785b484ef 0x27244c98276879f 0x2ef65de868484ef 0x2e025f4c67b1311)))) (q (q (q (w 0x9045824b818936 0x2fae33e898a960b 0xa5445186651175 0x10405a4bed850e) (w 0x11e40c5804701f6 0xbfc5e84bef8292 0x62a5e8cbed114a 0x106c3224bf1816a)) (q (w 0xcfc48c4bf38c02 0xa3c33888a29233 0x2fde0e58af097eb 0x2fe617f84790d8d) (w 0x29925fdc6631159 0x22b20ddc2c50376 0x22f2162c4e317ea 0x19ac4514bf58cbe))) (q (q (w 0xb842b34bfd851e 0x20940af8b9485c3 0xb9c17e898910d2 0xc84133882e972b) (w 0x159c5ffc15302e2 0xb145ca88250f8a 0x19cc3698bfd117a 0x22945e888bf094e)) (q (w 0x2e545ff4c0197da 0x1b4c5fe88bd058a 0x22fc45d84a70ce6 0x2ffe5f688a517a2) (w 0x108430485bf0c31 0x19c44564421884e 0x22ca213c591142a 0x20bc21084270cde))))))))) (q (q (q (q (q (q (q (q (w 0xa3c45184a704ce 0x17145f34421845e 0x62c22388ab0b96 0x47421083210c86) (w 0xbc416085bd0272 0x1fa43b487e30d0a 0x1bdc3768a070ede 0x1804104829d0f86)) (q (w 0x2ffc4d08a430ace 0x262435a822f0c36 0x1a2c1628b951802 0x22dc4438bfd117a) (w 0xa3c5f688a50aba 0x22fc3698673094e 0x290a210c8bb17a2 0x212434582c502d2))) (q (q (w 0xab416982d1117a 0x129c36988a30842 0x2fb445288bb051e 0x228a162cbd1117e) (w 0x4f2210c2c50cca 0xf7c08589e9080a 0x11742318451089e 0x27243e48731114e)) (q (w 0x7d439185670f82 0x1a2c52189a10412 0x40a0fac887116e 0x7d45fd442780be) (w 0x8bc37b876f05e2 0x22dc4438b9d1312 0x1efc4d682c517da 0xaf44d082090ace)))) (q (q (q (w 0x1a2c52182750562 0x7d62108bd1117e 0x7d4326845d17f5 0xb14521842104ea) (w 0x1a2c2b387c11392 0xb145fa8bd1117e 0xb142718bf483eb 0x1c8e1038b228843)) (q (w 0xb140fa842117f5 0x108633184be83eb 0x27042d347698d12 0x1cd43c84b2388de) (w 0x1f7c3d9846e972b 0x7d43678bf497cf 0x7d61628bd1117e 0xb16162849b17f5))) (q (q (w 0x266a5e8c67b1419 0x20bc0b488490376 0x7d40af886902e2 0x2fb445288b9058a) (w 0x1b2411c8ae08377 0x29940bc8305064a 0xb165f688a483eb 0x2ab429580f710d1)) (q (w 0x94c191499b917e 0x285c07f89fe955b 0x22fc295886897db 0x266a5fdc2ff05fa) (w 0x6ec28c8bfb0d8e 0xc7459041bb858a 0x2db40e64b2185ce 0xa1407887930f4e))))) (q (q (q (q (w 0x111425880f91642 0x246435088ab0c02 0x1ff44e4899d135a 0x128433788b30ffe) (w 0x1bc40c2884909de 0x1b3433888ad1172 0x2b5c45f868b0ce6 0x199445d81bb1162)) (q (w 0x1c23c9c66b117a 0xde45b680f901c6 0x22ac45a84450962 0x1a142de85cb0b7e) (w 0x22fc36686730f26 0x22f433788b315ae 0x19c445684a10cd6 0x199445d86f1030e))) (q (q (w 0x1c60dd88b11172 0x146429a8711117d 0x1c44578677141a 0x212443484ef0196) (w 0x22e4378818502fe 0x19ac45e81bb1162 0x22ec33888ad0942 0x2a9445f40718cca)) (q (w 0x72c45a85bf0c66 0xbec58284ef050a 0xab41688a851092 0x22b445e84a100e2) (w 0x19c433588bb1166 0x1c645c86650cde 0x72e0dd8ab71161 0x1e1e4cb8a0b0f0d)))) (q (q (q (w 0x40a3c9c165084d 0x20bc424805f0196 0x22c40a98187030a 0x14d438e482f8376) (w 0x5fc41788690e2a 0x20be33d81bb1162 0x732590c5351419 0x2adc4554b6d846a)) (q (w 0x2ff6222864897f7 0x4fa5ffc04d08fd 0x2f0c3204c018242 0x41c30d86010dd2) (w 0x1afc35383e30212 0x205c5c28127024a 0x1e7c501872b135a 0x13bc15e89190f52))) (q (q (w 0x229c44388b902aa 0x229e24f868b01a2 0x22b4453873f1091 0x22ec0dd88b10cc6) (w 0xbfc45f82e7051e 0x7ec0fe82fd10d2 0x228c17d88b905ea 0x6ec4588bfb00e2)) (q (w 0x1c4451828f1176 0x228c14788bb14f6 0xa3c45d8bf500e2 0x1e2239fc0711146) (w 0xf244088433030a 0x72c2eb8383077e 0x1a2432f847f01f2 0x146429a88af0966)))))) (q (q (q (q (q (w 0x6ec45886630e7e 0xbfc45f828f1176 0x1c445182fd10d2 0x1cfe3d1845e8397) (w 0x19e445785cf1169 0xbfc45f81cb0cf6 0xa3c45d81bb1162 0xa120e5c0711146)) (q (w 0x6ec45886890d0e 0x1c4451828f1176 0x11ca2e7c6950396 0x19f41b282770f5a) (w 0x22cc45a833f0b12 0x12042de85e10bae 0x22bc22684bd1156 0x22c433188ad0966))) (q (q (w 0x228c14788bb0376 0x2840a8427780e2 0x14d415485b310d2 0x99c0e6835d0a32) (w 0x2004239898b170a 0x20bc4cb83250652 0x117c45f879f0cf6 0x22cc025833f15fe)) (q (w 0x22e413b8661050a 0x22ac24081cb01a2 0x12cc457844d097a 0x6ec4588663115a) (w 0x1c4451828f1176 0x1134215845e8143 0x28605085ce8377 0x2fd20e5c187120d)))) (q (q (q (w 0x228c14788bb0142 0x2462038c2c500e2 0xcfc23140a1893e 0x2f3213bc497039b) (w 0xb1626c851b08a6 0x12c4215c4450b09 0x178602881028b9f 0x1a1e36185eb0b59)) (q (w 0x1e262f885dd0705 0x200606584e508c5 0x20be22284b10af9 0x229e070835308cd) (w 0x22be31685450d91 0x38a483c2d90d55 0x1b2248cc379088a 0xeca2aac62d0aaa))) (q (q (w 0x10d42c243b381c6 0x200624d88008b0b 0x29ee36e81630acd 0xca257fca9b072d) (w 0x10fc2c34bc385ce 0x175c313839e97eb 0x2fee0af8566873f 0x1ca61bf81c70e51)) (q (w 0x160a601c5410b9d 0x98c3244c058a8e 0x302629c84d2980f 0x191a605c5ed0d11) (w 0x65c2cf4c0d8862 0x17ce0e785f2981f 0x7a2608c5250acd 0x18442cf4c13838a))))) (q (q (q (q (w 0x305e1168372982b 0x1562138c2710f1d 0x16f43444c198786 0x44e08982aa9837) (w 0x30762ef806d03d1 0x307e4a1867d12b9 0xeac07183eb06b5 0xefc2198ba086b7)) (q (w 0x275e12689d69743 0xed420880450615 0x74c1cb40458756 0x26820e9c62506ca) (w 0x308636784e30d16 0x2132611c6cf1701 0x8b40c842df85be 0x2e72612c5a70b56))) (q (q (w 0x2a42613c4e30d16 0x13cc6044c2989c6 0x30ae50086c49813 0x30b636f848d0acd) (w 0x86015802103c5 0xae017802303c5 0x28b634582bd1459 0x30be21481610ad5)) (q (w 0x262a618c5d51399 0x11343d54c338f66 0xd945f386248f57 0x30d60e2828497cf) (w 0x30de2dc835d08dd 0x159a61cc2fb1759 0x17944434c3b8a56 0xa5c4434c3d852e)))) (q (q (q (w 0xcfc44785ef187f 0x264c61e88970b32 0x63c25086850ffe 0x1b3433985bd032a) (w 0x19c44484c3d913a 0x227261ec665187a 0x31064438665052e 0x1662621c1c30ee9)) (q (w 0xa5444e4c45867e 0x78458c4c478cca 0xbfc5788c41037e 0x30f44508c471116) (w 0x19ac44f41e19136 0x8c0f441e183c2 0x9fc0f44b198356 0xa0c58c87750082))) (q (q (w 0x222a58cc0c103c2 0x8c0f6829504c6 0xa1402587750356 0x199444e80c11632) (w 0x1440f641e183c2 0x70c06180fa8eeb 0xa140618c429633 0x6940fd82f50556)) (q (w 0x226c54282810356 0x30e4623888b03c2 0x11c20f0cc471116 0x2744238489b8a32) (w 0x22740f08c3e93a3 0x148c35a41e18cca 0x138c52d4c3d8d16 0x2e1c3ff8bc494b7))))))) (q (q (q (q (q (q (w 0x29e25c3c33f0b96 0x2be45424c3f8c4e 0x288257ccbd90e82 0x10441c04bd985fe) (w 0xa1c4444c418b6a 0x31044e64c4383c2 0x3126147889c988f 0x78444488910cc6)) (q (w 0x31360af8c109897 0x2222606c62d1819 0x221c627c1e10516 0x314e0d381ec98a3) (w 0x22740f0828f1111 0x22840ec886698ab 0x219e17382ff05fa 0x166a62bc1af0b3d))) (q (q (w 0x1fd43e8827b0d36 0x1ea43cf87a50dfe 0x6540c7819308be 0x226234dc1e11112) (w 0x1b1c0e2851917d6 0x1a5c450886715e2 0x265c4d687f50d16 0x313c44381950326)) (q (w 0x222c625844d0912 0x1a5e0f08889056a 0x9ea433c4bd0d11 0x1ea43cf86ff0d2e) (w 0x219c44a84e308ba 0x17b434d833f111e 0x198444b8c4f110e 0x344226818f0326)))) (q (q (q (w 0x312c24481e11112 0x1a5e0f088891892 0x1a5c44f865f18a9 0x1a6e31788028d2f) (w 0x219e22284b70b0d 0x2262443c04d0701 0x19ec450867d073e 0x1a5e34b8677113a)) (q (w 0x19240a9841b13fd 0xab4300869f0656 0x1bfc3e8827b0b36 0x34413b87a90f4a) (w 0x225444784e3067e 0x12cc25a889f112e 0x197c44886610902 0x98c2f686630d12))) (q (q (w 0x22240ca818f0326 0x222c34b889303c2 0x1aaa0c7cc511886 0x10340ed419389aa) (w 0x166e3208649032b 0x784444818f1891 0x78616c850c831f 0x2c42023c14f008d)) (q (w 0x13ac4c7414f8b7e 0x1a5e36789f68a1b 0x2efa444c4a51685 0xf2c5d0488b894a) (w 0x22463678c3c911f 0x188a3d5c4850f55 0xf5c5b34623800e 0x225633b8a089127))))) (q (q (q (q (w 0x1e1a44bc6771419 0x5a450a47878cfa 0x22763678a3e9133 0x2dfa44fc67b13a1) (w 0x12745c348a182d2 0x27462b98bee931f 0x1c20ddc4930375 0x1b3c51649f78526)) (q (w 0x224633d88909413 0x2ca2311c0670c45 0x121c44b4a1589d6 0x226624d8898912f) (w 0x2282516c4eb1699 0x1b645db48a18936 0x2c4636c83d0947f 0x2ca62e385cd12b9))) (q (q (w 0x2d0e45d806713f5 0x135e26b84e10779 0x117a57acaf517bd 0x29542364b4d84e2) (w 0x1f643d683650b4e 0x2d9e0c78be094ab 0x2dfe30a825f0c91 0x11ca529c61b14a5)) (q (w 0x19f41b2849308aa 0x160c22284c2970f 0x179c0f244c38b02 0x19dc33e896a9743) (w 0x2efe1b285a6976f 0x12dc2be4bdf8b12 0xdc0c84be1888a 0x30f62e688be97df)))) (q (q (q (w 0x2eee3428bbb0ad9 0x310e33e836508e5 0x2d9c1de84db08b5 0x116a624c18f0de6) (w 0x26744e484eb0ebe 0x312e2148bba8ebf 0x313e29585251299 0x313c43b85231109)) (q (w 0x26f64de846e90ef 0x182a56fc48d15bd 0x195c2cc8595040e 0x10fc2828582840f) (w 0x313e0e28af08c17 0x1c62628c2b70d49 0x14b435a471986f2 0x14d444f4c558d22))) (q (q (w 0x316e297847098b3 0x27a23c0c78106e1 0x31760c7852d0a66 0x317e22084350015) (w 0xf5e2b583d70acd 0x2b0a4ccc18f1331 0x63c0484ac3831e 0x2bf60c78afc8123)) (q (w 0x6e2374c18f0dd1 0x63c37141b9831e 0x160c780048dc7 0xb72373c18f0dcd) (w 0x63c37942dd831e 0x1bae0c786ea8de7 0x2842377c18f0ddd 0x63c3a74a11831e)))))) (q (q (q (q (q (w 0x1bb60c786ec8e9f 0x20d237bc18f0ded 0x63c4f44835831e 0xa8e0c782a293d3) (w 0x19220c7c18f0691 0x17b403843498836 0x1566266855898c3 0x926216824913d1)) (q (w 0x17560e285d50b69 0x18e03186e30e05 0x1c0e309843b0c7d 0x18d2631c6f30779) (w 0x163c3a6463595c2 0xc9a2c7c65904f6 0x51409b474d8302 0x1a6c3624145826a))) (q (q (w 0x7ac01281e48d37 0x319e530807098cb 0x31a6254849f1275 0x31ae339867512dd) (w 0x262a1c2c3850b29 0xdfc2db4c6d8912 0x280436541c7838e 0x31be19d8c6286ff)) (q (w 0xeb253dc4e314f5 0x14d42384c718046 0x174c2da4c738cf6 0x1e443bc837098eb) (w 0x31de14b88b886e3 0xa3c46a4c7984c6 0x199414588d498f7 0x25cc13188b99172)))) (q (q (q (w 0x8441424c7998f2 0x31f60c385868423 0x1a823c0c6f30f01 0x2d3a63fc68b0d9a) (w 0x19ac4bb4b4f8e9e 0x3206046807092ef 0x320e63c829511dd 0x321610182090b2d)) (q (w 0x23bc143866511a9 0x31e6641897318f2 0x320e27184830acd 0x1902643c68b0d45) (w 0x322663c85fd0bfe 0x7b2645c9971885 0x1bbc39d4c8d832e 0x217a647cc250e77))) (q (q (w 0x54c0b4832b05a2 0x17b445c4c9198f2 0xcfc0dd48b99912 0x322629185628377) (w 0x29ce3508a7314d9 0x1fce06283390fe5 0x324e45c828f12e5 0x217c0c082d10655)) (q (w 0x1b646488bbb09d2 0xf2c1e289550896 0x249c254841b18f2 0x2a921e2c8b912e6) (w 0xf144bb43cb8bfe 0x19042f78c76878b 0x25cc63c85fd0bfe 0x324c46a485f9172))))) (q (q (q (q (w 0x19042de885f078a 0x25ec45c89730ce6 0x17f42ff86450796 0x32021e2c8ef18f2) (w 0x24e419f89610bca 0x201c52e839b0ce2 0x19cc4bb86cd0d0a 0x19042de83cb12f6)) (q (w 0x22e44b984a90836 0x249c224883f00be 0x17f42ff8645088a 0x23bc1e28c7b18f2) (w 0x263a1e2c8b912e6 0x148c58843cb89c6 0x16640288c8c8bfb 0x2ec42ca45ff8736))) (q (q (w 0x187435a483f8b32 0x1bb43f1485f8a4e 0x25cc14a83c491ab 0x13842b643c59172) (w 0x22e617e832889c3 0x167a3afc44d0ebd 0x19121cec3a3073a 0x8bc2d443a38892)) (q (w 0xcfc4e3422b8456 0x151e2a38b2491df 0x249e379836d08e5 0x17ec0f987450fe9) (w 0x2fac1b584028e8b 0x1437587450f22 0x165058997089a 0xec41d784450981)))) (q (q (q (w 0x100e2fc87448763 0xb7a3a2c6050d45 0x1b345cf42df85a6 0x13d42828ad88feb) (w 0x255614b80709273 0x25860bc818510f1 0xb440c282ff0649 0x21644a7896712e7)) (q (w 0x25ee388886492ef 0x21ac466854711b5 0x6f637781bc8a8f 0x14cc345875f0779) (w 0x178c32449c78a5a 0xd7c6314b118c1a 0x19ac4794bb18682 0x31e63668ae898ef))) (q (q (w 0x1bc256dc69315b5 0xbf419246f1878a 0x1f6e1e287da98f7 0x1b5636a86cd11e5) (w 0x1a4e349829d0d71 0x32462e986270b65 0x2802615c3c51855 0x136c3c84a01878a)) (q (w 0x19ac46d4c9389d6 0x1b645744c959302 0xcec1b38bb0992f 0x32661ef86089763) (w 0x230263ac62718e9 0x1e0264dc8db0e22 0x233a5d8c01d1762 0xf1417c4c9d8cce)))))))) (q (q (q (q (q (q (q (w 0x7ee1e281fa85f3 0x299217bc3c505ed 0xf1453c4a65878a 0xb361e282cc94f3) (w 0x2a12545c3c51515 0xf145704a85878a 0x299e1e28a6695c3 0x26aa385c3c50e15)) (q (w 0xf1450949ab878a 0x27e61e289f89427 0x200a28ac3c50a29 0xf141654803878a) (w 0x7561e281d48597 0x2a480c3c51201 0xf14007400b878a 0x461e28010801f))) (q (q (w 0x2dea5afc3c516bd 0xf145c24b7b878a 0x2be61e28af8970b 0x1c325b1c3c516c5) (w 0xf145a5470d878a 0x2d761e28b5c9697 0x72a0fac3c503e9 0xf144eb41cb878a)) (q (w 0x317e1e28c5e93af 0x18d261fc3c5187d 0xf141bf4635878a 0x28ce1e28a3286ff) (w 0x25521e2c3c50d35 0x1c444ad469b839e 0x328600587ec993f 0x239a651c71111b5)))) (q (q (q (w 0x1a645624c9f993e 0x2c6e3768b1a958b 0x1eda1bfcb0506fd 0x249c1de4ca58022) (w 0x116c58f80c7068a 0x19dc2268bb508ba 0x1c445a24bb5890e 0x329e24386770d0a)) (q (w 0x2bec654c71111d5 0x32b62ef83aa9957 0x27244cb8bb51955 0x146465387ff0ffa) (w 0x25ba653c51b0a42 0x7144e48997176a 0x1a1414287ff0ffa 0x21dc47a86d905fa))) (q (q (w 0x19dc2348ca71302 0x146c2908955090e 0x2cde55c8b36976b 0x21b455783110509) (w 0x22e259bcca9166e 0x32a60bf8ca784c6 0x211c4b082d113b5 0x27d45ae4caf9952)) (q (w 0x32bc436884d16f6 0x2bc25bdc0c50196 0x1b2430d85a9036e 0x6dc5cc4ab99572) (w 0x21b418882850d92 0x11743cf8a0b1572 0x121c33b844d16f6 0x1a6c59b8c9f0b12))))) (q (q (q (q (w 0x5fc5094ab98a32 0x256c44288f5166f 0x2ae65da89551572 0xe1a05fc105017d) (w 0x19241d78a1f07d6 0x2dee13184450bde 0xb445dac18513b5 0x32c5468280995f)) (q (w 0x186c0d14cb1818a 0x11142f7864703ca 0x19dc2c485af11c2 0x121c22e879f1416) (w 0x9646588cab089a 0x68e5ae81f7034a 0x255428c871111ce 0x11ca655cab90a4a))) (q (q (w 0x24b44cb8b7b06ba 0x1174028805f0f3e 0x61c0658aa7108a 0x32bc509897b02a6) (w 0x23d42438677089a 0x2ae42928cab12b6 0x25ee4aa858b0a32 0x236a55cc28f1181)) (q (w 0x9345704cab851e 0x32ce19483251963 0x32de0c28cb585fe 0x2ae465cc7111955) (w 0x14524bdc51912f6 0xbe23a0c2630e82 0x32ee194832b059e 0x95c54282f90649)))) (q (q (q (w 0x310a65dccbb049a 0x5fc42349b7936e 0x2a9a65ec96110ae 0x6fc5424cbf80a2) (w 0x1c4433789669983 0x3282661c97b0a32 0x33160088ca1801e 0xc94195825705f1)) (q (w 0x14646618cb8998f 0x17940d48c149973 0x23a43378ab8982b 0x23824bdc97b1972) (w 0x14643884cb997fa 0xbdc4eb83209987 0x330c3358caa85ef 0xb1c4eb4cc992f6))) (q (q (w 0xbe44eb83289997 0x331e66382d7058e 0xb1c40189d71211 0x6945ae490993b6) (w 0x33243358ab8999b 0x6bc0f4497b92f6 0xa140a18b189993 0x249a58cc1fb0556)) (q (w 0x19dc22688d1018e 0xa544bd4ccf890e 0x2c0078ca492f7 0x334606888cc994b) (w 0x6fc3db8a8b130d 0xc4414280f301da 0xc0460b814e99a7 0x335e2c4859899ab)))))) (q (q (q (q (q (w 0x2ff2166c2cd0d55 0x334c4314cd98bde 0x70c1424cd39106 0x25543358cd299b7) (w 0x25ec27284e30a4a 0x9942f781ea99a7 0x146414a8c9e99bb 0xa544364c9f99a6)) (q (w 0x338614a884c99bf 0x13bc65e8cdf02f6 0x11a422b84c312f6 0x14644bd84d50cfe) (w 0x28041bf8b1899bf 0x2eb21bfc281034a 0xb6c5468ce39402 0x69412c81e299cb))) (q (q (w 0x70c14280411402 0xdfc06c879b19cf 0x33a62348ce5130e 0xdfc16d8ce31515) (w 0x36467380fa85b7 0x4e428c895505b6 0x11a46698c9f19be 0xa140e1879a85b7)) (q (w 0xa0410b8a010186 0x4de4c381370262 0x1c4467082db0985 0x25ec26a8c9f09de) (w 0x115c234867f0a32 0x280454589f485b7 0x339409b437f861e 0x1c4414a88f2826f)))) (q (q (q (w 0xb6e28c82db0cd6 0x2302261cb2510d5 0x272452a49f5852a 0x334e14a8c9a993f) (w 0xb6e147851905b6 0x7ea144c28911cd 0x79c66fc24f04b2 0x6144364ce18bde)) (q (w 0x1c444524ce382f6 0x256c0c28a12914b 0x25ec277886509c6 0x7ea4bdc2db11b6) (w 0x3092675c30d060e 0xa5447a4c258b12 0x25ee14782db12f6 0x33b60c282d913b5))) (q (q (w 0x3252665cccb1171 0xb6e16d897b051e 0x19dc36c8bd51905 0x2cb44f9497b890e) (w 0x19ac43188f306fe 0xbfc16c89f299df 0x2ae446c8a6f19e3 0x225c06280cb19de)) (q (w 0x25ee0a9897b12aa 0x25ec61686df17a9 0x25ee243867702a6 0x30b63358af911e5) (w 0x2ae4679ccc711b1 0x325c4bd8955185a 0x25ec36f8ae892f7 0x3ec0608cee92f7))))) (q (q (q (q (w 0x218c0bc8af10386 0x2554234866b11e6 0x212a64bc4e509c6 0x325c46088d919e2) (w 0x25ec27184e512aa 0x30b62718c2c992f 0x325c6168cf31181 0xa544bd84e312aa)) (q (w 0x95c58c497b85b6 0x2c6617f8323049a 0xc8a4bdc28f12f5 0xf1617f8263078a) (w 0x30b6479866b1181 0x1b9c5b387391849 0x309620886c296cf 0x2d82207c30b081e))) (q (q (w 0xdcc12585a903fe 0x2bc05582270322 0x2ec41ea83df07c2 0x1ed4387869b077a) (w 0x1bcc3d887d7133a 0x1ce437587eb0eaa 0x113422d801d0dce 0x1eb44e48b1f112e)) (q (w 0x121c16d86771316 0x2b410080808323 0xedc1fa84010156 0x1c1c3da870f0322) (w 0x113422d801d0dd6 0x1eb44e48b1f112e 0x121c16d86771316 0x20ec65788328103)))) (q (q (q (w 0xa940de40ad9062 0x312426585890f1e 0xeec1dc868d0f02 0xec403780ad0102) (w 0x19fc234845706ba 0x1b8408e8339146a 0x116c00e86eb1052 0x272458f8897089a)) (q (w 0x121c33b898b0f5a 0x17bc1c482db15d2 0x7bc04b408192aa 0x2ac05782270496) (w 0x25e1de83d507c2 0x15cc0c28ce91571 0x11a4260811d12aa 0x2ae2055c4570cfe))) (q (q (w 0x25540558cb5026e 0x313c4a840af823a 0x68c55c413791ce 0x2ac0578cb50ade) (w 0x240c18540ab92aa 0x2ac39683ab00ce 0x2d9c09b84450157 0x25c1f983b704da)) (q (w 0x1c3c39880c508d2 0xce43d887d70f6a 0x1c8438487710d36 0x1bac379877d0eaa) (w 0x2c7c226845b003a 0x19dc4c587ad1392 0x2042f78389090e 0x47407e80ff018e))))))) (q (q (q (q (q (q (w 0x25ec4aa82db112e 0x30340e1830a812f 0x99466e83b11202 0x2aa057c5ef00de) (w 0x162c09b8445111e 0xeec1dc8c4916ce 0x20405780ad012e 0x11a422b83890bde)) (q (w 0x1ec43eb80c50cfe 0x3fc07e869b0672 0x1bac41486e10d2a 0x116c00e8955018e) (w 0x272458f8897089a 0x121c33b898b0f5a 0x20616d8ae912f6 0x247c4708973118d))) (q (q (w 0x2334337894e812f 0x233c4bb88e88157 0x2be65b88c0815b 0x29b405580ad0cde) (w 0x113408e8081012e 0x1eb44e4895512f6 0x121c16d86771316 0xc8c6608af08103)) (q (w 0x32c42682ff04c6 0x2554040809794de 0x2e0a040c2db112e 0x239c1bf80ab84c6) (w 0x103c1d84137919a 0xa0414281c503be 0x4746578ce506fe 0x32bc52c81918bde)))) (q (q (q (w 0x115c09b80af0cde 0xd404b8339018a 0x25ec33f84690102 0x272422d889712aa) (w 0xb6c33b898b0f5a 0x2332040c487089a 0x2a1c4f84097815e 0x2be08e8c2d19ca)) (q (w 0x2b40578973026d 0x47406284590cde 0xb4458c89da815b 0xdfc66d8190815f) (w 0x13403383b0826f 0x17bc09b80d90f36 0x3394337898715c6 0x117c19c80af11ce))) (q (q (w 0x11342348457015a 0x255408e84870cfe 0x2c62056c955012e 0x2bc40df8cbb150a) (w 0x21342778c76815f 0x1342074137815e 0x200c4638bf7075a 0x15d42b9805100be)) (q (w 0x331c0818b191062 0x236419c81550396 0x1f3c22f85471936 0x2304537884b119a) (w 0x1c7c4e480ad026e 0x262c3da87ad132e 0x19dc226846915d2 0xb6c0408955090e))))) (q (q (q (q (w 0xe6a040c29512f6 0x17bc32340ad8836 0xa3c0404137888a 0x2fe13480be8103) (w 0x7ea0c8c8030645 0xc8c5aa81a385ea 0x1b64335898083bf 0xb6c4ad8cab15d2)) (q (w 0x32c3e741ef8102 0x3254657886503ff 0x19dc4c587ad1392 0x236c34d88bf090e) (w 0x23d416d81ef051e 0x2ba2040c2950102 0x7be04086d30a46 0x8060cb86010b2d))) (q (q (w 0x18142c6829f0581 0x116c63f863304da 0x1ffc4ce89c90d16 0x2732113c6cd0d0a) (w 0x30c3de824b8bbe 0x9a616889870262 0x211c42d82fd1869 0x21cc086879684db)) (q (w 0xb444c3813104d2 0xd9c11384d504da 0x1dec49386eb006a 0x1d1c4e387910ed6) (w 0x1134198835d0ea2 0x265c3af85330a5a 0x33c06380c50ffa 0x255434581ff197a)))) (q (q (q (w 0x1b3434287ff1392 0x14d40f78677090e 0x265c22684730102 0x20436686850ffa) (w 0x1e6a113c677090e 0x2e8c0768a8d130e 0x1bcc42688eb006a 0x7fc06380cf124e)) (q (w 0x89c46e886d138e 0x272429a8955089a 0x1a143fe89970ffe 0x19dc24380810d9a) (w 0x89e1318aa2806b 0x14d40f78cbd1425 0x20436680351436 0x43e08782f684d3))) (q (q (w 0x434136c0f30f35 0x249a086c9870262 0x181462e88eb04d6 0x1a8c1118ba3158a) (w 0xd1c08682ad151a 0x19dc226866f11d2 0x265c34586cd090e 0x14d443684d5065e)) (q (w 0x37c136410d909a 0x2134671810d01b2 0x271c13488e710da 0x117c22e8a1b065e) (w 0x7bc4aa844d006a 0x1d7c4ce89c90a6a 0x1a143fe868b0ffe 0x19dc24380810d9a)))))) (q (q (q (q (w 0x4360878130806b 0xd9c1ae824b118d 0x33c66786f308e6 0x265c4aa844d018e) (w 0x1ffc46189c70ffa 0x121c04086cd0d0a 0x432098c0350cee 0x1452086c32104ae)) (q (w 0x92e57082d5049a 0x4cc01480c10fd9 0xc840868257021e 0x135407982fd0496) (w 0x7fc425813108ba 0x2334460886b02fe 0x7bc4aa844d006a 0x1a143ff89c90a6a))) (q (q (w 0x19dc24380810d9a 0x43633589b0806b 0x284a087c66b12b1 0x20429a8035021a) (w 0x43601a8c7703de 0x4c60bf8ccb13b5 0x233446088d910d6 0x14d40f78955021a)) (q (w 0x20201ac0350102 0x19ac431410d98f2 0x43c0658b2d176a 0x4ce0338a28821f) (w 0xd40f7810d021d 0x7142d8410f92aa 0x28a45bd824b837e 0x17bc0d68263026e)))) (q (q (q (w 0x210c028805f1256 0x284c0a981870206 0x1c7c335895904c6 0x121c33b898b0f6a) (w 0x7bc4aa80810d5a 0x43e01a810f021a 0xd4087810d18ed 0x31e467688d8821f)) (q (w 0xec20d6c8c114de 0x17bc09b8a290496 0x14402f8339118e 0x2724131810308be) (w 0x262c3da87ad0e3e 0x33b4418884b02ca 0x6b408688d90396 0xd408788cd1182))) (q (q (w 0x1134234845703de 0x1ab424386770cfe 0x1fb201ac9550102 0xbec0d1408181e6) (w 0x43e3008384821b 0x31ba0d1c7db11b1 0x33ac5d641ad8682 0x7be4c389851516)) (q (w 0x92e07680f30f8d 0x9a606380cf0de5 0x186201ac2950069 0x321418c426b845e) (w 0xd6147803484db 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2531770941094278642272932211118835022313490175158531440644),(4,14362591365),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,126033025614159698469126149),(16,792726454290980997),(21,792726454291046533),(26,544993836008136789),(33,127558852092039),(34,591805464962424588981524570308),(35,14966702223),(36,113260906135695),(49,178283314408939000453610389508),(56,1376296),(64,810735353900073012),(70,1843241),(72,4683326650489069047411050351887272877389676561),(75,77075662589493800457470004),(80,12544240884268099248157),(85,869299193835233437),(86,99139628415845147576139784),(87,1148535565677142185),(95,130869245478019521155596307),(110,959366236432547868),(113,8560262142083443769477),(114,15385071003414905503812),(134,12953575596),(135,4807188598122610153037415387267080),(137,855787295844049043),(141,103669226351078687398985736),(152,1139534413736255647),(153,905329639316308103),(155,1071980419862626473),(162,67405731857672160349945996),(167,13208413748962578186278),(199,28110329535436439895031814),(200,1139516821348941998),(201,139104060145757),(202,1144045712428376238),(207,10773132750418941878276),(208,10773348923201055662084),(209,869293694867439668),(214,2150158272886700121074969509773318),(216,139654620700759),(217,1117002666804453463),(220,2150190453584585897409895756611588),(221,35667038312794351708192788),(222,19949416080169151068422148),(227,1044962121572753543),(229,139103321989265),(230,102762421323925919114010644),(233,487338849888236706186831970438570788069413),(234,1148539962448511135),(235,9298185943824139460677),(236,115457138711705833821421599),(237,1144045712428351662),(239,106115489988780),(240,139101979811997),(247,815244451958202501),(250,1148539963723473053),(252,1135011022027219100),(253,12483674284),(255,12544348986602209058845),(256,13135149224309576999010),(259,901327947572963502295234478148),(264,126456589303976),(274,115457138711704186634248239),(275,869298093518225567),(277,108203214755541699262930991),(281,124825649438156246720233486),(292,144294679032498808326202026140991415001134),(293,123155973701728),(298,7674633752569565028492),(301,869298093987987519),(308,1842018981268070406),(309,1648378493358686271),(310,484615262211653719931339566503573923930144),(312,1032478869355378394698168442901),(315,102762421346446116274118676),(324,1008911877768216629),(337,32038858743756181790359570),(354,316950433342788808128879845408),(357,139100905971886),(358,1139540462862188701),(366,262468981064678267941168398340),(367,1139514621720789020),(368,21270224100671354205007912149505785888),(377,1071984270166909129),(380,140200686117036),(384,108203214782563847118823494),(389,1035945575865442438),(393,140202632143007),(395,38388006895679902000398401),(406,80273342496835),(410,108311694327940),(411,109411205955716),(414,107599010100150317097787465),(420,129757942775889),(421,12027664488512367419431),(428,1026932878649892996),(429,586853704731496090487578239174),(439,12027736550504854511622),(440,2150187984958800258232302042628102),(441,1648386740299874350),(447,9408699764637844086932),(448,963883583378350214),(449,1035941177416278150),(450,2190757759251544668348219971371016),(451,1135037413527748780),(462,8707894637619850805385),(463,17114800359),(465,1071986468787191953),(473,574473094970082798742581878982),(478,15053020595190753755202),(480,112709740839044),(482,140204712665257),(483,113809252466820),(485,3671433088694405910588113956806729),(486,120406322233476),(487,1121527164670107745),(488,4722911475055714820169),(491,106390194929471083827011616),(499,130857454641328),(513,124836348801953015334862866),(515,126941269766614630185615374),(519,1148544363179597958),(522,1035950524204638342),(524,1040449725315408017),(528,1121519467081941192),(531,10330573038178879569937),(533,1013431976446206112),(534,262470492148165809933201719312),(560,63140865368410444705342629295335899156),(567,1540282755513507910),(570,1540284404713701407),(609,1148539962850181150),(613,126941712488478997090025498),(619,123314344747336099095494722),(624,871548476862200095464049188896),(646,126035239624313445773123661),(649,1135030266232471708),(651,17114652865),(655,871548476862213607912533917727),(682,140201625632927),(684,9371954918371362455710),(706,8302034751047723122833),(711,51177813389013529809865595747207389204),(717,9372008966515296960686),(726,1076488417469587590),(727,3800443658184346378260),(743,1013431976379097248),(746,130857387729065),(752,1261083218116083732),(761,9150634525732254580777),(766,38388007003775089955758153),(767,3969979134355033190765393884673595603453288516),(772,1639370194458083372),(773,1013431975707672733),(780,1648378493358686254),(785,8523422693281852891271),(786,13208332683068834390054),(793,38388007003775639376035900),(794,1013416030843027613),(814,15790962431127678763058),(835,9408961002007091011718),(839,14020102025497213935675),(841,115457138711701986000478267),(843,38388006895680449608409117),(845,991273),(857,1950107019310694408),(861,14093889002892771967038),(862,13023977846617617973310),(874,1135012667871715449),(881,1751936540138848260),(882,871548477747684348346891501597),(884,314470321470415540720478142508),(885,1787965337157812228),(886,1751958533056086060),(887,1823994134176776196),(888,12953551008),(889,1842008532686258180),(890,9924825742699498405954),(891,1769972931565568044),(892,15384998937023700566036),(893,99135643847059385736527913),(894,765085634516693075998571724820),(895,3547445),(896,8412616116498780954676),(897,1139541563179376841),(898,1032474637598514425730978979908),(901,106114684551325),(902,12953321629),(904,17114579137),(905,3252501),(908,8523409192380991725769),(909,12618144960200697258015),(910,15237542081323005026377),(911,3547417),(913,37480722203628425615786021),(914,3350811),(915,3416349),(916,1040457422433755271),(917,3547421),(918,8560302678878136598664),(919,14056995511447354933336),(920,3547423),(922,3252517),(923,3285285),(925,1328598175166021636),(926,10330573013988818427912),(927,2190757759251544668354817846444052),(928,8301904127414525755551),(929,3547433),(930,114852675792889671651393581),(931,14352044320389790793794),(932,12581242475300793319484),(933,14499618272979467206722),(934,7121298999746992775313),(935,1842030525603495980),(936,14942340130748496445506),(937,3449189),(939,129661352860747545828704270),(940,130568047225458517709733902),(941,124826092304153396034289690),(942,3416373),(944,6641476438213530296372),(945,62871263824369476659413128),(947,3350841),(948,1121523865598214344),(950,3350845),(954,1044931881915940873),(955,3547457),(956,3252551),(959,80273342496875),(963,124825649627337670391423046),(964,9187528000683587739782),(965,3449191),(966,126035018123768025208995866),(967,15385134061506068627506),(968,14610298737421724516418),(969,10330573038178678243345),(970,1026900988382969956),(971,900800198816596040),(972,954843394345042004),(973,864771401797632064),(974,1040453574143418569),(976,1071967223843987592),(977,12581165904211053658180),(979,106115489980583),(981,3800484190580992712740),(983,102762273731957281459183645),(985,3514711),(987,1134987379439861884),(988,1143994578694602878),(989,963850593599782998),(990,1035908187637710950),(994,3514721),(995,1008886589873487968),(998,703177750965524787600768081940),(1000,3481957),(1003,3481959),(1005,16980123808),(1006,8302007728900270194847),(1010,269902968788186869195566759980),(1014,810728206269186100),(1017,972894623742074901),(1018,115457101809208290205089886),(1019,657604719426961424),(1020,9187181175126721486900),(1021,1026930674324283433),(1024,1531277205324726301),(1025,139101174472878),(1026,3088741),(1029,1117012568181407864),(1030,8302007721203017785480),(1032,1013428677844263072),(1033,8486403092793753395252),(1037,3137889),(1038,1148547662855143593),(1047,1013431976714756297),(1050,8052963399303364421297108674953220),(1055,7221260807318735326679160785797124),(1063,9371972920119111884869),(1071,945824880326280696911385862223),(1075,1013430876733251744),(1080,711649014467035166),(1083,1144031963700273247),(1091,117661570236615),(1092,12101532540045925842961),(1093,12987084341976450539537),(1094,8412616104406569263134),(1095,9408974512256620175567),(1096,14093884498193632993367),(1097,316950433490394291414177030221),(1098,38690090808158915922665492),(1100,4722803378768113598493),(1101,12618577314011329257554),(1102,314474553264218049226603929629),(1103,945889557894546081319138033751),(1104,38690312137563702422913053),(1106,1148539962044973096),(1107,8117540287063193264261),(1108,1144052852475240513),(1111,140202833731774),(1116,106114684551327),(1122,1540297599323136085),(1130,1643872141999194156),(1135,810733703222796349),(1143,107598235323379625314820132),(1148,1013431976714764495),(1150,8412616116501197168692),(1153,17114652841),(1155,1139540462862344349),(1156,139101174309024),(1158,1117009263874285657),(1160,102763306749625409194074141),(1162,1032480683002407281767987511332),(1164,70126220946839223790018693),(1171,67963718160773255231715762719082823684),(1180,8302030241949530955840),(1194,1376377),(1200,869283249305419806),(1217,954873080286290009),(1218,99517413433477),(1219,846776247090651269),(1220,115457138711705835902058558),(1221,12618104422856315822165),(1222,6383316631413488566420),(1223,3671433088694405910588113621262409),(1224,21270224038767098501326744444605825044),(1225,3416421),(1226,1148536666665377990),(1227,3383639),(1228,47522051017481406482645614444041871364),(1229,1144006670839177256),(1230,3416445),(1231,115154907121677145612091424),(1232,2596457951153457591200931113533472),(1233,2596457951153199336783898911285280),(1234,544759509646406076895413289100),(1235,1544783052847349768),(1236,1540282755513507891),(1237,869296994342117521),(1238,3383679),(1239,12147720312),(1240,9297884160865784561694),(1241,8006697641899207491636),(1242,38388007003775639510253630),(1243,12581143377415884128329),(1244,9150310206077084893214),(1245,1013431976714764489),(1246,1589822351414583366),(1247,12654862798066708676628),(1248,2941271),(1249,17114652862),(1250,136903694819497),(1252,3416405),(1253,2892117),(1254,127558852591785),(1255,3449173),(1256,4523514670462009017169062422265996),(1257,8412724170455587283040),(1258,16711876809),(1259,106115355779241),(1260,8117540287063462060180),(1261,106115489931424),(1262,136901278269492),(1263,16711122996),(1264,139104864895060),(1265,16979525716),(1266,139100301197364),(1267,16979230772),(1268,262470492037476332793191841836),(1269,139100301492276),(1270,16979525684),(1271,109959216431156),(1273,106115624304809),(1274,105565196853300),(1275,11275280449),(1276,105015844151461),(1277,1116972980930379896),(1278,2924885),(1279,2596388617443576038981975849304084),(1280,17114325164),(1281,3514709),(1282,1044941227764777096),(1283,3449209),(1284,14020097521897922011165),(1285,3383655),(1286,35666780080896968118411284),(1287,115457138711701986202050622),(1288,1819512527466643500),(1289,12953493664),(1290,126035128849273411341033549),(1291,21269757543345609902387198359876403208),(1292,1071984268623323333),(1294,1044930232648499336),(1295,8560158544446727987336),(1296,106115624149152),(1297,703187724824897537175839735820),(1298,8458230324885248585012813404741700),(1299,12618117935304868028486),(1300,905329639316308104),(1301,316950433453500798318284529724),(1302,940937193274485733610467500109),(1303,7822320306140880773172),(1304,844313797031088026777872433212),(1305,1040433780048076967),(1306,3449175),(1307,3137879),(1308,3449161),(1309,99437727755042497686536224),(1310,21269757543346214365297005674597974024),(1311,2535600813381616266739538607964192),(1312,64079746868077093224218708),(1313,2596457951153051749319410840993824),(1314,2596457951153051740310012026126368),(1315,115461234177122225445879926),(1316,2596462895357238023783994054197280),(1317,103064763441275221303656456),(1318,8560081976655388745861),(1319,1139531116677685405),(1320,127550798798929),(1321,127555160891473),(1322,69125028087449841710086479250392236105),(1323,1044961021591658672),(1324,8412616123095850721344),(1325,102763306790159455443656724),(1326,3514697),(1327,130857454665901),(1328,16644472873),(1329,38388006855147505152696351),(1330,106114684543133),(1331,9298230997419579539660),(1332,115759370031484460199510048),(1333,138552894587004),(1334,102762421323925919114084425),(1335,98966516178965),(1336,106393183441624262758826016),(1337,21270183535849124734682970873263702089),(1338,7708157487304587147752997806112788),(1339,130857723297873),(1340,9298230997419579277484),(1341,871547570167862407739535269919),(1342,12581255987749882396732),(1343,2596457951152867254853227287904276),(1344,2596457951153457568679633971986452),(1345,1020101282609553472421054029844),(1346,106115557138606),(1348,136353871233054),(1349,103915996954781),(1350,7084401004151520624668),(1351,14020102025497214083132),(1352,1032480683002335215376782622780),(1353,21269757543345609902387198360010915872),(1354,1148538865956675741),(1355,8781442908838572581009),(1356,900805693085909013),(1357,3481929),(1358,1481732658064162824),(1359,105563586043937),(1360,1535775853592608776),(1361,869298093987987615),(1362,17114710209),(1363,27808540860944494350204936),(1364,3449113),(1365,316941969976567255590391824416),(1366,106115624304815),(1367,1040437078246555688),(1368,12544222869320035377220),(1369,963886880570155060),(1370,871548477969045275582340440096),(1371,16711950537),(1372,105565196853312),(1373,15503704239),(1374,102763306749625409193877524),(1375,12544348968460132958237),(1376,77078171589914098054824056),(1377,2150128559605231334346751075393563),(1379,27808540860936797768810504),(1380,3121509),(1381,13171551798108588179516),(1382,1013428677844263110),(1383,257518127491198472072242298888),(1384,140202632290463),(1385,7221379649562506678158902086107156),(1386,136353871331448),(1387,140202833797313),(1388,981897982156210240),(1389,115457138711701986000461855),(1390,118210385412126),(1391,316949224417000721996034269266),(1392,106115557081245),(1393,6896583826352857004366684597256212),(1394,2596457951152719667388187985289236),(1395,1144032512651067518),(1396,4722911475605470634069),(1397,1116978477548609557),(1398,3137817),(1399,855787295844065437),(1400,17114341542),(1401,103366240837765),(1402,1035937876733272169),(1403,9298113847197640368212),(1404,140200686035104),(1405,17114652894),(1406,3166850113202627131669033295454382120826470417),(1407,128452205653178585480462344),(1408,114852675792889670577651741),(1409,12581251484148241539132),(1410,1958063),(1411,17114316975),(1412,2089135),(1413,108203214782563847118823462),(1414,140203236532443),(1415,8301827554674377588872),(1416,1139536613766406320),(1417,871548477895258297638033424416),(1418,14020097521897586565180),(1419,1711506405456699452),(1420,9408803354027618541729),(1421,262462633392378466706752110620),(1422,14020102025497213886493),(1424,314472436684762495549257801748),(1425,2393596711475411674350242604179526),(1426,17114579103),(1427,1603340298196131876),(1428,1035953266741813289),(1429,487342838059039030530517150028707184369696),(1430,869298644079050780),(1431,1148545463832150192),(1432,13134568226422474448964),(1433,140200686092464),(1434,14093889002893308944478),(1435,123708011618463),(1436,12147720276),(1437,8560194582591139094664),(1438,99135754527527676485877801),(1439,63477776523861256272513163484692340768),(1440,108312969494662),(1441,74960817064825511073480744),(1442,1135012667871666273),(1443,1603340298196131908),(1444,17114579151),(1445,8043748802220925706372),(1446,567647482688692371098211988829132670017573),(1447,33551602663459632861003820),(1448,8560262138234951237713),(1449,15571148975),(1450,106115489988783),(1451,21269757543346214512906990909785669640),(1452,21269757543346214365297005674463756296),(1453,65289853509026811628535944),(1454,17114579116),(1455,140202632290476),(1457,140203236270257),(1458,812120101569158100485777981445),(1460,106115489988671),(1461,106114683756605),(1462,1035925232349929606),(1463,1117012568382709880),(1464,21270224108098994440720193798900531232),(1465,9372080983420290474079),(1466,99139185693987378546917384),(1467,2596462903819903255551482318520352),(1468,314474552489432276833996636191),(1470,119688342092277903713206338),(1471,1139538263033618577),(1472,106390195055573523063545888),(1474,12953534641),(1475,1540287703248609299),(1476,106115489857681),(1477,1135037413527748773),(1478,7674633752568625479820),(1479,70125667467949770584162437),(1480,2596388618048186536255428713775124),(1481,124826313813717562738720830),(1482,10810269458237556883522),(1483,7969916788280344584325),(1484,108207678930658481849278502),(1485,2941209),(1486,21270224100671354684636769964616515616),(1487,115457138711705835902189662),(1488,9187509969790390550692),(1489,15503581343),(1490,136352864411737),(1491,108203214755541699263078479),(1492,1765480330611507246),(1493,7674638256168252850309),(1494,12752117929),(1495,1148538315999994054),(1497,8560104498502151766149),(1499,136354877857879),(1500,14966915271),(1501,2596448046424069914590413289291808),(1502,2596448046424069914591513069420576),(1503,886400735498763035597200875593),(1504,113643749955258445078397001),(1505,106114684551231),(1506,113643749955258445145481289),(1507,140200685994144),(1508,812120101569158107083049582600),(1509,12618036868861905264713),(1510,2596440612436604691930289309106208),(1511,15237542081323072151634),(1512,38386863175029883761500180),(1513,139102986404013),(1514,13023977843319620042840),(1515,2596462895357311828775237493342240),(1516,140200685936800),(1517,21270102396305980740333672865468776477),(1518,874024357973937155575280009304),(1519,886400735498763035597402202185),(1520,1013431976714739913),(1521,2596448046424069914591513069420624),(1522,2596448042192571269001982016880671),(1523,31133566520766339901628454),(1524,115457138711705834291388478),(1525,12618036868861905264725),(1526,21269757543345609902409720206639792160),(1527,1324083581899038729),(1528,4543774787472993519448473048547464),(1529,130853695758417),(1530,1013430876934611104),(1531,140203236270255),(1532,140202296926401),(1533,106390194929471084095537183),(1534,1062977070509400240),(1535,122060287959175),(1536,708130115659372115452030607389),(1537,1148541614467653792),(1538,9408852908468268695711),(1539,1062977069368484009),(1540,1139534415481462938),(1541,16711876777),(1542,1148545462221480112),(1543,1062977070777794597),(1544,871548476862218111512295505951),(1545,1044962118485704840),(1546,125907236135081),(1547,1648386740299874343),(1548,9371954918370355814558),(1549,16711876713),(1550,8523301078498788278405),(1551,1035953272983052388),(1552,314474552895283167754157989920),(1553,106390158162085375644442656),(1554,140202632405191),(1555,21270224108098994920349051613742800928),(1556,1032480683002357733374919475260),(1557,17114710188),(1558,105561438289972),(1559,871548476862227118710610714641),(1560,127008962560169),(1561,15827837891681777803349),(1562,15503704233),(1563,846822926517796851447824580695),(1564,12953444521),(1565,871548477969045276132095819807),(1566,9371702663459204046949),(1567,77078319204407881946759340),(1568,70126220897290830721892486),(1569,12618036865563303231561),(1570,107598235323386772274618404),(1571,70126220897290828708626566),(1573,21270102396305980740324665665408729105),(1574,106390194929469984315465759),(1575,140203236270249),(1576,114852675792889671047454765),(1577,8560081978854747472005),(1578,115457138711701987074465879),(1579,8707908163811694420101),(1580,945889557894546081318735372319),(1581,103367511418528140333039647),(1582,2576128491667288936085707345477676),(1583,1013429776952729733),(1584,16712015912),(1585,262470492037476332790507159556),(1586,1044931881915957381),(1587,16644473000),(1588,136353669652553),(1589,139653412757623),(1590,1540295950055694421),(1592,65289669010057028514783365),(1593,12618144951954360123423),(1594,140203236565158),(1597,106115489857695),(1598,8302025743848535761041),(1599,14020097521899533074524),(1600,1843368),(1601,871548477895258300936702566432),(1602,13134550210374361653293),(1603,14020102026598940508220),(1604,871548477969045276132096270416),(1605,15237474524030059561033),(1606,1044931881915711525),(1607,487303957653347351237809703411875531767812),(1608,140203236565190),(1609,119688268305299409180672066),(1612,1639370194458026028),(1613,999898081778991156),(1614,139100301328436),(1615,56663515626966255401613288060264005705),(1616,8043708269822869651508),(1617,999905232228958260),(1618,1135026966690889852),(1619,106114214789279),(1620,123708011520159),(1621,139650057355385),(1622,69823436013043914066395305),(1624,869298643810984093),(1625,869299193029853341),(1627,1148541612990996637),(1628,71335183659928803625992256),(1630,869283245211238428),(1631,41409103919074113747157012),(1633,17114341471),(1634,981897982156111924),(1636,8560320667435773526149),(1638,1148539962918248613),(1640,1008905279020638229),(1641,999898081779458100),(1642,60819442221795472743220150319228502086),(1643,13134550211474074664996),(1644,1062973220607885481),(1646,905316444975276168),(1647,12483698857),(1648,7416428880081804624008),(1651,140199880630407),(1653,12819202207),(1654,1139534413736255645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46e1b2811b08d9 0x157444189b1194d 0x31940da81e4853f 0xb6e21881da854b) (w 0x1b3417bc66b12e9 0xd9e0bf87408683 0x2f42ca83470379 0x261c337877f12be)) (q (w 0x13bc351885d055a 0x17e40f985fb0bea 0x1dfa1a3c8d31216 0x7cc0de801501da) (w 0x30c44b441bd9216 0x2c9c1ae836d12be 0x1cdc000819f08e6 0x22dc0f88403037a))) (q (q (w 0xa544764001932e 0xd1c4ba8131033f 0x400180c7112a 0x14d44a9887f01e6) (w 0x1e3c4d686b50a46 0x1ffc3fe8993133a 0x121c33b844d0d0a 0x22dc2fc85f70bf6)) (q (w 0x234c1a080350d36 0x16a44b44001806a 0x17e42fb81b7038a 0xc578819e8007) (w 0x19dc34287fd1416 0x25e434d88b7090e 0xbda0cfc0350002 0x1c440dec8ed0db6)))) (q (q (q (w 0x428c819f12f2 0x6f20cfc03511a6 0x1ecc46241bd95e2 0x2ba40de80030fbe) (w 0x1a6c45b8677033e 0xd4000897911a6 0xd60c2870c8003 0x1c2a000c28f0001)) (q (w 0x1d220cfc9db1962 0x6f648884ef057a 0x7c607980ed13f5 0x231a0f9c1ef0cca) (w 0x1b446789cf14da 0x2c540f18ba1102a 0x4b426a82ad041e 0x5344c6808b025e))) (q (q (w 0x3b43f6828519d6 0x2704312408b81e6 0x536463812f9886 0x2adc46342f7956e) (w 0x198417b88ce8683 0x22c0db81c511a2 0x446b817b089a 0x406281f3068f)) (q (w 0x177462085b68763 0x2204332886a876f 0xeee3328aea8773 0x14d41dc83b114de) (w 0x32c42b43b18002 0x255c33288cc87ab 0x148c00083b107bf 0x7cc4ee88d68763))))) (q (q (q (q (w 0x19ac44143e18002 0x29ba1f0c3e110d6 0x14d41d883e1135e 0x30c15543b18002) (w 0x6941f0c9fb03f6 0x70c5458281130e 0x25fc1bf8285037e 0x4200c66506ff)) (q (w 0xc044e08c428807 0xe2446888130cfa 0xedc02685b688b3 0xe2422c85dd0a2b) (w 0x12f44e2454788d2 0xa0c30d85468adf 0x198436386c3119e 0x235c2b788c7089a))) (q (q (w 0x100c46d85478002 0x16c643b895a8b1b 0x233429284c311b5 0x1464000858d0802) (w 0x78c1078a008803 0x41dd469b850a 0x3141d8840114de 0x25f42268a628763)) (q (w 0x7c2370c0010cd6 0x4370888103de 0x19940008aeb03df 0x298c1a383b88dc3) (w 0x1b840628001089a 0x437088d713ba 0x19ec0b98bcc8773 0x30ca373c44d09c6)))) (q (q (q (w 0x1b9c4ee47078cf6 0x235c1d883b9119a 0x1b8453780010dc2 0x1b8664f8a6c8773) (w 0x31400084030775 0x15439d8bee8777 0x19f4097811b045a 0x46e46188d108b2)) (q (w 0x33c08d85dd1399 0x73c2268bb9018e 0x1c04463800111ae 0x163433088cf0ade) (w 0x46e00088d7018a 0x273222cc39f11a1 0x11bc46886e786ba 0x1c042f8870997d6))) (q (q (w 0x1efc4e4899708b6 0x277c2718c830f82 0x5cc387c44d0cc2 0xeec46b811b119a) (w 0x29bc00083b10772 0x2baa08dc3b90776 0x21e20f9c88103e6 0x19940f9424b8496)) (q (w 0x44c07d41f38a6a 0xa140df81c303f6 0x1ecc4128be905ce 0x261c0d281f11316) (w 0x19ec23482d10502 0x2bac089c66b12fa 0x19940f980c511e2 0x258417e8cb283e7)))))) (q (q (q (q (q (w 0xec6291853510d6 0x2c6a1dcc185033d 0xeee11782098412 0x2e7c35286a1053a) (w 0x1c8634584e31312 0x1c1c40b882513ba 0x4741d883b9119a 0x235c53788c10cf6)) (q (w 0xdfc57541f383e6 0x30e45424737818a 0x1cde33287368e73 0x5e443585250e1d) (w 0x236c04b819f02a6 0x235c53780979182 0x408d81f30e6e 0x1a2c15c8ae48237))) (q (q (w 0xae66f802a833f 0x4226819f135d 0x46c0f7800110c2 0x37c67389fa83df) (w 0x7bc4bf837f01b2 0x2e6436541f38002 0x28343cf85191416 0x25f4365c4ef157a)) (q (w 0xc44142866b036e 0x2edc3378963089a 0x1239bc00112d6 0x4141f1801706da) (w 0x49409384730d52 0x14bc3958997102e 0x28343d4879f1406 0x11342778abd154e)))) (q (q (q (w 0x162439b8881135e 0x258c4878bb712d6 0x32fa002c0010cde 0x6944be869b09de) (w 0xa141878a010596 0x42268005038a 0x30d40024017855a 0x26bc0d282b91402)) (q (w 0x21840b380170502 0x1b2c4d740058002 0x2edc4b5866f12c6 0xc4414281b7038a) (w 0x115c06080e90012 0x4430844d08d2 0x25fc0f98005002f 0x199408d800103de))) (q (q (w 0x30400380e8800b 0xdfc29a811281d3 0xa1417381d88227 0xcfc514892883df) (w 0x31b43d689c908be 0x2bc40d8897f0a6a 0x3644fd81c30082 0x11340f888810226)) (q (w 0xb443378963130e 0x199400088f10002 0x25fa089c0050236 0x1a940df868b15e2) (w 0xf820f9c2ad150a 0x43414281bf0386 0x7cc14081a50356 0x13bc55e8a03102e))))) (q (q (q (q (w 0x1d020f9c66b12fa 0x283429189571372 0x6c44bf897d09de 0x2400b866b0272) (w 0x115c06080e913f6 0x23c443081f308d2 0x44c332844d0002 0x792002c11b000a)) (q (w 0xb8c10a820f0bda 0x235c32f8283054e 0x138c50640178002 0xbdc466852301d3) (w 0x2332089c67d089a 0x100450684e30ade 0x19f409788c70226 0xa140db81c511a2))) (q (q (w 0x19844ef88cf002e 0xc5400088d7089a 0x22e0a3808a83e7 0x233429184e317a1) (w 0x51e531886b068e 0x7ce002811b03e5 0x1b14207863b075d 0x231c46d85f103da)) (q (w 0xc4017812f0226 0x7143f688d10046 0xa1446781b70386 0x11a433089df002e) (w 0x30400088d7089a 0x17c40a688ce802f 0x5c0f941138bce 0x5e18a80050236)))) (q (q (q (w 0xa14531808b10d5 0x1446b844d13be 0x15bc380408b8002 0x138c4e488cd08be) (w 0x19f45f58a0d0f5a 0x4be4ef8661089a 0x16343df8a7b1199 0x16d438486c1132e)) (q (w 0x21ac09788d10bba 0x235c4ef82850622 0x22c20088db0002 0x51a045c0050236) (w 0x446b89dd089a 0x51c200812e828f 0x46c04581c511a2 0x22e000800511ae))) (q (q (w 0x21ac183802b01d5 0x3044ef828514c6 0x115c226800111ae 0x2332015c0050116) (w 0x3ae28c85250a8e 0x17744e6804d01f5 0x21ac075812f11a2 0x235c23482850622)) (q (w 0xac46d80c10002 0xae04580050236 0x44c0f68aef19bd 0x2344011802f0012) (w 0x70c0e282830fda 0x22c060802b036e 0x235c2268469002e 0x277a00bc001000a))))))) (q (q (q (q (q (q (w 0x130a015c44d033e 0x23343878c4d0a32 0x2954463856f02ce 0x192c328839f11a2) (w 0x280c3e088170d4a 0x237c2778abd1392 0xac46d844d13be 0x5c00088d71096)) (q (w 0x1c8200bc11b000a 0x1e7c50189ad102e 0x23344ee84e308ba 0x25c1dc867b0762) (w 0xae460844d023a 0x22e1918a470c81 0x1a9415682630bda 0x2a044d688170c02))) (q (q (w 0x2af4345879f1406 0x25e46089df09de 0x25a075c4e51419 0x446b844d0cf6) (w 0x146409788d0812f 0x44e17f86c7189e 0xac425809711b6 0x1446b80171182)) (q (w 0x1624480010236 0x337200bc30b075d 0x18ac2da402b80de 0x7a406c8b42812f) (w 0x46e4c381cf0502 0x4be21a84411015 0x51e22689b714d9 0x29da0a6c9cb14d9)))) (q (q (q (w 0xd945ef83930c36 0x7ce0af8bcc833f 0x8341db80070369 0x42165c1e903d6) (w 0x116a171c4f50a0a 0x2b4443542f78f46 0x7ce29281f2860f 0xd1e42582d91181)) (q (w 0x1b82189c31303a9 0x24a21bfc589089a 0xcfc020830919c2 0x25ac2c4873f050a) (w 0x19bc4b1890304fe 0x37c4fd81c3018a 0x1b444bf840301b2 0x1a7443083b911e2))) (q (q (w 0xec6000844d09de 0x2bac4dc853517a1 0x1b4447883b91426 0x70c4fd43e192ae) (w 0x9f406c80df0236 0x46e000840304fe 0x14640288a1d16b9 0x9f62268a0d154e)) (q (w 0x283413e85191999 0x46c4308aeb02ce 0x25ac0a389290bde 0x19bc4818963176e) (w 0x25fc23480af11e2 0x255c1d883e10002 0x199400089af0002 0x1e7c50583008237))))) (q (q (q (q (w 0x122408d800484fb 0x23c4057897e8237 0x11a44d786dd0d9e 0x1408d86650002) (w 0x295434e80e4815f 0xcfc226858906fe 0x67c30082f681cb 0x1e7c505833f0b12)) (q (w 0x113453687a51536 0x9fe25f8c0a8237 0x234417bc1c50a29 0x212c46784ef0236) (w 0x17b423483b90cc2 0x302c240856f118e 0x2334460800111ae 0x46e33d86cf0da2))) (q (q (w 0xe7c468867d01c9 0x231c2428661119e 0x235c08d88db0ade 0x2c1457040e58002) (w 0x44c5528b1914de 0x29e2089c46917b2 0xb5657082d50c5e 0xc1e28c8525060d)) (q (w 0x120c36e81131181 0x46c46d80e5119a 0x2bc46b800511b2 0xb8c65040058002) (w 0x44f540e589ea 0x3312002c0af000a 0x2d32057c4f30a06 0x310c3d587ad1392)))) (q (q (q (w 0x162419f8485089a 0x2c8a08dc0050227 0xdfe33d853306d6 0xeda1d8c2870009) (w 0x13419b43b7838a 0x96e156825a87c3 0x1652200c8d50c11 0xcfc08981470d32)) (q (w 0x310c3d689930b12 0xec44784113889a 0x13bc5e844038002 0x14d4386886101aa) (w 0x44bf8ca71102 0x2f442778861030a 0x25fc65488810a6a 0x2a9a06ac0d10002))) (q (q (w 0x2104277840f80be 0x54c0c2818710c2 0x422680d517b2 0x186c5f940d581a2) (w 0x148c44886a10ac6 0x210221ac6cf0d16 0x329c0a9817d084e 0x34422e87a90e3e)) (q (w 0x3544ab84e3089a 0x1592220c001000a 0x57c23a8aa7071e 0x1f0422088810a4a) (w 0x11743cf89c9132e 0x113406a895709c6 0x35600280d10002 0x6f44308185194d)))))) (q (q (q (q (q (w 0x1134300897f0d16 0x20945e186be871f 0x220429a8c6d0f66 0x6f44308185071e) (w 0x11340d8897f0d16 0x28321c7c60104c6 0x61443084ef1986 0xe3c3138bb717b2)) (q (w 0x34409b8bfd0c36 0x2d721c7c5ef04c6 0x7b42b282150a32 0x1922220c0510152) (w 0x110408144c38876 0x210415e8a230646 0x54c0bc817d10c2 0x1cac38f8305194e))) (q (q (w 0x205c21a897f0f52 0x26b44e487c11406 0x1134068845d0f3e 0x25f41c7895709c6) (w 0x2d42220c5ef04c6 0x2a9c2b2835d00a2 0x2204292815f08ea 0x27244cb87c10882)) (q (w 0x1304271845d0f3e 0x24a42f7838f12ae 0x1134234845701aa 0x344201800112fa) (w 0x23aa06ac489000a 0xedc14388e90236 0x15bc002846901e6 0x1a2c33d80d50cc2)))) (q (q (q (w 0x46c14388e08237 0x46e00280d50ade 0x46c1c7c28711e9 0x1c743cf411b800a) (w 0xa1c4368ae30a6a 0x100e068867b089a 0x100c4708a6310e5 0x15bc1c78005089a)) (q (w 0xe3e06a80050cc2 0xe3a201c7b318d9 0x12f4215411b8236 0x23ac33e8112871f) (w 0xe7c1d888e911c2 0x46c00286610ade 0x180439f411381aa 0x23ca08dc589033e))) (q (q (w 0x14089819f850e 0x10ae2ee86888227 0x7141db80430595 0x1da2165c6610bba) (w 0x17b423483b78712 0x2fac4e08b0a8883 0xa1428c861b036e 0x19f418886c70d8a)) (q (w 0x145618489f88a07 0x22445408a510ac5 0x113434585230d9e 0x1494436452f89c6) (w 0x19f447a8503141a 0x110447085f10a5e 0x1e7c4d6866111d2 0x138c22e89c90f82))))) (q (q (q (q (w 0x23d2220c44d11ce 0x224460981eb0a2a 0x2734142861b0742 0x7141658689079e) (w 0x26b422088eb0bba 0x239c271845d0f3e 0x113423480d10762 0x44c06a800504de)) (q (w 0x29e2089c005033e 0x302c06a419f8482 0xd2630083488883 0xe2413f45038bfe) (w 0x1e8213fc46908ae 0x14563238a790752 0x14645708a6f1419 0x11a45ec87111632))) (q (q (w 0x6f42c785028a5f 0x1ea437f84ef057a 0x117c3d287d11536 0xee442d4503867e) (w 0x7dc0cf45338596 0x67e0c286350652 0x9bc34585030a65 0x12fc13180d1089a)) (q (w 0x115c23485ed0d12 0x146463645478712 0x25bc28187110c96 0x265c13782cb0a66) (w 0x113419f845f0f3e 0x1a2425f826301a2 0xe2422b84690bda 0x19f408d45038a8e)))) (q (q (q (w 0x1e7c50585ed0a06 0xcfc22f87a51536 0x35408980d1089a 0x10cc0ed411b800a) (w 0x19043248b050a07 0x1a2c0de86010a67 0x14645f545478d5a 0x248c2a3892d0e22)) (q (w 0x24443cf89970596 0x11a448f819f10a2 0x17b4131826f089a 0x27341d081ea833f) (w 0x98c344858d838a 0x2e6c081458f8bda 0x54c02881b71616 0x86437881ed03ca))) (q (q (w 0x10c43248387043a 0x162c35681db077e 0x19f430d826301a2 0x2b8442b45e792a2) (w 0x2f642978b1909de 0x11a458285e712b6 0x163c4a8867d04de 0x98c2f686890a2a)) (q (w 0x44c0cf856f0b16 0x46c002858b01aa 0x19245c581e48237 0x16a41df8431036e) (w 0x14bc4b781db0b12 0x2c1430d82630b16 0x144646827a833f 0x54c58c8103055a)))))))) (q (q (q (q (q (q (q (w 0x193c33e896f17b2 0x9bc234858d033e 0x282c3d486ff0e3e 0x1134068845d0f3e) (w 0x67e2c582630a2a 0x98c21a8689097e 0x44c23484570bda 0x1e7c4d6855d01aa)) (q (w 0x280c40b89c90f82 0x34408d84e308ba 0x151a08dc005089a 0xee442c85ed04c6) (w 0x9bc22684690596 0x44c3308389129e 0x151e002811b01aa 0x19844a7856f1241))) (q (q (w 0x46c06a85470b1f 0xb2c621895c8a8f 0x2164488879f132e 0x11a44a78967196e) (w 0x19841c4826f089a 0x44c00285470b1e 0x10d22a3c11b01aa 0x1f043cf89ad04c6)) (q (w 0x117450188171392 0x10d622680d109c6 0x2a9460f8b050a5d 0x10d43308967189e) (w 0x11a408d854709c6 0x354089800504de 0x25b438d829e8237 0x24ac18a84690596)))) (q (q (q (w 0x9bc3cf89970ade 0x117c33081d6853f 0x44c226856f053e 0x14068811b01aa) (w 0x2c2c20187de853f 0xe1c10c81e5036e 0x25b41df84310c92 0x163430d8b0503b6)) (q (w 0x1ab42c582630a2a 0x27142f885230cf6 0x9fc495866112ca 0x354089829f12b2) (w 0x310c4b6429f8236 0x24ac22684690596 0x117c3cf89970ade 0x9bc226856f03ae))) (q (q (w 0x46c06a866101a2 0x2b844314403800a 0x67c582832309ca 0x259417f8aa504c6) (w 0x26042f889c50cc2 0x1b1c1828882833f 0x24aa21ac5190a4a 0x100c4ac827f033e)) (q (w 0x14089811b053e 0xdac63140d581aa 0x1204220411386da 0x2c944bf40d581aa) (w 0x30020cfc5230237 0x14640cf41238246 0x9fe388897e833f 0x336214fc5190a6a))))) (q (q (q (q (w 0x165c30086ab063e 0x28440cd827b0cb2 0x4f417682ef0242 0x24a41de80930282) (w 0x15c02f86f30dde 0x2fc4c9810300a6 0x1eb438f87310dfe 0x31b427684dd0f6a)) (q (w 0x243c226867b17a2 0x33b4430800501a2 0x24240a981cb1082 0x23c40988881053e) (w 0x14e00080d50762 0x25fc58c8b091005 0x23c4484846900a6 0x14e06a80010762))) (q (q (w 0x354029866712c5 0x2f4413f40538002 0x14c05fc4d50ae2 0x4c44848881053e) (w 0x23c400280d101aa 0x44ab80010762 0x14940cf888080a7 0x98c30a81de8243)) (q (w 0x72e58c8908833f 0x135413fc19f0d55 0x72c0d88a0d06d7 0x100e090846905b2) (w 0x2edc0e58bf71005 0x13945e88a0d12fe 0x344090840310c2 0x23c4029812188d2)))) (q (q (q (w 0x35400280010762 0x35603781ec80a7 0x1eba113c17f044d 0x280458343b19406) (w 0x110614580708807 0x8420d6c32f0359 0x2efa197c2850f4e 0x18a42dc45158cfa)) (q (w 0x151e30a82f88a5f 0x11021a0c3411199 0x18a4323458f839e 0x270c2a386408b73) (w 0xa122a3cb630c4e 0x17344a745e7821a 0xa3403845ff9162 0x182661e8966851b))) (q (q (w 0x228a327c6671651 0x259a32cc8cf0b9a 0x151c45f86670b9a 0x193c45a469b8b7a) (w 0x1b0633388b28c9f 0x2bf2365c1c51451 0x9fa370c12700fa 0x255c4dc8535017e)) (q (w 0x34432f81211212 0x2fc0e5897e817f 0x197c234828b1176 0xb4c53040bf93da) (w 0x179a13fc65f017e 0xb1c13f88bb1466 0x197c4b580bf05ae 0x1c2658482108dff)))))) (q (q (q (q (q (w 0x2faa387c4451621 0x7ac14f8051134e 0x24240df81531372 0x14c4eb85bd0242) (w 0x1bfc4b8827f1176 0xb645378803058e 0x197c05f82d311ae 0x3f41b58bcc80a7)) (q (w 0x19dc22680d11146 0x64c5c840bf8da6 0x98c1958153033e 0x1b4c05f828f1146) (w 0x134415540bf889a 0x64e02080728243 0x2334131819f17f9 0x2fc14788a3118e))) (q (q (w 0x19ac14b80010b7a 0x1a6c2df864e817f 0x151c46d427f8d82 0x16f42df828f11a2) (w 0x199c4b3429f8002 0x19ac234829f0396 0xa5c05f800104fe 0xbf42bd8878817f)) (q (w 0x1bc419186ab0c92 0x16f40388263033e 0x148c29a82970002 0x229445f427f817e) (w 0x9fc05f8519052e 0x2ff42d8429f80a6 0x72c0cf82fd125a 0x16f4234826313e6)))) (q (q (q (w 0x14c13f80bf0002 0x6fc15240bf853e 0x1444d388c48397 0x8fc3ed81eb02a6) (w 0x16f40e5860d0c82 0x92a13fca6f0002 0x10405880730e1e 0x6fc3ed81eb18ca)) (q (w 0x148c0e5860d0c92 0x42de827f0a6a 0xb5c401807113ae 0xa5c16982d9058e) (w 0x92e20188be8163 0x1834320862f1955 0x200c12589d70396 0xb5c14b80010b7a))) (q (q (w 0x2fc05882d3058e 0x199c47e40b180a6 0x14c000828f017f 0x14e33580b10712) (w 0x23c2058c3770a5d 0x2ae4478424b851e 0x16e2029c0530cbe 0x19ac029427f8862)) (q (w 0x175c2ec892880a7 0xa962188cc4853f 0x1c62163cb5303f5 0x176405842d38962) (w 0x63e1ee818e8163 0x1fd21b5c67b18a9 0xccc16e43778ce6 0xf762478c4c85bb))))) (q (q (q (q (w 0x2f7a201c45318b5 0x19e442f44d18cfa 0x51e24281468a5f 0x16321b8c33106e1) (w 0xcc408945478bbe 0x16363678c268227 0x2b7a2d8c67d1645 0x1b641e545b98cee)) (q (w 0x7ce24781f28797 0x249a0e9c5c103a5 0x1704268460d8cfa 0xb5616c82d489a3) (w 0x235c244828700a5 0x1044443464f8cbe 0x193a34dc5d51862 0x1fec455464f8cd6))) (q (q (w 0x21a42e6887a8d83 0x22c42e389508dff 0x1b042e588b28e1f 0x171c4b746c18ff6) (w 0x16fc4b74719917e 0x16fc468471d92ce 0x274c4a84721919e 0x1cee2918bce8e6f)) (q (w 0x193c243829500a5 0x193e538864880a7 0x248a39fc5a308d9 0x25723a0c5cb0b7e) (w 0x1d063a089210b8a 0x1d260e28a010509 0x23223aac29100e1 0x604385475f8cc6)))) (q (q (q (w 0xbe01784668ed7 0x4440a58c5f0165 0x52e2ee82f68223 0x79463282190369) (w 0x8de11b81fa85ef 0x311a3b8c28711e1 0x14c4f1477b838a 0x1e0614a8ab88efb)) (q (w 0x194c35a861b186d 0x26b44cb85230e76 0x1e3e19b89cc8e77 0x1e3c67581a71825) (w 0x7ea3d1c0f301da 0x5ec08847a7842a 0x1a4426541118106 0x279a0bdc52d08a6))) (q (q (w 0x1df402984cb851e 0xd7430d85ba8efb 0x265c4d6846f113e 0x1eae06d87ec8b77) (w 0x1dc20d9c4950365 0x71439d4771851e 0x27d446b47af8cf6 0x1fd60af886a8f9f)) (q (w 0x155a3fdc28f1275 0x3312414c3bf0786 0x2ca27bc4f70a0e 0x11c2283c02d004e) (w 0x264059485f88a6 0x25fc36b88f08133 0x1b7c36988f48167 0x17c49440b38166))))))) (q (q (q (q (q (q (w 0x6dc5f346d79082 0x12ec4e24869850a 0x6641a185988977 0x155618285548333) (w 0x39a43cc29511cd 0x10e42be48958182 0x58c6084439896e 0x9fe2ec827e912f)) (q (w 0xcc6198833308d9 0x25e216fc2df068d 0x9ac35a4333966a 0xd1e17786ba84d7) (w 0x227e2fb84d112d1 0x18943a5822d1751 0xeba44fc89f09a2 0x169a452c5e906a2))) (q (q (w 0x16aa235c65708d6 0x23a2235c46b182e 0xdaa459c8eb0b7e 0x24b21b5c4530e7e) (w 0x231a39fc96f0b8a 0x2a45ac8d10b8a 0x2d9245dc4310876 0xdb423748d580b6)) (q (w 0x240e22a84709203 0x282c1b28b87191d 0x16400f490b932e 0x6741a180d300f2) (w 0x23b462788b6803f 0xc8a02cc295052e 0x1644b4407995c2 0xe7c4bc405992f2)))) (q (q (q (w 0x16602c897112d2 0x126c4b88663126d 0x2ffc34340d3894e 0x1504240868908fe) (w 0x1a1e14788d28687 0x25c425089370ce2 0x251c06989530686 0x2b5c47640d392f2)) (q (w 0x19bc4694343852a 0x282c5414927851e 0xc36c84e3018a 0x2bc449b89750502) (w 0x19c40d5866b0e72 0xa5c14a88b711da 0x3e43bf86750bea 0x257c2df894701e2))) (q (q (w 0xd0c4a989270d0e 0x34c02c8979128e 0x2c142f682108007 0x23b417f8aa50d12) (w 0x27f459840d3850e 0x19844af833f04ee 0xd0e06885f509c6 0xd0c493c65f12e9)) (q (w 0x2586330895e8687 0x34c25a89250b82 0xd0c49249738b42 0x198c49b80d3096a) (w 0x34e2d0897912e6 0x11fc5ff8ab70b59 0x12cc2a086890d86 0x34c33288d28687))))) (q (q (q (q (w 0xc4b8834312a6 0xe02c8979128e 0x3c00580110efd 0x34e255847e80b3) (w 0x12cc1a1cc0b1901 0x25d436789530b5b 0x19ac46949738cbe 0x1b344ba8977851e)) (q (w 0x32024b9c97312e2 0x25dc4b8497b8bde 0xcfc5a349778cbe 0x2636204847e9317) (w 0x22da4d3c0f710fd 0x19e42d385c3138a 0x17e42fb837912d2 0x7322e1c35d0966))) (q (q (w 0x3442e18925093e 0x282c4e7866511a6 0x17d4350880f102a 0x302c45b45f98bf6) (w 0xcfc24f8a390df6 0x1bee0c285808bf7 0xad633282b511a5 0x282c2fd85c31249)) (q (w 0xad458b880f102a 0x13bc42e86fb11da 0x12cc1ae85f909aa 0x2584259847f12ea) (w 0x25a215ac663126e 0x281c1bc86850b7e 0x31fc4c78815124a 0x24dc27784a108fe)))) (q (q (q (w 0x1dfc4c3867110ba 0x1ce433780f912be 0xa5464088d311da 0x19cc2fa80f1051e) (w 0x170e4ba82b512e2 0x172c34288051315 0xa3c469866f12be 0x12ac2588937124a)) (q (w 0x25c433985c30902 0x251c0018973056a 0x19c449b42b592ee 0xcd22e1c6850942) (w 0x10ec1d580f101c6 0x16fc492896906f2 0x257c2e185bd0b96 0x281c343866f01f2))) (q (q (w 0x25c433983771042 0x17dc4bb89750686 0x14e423c805912e6 0xc15a85190a7e) (w 0x31943bf4059928e 0x25a413181c501e2 0x281c34285bd0b7e 0x14ac4af8b351042)) (q (w 0x3e407b887f0cde 0xa5c14a88b711da 0x269a15ac673094e 0x25c2199c3330a56) (w 0xad64a382b50cca 0xad2199c6ad0665 0x1a1c4a9894712e6 0x249a15ac00300b2)))))) (q (q (q (q (q (w 0x14ac33189371842 0x17d407b887f02be 0x269a1a1c4a512e2 0xd0c49245c382be) (w 0x1f5c41183328687 0xccc60d83008667 0x19844af86790bee 0xde44b4835d096a)) (q (w 0x146424d8c208667 0x198c23f8975126e 0xccc2e185f50cbe 0xad44b88343096a) (w 0xc4b9805912a6 0x3343754003928e 0xec05387910206 0x11d4481856b07f6))) (q (q (w 0x268c16288370282 0x1c7c3988a350f8a 0x2084412815f1356 0x1ae443a8853104e) (w 0xbec17e82f5113a 0x148c47d893705ce 0x16634586cf0cf6 0x13a4053c2bd1485)) (q (w 0x98c03c42b582d2 0xf8c03f4079837e 0xfdc32b846c80ff 0x11ec4434333974e) (w 0xd0e2da85b70c52 0x30c1548129022d 0x13cc4dd42a98286 0x25240a18c0887c7)))) (q (q (q (w 0x13cc2c089e100a6 0xa54471447b8cbe 0x170e02986690b6b 0x16022fcc29511c9) (w 0x17e20a1c4f30286 0x11ec2e181431812 0x50e279858102fe 0xe0a23dcbff0705)) (q (w 0x18f423f8bff058e 0x45409486ab0c2a 0x15f42c083c91812 0x14c2fc412989e6) (w 0x50c2c081890252 0x13cc2be844907c6 0x1aac0cf8c80858f 0x160460482a907c7))) (q (q (w 0xa3c46545c389e6 0x14c163866b0b86 0x11242e18188858f 0x50c279857d0b02) (w 0x197c4a441298252 0x111416380530252 0x132c094c4f30afa 0x3202094c12913c6)) (q (w 0xb5c5e9414398ca 0x232402988ca858f 0x132e147894885af 0x200a1f1c4f307c5) (w 0xf8c18dc31b175a 0x14ec38843e39902 0x20dc02f891a89e7 0xf8e1f187da8a77))))) (q (q (q (q (w 0x19ac4f2865f0ff5 0xdd423f45c38cd2 0x128463489288bf3 0xc8c15589d68bf7) (w 0x69c01082208c53 0x15c42bc847f066e 0xc74141819f0d56 0x4644848629021a)) (q (w 0xf8c09883b901e2 0x115c2fd402181f2 0x319403981ea8263 0x15e619f8b3087c7) (w 0x86484831b0041 0x232a18dc4110c89 0x197c33584118996 0x8601085c300a6))) (q (q (w 0x32022e1c6731299 0x12c42fc40218042 0x10fc66245f98a7e 0x161629f85848bf7) (w 0x25f2094c5390251 0x2a5231ec77d0d9e 0xdf42d9468789f2 0x3c419a46318c62)) (q (w 0x97c05d433581f2 0x129c486425f888e 0x32440278c748df7 0x1dfe19b847e809f) (w 0x23923fdc49d1791 0x2f6410848058002 0x221e17f86f103f2 0x1f8429dc53b0d65)))) (q (q (q (w 0x18940648153030e 0xd40db8853110e 0x9bc14388e315e2 0x168424989330712) (w 0x199446447e18cbe 0x2b8419247e18fc2 0xe7c49a4887830a 0x302c45647e18fc2)) (q (w 0xa2c2348389097e 0x1f863f086651192 0xa1c471805910d1 0x197c332893d1192) (w 0x24fc29184931266 0xb2c22040598fc2 0x11a41c486651192 0x24c202cc059126a))) (q (q (w 0x304a249c059011a 0xa1c47145dd8bba 0xbdc320486984c6 0x21a60db861b10d2) (w 0x21d245bc4690295 0x1ecc471871b1952 0x1f7e49887df050e 0x1f7c312886909a1)) (q (w 0x232445b89350bda 0x16424988ad0cca 0x24cc1c487e1127e 0x124e2598c0a80b3) (w 0x3312268c5ed1409 0xb5a3efc54f0a92 0xd841c942d78cd2 0xff44f447e1974e))))))))) (q (q (q (q (q (q (q (q (w 0x22de204838290d3 0x169a484ca2b08b9 0x16021a5c5a90696 0x13c42c0490d87ca) (w 0xd2a4a3c539124f 0x26c570434b8ef2 0x25862528bec92a7 0x11ca4b4c53917fd)) (q (w 0x31f24b9c64b0ca6 0x12c57849758892 0x269e277898e92ef 0x29fa032c0650131) (w 0x1bf413d86550cb6 0x19562e686848133 0x116a37ec4e31301 0x23be4e4899311de))) (q (q (w 0x16c02a867d1215 0x26ae331893e9217 0x7dc10682190b35 0xbe019802e8b37) (w 0x6d2019c25115c1 0x107455542518b36 0x3c457349b18a42 0x142427c800a936f)) (q (w 0xdf61be8acc9377 0x2eea4e0c4fd17e9 0x13a462549c38db2 0x7924e3c6d902d6) (w 0x129c4bf49cb84c6 0x130a4d5c49b1356 0x179432444c38c2e 0x148c5bb49d38c1e)))) (q (q (q (w 0x126c58949d78d9e 0x2d2c1ba800a93b7 0x102c1f28cc493c3 0x13c466249eb899a) (w 0x90e12180a293db 0x2302120c24103f5 0x10dc66249f18522 0x3d4077877e93f3)) (q (w 0x13940508c9c93fb 0x39e00380e6940b 0x331250dc1811711 0x4a440880af17ea) (w 0x17ee21985fa8253 0x3e450ec0f10fd9 0x182c07285809447 0x14e42fd40e59022))) (q (q (w 0x231a2c0c5810b0e 0x234c2b780050b82 0x198446786631192 0x16b446588d11902) (w 0x297402f83988c17 0x12443428a2b900e 0x112446388131062 0x234433c841b088a)) (q (w 0x11a416b88d90d9a 0x191c10e82409467 0x28ca120c2a70c92 0xcac1208445116a) (w 0x182c46b82630652 0x2da40914a339902 0x267435186a1055a 0xddc413881f0e62))))) (q (q (q (q (w 0x336409b86010c36 0x14d41e888c704c6 0x6140bf884b10d6 0x1a2c4688c811466) (w 0x11a416b88d90d9a 0x27b2091c60b11ae 0x12ac2c088111382 0x9a41b483968b03)) (q (w 0x18fc12981da93db 0xc7418f832e8c7f 0x10ae215860a863b 0x10ac25982cb0c15) (w 0x116a165c3891902 0x205435b89cf0c9a 0xb9c54886a5103e 0x1a2c1958329055a))) (q (q (w 0x18043e0864e8857 0x1a2c22d8a731392 0x2262305c33f0d9e 0x14ac435817d0ec2) (w 0x54c305864d173a 0x232419f861b0856 0x198433188cf079e 0x120413186cf0d16)) (q (w 0x277427485ed0d12 0x192430085788c9f 0x25843d2841b0fa2 0x170419f880102d2) (w 0x198433188cf1192 0x207e4ee84e90bda 0x2334367864f11a2 0x193e13189dd0596)))) (q (q (q (w 0x57c4b08a530b19 0x120436786790b82 0x138c19f852b0d12 0x19342c6489993ba) (w 0x186c21581530c16 0x138c44c88d1079e 0x198c46788c9067e 0x2994435852b0cc2)) (q (w 0x1a24240864f1096 0x233436785ed04c6 0x2932305c9dd0596 0x182c46b464f84c2) (w 0x20c421489608c17 0xb544358a1b02be 0x17b440f884b14ca 0xb2c46684e304c6))) (q (q (w 0x23241c4870113ba 0xe7c46885c10cc6 0x29b240fc661119e 0x1f6450185a90c9a) (w 0x15e438281b70fa6 0x192430d860105ee 0x1c162c485c10c8e 0x1f041cd81010ac9)) (q (w 0x28ec1cd41018f0a 0x272413b80ff01fa 0x1c04382841b0202 0x234446485c109c6) (w 0x302c1cf84810cc6 0x23341c485ed04c6 0x277433088cf0596 0x98c16a8b328203)))))) (q (q (q (q (q (w 0x2724050884b0bda 0x19844ee84e3119e 0x1f440cb8c449133 0x3fc13b87a509a2) (w 0x22643c2839b00a2 0x138c46785890b82 0xb2c466849713ba 0x11641c486610e02)) (q (w 0x207a24bc6631192 0x236c08084970ac2 0x235c16588cd0c16 0x125e0fc82108203) (w 0x125c570862f1549 0x1a5417f839f0646 0x94c108456193ba 0xe7c17f85610c17))) (q (q (w 0x1aec0a98a688ac3 0x21ac12e852b0856 0x1b3c17382fd021a 0x19340a6442b89c6) (w 0x138c367858d0ace 0x564386884a829b 0x536295814d02a6 0x53443580f7097d)) (q (w 0x10ac10885d70d12 0x233c4648a2f067e 0x27743308663160a 0x236c16588cd0712) (w 0x19120a6c61b0ac2 0x10a4300883104ce 0x57c5ab8c210836 0xe2451786cf0a56)))) (q (q (q (w 0x21aa108c8c909c6 0x184108842b81ee 0x23341c4814d0e02 0x277433188c90596) (w 0x23442e4856111b6 0xf3a108c6611146 0x2334108881f8bae 0x2f9a108c14d0596)) (q (w 0x99c45c48998916 0x159c418886b02a6 0x22e6245888b07ba 0x18145c386930371) (w 0x265c4d681990d4a 0x1efc4c9899d122a 0x22640e888b90f82 0x1b3c34588d31186))) (q (q (w 0x16242e4867b0a46 0x6043b08a3c8333 0x13a4425870d02a6 0x198446780610332) (w 0x236c29189dd0d9e 0x232c409848b0ac2 0x23442e483890422 0xb2c466814d103e)) (q (w 0x40646b81011146 0x536291848317a1 0x2f320ccc75f11ad 0x138c226814d01fa) (w 0x19ec4ee86cf0332 0x231c55b88cd091e 0x2e4207ec8d70202 0x27520ccc4e3089a))))) (q (q (q (q (w 0x74646581b9896a 0x235c08088c701fa 0x3f429181d081fb 0x4044638ab7119a) (w 0x4842ab40fd91ae 0xc8c3168179170a 0xbfc36286c7064a 0x2b8412982d48243)) (q (w 0xc1c33e87f90242 0x275446884b51196 0x236c2f58661073e 0x231c55b88cd01fa) (w 0xc9a07ec8d70202 0x154c0fa410195c2 0x74625a89c48243 0x8464d086531721))) (q (q (w 0x212c2748a6f0936 0x233c2e084588597 0xc1e4698661000a 0x10aa192c63f0c91) (w 0x94c57043278a56 0x94e532817918f6 0xce38580331711 0x2e0222cc38f118d)) (q (w 0x19fc63345578db2 0x295a0e7c0fd039e 0x38c19a45618876 0xf322e4c379195a) (w 0x98c0e280f118ca 0x3314311863f8f02 0x1e742e4843b0816 0x19b447e87210cb2)))) (q (q (q (w 0x19b447e440b8b7a 0x2eba205c40b095a 0x105c12145c988f6 0x16c02a86ea8487) (w 0x188e22288b4882f 0x1b4c375c6c311b5 0x15dc2bd81288ebf 0x16cc45a412985ae)) (q (w 0x1acc40447618b7a 0x14ac5f147f980be 0x231c25484d50836 0x1d7c20484310ec2) (w 0x27ac2068129119a 0x4a64f5840d0dd6 0x27ac094867319a5 0x3272094c2d70856))) (q (q (w 0x106c4638393067e 0x6bc39046eb86ba 0x1e9454d86ea8ebf 0x23244f58a0508fe) (w 0x13ec42588cd09ee 0x2bc1f288c7198a 0xb5c33f84c7017e 0x233427b88c90932)) (q (w 0x326a05fc129015e 0x62a375c6d30dbe 0x111c3c087db01ee 0x331405784fb017e) (w 0x2fe1f282d70252 0x3e42de863f0e41 0x98c03681ec8253 0x4a40d7864f0896))))))) (q (q (q (q (q (q (w 0x16f407880f9079a 0x2fc1f2850f0792 0x4a63c0867f18ce 0x21ac225c1f511b5) (w 0x113463681f30a46 0x265c3c081291196 0x135420d856d0f7e 0x236436c851313d6)) (q (w 0x2fc46488cd0932 0xc844a981508253 0x19fc633826105fa 0x23040af886b02a3) (w 0x54c0b8883102e6 0xf9428784cf0252 0x233405f89eb0a26 0x13c1c041298d02))) (q (q (w 0x13e45a88fd1922 0x212c5378165081d 0x135446385fb09ea 0x121c09484491062) (w 0x111446488cb089a 0xb4c66243818252 0x18fc2fd42d3885e 0x231c2e888a3038e)) (q (w 0x4a4311838105a6 0x17ea094c5bd07ca 0xb4e09481c789e2 0xf94662840d0ba9) (w 0x22d446385d11146 0x1ebc3df438191fa 0x13c46d85230ac6 0x174445183810792)))) (q (q (q (w 0x135420d88c7116a 0x2fc46c86d90b7a 0x232c16988cd091a 0x236a027c1290816) (w 0x16f43c087af0a2e 0x20c40b5856d0f7e 0x13e4425804f088e 0x236436c841b09aa)) (q (w 0xb4c466848d017e 0xe06094840b1196 0x4a41c0866d0cb1 0x22442d18aaa8703) (w 0x30545af88db0a46 0x1efc4d685c71146 0xd4424686d90ada 0x27d420588cb119a))) (q (q (w 0x1c84223883102d6 0x13e4425838111a2 0x23644f584d50836 0x4a416988cd017e) (w 0xf9402782a5009e 0x1a141ae8a2a809f 0x232c33986cd08fe 0x2bec000849d11b6)) (q (w 0x231c41884f11192 0x15dc22284490bf6 0x2fc46c89eb0836 0x174c62b4129809e) (w 0x180419c87011146 0x31fc1c98b3d13fa 0x57c4ce8a5d10d6 0x1a145dd87ff100e))))) (q (q (q (q (w 0xd7457d88db0ce6 0x131c46386d908fe 0x19fc4f584d50836 0x2324466804f11b2) (w 0x236a0b5c0bf0252 0x2eec33982a595f6 0x5ac223883102e2 0x13c4f584d50836)) (q (w 0x236409488cd0db2 0x5a4425416b817e 0x20c21c0c4f905a7 0xe04662841902e2) (w 0x1f142b1852b10d6 0x19cc3428bbb100e 0x13c1f284d50836 0x236409488cd0db2))) (q (q (w 0x2bea0b5c16b017e 0x5ae0b588db13d6 0x1f142b185230549 0x232c33b8685100e) (w 0x27ac26a841b02d6 0x4a446686d9009e 0x23220b5c0bf11b2 0x126446588c70f3a)) (q (w 0x23340b5848d0946 0x2332094c9eb0252 0xa96253816b838e 0x127446585cf118d) (w 0x15ec15288c90002 0x13c4f584a7119a 0x23340b889c2854b 0x106c22384451062)))) (q (q (q (w 0x13c05f88d909aa 0xa9409488d10cea 0x331426781508703 0x212c418886b086e) (w 0x1e040b4817102be 0x2eec0a983e513d6 0x13c09488d10cea 0x54615284d50836)) (q (w 0x11441b483610359 0x17c22e84630732 0x20c426488c914de 0x11242fd858101ca) (w 0x54446685770af6 0x1ffc40389c914ba 0x135420d88d30d0a 0x234433a804f13d6))) (q (q (w 0xe0446382a50252 0x2ebc4b488b681cb 0x233446d85770bf6 0x236407286d90d9a) (w 0x3961c08129017e 0x20c4425868713f1 0x2f940ba816d10d6 0xf9426a841b1776)) (q (w 0xa9409488d10cea 0x39446580011192 0x2fc46c86db009e 0x1b2431d832882a3) (w 0x54c43588c1060a 0x1b645dd8be502a2 0x135420d81c7119a 0x19d405f88d913d6)))))) (q (q (q (q (q (w 0x2324152812911a2 0x13c07288cb0002 0x1f14644816a82a3 0x236c3668685100e) (w 0x232c00088c902a2 0x234433a82a501ca 0x2fc46c804f0252 0x29fa027c4d50836)) (q (w 0x232446f8a6f089a 0x13542fd84f109ea 0x3f446086d10d16 0x2fe02788d713ba) (w 0x11fc64087890d11 0x3312072c3c917fe 0x2fc46580e5131a 0x13c46b83e513d6))) (q (q (w 0x127c46440bf8aee 0x102421780d3118e 0x232424f845881cb 0x27ac0728cc509e2) (w 0x13c46b857b07ca 0x71c55940e5817e 0xd0205fc0bf01ca 0x3964668c81060e)) (q (w 0x235c4f5857b071d 0x3944644129809e 0x233405f88db09e2 0x23342fd804f11ae) (w 0x546204899481cb 0x5ae1c4839f116d 0x2ebc0b58129118d 0x232c0a88cc517fe)))) (q (q (q (w 0x15dc05f88db01ca 0x235c1f289eb119a 0x18e436140bf809e 0x27ac02788d70d12) (w 0x7cc188886a81cb 0x116c2c886a10c96 0x1b74469844d000a 0x23442e089608253)) (q (w 0x12d4463870115f6 0xa4445181291196 0x276c3e089c9133a 0x198c46788c902e6) (w 0x1b1c07284810cc2 0x1b744f584d50836 0x230446b89dd017e 0x2d3a072c04f01fa))) (q (q (w 0x1014118868f18a2 0x5044c486bb0cf2 0x1efc398899d135a 0xbac2b487c90f82) (w 0x10ac34586dd0a56 0x236c26a841b11a6 0x5cc46b89dd01ca 0x13c07e88c1017e)) (q (w 0x2c5427c88de8253 0x19ec26a8c6d1192 0x1efc4ce89970a46 0x232c29185690f82) (w 0x135420d81730252 0x3f446080bf0dba 0x235c4ee80e511b6 0x198c28740e5809e))))) (q (q (q (q (w 0x157434a83e501ca 0x13c46b89dd017e 0x7ac1068748809f 0x1ebc0e28c1311b6) (w 0x39607e89f0817f 0x2732094ca311211 0x16f432c872106f2 0x1a544ee88d705ae)) (q (w 0x3dc16b416b8cce 0x152c2a88cc482db 0x3be07787ec82eb 0x1a544ee89f711ad) (w 0x71e14a88d6835b 0x3062106c69513ba 0x2bc2be4231877e 0xb5c46684450962))) (q (q (w 0x277425388d6815f 0x1b944f242a58d2a 0x23c085813c860f 0x42e23e82d6811f) (w 0x283c374824904d9 0xbac56d83d70ad6 0x8b436188db0a56 0xc0459585ab0c36)) (q (w 0x264c50589ad0f8a 0x1ffc3fe88070eee 0x230c36f86851012 0xd740b5838911a6) (w 0xde446885890cea 0x5841528667119e 0xb5c1ba810b015e 0x21ac34a89dd11ae)))) (q (q (q (w 0x91209ec83102da 0x16ac30d81b7021a 0x1a143fe8a0b0602 0x7ec5af88db0da6) (w 0x1aac08a8615170a 0x7844f084fb09a6 0xd740b5811d05be 0xde446885890cea)) (q (w 0x5b404f8667119e 0x42c05782a506f6 0x277446b82d706ea 0x27e09e88c10d2a) (w 0x1b0c46d852b060d 0x282c3e283010c36 0x5ac34287fd100e 0x19d41ae8667119e))) (q (q (w 0x584152837911a2 0xb5c1ba810b015e 0x21ac34a89dd11ae 0x27c425883102da) (w 0x228c2f78c06813f 0x27c3698c9a822b 0xdd408580af027a 0x1a544ee88d705ae)) (q (w 0xdd437580ae813f 0x1a544ee88d705ae 0x4f62f78c668217 0x27c22382670c8e) (w 0x1ff450583010c36 0x2bc152810b0d0a 0xd7433388cf06ea 0xde4468816b0cea)))))))) (q (q (q (q (q (q (w 0x1a544ee88d705ae 0x9140d688c0848b 0x190c10081e6835b 0x6b42f7826500de) (w 0xc042d5861b036e 0x1ffc3fe89931416 0x2bc152810b0d0a 0x19d41ba835d02d6)) (q (w 0xb5c1bc88d10b12 0x233c34a89dd11ae 0x11f404f84470cce 0x844fa409f85ae) (w 0x1a544ee88d7119a 0x277466988d6815f 0x73c08a410b8d2a 0x1354166884a822b))) (q (q (w 0x201c3e285670dca 0x189c46886750d0a 0x5ac32487030472 0x232424c86130876) (w 0x277446b80af0cd2 0x17bc4fb41ad8d2a 0x230436f8163035a 0x21ac21d8613022a)) (q (w 0x42c28c85530fbe 0x277446b82d711b6 0x3ba085c0af0d2a 0xa9405740ef81ea) (w 0x45609e80e281eb 0x1fb40af856b0836 0x27c16b80f101f2 0x3d434288070f8a)))) (q (q (q (w 0x19cc0b580af0da6 0x1a544ee88d70216 0x4f40b6886a827b 0x293c0f08cc4827b) (w 0x57c0b4886b1096 0x83446080af05ae 0x241c0cf8c66835b 0x1b9426a884b05be)) (q (w 0x12b446481ad0ace 0x83446082d7027a 0x3d434288070f8a 0x19cc0b580af0da6) (w 0x1a544ee88d70216 0xb5c057810b064e 0x236c19380ae81eb 0x42e16b80f51692))) (q (q (w 0x117c063808f04d1 0x1b41d78339040e 0x1c943f18c670bde 0x2ad426b842d0e8e) (w 0x159c2b583d70dca 0x264c4d687c515b6 0x1ff440387311392 0x23243f688090ffe)) (q (w 0x3c407c815f0d0a 0x21ac23f8481095a 0x19cc369810b02da 0x234c4618b4911b6) (w 0x233c0b5838905ae 0x1a544ee88d70cce 0x10c41f980af013e 0x11e416b408f81ea))))) (q (q (q (q (w 0x3e408a87ec815f 0x10c404f80af01e2 0x277407a82d7011e 0x153c361408f8d2a) (w 0x9ac35c409f8c5a 0x1ad41ff8392815f 0x15f207ac527083a 0x19345e2410b8bf6)) (q (w 0x1f0c4e48a0714da 0x128c2e585670f82 0xe6c01c836e822b 0x186435a855f0726) (w 0x1e443a587790fd2 0x10742b1403981ea 0xeec1bb40f58a4e 0xa744ce89ad0d42))) (q (q (w 0x26d431987ff0ffa 0x4f6339868b0d0a 0x26240b5c2e71869 0x5b633987bf135a) (w 0xb5c33b89c711b1 0x116a0cfc4a31196 0x26d2067c0cf05ba 0x69c2f341ad85ce)) (q (w 0x3c43f6806903c6 0x79e4f388d883c3 0x2362100c4e509d2 0x2b843ed8321035a) (w 0x6fc100884b0302 0x129c33f8c6703c2 0x166446741ad84ce 0x63c00d81e18cda)))) (q (q (q (w 0x240408980570206 0x1446481c511a2 0x78200dc46f11a6 0x65c08180d7003a) (w 0x6c51481e500a2 0x231c3c885ef0e26 0x159c1eb8c2f07ea 0x265c3e2846f0ad6)) (q (w 0x195c22a871f1326 0x1ffc3fe88071192 0x1a1400285b91012 0x19dc13188d31186) (w 0xd4466811d01fa 0x7617b86488037 0x54c2b5841b0cda 0x16f41318035119a))) (q (q (w 0x236c17f818c81af 0x3b43908c350f5e 0x102c46585bd0cda 0x2fc3af418d8aba) (w 0x6343f6806d03d2 0x63620588cb0b7a 0x16f40c6877b1169 0x10c05f418d8816)) (q (w 0x19c51489f48087 0x232c2de8043116a 0x1b643df818d0816 0x2fe0368cc88087) (w 0xf7422680431191 0x2322021c4a703e6 0x10c271818d8cda 0x2fc3f680f11196)))))) (q (q (q (w 0x10e04788d90b7a 0x5b42ab80d71191 0x1c8428b88db0a56 0x129c0bc886b02a6) (w 0x10a05fc185119a 0x233405280bf0266 0x23640bc886b030a 0x11340f94043811e)) (q (w 0x43403c40bf89c6 0x3c446540d78352 0x1fb433688c9017e 0x98c06b81ed00da) (w 0x10c0e181c50e42 0x5e4435808f11b2 0x10e2de8185119a 0x98c34d872907c5))) (w 0x10c45a88fd038a 0x2942de86830d02 0x35e3c0867f18ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,876630),(2,6235476935654773530676),(4,14362591365),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,4706088545150464936051577227116678),(13,144436189572537163295066652616248678143168503097843729),(14,70126110189793794040602790),(15,126034243265919892595023877),(16,16980385985),(21,110512261349521),(23,990910679572848773),(25,106113610784913),(26,15101075613),(28,10546973828371858761019766230875805328551557034634269403309323385030852654),(33,2241487620350648621265905395459209613600522257),(34,591805464962424588981524570308),(35,14966702223),(36,113260906135695),(39,121510062096436),(41,16979255381),(44,9187505485976468881481),(49,178283314408939000453610389508),(50,62871558931741709610090631),(56,1376296),(60,869299193029910685),(63,9887945740058032709636),(64,810735353900073012),(69,63475424021858710561358167717039784054),(70,1843241),(71,139101711269940),(72,4683326650489069047411050351887272877389676561),(75,127558852403366),(76,2596457942085776020266374077382676),(79,17114521807),(80,12544240884268099248157),(83,21270183535845799930424613608951644189),(85,869299193835233437),(86,99139628415845147576139784),(87,7748786679394007250475964538011726),(88,127007486189734),(89,1144050657679908961),(95,38690238445164649161334815),(103,56494339984084478408316045981397458950),(105,1013431976379195590),(106,8560194570494699405457),(107,54407602441381716334903313),(110,959366236432547868),(113,8560262142083443769477),(114,98964099989545),(115,810733704834072711),(116,309520676712115437334411517972),(117,292183169190859650092744548372),(119,968372886602547252),(122,871548477969045276132096204873),(126,106114952658996),(128,7121298993149788815517),(133,68010268698603397404065844),(134,12953575596),(135,4807188598122610153037415387267080),(136,68007944125088694094856325),(137,262474421489161483201370275844),(138,2596448041285876913300408279572512),(141,1117014764049907832),(144,1148536115432775837),(145,574473699764948415592690016308),(148,2596457950851078539823387001716756),(151,9150598490336890331256),(152,136352864346197),(155,1071980419862626473),(158,1427420576919997585973801598206217451997659164),(161,1044958820420599941),(162,67405731857672160349945996),(163,3800484193329906098249),(165,1121523315171197097),(166,4685909894469455093780),(167,13208413748962578186278),(168,1148536666665394383),(181,15503532095),(182,874055489437137246407130816606),(186,8228216242956611608628),(189,15495837029652341907482),(198,125906161664052),(200,1139516821348941998),(201,109960827576452),(202,1144045712428376238),(204,2596457943597154669239189496922132),(207,4340881350169443610622839100776465),(208,10773348923201055662084),(209,869293694867439668),(214,2397592836739876138568338459888939075539542068),(216,139654620700759),(217,136352864346199),(220,16711868617),(221,35667038312794351708192788),(222,309521886043736398337828888605),(227,136351521972276),(229,70126110063690805383889065),(230,102762421323925919114010644),(231,106114952101929),(232,136903627710633),(233,59489605696771159777096836939048624165),(234,1148539962448511135),(235,9298185943824139460677),(236,115457138711705833821421599),(237,1144045712428351662),(239,106115489988780),(243,98964368687156),(247,115458540668760137436684319),(248,136350113235064),(250,1148539963723473053),(252,1135011022027219100),(253,12483674284),(255,12544348986602209058845),(260,269902967459890680502558244892),(264,21270183501183478830433965913923649556),(274,115457138711704186634248239),(275,1013416031648293023),(277,108203214755541699262930991),(280,1144037465621373086),(281,124825649438156246720233486),(283,105015844151468),(288,1044949475578585264),(289,131402243891334),(293,136352327270453),(296,76775349870732424527519876),(297,12953313437),(298,7674633752569565028492),(301,869291495843684413),(303,7416370328337436999816),(312,1032478869355378394698168442901),(315,102762421346446116274118676),(318,103065280049201673126322246),(319,127007486189744),(324,1008911877768216629),(326,11275280437),(335,128108607766600),(337,32038858743756181790359570),(340,12684894363),(346,316950433490362762367823421469),(354,316950433342788808128879845408),(355,139102986444973),(357,29910794278009209774775722931263012896),(361,810733701343641633),(362,77077581316609641717039261),(363,139102583685172),(365,9372022476213258363054),(368,21270224100671354205007912149505785888),(369,1013431426018943123),(377,1071984270166909129),(379,71637415128336662732808358),(380,140200686117036),(384,108203214782563847118823494),(389,1035945575865442438),(393,140202632118431),(395,38388006895679902000398401),(397,1062963875161890992),(398,1035934029046939809),(402,76775497453693314849685697),(403,7932910669453532586036),(406,80273342496835),(407,1035934029919518888),(408,12618104422856315822147),(409,59489889687644719326815724927789424710),(410,14430019716),(411,109411205955716),(414,107599010100150317097787465),(416,1121495269704794164),(417,1044962121707225254),(419,115457138711697587953852447),(420,127555160875089),(421,65970200685651656059639037635917889608),(428,1026932878649892996),(429,586853704731496090487578239174),(435,1013416031178530975),(437,520008283748476679030181297572125786964055),(440,262474119257666047147497807878),(441,1648386740299874350),(443,14093884498194371297374),(446,1040455223477985487),(447,314470019275912684101863923791),(449,1035941177416278150),(450,2190757759251544668348219971371016),(451,1135037413527748780),(462,8707894637619850805385),(463,17114800359),(465,1071986468787191953),(472,129660873218382780596396061),(473,574473094970082798742581878982),(475,1121523865598214217),(476,123708011520157),(478,15053020595190753755202),(480,112709740839044),(482,140204712665257),(483,113809252466820),(485,448172077617814162800781205577),(486,120406322233476),(487,1121527164670107745),(488,4722911475055714820169),(490,1008892084881104917),(491,106390194929471083827011616),(494,12987084341976316436511),(495,123153356161076),(496,13355860100),(499,130857454641328),(512,32947139744644019507281964),(513,12618104421207048380447),(515,126941269766614630185615374),(517,7933059317379904643124),(520,136353804615766),(522,1035950524204638342),(523,1787969188669833225),(528,1121519467081941192),(531,10330573038178879569937),(533,118209580007454),(534,262470492148165809933201719312),(538,77078319028708663815299159),(540,8302034753247149400265),(544,1376309),(549,67102504242559725721337908),(560,63140865368410444705342629295335899156),(565,4081523676618269334249033518881381549005717574),(567,1540282755513507910),(570,1540284404713701407),(573,69521425955105635424600263),(585,136904298913961),(587,76170812993783389530423452),(605,136903493492905),(609,1044947826982125741),(613,136353803845685),(616,1121502421430075528),(624,871548476862200095464049188896),(633,140202833830081),(635,9335047913926496256052),(641,9372022476214332170414),(643,7674732831760427630725),(646,126035239624313445773123661),(650,108202919607636519910301769),(651,17114652865),(655,871548476862213607912533917727),(663,115457138711704185628008527),(665,9372008966515297362096),(669,1072120154468925089623212032020),(675,1040450824424521897),(682,140201625657503),(683,106390084357094682296754208),(684,9371954918371362455710),(688,1044961021390299312),(695,136904298799273),(700,107598382910852910686052425),(704,8302003224199252148276),(706,8302007728900203085969),(710,2576175540340953888138649257287712),(711,434217),(717,1144041864137384101),(726,16711950551),(727,3800443658184346378260),(728,272378244514564324466952429638),(730,116561118437460),(733,1022608294040702414950687768663),(737,1144031961217425494),(740,631418941461512557183219908808),(746,130857387729065),(750,1121523312151003272),(752,1261083218116083732),(755,12953419942),(761,9150634525732254580777),(764,123709488226505),(765,1013429776953016372),(766,38388007003775089955758153),(767,8412724196295184293984),(772,9371972902526926135401),(773,1035934029919428776),(774,8296352310013491277394382894022660),(785,69521536604025633131798580),(786,13208332683068834390054),(788,869299194304995482),(792,1148545463832207567),(793,38388007003775639376035900),(794,1013416030843027613),(798,9150166094738910617687),(807,8560158537849054044293),(810,113643749955258444944179241),(814,15790962431127678763058),(841,115457138711701986000478267),(843,38388006895680449608409117),(857,1950107019310694408),(861,14093889002892771967038),(862,13023977846617617973310),(864,1026930677478531177),(869,1040442027794571400),(874,1135012667871715449),(875,1117002668415320073),(880,3166850113202627106908418604445470220431294481),(881,1751936540138848260),(883,127558852354119),(884,314470321470415540720478142508),(886,1751958533056086060),(887,1823994134176776196),(888,12953551008),(889,1842008532686258180),(890,9924825742699498405954),(891,1769972931565568044),(892,15384998937023700566036),(893,136353669718105),(894,9372080965826292457557),(895,8412471989218493407262),(896,8412616116498780954676),(898,21194316309395565283240072464476159647082806321220),(899,15827878424078424137813),(900,140203169136808),(901,106114684551325),(902,12953321629),(903,8486511172590022500448),(904,17114579137),(908,9371981909726180876393),(909,12618144960200697258015),(910,9371981942711529709673),(911,3547417),(912,8486529193585601749044),(913,37480722203628425615786021),(915,3416349),(917,3547421),(918,8560302678878136598664),(919,14056995511447354933336),(920,3547423),(922,3252517),(923,8486529217774857560160),(924,106115557138601),(925,68626101373402802420495594263434428503),(926,10330573013988818427912),(927,9371981927318366920809),(928,1035953272043544681),(929,3547433),(930,114852675792889671651393581),(931,14352044320389790793794),(932,140203236098217),(933,14499618272979467206722),(934,7121298999746992775313),(935,1842030525603495980),(936,14942340130748496445506),(937,3449189),(938,1376321),(939,129661352860747545828704270),(940,130568047225458517709733902),(941,124826092304153396034289690),(942,3416373),(945,62871263824369476659413128),(947,3350841),(948,1121523865598214344),(949,106114684526737),(950,3350845),(952,16644571189),(954,1044931881915940873),(955,3547457),(958,2072663),(959,8191327264453851922564),(960,12886376569),(963,124825649627337670391423046),(965,3449191),(966,126035018123768025208995866),(967,8560329674633686073476),(968,14610298737421724516418),(969,10330573038178678243345),(970,1026900988382969956),(971,900800198816596040),(972,954843394345042004),(973,864771401797632064),(976,1071967223843987592),(977,8560329686729857687688),(979,103916332499109),(981,64381941429492603098791988),(985,3514711),(987,1134987379439861884),(988,1143994578694602878),(989,963850593599782998),(990,1035908187637710950),(994,3514721),(995,1008886589873487968),(998,703177750965524787600768081940),(999,136352328220724),(1000,3481957),(1003,3481959),(1005,16980123808),(1006,8302007728900270194847),(1007,9408843898519966613556),(1008,59489605733910268203474826212166672452),(1010,269902968788186869195566759980),(1014,810728206269186100),(1017,972894623742074901),(1018,810734800855269409),(1019,657604719426961424),(1020,13909241388478532583441),(1021,812125239614630480494455209992),(1024,1531277205324726301),(1025,139101174472878),(1026,7896071221203576725568),(1029,1117012568181407864),(1030,8302007721203017785480),(1032,1013428677844263072),(1033,8486403092793753395252),(1037,3137889),(1038,1148547662855143593),(1044,1008928926440464542),(1047,1013431976714756297),(1050,8052963399303364421297108674953220),(1055,7221260807318735326679160785797124),(1063,9371972920119111884869),(1071,12618104422856517156951),(1075,1013430876733251744),(1076,2150170653798176453410861072367660),(1080,711649014467035166),(1083,1144031963700273247),(1084,123158188204128),(1091,1013416031782551709),(1092,12101532540045925842961),(1093,12987084341976450539537),(1094,8412616104406569263134),(1095,9408974512256620175567),(1096,14093884498193632993367),(1097,316950433490394291414177030221),(1098,98966516703364),(1099,871548476862218111512295776287),(1101,12618577314011329257554),(1102,314474553264218049226603929629),(1103,487322567291501352247799435107966036549698),(1104,38690312137563702422913053),(1106,69218862422772157221511304),(1107,8117540287063193264261),(1108,1144052852475240513),(1111,140202833731774),(1113,8486529200182671515712),(1114,8486403092796035375156),(1115,1035942826683719814),(1117,119860794826885),(1122,1540297599323136085),(1130,99135754586078869688205317),(1135,810733703222796349),(1143,8458022326779689468425633375223844),(1148,1013431976714764495),(1150,8412616116501197168692),(1152,12618036868861905264647),(1153,12618104422856315822099),(1157,8376892688969767052955846304923657),(1158,8302034751047857709216),(1160,102763306749625409194074141),(1164,70126220946839223790018693),(1171,8302034752697594978464),(1180,8302030241949530955840),(1187,8302021240249378316448),(1194,1376377),(1209,1540298698432110662),(1210,1013430876934512785),(1211,17114341511),(1213,15638208713),(1217,954873080286290009),(1218,99517413433477),(1219,846776247090651269),(1220,115457138711705835902058558),(1221,13134563722822712729673),(1223,3671433088694405910588113621262409),(1224,21270224038767098501326744444605825044),(1225,3416421),(1227,3383639),(1228,47522051017481406482645614444041871364),(1229,1144006670839177256),(1230,3416445),(1231,115154907121677145612091424),(1232,2596457951153457591200931113533472),(1233,2596457951153199336783898911285280),(1234,544759509646406076895413289100),(1235,3671433088694405910588113151402013),(1236,1540282755513507891),(1237,139646433239129),(1238,3383679),(1239,12147720312),(1240,316941969755201818707733561376),(1241,8006697641899207491636),(1242,38388007003775639510253630),(1243,139652406214782),(1244,9150310206077084893214),(1245,995412629462950021),(1246,1589822351414583366),(1247,12654862798066708676628),(1248,1013428677710028960),(1250,136903694819497),(1252,3416405),(1253,1044941227764793508),(1255,3449173),(1256,4523514670462009017169062422265996),(1257,1031438677635891369),(1258,16711876809),(1259,314474552489432276835808804896),(1260,8117540287063462060180),(1261,106390195055573522459525152),(1262,136901278269492),(1263,16711122996),(1264,981902929958609095),(1265,16979525716),(1268,262470492037476332793191841836),(1270,556756452740108148804240733089520731463688),(1271,109959216431156),(1273,106115624304809),(1277,1116972980930379896),(1279,2596388617443576038981975849304084),(1280,17114325164),(1281,3514709),(1283,3449209),(1284,14020097521897922011165),(1285,3383655),(1286,35666780080896968118411284),(1288,1819512527466643500),(1289,12953493664),(1290,126035128849273411341033549),(1291,21269757543345609902387198359876403208),(1292,1071984268623323333),(1293,106115489833105),(1294,968372884924825652),(1295,8560158544446727987336),(1296,106115624149152),(1297,118209580662836),(1298,8458230324885248585012813404741700),(1299,12618117935304868028486),(1300,905329639316308104),(1302,940937193274485733610467500109),(1306,3449175),(1307,3137879),(1311,2535600813381616266739538607964192),(1312,64079746868077093224218708),(1313,2596457951153051749319410840993824),(1314,2596457951153051740310012026126368),(1316,2596462895357238023783994054197280),(1317,103064763441275221303656456),(1324,8412616123095850721344),(1325,102763306790159455443656724),(1326,3514697),(1327,130857454665901),(1329,38388006855147505152696351),(1331,9298230997419579539660),(1333,138552894587004),(1334,102762421323925919114084425),(1338,7708157487304587147752997806112788),(1341,871547570167862407739535269919),(1342,12581255987749882396732),(1346,106115557138606),(1348,136353871233054),(1349,103915996954781),(1350,7084401004151520624668),(1351,14020102025497214083132),(1352,1032480683002335215376782622780),(1353,21269757543345609902387198360010915872),(1355,8781442908838572581009),(1356,900805693085909013),(1357,3481929),(1358,1481732658064162824),(1359,105563586043937),(1360,1535775853592608776),(1361,869298093987987615),(1363,27808540860944494350204936),(1364,3449113),(1366,106115624304815),(1367,1040437078246555688),(1368,12544222869320035377220),(1371,16711950537),(1372,105565196853312),(1373,15503704239),(1374,102763306749625409193877524),(1375,12544348968460132958237),(1376,77078171589914098054824056),(1377,2150128559605231334346751075393563),(1379,27808540860936797768810504),(1380,3121509),(1381,13171551798108588179516),(1383,257518127491198472072242298888),(1385,7221379649562506678158902086107156),(1386,136353871331448),(1387,140202833797313),(1388,981897982156210240),(1389,115457138711701986000461855),(1390,118210385412126),(1392,106115557081245),(1393,6896583826352857004366684597256212),(1397,1116978477548609557),(1398,3137817),(1399,855787295844065437),(1400,17114341542),(1401,103366240837765),(1402,1035937876733272169),(1403,9298113847197640368212),(1404,140200686035104),(1405,17114652894),(1407,128452205653178585480462344),(1408,114852675792889670577651741),(1409,12581251484148241539132),(1413,108203214782563847118823462),(1414,140203236532443),(1415,8301827554674377588872),(1421,262462633392378466706752110620),(1422,14020102025497213886493),(1424,314472436684762495549257801748),(1426,17114579103),(1430,869298644079050780),(1431,1148545463832150192),(1432,13134568226422474448964),(1433,140200686092464),(1434,14093889002893308944478),(1435,123708011618463),(1436,12147720276),(1437,8560194582591139094664),(1439,63477776523861256272513163484692340768),(1440,108312969494662),(1441,74960817064825511073480744),(1442,1135012667871666273),(1447,33551602663459632861003820),(1449,15571148975),(1450,106115489988783),(1452,21269757543346214365297005674463756296),(1453,65289853509026811628535944),(1454,17114579116),(1455,140202632290476),(1457,140203236270257),(1461,106114683756605),(1462,1035925232349929606),(1463,1117012568382709880),(1464,21270224108098994440720193798900531232),(1465,9372080983420290474079),(1466,99139185693987378546917384),(1468,314474552489432276833996636191),(1470,119688342092277903713206338),(1471,1139538263033618577),(1472,106390195055573523063545888),(1474,12953534641),(1475,1540287703248609299),(1476,106115489857681),(1478,7674633752568625479820),(1479,70125667467949770584162437),(1480,2596388618048186536255428713775124),(1481,124826313813717562738720830),(1482,10810269458237556883522),(1483,7969916788280344584325),(1486,21270224100671354684636769964616515616),(1487,115457138711705835902189662),(1489,15503581343),(1490,136352864411737),(1493,7674638256168252850309),(1497,8560104498502151766149),(1499,136354877857879),(1501,2596448046424069914590413289291808),(1502,2596448046424069914591513069420576),(1504,113643749955258445078397001),(1507,140200685994144),(1509,12618036868861905264713),(1510,2596440612436604691930289309106208),(1512,38386863175029883761500180),(1514,13023977843319620042840),(1515,2596462895357311828775237493342240),(1516,140200685936800),(1517,21270102396305980740333672865468776477),(1518,874024357973937155575280009304),(1520,1013431976714739913),(1524,115457138711705834291388478),(1525,12618036868861905264725),(1528,4543774787472993519448473048547464),(1532,140202296926401),(1533,106390194929471084095537183),(1534,1062977070509400240),(1535,122060287959175),(1537,1148541614467653792),(1538,9408852908468268695711),(1541,16711876777),(1542,1148545462221480112),(1543,1062977070777794597),(1550,8523301078498788278405),(1552,314474552895283167754157989920),(1553,106390158162085375644442656),(1554,140202632405191),(1556,1032480683002357733374919475260),(1557,17114710188),(1558,105561438289972),(1559,871548476862227118710610714641),(1562,15503704233),(1565,871548477969045276132095819807),(1567,77078319204407881946759340),(1569,12618036865563303231561),(1575,140203236270249),(1577,8560081978854747472005),(1580,945889557894546081318735372319),(1582,2576128491667288936085707345477676),(1584,16712015912),(1585,262470492037476332790507159556),(1586,1044931881915957381),(1587,16644473000),(1588,136353669652553),(1589,139653412757623),(1590,1540295950055694421),(1592,65289669010057028514783365),(1593,12618144951954360123423),(1599,14020097521899533074524),(1600,1843368),(1602,13134550210374361653293),(1603,14020102026598940508220),(1605,15237474524030059561033),(1609,119688268305299409180672066),(1612,1639370194458026028),(1613,999898081778991156),(1617,999905232228958260),(1618,1135026966690889852),(1620,123708011520159),(1628,71335183659928803625992256),(1630,869283245211238428),(1633,17114341471),(1634,981897982156111924),(1640,1008905279020638229),(1642,60819442221795472743220150319228502086),(1643,13134550211474074664996),(1644,1062973220607885481),(1653,12819202207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236436c82c50035 0x232c16b86770a4a 0x14ac64d4133894e 0x99c1d1418f8a32) (w 0x38607087aa83c3 0x142442581691779 0x2ef20f9c4a709aa 0x7cc0ba886b02be)) (q (w 0x19cc20584a70da6 0x135428c866311ae 0x14fc27e8cc48403 0x8062668201119a) (w 0x3314103c3550669 0x80423385390a7e 0x8c41aa80ee841b 0x80c2ce423188ce))) (q (q (w 0x13644f486050d46 0xbb42b389a3167e 0x8c40ba886b02be 0x26b43e28b9f045e) (w 0x1ff44038993133a 0x129c34289b50ffe 0x1b34345820d119a 0x19b419c88d9119e)) (q (w 0x146410084670cd2 0x102c35688d31186 0x5d633188d70ce6 0x27a43028b310071) (w 0x159c1a984d9118e 0xcd417782ed167e 0x264c4d68a5d0f8a 0x201c34589b51346)))) (q (q (q (w 0x236446787ff0ffa 0x19a433683390d0a 0x11a446988c308ce 0x1b4c25386730816) (w 0x57c295866311ae 0x80620586848073 0x21aa101c66911b1 0x186c1bb852b01de)) (q (w 0x235c13285e50c86 0x80c63f8601119a 0xa5c44488a31062 0x102c1a88357118e) (w 0x135419c866311ae 0x2302077c8cd009e 0x21ac0be817711be 0x5de0a985670a56))) (q (q (w 0x5dc05d82670f01 0xd644188027005a 0xce436983891112 0x2872013c4a70c66) (w 0xb646380f906a6 0x274283817d0f01 0x5a42b3852b10d6 0x236428584f71096)) (q (w 0x22241ac8831004e 0x13c077802d0712 0x1ffc4ce840b09aa 0x1f1452e87fd135a) (w 0x129c3698201100e 0x198c46b8673119a 0xe421540278672 0x4f2013c8cd004e))))) (q (q (q (q (w 0x14ac5fd402d82d2 0x135404ec42b0073 0x201c3e2802708ce 0x233425386d30402) (w 0x9e33188d70ce6 0x1ada077c17f0fb9 0x180c37489e90456 0x230c33688cf0b12)) (q (w 0x26b4505868b11a6 0x1b3433986850ffa 0x235c205866911b2 0x98c18e41778cc6) (w 0x2e7c30d85810c8a 0x3bc43581770a62 0x26b44608c7f0c02 0x237c15982bf133a))) (q (q (w 0x1a1431987ff0ffa 0x236436686730816 0x212c33188d70cd2 0x3be1be88d107e6) (w 0x3bc25485f9118d 0x13c28084f1198a 0x9c33188d709aa 0x134c06183cc809f)) (q (w 0x1e02077c9e106a6 0x106c418857f030e 0x29741cb839300be 0x231c2548685100e) (w 0xce45ff835d01de 0x1b34027846708fe 0x102c013866911b2 0x5d433188d70ce6)))) (q (q (q (w 0x9c1038466804f 0x233419381f2809f 0x2364366804f09fa 0x19cc20580270cd2) (w 0x272013c66311ae 0x19cc34288070f8a 0x13f446684a70da6 0x198c46b840b09aa)) (q (w 0x159c0b9802c809f 0x129c34288070f8a 0xbc2016c6d30ce6 0x8bc34989e9056e) (w 0x1dcc34586b9173e 0x61c3b1409d8ea2 0x5d607c80e081df 0xab4254872f0d45))) (q (q (w 0x4342f78629118e 0x1804131861703da 0xc4017840b07e2 0x13c44a80230052) (w 0x19a446c868b0d9a 0x1e040bf811918ce 0x19cc1e181751382 0x9c060866311ae)) (q (w 0x13a4016404f887e 0x5de33488d90233 0xc9c07c80e11096 0x102c469804f119a) (w 0x13e013866311ae 0x235c205832702ed 0x212a0bbc8d30cc6 0x5de013817702ea)))))) (q (q (q (q (q (w 0x3312006c00d01cd 0x20c2073c5390a7e 0x231c07786850ff2 0x17e401480230812) (w 0x1e04078877f08fe 0x235c205815518ce 0x10ac08e800d018a 0x236427f810a801b)) (q (w 0xc463840ef8d9a 0x231c4f0842f112a 0x3314077800d0952 0x9c33188d70ce6) (w 0x13c0bb88cd01ce 0x39c2be400d823a 0x233400684f1009e 0x5dc466844502ee))) (q (q (w 0x11243c988308063 0x1a14404871f0afa 0x19a425488d90d9a 0x342788031118e) (w 0x198c46b86730816 0x23340738027018a 0x382006c04f02ee 0x39c006884b17fe)) (q (w 0x9c0278177119a 0x1b4c0d68038801b 0x3e45ea852b0f02 0x1b4c339840b0902) (w 0x12ac46684af11ae 0x1f22013c86b001a 0x2f5444540318d66 0x21ac013852b1062)))) (q (q (q (w 0x12b4463848101ee 0x233436986730816 0x3425788d70956 0x51412a8ae0801b) (w 0x9e0be80e10112 0x21ac006812111b5 0x54c2c088cd02be 0x160446681691096)) (q (w 0x13a4101404f82a6 0x2bec45b40e79096 0x34c5ff857d088a 0x3446d84ab0a82) (w 0x42e0068ca281df 0x60404480f11349 0xce423c84668243 0x20c4214805f16b2))) (q (q (w 0x236436c84a70242 0x154c3ef85490cd2 0x13c07788cd0a32 0x3f400688db0816) (w 0x384233404f82ea 0x231c07c84ad069a 0x39c08587df009e 0x3446d80ef119a)) (q (w 0x198c3e7404f89aa 0x1b3c05340e1809e 0xcca053c68b09d2 0x16fc34240e787ea) (w 0x83c11b410b9266 0x19d40854121854e 0x19621e80648217 0x227a0a2c1b10b85))))) (q (q (q (q (w 0x172c34241758b42 0x1254254891c82ef 0x32620d6c1b31292 0x446541f38fce) (w 0x212a100c8c911ae 0x80e46c88c903fe 0x1612103c29d0411 0x19d466a4209830e)) (q (w 0x33e0678462841b 0x83e4cb8c5d08dd 0x8c65f4822f173d 0x8de27884fd1015) (w 0x1fa0a2c67f0289 0x13f421c407f8416 0x8e62f185608417 0x1fea122c6cd190d))) (q (q (w 0x48412042498b96 0x81e2fa82068483 0xdfa12ac5f7169d 0x7dc0e542698c3a) (w 0x39e33e80e68397 0x26c20ccc4830331 0xcfc477426b86be 0xa76198883484db)) (q (w 0x1cea152c4830e0d 0x19f41b542cd8cf6 0xb7e030890a85bb 0x2720abc1570dc1) (w 0x17144b6409d966a 0x16fc43d43079256 0x16fc4b2431d90fa 0x2c0c55e433192da)))) (q (q (q (w 0x29f40ff433389de 0x272a0ffc68b09de 0x7141a8c10d034a 0xd5e2de833113e6) (w 0xd460e283511869 0x14d40ec8a371189 0x27cc18e82e706b3 0x1ce41ab835106ce)) (q (w 0x1a0c64085bd00a6 0x1e3a1abc66f0002 0x3b407987a300da 0xb9c470835910da) (w 0x22cc4748c350b96 0x14c337835711e6 0x43418c810b7a 0x19bc4594357852a))) (q (q (w 0x184465c4359986a 0x2abc47588b30b8a 0x28040d2825903ca 0x2342de88f506b2) (w 0x19bc38e43599902 0x16f41a882ff06bf 0xa541ab835906cf 0x27ca1b5cc810002)) (q (w 0xd5c1ac836b0e72 0xd5e14a8c810002 0x98c60689d31989 0x1c842de88b50c46) (w 0xa3c46d84f3189e 0xd661ab8c810002 0x16f41ab828f0245 0x21aa1b5c3590002))))))) (q (q (q (q (q (q (w 0x265c4d6822718b2 0x80c0ff879f055a 0xee414788d91096 0x1a0c243805308ae) (w 0xd64640800106ae 0x32041b585d50c36 0x1114131801c83ff 0x7664085bd11fa)) (q (w 0xdac0ff81c5051e 0x2ae41ab80011902 0x23620ffc29506ae 0x43461a420381a2) (w 0xb7629682dc844f 0xd5e4b285cd1179 0x23d21acca1914cd 0x2d8c597436b9152))) (q (q (w 0xdf621184e086df 0x23c447181ff11c9 0x19042ed892286ff 0xb9c35b861b0dd2) (w 0x180464089f304c6 0x1ff44ce89ad18fe 0xab415982bf0ffe 0x23dc34586330d0a)) (q (w 0x118c1a28abd089e 0x1b34339898f1532 0x1b021a2c4a1023a 0xd142de874106a2) (w 0xd443a043458cde 0x195434288ab0b7a 0x263c1a289c90ffe 0x1b34339866f0942)))) (q (q (q (w 0x1960448064868b 0x2262a1890d0fb9 0x23e21c0c4491719 0xffc1bb438f8a7e) (w 0xfdc1bb439387fa 0x98406a437787f2 0xe8e3b683bc81ab 0x310a1ddc53d124d)) (q (w 0x80a1f1c44d137e 0x198c49e867f135e 0xfd623d847e87cb 0x120425983e31295) (w 0x24f433081d71256 0x15bc2f686890cc6 0x30d21f2c3e5117a 0x52a004c0090f46))) (q (q (w 0xf944b6856f0926 0xeca1f2c08d117a 0x2b4a1d9c3ab07d2 0xcc21f4c9c91326) (w 0x314a198c5bd06a2 0x7444a543f780da 0xfe62e08beb1256 0xff60e285470685)) (q (w 0x24f41fe83f912d9 0x1a2413189650cc6 0x9421fcc5bd0cc2 0x98c57889cb18ca) (w 0x40c2cd877484a3 0x1c3403c8153021a 0x1ed4272871f10c6 0x260429183f9141a))))) (q (q (q (q (w 0x80c24083e512b2 0x252c33e8663127a 0x25b42e0892b096a 0x1a241fe825112ca) (w 0x16f4330866504c6 0x1464075886287f3 0xfe417f86c700f2 0x80c4a5867d04a2)) (q (w 0x25b42e0892b096a 0x198c24083fd127a 0x1994344826312ca 0xf944ac85bd0cc2) (w 0xf940ff897c81d7 0xcc633783308407 0xa3c03888f311b2 0x25f40008297052a))) (q (q (w 0x101614688d887f3 0x22f2206c1af03d9 0x103e1fc89df0516 0xfe220cc54d0d8d) (w 0x2562217c40f0bda 0x1e82218c203086a 0x43430d810300a2 0x1c3403c8b0b02a6)) (q (w 0x1ec4431871f0fae 0x283463684e50f6a 0x259407589590906 0x19841378251036e) (w 0x98c2a3896d0cfa 0x3442178689097e 0xfe4207828711e6 0x3ae22b84690406)))) (q (q (q (w 0x3ac29184311301 0xa1c479820312b2 0x1012075c3f913be 0xeb2101c3570cde) (w 0xfbc1c343579176 0x3214122421f843e 0xeb64ce89930c0a 0x159c319811f0279)) (q (w 0x1f1450384d902f6 0x47e291848d100e 0x319c46882631039 0x281c30086850cea) (w 0x3f433f87c317ba 0x154c3fa856682f7 0x5f419443f98a32 0x236c1fc8710880b))) (q (q (w 0x129c02786d9001a 0x129c36c817b01fa 0x236c07e840b009e 0x13e22b81e7001a) (w 0x5ee33e865708d5 0x1b645e08c8b0ff9 0xb5c46c86750952 0x108c1cc41e788d2)) (q (w 0x1fa43f5874b082e 0x148428d81e702f6 0x171446188d30a46 0x201c52e8a0b06ca) (w 0x2f043fe8997170e 0x236433a84a90db2 0x265c513846905ae 0x19d436c8bc10ffa)))))) (q (q (q (q (q (w 0xb5c46c83650952 0x5cc4ed417b88d2 0x138c07088c883cf 0x39633f80e481c3) (w 0x23421fcc35508cd 0xd04467814b0b82 0x232400286610ade 0x11a42ae88d30cc6)) (q (w 0x16b446543419902 0x1b45c743418682 0x58c29582e08817 0x233407089dc82c7) (w 0xbac0b140e18682 0x302c07288a282c7 0x14944de889681cb 0xa440a588a2881f))) (q (q (w 0x105e33f80fd1182 0x29b422d874f03e5 0x2e7c35d864d05d2 0x27244d683cf0c36) (w 0x1efc15782b70bae 0x2e046108a430f82 0x39424086dd11a6 0x23041a088cd02e6)) (q (w 0x1a2c464867f01fa 0x1f041be41f393ba 0x38419381f2855f 0xd0446680e5095e) (w 0xe7c20b88c711b6 0xabe28682ae83e7 0xc9e20e83611525 0xd0407284690841)))) (q (q (q (w 0x1544e480ce86fb 0x1b740f38a170f82 0x99438241e782e6 0x10a441887550bda) (w 0xabc19381e70836 0x12bc07088c90e02 0x1b74469837d1196 0x23340b980e50902)) (q (w 0x19fc07e88c10682 0x231c46785c113ba 0x38633081f311a2 0x148c18b85a30b19) (w 0x138c5e641e78cfa 0x5cc36e867d089a 0x277407e88c10902 0xe244d98341119a))) (q (q (w 0x38425a88cb0cfe 0x146459241f381ca 0x19f405f886b03e6 0x140f388db0dba) (w 0x5cc46982911146 0xe244d984b51196 0x2334072848101c2 0x19fc07e88c10682)) (q (w 0x69c60e41e793ba 0x1d2407980ed0fda 0x234414888a3038a 0x113452488db03ce) (w 0x1204207886b02e6 0x232c1c489b309c6 0x1b7407280e1096a 0x23041a088cd13ba))))) (q (q (q (q (w 0x2344373867f01fa 0xa4445185f103ce 0x19fc07e88c101c2 0x38461a8c6681c3) (w 0xdc207ec2e701cb 0x11d41fd803b071a 0xbf407241e78282 0x15ac0f380e590d6)) (q (w 0x20943988a350f8a 0x1ae44da88271042 0x168426c84e701fa 0x1b3434584950ce6) (w 0x236414a88c10a46 0x234c07088d70efa 0x159c0b68c6681fb 0x2364366849501fa))) (q (q (w 0x148c07088d70efa 0x3f40af80e481fb 0x38446b82951182 0x5fc43340e591b6) (w 0x1e04336801c81fb 0x235c36686730d0a 0x1f3a00ec1c501c2 0x7bc435416d81c2)) (q (w 0x1ff44d6816d1952 0x1b3424a81c5003a 0x7fc464877d11b2 0x233464080e111ae) (w 0x1fb200ec8db01ca 0x98c0788c6501f2 0x232c3c085db038a 0x319c07088d7003a)))) (q (q (q (w 0x2bc43c0401d81c2 0x740e280e111ae 0x319a00ec0e118ce 0x12745e040e581c2) (w 0x34c465416d8cea 0x71a0f3c35d1026 0xf6435041c781c2 0x212a0f7c4e70ac6)) (q (w 0xfcc05141f38066 0x10b405c81c3037e 0x106c052806f0056 0x6c33687208057) (w 0x234c131802b1062 0x4e40e388c11186 0x7446883d1118e 0xf5c63380e111ae))) (q (q (w 0x19d405f88c9058a 0x2344253815f0ad6 0x13a44258525003a 0x11a416b88d907ba) (w 0x4ca00dc0e111ae 0x6c0c088310086 0xf4427488c71096 0x19d4633815f07ba)) (q (w 0x71c460801d11a2 0x11a416b88d90a4a 0x62a00dc0e111ae 0x20c407088d701ae) (w 0x111c03788a48057 0x35e5ec88da8087 0x168c02188910056 0x2fc23a88c906ba)))))))) (q (q (q (q (q (q (q (w 0x231c2e387211146 0x26b45038bc10d0a 0x6c3df87c3132e 0x19d423482d711b2) (w 0x71c460801d11a2 0x38446b84a70aba 0x96c170401b8272 0x236c345852b16f2)) (q (w 0x23641318bd909c6 0x22d42e3808f1146 0x129c00e88d10cea 0x6c465804f1192) (w 0x38446b81c71182 0x23c61788c68087 0x129c0e388d9031e 0x228a099c0e111ae))) (q (q (w 0x159c0e7852b01ae 0x201c3e2813309c6 0x19d40b080430d0a 0x2324253801d11a2) (w 0x230400d88cb009e 0x58607088d7038e 0x71c460852b01ad 0x5640f940d781ca)) (q (w 0x38446b84a70ace 0x232427181611062 0x230400d88cb009e 0x10a06bc0d7038e) (w 0x234433a868502be 0x38446b84a7003a 0x1f1406b81a28087 0x71c4608043100e)))) (q (q (q (w 0x1f0c5038bc08087 0x63c0478567118e 0x74468867511b2 0x38446b81c7094e) (w 0x192206bc04302a6 0x99c46385bd088e 0x18045038bc10d0a 0x19d42b382cb0f86)) (q (w 0x235c253801d11a2 0x139406b815301c2 0x232402181811096 0x230400d88cb009e) (w 0x14ac65140d7838e 0x71c0c740e58a32 0x1a1206bc83101ae 0x7446886750056))) (q (q (w 0x235c09c84a70aba 0x35c052804301c2 0x138c07285668057 0xac40387c50266) (w 0x2324021815301ae 0x230400d88cb009e 0x38446b84a7038e 0x328a015c42b0037)) (q (w 0xac46580438a46 0x129c0a985670a32 0x212c04788d909d2 0x230400d886b02f2) (w 0x235c40387c5038e 0x1394464402b81c2 0x10a40cf856d009e 0x212c01588c7116a))))) (q (q (q (q (w 0x54c0be81791062 0x129c0e388c1003a 0x6c43580e111ae 0x112a015c8070f8a) (w 0x235a027c5190a46 0x7446880e102f6 0x39607b88ca81af 0x35e00d886b01ae)) (q (w 0x20607680150101 0x319a013c065004d 0x194c29788db17b2 0x1bcc08983bd08da) (w 0x234c48089030102 0x7446886751186 0x235c25381c71182 0x1ff44d6899701c2))) (q (q (w 0x21ac26c84e70056 0x231c04788d90036 0x13a4425804f01ae 0x6c43581c71182) (w 0x35c463808f11b2 0x230428c8042809f 0x7d41694043838e 0x47a032c1c71182)) (q (w 0x7bc352809d05ba 0x230c46983770d16 0x71c00e88d10cea 0x265c3ff899d0036) (w 0x23c46c87fd135a 0x1f142b180d7118e 0x38446b84a7100e 0x20c428480268103)))) (q (q (q (w 0x8040b481711096 0x10644518cc50b8e 0x236c2aa8bd900ca 0x159c2b1841b0102) (w 0x2344234804f0086 0x38446b84a7003a 0x230400d886b05fa 0xac40387c5038e)) (q (w 0x21ac07280d7118e 0x1b420640278036 0xac07687ec8057 0x16f45e088c704c6) (w 0x171c45180f30e42 0x9c33a84a70d0a 0x38446b801d11a2 0x71c460801b10d6))) (q (q (w 0x232c0ff818c8037 0x16f445a802b1446 0x1c840e388c104c6 0x7446885c71146) (w 0x83a013c0e111ae 0x26b40ec83ad05da 0x8b43ff8993067a 0x282c31285890a2a)) (q (w 0x124433a8bc10ffa 0x10c57888da8087 0x1ff45058625036e 0x204c46784911782) (w 0x234c2f785e5118e 0x7446886751186 0x235c013802111b2 0x2334654886b01c2)))))) (q (q (q (q (q (w 0x10e0e388c10036 0x1a8c5af86531135 0x265c3248601043a 0x1ff42fd82ad133a) (w 0x1a142798b330ffe 0x10c091849511b6 0x74468867504c6 0x230446b802111b2)) (q (w 0x6c4668027038e 0x6c4668c8101c2 0xab4300808a8087 0x212c27786a50d42) (w 0x19d464082630772 0x38446b801d11a2 0x233401088d90d16 0x23240e388c10036))) (q (q (w 0x267402188cb001a 0x13e3fe89ad0ffe 0x27242f280a1119d 0x12745e087ff009e) (w 0x235c00e88d10cea 0x212c2778c8101c2 0x233401088d9006a 0x23240e388c10036)) (q (w 0x19602188cb001a 0x17bc02784a10d09 0x23246408065118e 0x744688675001a) (w 0x233401380e111ae 0x3602188cb0036 0x232c0068ad711b5 0x230400d88cd0086)))) (q (q (q (w 0x73c451400d838e 0x1b3446d8bd90037 0x38446b802111b2 0x10e0e388c1001a) (w 0x236c02185710e21 0x230401088d90d9a 0x38446b800d038e 0x9c56b82008087)) (q (w 0x235c46c86cd11b6 0x2304010800d01c2 0x2dd41f8404f838e 0x17c3c38cc50f06) (w 0x87410d861b0c5a 0x2d7436488c703ce 0xbfc00e88d117c2 0x20c427985fb004e))) (q (q (w 0x236c1318b33030e 0x3401088d90d9a 0x232c07088d7092a 0x2304021804f01de) (w 0x17bc0224065838e 0x186c2d88813069a 0x162436288cb11a2 0x15cc66289d3119e)) (q (w 0x125403285190a8a 0x98c02780ef1196 0x9c17f801d11a2 0x1b3446d84f30bf6) (w 0x235c006802111b2 0x71c460804301c2 0x2f64640401d9902 0x236436688db003a))))) (q (q (q (q (w 0x230407088d70042 0x6a00ec00d038e 0x1b6446d88d9078a 0x3400e88cd0da6) (w 0x38446b81c71182 0x253443b8b70801b 0x7657c800c8037 0x32013ca211901)) (q (w 0xa3c0064043950a 0x341e2828c809f 0x2504369894d0cd6 0xf1438440658042) (w 0x17641b7408185fe 0x1ce4208408b888a 0x19fc64082631666 0x1b644a086cd129a))) (q (q (w 0x251a032c0651296 0x139449e408f8956 0x35e2a78ac0813b 0x24f2070c4fd07f1) (w 0x32072c94b01d6 0x138c22e40ef9426 0x27243e08038823f 0x134411d87a68247)) (q (w 0xa9c12083a91452 0x98c4e283290656 0x3bc22081338bd6 0x21cc34b892c82c3) (w 0x1c3407b8bd910a2 0x17b43b4865f1256 0x3bc0b084410aba 0x2754331891a82e3)))) (q (q (q (w 0x5c60b884810936 0x1bc428b82ff092d 0xe7c24b417b8e1a 0x1c343788bd905fe) (w 0x5ea0bec92d0cbe 0x256a099c1330cbe 0x9bc0be8133156e 0x2f42099c17101de)) (q (w 0x11020bdc0d10912 0x140c320417d9816 0x98c2f6814b0c92 0x11340de86010882) (w 0x5f424084b3123a 0x21440fc891b0d16 0x1c3437886631256 0x1ab40b0891f0042))) (q (q (w 0x3bc13781710266 0x24b429a817a8267 0x124c3888873123a 0x17b4344857302fe) (w 0x24b20a5c6631236 0x3dc4398b7917f2 0x13bc0a5891f0ed2 0x54c15e86631236)) (q (w 0x52e2f686890902 0x52e0a5865f1255 0xb9c367852b1321 0x2b845998323125a) (w 0x34427186610396 0x1204131826f1236 0x197c495891f0d12 0x5e443986630bda))))))) (q (q (q (q (q (q (w 0x54c0a58851030a 0x6620a5c1330882 0x13420b0c6cf0a46 0x166c38f81718bc2) (w 0x1e45f5810d0f6a 0x254465e88570a6a 0x1ab40a980d102c2 0x5ee330826f04a2)) (q (w 0x11d408180cd0225 0x1c7c51a80bd00a2 0x209c410879909a2 0x4340ec83f70b36) (w 0xb144d1887505ce 0x1b3c291817900f2 0x24dc498893510a6 0x54c33d817b1266))) (q (q (w 0x120425d82630ade 0x70c34586ad138a 0x198413785eb04a2 0x1e4173801a817b) (w 0x1b3c271867902f2 0x24bc4a0894510aa 0x12ec2b78153017a 0x1ab44e2848103a2)) (q (w 0x198413785eb04a2 0x192416d86408037 0x18dc3d0838680f3 0x62a05ec43b0752) (w 0x166c19180d505fa 0x76c1df8387043a 0x47403c80bd0c8e 0x1ab44e2856f0036)))) (q (q (q (w 0x9bc13181cb0d2a 0x98c2a385eb0cc2 0x6d4268401b938a 0x39206ac00700ce) (w 0x12ec099801b0cbe 0x6e0a5844103a2 0xefc1c3859b02e1 0x1e405e864703b6)) (q (w 0x1c7c33081cb07fa 0x256c0688a5b0f52 0x15bc137894d127e 0x3944e2848104c6) (w 0x74425d85eb0cbe 0x2b840a4818a80f3 0x15bc0378b330e22 0x10541f583ae82e3))) (q (q (w 0x8645af838701aa 0x191c11f817109a2 0x17ac13180bd05ee 0xe7c33089c503a2) (w 0x2b8420c818a817b 0xbe40da83231176 0x85459940d5888e 0xea431784d101aa)) (q (w 0x198405e86490c82 0x271400d865f00f2 0x17ac220856f04c6 0x9bc09981530296) (w 0x1b3c2918bd68037 0x3203cc4e3089a 0x6e00d80bd8cca 0x2f6a06ac4fd13b1))))) (q (q (q (q (w 0x193c0c541338932 0xe1a0a5c1ab130e 0x2ff4015840b07ee 0x111464082630bde) (w 0x5ee2a08b5c82e3 0x5c20c6c3ed070d 0x25120c7c0210962 0x130a0cfc6770cea)) (q (w 0x1b2c00b41a384ba 0xefc00385ef00da 0x12844974017869e 0x5c64041c7892a) (w 0x5c200bc18f088a 0x7fc49f41718042 0xac1c3418f929a 0x98c2f78cd907ee))) (q (q (w 0x5e00b8c810042 0xae3008339181d 0x72e42a81ff10a5 0x209a0e7c671009d) (w 0x1a2c36686b70d66 0x144062818f05ce 0x287c1408b3313e6 0x3941318219043a)) (q (w 0x284c0a981c70042 0xe1a0e8c351033e 0xa3c00681d10cde 0x4dc66c861b039e) (w 0x8464082630bde 0xcd419b83aa826f 0x12c40e8c0f901e2 0x5c09b844512f6)))) (q (q (q (w 0x76607883c0826f 0x12dc06a41e781f2 0x25140ff893481ab 0x68c1138c8083e7) (w 0x30406a81f30bb2 0x8063658c8083eb 0x8040f984b716b5 0x7d41e0804d0082)) (q (w 0x25dc07d41f3888a 0x35407e80c10ab6 0xf0c1df820b09fa 0x3f64068c8081ab) (w 0xfac0d18b5d0649 0xeba0fac3bf074a 0x11142b981f512f6 0x284c02740fd81fa))) (q (q (w 0x10407ec0fd03eb 0x3f2020c5a1009a 0x1362d083bf0616 0x281c08180cb0215) (w 0x91440c88150e3e 0x2d7c156818f0d9a 0xd6c08685730646 0x68c0e581530c02)) (q (w 0xee44e981f519b2 0x14464082630bde 0x10418581c7009a 0xefc22281f30b42) (w 0x79c01080d501ca 0x320200bc017026e 0x1ce402740419952 0x24b42778344809b)))))) (q (q (q (q (q (w 0x19bc39c89211666 0x98c02780211256 0x246c01a88511902 0xcba027c017039e) (w 0x19c400640d593e6 0x138c0e7891a81fb 0xb9c253868b05c2 0xbf4439852b02be)) (q (w 0xbfc49686d30ce6 0x71e335800c826f 0x4dc49581e7851e 0x16f45a98af4826f) (w 0x2ac14b88aa83e7 0x28fa055c91f026e 0xab439c8a8503e6 0x5240c582670646))) (q (q (w 0x7ce57c87110a32 0x148c016866f0e81 0x14ac08c41f5801a 0x3dc33788730e82) (w 0x22ac61a81f5123a 0x13a40f9892d052e 0x34055885102d2 0x4dc0f3892b051e)) (q (w 0x13c492891f094e 0x190c223818a8157 0x1c409c82630642 0x16f43b7829705e2) (w 0xb9c117802d0dee 0xab415f82b30c02 0x2684170861b0bee 0x19cc18a8b9d1486)))) (q (q (q (w 0x47434584a70da6 0x282c1a5411982d2 0xacc3fe86e916fa 0x18cc3428893057e) (w 0x250c2c485bf1776 0x1b4c33988ff128a 0x149c28e85230d16 0x21c40a58320826f)) (q (w 0x52e07c80f701e2 0x1ff417386e91725 0x52c44982bf0566 0x2eec31986850b12) (w 0xc74437887d10f6 0x19bc09b80f7009a 0x19cc13185ef06a2 0x5a434584a70da6))) (q (q (w 0x148c001851d0a56 0x4de14b899a809b 0x2ac0278119009a 0x4da026c6ad001a) (w 0xb4442a41198d5a 0x21c209bc0f71546 0x3e4168898701e2 0x21520a5c877108e)) (q (w 0x52c07b813702f2 0x14ac291811904c6 0x5e455141198d5a 0x16fc016413785a2) (w 0x52e42d885d10b2 0x2684170822f040d 0x1a2c0af8b79173a 0xc7443f813c83e7))))) (q (q (q (q (w 0xd44337814b026e 0x7cc00682630bde 0xc5433986d3094e 0xb433786fe827b) (w 0x4da0fac00d10fe 0x32100c2fd0c16 0x8040a5420b8cde 0x7cc0fa820b001a)) (q (w 0x1b4c25383150ce6 0x8065778b848297 0xb2107c2fd026e 0x217442488590b9a) (w 0x52c5d18a85041e 0x7cc09e81f50416 0x2ac18a804d0232 0x129c3698673001a))) (q (q (w 0x13a414b8848809b 0xb441074119809a 0x214a08cc00d0232 0x98c09b813d8ce2) (w 0x13427184e90232 0xbbc4f44119801a 0x1ffc4da83ad05da 0x162408585bf04d2)) (q (w 0x22b42f78351126a 0x1b4c3378933052e 0x14ac47d8937094e 0x3e407887988217) (w 0xb4414b88ad130e 0x21d40858671125e 0x136408c813d0ce2 0x13427384e309d2)))) (q (q (q (w 0x392026c00d0156 0xcc4101410b8ce2 0x19c4099893c8233 0x29aa08cc1690232) (w 0x2cb414b88bd130e 0x3dc5b9811910c6 0x1ab4006804d0216 0x214a026c6d30ce6)) (q (w 0x22c208cc4e309d2 0xd4439b4137852e 0x24c400085bd0bfe 0x4a209ec66f0ce2) (w 0xf5455d84ef0e1e 0xb4439c8a8510ae 0x2eca0a5c4a1055a 0x25540f9c2630bde))) (q (q (w 0x19c4498814b15e6 0x4f44a080f10f8e 0x1b3408685e70096 0xa0406087c68097) (w 0x287c0d283f700ce 0x4dc167825d0bde 0x1344ac800d0096 0x2db2025c0ab009e)) (q (w 0x13619189f316c6 0x20a403580f10f8d 0x178c10f8387016a 0x62c22386470c8a) (w 0x2a1418f862f047a 0x52402682d1059e 0x2be4388897715e2 0x762060c95b05fe))))))))) (q (q (q (q (q (q (q (q (w 0xe1c05a882900d6 0x191c32285e3043e 0x1c440a4818b088e 0x2e1416782d115f2) (w 0x8fc11e81c90586 0x181c37b406b950a 0xffc1b987e90e96 0x194434685a90b56)) (q (w 0x282c35486a5163a 0x13a43ff87fd133a 0x25bc63586d90d0a 0x1c644c089ab10ca) (w 0x6fc0358979122e 0x2a1408682231576 0xb4415680c1036e 0x1ae16785e7059e))) (q (q (w 0x30633783670c11 0x182209bc671127d 0x3041af8c350cde 0xa5c0f988be8183) (w 0x44a689b715e6 0x2ac03581370182 0x13457840c1809e 0x304026c2ff12ee)) (q (w 0x2ac027804b00d6 0x12e006866b001a 0x1ae24780d114b5 0x2502055c3e512b1) (w 0x16448d40c180a6 0x4de17d8aba80b3 0x2a02cc059125d 0x6d209ec50509ea)))) (q (q (q (w 0xe8412c85dd0012 0x16dc1fe834306f2 0x199433081c50d12 0x53447240098bae) (w 0x138c14380d111ea 0x1994220800c8293 0x11a40a440098012 0xe456e41498d5a)) (q (w 0xffc12a414b8f82 0x76607b88748393 0x7ce42980df1481 0x217a0fac21d070d) (w 0x30449842038a36 0x58e34581628183 0x138c51282ad1851 0x4f41718336841f))) (q (q (w 0x126c252891a827b 0x239c25988e48447 0x8ee35e8566844f 0x150423f8c2507e9) (w 0x8fe168800c847b 0x1d2120c6531739 0x20fa03ac0b91756 0x154c18940b9972a)) (q (w 0x58e33c8162848b 0x9461e485490b91 0x29d212ac3110831 0x49a12dc7a91032) (w 0x96e277825b0e56 0x320d2c1a50019 0xb0c006425d930a 0xa36167800c84d3))))) (q (q (q (q (w 0x32140c2810019 0x36400640df81be 0x6ae0d5800c81b3 0x32153c26f05c9) (w 0x9bc0da42af8592 0xb0e4d7800c836b 0x32164ca8d0019 0x2bcc00642cb9516)) (q (w 0x7e613781f8859f 0x32168cb390019 0x37400642d3965a 0xb5e4c7800c81bb) (w 0x334216dc3cb0019 0x2cdc006426f84de 0xb8e4d3800c85bb 0x32085c10b0019))) (q (q (w 0x83c00641f383e6 0x24ec0048934801b 0xb9616b804e841f 0x5160cf8c4f0289) (w 0x82c4a184ef05c9 0x72c64084cb028a 0x24bc032867f030a 0x132c077802101ca)) (q (w 0xe4c1cc40658cfe 0x13bc094414586ee 0x1960e780648253 0x67e244844d157d) (w 0xb9639981050dc5 0x8da178c18510c1 0x267c50442f78a7e 0x118217cc6cf09d2)))) (q (q (q (w 0x3f217dcb311592 0x27ea189c6630ee2 0x12c407c801702e2 0x5e18980f10cc6) (w 0x11fa0b8c5490d85 0x3aa189c39d074e 0x2412540eb80a6 0x238218ec0fd0497)) (q (w 0x11e43c785cb01c6 0x3c447480f908fa 0x23c428c89b50416 0x92c0b58c2d0012) (w 0x238c25085db087e 0x23d400488f1063a 0x14fc29c8ad90a82 0xaf458040e39902))) (q (q (w 0x72e0e5886082d7 0x5660ac86cf1875 0x335a03ac44900e9 0x1b541b5424b8fa2) (w 0xc7e2958a88863b 0x198c192c28f13f5 0x2564366895a864f 0x1b4c36c8980865f)) (q (w 0xa3c105432f865e 0xcd62958ada8663 0xd0629885370779 0xd0e4948bcb1291) (w 0x257a1a2c5391015 0x25221a5c9251316 0xf4124406580ca 0x92c3d24037806e)))))) (q (q (q (q (q (w 0xf613b833f0b82 0x15e2124c49102ed 0x274431424b8b82 0xf24288409d8232) (w 0x9045c8434f877e 0x7b60f680708483 0xd462e5820b0f29 0x8fc00984ef0c65)) (q (w 0xd461a8849d055a 0x12a131c26300e1 0x1b3c170435f8712 0x7a403842e18d16) (w 0x16ac1c58b3083d3 0xdae510807086cf 0xcca094c0cb0251 0x44409643338572))) (q (q (w 0xf7a088c083059e 0xe02096c29502e6 0x1d21b7c09b0106 0x8d41b781f1156e) (w 0xa1404d80f3037e 0x37c0884075861a 0x26c05e81f08137 0x220203ac0750596)) (q (w 0x1d405e809b82ba 0x1d614a8153025a 0x1d40b780bd1081 0x59c4304075852a) (w 0x1d603a8295017a 0x1c2088c17f1809 0x197c405412d8bde 0xf043db83cd051e)))) (q (q (q (w 0x1b4c31e415d878e 0x37606e81f282cf 0x3aa0b7c19f01d5 0x1ac075419f862e) (w 0x5860b080ea80d7 0x9220f9c3031559 0x60401942358cee 0x6660cc80ea8067)) (q (w 0x8c2124c48b04d5 0x2fc07542318cf6 0x5662748158817f 0xf8a135c5f50801) (w 0x17d43f24303890a 0x58e36e8162861b 0x832152c5230549 0x1e4075420d8b7e))) (q (q (w 0x113424183b080f3 0x1a2c367816b102e 0x1a64138416b81d6 0x162433e81470496) (w 0x2a6c0e98071000a 0x162c1a587b10fae 0x264c66b83030712 0x11342428c430f5a)) (q (w 0x1619f80eb0b82 0x1c20a3c25700e1 0x69c03841d384b2 0x6960d28070834f) (w 0x1c2126c24d00e1 0x17c4038425784c2 0x9862f2807084b3 0x1c2138c5e900e1))))) (q (q (q (q (w 0x177c03843038bb6 0x9961328070862f 0x1c2127c24f00e1 0x1a4038406f80de) (w 0x19e033807080d3 0x1c20d5c1ab00e1 0x70403841bf837e 0x7160e280708383)) (q (w 0x1c20d4c1a900e1 0x1b403841af835e 0x70e0e1807080db 0x1c20f2c1e500e1) (w 0x7ac03841e383c6 0x1edc0ae81c680e3 0x7ae131807082bb 0x16da1a5c66113f5))) (q (q (w 0xcc41a5436f838a 0xa3c025879a8697 0x1bc59d4371852a 0xa543cd4373825a) (w 0x35617f80d486ef 0x9b4614827904ed 0x9b619f84e31392 0x16ca13ccc610d11)) (q (w 0xdf63dc8627066e 0x6c1c0c2870f35 0x18040568648871b 0xbec54d8051015b) (w 0x65c13987a503da 0x1f1c271803d04ee 0x6c25985c1067e 0xa1c3cd868904c6)))) (q (q (q (w 0xd2c3ca80d102ba 0x243de828b18c2 0x92a139c28f13f6 0x7b43e88051015a) (w 0x9cc24f838c815b 0x1e62139c28f13f6 0xdf2139c2730cc6 0x9cc192434b8606)) (q (w 0x19840dd879484e7 0x19f4193879901a2 0x243de801b06ca 0x27ec1c082730f76) (w 0x27ec05e81bb851e 0xc9607b887084e7 0x12a43cc80170f2d 0x3f2193c2730942))) (q (q (w 0x13bc563437d8376 0x1fdc009805f0196 0x1e6c0ae8187030a 0xdf43cc833f052a) (w 0xc9c105879506e2 0x1ee2193c1bb04e6 0x9c19582ff06a2 0x98c1be8799064e)) (q (w 0xdc414b82950f36 0x9e13981bb02ba 0x4c3fb823f1435 0xc940dd815502b6) (w 0x4e1398377004e 0x1ef2013c37d0f31 0xb6c33a86730696 0xdc414b820b0f2a))))))) (q (q (q (q (q (q (w 0x1f1c13981bb02ba 0xdba009c0270026 0x1fc2013c303066e 0x5d410684530c1a) (w 0x2e1c1b28a0b092a 0x104438415b932e 0x56c2fe871b0f8e 0xcf41cc88d501ce)) (q (w 0x265c50582df14ba 0x1ffc3fe88071326 0x172c24a815d065a 0x1e542c482950f36) (w 0xa5c01387bd06ca 0x4c3dd827306e2 0x1f1c16e80fa804f 0x1e6c01382350db2))) (q (q (w 0x5743ca8371052a 0x4c3dd82730376 0x2c3a013c1bb0416 0x20e04182650306) (w 0x94009c0f10025 0xa140d3810c81cf 0x2bac3e640fb83d2 0x197c479415b90c2)) (q (w 0x7b20bac01b02bb 0x93c0fd418383a6 0xcfc17d41bb83a6 0x6b45e5424f89de) (w 0xd12139c9291292 0x71457842fb8a7e 0x98c1308648864b 0x2da193c43f0c1e)))) (q (q (q (w 0x16ea01fc0bb007e 0x73c49840bb838a 0x229a195c4a70942 0x198c4ab432d9376) (w 0xd1613281ec866f 0x255a1a5c5490e21 0x247a195c6630656 0x128424f895713aa)) (q (w 0xcae240832b1262 0x7a40a380fb0369 0x3ee18b81c500e2 0x1c20f4c1d303c9) (w 0xf7a18bc1c50606 0x7921a8c287052a 0xd12090c2850242 0x8ac434434580d2))) (q (q (w 0x1ba435b8301173e 0x8ae34586790b12 0x66e302819b0b2d 0xdbe15d86051596) (w 0xdde1da8477075d 0x179a18dc4090635 0xdf61468043037e 0xcbc1c0c04d051e)) (q (w 0x71a1c6c29703ce 0x239c36d89590512 0x131c1284289871a 0x4b40368376871b) (w 0x335c3f0872286ef 0x7aa1c9c5890496 0xe66033812d0386 0x329460684c702a1))))) (q (q (q (q (w 0xc0c597817107ce 0xe7607282630c4e 0x54631681510c8d 0x200414782d30645) (w 0xbfc12587d31406 0x1804307896503ae 0x7921cfc92b04c6 0x10c06a43a1834a)) (q (w 0xf9c317828f074b 0x131c1288151194a 0x115c1ce80e504c6 0xddc53541518cfe) (w 0x10ec5af864907d6 0x3921bbc2630986 0x32921a5c4570696 0x115c072834b06ee))) (q (q (w 0x5460a88263181a 0x272440082d301a9 0x18bc1d242d38f0a 0x222442184430c8a) (w 0x27c652839f05a6 0x944495896d04c6 0x131c147845701ca 0x16f4130812d03ae)) (q (w 0x19fc22b839d02a2 0x9460df828482a3 0x1b640a8828f05a1 0xa240f38b45052e) (w 0x7ce0fc81f282a3 0x25a144c0f9004d 0xcba04bc3030382 0x238a0a8c15103ce)))) (q (q (q (w 0x74c32441c18042 0x2d74169c2610c22 0x79c18e8151011a 0x79c18e8541065f) (w 0x974144434b82a2 0x1bd403f4289909a 0x49409381090032 0x335c598869f0196)) (q (w 0x2a6c3e887e1067a 0x1e7c3d2872b1416 0x62405080a50f52 0x16240a9811d09de) (w 0xa2406c828080ff 0x1fc052c84d0592 0x2d7443681f7034a 0xc742a0808d01ee))) (q (q (w 0x23cc47688dd02a2 0x171433a849d03ce 0x160c1a58a5911d2 0x79c0a8831d0a82) (w 0x33a03fc8e1051e 0xc0434e836906c2 0x264c50a8a0b1662 0xe6c3c287831392)) (q (w 0x186c1058a5911d2 0x2b64419817100be 0x106c219843f0892 0x19d42e2828f00fe) (w 0x238447988eb093a 0x54414a88e311da 0x2e203fc1e7063a 0x49c09280190212)))))) (q (q (q (q (q (w 0x1f8466b8b310d3e 0x1cac5058a9b0fa2 0x118c3d4879f0f4a 0x1f4419e40b98b12) (w 0x2840aa87a50172 0x29205cc5890196 0x2e447440a583ee 0x238447688dd14b2)) (q (w 0x21b40d280a50416 0x150404680f716ba 0x79c4798151063a 0x171433a88e3093a) (w 0xda40a7428991c2 0x28543f080cf006e 0x23b452c88e90b12 0x23842e28675093a))) (q (q (w 0xa3c14440379392 0x1fc26a829511d6 0x1504222832e80ff 0x53e0f38151063a) (w 0xd64231861b04f9 0x9c036872d0672 0xdec42680cb01e2 0x223c1d9893906ba)) (q (w 0x135422284b1025a 0x54418e8541105e 0x238c250867503ce 0x5440a7808d11d2) (w 0x1fc14a88eb0d06 0x39436d837e80ff 0x79c0a8867f00fe 0x2bec18e407f839e)))) (q (q (q (w 0x30aa0a7c1e700fe 0x10fc313830314be 0xa540a7854515b2 0x54418e807f161a) (w 0x1fe0a8808d03ce 0x44007800b004d 0x2cbc1f384330017 0x189c586830304c6)) (q (w 0x185c322400f811a 0x183c2f94011887e 0x2e1431783e70c8a 0x134134837d0086) (w 0x22bc005843f051e 0x1fc17f867f09e6 0x1fc0a8800f02a2 0x1cfc3668306801f))) (q (q (w 0x24fa0a7c00f03ce 0x24aa134c1e715ee 0x3c0f3892d0d9a 0xa264e0800a84fb) (w 0x2241dd88110015 0xa22044c4ab02fe 0x5fe2558811011e 0xa0c53582cf03c5)) (q (w 0xdf4191810d034a 0x79c085829704c6 0x2e2085c07f051e 0xa5c1058967109e) (w 0x53c635826909de 0x25e448b827d0952 0x221401a886512de 0x1fc147815105ba))))) (q (q (q (q (w 0x3f4007810b0d9a 0xe842f3400f851e 0x3c1818263038a 0x544046807f051e) (w 0x1fc0278150801f 0x7b2007c00f0712 0xcaa03fc2130432 0x201447140b99306)) (q (w 0xf4c1c68ad88217 0x29644748ab10726 0x19fc34a809f0cce 0x42c33a88dd0172) (w 0x1ffc4c989c90b8a 0x201c52e87fd1416 0x238c00788eb02da 0xda04fc29511c2))) (q (q (w 0x27c47984e30662 0x1ff44038a0b14ba 0x23ac470816d0ffe 0x21e4007829511c6) (w 0x2e61b480ce813f 0xda067c0dd0501 0x69405284ef0416 0x1ff450587ff051e)) (q (w 0x3c0b6880714ba 0x23cc475817b11c2 0xa54471837f03ce 0x2b8201bc67f013e) (w 0x27e17f80d504a2 0xcaa01bc381006d 0x6940c140a58932 0x3c4036837081bb)))) (q (q (q (w 0x1fbc106835d075e 0x14a400687510672 0x155c474841b145a 0x71c479820b13b6) (w 0x1f140af851f025a 0x201c4e4899d1416 0x1a1443687ff0ffa 0x239c33a80f901ee)) (q (w 0xc14a88dd11d6 0xdc1c486ad001e 0x360528001051e 0x340a7c2950215) (w 0x4f41a28188801b 0x4b444783b307c2 0x3c40d282d3088a 0x300c07c80f702f6))) (q (q (w 0x12c42a08445105e 0x3401b828f03ce 0x2a3c08f400d829e 0x47e27189c9133a) (w 0xa3c14a820b1165 0x220a006c5b5001a 0x95c3a6413d82be 0xca41268886829f)) (q (w 0xc4c2cf4151830a 0x2d7c0d4861103da 0x303411c800b0a92 0x2a0b6c12d04c6) (w 0xc1412284190986 0x87c3244183981a 0x62c223806f016a 0x30340c1816d0146)))))))) (q (q (q (q (q (q (w 0xd7a051c12d04c6 0xdc006816d851e 0x23a413688f2801b 0x18c4005403791c2) (w 0xc0c1f3862702e2 0xe820b8c2630c4e 0xa141848a010376 0xa3c0c1c303038a)) (q (w 0x7b2006c297001a 0x6260368271035e 0x211a0d4c1cf0019 0x27a20d7c8831412) (w 0x23ca0e7c6e9068e 0x238c0f3c8e709c6 0x26b419a822a841b 0x20dc44587bf1416))) (q (q (w 0x94c43a852b0066 0x1b3c26c858906de 0x19e42e0809d09ce 0x23ec49889330d16) (w 0x6c49e820f126e 0x83e143820d0cc2 0x210c02f8a9d1111 0x75c09e85c10066)) (q (w 0x94c068896d12ca 0x6c004809d09c6 0x84e38b810283af 0x190432481bf0329) (w 0x92c0cb860103ca 0x84c4c983e9032b 0xcc0a9883b00be 0x170463082630e1a)))) (q (q (q (w 0x19844a7800912a2 0x9bc27788570036 0x198410781d70156 0x12d432f820d0516) (w 0xa1c331817d0902 0x198c106417d8d5a 0x83e37e893e83af 0x198410fc2d501a9)) (q (w 0x2404e8c6104c6 0x964344420f841e 0xa2c331820e848b 0x5f4143865f03ae) (w 0x3184131821e83af 0x215c2c786610012 0x2ac19b893109de 0x75c473895b0cbe))) (q (q (w 0x2d520bec28702fa 0x1b45a141d7849a 0x77a07dc0fb01e2 0xa2c16382d904c6) (w 0x24ec272886109aa 0x5f447889570cd2 0xdbc11541df850e 0x19e42c485c115b6)) (q (w 0x83e4d68a0b0d16 0x71418b802503c9 0x1efc107896b0606 0x25c401988411116) (w 0x2b5413186cf121e 0x258c07b88811252 0x229c1cc8026841f 0x3c44ab820f095a))))) (q (q (q (q (w 0xc7c4be893b0cda 0x139c14388f109aa 0x138c274886109b2 0x77c145895712fa) (w 0x5c404f420f82fa 0x218414388f1013f 0x255c0ef897d09d2 0xa2c0be820f12fe)) (q (w 0xaa417a832282e3 0x202c26980c3022e 0x5fc2be838f087e 0x13bc49d84ab0112) (w 0x844be84d510c2 0xa1c478826302e2 0x23c40b88089806a 0x264c0cd4117850e))) (q (q (w 0x40c14d87170dd2 0x440868323054e 0x462c483d30c36 0x1afc0db82e70509) (w 0x1c5450589ad1616 0x1a2c00881030cf2 0x41401d86f28023 0x282c09f81410b56)) (q (w 0x1f543e586b10e62 0x1ba41de819b06de 0x162433c868b0c3a 0x27a404984068077) (w 0x1afc1c8838b05de 0x264c411819b0b2a 0x2c2c3ec87d70f16 0x7ec14d80110076)))) (q (q (q (w 0x180430b81b7037e 0xa401183f103c6 0x54017835501c2 0x19e42c485c115aa) (w 0x98c487897112d6 0xf4c28c897f0d16 0xbec1938963087e 0x22040aa84df0192)) (q (w 0x1b5c42081170a86 0x13bc49d84ab12ea 0x23c4010897d10c2 0xe240b884d5050e) (w 0x185c0e285e68023 0x98c00883030c92 0xbec21f828711e2 0x23c401a8171022e))) (q (q (w 0x222008c171050e 0x23c40b880110a82 0x13bc1784011850e 0x12c4222893b0b0e) (w 0x844be84d5002e 0x24a414580108077 0x5c414388f10076 0x1c2c0a3810c8023)) (q (w 0x5c42d680108077 0xd3c2ac83f48023 0x258a044c10d058e 0x78c1308197007a) (w 0x2b540df806900e2 0x131c04483231006 0x24ec4b589571252 0x98c07b818b0cd2)))))) (q (q (w 0x4340c840718fb6 0x1bc0f58b7f037e 0x1be131812d088e 0x62c037808100e1) (w 0x2d2037c7db01ee 0x35c0238443010a 0x62c56a80690e22 0x1a5c4bf8bc703e6)) (w 0x25f413180f71102 0x2184064895700de 0x478022 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,876630),(2,463926292795531337),(4,2040039),(5,14631420108),(6,17114497145),(7,1056889),(8,118205553811509),(9,14429503620),(11,123709488275657),(13,16711688264),(14,140200685862964),(15,126034243265919892595023877),(16,16980385985),(19,9798992004),(21,1044961014946766885),(22,2576175541247500710423878523650100),(23,990910679572848773),(24,1589819049121054728),(25,12953297041),(26,15101075613),(27,4650048416406546068179865602468123839113461813),(28,106390195064580722184093727),(29,869299742181662760),(30,255046177048816334215395442708),(31,7674638256168252833927),(32,15101075615),(33,106115557081140),(34,591805464962424588981524570308),(35,41210733378203356428016016179794976808),(36,113260906135695),(37,106110992842804),(38,17114341564),(39,123708011126856),(41,16979255381),(44,9187505487084370067540),(49,178283314408939000453610389508),(50,1117016417008885846),(51,110510113611816),(52,79723788017704),(53,1531277205459083317),(54,110510113595432),(55,344406966057367928381363118737129493299220),(58,4362502177),(60,4685909892270431838240),(63,1067480666646577192),(65,8301741978034516303912),(69,1148544913673625793),(70,1843241),(71,1013430327111753888),(72,4683326650489069047411050351887272877389676561),(75,15503581224),(76,2596457942085776020266374077382676),(77,1116979577060073505),(78,1135023664799686749),(79,1148536115432759336),(80,12544240884268099248157),(81,347129889485016583773149120547617552515112),(82,123153423212629),(83,314474552489441284032781615133),(85,138555176222816),(86,38824794879625950632091450130650303860524915916840),(87,7748786679394007250475964538011726),(88,127007486189734),(89,1144050657679908961),(92,462801633372736457188360334524831547056196),(93,1022608292638745343606789955624),(94,2039860),(95,4722897960957828046879),(96,1139533865390080096),(103,6936714435726596800540),(105,1013431976379195590),(106,140203169161404),(107,9408956492909435781240),(108,86321663205428),(110,1044930230432989224),(111,86321663090740),(112,8302007727800557142149),(113,8523409194579947683904),(114,138552828133500),(115,118208574070918),(116,309520676712115437334411517972),(117,8322211925),(119,12953321524),(122,871548477969045276132096204873),(125,5030609578920468834141115806818344),(126,1744948),(128,7121298993149788815517),(133,7896161332229927927872),(134,12953575596),(135,4807188598122610153037415387267080),(136,9408852908468268966047),(137,262474421489161483201370275844),(138,2596448041285876913300408279572512),(140,954848891298914397),(141,1117014764049907832),(143,1032480683002357733374919409684),(144,1044939028540194856),(145,103065649060640491953651743),(148,316950433453500796119059759133),(150,15638011944),(151,9150598490336890331256),(152,136352864346197),(153,2596448046424069914591512599199773),(155,15503728815),(158,1134993975838253089),(161,1044958820420599941),(162,63477289743554284053985877395667230728),(164,58033125377500208186433589),(165,8438014767369149889875818354245696),(166,4685909894469455093780),(167,7121298999745717608488),(168,1013416031782412328),(171,386578382959305066761281567924922548912145),(172,106390158162085375241347101),(173,47192624274219782528588158063958294559),(174,136902083575872),(176,4685909891720541372436),(177,314474552710815725917550682143),(179,1116963634611494999),(181,4685909891720541544477),(182,13490462841),(183,186922815889437),(186,136897519747136),(187,113643749955258444944179273),(189,140202833797292),(191,123709488275616),(193,140203235115048),(196,1031434827398684712),(198,1135037413527888044),(199,9371959417022582866041),(201,109960827576452),(202,484604298190371076712605497372382092132389),(204,38689205319404632676761620),(207,4685909891720541683777),(208,10773348923201055662084),(209,1044947826982265005),(210,95118829191208),(211,95118829854760),(212,2089081),(213,90718635196456),(214,136353804779609),(215,940910598013398489220927365150),(216,139654620700759),(217,136352864346199),(218,1026915284114505781),(220,16711868617),(221,12483698728),(222,309521886043736398337828888605),(223,11745419304),(224,1139534415010627648),(225,11208286248),(226,15503515688),(227,2072628),(228,4095636590562067726380),(229,9150598488138068492316),(230,102762421323925919114010644),(231,34894779011849069888095872348997663481071233499167),(232,8560262145932204253316),(233,11879686184),(234,1148539962448511135),(235,106115489980456),(236,118211727753246),(237,1144045712428351662),(240,1071986468787331217),(241,792724804889280552),(242,1044931881714614312),(243,9298167925025503092800),(244,1044930232447172648),(245,1044941227563221032),(246,1044931881580167208),(247,7708187197865530131992532612743245),(248,136350113235064),(249,9408974490812586098741),(250,1135037413527748797),(252,1135011021691519029),(253,12483674284),(255,123703179010133),(256,7121298999747059900573),(257,12618104424505784598615),(259,32945590051500394952376348),(260,8302007728900203356305),(261,1876020),(262,9298167936027263213632),(264,21270183501183478830433965913923649556),(265,1873545825645395976),(271,77077581325636082693701789),(273,116561655111769),(274,115457138711704186634248239),(275,9187455935386055524416),(277,285879038762283172226437646647798217747787434057744428),(280,115457138711705834291388463),(281,124825649438156246720233486),(282,13872528070709118427209),(283,9150598491986426708088),(284,125907840344240),(285,2596462899286431431996622913388576),(286,9408875429215721939144),(287,106115556941876),(288,174245675751550288192189568548565550366740),(289,131402243891334),(290,136903694819368),(292,4722803379867558158368),(293,13134568225872584286281),(295,20771378191899166632367094494142898196),(296,12752117800),(297,12953313437),(298,17114554527),(301,2596457940876739407581917187571724),(302,95118292983860),(303,7416370328337436999816),(304,15638241320),(305,12953460776),(306,11879456808),(309,4021840609816753848364),(310,69288605738234452908259457786001825845),(311,1008859098793811989),(313,103372308125991633848950878),(315,102762421346446116274118676),(316,16711876648),(319,127007486189744),(320,103365100077108),(326,106115557072948),(334,983027758704023977209119711236),(335,128108607766600),(337,32038858743756181790359570),(338,1932114065640579157),(343,103916399468596),(346,316950433490362762367823421469),(353,8322482228),(354,316950433342788808128879845408),(355,139102986444973),(357,103915527053364),(358,8377209640307959279845652187250775),(359,103363288014900),(360,8322187316),(362,77077581316609641717039261),(363,2596457950851595089192046538858548),(365,309521584181274929547153317940),(367,1022569908321504767206524207113),(368,2576175540340474259280834415018016),(369,2596457950851595089188197442682909),(370,88556251396616849887117316),(377,1071984270166909129),(379,74961702855364405498650744),(380,314474552489441279634735104029),(381,9150598493086072537208),(385,15638257704),(389,1035945575865442438),(390,32946918338680239438708780),(395,127005405282344),(397,129756265242800),(402,140203236270120),(405,15033172057),(406,7969952819826344042629),(409,314474552157359355011633750036),(410,115457138711701986201788447),(416,123315119551120690450546719),(417,846825948168123464490605592664),(418,1044925283235307560),(419,115457138711697587953852447),(420,127555160875089),(424,15033172033),(427,65894427067769522454855813),(429,586853704731496090487578239174),(435,487343502470188068151151203598615534182438),(437,106115624075304),(441,905332389907144744),(446,106115556081704),(447,9150598488138068787264),(449,1035941177416278150),(450,2190757759251544668348219971371016),(451,1135037413527748780),(457,2194800035308558795622237726697824827693515066022105219138),(460,110513871708200),(465,11695713173775615361090),(470,1032480380771010924905849700397),(475,1121523865598214217),(478,15053020595190753755202),(491,106390194929471083827011616),(513,12618104421207048380447),(514,869299193499607185),(524,140202430939295),(531,10330573038178879569937),(534,262470492148165809933201719312),(567,1540282755513507910),(570,1540284404713701407),(633,140202833830081),(651,17114652865),(663,115457138711704185628008527),(665,9372008966515297362096),(669,1072120154468925089623212032020),(682,140201625657503),(710,2576175540340953888138649257287712),(711,434217),(726,16711950551),(727,3800443658184346378260),(764,123709488226505),(766,38388007003775089955758153),(794,1013416030843027613),(814,15790962431127678763058),(843,38388006895680449608409117),(875,1117002668415320073),(881,1751936540138848260),(884,314470321470415540720478142508),(886,1751958533056086060),(887,1823994134176776196),(892,15384998937023700566036),(893,136353669718105),(904,17114579137),(909,12618144960200697258015),(911,3547417),(915,3416349),(917,3547421),(918,8560302678878136598664),(920,3547423),(922,3252517),(926,10330573013988818427912),(929,3547433),(930,114852675792889671651393581),(931,14352044320389790793794),(936,14942340130748496445506),(937,3449189),(939,129661352860747545828704270),(940,130568047225458517709733902),(941,124826092304153396034289690),(942,3416373),(947,3350841),(949,106114684526737),(952,16644571189),(955,3547457),(958,2072663),(966,126035018123768025208995866),(968,14610298737421724516418),(985,3514711),(1000,3481957),(1005,16980123808),(1008,59489605733910268203474826212166672452),(1017,972894623742074901),(1024,1531277205324726301),(1025,139101174472878),(1029,1117012568181407864),(1037,3137889),(1055,7221260807318735326679160785797124),(1063,9371972920119111884869),(1084,123158188204128),(1092,12101532540045925842961),(1093,12987084341976450539537),(1094,8412616104406569263134),(1096,14093884498193632993367),(1102,314474553264218049226603929629),(1104,38690312137563702422913053),(1113,8486529200182671515712),(1115,1035942826683719814),(1153,12618104422856315822099),(1160,102763306749625409194074141),(1164,70126220946839223790018693),(1209,1540298698432110662),(1220,115457138711705835902058558),(1224,21270224038767098501326744444605825044),(1225,3416421),(1227,3383639),(1228,47522051017481406482645614444041871364),(1230,3416445),(1232,2596457951153457591200931113533472),(1233,2596457951153199336783898911285280),(1236,1540282755513507891),(1238,3383679),(1244,9150310206077084893214),(1252,3416405),(1255,3449173),(1256,4523514670462009017169062422265996),(1259,314474552489432276835808804896),(1261,106390195055573522459525152),(1265,16979525716),(1270,556756452740108148804240733089520731463688),(1271,109959216431156),(1279,2596388617443576038981975849304084),(1280,17114325164),(1281,3514709),(1284,14020097521897922011165),(1285,3383655),(1286,35666780080896968118411284),(1288,1819512527466643500),(1290,126035128849273411341033549),(1307,3137879),(1314,2596457951153051740310012026126368),(1317,103064763441275221303656456),(1324,8412616123095850721344),(1326,3514697),(1329,38388006855147505152696351),(1334,102762421323925919114084425),(1341,871547570167862407739535269919),(1348,136353871233054),(1352,1032480683002335215376782622780),(1355,8781442908838572581009),(1357,3481929),(1359,105563586043937),(1360,1535775853592608776),(1361,869298093987987615),(1363,27808540860944494350204936),(1364,3449113),(1367,1040437078246555688),(1368,12544222869320035377220),(1371,16711950537),(1375,12544348968460132958237),(1377,2150128559605231334346751075393563),(1380,3121509),(1383,257518127491198472072242298888),(1386,136353871331448),(1387,140202833797313),(1389,115457138711701986000461855),(1390,118210385412126),(1392,106115557081245),(1393,6896583826352857004366684597256212),(1397,1116978477548609557),(1398,3137817),(1407,128452205653178585480462344),(1421,262462633392378466706752110620),(1422,14020102025497213886493),(1424,314472436684762495549257801748),(1440,108312969494662),(1441,74960817064825511073480744),(1454,17114579116),(1455,140202632290476),(1461,106114683756605),(1463,1117012568382709880),(1465,9372080983420290474079),(1468,314474552489432276833996636191),(1472,106390195055573523063545888),(1476,106115489857681),(1483,7969916788280344584325),(1486,21270224100671354684636769964616515616),(1487,115457138711705835902189662),(1490,136352864411737),(1499,136354877857879),(1507,140200685994144),(1520,1013431976714739913),(1524,115457138711705834291388478),(1525,12618036868861905264725),(1528,4543774787472993519448473048547464),(1532,140202296926401),(1534,1062977070509400240),(1535,122060287959175),(1542,1148545462221480112),(1552,314474552895283167754157989920),(1553,106390158162085375644442656),(1567,77078319204407881946759340),(1580,945889557894546081318735372319),(1584,16712015912),(1585,262470492037476332790507159556),(1588,136353669652553),(1589,139653412757623),(1593,12618144951954360123423),(1609,119688268305299409180672066),(1633,17114341471),(1643,13134550211474074664996),(1653,12819202207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4241ed81570859 0xbbc09281270a5e 0xbe444e872b135a 0x19e42958819101e) (w 0xaf43678a090d16 0x2f1c0f980a280e3 0x3dc440807112fe 0x11c5d284a50732)) (q (w 0x444b5806f12fa 0x5a4131890f12e2 0x11e43080c912ae 0x1be0f280f901cd) (w 0x11c18181c5062e 0x69c56a404784c6 0x185409580718442 0x1f6c191810d058e))) (q (q (w 0x206023826305b2 0x2e28484f90015 0x14ac36780310ad5 0x10a407b888102be) (w 0x27c4bf88410dae 0x21c03840319252 0x1c6131814f021a 0x186c2648b6f0c85)) (q (w 0x19e42978b9d039e 0x258c07d89a312d6 0xac4131890f12e2 0x26843008b790576) (w 0x14ac008868b0d9e 0x62456a4085825a 0x26b41318031010a 0x180403880390f7e)))) (q (q (q (w 0x14ac34586cf1342 0x27c4bf8b79055a 0x4407b888102be 0x57c0088b7904ea) (w 0x27c4bf80f71102 0xf241ba83568063 0x2b54196806d06a6 0xc42408ba50df6)) (q (w 0x255c023808112fa 0xcec18640318ee2 0x117423186a1089e 0xc2023c9c9133a) (w 0x4bc2c340318516 0x12ac104808f046e 0x7140a14071830e 0x170411540818606))) (q (q (w 0x19b44b1808112d6 0x1f456a890f12e2 0x98c038884100f6 0x203c4d68a0b1252) (w 0x4940848107024e 0x1a9440c872b02aa 0x844be82bd0d16 0x10444080110192)) (q (w 0xc4478803510c2 0x254310823280e3 0x1d1c0db82ef044a 0x1ccc0f286ed0dc6) (w 0x684326833b04c2 0x258c0cb8019040a 0x28404c891108c6 0x414038893b18d2))))) (q (q (q (q (w 0x49409381070212 0x273c020888102aa 0x203c40a872b135a 0x25c400886a51032) (w 0x3244948263121e 0x1a2c01a8861057a 0xc4478802112fa 0xd8c20f87588033)) (q (w 0x2dc12181e080e3 0x43410d821d007e 0x61c5c4832905fa 0x1abc2d3403f8892) (w 0xb9c3988a0b1332 0x7f41918819101e 0x18040c681f50d4e 0x17042be83bf0636))) (q (q (w 0x22dc1c186790b12 0x19b4040896312d6 0x2ffc56a835d002a 0x24a4487897101a6) (w 0xfc420803510c2 0x844be868b04c6 0x21625580411102 0x284456180710ddd)) (q (w 0xbbc09d810500f6 0x49409386b105da 0x2aa4393801f0122 0x7e15e87170e3e) (w 0x2054505875306cd 0x18040db86a7101e 0xa401183f103c6 0x2b5401780e106aa)))) (q (q (q (w 0x25ac33c85890b82 0x218415e89290022 0x8e01884ab0d16 0xc5c07c808100e5) (w 0x8c00f81028053 0x19b41e989630052 0x146417b82fb0aea 0x25c4008817f010a)) (q (w 0xaf40648929121e 0x59436b802112fa 0x2184131803f1082 0x1044408019006a) (w 0x1a9a00cc03111e2 0x267413d84630056 0x1c5c32d875d1392 0x7e1308103154e))) (q (q (w 0x258c011caa10141 0x6449d8c69003e 0x32449480110d16 0x1b5c010897d057a) (w 0x98c01f884102ca 0xc4478803510c2 0x6456b897e8033 0x1cb200cc8f10062)) (q (w 0x9c03681ed1682 0xa6078801f825a 0x98c00c84b10732 0xa1c145803111e2) (w 0x14bc40d80f48033 0x14ac0af82408057 0xcfc15d8046805f 0x276c4ff8a450f82)))))) (q (q (q (q (q (w 0x1c652584628063 0xcac498826f0399 0x61401d8150810b 0x187c211826a8077) (w 0x25b2043c2b10576 0x1592044c0090cbe 0x1f04125808f8692 0x2dcc3d289c90fa2)) (q (w 0x34407b8277027a 0x198c2408965127a 0x318413182790cbe 0x2260ba808902ba) (w 0x3dc13b812310f9 0x1b3c331893501a2 0x248c4b7895d094a 0x21c10840918012))) (q (q (w 0xbc015803116f2 0x1b3c068815f0a56 0x24cc43d86790d16 0xb82015c90512ce) (w 0x57c2958b7916d6 0x20b43b581ae805f 0x1e145018889102e 0x34419f826d04ee)) (q (w 0x1b3c34a802f10ea 0xbe2e084810cf2 0x1e940cb8a9b0159 0x34419f8277007a) (w 0xac2e0802f127e 0x6c331848101ee 0xae630826304f2 0x198c47180370295)))) (q (q (q (w 0x23a425286cf0b82 0x24401588e111ea 0x6433080890d2a 0x65466b402b8022) (w 0x170419f87a50fa2 0x253c4a88931010a 0x9e400d86630966 0xbe630800904c6)) (q (w 0xac01782270d11 0x318400884690cc2 0x2fe413c402b8032 0x106c0288070805f) (w 0x1804132864903da 0x1f44444824b1066 0xf43d281971536 0x23a452c85c104ee))) (q (q (w 0x23ac47180d10cc2 0x24111802f11c2 0x239a018cc610cc6 0xc40178227047a) (w 0x2400884690056 0x6e4143858f0032 0x1b5c39e40118032 0x1df44a440199082)) (q (w 0x6fc54b402b8022 0x5e4145832115c2 0x210430d82e704ce 0x20944458b9f17d2) (w 0x265c3d988610f7e 0x23c42918343056a 0x25f43458bb7035a 0x444a4896b0056))))) (q (q (q (q (w 0x1044ab402f9252 0x25fc478802f0063 0xbc0b38030805f 0x444a488f112fe) (w 0x148418686a6805f 0x80c1a1897300f6 0x26744cb85c1024e 0x1c5c38a8acf0e4e)) (q (w 0x210436b80190852 0x25241b281ad121e 0xde0b484e91252 0x4401b82670809) (w 0x95440583d3060a 0xde15e80c90aaa 0x155411b843f0221 0xdc1298860807b))) (q (q (w 0x954405803d12ae 0xac4be802f0aaa 0x23c44a4896b176e 0x94013402b8022) (w 0xc0c18b80f303ca 0x3b41458263038a 0x25fa015c8f10056 0x16bc0a6896b0a2e)) (q (w 0x252407580d109c6 0xa2c1b5402f8022 0x24ec17e802f1372 0x24a409c88f10056) (w 0xbe0bc81008057 0xde0df806d03d5 0x4b4478880303e2 0xeac07689d0807b)))) (q (q (q (w 0x68c1a683ef03aa 0xc2c5b7880b0c92 0x275c4bf85550832 0xf44be81f909d2) (w 0x25241b58323055a 0x98c09682fd0022 0x5a443088f10732 0x2524247802b10c2)) (q (w 0xdc013403d8022 0xbf401e80ed005e 0x23c41cc8263025a 0x8e41ad402f8056) (w 0xc2c5b7880b0c92 0x5ac4bf85550832 0x24ec17e894910c2 0xbc26082530022))) (q (q (w 0x4409682630732 0xa2c2ae88f10056 0xc5c03681f0805f 0x23c4017828b04c6) (w 0xae47880310056 0x4141ed841d18c5 0x49409385650212 0x19a44be82bd09d2)) (q (w 0x324081805500b6 0x57c2478971121e 0x252401588810a4a 0x1fcc1ca402f8022) (w 0x1b5c21481030aca 0x2182018c9291082 0x24ec478802f0066 0x1efc035893b0062))))))) (q (q (q (q (q (q (w 0x1c7c39589c91536 0x1ed43d687b1132e 0x123c4b5836504e6 0xac440852502be) (w 0x157426289291292 0x28dc057402f8022 0x1e4406687ef053a 0x1efc0f781030ea2)) (q (w 0x924162880f0e2a 0x1443458167059a 0xc9418b897f0362 0x243c1318303038a) (w 0x57c24788f112e2 0x24a401588810a4a 0xbc3be897d0b42 0xbe14580111292))) (q (q (w 0x25244be80eb13c5 0xc8c17f897e8063 0x1a9a01bc1670067 0xf615e84e9011e) (w 0x9ec44882ad0065 0x44c323819d0c36 0x25c42b583d70836 0x25fa019c0111292)) (q (w 0x16e0b3803705aa 0x444a485250065 0x16c1eb8113019a 0x11c4329803d10c2) (w 0x11d44d484031206 0x26744cb89ad0f92 0x1c5c38a871f0eba 0x14940af848f12e2)))) (q (q (q (w 0x25ac131812d1102 0xc44788949176e 0x258c008802b005e 0xdcc1a981b48067) (w 0x2f1c0f6818b042a 0x40c4bf803700a2 0x218406480a7056a 0x2204292815f091e)) (q (w 0x23c4131812d1292 0x44015855d0062 0x97a01bc02f0cda 0x21040da8181042e) (w 0x40c028805703da 0x268c0898015019a 0xd74329803700b6 0x11d4201890308e2))) (q (q (w 0x14940af848f12e2 0x25ac131812d1102 0xc44788949176e 0xcc4b180110056) (w 0x2fc201bc02f0cda 0x1dc20d81eb0092 0x15940288c0d178e 0x13a4081897f024e)) (q (w 0x218406480a7057a 0x2204292815f091e 0x23c4131812d1292 0xac2ae802f0062) (w 0xaec3a2403d8022 0x1a2c44883350dd2 0x12410f897e8093 0xf402d82c507ae))))) (q (q (q (q (w 0x1cac4ce87bf104a 0x1ed43d689970f66 0x19b44b18033006e 0x14940af848f121e) (w 0x25ac131812d1102 0xc44788949176e 0xce008802b005e 0xcc49d80d101d1)) (q (w 0x14942478bb70062 0x444a4802b1102 0x30c10b81348063 0x36c0058ae1021a) (w 0x24ec4308137050a 0x1b45a180790d2e 0xc5c05881e512fe 0x1df44be81c50a2e))) (q (q (w 0x23c409682630062 0x57c0088949091e 0xa2c017802b1102 0xd0c661897e8017) (w 0x6438a89970e36 0xd401f88610192 0x2524015888112d6 0x24a400589570022)) (q (w 0x64a00cc8f104c6 0xc5c01f81e5004a 0x98c00c8303038a 0xa2c478800b12ae) (w 0x9622681bc8033 0xb9c0818aed0d7d 0x7d403f832300a2 0x12dc022834d070e)))) (q (q (q (w 0x14d4012893b0cda 0x2edc010897d0d16 0x2ff430080111292 0x111409686470c36) (w 0x55406482630032 0x255c478803510c2 0xbe01588810016 0xfac5af85730755)) (q (w 0x354185880b043a 0x25fc2798c0d178e 0x98c1cc8bfd005e 0x11144788011025a) (w 0xa2c00589570032 0x79410c81b4805f 0x24ec0e280810cda 0x844be868b004a))) (q (q (w 0x444a4808b12fe 0xa7c1318bfd0c02 0x255c00c8389005e 0x2182018c8f10016) (w 0x191c31580310c6a 0xe2414f844504c6 0x2c4ab88f1005e 0x2f8200cc28b0032)) (q (w 0xbfc0ed841308ca 0xe1c0fa81f70646 0x12040108045069a 0x2ff4244893b0cda) (w 0x255c22282630c8e 0x6cc09688f10016 0xbe00889490032 0xe1c10c81c503c9)))))) (q (q (q (q (q (w 0x8dc5f0855b0786 0x2ff4017808b04fe 0x19b4015812d04c6 0x640d984891276) (w 0x255c01080111292 0xa1c14588f10016 0x74c03f8bfc8017 0x91200ccb5d025a)) (q (w 0x197c4a5402b897a 0x3cc0768026805f 0xce16f83968063 0x4449786630015) (w 0x17c1a48070806f 0x170415e824f09de 0x250c42a8839067e 0x12fc330803b007e))) (q (q (w 0x9e41318389093e 0x244a288e50036 0x34422b8011005e 0xa1c0058c61006e) (w 0x441db402f8516 0x238a01bc00b18c2 0x2c01b801b0cc6 0x12e43308058806f)) (q (w 0x2c00882790056 0x17c1c2402b806e 0xd942c4833f0b82 0x122442d88591056) (w 0xfc2998601004a 0x1ab4345803b0cc2 0x12240758c610012 0x9e425f8263005e)))) (q (q (q (w 0x6c1c4801108ae 0x15cc5e340258016 0x43a01bc2630e22 0xd942c485c100be) (w 0x259c42788450a66 0x198401f803712de 0x98c1c484bf004a 0x24008801b04f2)) (q (w 0x122422b800b18c2 0xc444364011805e 0x2fac28c85250d8e 0x5243cf88f5132e) (w 0x14c0f388e708ba 0x1224068844d01d6 0xac00888eb005e 0x2bfa012c00b0012))) (q (q (w 0x1e7c3d2836505be 0x2b8c47085890b82 0x198455b88e914b2 0x4446e88eb004a) (w 0x344226800b0012 0x2e017802b0912 0x2a008c48f0655 0x704060400b850e)) (q (w 0xa2c005402580a6 0x98c03781ea8017 0x2602015c1c50606 0x6a447a402f8352) (w 0x145c015894c806f 0x1160d4895a807b 0xd1a005c28f0015 0x844ad40498a56))))) (q (q (q (q (w 0x11fa017c02f0352 0x15e1bc84b101c6 0x24fa017c02f006d 0x1944724037801a) (w 0x13c47040599282 0x196131864680b7 0x15e475805711c9 0x29743fe89ad0289)) (q (w 0x2c105406b900e 0x13a411f80ce80df 0x197203bc00b0232 0xadc2d282e90546) (w 0xb842c680c7054a 0x148c0b089d7033e 0x11340b9849b0d16 0x2c12e40798016))) (q (q (w 0x206005828c80ff 0xb02042c00b0501 0x2c14c40878016 0x22e00580bc8113) (w 0x3f2047c00b038d 0x2c15740918016 0x26600582c2812b 0xb2a04fc00b13dd)) (q (w 0x2c02140a38016 0x29e00582ce8087 0xb42056c00b01dd 0x2c00e40af8016) (w 0x2c600582d6803b 0x2c6a05ac00b05b5 0x2c10340b78016 0x306005883e817b)))) (q (q (q (w 0xb8a016c00b0059 0x2c02540c78016 0x32600580d88097 0x37a066c00b047d) (w 0x2c0d540cf8016 0x1d6005807481a3 0x372069c00b0349 0x2c1be40d98016)) (q (w 0x2e005818281b7 0x20a06ec0cf004d 0x2ac4be406980d2 0x113c084878c8107) (w 0x2ae348853109ba 0x24ea06fc5ad1275 0x1144ab4037806e 0x2524006894c808b))) (q (q (w 0x340ff895a81c3 0x39e006818e81c7 0x2fa074c49b0655 0xccc43040ed8dba) (w 0x24449d40ef95d6 0xa544a440f5852a 0x3f604888e281f7 0x8bc05e40f581ea)) (q (w 0x2de42c68c2105c2 0x834479815f0a56 0x47407b808f10da 0xa1205ec8e708ae) (w 0x4cc17388b3038a 0x1bc339800f1142 0x4042958adc8203 0xa5c05e8a9f109a)))))))) (q (q (q (q (q (q (q (w 0x19cc052829511ce 0xbcc49440bd81ea 0x27244b58a6d0606 0x1f040b1864d0c36) (w 0x29ec27182e10476 0x22044be82eb0a56 0x258c03a80f7011e 0x2cc074829100de)) (q (w 0x1ab405e88f112ae 0x3ec47240b381ea 0x34400940b38166 0x172c02540bd81f2) (w 0x3e405e8077005a 0x1bc49b89330a56 0x2cc057809103b2 0xb40488930805b))) (q (q (w 0x164437c402d852e 0x1de2b389a10f82 0x1ee15f807b04b5 0x214064c0c901b9) (w 0x37606680f9017a 0x1bc43d80b51105 0xcec15f826a81eb 0x1a2c35086a505de)) (q (w 0x26744508801163a 0x1f0442c89651392 0x57c2958039022a 0x12c06e809d01ea) (w 0x1bc22b8673001e 0xb407b80a5011e 0x31c02540398166 0x2144ac80c910ae)))) (q (q (q (w 0x3e406d80bd011e 0x3c0598039129e 0xa5c037802d0ce6 0x39405a804a805b) (w 0x24449789430ce6 0x1bc01680b31282 0x24437d402d811e 0x25aa01cc02d12ae)) (q (w 0x26b4159822b0056 0x1dc43080ab1416 0x1f043df8b790c0a 0x138c61080c50192) (w 0x24ec04289a31846 0x2f40af852b01b6 0x243c54480f90122 0x1b3c4b1868b12e2))) (q (q (w 0x276037895712fa 0x21c02486210745 0xa8409f4087816e 0x296295815f05da) (w 0x16442c980ff03b9 0x2ac44c88229045a 0x2dc04382ef0092 0x1cc44e489ad014a)) (q (w 0x1f243e087bf0e86 0x30846118b790c0a 0x474048893b09c6 0x268c4b8890f062a) (w 0x1b3c4b1815f0a56 0xbca024c06f0d16 0x16344b5861b053e 0x1dc494864d0456))))) (q (q (q (q (w 0x2bac05580a1157e 0x282c4d680911276 0x1efc15f82b31392 0x13a40ac8b790f82) (w 0x14ac4d1804910c2 0xe404e8a8902be 0x243c4be868b0d9e 0x25244ab896312e2)) (q (w 0xb603780b3005a 0xb201cc5c10725 0x8a016c08b011e 0x3ac057402389de) (w 0x34c0f44049805a 0x21b40e2828519d6 0x42c05f85bd1166 0x11a414a809111c6))) (q (q (w 0x1bc01681670cf6 0x1efc05d896a80ef 0x24ec2718b8100f2 0x25c447881730122) (w 0x59c008804900ee 0x22c01685230cf6 0xa4414b88f080ef 0x66203bc08b00ee)) (q (w 0xbf4446407982d2 0x71400080bf050a 0x21e037895d1266 0x5dc49a80bb0ff9) (w 0x148c33d8087016a 0x5b402582970bfa 0x21845758078810f 0x5e41008aa280f3)))) (q (q (q (w 0x220417e8079019a 0x44043893b017e 0x19ec0b380910092 0x22c03b802d0a46) (w 0x441a888e68023 0x172c02588788093 0x244498894f0002 0x1de0378011005a)) (q (w 0x254402480050035 0xb403b89570012 0x440488931129e 0x5c499401180de) (w 0x1bc25484a11242 0x1bc0478964802f 0xb62d689628037 0x13bc065807b008d))) (q (q (w 0x17c03580911266 0x2164342883d0ffe 0xd42e28153030e 0xa54474804f015a) (w 0x19cc007868b120a 0x444a180170036 0xac474401780de 0x5c4ae808d052a)) (q (w 0xb403789430022 0x5e03780111286 0x440ff80911265 0x258a00bc06f002e) (w 0x5e03780170116 0x6e3508ac90495 0xb6222812d00c9 0x6ec06880950109)))))) (q (q (q (q (q (w 0x3c4064801f004e 0x176448c81d0803f 0x7a01ac4450962 0x7e00884b101f2) (w 0x36c01681d703b5 0x4401a86ad0bf2 0xa540478082805b 0x11e04788f2806b)) (q (w 0x23401d855d006a 0xe5c3f080b8806b 0x20543c287d9139e 0x6c3528a910c06) (w 0x84a00dc589067e 0x1f4c4c98a5d13da 0x324c1de87350182 0x13ac26d8589067e))) (q (q (w 0x26243ab88248093 0x107c049861d06c2 0x19e400d80490a6e 0xab4051809712d6) (w 0x4c404288410dae 0x34406780691252 0xbac56a801f002a 0x243c440893b0136)) (q (w 0x244368829512e2 0x4404680350d16 0x30400a80128037 0x16243f08c930e6a) (w 0x4e07c88dd11da 0x9c06881210109 0x23ac1818aaf01e2 0x264c5058a5d0026)))) (q (q (q (w 0x1ffc3fe88070162 0x1a1406488e114b2 0x19cc25080f9003e 0x6c47880fd001e) (w 0x44046803b006a 0x8ac02b401380de 0x285458e805b057e 0x11c27780c70252)) (q (w 0x26740558a0b135a 0x128434287ff0ffa 0x21b442680fd11ba 0x5c339800f0022) (w 0xe2001c003052a 0xcfc05580a109da 0x220c49e886312da 0x264c4e480171226))) (q (q (w 0x1a1429d88088037 0x20aa01ac673001e 0x6c01a80c7084e 0x201c38f8a0b14ba) (w 0x31440487ff0ffa 0x54c0c380850d0a 0x36c015802d0952 0x840568091017a)) (q (w 0x3c3398003009e 0xe008808d002e 0x91c49484b10051 0x1ddc4e783190142) (w 0x13bc3528819102a 0xbac49d86d10572 0x21840aa88f10122 0x23404c868b01f2))))) (q (q (q (q (w 0x113c3ad401b8022 0x1e7c1a087510212 0x1c42318425083e 0x1b5c19f8aeb09de) (w 0x4c43b287671082 0x2240c3809f01be 0xc540568091005a 0x218404c868b0036)) (q (w 0xc4b8890f1102 0x4404680170026 0xa5402c400381ee 0x157400180139292) (w 0x15a001c08b0022 0x172c14a805b005a 0x4404680170b7e 0x71409040218006))) (q (q (w 0x3442e0808512d6 0x7c56a80c91252 0x16f4008808d01f2 0x31a45758022803f) (w 0x1ca011c8611276 0xb401f81ed014e 0x6c13180bd01b6 0x44046888101f2)) (q (w 0x8407b801f0b7a 0x442d68003002e 0x25142e0891c8037 0x6c0098009156e) (w 0x4400b855d0006 0x2b6c11881c88007 0x19ec29a8c5908de 0x195c1d640098006)))) (q (q (q (w 0x7c2004cc730012 0x3cc064808501a2 0x4c12880a28027 0x33ac03f81f08027) (w 0x2400b40138026 0x260018495001e 0x3bc53180131101 0x24ec075844d0912)) (q (w 0x2340018091052a 0x22009c08b0022 0x265c3ff85cb0e36 0x3c11a87fd135a) (w 0x13c43a80170006 0x26001801103fe 0x122457584ef1641 0x72c004893b1102))) (q (q (w 0xdfc072803b0082 0x11a42ae8091004a 0x4404680030cf6 0x942001c08b0026) (w 0x34456a4009861e 0x32405180848023 0x24456a80e08027 0x276a00bc003052a)) (q (w 0x1c5c3e081030152 0x3a436e811f04b6 0x364420817b008a 0x1d4036812d068a) (w 0x218415c803715d6 0x25f407c80110026 0x2404880e1011e 0xc00b829512fe))))))) (q (q (q (q (q (w 0x49417280c08037 0x1e9402a872b0fa2 0xcfc05080230f52 0x5400d89290b82) (w 0x2bac15c84ef002e 0x25f4008801310c2 0x3dc07c8881011e 0x1624487807501c2)) (q (w 0x25fc04880370012 0x1bc001829512c6 0x34c0dd81e28023 0x19c14283091402) (w 0x4400289290386 0x25fc048803712c6 0x5e0378003052a 0x34c50082ab03f5))) (q (q (w 0x5c01380130186 0xa544bf80090146 0x14400c40178006 0x13bc5068aa70a32) (w 0x24a400b886115d6 0x22040768957000a 0x2edc4b180750062 0xdc244844d01d6)) (q (w 0x168414a897f0122 0x5e03780030022 0x44c1b6807d00c5 0x56c0828aa708e6) (w 0x16845db890f12e2 0x1e7c4cb8489089a 0x1ea43958127024a 0x3ac43084ef02de)))) (q (q (q (w 0xc08d401995d6 0x644408a0d0a32 0x12245db80750712 0x13bc15c8aeb002a) (w 0x344009886101d6 0xdc0048017000e 0x168414a897f0122 0xca00ac0030022)) (q (w 0x24a42e08365067e 0x1e7c3d28a9b002a 0x344009886102de 0x442448017000e) (w 0x16240048091006e 0xa54487896312fe 0x25aa003c06f0006 0x1c14a897f0016))) (q (q (w 0xda003c08b0006 0x2602004c0030122 0xf4635808f016a 0x25fc02585cb0002) (w 0x2400388f512ce 0x2c2000c06f0006 0x13bc027803d18d6 0x36c04280c910ca)) (q (w 0x39c01780f9017a 0x115c000895b01c6 0x25fc4b3800f0012 0x1bc001800711ea) (w 0x145c06d80d48003 0x2422b800d11e2 0x604580070002 0x176461f4007811a))))) (q (q (q (q (w 0xa44000400980de 0x24404580368017 0xa4c4bf400f8006 0x46001800111ea) (w 0x44006800b11e1 0x258a005c08b0122 0x1bc0488967001a 0xa5c4bf40118006)) (q (w 0x262001c0030002 0x4e0488003001a 0x56005804d0005 0x660058017819a) (w 0x11e423e8b970315 0x3dc388801d01ae 0x64001800d15aa 0x344a480910016))) (q (q (w 0x8a00dc0910006 0x6c4948061002e 0x2524544815f0026 0xc00689570022) (w 0x4e00080910016 0x2040048beb12d5 0x1c4400a82670a32 0x5bc3cf899700a6)) (q (w 0x2bac553805d1082 0x113407584e301d2 0x6443081690026 0x3c001800d12ae) (w 0x600080910016 0x25ac09b80430029 0x4c0008929000a 0x2c001800d0022)))) (w 0x22c0038091001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h28 h75 h76 h81 h91 h120 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1079 21),(R u37 Z1971 37),Z2753⟩,⟨⟨(R Z272 u5 5),Z3978,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1335 u89 89) u92 92),Z2223,(R u28 Z3061 28)⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4084,(R u28 (R u12 Z582 12) 28),(R u28 (R u12 Z582 12) 28)⟩,Z1587,Z2368,Z3341⟩,⟨⟨Z817,Z4167,Z817,Z817⟩,Z1813,(R Z2484 u128 128),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,Z2020,Z2826⟩,⟨⟨(R Z349 u69 69),Z4015,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1455 21),(R u12 Z2239 12),(R Z3179 u58 58)⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,(R Z1653 u92 92),Z2387,Z3445⟩,⟨Z906,Z1853,Z2594,Z3708⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3915,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1170 85),Z2052,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4035,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1521,(R Z2272 u76 76),Z3257⟩,⟨⟨(R Z749 u11 11),Z4124,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1727,Z2414,Z3514⟩,⟨Z969,(R u101 Z1890 101),Z2650,Z3759⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3958,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1225,(R Z2142 u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1546,Z2340,(R Z3288 u56 56)⟩,⟨⟨Z786,Z4143,Z786,Z786⟩,Z1771,Z2443,Z3569⟩,⟨Z1022,(R u37 Z1912 37),(R u120 Z2684 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R Z2776 u56 56)⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R u28 Z1407 28),(R u12 Z2227 12),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,(R u91 Z1592 91),Z2373,Z3385⟩,⟨(R Z824 u76 76),Z1818,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3889,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2029,(R u120 Z2838 120)⟩,⟨⟨Z366,Z4021,Z366,Z366⟩,(R u85 Z1481 85),(R u12 Z2243 12),(R Z3184 u58 58)⟩,⟨⟨Z700,Z4111,Z700,Z700⟩,(R (R Z1657 u92 92) u128 128),Z2391,Z3454⟩,⟨Z922,Z1862,Z2616,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u120 Z2057 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u12 Z471 12),Z4039,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1532,Z2276,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u75 Z757 75),Z4130,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1734,Z2420,Z3521⟩,⟨(R u91 Z979 91),(R u101 Z1895 101),Z2657,Z3764⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,(R u57 Z1245 57),Z2170,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z507 u76 76),Z4071,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1562,Z2345,Z3321⟩,⟨⟨(R u12 Z790 12),Z4148,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1775,Z2459,Z3598⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),Z2689,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R u120 Z2792 120)⟩,⟨⟨Z308,Z3995,Z308,Z308⟩,(R u28 (R u12 Z1411 12) 28),Z2231,(R u57 Z3117 57)⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,(R u91 Z1598 91),Z2377,Z3410⟩,⟨(R u21 (R u1 Z842 1) 21),Z1829,Z2553,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1145 21),(R u120 Z2043 120),Z2849⟩,⟨⟨Z397,Z4025,Z397,Z397⟩,Z1507,Z2254,Z3220⟩,⟨⟨Z720,Z4115,Z720,Z720⟩,(R u37 (R u1 Z1672 1) 37),Z2398,Z3467⟩,⟨Z926,Z1868,Z2639,Z3721⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z1216,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z475 12),Z4043,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1538,(R u101 Z2317 101),Z3268⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,Z1752,Z2426,Z3536⟩,⟨(R u28 Z991 28),(R u101 (R Z1904 u69 69) 101),Z2667,Z3780⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3968,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1296,(R Z2193 u11 11),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4076,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R Z1574 u27 27),Z2356,Z3326⟩,⟨⟨(R u12 Z795 12),Z4156,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1788,Z2465,Z3609⟩,⟨(R u21 Z1048 21),Z1957,Z2693,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),Z2009,Z2804⟩,⟨⟨Z331,Z4003,Z331,Z331⟩,(R u28 (R Z1416 u27 27) 28),Z2235,Z3166⟩,⟨⟨(R Z666 u69 69),Z4102,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1630,Z2382,Z3434⟩,⟨Z899,Z1843,(R Z2565 u58 58),Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2048,(R u120 Z2891 120)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1516,Z2261,Z3234⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,Z1712,Z2409,Z3500⟩,⟨Z943,(R u37 Z1875 37),(R Z2645 u123 123),Z3735⟩⟩,⟨⟨⟨Z154,Z3953,Z154,Z154⟩,(R u120 Z1221 120),Z2135,(R u57 Z2927 57)⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,Z1542,Z2332,Z3276⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,Z1761,Z2432,Z3559⟩,⟨(R u28 Z1006 28),(R u37 Z1908 37),(R u120 Z2679 120),Z3786⟩⟩,⟨⟨⟨Z258,Z3972,Z258,Z258⟩,Z1305,(R u75 Z2203 75),(R u57 Z3010 57)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4080,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1583,Z2362,Z3331⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,Z1799,Z2474,Z3620⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u37 Z1972 37),Z2770⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,(R u91 (R u75 Z1384 75) 91),Z2224,(R u28 Z3070 28)⟩,⟨⟨(R u12 (R Z587 u11 11) 12),Z4086,(R u12 (R Z587 u11 11) 12),(R u12 (R Z587 u11 11) 12)⟩,Z1588,Z2369,Z3351⟩,⟨Z818,Z1814,(R Z2485 u128 128),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2022,(R Z2829 u56 56)⟩,⟨⟨(R Z352 u69 69),Z4017,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1458 21),Z2240,(R Z3180 u58 58)⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,(R (R Z1654 u92 92) u128 128),Z2388,Z3446⟩,⟨Z908,Z1854,Z2600,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R u120 Z2053 120),(R u120 Z2908 120)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4036,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1527,(R Z2273 u76 76),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u75 Z751 75),Z4125,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1728,Z2415,Z3515⟩,⟨(R u91 Z970 91),(R u101 Z1891 101),Z2651,Z3760⟩⟩,⟨⟨⟨Z164,Z3959,Z164,Z164⟩,(R u120 Z1226 120),(R Z2143 u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z504,Z4068,Z504,Z504⟩,Z1548,Z2341,Z3317⟩,⟨⟨Z787,Z4145,Z787,Z787⟩,Z1772,Z2456,Z3570⟩,⟨(R Z1036 u92 92),(R u37 Z1915 37),(R u120 Z2685 120),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R Z2777 u56 56)⟩,⟨⟨Z290,Z3987,Z290,Z290⟩,(R u28 (R u12 Z1408 12) 28),Z2228,(R u57 Z3106 57)⟩,⟨⟨(R Z643 u5 5),Z4091,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1595,Z2374,Z3392⟩,⟨(R Z825 u76 76),Z1820,Z2541,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R Z2032 u56 56),(R u120 Z2839 120)⟩,⟨⟨Z375,Z4022,Z375,Z375⟩,(R (R Z1496 u89 89) u125 125),Z2250,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z712,Z4112,Z712,Z712⟩,(R (R Z1658 u92 92) u128 128),Z2392,Z3458⟩,⟨Z923,Z1865,Z2618,Z3716⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3944,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R Z1204 u56 56),Z2059,(R u57 Z2919 57)⟩,⟨⟨(R u12 Z472 12),Z4040,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1533,Z2299,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u75 Z761 75),Z4131,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1735,Z2421,Z3522⟩,⟨(R u91 Z980 91),(R u101 Z1896 101),Z2661,Z3775⟩⟩,⟨⟨⟨Z180,Z3964,Z180,Z180⟩,(R u57 Z1254 57),Z2181,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z509 u76 76),Z4072,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1563,Z2346,Z3322⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,Z1782,Z2460,Z3603⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),(R u120 Z2690 120),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3875,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u120 Z2793 120)⟩,⟨⟨Z309,Z3997,Z309,Z309⟩,(R u28 Z1412 28),(R u12 Z2232 12),(R u57 Z3118 57)⟩,⟨⟨Z650,Z4099,Z650,Z650⟩,Z1599,Z2378,Z3415⟩,⟨(R u21 (R u1 Z847 1) 21),Z1839,Z2560,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,(R u120 Z2045 120),Z2858⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,Z1510,Z2255,Z3221⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,(R u37 (R u1 Z1677 1) 37),Z2399,Z3488⟩,⟨(R Z932 u81 81),Z1869,(R (R Z2641 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3950,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,Z1539,(R (R Z2325 u105 105) u125 125),Z3270⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1753,Z2427,Z3538⟩,⟨Z992,Z1905,(R u120 Z2674 120),Z3782⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3969,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u28 Z1299 28),(R Z2194 u11 11),(R u57 Z3000 57)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4077,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R Z1575 u27 27),Z2358,Z3327⟩,⟨⟨(R u12 Z796 12),Z4157,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1791,Z2468,Z3611⟩,⟨(R u21 Z1057 21),Z1958,Z2697,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),Z2011,Z2806⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1447,(R u12 Z2236 12),Z3167⟩,⟨⟨(R Z670 u69 69),Z4103,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1635,Z2383,Z3436⟩,⟨Z901,Z1844,(R Z2566 u58 58),Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1166 85),(R u120 Z2049 120),(R u120 Z2895 120)⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,Z1518,Z2263,Z3235⟩,⟨⟨Z738,Z4121,Z738,Z738⟩,Z1723,Z2411,Z3505⟩,⟨Z946,(R u37 Z1879 37),(R (R Z2646 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3954,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1222,(R Z2138 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z492,Z4049,Z492,Z492⟩,Z1543,Z2335,Z3277⟩,⟨⟨(R u12 Z782 12),Z4140,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1763,Z2434,Z3560⟩,⟨(R u28 Z1007 28),(R u37 Z1909 37),(R u120 Z2680 120),Z3787⟩⟩,⟨⟨⟨Z261,Z3973,Z261,Z261⟩,(R Z1313 u58 58),(R u75 Z2205 75),(R u57 Z3011 57)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4081,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u91 Z1584 91),Z2365,Z3333⟩,⟨⟨Z807,Z4161,Z807,Z807⟩,Z1800,Z2476,Z3632⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1962 37),(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u37 Z1974 37),Z2771⟩,⟨⟨Z286,Z3980,Z286,Z286⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2225,(R Z3073 u58 58)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,Z1589,Z2370,Z3372⟩,⟨Z819,Z1815,(R Z2486 u128 128),Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),Z2024,(R Z2830 u56 56)⟩,⟨⟨Z353,Z4019,Z353,Z353⟩,(R u21 Z1464 21),(R u12 Z2241 12),(R Z3181 u58 58)⟩,⟨⟨Z694,Z4108,Z694,Z694⟩,(R (R Z1655 u92 92) u128 128),Z2389,Z3449⟩,⟨Z920,Z1858,Z2606,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1529,(R Z2274 u76 76),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z754,Z4126,Z754,Z754⟩,Z1729,Z2416,Z3517⟩,⟨(R u91 Z971 91),(R u101 Z1892 101),Z2655,Z3762⟩⟩,⟨⟨⟨Z174,Z3960,Z174,Z174⟩,(R u120 Z1227 120),(R u122 Z2160 122),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z505,Z4069,Z505,Z505⟩,Z1551,Z2342,Z3318⟩,⟨⟨(R u12 Z788 12),Z4146,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1773,Z2457,Z3586⟩,⟨(R Z1037 u92 92),(R u101 Z1933 101),(R u120 Z2686 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u120 Z2790 120)⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,(R u28 Z1409 28),Z2229,(R u57 Z3111 57)⟩,⟨⟨Z645,Z4093,Z645,Z645⟩,(R u91 Z1596 91),Z2375,Z3394⟩,⟨(R Z828 u76 76),Z1824,Z2547,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R Z2034 u56 56),(R u120 Z2840 120)⟩,⟨⟨Z378,Z4023,Z378,Z378⟩,Z1500,Z2251,Z3211⟩,⟨⟨Z718,Z4113,Z718,Z718⟩,Z1659,Z2394,Z3462⟩,⟨Z924,Z1866,Z2626,Z3718⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3946,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1213,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨(R u12 Z473 12),Z4041,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1536,(R u101 Z2304 101),Z3265⟩,⟨⟨(R u75 Z762 75),Z4132,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1749,Z2424,Z3524⟩,⟨(R Z985 u81 81),(R u101 Z1898 101),Z2662,Z3776⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,(R Z1256 u27 27),Z2191,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4073,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1569,Z2347,Z3323⟩,⟨⟨Z793,Z4152,Z793,Z793⟩,Z1785,Z2461,Z3604⟩,⟨(R Z1041 u92 92),(R u101 Z1939 101),(R u120 Z2691 120),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u120 Z2794 120)⟩,⟨⟨Z319,Z3999,Z319,Z319⟩,(R u28 (R u12 Z1413 12) 28),(R u12 Z2233 12),Z3158⟩,⟨⟨Z654,Z4100,Z654,Z654⟩,Z1606,Z2380,Z3432⟩,⟨(R u21 (R u1 Z849 1) 21),Z1840,(R Z2562 u58 58),Z3670⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R u85 Z1156 85),Z2046,(R u120 Z2886 120)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1513,Z2257,Z3232⟩,⟨⟨Z722,Z4117,Z722,Z722⟩,(R u101 (R u65 Z1692 65) 101),Z2401,Z3491⟩,⟨(R Z934 u81 81),Z1870,(R (R Z2642 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3951,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1540,Z2329,Z3271⟩,⟨⟨(R u12 Z778 12),Z4136,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1756,Z2428,Z3547⟩,⟨(R u28 Z994 28),(R u37 Z1906 37),Z2677,Z3783⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3970,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u28 Z1300 28),(R Z2195 u11 11),(R u57 Z3001 57)⟩,⟨⟨(R u75 Z556 75),Z4078,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u91 Z1580 91),Z2359,Z3328⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,Z1796,Z2470,Z3613⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),Z2016,Z2823⟩,⟨⟨Z335,Z4011,Z335,Z335⟩,(R u21 Z1449 21),Z2237,Z3172⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,Z1640,Z2385,Z3437⟩,⟨Z903,Z1848,(R Z2567 u58 58),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),Z2050,(R u120 Z2897 120)⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,Z1519,Z2266,Z3236⟩,⟨⟨(R Z746 u11 11),Z4122,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1724,Z2412,Z3509⟩,⟨(R Z957 u27 27),(R u37 (R Z1888 u5 5) 37),Z2647,Z3756⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3955,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1223 120),(R Z2140 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z495,Z4065,Z495,Z495⟩,Z1544,Z2336,Z3280⟩,⟨⟨(R u12 Z783 12),Z4141,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1765,Z2435,Z3564⟩,⟨Z1012,(R u37 Z1910 37),Z2682,Z3789⟩⟩,⟨⟨⟨Z262,Z3974,Z262,Z262⟩,(R u122 Z1333 122),(R u75 Z2214 75),(R u57 Z3013 57)⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4082,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,(R u91 Z1585 91),Z2366,Z3337⟩,⟨⟨Z811,Z4165,Z811,Z811⟩,Z1808,(R Z2482 u128 128),Z3641⟩,⟨Z1076,(R u37 Z1969 37),(R u101 (R u85 Z2736 85) 101),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z1983,Z2773⟩,⟨⟨Z287,Z3981,Z287,Z287⟩,(R u28 (R u12 Z1406 12) 28),Z2226,(R u122 Z3092 122)⟩,⟨⟨Z621,Z4088,Z621,Z621⟩,(R u91 Z1591 91),Z2372,Z3375⟩,⟨Z823,Z1817,(R Z2487 u128 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1132 21),Z2026,(R u120 Z2837 120)⟩,⟨⟨Z360,Z4020,Z360,Z360⟩,(R u85 Z1475 85),(R u12 Z2242 12),(R Z3183 u58 58)⟩,⟨⟨Z697,Z4109,Z697,Z697⟩,(R Z1656 u128 128),Z2390,Z3452⟩,⟨Z921,Z1859,Z2615,Z3713⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3940,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1182,(R u120 Z2056 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u12 Z463 12),Z4038,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1530,(R Z2275 u76 76),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u75 Z756 75),Z4127,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1732,Z2418,Z3519⟩,⟨Z972,(R u101 Z1894 101),Z2656,Z3763⟩⟩,⟨⟨⟨Z177,Z3961,Z177,Z177⟩,(R u120 Z1228 120),(R Z2165 u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z506 u76 76),Z4070,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1553,Z2343,Z3319⟩,⟨⟨(R u12 Z789 12),Z4147,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1774,Z2458,Z3587⟩,⟨Z1038,(R u101 Z1934 101),Z2688,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u120 Z2791 120)⟩,⟨⟨Z305,Z3993,Z305,Z305⟩,(R u28 (R u12 Z1410 12) 28),(R u12 Z2230 12),(R u57 Z3112 57)⟩,⟨⟨Z647,Z4097,Z647,Z647⟩,(R u91 Z1597 91),Z2376,Z3399⟩,⟨(R u21 (R u1 Z836 1) 21),Z1825,Z2548,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2042,(R u120 Z2841 120)⟩,⟨⟨Z379,Z4024,Z379,Z379⟩,Z1504,Z2252,Z3219⟩,⟨⟨Z719,Z4114,Z719,Z719⟩,(R u37 (R u1 Z1666 1) 37),Z2395,Z3463⟩,⟨Z925,Z1867,Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R u12 Z474 12),Z4042,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1537,(R u101 Z2311 101),Z3267⟩,⟨⟨(R u75 Z768 75),Z4133,(R u75 Z768 75),(R u75 Z768 75)⟩,Z1751,Z2425,Z3525⟩,⟨Z989,(R u101 Z1901 101),Z2663,Z3778⟩⟩,⟨⟨⟨Z186,Z3967,Z186,Z186⟩,Z1288,(R Z2192 u11 11),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u75 Z551 75),Z4074,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1573,Z2348,Z3325⟩,⟨⟨(R u12 Z794 12),Z4153,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1787,Z2462,Z3608⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R u120 Z2692 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u120 Z2795 120)⟩,⟨⟨(R Z326 u5 5),Z4001,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u28 (R u12 Z1414 12) 28),Z2234,Z3162⟩,⟨⟨(R Z665 u69 69),Z4101,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1609,Z2381,Z3433⟩,⟨Z883,Z1842,(R Z2563 u58 58),Z3683⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3907,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R u120 Z2047 120),(R u120 Z2888 120)⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,Z1515,Z2260,Z3233⟩,⟨⟨Z723,Z4118,Z723,Z723⟩,(R u101 (R u65 Z1698 65) 101),Z2402,Z3493⟩,⟨Z936,(R u37 Z1873 37),(R (R Z2644 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3952,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1219,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1541,Z2330,Z3274⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,Z1758,Z2430,Z3557⟩,⟨(R u28 Z1000 28),(R u37 Z1907 37),(R u120 Z2678 120),Z3784⟩⟩,⟨⟨⟨Z247,Z3971,Z247,Z247⟩,(R u28 Z1302 28),Z2201,(R u57 Z3002 57)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4079,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1582,Z2361,Z3330⟩,⟨⟨Z805,Z4159,Z805,Z805⟩,Z1797,Z2472,Z3619⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩⟩,⟨⟨⟨⟨Z61,Z3882,Z61,Z61⟩,(R u85 Z1112 85),Z2018,Z2824⟩,⟨⟨(R Z348 u69 69),Z4013,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1452 21),(R u12 Z2238 12),Z3173⟩,⟨⟨Z674,Z4105,Z674,Z674⟩,Z1646,Z2386,Z3439⟩,⟨Z904,Z1849,(R Z2590 u113 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z429 u11 11),Z4033,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1520,(R Z2271 u76 76),Z3237⟩,⟨⟨(R Z747 u11 11),Z4123,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1726,Z2413,Z3512⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),Z2649,Z3758⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3956,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1224 120),(R Z2141 u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z502,Z4066,Z502,Z502⟩,Z1545,Z2339,Z3283⟩,⟨⟨(R u12 Z784 12),Z4142,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1770,Z2437,Z3566⟩,⟨Z1018,(R u37 Z1911 37),Z2683,Z3791⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u122 Z1334 122),(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4083,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,(R u91 Z1586 91),Z2367,Z3339⟩,⟨⟨Z813,Z4166,Z813,Z813⟩,Z1811,Z2483,Z3645⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u101 (R u85 Z2742 85) 101),Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
