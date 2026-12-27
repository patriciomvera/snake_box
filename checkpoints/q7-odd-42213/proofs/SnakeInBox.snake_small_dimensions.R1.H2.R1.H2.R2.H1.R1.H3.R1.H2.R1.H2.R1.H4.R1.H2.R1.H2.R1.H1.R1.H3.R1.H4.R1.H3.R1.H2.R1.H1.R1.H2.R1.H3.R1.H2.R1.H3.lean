import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2749057 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 12819095695) (lf 125359358771296) (lf 12819095695) (lf 12819095695)) (lf 1564735) (lf 139103053717661)) (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 56628540137479) (lf 127008023044231) (lf 1925347)) (node (node (lf 46732801122323) (lf 116558702215196) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 1958095) (lf 7986667575)) (node (node (lf 1253401) (lf 11275272232) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 66526426882133) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 6509830161) (lf 1925240) (lf 6509830161) (lf 6509830161)) (lf 860289795624386718) (lf 1695903)) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (lf 22542605918217) (lf 7969930299079227113608) (lf 1958119)) (node (node (lf 99516339626131) (lf 116558836432926) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 15101206733) (lf 68726792364093)) (node (node (lf 119309428007061) (lf 13087719478) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 66526426767385) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (lf 417827) (lf 1613893) (lf 1876069)) (node (node (lf 25840603766799) (lf 116557896908816) (lf 25840603766799) (lf 25840603766799)) (lf 483375) (lf 1794243) (lf 958515)) (node (node (lf 1237015) (lf 1597475) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 14295916691) (lf 3195139)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 8254873627) (lf 8255152219) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (lf 88255274414894044026257412) (lf 117111747289221) (lf 15504023753)) (node (node (lf 7674638256168252850316) (lf 123155503644696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009381) (lf 14027432077) (lf 137454121795762)) (node (node (lf 84023517546404981246148614) (lf 1925283) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 29140480991253) (lf 990909030104334484) (lf 3178765)) (node (node (lf 121508719730837) (lf 126457259802696) (lf 121508719730837) (lf 121508719730837)) (lf 4094009373) (lf 68725718556701) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 2214846493) (lf 15033368672) (lf 2214846493) (lf 2214846493)) (lf 4228309023) (lf 9298154428528259072156)) (node (node (lf 110511187370119) (lf 3359091) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 1646665) (lf 13429788191944845393964)) (node (node (lf 29138736029701) (lf 126454307012636) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 53331750412305) (lf 8389615675)) (node (node (lf 84628054144109948558278664) (lf 13087703092) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11437260579116744491030) (lf 53332287348761) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 499745) (lf 6510288929)) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1333091880732508168) (lf 876621) (lf 1958063)) (node (node (lf 99516339658901) (lf 126454441230366) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 123709085524113) (lf 139105000063196)) (node (node (lf 7969714099905612644488) (lf 125356540198966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 123709622509769) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3195229) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 46734143692805) (lf 13134568224772871192612)) (node (node (lf 96217938927759) (lf 9664659472) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 5436448837) (lf 1007715)) (node (node (lf 30238650343447) (lf 13423108168) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 1744981) (lf 3293443)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 14832853147) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3539301) (lf 22541666164743) (lf 22541666164743)) (lf 99517413499013) (lf 8412670170696942895236) (lf 15503794345)) (node (node (lf 1812111379) (lf 15771828248) (lf 1812111379) (lf 1812111379)) (lf 7315234829) (lf 15906611405) (lf 8121131061)) (node (node (lf 87421443301511) (lf 16912769148) (lf 87421443301511) (lf 87421443301511)) (lf 11363716796102272647188) (lf 12618104419557713788998) (lf 3326223)) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810909) (lf 123709890977949) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 2214846481) (lf 15772450916) (lf 2214846481) (lf 2214846481)) (lf 11732412989545260630046) (lf 1843415)) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 12101460469257547055112) (lf 16980484269)) (node (node (lf 46731190509573) (lf 10603487262) (lf 46731190509573) (lf 46731190509573)) (lf 7449600047) (lf 12396644407632502292496) (lf 16980599003)) (node (node (lf 10330573015638421438472) (lf 123157382692916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512784544503480342) (lf 53332287332425) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 123705863938193) (lf 565315) (lf 15101206689)) (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (lf 11879653541) (lf 12175328519692063703106) (lf 1958065)) (node (node (lf 117110136316053) (lf 138549069316126) (lf 117110136316053) (lf 117110136316053)) (lf 26941055115281) (lf 5839167571) (lf 1958079)) (node (node (lf 7969822190145161560200) (lf 12214796342) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716906541208) (lf 123709622493337) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (lf 55528357437477) (lf 97926090784102505085681668) (lf 1062975421309026468)) (node (node (lf 26939175854089) (lf 10200834072) (lf 26939175854089) (lf 26939175854089)) (lf 1532067) (lf 6241755205) (lf 679987)) (node (node (lf 47832447000599) (lf 14362632278) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 102762089264516544363790356) (lf 3416479)) (node (node (lf 51131384569883) (lf 983107) (lf 51131384569883) (lf 51131384569883)) (lf 1548349) (lf 68725718605909) (lf 3309875))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (lf 8412490009117514285188) (lf 56630687899719) (lf 1646761)) (node (node (lf 10403111059) (lf 10469269532) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 5436465223) (lf 7852564565)) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 12618104419557713690646) (lf 3211543)) (node (node (lf 34636696870935) (lf 15772319828) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021021) (lf 123709890928845) (lf 3211583)))) (node (node (node (node (lf 873787397950718084) (lf 3539273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2214830097) (lf 15772467302) (lf 2214830097) (lf 2214830097)) (lf 105015642808479) (lf 1794263)) (node (node (lf 7379454313395251101828) (lf 3473785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322021408760414342) (lf 14027399365) (lf 9298226494919463764140)) (node (node (lf 83418980840616371454885892) (lf 100066161770526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819243183) (lf 123709085573265) (lf 8389615725)) (node (node (lf 101715631349911) (lf 15772057652) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 48933972287513) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (lf 1008894837821505680) (lf 1614019) (lf 6913040483)) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 1925325) (lf 130857723101360)) (node (node (lf 117110136283269) (lf 12080930868) (lf 117110136283269) (lf 117110136283269)) (lf 11879702697) (lf 5839151123) (lf 1024097)) (node (node (lf 50029859676187) (lf 14227767363) (lf 50029859676187) (lf 50029859676187)) (lf 8254890043) (lf 977398781112287384) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (lf 55528894341157) (lf 112713432342661) (lf 13208400242012121219110)) (node (node (lf 82209907429036952849072136) (lf 100065759117336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288703013) (lf 7315496973) (lf 2056371)) (node (node (lf 47830836371463) (lf 15302156388) (lf 47830836371463) (lf 47830836371463)) (lf 12550856883) (lf 102762974726248130400518164) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 116561655005256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 68725987057749) (lf 3473717))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546759) (lf 98531217785703672605851654) (lf 876643)) (node (node (lf 15944596496403) (lf 100066027552796) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 5302181903) (lf 8121147479)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 972895731106496662) (lf 3375385)) (node (node (lf 10551816850933027094542) (lf 126458199326806) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 139100905906333) (lf 123709890863261) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 139103053652125)) (node (node (lf 84122371432583) (lf 3309935) (lf 84122371432583) (lf 84122371432583)) (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 15944596496389) (lf 117658213859356) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 1695887) (lf 1693419988264583256)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 48934106603545) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 16912449643) (lf 88521357631641) (lf 88521357631641)) (lf 516157) (lf 1008926177661403294)) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 647245) (lf 16040911055)) (node (node (lf 117108525670547) (lf 117658348077086) (lf 117108525670547) (lf 117108525670547)) (lf 12819226767) (lf 123709085556881) (lf 114852565098911132447113276)) (node (node (lf 119309428072601) (lf 109963377180726) (lf 119309428072601) (lf 119309428072601)) (lf 855784546461073558) (lf 123709622509781) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 46734412161093) (lf 55531981545509)) (node (node (lf 43432789811215) (lf 117657408552976) (lf 43432789811215) (lf 43432789811215)) (lf 876603) (lf 1925339) (lf 974947)) (node (node (lf 17044108140563) (lf 1335363) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 14698602707) (lf 3227907)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 8255135771) (lf 3522861))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 125908377182341) (lf 15504023721)) (node (node (lf 7674638256168252850312) (lf 125354526933016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3020201997) (lf 14832738501) (lf 8389599349)) (node (node (lf 87421443301523) (lf 983075) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8389107757) (lf 105181121531399715726917660) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 4228243487) (lf 1843419)) (node (node (lf 110512261111943) (lf 3391859) (lf 110512261111943) (lf 110512261111943)) (lf 96218610196615) (lf 40136939708425) (lf 16980484325)) (node (node (lf 46730922074117) (lf 10469859356) (lf 46730922074117) (lf 46730922074117)) (lf 3154436111) (lf 53331750395977) (lf 8255135803)) (node (node (lf 10330573015638421454868) (lf 109963242962996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437512784544503578662) (lf 66526426882121) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (lf 123705863954577) (lf 401441) (lf 12986944727638820388896)) (node (node (lf 9887797121271134789636) (lf 3416479) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1333091880732491784) (lf 745551) (lf 16040714415)) (node (node (lf 117108525703317) (lf 10604077086) (lf 117108525703317) (lf 117108525703317)) (lf 26941189333009) (lf 14027399313) (lf 139105000063164)) (node (node (lf 7969822190145161576596) (lf 126456051843126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 123709622509721) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 55530236715013) (lf 13134604253569890156580)) (node (node (lf 927837191354318991) (lf 138548129792016) (lf 927837191354318991) (lf 927837191354318991)) (lf 1925293) (lf 6241787981) (lf 1007667)) (node (node (lf 47830836387863) (lf 14227767331) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 51133264076869) (lf 3318163)) (node (node (lf 1286173) (lf 876611) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 1794203) (lf 3244337))) (node (node (node (lf 40133852209159) (lf 3359079) (lf 40133852209159) (lf 40133852209159)) (lf 125906229502117) (lf 1630279) (lf 1876169)) (node (node (lf 1812127763) (lf 10201530392) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307602444) (lf 14832738445) (lf 8389566565)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025196665124454420) (lf 12617969311018801217558) (lf 3522833)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3244349)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 6509830175) (lf 15301804132) (lf 6509830175) (lf 6509830175)) (lf 105015911309471) (lf 1843407)) (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 12101460473106039095304) (lf 15906480301)) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (lf 7449468943) (lf 123709085573321) (lf 16980598971)) (node (node (lf 88520954929301) (lf 125356405981236) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730988573316399126) (lf 66526963769429) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 581699) (lf 123709890961617)) (node (node (lf 112710479126669) (lf 9663963152) (lf 112710479126669) (lf 112710479126669)) (lf 12416524453) (lf 1695949) (lf 1941713)) (node (node (lf 99516339626117) (lf 11274616867) (lf 99516339626117) (lf 99516339626117)) (lf 3288670225) (lf 6107603027) (lf 16779165886)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 119311307448473) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 26939175837705) (lf 10939990040) (lf 26939175837705) (lf 26939175837705)) (lf 1925307) (lf 7315497029) (lf 111830139851395718072385586)) (node (node (lf 30238650327059) (lf 15033172003) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 102762974726248130400632852) (lf 3482023)) (node (node (lf 51129505521685) (lf 1597560) (lf 51129505521685) (lf 51129505521685)) (lf 4094124085) (lf 51133398294557) (lf 3375413))) (node (node (node (lf 40134925950981) (lf 3539303) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 47833655336967) (lf 126459139653800)) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (lf 11611185293) (lf 7449747535) (lf 7852564533)) (node (node (lf 100615985488019) (lf 109962437656616) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 12618104419007622332438) (lf 3227927)) (node (node (lf 34636696838159) (lf 14228062292) (lf 34636696838159) (lf 34636696838159)) (lf 103915996946589) (lf 139103322218709) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 15436021862) (lf 6509830173) (lf 6509830173)) (lf 12819292335) (lf 1794207)) (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8486322024707295297670) (lf 14564270277) (lf 1957999)) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (lf 11879702671) (lf 14027448465) (lf 68727732019293)) (node (node (lf 119307280507017) (lf 12080578612) (lf 119307280507017) (lf 119307280507017)) (lf 855785096552530086) (lf 66526426865689) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (lf 1335331) (lf 1630403) (lf 106993846205060452603936802)) (node (node (lf 918828892453707908) (lf 9664225296) (lf 918828892453707908) (lf 918828892453707908)) (lf 385069) (lf 1695939) (lf 974965)) (node (node (lf 6641530511650192507012) (lf 12214255651) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702673) (lf 6107586579) (lf 991329)) (node (node (lf 10404369013426366930962) (lf 14228676692) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341811) (lf 1008925627905540248) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (lf 55528894275589) (lf 125908377215173) (lf 13208400238163494748198)) (node (node (lf 6493974569610265067656) (lf 10201096216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 14027432133) (lf 1859795)) (node (node (lf 47832447049751) (lf 15435874339) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 990910679573217476) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 117661166649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4094074925) (lf 53332555767837) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 98531217821735768159698950) (lf 1007723)) (node (node (lf 29138736029715) (lf 10469531676) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 1712335) (lf 8121147447)) (node (node (lf 118209782145159) (lf 126455112319016) (lf 118209782145159) (lf 118209782145159)) (lf 828761849185206420) (lf 1777753) (lf 3408153)) (node (node (lf 10551816850382935736334) (lf 15772336214) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 851282596235411612) (lf 139103322218653) (lf 3473729))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022470681) (lf 15033262176) (lf 18144022470681) (lf 18144022470681)) (lf 4228341791) (lf 9298167940976811344076)) (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 29139004497941) (lf 123155772080156) (lf 29139004497941) (lf 29139004497941)) (lf 3288719375) (lf 1712209) (lf 2056315)) (node (node (lf 13745439023113) (lf 100067638165556) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 53332287348809) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 516145) (lf 1843297)) (node (node (lf 42333143965709) (lf 3309947) (lf 42333143965709) (lf 42333143965709)) (lf 1333091880732508196) (lf 630851) (lf 16040911023)) (node (node (lf 117110136283283) (lf 123155906297886) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715618958) (lf 14027432081) (lf 139105067049149)) (node (node (lf 119309428007049) (lf 117659958689846) (lf 119309428007049) (lf 119309428007049)) (lf 101717107974313) (lf 119311441764553) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (lf 1351843) (lf 55530505183301) (lf 13134604257418382426180)) (node (node (lf 9961593105863934074886) (lf 123154966773776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 974931)) (node (node (lf 47830433718291) (lf 1597603) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 14430134419) (lf 3252619)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341499) (lf 12765696388745191374874) (lf 3522863))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 8412670172896167502018) (lf 1892553)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 15906480325) (lf 8121131109)) (node (node (lf 100615582834835) (lf 1335416) (lf 100615582834835) (lf 100615582834835)) (lf 11363716799950764785700) (lf 1761367) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 13422755912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107741) (lf 123709890978005) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 18144022437905) (lf 126459138850916) (lf 18144022437905) (lf 18144022437905)) (lf 34638576148511) (lf 15101288607)) (node (node (lf 84122371432581) (lf 3506547) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707719) (lf 44535120453641) (lf 15906676941)) (node (node (lf 46732801155093) (lf 10469965852) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 53331750363153) (lf 13946297033705294348346)) (node (node (lf 10330573011789929414664) (lf 116560312827956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578646) (lf 48934106505241) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 1441185969645944864) (lf 15101305049)) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 12416524455) (lf 876623) (lf 16040911023)) (node (node (lf 99516071190661) (lf 15771877406) (lf 99516071190661) (lf 99516071190661)) (lf 3288719377) (lf 15101206673) (lf 139104999932092)) (node (node (lf 7969822186296669536392) (lf 12214689846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717040857256) (lf 119311441666201) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (lf 1351717) (lf 55531042086981) (lf 13134604257418382180388)) (node (node (lf 927837191354310790) (lf 85772107743256) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532079) (lf 7315529805) (lf 811091)) (node (node (lf 30238247673863) (lf 14228414548) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 51132995510293) (lf 3326211)) (node (node (lf 33537051025429) (lf 1925187) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 1810525) (lf 3309873))) (node (node (node (lf 40134925950983) (lf 3408231) (lf 40134925950983) (lf 40134925950983)) (lf 125906229436549) (lf 47834058006599) (lf 1876137)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 8707854109071898083468) (lf 8389566549)) (node (node (lf 100615582834823) (lf 100066832859176) (lf 100615582834823) (lf 100615582834823)) (lf 11363716799950764670996) (lf 12618104419557713788950) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 125358553464916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 121510733455517) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 138553766936676) (lf 2214830105) (lf 2214830105)) (lf 12819325111) (lf 15101190303)) (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707362447522) (lf 12101460473106039078920) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 92369580261406) (lf 46732801122309) (lf 46732801122309)) (lf 91277957943850287122137102) (lf 14027448521) (lf 2056379)) (node (node (lf 119307280507029) (lf 126455917625396) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091763) (lf 53332287332377) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (lf 725166411895472272) (lf 680003) (lf 1013430876934635680)) (node (node (lf 112711552868493) (lf 10939924496) (lf 112711552868493) (lf 112711552868493)) (lf 11342749833) (lf 1679555) (lf 1941681)) (node (node (lf 117108525670533) (lf 11275624488) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 5704933395) (lf 8389599329)) (node (node (lf 17044376608787) (lf 13422362691) (lf 17044376608787) (lf 17044376608787)) (lf 4228358203) (lf 123709622395033) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 97926681115943859833552900) (lf 56631493189671)) (node (node (lf 44531361882121) (lf 92369177608216) (lf 44531361882121) (lf 44531361882121)) (lf 1053944579064430754) (lf 5167947789) (lf 2056419)) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 102762974708232082422267924) (lf 3514795)) (node (node (lf 51129237020685) (lf 16912449603) (lf 51129237020685) (lf 51129237020685)) (lf 4094124061) (lf 68725718605853) (lf 3391797))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 56630687948871) (lf 893035)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 5436465167) (lf 7852433461)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 14430134471) (lf 3277079)) (node (node (lf 10551816850933027127318) (lf 138552693194836) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 139100905971885) (lf 123709890928797) (lf 3375425)))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 138553901154406) (lf 2214797329) (lf 2214797329)) (lf 12819292319) (lf 1761487)) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1384489) (lf 13490495625) (lf 1648378493627318350)) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 123709085556937) (lf 8389501021)) (node (node (lf 101715631349909) (lf 138550545711156) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552530070) (lf 66526963769417) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 303139) (lf 1728707) (lf 15504023779)) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (lf 483373) (lf 1794255) (lf 958563)) (node (node (lf 7822122132367603810436) (lf 12215148598) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 14430150867) (lf 3162371)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254906427) (lf 1008925627771322520) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (lf 88253503491431971867082756) (lf 117111478853765) (lf 1071983720075411622)) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702989) (lf 14832771277) (lf 1859763)) (node (node (lf 47832446984199) (lf 1925155) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 990910679573217428) (lf 3211529)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4094074909) (lf 68725718556749) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56627600613383) (lf 127008023060679) (lf 1941739)) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 1695943) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 11275165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846776247694688404) (lf 53332287348821) (lf 3473689)) (node (node (lf 10805829783) (lf 14362280022) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913260) (lf 139103053717709) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 4228309039) (lf 8265136760400524181660)) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 53331750412361) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 12080144436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 66526963769431) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 16912449656) (lf 88521357598865) (lf 88521357598865)) (lf 499761) (lf 6510321753)) (node (node (lf 9887797112474236461060) (lf 3342715) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1333088032240467976) (lf 745549) (lf 1958095)) (node (node (lf 86321931657349) (lf 125354929586206) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 15101206729) (lf 139104127525053)) (node (node (lf 6789122479188201341064) (lf 123157516910646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 119311441764505) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (lf 1368227) (lf 55531042054213) (lf 13134604257418382426148)) (node (node (lf 113809185431687) (lf 15771762704) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 1679437) (lf 974899)) (node (node (lf 17044108140551) (lf 13422362659) (lf 17044108140551) (lf 17044108140551)) (lf 3691421747) (lf 8043744303020015894674) (lf 3260675)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107379) (lf 1810651) (lf 3178801))) (node (node (node (lf 22541129293831) (lf 3506533) (lf 22541129293831) (lf 22541129293831)) (lf 125906229469349) (lf 8412634141899923931268) (lf 1892521)) (node (node (lf 1543675923) (lf 10201423896) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 13758931085) (lf 8121131093)) (node (node (lf 118207768879251) (lf 16912449571) (lf 118207768879251) (lf 118207768879251)) (lf 11363716799950764785684) (lf 48934106488855) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 139103322218715) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 2214846489) (lf 15301697636) (lf 2214846489) (lf 2214846489)) (lf 34638307647519) (lf 15101255887)) (node (node (lf 92919001325701) (lf 3539315) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 12101460473106039095364) (lf 16980484301)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 4228243471) (lf 12396576851988690042896) (lf 2072827)) (node (node (lf 10330573015638421454856) (lf 117659824472116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512780695877238806) (lf 66526426882073) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 123705863938201) (lf 1597507) (lf 15101304993)) (node (node (lf 112709673787525) (lf 83572547584016) (lf 112709673787525) (lf 112709673787525)) (lf 11342766217) (lf 876635) (lf 1958125)) (node (node (lf 117108257235077) (lf 10604183582) (lf 117108257235077) (lf 117108257235077)) (lf 3288703017) (lf 1728595) (lf 139104060407996)) (node (node (lf 7969822190145161576584) (lf 15772074038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717040758936) (lf 123709622493385) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (lf 29140078370853) (lf 55531042021381) (lf 130307497435301)) (node (node (lf 1187857) (lf 86871619387416) (lf 1187857) (lf 1187857)) (lf 1925295) (lf 5436448781) (lf 811059)) (node (node (lf 47830433718279) (lf 14362001443) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 102762974726248130400632900) (lf 3350935)) (node (node (lf 51129237069845) (lf 1925315) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029082) (lf 53332555817045) (lf 3277107))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 56630151028807) (lf 15369576617)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 1695823) (lf 8389566517)) (node (node (lf 118207768879239) (lf 11274838056) (lf 118207768879239) (lf 118207768879239)) (lf 103915996995749) (lf 103367511405016791359471638) (lf 3277077)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 139103053766813) (lf 3162431)))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 15435915366) (lf 53328528777241) (lf 53328528777241)) (lf 12819325087) (lf 1843359)) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 110514274869385) (lf 139104127393965)) (node (node (lf 83417800140907063963435012) (lf 98966650126366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 15101206735) (lf 2072701)) (node (node (lf 88520954929289) (lf 12080472116) (lf 88520954929289) (lf 88520954929289)) (lf 105015777091735) (lf 66526426865737) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (lf 1008894837821505688) (lf 811075) (lf 1859683)) (node (node (lf 112710479093893) (lf 92368640737296) (lf 112710479093893) (lf 112710479093893)) (lf 12416524425) (lf 1794253) (lf 1712305)) (node (node (lf 117110136348821) (lf 12080021539) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 6107619411) (lf 1024121)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 4094124083) (lf 1008925627905638600) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (lf 55528088969221) (lf 117111747322053) (lf 13208400242012121219142)) (node (node (lf 82209907429036952849072140) (lf 98966247473176) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1417261) (lf 7315628109) (lf 2056403)) (node (node (lf 47832446984211) (lf 15301640227) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 102762974726246480931749908) (lf 3547567)) (node (node (lf 51131384569877) (lf 16913031292) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860085) (lf 53332555767885) (lf 3424565))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 56630687883271) (lf 909419)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 12684992653) (lf 7449731143) (lf 8121147495)) (node (node (lf 100615985488007) (lf 123156577386536) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163571364) (lf 14430036119) (lf 3293463)) (node (node (lf 10551816850933027127310) (lf 123159664394326) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100905971869) (lf 139103322218701) (lf 3408193)))) (node (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 6509830169) (lf 983147) (lf 6509830169) (lf 6509830169)) (lf 12819226783) (lf 1761439)) (node (node (lf 1155085) (lf 3162491) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 14564335817) (lf 1648378493627121710)) (node (node (lf 117108257235091) (lf 109961766567966) (lf 117108257235091) (lf 117108257235091)) (lf 11745419407) (lf 14027432137) (lf 8389369917)) (node (node (lf 119307280490633) (lf 12214362166) (lf 119307280490633) (lf 119307280490633)) (lf 828762948696850582) (lf 66526963769369) (lf 3162407))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (lf 319523) (lf 1859779) (lf 8634112179769926238370)) (node (node (lf 17043571204103) (lf 109960827043856) (lf 17043571204103) (lf 17043571204103)) (lf 876589) (lf 1925327) (lf 958547)) (node (node (lf 7822230220957683957892) (lf 548899) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686289) (lf 14698586323) (lf 3187075)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 3959840795) (lf 1794139) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (lf 88255274378863047984037892) (lf 125908377247941) (lf 1892581)) (node (node (lf 7674638247921714299016) (lf 109961363914776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 15906513101) (lf 1728691)) (node (node (lf 84022336846697872777953286) (lf 1335403) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 972894631594852500) (lf 3326217)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (lf 8389107765) (lf 51132995575837) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540203047) (lf 118210990497927) (lf 1958123)) (node (node (lf 46731190509587) (lf 109961632350236) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 13893165199) (lf 7986798647)) (node (node (lf 7896026205551422750854) (lf 15771959336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163456660) (lf 48934106603593) (lf 3490073)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 121510330736797) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2386c67b0e19 0x15a2514c4710b0a 0x161c4f54a2b88ea 0x16044fb49e993d2) (w 0x24322c9c9e90b26 0xfcc1bf49e98c02 0xe72516c13304d2 0x14c42b64a2f86a6)) (q (w 0x28ce45588629463 0x15ae2b886c50ad5 0x1de42b8c759106e 0xd9a51ac18f0d8b) (w 0x28de1a386f5021a 0x203c51cc8ad106d 0x196c367838e901f 0x1d4c3aa886f0fca))) (q (q (w 0x9ec2b5883d107e 0x28ee380875388e2 0x22a251ec8ad0fbd 0x160c0c548a99156) (w 0x31c06f4a3f82a2 0x119a520c4c50176 0x156c2ae868b0072 0x290e29f87110e52)) (q (w 0x7940f683c90391 0x291e51c8778948b 0x16340c78a498ada 0x1b442b64a4b80ee) (w 0x1b5c2ae4a4d8d8e 0xd1c1c64a4f8e52 0x1c3c3944a5182b6 0x14c42bf855294a7)))) (q (q (q (w 0x6fc09081e294ab 0xf740828366837f 0x6ba52bc6d10d7e 0x18e432b4a598452) (w 0x27942d989f294b7 0x279252fc8eb14bb 0x23ac530ca090b6a 0x1e16455878494c7)) (q (w 0x20aa532c1310ab9 0x1e1a533c837115a 0x1fda534c7d7112e 0x1a2c5294a6b9156) (w 0x29be387872c94db 0x1552538c8ad10a1 0x16042b48a7394ce 0x1b4a53ac5310dce))) (q (q (w 0x2602444c7591112 0xfd43964a778756 0x16cc4f54a798e1e 0x16c44ec4a7b93ba) (w 0x1f5a53dca7b0b6a 0x16b44fb47d7912e 0x16d44ed4a7d93ba 0x18a53eca7d0b56)) (q (w 0x221c41e4a7f88fe 0x28f43e94a8190de 0x2a1620e83a09507 0xe72543c6cd0c95) (w 0x22ac4164a89883a 0x29c653888369517 0x29a60ee8a6906d5 0xd8c2168a6b0fa9))))) (q (q (q (q (w 0x170c1e081bc951b 0x1e1c44b882e8783 0x1e1e0ee85570b87 0x2492417c4570ab5) (w 0x266a547c91f0b6a 0x1c3c3954a7794ee 0x29d637c8a749523 0x1fd2549c77102bd)) (q (w 0x1f5c1b64a95947a 0x2a3421686c10ff2 0x23dc09889008faf 0xc3c185838a951b) (w 0x2a5e22b8562861f 0x18d23efc7df0715 0xd1c1b44a998a4e 0xdb436083629537))) (q (q (w 0x266c09889f286c7 0x2a76345872e86db 0x1e223a5c74b0eed 0x4c44ce47558eaa) (w 0x213c411477793ea 0x1e2616284b10f76 0x2a7e092835706f1 0x1562550c26306fd)) (q (w 0x1ef22a8c5510d7e 0x22522acc2c50e9e 0x15723dec7d51156 0x1b3c3254aa38a7a) (w 0x2a9e1fb872c954b 0x26323b9c8910ee5 0x263654681290256 0x2612546c6010ab9)))) (q (q (q (w 0x25b2554c96b0752 0x2aa655483ab074e 0x2aae47a83a911f1 0x1f52556c2ed05a9) (w 0x274c00c4aaf9156 0xea44d649d392ca 0xea44d84ab192fa 0x2ad6347872e9567)) (q (w 0x215c3ed4ab78c06 0xda455dc8331573 0xd1c55fc555157b 0x221c4184ac18dea) (w 0x192c2aa8ac390ca 0x2b1e3878aa6958b 0xb52564c3f706f1 0x1b442ab4acb882a))) (q (q (w 0x215c4194acd86d6 0x2b3e37a8abe9067 0x2b4611782231249 0x2252569c6850e5d) (w 0x2b5e2aa8ad59516 0x155256cc8ad10d5 0x1eec1624adb8da2 0x2b762f98a6e8f77)) (q (w 0x6256fc5fb154d 0x24f248ec913123a 0x2b861238249073e 0x2a5a564c3531591) (w 0x2540d44ae38bfe 0x1f5445587aa95cb 0x49c0d84ae7854a 0x1eb444b87f895d3)))))) (q (q (q (q (q (w 0x15cc3ab88408f5b 0x1b441b347f98fce 0x2bb610988ce95d7 0x1d0a409c8971025) (w 0x143dc8aef9122 0xfbc1fa82d495e3 0x14577881e95e7 0xd1c1b24aef8962)) (q (w 0x2bde448881e95eb 0x204257cc35306f5 0xe2a57dc82d1156 0xfe416a4afd868e) (w 0x95432543f187e2 0x1d363a7874c95ff 0x19123a7c35701e9 0x20b4431854f0d9a))) (q (q (w 0xd6437047518ea2 0x2c0642b883e90c7 0x9541524b038fca 0x2c1e1ac82d4960b) (w 0x154a584c7110dc1 0x2c2e37a85db0226 0x2c3629887010ad1 0x2942587cb030ad5)) (q (w 0x1c5416a4a518e02 0x2c4e581838e9623 0x1e0240bc857102d 0x111c2a747818eae) (w 0x2c5e08388f6962b 0x1d0e3a287430009 0x23fa3a2c7590fbd 0x12423acc907088e)))) (q (q (q (w 0x111c4c947df80f6 0x111c4d14b199316 0xec2344b1b9352 0x2c7e1a98376963b) (w 0xaa43d9c7570f65 0x1f9e3ab87e69643 0xb123abc7570fb9 0x1ee416247dd95e2)) (q (w 0x207e40f84b08f73 0xfb61f983ed05a9 0xfdc55386d906f9 0x1f54455877a95e3) (w 0x2c8e17883788fab 0x2c9637a810d06d1 0x2c5a40ac8871029 0x2bec2aa4b17821a))) (q (q (w 0x2c9e545877a95f7 0x1cf639f873d0009 0x1df439fc8870f5d 0x2c4e589856e8f5f) (w 0x2c92594c1410ad5 0x1a0c5884b258eae 0x154c593818a9623 0x2cb659385529657)) (q (w 0xe420a6c14d031d 0x1cca597c7010812 0x29ac4164b318e1e 0xe44363838894d7) (w 0xe460a589188713 0x15ba599c6d10add 0x9541534b358d7e 0x2ce605880e0966f))))) (q (q (q (q (w 0x1aec3bf8ab906cd 0x2cee19f80e09573 0x2cf62a0835b0dc1 0x2c4a59fc8ad0f51) (w 0xc7c06d4b138e02 0x2d0e1e483fc9683 0x15ba5a2c0970361 0xe4e38083931606)) (q (w 0xd9a079c0f30a8d 0x11042b145479506 0xa92581c6451507 0x22b44304b478f66) (w 0xda436786469693 0x2d3618f80cc9697 0x1b825a7c07b0551 0x130c34089cf01e6))) (q (q (w 0x440be40f38d06 0x178452a4b51802a 0x2d4e2f0855294ab 0x1e225aac5290941) (w 0x5f25abc1b70372 0xb525acc009000e 0x15142bc4b5b8d5a 0x299c2a94b5d82ea)) (q (w 0x1d445f4b5f9462 0x2cb40c44b6180f6 0x2cb637885548313 0xb241aa827106ed) (w 0x2d96455886c96c7 0x2d9e02f8061073d 0x9c25b4c6cd0cb5 0x14c0d74b6b8076)))) (q (q (q (w 0x6c4017837a96db 0x21c432d4b6f825a 0x20fe41f86cf10ae 0x44c1f485e11599) (w 0x15bc41f8392959b 0x147431a43938dfa 0x19125b8c5f7107f 0x6e40ec4b739586)) (q (w 0x2dde342872a96eb 0x20b2437c88710dd 0x2cfc4354b6596ca 0xc5c0b6829690d7) (w 0x2cfe1cd839d048e 0x1f725bcc09115d1 0x6dc0da80bf0182 0x2fe10381f503f2))) (q (q (w 0x2b325bdc46b0cb9 0xe7a566c8310fb2 0x221c4324b7d8282 0x6bc01681aa90cb) (w 0x1cb436c837896ff 0x153c2aa85cd01ee 0x1b645bb864c9703 0x2dde1bf8379049a)) (q (w 0x15ba5c1c2910735 0x28e44494b6996d2 0x7060e083ce970b 0x154a5c3c4410c95) (w 0x1a2c3954ad595aa 0x2e2e2d581ae9713 0x192c5a4cb49106d 0x18e423884470ade))))))) (q (q (q (q (q (q (w 0x2ab618c8aac971b 0x1cca5c7c1310abd 0x125c8c65d0daa 0x28c5ab474d8e9a) (w 0x2e4e10381d903ba 0x15a25cac293073d 0x20b641688ab1072 0xffa565c41b1595)) (q (w 0x9b41bd4b97859a 0x153c0e781f484db 0x225c41587910aaa 0x15b441b883b115a) (w 0x1bc4298857f088e 0x1ccc190839a8f23 0xe7a41bc70f0836 0x20ee1a98a2f063a))) (q (q (w 0xfd41f7883705a9 0x1c4c41d82d4912f 0x2e6e31c86589733 0x5fa591cb2306f5) (w 0x12420bfc009000e 0x1ffc3fe4afb95f6 0x2e765658a2e8ffb 0x11c45cfc6390cb5)) (q (w 0x2e8e10487909743 0x18ce39486330d71 0x225a5d0c6fd1741 0x16344f2489786a6) (w 0x2e9e2bf8a30974b 0x1b8c2c0853116a5 0x2eae2f9855c9753 0x2eb637a811316a5)))) (q (q (q (w 0x157a5afc53116bd 0x11c42b44baf8062 0x1e563ff87949763 0x114c2588af71005) (w 0x1a2c5b5837a95ef 0x158c52786df0d22 0x4c42d885f314ca 0xd4c0b58a8896d7)) (q (w 0x24c40ad89b29767 0x1ca436a8650976b 0x24a40ad89aa976f 0x279c2238a149773) (w 0xcc17982709777 0x2d3602c8b4c977b 0xa625dec2451779 0x91c14a4299848e))) (q (q (w 0x121e21d8486852b 0x18fa242c43b0909 0x10ec241443f887e 0x119621c84648907) (w 0x11a2233c43908cd 0x91c14d44698872 0xa5e12382968537 0x9c231fc67d0d31)) (q (w 0x9141374271848a 0x1a6621c8b1c84df 0x2ab258ec3a71765 0x19d43444aad848a) (w 0xa0e11f82828d13 0xa12143c23f050d 0x9041a84285847e 0x1156218845486a3))))) (q (q (q (q (w 0x11ea229c43108a5 0x10cc23c447b8866 0x97611e825c88f3 0x114234fc6770d3d) (w 0x19dc34e44518862 0x18ee33c863a8d3b 0x98212fc23d04bd 0x1ba454d4261847a)) (q (w 0x28a637e8a289537 0x2bfa515c6fd1455 0x56c5974bb38de6 0x2d4e3768b52965f) (w 0x2d8a566c6ed1599 0x13045214b6385a2 0x29060098a409487 0x125c6c6fd1719))) (q (q (w 0x1d0400247498e92 0x163a380048e83 0xb123a3c7b50589 0x1efc17542c58f6e) (w 0x1ede3e082ea8f6b 0xc52175c7c305d5 0x1f3c1a843158f8a 0xd463e883508f7f)) (q (w 0x12c21e1c7e90785 0x207425847c19036 0x1f1641084b08f87 0x12c23e7c8230961) (w 0x210c2e244b1904a 0x171642285c48fa3 0x18ea3f4c85f0c75 0x216c31d481b90ba)))) (q (q (q (w 0x207644586d28c77 0x1b4a410c88f0da5 0x229c38646d3911a 0x2096452870c9047) (w 0x1e32386c89f0e19 0x22b41e1478d915a 0x1f4645687d08787 0x17123dac8ab0f69)) (q (w 0x22ac40e45c59156 0x1ede44387b6903b 0x1e4a3bfc8570efd 0x1ffc3c5479390ae) (w 0x1dae3ff876a8f17 0xc52175c7ff05d5 0x22843f743158ffe 0x1e7e450879e8fdf))) (q (q (w 0x1d1a3ffc8a11011 0x22843e047479142 0x18ee450863a8f83 0x2122386c8a10e19) (w 0x228c3a048099146 0xb1645182c48e83 0x1e623e1c8a30f85 0x22443d147999122)) (q (w 0x200e44888028f47 0x12405c8911015 0x22043e240059102 0x1d9e42787668f8b) (w 0x1d22402c84f1009 0x213c3e74749909e 0x1da63f987688f9f 0x1e9a3cec7f30f39)))))) (q (q (q (q (q (w 0x1fcc3af47a78fe6 0x1d963f987648ebf 0x623f9c9cf0031 0x10f400c44bb8976) (w 0x10e621c8018887b 0x62421c9410031 0x10ec00c442f885e 0x12d625a80188877)) (q (w 0x62260c4c10031 0x271c00c484592e2 0x213e4db80189093 0x6242bc9bb0031) (w 0x26fc00c485b93ae 0x217e4d0801890bb 0x62440c8dd0031 0x262400c48879386))) (q (q (w 0x223645e80189117 0x131200cc8fd0031 0x25142624017802e 0x3600684c4911f) (w 0x223a009c0130989 0x25843f944c592c2 0x10fe125843e8fe7 0x10ba421c23b1085)) (q (w 0x90c3f4442f9286 0x206e121881a8fd3 0x211231dc2430c75 0x25644244845926a) (w 0x213e4a4884e9093 0x216a42bc94d10ad 0x254442e485b92d2 0x217e49e885e90bb)))) (q (q (q (w 0x221a440c8d31101 0x24e4445488792aa 0x223645a888c9117 0x290a00cc8f30031) (w 0x1c520488f896e 0x227e12a8b4a9123 0x2286009800d0879 0x2944451ca950859)) (q (w 0x95432648a58812 0x9545528364914f 0x1a3c30988a09157 0x293c2a0853f0cfa) (w 0x10f2450c5f30aba 0x15742b1854108ba 0xf7c48748ad8be6 0xd243ee48b587ba))) (q (q (w 0xbc13848bd8696 0x22aa46ec37b1646 0x22ae3798aaf1466 0x34009801713a5) (w 0x59421c48f39442 0x5944e948fd82da 0x56c1c6493d82da 0x1f9c1c649418812)) (q (w 0x14c44168bac928b 0x184c009482d88e2 0xffc1bc49498c16 0xffe36c87151646) (w 0xdea38ac7bd06cd 0xe724a6c26706ae 0x2b5c38149619596 0x162c4ec49718226))))) (q (q (q (q (w 0x134c3c449898b02 0x191c325867505be 0x262c23889949343 0x14e42398742936f) (w 0xdea4ddc56d0ad6 0x270e1a989bf84ca 0x271e37c85811461 0x273e37186e51429)) (q (w 0x264a4ebc5410871 0x1e1a4ecc6e50dd2 0x286378844f0142 0x20b62bf86fd1059) (w 0x2292520c4410c89 0x151c52848a587ba 0x27ca2a3c409068e 0x11042b04a438b2a))) (q (q (w 0xc6419180da952b 0x2a9601b837681b7 0x114256bcb6306aa 0x2ef40f64b4b9002) (w 0x14cc5774b6386fe 0x2b6c1b34bad8a6a 0x1f7256dcaaf1516 0xde213bc27704fa)) (q (w 0x15e256bc35515ae 0x9ec5cd4bbf8dae 0x7061aa81c09783 0x2f0e11f823d0549) (w 0x22625e2c34f0719 0x173c2a74bc78e7e 0x2f2e14382a49793 0x20725e6c5cd15a5)))) (q (q (q (w 0x50c0c54bcf8c86 0x1864479414381fa 0x2f4e598850117a3 0x1dba5eac7130e59) (w 0x139c05d476f800a 0x2f6613d865a97af 0x1cb25edc1370ab9 0x1c3c5488bd309d2)) (q (w 0x13a42f588f297bb 0x2f7e3878a910e5a 0x1d225f0c5fd105d 0x9e41c74be381f2) (w 0x1a40a3818e97cb 0x90c3238956828f 0x7240f44be7847a 0x139c01a846697d3))) (q (q (w 0x2fae09b81ed0ac2 0x2fb621a84310a9d 0xdfc1be8353075d 0x1f0443a868897df) (w 0x1d1c3e34bf18cea 0x209e3e088268f8f 0x201a5f9c2df0d11 0x10c401384510e9a)) (q (w 0x10cc21887de97eb 0x2fe633c864697ef 0x2fee11f823d054d 0x196a08cc76f0231) (w 0xc045cd476f8096 0x42c0c84bfd860e 0x219444c406f80de 0x1bdc31c87030c8e)))))))) (q (q (q (q (q (q (q (w 0x11345d64bff8dca 0x30065f685530aa2 0x22723b7c0490edd 0x1c0c0c78c038f02) (w 0x1f2e3a187ca980b 0x1932603c6390c89 0x1cb2604c4d109ae 0x21ea605c37d0db2)) (q (w 0x303633a8bf30ab2 0x7e25fac54d17e9 0x1912182c303060a 0x1bdc5cf44d789ae) (w 0x303e3428728973f 0x10e25fcc67517f1 0x1ec0c84c118076 0x305614883a29827))) (q (q (w 0xa9a0a6c0690299 0x4c4244c17804a 0x226a424c00d002e 0x9146084c19902e) (w 0x306e05481da9823 0x1d4626484cd0ea1 0x2a428787651051 0x19e4322450f899e)) (q (w 0x21bc44c47658cea 0x1a4454848298e06 0xb5260ec3f51133 0x9cc1d14c1f95ae) (w 0x290652085609843 0x1eea611c6a915e5 0x2172612c329065e 0x27ec00b800d0026)))) (q (q (q (w 0x11fc0bd8578984f 0x2cc46118bdc9853 0x28844b28c1d1596 0x14cc2a74bdd944e) (w 0x307e5798c1e9847 0x1a3c35c84dd0e51 0x186430e831911e6 0x307460f86a90e66)) (q (w 0x289c51089650e1e 0x23ca5eecbdd075e 0x2f7260fc6030bde 0x27f414e81810e72) (w 0x1bfc5e04bdd8e76 0x21ae43582a89857 0x30b63be88150929 0x18e45e084f70cb5))) (q (q (w 0x23ca5e0c27b0dfe 0x119a617c5150a3e 0x30c62ae855f09c6 0x1b82619c009024a) (w 0x1a443954c358e1e 0x1d0a61bc2d515e6 0x51e0a3814300de 0x138c61cc00d08cd)) (q (w 0x21ca61dc55d0abe 0x14cc5e44c3d8fce 0x1d163a287a89793 0x2a423d6c7ad0859) (w 0x21ac32d4c3f8cfa 0x21ae31c86ff04f6 0x1ebe15487af031d 0x3106124824506ed))))) (q (q (q (q (w 0x2f62621ca330c89 0x1a0421f4c458dfe 0x311e092855e887f 0x294a552caa506f1) (w 0x1cca624c68f0bfa 0xde2625c6a9083e 0xdf2626c13707da 0x31465de8c4f8dbe)) (q (w 0x26e2629c10716a5 0x10241c64c5597da 0x13942334c578292 0x52420481f888cf) (w 0x1f1e3e3833498b3 0x1bfc203827f0715 0x3176140838e98b7 0x317e27984f10cad))) (q (q (w 0x26d2630c87d0d3d 0x318e2198431091e 0xe22632c2890735 0x3c40e44c678812) (w 0x143ba815e98d3 0x38c01580ba8eeb 0xc84399402b81c2 0x31ae27e84868643)) (q (w 0x1cb2636c7371305 0x17cc2b14c6f8c5e 0x31ce345872898e3 0x124263ac8330aad) (w 0x121263bc471088e 0x1562bc860f00aa 0x6b263cc00d1089 0x191263dc39f00a6)))) (q (q (q (w 0x2340d84c7d8d0a 0x3206044843c98ff 0x31e600b801318f1 0x25da641c15b138d) (w 0x1440d84c858e76 0x20042294c878356 0x2c8c1384c898e7a 0x2c52646c37b1917)) (q (w 0x14f42bc4b158de2 0x324637e8a30991f 0xe6c649c2731741 0x325e28286b8992b) (w 0xa5a64cc4710ad5 0xb945f84c9b80ba 0x5140a7874c993b 0x26ee40f84b11376))) (q (q (w 0x327e2b58a810cad 0x156a650ca810cb5 0x111c5624ca38a7a 0x329e3788ca58c72) (w 0x1cba18bc317052d 0x2dcc2aa4ca98be6 0x164422385509957 0x7f40ff81e4995b)) (q (w 0x7fe0a8856e83fb 0x1572657ca3d1125 0x2ba2658c55b0072 0x4140c54ae9811e) (w 0x32d610f818a9967 0x32de08385db0aa1 0x10d4219858303fd 0x2aec1b34cb98e02)))))) (q (q (q (q (q (w 0x32f62d88a649977 0x28e465fc8930e05 0x4d422e85629983 0x27143728644826b) (w 0x10dc21886850d16 0x331639b89d09987 0x2752663c73b1381 0x2dc5224cc98e6e)) (q (w 0x29162c58568816f 0x2a2c665c8950e05 0x3336373859717da 0x17dc0e28613002d) (w 0x3421741c58bf6 0x17cc4dc4ccf802e 0x334637186e713aa 0x1c0a669c11306cd))) (q (q (w 0x10cc2484cd59832 0x10c457f4cd78862 0x2f6257fc6e9086e 0x15825ecc4370866) (w 0x33040ff464f8c9e 0x143e06a850e9983 0x15ec2d18cc11379 0x330637d84350866)) (q (w 0x210266cc70f15bd 0x1a3c3944945928a 0x2c3651c8b0c99b7 0x312a66ec3d114dd) (w 0x1d5c4344cdf8e1e 0x89e1138ae499c3 0x32da572cb010ae5 0x138c2af4cb78b2a)))) (q (q (q (w 0x1c043fc455f8aba 0x26f4204815b14a2 0x10cc30b86111236 0x338e4c387f9886a) (w 0x246a672c5f10ac5 0x1e4c3f24ce78c2e 0x315c20481f519d3 0x4342aa4ceb8292)) (q (w 0x33b621884350dea 0x63a677cb0d10c1 0x1bbc1b34cf180ee 0xf741b34cf3868e) (w 0x14f42d28be099eb 0x2a360958a8c8b4b 0x1cb25f0c53d0b4e 0x1cec4e84cf78dae))) (q (q (w 0x33ee39a89d499f3 0x10d40838a731971 0x2b7c6714cb98862 0x18444e04ce38e1e) (w 0x7d4674838c99fb 0x33fe1a3836699d3 0x30663818c1919ad 0x338e39b8ce313a9)) (q (w 0x26e43738cb911f6 0x267c2d485af137a 0x338c4cf45a98af6 0x1b0462b8ce69973) (w 0x10d40ff88410fce 0x26f466086fb0866 0x1ca2660c57b0b46 0x1c3c6668cc30b9a))))) (q (q (q (q (w 0x1cdc41889d510ca 0x26e437381070aaa 0x10d465c88fb1982 0x267c2bd86fb0862) (w 0x224a2d4c5a9136a 0x1bec2198703161a 0x1b9c2d589bd0af6 0x16a446d85b11372)) (q (w 0x29b466445a9933e 0x32f2316c62d161b 0x162c4dc89bd0a7a 0x8cc31a4cb98b2e) (w 0x1e428288db1176 0x26d466b8c6300f6 0x1cdc52989d498c7 0x21b451986450d0a))) (q (q (w 0x19c44e4896f17b2 0x1bec21b84310cca 0x2c344e2899f0dca 0x26f265cccb9136a) (w 0x236c2c78cc18c22 0x20a45ec4cb99972 0x19c44b74cc38df6 0x19944e48cc319af)) (q (w 0x1bec3814cc38dca 0x339e2a0855c99c7 0x32e45868cc31389 0x1cdc3444cc3933e) (w 0x1296252879d10f6 0xb942528c6304b9 0x28cc40b864b0c8a 0x330c67188951136)))) (q (q (q (w 0x2c344e286e51972 0x267c21b84310006 0x3322001c35d0b52 0x2a2c62a82e58be6) (w 0x173437d8703112a 0x12964cf800319a2 0x15ca2d4c013199d 0x18544de891b02b6)) (q (w 0x2c3621a84330c1e 0x2c342d4c9cd0b51 0x272433289b4961b 0x26f45ec858b18ab) (w 0x16a441e860f10de 0x183e2e386fb161a 0x25ba586c3190d71 0x17dc664460f8c1e))) (q (q (w 0x1294001899f0c1e 0xb944dc460f8ce2 0xc30789b50b2e 0x19ac4da4003894a) (w 0x129607b81a885cb 0x183e37385810e05 0x1ca25ecc2150315 0x1552631c4e509c6)) (q (w 0x1fe44cf4cb99976 0x16a2001c003130e 0x47c21747f98c26 0xe00189d0933f) (w 0x267a546ca8d11f5 0x25c46e499f825e 0x330e3878b889977 0x392667c5cd14d9))))))) (q (q (q (q (q (q (w 0x2e22668c5250166 0x331a680c70f07ee 0x1f1a001c9d10006 0x19ca3e3c9cb127e) (w 0x2240d4493f853a 0x21c047842e9397 0x33ee67d89c09a07 0x341621b84310c89)) (q (w 0x2a8e09885a71545 0x33ea22dc45b1945 0x14f42ad85f10bfa 0x33ee1ad839e9947) (w 0x15141cf828f00a9 0xc0b88d0306b6 0x1be42c58c1880ab 0x224c51c85689a07))) (q (q (w 0x22604481ae9a0f 0x16a263dc16d18f5 0x156c2bc85c709fa 0xc0b8853d1946) (w 0x6bc11988ba9947 0x3064684c06500f2 0x272437b873b1382 0x165c336865f12de)) (q (w 0x274465189b90dce 0xb96172800302e2 0x27544dc8b6b130d 0x340c37186e70dd2) (w 0x25bc39d89c11a12 0x19ac4da89430cda 0x306617289bd13a2 0x261c097835304d9)))) (q (q (q (w 0xc37386e91372 0x10bc51c88930e06 0x5040b681650ade 0x19ac4da858b1832) (w 0x10cc17289bd0df2 0xb964e88003086a 0x1bdc4e4c65f1391 0x1ca42e68ccc9833)) (q (w 0x19ac345870f136a 0x274439b89d51832 0x306465189b89833 0x341c3814c1993a2) (w 0x10cc33589b50b16 0xe9c4c386e9086a 0x274460c89bd0df2 0x15ba172c00305ca))) (q (q (w 0x10d42198703170a 0x18b44e04c198df2 0x16c4663462d8e76 0x274431682e49947) (w 0x33361b0881c85cb 0x1ecc681c3330555 0x22ec57f825510d2 0x19404b809512de)) (q (w 0x342617289c513a2 0x33e44e086f91981 0x33f2686c9d11a17 0x33542484cfd99f2) (w 0x19468489b50b16 0x274437284310866 0x26f468682e5138a 0x2a344dc4cd599fa))))) (q (q (q (q (w 0x22541b1860f07ba 0x9544348a330eae 0xea407b896f15fe 0x271400181af0352) (w 0x275468689d105ca 0x335467e89bd198a 0x33562f9855a951b 0x33544dc858112e1)) (q (w 0x10d4546822f11f6 0x1b9467c89c10862 0x343417289c513a2 0x33f44de8cc513aa) (w 0x17ec63e8a52951b 0x25c444a88fb1466 0x10c421a85810c1e 0x16a263ec6e5086e))) (q (q (w 0x294c29f86130d1e 0x2a3463e89b90be6 0x33e44e082e5138a 0x33144ea8d0d13a2) (w 0x294a2d4ccfd137a 0x4bc4564a8d8be6 0x162c2c089b51372 0x5b40b2842f1832)) (q (w 0x33f44de85a90282 0x33e44e080031286 0xb944e289d10dca 0x341a2d4ccc513aa) (w 0x15ec68684350866 0x27042d485ab137a 0x16a42bd870319f2 0x27144e886e51a1a)))) (q (q (q (w 0x7141e742e585ca 0x30dc5658a6f0c16 0x2c7441b8c1d112e 0x250c66289d50e1e) (w 0xd4c67c89c1139a 0xc1728987074e 0xb96147839e838b 0x6b22d4c13106f5)) (q (w 0x26263ec0310072 0x6ac24b823300aa 0x31f42178b5d035a 0x15600181c502e2) (w 0x2664cf88ad1991 0x26e2217c58b1981 0x18444de85810132 0x10bc4da857b1286))) (q (q (w 0x26e422b89488133 0x273430889bd0b02 0x26d204cc099038a 0x270204cc099085e) (w 0x274404c842f99f2 0x267c27289488133 0x1c3c2f988a10e52 0x27344a1873b1382)) (q (w 0x33144ea8ca3038a 0x30644de449793a2 0xc0a08171115b 0x26e44e886e70132) (w 0x18b40d5499f892e 0x264381462d93a2 0x26d624b89b90dce 0x22ec0eb83330859)))))) (q (q (q (q (q (w 0x80c117823311f6 0x18b41d08401198e 0x153c32d80f704e6 0x1ff45458ad90aaa) (w 0x26d444e88951126 0x10c421a8433133e 0x1b9c04c8003086e 0x274437b84971372)) (q (w 0x99c08e837a8c5b 0x16d404b81ae9177 0x25bc31689c8933f 0x2be44c3462d8cda) (w 0x2a2c47d85550226 0x15bc0d88839045e 0x26f460880310072 0x5c40b6816511fa))) (q (q (w 0x10d44a184330282 0x2640e280030862 0x125c4dc89d10dce 0x33e44e085b51a1a) (w 0x26d665d81ac9287 0x3304218843314e9 0x27444dc89b501ee 0x33e44e085b51286)) (q (w 0xc1a9862d092e 0x8bc4b888fa936b 0x26421884350356 0x125c4dc89d10dce) (w 0x33e44e085b51a1a 0x250e4da89871286 0x20c44328aff19ad 0x261c4a180f70aaa)))) (q (q (q (w 0x2642188435136a 0x125c4dc89d10dce 0x22b24a1c62d138a 0x26463e80550282) (w 0x1c4e889b90dce 0x18b44a184690072 0xa02ac1c5092e 0x11a401c869915f2)) (q (w 0x71424b862d1286 0x2bfc5198cca8d33 0x23ec11781a6915b 0x261c60c89710282) (w 0x1542d589bd0d32 0x1b9c04c8431086a 0xc44e88d0d1372 0x18b44a184690072))) (q (q (w 0xe621781c5092e 0x274404c8d0b1159 0x261c37a83a912de 0x26e40018039074e) (w 0x179c3fc4039892e 0x1a2c38787290bee 0x1564e8873713aa 0x270204cc7a3050d)) (q (w 0x1cec01c89c500aa 0x10741d1403993a2 0x7161d2837880ab 0x10be1d2826715f1) (w 0x215a24bca4d071d 0x27c4009800d002e 0x70620b81c08c5b 0x1a662fc80b303c9))))) (q (q (q (q (w 0xe3c20180e70fb9 0x12423fcc38b18b6 0x22b65d084710542 0x195c32d830d0505) (w 0x88410988b09287 0x25c610f8aec92df 0x1aee36086bb0719 0x261e08081150e99)) (q (w 0x3400980171101 0x147400949b591d2 0x2b2c59845138a26 0x26f637487029373) (w 0x1c044e2ca4d0719 0x272651c8a3d02a2 0x1ca417c83c505a9 0x81465949cd8e5a))) (q (q (w 0x22f645e836694eb 0x1dd2576c12d1645 0xd8c1a3834b0052 0x20ba3bac54d06ce) (w 0x2f9412f482f8be2 0x1ee43a4879902ba 0xb341fe47998f76 0x13c423c43fd858e)) (q (w 0x1f945808a3095ff 0x1f945808ba696bb 0x2f963808a5102b6 0x1c0a3e7c7cf1049) (w 0x2e32601c18b1806 0x2a042b54b8d8a62 0x196a608c4711742 0x90c11f86fd08e2)))) (q (q (q (w 0x26fe09c89be98fb 0x192a651c73712c5 0x1cec4b14cb3888e 0xe9409689c29977) (w 0x2bcc39b89669983 0x33164b1895d0476 0x1cdc4b386a91371 0xb1c4b1895d0476)) (q (w 0x14b411980e2998f 0x259c34589569993 0x6aa66bc6e30dca 0x331c6624cf98c5e) (w 0x5c0068842998b 0x179c3098cc79292 0x254c4b38a6f0bee 0x258c4ae873b0e6e))) (q (q (w 0x1a3c5484cc5998a 0x341e36f837a99fb 0x5040ad8a591221 0x1c0c657838e9a13) (w 0x31f2657c241047e 0x256c2c586e51052 0x19b4333894712ae 0x331449d87010ce2)) (q (w 0x1ecc0328bfa9053 0x183c657889d1a12 0x2dac4a585810dce 0x1c0411d88291266) (w 0x331449d8611129e 0x185c488482992c6 0x1ea451e8b2f12b7 0x5c4214b6b847e))))))))) (q (q (q (q (q (q (q (q (w 0x13ac2e3800d0026 0x332407286350a06 0xccc45982330a5a 0x2fec5e18065064e) (w 0xeac499895d16d6 0x24ec308894f1052 0x56c4ad4829998a 0x24ec37d857b195e)) (q (w 0x1b9c2d5894f198a 0x20a44b185b11296 0xe3c0a8894e9053 0x1bec120823f0c22) (w 0x28fc308894e9087 0x2b7c4788215020e 0x210c3f2877f0e1e 0x331449d882911a2))) (q (q (w 0x1c0c66b8a529167 0x33543728b869267 0x251c22d853d12ae 0x15ec2c785a1129e) (w 0x22cc4a585f31266 0x1f8451e8a331126 0x1bec121823d1086 0x331449d882911a2)) (q (w 0x20a60a8838e88b7 0xeba22dc45b12c5 0x1cec4a94843853a 0x24ce3508b309167) (w 0x116e4b1845b1165 0x20a6120823f1051 0x116e22d8ca312cd 0x251e0b68087034d)))) (q (q (q (w 0xe6a4abc61712a5 0x2abc665495b86b2 0x17ec5698be696d7 0x23c439d89531712) (w 0xd941b483d10226 0x227444a87571466 0x259c11e82410c1e 0x116c49b86f51946)) (q (w 0x2a662da8a9891e3 0x904444870511e1 0x116c49b86f50486 0xf4456942438a62) (w 0x2b4e2da8b4491e3 0x6ac0d380970b6d 0x32fc1218962968b 0x160422d89370dea))) (q (q (w 0x3dc541424392c6 0x21ce3ab88729507 0x24444b1873b12ad 0x90411f838f02b6) (w 0x244604b81a8847f 0x16c42f98cf71755 0xd9407b83d11166 0x8fc3f08aaf1536)) (q (w 0x90c4a5823d0482 0x258c3748ca312ce 0x8fe468845b126e 0x331a459c4fb0c69) (w 0x1404347860b12ba 0x29bc52982f91372 0x8ee2f9895d0476 0x328c4b38cbb12a6))))) (q (q (q (q (w 0x8fc49d82431296 0x149c2d78634847f 0x20a411d893a91a3 0xf441b287d3147a) (w 0x8f412085f314de 0x328c4b382431296 0x116c49b89630dd2 0x32ec4a9423b847e)) (q (w 0x1be44b1423b8476 0x2aec2a9423b8476 0x1a4435089b8847b 0x906348872e847f) (w 0x254a121c6a91661 0x8ec4a78cbb0c22 0xe601c88da8477 0x1fa222dc4371035))) (q (q (w 0x10dc31d47e9886e 0x18ee6768038886f 0xe240dc3a51385 0x1be4307482997ee) (w 0x236e3728ce28c1f 0x341234cc2310d31 0xeac45d49378dca 0x24ee1d489469177)) (q (w 0x2502447c5eb111d 0x1bcc45349418e02 0x229610488a4914f 0x31621ffc70f07fd) (w 0x1c040ff4947841e 0x252e2bf8b8c83ff 0x1d424a7c6f515b5 0x83c67547518de2)))) (q (q (q (w 0x227e379889e92a7 0x125a050c1110141 0x1c04e44978e02 0xd5c45d409b8136) (w 0x22ee2a08c32813b 0x1d424a5c6f11295 0x139c0f447518996 0x175c258495789c6)) (q (w 0x18e45d9495d8b9e 0x8ec0818be292c7 0x302c36b864e92cf 0xfdc300872d0e5e) (w 0xacc138464f826e 0xbd42b083790076 0x302c39786d70db2 0x180409b83f7154e))) (q (q (w 0x2b6e66685549387 0x1c5637487151379 0xed4073876f0fb9 0xa941b483650606) (w 0x1ecc3ab8afd071e 0x9ec37f83470fce 0xb6c1b243038476 0x1ecc3ab8303054a)) (q (w 0xa9216dc27b068e 0x1bfc5fe83110e8a 0x1d22181cc2b04f6 0xe3c013876f01ce) (w 0x28cc51e83690c96 0x1bcc3d587a9155e 0x18e41c08003068e 0x8ec13d82550dfe)))))) (q (q (q (q (q (w 0xb6c00f83688623 0xe0400183470eae 0x1c1c29a882085b7 0x134c5f9874908a2) (w 0x191c4d080230916 0x11416d88690c96 0x21d418882a7054a 0x1bcc3dd8747100a)) (q (w 0x196c5e083810006 0xc0c31c86ff04f6 0x30ac33b8255068e 0x14ec41043038476) (w 0x2eb441043118e16 0x2fc4401870908a2 0xed611d84d3103e 0x208439e85331695))) (q (q (w 0xc0c1da870b0622 0x191c24584d305be 0x1bcc16d88690c96 0x19dc5e083810006) (w 0xa9c02282a51856 0x18e437f827b0cb6 0x21fc34f42db8476 0xc463f488888607)) (q (w 0x32221dac25b06d1 0x2aec1b144518476 0x1cac2e683d10aa6 0x8940e4453b8e52) (w 0x9c40f581ed0012 0x17bc55341eb977a 0x10fc37042258e22 0x2194456864a8e8b)))) (q (q (q (w 0x20ac4188ad9102a 0x18e42bf8531162a 0x28e424b47dd8de2 0x14a431a4497947a) (w 0x15544c3895c8a53 0x208611d86f5162a 0x163429c81450add 0x192a29cc6fd08e2)) (q (w 0x21fe379836919c2 0x22b60c58a471461 0x8ec19a87c70f95 0x1be437e8a1a8f8f) (w 0x195e23886568f97 0x269c5018c2b12ed 0x2e3631c86569697 0x24c2424ca111091))) (q (q (w 0x267447689b3163a 0x3c003813e9757 0x51423a8aee9787 0x2bbe11d8c910ad2) (w 0x2f8e37e84710add 0x1c045d08c3d071d 0x55c1a7838e97cf 0x1cf43b6811697ef)) (q (w 0xb6413041178476 0x2fee0968c7e8edb 0x30ce0b3811d0355 0x54446d84971125) (w 0x2e143074c598b1e 0x322c2d44b85938e 0x1bec4d24c7d8262 0x1c044fe49a58df2))))) (q (q (q (q (w 0x15aa4d2c9a51362 0x2d6a538c62b14e2 0x22325adc65d0cfe 0x231c009800d002e) (w 0x32262d18cd498ff 0x22543ab8a33113d 0x166c08689bd113a 0x7161a981c49917)) (q (w 0x22ee092894d1175 0x11e24a6c14b0ad9 0x1b6c2b04ca3901a 0x52c107818e995f) (w 0x2fe11d80be9977 0x2e4a5abc23b16ad 0x8ec13b4b938476 0x268611d89a084ef))) (q (q (w 0x1239ec23b0e79 0x8ec3a040058476 0x2eb611d8bac8e83 0x1d0a3a6c23b0e99) (w 0x8ec3a447438476 0x1eee11d87ba8e93 0x1ee22acc23b0ab1 0x8ec3a347b98476)) (q (w 0xb1611d82c48e8f 0x1e22600c23b1801 0x8ec61247898476 0x51e11d8146984b) (w 0x4625fac23b17e9 0x8ec60641198476 0x26ee11d89ba981b 0x1dd23fcc23b0ff1)))) (q (q (q (w 0x8ec45e47758476 0x261e11d8986917b 0x188a11dc23b0f31 0x49c4e947998b8e) (w 0xea44d94cbf8236 0x134c3444cc591da 0x1bcc31c89630c8e 0x1cf43ad4cc784aa)) (q (w 0x1e6a03fc07f0eb7 0xa0a12fc25f0e92 0x1f3a141c7b90f46 0x2a2c40e8c010b82) (w 0x274c04381ae8f9f 0x22b2574cae9127a 0x221a600c70102a2 0x281c00b800d0026))) (q (q (w 0x33363a684b09997 0x335e283846d091d 0xda2675c6131369 0x1b643944ced84aa) (w 0x16842cc89f299ef 0xbec17c81ec9a0b 0x342e1d3883a9a13 0x1fa2686c5831461)) (q (w 0x343e2388473130e 0x22b2549c7411525 0xfea688c20f0296 0x2c7a166c2c7059a) (w 0x39c08b4d13874a 0x25841448b06822f 0xe9c1364b078742 0xf746694d15825a))))))) (q (q (q (q (q (q (w 0x110c6664d178dea 0x153c08880ff1a33 0x14c4371858b1752 0x158a68dc47308da) (w 0x117622e812f0b66 0x2eca68ec3a5137d 0xa3c32e4d1f8d9e 0x348e12a82aa9a43)) (q (w 0x11e2692c58f0e05 0x2272693c81f1016 0xe4a46dc8db168e 0x2f1c154439382b6) (w 0x30fc5124b478e06 0x6bc07781b0978f 0x34ae13d8afc9a53 0x34b613d81490711))) (q (q (w 0x1cca106c20d031d 0x3162697c67f0d06 0x9ec1544c5984f6 0xe6c64d839c9a63) (w 0x1f7622387dc9937 0x328a699c12f0361 0x11ac5944ca38e9a 0x2662594c65d0746)) (q (w 0x1b440ff4d3584aa 0x1a0c3944d37871e 0x1e46914d398cfa 0x199432f89e31092) (w 0x12e626184bf0972 0x2db2261c127034d 0x18445034b6d80ba 0x162c2ce89fb1a77)))) (q (q (q (w 0x28922cec66513c6 0x16745104d3d8e6e 0x1a0c29786e08b3b 0x46c21d4d3f8d02) (w 0x10ee11681a9024e 0x34ea6a0c73b140d 0x15269dca210e76 0x2664241835300be)) (q (w 0x24b413982550cba 0x1ec65d82a90556 0xc9c34084bf0cfe 0x1e0433289e312fe) (w 0x1be4381889d0f66 0x28443728d3b13f6 0x350e510859d0cbe 0x35161a983a718f9))) (q (q (w 0x2f1e1e883df178d 0x2f1c1b286d10ad1 0x2f1e4748d451332 0x2f1a6a3c5310ad1) (w 0x351c4f88d451a6a 0x12fc2358483000e 0x23a44fd8a1112fe 0x155407b837a8907)) (q (w 0xe9c2d489f1088e 0x9544cc83531a7e 0x197413982a5049a 0x28e46a188e90906) (w 0x224c3d987571516 0x1be4381889d112a 0x1a0433f8d3b13f6 0x278c4bf859d064e))))) (q (q (q (q (w 0x197c50886e50cca 0x185c50344839442 0x1a0c399873b0842 0x288424182d30cfe) (w 0x1cec5104483859e 0x167629e8c88897f 0x3482241c6670905 0xe6a5e3c6810cfe)) (q (w 0x111c4b14c8986a6 0x1d6e3ad807c9a43 0x2da623b815d16d1 0x32ec69ac6171259) (w 0x18444fd858b00f6 0x10043994d3b8f02 0x108269fc67f0d06 0xb4c1678d438c2e))) (q (q (w 0x6bc04187f29a8b 0x2cf4370839516fe 0x14bc29889f10b62 0x1a0c2b585690282) (w 0x18d21cac2330d02 0x1cdc2d88a250be6 0x28e4449860f13e2 0x1bf41198d45072a)) (q (w 0x27ec2c58d2f08e2 0xe562418a190c22 0x1cdc51285f318e5 0x34ec44e860f13e2) (w 0x19ac4f1839511d2 0x19b44bf83430d6e 0x27ec16786830596 0xe5625f8a070c22)))) (q (q (q (w 0x19f4340ca8d1a79 0x24b40a589c68d6f 0x34bc62c89af083a 0x120c50c86b713e2) (w 0x224c51c861113f6 0x154c0a084a48fe7 0x27c2252c531138e 0x173425286818d02)) (q (w 0x8cc2da80951532 0x2a2c51c87f311d2 0x19f438188951126 0x286430889fb0dfa) (w 0x1a02252c6e50906 0xd0c33984a50b02 0x19f416782cb12fe 0x2844241861113f6))) (q (q (w 0xd0e33889e28597 0x281c30889fb0b16 0x278c2388d46894b 0x28e435b89f10ce2) (w 0xb2c25287031126 0x281c30889fb0dfa 0x1b942418a19097e 0x3482165c3951422)) (q (w 0x28821cac5691692 0x9dc15242cb8596 0x12962ac88848907 0x1e9225fca3917c5) (w 0xd8a339c9430e92 0x1bcc1b24681849a 0x16c24246b784aa 0x24b61a483648fe7)))))) (q (q (q (q (q (w 0x250e22385d11845 0x30925a4c2770cb5 0xcbc1554b7f8e92 0x209c2884d3b84a2) (w 0x95c227864a8a23 0x9f423b8b9e904f 0x281c29688c69a8b 0x278a6a3c21f043a)) (q (w 0x167c2d08a070a4e 0x1cdc5104d499442 0xf443fe842c9a97 0x27c43078c3f113a) (w 0x34fc3088a8d13f6 0x288429688c70666 0x351c4bf8d4b144a 0xb2c33e867f0d72))) (q (q (w 0x30fe5108d4111d2 0x11c44f8859d13f5 0x12542498441088e 0x141429688c700ee) (w 0x226c40b8d411a92 0x284437b86e50e06 0x19b46a489e31432 0x30fc35c86710cce)) (q (w 0x19f433f8d4b144a 0x23a64748a210596 0x28463dc82790e85 0x28960a2814f0e99) (w 0x28ba61fc5f31a71 0x10c69b4d39874a 0x2862021c151008a 0x1e425c849308e2)))) (q (q (q (w 0x26244f188c70666 0x30fc28285270a5a 0xb2c33e867f0d72 0x1a0c31944b99442) (w 0x34f4165867d0cfe 0x3cc67c42cb9442 0x1ca447483a706a6 0x350c61f86830cfa)) (q (w 0x2a2c2a98d2f01ee 0x14c42c0860f112a 0x30fc2e689f10dce 0xb4c16786830e52) (w 0x34f451085650cfa 0x3ce5108a070596 0x2f1c50c84710685 0x15a423584b912fe))) (q (q (w 0x226c3d98a39102e 0x1604307889d1126 0x1be461f89f10a62 0x28844cc8d3d1442) (w 0x1f9c4a08d348597 0x30fc4f8860f113a 0x26bc69e83471442 0x3cc4cc8a070596)) (q (w 0x18444fd40f39442 0x1962079ca0701e6 0x23c26142cb8d92 0x56c5268940859f) (w 0xae4333829a85a7 0x288439d80f28537 0xd0e2db81ae81e7 0x308225cc28116d1))))) (q (q (q (q (w 0x1ecc1b282a5068a 0x23c15c44c38eae 0x9cc12682b88c67 0x19fe2238a868cfb) (w 0xaa2341c1150e85 0x1b2623c8045009a 0x2e142b4804b022d 0x28e42c085310df2)) (q (w 0x231e01c860f1126 0x1be4107814b1805 0x25fe228854e91d3 0x28943a684770add) (w 0x2fd41df87d09313 0x1a2438586451112 0x262443d863915de 0x14c451c80fd0216))) (q (q (w 0x113426b854e877f 0xaa41df827689af 0x28e464881851a76 0x23ba1dfc0fd0216) (w 0x22224ccc8f900aa 0xb0e33d82c30f7e 0x2e6c5cf84f70d3d 0x22145f98bff053e)) (q (w 0x1cba3dfcbfd10f6 0x27542e6868507ee 0x1b9c5f6893711f6 0x1be44c487be91f7) (w 0x224c56c8a3911f6 0x135c07e810b020e 0x22545458a330c72 0x1b9c29885810c1e)))) (q (q (q (w 0x26be2fd8af0926f 0x2b1c4eac6171261 0x2d2c02a892493c7 0x2e6c139899913c6) (w 0xd141a882c10d3e 0x178c25585c11112 0x26243a4884d110a 0xd7456c8a390df2)) (q (w 0x34324c4c6390b9a 0x28e437c8989028a 0x134421888e91126 0x14c42aa844f0aa6) (w 0x160430788951516 0x170444449898dce 0x2fe41508b9a93c7 0x35144c449f18cee))) (q (q (w 0x2626307889315b2 0x27ee00282c315dd 0x8542e98c03028a 0x18e46a287371312) (w 0x224c56c8a390df2 0x154c268843106ba 0x2a2c2988555089e 0x1b9c2c0860f112a)) (q (w 0x280c30b89289313 0x1b9c2c088e91312 0x2adc30a8c789313 0x281e07983f7044a) (w 0x23a450cc6171229 0x26244bb86e70b02 0x28e429889fa9313 0x1f1442585e293f7)))))))) (q (q (q (q (q (q (q (w 0x212e25585e28f8b 0x1b26406884d0d92 0x23fa4c4c6651311 0x1e040c88215158e) (w 0x1b9c2a985cd113a 0x225454585310b02 0x8ac31a4a218c1e 0x2eec5108b610a5a)) (q (w 0x154c2e686410e6e 0x15240c085650b72 0x111c4ee88e9123e 0x225454585310aaa) (w 0x262430786e70b02 0x8ac0a08d0c8457 0x224c51c86f90e76 0x53c4fd422b8c1e))) (q (q (w 0x8542e98c03028a 0x134421888930df2 0x160437385530aaa 0x183c44a8a8b0a62) (w 0x24545038c6c9313 0x18e44c488f511d2 0x2a2c2988555089e 0x1b9c2c0860f112a)) (q (w 0x8ac4bb822b06ba 0x25ec33289729313 0x14c42aa84471312 0x160430788951516) (w 0x8ae39d822b0dce 0x12bc44e87b3077d 0x41c39b88fb13f6 0x42c56c8d4501fa)))) (q (q (q (w 0x2a2c51984d70456 0x1b9c1ae8639112a 0x1be430788930b02 0x1ec63b43bf8a62) (w 0xefc39b893691f7 0x226c40b88fb0456 0x10b21dfc5810c1e 0xa1c160830907d6)) (q (w 0x60c0c28d3b0552 0x1d043f587a11a1a 0x42c07e81070e86 0x1be4686814f0e6e) (w 0x28e444e87b30ffa 0x1523f5c60f1126 0x52c154891b04e6 0x30641a98141030a))) (q (q (w 0x1ecc2c086e70006 0xd743f5860f113a 0x24244d78a1c8fd7 0x246e20e893291f7) (w 0x27544d788f911de 0x246c50148fb91f6 0x23ec4d389251416 0x6140a582a7049a)) (q (w 0x183c44e87b3170a 0xb0a47dc10701ee 0xa1c47d491b8cf2 0x3f408587410f42) (w 0x10ac0c748fb8652 0x160447d814f00d2 0x1fac307889d0f02 0x20a462a47eb8e6e))))) (q (q (q (q (w 0x226c40b85810fd6 0x1cec11583bf0c1e 0x25dc66c8c6c877f 0xefc115810711ea) (w 0x19dc666422b8e76 0xefe13d8c2b17ee 0x224c51c81511a19 0x8ac3f5c6f90c1e)) (q (w 0xeee1dd83508457 0xa9c1558301050d 0x1d34034818c9053 0x134153418d944a) (w 0x98415e835091f7 0x1e6c2e088291112 0x1ec23689bb0f42 0x11443a087490fd2))) (q (q (w 0x53c0a28151144a 0x134451c85690866 0x26a468088f8926f 0x1bc21582aa92e7) (w 0x11444c4c0230052 0x24da4ddc43308e2 0x5140a880051236 0x28e42b48433029e)) (q (w 0x24c41a98054926f 0x13444dd49fb9366 0x26ec4c489369377 0xd7437385530aaa) (w 0x2a2c44e87b30f02 0x1be42c08569112a 0x183c4498a390a62 0x26ee5c2814f028a)))) (q (q (q (w 0x98415482bb050d 0x10b2503c8290eda 0xaf415d82e10822 0x2492208c76d04c2) (w 0xfdc53780550bf6 0x26664b983531332 0x9cc4cc873713f5 0x1e6c39d8411054e)) (q (w 0x6143a087490fe2 0x26ec083810b0306 0x1ecc3fe822b06ba 0x5140a88141113a) (w 0x10cc5c2814b029e 0x14c437c85810ad2 0x60e30788931472 0x51449b847108a1))) (q (q (w 0x28e42b48433029e 0x1e9c414418589a2 0x1e843cd8a068457 0xa9a3f8c7410e92) (w 0x1e6c13d8d310eda 0xaa249bc7491946 0x11424ccc2a70eda 0x25da4ddc0230916)) (q (w 0x52c39d89150c2e 0x224c51c8d0d0306 0x331a0c1c6f90c1e 0x245612a836307b6) (w 0x24544c28a89122d 0x328c31c8889068a 0x1be42f184ab0b82 0x1c841b149158866)))))) (q (q (q (q (q (w 0x2452390cc8b04aa 0x28cc3ab84470e6e 0x52c0a781510282 0x1b9c2a9855509a2) (w 0x21ec42688951516 0x1be42b48433031a 0x5144498a390a62 0x183c44e8781170a)) (q (w 0x2eda4fdc1cb0b02 0x26a44d98a218d16 0x30945a78273073e 0x170444483450692) (w 0x17340a085e3095e 0x72c0c6884d0882 0x9343a4845b0f02 0x1e8422884711052))) (q (q (w 0x53c0a289bb0e82 0x134451c85690866 0x15542a9818502a2 0x22743d988951516) (w 0x16045c2860f1126 0x1cdc37386f90a62 0x27c4258418593f6 0x2b6444a8a331946)) (q (w 0x26424f8c4331126 0xd8a4fdc9170c2e 0x27ec512c25507ba 0x5045198757122a) (w 0x154c268814b02a2 0x63443d884d029e 0x28e437c85690866 0x1e045c281451126)))) (q (q (q (w 0x14c42aa8447113a 0x160430788951516 0x1c8447b418d8dce 0x1d5c37c818d1752) (w 0x16043738553113a 0x183c44a8a8b0a62 0x185c482418d830a 0x64410a872191de)) (q (w 0x1e040c2818d1376 0x52c0a78145113a 0x1be42b48433170a 0x155426888931472) (w 0x14c42c086e70aa6 0x262430788951516 0x160429886e70aaa 0x2a2c44e87b30f02))) (q (q (w 0x27ea0c2c60f112a 0x52c1d88185021a 0x60e0c08183170a 0x178a0c2c0171115) (w 0x4c0c2418d895e 0x11b42584915801a 0x60e39d81829313 0x26ee1ed825906c5)) (q (w 0x60c5c2814b1431 0x60e39d818312ee 0x23844668cd911d9 0x4a44d74a8791ae) (w 0x9344d7c8ff13ce 0x1a241018bff1532 0x1efc15e83b7085a 0x1d3443c83bb06a2))))) (q (q (q (q (w 0x18e444480ed0e92 0x2b1c390435195b2 0x328c0aa89d5076f 0x13442e6803906a2) (w 0x1be451c85690096 0x2b1c5054351950e 0x17341a883bb920a 0xeec54c89ae86a3)) (q (w 0x9441f5842d0406 0xd3461282a5049a 0x18e413d88890706 0x55c3a48ca30fda) (w 0x12c2e6803906a2 0x2a1c37c8a390ad2 0x144c006818486a3 0x8bc459863516e2))) (q (q (w 0x2c644ce88f70b6a 0x174454383511322 0x12ac2df85c10ba6 0x60c2c085310dce) (w 0x1ecc3fe8893170a 0x19042e6860f113a 0x6160798447089e 0x5541a8c617119d)) (q (w 0x236464188ce8777 0x1ab459889b9083e 0x1d34258847511ca 0x29e45378af30776) (w 0x16042b4804b0072 0x3cc46985310df2 0xeec39b88ec8777 0x2e140c188d711c2)))) (q (q (q (w 0x224c51c84d10b9a 0x154c2aa8185089e 0x1b9c30788951516 0x247a1f5c5310b02) (w 0xa7c21645138c2e 0x2a645cd8bff0406 0x16fe289869f0d12 0x1fb64d38b1d1249)) (q (w 0xb041ea83bd0b7e 0x18e444487cf057a 0x3b40aa84790bc6 0x211c43a887d02ae) (w 0x1f043e1874d1016 0xe437c84b1103e 0x224c56c889d0ffa 0x12c2a984d10b9a))) (q (q (w 0x2a2c2aa8447089e 0x1604298860f112a 0x91c5ce45bf8dce 0x3cc1d38353073e) (w 0x2c6c33289aa8f9f 0x23e2405ca790f9e 0x1c3c53c8adf0f9e 0x10b247bc5cd0282)) (q (w 0x6dc0e889af984a 0x211c2f1820903ee 0x28bc3a4873d0802 0x26cc5d583a702aa) (w 0x5040c180391016 0x173444e87950ffa 0x28e42b4804b09a2 0x1be42c0860f1126))))))) (q (q (q (q (q (q (w 0x113c3208b850a62 0x199449441d1830a 0x202e2898a990452 0x185c5da4ac7888e) (w 0x7446418ac695df 0x16fc23a84f90b9a 0x154c2aa818507d6 0x2e1437388951516)) (q (w 0x224c51c85690306 0x14c437c85810c1e 0xa4c08e888683a3 0x1f3c1cf8aed1646) (w 0x1f3e50183a706a6 0x25543968c4b15e5 0x2b1e49280f30e1e 0x282c3e789a71906))) (q (q (w 0x60c2df847503a2 0x28e42b48b850282 0x6142e686f91126 0x225454585530aaa) (w 0x14c42c086e70c1e 0x19944ca41d187d6 0x27ea2dfc47507d7 0x16fc258874d02aa)) (q (w 0x60c01c81d11632 0x28e42b4804b09a2 0x19045c286f91126 0x154c2aa8185089e) (w 0x1b9c30788951516 0x247a0c2c5310b02 0x6120e8c9a3163a 0xefc65141858e6e)))) (q (q (q (w 0x222407680050586 0x19ec25684af0cf2 0xe42278447030a 0x2b6444e87e70306) (w 0x2a2c2a9855509a2 0x15a402586e7112a 0x160430788931472 0x6165c285310df2)) (q (w 0x207c3cb87a3140d 0x29b447642c38f82 0x26d21dfc8e30b9a 0x1cdc1df44af8c16) (w 0x183c44a8a8b0aa6 0xefe29885810dce 0x16fe09483a71591 0x1e8e44483851331))) (q (q (w 0x1fa43cb87a7140d 0xe9c52c4437886e 0xfdc03288f911de 0x222432a8a6f1332) (w 0x11d457b85c10ba6 0x201c3ce85cd0a62 0x144c2da84d108a6 0x10441608bca8f4f)) (q (w 0x23dc19982190e1a 0x116c255807d1112 0x14c43d38479140e 0x27ec40280ed0282) (w 0x11440ab81551756 0x1e7c3f780390096 0x1d7c3ce88010ffe 0x1fb42688453100e))))) (q (q (q (q (w 0x11440ab815513f6 0xb0602584d10072 0x10dc44485c10585 0x1e8a076c7f101da) (w 0x12c43f4879b0b82 0x3b40ab874d0e92 0xb04236848b08e2 0x12c26880390a62)) (q (w 0xb061d3839e81db 0xb0e16089731365 0x10464ce8a6d1325 0x174c44483450585) (w 0x10140fb42c38b82 0x57c062820916ae 0x211c3b987690bc6 0x1f0440f84b10f12))) (q (q (w 0x8ac3f444378072 0x7da115c2a70caa 0x57c1048405036e 0x2024162874b0bc6) (w 0x11d441487a10f4a 0x8ac161843709f2 0xc0402581410a62 0xcbc19982a704e6)) (q (w 0x1984501415f8556 0x9ec4058a0113ba 0xa9c208815f1906 0x422480230052) (w 0x1ff45c286e701da 0x173444e87950f66 0x224c51c856909a2 0x14c437c85810c1e)))) (q (q (q (w 0x11242368ccc8003 0x57e2da822681db 0x154c2aa87370001 0x183c37388951516) (w 0x6141df85310b02 0x1cdc51140018306 0x154c2e6822794da 0x1b9c2c088951516)) (q (w 0x450785310c1e 0x2643dc4001830a 0x639d80008133 0x33320c2c0f31731) (w 0x8ae08885d30bbe 0xaaa161c01f182d 0x26ca1dfc01f004a 0x23e221bc8ed074e))) (q (q (w 0x114e38789a715be 0x114c23cc3530581 0x1ae2229c717150e 0xe8c3988acb1a12) (w 0x22bc1a9852d0462 0x234c47088d9119a 0x11e44d9465581e6 0x12523a5c7370e1b)) (q (w 0x19523afc46d0a22 0xccc13984530e96 0x941df82a7064e 0x173407b88c7003e) (w 0x22743d98b850282 0x35c03e44538c1e 0x10141438c250552 0x11b423a81f70816)))))) (q (q (q (q (q (w 0x246c11584f109f2 0x1d24002875d0f42 0x7540e78a930e82 0x1b9c229811103a6) (w 0x1e543d980e70072 0x15a4025889d0ed6 0x160430788931472 0x1f65c285310df2)) (q (w 0x23820eac61711dd 0x185c505445386a2 0x19e444446559262 0x2a64289474b8cf6) (w 0x27723b9c22f0ed3 0x1dcc50187898cca 0x17742e8874b0ebe 0xedc22987210caa))) (q (q (w 0xa9c199838504f6 0x231c00f8025077e 0x15342e680390dce 0x205c44e87b3170a) (w 0x1be42c085691136 0x28e403e8c830a62 0x23821dbc60f1126 0x22c21dfc8e70776)) (q (w 0x283a229c2290466 0x1da4236822b0eca 0x114c2a685cd14da 0x177602580e70666) (w 0x1ee412884750fd1 0x1d2c15288890456 0x101c1c18387104a 0x74c298842d0806)))) (q (q (q (w 0x1d342f085d303ae 0x39c08887490e86 0x177456341d38096 0x225451985cd077e) (w 0x4442ef85d31906 0x160451c856903a6 0x22743fe87b30a62 0xe45c2860f1126)) (q (w 0x178432a86e70df2 0x60c03e8c83076e 0x183c4498a390002 0x75e2da89e680fb) (w 0x26da195c32b0f71 0xefe328863d0cd6 0xd8c173c2e70d11 0x20a22eec255113e))) (q (q (w 0x2c6a390c48b08e2 0x8fc529475f94da 0x8fe0798959141a 0x1d7e220875f1442) (w 0x28543b9c65f1439 0x3b42e8875f0f3b 0x954228848908e2 0x174626885cd049a)) (q (w 0x1c8438f85dd08a1 0x21ec3d085d106c6 0x1ecc01c874d0e82 0x1344519889d0eae) (w 0x225454585530aaa 0x28e42b4804b0dce 0x1be42c0860f1126 0x249a2e8cb850a62))))) (q (q (w 0x1e7e50085dd8c2e 0xf4438f8655153a 0x5541b4836704aa 0xaaa32ac5cd0696) (w 0x94c0118363084e 0x154c2aa86550ba2 0x14c42c088951516 0x183c44e87b30eae)) (q (w 0x283a2e8c6e7170a 0x174433a889f044e 0x1734519889d0eae 0x183c44a8a8b0aa6) (w 0x429885810dce 0x2278306 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,50779348927740163364560916),(1,1491011),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,515044718053547161499015979150),(28,548888),(33,6937351642939786918192336760545287),(42,824256599485046934),(55,84628054382809525573066757),(62,3671532122687700471594103163224105),(63,178283314408939000453610389508),(68,65289410679057909309161607),(76,262474118076966323544475885574),(77,900812294652559497),(78,1031423831812808851),(80,2048751176628746425861783922286597),(91,4462669916623847844076646281920645),(95,47522050948155554692703369871835144196),(109,7047444454062500708488),(118,144294679154210597108698960016868626284550),(121,235),(139,163423802254450953630540414980),(140,207993875794555023565875363844),(154,8117540287063193264261),(161,84628054382804577703632915),(163,8052809885671217246535492279984153),(166,84628054247701536751951879),(175,68009493660596985775947921),(191,963870386419851397),(193,756671263690891289),(194,626473526762809314453939830934),(196,19275672138467955724088101795205906440),(198,105181121580940961096761372),(223,56826191963905616159858828),(224,9224218816401206665373),(226,846777347407683732),(232,7379512865133846511646),(233,20741505949514177590370282419448844280202050044942147484049429),(234,123705527353372),(235,9298172442373052661832),(245,310374907631947240924395466014091417723028),(254,8117283551094752051340),(255,103366404595866019574505497),(262,84628054139606348930883592),(274,139102919237789),(275,415984426748097836951324139540),(277,2150165700526935801809428260470790),(285,231980319633811849511895247523618401842687926962634756),(286,93393799624234754296659988),(287,9335079442970634403940),(288,139102986404013),(289,16980099247),(302,10773132750418941878276),(303,247607956756593339174915981316),(304,10773348927599370608644),(310,8449437547608159715461),(311,810742502202318980),(312,1026915284316102788),(315,2150190453584585897409895756611588),(321,262460819745340580137078677510),(322,10847144907794660253702),(323,10847144912193109417990),(330,1035927981531660455),(331,1035923583082487942),(332,1035927981128999046),(333,455616947075850039990990995590),(352,6752323580377926148246),(353,1333088032240345093),(354,1769972931565568044),(357,13208422764408774385702),(358,103915929854108),(359,55616823422432118175875205),(361,12618969110686168703007),(365,59488956659663841706005026728650768388),(370,8523224525002509721750),(371,1639378441399271485),(373,130870204740245898366582796),(385,217710752022574),(386,10551758312384275669014),(391,11437512780695877312527),(392,8377645362256788207715756328763442),(394,130870278536229392593764366),(395,1035925232349929606),(400,137451705589927),(405,119687567112827634096349201),(417,4543789653635236283676973828587656),(424,123705258917912),(433,1387141674136010772),(438,689132664657707060),(452,1396149973036613654),(456,6715326459403781218327),(457,2089306092920198438527284512342047),(458,160630393045869959259582283416771821477929),(474,93091568209844249846513669),(475,246384540171537299495201084612891950383125),(477,2096643237535449357401983258558394072000458230077067550724),(479,584376916777806842265502015540),(480,1270082716897075218),(481,124826092160020613624643610),(501,110512999022644),(502,8633927506343123763357),(504,9335106447525364908189),(510,138551150149807),(511,1130504673687732372),(520,990890882390327348),(535,1031424932129874068),(539,9297992278594801811480),(540,887298196832829572),(541,4381493223491685054086858595696774),(542,950348591616016516),(543,15436906723),(552,247610980104290664207699984388),(553,1013398437112299536),(554,11953940565911115702276),(557,222108194734179),(558,990909029500002437),(562,1026937276964864197),(563,1067478469435760772),(564,1026937276696404100),(572,824258248752439446),(573,12027736550504854511622),(577,402911936794586905668454704529741002719236),(578,1035941177416278150),(579,1035945575865442438),(587,15237406969483745345558),(594,1652879341253935148),(599,1013423179547475992),(600,15053020595190753755202),(602,923326993851793540),(604,886468435639804848163634208775),(605,932334193106534532),(607,124825391300854247923982358),(608,986377388634980484),(609,71948319382814658814898706541086842916),(610,119860593524899),(619,7221379653189284182040435957055565),(647,24483625863555102776827908),(648,262472305868950137102397882384),(649,123708480487454),(660,8302025743848065728657),(668,12618036865012607426579),(669,42041906553441638036667007117381894164),(675,35062058772539289297477652),(680,12544200349672429617172),(684,1842030525603495980),(687,972894631594926228),(693,1540279456911376406),(696,1860035030454681622),(713,1008923978503233625),(718,1139534415213011140),(722,1139528917520589001),(724,7859141737249454194841),(735,1139511323186667673),(737,2793757),(738,15385134047211947704346),(750,125359425880094),(775,206716306907221),(790,981901280825409620),(793,55617081717386495296479365),(797,1531272257522393141),(799,1135037413527748780),(807,1139536614101786781),(811,108203214782563297027350601),(825,487303957633052553771136813886989861437444),(830,6789194545577391874085),(831,107598678045237394344058916),(832,1387199398966370324),(833,119989023840511190087385094),(836,1639378441399271468),(844,8301958157414907936913),(846,201218077802574),(847,201218077605934),(859,11363649245956354228265),(861,1396180210076278806),(866,1265559879641776150),(868,4549754935427784490172393535876167336609521692),(873,129359564235807841105625138),(902,76169005104757981714546742),(906,36574359871293684103659540),(912,49187399087888993240158073067747442694),(926,1751936540138848260),(927,3481897),(928,1769950938648330244),(929,1787965337157812228),(930,1126026365982359730),(931,1751958533056086060),(932,1823994134176776196),(933,15237542093418975084594),(934,1842008532686258180),(935,7748447747163028619411),(936,15385039469420347007053),(937,292184982358223631853770055702),(938,3514653),(939,3547445),(940,8412616103304641421340),(941,178283313818643190094904737796),(943,5131994383793500156789388936257590),(946,1603345246199783492),(947,3318031),(948,8302025713058518204446),(949,3547409),(950,10773348927599706152964),(951,13208400238163494363143),(953,138553834045542),(954,3434472667045966905915179945552604041633259526),(955,9297848145814540156980),(959,3514649),(960,3547417),(962,3416349),(963,19275672131039408277628379748389519372),(964,127008626180168),(965,3547421),(966,3383583),(968,19608161676624737146870827046683254806),(969,3514655),(970,3547423),(972,1008927826928844958),(974,138546787434596),(975,125351037239326),(982,1337603178216423456),(983,217891955536866472356229595144),(985,3547433),(986,126034501461787381667758092),(987,128452353101016640017170444),(988,1783483730447679532),(989,1819512527466643500),(990,3088693),(991,555400308283101355366966162113268812226601),(993,14499618272979467206722),(994,2515281263158786803703400460992540),(995,1176501089039917271056484411686916),(997,15436013655),(1000,15237560094622271291418),(1002,2531609),(1003,18740564052032768300023828),(1006,31133566511758590756855849),(1007,99135164164157825475747865),(1011,3547447),(1013,544983389372342297),(1014,8264956580673515601950),(1017,1035941177416278159),(1020,3456776136663793465656812243666798028146130948),(1022,3547457),(1025,3252549),(1031,2810185),(1033,3449161),(1034,3481929),(1035,3514697),(1037,824258248953725061),(1038,126035018231867610875183154),(1039,14610298737421724516418),(1040,31058091870267404045425355146334599523536998932486),(1041,1837536825943212090),(1043,107598678045244541303595013),(1044,732949363068065805943653335046),(1046,37782732284096247601995805),(1047,8302007727800893153481),(1049,3514709),(1051,1139511873076871343),(1053,828762948898250902),(1055,8302025743848334500000),(1057,101717040627753),(1058,756685010740740136),(1060,1026940575633997924),(1061,105181121531399714988720156),(1063,900800198816596040),(1067,954843394345042004),(1069,1134987379439861884),(1070,963850593599782998),(1071,819735405523927094),(1073,1126024165750956215),(1074,3481957),(1077,31133566412661804285370376),(1079,3481959),(1081,2941237),(1087,30528992813381748808515604),(1088,684627416702812184),(1091,1008886589873487968),(1092,124826092412252981700476978),(1093,810728206269186100),(1094,657604719426961424),(1095,1139531116745236680),(1096,38884340957047103400135936313234882695),(1099,76473192018133288295506082),(1100,16980082861),(1103,107605761626495690282967060),(1104,9335065929974742794388),(1105,1400653572999610400),(1106,3209981195945246973981),(1107,13134568224770857803817),(1108,3416445),(1109,15385039458423552778281),(1110,292180448849497559105689272340),(1113,1013430876934627488),(1114,138548934582325),(1117,65289853472986468395065491),(1118,419247152002633912475140212974032112369668),(1123,299607786779819339816158535684),(1128,1013430876733251744),(1133,299612018130881977255666696228),(1134,68915560935102388437680265),(1140,36574286084332231195828244),(1144,139102985756733),(1145,119860593524856),(1149,10920792269752002215943),(1150,7268841412844082880644),(1160,65289410611503914898604180),(1162,8634058124478226268212),(1165,8377625554007159994497039079997458),(1166,711649014467035166),(1174,11363716799951167463460),(1177,16980435134),(1179,27038895434061693489434617603696816102803591184388),(1181,6752269527285920596103),(1182,824242854582845560),(1183,126459139653673),(1184,1396163716932059167),(1185,841837009926021082789779775561),(1186,12654997893409333985302),(1187,1288059732078305294),(1188,128657961615495),(1189,31133566489239492302766102),(1190,103367511405016791359152153),(1191,126033763704625420093005844),(1193,4353679326864830840857),(1195,7564052382712339865754),(1197,855786745887121574),(1198,123314344747336099095494722),(1200,70728949673531531723030678),(1201,13134545706772720951337),(1203,14942159953224739758086),(1207,86871083065377),(1208,86871619936289),(1215,31058203372631436463359943398578107975207581958148),(1219,15089819494550180372486),(1220,1010191111911895880212456988738),(1222,689132662241525788),(1228,732948758531360015135107252228),(1231,68009493773195773224362134),(1232,484581366350121286672230124211884259655716),(1234,14362787959),(1239,1000352269719145432245032263712),(1242,981897982155882520),(1243,8486403092793753395252),(1244,9335124486663490076834),(1245,1387164214124453908),(1246,1693419988264353845),(1247,7859141737249454235781),(1249,1139536064345972893),(1250,846844682976048207787620491286),(1251,1540297598853357590),(1252,15237406969484215246873),(1253,65289410570967669760229511),(1254,76473782516625421978943650),(1255,138553766912117),(1257,80273342496888),(1258,138553565610014),(1259,7859263343234412232836),(1260,125356406153333),(1265,1022574140041488767624826994738),(1268,1139532216054775836),(1272,2501314838365042933071661127492696805281324669862273925124),(1277,98962489376798),(1288,17613609726801645310645872814238875652),(1292,123706332741662),(1298,11363649242107258052628),(1300,12618036870511105556553),(1301,12618036865563303231567),(1302,828761848849604741),(1303,855785096552554646),(1304,12618104419557713813526),(1305,3416421),(1306,26599578080260235085398024),(1307,11363577188362450542617),(1308,3383639),(1309,31133086873886977576738838),(1310,3383607),(1311,84628017489329074735357972),(1312,7221082576900328431832662411092066),(1313,954829098210500633),(1314,103367622220589222437920838),(1315,2810137),(1316,10367601642565148491798),(1317,292180146433521171515771633681),(1318,1540279456911220758),(1319,9335115471769868869780),(1320,11437373172956055117855),(1321,16980476124),(1322,841837009925958029095454613524),(1323,1387154318519672857),(1324,68010047175512486482985096),(1325,13208400242012121243718),(1326,977365239832674376),(1327,977347095474798616),(1328,977365239832772680),(1329,977347096280104984),(1330,8117540287063797440665),(1331,2810197),(1332,19275672069133640936976286897315938316),(1333,2793793),(1334,16980418780),(1335,16980345020),(1336,240188176162233723927073652758),(1337,103669669072943054303297556),(1338,84628054238688839737745430),(1339,833250051756556328),(1340,139102986346669),(1341,977365238222061640),(1342,977365238222078024),(1343,64987179143083960426365063),(1344,2941271),(1345,990910679572062229),(1346,828762947891486870),(1347,5608368697541545656344),(1348,828762948696793238),(1349,3416405),(1350,139104060448981),(1351,8006598580850152505374),(1352,16980476092),(1353,163424406791147737239764647940),(1354,990909030103941189),(1355,8117540287063462060180),(1356,1013430875927609497),(1357,11363739315200122454036),(1358,139103590645948),(1359,959370087072440467),(1360,6936804533563641110676),(1361,990910129817165977),(1362,846777897163571333),(1363,1139548159443640477),(1364,833250047327371304),(1365,6825997952930667626524),(1366,1053947328648847525),(1367,3416373),(1368,833250050884157480),(1369,833258850064728118),(1370,139102986543292),(1371,139101979771037),(1372,10367606130769331109908),(1373,2793781),(1374,12581201904967103053844),(1375,2352977417163207235219136799080468),(1376,217903139613466042355362856980),(1377,2924885),(1378,2353009607533459006359851300585492),(1381,1053947328447479970),(1382,128150748948012475185659933),(1383,217903139613466041255649902612),(1384,725165861937872926),(1385,68009493773195773224362132),(1386,113945538557683450266664980),(1387,8412562077158187901096),(1388,3383655),(1389,4650168178185767948605416452004964240816775205),(1390,139103322153148),(1391,1139548159779184797),(1392,101166009729078),(1393,7969952819276588228756),(1394,15827837887833084313622),(1395,1391638675888324644),(1396,4381456091637809799042230037659768),(1397,11363716812595618291732),(1398,6789217068525815013509),(1399,9298172423129652715543),(1401,9335106447525834768546),(1402,11363716799950899028004),(1403,2150183033198643116711202311913476),(1404,828762948898160788),(1405,2352977417163207257746481992597512),(1406,11437512784544503603238),(1407,12027736547755672788998),(1408,3514711),(1409,7221082577807133477008076549431394),(1410,10920927384338698674214),(1411,579413369151215735964855189654),(1412,1139534965237235890),(1413,102762273731957281459183645),(1414,1071986467646464175),(1415,1400667868462891030),(1416,138000387637410),(1417,217903744076384856869003640854),(1418,102762421323925919114084425),(1419,810733700538114069),(1420,8412616116498780954676),(1421,8412616117598292582454),(1422,100617461948569),(1423,846777897297813668),(1424,1950085029682266120),(1425,828761849185280148),(1426,15975263202941212065817),(1427,2793753),(1428,56829324605287432133439569433671172183),(1429,2352987321590326626475598363672596),(1430,102762421305909871135719444),(1431,1396163716931960863),(1432,16980492478),(1433,103367511405016790554009622),(1434,103367511535621730644574230),(1435,10920927384338228887560),(1436,62870636653085369849487502),(1437,7674624745369370738828),(1438,1126024165952250003),(1439,569509848836932697064733999257),(1440,53199193175658590463164552),(1441,1135011022027194523),(1442,4543789653634645920312620712378516),(1443,299617157098781626345097314312),(1444,3991994021428528500286366058657115210604756996),(1445,886434589627921210525738639456),(1446,113260906135695),(1448,963859941059395735),(1449,102763306749625409193877524),(1450,68010047252095123510665352),(1451,2150128559605231334346751075393563),(1452,963857191877664901),(1453,69823804902881143901438114),(1454,11474406286987721613334),(1455,292188911514715843286486138900),(1457,4624934140076169162931527503552660),(1458,2941269),(1459,896317493198864519),(1461,1391678813230760024),(1462,7969822193993922060423),(1463,65288783476258500376731781),(1464,9335065929974206242976),(1465,12581201935207095877700),(1466,703177750965524787600768081940),(1467,7221164273386175812283920940834884),(1468,65289410679057909577621637),(1469,1071983720075149383),(1470,828762948696850455),(1471,262463237744567271133242507268),(1472,56497321736009720508278135644446408772),(1473,8523251547150365376687),(1474,66526292647958),(1475,13134969053386245947428),(1476,139105000005820),(1477,68010010282024888819695752),(1478,108203214782563297228677193),(1479,7969952822025031950489),(1480,1071983718196297894),(1481,3166850113202627131669033295454382120826470417),(1482,8523224525002509566087),(1483,1135011021691650204),(1485,13208400242012121243686),(1486,70728949673533180990472342),(1487,13208413748962578186278),(1488,13208332683068834390054),(1489,2393574423416105608748880187596822),(1490,900785902145167385),(1491,12618104419007823683606),(1494,262468981064678267941168398340),(1495,7969952822021810364549),(1496,103367511472571335861485641),(1497,13134536697924198768681),(1498,9297978755151536250903),(1499,9335115476717939490980),(1500,8486322015906839584791),(1501,9298185943824139460677),(1502,125355601207437),(1503,1130522268155822230),(1504,13208332683068297371689),(1505,954862087519248519),(1506,11437512784544503349267),(1508,102762974748767778006278212),(1510,139100838273117),(1511,8458066897759923977738387414466597),(1512,118211326083192),(1513,1139528916916486264),(1514,139102986404027),(1515,887303695062114436),(1516,10330573013989154013204),(1517,8117540287063797440669),(1518,8412530502476195242009),(1519,1139527817539059832),(1520,1139528917520195737),(1521,103366958002694580072947734),(1522,26297272851907576523563039),(1523,255046176679795867854066466838),(1524,4462669911486872350414054800638092),(1525,4624934147632914851794182187778205),(1527,6936791015617329299604),(1528,37480722203628425615786028),(1529,1639378441399271473),(1531,11437512798288398827539),(1532,1603345246199783460),(1533,65288783476248604302254213),(1536,26599578147826874349461524),(1537,299617157098781617547930419220),(1538,299617157098781617547930419208),(1539,13134604257418516668484),(1540,13134604253569554685988),(1541,9335043396581295685780),(1542,37480722140567033904218156),(1543,139104999932013),(1544,31133566493744191441780758),(1545,84628054328766330044620820),(1546,8523251546600273993878),(1549,386605299826214757733571640212996665507844),(1550,16980025517),(1551,1139532215585316984),(1552,855784546460942375),(1553,102762974726249779869425732),(1554,1819512527466668073),(1555,981902380337037398),(1556,7969961829224622252167),(1557,13208364209366676987945),(1558,10367466530177341227016),(1559,119860794826872),(1560,68916741670855888258367620),(1561,65289927187903518518485139),(1562,139103389237426),(1563,76473782516606729610182818),(1564,70730573144651400432124101),(1565,4746648413806832134428326526255252),(1566,2941239),(1568,103366442524835),(1569,15385107034410947723332),(1570,13208332681418425950249),(1571,7969952822025031950483),(1572,16980287693),(1573,16778649759),(1574,579420320474669516182225436829),(1575,950362887616233620),(1576,68916557090809215412502669),(1577,102763306749625409193877529),(1579,11437512780695877181465),(1580,36573806527533111514046489),(1581,1396172513025081391),(1582,93696104915636158038458375),(1583,13208400238163494838351),(1584,215511728767022),(1585,139104999809221),(1586,7010591510958326538409),(1587,1396146123605008406),(1588,981886983952621719),(1589,126458200121478),(1591,1139548159779242145),(1592,9335065929974743072916),(1593,139105000005852),(1594,129661574212671980068962324),(1597,65288783485265699161669767),(1598,564565040003244952883033219204),(1599,981897982155816976),(1600,63778253305456582278062212),(1602,123156577591336),(1603,7969822190145161560199),(1604,855785096552554662),(1606,68915560935102388437680260),(1607,972895731307823254),(1608,12618036865563303256086),(1609,13208620914545437368393),(1610,7261573110939566468578862659461193),(1611,130857722839121),(1612,12618036865563303157782),(1613,69520245219352135872135336),(1614,37480722203628425615786021),(1615,292187098531859827510498344982),(1616,12654997915952208199718),(1617,252563344724350999821138575364),(1618,2353014560200310512591923113656340),(1619,255046176716743414041964478484),(1620,1139540463198052540),(1621,2353026939601072314788595049725972),(1622,102762421346446116274118676),(1623,1022438075987951764),(1624,990910679573217413),(1625,107598678045244541303857188),(1626,10330613578821393367060),(1627,12544222866020157857817),(1628,2352977417163207235222985291218964),(1629,10330573045875393896456),(1630,8302025742199402438809),(1631,707149264137011320),(1632,824258248953766021),(1633,16980418748),(1634,9297992271997732044824),(1635,901327947572958998693593579561),(1636,8301827550826086908040),(1637,1008926177124515936),(1638,262470492037476332790507159556),(1639,16980418653),(1640,7563957791726800871560),(1641,93091568137790504300855325),(1642,9335065929974743187652),(1643,99135496273114493245530180),(1645,139104999932109),(1646,16980344893),(1647,16979976351),(1648,2924853),(1649,1693419988130136119),(1650,8302007727800557535380),(1651,990910679572709523),(1652,292172589650920817312087097366),(1653,1013429776617242648),(1654,93091568209844249846685716),(1655,13171371633230289092663),(1656,84628054328761381772509201),(1657,11363757332347545362452),(1658,11363716796102272589844),(1659,139104060407987),(1661,828762947891413139),(1662,16980222140),(1663,11363716799950899027988),(1664,139103590326429),(1665,1333088032106094600),(1666,116554205831193),(1667,950360688592978068),(1668,8744747577974843482260),(1669,824258249356419222),(1670,12618104419007823290390),(1671,2028486098790218399601680219283477),(1672,35666558697448432440909844),(1673,846777347407683748),(1674,8449433044008532385925),(1675,1387155418031472669),(1676,17614096571487847391846150224063021060),(1677,3791296845040390002765814717956572204096831517),(1678,7859137233649826865285),(1679,13134536681430517702697),(1680,107598198429891477224464425),(1681,10920927384338698674184),(1682,13872496543863466024985),(1683,2150187984958800258232302042628102),(1684,7969822190145161552008),(1685,93696104915640006664953897),(1686,93695551328666361425813529),(1688,10920936392637465042952),(1689,65289853400915678338285701),(1692,855784546662424726),(1693,1333121018059104264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749057,get4 s2749057 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749057 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c3ad82110859 0x1d0c61287b90552 0x26a22e8c0390e92 0x1e74639823f847e) (w 0x11c468788890e0a 0x1cdc29886f90dce 0xe413b85d08cab 0x238c54c89de8ba3)) (q (w 0x238c483822f1402 0x2a6233aca6d1402 0x243c4f3871f845e 0x195433a8a0b11da) (w 0x224c089825506c2 0x1cdc2e680390c1e 0x1e74536823e8cab 0x8fe2e684710e6e))) (q (q (w 0x100433a84c31365 0xaac3ad8211085a 0x1ff41a4835f184a 0x1cdc01c87490f66) (w 0x328c25186c88987 0xf6c1e982a504ee 0x8fc2618365084e 0x40408a81130dce)) (q (w 0x183c44e87570f66 0x1cdc2e68039130e 0x193417388aa847f 0x1b9c32a823f1812) (w 0x183c44a8a330282 0x21ec08081151526 0x153401c804b130e 0x12a40c6423f8e6e)))) (q (q (q (w 0x21340898737047e 0x63601c804b130e 0x1e7211fc3310655 0x17ec48342e78e6e) (w 0xfc4484432b9402 0x2e24328824b0c7a 0x1d7c19580f30d16 0x1ee417f82e70882)) (q (w 0x207c44487050e16 0x11b42388d0f0886 0x14c437c86e70912 0x93430788930226) (w 0x23fa173c361049e 0xcac33589dd0bf6 0x19ac4f3432b8cea 0x44c173832b142a))) (q (q (w 0x12c08a81010e86 0x2a2c0c6854f0072 0x1b9c298860f112a 0x1742173c7370b02) (w 0xd241af8c250f6a 0x120a195c0390e92 0xd9421383db07a6 0x134c26a8ca30656)) (q (w 0xb9c39084510946 0x22743ab87b30ffa 0x12c3a087a11526 0x153c01c8101022a) (w 0x183c44a8a8b031a 0xb9e2c086e70a62 0x288c195c5fb14d9 0xb9c502890b141e))))) (q (q (q (q (w 0x1712173c7370226 0x11d421689f103e2 0xaec3ad82870422 0x309434482ab054a) (w 0x1b3c1a4835f0c8e 0x22743d987fd0d96 0x1e8443d87491526 0x2fe401c804b0e82)) (q (w 0xcc644a8a3304aa 0x1d6c57f830b01ad 0xa9466380ab0f72 0x10a41ed83d30556) (w 0x2fe41988365084e 0xb9c12a8447089a 0x1d5c3d981130e6e 0x2034519889d0ed6))) (q (q (w 0x1d0c3b1898710f6 0xe408a81010096 0x28e42b4818d0a9e 0x2a2c5c286f91126) (w 0x1b9c298860f112a 0x1d6c15340ab8b02 0x1d0c3dc823f0602 0xf5c496418d8072)) (q (w 0xcc63ad882885cf 0x2ae11381830155 0xd7e2e6807d0821 0xd8621681f103b5) (w 0x9843b683e105c6 0xf5413b43d78412 0x35c0f9842d07c2 0xe415582a50eb6)))) (q (q (q (w 0x6dc0ed40d78412 0x328c06b8427184a 0x114425184c909aa 0x1e6c48d83d70e42) (w 0x1d2400282090f42 0x9c08b8a930e82 0xe4373835f0a9e 0x39c39b80ab0306)) (q (w 0x1e2c3d987fd044e 0x2254545889d0ed6 0x224c51c85690096 0x14c437c85810c1e) (w 0x100449940d7970a 0x13e423a81f7132a 0x1f40e7822b133a 0x1e5407381830072))) (q (q (w 0x28e42b4804b113a 0x1be42c0860f1126 0x1ee20e7cb850a62 0xaa20f9c4050816) (w 0x7dc060830b0eb6 0x10b41ea81cd0f72 0xe43a181f30412 0xccc0db8c1a8183)) (q (w 0x11340608427184a 0x246c0e7854f162a 0x1d2400282090ec6 0x94408b8a930e86) (w 0x60c01c86e7004a 0x89c07387370156 0x1e2c3ca87b30ffa 0x12c44a8a8b113a)))))) (q (q (q (q (q (w 0x183c4498a390ad2 0x2e1429886f90b02 0x332445c400581ae 0xa9403283270666) (w 0x19741398b4d054e 0x18e430989950d42 0x235c32586170c6e 0x1b9c03e854d1322)) (q (w 0x1ecc05582270306 0x11ac44a8a33113a 0x183c4498a390ad2 0x35c29886f90b02) (w 0x28c1b0407d800a 0xaac060875b07c2 0x30610480e70072 0x30419987bf0661))) (q (q (w 0x2a4c3a687410f42 0x2c54013844d022e 0x145fc807d0a9e 0x2b642b4804b01ae) (w 0x1e2c5458a331472 0x39c3fe87b30f2a 0x2e1444e88951126 0x1be437387370c1e)) (q (w 0x60c01c85810a62 0x1c8a002c0ab044e 0x2c6203ec70907b2 0x128c42540ab87d6) (w 0x9dc0c682a48183 0x116c4f140d78072 0x155412a84d101da 0x1d2c2c08a9b0aa6)))) (q (q (q (w 0x1b9c37c8531068e 0xa8424a40e788e2 0x178c20184cb15fa 0x343c44485c11046) (w 0x21341a3853104aa 0x9d43dc41178a9a 0x109c1ed83d3054a 0xc520e7c34706ca)) (q (w 0x30942038275061e 0x110c076870b0476 0x45c687854f1112 0x11b4238869d01ce) (w 0x225454587e70b02 0x224c3a5889b102e 0x1d2437386f90a62 0x1d5c68b874d110a))) (q (q (w 0x9541a3860f113a 0x134422840e7849e 0x1fe208bc5530aaa 0x3044bf41f784f6) (w 0x45c0fb8ca30946 0x73c12a824f01ce 0x1f9c2c087371a2e 0x2a2c44e87570f66)) (q (w 0x224c1a3874b112a 0x1b9c37c85310c1e 0x39e3a6884d0e86 0x73e2e083b91045) (w 0x39a113c7270ca1 0x5740ab81830072 0x4541298a9a81cf 0x183c44e875701ce))))) (q (q (q (q (w 0x185c536893081cf 0x29b4500423b8bba 0x8ee11d8a0b0543 0x18f45798cdf1251) (w 0x1a2c1df82270496 0x89e3b980f31712 0x89c500430b8bba 0x2224382823b0616)) (q (w 0x110424582a9070a 0x1db415f822b0a9e 0x1be4373824d04c2 0x56c44985810a62) (w 0x2254545889d0f66 0x116c236879b0c1e 0x11c40ae81570e92 0x153c3a5822a844f))) (q (q (w 0xaac152848b070a 0x76c1e088888477 0x110c15380a9070a 0x10ac1af854f0916) (w 0x1e2c0ad84270666 0x116c3a187830ec6 0x89c11d84710e92 0x39c00088c708da)) (q (w 0x22545458a390ad2 0x55c0ae889d0f66 0x145c2860f1126 0x14c42c081830072) (w 0x8ec19786e70df2 0x22743d986e7044e 0x446388951516 0x60c01c815d01ce)))) (q (q (q (w 0x15a42368b8502ae 0x1430788931472 0x89e29886f90b02 0x1d2c44487071a35) (w 0x153c2458999070a 0x1b9c22d82270bc2 0x2254545889d0f66 0x1e6c0738001118e)) (q (w 0x60c01c81570e92 0x15a42388b8502ba 0x1430788931472 0x89e29886f90b02) (w 0x111c58a87650455 0x1b9c23682270477 0x2a2c0ae81570072 0x60c46388951466))) (q (q (w 0x28e42b480e70002 0x1be42c0860f1126 0x89e0028b850a62 0x128c22881d30a9d) (w 0x984152827b1946 0x55c3a4879b0a62 0x8640ed42bf82ba 0x129c49b81bd0eb6)) (q (w 0x74c2a784510946 0x160429886f90dce 0x1ecc3fe815b1126 0x2254545889d0f16) (w 0x55c3a187830c1e 0xb84171803902ba 0x15a446382bf057a 0x225454585311472))))))) (q (q (q (q (q (q (w 0x224c44e87fd0f66 0x160401c8b850c1e 0x22220dec6e70df2 0x328c22d84ab1046) (w 0x6f4152827b070a 0x1ff437382bf057a 0x2254545889d0f66 0x183c4498a390ad2)) (q (w 0x231c29886f90b02 0xe40ab87490e9a 0xd7a0decb8502ba 0x224c51c856901ce) (w 0x14c437c85810c1e 0x11442a78005170a 0xccc3ad89370946 0x22743d986e7037a))) (q (q (w 0x39c00088951516 0x183c4498a390ad2 0x55c29886f90b02 0x2e140ae81830072) (w 0xb2a0dec227000a 0xb8415d87230d3e 0x1d6c11f82a504c2 0x328c49b807d04f6)) (q (w 0x114425184a909a6 0x1b9c0de85e10a9e 0x22a4545889d0f66 0x44638ad9112a) (w 0x224c51c856901ce 0x14c437c85810c1e 0x1e6c3a688850e86 0x60c01c81570e92)))) (q (q (q (w 0x89c0028b8502ba 0x6f60e6842c80fb 0x86436583830fa2 0x94411584b103ee) (w 0x236c33b84d70eb6 0x9ec61586391a62 0x1d3456c86e71946 0xc543dc41cd8072)) (q (w 0x76e1a68383070a 0x1da446b83bb11d9 0x7de25684ab0946 0x1aa4064833b0649) (w 0x2ac61b891d083e 0x3400b8c7f0026 0x3cc2f385f7098a 0x23b40af88ca8157))) (q (q (w 0x3260a08bb513ce 0x11d427780ab03ed 0x14c437c85810ad2 0x2d2a0afc6410192) (w 0x8640af823f8f12 0xe2c21682730406 0x208c1de83b90766 0x1d340ad83810e0a)) (q (w 0x12ac0ab803902ba 0x1be42c0856909ee 0xf54216415f8a62 0x9d41c382190f72) (w 0x190c15582a50eb6 0x2b640ed815f1112 0x13dc256874301ee 0x89c03e81cd09f2))))) (q (q (q (q (w 0x55c0ae87e71466 0x1ff43d981d30a9e 0x39c00088c7113a 0x2e144498a390ad2) (w 0x2a2c37c81830072 0x14c4002860f112a 0x10b20afc5810dce 0xa943ad83870432)) (q (w 0x57c12883e11a76 0x1ff40ae81570072 0x60c463889d0f66 0x28e42b480e70002) (w 0x1be42c0860f1126 0x89c0028b850a62 0x1a7c615415f80fa 0x7363a688851946))) (q (q (w 0x7dc22983bb11ad 0x2ac25684ab0946 0x13bc32080c90e1e 0x1be42c0856908ea) (w 0xa7c326823f0a62 0xecc1a6838b04e6 0x12b427b8bf3184a 0x109419481cd0946)) (q (w 0x1f9c0ad83810dce 0x2b6444a8a33113a 0x15a4073800101ee 0x160430788931472) (w 0x21ec3a485310df2 0x57c199807d044e 0x60c01c815d0e9a 0x1f60028b8502ae)))) (q (q (q (w 0x2ae1c583bd1111 0x8ea03ec73700f9 0x1ee2064c53108da 0x185c48b415f84a2) (w 0x153c1db89fa839b 0x403e80270222 0x2a2c51c856901ce 0x2e1444a889302b6)) (q (w 0x1be437380050c1e 0x1cec0c185810a62 0xf443408bb68003 0x3b2002c68b153a) (w 0x282a013c44308e6 0x17ec38f407d8e76 0x74e11488ee81cf 0xa9a0edc04511f5))) (q (q (w 0x76c2b780490082 0x924123839a8093 0x7de350873283b7 0x89e239806d0921) (w 0x216a11dc16d110d 0x2e740b2823f82da 0x2be41368b23048a 0x28544d9843706a6)) (q (w 0x986079899d11da 0x179c2fb86131229 0x9b607989910822 0x8aa15dc7ed11c1) (w 0x55c5e2422b81fe 0xa401182a6857f 0xb52165cbf70e9a 0x3cc44842d581e6)))))) (q (q (q (q (q (w 0xb8e07983f085c3 0x2ab2185c0f307d9 0x3cc565430f81e6 0xc960798af2862b) (w 0x2e72198c0f3112d 0x3cc4b0435f81e6 0x36079800c86c3 0x5a009c0f30025)) (q (w 0x3cc4a4401781e6 0xe1e0798c368707 0x30e21d9c0f31875 0x3cc62643b781e6) (w 0xeee07989cc8773 0x2c1a1dec0f31371 0xd3444440f381e6 0x2ae1a680aa877f))) (q (q (w 0x216a1e0c1650475 0x1c241df43d782c6 0xaee15d8990877f 0x23ba1ecc00d1115) (w 0x21f5c8f9163a 0x8ac2aa4001853a 0x3400b885e8457 0xfc630b891887db)) (q (w 0x2352214c01710b5 0x26f20c1c0010306 0x2f8a215c10d15aa 0x4c1ec445194ce) (w 0x5c4224453802e 0x18e43234483801a 0x129e19881c48917 0x60a01ec0ad0079)))) (q (q (q (w 0x10a2254c3a7074a 0x2442214c00d0026 0x4344c844ad8b6a 0x199c50e44c391c2) (w 0x225430744cb88e2 0x134e07b85531516 0x207227bc6a90649 0x9141bd45c5868a)) (q (w 0x18e432542458492 0x177612284a68ba3 0x2c5c466811311ad 0x2b440e989048bc7) (w 0x18f6171872e83a7 0x195600a800b1239 0xd7a33ac7371415 0x255413182650782))) (q (q (w 0xc2c18a8c648783 0x1a061a981c507e6 0x106c18a830b1541 0x1b2610888ae8d3b) (w 0x29ba160c28d0581 0x16d40d647058662 0xb8c5374707812e 0x46c09388868e43)) (q (w 0xce419e82d48e47 0x1d960a58a748ebf 0xb523b4c2671a25 0x10b2209c4190826) (w 0xd1c4a0476d864e 0x10ae373842a8ee7 0x1e6e59885010c45 0x294a079c31501e5))))) (q (q (q (q (w 0x73c444479d8d22 0x1ae2321c74d0c86 0xfbc192875f0d52 0x1a3c394872b09ba) (w 0x105c1e747a38e1e 0xd9c1da86428f4b 0x344a1dac55506d2 0x4c00c464384c6)) (q (w 0x30823d3c00d002e 0x25ec16a8b9b06b2 0xef4499869b0d52 0x29b43ce8979062a) (w 0x19a424347b5926a 0x184c31884a100be 0xd4c54489248c63 0x50447089a70296))) (q (q (w 0x52c1f847bf970a 0x52c47647c191b2 0x2a2425387cf9262 0x50457087c106a6) (w 0x14c439b8b8509a6 0x1efc0c185810dce 0x4cc44044d38e76 0x1f3a3f4c8cd0242)) (q (w 0xd4c0798a8914f2 0x2e140a08ae10f82 0x1efc26985cd0e6e 0x27ea269c1830e76) (w 0x235c5c287bf8296 0x269a269c73b09a6 0x1f3e5c284a90f82 0x2e143e787bf11ad)))) (q (q (q (w 0xd42269c73b09a6 0x1fac4708b8502b6 0xb021a8c73b09a6 0x199c49444d386a6) (w 0x1c1c28984710c2e 0xfd41bb47bf8282 0x25541a9835f0782 0x188466547cf8756)) (q (w 0x25543d187ed8c36 0x269c0ad87ef924a 0x282c5c281410f9e 0x2c6a3f8c00112ee) (w 0x17745dd47ff8cda 0x2112217c7ff085e 0x182c2fb811d0026 0x29e45918aed0c26))) (q (q (w 0x25b44c1835306be 0xfb22eecae10002 0x1e8c309860b0706 0x279a400c9b30fff) (w 0x200425384cb8996 0x153c4158a390ad2 0x1be43738531085e 0x2aa457087070b02)) (q (w 0x216a217c1410002 0xd7c1cf828d183a 0x474096880106a6 0x2aa457085dd085e) (w 0x10be5c281410002 0x177648f8b15124d 0x177423886631771 0x1c1c30b8531123e)))))))) (q (q (q (q (q (q (q (w 0x15a407b8a190756 0x224c5458a390aa6 0xe040ad860f112a 0x1fc45c28141085e) (w 0x160437c86e70a62 0x1cec1a887370002 0x14c458a826c885f 0x9b64c5899d0b02)) (q (w 0x28e42b48667136d 0x1be4298826d1056 0x19c4000896b0b02 0x1cdc217800112d6) (w 0x3bc11d426d8e76 0xf043e78cc106f6 0x28ba11dc3ab06a6 0x1c3c0a0883b0776))) (q (q (w 0x24d44b68983170a 0x8fc4d943c18002 0x10be146885a847f 0x17764388b011489) (w 0xa3c50e8ba108e2 0x98438689e704e6 0x9860c086f91366 0x9841e084a70ffd)) (q (w 0x17341e085310e0e 0x1fc45c2814115c2 0x2aa439d873704da 0x1c32130c00106a2) (w 0xae2217c9b3085e 0x217c043828b0672 0x29bc1988375064a 0x98408e812d085e)))) (q (q (q (w 0xf045c2814115c2 0x9b42e680011552 0x1efa130c3510e6e 0xa2e0008a190756) (w 0x21c07681d714b1 0x243c42d84d10ba6 0x4a408e812d0aaa 0x14c45da828b01ee)) (q (w 0x60401c85810dce 0x40a08a190756 0x111c064855481db 0x185c477891f124e) (w 0x1604373853118e6 0xe4383870f15be 0x3261d585cd0302 0x23bc48f85d3004d))) (q (q (w 0x60401c86710c2e 0x3dc2aa870f15be 0x15a450c80ed0192 0x5745458a331472) (w 0x224c0a0815b02ae 0xe043078b85112a 0x1b9c29887f104c2 0x1cdc00085810df2)) (q (w 0x326136873b06a2 0x14c423680270455 0x3b62e985810dce 0x262c4db85dd1741) (w 0x9cc33889950df2 0x104467b8667073e 0x2aa44c280f30d22 0x24e4000896b0a62))))) (q (q (q (q (w 0x3245c28141133a 0xd4439b826d0b9a 0x75c0ad81cc83af 0x1cec0648991170a) (w 0x73601481168193 0x280c1b483b508e2 0x2a14544828f068a 0x14c42aa89c10df2)) (q (w 0xed20ebc6e70b02 0x19bc1d18a01068a 0x2802115c9c1055a 0x11c42238a030cc6) (w 0x75c115826193ba 0x15a4492841d0e6e 0x52c0a781450aaa 0x1d5c5458a390282))) (q (q (w 0x22544498b85134e 0x26f421587eb113a 0x1b9c29888e10986 0x3241ae85810df2) (w 0x53e39d800112ee 0x2c540ebc67113b9 0x2e243ce8a010b9a 0x14c4089890507f2)) (q (w 0x183c44a8a8b0b02 0x5044aa80f30e1e 0x44bb89a70752 0xda41da81cc8457) (w 0x25da0e6c5550aa6 0x98439d80010ce2 0x25dc373822b0aaa 0x282c44a8a8b0002)))) (q (q (q (w 0x224c51c85690e6e 0x14c437c85810c1e 0x1cec064814f170a 0x21c24483428457) (w 0x2d1407b8723039a 0x1b9c29885650a92 0x9864e085810df2 0x12c440e870b0f75)) (q (w 0x9b623a863918b6 0x9661ed825906c9 0x9b4145c6651405 0x1b9c298844d04b2) (w 0x1d5c3f388950df2 0x261c1a3860f113a 0xab64e081150e92 0x25dc156866f1401))) (q (q (w 0x135c13642ad8002 0x1b9c29882590c72 0x1d5c3f385810df2 0x22545198a8b113a) (w 0x328c15083470c1e 0xab42a785cd0182 0x160437385310912 0x345c50588951516)) (q (w 0x183c44e8757068e 0x261c42681150e92 0xadc0d440c19382 0x3dc060826d8b6e) (w 0x44bb85650a92 0x1d5c1a38d1703a6 0xc42060c60f113a 0xa423885c10e9a)))))) (q (q (q (q (q (w 0x2a6c1da81cd004e 0x98406085530aaa 0x55c68b890503a6 0x1cdc115834702b6) (w 0x2a2c51c85690096 0x225444981410eae 0x53c3078b85113a 0x1b9c29889c112ee)) (q (w 0x1cec00085810df2 0x1a3c4da40c18192 0x17ec52986130c16 0xd7408685e311da) (w 0x53e06487370182 0x9cc147865911c9 0xc541de83a30d36 0x1e74367834511a6))) (q (q (w 0x98666e83668457 0x8ac47685530b9a 0x5040c188d911da 0x1cdc56c889d0eae) (w 0x17345c286f91126 0x2a2c298814f0aa6 0x1604064860f112a 0x1f045c2422b8dce)) (q (w 0x2eec3318a1c8543 0xa3c32c8928855b 0xef41d1869b04e6 0x1a443678345062a) (w 0x1b9c31d8ad9039a 0x198c3cf42b79226 0xadc23884471252 0x60c4ea861714a6)))) (q (q (q (w 0x12c44e87570282 0x224c51c85690e6e 0x154c2e685550df2 0x2a2c29885810dce) (w 0x5140a5860f112a 0x53c11582a1170a 0x51639d80c90182 0x56c46786170181)) (q (w 0x5160a287eb170a 0x260c47a85fb0f69 0x24220a7c6f912da 0x1c1c47f84710cce) (w 0x26aa0c1c22f1556 0x8ae4d184710cce 0xa862fd8d0914a5 0x11c41ad82e51211))) (q (q (w 0x132c15088ff0032 0x2b8407981a7011e 0x12b411583a91276 0x504000814f0306) (w 0x1cdc307889315b2 0x2bba0a7c11301ee 0xf3449941838702 0x8ae17182d503ce)) (q (w 0xa143dd840315f9 0xb8c120822a850b 0x249c12c828505fe 0xd1c30b89290cc6) (w 0x185c32a422b8bf6 0x144c238822b0022 0x1d5c3f386e70306 0x1d043d08749113a))))) (q (q (q (q (w 0x60401c804b022a 0x1cdc50c84ad0202 0x74c07b81410002 0x28e42b4814f02b6) (w 0x1be42c0860f1126 0x44c5c280c10a62 0x7540a2873b0192 0x15a4089814f02b6)) (q (w 0x160430788931472 0x5145c285310df2 0x3620a7c0c90182 0x13c427c87bb065a) (w 0x1d7440f89bb0102 0x1d043a48743022e 0x3b41a483630052 0x55468b83dd0ba6))) (q (q (w 0xe450c88f5116e 0x15542a984d10096 0x20637385810a62 0x243c00286710eb1) (w 0x154c2e6889d0eae 0x2a2c29885550882 0x1b9c2c0860f112a 0x19c445f40d9845e)) (q (w 0x1eec0f9842d065a 0x1d243a181171376 0xd8c3ba80270052 0xf742e9834b0692) (w 0x8cc04080d91a2e 0xe40008203045e 0x1dac3ab87fd0302 0x154c39b804b113a)))) (q (q (q (w 0x225454585310aaa 0x20637385810c1e 0x1ed206cc0130905 0x154c2e68ad90282) (w 0x1b9c44a8a8b029e 0x224c39b80011306 0x14c437c85810c1e 0x3b6000896d170a)) (q (w 0x16d40d783a907e1 0x45e0a08513012e 0x604662899f13cd 0x74e00983ec8307) (w 0x6bc5b8860b0752 0x8ae04b85b50c26 0xbec305811b17d1 0x105452982a107f2))) (q (q (w 0x5540e68345073a 0x60401c811703de 0x268c1d48ae101e6 0x154c2e681830456) (w 0x8ac47f81410a62 0x1dd208bc1410306 0x7362e6803919ba 0x90658d86631355)) (q (w 0xe7457088370775 0xd14120870f0752 0x5543a4845b1112 0x1f142e082ad039a) (w 0x11c423684470892 0x60401c81170912 0x13442e6804b0282 0x45e29885550aa6))))))) (q (q (q (q (q (q (w 0x11d41d482e513c1 0x1d0c115881f1346 0xd8c01380290306 0xf742e983450696) (w 0x20407681171a2e 0x1d5c0a081810072 0x15a439b804b113a 0x2e1437c88931472)) (q (w 0x134439d80c1028a 0x14c40a785550aa6 0x32430788951516 0x97a013c6e70b02) (w 0xd9c1da802907b6 0x9c1a381571536 0x1cdc0a785530aaa 0x2a2c51c85690096))) (q (q (w 0x227444a88930eae 0x60401c860f170a 0x1b9c29880c9028a 0x9e00085810df2) (w 0x191a014c35305c9 0x16d44e5404b8d0a 0x3062248d188103 0x3260b98177110d)) (q (w 0x3b607e810b0e99 0x12b207ec2f505a9 0x196450b410b845e 0x19e433b8273051e) (w 0x2b645268b7d022f 0x2254449881d1472 0x288a0a2c6790cf6 0xc540a7c737183a)))) (q (q (q (w 0x60e1a9895f0736 0x271c0a0814f06bd 0x60c08b88711602 0x257c37c89ad0952) (w 0x9c4cb800112fa 0x56c30b892a822f 0x45c39d8b85140a 0x1d2c4494117804e)) (q (w 0x3ca0a7c34719c6 0x17140a241838542 0x19e433d860f112a 0x53c4d6800112fa) (w 0x1b9c37c8581022e 0x28120a2c0270a62 0x23a439d892b0c2e 0x51455888e7021a))) (q (q (w 0x40138117029e 0x14c437386f90b02 0x5ac11481aa8003 0x2f8c5408ba0804f) (w 0x243408388ea822f 0xae41778314828b 0x1164250414f8736 0x24f41af41cd8a3a)) (q (w 0x90618586428457 0x177c22680a50f0d 0x98c132822a84bf 0xb044e9428592ca) (w 0xd4c096811d127a 0x205403284908543 0x934139883d0572 0x11c44a5811717c6))))) (q (q (q (q (w 0x14c419c86671436 0x702156c4470002 0x292a0e0c2d51622 0xade10781510a62) (w 0x184c30585f911e5 0x8c429686350583 0x15545938a3e85f7 0x32840ff43118a62)) (q (w 0x1e040a8818a83ff 0x23ac5a98215106a 0xcb64868531028a 0x23ca1a1c52d0c69) (w 0x19f408b43518c2a 0x14c43338a1b1296 0xad41bd43b58672 0x21c4e98357023a))) (q (q (w 0x259419283b5011e 0x1a3c1a842b593ca 0xad4396872f0e22 0xd4215ac2291532) (w 0xad615a85e70bee 0x1c9c19c86ab0d71 0x8545954351864a 0xf0630d88f2876b)) (q (w 0x17342ed8aa71219 0x14c42288b14879b 0xfc630b892e87db 0x2c0468644118812) (w 0x19c44f2442b8fca 0x1d32224c57f085f 0x1c0451584b10972 0x23c043885a88a3)))) (q (q (q (w 0x4a4185837e88b7 0x2ddc5618b8088db 0x33bc32544838de2 0x111c378863908e2) (w 0x12b63788caa8953 0x12e608382150621 0x130e3a488790d11 0xb52265c2151801)) (q (w 0xde41bf835504c6 0x28e456c845089a3 0x135e5b9854e88a3 0xbec46482b707e1) (w 0x15942a489e50b72 0x23ac2c1832d1412 0x70c47942b78002 0x232410e8a4a8387))) (q (q (w 0x159424485b905f6 0x30b40c742fb91d6 0x259415084a68a27 0xdea253ca27074a) (w 0xd4c00082a1050a 0x44d888eb074a 0x106c1208314850b 0x4cc4e9828d0736)) (q (w 0x2434120c6810242 0xd4c00089650bc2 0x2a2449742a1874a 0x9022c0c1410296) (w 0x41d2835312ca 0x199c3e58b5e8483 0xa842c08241028a 0xd4c00081810dda)))))) (q (q (q (q (q (w 0x12fc3bc4241874a 0xe944b287048543 0x12a25fc001144e 0x1cac025c8650c72) (w 0xa40c288311436 0x4f437880ef0aa6 0x2a94509824d04c6 0x15243b481c51a26)) (q (w 0x5141d2835312ca 0x17342fd8331027b 0xe941208a27097e 0x14c44d889651412) (w 0x296a0e2c1810002 0x714142424195b2 0x129a0e2c0010892 0x7043cd42858e72))) (q (q (w 0x1cb409e85c7062a 0x1c3c1988c1d079a 0x15f43128531106e 0xa141d2835312ca) (w 0x42b28739144e 0x4f60e280011362 0x24ba0e2c71d1885 0xab436c815b1896)) (q (w 0x2594094846d06f6 0xe145d042858002 0x20cc38c8ad90da6 0x2c541f684d71056) (w 0x934142890d0bc2 0x286c22386390952 0x14c433686671426 0x4f400086ed0e02)))) (q (q (q (w 0xab60ad83f0850b 0xadc000828513c9 0x1124338813d0e02 0x20cc58a42858002) (w 0x24bc2048ba2856f 0x19b45098701056a 0xab43878adf121a 0xc4215ac001144e)) (q (w 0x23cc07b88b30406 0x8942fd8ab70906 0x111c25c890d07ee 0xc4600085310de2) (w 0xc441c2c66d1425 0x279415a88eb0b72 0x451385650a92 0x11240008a090ce2))) (q (q (w 0x152c5c942b58002 0x4f414282b48623 0x152417d89e4850b 0x54450487010a62) (w 0x44758583065a 0xbee30988f2856b 0x19c415a432d8c16 0x24340a284ca856b)) (q (w 0x160c504870f15be 0x29dc15a8a2711d6 0x409e829d050a 0x20ac51c8a30850b) (w 0xf0215ac531162a 0x120e49783c18c42 0x438082b502b6 0x19b4509842f0afa))))) (q (q (q (q (w 0x1c3c1e689650f46 0x4f41428739144e 0x171c303413d8002 0x129e38e8644850b) (w 0x266a0e2c1c51071 0x2f8a254c13d0002 0x71631c83ed038a 0x252c41c8a8b15b5)) (q (w 0x15fc37a853117c6 0x2b0225cc639088e 0x5a41eb44bf84b6 0x1f4c51c8d0c87af) (w 0x2432265c151146e 0x42e07b81130216 0x9cc1478ba11435 0x335c4078a3089af))) (q (q (w 0x345a2a5c98712ba 0x16061a38b0b1576 0x14c42238a731451 0x17062048be48b73) (w 0x12e41f6871b0c89 0x28cc37a8639088e 0xe142988be31072 0x433387cb1436)) (q (w 0x289c254842f0282 0x329450944b98002 0xa3415c866d049a 0x69c07b811b13a6) (w 0x20b4486822f059e 0x1bd429886671436 0x44b280f3067a 0xabc1cf411b8752)))) (q (q (q (w 0x23c04389d306b6 0x12a400083a90236 0x10bc0008a09144e 0x46e00088eb0972) (w 0x12a4167c5c107e1 0x10bc00089b11412 0x32e208dc0010236 0x185c50444b98dea)) (q (w 0x289c39c811a8b8b 0x10641d1411b8002 0x17760a583f08833 0x2abc51c8a4d06cd) (w 0x83c0c5877b0ef2 0xf7c37a8617125e 0x12a42ee8a09021a 0x46c51380011412))) (q (q (w 0x451387390002 0x177629086348237 0x177e2f082051655 0x46a2f1c60b11e5) (w 0x2d7208dc0010892 0x62a224c94102b6 0x11d46664607841e 0x2d744a0460f88ee)) (q (w 0x12fe22784be8c77 0xdaa321c9451461 0x195637a8ac50d9e 0x198e2f385f711e5) (w 0x19be14084771625 0x60c0b280b71279 0x8bc2fd89650752 0x26941a3863a8cf3))))))))) (q (q (q (q (q (q (q (q (w 0x24bc47986791362 0x243430b86130c16 0x12a42b280f70226 0x450488eb0236) (w 0x27945318b708c77 0x23c49e46799412 0x1cbc67b82e5029e 0x2b14256824d0d0a)) (q (w 0x28c426b86c30f96 0x15544158a3915b2 0x44b28531088e 0x19a43e542e58752) (w 0x15544158a391462 0x121a33dc6f50a62 0x128438386691786 0x8bc33d84410c62))) (q (q (w 0x298c33c80970a3a 0x23cc2fb82e513ca 0x15241d486130c16 0x12a437a835d0aca) (w 0x23ac504863b0236 0x1044321451d8002 0x14744d889a5068e 0x450484a90aca)) (q (w 0x26c455981828a3b 0x259430b892f02b6 0x44c486822f0282 0x23ac08d84a901ee) (w 0x60e28e80011412 0x18c630a860d11e5 0x184c305869711e5 0xea407985fb14a6)))) (q (q (q (w 0x17dc17d463b92ca 0xe841dd82fb8bce 0x15544158ad909ae 0x14c44cf89e5088e) (w 0xb1c38781830dea 0x12a44b283a901e6 0x46c475851d0282 0x12c226bc0011412)) (q (w 0x76447981b909de 0x27442e685e70bee 0x19ee1dd83a08cd3 0x183c0dc85d303b1) (w 0xa3c3e58a1b0ad2 0x96c3a686690cf6 0x1d5c3c58a390caa 0x14c42aa88351056))) (q (q (w 0x274408d84a90dea 0x10ba12dc00112ca 0x232412f825b088e 0xf7410484d70466) (w 0x5640aa863b121a 0x185c079892f058e 0x12a437a85310752 0x450488eb12ca)) (q (w 0x1c3c0c1851d0282 0xab44d841598236 0x14740008a0902b2 0x2ba433885b682b3) (w 0x15942a48b4502ca 0x243407b83a90c4a 0x60e00084a90226 0x152c24a8045091d))))) (q (q (q (q (w 0x14c42238b150a1a 0x20f45458815085e 0x23244e88a311072 0x12a4089890d045a) (w 0x1f2a0c1c1830002 0x60e0c1825b8cce 0x2d7c2e682e5085d 0x12a412d80010dea)) (q (w 0x286a0c1c1830236 0x4543a4866f1266 0xd1c4e885310202 0x15540e78bce85cb) (w 0xb945af836706d2 0x2a2c12c87bb0ab2 0x100420184070eae 0x28c432188411072))) (q (q (w 0x60c4d889a5068e 0x1bd400085310aca 0x23ac08d87170952 0x2cc20c1c1590002) (w 0x2d120e7c6ad083e 0x19c42b2854904da 0x9b607b81410c4a 0x2acc07983f91131)) (q (w 0x88c497815b1362 0x12a4089890d04da 0x50400089650236 0xb9655b83c084db) (w 0x199c50d85b9085d 0x9b425486f50002 0x447581590306 0x8a433c863082b3)))) (q (q (q (w 0x345a0c1ca0911d6 0x17ec4868113047a 0xe1211ec6f50b9a 0xf020acc00102b2) (w 0x9b638787290d2a 0x982203c0010b89 0x1de45578a39149a 0x52c107818b0ef6)) (q (w 0x1bd42fd8407125e 0x12a40ac810d0236 0x345a130c0011412 0x1de45578a39149a) (w 0x24bc0a58a750ef6 0x4130890d080e 0x294a130c4a902b2 0x46c1e086030d1e))) (q (q (w 0x1234287411b8002 0x1b1c2b4862b09e2 0x26ec68b81dd003a 0x1e2c51c88530322) (w 0x20ac54587810eae 0xf7458585db106a 0x434298811b121a 0x4130821f0952)) (q (w 0x96c688411b82b2 0x564086811b125e 0x41c280010952 0x162e680048237) (w 0x1cb20acc14b0c0d 0x185c470425b85c6 0xe1656c82da84c3 0x2afa203c15d0cdd)))))) (q (q (q (q (q (w 0x10be37a8255088e 0x2c2a26bcabd0aa5 0x229a287c7db1066 0x17342a6872f0d0a) (w 0x21843d983848a3b 0x18e412a864710d2 0x28f40554385868e 0x1c3c28087328157)) (q (w 0x10bc3678ac48a03 0x10be37a8255088e 0xe3a060c4310181 0x10ae0a883470856) (w 0x227a2a5c75706c5 0x195a2a6c36311e2 0x143c1b145598dfa 0x24cc34883148a1f))) (q (q (w 0x24bc30a81c28b73 0x174e2e388f28387 0x1cfc437882705b5 0x1bc43f087e31466) (w 0x181e1a382550c72 0x2e4a318c183125d 0x227a31dc1dd014a 0x2a2c5198553179a)) (q (w 0x24ba321c6f5155e 0x9ec21546558296 0x4c427442b8dfa 0x227232bc017001a) (w 0x19944f2454b8a96 0xa1667e82848cd3 0xfe4337c6a90779 0x219424543f985c6)))) (q (q (q (w 0x14ec02587d88cf7 0x12e37a825506c6 0x174a33ec4010fad 0x1a4434783bd0d4e) (w 0x1c3c4b28a910e5a 0x2adc0aa84828ba7 0xf6c1e9890d01ae 0x154a06bca1f07ba)) (q (w 0x2194419848b179a 0x35c1b187d90fb6 0x20e422780491922 0x14c43218ac50f56) (w 0x35e31c82550dea 0x143a0aac76d0d71 0xf441fc890d0226 0x9544b285310ba6))) (q (q (w 0x1dea287c99b1426 0x14c408681590c86 0x243408980d68c87 0x279432188eb01ce) (w 0x35e5048617125e 0xfe448681130095 0x1c3c28780d707a2 0x266c3e589650a62)) (q (w 0x12e50986691436 0x11343e985cf08a1 0x12fc560836909ae 0x35e1a386f50a62) (w 0x1fe41978ae704b1 0x24bc0c180d7022a 0x181c2038bf71282 0x26c4215834704f6))))) (q (q (q (q (w 0x1f2c37a82550096 0x27444cd8a131436 0x12e2988669143e 0x29b206bc2151209) (w 0x19ac4f240e785f6 0x2082025c9810096 0x205c4198cd7044e 0x123a1b4c4470a62)) (q (w 0x2c14285827316f6 0x1d2443d8c250d12 0x20543518049130e 0x20ac41888f31472) (w 0x14743978b150bde 0x40408a8717156e 0x14c42178113121a 0x286c31b86c30f62))) (q (q (w 0x96432686851a42 0x1b3c1b283d307a2 0x1f6c22388671766 0x1bd450f89d106d2) (w 0x25941fc404984aa 0x13f4148865c86d3 0x1c4438988f305aa 0x1cb434886af0daa)) (q (w 0x17ec4b28ab70e5e 0x44c1b4890c880f 0x28242038531085e 0x10bc089890d0092) (w 0x73c49743698a62 0xb8c45587e11282 0x2434223896507a2 0xd1c298842f0226)))) (q (q (q (w 0x1f9c4a081c2880f 0x79c34288a710d2 0xd1c2038ab70e5e 0x3dc22383691362) (w 0x124504822f0bf6 0x4344758113121a 0xe52024c531085e 0x12450d87cb08e2)) (q (w 0x330c50940498a62 0xfe448641c38092 0x28a441c8a8b1616 0x286c50489650a62) (w 0x124509865f0386 0x79e025899b1302 0x88c13681e10355 0x23ac497890d0282))) (q (q (w 0x170413d85811626 0x26c41d683470996 0x11c40e183d103ce 0x14c432f8a1b0f96) (w 0x266c4c080491426 0x15942a485b71412 0x284a0f0c04b0912 0x26040f080490656)) (q (w 0x2d220f3c04b1336 0x2b6432f8a1b08e2 0x14ec415824f04a6 0x154c367834b0692) (w 0x14c42e6823d0e4a 0x1a2c37a89d1143e 0x88e0e180491426 0x196c57d807304ed))))))) (q (q (q (q (q (q (w 0x21b4367834b0692 0x286c4a784b908e2 0xbc45db865f0882 0x31cc38983fb05ae) (w 0x274450f85310446 0x124509868b0dea 0x243408981c307a2 0x8f453640739336)) (q (w 0x7840f380730d8e 0x266c4c080491426 0x191a024c5310096 0x180c394404b981e) (w 0x87c60040738d2a 0x1cb40e782e28387 0x79e37e8bb083c3 0x1062111c3c507f5))) (q (q (w 0xd1c68b423d8522 0xcae5238d0c84db 0x243446485fb0a51 0x83c104821114c6) (w 0xd2e50489e50406 0x178a1b4c24f06c9 0x8bc2fd88b30cf2 0xeec28085e2872b)) (q (w 0x29bc39482cd0d2a 0x722203c70f12ca 0xd45eb44198b96 0x10ae1a98d1c806b) (w 0xa2217c3531a29 0x1ba46714029874a 0xafe38082be88a3 0x2eb225cc6e919fd)))) (q (q (q (w 0xb7c6064435886a 0x132e29b894c897f 0x34aa26bc6fd1719 0xe43ad450f8dfe) (w 0x14ee37888268a3b 0x9622c0c6f11285 0xc2c0e042598de6 0xfb62bf83ec8383)) (q (w 0x1fb2268cc4109a1 0x10c457b45b78c2e 0x17062198d268863 0x1a722e5c58f11d1) (w 0x10cc30745cf874a 0x17be37e8c9e8867 0x2b12301c5831159 0x160c68846078de2))) (q (q (w 0x10e38080428c1f 0xb6a224c57d0891 0x193c4e142db84aa 0xe1637983848c87) (w 0x2cb2224c7010891 0x1b045af464d888e 0x105e20b83868c9f 0x6421c9c4090725)) (q (w 0x1f62340c21d00ee 0x1fd4216467b8cf6 0xe242b3865a8d2b 0x159e37e87e110da) (w 0x46a34bc8a3165d 0x46c024469d943e 0x30f432d46a3943e 0x174c27b83bc8d57))))) (q (q (q (q (w 0x112227bcc1d12ca 0x269438783cd0c9e 0x13dc4d8815b0aca 0xfdc172464f8d46) (w 0xe1a172c21b121a 0xbfc0d983250f4a 0x2214258869f0fa2 0x6ce38784c90596)) (q (w 0x14ec12884cd0985 0x284a165c607095a 0x6cc16584ad8cd6 0xd1436586cf0cb2) (w 0x25944e88a1f0e2e 0x55c13d8565134a 0x1f9c27b89b102ba 0x219456c88350f66))) (q (q (w 0x20ac51c8a2b1062 0x27943328a1b0a62 0xf3454588530c56 0x193c49782e50e1e) (w 0x340448641b38d46 0x35412881dd1426 0x843a1851d0f72 0x100c21282a50552)) (q (w 0x6cc1c58c5b0846 0x1ecc3c588530c56 0x154c41a8a8b0fce 0x26944e88a1f0a62) (w 0x70c38783cd0aca 0x27943328a1b04f6 0x13dc4d8815d02ae 0x1a8c327892f05ca)))) (q (q (q (w 0x19ac50986f116be 0x13dc4d2870f079a 0x55e4f285650d46 0x5760ad81510c61) (w 0xd34197829f0319 0x250421682bf04f2 0x183c204834b165e 0x284c2278617125e)) (q (w 0x17345378c7307a2 0x1c3c50f8b5f0aaa 0x1ecc3f387fd1412 0x15b441c8a8b1082) (w 0x13dc4d289b102ba 0x63629885650d46 0x55c0c686f10959 0x105c499415793ca))) (q (q (w 0x154a0c6c70f039e 0x2e845458a13199e 0x20f4437865b0d7a 0x11c413d81e71072) (w 0x2594298818d1436 0x1a8c27b89a51362 0x193450941b38aca 0x20e450d8a8b0cbe)) (q (w 0x24bc0ad856d1476 0x26944d885310366 0x55c2b286a309ee 0x55c34e898082af) (w 0x2a4456b80fc82af 0xe9c41b833106ee 0xddc135835e81fb 0xe9c2178331127a)))))) (q (q (q (q (q (w 0x38c28186628367 0x232404a82330686 0x70e29383270666 0x279447582fb1531) (w 0xc444b141cf9412 0x286c3e58a5b08ea 0x1a6c35089d1143e 0x2b6443287550e66)) (q (w 0x1f643ed84010816 0x97c1b187d70fa6 0x243446483dd0666 0x73c101822f0466) (w 0x24bc38788eb0a62 0x160c2be8a090306 0x95437a81570afe 0x22cc2f1429f9302))) (q (q (w 0xafe504867905f6 0x155c26a81b90861 0x1e1454581dd03b2 0x1f5c21682530fee) (w 0x198c27785010802 0x284c1ee84070b9a 0x14c44cd86f5053e 0x80c0c1892f143e)) (q (w 0x2324199822f121a 0x15ec2bf82bf0466 0x15f4504858311d6 0x3f214fc98102ae) (w 0x1c3c63740fd86a6 0x6e406185c08597 0x9ec0fa857303f2 0x28f451c8b2f04f2)))) (q (q (q (w 0x97c21687f50f1a 0x56c20482cb07a2 0x1bc407e89b1134a 0x287c29885650c82) (w 0x80c0c1892f12ca 0x2324199822f121a 0x15ec2bf82bf0466 0x15f4504858311d6)) (q (w 0x30e14f898102ae 0x6ce4b283530365 0x2cbc13d86611435 0xf4421687f5147a) (w 0x6cc4d884091986 0xccc14f80c31426 0xafc10182331192 0x15ec4c08183125e))) (q (q (w 0x15f4504858311d6 0x19c40ab857f13ca 0x30e0ab857f13ca 0x55e10d821f1199) (w 0x1c040ff86cf1625 0x22ac3d541b382a2 0x97e1f78ad683ff 0xb5454882f506fd)) (q (w 0x24ba13cc245064a 0xd1413c841f0892 0x23cc552825f0a02 0x89413889b1075e) (w 0x2fbc60e84f7156e 0x15f4024814507ee 0x51468080c301ee 0x97e2be80490186))))) (q (q (q (q (w 0x25942be80fd0091 0x19942458a1a84f3 0x20e44f2824d1466 0xd1452682b506fa) (w 0xf04497844902b6 0x2adc1e68a910d0a 0x1bc438780c301ee 0x15944d289b11426)) (q (w 0x9e42be804907ee 0xa14537429f84be 0xc0c61542858a92 0x1ea451c8ad91456) (w 0x1a5215ac27b054a 0xad2055c0ab0806 0x19c435415f82be 0x2ac0af874308ee))) (q (q (w 0x1ae4193833b1192 0xf044f2851f0d1e 0x286c13d86390fba 0x287c2be8531031a) (w 0xbfc378896513a2 0x13d45ab40ab8d52 0x153c315832f089a 0x214421681f503f2)) (q (w 0x28e43fe87951516 0x56c52688411072 0x2ac49784490812 0xa141e8832505fe) (w 0x25944e88a1f0a62 0x30c07f81110de2 0x24342ed857d0436 0x9e44d889a5053e)))) (q (q (q (w 0x15f402485651426 0x24ba055c25f1302 0x2794238839319be 0x197c50d827b0cd6) (w 0x13dc5c489b1064a 0x25942be870f0a62 0x10bc591822a81ff 0x4464b283a706a6)) (q (w 0x2aa0afc08d0351 0x15f4024898101fe 0xbd40f540ab9412 0x8943978c0b0e26) (w 0x3fe2fd8adf07ee 0x15fc312839511d5 0x43448680490af6 0x2ac061899b0226))) (q (q (w 0x30c07b80fe8093 0x2aa07fc0490156 0x10243c841eb8c2e 0x7ac497820902b6) (w 0x26944d8890d1426 0x5144b2804901fa 0x7ae2b280c301fe 0x10b43fa8a390ad9)) (q (w 0x80c165840907a2 0x5740e182bf125e 0x7ac4f28a610306 0x260405586250a62) (w 0x26944d8890d020e 0x5144b2804901fa 0x5762b280c301fe 0x9ec0e1c6651435)))))))) (q (q (q (q (q (w 0x10b43fa8a3d165e 0x23241e883330812 0x26c410182330596 0x26044b280fd057e) (w 0x27943128183125e 0x1fd40de81f481fb 0x8243f28a3d0f26 0x15ec2bf80fc8307)) (q (w 0x51402480ab02ba 0x30c07f890d020e 0x12407380aa8093 0xe0c00b83d88093) (w 0x39e30980ab8c16 0x3f650f811b0091 0xafa07fc32509a1 0x30c53b810b0332))) (q (q (w 0x15f4504857b053a 0x160c475857f13ca 0x266a085c04901fa 0x8bc4868113027a) (w 0x28244f2810b15a6 0x160c2be857f11d6 0x30c07b804901fa 0x1b741ce40498002)) (q (w 0x3ce1d480f28187 0x249207ec73b1321 0x2f5416a410b831a 0x5c48e411b864a) (w 0x5763058cea827b 0x29220dec4130745 0x15320f5c1590296 0x89612a8aaf1466)))) (q (q (q (w 0x782115c6c50315 0xdc2b141e18e1e 0x924123839e806f 0x9e62d7852884bf) (w 0xa162f385f70c59 0xa7e2f585fd11e5 0x1eea15ac31905a9 0x274a15fc3d507c2)) (q (w 0x18040f042cb8246 0x24144f58955124a 0x5440ac8bd9196a 0x1bcc67641e18092) (w 0x96e300825a85cb 0x10e217ac58f1749 0x117c2628013002e 0x10f42b042fb88c6))) (q (q (w 0x4c00683b7002e 0x11cc51a4303898a 0x874678431180d6 0xdde1fc8ab68697) (w 0xe421c9c4570ac1 0x12dc311439182a2 0x1b441b243958966 0x47c0978886876f)) (q (w 0x12e41ee8904879b 0x33521eac0f70256 0x5c262843d0872 0x223c2908013001a) (w 0x17cc54c86351166 0x1adc50943d98b62 0x3dc54a44039302 0x158a203c2251156))))) (q (q (q (w 0x2a0c1b1441381ee 0xd1c35b44179156 0xf744f4872c8863 0x161c334444987a2) (w 0x1a3c1e0444d8b0a 0x17f41e0446394a6 0x19ec35b44b188c6 0x284c34286f304aa)) (q (w 0xa92261ca6d14a6 0x2abc39f8567084a 0x18e412a86b70fb2 0x260413d866b1426) (w 0x11244d883470ce2 0x14fc61a44258e1e 0xeec21f83450f36 0x259453684c308c6))) (q (w 0xef2231c70f1436 0x30bc35386b905de 0x25942f5829f0e4e 0x19c44c084630ba6) (w 0x10942e983f9059a 0x18942b2870f0892 0x16144f2896506ba 0x109622685871436))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,1491011),(2,93096623194259816534417428),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,68010047175525681025196180),(20,1040432131384615062),(21,515044718053547161499015979150),(26,108313439338637),(27,8117540287062857785477),(28,548888),(30,59243416400319521383055493),(33,846844681869239042170750574599),(36,16979255381),(37,881489781753644273574727139364),(42,824256599485046934),(55,84628054382809525573066757),(57,1139548160047816861),(62,138553498501241),(63,178283314408939000453610389508),(64,68009493665100585403318407),(68,65289410679057909309161607),(76,262474118076966323544475885574),(77,900812294652559497),(78,1031423831812808851),(80,2048751176628746425861783922286597),(85,1013423179547705396),(91,4462669916623847844076646281920645),(95,47522050948155554692703369871835144196),(96,262470492295739760873408970758),(97,1022421581367271574),(100,8264965591174996852832),(107,1008892084880678937),(108,981897982156013608),(109,7047444454062500708488),(115,123708749807668),(118,15089819494548301324294),(121,6752283043033209053334),(126,123157382897716),(127,76471347307691621823561876),(133,76473081495293182318739486),(136,8449433044006854623352),(139,255046176716752421241219235862),(140,207993875794555023565875363844),(141,9335043392732535292066),(154,8117540287063193264261),(158,65894058146376852752597022),(161,84628054382804577703632915),(162,702645112807268373),(163,8052809885671217246535492279984153),(166,84628054247701536751951879),(167,3833831032339546779526326211854472),(170,96722847282313285153030176),(171,85772108308513),(172,10330573045875393896468),(174,123708749578264),(175,65287897906426778783719557),(191,963870386419851397),(193,93996270087492384808157205),(194,626473526762809314453939830934),(196,19275672138467955724088101795205906440),(198,1139537711465775263),(217,255042247670922660952567758873),(222,55314924062969931588952214),(223,56826191963905616159858828),(224,6678505075586893078685),(225,13489864806),(226,170160459355746392675480257242075184529430),(230,68010047270111171421732997),(231,9334773143214553104408),(232,7379512865133846511646),(233,981897982156128310),(234,123705527353372),(235,123156644495432),(237,104465954168995),(240,5679701156506076741578785690951700),(243,12618036865563303231561),(245,35666558697446783173468180),(249,1783483730783207455),(251,16779108542),(254,8117283551094752051340),(255,10957820880733260390441),(262,84628054139606348930883592),(273,860291444757594268),(274,126039851738173835412054036),(275,99135164227209869526376455),(277,26599578080260235085398036),(285,76472823056228566133055584),(286,8523220018653901873302),(287,76167972019532010070442038),(288,15237542090120171921478),(289,16980099247),(290,101167217795220),(300,1387164214124494893),(301,9335178518313542369437),(302,10773132750418941878276),(303,101167352012950),(304,87421375741976),(310,1387155418165714973),(311,810742502202318980),(312,1026915284316102788),(315,2150190453584585897409895756611588),(316,8302025742198798286993),(321,262460819745340580137078677510),(322,9335065932723455115348),(323,10847144912193109417990),(325,123158792028256),(330,1035927981531660455),(331,1035923583082487942),(332,1035927981128999046),(333,455616947075850039990990995590),(335,1139532216055480440),(336,84930839253571485158678550),(342,1013375892694949911),(346,860289795288826018),(347,129661020810351418251296841),(349,8264573720276410548248),(351,1819512527667970077),(352,123709890470008),(353,1333088032240345093),(354,1769972931565568044),(357,7859020122464376094840),(358,103915929854108),(359,68006504963760483094421557),(361,12618969110686168703007),(362,102266259734690),(365,7261835529744121302002566739337220),(368,4422080338314117699579800034803847),(369,1139514621251829917),(370,11363649242107862130708),(371,11363757363134139375652),(373,130870204740245898366582796),(378,109957136179225),(381,1031444175731146949),(385,564567156877952006079993413780),(386,10551758312384275669014),(389,851279847053607069),(391,105015844151461),(392,26599578093771033967509511),(394,105015642783906),(395,1035925232349929606),(400,137451705589927),(402,1139514621721690274),(405,10367601642015257993238),(406,15101165688),(408,9334903782793958301858),(417,1013430876934242449),(421,10330573038178409824273),(424,626464460704714011062895452322),(431,6789226077374270161046),(432,6789226075725002719382),(433,1387141674136010772),(436,93091568025196665124528169),(438,689132664657707060),(443,1139523417948831901),(449,15101165703),(450,32644797613767974375989252),(451,9335178503470605254818),(452,1396149973036613654),(456,819741999438700567),(457,8117526774615312507028),(458,123159665287326),(473,564566552341255224669725327508),(474,2352987321590326626473949096230932),(475,11363716812595618291748),(476,64382089111547529435299997),(477,9335178522162974015650),(478,1139541559890772130),(479,1022576255735541137062188507191),(480,13691510904),(481,124826092160020613624643610),(486,8265100695865148883040),(490,6247536819443259610207338254229557),(491,9297875169613139968124),(492,1139534415078359193),(501,6678424000340991131676),(502,31133566511758590756855830),(504,15100477470),(508,1139514621855809693),(510,138551150149807),(511,1130504673687732372),(513,93095700582294770130788402),(515,8458391268881404306796558732927017),(520,123703111704631),(521,990910679573102613),(523,69292256807205571728195901653097193508),(524,102265185853586),(530,9335011821349950382133),(532,1135026966690889852),(533,959367338091946117),(535,1031424932129742981),(536,11363649245956488470569),(537,262474421489161483201370275844),(538,32039670540121858879045636),(539,9297992278594801811480),(540,887298196832829572),(541,4381493223491685054086858595696774),(542,950348591616016516),(543,15436906723),(548,9335178518309917663285),(552,1693419986250817589),(553,981897982156111924),(554,11953940565911115702276),(557,9297920205609078169724),(558,990909029500002437),(561,344403975172673050876931275509443395493929),(562,1026937276964864197),(563,1067478469435760772),(564,1026937276696404100),(566,55617266207344130883035289),(572,824258248752439446),(573,12027736550504854511622),(577,13691191326),(578,1035941177416278150),(579,1035945575865442438),(581,13134604257418516668452),(587,15237406969483745345558),(594,1652879341253935148),(595,107599010154193512626364484),(596,92914571714612),(598,13489864804),(599,1013423179547475992),(600,139102516404344),(602,923326993851793540),(604,11363739317949035880468),(605,932334193106534532),(607,4575283464424686755886),(608,986377388634980484),(610,119860593524899),(613,103367511418528140332621849),(616,6936804533563708219540),(617,6752323575429251383431),(619,13208364209366677250121),(635,139100503318648),(640,16980238526),(647,11437445230550093045801),(648,262472305868950137102397882384),(649,217901628124150118095859662856),(654,21761550277852453192908804),(668,12618036865012607426579),(675,35062058772539289297477652),(677,1697890048424574996),(680,12544200349672429617172),(684,13208364209366475923529),(687,972894631594926228),(691,1029997246141254172064145137702),(693,1540279456911376406),(696,1860035030454681622),(704,102763306808175503287689289),(713,1008923978503233625),(718,1139534415213011140),(722,1139528917520589001),(724,7859141737249454194841),(731,13691510880),(732,1139541013356273826),(735,1139511323186667673),(737,2793757),(738,10671292512),(741,4464634531225322856468),(743,57732960210173972947640468),(744,13134604254669603110948),(745,139100838879352),(750,1013430876934611104),(751,20771540411556473721190558071649386516),(753,123708884222072),(759,33249260510082634305028118),(769,35666521794923948306251796),(771,250093509865237181970151407636),(790,981901280825409620),(793,55617081717386495296479365),(797,3166850113202627106908418604445470220431294481),(798,9335115471767049879709),(799,1135037413527748780),(801,139102516584605),(806,102762421305909871135760404),(810,711634717660880919),(811,981897982156275784),(820,15503130696),(823,1139511322784137378),(825,487303957633052553771136813886989861437444),(826,138553498476640),(830,57728421734604559184298004),(831,107598678045237394344058916),(832,10330573038178409807889),(833,119989023840511190087385094),(836,1639378441399271468),(843,215420307399717207800136597535),(844,8301958157414907936913),(847,201218077605934),(853,11474406295234796896294),(859,11363649245956354228265),(861,1396180210076278806),(868,684626310412361752),(906,36574359871293684103659540),(911,1013430875927584921),(912,1139531663682060445),(926,1751936540138848260),(927,3481897),(928,1769950938648330244),(929,1787965337157812228),(930,1126026365982359730),(931,1751958533056086060),(932,1823994134176776196),(934,1842008532686258180),(935,7748447747163028619411),(936,15385039469420347007053),(937,292184982358223631853770055702),(938,3514653),(939,3547445),(943,102266461036706),(946,84628054391823321830498329),(947,3318031),(951,13208400238163494363143),(953,1396163716932083743),(955,9297848145814540156980),(959,3514649),(960,3547417),(962,3416349),(963,19275672131039408277628379748389519372),(964,127008626180168),(965,3547421),(966,3383583),(969,3514655),(970,3547423),(972,1008927826928844958),(973,9335061427474694389918),(974,16980345005),(979,981897982155915292),(982,1337603178216423456),(983,217891955536866472356229595144),(985,3547433),(987,128452353101016640017170444),(988,1783483730447679532),(989,1819512527466643500),(990,3088693),(993,14499618272979467206722),(995,1176501089039917271056484411686916),(997,15436013655),(1002,2531609),(1003,18740564052032768300023828),(1006,31133566511758590756855849),(1007,99135164164157825475747865),(1011,3547447),(1012,6678405983748827086872),(1015,9335061407130708607006),(1017,1035941177416278159),(1022,3547457),(1025,3252549),(1033,3449161),(1034,3481929),(1035,3514697),(1037,824258248953725061),(1039,14610298737421724516418),(1046,37782732284096247601995805),(1047,8302007727800893153481),(1049,3514709),(1055,8302025743848334500000),(1057,101717040627753),(1060,1026940575633997924),(1067,954843394345042004),(1069,1134987379439861884),(1070,963850593599782998),(1073,1126024165750956215),(1074,3481957),(1079,3481959),(1081,2941237),(1087,30528992813381748808515604),(1088,684627416702812184),(1091,1008886589873487968),(1094,657604719426961424),(1095,1139531116745236680),(1100,16980082861),(1104,9335065929974742794388),(1106,3209981195945246973981),(1107,13134568224770857803817),(1113,1013430876934627488),(1114,138548934582325),(1117,65289853472986468395065491),(1118,419247152002633912475140212974032112369668),(1128,1013430876733251744),(1134,68915560935102388437680265),(1145,119860593524856),(1150,7268841412844082880644),(1166,711649014467035166),(1177,16980435134),(1182,824242854582845560),(1183,126459139653673),(1184,1396163716932059167),(1187,1288059732078305294),(1189,31133566489239492302766102),(1193,4353679326864830840857),(1195,7564052382712339865754),(1197,855786745887121574),(1198,123314344747336099095494722),(1201,13134545706772720951337),(1203,14942159953224739758086),(1207,86871083065377),(1208,86871619936289),(1219,15089819494550180372486),(1220,1010191111911895880212456988738),(1222,689132662241525788),(1232,484581366350121286672230124211884259655716),(1234,14362787959),(1239,1000352269719145432245032263712),(1246,1693419988264353845),(1247,7859141737249454235781),(1250,846844682976048207787620491286),(1252,15237406969484215246873),(1255,138553766912117),(1257,80273342496888),(1258,138553565610014),(1259,7859263343234412232836),(1260,125356406153333),(1288,17613609726801645310645872814238875652),(1298,11363649242107258052628),(1302,828761848849604741),(1303,855785096552554646),(1305,3416421),(1306,26599578080260235085398024),(1307,11363577188362450542617),(1308,3383639),(1310,3383607),(1312,7221082576900328431832662411092066),(1313,954829098210500633),(1318,1540279456911220758),(1319,9335115471769868869780),(1320,11437373172956055117855),(1321,16980476124),(1322,841837009925958029095454613524),(1323,1387154318519672857),(1325,13208400242012121243718),(1326,977365239832674376),(1327,977347095474798616),(1328,977365239832772680),(1330,8117540287063797440665),(1332,19275672069133640936976286897315938316),(1333,2793793),(1334,16980418780),(1335,16980345020),(1336,240188176162233723927073652758),(1339,833250051756556328),(1340,139102986346669),(1341,977365238222061640),(1342,977365238222078024),(1343,64987179143083960426365063),(1346,828762947891486870),(1347,5608368697541545656344),(1348,828762948696793238),(1349,3416405),(1350,139104060448981),(1351,8006598580850152505374),(1352,16980476092),(1355,8117540287063462060180),(1356,1013430875927609497),(1359,959370087072440467),(1361,990910129817165977),(1362,846777897163571333),(1367,3416373),(1370,139102986543292),(1371,139101979771037),(1372,10367606130769331109908),(1382,128150748948012475185659933),(1383,217903139613466041255649902612),(1388,3383655),(1390,139103322153148),(1392,101166009729078),(1393,7969952819276588228756),(1394,15827837887833084313622),(1397,11363716812595618291732),(1402,11363716799950899028004),(1404,828762948898160788),(1408,3514711),(1409,7221082577807133477008076549431394),(1410,10920927384338698674214),(1412,1139534965237235890),(1413,102762273731957281459183645),(1414,1071986467646464175),(1415,1400667868462891030),(1416,138000387637410),(1417,217903744076384856869003640854),(1418,102762421323925919114084425),(1422,100617461948569),(1423,846777897297813668),(1424,1950085029682266120),(1425,828761849185280148),(1426,15975263202941212065817),(1428,56829324605287432133439569433671172183),(1431,1396163716931960863),(1432,16980492478),(1433,103367511405016790554009622),(1434,103367511535621730644574230),(1435,10920927384338228887560),(1436,62870636653085369849487502),(1437,7674624745369370738828),(1438,1126024165952250003),(1439,569509848836932697064733999257),(1440,53199193175658590463164552),(1441,1135011022027194523),(1443,299617157098781626345097314312),(1444,3991994021428528500286366058657115210604756996),(1446,113260906135695),(1448,963859941059395735),(1450,68010047252095123510665352),(1452,963857191877664901),(1453,69823804902881143901438114),(1455,292188911514715843286486138900),(1457,4624934140076169162931527503552660),(1458,2941269),(1459,896317493198864519),(1461,1391678813230760024),(1462,7969822193993922060423),(1463,65288783476258500376731781),(1466,703177750965524787600768081940),(1468,65289410679057909577621637),(1471,262463237744567271133242507268),(1473,8523251547150365376687),(1475,13134969053386245947428),(1476,139105000005820),(1477,68010010282024888819695752),(1479,7969952822025031950489),(1480,1071983718196297894),(1482,8523224525002509566087),(1483,1135011021691650204),(1487,13208413748962578186278),(1488,13208332683068834390054),(1491,12618104419007823683606),(1495,7969952822021810364549),(1497,13134536697924198768681),(1498,9297978755151536250903),(1502,125355601207437),(1503,1130522268155822230),(1504,13208332683068297371689),(1505,954862087519248519),(1508,102762974748767778006278212),(1512,118211326083192),(1513,1139528916916486264),(1517,8117540287063797440669),(1518,8412530502476195242009),(1519,1139527817539059832),(1520,1139528917520195737),(1523,255046176679795867854066466838),(1525,4624934147632914851794182187778205),(1528,37480722203628425615786028),(1533,65288783476248604302254213),(1537,299617157098781617547930419220),(1538,299617157098781617547930419208),(1539,13134604257418516668484),(1544,31133566493744191441780758),(1545,84628054328766330044620820),(1546,8523251546600273993878),(1550,16980025517),(1551,1139532215585316984),(1553,102762974726249779869425732),(1554,1819512527466668073),(1555,981902380337037398),(1556,7969961829224622252167),(1557,13208364209366676987945),(1559,119860794826872),(1560,68916741670855888258367620),(1561,65289927187903518518485139),(1562,139103389237426),(1570,13208332681418425950249),(1571,7969952822025031950483),(1572,16980287693),(1575,950362887616233620),(1576,68916557090809215412502669),(1577,102763306749625409193877529),(1579,11437512780695877181465),(1580,36573806527533111514046489),(1582,93696104915636158038458375),(1583,13208400238163494838351),(1584,215511728767022),(1585,139104999809221),(1587,1396146123605008406),(1588,981886983952621719),(1589,126458200121478),(1592,9335065929974743072916),(1594,129661574212671980068962324),(1597,65288783485265699161669767),(1598,564565040003244952883033219204),(1600,63778253305456582278062212),(1602,123156577591336),(1603,7969822190145161560199),(1604,855785096552554662),(1606,68915560935102388437680260),(1607,972895731307823254),(1609,13208620914545437368393),(1610,7261573110939566468578862659461193),(1611,130857722839121),(1612,12618036865563303157782),(1613,69520245219352135872135336),(1614,37480722203628425615786021),(1619,255046176716743414041964478484),(1620,1139540463198052540),(1622,102762421346446116274118676),(1623,1022438075987951764),(1624,990910679573217413),(1625,107598678045244541303857188),(1627,12544222866020157857817),(1629,10330573045875393896456),(1630,8302025742199402438809),(1631,707149264137011320),(1633,16980418748),(1636,8301827550826086908040),(1637,1008926177124515936),(1638,262470492037476332790507159556),(1640,7563957791726800871560),(1641,93091568137790504300855325),(1642,9335065929974743187652),(1645,139104999932109),(1647,16979976351),(1648,2924853),(1650,8302007727800557535380),(1651,990910679572709523),(1652,292172589650920817312087097366),(1657,11363757332347545362452),(1658,11363716796102272589844),(1661,828762947891413139),(1662,16980222140),(1665,1333088032106094600),(1666,116554205831193),(1667,950360688592978068),(1669,824258249356419222),(1670,12618104419007823290390),(1675,1387155418031472669),(1679,13134536681430517702697),(1680,107598198429891477224464425),(1681,10920927384338698674184),(1682,13872496543863466024985),(1684,7969822190145161552008),(1686,93695551328666361425813529),(1689,65289853400915678338285701),(1692,855784546662424726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749057 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea226c6711301 0x2cbc0c185670f0a 0x1884497815b0812 0x1ae4193833b1192) (w 0xa7c393849909de 0x287c2bd8a65171e 0x13dc4d88643121a 0x259419286a905fe)) (q (w 0xccc06f88c88307 0x158c21680bb093a 0x28f439387f508ba 0x100418c8b2f0d72) (w 0x188c1ca8503125e 0x14fc66f8b31185e 0x159419286a90306 0x9ec4b28c1d0c86))) (q (q (w 0x284c31c84f71362 0x129205dc57b0cd6 0xc1c34f81b7065e 0x1fd461581f5085a) (w 0x1f9451e886f0f26 0x24bc0ad8b2f0fc6 0x1a9c59884010c42 0x287c05d8bdf09de)) (q (w 0x19ac5098643121a 0x2ee27b89b104f6 0x11dc0da80bf0a39 0xaa432d81f504ae) (w 0x1cfc4378793054a 0x56c59787e30fca 0xf845ef8621125e 0xe41e88423084e)))) (q (q (q (w 0x2694321890d143e 0x13dc4d8827b0aca 0xe405d8a130c72 0x2ee4f2866b11d6) (w 0x113405d86691435 0x23ac4cd89e506da 0x189c2c486250092 0x109431485850b0e)) (q (w 0x60e13d84968177 0x7ac3bd8aaf14ad 0x284a0f5c1050eca 0x944c0866b05b6) (w 0x27941b383650ce2 0x15ac2b684710d7e 0x2abc39f886f1602 0x25043f087e30fca))) (q (q (w 0xd1c387844902b6 0x1f2c50d8c490906 0x13ec35c40258176 0xc5419e8691054b) (w 0x223c479879b0d4e 0x31241e089650ce2 0x1e6c2f5846285b7 0xa92183cc490782)) (q (w 0x1a44177829f0d4e 0x259438783150776 0x260418382a58ba6 0x174c1fc82cd05b6) (w 0x18942b280251362 0x1c3c224896506ba 0x9543338980804b 0x1afc32f83651426))))) (q (q (q (q (w 0x1f945578b010ada 0xd1c528815b0fc2 0x24cc20084490e02 0x312438783c1125e) (w 0xc1e20d82a485b7 0x24cc16d83959362 0x12e2012c0bb004a 0x18aa16dc18b0faa)) (q (w 0xf062e68727192e 0xd9a012c73b0049 0x28e42b68a4d0d7e 0x62c3bd8779155e) (w 0x60e0ad818286cf 0xfec1e3c3c71869 0x14fc536879d087e 0x2c3c4a044238bd6))) (q (q (w 0xb52212c34702b6 0x29b43ce843f078e 0xa943cd85eb0a7e 0x10944d883f9059a) (w 0xd742b28a1b08e2 0x100a152c92f12ca 0x1f8432f8667155e 0x1004497834714a2)) (q (w 0x112449983951266 0x34419a43958e1e 0x32ec12c87c9128e 0x1f4c3a08793085a) (w 0x11dc3f287f50ef2 0x109452883851392 0x284c34283470812 0x29b452989b105fe)))) (q (q (q (w 0x243430083f90e42 0xd9c0f580fb0212 0x1f2c1528a5f0296 0x274402483951436) (w 0x24bc387844912ca 0x2fc23987c681a3 0xc1408782590d6e 0x151c557879314be)) (q (w 0x7ac45281b5036e 0x243437987e10fca 0x10242128a5119d2 0x1804509834702b6) (w 0x1cb45c489a51362 0x24bc10980d10ba6 0x274431280490aca 0x12c43878449143e))) (q (q (w 0x9605d80250e76 0x224c3f38a391389 0x34637c8703113a 0x1d9c61240fb8dca) (w 0x6dc27c8047018a 0xccc0fa81f90ad6 0x1f9421687931602 0x9ec0c18b2f0fea)) (q (w 0xb4a023c40902b6 0x36a062ca3d1472 0x15840d181a5006a 0x299206dc53f111e) (w 0x2d6c01586db0346 0x2992084c4fd09f6 0x23cc29f80db0b66 0x312432189650212)))))) (q (q (q (q (q (w 0xc8c18e8319183a 0x37a06dc1311266 0x119c01881098d66 0x29942b085b3006a) (w 0xcc08440358262 0x1b7c63e85a911ba 0x190c09880db006a 0xc8c18c865f183a)) (q (w 0x279201aca531266 0x63c015807b0a56 0x232401a88eb046e 0xc8c21683c10666) (w 0x11c50d89330632 0xfbc19282ff0d52 0x259450f862507a2 0x3124321890d0416))) (q (q (w 0x1fd4204815b183a 0x260406288510ef2 0xd649784f71362 0x11c34f83e10949) (w 0x7d40fc81b70626 0x1f9443787931856 0x56c13d8b2f0fc6 0xc7421040478812)) (q (w 0x36e36e83550cba 0x143446486b501bd 0x9c4332802f13ca 0xbe282837d177a) (w 0x3dc1b681e111d5 0x140c27e80db005e 0x18ac0238a1b1266 0x13bc35385cd1426)))) (q (q (q (w 0x2f7c5488a6f1712 0x3143bc8851006a 0x287c31280491302 0x190c486892f0416) (w 0x13dc4d88c1d0e1e 0x16cc233402f9336 0x4c453289bf0ac2 0x16ea01ac29d14ee)) (q (w 0xc92023c55d0ce2 0x3164b2899b0486 0x14bc2388a5d14c9 0x119a06dc56d0ad6) (w 0xd42d9836f0c66 0xa7453b8a650ac2 0x112c66640358262 0x19c432489e5088a))) (q (q (w 0x23cc126803f09de 0x14fc2d489bf13a6 0x6e401a86df0a82 0x1e5451981f5036a) (w 0x1a1406d88411072 0x287c4e8804914a6 0x26946248643121a 0x13dc4d8815b0aca)) (q (w 0x29dc4b283ef0ebe 0x19b45098639053a 0x32644f240359336 0xd4442885151472) (w 0x2434105829f0782 0x25941f7875f0c86 0x232403b89e481b7 0x13ec015867100ef))))) (q (q (q (q (w 0x3dc023853f11e6 0x27243bc8159031e 0x36c01a88eb046e 0x190c486820b0aca) (w 0x10240ad8c1d1892 0xfbc3af84f71362 0x314191831d0d52 0xc94312892f005e)) (q (w 0x286a015c9651336 0xbc01580358cce 0x11c42868a708057 0x19c417089e51192) (w 0x13ec1ab89d3010e 0xdfc1bc833904ca 0x82c53b813109a2 0x30746248643121a))) (q (q (w 0xa7427b89b102b6 0x29bc2e68bdf097a 0x220c34f40c59336 0xc442f7827f12ce) (w 0x19c44f284711822 0x1de40ac863913a2 0x82c06288eb1392 0x10240ad8643121a)) (q (w 0x2f7c27784f71362 0x1c3c5c48a131336 0x2ec017802b006a 0x9639d8025125e) (w 0x96012873b0961 0x92c262853f0dc1 0x108c3cd402b8492 0xbbc35c402f9266)))) (q (q (q (w 0x96c01740358d22 0x2cc42f586a90e5a 0xd2017c70f0f36 0x3a44a940bb89f6) (w 0x1b1c55c40c5869e 0xeea06dc3670316 0xb92074c70f083e 0x21a43d987570586)) (q (w 0x1bcc12a83850916 0x1aaa084c27b068e 0x566589838f0d9a 0x5620c1c4011391) (w 0x158a0acc1b30da2 0x5c09d41b389ca 0x158422088a683c3 0x27720f5c6d70d0a))) (q (q (w 0x1b3c025420b8b16 0x17cc20386b70dae 0x1cb2025c2551466 0x12c1e88ca903d6) (w 0x28cc2f9822501ee 0x78600681e08097 0x227444a87570095 0x7ae67083628097)) (q (w 0x2564469804b1a49 0x16dc18a802e844b 0x2492017cc4912aa 0x24cc51e80e91282) (w 0x4241b28a030fa6 0x1a1401789a7068e 0x25542b2879d14a6 0xef2084c99104aa))))))) (q (q (q (q (q (q (w 0x249205dc6a70176 0x28f4121c9410c42 0x9261a383650fa6 0x17ac66580bb134e) (w 0x1ba44aa83d10212 0x944c882551892 0x269c1ee82488213 0x17ac01789051996)) (q (w 0x2a4439686910c02 0x159450082550212 0x1c3c4c886e912ee 0x2292084c0251892) (w 0x188435c8925064e 0x2ec4d386a709f6 0x18042f589051996 0x4243458a6d1712))) (q (q (w 0x2554504870f1892 0x1c0a084c0251322 0x10f40258cd50af6 0x4c00680170872) (w 0x182c309884901b2 0x12e4ec86f90d1e 0xfec112822f07b1 0x1a4402582d1126a)) (q (w 0x4244ec86f9151a 0x12c62480e68097 0xfe44d8404b8212 0x39e624832c81b3) (w 0x32ea025c1090096 0x279417a822580f6 0x17cc0258a6e8493 0x4242f98a6d0212)))) (q (q (q (w 0x25040858a028097 0x28cc32286cf0c72 0x1c0c44e88950fce 0x29942b0857b0882) (w 0x1b9437c89550262 0x158424d85ba8213 0x54460180f70aba 0x424470858f042a)) (q (w 0x1be432189050aca 0xef44d38a090dca 0x1a144aa8c1d0d52 0x4c4581410994a6) (w 0x15ec2b388e11466 0x34431c827b18b2 0x24945ad815b1406 0x332c27e8401063a))) (q (q (w 0x1b6c29f8b3119be 0x1b9452986850212 0x269c1f78a091892 0x307419286a9077a) (w 0x9ec5d0410992aa 0x10040ad80fa8217 0x280c0c68933124a 0x1c0c4498ad90216)) (q (w 0x1b9437c89550b16 0x9ec20486968217 0x18845018219124a 0xc9c19d8665118a) (w 0x42c4ee85150d72 0x4242f587271996 0xc9435483bd134e 0x190c482895507a2))))) (q (q (q (q (w 0x4265048c1d1892 0x11041268c4f171d 0x159c51986450c8e 0xa2c098863904f6) (w 0x1884492815b01a2 0x12453d8b310802 0x277454886850dca 0x1a9c1de89a70216)) (q (w 0x25dc5008955183a 0x312453785eb1996 0x2cc40c188928217 0x42c470858f0e06) (w 0x332c35383bd134e 0x30740848a6f0bd6 0x1be44bb89551892 0x12c5048a010dca))) (q (q (w 0x146c4624109804a 0x10b419383330d72 0x10245978a3d0fea 0x9ec31089250412) (w 0x197c05d8a03134e 0xf441928ccb0d52 0x31245368a910bd6 0x25dc48281090d16)) (q (w 0x12c321802512aa 0x2284309802a8213 0x31c452786d709ca 0x17cc09885b1197a) (w 0x42c624815c8217 0x46a085c1090096 0x182c181415d8cde 0x91430988a10b5e)))) (q (q (q (w 0x300a0c1cc490be6 0x1e9c42482150dca 0x312432186130c16 0x6041d7818301ee) (w 0x184c015815c8307 0x312438785f314f2 0x60c30b839082bb 0x42c2c786f902ba)) (q (w 0x424073804b0212 0x12c2f98a6c8097 0x14fc520404b8212 0x18845018ccb0c72) (w 0xf5449280e91266 0x1f9c3ab8a331282 0x2554381889d112a 0x1a1462486e50df2))) (q (q (w 0x75a073c34714a6 0x269c07380e98b16 0x28042b28991005e 0x3a407d40e78f3a) (w 0x1fbc4d3815b0812 0x280407380fb8476 0x1f9c1a3824281cf 0x2ec44c4109913a)) (q (w 0x1c0a05dc955005e 0x2ec4d3810901d2 0x1b9437c85651322 0x39c2f58ccb01f6) (w 0x2492073cc491402 0x241462b872119be 0x1c5444e81050fce 0x280437289550e06)))))) (q (q (q (q (q (w 0x1cb41e88a0911c2 0x269c4c883470e1e 0x15b2017c79d005e 0x3dc51c80470a5e) (w 0x15943818c031126 0x269c0a8858f0df2 0x24143548215077a 0x1e7401786430236)) (q (w 0x1b9437c89550aca 0x2824470858f1402 0x269c0a882da805f 0x264405d83dd020a) (w 0x11e10a858f0aca 0xd344d082d90f75 0x315c265842d0d9e 0x188415f89250812))) (q (q (w 0x85450289c105fe 0xacc1be40bb89de 0xc9407f838706aa 0x63c02189670176) (w 0x1f9c3c08a331472 0x225444980f70ffa 0x27043818c03113a 0x163c38786e50df2)) (q (w 0xef44d38151042a 0x11c3538955183a 0x18042f589051996 0x312407388e1005e) (w 0x94504804b1402 0x17ac2fe8cca804b 0x12c3368024805f 0x163c2c588de804b)))) (q (q (q (w 0x293c34783028087 0x2dac25c4047911e 0x2b741e8804701ee 0x2ee4ec85f30b62) (w 0x2ec073cc49095d 0x2aa05dc6710df2 0x312432b40e99892 0x15ec2c58671111e)) (q (w 0x74a05dc0e90176 0x64c624879d01e6 0x16c41ec888f008e 0x2ec07386710be6) (w 0xc0c07b8714808f 0x163c37c83470c16 0x312453780ab07a2 0xb6c22940ab8be6))) (q (q (w 0x228430583d101ee 0x80c2f98c4914de 0x54405585af11a2 0x4ea055c58f0be6) (w 0x34181801707f2 0x3124537860b03a6 0x2ee02381810be6 0x228430581df03c1)) (q (w 0x39e2f98c4914de 0x2342074c14b01b5 0x2ac05d85af01ce 0x11e2f980470302) (w 0x11c3878c490055 0x24742e588808057 0x5c09886e501ee 0x212400683030026))))) (q (q (q (q (w 0x17cc62486170c16 0x1a02015c02b0ce2 0x184c0154047820a 0xac62485e28057) (w 0x94309804b004a 0x562012c04b0cda 0x9ec238802b82a2 0x27243bc8cba8097)) (q (w 0x2292055c58d00f6 0x131421e40bb8666 0x27ac39d89f281cf 0x12a079c049004a) (w 0x18b2025c58d0e02 0xa14394868f0c16 0x124012870f0c26 0x15c4449402581e6))) (q (q (w 0x161c10540f382a2 0x3fe03c8d0281f7 0x1282084c33b05a9 0x31440f6410b812a) (w 0x7444c5411b97d6 0x19dc26b8a1682b3 0x1f0c1868c6082bb 0x5760ae84d71742)) (q (w 0x124c247802308a9 0x3ce23880f28307 0x320c6c1770745 0x19ca0e8c5150a3e) (w 0x6320e9c4710a72 0xe94644418d8526 0x2b640e941d7851e 0x22944d841d39472)))) (q (q (q (w 0xcdc5a082b883bf 0x2c056826508da 0x7861d58093045a 0x111c43f86d10c0d) (w 0x2bac2a9420b84aa 0x1654086818a8477 0x92e13a8a108487 0x15a212dc1710745)) (q (w 0x1c0a13acc5f0d9a 0xa1637483dd0a96 0x1bb422384a71629 0x87410788b08517) (w 0xa9603083a28527 0x1ec59b83010555 0x34144f242b384aa 0x301a15fc5490b36))) (q (q (w 0x1d410642c3888e 0x309c024862c841b 0xb4e5df872885a3 0x7e0c7801f0315) (w 0x1c0414084770055 0x14ac19f80e485b7 0x32e28180ca85c3 0x167c52142018402)) (q (w 0xbfe2f8855a85cb 0x157a181c3e706d1 0x8c21a43058dbe 0x6442a885530082) (w 0x1eb415543118316 0x5f2189c33300f2 0x1b34326431981de 0x944c7431d8416)))))))) (q (q (q (q (q (q (q (w 0x9439b8968866f 0x25521b3c95106a3 0xd9c1b4c6110e76 0xd461a8896486cf) (w 0x317c1b6c46f091d 0xd441b4885c86df 0x54008800b12ca 0x4608086828017)) (q (w 0xc7200ac5f1107d 0x158a18ec599021a 0x168c2ad43518bea 0xd462d8835086d3) (w 0x27fa1c2c025144d 0x1cec4fb43878e6e 0xe460b684d2871f 0x153a1cac13106f1))) (q (q (w 0x1bc45458a330cfe 0x1ac37e81d2875f 0xec01b406b80e2 0x17fc2f6800c806f) (w 0x1c62f885dc8077 0x74e07780f103c5 0x311a0e4c5c90391 0x2d0c0f643bb8a82)) (q (w 0x132422a41e583ca 0x154c2208004877b 0xd42002c6f50aaa 0xc44eb43518256) (w 0xd4464381b10aba 0x2672018c22f0bea 0xcde4cd83370e6e 0x33921e0c1670af1)))) (q (q (q (w 0x17e405b43c788be 0x8cc1a140b7896e 0x4ee003813a8687 0x31721eac34d0495) (w 0x318c25043e18ede 0x24464043e78aea 0x1254022847a87df 0x12042bc4045891e)) (q (w 0xd6c0ba839e87f3 0x100e0978bae87f7 0x266a09dc00f0275 0x2bac58540fd81fa) (w 0x2a2c42c87570226 0x49c05b440790a6 0x9d220fc22f0012 0x59442b427589e2))) (q (q (w 0xbbc15a442182da 0x194c0ae42b5878a 0x118405784ec82bb 0x8c42fa8278815f) (w 0xf1639d888684f3 0x24ba211c5431611 0x16844ed442580aa 0x109e17a89fd0086)) (q (w 0x2e52224c20f11dd 0x2c8c1b0444b82da 0x844492444d86a6 0x1244fe4453918a) (w 0x37c11c445593e6 0x156c2ff813a8473 0x23ca22ec6df060a 0x802231c5e50be2))))) (q (q (q (q (w 0x17cc01742018646 0xc8e0c08426805f 0xf02213c5af105d 0x1bdc38143c18a8a) (w 0xb0e37882c288cf 0xc0a240c6f11965 0x2405b43038dde 0x2de37e82748013)) (q (w 0x113213ac447075d 0x1bf40154245848a 0xebe37f83e08057 0x1aa08dc1370235) (w 0x1b5c1f3406b80f6 0xf9e103863a87c3 0x39406e831b0199 0xed60a883b48637))) (q (q (w 0xc52226c31512b5 0xb1c5cb448386ce 0x126634984ec892f 0xb64323449b8172) (w 0x59c0b78886893b 0x48e0918ce6894b 0xe8a253c3d1156d 0x9448744af82f6)) (q (w 0x124c1de84908963 0x27d400089fe877b 0x130e2d885ab096f 0x1316298857f0c99) (w 0x31d2055c4090155 0x28c3db44cb8d9a 0x134630889fe899b 0x134e3bc8a3903cd)))) (q (q (q (w 0x82c41a86cf1649 0x16640868255063a 0x2b3c3678606863b 0x13d62fa813489af) (w 0x216c000816f13fd 0x130c69481b10eee 0xc0422284be89ef 0x2854216864b0c8e)) (q (w 0x19b41e8824d13ce 0x27d41ca85a90ce2 0x41a286cf069a 0x27fc1c683890d76) (w 0x8fc0b786fb0812 0x22743f387fd10b6 0xc060a088951466 0x16a41dd824d170d))) (q (q (w 0x250400086cf13ea 0x26cc50a89cf13fe 0x5941ab809d02ce 0x80c11489310602) (w 0x28cc44e87e709ee 0x276261899d112a 0x116c45d8c33096d 0x59e2618097032e)) (q (w 0x289a180c00109a1 0x59411f43bb8002 0x279a11fc9b31036 0x274381858b0ce2) (w 0x273c39d8a0b02ce 0x1be41d5835d0cda 0x8fc1c0817f144e 0x1d7c14d409d8aca)))))) (q (q (q (q (q (w 0x26fc1bf8355092e 0xf5c0b4808f04ca 0x25a411f8381013a 0x2761d583bb13ea) (w 0x2c8c1e4849705a9 0x15041ab874f153e 0x6b4261807c82cf 0x289c4b4816708b6)) (q (w 0xeec4fa83ab013a 0x59e3328486813b 0x5fe20186df16dd 0x8fe29f85e51979) (w 0x24c45da840901a1 0x6041d384370c2e 0x279c2c583c7139e 0x16c4098856308ae))) (q (q (w 0x289c2f88aa313fe 0xc404e8c8c81a3 0x158c4ff846101a2 0x17c418283c71546) (w 0x2762d8813112d2 0x8fc04e86130851 0x1cec513409d9416 0xc0403e409d813a)) (q (w 0x1f6513809d13ea 0x154c29985350181 0x16b4044409d8aa2 0xd4c1cf408982de) (w 0x3463668b148183 0x28f451c8b330719 0x11842b1429b8e02 0x42619f81088603)))) (q (q (q (w 0xc1623f80950875 0xd5e25984bd0c09 0xf2616a8b1110c5 0x3820afc12702bd) (w 0x52c2b543d78166 0xcdc30880fc8807 0xcde27f87f281fb 0x309a21bc613184d)) (q (w 0x184c305870f19b6 0x179c2fb84368877 0xe1e1c783870876 0xb521c7c3a70489) (w 0x18745e843cb8796 0xc062f88300886f 0x3f20b7c16f07f1 0x65c0bf43f987fe))) (q (q (w 0xd3c1ea417f8336 0xd4c1d385a8832f 0x27fc1dd89f4869f 0xffe2f88a9687ab) (w 0x128221dc5b50262 0x18fa030c06100a6 0x21cc52d444589d2 0x1be437b89f888b7)) (q (w 0x2440b381cc88c3 0x59e25980070b6a 0x73648180011201 0x27ba1ffc5af07fd) (w 0x23b2243c9f90002 0x944fb449780fa 0x9545578416896f 0x1f7c0768988882f))))) (q (q (q (q (w 0x106c5c140ed844e 0xade15b87da844f 0x17642c880d10901 0x1f6c41987d910ca) (w 0x12fe01288ec81a3 0x135a261cbdd01f9 0x78a105c20b0d9a 0x132c5d941c98392)) (q (w 0x2b341b188650fb6 0x178412a83e90226 0x134618581ec8997 0x82e22382550415) (w 0x10f226bc2f90c7d 0x20e0d4815f0106 0xc1c681970711 0x34073415f8702))) (q (q (w 0x65e51e815e81cf 0x48a073c01301cd 0x29541dd41238bea 0x2a9407e438d8092) (w 0x157c1c985ba89d3 0x13de09b80fc8727 0xf0a27ec61112e9 0x9427e43c3836e)) (q (w 0x32144c087371306 0x1aa4586873289fb 0x1ccc01a822289ff 0x13f44c040358e1e) (w 0x4a609480fc8447 0xc0209bc13709a1 0x3f2180c5b1025e 0x9a407e43f387e6)))) (q (q (q (w 0x98e13180fc84d3 0x3f21bdc37b01f9 0x28bc07e44d1945a 0xde61bc80fc89fb) (w 0x3f2098c13101f9 0xdfc07e437d86fa 0x6fe0df80fc86ff 0x4fa099c13301f9)) (q (w 0x48407e413f86ba 0x47608e80fc8243 0x3f2092c12501f9 0xdc407e412d825a) (w 0x4e609c80fc86e3 0x3f21b9c37301f9 0x99407e43ab8756 0xe961d280fc84cb))) (q (q (w 0x3f21d3c3a701f9 0xd5407e435386a6 0x99e13380fc86ab 0xec2135c26b01f9) (w 0xd741d643b186ba 0x9be1ae826e875b 0x3f21bac37501f9 0xfd407e43f787ee)) (q (w 0x140e58f80fc87eb 0x3f2185c30b01f9 0x2c8c07e4515963a 0xc9619280fc8a37) (w 0x3f2198c33101f9 0x206c07e435f86be 0xee61dc80fc8a3b 0x3f2294cb6301f9))))))) (q (q (q (q (q (q (w 0xd741fe45338b52 0x14d63a780fc87fb 0x3f229ccaf901f9 0xd745e1453b97f6) (w 0x10ae21580fc8a87 0x3f22a5cd0b01f9 0xd74166442f885e 0x153669c80fc859b)) (q (w 0x3f20c2c18501f9 0x11e407e45538b7e 0x15563f480fc88f3 0x3f2014c02901f9) (w 0x173c07e41c18382 0xfae1f580fc8acf 0x3f2236c46d01f9 0x75c07e41118222))) (q (q (w 0x46e08d80fc83af 0x3f20f0c1e101f9 0xd740f24395872a 0xe461c880fc83cb) (w 0x3f222ec35d08b9 0xd7409d4245848a 0x8fe11f80fc8277 0x3f2060c0c101f9)) (q (w 0x341c07e407d80fa 0xd3e1a780fc8adb 0x3f224bc49701f9 0x5fc07e438f871e) (w 0x10ee21d80fc82ff 0xd22b8cbdb01f9 0x4dc07e403586ba 0x4de29280e481fb)))) (q (q (q (w 0xf21aec34719a5 0x3409e403d824e 0x159c0eb41278026 0x160c2988c52827b) (w 0x15ce2e481c683af 0x304a018c5b10061 0x23ca15fc9e5057e 0xb2a2bac5c709ba)) (q (w 0x1ce45134135826a 0xdfa2bec0250597 0x12722c2c12d0756 0x1241dd42df85be) (w 0x7360e6890c8093 0x8ea0e4c1c903d9 0x8ee37a8aaf1516 0x12cc25e86091165))) (q (q (w 0x12761c389fc8777 0x39a259c73b13a5 0x19d2073c5410a7e 0x17c152453f896e) (w 0x161e18a8732854b 0x13da2c4c02513f9 0x1b641c98a890762 0xdf21c9c5ff0dae)) (q (w 0x1ba467a426984d2 0x110c285848e8b1b 0x345c36880048887 0x13fc19240058226) (w 0x154426483108b33 0x2adc27f82e28623 0xed2264c51f0d1e 0x17842988583020e))))) (q (q (q (q (w 0x17dc55a41078092 0xf661ec8454876b 0xe3a2a8c0250939 0x4c401b856311fa) (w 0x200c0c14037869e 0x12420c1c81f0a22 0xd3e036804d809a 0x1282288c2331531)) (q (w 0x137c25041d183a2 0x99c11144df89ca 0x139629d88c884cf 0xde21e7c355079d) (w 0x2c8441a43798db2 0x124376838d00f2 0x21e0438222871b 0xd7a018c12b0061))) (q (q (w 0xf822b1c171074e 0xf042bc851f07de 0x11ac30c861d1996 0x10241c586cf188a) (w 0x9ec37d84b712aa 0x5044ee886d0fc2 0x940a488e114fa 0x5263f0827b18ce)) (q (w 0x27da1f0c68f1995 0x83c10f89230c2e 0xc94144814e8b47 0xd4c28e84e9005a) (w 0xc2a016c265074a 0xd4c0ed839b0512 0x145449441db874a 0x1cd4497451d91ca)))) (q (q (q (w 0x14541f58553092e 0xc8407e45a98702 0x7f2190c5ff0726 0x23aa01dc6210076) (w 0x86c10985a90e76 0xe4e39b88ea83fb 0x98227ac5af09e9 0x148c1eb426183fa)) (q (w 0x16a6291838287af 0x16a406e80b30705 0x15e02b80510b53 0x233c1048393150d) (w 0x722130c1fd04c2 0xb241f980b103a6 0x48e2d781228393 0x240c0e9c1711715))) (q (q (w 0xe9c48089050952 0x12a40e989228727 0xe4c10489251242 0xb1c131853308da) (w 0x24c1d3820306a6 0x24842f083ec83a7 0x10ac24b8927151e 0x2474016842f0a76)) (q (w 0x80c104851d1246 0x5940a085630722 0x7f428a81d306be 0xb6130800b074e) (w 0x33220f0c1e10399 0x221c25d8341169a 0x10ac0f042c78126 0xe6c0b2802d058e)))))) (q (q (q (q (q (w 0x74c18a856306be 0x14540fe800b06a6 0xb61308391074e 0x5c41cc81db0399) (w 0x23c2c281a7029e 0xd4c09682650856 0x24720a7c3a70406 0xe3a0e9c88d0422)) (q (w 0x53c0e98165023a 0x22c20a7c3910a2a 0xb40a782190412 0xb613085150016) (w 0x53e4908001125d 0x2db430885b11246 0x14542a58479052e 0x16c40a741d3874e))) (q (q (w 0x594491891d0a76 0x22c40e9817102da 0x80c10c8209124a 0x9841d3851503fa) (w 0x14c4490414f805a 0x15ec2d88a8f022e 0x162c5a34117924a 0x22c449780650666)) (q (w 0x2de429d81b102b2 0x1bac1cd8273022e 0x10bc2688927062a 0x125c491891d0dfa) (w 0x5040b8816d02ca 0x23bc0e985530252 0xd4c1c089250a3a 0x88c1d385150016)))) (q (q (q (w 0x56627289d2822f 0x6447e83510841 0x23020e9c16502da 0x6c40e9853b02fe) (w 0x21720bfc3a7131a 0x5fc00088c30a76 0x5b40b883a702b2 0x5c424e415982ca)) (q (w 0xc5464a417f84c2 0x10bc2688ad913da 0x119c53d81d31126 0xd4c24386e30002) (w 0x16c40e6857b074e 0x93401e41d382e2 0x284c004894b08ca 0x27cc50d811114c2))) (q (q (w 0x5fc0e989d31192 0x16d40e68553092e 0x5642d881950336 0x45c10885150016) (w 0x80c0fe802d029e 0x5940b681710282 0x2d0464d400984c2 0x23418a8b3f0736)) (q (w 0x221c09480ad0392 0x5940048905118a 0x1454005835302da 0x53c08b8211074e) (w 0x80c0fe8261005a 0x241430881cc8013 0x14c0d381290262 0x242a58479052e))))) (q (q (q (q (w 0x9841d3802d029e 0x752004c20303fa 0xb60048215041e 0x182c30983d7024d) (w 0x185c14b8317063e 0x17e407e8920807b 0x184c2d181270002 0x106c10186110c16)) (q (w 0x83c48983150162 0xe8c497808d8526 0x185c1498203007a 0x241078353005a) (w 0x14640638b3a807b 0x2c42f485f90026 0x31c20c81e8818f 0xc5420a83f30162))) (q (q (w 0x3e00786171226 0xe8c02980590b51 0x185c149803d001e 0x24107820306a6) (w 0x48448e400f805a 0xd7c2b3828d09a2 0x1534544825f073e 0xd4c016800f074a)) (q (w 0x27aa007c009041e 0x27dc05980010642 0x153430f8a091996 0x107402a861b0c42) (w 0x24144aa88c5124a 0x6041018353001e 0x854107821f043a 0xec4f5400f8012)))) (q (q (q (w 0x2b40998a090002 0x24940bc89f70192 0x185c016c905118a 0x87c1078215001e) (w 0x49a01dc009043a 0x3c434c860b0c26 0x15c5ac891d0632 0xb401d82930c22)) (q (w 0x87c1078215001e 0x80c0048181043a 0x854007802d03aa 0x2410e821f041e) (w 0x31a416485868013 0xc2c5de81e306f2 0x2c094822708da 0x3e32f8353074e))) (q (q (w 0x17e405c85210931 0xfcc634838312ae 0x17c5c88315082a 0x3c5a8817d00ba) (w 0x2410186a10c16 0x3e00486670c2e 0x1a6414986c9119d 0x3c43058613002e)) (q (w 0x185c00780ef02ca 0x85410488ce801f 0xb422488cc805b 0x7342d88158805b) (w 0xb410182090422 0x14ea01dc617001e 0x445889210b62 0x24bc491891d0432))))))))) (q (q (q (q (q (q (q (q (w 0xf6016820307d6 0x59401e800b0075 0x3c01683a70896 0x185c00483530702) (w 0xee39b8a86801f 0x2382007c611001d 0xf64b88925041e 0x282202bc17102f2)) (q (w 0x15c10f805d8a7e 0x1cec15d40ad801e 0xf40f780ad11d6 0x1e62056c00f0702) (w 0xc2c1dc852906ae 0x154c0948227027a 0x2b428a83a70016 0x2432f820306a6))) (q (q (w 0x23ba02bc00f00ae 0x2412056c21b0426 0x145405682bb0412 0x15c00783810302) (w 0x55c06b88e0815b 0x3c02b80ad0173 0xb430b80b8801f 0x23460a830a805b)) (q (w 0x24842fa82790236 0x24bc30889230002 0xd4c10782931226 0x3c30b80290cbe) (w 0xea014c2030012 0xa447586250396 0x9a44404029805a 0x88445780b1037e)))) (q (q (q (w 0x80c0e588e10aaa 0xee185803d0382 0x6fc443813304d1 0x87410f88c50162) (w 0x91c0e0830b0076 0x10740c6823d00aa 0xd4c0168029007a 0xa6004800f0406)) (q (w 0xb61d381290489 0x47400c82091239 0x112c0168245025a 0x3c0148515074e) (w 0x2302004c3530012 0x3e46188c90002 0x23aa00cc96f08a5 0x23aa014c92f041e))) (q (q (w 0x42a016c90d042a 0x18441e2403b8a56 0xd9c21c403d93a6 0x9442e405593a6) (w 0x1674259888680af 0x216c02b885b00aa 0x15401e82d080ab 0x2c25d84b50982)) (q (w 0x19c4111403d90b6 0x15e0eb804880ab 0xb9a046c4fb0ae9 0x16bc00a40ad8dde) (w 0x2e637a835c802b 0x122063c5910885 0x1bd420340c9905a 0x3be2d6830481af))))) (q (q (q (q (w 0x132a041c22d0105 0x2b841b040fd8dde 0x45e1a9810b8702 0x1b6428d83cb06f1) (w 0x14c42bf81c48237 0x49e22380490dda 0x88a09ec33d0445 0x19b4111414f84c6)) (q (w 0x566333822282af 0x88a0bcc3410445 0xac4111417d8672 0x24e049822282ff) (w 0x88a04bc0970445 0x22c111408f811e 0x63613282228117 0x88a0cac3a90445))) (q (q (w 0xabc111419b874a 0x7061448222837f 0x88a0e2c28f0445 0xeac11141c9851a) (w 0x75615c822283a7 0xa520ebc29d0531 0xa7414b41db853a 0x78e14e827083c3)) (q (w 0x26a0f4c29d04dd 0xa741d8409b853a 0x7f614e83ac83df 0xe2c0a9834d16fd) (w 0xf20a9c4090712 0x2dfa01ec9d30e6e 0x16bc5aa421580da 0x4de0bc81368433)))) (q (q (q (w 0x886486814516e9 0xf441fb8a3701b1 0x18aa06cc75712ca 0x135465b8a8b10a6) (w 0xf442eb81dd099e 0x187c49742238b2a 0x10b211ec54908aa 0x741e880a901a6)) (q (w 0x2a416e842c8153 0x1d8411e81f10446 0x76400e80eb0e7a 0x62c02085db03ba) (w 0x36448681450322 0x6043fe87810f16 0x1e1a054c59507a2 0x8c00e8a690da2))) (q (q (w 0xb5200ec6f50042 0x1cba011c13d02fa 0x2c12069c9650b72 0x34a06ccb37042a) (w 0xf7c51383d10b9a 0x9dc50d824b1362 0xf4c1ed87ab01b2 0x82c08a8a1f0202)) (q (w 0x13bc60f80d281d7 0xf44089890d103e 0x92c4d883df144e 0x1eac06c82771436) (w 0x287c08083d307b6 0x229a069c20b022a 0x308c41888650d12 0x111c37a80eb01a6)))))) (q (q (q (q (q (w 0x4443b83db07be 0x142c02240d38416 0x261c40680d30946 0x36413b8811088e) (w 0x4041e983db0f56 0xd3c1058115143e 0x111c50f83d301b2 0x1eac10581150202)) (q (w 0x13415340d39022 0x13640887ab00da 0x10d44ae82b706c9 0x309428584f10692) (w 0x1bd469184950922 0x1d244c38255088e 0x1b61058101022a 0x229c23d84a30d11))) (q (q (w 0x1f6406888651a42 0x1bd415e834906ca 0x18f2075c255088e 0x18dc342865d0d4a) (w 0x289c5d988a7183e 0x25943ec80d110ca 0x1092068c255088e 0xd140b8830903f6)) (q (w 0xd944d88161050e 0x6ec50d80d10862 0x13bc255846f09f2 0x44c48686f513fa) (w 0x1e843b887830f1e 0x364139846b0e82 0x21dc4c3880d01d6 0x111c12a804d0022)))) (q (q (q (w 0x40408a87ab01a6 0x60401c8a1f0416 0x1f641db8b1481a3 0x1144b188651062) (w 0x1bd424680d112ba 0x1b41058987101a 0x34c2238255009a 0xe450f87ab1022)) (q (w 0x347c1b240458302 0x20d4418875710ca 0x141c21a895d0a9e 0x261c022848f018e) (w 0xe440880d3009a 0x111c37a8a1f0302 0x116105811504aa 0xf2026c3df19e5))) (q (q (w 0x23c04381bf19f6 0x14f41b4406d832a 0x175405b8182818f 0x20541f281dd0926) (w 0x289c3c28a3915b2 0xed43bd87790efa 0x131c07b83750322 0x11c44e88a1f0c4a)) (q (w 0x134c0c840b780f6 0x50413981bc81a3 0x9240c782a7125e 0xef440c87810f66) (w 0x40c07c874d100e 0x150421e803f01a2 0xd4c05b85610a5e 0x19042a4824d03d2))))) (q (q (q (q (w 0x11c44e889650af6 0x23ac02589b100f6 0x286c2d789e50b62 0x17c422f80c713fa) (w 0x124c2798182816f 0x2b6440a85370ab2 0x6443bc877d01a2 0x194431b8caf01ee)) (q (w 0x2d4016890d016e 0x2bc276809f0166 0x19042a48625098e 0x11c44e88a1f0af6) (w 0x117c06389fd1436 0x16bc4f2807b0be2 0x148c06785b111d6 0x195451a409f8d1a))) (q (q (w 0x232410e80af8c2e 0x23ac2bd807b013e 0x27f450d84710b62 0x27942f8845f018e) (w 0x27e32f81570b5e 0x13e072804f01c1 0x13b4179803303d1 0xce290868d0ca2)) (q (w 0x34a40d7816d0079 0x2de30c8cca816b 0x31e38b859f0ce9 0x332c06385a51415) (w 0x27dc4ee861d0c32 0x166c2c785a113d6 0x33e30e8cca818f 0x2b8c29f80d18c32)))) (q (q (q (w 0x58c01e40d38256 0x15ec06940d982d2 0x742069c0c711c2 0x129404884590aee) (w 0x2e7c50040918c32 0x38613d886f0cd6 0x3ae30f84091249 0xccc21684a7092d)) (q (w 0x3ac28780190e6e 0x255407788c50c3e 0x280c07087fb11c2 0x2384048846b08fa) (w 0x280c23580e10fc6 0xddc33a401988fa 0x255400c89a701c3 0x80411682e08033))) (q (q (w 0x4a2075c4af0906 0x8b4041808903fa 0x20c27f80ca8107 0x139c01e8a7f01d6) (w 0xfbc26f84a108b2 0xf042bc8bbf0dbe 0x147c04880190c3e 0x255402a8619019e)) (q (w 0x164c06388e10af6 0x13fc0ed401981a6 0x199426f895501c2 0xf042bc8bbf07de) (w 0x154048851f12aa 0x11f407081d68107 0x255402a808308fe 0x34c2c9801901a2))))))) (q (q (q (q (q (q (w 0x6606388e10af6 0x23844fb8be10ce9 0x3ec4ee859713d6 0x6650480c70032) (w 0x1874041cc491995 0x1572044c7371416 0x18740b7802f079a 0x11fc49f40918a7a)) (q (w 0x129430c8c8f05f6 0x15742ad8cb1079a 0x19d4048861d005e 0x282429f857b0a7a) (w 0x24639b8a08805f 0x27ac50485970f11 0x1a3c2cc40c7805e 0x1c3c4aa8cfd0a3e))) (q (q (w 0x524557826d019e 0x187c49287371416 0x32e4ee86191406 0x1cdc505833119f9) (w 0x269c0688955074e 0x11ac22d8a24819f 0xfbc33584a11402 0x2802069c9550a8a)) (q (w 0x345c33587d30482 0x11ac398825b068a 0x34c614857903c2 0x1ca401a84e30d36) (w 0x24140898a0319fa 0x34428f868f09fe 0x280c37b870f02e2 0x269c06787371416)))) (q (q (q (w 0x164c2cb89dd0196 0x27ac00c89050af6 0x3f200cc0c7005e 0x64504402f888e) (w 0x14fc30c80888033 0x1544ee40899412 0x27ac00c8a090b2e 0x168450440198112)) (q (w 0x22600c88e113ba 0x282a063c5a501a1 0x22604480c70122 0x2244fb858f1411) (w 0x2822044c01911c2 0x238404489eb0b36 0x34cc05a40198032 0x9540f58d208113))) (q (q (w 0x4b40c6837e8123 0xe840e082d4816b 0x31e1b0831506b2 0x2a141ad81c913a5) (w 0x99c29c40cb9512 0x1762b2805c819f 0x20e30e86190105 0x1ca419284dd09fd)) (q (w 0x346387868f19fa 0x18744aa80d3816e 0x12da070ca0b096e 0x1450040eb8c32) (w 0x225412a87571516 0x1bdc2338285113a 0x1608986e90032 0x1994500820b13b9))))) (q (q (q (q (w 0x44c0028a030cbe 0x332c62489eb0032 0x1625b861d01d6 0x280422887bd0861) (w 0xddc03983d1134e 0x332c0028905156e 0x644aa80e101d6 0x282c25b861d0e1e)) (q (w 0x25541bb80b6800b 0x2772039c9050c3a 0x21dc28f86890586 0xb8c25c84ff0022) (w 0x1a3c55b89eb07a2 0x186466584c71892 0x269c1a383af04b2 0x25544e0890500e6))) (q (q (w 0x1d5c3f3861d0e1e 0x2b6444a8a33113a 0x1ba437b87031126 0x56450186390032) (w 0x1ce50584b7000a 0x173421183e10e51 0x345c08983450476 0x280421f807307ba)) (q (w 0x20c4f5861d0e1e 0x1c0c44a889d0eae 0x140ac8a030dee 0x643748a0b096e) (w 0x1874069800502ae 0x255439b8a0b096e 0x17441b78c9c800b 0x1ae200cc6390586)))) (q (q (q (w 0x1ce34982fd09c2 0xf2002c73b0009 0x360068013002e 0xe1c009c6110009) (w 0x24fc0114017804a 0xa0404e40838d72 0x4c39b83d4813b 0x14bc17f40b7802e)) (q (w 0x182c2b4842905f6 0x2dc00285b10c26 0x224c51c8a1d08e2 0x1f41c3858b137a) (w 0x5c00984610e6e 0x1104209858c81a7 0x574117836f0962 0x14dc26385f100e2))) (q (q (w 0x182c2b484290da2 0x34c50a86390c26 0x1d5c51c8ad9102e 0x26f444e88931136) (w 0x279c03e858b08e2 0xe1c00b8737143a 0x142d8801308c2 0xe60c08039016e)) (q (w 0x4c436d803302ad 0x16c417d83c70ab6 0x1f9c4a089d48067 0x1b0435f856f1082) (w 0x140a880f30e06 0x4c1c3847108c2 0x1f600b8737143a 0x1de46028a391669)))))) (q (q (q (q (q (w 0x273a069ccbb0296 0x26f4381819b019e 0x28e403d80f71126 0x52c20180d30456) (w 0x26cc30b8931041e 0x279c25f847100fa 0x5c0028737143a 0xe1c01c804308c2)) (q (w 0x19f41d040398026 0x1844d982550666 0x232c01e854700aa 0x64c0ce811f116a) (w 0x125c28881670e3e 0x3dc10185cb11da 0x17c41ff801508ae 0x184c30589310852))) (q (q (w 0xe1c39b8a150c2e 0x1429385af0026 0x2dc01c866b139e 0x16c41a14013802e) (w 0x95407f88ca8073 0x89447684970072 0x1c0c44e87810f66 0x273c50a85f102b2)) (q (w 0x197c21486f90b16 0x185c30983871262 0x182c4f380b70c22 0x1cdc00b80050026) (w 0x32002c0130cca 0x1a4c35c40138a2e 0x185400640178a42 0x182c00640398c1a)))) (q (q (q (w 0x5600a80438c26 0x1f6043808f0079 0x912043c14f0a05 0x30205bc165023a) (w 0x3060cd81c902f6 0x21e0cd83f5010d 0x3200ccbc90031 0x132400640cf8d1e)) (q (w 0x34e387861d0c32 0x1874070c6190019 0xad40ea40eb86ee 0x34407040ef8732) (w 0x4445e40d18c3a 0x103420787b88023 0x440f940e182be 0xf2008c27d0816))) (q (q (w 0x4c42af40f3825e 0x9d207cc53d0b4e 0x312421b40fb84aa 0x294c30c80ce81fb) (w 0x33e16585cd0c3a 0x40612a81eb12c5 0x40e39c80fd144d 0x34a08ac65f1425)) (q (w 0x184450440d38016 0x284a067c0cf0257 0xcdc169412d863a 0x4dc0ac80e309d6) (w 0x8dc479868f0a4a 0x5e430f861d0c32 0x644464814100ca 0x289c3bd80470486))))) (q (q (q (q (w 0x27cc2de87390476 0x24341ee81050206 0x2824475821f019e 0x20d4656404793ca) (w 0x2adc0868a130152 0x307c47989f314da 0x289c30e80fd0c32 0x87c4e880cf0e72)) (q (w 0x23ac02389e51412 0xc442e181dc808f 0x1fc315850901aa 0x7430f892f0286) (w 0x1dec12181910082 0x27cc37a80d70476 0x41439c8a2701fa 0x274450f80cf07ba))) (q (q (w 0x289a00ec489043e 0x2434020c73901a6 0x28244758047003a 0x11e08182e4803b) (w 0x7650488eb003a 0x7640db81f1135d 0x284c51287db0eaa 0x24bc0a187490cd6)) (q (w 0x90c0c880690c3e 0x1fdc3bd82bf00de 0x289c07e89f30476 0x287c06783dd0e72) (w 0x282410b801d13a2 0x11c475890d020a 0x4b2023ca0911d6 0x3f460f89f314da)))) (q (q (q (w 0x279439c8a270c3a 0x11c00e8a0911d6 0x7650480470082 0x2c42023c00b05a9) (w 0x2c17140698016 0x34e005830a8153 0xc9206ac00b0629 0x2c45040e38016)) (q (w 0x4be00583b8825b 0x11b209bc00b0309 0x2c15a41438016 0x57600583c88293) (w 0xc2084c00b0211 0x2c2c340318016 0x46e005811a82c3 0x3aa01bc00b006d))) (q (q (w 0x2c07740eb8016 0x8e005802281df 0x31a041c00b0105 0x2c22640c78016) (w 0x2e00580d082c7 0x1f200ec6110039 0x2741c540d1823e 0x1f6c3f085071066)) (q (w 0x35c05c823b0c56 0x44c37a86ff068e 0x82c509409d8b22 0x24bc204809c8173) (w 0xf7410d8a1f0c3e 0x40c4f980cf13ca 0x27650d812b121a 0xdb20b4c1031411)))))))) (q (q (q (q (q (q (w 0x6e426c8bf10a0e 0x21940ec81dd180e 0x20d4418878b102a 0x55c5098cad088e) (w 0x274438b861f125e 0xb5c50489e50b22 0xb2c0b88195018e 0x1bd410d8a1b07ba)) (q (w 0x28240b489f30226 0x74486809d1362 0x1ac406f416d819e 0x2d340f088c900a6) (w 0x13ac315825b0a1a 0x11c5e9808d06b2 0x7406780d502c2 0x29b430f861d0e1e))) (q (q (w 0x39426e8bd0811b 0x396286862a81bf 0x37e0d181a501bd 0x15e439882a50909) (w 0x194401a86dd0db6 0x186400684e309ba 0x29b4345861d02e2 0x1cc4061416f9986)) (q (w 0x138c26e8651006a 0x23240b780df17a2 0xbbc17b82f101ca 0x29b466182cd011a) (w 0x5c410d861d0d16 0x35c00e809d1362 0x5b450d80911426 0x28244f28591019e)))) (q (q (q (w 0x5a44f9811307ba 0xd650482cb121a 0x164405c408d82b2 0x3f44f9865f0226) (w 0xd450489e5121a 0x184450482cb011a 0x2c12046c055006b 0x21d413b87470652)) (q (w 0xba434481b7036a 0x1d5424581d903ba 0x1f6c227873f10ca 0x95451281010fb2) (w 0x274438b866b1426 0x44c26383dd143e 0x40c4f982cb0dea 0x187430c892f11e6))) (q (q (w 0x286c10d808d0c3e 0x282401a890d019e 0xd630880350cca 0x28cc56c88130031) (w 0x214c42888551516 0x2a427f85050c56 0x131c55b868f088e 0x29b447986ff1426)) (q (w 0x3ac60f86191362 0x2744513870f0c3a 0x40c4f940198e72 0x1bd42c88018811b) (w 0x187c4978213011a 0x279450d8035019e 0x10401a40199412 0x6630880191412))))) (q (q (q (q (w 0x3ec022404182b2 0x10400e80cf0aca 0x45450489e50b22 0xd400e8be113e6) (w 0x184450482cb0032 0x27f200cc0190cca 0xd600c801d870a 0x262020c09f078d)) (q (w 0x2cdc15984730606 0x1cfc056856b149a 0x1de43be8aaf1472 0x11612a807b0ef6) (w 0x41410283e901b5 0x642c4408d8296 0x7204cc2cb0123 0x7600c8a090e72))) (q (q (w 0x2434046c08d07e1 0x23ac00c832313fa 0x7204ec035003a 0x56450d409f8c2e) (w 0x52c51a84710153 0x27f404f892f0052 0x23ac00c832313ca 0x286c0228114815b)) (q (w 0x8940558a3508e2 0x27c49780290296 0x27944fe8a1f015a 0xd447580190646) (w 0x8c4668832c808b 0x1dc03d8179013a 0x279400e804500ca 0x2344fe401d91d6)))) (q (q (q (w 0x282448688eb0032 0x1160488a270132 0x1de04c86131411 0x19410c866518d5) (w 0x28943ed877f030e 0xffc0a580550276 0xcb4497823508ae 0x19ac50980150c2e)) (q (w 0x2824022858313e6 0x243401681050132 0x74475801913fa 0x24bc01480e8805b) (w 0x23ac00c89fd0c2e 0x264504803507be 0x1540f7839a808b 0x26c406a845d00c2))) (q (q (w 0xffc2a3849b026a 0x185c196892f08ae 0x15ec2c189f30bea 0x2645048527008a) (w 0x27f401a86ef07be 0xb400e88eb0032 0xd61ff832c805b 0x4344f980991412)) (q (w 0x23ac00e802d01ee 0xb608f80f2803b 0x1e7421f8863008d 0xa7c07386a914da) (w 0x1c3c49985011662 0xcb2022c3071892 0x2322046c63509b6 0x6a4119809d817e)))))) (q (q (q (q (w 0x282400e8a1f13a2 0x1e4c0ad84090132 0x13408780f70fca 0x1f845578af505b2) (w 0x9451386ef0ee6 0x27f44d888a507ba 0x24c04e40ad8032 0x102400e8a1f13a2)) (q (w 0x43c3f2879302b6 0x2abc57a82d9009a 0x289c37787730fc2 0x24bc45283dd004a) (w 0x644fe89b1013e 0x284c5f38a1a809b 0x7540ab815904e6 0x56c1a3801d0332))) (q (q (w 0x1f845578af5049a 0x26c400c89fd0ee6 0x276038832c8127 0x1bbc02680ad0126) (w 0x22940128327144e 0x27f41ee809f125e 0x16c44f289b10032 0x13600e80991412)) (q (w 0x8bc2fa808d06a1 0x16c4026808d921a 0x13604c8a09003a 0x279402682cf13e5) (w 0x6404c8a0913fa 0x222026c0551362 0x654114802701a2 0x1c241e140278b62)))) (q (q (q (w 0x156432d830d0506 0x18e41b587d315b2 0x55c0ea8a13049a 0xe7c16b813d068a) (w 0x11c41d08401018e 0x286c3e5803f0392 0x6b40ac80f7005a 0xe0400c89fd143e)) (q (w 0x24341ee8027125e 0x16c40ca8089045e 0x7404c8a09009a 0xc04196402d8dde) (w 0x244513802d127a 0x264504804d13ca 0x15cc2ae402d803a 0x6ac11780c70592))) (q (q (w 0x15040b2835b01ea 0x9c016807d023e 0x65404c8a090b62 0x284a013c01d009a) (w 0x7540ab824d194e 0x69c07b8cbf0392 0x4f4064890d045e 0x28240ac8a1b018e)) (q (w 0x7402681950132 0x9c4f9857f0a62 0xb600c89fd13ca 0x324486841f0659) (w 0x5ac49e81591436 0x13404c8a09005a 0x279401389f3003a 0x13c01913fa))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,1491011),(2,121),(4,12281348129),(5,16980303924),(6,14631420108),(7,117661972430864),(8,230483559269484421616885963490557091564296840524587012),(9,123709689569484),(10,123709353959584),(11,1071980420131061933),(12,14429388853),(14,10201530421),(15,10330573015638421454853),(17,12483698728),(18,2072663),(19,900794700318285864),(20,86871620124705),(21,31133086873885328309272601),(23,37782658488106155097006109),(24,1013427026496037017),(25,567044548187606783057660059801),(26,1013427027636813944),(27,8117540287061985271860),(28,15101165727),(29,7969898772232433508497),(30,9798992004),(32,8449622212786879889528),(33,1843404),(34,139102516600952),(35,12483674284),(36,8322211925),(37,3800421132487614603289),(38,100063611625512),(39,7674638256168252833927),(42,1646632),(43,1531271707766267929),(46,15033172055),(48,7969930299079092658311),(52,16845750444),(53,8376890211578125316253144548843529),(54,824242854515777576),(55,84628054382809525573066757),(56,1013428677710028960),(57,8781573520375263109284),(59,13892517941),(62,84122438541352),(63,178283314408939000453610389508),(64,68009493665100585403318407),(65,71939794166226499384443066),(67,1139511322648936488),(69,110510113611816),(70,8302007727797067251740),(71,84121834528808),(75,110511187370024),(76,8053858357),(77,900803498022608937),(78,1013428677709660280),(80,2048751176628746425861783922286597),(84,8053899304),(85,3210062261837581508633),(87,557109288700028371205364064264),(90,6936804518167793008680),(91,828762947018973236),(93,26296165957179614920155153),(96,968374534258720808),(98,4353679316419067682835),(100,3800421139085892427805),(101,55617339926758732715720744),(105,103915527053364),(106,12819292332),(108,87421443301508),(112,65803073630516355561479434714822656004),(113,139100905914420),(118,29961965627295307310473629681826997943126997540885),(119,472950223541218124266982146088),(124,968391031631585332),(126,139102651064440),(127,1333105624627838993),(131,4280036485001132613657),(132,12483698833),(133,828762948696899734),(136,8449433028613356060724),(138,15503130724),(139,828762948294066228),(140,207993875794555023565875363844),(141,1130504673217904692),(142,84122639949876),(144,86321663205428),(145,1013427027636887699),(146,117107988783156),(147,3800484190580992712726),(148,86321931657268),(149,14429388896),(150,1139534415280119956),(151,7859141735599918260276),(152,117108257234996),(153,86321663090740),(155,76473819184913245789143092),(156,117107988668468),(159,7822122130718134927413),(161,6789185535630768283700),(162,702645112807268373),(163,8052809885671217246535492279984153),(164,12819341489),(166,84628054247701536751951879),(167,95118829191208),(169,421969743245000364900510564793079249813508),(170,96722847282313285153030176),(171,1876008),(174,1017928976788996268),(175,6287839163020111044943508718927876),(176,137454926880940),(177,842274297670369446),(179,8301998716202987495557),(191,11879620648),(196,19275672138467955724088101795205906440),(198,90718635196456),(203,8376927352196233098610075601387524),(205,101717106917416),(217,8744747601617900642452),(224,100617059360808),(225,13489864806),(226,127005875298344),(228,100616522227752),(230,117661972529180),(231,9334773143214553104408),(233,101715093651496),(234,6789194543930004275240),(239,55010552402885625602367517),(240,1035923583015108649),(241,1026915284114505769),(242,623988277066311086771828523061),(243,12618036865563303231561),(249,1783483730783207455),(251,16779108542),(255,10957820880733260390441),(262,84628054184645643940839441),(268,68009936571630681253355656),(272,47190758282632726260626112717646987295),(275,1040432681274720431),(284,4543774787472993519448473048547464),(287,1013430326977044532),(292,84632186611133312842063897),(302,10773132750418941878276),(309,125905692565556),(325,7221379655909367276173351600144457),(333,124824837894019089818902550),(336,84930839253571485158678550),(338,896320791733747847),(342,1013375892694949911),(352,123709890470008),(353,13134568225872584286281),(354,1769972931565568044),(359,68006504963760483094421557),(365,3800425643783823237127),(367,13134604253569890000941),(373,130870204740245898366582796),(378,109957136179225),(391,105015844151461),(393,22065183874470642469568529),(396,7895918115861831000198),(397,515045321926098099812703469702),(401,117661166673945),(405,10367601642015257993238),(406,15101165688),(417,1013430876934185105),(421,10330573038178409824273),(425,12282388532),(426,12550823988),(433,1387141674136010772),(440,103916265185332),(441,101715899752500),(445,828760198978109492),(446,846774597487591476),(447,846777896022474804),(449,15101165703),(454,1764780107389041121596679657783313),(458,7859159753297231028276),(467,101717107744820),(473,564566552341255224669725327508),(477,76170628643448888942133404),(479,1022576255735541137062188507191),(487,9224227824150619832372),(490,138552828133500),(492,9335065928871674323064),(499,386578382959305066761281567924922548912145),(504,15100477470),(508,1130504672009945140),(509,968375087236694163),(510,138551150108725),(511,1013427027905683604),(520,123703111704631),(523,1032508491654038715962998825001),(527,8301958157964865118341),(531,1013427028241260745),(535,1031424930250530868),(537,262474421489161483201370275844),(539,14430077048),(541,8301994212603360124980),(543,15436906723),(546,1135037413527888044),(554,139102583947384),(561,1013431426489106552),(564,1026937276696404100),(572,824250001542791220),(576,13134536697925339783204),(587,138546787024920),(589,8117504253867792375965),(590,1753174),(598,13489864804),(609,8412152194057900466201),(610,12544240881519320178708),(614,1052281676603528315020660416529),(619,1135037413527748797),(628,846777896961876020),(634,1013427027636887685),(635,117108525670452),(638,855785096552300596),(641,846777897297674292),(648,1013430875927552145),(649,217901628124150118095859662856),(650,100615985504308),(653,828760199582089268),(666,7748326147773932134452),(673,954848892909838389),(677,824254949345116212),(680,2072790),(684,13208364209366475923529),(694,950360687451996212),(696,8117540287063797243956),(702,8053858391),(704,102763306808175503287689289),(708,16980295800),(738,10671292512),(751,20771540411556473721190558071649386516),(769,35666521794923948306251796),(847,201218077605934),(911,1013430875927584921),(927,3481897),(929,1787965337157812228),(930,1126026365982359730),(931,1751958533056086060),(936,15385039469420347007053),(937,292184982358223631853770055702),(938,3514653),(939,3547445),(965,3547421),(966,3383583),(969,3514655),(983,217891955536866472356229595144),(985,3547433),(997,15436013655),(1003,18740564052032768300023828),(1006,31133566511758590756855849),(1011,3547447),(1022,3547457),(1034,3481929),(1057,101717040627753),(1074,3481957),(1079,3481959),(1145,119860593524856),(1182,824242854582845560),(1184,1396163716932059167),(1203,14942159953224739758086),(1234,14362787959),(1252,15237406969484215246873),(1298,11363649242107258052628),(1305,3416421),(1308,3383639),(1310,3383607),(1328,977365239832772680),(1333,2793793),(1348,828762948696793238),(1349,3416405),(1356,1013430875927609497),(1367,3416373),(1388,3383655),(1394,15827837887833084313622),(1418,102762421323925919114084425),(1428,56829324605287432133439569433671172183),(1436,62870636653085369849487502),(1438,1126024165952250003),(1444,3991994021428528500286366058657115210604756996),(1446,113260906135695),(1455,292188911514715843286486138900),(1458,2941269),(1459,896317493198864519),(1488,13208332683068834390054),(1491,12618104419007823683606),(1504,13208332683068297371689),(1557,13208364209366676987945),(1560,68916741670855888258367620),(1597,65288783485265699161669767),(1609,13208620914545437368393),(1629,10330573045875393896456),(1631,707149264137011320),(1636,8301827550826086908040),(1640,7563957791726800871560),(1670,12618104419007823290390),(1681,10920927384338698674184),(1686,93695551328666361425813529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749057 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9c03e816500d9 0x9e02a801d009a 0x8cc49780bb1191 0x7400c89fd0452) (w 0x27401380991412 0x7404c8a090b62 0x282400e85b1011a 0x2792016c9b10132)) (q (w 0xb44f989b1059e 0x264504801913fa 0x2ce402780cc805b 0x7941fe82ef0162) (w 0x3244f9403f83da 0x644fe85b1009b 0x243404c8a09003a 0x105c3d5406d93ca))) (q (q (w 0x182c019407d9a46 0x7403e8a13065a 0x279403c890d07ba 0x282430980270666) (w 0x1b402680338132 0x2794486801913fa 0x1b4309846280db 0x13404c8a091436)) (q (w 0x286c486801913fa 0x11422a406d93ca 0x8cc2d8809c808b 0x1b4464804d00fb) (w 0x282400e89fd1436 0x6448689e50132 0x28242d88032809b 0x27cc231801d0132)))) (q (q (q (w 0x1dc32f8a13005e 0x279404c8a09004e 0xb40228a27121a 0x452019c04d0032) (w 0x232403e89f3005e 0x114513804d0066 0x9c00e8019121a 0xb44f280991412)) (q (w 0x348c22381fe805f 0x93c12980108067 0x1d5c21680ff0552 0x79c42087fd0f66) (w 0xcc509865f1436 0x15ec2d889f30a62 0x84419685210c6a 0x287c4e880790666))) (q (q (w 0x1bbc4f2802713fa 0x641ec8a2707be 0xbc1178617125e 0x4600e80991412) (w 0xcfc0848b4d02c5 0x6840cf804f01ba 0x23cc059803f197e 0x2324296860b0686)) (q (w 0x8bc1ec86130022 0xbc30b8019003a 0xb0404c8a09005a 0x4604c8a09005e) (w 0xb600c81df13f9 0x1b7c1ad8427027d 0x6743eb8401073a 0x18e45a4402f81ee))))) (q (q (q (q (w 0x1f2c0518475036a 0x7741f381d91436 0x102c56c87550cca 0x1f5c3e987db080a) (w 0x44c2f080a1144a 0xbc1ff89f30a62 0x27f450f89d104aa 0x11451383dd040e)) (q (w 0x641968167127a 0x24bc0138333005a 0x26450480110c2e 0x44256801d121a) (w 0x1d0c03382aa805b 0x6d4199842d03e6 0x1fdc0ee81d90146 0x1f6c557873f0eaa))) (q (q (w 0x95405083630fb2 0x14c4089866b1426 0x289c2e689f307d2 0xb40e78a99002a) (w 0x27f450f89d1040e 0x122401381810032 0x740088617125e 0x6648680991412)) (q (w 0xec2a1805f0101 0xcb427584e30636 0x1f428881cf0776 0x6446480950466) (w 0x149c2da84890302 0x282400e80110c2e 0xb0438f40198132 0x28240088019004f)))) (q (q (q (w 0xf2008c01d0132 0x32c0bb80cb02e6 0x7603584908033 0x10a016c0710071) (w 0x1ce402e402f80e2 0x4600280108067 0x4a01cc1c10735 0x184c00640138a42)) (q (w 0x16c4114802c807f 0x16c4119802e805b 0x2c0028a268087 0x1451385890022) (w 0x11600288ea8017 0x444fe80f9086d 0xcc020832c809b 0xce00881310016))) (q (q (w 0x132020c7390015 0xce02280050066 0x13600280411411 0x4aa027c65f1435) (w 0x17600289fd0082 0x27940ab804b009d 0x14335803300ba 0x55c03d80ae8097)) (q (w 0x174238803305ea 0x197c50d866b13ca 0x282402589b10012 0xce00880050082) (w 0x12e00885f50ae1 0xcc02fc00513e5 0x1ae008837a80cf 0xdf2036c01109f9)))))) (q (q (q (q (q (w 0x441bf40718022 0x1e600884f680ef 0x49203ec0110239 0x441b840818022) (w 0x23600881388113 0x972048c01106e5 0x441a940938022 0x27600883548133)) (q (w 0x140a04fc01104d5 0x4406940a38022 0x2c60088514815b 0x38a05cc0110a35) (w 0x441fc40bb8022 0x30e0088118817f 0x4ba063c0110985 0x4427440c98022))) (q (q (w 0x33e00885348197 0x10ba068c0110a95 0x4409b40d38022 0x36e008847881af) (w 0x44206fc0110285 0x441ca40e38022 0x39e008856c81cb 0x10ea074c011092d)) (q (w 0x4411f40eb8022 0x3d6008812081e7 0x4a207cc011074d 0x4409840fb8022) (w 0x406008813281ff 0x46a081c01103a5 0x441e741058022 0x43e008818c821b)))) (q (q (q (w 0xda004c0110011 0x4408b40378022 0x44e008819a8223 0x2d208ac011029d) (w 0x4405b40b58022 0x21e0088086816f 0x2822008c0110181 0xab43a940c1800a)) (q (w 0x19ac37f89e50afe 0x134308800513fa 0x14027806702ae 0x45e308804c809f) (w 0x26c2080c1010079 0xf52027c04f000a 0x5142ef411988aa 0x4643768181039a))) (q (q (w 0x46e4fe85310b06 0x3c4f283330719 0x14c1778cc90cd6 0xf448680a300b2) (w 0x3dc07d8273013e 0x38c06d8111016e 0x23ac06980f9127a 0x127401980670002)) (q (w 0x55c026804f022e 0x279415082488003 0x286c2c1866b0296 0x17c24e8531000a) (w 0x408b865f0066 0x185c026400182ae 0x60008005125e 0xce040808d0079))))) (q (q (q (q (w 0x13e046810f00d5 0xcd2029c0f50201 0x2e40f1405985be 0x20636f8c3080cf) (w 0x362046c0051425 0x23e0d581b1011e 0x1d12018c1030061 0x5d41fd80d7038a)) (q (w 0x21c065803d0a8a 0x404c81130022 0x16c407f808e8023 0x19c03540878452) (w 0xcac0c740678002 0x1e5c049408f8b06 0x40c47540938e8e 0x236000808c813f))) (q (q (w 0x1405bc0fd13f9 0x202012c0e9004a 0x408180e5016a 0x184439c80c08103) (w 0xbe422281b28173 0x2b92065c00109ae 0x15641d988710a5e 0x194c3e5869b0d4e)) (q (w 0x34e00089e508e2 0x20c0bf809d00d5 0x20406580d30d72 0x24bc0ad80550026) (w 0x18e407f80f3010e 0x27c4d886530e2e 0x15ec02080c111d6 0x2c002808d00ba)))) (q (q (q (w 0x1544f2406b8002 0x174035805f0afe 0xab4093406b800a 0x104060803100be) (w 0x23ac4d8805d011a 0xc6002805513ca 0x1fd400980d302a9 0x56c20482090536)) (q (w 0x21c040892f0196 0x18e407f85b101e6 0x23ac04f89b10e2e 0x1ce406083e508e2) (w 0x1544f28031121a 0x2c02e806b000a 0x1a1c0494013811a 0x1204161827f0042))) (q (q (w 0x20544328ba10922 0x20ac4188ad9077e 0x14c422385e10a9e 0xc4486801300be) (w 0x1ac02a89e508e2 0x23400586eb0c72 0x287c329805d0f96 0xe0a009c0051362)) (q (w 0x48c03c803d07fe 0x314061402189ea 0x1f3402c40318396 0x24341f28967085a) (w 0x7c1a5818b0062 0xa6c3fa877910c2 0x18e4001820f0812 0x194c3e5800b0dd6))))))) (q (q (q (q (q (q (w 0x9fc0a8812705b6 0x4c17a84710056 0x23402a89e500ba 0x1712001c0051362) (w 0x14001892f0afa 0x2fc59e400380ba 0x106c01c400b807a 0x2a009c1130132)) (q (w 0x3bc051400b8066 0xe6c02880d5022a 0x32400581c9073e 0x4c0898099009e) (w 0x4605d80108017 0x4c00880b9144d 0x1da008c0050006 0x127200fc053015a))) (q (q (w 0x127c11c40118022 0x25c0d681a70b6a 0x2e845b28b148057 0x33401589e50afe) (w 0xbbc17b81c7097a 0x1dc07380cf0bc2 0xf406f807d121a 0x105413981c9022a)) (q (w 0x24f403680db0222 0x1240098a130226 0x10fc005805f0a62 0xae00080b10ca6) (w 0x1ce406081670659 0x124475802b0aca 0x14005805f0022 0x4329843f0006)))) (q (q (q (w 0x36c56c8c928063 0x49c58a81411056 0x178401889e50afe 0xac05a80ad121a) (w 0x4c509811311d6 0x17c00885310092 0x10fc00180050016 0x7a015c0010ca6)) (q (w 0x4441cf81150392 0xc600981130132 0x35408a802303a9 0x724045839b082a) (w 0x49c4f281130132 0x2c02f8a130022 0x14329843f0006 0x43402340238002))) (q (q (w 0x414078811501aa 0x8c18c803d003e 0x159400980ad0062 0x64497814b0302) (w 0xac00280030226 0x17845af40238022 0x52c011890d028a 0x1bc40898019125e)) (q (w 0x60402487cb1426 0x2c02f802b0b06 0x194c21f8003000a 0x1fa00cc0010022) (w 0x15bc2198477014a 0x52c11081b50312 0x284c37889d1143e 0x160c29886530f96))))) (q (q (q (q (w 0x7740ec882b1472 0x178402b88350f16 0x6040a28049121a 0x5045af40238002) (w 0x1224011892f1512 0x284c37880090132 0x51400d85830f96 0x1242f083e50302)) (q (w 0x1c087801f121a 0x17c08980130032 0x10fc00180050016 0x401580110ca6) (w 0x11c4223801c8037 0x20c440a801b13ca 0x7c48680571056 0x160c00c8007021e))) (q (q (w 0x2c02f80110056 0x274450986390026 0xc1c08113000a 0x2a40008653087e) (w 0x1ce40124003800a 0xfa003c0c100be 0x144f280f301d6 0x1b7c0334007800e)) (q (w 0x1e402584f51086 0x112005c0030b5e 0x31a003c05f000e 0x462be80030002) (w 0x145048005000e 0x66308849c8027 0x7d443e81b70589 0x1e4c6158bc10d3e)))) (q (q (q (w 0x34b43f187e510de 0xcbc19486651436 0x10240a88a13143e 0x70a00dc0010006) (w 0x10b43fa8a3d1a5a 0x80c49784090036 0x154451383e5002a 0x185c001890d0c22)) (q (w 0x2c00c80051362 0x2e00980070302 0x1ca00dc4570659 0x24419687310212) (w 0x2d9c20a80d50112 0x21400d8219054a 0x8d400280350066 0x60400a80210c2e))) (q (q (w 0x4c0058099000e 0x1c00289e4800f 0x1ce4074400780be 0x14060857d016e) (w 0x140088a088017 0x27f2005c05f0016 0x95c0cb40118c22 0x10b418987f504a2)) (q (w 0x56c204890d07ca 0x24bc101822f0666 0x26c44d28a271192 0x4b40178a1f1426) (w 0x3fc2d88043005a 0x23ac00080030aca 0x1c02f8019000a 0x18bc01740138016)))))) (q (q (q (q (q (w 0x17c02285b1006e 0x24ba009c00b0026 0x26c430b80030156 0x4c00380050022) (w 0xc9c00b40118016 0x286c23880ae802b 0x57200cc00300f6 0x9cc14887af002a)) (q (w 0x3436a86d71652 0x1a8404c861303ee 0xca006c0030c16 0x1c4139839700c6) (w 0x5243d7809b0146 0x2f41938109061e 0x2bc0fc801708d6 0x100420a80d5065a))) (q (q (w 0x1de43c68a39001a 0x185c497814b1976 0x27f419180190d42 0x60424480050c22) (w 0x2c003801300f6 0xc00880090132 0x2e2a4800780be 0x3600182a302a5)) (q (w 0x460f6833b0159 0x1c24e814b0235 0x126c08540138016 0x107c2fc8469127a) (w 0x1407c832d0a42 0x2c30b80990912 0x94426640158002 0x1fec51e815f0d0e)))) (q (q (q (w 0xccc050842d0fea 0x1c00185e107ca 0x37402d803a8033 0xcb427584e30636) (w 0x8cc04a85110776 0x56c1048019001e 0x9c49781cd0812 0x284c50f8a610c2e)) (q (w 0x14c422a81190c4a 0x149c4d289b1093a 0x1c005800513ca 0x94417540198002) (w 0x34053868707c6 0x8343f3876301c2 0x32ec0a3814d00de 0x24bc01487791082))) (q (q (w 0x185c4e48d0d098e 0x41c2c18411065a 0x287c00c88eb02a2 0x127450986f113a2) (w 0x269400289b10232 0x400580070006 0x2504367828a801b 0x20e43f38a8b1466)) (q (w 0x24bc0ad8ba71082 0x14c40028a130c2e 0x3400080070afe 0x127402689b1134a) (w 0x2c00281170232 0x155c535842c801b 0x110435c80f7064e 0x1a4c200873118f6))))) (q (q (q (q (w 0x42c03681e100c2 0x59c49e80d101b6 0x7341f285e1065a 0x1bc453080f9004e) (w 0x14c408c86251426 0x149c0048099093a 0x1408b89e50cca 0xc003804d001a)) (q (w 0x334200cc0010016 0x3c11880b30022 0x17e4032807501ee 0x52c196808f0c06) (w 0x240028617125e 0x2c24e86650f96 0xfc2007c0070006 0x64475800f0026))) (q (q (w 0x3408b804d13ca 0x1a40b0400f800a 0xbb417780a28023 0x1a841138011002e) (w 0x17843ee832d1436 0x284c07c8015039a 0x127404c80050232 0x40058003000e)) (q (w 0x13142c080ec8023 0x1df43a88a8b102a 0x52c12485130ef6 0x23ac03d8617125e) (w 0x1224223857f0022 0x4640068009001e 0x27440268117093a 0x40028a1f1426)))) (w 0x380030016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h111 h116 h120 h122 h123 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749057 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u111 Z770 111),Z4133,(R u111 Z770 111),(R u111 Z770 111)⟩,Z1553,Z2374⟩,⟨⟨Z165,Z3823,Z165,Z165⟩,Z956,Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,(R u21 Z1130 21),(R u111 (R u101 Z1998 101) 111),(R u57 Z3015 57)⟩,⟨⟨Z565,(R Z4031 u124 124),Z565,Z565⟩,Z1341,Z2226,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z797 32),(R Z4157 u124 124),(R u32 Z797 32),(R u32 Z797 32)⟩,(R Z1600 u96 96),(R u127 (R u111 Z2428 111) 127)⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,Z992,Z1866,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z491,Z3970,Z491,Z491⟩,(R u85 Z1168 85),(R u120 Z2051 120),Z3178⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,(R Z1392 u123 123),Z2243,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z847 1) 21),Z1712,Z2541⟩,⟨⟨Z308,Z3907,Z308,Z308⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u57 Z2918 57)⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3319⟩,⟨⟨Z647,Z4085,Z647,Z647⟩,(R u21 Z1467 21),(R u37 Z2284 37),Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,Z908,Z1756,(R u116 Z2676 116)⟩,⟨⟨Z403,Z3931,Z403,Z403⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z536,Z4008,Z536,Z536⟩,Z1296,(R Z2168 u122 122),Z3372⟩,⟨⟨Z716,Z4107,Z716,Z716⟩,(R u32 Z1514 32),Z2348,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z780 32),(R Z4138 u124 124),(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1559 32),Z2380⟩,⟨⟨Z176,Z3833,Z176,Z176⟩,Z967,Z1818,(R Z2777 u56 56)⟩,⟨⟨Z473,Z3954,Z473,Z473⟩,(R u21 Z1140 21),Z2020,(R u57 Z3112 57)⟩,⟨⟨Z587,Z4037,Z587,Z587⟩,(R Z1362 u28 28),Z2230,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,Z810,(R u64 (R u32 Z1622 32) 64),(R u64 Z2454 64)⟩,⟨⟨(R Z270 u5 5),Z3874,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1876 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z497,Z3974,Z497,Z497⟩,(R u32 Z1187 32),Z2055,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,Z1428,Z2254,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3743,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z873 65) 85),Z1727,(R Z2564 u52 52)⟩,⟨⟨Z334,(R Z3915 u124 124),Z334,Z334⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z518,Z3994,Z518,Z518⟩,(R u57 Z1242 57),Z2117,Z3325⟩,⟨⟨(R Z670 u69 69),Z4089,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3546⟩⟩,⟨⟨⟨Z149,Z3783,Z149,Z149⟩,Z926,Z1762,(R u116 Z2683 116)⟩,⟨⟨(R u1 Z411 1),Z3935,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u57 Z2950 57)⟩,⟨⟨Z543,Z4014,Z543,Z543⟩,(R Z1312 u28 28),(R Z2191 u47 47),Z3390⟩,⟨⟨Z721,Z4114,Z721,Z721⟩,Z1519,Z2359,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z785 32),Z4143,(R u32 Z785 32),(R u32 Z785 32)⟩,(R Z1579 u63 63),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,Z980,(R Z1842 u52 52),(R u120 Z2794 120)⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R u121 Z3137 121)⟩,⟨⟨(R Z591 u28 28),Z4041,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1366 u28 28),Z2234,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,Z818,(R u37 (R u1 Z1666 1) 37),(R u111 Z2470 111)⟩,⟨⟨Z287,Z3897,Z287,Z287⟩,(R u116 Z1028 116),(R u37 (R Z1888 u5 5) 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z501,Z3979,Z501,Z501⟩,Z1194,(R u57 Z2067 57),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z617,(R Z4062 u124 124),Z617,Z617⟩,(R (R Z1446 u96 96) u124 124),Z2262,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,Z896,Z1734,(R Z2592 u122 122)⟩,⟨⟨Z359,Z3920,Z359,Z359⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1256,Z2139,Z3331⟩,⟨⟨Z681,(R Z4097 u124 124),Z681,Z681⟩,Z1500,Z2335,Z3560⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,Z932,Z1773,(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R u65 Z443 65),Z3941,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u57 Z2954 57)⟩,⟨⟨Z548,Z4021,Z548,Z548⟩,Z1326,(R Z2195 u47 47),Z3424⟩,⟨⟨Z736,Z4119,Z736,Z736⟩,Z1536,Z2366,Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3660,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u32 Z791 32),Z4149,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1596,(R u127 (R u111 Z2420 111) 127)⟩,⟨⟨Z190,Z3862,Z190,Z190⟩,Z986,(R u116 Z1856 116),Z2804⟩,⟨⟨Z484,Z3965,Z484,Z484⟩,(R u85 Z1157 85),Z2046,(R u64 Z3160 64)⟩,⟨⟨Z597,Z4045,Z597,Z597⟩,Z1384,Z2238,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z827 u96 96),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57)⟩,⟨⟨Z293,Z3901,Z293,Z293⟩,Z1036,(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z505,Z3984,Z505,Z505⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,(R u21 Z1456 21),(R Z2273 u124 124),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,Z901,Z1751,(R Z2616 u52 52)⟩,⟨⟨Z378,Z3924,Z378,Z378⟩,(R u21 Z1077 21),(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨Z530,Z4002,Z530,Z530⟩,(R u121 Z1274 121),Z2143,Z3341⟩,⟨⟨Z694,Z4103,Z694,Z694⟩,Z1510,Z2341,Z3568⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,Z944,Z1788,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z460,Z3945,Z460,Z460⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u57 Z3002 57)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,(R Z1337 u122 122),(R Z2220 u123 123),Z3432⟩,⟨⟨(R Z749 u47 47),Z4126,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1546,Z2370,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z4134,Z777,Z777⟩,(R u32 Z1554 32),Z2375⟩,⟨⟨Z172,Z3824,Z172,Z172⟩,Z957,Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z470,Z3951,Z470,Z470⟩,(R u21 Z1131 21),(R u111 (R u101 Z1999 101) 111),(R (R Z3076 u28 28) u52 52)⟩,⟨⟨Z566,Z4032,Z566,Z566⟩,Z1353,Z2227,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4158,Z804,Z804⟩,(R u64 (R u32 Z1610 32) 64),(R u111 Z2430 111)⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,Z995,(R u37 Z1873 37),(R u120 Z2838 120)⟩,⟨⟨Z492,Z3971,Z492,Z492⟩,(R u85 Z1169 85),Z2052,Z3183⟩,⟨⟨Z610,Z4053,Z610,Z610⟩,(R Z1393 u123 123),Z2250,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z849 1) 21),Z1723,Z2551⟩,⟨⟨Z309,Z3908,Z309,Z309⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R Z1229 u96 96),(R u121 Z2102 121),Z3321⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,Z1470,(R u37 Z2296 37),Z3534⟩⟩,⟨⟨⟨Z139,Z3776,Z139,Z139⟩,Z920,Z1758,(R u116 Z2677 116)⟩,⟨⟨Z404,Z3932,Z404,Z404⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R u57 Z2947 57)⟩,⟨⟨Z539,(R Z4011 u124 124),Z539,Z539⟩,(R Z1309 u28 28),(R Z2169 u122 122),Z3375⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,(R u32 Z1515 32),Z2353,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z781,Z4139,Z781,Z781⟩,(R u32 Z1561 32),(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨Z177,Z3835,Z177,Z177⟩,Z968,Z1822,(R u120 Z2790 120)⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,(R u21 Z1141 21),Z2022,(R u57 Z3124 57)⟩,⟨⟨(R Z588 u28 28),Z4038,(R Z588 u28 28),(R Z588 u28 28)⟩,(R Z1363 u28 28),Z2231,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,Z812,(R u64 (R u32 Z1626 32) 64),(R Z2457 u47 47)⟩,⟨⟨(R Z272 u5 5),Z3875,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨⟨Z498,Z3975,Z498,Z498⟩,Z1188,(R u120 Z2056 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z614,Z4058,Z614,Z614⟩,Z1434,Z2256,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z875 65) 85),Z1728,(R Z2565 u52 52)⟩,⟨⟨(R Z350 u69 69),Z3916,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,(R u57 Z1245 57),Z2128,Z3326⟩,⟨⟨Z671,Z4091,Z671,Z671⟩,(R u85 Z1482 85),(R u111 (R u101 Z2317 101) 111),Z3547⟩⟩,⟨⟨⟨Z150,Z3784,Z150,Z150⟩,Z927,Z1765,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u1 Z417 1),(R Z3937 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1102,(R u101 Z1940 101),(R u57 Z2951 57)⟩,⟨⟨Z544,Z4017,Z544,Z544⟩,Z1313,(R Z2192 u47 47),Z3399⟩,⟨⟨Z722,Z4115,Z722,Z722⟩,Z1525,Z2361,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z787 32),(R Z4145 u124 124),(R u32 Z787 32),(R u32 Z787 32)⟩,Z1591,(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z184,Z3858,Z184,Z184⟩,Z982,(R Z1843 u52 52),(R u120 Z2795 120)⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,(R u21 Z1145 21),Z2042,(R u121 Z3138 121)⟩,⟨⟨Z592,Z4042,Z592,Z592⟩,Z1367,Z2235,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,(R u37 (R u1 Z1672 1) 37),Z2472⟩,⟨⟨Z288,Z3898,Z288,Z288⟩,(R u116 Z1030 116),(R u101 Z1889 101),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z502,Z3981,Z502,Z502⟩,(R u32 Z1199 32),(R u57 Z2070 57),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1447,Z2264,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,Z1735,Z2594⟩,⟨⟨Z365,Z3921,Z365,Z365⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u57 Z2929 57)⟩,⟨⟨Z524,Z3999,Z524,Z524⟩,(R u121 Z1265 121),Z2140,Z3335⟩,⟨⟨Z684,(R Z4098 u124 124),Z684,Z684⟩,(R u32 Z1501 32),Z2336,Z3563⟩⟩,⟨⟨⟨Z157,Z3792,Z157,Z157⟩,Z936,Z1774,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u65 Z447 65),Z3942,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u57 Z2955 57)⟩,⟨⟨Z550,Z4022,Z550,Z550⟩,Z1328,(R Z2196 u47 47),Z3425⟩,⟨⟨Z741,(R Z4121 u124 124),Z741,Z741⟩,Z1543,Z2367,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u32 Z793 32),(R Z4151 u124 124),(R u32 Z793 32),(R u32 Z793 32)⟩,(R u127 Z1597 127),(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨Z192,Z3863,Z192,Z192⟩,Z988,(R u116 Z1858 116),Z2806⟩,⟨⟨Z486,Z3967,Z486,Z486⟩,(R u85 Z1158 85),(R u120 Z2047 120),Z3166⟩,⟨⟨Z600,(R Z4047 u124 124),Z600,Z600⟩,(R Z1389 u123 123),Z2239,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,Z830,(R u101 (R u65 Z1698 65) 101),Z2511⟩,⟨⟨(R Z298 u69 69),Z3904,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u57 Z2914 57)⟩,⟨⟨Z506,Z3985,Z506,Z506⟩,(R u120 Z1218 120),(R u57 Z2083 57),(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R Z643 u5 5),Z4082,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1458 21),(R Z2274 u124 124),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,Z903,Z1752,(R Z2618 u52 52)⟩,⟨⟨Z400,Z3926,Z400,Z400⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z531,Z4003,Z531,Z531⟩,(R u121 Z1277 121),(R Z2164 u122 122),Z3351⟩,⟨⟨Z695,Z4104,Z695,Z695⟩,(R u32 Z1511 32),Z2342,Z3569⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,Z945,Z1791,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z462,Z3947,Z462,Z462⟩,(R u85 Z1112 85),(R u111 (R u101 Z1986 101) 111),(R u57 Z3003 57)⟩,⟨⟨Z558,Z4027,Z558,Z558⟩,(R Z1338 u122 122),Z2223,Z3433⟩,⟨⟨(R Z750 u47 47),Z4128,(R Z750 u47 47),(R Z750 u47 47)⟩,(R Z1547 u96 96),Z2371,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,Z4135,Z778,Z778⟩,(R u32 Z1556 32),Z2376⟩,⟨⟨Z174,Z3825,Z174,Z174⟩,Z959,Z1814,Z2753⟩,⟨⟨Z471,Z3952,Z471,Z471⟩,(R u21 Z1132 21),Z2011,Z3105⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,Z1355,Z2228,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,Z4159,Z807,Z807⟩,(R u64 (R u32 Z1615 32) 64),Z2435⟩,⟨⟨Z262,Z3871,Z262,Z262⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1874 37),(R u120 Z2839 120)⟩,⟨⟨Z495,Z3972,Z495,Z495⟩,Z1180,(R u120 Z2053 120),Z3194⟩,⟨⟨Z611,Z4055,Z611,Z611⟩,Z1422,Z2251,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z862 65) 85),Z1724,(R Z2562 u52 52)⟩,⟨⟨(R Z323 u5 5),Z3909,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,Z1235,(R u121 Z2106 121),Z3322⟩,⟨⟨(R Z666 u69 69),Z4087,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1475 85),(R Z2299 u47 47),Z3543⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,Z923,Z1759,(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z405,Z3933,Z405,Z405⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z2948 57)⟩,⟨⟨Z541,(R Z4012 u124 124),Z541,Z541⟩,(R Z1310 u28 28),Z2170,Z3380⟩,⟨⟨Z719,(R Z4111 u124 124),Z719,Z719⟩,(R u32 Z1516 32),Z2356,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4141,Z782,Z782⟩,Z1565,(R u111 Z2412 111)⟩,⟨⟨Z178,Z3840,Z178,Z178⟩,Z970,Z1825,(R u120 Z2791 120)⟩,⟨⟨Z475,(R Z3958 u124 124),Z475,Z475⟩,(R u21 Z1142 21),Z2029,(R Z3129 u63 63)⟩,⟨⟨(R Z589 u28 28),Z4039,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1364 u28 28),Z2232,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R u32 (R Z1627 u28 28) 32),(R u111 Z2462 111)⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,(R u116 Z1024 116),(R u37 Z1880 37),(R u127 Z2850 127)⟩,⟨⟨Z499,Z3976,Z499,Z499⟩,(R u32 Z1190 32),(R u120 Z2057 120),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z615,Z4059,Z615,Z615⟩,(R (R Z1442 u96 96) u124 124),Z2258,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,Z883,Z1729,(R Z2567 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3918,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z520,Z3996,Z520,Z520⟩,(R u57 Z1248 57),Z2135,Z3327⟩,⟨⟨Z677,Z4092,Z677,Z677⟩,(R u85 Z1487 85),Z2329,Z3550⟩⟩,⟨⟨⟨Z151,Z3786,Z151,Z151⟩,Z929,Z1770,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u1 Z420 1),Z3938,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1103 85),Z1957,(R u57 Z2952 57)⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,(R Z1314 u28 28),(R Z2193 u47 47),Z3412⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,Z1532,Z2362,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z789 32),Z4146,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u127 Z1592 127),(R u111 Z2417 111)⟩,⟨⟨Z185,Z3859,Z185,Z185⟩,Z984,(R Z1844 u52 52),Z2796⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,Z1154,(R u120 Z2043 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z595,Z4043,Z595,Z595⟩,Z1368,Z2236,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z824 u96 96),(R u37 (R u1 Z1677 1) 37),(R Z2487 u128 128)⟩,⟨⟨Z289,Z3899,Z289,Z289⟩,(R u116 Z1031 116),(R u101 Z1890 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z503,Z3982,Z503,Z503⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R u64 Z3276 64)⟩,⟨⟨Z619,Z4079,Z619,Z619⟩,(R u21 Z1449 21),Z2267,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,Z1737,Z2610⟩,⟨⟨Z366,Z3922,Z366,Z366⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨Z525,Z4000,Z525,Z525⟩,(R u121 Z1268 121),Z2141,Z3337⟩,⟨⟨Z689,Z4099,Z689,Z689⟩,(R u32 Z1503 32),Z2339,Z3564⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,Z941,Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,(R u85 Z1109 85),(R u37 Z1962 37),(R u57 Z2956 57)⟩,⟨⟨Z554,Z4024,Z554,Z554⟩,Z1331,(R u111 Z2207 111),Z3427⟩,⟨⟨(R Z747 u47 47),Z4122,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1544,Z2368,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z794 32),Z4152,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u127 Z1598 127),(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨Z193,Z3864,Z193,Z193⟩,Z989,(R u116 Z1860 116),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z488,Z3968,Z488,Z488⟩,(R u85 Z1166 85),Z2048,(R u64 Z3172 64)⟩,⟨⟨Z603,Z4048,Z603,Z603⟩,(R Z1390 u123 123),Z2240,Z3496⟩⟩,⟨⟨⟨Z87,Z3721,Z87,Z87⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z300,Z3905,Z300,Z300⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u57 Z2916 57)⟩,⟨⟨Z507,Z3986,Z507,Z507⟩,(R u120 Z1221 120),(R u121 Z2093 121),Z3317⟩,⟨⟨(R Z644 u5 5),Z4083,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1462 21),(R Z2275 u124 124),Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,Z904,Z1753,(R Z2646 u123 123)⟩,⟨⟨Z401,Z3927,Z401,Z401⟩,(R u21 Z1079 21),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z532,Z4006,Z532,Z532⟩,Z1288,(R Z2166 u122 122),Z3352⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,(R u32 Z1512 32),Z2346,Z3570⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,Z946,Z1799,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z463,Z3948,Z463,Z463⟩,Z1128,(R u111 (R u101 Z1995 101) 111),(R u57 Z3013 57)⟩,⟨⟨Z560,Z4028,Z560,Z560⟩,(R Z1339 u122 122),Z2224,Z3436⟩,⟨⟨(R u111 Z757 111),(R Z4130 u124 124),(R u111 Z757 111),(R u111 Z757 111)⟩,(R Z1548 u96 96),Z2372,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,Z4136,Z779,Z779⟩,(R u32 Z1558 32),Z2377⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,Z962,Z1817,Z2771⟩,⟨⟨Z472,Z3953,Z472,Z472⟩,(R u21 Z1133 21),Z2016,(R u57 Z3111 57)⟩,⟨⟨(R Z586 u28 28),Z4036,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1358,Z2229,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R Z4165 u124 124),Z808,Z808⟩,(R u64 (R u32 Z1621 32) 64),(R u64 Z2447 64)⟩,⟨⟨(R Z269 u5 5),Z3872,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1875 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z496,Z3973,Z496,Z496⟩,Z1182,(R u120 Z2054 120),Z3204⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1423,Z2253,Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R u65 Z868 65) 85),Z1726,(R Z2563 u52 52)⟩,⟨⟨Z333,Z3913,Z333,Z333⟩,(R u85 Z1060 85),Z1905,(R u57 Z2922 57)⟩,⟨⟨Z517,Z3993,Z517,Z517⟩,(R u57 Z1239 57),Z2112,Z3323⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1478 85),(R u111 (R u101 Z2304 101) 111),Z3545⟩⟩,⟨⟨⟨Z147,Z3782,Z147,Z147⟩,Z924,Z1761,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u1 Z408 1),Z3934,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u57 Z2949 57)⟩,⟨⟨Z542,Z4013,Z542,Z542⟩,(R Z1311 u28 28),Z2179,Z3388⟩,⟨⟨Z720,Z4112,Z720,Z720⟩,Z1518,Z2358,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z783 32),Z4142,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1570,(R u111 Z2413 111)⟩,⟨⟨Z181,Z3841,Z181,Z181⟩,Z971,(R Z1839 u52 52),(R u120 Z2793 120)⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,(R u21 Z1143 21),(R Z2034 u56 56),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z590 u28 28),Z4040,(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1365 u28 28),Z2233,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,Z816,Z1659,(R u111 Z2465 111)⟩,⟨⟨Z286,Z3895,Z286,Z286⟩,(R u116 Z1025 116),(R u37 Z1885 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z500,(R Z3978 u124 124),Z500,Z500⟩,(R u32 Z1193 32),Z2064,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,(R (R Z1445 u96 96) u124 124),Z2260,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,Z894,Z1732,Z2586⟩,⟨⟨Z353,Z3919,Z353,Z353⟩,(R u85 Z1068 85),(R u37 Z1909 37),(R u57 Z2927 57)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,(R u57 Z1251 57),Z2138,Z3328⟩,⟨⟨Z678,Z4094,Z678,Z678⟩,Z1496,Z2330,Z3559⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,Z930,Z1771,(R u116 Z2689 116)⟩,⟨⟨(R u65 Z434 65),Z3940,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),Z1958,(R u57 Z2953 57)⟩,⟨⟨Z547,Z4020,Z547,Z547⟩,Z1319,Z2194,Z3417⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,Z1533,Z2365,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z4148,Z790,Z790⟩,(R u127 Z1595 127),(R u127 (R u111 Z2418 111) 127)⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,Z985,Z1848,Z2799⟩,⟨⟨Z480,Z3964,Z480,Z480⟩,(R u85 Z1156 85),(R u120 Z2045 120),Z3158⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,Z1373,Z2237,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z826 u96 96),(R u37 (R u1 Z1678 1) 37),Z2488⟩,⟨⟨Z291,Z3900,Z291,Z291⟩,(R u116 Z1035 116),(R u101 Z1891 101),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z504,Z3983,Z504,Z504⟩,Z1214,(R u57 Z2076 57),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,(R u21 Z1452 21),(R Z2270 u124 124),Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,Z899,Z1749,(R Z2615 u52 52)⟩,⟨⟨Z377,Z3923,Z377,Z377⟩,Z1076,(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z528,Z4001,Z528,Z528⟩,(R u121 Z1271 121),Z2142,Z3339⟩,⟨⟨Z690,Z4100,Z690,Z690⟩,Z1507,Z2340,Z3566⟩⟩,⟨⟨⟨Z159,Z3813,Z159,Z159⟩,Z943,Z1785,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u57 Z3001 57)⟩,⟨⟨Z555,Z4025,Z555,Z555⟩,(R Z1336 u122 122),(R u111 Z2214 111),Z3428⟩,⟨⟨(R Z748 u47 47),Z4124,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1545,Z2369,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z796 32),(R Z4156 u124 124),(R u32 Z796 32),(R u32 Z796 32)⟩,(R u127 Z1599 127),(R u127 (R u111 Z2427 111) 127)⟩,⟨⟨Z247,Z3865,Z247,Z247⟩,Z990,(R u116 Z1861 116),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z489,Z3969,Z489,Z489⟩,(R u85 Z1167 85),(R u120 Z2049 120),(R u64 Z3174 64)⟩,⟨⟨Z606,Z4051,Z606,Z606⟩,(R Z1391 u123 123),Z2242,Z3498⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2537⟩,⟨⟨Z305,Z3906,Z305,Z305⟩,(R u21 Z1048 21),(R u101 Z1896 101),(R u57 Z2917 57)⟩,⟨⟨Z510,Z3989,Z510,Z510⟩,(R u120 Z1224 120),(R u121 Z2096 121),Z3318⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,(R u21 Z1464 21),Z2276,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,Z906,Z1755,(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z402,Z3928,Z402,Z402⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z533,Z4007,Z533,Z533⟩,Z1294,(R Z2167 u122 122),Z3359⟩,⟨⟨Z709,Z4106,Z709,Z709⟩,(R u32 Z1513 32),Z2347,Z3572⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,Z954,Z1800,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z3949,Z466,Z466⟩,Z1129,(R u101 Z1997 101),(R u57 Z3014 57)⟩,⟨⟨Z564,Z4029,Z564,Z564⟩,(R Z1340 u122 122),Z2225,Z3437⟩,⟨⟨(R u111 Z763 111),Z4131,(R u111 Z763 111),(R u111 Z763 111)⟩,(R Z1550 u96 96),Z2373,Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
