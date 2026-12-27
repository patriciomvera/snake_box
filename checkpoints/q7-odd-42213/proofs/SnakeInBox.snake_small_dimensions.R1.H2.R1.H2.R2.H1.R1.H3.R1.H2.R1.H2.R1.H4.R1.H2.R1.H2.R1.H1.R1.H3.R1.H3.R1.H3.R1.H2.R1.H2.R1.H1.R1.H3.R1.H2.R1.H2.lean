import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 745549) (lf 12080930868) (lf 9518817198302440767492)) (node (lf 118209782145171) (lf 136903762026697) (lf 14362001475) (lf 118209782145171)) (node (lf 1417379) (lf 16040911023) (lf 1417379) (lf 1417379)) (node (lf 68723839311925) (lf 3227907) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1543577607) (lf 14027448519) (lf 16912449571) (lf 1543577607)) (node (lf 85837127663781805736230924) (lf 123709555343520) (lf 126458065109076) (lf 85837127663781805736230924)) (node (lf 8707709976289488437388) (lf 2056403) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12953575599) (lf 3506485) (lf 12953575599) (lf 12953575599))) (node (node (lf 95118293082253) (lf 14698586323) (lf 105565196386356) (lf 95118293082253)) (node (lf 88521357631641) (lf 1044962122311188646) (lf 136354877866086) (lf 88521357631641)) (node (lf 1387141674136010772) (lf 843863) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1728707) (lf 3506533) (lf 1728707) (lf 1728707))) (node (node (lf 117110136283283) (lf 118761685926086) (lf 136351656640566) (lf 117110136283283)) (node (lf 1351717) (lf 15638012073) (lf 1351717) (lf 1351717)) (node (lf 12148088985) (lf 1139548161054703804) (lf 12148088985) (lf 12148088985)) (node (lf 127008023060679) (lf 123155503644696) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1335431) (lf 1695939) (lf 12886237248) (lf 1335431)) (node (lf 1253401) (lf 9150593986187708924056) (lf 15436636262) (lf 1253401)) (node (lf 1532079) (lf 16040960209) (lf 1532079) (lf 1532079)) (node (lf 139100906021021) (lf 3547567) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13355901063) (lf 1712209) (lf 12886278208) (lf 13355901063)) (node (lf 52228882915351) (lf 1603340847951945796) (lf 123159664394326) (lf 52228882915351)) (node (lf 12819226791) (lf 16712114405) (lf 12819226791) (lf 12819226791)) (node (lf 12819292335) (lf 3408201) (lf 12819292335) (lf 12819292335))) (node (node (lf 7674638256168252850312) (lf 1744981) (lf 123157382692916) (lf 7674638256168252850312)) (node (lf 123705863954577) (lf 66527500738633) (lf 138555109113976) (lf 123705863954577)) (node (lf 12819292311) (lf 16712114409) (lf 12819292311) (lf 12819292311)) (node (lf 125907840344261) (lf 3416479) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 117110136283269) (lf 118211594469526) (lf 109964048269376) (lf 117110136283269)) (node (lf 125906229469349) (lf 2056427) (lf 125906229469349) (lf 125906229469349)) (node (lf 16711688361) (lf 2048238) (lf 16711688361) (lf 16711688361)) (node (lf 8486430125394151096454) (lf 11275567132) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 873787397950718084) (lf 1053962173398220994) (lf 14362632278) (lf 873787397950718084)) (node (lf 1261025489527668744) (lf 53332555767837) (lf 16913031292) (lf 1261025489527668744)) (node (lf 3020201997) (lf 1071986469257216176) (lf 3020201997) (lf 3020201997)) (node (lf 139100905971885) (lf 3490073) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 40133852274697) (lf 15101206735) (lf 14228455508) (lf 40133852274697)) (node (lf 1318945) (lf 8707908163813707907236) (lf 138552827412566) (lf 1318945)) (node (lf 12953460909) (lf 16980549845) (lf 12953460909) (lf 12953460909)) (node (lf 1581121) (lf 3490133) (lf 1581121) (lf 1581121))) (node (node (lf 10403111059) (lf 1531274456545656852) (lf 105565330604086) (lf 10403111059)) (node (lf 123708011454621) (lf 15638257833) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711606453) (lf 16980598971) (lf 16711606453) (lf 16711606453)) (node (lf 125908377247941) (lf 136349106503696) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 30238247673875) (lf 123709622509769) (lf 125357211287616) (lf 30238247673875)) (node (lf 127005338443943) (lf 15906676909) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819341499) (lf 8389599329) (lf 12819341499) (lf 12819341499)) (node (lf 12101532530700077023300) (lf 136349911810076) (lf 12101532530700077023300) (lf 12101532530700077023300)))) (node (node (node (lf 13221601413) (lf 15906513101) (lf 15436374118) (lf 13221601413)) (node (lf 120407194837147) (lf 12986944728738600452128) (lf 136352864600136) (lf 120407194837147)) (node (lf 12684992677) (lf 2056437) (lf 12684992677) (lf 12684992677)) (node (lf 9298023808194401697948) (lf 3178789) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 110511187370117) (lf 14027432081) (lf 15436415078) (lf 110511187370117)) (node (lf 18143888220177) (lf 128108608413863) (lf 138553498501216) (lf 18143888220177)) (node (lf 12550840499) (lf 16443416757) (lf 12550840499) (lf 12550840499)) (node (lf 869299194305052832) (lf 3408225) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 46732801155093) (lf 1098997070630109332) (lf 116560447045686) (lf 46732801155093)) (node (lf 1351843) (lf 136904835899593) (lf 1351843) (lf 1351843)) (node (lf 16711606441) (lf 2072701) (lf 16711606441) (lf 16711606441)) (node (lf 8412670170696942895236) (lf 98966247473176) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 30238247673863) (lf 119311441666201) (lf 138551351017536) (lf 30238247673863)) (node (lf 11879653543) (lf 139104127393965) (lf 11879653543) (lf 11879653543)) (node (lf 12819325083) (lf 211114555015264) (lf 12819325083) (lf 12819325083)) (node (lf 8560262138234951729288) (lf 13087522846) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1335429) (lf 1695949) (lf 12214255651) (lf 1335429)) (node (lf 118208171532423) (lf 119311307448473) (lf 14362894422) (lf 118208171532423)) (node (lf 1532077) (lf 1958095) (lf 1532077) (lf 1532077)) (node (lf 68723570810909) (lf 3252619) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 13355786375) (lf 16040730831) (lf 16912769148) (lf 13355786375)) (node (lf 103914654638235) (lf 123709555343520) (lf 15772319828) (lf 103914654638235)) (node (lf 1433647) (lf 1859795) (lf 1433647) (lf 1433647)) (node (lf 12953575583) (lf 3522869) (lf 12953575583) (lf 12953575583))) (node (node (lf 26939175837705) (lf 14295916691) (lf 12080144436) (lf 26939175837705)) (node (lf 106113677910173) (lf 1071984270166769830) (lf 138553901154406) (lf 106113677910173)) (node (lf 1387141674136010772) (lf 843831) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1859779) (lf 3482023) (lf 1859779) (lf 1859779))) (node (node (lf 117108257235077) (lf 118761685926038) (lf 138550679928886) (lf 117108257235077)) (node (lf 10773132750418740527108) (lf 1941739) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16711590057) (lf 139105000128700) (lf 16711590057) (lf 16711590057)) (node (lf 118210990497927) (lf 136349643374616) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 1597575) (lf 1794255) (lf 1597603) (lf 1597575)) (node (lf 1261025489527685140) (lf 137453652033690) (lf 16643981379) (lf 1261025489527685140)) (node (lf 1532067) (lf 15906709713) (lf 1532067) (lf 1532067)) (node (lf 139101174472885) (lf 3178761) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13356032135) (lf 53331750363153) (lf 1376323) (lf 13356032135)) (node (lf 88521357615255) (lf 1603338648727093284) (lf 126458199326806) (lf 88521357615255)) (node (lf 16040583343) (lf 16712114389) (lf 16040583343) (lf 16040583343)) (node (lf 12819292319) (lf 3391829) (lf 12819292319) (lf 12819292319))) (node (node (lf 7674638256168252833928) (lf 186923151433796) (lf 126455917625396) (lf 7674638256168252833928)) (node (lf 123708011454623) (lf 15638257893) (lf 123708011454623) (lf 123708011454623)) (node (lf 12282290327) (lf 136905574121688) (lf 12282290327) (lf 12282290327)) (node (lf 125908377215173) (lf 3244417) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 6641530511650192507012) (lf 123709622509781) (lf 116561118134336) (lf 6641530511650192507012)) (node (lf 125906229502117) (lf 1941613) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711688345) (lf 16779165886) (lf 16711688345) (lf 16711688345)) (node (lf 8486466154191170060422) (lf 98966515908636) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 872488965) (lf 5436448781) (lf 15033720928) (lf 872488965)) (node (lf 10805780631) (lf 68725718556701) (lf 117661166649416) (lf 10805780631)) (node (lf 7315234853) (lf 130857723101360) (lf 7315234853) (lf 7315234853)) (node (lf 139100905971869) (lf 3522841) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 9740205138888510980100) (lf 123709085556937) (lf 14362673238) (lf 9740205138888510980100)) (node (lf 18144022437905) (lf 9003056068993060733092) (lf 125359358771296) (lf 18144022437905)) (node (lf 12953460905) (lf 16980549813) (lf 12953460905) (lf 12953460905)) (node (lf 11806208975238779502624) (lf 3539285) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 46730922074131) (lf 1531274456545656852) (lf 12214362166) (lf 46730922074131)) (node (lf 123708011454617) (lf 16712016101) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953510057) (lf 2056411) (lf 12953510057) (lf 12953510057)) (node (lf 125908377182341) (lf 85772107743256) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 17044108140551) (lf 136904298930391) (lf 126456722931776) (lf 17044108140551)) (node (lf 127005875314855) (lf 16980484301) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685107355) (lf 8389599297) (lf 12685107355) (lf 12685107355)) (node (lf 12101532530700077006856) (lf 10940039198) (lf 12101532530700077006856) (lf 12101532530700077006856)))) (node (node (node (lf 11074183301) (lf 15906480325) (lf 1925283) (lf 11074183301)) (node (lf 120409073885339) (lf 15101264080) (lf 138551887888456) (lf 120409073885339)) (node (lf 15906218149) (lf 2007267) (lf 15906218149) (lf 15906218149)) (node (lf 9298023808193998979228) (lf 3309867) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 110512261111941) (lf 15101206729) (lf 16644374648) (lf 110512261111941)) (node (lf 35736342732825) (lf 131407143297191) (lf 15772450916) (lf 35736342732825)) (node (lf 12550856883) (lf 991335) (lf 12550856883) (lf 12550856883)) (node (lf 565315) (lf 3514795) (lf 565315) (lf 565315))) (node (node (lf 46732801187861) (lf 9002984002601856041108) (lf 117659958689846) (lf 46732801187861)) (node (lf 1368227) (lf 128108474212521) (lf 1368227) (lf 1368227)) (node (lf 16711606425) (lf 8389501021) (lf 16711606425) (lf 16711606425)) (node (lf 8412670172895966150788) (lf 105563317338136) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 118207768879251) (lf 123709622493385) (lf 13423370312) (lf 118207768879251)) (node (lf 8560081976655523119240) (lf 9298226494919463764140) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16845856923) (lf 3162371) (lf 16845856923) (lf 16845856923)) (node (lf 8560262142083443769480) (lf 136350046027806) (lf 8560262142083443769480) (lf 8560262142083443769480))))) (node (node (node (node (lf 1597573) (lf 1679555) (lf 12215148598) (lf 1597573)) (node (lf 6715326495144419672198) (lf 136903762026649) (lf 15033983072) (lf 6715326495144419672198)) (node (lf 1925293) (lf 1958063) (lf 1925293) (lf 1925293)) (node (lf 139101174472891) (lf 3293443) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13355835527) (lf 16040714439) (lf 12080971828) (lf 13355835527)) (node (lf 1302559) (lf 15504023779) (lf 136353669906516) (lf 1302559)) (node (lf 11879702695) (lf 1126034062429536434) (lf 11879702695) (lf 11879702695)) (node (lf 12819325111) (lf 3522881) (lf 12819325111) (lf 12819325111))) (node (node (lf 44531361882121) (lf 14698602707) (lf 13087703092) (lf 44531361882121)) (node (lf 123705863954589) (lf 1908841) (lf 16643981419) (lf 123705863954589)) (node (lf 1499191) (lf 712759) (lf 1499191) (lf 1499191)) (node (lf 1613893) (lf 3449251) (lf 1613893) (lf 1613893))) (node (node (lf 117110136316053) (lf 972895731106496662) (lf 12885450816) (lf 117110136316053)) (node (lf 95119098552453) (lf 1958123) (lf 95119098552453) (lf 95119098552453)) (node (lf 16711590041) (lf 139105000063164) (lf 16711590041) (lf 16711590041)) (node (lf 127008023109831) (lf 138548666662936) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1335443) (lf 1925327) (lf 13423108168) (lf 1335443)) (node (lf 1261021641035644936) (lf 53332555767885) (lf 16644595832) (lf 1261021641035644936)) (node (lf 1053944579064430754) (lf 130857723298000) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 106115557073053) (lf 3178765) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1122313) (lf 123709085573321) (lf 1597608) (lf 1122313)) (node (lf 105014166282395) (lf 9003074085041039229124) (lf 15772336214) (lf 105014166282395)) (node (lf 11879702697) (lf 16712114357) (lf 11879702697) (lf 11879702697)) (node (lf 12819226783) (lf 3424597) (lf 12819226783) (lf 12819226783))) (node (node (lf 1812127763) (lf 186923151433748) (lf 136351522422836) (lf 1812127763)) (node (lf 123705863938201) (lf 16712016103) (lf 123705863938201) (lf 123705863938201)) (node (lf 855784546461073558) (lf 2072827) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 117111478853765) (lf 11275468816) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1237015) (lf 119311441764553) (lf 117660629778496) (lf 1237015)) (node (lf 125906229436549) (lf 16980484325) (lf 125906229436549) (lf 125906229436549)) (node (lf 16711491737) (lf 2048190) (lf 16711491737) (lf 16711491737)) (node (lf 8486466157489704943750) (lf 105563585773596) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 2483101701) (lf 5167947789) (lf 15302156388) (lf 2483101701)) (node (lf 32437673631771) (lf 12913148743045081579550) (lf 123158724870216) (lf 32437673631771)) (node (lf 12685025453) (lf 130857454665904) (lf 12685025453) (lf 12685025453)) (node (lf 139100905906333) (lf 3440925) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 110511187370119) (lf 14027432137) (lf 15033761888) (lf 110511187370119)) (node (lf 35736342749209) (lf 9003074085041038983332) (lf 126458870415456) (lf 35736342749209)) (node (lf 11879653521) (lf 16443547861) (lf 11879653521) (lf 11879653521)) (node (lf 12953575613) (lf 3211615) (lf 12953575613) (lf 12953575613))) (node (node (lf 29139004497941) (lf 1098997070630109380) (lf 13087719478) (lf 29139004497941)) (node (lf 8265006124671624773784) (lf 15638241481) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16711688375) (lf 2056379) (lf 16711688375) (lf 16711688375)) (node (lf 7822338331541218279556) (lf 10939990040) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 30238650343447) (lf 123709622509721) (lf 15772155968) (lf 30238650343447)) (node (lf 6715398561535624495238) (lf 16980484269) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16845873339) (lf 8389402689) (lf 16845873339) (lf 16845873339)) (node (lf 119311039013063) (lf 11275583518) (lf 119311039013063) (lf 119311039013063)))) (node (node (node (lf 13221666949) (lf 13758931085) (lf 16643981347) (lf 13221666949)) (node (lf 837756402579759250) (lf 15101264032) (lf 117661971955796) (lf 837756402579759250)) (node (lf 12684992653) (lf 2007251) (lf 12684992653) (lf 12684992653)) (node (lf 12953575611) (lf 3391797) (lf 12953575611) (lf 12953575611))) (node (node (lf 7379382255801213173892) (lf 15101206673) (lf 16912810108) (lf 7379382255801213173892)) (node (lf 35736342700049) (lf 1071984270166999238) (lf 136354743648356) (lf 35736342700049)) (node (lf 1482805) (lf 991319) (lf 1482805) (lf 1482805)) (node (lf 1614019) (lf 3391845) (lf 1614019) (lf 1614019))) (node (node (lf 117108257235091) (lf 1098997070629994644) (lf 123157516910646) (lf 117108257235091)) (node (lf 1466531) (lf 16712016073) (lf 1466531) (lf 1466531)) (node (lf 12953493673) (lf 68726792364093) (lf 12953493673) (lf 12953493673)) (node (lf 1630279) (lf 10201096216) (lf 1630279) (lf 1630279))) (node (node (lf 118208171548823) (lf 136904298930389) (lf 14227767363) (lf 118208171548823)) (node (lf 10994736881380318609442) (lf 1958119) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349)) (node (lf 8560262142083443753096) (lf 1376291) (lf 8560262142083443753096) (lf 8560262142083443753096))))) (node (node (node (node (lf 1204359) (lf 1794253) (lf 12885426211) (lf 1204359)) (node (lf 7895918115861830975622) (lf 136904298930377) (lf 15302418532) (lf 7895918115861830975622)) (node (lf 1433763) (lf 16040911055) (lf 1433763) (lf 1433763)) (node (lf 139100906021045) (lf 3416479) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11208417415) (lf 13893165199) (lf 12215189558) (lf 11208417415)) (node (lf 34636696870935) (lf 8634112179769926238370) (lf 138552693194836) (lf 34636696870935)) (node (lf 12819243183) (lf 16980582645) (lf 12819243183) (lf 12819243183)) (node (lf 12819325087) (lf 3547567) (lf 12819325087) (lf 12819325087))) (node (node (lf 97317584773257) (lf 14430134419) (lf 117659824472116) (lf 97317584773257)) (node (lf 123705863954585) (lf 57731273498697) (lf 16644923512) (lf 123705863954585)) (node (lf 12819292327) (lf 2039929) (lf 12819292327) (lf 12819292327)) (node (lf 55531042054213) (lf 3219847) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 117108525670533) (lf 118761685827734) (lf 13087801408) (lf 117108525670533)) (node (lf 125905692598437) (lf 1925347) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953395353) (lf 139104597409980) (lf 12953395353) (lf 12953395353)) (node (lf 7896134315035445444742) (lf 10940022812) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 1597587) (lf 1794243) (lf 14228414548) (lf 1597587)) (node (lf 1261025489527685128) (lf 68725987057749) (lf 16912449603) (lf 1261025489527685128)) (node (lf 3288702989) (lf 130857723297968) (lf 3288702989) (lf 3288702989)) (node (lf 139101174472877) (lf 3408153) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 40133852209157) (lf 14027448521) (lf 13423149128) (lf 40133852209157)) (node (lf 855771900802187414) (lf 9003074085041039229092) (lf 136353804124246) (lf 855771900802187414)) (node (lf 11879686313) (lf 16980549861) (lf 11879686313) (lf 11879686313)) (node (lf 7084410014100092207262) (lf 3473749) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 10134659219) (lf 186922681532436) (lf 138550545711156) (lf 10134659219)) (node (lf 123705863938193) (lf 15638257865) (lf 123705863938193) (lf 123705863938193)) (node (lf 12282405033) (lf 16980599003) (lf 12282405033) (lf 12282405033)) (node (lf 125907571875973) (lf 105562780467216) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 17044108140563) (lf 136903762043093) (lf 123158187999296) (lf 17044108140563)) (node (lf 6641602578041397330052) (lf 15906676941) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864791196094234776) (lf 1949886) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1646665) (lf 13087506460) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13221568645) (lf 14027432133) (lf 15435874339) (lf 13221568645)) (node (lf 102815008792731) (lf 1843297) (lf 126457259802696) (lf 102815008792731)) (node (lf 15906250925) (lf 129757943038128) (lf 15906250925) (lf 15906250925)) (node (lf 7084401006900703232156) (lf 3522845) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 110512261111943) (lf 15101206733) (lf 15302197348) (lf 110512261111943)) (node (lf 53328528793625) (lf 1892455) (lf 136354475212896) (lf 53328528793625)) (node (lf 7084346957107568115856) (lf 16443547829) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12953575585) (lf 3318163) (lf 12953575585) (lf 12953575585))) (node (node (lf 46731190542357) (lf 972894631594852500) (lf 109963377180726) (lf 46731190542357)) (node (lf 303139) (lf 15638241449) (lf 303139) (lf 303139)) (node (lf 12282306713) (lf 16846119099) (lf 12282306713) (lf 12282306713)) (node (lf 8412634141899923931268) (lf 11275534360) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 47830836387863) (lf 136903762043081) (lf 136352327729216) (lf 47830836387863)) (node (lf 8486322024707295297670) (lf 15906480301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819325107) (lf 8120967233) (lf 12819325107) (lf 12819325107)) (node (lf 8560262142083443769540) (lf 105563719991326) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 13221798021) (lf 1062963875027648652) (lf 16644333688) (lf 13221798021)) (node (lf 85837127663781805736280084) (lf 15101198496) (lf 123159530176596) (lf 85837127663781805736280084)) (node (lf 15906349229) (lf 2056419) (lf 15906349229) (lf 15906349229)) (node (lf 12953575607) (lf 3424565) (lf 12953575607) (lf 12953575607))) (node (node (lf 9887797121270329483268) (lf 14430150867) (lf 100067638165556) (lf 9887797121270329483268)) (node (lf 53330676293657) (lf 1071984270166999206) (lf 138553766936676) (lf 53330676293657)) (node (lf 169328817643540) (lf 991287) (lf 169328817643540) (lf 169328817643540)) (node (lf 1630403) (lf 3457381) (lf 1630403) (lf 1630403))) (node (node (lf 117108525670547) (lf 1761367) (lf 126456051843126) (lf 117108525670547)) (node (lf 1859747) (lf 16712016041) (lf 1859747) (lf 1859747)) (node (lf 16711688373) (lf 139105000128748) (lf 16711688373) (lf 16711688373)) (node (lf 113812943986823) (lf 13087473688) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 118208171532435) (lf 123709622493337) (lf 14228676692) (lf 118208171532435)) (node (lf 1433773) (lf 16040911055) (lf 1433773) (lf 1433773)) (node (lf 35738221977629) (lf 3195139) (lf 35738221977629) (lf 35738221977629)) (node (lf 647245) (lf 1376419) (lf 647245) (lf 647245))))))
set_option maxRecDepth 65536 in
private def p2722931 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6760ce81a10219 0xd920d0c3c90779 0x4fa1b2c3670632 0xc6c15a436780b2) (w 0xc841b442b18562 0xbb400e81d6856b 0xd3c1af825504b2 0x95a1dec2410662)) (q (w 0xd7a12bc25d063a 0x132e198825d869a 0x73603481cd04b5 0x10a2266c055027d) (w 0x972267c47702da 0xccc26444d1864e 0xa0423544d3865a 0xd8a26ac47708d2))) (q (q (w 0x5b421244d7869a 0xe7c1e2839489b3 0x13760b584ce89b7 0x133c26e81670875) (w 0x137611d829a899f 0xd2a26fc3270695 0x59421d44e18656 0x6441b1416582c2)) (q (w 0xf141cf44e3869a 0x13960d1836c873f 0xab2273c3c90755 0xb6c15644e985da) (w 0x28426d814089d7 0x136e0f082648283 0xeb61ca83c50759 0x99a1e2c34d06c1)))) (q (q (q (w 0x8ec15141e383c6 0xcb4193844e84cf 0x13b61768364865b 0xd8a277c31d04c9) (w 0xe72278c1930666 0x123400844f38792 0x5b4230448d883e 0xbcc1b244f582ae)) (q (w 0x13e61dd83a089ef 0x69408644fb8762 0xec61dd83b089fb 0xa2a063c0c70539) (w 0xe6c07e44ff869e 0xfcc1fc801081fb 0xfce0b684328737 0xc921fcc1cb0565))) (q (q (w 0xd341b4435786ae 0x61c0c8810c8a03 0x26604c828a830f 0x6460c481950219) (w 0x92e1c383ab0495 0x9321c3c34f0649 0x11a21d5c29100b6 0x10ca281c471038e)) (q (w 0xbdc108450582d2 0x6fc18a830f0442 0x3d408680f90a0f 0xba41a983550252) (w 0xac06d836906de 0xdba07ac2bb0572 0x45c18642b9828e 0xae407a4117862a))))) (q (q (q (q (w 0x9bc1a540f58576 0x45c17d42b98656 0xd5408642bb861a 0xe4e1c483928a13) (w 0x21f5c05707d5 0xab21c0c3830702 0x25c05743838652 0x2be1228356812f)) (q (w 0xe8a078c0f10219 0x5a421243578712 0xe8e1a983688713 0xe761ce83c9071d) (w 0xfaa1e4c1a10751 0x10409043eb80b2 0x1436273838e8a17 0xdee1be837b0001))) (q (q (w 0x22a1bec2e90a11 0x932284c24d0a1a 0xd341b5450f8a1a 0x144e0e982b28a23) (w 0x13e61c884f9027d 0x66a28ac1d304ad 0x13820ccc1990206 0xa1c21a419b850a)) (q (w 0xacc10d82ae8a2f 0xc5410c830e8a33 0x3400480868a37 0x1476149824c810f) (w 0xdb228fc24504c1 0x13ec1284521833e 0xefe1e183be84a3 0xe920d4c1a909f9)))) (q (q (q (w 0x8f402543a5874e 0x63c0c2810c8097 0xf0e02d851c830b 0xdf227ec2a50579) (w 0x14761b7836d060a 0xdf408681a706d9 0x126c0e384be8a47 0x7b60df81ec8a4b)) (q (w 0xa9a0f4c1bf03d1 0x6fc0f342a78386 0x76e0de81da83cf 0x75a0eac1bd03a9) (w 0x6f40ec41d7837a 0x3de06d80f683b3 0xbea0f5c1bf03d5 0x36407742e385c6))) (q (q (w 0x35e06b80e281df 0x78a071c33309c5 0xcd41fc40838106 0xbee19a851283c7) (w 0xef2082c1050a0d 0xe1400043bd841e 0x61bf8000870b 0xe5a1bfc3bb0721)) (q (w 0xf1c0004391874e 0xe161db83848003 0x42104c2090021 0x6f400841c18382) (w 0x6fe0df8010837b 0x420e1c1c30021 0x83c0084205840a 0xe5e2168010841f)))))) (q (q (q (q (q (w 0x421d3c4870021 0x11fc00843b788f6 0xf1e23380108777 0x421fcc4910021) (w 0x1154008442d8906 0x119e244801088ab 0x421efc3df0021 0x1114008447b890a)) (q (w 0x461f78010888b 0x842007c00f0421 0x1410843ef8816 0x2e0058210800b) (w 0xa9a108c41b07dd 0x37c0e142a781be 0xe5e1ff83968387 0xeda1d3c415074d))) (q (q (w 0x103c1dd43b7881a 0xf1e20483c68777 0x10b21f7c42307f1 0x101422a43f98822) (w 0x105620c84668817 0x11ea1efc3d507bd 0x1004222441b8826 0x461f38010885b)) (q (w 0x7f2103c2070779 0x12321dec2d50396 0x131c002800b001e 0xbbc11b830c87cf) (w 0x111608f8362861b 0x14041b6812b035d 0x8c414d4455869a 0x12fc164849a88cf)))) (q (q (q (w 0xbf407982be8593 0x11fe02b825288f7 0x244241c50d04a5 0x121e279813e890b) (w 0x992244c34d06d9 0x91404c44918642 0x22a263c34f0133 0x932029c05300de)) (q (w 0x1d428444e389ce 0xd461a8836289e7 0x14005800f078d 0x73619c81cc8a0f) (w 0x14020d5c1ab0911 0xbf418a450d85fa 0x149e17e836e8a27 0x7ca294c01f0379))) (q (q (w 0x2c1d341f38456 0xb0a115c005001e 0x364294452b85fa 0x11d623a85068a53) (w 0x141e1bb837108f1 0x6e2296c3030a01 0x68c061851d0262 0x6e617e82be8187)) (q (w 0x3c002800b07f1 0x8fc13044ad895a 0x14c60ce851c8a5f 0x14ce117823507cd) (w 0x1224280812b0a45 0xc7c15f453581c6 0x14de16682fd06d2 0x3d41b4831f0579))))) (q (q (q (q (w 0x3d6166853705fa 0x96229bc1ad0a39 0xda229cc23f04de 0x118a172c2e505d2) (w 0xb9c15342e9851e 0x7ec00b81f6854f 0xb9e030825a802f 0x132a15dc3030575)) (q (w 0x6b41b5453b85e6 0xc40f9453d860a 0xc4617e831083e7 0xaf206bc11301ad) (w 0x11ea089c2fd059e 0xbb41af447b85a2 0xd601a81c08a7f 0x3ae17880eb055d))) (q (q (w 0x10f22a0c2a5055d 0x71c23f454386ea 0x151611d831688ff 0x99a2a3c1c704a5) (w 0x5b4215454984e2 0xe841bf808a8a97 0x7412c437f827e 0x1536195801d84aa)) (q (w 0x110a241c4830115 0x2c414e454f82c6 0x154614384dc8163 0x154e02b829104a5) (w 0x2122aac4fb027d 0x9c414d455780a2 0xcfc22945598476 0x8f414f455b8916)))) (q (q (q (w 0x157e17e83688abb 0x4fa2b0c30306dd 0x46c077456380b6 0x15960e5825a8237) (w 0xd820bcc17906d9 0xd342784361831e 0x159e179835e89e3 0xd5c1b3817d09ad)) (q (w 0x6ec02c824f0766 0xd3429e4569864e 0x15b613782628ad7 0x98a2b7c2dd0695) (w 0x5ec0bc457184e6 0x5ee166834a82f3 0x98a166c32b0a71 0x9bc014c2610052))) (q (q (w 0x6041b3432b847e 0x15ce139834a8a73 0x9922bac2ed055d 0x1641274027804e) (w 0xc404741bb8376 0x99619a8564811f 0x14fa2b2c22f03f9 0x34414e453f865e)) (q (w 0xcbc176825c8aef 0x1940e5825684bb 0x15e6121825880cb 0x992189c1270625) (w 0x155412742658486 0x15f61a9828a8af7 0xa22bfc2370535 0xd142294581848a))))))) (q (q (q (q (q (q (w 0x136e12384da88a7 0x153a2c1c2dd09bd 0xae424041bb8376 0x114e21582df08a6) (w 0x11940c08569091d 0x58c221836702d2 0x11f40dd83b306ae 0x152c1ee842b08a6)) (q (w 0xc0c18a41bb8ab6 0x10ae0f4826087bb 0x98a032c28300c9 0xd342904443848a) (w 0xacc08d82ac88a7 0x992232c31d0646 0xcbc274405d80ba 0x11f6198825484cb))) (q (q (w 0xaee10182310575 0x2c002800f0775 0x9f427044818946 0x46400f80ee84fb) (w 0xd7c18f82af0706 0x13fa077c2ed09da 0xc841b64119848a 0x8b4119800a891f)) (q (w 0x13860d485108947 0xd7c08f81710219 0xdcc20e411f86c6 0x13fe19d841689d3) (w 0x100a290c27b09b9 0xbf4288454b867e 0x2e605c80908a9f 0x105a2adc3050309)))) (q (q (q (w 0x56420180f50686 0xb7c15c43fd87fa 0x1ee03d84da8807 0xd9200fc01f03a9) (w 0x8dc18b441785ea 0xbf427f44db85e6 0xff420e836909ff 0x9d414e4569869a)) (q (w 0x10862b484208b0b 0x108621083fd09d1 0x16041b482fd03d1 0x13fc1b744e98a3e) (w 0x152a27fc3fd083a 0x108420384ff033e 0xf121fec3fd083a 0x8fc2b64407864e))) (q (q (w 0x176141805c883b 0xaea03dc27900f5 0xca4077420d841a 0xd0426040ef85a6) (w 0x8aa210c33d0577 0xd34192422b8976 0xcf419f845a8977 0x11841a284ae89ff)) (q (w 0x8dc14f44ff89fe 0x15a6135847c8a97 0x21bdc3fd06f5 0xff41c0400187fa) (w 0xe161fe83848703 0xe2a07ec3fd01f9 0x1442019c03306f6 0x36c078438b8ab6))))) (q (q (q (q (w 0x3fc084819681e3 0x156e0bf856287fb 0x2422b1c2cb057d 0x8fc2b440b38166) (w 0x10ae014842a8ad3 0x121a013c02b004d 0xf240f8448780b2 0x940f441f18552)) (q (w 0xaac06b82a8804b 0x19e033851481af 0x14721e4c31d04c5 0x14aa061c0c3031a) (w 0xbf427e418d859e 0x10240d445158596 0x5360a682e5033e 0x158e15282fd0ac5))) (q (q (w 0x4320cec2e50339 0xb940c8410d85ca 0x6a617281a88323 0x61a0c2c2e50309) (w 0xb94291418785ca 0x1617280048a47 0x3a005c2e50015 0xb9429a400f85ca)) (q (w 0x14c617285308a6b 0x138208fc2e5023d 0xb9425144e185ca 0x3c617280f08947) (w 0x10b2172c2e50715 0x3c1f7438b800a 0x3c0058414885b 0x2c1c5456d800a)))) (q (q (q (w 0xbc4158438b801e 0x10b22c3c2d701ce 0x1122216c0050016 0x61a2c4c3e100b2) (w 0x16c1ec458b860a 0xd921e9c3eb07a6 0xb842a243d98322 0x4b4097810c87d7)) (q (w 0x109c0d583f48a8b 0x8941b4458d887a 0xf6618283d88b1f 0xc3a2c8c34d0acd) (w 0x164e16882fd025e 0xa7a20cc55f0831 0x15c1f145958462 0xc0415f459787e2))) (q (q (w 0x166e08b837c8b33 0xfc42cb80bb0a11 0xbb416b82ae8a13 0x14de29b8522855f) (w 0x16761a080f50895 0x3c608680f10b31 0x12222cfc56b08a9 0x13ec2ad45a1823e)) (q (w 0x25e0d3809689f7 0x22a0d3c235062d 0x56422840b5816a 0x5641a2846288a3) (w 0xd041a2845e8b47 0x169e18d84d68b4b 0xfea2d0c3fd0b41 0x54c27f45a98356)))))) (q (q (q (q (q (w 0x16b60ac845e8b57 0x16b2064c0c90ab9 0x2d22d6c3410a1a 0x6b408f40b580ee) (w 0xdb4095811e835b 0x10242d7c34d06d2 0xc922d8c32702d2 0x554213417782ee)) (q (w 0x135c0da84888b67 0x6d62d88429064e 0x10a22d8c16907ad 0xa1c22b445188a2) (w 0xe7404645b588ba 0x73c07682b2873b 0x73e197857481db 0x10ea2bac16707a9))) (q (q (w 0x16ae0da825f0b56 0x3c002800b076d 0x16ae19e85aa876f 0x16ac0da833d08ed) (w 0x164e17a8592836b 0x45c0a381f50319 0x51e17e854f09c2 0xc7418c809b0515)) (q (w 0x65418284e08137 0xd0421c41958322 0xd2c1ff814703eb 0x51e21782dd064e) (w 0x51c2d5c345084d 0x7740f841478876 0x16320eec22905d6 0x6d41d98393016a)))) (q (q (q (w 0x164127814506b2 0x16ac0ad83d7038e 0x3bc21b41f1884a 0x1502077c14703e2) (w 0x3bc21d41478596 0x2d627c80b481df 0xd920cbc171032d 0x7c60c8810d05f2)) (q (w 0xaba114c34508c1 0xcdc07642af865e 0x30e0d180c281db 0x93a0d1c15101dd) (w 0x68c2d542f9838e 0x10de0a884268347 0x13e61a285ad0345 0x150605e80310121))) (q (q (w 0x135c0be80b50b51 0x13e40da834508c2 0xc6c23d8420816b 0xf8c1a28461016a) (w 0x6a428e40b589f2 0x113405a80ee836b 0xd1407784f509f2 0x3be1a284f4816b)) (q (w 0x107c26b858b09c1 0x2d427f80e30666 0x22a05ac4f904be 0x148c1cd431b8176) (w 0x844002800f0016 0xc0e2808303060a 0xff42448171035d 0x68e0d1843a87fb))))) (q (q (q (q (w 0x68a084c1090b3d 0x2d402c83e301de 0x3be27c844d09f2 0x2d40b284f10b2d) (w 0x2d619e80ef09f2 0x3be2a785930351 0x3c62a2810501e1 0x3be07780df08f5)) (q (w 0xccc0c383510219 0xbec00d825682cb 0x1114265401b83a6 0x4320d1c331069a) (w 0x85c0eb4127824e 0xbee067855c8353 0x844005800f0379 0x23a0e8c1d303a2))) (q (q (w 0x75c23e408f817a 0x11840ab843a817b 0xd46286842083a7 0x63e0c7819d05c9) (w 0x532172c57507fd 0x37406d8405010e 0x54c21d44458202 0xc424c447b88c2)) (q (w 0x904192447d87a2 0x132e06e80df0422 0x111612f83450889 0x63c0ce82f5080d) (w 0x6c40b58489088a 0x7040bb440786a2 0x3c002800b08aa 0x12241a683310996)))) (q (q (q (w 0xb4c10382a70a5a 0x66c0bd815b05ba 0x5de29d8331050a 0x168209dc13b0975) (w 0x132c0bb816f032a 0x5be198834d0a76 0xff40bbc18908a9 0xcc41b1816f02b2)) (q (w 0x101c1a8852d069a 0x3fc08181ae82df 0x132c105830281ff 0xcc40d18489023e) (w 0x15ac29d80a5069a 0xd340d640a582de 0x2941a284368207 0xd44052816306a2))) (q (q (w 0xcc400e80bc814b 0x9fc06982a2803b 0x34e027806a817b 0x5be22e81590869) (w 0x5920bdc2110381 0x103c2d740e381c6 0xd4405a80a5064e 0x72c1418254814b)) (q (w 0x62600281c082cb 0x123a031c06308c9 0x8c0fb41038206 0xac0f3402383fa) (w 0x9820cdc2bd057e 0x5241b641a384e2 0x8fc13582608293 0x7f617f84fc835b)))))))) (q (q (q (q (q (q (q (w 0x6f213fc31d04c1 0x1640454017802e 0x95c0318254850b 0x16c2aa83c280c7) (w 0x5cc051809c85ff 0x81a051c0ab00a2 0xc2c26f41738476 0x81e1a7832706be)) (q (w 0xa74056c0ad06d9 0x10440814303869e 0xd3c18181190516 0x2b41454103814a) (w 0xa741a78103063a 0x40e01481e8815b 0xc0e1a7820b09d1 0xcec255435189ba))) (q (q (w 0xd3c1a8855f0787 0x52c15f434f816a 0x169c1b2830b0612 0xa402880a3010a) (w 0x91408c842b0886 0xa74056829b0416 0x28c10384ae8147 0x8ec1a780b50536)) (q (w 0xfcc25740a38536 0x2b40498442815b 0xa7405a834f0146 0x5cc052849c8127) (w 0x8ec18180930536 0x54c21940938536 0xcec25040a388b6 0x37406f8324815b)))) (q (q (q (w 0x5ce05284328297 0xaa2103c0a50821 0x2d424042a9838e 0x13bc1af4303895a) (w 0x79415e43098922 0x60c2664307860e 0x145401585628617 0xc960b683968057)) (q (w 0x78406d80df0581 0x9c00b42c18822 0x78403d827903ee 0xacc08d8382802f) (w 0xc9203dc2d30652 0xf540048003001a 0xcc40a5411b883e 0xdcc211414b847e))) (q (q (w 0xd340a542b3814a 0x55e0ab83968297 0xc00682b3078d 0x55a159c11b0012) (w 0x55e0048003001a 0xc961b984890845 0xddc2098275018d 0xfe40858107035e)) (q (w 0x24001800d078e 0xf5408d82b302ae 0xc08d83c7064a 0x78a063c00d0012) (w 0x42e06f80d905aa 0x7a208dc1e904d1 0xb9406341578442 0x37c06c8518818f))))) (q (q (q (q (w 0x55c06582a081b3 0x2161318261010a 0x214112819f06dd 0xce412a408583d2) (w 0x55e05b828481bf 0xd4c1aa80f10579 0x157c17e82d1063e 0x6be05284c881e3)) (q (w 0x7f20f1c18305fd 0xce417341e583ca 0x139c12741fd8486 0xa8613b8582849f) (w 0x7a20d3c2f7034d 0x9fc2af8029041a 0xace18c831d0692 0x100408f8109089d))) (q (q (w 0x564227834d065a 0x113c2448389084a 0x8c411b838a8213 0x15cc19482b2823f) (w 0xb961c4844c8567 0x7a628f858103d1 0x982173c373089d 0x88e1118221056a)) (q (w 0xd2130c26f0a5d 0x63c20b40358072 0xb2c0f240398a62 0xbde1ba844883cb) (w 0xcac20e804f037d 0x9ac14e404f84c2 0xbfe19885ae84c3 0x9bc2a6804f0599)))) (q (q (q (w 0x139c1d5404f847e 0x8740ea426f8772 0x45409340198032 0x1cc1c0411582e2) (w 0xdc421a406f80de 0x3ae19b80ea80e7 0x2e2093c245070d 0x3c421440b980aa)) (q (w 0x159c10841718812 0xd3419d84188423 0x59619a8164843b 0x18a00bc0db002d) (w 0x2140f54063866a 0x7ae02c824e810b 0x157a127c23b0a25 0x49415f42cd86a6))) (q (q (w 0x8aa092c31f06fa 0x46a15fc2370462 0x15e2003c0070102 0xb4c2b9405f80be) (w 0x46e139829a8103 0x117a0f5c1eb071d 0x52407f4325867e 0x4ac04e810d0aee)) (q (w 0xdb4055817900a2 0x9141a9857d06d2 0x88c211842d0886 0xa6c11b82730536) (w 0x146139829d04e6 0x12c207fc10304fd 0x14621e80510b46 0x1322081c2df0ae5)))))) (q (q (q (q (q (w 0x54c21e4179867a 0x168c0bc422388c6 0x46c2234179887a 0xca4040411b8b3a) (w 0x3fe18e80fe8103 0x56414580ab0aad 0x160412281030632 0x47c212829d0886)) (q (w 0x111c13984d90236 0x110408482f70b3a 0xb9a055c34705ca 0x11340a9844101de) (w 0x112a077c4250156 0x2ac22680ef0676 0x6600c812081df 0x1134077833f087d))) (q (q (w 0x89c01240ab8156 0x16c0c1813e804b 0x28e19f80a281df 0xf0a084c15d0155) (w 0x11b41b984b10a1a 0x62c05540a38146 0xa9416580ea8237 0x47e0bc84b081d7)) (q (w 0x10ca090c15f0155 0x5540b4815d8b56 0x16405b84f282bf 0x13941fa40b7851e) (w 0x109c218843d016e 0xa8415c834b0632 0x5a40aa815f04ee 0x10ba090c12105ba)))) (q (q (q (w 0x484217415f82d2 0x4860b585b102d2 0x145c0b482670869 0x486090815f02d2) (w 0xd2c18c81b706d9 0x57c0ae82dd04ee 0x4860b481550242 0x69a0aac1df03ed)) (q (w 0xb3c16041318262 0x57e05284a882bb 0x2aa0b5c0510971 0xdd41f2416382c6) (w 0x8b425181888307 0x140bd41898466 0x62e15a825882f7 0x11b20d3c31f0abd))) (q (q (w 0x5ea0efc46f04e6 0x9cc14e417b8016 0x1541ce830a83ef 0x124c13982b2844f) (w 0x8b61a283590aa2 0x137c2b982870925 0x8b40284233864e 0x1372028c3450466)) (q (w 0xa5c02884570b6a 0x163c07f405182b2 0x142116c31904fe 0x1fc131405185be) (w 0x3d40fa407f848e 0x3d41a1843883eb 0x9cc11685728467 0x8cc2d9424581ea))))) (q (q (q (q (w 0x99e0fa843284b3 0xd2a119c233084d 0xc8412d427f8792 0x4a4293425b8632) (w 0xa7619d84388517 0xcfc213819f0a4e 0x18a0cfc2590876 0x93a031c2830396)) (q (w 0x33c0fb424f859e 0x2ac0a8823283ef 0x7dc0f183e882a3 0x121c1c78541079a) (w 0x10cc0a8818100b2 0x10bc1eb843103ea 0x10a41ba843509ba 0x13c218415184b2))) (q (q (w 0xffc2d741e387fe 0x54421e41f5864e 0x9cc0f1824903ea 0x5440ad823282a3) (w 0x67c214415184ce 0x140417e829c82b7 0x56a0cfc1510876 0x67c21e41e386e6)) (q (w 0x5460a8843b03c6 0x54421a837702b5 0xc14189836a82b7 0x56c0fa843a833f) (w 0x10ec12c84290a86 0x5460a8843502b6 0x1aa0adc20b03d1 0x184055406b827a)))) (q (q (q (w 0x1a603480aa80c3 0x2aa0f1c3330155 0xcdc05541f58672 0x5860b080aa83ef) (w 0x2aa0a7c14f0155 0x3a405541398272 0x66609e819881d3 0x2aa0c9c1930155)) (q (w 0x61c055423389a6 0x96629a80aa830f 0x2aa0e6c1cd0155 0x4f4232406580ca) (w 0xa7609e858884cf 0x2aa159c13d07a5 0x4f40cb40ed81da 0x38e07180aa832f))) (q (q (w 0x34a03dc13d00f5 0x37c05540d3827a 0x7f60fe80aa81bf 0x18a055c0eb0155) (w 0xc405c4063827a 0xc5c10b82b08063 0x46c23b40b985de 0x46e09983ea81d7)) (q (w 0x5e209ec0c50a95 0x9320bcc371016a 0xab215ac3a10762 0x7260e482ef05aa) (w 0xc3a155c3bf0555 0x12ba08ac511022a 0xa0c1de42c18a0a 0xb9602e810b006a))))))) (q (q (q (q (q (q (w 0x18e03182d90875 0xb94120816d0a65 0x1cc21e406380c6 0x174120810b0312) (w 0x5ea031c06305ca 0x13ac0fc82190442 0xa0c0e5833505b6 0x42c01a82410646)) (q (w 0x5ca01ac2e500ba 0x19401a8063047e 0x6c035403582ca 0x95412b83230486) (w 0xb5401a81cb066a 0xdc2b2800a8037 0x90413381c10392 0x954033805f0646))) (q (q (w 0xb540e583350216 0x8bc0aa401b8036 0x70406f40358016 0x72c00d81fd0216) (w 0xd411a8022806f 0x3b419181cc8047 0x72c0118036806b 0x8e16a801b006a)) (q (w 0x9040e5801b01bd 0x14c423c401b8046 0x42c0518377014a 0xdc40e581510b0e) (w 0x5ea011c01b04da 0x11ba01ac2430482 0x42c2c383730a62 0x9b40af84b90396)))) (q (q (q (w 0xde00d827b0046 0x6c13d80230869 0xdd426a4023806e 0x8c25b824903de) (w 0x6bc00d827b0502 0x9b41408023095e 0x54c11440378036 0xa04011826d095e)) (q (w 0x8c21d80370036 0x150200dc01b0502 0x9cc0f4402380b2 0x64201bc0f50416) (w 0x8d417984f7033e 0x17e1ec850080bb 0x16ba031c35d04a5 0x78c2d74065864e))) (q (q (w 0x1ae0b3815080cf 0x1302039c16902a1 0x3d42b640df8686 0x29416040ed87ce) (w 0x55620f80388217 0x554193810302a1 0x542085c33f0216 0xec417c41558212)) (q (w 0xeba02bc0570782 0x151c0e382c70556 0x39e073815082bf 0x5420b2c2d702a1) (w 0x3cc0a8414f829e 0x3c6078815081e7 0xdea0b3c2c70551 0x1162038c07100f2))))) (q (q (q (q (w 0xcf422d407985d2 0x5660ac815082d3 0x58c0a8417388b6 0xd9c0e2825082c7) (w 0x62602c837e82f7 0x5420cfc2d102a1 0x3a40a841af85c2 0x5b60b6815081d3)) (q (w 0x5420d3c1a7060d 0xbd41b041c982a6 0xd409d810c8397 0x153c1798305054e) (w 0x2ec1f140358662 0xb5c13240bb87e2 0x7361b983ee8277 0x12340f4c33b0829))) (q (q (w 0x6f406d85630102 0x114c085840a83f3 0x764135829a83fb 0x6a62ac81f90352) (w 0x10241b98159083d 0x6a41fc80a507de 0xd1420541f9837a 0x7e60d483f903f2)) (q (w 0x82e0d4834507f1 0x21c065c0cb053d 0x2f41058405029a 0x40410b81f90362) (w 0x6a40de80db01ba 0x89c17d8010810f 0x42407d802d007a 0x14a40f781d705ae)))) (q (q (q (w 0xfe41cd8077010e 0x36c06581510266 0x7f41f781a9037a 0x46a008c0bd07be) (w 0x44206801b05c6 0x21c0de810102a2 0xb5c07d401183fa 0x2240a8803d0266)) (q (w 0x8ec11e81d7018e 0x6f406d85290022 0x3ec0a84011810e 0x21c29081d68037) (w 0x1de169827c807b 0x1dc24680a50399 0x6f40088409007a 0x752008c1a907f2))) (q (q (w 0xb4c19480d90aa2 0xfe4008833d083e 0x7ea01ec1bd0352 0x7b41518137008e) (w 0x86c0908051062e 0x8ec14382dd0406 0xf40ec81db03de 0x4419e841f01ea)) (q (w 0x41c08081a907f2 0xdd41f74011837a 0x1024008841b09a2 0x7640de81ef0242) (w 0x106a01ec1db0436 0x12341dd801102f2 0x5740f44047807a 0x76401e848d008e)))))) (q (q (q (q (q (w 0xfe40a5803d837a 0x106c1b881bd0846 0x100c0a840478022 0x11c20f803d00a3) (w 0x54201ec1bd07f2 0xdc41f7404785be 0xf4008841b014a 0x10541a0803c80ef)) (q (w 0x6f403b841f01ea 0x1de03983c6807b 0x4420d808786ea 0xf416981cf07de) (w 0x54205ec1c30a52 0x14a40e18423055e 0x106c1b881bd007a 0x4605e848d0022))) (q (q (w 0x84201ec21d07dd 0xc9c093834d0a5a 0x3740e1803d083e 0xf61f7820707de) (w 0xd405ec33f0815 0x63c28884ed078a 0x72c0ce8073091a 0xcc401e8209069a)) (q (w 0xddc246403587de 0x32e05283ee818f 0x15a420d8051018d 0xfbc0088035078e) (w 0x2f201ac0cb07f2 0xddc1e3815102a6 0x7040d1841b017b 0xedc150848d037e)))) (q (q (q (w 0x824102820f0606 0x31e01a83ef007a 0x7a2035c06b078d 0x32e1f7834d0abe) (w 0x83c065816d07cd 0x36601e8209040a 0x2fc0e381eb0509 0x36c036826881b7)) (q (w 0x6fc0a881030836 0x32c1f383270382 0x8141f7820f0606 0xeec063803d0412) (w 0xd606c83df006a 0x1da03dc13b00f5 0xf9c03d83a7006a 0x83c00881c30196))) (q (q (w 0xf4104820507de 0xf6006803c806b 0x542003c247000d 0x3940a84077825e) (w 0x31e099815080f7 0x542065c13502a1 0x3e40a840d9825a 0xee01d815081b7)) (q (w 0x62a06ec16102a1 0xd403340e583ea 0x21c01ac3ef007a 0x21e1b9803480cf) (w 0x1ae01a837300d5 0x1ae035816d0919 0x1054079819f0371 0x70c19f833b0816))))) (q (q (q (q (w 0x59c031848681f3 0x6842738059038e 0x1b4058818880c7 0x1cc1e381810ae2) (w 0x106c1398573063a 0x1ac1ef803500ce 0xd607c848d008e 0x19e01a80510775)) (q (w 0x2c603380bd0919 0x21e03380870919 0x157c2bb80d304b5 0x8fc035801104c6) (w 0xf1c01a83bb04d6 0x46058841b010e 0x156411f80850359 0x21c1e3801104d6))) (q (q (w 0xd41dd80b10836 0xcf41fc401180d6 0xd0420a40358022 0x123400883f901ea) (w 0x12340b18011806a 0x33c025403581f2 0xd9c0c9404b8196 0xa52035c35702fa)) (q (w 0x139c1dc82990152 0x1340008553076a 0x27c0098213042a 0x5f4100828d0142) (w 0x962000c021016a 0xd5c20f83fb06ce 0x7fc000408582fa 0x6140d984768003)))) (q (q (q (w 0x3f401f81230086 0x4c20f84c502fa 0x6cc0a180ea807f 0x401f810f0222) (w 0xe3404280a7012a 0x4c026837b070a 0x8414880a1013e 0xfc42cb80910116)) (q (w 0xe4c1ab839100d6 0x60be8089074a 0x157c01fc0df08c1 0x10e1fd834d0356) (w 0x4e00a80130281 0x11e423682a108d1 0x36408640158242 0x224284404d80ee))) (q (q (w 0x216139846680d7 0x3da043c1c908b9 0x4541b24027804e 0xcfc043408b85e6) (w 0x25619d84b4810f 0x16ba053c1e30b21 0x26e26384550136 0xdcc25c850d0129)) (q (w 0xf2043c08708de 0x11d201ec0030012 0xbf40cf83a30116 0xcec239408b8a5a) (w 0xe401e808b012b 0x1ec00d4039807a 0xddc1b880388037 0xcfc1114039810e))))))))) (q (q (q (q (q (q (q (w 0x130a03dc3710a0e 0xe403d408b8676 0xa2c2cc4039810e 0x3c01a407b833e) (w 0xc92043c0050016 0xafc10f40b18676 0x15ec0e281c70456 0x2740be811d0232)) (q (w 0xbd402f83650566 0x6d40d581a5000e 0x38c12e84890162 0x3fc13a8501060a) (w 0x157c1ac803d0b5e 0xe42968559069a 0x125a003c0a50146 0x156405680070676))) (q (q (w 0x28c01c834d0abe 0x136c00f4007814a 0xc7c02682ad039e 0xf4276853f02ea) (w 0x59419782ed06b2 0xc3c0ee8314803f 0xa2c18080d90586 0x105c0da405f833e)) (q (w 0x74429d801c813b 0x15a42ac823f08ce 0x1c00ec26b0126 0x1e01c80a50146) (w 0x25400383730115 0x256233842a8117 0xb2c0f2830d0859 0xaf4082837c8147)))) (q (q (q (w 0xbf40cf805f009a 0x12fc1648355063e 0x157c17e80a30a4a 0xf424d84a7023e) (w 0x22c01c82cd06e6 0x4a42cd404d800e 0x158c05181e70442 0xb34165802b0a2a)) (q (w 0xbf41b7855f007a 0x9ac0cf819a8057 0xb3421682370536 0x157c18f804d05fa) (w 0x1c01c808b06e6 0x1340cf820c809b 0xe404583730056 0x4941b44007800e))) (q (q (w 0x8ec167824f022e 0xe41b9803d000e 0x22a003c08b05fa 0x59a003c00702e2) (w 0x2c008402b86b6 0xdb41a98005001e 0x8c404340058ac2 0x67c06385130a36)) (q (w 0x1c05882fd059a 0x1e00381c90072 0x3400180090021 0x4c40db80048017) (w 0x160d7800b0a62 0x21a005c57f010d 0xf72007c09b05e6 0x3a405c80870462))))) (q (q (q (q (w 0xd4c04c401182ca 0xc00480348073 0x1740434003801a 0x261a6852d0136) (w 0x55a006c1950139 0x142a4403d80ea 0x1361ba845c800b 0xbf41d181a7010d)) (q (w 0x29c1d1808680bb 0x146c02e408b8a5a 0x17606382fd033e 0xb342b180db0021) (w 0x26609c80ae8023 0x24e29680930015 0x61a04ec17d0a15 0x22e276808b060a))) (q (q (w 0x254051c00301e1 0x2561358559047e 0x192052c19f0621 0x3c26840658006) (w 0x6c40ac80030a5a 0x64402f80de801f 0xf9c24c81c709ee 0x2404d8461097a)) (q (w 0x3c006825d0a5a 0x1302007c0030362 0xb1c0c881150602 0xf9c24c82f309ee) (w 0x14b4004809b097a 0xc162800d04ba 0x3e032800f0362 0x129402fc00305fd)))) (q (q (q (w 0x3e032800f014f 0x3c1f88291014d 0xdd4264400f80ca 0xac2056c00f014f) (w 0x1dc17880e70032 0x5641a180788033 0x11c15c80f50986 0x3e00780ad06ea)) (q (w 0x2203cc14904fd 0xda004c003001a 0x9cc042800b0ab2 0x12d41a1816e8017) (w 0x2c00780f5006f 0x2b604a84a4810b 0x2be042800f096e 0x8c058c2fb07a1))) (q (q (w 0x165409e8086816b 0x121a01cc039018a 0x118400684c90302 0xe3c05184c10686) (w 0xbec24c83d10046 0x2bc00183e30ab2 0x2be042800f096e 0x2bc05cc0cd0b09)) (q (w 0x2be0078085096e 0x24c26482930159 0x3c25b80af07e2 0xf2c1bc4093810a) (w 0xbc06483fb00de 0xc6c011809107a2 0x12641498487071e 0x24c1358271094a)))))) (q (q (q (q (q (w 0x15405d817f0916 0x12dc05783f107c6 0x56a011c085001e 0x8ec11b8087059a) (w 0x1be13a829b08ce 0x3c04284b70046 0x11bc1478478801f 0x1cc001804f08d6)) (q (w 0x1182011c00f00ca 0x17426081c90686 0x3e0078477009f 0x114c23040238046) (w 0x2c007405d8216 0xec00d400b8046 0xdd402f84c8801f 0x10a011c4770037))) (q (q (w 0xdd403584c900ea 0x11dc0058023094a 0x94184403b87c6 0xbcc11c80a50092) (w 0x14b422180d507ce 0x1b401680cb0356 0xc4142809107a2 0xdd427184c9071e)) (q (w 0x118401184a50512 0x2c1f880550076 0xf8c0278477017e 0x151a011c499096e) (w 0x16425e80010766 0xf9c252825d09ee 0x1324296805f0136 0x122c005814506ea)))) (q (q (q (w 0x126425b8477017e 0x3426440018006 0x8c000846106ea 0x13c23b84b707c6) (w 0xf402140018006 0xe541cf813e8047 0x1540bf80a9013e 0x9341d680a0804b)) (q (w 0xcc0128299008a 0x11840d583fb00a6 0x24401080130046 0x9bc271838f050a) (w 0xdd4264805f094a 0x122c005817f00aa 0x4e0f78477017e 0xfc41ba80090991))) (q (q (w 0x12dc1f180010026 0x2ca000c04f08ee 0x143a004c3d108fa 0xc086401380b2) (w 0x8e00181868043 0x7c2012c0030a61 0xc0da40318006 0xee00185368067)) (q (w 0x3201ec0030185 0xc04d400d8006 0xe001808a8087 0x104046802d0095) (w 0x261fd800900ea 0xc2c04a82b50949 0x174264800b00aa 0xb61f1800108ee))))) (q (q (q (q (w 0xf400980090049 0x34413084a500b2 0xf8c005802d07e2 0x11dc23d800108ee) (w 0x160008477000a 0x26000801d003d 0xfa009c0950001 0x4c00c80a30066)) (q (w 0x6c40b280090332 0x13ec23f4009800a 0x129200ec3e30932 0x2425e801d0026) (w 0x26002800b07e2 0x164271838f0169 0x40058013094a 0x2424c83e3000a))) (q (q (w 0x133c000c0010ab2 0x39c0cb8488800b 0x6c427682ed0562 0x12f40b28253038a) (w 0x156c1d083b10a8e 0x129402d800b0932 0x29c1f880050036 0x1bc25b4009800a)) (q (w 0x74a004c0010012 0x4e26080010686 0x147c1918533002d 0xb3c0f08113031a) (w 0x400482790026 0x15ac01883e68013 0x25c053852d098e 0x13da009c0c100fa)))) (q (q (q (w 0x3402183e702ee 0x361ba84c90a5a 0x3400480130001 0x12dc00281b10012) (w 0x2405c8000800b 0xa742a34001800a 0x2741f64005893e 0x19423c400985d6)) (q (w 0x5ec158400d80e6 0x6417880e702fa 0x241e7401380b2 0x7cc077836702ce) (w 0x3841d48357077e 0x57c03183b3075e 0x11c428182c70a8e 0xfdc01d80770026))) (q (q (w 0x11ac02c8469016e 0x1cc1ed847308a2 0x11c15c80f5001a 0x77c116834a8013) (w 0x97c023800900e6 0x2600080f50016 0x130a006c04d08c5 0x341a1801386ea)) (q (w 0xa5c07a815900ca 0xda00bc0010012 0x14e200cc0f50102 0x125400283b306ae) (w 0x5ac122849f0966 0x64028804700ca 0x4004800b002e 0x2e0328182800b))))))) (q (q (q (q (q (w 0x2c1f080470489 0x160008009000a 0x9c0338077001d 0x20c29e807900fe) (w 0xc6416e80f50076 0x2613b856f063a 0x11ac1fb80b708a1 0x7bc090825f002a)) (q (w 0x1400482dd0572 0x56400640098002 0xa5c00480130686 0x400282a101ea) (w 0x142ac80f5006e 0x60c1ed40098002 0x4842ac800907c2 0x400281ef0542))) (q (q (w 0x14aa000c00102da 0x3cc17e82cd020a 0x1dc1a084c1033e 0x12bc1a284610066) (w 0xd0c25540058002 0x5cc002800101ea 0x1692000c0050002 0x1400080f502b2)) (q (w 0x1606e8001800e 0x552004c0010131 0x40a7400b8002 0x3e0008162801b) (w 0x1322009c00b08ed 0x2c23b83750006 0x40b180070002 0x2e00384a48007)))) (q (q (q (w 0x1a200ac00100c1 0x40fb40178002 0x6e00082328033 0x35a00ec0010045) (w 0x4055401f8002 0x9600080e48047 0x42013c00101d1 0x1c25b40018002)) (q (w 0x1c00784b68023 0x24076402d8006 0x1ec0a3802105de 0x1304152802303ca) (w 0xd0c00380270032 0xaea004c02d0102 0x1c00784af0002 0x4a000c02d0012))) (q (q (w 0x1c2304009800e 0x4001845d0102 0x5a400784608007 0xf8a000c0010006) (w 0x340004003800a 0x5400b80348003 0x4e00384bc800b 0x165c14981c70909)) (q (w 0x561f88089094a 0x4a001c00f0005 0x1c00140018002 0x4ac00e83628007) (w 0xd3400d84890a02 0xdd4009c0070992 0x5c2ac8010802f 0x9200cc007095e))))) (q (q (q (w 0xa400281ad044a 0x9ac215826b047e 0x4400c82b7047e 0x1600384af002e) (w 0xe3c0d0802b0495 0x2c403a81c7011e 0xc00984610002 0x1400580190932)) (q (w 0x6e00b8011000e 0x4400d803907f5 0x4600384af002e 0x120c00f80710731) (w 0x165c02b8293005e 0x441f880bb002a 0xb1c002800b038e 0x1c23080190932))) (q (w 0x4c0dd80030112 0xadc21040018002 0x1302000c00d0002 0x3c00380010146) (w 0xf0012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2722931 : (runProg 5 (evenMask 217) (s2722931,get4 s2722931 0) p2722931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h92 h110 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1875 37),Z3984,(R (R u1 Z18 1) u5 5)⟩,⟨Z554,Z2263,Z4083,Z554⟩,⟨(R u85 Z1061 85),(R u120 Z2839 120),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1513,Z3321,Z1513,Z1513⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1985 101),Z4013,(R u1 Z90 1)⟩,⟨Z697,(R (R Z2486 u111 111) u128 128),Z4117,Z697⟩,⟨Z1128,(R u121 Z2940 121),Z1128,Z1128⟩,⟨(R u127 Z1588 127),Z3569,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z287,(R u121 Z2096 121),Z4035,Z287⟩,⟨Z804,(R Z2644 u123 123),Z4151,Z804⟩,⟨(R (R Z1313 u25 25) u58 58),(R u59 (R u57 Z3013 57) 59),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3782,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z495,(R (R Z2217 u111 111) u123 123),Z4062,Z495⟩,⟨Z883,(R u120 Z2692 120),Z883,Z883⟩,⟨(R u92 Z1434 92),(R Z3206 u128 128),(R u92 Z1434 92),(R u92 Z1434 92)⟩,⟨Z1799,Z3931,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1894 101),Z3988,(R u65 Z26 65)⟩,⟨Z565,Z2275,Z4090,Z565⟩,⟨(R u85 Z1066 85),(R u120 Z2888 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1536,Z3339,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z129 65),Z2011,(R Z4019 u20 20),(R u65 Z129 65)⟩,⟨Z737,(R (R Z2562 u49 49) u58 58),Z4124,Z737⟩,⟨(R u85 Z1166 85),(R u121 Z2974 121),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u127 Z1597 127),Z3653,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z404,Z2117,Z4041,Z404⟩,⟨Z812,Z2661,Z4165,Z812⟩,⟨(R u92 Z1373 92),(R u92 Z3093 92),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z1750,Z3875,Z1750,Z1750⟩⟩,⟨⟨Z505,(R (R Z2222 u111 111) u123 123),Z4067,Z505⟩,⟨Z924,(R u101 (R u85 Z2746 85) 101),Z924,Z924⟩,⟨(R u92 Z1438 92),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z1814,(R Z3943 u20 20),Z1814,Z1814⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R Z1904 u69 69) 101),Z3998,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z591 u28 28) u44 44),Z2342,Z4100,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1082 21),(R u120 Z2908 120),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1544,Z3437,Z1544,Z1544⟩⟩,⟨⟨Z159,(R u120 Z2045 120),(R Z4023 u20 20),Z159⟩,⟨Z777,Z2590,Z4131,Z777⟩,⟨(R u120 Z1223 120),(R u121 Z2978 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1606,Z3713,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2142 u41 41) u58 58),Z4050,(R u65 Z443 65)⟩,⟨Z819,(R u120 Z2680 120),Z819,Z819⟩,⟨(R u92 Z1424 92),(R u121 Z3138 121),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z1755,Z3915,Z1755,Z1755⟩⟩,⟨⟨Z515,Z2254,Z4071,Z515⟩,⟨Z969,(R u120 Z2792 120),Z969,Z969⟩,⟨(R u85 Z1475 85),(R u64 Z3276 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1839 u44 44),Z3958,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1934 101),Z4004,(R u65 Z68 65)⟩,⟨Z648,(R Z2457 u44 44),Z4111,Z648⟩,⟨(R u85 Z1107 85),(R u121 Z2931 121),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1549,Z3488,Z1549,Z1549⟩⟩,⟨⟨Z182,(R u120 Z2053 120),(R Z4027 u20 20),Z182⟩,⟨Z788,Z2630,Z4139,Z788⟩,⟨(R u121 Z1268 121),(R u121 Z2982 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1656 u128 128),Z3759,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨Z475,(R Z2166 u110 110),Z4054,Z475⟩,⟨(R u85 (R u65 Z862 65) 85),Z2687,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u92 Z1429 92),Z3158,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1762,Z3923,Z1762,Z1762⟩⟩,⟨⟨Z520,Z2258,Z4077,Z520⟩,⟨(R u92 Z1020 92),Z2799,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u85 Z1487 85),(R u64 (R (R Z3285 u56 56) u63 63) 64),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z1868,Z3968,Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1889 101),Z3985,(R u65 Z22 65)⟩,⟨Z556,Z2264,Z4084,Z556⟩,⟨(R u85 Z1062 85),(R u127 (R u120 Z2840 120) 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1519,Z3322,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1987 101),Z4014,(R u65 Z118 65)⟩,⟨Z700,(R (R Z2487 u110 110) u128 128),Z4119,Z700⟩,⟨Z1129,(R u121 Z2942 121),Z1129,Z1129⟩,⟨(R u127 Z1589 127),Z3570,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨Z365,(R u121 Z2100 121),Z4036,Z365⟩,⟨Z806,(R Z2645 u123 123),Z4152,Z806⟩,⟨(R (R Z1314 u28 28) u58 58),(R u59 (R u57 Z3014 57) 59),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3830,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z500,(R (R Z2219 u111 111) u123 123),Z4063,Z500⟩,⟨(R Z904 u20 20),(R u101 (R u85 Z2736 85) 101),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u92 Z1435 92),(R (R Z3207 u110 110) u128 128),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z1800,Z3937,Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1895 101),Z3992,(R u65 Z27 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2325 u110 110) u111 111),Z4097,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1069 85),(R u120 Z2897 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1539,Z3351,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z130 65),Z2029,(R Z4020 u20 20),(R u65 Z130 65)⟩,⟨Z751,(R (R Z2565 u49 49) u58 58),Z4126,Z751⟩,⟨(R u85 Z1170 85),(R u121 Z2975 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 Z1598 127),Z3708,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z405,(R (R (R Z2138 u41 41) u44 44) u58 58),Z4043,Z405⟩,⟨Z813,(R u120 Z2674 120),Z813,Z813⟩,⟨(R u92 Z1375 92),(R (R Z3099 u123 123) u128 128),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z1752,Z3889,Z1752,Z1752⟩⟩,⟨⟨Z506,Z2250,Z4068,Z506⟩,⟨Z927,Z2753,Z927,Z927⟩,⟨(R u92 Z1439 92),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z1815,Z3944,Z1815,Z1815⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u37 Z1909 37),Z4000,(R u1 Z36 1)⟩,⟨(R u92 Z597 92),Z2348,Z4104,(R u92 Z597 92)⟩,⟨(R u21 Z1083 21),(R (R u120 Z2909 120) u128 128),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1545,Z3439,Z1545,Z1545⟩⟩,⟨⟨(R Z164 u20 20),Z2048,(R Z4024 u20 20),(R Z164 u20 20)⟩,⟨Z782,Z2591,Z4133,Z782⟩,⟨(R u120 Z1226 120),(R u121 Z2979 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R Z1627 u28 28),Z3715,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨Z463,(R (R Z2143 u44 44) u58 58),Z4051,Z463⟩,⟨Z822,(R u120 Z2684 120),Z822,Z822⟩,⟨(R u92 Z1425 92),(R u127 (R u121 Z3143 121) 127),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z1758,Z3918,Z1758,Z1758⟩⟩,⟨⟨Z517,Z2255,Z4072,Z517⟩,⟨Z971,(R u120 Z2793 120),Z971,Z971⟩,⟨(R u85 Z1481 85),(R u64 Z3277 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z1844 u44 44),Z3962,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1937 101),Z4008,(R u65 Z69 65)⟩,⟨Z654,(R (R (R Z2482 u110 110) u111 111) u128 128),Z4112,Z654⟩,⟨(R u85 Z1109 85),(R u121 Z2932 121),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1552,Z3524,Z1552,Z1552⟩⟩,⟨⟨Z183,(R u120 Z2054 120),(R Z4031 u20 20),Z183⟩,⟨Z789,Z2639,Z4143,Z789⟩,⟨(R u121 Z1274 121),(R u59 (R u57 Z3001 57) 59),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3763,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z478,Z2167,Z4055,Z478⟩,⟨(R u85 (R u65 Z868 65) 85),Z2689,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u92 Z1430 92),(R u64 Z3172 64),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1763,Z3925,Z1763,Z1763⟩⟩,⟨⟨Z542,Z2260,Z4080,Z542⟩,⟨Z1038,Z2804,Z1038,Z1038⟩,⟨(R u85 Z1493 85),Z3317,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z1869,Z3978,Z1869,Z1869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1890 101),Z3986,(R u65 Z23 65)⟩,⟨Z559,Z2265,Z4086,Z559⟩,⟨(R u85 Z1064 85),(R u127 (R u120 Z2841 120) 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1530,Z3325,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1996 101),(R Z4017 u20 20),(R u65 Z127 65)⟩,⟨Z724,(R u121 Z2516 121),Z4121,Z724⟩,⟨(R u85 Z1156 85),(R (R u121 Z2945 121) u123 123),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u127 Z1592 127),Z3619,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z366,(R u121 Z2102 121),Z4037,Z366⟩,⟨Z807,Z2647,Z4156,Z807⟩,⟨Z1341,(R u59 (R u57 Z3015 57) 59),Z1341,Z1341⟩,⟨Z1712,Z3861,Z1712,Z1712⟩⟩,⟨⟨Z501,(R Z2220 u123 123),Z4065,Z501⟩,⟨Z921,(R u101 (R u85 Z2742 85) 101),Z921,Z921⟩,⟨(R u92 Z1436 92),(R (R Z3208 u110 110) u128 128),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z1808,Z3938,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1896 101),Z3994,(R u65 Z31 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2340,Z4098,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u120 Z2906 120) u128 128),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1540,Z3372,Z1540,Z1540⟩⟩,⟨⟨Z141,Z2042,(R Z4021 u20 20),Z141⟩,⟨Z753,Z2588,Z4128,Z753⟩,⟨(R u120 Z1215 120),(R u121 Z2976 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u127 Z1599 127),Z3710,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z2140 u41 41) u44 44) u58 58),Z4047,(R u1 Z417 1)⟩,⟨Z816,(R u120 Z2678 120),Z816,Z816⟩,⟨(R Z1393 u123 123),(R u127 (R u121 Z3132 121) 127),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1753,(R Z3900 u20 20),Z1753,Z1753⟩⟩,⟨⟨Z512,Z2251,Z4069,Z512⟩,⟨Z929,(R u120 Z2790 120),Z929,Z929⟩,⟨(R u92 Z1440 92),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z1817,Z3946,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1912 37),Z4002,(R u1 Z38 1)⟩,⟨Z621,(R Z2408 u63 63),Z4105,Z621⟩,⟨(R u85 Z1104 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1546,Z3454,Z1546,Z1546⟩⟩,⟨⟨Z176,(R u120 Z2049 120),(R Z4025 u20 20),Z176⟩,⟨Z783,Z2593,Z4134,Z783⟩,⟨(R u120 Z1227 120),(R u121 Z2980 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u92 Z1633 92),Z3752,(R u92 Z1633 92),(R u92 Z1633 92)⟩⟩,⟨⟨Z471,(R Z2164 u110 110),Z4052,Z471⟩,⟨Z826,(R u120 Z2685 120),Z826,Z826⟩,⟨(R u92 Z1427 92),(R u127 (R u121 Z3144 121) 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z1760,Z3921,Z1760,Z1760⟩⟩,⟨⟨Z518,Z2256,Z4074,Z518⟩,⟨Z983,(R u120 Z2794 120),Z983,Z983⟩,⟨(R u85 Z1482 85),(R u64 Z3280 64),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1849,(R Z3963 u20 20),Z1849,Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1938 101),Z4011,(R u65 Z70 65)⟩,⟨(R Z665 u69 69),(R (R (R Z2484 u110 110) u111 111) u128 128),Z4114,(R Z665 u69 69)⟩,⟨(R u85 Z1110 85),(R u121 Z2933 121),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u127 Z1583 127),Z3564,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z189,(R u120 Z2057 120),(R Z4032 u20 20),Z189⟩,⟨Z794,(R Z2641 u123 123),Z4145,Z794⟩,⟨Z1288,(R u59 (R u57 Z3002 57) 59),Z1288,Z1288⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3776,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z489,(R Z2169 u110 110),Z4056,Z489⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2690 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u92 Z1431 92),Z3178,(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨Z1765,Z3926,Z1765,Z1765⟩⟩,⟨⟨Z545,Z2261,Z4081,Z545⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u127 (R u120 Z2837 120) 127),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,Z3318,Z1500,Z1500⟩,⟨Z1870,(R Z3981 u20 20),Z1870,Z1870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1891 101),Z3987,(R u65 Z25 65)⟩,⟨Z560,Z2266,Z4088,Z560⟩,⟨(R u85 Z1065 85),(R u127 Z2849 127),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1533,Z3331,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1997 101),(R Z4018 u20 20),(R u65 Z128 65)⟩,⟨Z736,Z2537,Z4122,Z736⟩,⟨(R u85 Z1157 85),(R u121 Z2973 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u127 Z1595 127),Z3620,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z396,(R u121 Z2106 121),Z4040,Z396⟩,⟨Z810,Z2650,Z4157,Z810⟩,⟨(R u92 Z1372 92),Z3052,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z1726,Z3868,Z1726,Z1726⟩⟩,⟨⟨Z503,(R (R Z2221 u111 111) u123 123),Z4066,Z503⟩,⟨Z922,(R u101 (R u85 Z2745 85) 101),Z922,Z922⟩,⟨(R u92 Z1437 92),(R (R Z3210 u110 110) u128 128),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z1813,Z3942,Z1813,Z1813⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1898 101),Z3996,(R u65 Z32 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2341,Z4099,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1079 21),(R (R u120 Z2907 120) u128 128),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨Z1541,Z3433,Z1541,Z1541⟩⟩,⟨⟨Z156,(R u120 Z2043 120),(R Z4022 u20 20),Z156⟩,⟨(R Z773 u111 111),Z2589,Z4130,(R Z773 u111 111)⟩,⟨(R u120 Z1221 120),(R u121 Z2977 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1600,Z3712,Z1600,Z1600⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2141 u41 41) u44 44) u58 58),Z4048,(R u65 Z434 65)⟩,⟨Z818,(R u120 Z2679 120),Z818,Z818⟩,⟨(R u92 Z1422 92),(R u121 Z3137 121),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z1754,Z3903,Z1754,Z1754⟩⟩,⟨⟨Z513,Z2252,Z4070,Z513⟩,⟨Z930,(R u120 Z2791 120),Z930,Z930⟩,⟨(R u92 Z1441 92),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z1818,Z3948,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1932 101),Z4003,(R u65 Z65 65)⟩,⟨Z647,Z2435,Z4107,Z647⟩,⟨(R u85 Z1106 85),(R (R u120 Z2911 120) u128 128),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1547,Z3458,Z1547,Z1547⟩⟩,⟨⟨Z177,(R u120 Z2051 120),(R Z4026 u20 20),Z177⟩,⟨Z784,Z2594,Z4138,Z784⟩,⟨Z1229,(R u121 Z2981 121),Z1229,Z1229⟩,⟨(R u92 Z1638 92),Z3756,(R u92 Z1638 92),(R u92 Z1638 92)⟩⟩,⟨⟨Z472,(R Z2165 u110 110),Z4053,Z472⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2686 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u92 Z1428 92),(R u121 Z3150 121),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z1761,(R Z3922 u20 20),Z1761,Z1761⟩⟩,⟨⟨Z519,Z2257,Z4076,Z519⟩,⟨Z988,(R u120 Z2795 120),Z988,Z988⟩,⟨(R u85 Z1484 85),(R u64 Z3283 64),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z1865,Z3966,Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1957 u110 110),Z4012,(R u65 Z71 65)⟩,⟨Z694,(R (R (R Z2485 u110 110) u111 111) u128 128),Z4115,Z694⟩,⟨(R u85 Z1111 85),(R u121 Z2939 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u127 Z1586 127),Z3566,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z2093 121),Z4034,(R Z270 u5 5)⟩,⟨Z796,(R Z2642 u123 123),Z4146,Z796⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u59 (R u57 Z3003 57) 59),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3780,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z492,Z2170,Z4058,Z492⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2691 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1433 92),(R (R Z3205 u110 110) u128 128),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z1798,Z3927,Z1798,Z1798⟩⟩,⟨⟨Z551,Z2262,Z4082,Z551⟩,⟨(R u85 Z1060 85),(R u120 Z2838 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1512,Z3319,Z1512,Z1512⟩,⟨(R u37 Z1873 37),(R Z3982 u20 20),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2722931 ok2722931)
