import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2613037 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (lf 1053944579064430754) (lf 7315529805) (lf 811059)) (node (node (lf 918828892453707908) (lf 1335380) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 999917328870719638) (lf 141304224653533)) (node (node (lf 1237129) (lf 131954281152576) (lf 1237129) (lf 1237129)) (lf 94905178124558541550665754) (lf 1062977070576468132) (lf 3227925)) (node (lf 10773096719422698307588) (lf 140200551866551) (lf 139104396091565) (lf 3244363))) (node (node (node (lf 4630585349) (lf 131951059927056) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 6375989319) (lf 8121131093)) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (lf 101716973740197) (lf 53332555817045) (lf 141304358985967)) (node (node (lf 120407194820755) (lf 16644595832) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311925) (lf 1071984270166999206) (lf 3260709)) (node (lf 56627600613383) (lf 17248559295) (lf 140203907735783) (lf 3211615))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 53331750395921) (lf 8523800631)) (node (node (lf 12147925139) (lf 105565196386356) (lf 12147925139) (lf 12147925139)) (lf 105015777091751) (lf 69825498701915) (lf 141304358969537)) (node (node (lf 1302559) (lf 14362173526) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 136905372803303) (lf 3326251)) (node (lf 8486322024707362447522) (lf 13758931077) (lf 62129722695761) (lf 3342697))) (node (node (node (lf 9731907717) (lf 10604077086) (lf 9731907717) (lf 9731907717)) (lf 106114751783081) (lf 14698569875) (lf 8389615707)) (node (node (lf 12282159251) (lf 117659958689846) (lf 12282159251) (lf 12282159251)) (lf 12416639145) (lf 140202699579551) (lf 3326211)) (node (node (lf 1286289) (lf 138553901154406) (lf 1286289) (lf 1286289)) (lf 35738356146207) (lf 893035) (lf 3391803)) (node (lf 6789194545579406164104) (lf 15637995657) (lf 9445818464107210014928) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 3288702989) (lf 7315496973) (lf 2007267)) (node (node (lf 9961593105863934074886) (lf 1335392) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550856883) (lf 8120967253) (lf 9445872513900345000124)) (node (node (lf 1515669) (lf 688195) (lf 1515669) (lf 1515669)) (lf 16845889723) (lf 1892455) (lf 3277083)) (node (lf 99517145063557) (lf 140200551833759) (lf 139104127393965) (lf 3178833))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 100949364644900102929432590) (lf 7852433461)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759972) (lf 68725987057749) (lf 141304358756543)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 1908841) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 9445602264933595545776) (lf 140203907735727) (lf 3473761))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14027448465) (lf 2039929)) (node (node (lf 12147925125) (lf 117659824472116) (lf 12147925125) (lf 12147925125)) (lf 855785096552530086) (lf 53332690001951) (lf 141304224686273)) (node (node (lf 34636696838159) (lf 138552827412566) (lf 34636696838159) (lf 34636696838159)) (lf 139100905971869) (lf 136904835915945) (lf 3391797)) (node (lf 1384489) (lf 12027664488512300269574) (lf 13577312605488510795824) (lf 3162479))) (node (node (node (lf 1187977) (lf 139648580960286) (lf 1187977) (lf 1187977)) (lf 97318390276241) (lf 1761367) (lf 17114833147)) (node (node (lf 14429708439) (lf 131953610063926) (lf 14429708439) (lf 14429708439)) (lf 12953526453) (lf 1144036915261587614) (lf 3514795)) (node (node (lf 1335331) (lf 16643981419) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 1958123) (lf 3408193)) (node (lf 8560118009301034123400) (lf 127557309087880) (lf 9445818464106941382832) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 92368640737296) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 14832738501) (lf 2056403)) (node (node (lf 10035389090457605750796) (lf 1925283) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1482805) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 17044376608787) (lf 786499) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 108203214755541699262988326) (lf 3490077)) (node (lf 12148121765) (lf 1581121) (lf 62129856897103) (lf 3359063))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 16040714439) (lf 2072821)) (node (node (lf 29139004465171) (lf 11275075624) (lf 29139004465171) (lf 29139004465171)) (lf 9002857885867424645268) (lf 68725718556749) (lf 1153061709118554302)) (node (node (lf 51131384569877) (lf 876628) (lf 51131384569877) (lf 51131384569877)) (lf 95509714816837451367415836) (lf 66528037642281) (lf 3457321)) (node (lf 100616656707719) (lf 811075) (lf 9372026984762366017742) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446959) (lf 132505178579089) (lf 140754200461544)) (node (node (lf 30238650327059) (lf 131953475846196) (lf 30238650327059) (lf 30238650327059)) (lf 855784546461073558) (lf 69825364418591) (lf 1157563659344281792)) (node (node (lf 10551960982613777399822) (lf 1925216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9298010295745849426076) (lf 16175145129) (lf 3522869)) (node (lf 10920688686960707141640) (lf 14430036103) (lf 132507192107217) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 12080930868) (lf 42333143965709) (lf 42333143965709)) (lf 132503030800529) (lf 103367511432038389123694614) (lf 17114816699)) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (lf 12953526441) (lf 1585320401457348688) (lf 3211529)) (node (node (lf 811043) (lf 136355548954736) (lf 811043) (lf 811043)) (lf 69823216607263) (lf 68727060930637) (lf 3522881)) (node (lf 10994736881380318609442) (lf 1679555) (lf 958563) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 9664364560) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 15906480269) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 16644333688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11363716799950764785684) (lf 14967070875) (lf 14093884496544902398014)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 128108608413863) (lf 3522847)) (node (lf 30239724216359) (lf 1441187619047702576) (lf 69826438291535) (lf 3211609))) (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (lf 12819243183) (lf 1712209) (lf 8121147495)) (node (node (lf 46732801122309) (lf 136350717116456) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503578646) (lf 121510666272924) (lf 141304359002361)) (node (node (lf 12684861595) (lf 16912449620) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 16175145191) (lf 3195179)) (node (lf 127005875364007) (lf 1859779) (lf 1974385) (lf 3539303))) (node (node (node (lf 1188959098322862084) (lf 10603888670) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446953) (lf 5839167571) (lf 140754200363192)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297269) (lf 122610245099679) (lf 3227907)) (node (node (lf 1302685) (lf 17046683744) (lf 1302685) (lf 1302685)) (lf 69823350956091) (lf 16712081641) (lf 3473719)) (node (lf 10920940892388331929608) (lf 127008023044231) (lf 132507191877809) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 122060220809414) (lf 14020088513050675216444)) (node (node (lf 118208171532423) (lf 12885688384) (lf 118208171532423) (lf 118208171532423)) (lf 9150449853405433594024) (lf 15906414757) (lf 3457297)) (node (node (lf 1859747) (lf 139654620758136) (lf 1859747) (lf 1859747)) (lf 140200686117047) (lf 16980517101) (lf 3227975)) (node (lf 1925293) (lf 1794255) (lf 974899) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 1417261) (lf 5436448781) (lf 679987)) (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (lf 12282405043) (lf 6510272597) (lf 141304224653501)) (node (node (lf 1515671) (lf 136352327729216) (lf 1515671) (lf 1515671)) (lf 12819341499) (lf 1099005867595432100) (lf 3211543)) (node (lf 99517413531813) (lf 140200551866527) (lf 132507057627309) (lf 3293515))) (node (node (node (lf 4630618117) (lf 136349106503696) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 7449731143) (lf 8121131061)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 103916265447589) (lf 68725718605909) (lf 141304358985951)) (node (node (lf 120409073901723) (lf 16912449603) (lf 120409073901723) (lf 120409073901723)) (lf 35738221912093) (lf 1044962122311188646) (lf 3309861)) (node (lf 56628540203047) (lf 12953559217) (lf 132507192058063) (lf 3318163))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 62128917192721) (lf 7986798679)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 53332690034719) (lf 141304358904001)) (node (node (lf 17044242358287) (lf 15772336214) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472877) (lf 16175145191) (lf 3457327)) (node (lf 8486285992611741450374) (lf 1613957) (lf 62129722499121) (lf 3178861))) (node (node (node (lf 11342520453) (lf 131951999451166) (lf 11342520453) (lf 11342520453)) (lf 132503030849705) (lf 981902380672499858) (lf 8389615675)) (node (node (lf 14429642899) (lf 12214599734) (lf 14429642899) (lf 14429642899)) (lf 136901614297257) (lf 140202699514015) (lf 3350935)) (node (node (lf 1581213) (lf 139653412798566) (lf 1581213) (lf 1581213)) (lf 69823350956079) (lf 909419) (lf 3277117)) (node (lf 8560118009301034123428) (lf 127557309087940) (lf 9445818464107210014896) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 14027432133) (lf 2007251)) (node (node (lf 927837190414786694) (lf 15435874339) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 189124053745748) (lf 9445872513899808129212)) (node (node (lf 1515657) (lf 1597524) (lf 1515657) (lf 1515657)) (lf 12550824091) (lf 61029942616103) (lf 3326235)) (node (lf 12148088997) (lf 140200551768223) (lf 9298240007368015970476) (lf 3391829))) (node (node (node (lf 11074117765) (lf 10469269532) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 14027448519) (lf 16980582645)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 53332555767837) (lf 140204578824383)) (node (node (lf 1286173) (lf 14362001492) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 66528037642343) (lf 3375401)) (node (lf 100617059377319) (lf 565315) (lf 140203773452495) (lf 3490145))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 132505178595473) (lf 1693419988264583272)) (node (node (lf 99516339626117) (lf 12080382004) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552530070) (lf 69825498701903) (lf 141303956250817)) (node (node (lf 52228882882575) (lf 139652339056726) (lf 52228882882575) (lf 52228882882575)) (lf 139100905906333) (lf 15638257833) (lf 3424565)) (node (lf 26940786663461) (lf 14430101703) (lf 13577312605488242360368) (lf 3211631))) (node (node (node (lf 1384585) (lf 11274616867) (lf 1384585) (lf 1384585)) (lf 132503030833321) (lf 6376054855) (lf 16980599003)) (node (node (lf 12282159239) (lf 136351656640566) (lf 12282159239) (lf 12282159239)) (lf 136902151184565) (lf 6510338141) (lf 3547567)) (node (node (lf 303139) (lf 16644923512) (lf 303139) (lf 303139)) (lf 34638307647519) (lf 1925347) (lf 3440961)) (node (lf 8560118009301034107016) (lf 127557309071496) (lf 9445818463007429755056) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 98965710602256) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 15906480325) (lf 2056371)) (node (node (lf 10035389090457605750792) (lf 16107044899) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 29140480991253) (lf 14967087323) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 1597536) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 108203214782563847118569510) (lf 3522845)) (node (lf 12148056197) (lf 1441187619047702576) (lf 62129856897071) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 105563585773596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468943) (lf 16040845519) (lf 16980549813)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 68725718556701) (lf 1153061709118423230)) (node (node (lf 10478164998020038606868) (lf 1925204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187765) (lf 1621361844068098150) (lf 3506473)) (node (lf 127005875314855) (lf 1614019) (lf 8855513644349823500462) (lf 3408231))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 16174948497) (lf 1153058410180968632)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719541) (lf 69825364353055) (lf 3162371)) (node (node (lf 10551960982613777367054) (lf 16107044960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1564735) (lf 2040041) (lf 3359031)) (node (lf 10920940892388331929636) (lf 15503777927) (lf 132507192107185) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 12214255651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7084346957107568115856) (lf 122609976631495) (lf 16846119099)) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184553) (lf 1859683) (lf 3244301)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (lf 106115691405495) (lf 68727060930605) (lf 3547567)) (node (lf 1433773) (lf 1794253) (lf 958515) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 117657408552976) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 8707854109071898083468) (lf 1126034062429536434)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 11363716796102272647188) (lf 14698569883) (lf 14093884496544365527102)) (node (node (lf 102814874558611) (lf 16107044931) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 127008828350631) (lf 3178789)) (node (lf 56628003282983) (lf 175926223028272) (lf 69826438291503) (lf 3227993))) (node (node (node (lf 4764852231) (lf 10469769244) (lf 4764852231) (lf 4764852231)) (lf 16040468655) (lf 62128917192783) (lf 8121147447)) (node (node (lf 10182836931262867980292) (lf 138549740404776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11437512780695877238806) (lf 138553297944732) (lf 141304359002353)) (node (node (lf 14832345237) (lf 17046683732) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 16712016103) (lf 3244331)) (node (lf 127005338427527) (lf 1613893) (lf 62129856946281) (lf 3178857))) (node (node (node (lf 9731907719) (lf 117658348077086) (lf 9731907719) (lf 9731907719)) (lf 62125695639569) (lf 6107603027) (lf 1153058410180968632)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719529) (lf 140202699612319) (lf 3252619)) (node (node (lf 10671595665) (lf 15435915366) (lf 10671595665) (lf 10671595665)) (lf 35738356211759) (lf 136905372803241) (lf 3506487)) (node (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 141303419347153) (lf 3359091))) (node (node (node (lf 112710479093893) (lf 1597475) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 122060220809366) (lf 14020088513050138345532)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 16443285669) (lf 3490065)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 16175177933) (lf 3342663)) (node (lf 1433763) (lf 1794243) (lf 1007715) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 5167947789) (lf 111830139851395718072385586)) (node (node (lf 43432789811215) (lf 14362632278) (lf 43432789811215) (lf 43432789811215)) (lf 12550840499) (lf 8120885333) (lf 9445872513900345131228)) (node (node (lf 12416376969) (lf 138551351017536) (lf 12416376969) (lf 12416376969)) (lf 12685107379) (lf 1099008066618687652) (lf 3277079)) (node (lf 95119098552453) (lf 105015642808479) (lf 16980484301) (lf 3342667))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 7449862223) (lf 8389566549)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (lf 101716973625493) (lf 68725718605853) (lf 141304358887647)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 1071984270166769830) (lf 3211559)) (node (lf 56628540137479) (lf 17248559293) (lf 132507192058031) (lf 3375457))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 12396716465226540220432) (lf 7986798647)) (node (node (lf 10537312389) (lf 13087703092) (lf 10537312389) (lf 10537312389)) (lf 100617327796375) (lf 53332690001999) (lf 141304224751857)) (node (node (lf 34636696870935) (lf 131955757547606) (lf 34636696870935) (lf 34636696870935)) (lf 103915996946589) (lf 132506789404841) (lf 3211569)) (node (lf 8486322021408760414342) (lf 13758931077) (lf 13577312605488510992464) (lf 3309933))) (node (node (node (lf 1122437) (lf 136350046027806) (lf 1122437) (lf 1122437)) (lf 132504104607919) (lf 6241820693) (lf 8523833435)) (node (node (lf 10671546503) (lf 126456051843126) (lf 10671546503) (lf 10671546503)) (lf 16711622839) (lf 1144036915530088606) (lf 3416479)) (node (node (lf 1581201) (lf 16107044971) (lf 1581201) (lf 1581201)) (lf 69823350956063) (lf 1007723) (lf 3350935)) (node (lf 8560081976655523119240) (lf 114362498449544) (lf 8892402629997261095088) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 14832771277) (lf 2007219)) (node (node (lf 927837191354318991) (lf 15436374118) (lf 927837191354318991) (lf 927837191354318991)) (lf 12550824083) (lf 1794139) (lf 9335178535360133824700)) (node (node (lf 101165137297544) (lf 14362001475) (lf 101165137297544) (lf 101165137297544)) (lf 16845856923) (lf 108203214782563847118798918) (lf 3391773)) (node (lf 11342749829) (lf 7084410014100092207262) (lf 1957999) (lf 3424597))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 14966989007) (lf 2040053)) (node (node (lf 7748434236364146507923) (lf 11274977320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002839869819446395028) (lf 53332555702301) (lf 140203773386943)) (node (node (lf 33537051025429) (lf 786516) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 62129454243881) (lf 3408169)) (node (lf 96218610196615) (lf 581699) (lf 140203773452463) (lf 3514795))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 62125695688745) (lf 16174948557) (lf 141303956283577)) (node (node (lf 810733704834072708) (lf 126455917625396) (lf 810733704834072708) (lf 810733704834072708)) (lf 828762948696850582) (lf 53332689936415) (lf 1157564759124345024)) (node (node (lf 52231030431767) (lf 15435874400) (lf 52231030431767) (lf 52231030431767)) (lf 7084401006900703232156) (lf 16712081641) (lf 3473717)) (node (lf 22542605918217) (lf 15503843527) (lf 13577312604388730732592) (lf 3244399))) (node (node (node (lf 15944059559941) (lf 11275624488) (lf 15944059559941) (lf 15944059559941)) (lf 132504104607917) (lf 6376054807) (lf 16980598971)) (node (node (lf 14429642887) (lf 138550679928886) (lf 14429642887) (lf 14429642887)) (lf 12416622761) (lf 53332690051153) (lf 3383707)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 69823216672815) (lf 2056427) (lf 3473729)) (node (lf 385069) (lf 12175328519692063703106) (lf 974965) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 13758931085) (lf 1859795)) (node (node (lf 10035389090457605734408) (lf 16107462768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11363464594523139899412) (lf 14832853147) (lf 14093884496544902529118)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311931) (lf 108203214782563297027211302) (lf 3359007)) (node (lf 6641602578041397330052) (lf 1441187619047702576) (lf 69826572574799) (lf 3490135))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (lf 91277957943850287122137102) (lf 14966972559) (lf 2007221)) (node (node (lf 29139004465157) (lf 11275165736) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 10478164998020038606860) (lf 16107044948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472891) (lf 13282196226605860044840) (lf 3522857)) (node (lf 127004935774343) (lf 1630403) (lf 9372026984762365821102) (lf 3424615))) (node (node (node (lf 22541129293831) (lf 10603749406) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446957) (lf 1080978823360118928) (lf 140754200461496)) (node (node (lf 30238650327047) (lf 138550545711156) (lf 30238650327047) (lf 30238650327047)) (lf 101717107974313) (lf 105785658228184424664186910) (lf 3187075)) (node (node (lf 122608365592719) (lf 16643981408) (lf 122608365592719) (lf 122608365592719)) (lf 35738356244535) (lf 16712016041) (lf 3408183)) (node (lf 89464347790445215167578120) (lf 127008023109831) (lf 132507192074417) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 12215148598) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8855301943827497320592) (lf 122609976631447) (lf 2072701)) (node (node (lf 118209782145171) (lf 12885590080) (lf 118209782145171) (lf 118209782145171)) (lf 16711688377) (lf 1892579) (lf 3293453)) (node (node (lf 1368227) (lf 139654083887216) (lf 1368227) (lf 1368227)) (lf 140200686117051) (lf 13429734148749316948012) (lf 3178821)) (node (lf 1417379) (lf 1925325) (lf 1007735) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 9664462864) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 6376005711) (lf 2007157)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 93091568025196665124454420) (lf 9224371956933029675162) (lf 14093884494345342271550)) (node (node (lf 120407060603027) (lf 16107724912) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 131407143297191) (lf 3195173)) (node (lf 30239321546759) (lf 175926223011888) (lf 69826438094895) (lf 3277145))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 53331750412305) (lf 8523800679)) (node (node (lf 10182981046450943836164) (lf 139649252048936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437512784544503480342) (lf 138553297830044) (lf 141304359002305)) (node (node (lf 12684861581) (lf 14362083414) (lf 12684861581) (lf 12684861581)) (lf 106115557138605) (lf 1908967) (lf 3260715)) (node (lf 127005875298439) (lf 1459208065340948484) (lf 62129856946225) (lf 3260777))) (node (node (node (lf 11342520455) (lf 10603986974) (lf 11342520455) (lf 11342520455)) (lf 62126769446929) (lf 14698602707) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 13087719478) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526455) (lf 140202699579599) (lf 3260675)) (node (node (lf 1302673) (lf 131956831289446) (lf 1302673) (lf 1302673)) (lf 35738356211743) (lf 16175145129) (lf 3522871)) (node (lf 101716168335497) (lf 14027382981) (lf 132507057660081) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 1597603) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 118211594469526) (lf 14020088509751603462204)) (node (node (lf 118209782145159) (lf 12885778496) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 1099008067021586628) (lf 3522833)) (node (lf 29140078370853) (lf 140200686117023) (lf 16175177901) (lf 3162443)) (node (lf 1532079) (lf 1053962173398220994) (lf 1007699) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 7315628109) (lf 2056437)) (node (node (lf 43433863667727) (lf 786467) (lf 43433863667727) (lf 43433863667727)) (lf 12148170899) (lf 8120967255) (lf 9445872513900345131196)) (node (node (lf 1220745) (lf 139650862661696) (lf 1220745) (lf 1220745)) (lf 16845873339) (lf 1099008067021340836) (lf 3162395)) (node (lf 11611218085) (lf 140200551833775) (lf 16980484269) (lf 3359055))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 7449731087) (lf 8389566517)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 6936804533563976614036) (lf 53332555767885) (lf 141304358887615)) (node (node (lf 981886983952629915) (lf 17046683715) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311901) (lf 1071983720075411622) (lf 3227943)) (node (lf 88858040197222780681601030) (lf 17248559281) (lf 140203907735759) (lf 3408225))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 16174948559) (lf 7986667575)) (node (node (lf 12147990677) (lf 12080283700) (lf 12147990677) (lf 12147990677)) (lf 105015642742935) (lf 69825498701911) (lf 141304224751809)) (node (node (lf 52228882915351) (lf 136353804124246) (lf 52228882915351) (lf 52228882915351)) (lf 139100905971885) (lf 16712016103) (lf 3375413)) (node (lf 8486322024707295297670) (lf 1630279) (lf 13577312605488510992432) (lf 3342701))) (node (node (node (lf 11342585993) (lf 138549069316126) (lf 11342585993) (lf 11342585993)) (lf 106114751766697) (lf 102762974726246480931749908) (lf 8523833403)) (node (node (lf 12282224791) (lf 12214689846) (lf 12282224791) (lf 12282224791)) (lf 106115288703145) (lf 1144036915530023070) (lf 3449251)) (node (node (lf 105563720745104) (lf 16108052592) (lf 105563720745104) (lf 105563720745104)) (lf 34638576148511) (lf 1941739) (lf 3375425)) (node (lf 8560118005452542083208) (lf 127556637982856) (lf 9445818464107209818288) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 15906513101) (lf 2056419)) (node (node (lf 927837191354310790) (lf 1925155) (lf 927837191354310790) (lf 927837191354310790)) (lf 6863008549520194945170) (lf 6376104027) (lf 9445872510601273245884)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 108203214782563847118798886) (lf 3440925)) (node (lf 99517413499013) (lf 9371810785588751483038) (lf 69826572574823) (lf 3490133))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 16040730831) (lf 16712114357)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 68725987057693) (lf 1153061709118554334)) (node (node (lf 51129237069845) (lf 15435874388) (lf 51129237069845) (lf 51129237069845)) (lf 68723570745373) (lf 66527500754985) (lf 3424553)) (node (lf 127005338443943) (lf 680003) (lf 140203773255855) (lf 3539297))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 14027432081) (lf 141303956185273)) (node (node (lf 1237015) (lf 12080472116) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 69825498701855) (lf 1157564758855909568)) (node (node (lf 10551960982613777399830) (lf 876640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 9298023808194401632412) (lf 1974505) (lf 3506485)) (node (lf 57727112241189) (lf 15503909063) (lf 141303419363565) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 12080021539) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 5839052823) (lf 17114816731)) (node (node (lf 14429905047) (lf 139650191573046) (lf 14429905047) (lf 14429905047)) (lf 16711622837) (lf 6510321745) (lf 3178761)) (node (node (lf 417827) (lf 17046683755) (lf 417827) (lf 417827)) (lf 69823216672799) (lf 1941613) (lf 3506497)) (node (lf 368675) (lf 1695949) (lf 1007733) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 15906611405) (lf 1859763)) (node (node (lf 14027202705) (lf 16643981347) (lf 14027202705) (lf 14027202705)) (lf 11363716799950764785700) (lf 14967070931) (lf 14093884496544902529086)) (node (node (lf 10404369013426366930962) (lf 15436636262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33539064504349) (lf 131407277777063) (lf 3490079)) (node (lf 1368103) (lf 175926223028284) (lf 69826572574767) (lf 3178841))) (node (node (node (lf 1543626759) (lf 10469670940) (lf 1543626759) (lf 1543626759)) (lf 11879702695) (lf 16040714383) (lf 8523817079)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578662) (lf 139103053652125) (lf 1148555359906676926)) (node (node (lf 10478164998020038557708) (lf 16643981396) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 103916399665309) (lf 1621361844068098088) (lf 3162411)) (node (lf 100617059360903) (lf 1728707) (lf 9372022478413690945710) (lf 3457383))) (node (node (node (lf 22541129293829) (lf 13087522846) (lf 22541129293829) (lf 22541129293829)) (lf 35737416572945) (lf 1728595) (lf 136905574121656)) (node (node (lf 47830836371463) (lf 139650057355316) (lf 47830836371463) (lf 47830836371463)) (lf 12416639157) (lf 140202699612375) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 16912449632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356244511) (lf 1908905) (lf 3424567)) (node (lf 10920940888539839889416) (lf 118211393151111) (lf 141303419363537) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 118211661586583) (lf 14020088513050675347516)) (node (node (lf 100615985488007) (lf 117660629778496) (lf 100615985488007) (lf 100615985488007)) (lf 16711622825) (lf 15637979301) (lf 3244303)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (lf 106115691372719) (lf 13429788191944845393964) (lf 3211591)) (node (lf 1532077) (lf 1695939) (lf 974931) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 126453501706256) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 7449747535) (lf 8389599349)) (node (node (lf 1812111379) (lf 17046683683) (lf 1812111379) (lf 1812111379)) (lf 11363716799950764670996) (lf 1810525) (lf 115457101795695841518534718)) (node (node (lf 120409073885339) (lf 16643981379) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 1071984270166999238) (lf 3227941)) (node (lf 56628540153895) (lf 12953575613) (lf 110620845065368920025317422) (lf 3391835))) (node (node (node (lf 4764917767) (lf 10469859356) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 62128917192781) (lf 8523800663)) (node (node (lf 10537312403) (lf 100067638165556) (lf 10537312403) (lf 10537312403)) (lf 101717107957911) (lf 1826911) (lf 141304358969585)) (node (node (lf 8117414155484147122316) (lf 126458199326806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 15638257833) (lf 3309867)) (node (lf 6715398561535624495238) (lf 1679557) (lf 62129856716849) (lf 3309929))) (node (node (node (lf 1122439) (lf 126454441230366) (lf 1122439) (lf 1122439)) (lf 91882494582086001678942224) (lf 14430134419) (lf 8523849851)) (node (node (lf 10671546515) (lf 12214501430) (lf 10671546515) (lf 10671546515)) (lf 136902151184567) (lf 122609976598687) (lf 3293443)) (node (node (lf 1581215) (lf 136354877866086) (lf 1581215) (lf 1581215)) (lf 69823350956087) (lf 16712016041) (lf 3359035)) (node (lf 101716168319113) (lf 13356277897) (lf 141303419117745) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 688163) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959873587) (lf 122060220711062) (lf 141304224719037)) (node (node (lf 1237141) (lf 15772155968) (lf 1237141) (lf 1237141)) (lf 4228341787) (lf 1099008067021586596) (lf 3178773)) (node (lf 29139809902597) (lf 105015911309471) (lf 139104396091597) (lf 3195211)) (node (lf 1532067) (lf 1679437) (lf 1007667) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b24bec35d072d 0x2606495897f890e 0x260424484851279 0xa9c30682b09303) (w 0xac614182ca854f 0x1a624c1c189054d 0x19041b789858cbe 0xdd41bd8200930f)) (q (w 0x17dc2fe869886eb 0x1a3c303868a8bef 0x1a3e26e84788d17 0xaea3c8c8010f21) (w 0x1d4a4c4c5110c02 0x133c4c3498b9002 0x263e3fb87f4931b 0x182428349918f4e))) (q (q (w 0x66415b45018a02 0x6040f8836d0a0f 0x1b5436d871b0e76 0x190400286d30db2) (w 0x22e123808a9327 0x1a5a4cac6170a41 0x184435749978b1e 0x1a642ff82b89333)) (q (w 0x1ba4402875b1337 0x1b9e3c987950dce 0x3643c9c2790571 0x267633486848f2b) (w 0x1ffa4cfc0e908f5 0x268e3f989a19002 0x624d2c6790d32 0x71a4d3c0df01ca)))) (q (q (q (w 0x229a4d4c23d0582 0x26724d5c90305ee 0x24e24cec62b0d72 0x25da4d6c9350af2) (w 0x23e24d7c62f0c66 0x26ce4ab89b18d8e 0x1c3232dc2ef0cb6 0x20043f0470d8fee)) (q (w 0x1af434449b58ffe 0x1f9c38749b78cd2 0x1fdc3b4470f8e96 0x26ee17a89aa9373) (w 0x26f636086b91209 0x26f44bd86c7120d 0x27063f8877e937f 0x26ac4dd82f11171))) (q (q (w 0x26ee0af885c9357 0x26da4e1c6690d11 0x1e924e2c3410c66 0x18124e3c7ff1002) (w 0x19423edc6ed0fb6 0x1ae432c49c98c56 0x22e24e6c55f1397 0x19424e7c2ed05de)) (q (w 0x1f9c3a549d18d72 0x274e29585ca8e97 0x25524eac9bb11f1 0x25644588957139a) (w 0x275e1e88050939b 0x25dc4bc86bd1205 0x262c3a349bf937e 0x19624edc2b713b3))))) (q (q (q (q (w 0xe2416549dd8abe 0x1e2e3fb878a93bf 0x13f24f0c57909f9 0x1c3c14e49e38aae) (w 0x1bb43a3470f826e 0x279e1e7852293cb 0x1d223d5c7ad0f55 0x27ae1c989e99372)) (q (w 0x20244f6c7ab09e1 0x27c61e7847c93df 0x234a3c6c7e70f19 0x273e4e788a305ee) (w 0x11fa4f9c6690d0d 0x27de27089f587a2 0x1d9a4fcc35f0d31 0x58c41449fb9002))) (q (q (w 0x27fe4c5876693fb 0x1962500c39b056e 0xbdc4164a038ab2 0x1c0c06e4a059086) (w 0x281e13382008e07 0x8b6118822d056d 0xa6a118c753056d 0x17cc14a475384f2)) (q (w 0x20043e84295853e 0x18bc31588d4853f 0x282e2bc868a9413 0x1c42506c9ff0735) (w 0x18ac49b46e98dd2 0x1cfc3d187828e23 0x234a507c1f107da 0x195a508c6330c56)))) (q (q (q (w 0xf4400c4a138abe 0x18cc1a08688942b 0x7c43718740942f 0x276e4ed87528e83) (w 0x195c50cc60b08f9 0x1fdc3f14a1b87a2 0x18ec4ed4a1d8e92 0xa2c16549db84f2)) (q (w 0x28861a9839a943f 0x261a4cfc4e1133d 0x231a4c3c4f1138e 0x21324e3c837018e) (w 0x102c1f44a2382b2 0x8441004a2587ce 0x28a63fb8748944f 0x248644c89210031))) (q (q (w 0x28ae17082f711d5 0x28b625b857f0d15 0x802517c3490555 0x27ec3ff43818702) (w 0xe72518c39b13f7 0x1eb43c74a3393d2 0x28561da8a148f1f 0x23e251ac61908f9)) (q (w 0x56442e4a3782c6 0x5cc0ba81e69473 0x1f963f387e49477 0x28fe3258a3d8ed6) (w 0x20043d84a418736 0x291617b88bc9487 0xb32523c6650d31 0x19ac24e4a498c32)))))) (q (q (q (q (q (w 0x29361d082ca9497 0x255239fc73f03e1 0x1ffa527c8b105ee 0x1a744e9829f853e) (w 0x47424e49d38b1e 0x215c00c4a5188c2 0x3b4071884b9096 0x269c42d485781d2)) (q (w 0x269e42b8885121e 0x21d2529c4af026d 0x29560ba8177059a 0x28be1418633145d) (w 0x295e2ae826f03d1 0xbac0df81fd051d 0xe5a179c17505e6 0xb42814a5993fe))) (q (q (w 0x29763a587f894b7 0x12bc33c4a5f8cf2 0x251435f894a94c3 0xe741cb825906be) (w 0x280612c8a0094c7 0x2514532c35f0c82 0x299e35c86c51296 0x19f40bd856f09fd)) (q (w 0x1b943a487f5052e 0x12a41908a630ed2 0x18a413c8a671292 0x238447b88c91256) (w 0xb9417a82ef115e 0x65c32b865105ee 0x18b41e7851b0a32 0x299e4c587f294c7)))) (q (q (q (w 0xd7c3208a59056d 0x19e453382b694d3 0x299e32f835f0c82 0x231a535c40f09f9) (w 0xbbc45f4a6d85de 0xb9446f4a6f85ca 0x29ce1af82b694e3 0x1fd253ac62d0cad)) (q (w 0x29de1cb89b99372 0x24ec53cc32114d1 0x1ac453dc27911ea 0x18ac0df8939047a) (w 0xbd417282f70c0e 0x19643288a7114da 0x1cb253ec19702ea 0x1daa396c7490fee))) (q (q (w 0xa5a53fc72f0fce 0x2a0e13c8a819466 0x13fc28184130b15 0x24d412c8a8302f6) (w 0x29ec19081f30d7e 0x189c47a88ad037e 0x29b417a82e505ee 0x24e4316865714e2)) (q (w 0x24cc28d819702ea 0x1474531848314fa 0xe6a53dc04f0a32 0x9645064a838ece) (w 0x9e450088ac950b 0x29b417b864106be 0x23d449d893514e2 0x1b1c35c86c50cae))))) (q (q (q (q (w 0x65c53e8a7b0c56 0x120c28e8519009e 0x19cc30d4a0194c6 0x12bc52f829694c7) (w 0x1f2a536c627065a 0x1f2e2cf83ed1382 0xe6a4e0c17b03a5 0x19a43574a7186ca)) (q (w 0x20143f3875694f7 0x29f634c82b70eaf 0x1439d87df0db1 0x140c10d858a950f) (w 0xd1c1004a8989fa 0x1cbe3f3872e9517 0x19e2545c3391515 0xa5a546c6e50fea))) (q (q (w 0xa0c1564a8f84f2 0x8c637682309523 0x46608c84b50939 0x13f2376c64114e5) (w 0x19b430d4a738b0a 0x9e415b4a93851a 0x2a5e0c882a8952b 0x80254cc6411529)) (q (w 0x1b8219dc33b0696 0xa1c05646e18dc6 0xdfc10b82008dc7 0xa0c15882ad0556) (w 0x2a76144861a9537 0x1df436a87750779 0xd7c54c4a9f87da 0x2a86335861a9533)))) (q (q (q (w 0x29f2551c65f0cf1 0x197c32084cf06de 0x2a9e3f98678954b 0x19e2554c62d0ca1) (w 0x27a41cb4aab94ee 0x1e52556c29913d3 0x19c410047958c8e 0x2abe4dc86768ce3)) (q (w 0x2ac61908627073a 0x19da559c5730ced 0x1b6400245bd8b7a 0x18b427e46d98db6) (w 0x2ad60bd85008db7 0x11745314ab78ade 0x2ae6018819494c7 0x1df436a87c30ae9))) (q (q (w 0xa0c1544abb87da 0x1cd63758734957b 0xadc3aec6eb0eb9 0x2b060d78200957f) (w 0x7c2375c6eb0ea1 0x64455e4751950e 0x2a4616c8a90950f 0xada39dc73b03e1)) (q (w 0x1e041f64ac38c02 0x2b1619982008f03 0x2b1e1a283370401 0x1f4a564c9b90cf9) (w 0x2b2e3d487d38faa 0x2b3635c86bf12e5 0x2b344bd86c512e9 0x2b4622f8a92959f))))))) (q (q (q (q (q (q (w 0xb7e30d82df05e5 0xa3a179c2170555 0xb6415840a98152 0x2b4e2c384fe851f) (w 0x1256ac5ff0d31 0x1cc2369c6d50da6 0x15b433846d58faa 0x191c1ae82bc8adb)) (q (w 0x1cc633486b08ce3 0xad615e85f90569 0xaea15ec4ab1061 0x17cc5554ad784f2) (w 0x2b6632f8a6906be 0xb2a558c2591561 0x2a52326c60d0c9a 0x12fc23d4adb94b2))) (q (q (w 0x17fc33c4add819e 0x1d243fa8adf8532 0x1fbc38346e58dca 0x1d2613b82ca8e0f) (w 0x189c3fd874f15bd 0x1cae400872a8feb 0xa5a3fdc35d1529 0xc2c30d4ae193d2)) (q (w 0x95c1ce430d861a 0x2b96196883295c7 0x2b9e177862f0cad 0x2b12574c2f514e9) (w 0x64c1564ac5867a 0x2bb64ff82b495d7 0x14645544aef8736 0x18bc16c865295e3)))) (q (q (q (w 0x2a2455c84fe95e7 0x28044ac4ab98b16 0x2bde1728a7495eb 0x1941f54af98a32) (w 0x140c36d8195081e 0x18b455c862d077e 0x2b9c0e4895102ea 0x5d457c81bf03e6)) (q (w 0x1ae428d8519009e 0x2bd450086bf0392 0x293c32b451b95e2 0x280428c8649149f) (w 0x1a6228cc62d0a36 0xb2a28dc4d106ca 0x178a55cc2e501ce 0x23a578c5e9081e))) (q (q (w 0x17ec34f423f847e 0x18bc32a469f8a1a 0x2be62c7869495eb 0x2bee0898115141d) (w 0x201257ec29f0b95 0x13d42914aff8fce 0x117c23e4b018a76 0x154c1f44b0381ea)) (q (w 0x13402782cc960b 0x2c2621885b4960f 0x2c2e2cc859b141d 0x195a586c4f50a41) (w 0x8f40e14b0f8a8e 0x2c4630c8a490596 0x19e2589c5fb0a19 0x27943ff4b158966))))) (q (q (q (q (w 0x279601180728fff 0x1eda57fcaff0f69 0x3bc52a47b78faa 0x1cae39587b094ab) (w 0x2bea3d8c5591269 0x14ec53a40838106 0x187c3108938962f 0xb1c02581be9633)) (q (w 0x15e434342c7847a 0x24d42c7892e9637 0x289e11c8a26963b 0xaa258fc0470a45) (w 0xab2590c6090c2e 0x12591c6090c2e 0x1bc57d46e18dc2 0x209a592c133026e))) (q (q (w 0x2baa593c97504b6 0xc0c1c74aeb8c6a 0xe061c383809653 0x1ac4595c2410591) (w 0xb32596c669070e 0x2cbe14182b1047a 0x163c1cc89fb0d39 0xac45978b289663)) (q (w 0x2cce1e983e89653 0xb3a179c2f30559 0x171a59ac19706a6 0x95c4104b378b1e) (w 0x1dcc3b84b3984b2 0x2cee1c082b08ee3 0xaac5978a9b1651 0xde41584a9b8506)))) (q (q (q (w 0xa0c5968a8a9653 0x2cf62b686b0965b 0x2cfe40c825b1269 0x1ed2329c54d0ca5) (w 0xacc52a47b58fce 0x15ec1df84fc8fcf 0xd0c19a820094ab 0x7cc0fe8350866b)) (q (w 0x2d0e27a851e9683 0x2d1640b825b1201 0x1a5a38cc7730e31 0x197c28d4b478cbe) (w 0x1acc2d4856c8a37 0xd945184b498d6a 0x39c4ef4a318a36 0x183c2824b4b8506))) (q (q (w 0x22e21b808a969b 0xb1a11fc049047d 0x5d40e242c782ea 0x7060ba81c0838b) (w 0x16c22dbc5690b6d 0xed41ed45b18ad2 0x16ce2b485b287b7 0x6fa231c3b708c5)) (q (w 0x5d40e341bf82ea 0x70e0ba81c2838f 0x162a2dac5690b69 0x5cc0ca458b8ace) (w 0x26a60ba89a8832b 0x2a2548c62f1521 0xb4c59440a98616 0x2ca616b8b4a8617)))))) (q (q (q (q (q (w 0x2c22513c173144d 0x15842bb45698ad2 0x15d62b085748aef 0x6a20d3c16d034d) (w 0xeac1de41a982da 0xf261d683c8877b 0x6022cfc5630b3d 0x188c3a9418182d6)) (q (w 0x27de07c89f68ea7 0x265a569c63115a5 0x18dc34c4b098c7a 0x27e632089f89697) (w 0x19c24edc62313b5 0x18fc28d467181b2 0x1b9e32086e68a37 0x274a32dc62f0cb5))) (q (q (w 0x190453e49d38c72 0x1a7e31e869e94fb 0x28c2598c63d1661 0x158c5854a318c7e) (w 0x264e0b589929617 0x1236fc6df0009 0x1b7400246d78dae 0x1b7639b81f0800b)) (q (w 0x7c239bc73903e1 0x1d0c11a41f18e7a 0x1ce63af8300846b 0xfb2180c7610601) (w 0x1dfc1f6473d8efa 0x1d7e3c183ec8e87 0x10a21f6c78507d9 0x1e7c24844298f0e)))) (q (q (q (w 0x18163ee86048923 0x1ce238ac8010e29 0x200421447399002 0xc063fb83008853) (w 0x1812248c7f70921 0x1f5437c46058fee 0x8d63ea82348df3 0x1c5a37dc7ad0df5)) (q (w 0x1dcc38947178f5a 0x1bf63b986fc8e27 0x1b723b0c7ef0f91 0x1fbc39e46dd8fde) (w 0x1c763f8871c8e7b 0x1cda36bc7f10dad 0x1fc43a147378fe2 0x1c063ef87008e87))) (q (q (w 0x1c9a38fc7df0e3d 0x1f7c3bc47278fbe 0x1de63ef879a8ee7 0x1ef2390c7cf0e41) (w 0x1f3c002477d8f9e 0x7c63e781f0800b 0x1b7a37ac7a30de9 0x1e8c3af46df8f46)) (q (w 0x1c2e3b2870a8ebf 0x621fbc3f70031 0xecc00c43b7876e 0x1d9643d80188767) (w 0x621dac3b50031 0xfc400c43b98772 0xfee1fd801887e3 0x623bfc8ab0031))))) (q (q (q (q (w 0x23cc00c47839216 0x1e1e49280188f0b 0x623cdc9290031 0x243c00c479f923a) (w 0x1eb646e80188f47 0x623dec9170031 0x231400c47c99226 0x5e00b83fc8033)) (q (w 0xff23e7c87d07f9 0x4c1fe400d801a 0xff644887ce8027 0x1d92054c1770151) (w 0x5e41dc476582d2 0x1dfe436877e8773 0x1e123c1c8810f05 0x22743c3478590f2))) (q (q (w 0x1e6e450879a8f0f 0x1e8a3cfc8950f3d 0x21d43d647a3910a 0x1ef644687bc8f5b) (w 0x623e4c8890f91 0x28fc1ce401990e2 0x1f561b28a408f9f 0x1f7618f83211089)) (q (w 0x9f613e827b0ea1 0x3400980171241 0x3841d947df92d6 0x1b943b447ef81d6) (w 0x18a418f84b3073a 0x38449047f1816e 0x36415c47f781d6 0x287414c480186ba)))) (q (q (q (w 0xb2a43ac2790c96 0x28f41cb48798702 0x21f618f87ce90f7 0xd9443dc87b0c95) (w 0x15142d085e29123 0x1acc122838c9157 0x2332462c66914f6 0x290246ec8d10b1e)) (q (w 0x28fc4be48f384ba 0xc84193882e9217 0x53c0418152921f 0x25f2041c153010a) (w 0x6bc2b64913863e 0x22ac35885210afa 0x245e2a884f50b42 0xaa248ec58d0d2d))) (q (q (w 0x6843a84925805a 0x19a435941a18336 0x24a62608a468ea3 0x287621d843f07d9) (w 0xe7251fc61108f9 0x5ac0e94a4184b2 0x117408c4a4782da 0x15da08cc66b09b2)) (q (w 0x2af23e2c75f0f8a 0x135c3ef4b4f85a6 0x1cc43a8843316a3 0xcc40f8876296a7) (w 0x13841be87508663 0x67c288437d8d7a 0xdbc267869c8ec7 0x2d5e20b868896ab)))))))) (q (q (q (q (q (q (q (w 0x2d4e33489f316a6 0x1f7a5acc3cb0d1d 0x1e125adc4df09b2 0x2d760068013002e) (w 0xaea5afc5ff056d 0xb4c1654b61833a 0x3e607c89f496c7 0x1e943ae89a11335)) (q (w 0x19dc4b6499b8f5e 0x11fa5b2c5610aca 0x198c33c4b6789be 0x1a5a18dc31b16d3) (w 0x27ca5b5c2270452 0x2d7c5b54b6d8d7a 0x1e225afc227044a 0xaaa222c4450e7a))) (q (q (w 0x29ea3c4c28305a6 0x1aec3a84b6b8d76 0x2dc6300851096df 0x2da25b9c227056d) (w 0xfc2884b75862a 0xd4c15b4b77807a 0xd643338b4a96f3 0x2df61e7851e96f7)) (q (w 0xe5a5bfc5a10a86 0xa0c5b14b818622 0x2e0e01883b296c7 0x1b425c2c02503ad) (w 0x2e1e35986b70b42 0x14925c4c6331271 0x5cc5c14b8b8b42 0x2e3607d82d09707)))) (q (q (q (w 0x2d725c7c4bf08fd 0xf1c5c748ff91fe 0x2e3e1b0839a96bb 0x27ca5c8c6670d2d) (w 0x2e4e31983470b02 0x1e8a5cac0170769 0x250c00b800d0026 0x120430a851e9287)) (q (w 0x2e5e2a183cf0b42 0x2e661cd8a7f03b1 0x147c163860f0d6d 0xf3c2d08b8b172e) (w 0x2e6e2298822972f 0x2e761e880fd08f9 0xe5a5cfc771072d 0x17d434d4ba18ed6))) (q (q (w 0x1a764fd869b8d3a 0x12d43ef4ba38736 0x19b43464ba5896e 0x2ea657f869a974f) (w 0x268415c85ff13f1 0xdd45a44bab9316 0xdd459e4bad8d86 0x2cf6361826d04ca)) (q (w 0x2e5a5d7c9a10d31 0x16845784b978a86 0x1b0c2d08b3d0a86 0x2ec61e3847e95e3) (w 0xf3c1f44bb3819e 0x11343ef4bb58a86 0x29dc5514bb7888e 0x1a1a5dcc35f14ef))))) (q (q (q (q (w 0x4c5c14bbb8cda 0x2efe3ae87b8977b 0x2aae25783271555 0x1d7a557caaf072d) (w 0x1e025e0c4cb0982 0x1a5a260c4cb0982 0x138442c4bc38c82 0x202c34d4bc59276)) (q (w 0x2f262c6869a978f 0x2f2e26c84df11fd 0x27ca4efc0fb13bd 0x9941004bcd8d72) (w 0x5cc1544bcf84da 0x2e4c1ba4bd182ee 0x2f4e30982ac9727 0x2f5624086150a45))) (q (q (w 0x2e525ebc4a911d9 0x1d8a5cac3cb07a2 0x4c3cf4bd98c8a 0xae25edc967002e) (w 0x2eaa5eec7671316 0x2b2c2784bab8c82 0x19044cd4acb8b9a 0x2f7e1e083ea9337)) (q (w 0x2b241ce4be1889e 0x11fa564c3250ae6 0xd7c5d54be3879e 0x147c12081be9757) (w 0x1845f04be58a46 0x16c22983e880c3 0xfa4512845480b7 0x2f8421683e897c3)))) (q (q (q (w 0xfa401483e297cf 0xd7c5d58a8297d3 0xee4351861a9507 0x2bba5f5cb0308f2) (w 0x24941554bed833e 0x2fbe12285b2924b 0x2f325f8c75114f6 0x3f423f4b5796ae)) (q (w 0x117c1db4bcd87a2 0x2fd621c84f097e7 0x2e8a5fbc5a90d61 0x19425fcc4cf06ca) (w 0x10bc2da4bfb8d7e 0x2e3e1278b8e97fb 0xada5ffc0410791 0x3006322835b0346))) (q (q (w 0x11e2601c1a50575 0x14642904c0589ae 0x301e34885198a3e 0x12ea604c3210ced) (w 0x1faa25dc4bd07e6 0x110427844bd8f56 0x303625f8b4a9817 0x2c7a607c7d30b95)) (q (w 0x15ec2f54b1f808a 0x5ec375829c9823 0x26464c884f09827 0x2db260ac0ef08f5) (w 0x16a419a83a90ba6 0x2a3440145d38e62 0xcb44c28a8d8cbe 0x1af43984c17895e)))))) (q (q (q (q (q (w 0x18ac36386549833 0x30762a686569837 0x292423e4c1f8c62 0x110c2e64c2181de) (w 0x309602f83b69847 0x1a6a613c55314e9 0x154c5734c298b1e 0x30b63638af49857)) (q (w 0x1482617c6670d31 0x13fa500c51f1402 0x1afc3294c3189ea 0x14ec27a86da8ca7) (w 0x2cae1228b2a9867 0x174a61ac1bd1601 0x12c0e145d39726 0x14ec27a8a009727))) (q (q (w 0x2be631e8af89403 0x171261bc3ef0971 0xcf454b429f853e 0x12cc19689a4952f) (w 0x2a1a4d2c6290cbe 0x154c3284a87868a 0x242261dc62b1873 0x16f434b4c3d8906)) (q (w 0x1da440187f3072a 0x9e419086050fb6 0xd7c32f83b1075e 0x30fe24489088b7b) (w 0x310619384b314ed 0x147a61fcc3f1221 0x31162d58c43879a 0x9e419087db154d)))) (q (q (q (w 0x1a121d7c3b1075e 0xa623edc5790c62 0xeb43b14aa7816e 0xf3c1f347638762) (w 0x19a41a18686988f 0x2492624c5870c62 0xbdc509492585de 0x30ee35c8c3a9427)) (q (w 0x11f2625c3cf0a49 0x30f44884c4d8796 0x313e17782aa987b 0xaaa628c55917f5) (w 0xbd432a4c5385d6 0x315e35c875098ab 0x1a3a62cc5470ca1 0x2f741cb4c5b87aa))) (q (q (w 0x317e3168c5498bb 0x2dc4614c618d82 0x4340ac82ef106a 0x95c1cd4835815e) (w 0x230c0cf87fa98c7 0xbd417788a911e2 0x313a632c64505ee 0x29643fd4c4f8c5e)) (q (w 0x194a633c35d0642 0x197c4fc46538c5a 0x31ae3168c3898d3 0x163c5848aff0a19) (w 0x1942636c3b1075a 0x3b44fa4c6f8a82 0xf5e1eb847e93eb 0x195a638c35d0735))))) (q (q (q (q (w 0x14b46364c7385ee 0x1c5e38b875a98db 0x147c0dd84330b69 0x117400941bb8a46) (w 0x289423e847f085a 0x31d6022804b07d2 0x11f263bc57909fd 0x18b462c4c798096)) (q (w 0x126e24d846298f7 0x2c5a2dec6270b79 0xa8c27f4c7d85de 0x3206177865898ff) (w 0x2fbe3578bef0d65 0x1bb2629c62f18a5 0x17fc641c7b90eba 0xeb42c78c6d0a2a))) (q (q (w 0xeb61af819f0762 0xa621d8c4c718d1 0xa6228ac2790c4e 0xf445124c6d863e) (w 0x321e2d386b4990b 0xae2644c3d307cd 0xa6238bc14f0e2e 0x117c0564c8b84f2)) (q (w 0x323607180c1050e 0x192a5ddc5791775 0x8e42f34c8f8fc2 0xf5e07683d69923) (w 0x140a649c2210b15 0x18c458d4c9589ea 0x325e1af83949637 0x16f264cc06507c9)))) (q (q (q (w 0x96454145bd8c82 0x2ace1928ab29507 0xae23b1c6450ec5 0x320264dc27906be) (w 0x152432b4c9d8a9a 0x327e17b89dc8a93 0x1634650c2590b95 0x32963e985c89947)) (q (w 0x2f92653c321052d 0x2f1a63acb0118ea 0x117c4f84bc78eba 0x151c1e78c749953) (w 0x20d2655c4f518eb 0xa6442a80cf00a6 0x1bac63282bb03b2 0x1d8c3dc875d0e6a))) (q (q (w 0x2454322819f0a5a 0xbdc45482591956 0x9e461e890d1232 0x242446d83210c52) (w 0x24523b1c55314ea 0x22a432083ad1956 0x18ac35c8a13124e 0x236c48c87631246)) (q (w 0xeb661e890d18d6 0x23c43b1c2f5184d 0x30ac46143ad875a 0x156457343ad875a) (w 0x21561d6891b106b 0x190432f84a9075d 0x1b1449388f11246 0x236c3288bfb0d96))))))) (q (q (q (q (q (q (w 0x18a41d6891b1222 0x156442a88c30c5a 0xeb648483ad1236 0x2c6a1d7c6691635) (w 0x17a242ac6690692 0x13d427e45e9888e 0x23c661f891e91b7 0x2bdc47843ad875a)) (q (w 0x117423d4919875a 0x249e18f83969247 0x246261ec1b303cd 0x1a12478c8f10aa6) (w 0x18c433485790d76 0x18ac35c86549233 0x31961bc82ce987f 0xa6014802f0219))) (q (q (w 0x2bda656c3f309cd 0x18d41564caf8aa6 0x8640ca4cb18506 0x32d627a8b7e9967) (w 0x1e0a65bc321072d 0x24cc009800d002e 0x30406487829973 0x11ec1ec8bf29977)) (q (w 0x153457b4bf388fe 0x62c14282a8997b 0x281e1308a06997f 0xfb2660c62b0cad) (w 0x652661c407091e 0x1b6c10b8cc58062 0x282c342860f09fe 0x69a663c6c50af2)))) (q (q (q (w 0x33262868511045e 0x17b62f985ed0571 0x2e9e100833b174d 0x332e05980b90dc1) (w 0x802666c3810e61 0x1a24342821f0606 0x259c0068bda999f 0x943708cc292cf)) (q (w 0xa5c33c82990cee 0x9f613e829897b7 0x2982602c45d1809 0xbca530c65f065a) (w 0x2d840c04cd18192 0x1cec36f871f01b6 0x83433e471f8e7e 0x91c21b85b299a7))) (q (q (w 0xcac669829699ab 0x329a669c98f1452 0x21aa653c16b02de 0x2a944394cd783a2) (w 0x5b407480ef1092 0xe943c44cd982de 0x57c4248aa510e6 0x20ac536886f02da)) (q (w 0x5ac0b7865f02c6 0x20ac536886f0c5e 0x221c44d865f02c6 0x5bc36086c7113e) (w 0x18bc54d4cdb82d6 0x329a0b4c88f02d2 0x21bc313832113d2 0x2a9443982e502d2))))) (q (q (q (q (w 0x21dc0b7816d06ca 0x29b441549e98d22 0xb940b4815910de 0x21fa0b4c16b02de) (w 0x11ec22b86050c4a 0x29f425f84c71106 0x1904376835f0eaa 0x5bc0b6816910e6)) (q (w 0x197c348887702e2 0x28320b4c9e91092 0x2994439460586be 0x5b417b82e510d6) (w 0x19c43549e982de 0x299612e8259101e 0x2e62536c48310fd 0x19c424886b06ca))) (q (q (w 0x3376029816d02ba 0x11942e5869309e1 0x1ccc39a87ab0fb2 0x5ac0b681d11732) (w 0x110c035886b10fe 0x195c2948cdd101e 0x43453280530c56 0x1b1444980af13d2)) (q (w 0x336c43b81691136 0x1cbc66b4169815e 0xc9c1ce876b0aaa 0x1d2349c16b02da) (w 0x1f6404a85cd0812 0x439987350df6 0x28cc653407583de 0x187443780958642)))) (q (q (q (w 0x2ea0f7c65715ce 0x1bcc1ce87010642 0x74436a80750eda 0x1ac407886b0886) (w 0x14a4349882b02c2 0xc000816d03de 0x2994029889b02d6 0x7443968ca68003)) (q (w 0xbdc437886b0c4e 0x40b5816d05de 0x336c43b805314ca 0x226c35f8893015e) (w 0x60b4889f0d72 0xbbc43786270129 0xe66d8877021a 0x96443582f70219))) (q (q (w 0x224c44d80010006 0x5a444f86bf0d72 0x221c0578cdb10ee 0xe1ae8a0c8003) (w 0x189c65340758ce2 0x2ee5368886812b 0x2a0a0b4c0e91106 0x227c4438893099e)) (q (w 0x25444d86b90d8a 0xd7415a87551452 0xbdc172886b10e6 0x97440741ef82da) (w 0x1b14415889302c2 0xe6c1cb889b063e 0x262c5148767012a 0x5b41ae82b50eaa)))))) (q (q (q (q (q (w 0xe6c53f8a468813 0xd94509886b04b2 0x195c44f88930a52 0x187631586b90d8a) (w 0x12bc33e85c309e1 0x97440781611056 0x1afc44388930992 0x1ff428d839d113e)) (q (w 0x1bac4d087ab0ed2 0xc843a3874f1452 0x187444d80950c4e 0x102443980ef1106) (w 0x33c0b4884903de 0x21aa0f7ccdb10ee 0x102612c83111306 0x212466d861d10ed))) (q (q (w 0x7bc43782ef02d2 0xe5c204839a8c3b 0x1afc4c588930ece 0x1d9444f835d056a) (w 0x3b40718cd910e6 0x336c43b816d01de 0xbbc0b48849019e 0x187444d81ef10de)) (q (w 0x584193882a8813 0x9743b3880f072e 0xd7433880751316 0x64c3b2407582da) (w 0x21cc07580e11522 0x2e04627407580ea 0x21cc40582830ee2 0x227c1b28aa50a36)))) (q (q (q (w 0x220c03a88930d7e 0x21dc0b7816d0812 0x21bc0b4884919b6 0x221c30e889b03de) (w 0x143a000c0af0002 0xb6457a40758e56 0x7be077847c82d3 0x21ea204c58f0a1d)) (q (w 0x1224443451b864e 0x192a30ec89710fe 0x2c32338c6d50fd2 0x262c64746938372) (w 0x1bee30c82ac8de7 0x2df2380c3110d19 0x2ea4287472b89ea 0x20ae3198a12901f))) (q (q (w 0x212631782ef0ca9 0x1202439c7570d2d 0x30ac30e48978c22 0x18d41998cbe9307) (w 0x169c2f449e985ce 0x2836298864a8bd3 0x13f4532c40f07d5 0x2a0e2d08c0694db)) (q (w 0x2c6a548c2e30cad 0x414d4af58d76 0x21bc314816b02de 0x16a419a40019306) (w 0x2c361bc8c1882df 0x1942541c5411505 0x19e25c0c62d0a9a 0x12a45d4c65f0ffa))))) (q (q (q (q (w 0x221c44f86eb0642 0x1b1435f80011136 0x260c43786291702 0x1b2c554488790fe) (w 0x1b2e2a6888710ee 0x14ec445863d0811 0x5c40b687471486 0x5c629486cb1126)) (q (w 0x2c0c1f383c30ec9 0x222c1e78cab186a 0x744294852d00a6 0x5b40e48259148e) (w 0x2ec441816b111e 0x1d3436a86cb1126 0x21ac3168c728177 0x2ec43585550176))) (q (q (w 0x2ec57488768177 0x2ec62a887682d7 0x5c444f416d8c5a 0x21dc0b5816d0d82) (w 0x443f40bb8176 0x25444d40018176 0x5ae0008c5e812b 0x4328862b0129)) (q (w 0x2ec2a9816b10ee 0xf9a000c98310de 0x32a204ac3c300ca 0x10bc2db40bb81c6) (w 0x2a520b5c5e30bd6 0x1604345416d8de6 0x1026295864a82e3 0xb3a365caff15f1)))) (q (q (q (w 0x430e46d58742 0x187620c8c928003 0x2a1a3a6c6bd1891 0x18c45dd47658c6a) (w 0x215635d885490d7 0x330a437c5471981 0x18d465f48778ac2 0x220e3208b5490ff)) (q (w 0x2d5a400c6471001 0x189c53048878cd2 0x21d631d88749117 0x2d7a3e2c5610f89) (w 0x18b4663488f8c82 0x21f6311887c9127 0x242a448c6371121 0x18dc3ea489b8c76))) (q (q (w 0x227e12a8ac88fab 0x13a22e9c6c30ba5 0x221a272c4e507f2 0x188c43a44e98d72) (w 0xfd61fa8af090eb 0x305a443c54d1125 0x18cc2e948938c4e 0x203e31e880e8ba7)) (q (w 0x242e25084a707d9 0x1a2a4c1c0171779 0x2b0c2874a478826 0x89e114822714c3) (w 0x2a1e02e81b103cd 0x2aa607680e30f35 0x2b0e00780070199 0xaea564c45d0901))))))))) (q (q (q (q (q (q (q (q (w 0x252a069c0d30502 0x21a2264c4cf0992 0x1326264885b098e 0x2ba631b863b11dd) (w 0xe5253cc27914f1 0xd7c320827917ba 0xadc01e80dc95e3 0x13c23f4aff8572)) (q (w 0x11c23f4b558096 0x26d432540438086 0x2bf657e869a936b 0x2bea5abc6c51391) (w 0x45924afb8002 0x2c2e0008b0a964b 0x1b4a0d0c0010341 0x400246d38002))) (q (q (w 0x1b5e00086d6800b 0x1b62370c0010dc1 0x436f46d98002 0x1cfe000873e8dbf) (w 0x1d02041c0010105 0x439d47418002 0x1b7600086dc8e77 0x7c239bc0010e6d)) (q (w 0x450741f18002 0xcc60008330941f 0x2f6a13ec00104f9 0x46654b5f8002) (w 0x6000871e9703 0x179238fc5f915a9 0x13c256ac55d0af2 0x16fc2ca87411216)))) (q (q (q (w 0x16fe114856304aa 0xb40b380bf1241 0x7a40f584530362 0x16fc4b8855d15aa) (w 0x251c03580ef021a 0x9242c683910906 0x5044bb88eb126e 0x23c434c8667130a)) (q (w 0x16fe26783650d36 0x2b5649c86c51269 0x2eee2ca859912b9 0x2cc6598853f12bd) (w 0x1546598855112e1 0x2cc605f80c51241 0x251c077810d02ce 0x2f6e2418936977b))) (q (q (w 0x265403187f70599 0x2ab24cac1b3187a 0x133c34c85ef0e3e 0x2f6c5de4c1786ca) (w 0x257c2c7897104e2 0x504543899503d6 0x16fc2a849958b1a 0x1a6c1c882b3132a)) (q (w 0xe5c3b787ab02f6 0x15422dfc365099e 0x65c0f381e10492 0x133c2df88eb1532) (w 0xe5c3b3898b02f6 0x127c5d345bf86ca 0x11040bc84f102ce 0x98c2bc882309fe))))) (q (q (q (q (w 0x18c44b883ed04e2 0x15442c7859903ca 0x1ca410182050352 0x1b6436f86e10e76) (w 0x27406a8197045e 0x16fc5158bab1532 0xe444b5897700d6 0x261434d85630282)) (q (w 0x133c34c86671252 0x262c012817b0392 0xe5c3b787ab0ece 0x15464788365182e) (w 0x142c36f87290351 0x2a6404e80d5045e 0x16fe4c584cf1756 0x265624482e111bd))) (q (q (w 0x28ae08680ef1301 0x265424488df00d6 0x23c42a8864b0b7e 0x133c34c85ef0d36) (w 0x1d9c01281c9015e 0x305c1cb876b0fca 0xdc0a8455186ca 0x2e0408b85bf829e)) (q (w 0x15443a58296932b 0x133c38f86990bde 0x15461b28ba106ca 0x22b23a5c49309cd) (w 0x2e8645c8a878912 0x1224497872b1301 0x2e9e32585290a5e 0x2b2395c53d0e55)))) (q (q (q (w 0x2e741da8b950932 0x18541e1847b08fa 0x13fc280861702f2 0x25c41ff854f0af2) (w 0x1cac4af858f1616 0x3bc318896b0b1a 0x27406a8992977b 0x251c5de88eb1756)) (q (w 0x5f45d3897717b6 0x163438f88f11742 0x24a44c2869b0ac6 0x133c34c86670bde) (w 0x1d9c4c580af06ca 0x940bd876b0fca 0xe5c3b48a29052e 0x1a642f7871f0aa2))) (q (q (w 0x154660b8365099e 0x8bc5d3c6df0e7d 0x2eac54c809d01aa 0x5f44c58563099e) (w 0x32bc50988ed1176 0x133c1b2869b0c5a 0x154c5ab4bbd804a 0x284a61ec8b7186b)) (q (w 0x1b144ee4c498c56 0x30f66248c3c98ab 0x122c29b877d0f39 0x122c3bc87809893) (w 0x27c0a74c93887e 0x1c1c37f409f813a 0x30f2383c0bd022e 0x1b7421f8c3d82fa)))))) (q (q (q (q (q (w 0x199c49485630e7a 0x54c21382330d32 0x1cf626783650d36 0x222653c6490915) (w 0x1b6437b87810882 0x1e5c65384710076 0x1c1c09784f10e7a 0x53c0a98233084e)) (q (w 0x1e4401285630bee 0x24a438a8bbd013e 0x261434c86670d36 0x332201dc365099e) (w 0x1cec2cf817d0a6e 0x762044c7cd0ac6 0x1c6c0a7c1810a66 0x166c114822f0f76))) (q (q (w 0x110402c808903da 0x158c20f8a1d0f02 0x542044c7bb0dde 0x12b40978781084e) (w 0x1b84394808909e2 0x11bc06b86d90dbe 0x1a6c2b1871f1002 0x1a6433385fb1252)) (q (w 0x133c04f86ff017a 0x1e5c245802506ca 0x8a40a740898c92 0x2dda0a7c1ed0b36) (w 0x1cec2cf817d1892 0x1de438e877d029e 0x324c24587990f3a 0x1c1c09784f1083e)))) (q (q (q (w 0xf401a803702a2 0x2243b086d301ae 0x19242fd85630076 0x262c04f8a43004a) (w 0x199c34d89290e2a 0xee1b284cf0d32 0x8cc0a7803502a5 0x1c843be81f1045e)) (q (w 0x158c2df81170e12 0x8bc02c814e8113 0x1cec39187bf0de2 0x22436c86df0dae) (w 0x133c21f8441187a 0x265202cc6490ac6 0x107c02c83ed0e16 0xec23280b709e2))) (q (q (w 0x199c0128563177a 0x1a6c4c289290d32 0xd942678715013e 0x1dbc39787ab11e2) (w 0xd941cb87670ed6 0x1c7c5708551182e 0xd9426786990bde 0x251c395895e8077)) (q (w 0x280465788e480b3 0x18f431b864100b2 0x1a6c2c6803b0c7e 0x202a01dc4cf06ca) (w 0xee1b2803b173e 0xb40158129027d 0x8442f240098012 0x1b7c39140598436))))) (q (q (q (q (w 0x1c9c0d340898302 0x131c34d40d78e76 0x3400987c8822f 0x17820a7c951002e) (w 0x2a520c0c57f089a 0x68c2cd836d10e6 0x117c07a847a834f 0x8a62088a4683e3)) (q (w 0x258a0b7c16f1831 0x2b02117c6370c72 0xb5c597423382ea 0x2d5402189d6883f) (w 0xb74165404381da 0x222213c61901de 0x22614b8299004a 0x122e0f981fd0699))) (q (q (w 0x148a256c2d51579 0x2b7a299c1b507b2 0x263c51484b3016e 0x32416b8aea8aa3) (w 0x16fe1c086b68b3f 0x2a9a110c22100fd 0x1482377c629063e 0x3bc16646f18a72)) (q (w 0x1c1e0cf8a948def 0x53a384c65f132d 0x1224499470b8912 0x1c7633881da8e37) (w 0x283a390cbb10a25 0x67c0ec47238ae6 0xb245c982ca8e4f 0x13fc66284fc8e53)))) (q (q (q (w 0x15ac2b381f90e7b 0x159e17a8b1683f3 0x15ae4d0871f056d 0x1d863f687e10eba) (w 0x27423bcca4908f5 0xc743a0477d8c56 0x2e0443b47918626 0x19dc55181a50b32)) (q (w 0x2a5434b89f90532 0x262c4d08a29131e 0x9e41ca87670ed2 0x197c314863d06be) (w 0x31c1a747978642 0xfa21a7c2a9055a 0x2dc4376479980d2 0x1fb43ae863d033e))) (q (q (w 0x1dea3cec7e11486 0x108c1e4c3c90dc2 0x1b5e36b87028847 0xb3a2f0c4530bc1) (w 0x3a423f470381de 0x17cc2f78a7c8ef7 0x31e23b0c7610c96 0x164c50747bb809e)) (q (w 0xae404e80888f9b 0x69413c87070532 0x189c1908a991566 0x202c375875d0cbe) (w 0xd7c3848803131e 0x24ce0cb8a9890ef 0x2b9c3168c7303f1 0x18f443b41f98aa6))))))) (q (q (q (q (q (q (w 0x2656188829890ef 0x132c34ac5990d29 0x274636e87c2932f 0x1b624fcc3591721) (w 0x1a32523c73b033a 0x67c15a4ab38c62 0x100620085769583 0x261256fc65f15f1)) (q (w 0x2cbe30f8637136a 0x1c925b8c9b515bd 0x1cfa0d4c1a90e6e 0x2c22392c36306b2) (w 0xd7c1cb4b819626 0xf841ef85009727 0x2ec612b887c973f 0x2be45dec5fb0a1d))) (q (q (w 0x1c6c4a84c178b1e 0xa5a0fcc1f912d6 0x1bac1ca8a950396 0x1c120e5c7710eba) (w 0x283a38dcaff000a 0x13fa4a8cb8f087a 0x2e436c496b8c62 0x109420e85ca95ff)) (q (w 0xb340ba8b3a883b 0x30f60fc82d70506 0xbcc0de80c10f91 0xa0c61e82cd19a2) (w 0x30f64a6895905ae 0x28be06382d7145d 0x2e2a624c2d70599 0xb746324b8b8a7a)))) (q (q (q (w 0xb741bc82ca98cb 0x31e60de852298e7 0xdcc1bb81750401 0x324e0fc82cb059a) (w 0x31225c2c01d1709 0xc7414a4c498506 0xda4617429582fa 0x9e40be8992985f)) (q (w 0x329e10381d29327 0x32a629c85a11685 0x12c625884a30f01 0x32fe2bc854f0a01) (w 0x254a660c2e9054d 0xac6594cc38d76 0x331618e83949967 0x331e0bb81750591))) (q (q (w 0x1bc2664c6bd11f1 0x144a378c4f50b42 0x183c27e4513833e 0x334629c84fc9997) (w 0x3342098c131072d 0x7e41ba4cd189ea 0x8060fc820086eb 0x2b1a19dc1f90675)) (q (w 0x7e45444ac783f2 0x2b160fc8ac49513 0xe02513c1f9144d 0x7e419a438183f2) (w 0x2a2e0fc8a8a866b 0x2cb254dc1f91535 0x7e459d4b2d83f2 0x21e60fc88789677))))) (q (q (q (q (w 0x4a006c1f90019 0x7e400b401383f2 0x2cf60fc8b3c802f 0x174a5d6c1f91759) (w 0x7e45e745d383f2 0x2e560fc8b94979f 0x31d2667c1f9199d 0x7e46664c7583f2)) (q (w 0x281e0fc8a06999b 0x260a655c1f91955 0x7e42df498383f2 0x8ce0fc82328b7f) (w 0x20ea0b7c1f902dd 0x3400c41f982c6 0x33661ad873e99af 0x336e29e85a10a3d))) (q (q (w 0x1ef266ec0170f0d 0x337e00680170026 0x335a670c6c312a5 0x7e266bc0170026) (w 0x5c3bf4ce3816e 0x57c4fe4ce5801a 0x339e1c5820093fb 0xa5a674c3210cf9)) (q (w 0x14fc64a4ceb8bfe 0x340098cdc992b 0xc4c18e873e99bb 0x33ae675867899db) (w 0x33be0bb81730559 0x20ea678c58d0d69 0x288c4164cf39472 0x12b60c584ac9447)))) (q (q (q (w 0x33d605f80c50f91 0x33de4fe815910a5 0x802256c6350959 0x2a2a1bfc38506fe) (w 0x60434385eb0476 0x606319857f089a 0x339211dc6610921 0xdcc10043858026)) (q (w 0x1246255884686e7 0x7aa672c5930b95 0x62c4f48557140e 0xdce1bb837293d3) (w 0x3c607880f70f91 0xa5a07bc3ab153d 0x2c2c34d420d841a 0x281e2b485208757))) (q (q (w 0x270a54fc7f71675 0x61c56949c38d72 0x33ee2c78b1299f3 0x21fc5908ad30401) (w 0x79c0f582371516 0x2b4e06f87ac90ff 0x140c27f84130b15 0x31c56382a699fb)) (q (w 0x33fe3b887d8958f 0x21fa680c58d0a41 0x1c8a43fc18b1476 0x16bc35b47238ae2) (w 0x15ec1df85008b5f 0x340e24984b89477 0xf9c1f5842b07b5 0x341617b8b168857)))))) (q (q (q (q (q (w 0xed2072c0e515a5 0x8dc0e34ad3960e 0x341e0f581e7160f 0x17aa4e8c9d10ae9) (w 0x9e44004d09889a 0x190c32388e49003 0x7a44c589329a17 0x343622185ca9267)) (q (w 0x2e9a687c25d0735 0x308a5d3c35506b6 0xd5466c4d1184ba 0x344e1b28c2899b3) (w 0x16141df8ccb0d09 0x5fc4c94ccb8c62 0x34563a683749327 0x175459e4d178d66))) (q (q (w 0x1ac421987508bab 0x90416747518cd2 0x346612085b2967b 0x283a68dc66b0d11) (w 0x17c4904d1d8b2e 0xf0c0c985029a3f 0x348e02585229a43 0xefc4c184470bd5)) (q (w 0x13fc27e866b179e 0x349e4358bce9a4b 0x349263bc63118ed 0x18c458d886b0c1e) (w 0x16b460c486b8af2 0x228a692cd15066a 0x3252694c8d10a62 0x305a64ac3c3031a)))) (q (q (q (w 0x2c92695ca431342 0x148a696c13700e2 0x16144f94d2f940e 0x21ae2a7886a93e7) (w 0x16962f185a50669 0x347a539c3bf14e5 0x47c24e4d1f80ca 0x310a08fc60b0c0e)) (q (w 0x8dc2f14c438b46 0xd2c2d48ccc9a63 0x9046984ccd8676 0x27ee4fd871e9a63) (w 0x34ce1af8a69072e 0x34d639e821709fd 0x34de39e821109fd 0x34e633584b50d19))) (q (q (w 0x339a69dc05f00a1 0x65c29243838706 0x30c629c8c3099cf 0x1cc269ec2e50ca9) (w 0x1b7c67647318b66 0x161425b86849a7f 0x1c1c3ab8c289a83 0x163c50088e49a87)) (q (w 0x1d443984d458b1a 0x351e181834c8e63 0x1cf26a4c2790ddd 0x9446764d4b8406) (w 0x1f362c887cc9a9b 0x12dc22780770835 0xa5a03bc585077e 0x27ec5564d4f82fa))))) (q (q (q (q (w 0x2ae055849a93f7 0x126e1448a9d061e 0x9e41af89eb0531 0x88620c822093d7) (w 0x2b22274c62b09d1 0xa0c2cf4a9d89ae 0x2b260958cf68b3f 0x28ea072c0e701c9)) (q (w 0x191c06940e78a9e 0x28ee3208c9a81a7 0x322a64dc6351a41 0x150c6214c8b8c46) (w 0x33de3188d409887 0x2cda506c61f1419 0x14bc3934b378a56 0x1c2631e87088e4f))) (q (q (w 0x144a383c6450e0d 0x18f44cb45138c8a 0xb9e17389e8932f 0x33a24f4c6271811) (w 0x1aec6664c098c4e 0x334e3138cd2999b 0x69a2a8c6270aa1 0x158439141a78c82)) (q (w 0x33a631e8d2a8e47 0x2a6a3e6c5630f99 0x68c1134a9b99de 0x305e31e8c16844f) (w 0x2690c6411a85 0x189c5af40018c8e 0x1546196855096bf 0x21ba113c645044d)))) (q (q (q (w 0x180455f486f85de 0x163c614880f1016 0x2afe3628c9c901f 0x2562548ca9111c5) (w 0x195a64ec4831876 0x13446894d2b85ca 0x27ac18f8cf29a83 0x22c4362895304b2)) (q (w 0x194465788e30c52 0x350e46585530c56 0xf1c4058bc90a3d 0x1e5437384710eba) (w 0x13d46a180d909a2 0x154c465863f08b2 0x116665788e306be 0x163c690846b0a25))) (q (q (w 0x272436289530a5a 0x253438387590f6e 0x154c471835f08b2 0x120c45888cb195e) (w 0x1e543ab8d4088b3 0x13464ec870688e3 0x194222cc4591939 0x1b9e31584831362)) (q (w 0x1b9a3caca291329 0x144a22cc4590aa6 0x11b423582b5177e 0x238c0cf835f101e) (w 0x163c296863f195e 0x21bc4a68abf12a6 0x120c1778c3f12b2 0x11ac2a9865a88d7)))))))) (q (q (q (q (q (q (q (w 0x11ae24186751162 0xd7c238445988b2 0x1d1c124893288e3 0x20ec18f86ef13d6) (w 0x9e4238885d02b2 0x27740358a911362 0x27344a689530abe 0xbdc62a862b0a92)) (q (w 0x11640e488cb0c52 0x116441586750906 0x196e307868c88b3 0x1442373c54f13c1) (w 0x74a437c2b7177e 0x120c4aa49338a5a 0xe5a22cc459132b 0x154c1f349c993f6))) (q (q (w 0x36467949d98786 0x181447149dd91c6 0x254c458825912b2 0x232c47189dd1476) (w 0x26cc62f460592b2 0x2dc61a860511f2 0x32bc241846b1196 0x15aa235c4590cea)) (q (w 0x11ac4ca456b9316 0x138c1c585ae88d7 0x8e424986b48717 0x153c0c085e30972) (w 0x16a442a87db0af2 0x1aec3348b1b1516 0x167c1798a9e8303 0x138e44c82d70506)))) (q (q (q (w 0x13d429d85ab180d 0x120c61d89548b5f 0x165c5d1446b88d6 0x21565de8b088c0b) (w 0x2f1c60049b3833e 0x31ba4eec35f0b36 0x11c467949e18d8a 0x27344a6855f1522)) (q (w 0x2dc64f89b112a6 0x120c2a48c551196 0x72422c867505ee 0x11ac415862b08d6) (w 0x11ae3e0853688b3 0x254a22cc4591329 0x1162238c8b10a62 0x185c1654537890a))) (q (q (w 0x30c410b873c8f83 0x48c24e482b89ea 0x127605c8d3e8247 0x4c00b800d0771) (w 0x234429588cc9363 0x1c94302873e93f7 0x18166a68313063a 0x1cfa392c3790ea1)) (q (w 0x34944db4a918dea 0x5dc0ba82cc936f 0x1d261a98748953f 0x35341cd4abf8532) (w 0x8e41004b1b872e 0xc5c194873e8473 0x2efe59c884c8653 0xeb413c817d0001))))) (q (q (q (q (w 0x294400b4bc78566 0x2f266668a2c94a3 0x23c436986ff0179 0xdb40cc8a94817b) (w 0x96412e88108dff 0x102c2178012980f 0x36e06d8b608817 0x2d8605880b50dbd)) (q (w 0xca22a4c2f70a91 0xbd4483432996c2 0xbd417788c096c3 0x317e68a875098ab) (w 0x3276178806b14ad 0x20ae2bc85391055 0x5be1a1837502dd 0x16062c082130bcd))) (q (q (w 0x327e46c831f1061 0xfa21d7c16f075d 0x67c4a64d15888e 0x221c3078c7e9a7f) (w 0x15e43ed8c1f1416 0xff41db48878a9a 0xd8c125839a9417 0x31fe12485e68497)) (q (w 0xd7c47180f105a1 0x96c56540f186a6 0x33a26a0c56f0886 0x2f444384d43833e) (w 0xe5c12a8cd897a3 0x94c1ce4cd9873a 0x14f41f543238646 0x113c22483849a9b)))) (q (q (q (w 0x35461b8869a8893 0x33663af8ced19b1 0x210243fc55710fd 0x23ea6a9c83d0a56) (w 0x21326aac9010a56 0x244e451882d1226 0x326abc31f10e9 0x2cda6acc447089a)) (q (w 0x83612a831d041a 0x2f212ac6831a69 0xc7c5704683813a 0x22f41af88a4966f) (w 0x356e21885b29a6b 0x148a6aec0ef13e1 0x2aba6afc3cf0a96 0x28646954d618642))) (q (q (w 0x25b455889649433 0x15942b086b90d7e 0x358e1728b169563 0x24c26b2c6230c95) (w 0x239c65789690912 0x12fc34d48e7929e 0x359e167877906a6 0x11e25a1c5a31685)) (q (w 0x2fa41d94d698c16 0xea41878bce9ad7 0x11342db8058979f 0xea02cc1f307de) (w 0x241456788670fba 0xd7412c88a4959f 0x13c26b6c397073a 0x1c8c50e84cd899a)))))) (q (q (q (q (q (w 0x198415b81990e82 0x2dd444f85ff0bea 0x262c1ae8aab0cfa 0x1eac3b4898f0ece) (w 0x12bc193897d0ede 0x35c631288c69adf 0x235c35f88d11ade 0x1d9c4d088cb131a)) (q (w 0x35ce19388cf12fa 0x23326b8c2ef1ae1 0x14b4074847f079e 0x12fc262841d1192) (w 0x1d043918a1d09e2 0x141a20ec8cf11e2 0x17d4330841d06b6 0x19e433e8b750bfe))) (q (q (w 0x262c4c787d30f56 0x1d9c3b4876d0ede 0x234412c889f073a 0x35c45dc88d70d7e) (w 0x35cc4278327095e 0x230417b88a314de 0x232c17788f105ea 0x1076177882f11aa)) (q (w 0x10a2262c199148d 0x13540ec85bb0b82 0x1e8401a8037007e 0x1cec39b87230db2) (w 0x7642dd823489ab 0x135436b8035006e 0xadc54c82b50c8e 0x12940978739098a)))) (q (q (q (w 0x1db447889e90cf2 0x1cbc4c787671316 0xa5c0bf817d0ed6 0x9e431382990162) (w 0x9641ca87691452 0x198c2628a94806b 0x2c401a80378bea 0xa643b3898b11e2)) (q (w 0x189c14b817f02fa 0xe543b48a2904f2 0x189c5b2883b04b2 0x9641ca8769131e) (w 0xd620e89570fba 0x9e442286ef1271 0x1f741ca87691452 0x131411a873a89ab))) (q (q (w 0x5f45af8739084a 0x189c14b817f0db2 0x3540a5814704f2 0x5f40bf80d1006e) (w 0x262c13c8627052e 0x12c425280bc828f 0x129647886d90f02 0x21c0a187390e7d)) (q (w 0x21c0978150810f 0x19e42b88147094a 0x34436f803713d2 0x1c543b688f101aa) (w 0xa644c787671316 0x189c14b817f02fa 0xe543b48a2904f2 0x44c180408784b2))))) (q (q (q (q (w 0xad401b84c50287 0x5fc41d80870162 0xa5c14c8b6502fa 0x263c01a84d50c4e) (w 0x1d9c3b4898b1452 0x1f744788259072a 0xad201ac41d04f2 0x1f0c26286d301aa)) (q (w 0x101c09785750e72 0x2d401b89e90cf2 0x249c3b3898b0162 0x9e43138ae102fa) (w 0x9e43138aad16ca 0x21e4938769131e 0x29a439c817d0989 0x4bc098876715c2))) (q (q (w 0x2ee405a80b104f2 0x2564556865f0c4e 0x189c4a789530d7e 0x23c401a883b12ae) (w 0x22c420e82790fba 0x2dc496403585ee 0x4bc5198298825f 0x255c4a9862704b2)) (q (w 0x107413c87dd0d7e 0x256417b88b11076 0x237a01ac03506be 0x4be47482590fe2) (w 0xd6172803511c5 0xec47786bf025d 0x229441888ed10a2 0xd74043412f8fba)))) (q (q (q (w 0x22dc4318841010f 0x35bc42c41318fba 0x189c12c8ab10fe2 0x22b42a88768828f) (w 0x19e20a3c1471226 0x2e44c5898f006e 0x227c3b387690166 0xd746b684a9155a)) (q (w 0x20fc4148a05106e 0x19243138131028e 0x4bc13c87dd05de 0x107447882f705ca) (w 0xde17a80350d9a 0xd7431480b71559 0xdc42288671272 0xd409782790fba))) (q (q (w 0xde20e82f705ca 0x2ee443480871179 0x211a043c627095e 0x2b3c04388290076) (w 0x4bc01b85b90d7e 0xb9417b82f511e2 0xde01a841d0fba 0x6fa043c0ef05a1)) (q (w 0x4be290851f009e 0x1ca098c31f1121 0x13c16840739522 0x231c29b88c8828f) (w 0x251c22c87108603 0x13fc10c873c88b3 0x12965f483b68433 0x12c64a185371971))))))) (q (q (q (q (q (q (w 0x135623c86150a4d 0x11e20b6c19f02d9 0x9c31885030c2a 0x19ec2f7867c8a0f) (w 0x11f424b84e68aeb 0x165434d45bb88fe 0xf5428f45c18996 0x15cc044467b8b56)) (q (w 0x1b4e5ba873a8113 0x554046c4350119 0x1a3433486ce82ab 0x13c37844358d16) (w 0xcac6a747119952 0x1974606847a8f43 0x3d405647dd8c22 0x11e2414c45f0516))) (q (q (w 0x1e0a417c3b5076e 0x17b432548318912 0x1d9c3b5898b0fca 0x1d043e385768bdb) (w 0xc9c4e382aa8aef 0x1d9a3e3c2910622 0xc7c01d483f975e 0x244e29d85029123)) (q (w 0x194a502c3210075 0x19843914a1d85ca 0x28ce257831b0cf2 0x34f2523c3210729) (w 0x2ac63668a918c5a 0x148a567c5371259 0xf3c5afc17502f2 0x135c66b4baf910a)))) (q (q (q (w 0x1eec6b54c0d89ba 0x335e1e780bb07c6 0x1eb269ec2dd1841 0x2b9c00c87e714f2) (w 0x227400a800b0022 0x29a26a7c55916ae 0x353c17287ad04f2 0x2d5c00c889d0642)) (q (w 0x163c3cf855915ce 0x353e008800b002a 0x182c358899f0719 0x156435f8bfb0c0e) (w 0x33f21c6c1ff03f6 0x5cc0fa877d0c5a 0xe342a98d6b82f2 0x18bc1a7438d85ca))) (q (q (w 0x7fc0b9817703ea 0xe361c68c26869f 0x1eb43de819f1a9d 0xbdc172877f18ea) (w 0x5e4008800b002a 0x16341c688a1184e 0x4400580150f0a 0xd7c4398706871b)) (q (w 0x643d687bd0c82 0xbbc172877f18ea 0x5e432f8c2705ee 0x4400580150f0a) (w 0x14b45de4873871a 0x154c5ab88951612 0x1d643ae87b71016 0xd7c3de819f0e0e))))) (q (q (q (q (w 0x643d68c750c82 0x1dfc0bc82ef05ca 0x44005862b1426 0x21cc44e8c27002a) (w 0x2c00a87851142 0x35aa1c6c38d0022 0x21ce316855317f6 0x19c13a438d871a)) (q (w 0x440fa81e31a0e 0x15540fd817502e6 0x18b429d8cfc84eb 0x5e40b981f50cea) (w 0x2a7c072838e83eb 0x543d682e5198e 0x7fc0fd80110016 0xd3c29b8cba81cb))) (q (q (w 0x5dc31782ef055a 0xe3444281730022 0x14842e78c5882ef 0x5cc2a684ff02ea) (w 0x29a21a7c1790c5a 0x1dfc4508279033e 0x32bc5098bfb0f5a 0xc84008800b002a)) (q (w 0x153427f8579113a 0x1ef40bc862d02e6 0x5dc00c8785069e 0x5400580111132) (w 0x142417b8274869f 0x226434880e50566 0x202c42a4275869e 0x14b43ac875d0f6e)))) (q (q (q (w 0x9d43bf819f0e0e 0x1a442c780e506be 0x440bb80190f0a 0xd3c44a80150016) (w 0x22641c688850c86 0x5de35c873081cb 0x226407288730f35 0x396008800b002a)) (q (w 0x14ec580877d140d 0x39444681f5113a 0x5e40ba8899069e 0x543c140e583f6) (w 0x1e0a005c0110016 0x12244444179890a 0x396072800b8016 0x2bd20fac5850a09))) (q (q (w 0x2e438d41fb8cd2 0x2bfa13ac2790166 0x1d8c072434f8166 0x2f42005c00b1132) (w 0xe3643883410c66 0x623c2c2dd0fcd 0x163c5fc48558f26 0x143c5ff850c90e7)) (q (w 0x21c4174838c910b 0x22361b78d20871b 0x1df244ac4a30cf1 0x1224490455f8abe) (w 0x9643bf855f113b 0xfc41fb814f0736 0x157e3c1800b07f6 0x19140cb8b010f79)))))) (q (q (q (q (q (w 0xafc3d682b9056a 0x9dc23e8c3f019e 0xed41dc862b0c36 0x262c334800b076e) (w 0x53c44e855f0ece 0x2c1fd83f107ee 0xc8462e42bf8f06 0x20c40a7455f84f2)) (q (w 0xfec1f883f7113b 0x2f257ac00b140f 0x2aac33c8aff8952 0xe401285f5013e) (w 0xad454782b9155a 0x262c31387ad04f2 0x54c3b4898f1452 0xc841cb87670e2a))) (q (q (w 0xe607780cf1096 0x18bc0b4828317d5 0x19145ee839a813f 0x151c3bf87bd04b2) (w 0x1a8c30d82771426 0x27c3d6884915ce 0x33c01c80190c5e 0x11e423e84bf09c2)) (q (w 0x53c1db83b50772 0x2bd43ef82bf0f0e 0x2c1f883fb07ee 0x27e270882e8073) (w 0x7ba0a9c35d1096 0x5a600583b7076a 0x2c0b481530f59 0x139c41740398072)))) (q (q (q (w 0x5a625f882e82a7 0xed423e80e909cd 0xfec1fb8039076e 0xe6005882f0016) (w 0x3bc4d3836f0f59 0xed423e42bf88d2 0xafe15f800b076e 0x148c28f82410b69)) (q (w 0x20be2968d428d47 0x1d743db880b182d 0x3ec0a949a78eb2 0x1a4400583f707f6) (w 0x2c1db83b508fa 0x18ac16f8c1a82a7 0x16343c3865d0a4e 0x1a6c4c286990f7a))) (q (q (w 0xedc1da83b91852 0xbac42a42df8016 0x1ef4560877e85d7 0x18bc32b8b170aaa) (w 0x1d7417587930032 0x11f406782df1016 0xe447f83b7076a 0x54c3d68641057e)) (q (w 0x2c1fd83f107ee 0x24820a9c00b02d2 0xfdc1f88153113a 0x23fa0a9c00b07f6) (w 0xfec1fb803918c2 0x54c3cd800b07e2 0xfc41fb870a8073 0xe4490800b07f6))))) (q (q (q (q (w 0x151c5f240398f06 0xe40bc894282a7 0x2c1fd83f107ee 0x154c3168a8882d3) (w 0xee42dc81690fbe 0xfc41fb83b307f6 0x1e1a0b4c6750016 0xfdc01c81690962)) (q (w 0x5a600583fb07e2 0x5e61f18a6b1511 0xafe07080eb0f45 0xb7e4b3800d02d1) (w 0xbae2ba89b91481 0xfee514898f19d5 0x2d0a317c5fb0cf1 0x86c0b5465d87aa))) (q (q (w 0x2b5a108c1f30422 0x9644994699833e 0x1e1e26c89228e17 0x2156313832115c1) (w 0x80244ec259148d 0x11e2499cc930512 0x11fa4a1c51f0866 0x2f924b3c4310866)) (q (w 0x15cc2ba49859a46 0x9643e7432f865e 0x29ae193839c8ae7 0x244e31684f51225) (w 0x25642448b6112f1 0x1224613897895eb 0x2adc6044b619276 0x263c1fd83df156f)))) (q (q (q (w 0x2b8c22f876908fa 0x17c08288270f36 0x2f46190806500d2 0x1da44c78ab707f5) (w 0xfac229882715c6 0x18a42548bd10642 0xbbc46b8b5712f6 0x25e42ac82f7117a)) (q (w 0x2bd4241894b0912 0x2fc0564ab796c2 0x136424c879b006e 0x11f423d83d1172a) (w 0x2aa445086170c2a 0x1fec26c886897bb 0x1ff45ca875d1246 0x15bc2ed867d07d2))) (q (q (w 0x67c3228bdd09fe 0xf0c32889631552 0x2284073862d1956 0xb9447782f7117a) (w 0x15645ab897b0642 0x21a22edc2ef11ae 0x2b8c3fd882702ba 0x19141fd87690eaa)) (q (w 0x176c4b1817b033e 0xc845e88ab71956 0x23bc4bd86290952 0xb945ab88bd11ae) (w 0x252c2ac82f705de 0x2bd4244848312f2 0x14622edc93b16c2 0x28c1da451989ea)))))))))) (q (q (q (q (q (w 0x35341ed40a3805a 0xbaa1edc00700ca 0x2f0439f4827921e 0x160c68448a18496) (w 0x2ade071847c9553 0x3257ac42d08a9 0x8ca5b0cb950796 0x33e46af801915a2)) (q (w 0x18c427a8c950a66 0x8ce2948d2913f6 0x10bc02580a70949 0x2c0435189671286) (w 0x12e1e78a0109ea 0x234c29485b910e2 0x233429689ce894b 0x195c3be88cb094a))) (q (q (w 0xc0411988d31422 0x31a2119c5290b72 0x29bc252c90f151a 0x273c32b453398aa) (w 0x243e45185550c92 0x31d24a1ccaf117d 0x14ec69584f50a92 0x91c04745498c5a)) (q (w 0x3b4071801893f7 0x284620683ea8033 0x2352546c99b09e1 0x9644874ad19876) (w 0x154c02588dd1746 0x2344504887106ca 0x133c46a8301186a 0x30e25cacad111ae)))) (q (q (q (w 0x23545048bd18d8e 0x2f745ca88c097bb 0x1854074847c972b 0x26ca5eec3cf18ea) (w 0x26845ee88cd11ba 0xd7c1cd87671486 0x2b4446b82b30c82 0x234412c81c90466)) (q (w 0x26ce46a8301186a 0x11fc58483c71625 0x1d9c25f8a431342 0x2c2631e839b1746) (w 0x1304589c66515f1 0x13063bb87730e86 0x13cc2bb85531a95 0x10ec2b784c1110a))) (q (q (w 0x1f4c65085c7087e 0x1d9c3b68a431342 0x14dc50488cf1186 0x234412c81c90466) (w 0x235c31e88d5186a 0x29cc5b044c195a2 0x12fc2a9847f1246 0x21c42fd84f315f2)) (q (w 0x234456888d71412 0xb423a1c8d5186a 0x14340cb83c7146a 0x228458947738a1e) (w 0x10fc21d820f141e 0x290c3e88ca10b8e 0x233c46187430ee6 0xd8c1ac83530c7a))))) (q (q (q (q (w 0xe7446b82331612 0x30d4468825915a2 0x15da3a1c8d50602 0x32842e3843f041e) (w 0xe743a188070fa6 0x2c241ac83630982 0x235c46788cd11ba 0x3ec46882590466)) (q (w 0x30d456889b3117e 0x23541808b95109e 0x83c2a3804a841f 0xc0461a8ad110e2) (w 0x12e504890f11aa 0x28240258bd11181 0x203a025c8cb11aa 0x14b431e835f033e))) (q (q (w 0x12e02588c6841f 0x8ce3ae87b514c1 0xc0663786091505 0x231a1b1c483118d) (w 0x18b462844c18952 0x1ed617a88d28e87 0x2012260c4c10095 0x190434b880b0466)) (q (w 0x1ed461388d28467 0x153c2268c108f6b 0x74c0bd80e69143 0x349a461c8a10492) (w 0x2b2467c265066a 0x15ec668428d851a 0x237600c847c91ab 0x231a21bc43713f5)))) (q (q (w 0x10aa487c8cb0912 0x133c4c3442b8786 0x26ce4cc868e930f 0x248a4fdc35f1785) (w 0x9644e74a0981d2 0x28d63da88c10736 0x234c51a835d14dd 0x2b0251ac7b51182)) (w 0x262c53789cf06ba 0x1ed44608a350ece 0xa3591a6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759799952514301659015063176339587286056964),(1,1400655221931507743),(2,1805979735667294212),(4,544759510679549850211432243333),(5,163),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,968372886065676340),(20,108314244595845),(26,77682782190751096599478337),(27,77682782190751096734187585),(28,968354193227153521),(29,4685909879624235917343),(33,122060220252295),(37,136901278269492),(44,76775681921134051743604901),(45,1085495066833854599),(48,127557107327109),(57,262466260059102798556430442500),(58,89767096033440752204529702),(59,139101979517073),(65,389300641935232441916208542080267184160785),(67,968378385771675814),(68,3434484921033274554085603151239220394750787590),(69,131401304367238),(70,1004398385019617423),(74,15570878597),(79,77076953830054865602134148),(81,7342610376390283010182),(84,100067639189659),(85,14363025563),(93,15503909011),(94,3099179116718851145732),(105,1396163716931960851),(107,262460819745340580137078677510),(109,93696104843578564000686087),(114,1573027),(115,16174915748),(120,440756830273768545390720196671),(123,3911115110478942609412),(124,122060220391559),(139,14093884489946423287870),(140,1139531116677685405),(143,9039904516195933970589),(145,75566055071195379099197599),(151,71939646596776408078729384),(152,314473344264642967556459847709),(161,1032478867289171909012273487901),(163,7342659925882862485639),(167,119860593524832),(169,75264155684695099590377606),(170,1004407731942195343),(180,80273342496881),(181,633902075796053850299794063534),(182,2454463750953809626538921423183913),(183,9408979020801700765858),(184,9445872508950931800237),(187,77078356174462170967818414),(188,76171329727821077353644228),(192,1148557009375109282),(202,810742502202318980),(208,2150190453584585897409895756611588),(211,4686022490505305563183),(212,262474118076930293647676858374),(221,628946084066479763374172848263),(223,819750800968704134),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981128999046),(227,1035927981531652230),(229,71946858883413538964472055771764768809),(247,118211594469559),(248,122060220588179),(250,9335151503864684380324),(252,12952797212),(253,140204713058492),(256,102266259734690),(262,500946821961624773695481621470613831303213),(263,38387564200847577683779625),(264,77380624486820780614983845),(268,73753182904654541010305165),(272,130302598054029),(275,108210298305266000844955695),(276,1153060606586691772),(278,11437512780695877312527),(279,139653412757623),(280,15237542063728671211558),(281,314473646274736963220564008998),(282,128452426897000134244352014),(284,860289795288826018),(285,126035128804232467466305562),(287,113260906135695),(293,1441221704109383721),(298,636377653753832153934760149160),(314,421969742839399217873995683109368123006982),(318,419247152002633912475140212974032112369668),(326,7748474768760792842387),(327,1121500773102297238),(330,11363487112520941248532),(335,14130714927699797540944),(339,846777897163456660),(344,855785096552554646),(346,1396149973036613654),(350,6715317457704702353462),(351,963870935705747542),(355,105014636109975),(367,8855419053362740609158),(371,869294245227544712),(373,37783101313557161721692201),(377,9002839869819446468756),(384,1153061709051470055),(389,1148524020133961878),(390,1099002567986733211),(397,14020088509750529450013),(401,1441187617906696221),(404,262463237855265752723526688774),(407,14020088508101261893661),(408,307041168527758110209454997532),(410,1139516821281816738),(413,1139514621251829917),(423,14647097636781151133702),(433,98962556772404),(441,869299743725289634),(442,1148524020670759074),(446,1148557007630377119),(447,860288145685758111),(448,1148522920622260386),(449,1148522919883980959),(450,981897982156013608),(453,1148555357825917087),(454,139101174259764),(469,63473212919793457863606151971569352748),(470,1491011),(471,9445881522748665634978),(472,115457101809195093984813111),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(478,178125984538628),(484,25994783133581884581265412),(491,122060220784775),(493,7896143325533235085445),(502,15053020595190753755202),(504,923326993851793540),(506,9408924972109419520162),(507,932334193106534532),(509,126035128903311657187844132),(510,119860593524899),(512,1639378441399312428),(516,13872496543863466238055),(517,1076480171736342663),(526,9482761497894420971572),(527,100617462079638),(529,33550864654078496276004868),(531,968389931314954423),(532,124825649582289029129879566),(533,8560325195772399239301),(538,626472622282310627745756348604),(539,131402243891334),(546,277330608654923736974124138512),(548,981899629007347752),(556,1139547061610004600),(561,119861130453138),(565,1837534626181881896),(568,1080956277666685024),(581,864795044384989340),(584,9371648620262064889941),(589,619043772456578825932416442551),(590,17613995112394178188941906138840055814),(594,3651220004337564696208417439096887),(598,103366375415977),(600,1139530566855147724),(605,16913244316),(606,3088737),(608,1121495269772075060),(610,2150098843603716459575852614696964),(612,1144031963700273247),(614,12986944727638283509791),(616,11400551742402673942569),(618,8781690632659889864870),(625,77078171684472096365379704),(626,139652943757470),(628,1148557009912176828),(640,129757942939812),(643,626467785767262819102820999301),(649,108202919607636518030991401),(650,11363757332347545362452),(652,1121527164670107774),(653,309521584181342487388512305181),(665,41375974060287749038897302947842719796),(667,16979255381),(676,16711999703),(680,1878069769794920477),(687,37783285587326621494714390),(691,16711999681),(692,1144046262788087982),(693,124826276879681621751947302),(694,1148555905367113890),(697,299617157098894247123717947433),(698,1711436585126035516),(699,37480722275684918933962796),(704,77380587593335930254500013),(709,1135039063399170220),(719,12282404997),(722,42540427911505465924779328036943560866),(727,140204444541135),(728,1144046262788341966),(729,1080995317645164718),(730,1144046262788145326),(731,1144045712428351662),(733,9371914376627323388054),(734,38388006967726499579748405),(735,77078245444448234050519202),(736,14093884491595690663998),(745,77078356138407532338520226),(746,9408924973208125710498),(749,139654150996065),(752,9445818464107210014865),(756,9445881516150992003248),(758,97020761667621763777224726),(763,1720444882952806462),(770,1000293939306801620495058313269),(782,138554573168781),(791,14020088509750999482428),(806,9482747984896851370134),(809,140204444623032),(813,9335151509363719110844),(814,1085495069049020623),(824,1337635617702314088),(829,9408884439714182652111),(833,3099179117818564100100),(837,1153060608667254972),(839,1148536116574019782),(841,1071984270166646959),(842,115457101795695841048772687),(844,93696104915636158239940630),(845,1720444884026638398),(846,1445725306757038142),(847,7748766872050519959116362566647870),(849,76775645027646455489872070),(869,13245334269153927553118),(873,8032775075259130361906439567818796),(874,9482495749782144073878),(875,25994340227052891329839108),(876,1787965337157812228),(877,1121526065158439108),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,7748447747163028619411),(882,126035128903311657187844116),(883,1139544862318411972),(884,3514653),(885,3547445),(886,11437553318590417354790),(887,11363577191111095369757),(888,140203907670182),(889,1400686012485501032),(890,3318029),(891,968375087236792486),(892,3481873),(893,9002961468658854166676),(894,3547409),(895,93696437024583479422476329),(896,9335178535360133824573),(897,968378385838825638),(899,11437445230550093045801),(900,14093884498193834369086),(901,89464680079549715785760804),(902,3416349),(903,2352987313126665153439487945244684),(904,140203907670151),(905,3547421),(906,3383583),(907,292182261315754679271159971862),(908,3547423),(909,421969742839352174943318742096617521856516),(910,299617157098853683939135225864),(911,1720444882952634419),(912,7261652348470038079608838326902822),(913,309519165997544756919495245870),(914,9445881522746383933623),(915,89464975227449398050234376),(916,69520245219352135872135336),(917,15973802199),(918,2531625),(919,3449129),(920,77380661434356521609183406),(922,3547433),(923,1769972931565568044),(924,124826092160020613624643610),(925,1783483730447679532),(926,73753182904654541010337960),(927,1819512527466643500),(928,1842030525603495980),(929,17114800369),(932,828762946816958515),(933,1144036915731349662),(934,140204712665261),(936,1153061709319626942),(937,11363739315200122454036),(939,3137847),(942,3547447),(943,14942340130748496445506),(944,314473344338429959794820833318),(945,2040001),(946,828762948898234525),(952,3547457),(953,59487313999912299240833095701996822626),(956,8191322743814277611670),(957,122060220711071),(958,140204713124072),(959,756685010740740136),(960,14610298737421724516418),(961,80273342496852),(962,118210453495971),(963,120410952949910),(964,9002880406064719110292),(965,3416405),(966,3449173),(967,3514709),(968,15089914069593136472110),(969,11437512784544503603222),(970,15385435801578570661908),(971,2576175535806559587752570792615984),(972,127557309087889),(973,1143994578694602878),(974,933445176853336168330711982121),(975,1080944183911415920),(976,93091900318791571029205033),(977,963850593599782998),(981,3514721),(982,819735405523927094),(984,136904834941012),(986,106114952658996),(987,3481959),(989,118211594215559),(990,1035908187637710950),(992,1022421581367271574),(994,37480722203628425615786028),(995,604170356437490911234453151805),(996,80273342496864),(997,2271904730338006202848682145497134),(998,279808000370424893023302664236),(999,36574359997418663731232816),(1001,3481969),(1002,38387859407305049750503455),(1005,1153060609606951132),(1006,115461677007078480159907902),(1007,1117012568181407864),(1010,3449209),(1011,118209849516195),(1015,887309742778802308),(1016,4612068860133399461917),(1018,15790975927630359339028),(1019,1116993323036344440),(1021,93696104744499372399837215),(1023,3137845),(1024,11437373174605322559519),(1031,2576158207669025284389225705693222),(1043,445705566861896854066581479465),(1044,968374535534575763),(1045,76473561187227782035701928),(1047,124826276857168573564903465),(1048,657599221734514785),(1050,16712081589),(1055,11843381719552337100862),(1060,17181909173),(1061,711649014467035166),(1066,4611978786491584626724),(1067,118207634505758),(1077,9445872508949119860898),(1079,2393581855892524201324165458182182),(1081,38387564200849226951163935),(1082,4464580473187998277652),(1083,314474553079777614694311190581),(1084,77075810226508334890238102),(1085,36574359997418663731249212),(1086,36574359943354026920640541),(1087,1139511872942579848),(1089,14093884489946423025695),(1090,7261909810680282510471119617310798),(1091,77380587629368028023193768),(1093,14020097521897922011165),(1094,314470925933343350887830331423),(1095,14094708658021262041135),(1096,4685909879623765975069),(1097,314474553264218049226603929629),(1098,114852565098911131306205244),(1099,1130525566690705558),(1101,36574286156377732552253471),(1102,96718677764131257546350633),(1103,4612208498112744398893),(1104,140753663271088),(1109,77380661380311127124476073),(1121,89469956469928515336478758),(1122,633902378470167539338148495518),(1127,9445872508949119770786),(1130,1099010815733375172),(1133,1099008067021627588),(1134,7933045816480586825780),(1139,876598),(1144,67),(1145,299617157098894247123717963793),(1151,981897982156210240),(1157,123314344747336099095494722),(1159,12080586804),(1161,136904701411492),(1163,633902378027486212865582768290),(1164,140204713058524),(1166,14094388902452215595070),(1168,1116972980930379896),(1169,122060489285782),(1170,9187577530382676279429),(1171,1441187619047645213),(1172,14093884494344469831742),(1177,58337460022479383659036822),(1185,136901277696052),(1192,3568263527607189246879915393821370851401130001),(1203,131406069620886),(1205,1139540463667921060),(1214,1441187618913443871),(1215,8120885332),(1216,1753209),(1217,981897982156251301),(1218,70126220951332925597876375),(1219,38388006895682650443800607),(1220,7261870196598804012851693875413014),(1221,3383607),(1222,14093884498192760234015),(1223,3416445),(1224,1715924790651093072),(1225,421971238626495623837783361260723659489286),(1226,136347495620693),(1227,14093884496543895789647),(1228,1153061708313116883),(1229,13023973324872827199510),(1230,1148557009912430812),(1231,140202162667679),(1232,3383679),(1233,3137917),(1234,314474553264204533479919493149),(1235,93998668456996079970009126),(1236,1035932930072174726),(1237,101712879157288),(1238,130300450308180),(1239,134702322122872),(1240,124809201172684),(1241,77380661366792630587482310),(1242,1724945185656176744),(1243,77078356151939224357576866),(1244,3121473),(1245,12952797214),(1246,1157565308677881920),(1247,1157494381789249600),(1248,10921215642752396894246),(1249,9408979025203170083004),(1250,1148557007965921461),(1251,81919253839900),(1252,314471832295536067992506245140),(1253,1148557009912398008),(1254,6788969340855938449448),(1255,101712879058984),(1256,33853944816841031409844268),(1257,314473344153958015459305963568),(1258,6442975262),(1259,7932847631706153353351),(1260,136902486327429),(1261,36572293687334791633207316),(1262,38387195225417763256680495),(1263,9408807852679108116639),(1264,1139547611298930919),(1265,1099008066618687657),(1266,9887797135016103903245),(1267,1044962122311327910),(1268,14020088513050138124341),(1269,314471831225602389870454898708),(1270,1932097572764876880),(1271,1724931989905834064),(1272,127008023134358),(1273,9445881522748867059900),(1274,14899929223),(1275,140202162249863),(1276,14093884494345342033979),(1277,14093884496544365289527),(1278,12952256540),(1279,2629943),(1280,136905171460193),(1281,140754200436920),(1282,4686035998006323879967),(1283,729663412976517241),(1284,122060489285791),(1285,65894242622850078675615876),(1286,13872514559911377379369),(1287,262470492037476332793191841836),(1288,1044956623343747208),(1289,16712106153),(1290,968383332164452484),(1291,9445872513898734166197),(1292,9187523502031695700118),(1293,9187523502030755905671),(1294,140204444623031),(1295,855785096552300691),(1296,175934678769712),(1297,92361661333532),(1298,127557107761288),(1299,105015844151461),(1300,3416373),(1301,828762946683338873),(1302,9445872508949925167261),(1303,139100503318685),(1304,4686035992508765700127),(1305,517249969260299925194123394567616422330397),(1306,458092220625200901102061740054),(1307,10536878144),(1308,10536878110),(1309,11437553318590417379350),(1310,3088705),(1311,138003139313814),(1312,1441214007528095785),(1313,3383655),(1314,1144051206965936168),(1315,11806479192865823432752),(1316,950360688727212182),(1317,9335052421375286984858),(1318,9482495749782144172182),(1319,9187577554567837777960),(1320,75566055071188231870718099),(1321,85838345315539249942134796),(1322,1099010815800656077),(1323,8892199939422498898056),(1324,170978420703292),(1325,9003056067341779640453),(1326,3121461),(1327,11400650854583918886972),(1328,7261870196599025378302320429162534),(1329,9003029041897000100018),(1330,1067480668794552456),(1331,2576175539735826751410799137669158),(1332,4685765761687045423142),(1333,1441220604597764125),(1334,9003056067342384005256),(1335,136901613240372),(1336,1441221704109391903),(1337,1139544861714432205),(1338,16712007864),(1339,38388006981251042357264444),(1340,4686035980413466746918),(1341,1153061709319880926),(1342,38387896201690914952200230),(1343,2629929),(1344,35061247115798946364391460),(1345,1148554810352263394),(1346,1400681610881777705),(1347,92367097700392),(1348,76171329727821077353693380),(1349,1139514621721690274),(1350,314466089898014505589604278294),(1351,11363716799950899028004),(1352,17181909175),(1353,9335151503865019850899),(1354,11437512784544503603238),(1355,9002880403865561612461),(1356,11437553318590417379366),(1357,628947291516348159281778049172),(1358,1148538315932745878),(1359,101167352012950),(1360,9335151503865624019122),(1361,14020097521899197399100),(1362,38388006895662307465281567),(1363,93091568137790504300855325),(1364,9445818460806594298029),(1365,37783433390982034291671069),(1366,35061247124809994111172628),(1367,37783433390988081605623868),(1368,9372081033455854944439),(1369,1139548160517701820),(1370,129757942939685),(1371,118211594469523),(1372,1121500773102272671),(1373,277331515939624790701357154348),(1374,9002857885867559002276),(1375,6247437775173062303560509300318228),(1377,98966516703367),(1378,869298644079460514),(1379,6789217066326187851933),(1380,10536615966),(1381,279807093712985205293581991984),(1382,1157565308677881968),(1383,16979329111),(1385,60150848751903525773131908),(1386,1157562001754292308),(1387,11437512780696078565398),(1388,38388006873149807557795878),(1389,35665710034617308832768038),(1390,118211593625623),(1391,14093884498193834369118),(1392,35061247124809994111172644),(1393,1441187618913329169),(1394,7084252354570109820981),(1395,16712007861),(1396,139650191532151),(1397,828761849185075333),(1398,1445689568937689110),(1399,2398355982998929981462),(1400,38385793119740276307787798),(1401,1153058409375260853),(1402,1080986520142839952),(1403,16712007863),(1404,14093884496544566927454),(1405,2150128559605231334346751075393563),(1406,314470926191642825358326612016),(1407,309514329703691233527890755588),(1408,136904701427878),(1409,118210789040275),(1410,136903157923976),(1411,1035927981732978822),(1413,314470321470415540720478142508),(1414,1148557009173881015),(1415,136905574113464),(1416,569516195697485668369336287366),(1418,114852565098911130903347229),(1419,16711999672),(1420,16912425077),(1421,122113314206249757130080309),(1422,1080990362929848404),(1423,1044962122310688903),(1424,1022420481855627428),(1425,1022418282630906004),(1426,3166850113202627131669033295454382120826470417),(1427,9372026932528314458153),(1428,140200014946463),(1429,1076461478293684399),(1430,633902378470018916152197423266),(1431,4686036011203080994878),(1432,1116979029250982008),(1433,1044962121102721159),(1434,828762946816958503),(1435,35061247124806145619034141),(1436,1080943079768596521),(1437,77075810226509984157679766),(1438,8818399452329718177942),(1439,1080943081043664937),(1440,1135011022027219100),(1441,1085495069048955078),(1442,8855301925678172479529),(1443,14093884498194169970750),(1444,77380661380303427791585442),(1445,14093884496545103724606),(1446,1130537662727880868),(1447,9002880406064719110308),(1448,77078171589914098054824056),(1449,5192928284428571947153069450952824),(1450,122060220457095),(1451,139104932995304),(1452,140202162667727),(1453,9150589481488032718968),(1454,118207567093831),(1455,127558852591779),(1456,981902929958592674),(1457,869299193969549462),(1458,1711506404651393084),(1459,968387732626989206),(1460,14020088509750529458235),(1461,1148557009375576286),(1462,9408979022453853921468),(1463,1148557009375445182),(1464,2576175541247943486333639845535838),(1465,93696104699460627078701094),(1466,14020088509750529499195),(1467,108203214755541699262603271),(1468,11437841578103627202598),(1469,14093884495993535733819),(1470,1071984270166999255),(1471,1148550411634622679),(1472,63477898215840277688793395428265082942),(1473,108312969494662),(1474,10920940888539839766533),(1475,631425591586668718407416283326),(1476,134702322122836),(1477,1148550411634393254),(1478,7932955736241568268447),(1479,1441187618040832017),(1480,14093884494345342009403),(1481,1441221704109490231),(1483,9408924972110560551080),(1484,31434469665959508711882760),(1485,1117025212765765648),(1486,118211594346631),(1487,129755728085129),(1488,136350716928040),(1489,4685968442362645954608),(1490,9335169515514481582200),(1491,2150098845719631841347876782391300),(1492,15938558905564990767164),(1493,15237582613718174720022),(1494,9408924967160811716770),(1495,127558852304982),(1496,299617156655956188533417549841),(1497,122060219670551),(1498,1085494518219407496),(1499,1117025213370474616),(1500,38388006981251042357248055),(1501,1080990362929848399),(1502,108203399286036679835312166),(1503,72541747994534427215929374),(1504,122408425186410819356295234),(1506,1004420922860011550),(1507,421967749017621098016838501415330152333316),(1508,633902378470253114877692625053),(1509,8228216242957416915008),(1510,122060220588167),(1511,42540367064263657467487037007441707162),(1513,9261364504478491115668),(1514,70126220933327874010955926),(1515,9297978721614351212598),(1516,108202698242201285109932073),(1517,136347495702615),(1519,1044949476517675141),(1520,8855482103757121126536),(1521,127008492937366),(1522,70126220951332925597876358),(1523,8855482113102969962632),(1524,127557309087877),(1526,31132238211059700178690070),(1527,77380661420845722727334094),(1528,77380661434356521609445582),(1529,8523395679379461947524),(1530,1585381974309847132),(1531,9445881521099398168751),(1532,4685968444011913281567),(1534,1144046262788169902),(1536,11437445232199360462895),(1537,93696104915636158038458375),(1538,140202431144134),(1539,756683909819277361),(1540,14020088505352482988085),(1541,12986944728738600427537),(1542,9408843898519966613556),(1543,15680241429891131244592),(1545,130872307921278477994967060),(1546,122060220809399),(1547,945894393560867997995703713830),(1548,1148557009173881022),(1550,136905574195384),(1551,139104932995256),(1552,968382783885336742),(1553,111225344855152483302244369),(1554,950348591616041092),(1555,2039992),(1556,14093884491596093440062),(1557,2039989),(1558,1139547607875911861),(1559,14093884494344268242999),(1560,1099010816069132452),(1561,136905037242564),(1562,16980582641),(1563,121510666297500),(1565,17114833145),(1566,73751227320057361735663712),(1567,140204713124024),(1568,38388006981247194066567197),(1569,132506655146191),(1570,1148545463832297679),(1571,1044962121572974728),(1572,100617462005910),(1573,1071984270166909094),(1574,118211594543254),(1575,1121499673456427156),(1576,140204444647665),(1577,9187347846801680384148),(1579,1148557009912316094),(1580,140754200461543),(1581,1148544913002610895),(1582,35665710034617308832743446),(1583,9445881522746383933602),(1584,17114800321),(1585,1441187619047546897),(1586,1148524020133838998),(1587,37783285587322773069676575),(1588,14093884498192558989367),(1589,2097401),(1590,93091568047714663261249556),(1592,1441187618577842207),(1593,1148524020133937302),(1594,9187519004480523124904),(1595,1139543212446990500),(1596,8560329705973257527431),(1597,17181909223),(1598,16711999669),(1599,9445818464107209818161),(1600,140754200363189),(1601,13245334237813953413158),(1602,1044953324808372359),(1603,9445881516150320914622),(1604,1044962120297414791),(1605,11363739317949035880468),(1606,118209647952019),(1607,1855549574849921128),(1608,77380144857966262831538351),(1611,11806488200064943972400),(1612,114362498449541),(1613,127558516908165),(1614,132504104542374),(1615,7084369465202650300469),(1616,111225344864159681416273961),(1617,111229993457177055105392681),(1618,15680241429891399680048),(1619,89464347848994209547993124),(1620,140203907670214),(1621,1121523315238158504),(1622,1144036914724708510),(1623,2039991),(1624,828762948898160788),(1625,98967322140813),(1626,140203907670231),(1627,1441220604597878837),(1628,119860593524820),(1629,99515802632276),(1630,16712081591),(1631,139104395755684),(1632,869298094323564692),(1633,1157565308946219104),(1634,11806208975238309740589),(1636,1157565308946088000),(1637,1153060608398819533),(1638,77078356138405333248000157),(1639,633901773896676362166604251298),(1640,1099010816069132484),(1641,15385147558008279416877),(1642,131957436235919),(1643,70126220901799928511389858),(1644,435580207154399965940830382033066233602094),(1645,1148550411634622662),(1646,1135026966690889852),(1647,1035947774888738918),(1648,1157565304919687264),(1649,869247510345326613),(1650,111225344837137533896097839),(1651,1071984270166769703),(1652,124826276857169123925016614),(1654,14905446628856040955950),(1655,1098979476296196244),(1656,1153061707239112815),(1657,6442696732),(1658,86321663098976),(1659,1153060609606656157),(1661,886403456061535570322036416582),(1663,3023169),(1664,1044962122310926447),(1665,122610379227292),(1666,16711999657),(1669,126456051982423),(1670,111225344864159682556985361),(1671,1441214007528112145),(1672,111225344855152483302383633),(1673,115457101755155197461012511),(1674,1085495067438268552),(1675,77380661434362018630475938),(1676,1080995317645164711),(1677,9445872510600199495868),(1678,21103786620225480697445307646606786604),(1679,136349240860792),(1680,314470925933343354736255344681),(1682,9408979015304142626978),(1685,136905574121655),(1686,386578382959305066761281567924922548912145),(1687,76775645027646455489609894),(1688,9445818463007429484711),(1689,4685896368825353822246),(1690,9371765736939972976680),(1691,73753182904654541010378920),(1692,9335151509363181977757),(1693,891803995751956615),(1694,968382784489316518),(1695,1035880694544670759),(1696,586817734613034031755032862737),(1698,75262347457872778935148598),(1699,7084410015749225414812),(1700,11363577191111229612061),(1704,14093884489946221633567),(1705,8855473069064907989020),(1706,8855473088856117289024),(1707,36573843258874080027451412),(1708,132505782591621),(1709,1080995317645107374),(1710,127008023134391),(1712,37783433390988081605623861),(1713,16711999671),(1714,1693419988264484917),(1715,945851176566060885467527635054),(1716,134705074331846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613037,get4 s2613037 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613037 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c52189a11701 0x2b4622184f09583 0x21aa584cb771805 0x1a22589c6c9066a) (w 0x2df4308868d0b9e 0x233a5bbc60b0c2a 0x1af468b48cf8d92 0x2e0635e8c5e96fb)) (q (w 0x2e5630c82c50901 0x14325e1cb6108fd 0x9042914bd1878e 0x16d41e784f50a7a) (w 0x17c1f245b18b62 0x234e48788d297bb 0x1ce2487c0651849 0xfbc656427f84fe))) (q (q (w 0xf0403d841a8e73 0x169c26e8b6a97d7 0x197629c865c8b4f 0x11f25fdc6ad0bcd) (w 0x3d41664bff87b2 0x2cd460b4c038516 0x19bc5f74b359852 0x333c1228a7a9823)) (q (w 0x318a60bc6690d66 0x5840404c1b86be 0x9142da40818132 0x30e617b88ba984b) (w 0x77c29183df1225 0x77627a855303ba 0x19f42fd8b090111 0x1bac4c78a430cf2)))) (q (q (q (w 0x1f8c3f080b10eba 0x14ac32588750fda 0xcb413c863b0c3e 0xc0c109823883bf) (w 0x8e61f0847c8427 0x7642e381971a01 0x19f61e98c7887c3 0xb041c08c250a41)) (q (w 0x2c26141849b0556 0xa0c15582c30dc5 0x1a4c12282d08587 0x295458446938372) (w 0xb442188303002e 0x18d414184f50a46 0x117c30881f7002a 0x2c2623080a7014a))) (q (q (w 0xa0c18182c10555 0x162c62180168607 0x315628184ff0826 0x126c15883390546) (w 0x18440fb863509ea 0x29e23080a708be 0x29c1818b090a41 0x29e31a84f5014a)) (q (w 0x10c42b48a55002d 0x15b433985230a42 0x13d414180a70c36 0x7dc0fe80150c6a) (w 0xac41528c548607 0xc2418182c30142 0xc3433683070ce6 0x13d40fb80a70c36))))) (q (q (q (q (w 0x20da053c6350506 0xaba161c8f5064e 0x64427f821f0182 0xa0c27a81b90402) (w 0xc0e05380150c6a 0x1aac27f857d1849 0xb3430d8201054a 0x284052869305a2)) (q (w 0x29c00a86350506 0xc0c29085230862 0x87c15740a189ea 0x29631a819109fe) (w 0x24dc4aa8483128d 0x1a4c16c80f51302 0x28405282011656 0x5405383030a42))) (q (q (w 0x19f200ac28309ea 0x14dc3d140a189ea 0x29e00a80a10f06 0x248210fc981128d) (w 0x326c05342d9890a 0x326c1da40a789ea 0x147c0ba81bd0607 0xc1e00a84f50a42)) (q (w 0x2a2427f867d1705 0x186c23183f30b16 0x18d414184f50ada 0xc1c2d080a7002a) (w 0xbc33e83b2814f 0x13d40c880a50a06 0x29600a86350506 0x13f42e78af305b1)))) (q (q (q (w 0x1e0c3d183b30d46 0x13d405083b507ee 0x29c18380150c6a 0x28627a8c9b014a) (w 0x1a4c291804d0605 0xa0c27a80a10372 0x1e7a050c00b002a 0xf6463c40a782d2)) (q (w 0xce42d1858a85b3 0xf1415784ff001a 0x13d41d9802f1706 0x17441f143038c6a) (w 0x13f40c980390f3e 0x80453183030a06 0x147c5af81b9014a 0x5431a82830a46))) (q (q (w 0xf3c27a80a105b2 0x117455040158142 0x341e281f48073 0x1412050c6350326) (w 0x29631a8193078a 0xdcc5628191169d 0x21e454d41f58c6a 0x5216cc28305e6)) (q (w 0x32c05340158a7a 0x14dc45740c38186 0x2ce45a240cb915a 0x149c35682d085e7) (w 0x116c251823a8607 0xc1e1448a268477 0xf9a184c3db0329 0xed41d980a70a86)))))) (q (q (q (q (q (w 0xfde22683ea861b 0x5a222dc53b0a31 0x18d40c982ab050e 0x2c1ba4463854e) (w 0x15e42a7896a8937 0xe5410586768947 0x26e4551420b864a 0x14661af8327072a)) (q (w 0x11620aac24302a9 0x18ac4f042438c56 0x148e35e872488b3 0xc0215fc0ef057d) (w 0x5cc05143018d7e 0x5ce26c8a088147 0x2862293c63114e5 0x14e45a1456981de))) (q (q (w 0x168e3208c2e8adb 0x7d22e8c45f156d 0x16f443b41f586ee 0x19f6364886a8b7b) (w 0x36a349c6311055 0x18b444340db8c8e 0x15de2b085768c8f 0x26ca355c6270f41)) (q (w 0x18d4271472589ba 0x95633f825489c7 0x335a2f6c63b0bd9 0xb7436a417582ea) (w 0xfee31383fa8cff 0xb6236ac63d1581 0x191440742d999de 0x14ce17785328f07)))) (q (q (q (w 0x22213ac8f104e9 0x1ac17340898c4e 0x217c29588628f3f 0x1e8e1df88d48f43) (w 0x17942908237025d 0x20ae1c08b48901f 0x21ae24d80e50701 0x21de497852f1159)) (q (w 0xed41db81ef0f59 0x1984247867883df 0x1f42c1841a8f5b 0x7f42d985be80fb) (w 0x2dcc0e941f783ee 0x14f41e185028837 0x38c07687c8910f 0xbf417d82b891ab))) (q (q (w 0x13d429e89e685f7 0x25ae0648cc085fb 0x15bc4d0891d0bc9 0x21ec55787670a52) (w 0x247630f865f072e 0x147c0c583dd101d 0x14e46688c3109ea 0x14dc497480f8c6a)) (q (w 0x38c05649b3927e 0x2d841e883b5023a 0x47607e82d0815b 0x26224f0c2791559) (w 0x1fb43f0875d1486 0x192c51e8c629313 0x2f3435482ca93cf 0x151c30c864f1622))))) (q (q (q (q (w 0x245c2be849a9413 0x22ae13786c31156 0x1aca48bc48312ad 0x1d4a50cc66f09b6) (w 0x289e3118a8f0652 0x24e251ec3cf0f31 0x122449c4a55922e 0x21ba539c95714c7)) (q (w 0x1e7432585f30be2 0x4ba2f8c19f0c76 0x304569412f8a72 0x2f4a437c2830192) (w 0x182c37d4a9b8c0e 0x2a8614182cc8df7 0x2abe5398c2b12ed 0x279a4e0c7351381))) (q (q (w 0x21ea55bc35d0c76 0x66c2874ac186a6 0x2cac394419b8b26 0x189425985188b27) (w 0x1ca62598bb88a33 0x5e2509c62d1425 0x1402579c4790c2a 0x13044654b09881e)) (q (w 0x182c5f488dc8983 0x2376628844d0ab2 0xf8c588c7ab17e9 0xe6c2a983bf0ede) (w 0x232c46e88d104b2 0x130432487b51182 0x213c1ae8a131146 0x230425f8c0d09c2)))) (q (q (q (w 0x12921f1c6490f6a 0x1304463862502c2 0x202c3b88c1b1026 0xf8c46b84bf18d2) (w 0x19243da88c10096 0xf8e4a18a131146 0x11f4504860b0ca9 0x129607782e50ad2)) (q (w 0x14c3b78b1107d5 0x2e641cd8553077e 0x2344296819f04b2 0xd741e78c51119a) (w 0x228c2608caf117e 0x30341f184bf1426 0x1ed446084e1109e 0xf8e31688cb0c92))) (q (q (w 0x204c40587711835 0x29bc2b4c16118d2 0x231c3128c270a66 0x12c25f83e311ae) (w 0x130432487b51182 0x23021f1ca131146 0x107432487b50ad2 0x19d431685530ca2)) (q (w 0x228c6138a6f0096 0xf0c00c44c19426 0x213a00cc47f15e6 0x192406780e9146a) (w 0x32bc65588cd184e 0xf0c53645339426 0x117c48783b716c2 0x14cc23d89230c2a))))))) (q (q (q (q (q (q (w 0x3144468801907a2 0xf8c025867510e2 0x213a00cc5530c5a 0x235c26084cf02b2) (w 0x309c328841d0032 0x12c33a862d0aa6 0x11345ef40199196 0x86c20783088097)) (q (w 0x244c6198a8902f2 0x23241b188ca8613 0x2a430d40198032 0x147435b40ab8156) (w 0x199458543638902 0x6600c88d287c7 0x305220ec60d0d19 0xd6c36e4481884e))) (q (q (w 0x13062c4843486b7 0x14bc3ce8bb30569 0x1fb43ae835f033e 0x18ec1ae88f28a3b) (w 0x15a61fc8c108a67 0x314a30dc4891279 0x106a32ac2870182 0x6660cc875d0e6a)) (q (w 0x106e05b832d1915 0x4be2d084f5025d 0x1432332cac50031 0xd0400c44218842) (w 0x1e7633786b28683 0x2f23dac4ab1271 0x317401280d101aa 0x204e26e8b50817b)))) (q (q (q (w 0x29a00ac0150031 0x33ec57c484f97fe 0x228e241893490e3 0x15a245fca551291) (w 0x67c497456989ae 0x231e11e81c69183 0x8d2464c60918e9 0x8b42cd81a3111e)) (q (w 0x122449a422d86da 0x29a11ac76312e2 0x223e05d83cf17ba 0x297a465c4d71245) (w 0x188c20d832d0966 0x8d611a8952919b 0x3d607e80f5014d 0x23462a183cf17d1))) (q (q (w 0x2eba469c26d1551 0x2ec0e148d78a86 0x63e0c7896a91bb 0x3bc3f381f516c5) (w 0xb4e00c898105a6 0x1f9e25484af106d 0x2c4a46ec8dd03dd 0x23ce005823506ee)) (q (w 0x8d24a1cacf1279 0xb742c9496b8cfa 0x1a4c39e85e30c2e 0xa442a786310af2) (w 0xd0c47986c905a6 0x8d44b5833504ca 0x9940d58c9c84cb 0x2c11a896b066a))))) (q (q (q (q (w 0x238424188de84cb 0x26e44f442d391c6 0x32ac1694343948e 0x7cc39e42d39a0a) (w 0xf0c0bc45938b6a 0x1cf22dac4f5079e 0x358c16946938b16 0xf161e2800c85a7)) (q (w 0x2c3f78a1f014d 0x16ac1ea87248fdf 0x11f40828be68e4b 0x31d41e7861508f2) (w 0x23264648b0e91e7 0x25ae41b85371071 0x2922427c0f5109d 0x5a64278169037a))) (q (q (w 0x32e2427ca5d1545 0x2ff24dcc4b5096e 0x114504c3e90bae 0xacc58081530482) (w 0x256250fc4f505a6 0x6251ac94b0906 0x6bc5044a5598fa 0x309c65582fd03ba)) (q (w 0x151c1e7845b18d6 0x24ec16982b3146a 0x116e2ed895883bb 0x9d2504c0ab02ad) (w 0x2a6414d8275807a 0x19043ae86eb1476 0x28d6314827906be 0x1ff43ae82751475)))) (q (q (q (w 0xd7c53c803b1546 0x297e19086290c82 0x9e415c8275056d 0xa6c06a849c84eb) (w 0x1bac51a8a3b052e 0x9e415983ad0eba 0x65c5ea449d8c52 0x28d651d8a99019e)) (q (w 0x2aea537c0ed014d 0x23e20f6c7cb03da 0x1f2e16981dd06be 0x23e458b8a390069) (w 0xd7463d8a898d72 0x159c16987cb11f2 0x2004655893c8f97 0x2a2452387671316))) (q (q (w 0x14ec63d877d12ae 0x96458b82ef0032 0x23e4159830112a6 0x159c3e582d31162) (w 0x1b3463d4a479a0a 0x159c33a85b91513 0x9e40e54aa9948e 0x101c21281ec8397)) (q (w 0x7b66348697091e 0x1ff44058aa30cee 0x2b9c00c86270396 0x1f2c15983ad0a12) (w 0x190468288b1129e 0x159c47c865f05a6 0x254c2a08a4703ba 0x2b9c00c448f9552)))))) (q (q (q (q (q (w 0x150424783210cef 0x159c47c8aa912a6 0x13fc2b783e0891f 0x5ec0e781cd09ea) (w 0x24b4314834f0536 0x2a6437f803d0e76 0x9e4189831d1476 0xacc1d68ae70032)) (q (w 0x1d743158641129e 0x201c3e986eb0e6a 0x14ec169880b04b2 0x2a144a941cd9162) (w 0x73e45888f908b2 0xae400c82771249 0x190406788d51476 0x248c0068bf287c3))) (q (q (w 0x1a6c39e84bf0b0a 0x34bc1ea858d03e6 0x65c27a8b010a42 0x14ec57380191532) (w 0x2b3c49e81cf07c2 0xb4c0ee8311039a 0x23e422c89530c56 0x53c2c28c32839b)) (q (w 0xf544918bf3078a 0x6412a8a3507c2 0xb4c47c8ae70ca2 0x73e29d84f50c56) (w 0xf160cb8d010d35 0x645788a9908da 0x13d40ee82d315ce 0xf1454c43e18a76)))) (q (q (q (w 0x2b9c0e78019097e 0x13d429d83e1127a 0x1d9c4d0898b03ba 0x11644a98259072a) (w 0xb4c45888f9039a 0x3414523848f12ae 0x7363e5856701ca 0x2a8c5b281ed13d1)) (q (w 0x197c0e587fd1016 0xc8415983ad0c82 0x29bc5f941cf8c4e 0xae404e84c483db) (w 0xeb42fa8663152a 0x23d21e2c2790566 0x32ac1f0c8f70a6e 0x341416982b3120a))) (q (q (w 0x19d43488a8888db 0x2b9c184446d88da 0xc2627a862d0a8e 0x23dc0e6848311e9) (w 0x7b40718bf2891f 0x1e6422788fe83db 0x23cc30a868f180a 0x151c4648c75079e)) (q (w 0xacc23681dd091e 0x1e8a236cd0505a6 0x339a290c46d0c5a 0x214c5da8aa50bae) (w 0x316423e8bcb020a 0x2324304861508f2 0x7341598c75079e 0x77422c89050a42))))) (q (q (q (q (w 0x2b9c00c82790602 0x34142368541091e 0x3a45b3430185a6 0xc062b3830088db) (w 0x34da247c62714a9 0xd7c0e74521842a 0x8642e7861c8a83 0x13d43168c5915ce)) (q (w 0x2c7c59942198a76 0xecc06f81568acf 0x1a9435086a70156 0x244c27f85cf0d9a) (w 0xe4407282d30566 0x73450084f50602 0x14ec573862d18b2 0x136c35381568b9f))) (q (q (w 0xec44c181dd0242 0x1d1c61989a1077e 0x65406f82970436 0x173c1e683b502f6) (w 0xc842b38be50116 0x3164573801904f2 0x39468282d30566 0x18b433a83010722)) (q (w 0x734500853b09ea 0xf341e183da8117 0x14ec045800717ca 0x341416982b309ea) (w 0x3162045c48f02ba 0x734500862d0bae 0x1a9c0248a0881bf 0x54c4c286a50d42)))) (q (q (q (w 0x2b9c1ee86cd1602 0x10bc06f830918b2 0x18b427a853b1402 0x341416982b30116) (w 0x19d41808391039a 0xf4c0b08be08117 0x37e29d84f5163e 0x1d741ce8801177d)) (q (w 0x290442641218ee2 0xfec1ae876910c6 0x15bc27f817b15c2 0x127c09087fd1812) (w 0xf741ef8a510132 0x37c0a980a7086e 0xefc1e186930a42 0x1a8413c83210612))) (q (q (w 0xdc00c85af0d4a 0x2c3c10c8ae70d9a 0x341416982b318b2 0x18b418086750722) (w 0x734500853b09ea 0x28140e7884c81bf 0x7741af8c7d0032 0x13d406f85b91506)) (q (w 0x73468282d30a12 0x123c04586750602 0x5643f888388117 0x22bc4a282591256) (w 0x31f400c83011a0a 0x77206fc08b10b6 0x14242dc8a830a82 0xd0a090c67505a6)))))))) (q (q (q (q (q (q (q (w 0x262c27f83c50ade 0x1d9c0bd817f02fa 0xd7444e8855155a 0x4844a280df04b2) (w 0x6413c83210c4e 0x18b427a853b18fa 0xb4c04588af1282 0x22e2a483011a0a)) (q (w 0x302433c83c50111 0x9415983ad113e 0x262c13c8aad10aa 0x263c5b28a290ece) (w 0x189c19083970ed2 0x12bc57f40898cea 0x9404e80d50112 0xc841ae8aad10aa))) (q (q (w 0x22fa044c62704f2 0x152429d808b0efa 0x2b9c22c8592813b 0x37e29d84f50c5a) (w 0x1b32090c4b119b9 0x10c409085270f46 0x28046558c7b143e 0xb4c159862d09ea)) (q (w 0xc041c881cd1a0a 0x48604e85470116 0x13940ae8b391745 0x7741af8a4b097e) (w 0x2ac065858d0602 0x1a0416982b30cd6 0x18b462c83f901be 0x14ec57388bf08b2)))) (q (q (q (w 0x274045812109ea 0x54e0e68a011a0a 0x2cdc0ae862910b1 0x4fc22a896b1122) (w 0xb41ed817b1966 0x11841db88870786 0x954055868102a6 0x22fc22c866b01be)) (q (w 0x2b9c1e9801904f2 0x3941598c59143e 0xd7c0458d050722 0xc0404e81dd05a6) (w 0x18b409083f307f2 0x734500853b09ea 0x341416982b31956 0x27635c8c168117))) (q (q (w 0x2ae1e98b1f07cd 0x20e206fc00d1415 0xb7a090c8f7064e 0x259a0a9c0170026) (w 0x27ea0e6c3d5130a 0x137453d41cf8eae 0x4c06f41dd8b56 0x1a24249815281bf)) (q (w 0x19a435c862b09d2 0x12d425b81528433 0x6a618981a884ab 0x28ea169c3131559) (w 0x157a0e7c65f039e 0x3cc23d42df86ba 0xd7c55640f388be 0x110c4c3430184f2))))) (q (q (q (q (w 0x19244d58c268613 0xec60cf870a8687 0x313a1adc35506b5 0xc4400c82770192) (w 0x1d741cb8a3b0572 0x1dfc441880b0ee2 0x38c4528d35109a 0x18f42c780ef01d2)) (q (w 0x229c45e88b71162 0x22ec36386b90d8a 0x134067808b1166 0xf3624488b0878b) (w 0x48e22e84d90245 0x2a5219fc33f0031 0x120c45643d58eba 0xe441a143db915e))) (q (q (w 0xf7e24488b88687 0xd0c5d043f38686 0x22bc24288ac8863 0x10c621888b0886f) (w 0x22e222cca871161 0xf2c23643cd879a 0x11b62a18c4a88c3 0x1ac2247c58d0e55)) (q (w 0x351a249c5a91922 0x12c633486b10b02 0x2ae4172860d1839 0x12a453b83531a6a) (w 0xc84313884d115a 0x22f41a188a7140a 0x6226dc8bb0e86 0x2fba26dc4db106a)))) (q (q (q (w 0x1b6a272c99f0c22 0x2fbc32783eb081e 0x273c45285bd117a 0x22c459864905ca) (w 0x22dc1f78343114e 0xf443bf8c270782 0x243c30a861108fe 0x2892274c45f10da)) (q (w 0x13a423b85218aa6 0x13a6436845f121e 0x157c29dc9cf184d 0x2294426864506ba) (w 0x11ec60a80cf01d2 0x22c459864909d2 0x157a274c343114e 0x2134044c35d0112))) (q (q (w 0x16f432288bd133e 0x309c17289cf114a 0x22c45986491176 0x150645b8343114e) (w 0x117c239890f0a41 0x22ec43684e90a82 0x189c37244db89b6 0x31e063801889d3)) (q (w 0xe1226dc4db07b5 0x62290c17308c2 0x192429d428f851e 0xd0c4538a050a77) (w 0x22ec26d8521109a 0xb7e32282de8a8f 0x129423f88a5019e 0x21b41c28b6109ba)))))) (q (q (q (q (q (w 0xd0c453808b1166 0x129422e8540894b 0x136c290884d0a76 0x22ec2a388bd0e86) (w 0xa1e1438018894b 0x222a1edc4a507b5 0x2d3226dcadf1346 0x17fc55645418c0e)) (q (w 0x151e313831f1556 0x11fa174c2e90031 0x3400b8857076a 0xd1400c45498026) (w 0x60e0c18018868b 0x62177c2ef0031 0xab400c42a98552 0xac61588018855b))) (q (q (w 0x62155c2ab0031 0xcf400c43338666 0xabe1578018867b 0x62153c2a70031) (w 0xa4406645818c6a 0x3060608018819b 0x62064c0c90031 0x18cc00c42a5854a)) (q (w 0xbb617680188b27 0x620c4c1890031 0xb5c00c42d585aa 0xa0e141801885af) (w 0xd321a8c29106a1 0xa8400c434d8522 0xa1614280188543 0x6219bc3370031)))) (q (q (q (w 0x62c00c43398672 0x6460c880188317 0xbe20c9c1930031 0xa440ca42f98522) (w 0xa8e1518018832b 0x621a4c3490031 0x26bc00c4347868e 0x173e55e80188b5f)) (q (w 0x62054c2910151 0x2ca400c430b8616 0x187654580188baf 0x62319cb2d0031) (w 0x2bac00c46359676 0x194659080188c9f 0x2d02331cb230031 0x2e2400c46818522))) (q (q (w 0x1a4e5b180188d1f 0x62350c7890031 0x174c00c46a7938a 0x1b963b280188ba7) (w 0x62385ca170031 0x212400c473d991a 0x1e2665d80188ecb 0x62371c6e30031)) (q (w 0xa4456147cb9962 0x107e20f80189003 0x122a2cfc59f0031 0x28bc00c448b8522) (w 0x212661e8018906b 0x6242bcc490031 0x12b400c42e785ce 0x23265638018895b))))) (q (q (q (q (w 0x62271c4e30031 0x326c00c48f39902 0x6060c0801891ff 0x62489c2911a8d) (w 0x1f1c00c487f90fe 0x249666080188f8f 0x62413c291104d 0xb6400c41f583ea)) (q (w 0x296052801885b3 0x62050c0a10031 0x118c00c40c38186 0x203e407801888c7) (w 0x624a0caa10031 0x2a6c00c496b955e 0x1bee37d80189307 0x62437c86f0031))) (q (q (w 0x195400c418f831e 0x1e7e3cf80188cab 0x624c2cc2d0031 0xa442584019952e) (w 0x24dc045892e8523 0x268e13c8aa68963 0x221a4d7c54f07d1 0xdac39f488789ea)) (q (w 0x1b7c38280dd06ce 0x1d40eb4005800a 0x4c203ac52d0b1e 0x13a43b440dd8c46) (w 0x1bf404941319482 0xa1419b82ae8dfb 0x19e43128936866f 0x271633185028e0b)))) (q (q (q (w 0x223a500c5f51779 0x1a2a447c3cf1932 0x1a2a504c40d081e 0x22644bb89bf1a4a) (w 0x1dea505c3910d22 0xb1c35b4a1789c2 0x31142d5854b09aa 0x11e430a861108fe)) (q (w 0x264444542c7879e 0x67c56c44d5895e 0xc9c31286788a97 0x264616b82b08b57) (w 0x226a072c0e503dd 0x13a43f141ef864e 0x8d44804a1f8c96 0x26d64da8c28945f))) (q (q (w 0x290c15b860117b1 0x28d63f687e10eba 0x26161748985126d 0x291e4c284691301) (w 0x13d439581cd0d45 0x22041e7879f0a7a 0x291c49586910566 0x96c3cf88ac839b)) (q (w 0x110c0e6892f13a6 0x5941b784cf1032 0x26140af8859125a 0x1ada0e6c9351102) (w 0x1fa351c6af0742 0x59419e8221014a 0x2494019866302c6 0xba40c980650786))))))) (q (q (q (q (q (q (w 0x1fb439a88c280ff 0x21dc052c19f0c96 0x220430f83f5125e 0x886361863b0392) (w 0x1b0c44083af1271 0x137465c8221126a 0x24d44408bad09ae 0x135c35742219276)) (q (w 0x2e7c23c43af8cde 0x1e7e29b89168d5f 0x230e312832d1629 0x245e0cf86451469) (w 0x290c1a98cf10a25 0x25da4c2c7e1122e 0x51454a49d38d92 0x67406a82ba828b))) (q (q (w 0x9e40a282ba833b 0x15ec2a784fc828b 0x2fc1f844fd877e 0x18ac4e14a35818a) (w 0x28ec17d83309387 0x19043b8875d072e 0xc7c62e42fb86be 0x1b144a2433184f2)) (q (w 0x29460cf8a78948f 0xfaa52ac2bf0615 0x2802537c54f1ab2 0x280253bc5ff1906) (w 0x1d6411987b78f6e 0xd7c54c858f14f7 0x67c1af82329507 0x297c42782988467)))) (q (q (q (w 0x213e25482790642 0xcea509ca13128d 0x1a1434382550716 0xbd4501438b8cd2) (w 0x2bf217ac9470d8e 0x14b42c7844304b6 0x306c2b587668d0f 0x1a1c4a282f511ee)) (q (w 0x22bc0cf863d127a 0x251c045893f1426 0x25141778c1e85eb 0x23dc41c820f1122) (w 0xbd440d816502c2 0x251c045893f06de 0x24f42678a13115e 0x15ae6578946841f))) (q (q (w 0x252a107c20f11c2 0x25241078a5f9876 0x31844a3420f928e 0x2a263e68a00950b) (w 0x222545cc27128d 0xb9417788e10c8a 0x251c045893f1516 0x24f41078a8511ee)) (q (w 0x2a5e1908ada8113 0xd7454b82ef0ca5 0x22c49f8645033e 0x194e4a38a13115e) (w 0x25143298a1d11c1 0x251c54288f70112 0x1d8c4a34089841e 0x206c0b081208ca7))))) (q (q (q (q (w 0x194c47b8c1b1a66 0x67c4c6880b0ee2 0x252c264856b11c2 0x24fc0a0820f0112) (w 0x22bc49e89470116 0x154449540899426 0x29ac3b48a8b05de 0x95c0ac8839128e)) (q (w 0x284c457815d1036 0x22442d815f11ee 0x9e45348a5e8243 0x22c49f819f063e) (w 0xb9417788e1041f 0x22bc0ac8839128e 0x216c0af88f71426 0x132609089490112))) (q (q (w 0x14a42968a4711e5 0x22bc4a3808b127e 0x194e09089491426 0x180414083c917b1) (w 0x2e64376805500ae 0x132c4c58a430ca6 0xd7c60d82f50ece 0x24342b588e1033e)) (q (w 0x95c49e808b127e 0x284c457815d1036 0x22442d815f11ee 0x25242648c3f1296) (w 0x328217ac9470242 0x251429484430b1e 0x1db460f8d2b0fa6 0xc7c107839d11c2)))) (q (q (q (w 0x132461f894b05ea 0x95c09089490486 0x57447b88391036 0x22442d815f02b2) (w 0x24f44a3808b127e 0x2902044ca13115e 0x1edc3ac41218ece 0x67c53d8706841f)) (q (w 0x22430d892a8487 0xf2614382aa85eb 0x2b8a264c05f0219 0x15ae32587ed0ee2) (w 0x33922c5c40f0b15 0x14f4644424d849a 0x19bc27e814e8c37 0x1340a346538c1e))) (q (q (w 0x51e3618bf6809b 0x31b22e6c7c50b99 0x27bc68947b78c46 0x191e36286468f8b) (w 0x22c2204c63d0811 0x206e45c86c587b6 0x22b431286750812 0x216e56f88050fca)) (q (w 0x2e3406b820d0505 0xd4c69a835f0082 0x65c115884d0bfe 0x344c57c869b10e2) (w 0x268467487d316f6 0x1f843f486eb1486 0x188429584090fda 0x18f434888ad116a)))))) (q (q (q (q (q (w 0x290c3b940418b1e 0xd4c57c85fb0c7a 0x34d4689884d01f6 0x22bc348858f0d36) (w 0x1d1c3778a2281af 0x34d407d828f01ae 0x1a6c42685ff06a6 0x163c3488d1315f2)) (q (w 0x1e7c45780411172 0x32bc45c40d7915a 0x22b43cf88af0082 0x3ee42d8431114e) (w 0x21342a985270a41 0x584416420d94e2 0x170c27884ab0457 0x22c46878811041a))) (q (q (w 0x22bc2b7868d0c1e 0x22ec31888ad0f3e 0x12341c2420d8622 0xfac66c83cb077e) (w 0x154c03486770f32 0x22a445a843f0876 0x171c60388b10872 0x1e7c457820d0b8a)) (q (w 0x68c3b88397115a 0x3ec4528d350f06 0x201c40487d30f56 0x163c34880d71016) (w 0x10c445380411172 0x22b442d879f115e 0x3524115881081af 0x202c3b886eb1a1e)))) (q (q (q (w 0x19dc4528d351852 0x35c2948c2705ca 0x10c445380411172 0x22b442d879f115e) (w 0x191c36240d78d22 0x22b206bc0d7116e 0x35e06b80fb879a 0xe12106c4a51161)) (q (w 0x267426e84d70b0a 0x18b41ed809d0196 0x22f44368a871172 0x12cc2d540d781ae) (w 0x35e06b88b08457 0x3ea102c205151d 0x2c0c5f240fb8116 0x2c2422a428f801e))) (q (q (w 0x11242178d59004e 0xe161e18be907ce 0x1dfc055840b0acd 0x14f427a828f070a) (w 0x22ca147c3cf0e56 0x1dea06bc0d701f6 0x191c1064385878e 0x274421289f8841b)) (q (w 0x133c45843cd9576 0x17ec3bb88848813 0x18f45c886970e6e 0x11ec1e284788817) (w 0x16f465788a4878b 0xf144e78343114e 0x35c25f86150687 0x22dc61380fb1166))))) (q (q (q (q (w 0x116445c8c6b041a 0x35c25f8342878b 0x22dc61380fb1166 0x116445c8c6b041a) (w 0x3e4204884c81f7 0x141c0bc40f9897e 0xf0c2a9862d13b2 0x2d840138a6482f3)) (q (w 0xf0c36d81790a06 0x117c22e80f9076e 0x8342a983c501f6 0x21b422c88b90c5a) (w 0x1b1207cc0d7097e 0x35c25f886d013a 0x116445c862d117a 0x206c21b80d781f2))) (q (q (w 0xc02065c0d70196 0x1e4a06bc0b7063e 0xf7a07cca95007a 0x22e207dc8ad195e) (w 0x29bc4ec88b70082 0xa3c45983c300ca 0x10b458282f88083 0x3b402f83d7021a)) (q (w 0x5e42e8877e82f3 0x19da09dc0cb0276 0x10409d41798aa6 0x12d425b825516c2) (w 0x22e41ed8c3502f2 0x56442684cf0912 0x21b407d8483115e 0x1061c880cb115a)))) (q (q (q (w 0x5e4452862901ad 0x20b41ef88ad195e 0xf6a020c8ad0082 0x22f454388b91876) (w 0xfcc45340418082 0x10645888ad0082 0x18544d8844d02e9 0x30145c58b7f09ba)) (q (w 0x32e2a183cf172e 0x15fc51684930675 0x30dc04e40fb889a 0x1ae42b4862b17e2) (w 0x2974461413b8116 0x119c30185fd0dde 0x24ea106c7f50f1e 0x102147c94b0a6e))) (q (q (w 0x22c66f42f185e2 0x122c34443438fbe 0x1021e2c6690e62 0x198444a43db895a) (w 0xfce30f851a87bf 0x10265be81631a05 0x2112212cbd711bd 0x237a218c7e70f6a)) (q (w 0xf0c62342bd857a 0x62e0c58040886f 0x10fe1f783f90971 0x8640a98cf70699) (w 0x315c50c81f303fa 0x19a404581770ea2 0x192404441778d72 0x83605b820c8433))))))))) (q (q (q (q (q (q (q (q (w 0x546269808502a1 0x1d921a6c36f165d 0x7ac02044498d82 0x1fe064807e83d7) (w 0x249222ac6130c9d 0xaaa22cc0c90326 0xaaa23cc5930682 0x304143848b8b02)) (q (w 0x1bc13f8a0e894b 0x1c4c0a8813500e2 0x19e43fe87f30e32 0x1e744ac865f06de) (w 0x1a4c246849911c6 0xe7c1d281270446 0x222418883330cca 0x12cc245810f129e))) (q (q (w 0x26ec0b281f9103a 0x23c43108a3702be 0x1cf449688d50722 0x304143847912d6) (w 0xba403f82f50f92 0x1d941d28654826b 0x1fc3e4813512aa 0x5461748c26826b)) (q (w 0xf4423f84bf16e1 0x18dc31080ed0a56 0x2cba0fcc15112aa 0x238c0dd836f0a52) (w 0xf640b484bf0c2a 0x7e44a68bf317fe 0x4400782e90b72 0x5444aa80ed000e)))) (q (q (q (w 0x26ba0fcc6911376 0x254c2dd842d00be 0x7e434880ed08fe 0x7e61e8892d02be) (w 0x28fc39c8d030e15 0x123c4a6427f88fe 0x11fc25f8c290d36 0x21fa1ecc0ed07a2)) (q (w 0x11c4325448b80be 0xf6440287e50916 0x254c34988e306de 0xf4413f86c90742) (w 0x1a4431b81f912d6 0x255431080ed05d2 0xe4451b892d02a2 0x2db20fcc9bb02be))) (q (q (w 0xf661a086a7082e 0x105e209840f07c9 0x1cd430d8d3f03a5 0x18ec12d864b0fda) (w 0x11c4173804088e3 0x441f2844d12a6 0x24b40a889550c42 0x13dc02f8a250a52)) (q (w 0x37c02f8a2502f6 0x232c007847f09ba 0x14206fc0ed08fa 0xe7c3588241048e) (w 0xaa4028c665074a 0x44174805f01be 0x186451f8165103a 0x2564076847d0c16))))) (q (q (q (q (w 0x41c02840df83f2 0x4417486fb0552 0xf62008c6190c16 0xf4406f40518b26) (w 0x7e44ac8a5511c6 0x37e17a8135000e 0x4d630486170555 0x7e630586190555)) (q (w 0x2fda1ecc489125d 0x24944c18665073e 0xf640cf81d702f6 0xba436180cb0016) (w 0x18ec32587ed0e6a 0x2cfa0ebc61f0082 0x14c08381d70912 0x20320ebc0690082))) (q (q (w 0x57c11a898d04b6 0x26342ed4471964e 0x18ec32587e11342 0x122442c448b8c3e) (w 0x2684238848b091b 0x187c31d864b0fc2 0xbd403481d702be 0x212a0ebc0df0082)) (q (w 0x217a238c79b131a 0x11c405d8963131a 0x1ef4093873c88e3 0x1bec49289f10666) (w 0x58c08081071196 0x19402f815f08e2 0x1604156447185d2 0x11c2245c0c1050e)))) (q (q (q (w 0x1f844d0872702f6 0x1c7432587ed0e6a 0x104029863b0c3e 0x75e06f82f503ae) (w 0x2ec1e783b917c9 0x30414382ac88e3 0x11c424587bc855b 0x14a4174806500be)) (q (w 0x21da245c0410a5e 0x14a402f84710912 0xacc0eb848b004e 0x1a4a0ebc0df05ea) (w 0x1e140fac0ef03ea 0x122e24488de88e3 0x2504349837711b9 0x17c245878501de))) (q (q (w 0xbd417481d700ca 0x11c417a41d781be 0x63e19e818e88e3 0x38c06f807f1061) (w 0x29a247c2f501da 0x2b42186c30d11ae 0x16ea256ca0d097a 0x12b451780cb1886)) (q (w 0x185425f84891032 0x18ec1e789f108fe 0x2c441f440cb8082 0x11fc2a787eb097e) (w 0x1e2443b83d10c96 0xba408687e70c3e 0x12b411a44b782c6 0x12fc2448819096e)))))) (q (q (q (q (q (w 0x32c0058a1508fe 0x43406480c10fce 0x122c31d848f02ca 0xe440b1815f08e2) (w 0x10406f82f505d2 0x3bc18540cb83ae 0x1a4c1d0827e83af 0xd04350886f01de)) (q (w 0x9fe1c682e90b26 0x11e2185c48901bd 0xa1e17480c1050e 0x9fc46f867d0399) (w 0xd0449d838d02be 0x32c4b582f502c6 0x14420441cd8616 0xe340e686a70cd2))) (q (q (w 0x492065c0cb12d6 0x620e6c4e109ae 0x2c17340198c32 0x32e06582e780d6) (w 0x6ea185c8990cf9 0x28544af84f50a7a 0x23ac1b789f50d0e 0x58c0b2827f1046)) (q (w 0x248444c8865099e 0xc2c4b88459050e 0x10406f815f12f2 0x6ee06582f505ce) (w 0x59443283091045 0x23ac4bc897102be 0x25ac254889903ea 0x3041e4427f926e)))) (q (q (q (w 0x153c50a83e8850f 0x41c43289870872 0x22640fa88eb02be 0xa1c49b84590952) (w 0x3b426482e90b02 0x25ac13f82871242 0xbd417484590376 0x32c2c0897901be)) (q (w 0x200c4c787048377 0x197c0af8865131a 0x25ac19f8843095e 0x7d447583110682) (w 0xbd40dd89791132 0x107a0ddc0cb01be 0x285423e41f581de 0x2484076889904ff))) (q (q (w 0x38c076892085cf 0xa16142830e8613 0x1aca0a8c1510375 0xc2423d8611074a) (w 0x226419e837500fe 0xf1c69d407f8892 0x15d451980850852 0x2b443d387a5131e)) (q (w 0x21625788f10886 0x208c04285a912e1 0x1634120824702ca 0x285451f40858446) (w 0x18941d280850d62 0xc4418483f1126e 0x210c1a0896b0cca 0x12fc44c833d06ea))))) (q (q (q (q (w 0x1cf422488651026 0xccc19f84e1024e 0x432042c07f09ae 0x303a0ddc0c900ca) (w 0x1043d4852d04b6 0x25c40f0844315a2 0x1ac42c685a90482 0x208c0c984af1306)) (q (w 0x4040b283a50746 0x12fc04280c90376 0x1994174895f00fe 0xcfc421834112d6) (w 0x112444c833d06ea 0xe9422a86b080ff 0x16b419e837505d2 0x112444c866500fe))) (q (q (w 0x184435840858192 0xc241f88bff074a 0x204c093873d010a 0xccc19f84e109ae) (w 0x1fc2d6833d06ea 0x21622488990cca 0x16b404283a50d69 0xcf41ba866500fe)) (q (w 0x54406f84491132 0x129203fc0cb05ea 0x1a9c4b5408585d2 0x7b2080c49f0952) (w 0x204c1ba8bf1031e 0x1442e98b53087e 0x25ac2d789bf0d4e 0x226434882e90722)))) (q (q (q (w 0xb9a028c1630892 0xdd400cc18f0032 0xbd40a884491132 0xba403f82870196) (w 0x5442248018824f 0x1fc14382f50196 0x840ea401985d2 0x1041de819f04b6)) (q (w 0x186c4f1877512be 0xc6c19783bb0dba 0x1cd43c5898f08ce 0x8043d787a70446) (w 0xa140bd80af15a2 0x4408688230a52 0x289430884570c2a 0x17c0b28a15082e))) (q (q (w 0x23ac44c896905ce 0x144312884303ae 0xba414381cd097e 0x1fc49b810102c6) (w 0x32c40983ff01be 0x3b400381510892 0x64093897105ea 0x4606581510892)) (q (w 0x204c008845907e1 0x32c0a884491132 0xba403f828705ea 0x444fa89208023) (w 0x1fc22c82e9050e 0xbd406581510892 0x21449040118b02 0x2fea00cc4590892))))))) (q (q (q (q (q (q (w 0xfa45e784170baa 0x28545db86111026 0x1b0c44c82e713ea 0x3b44658007001e) (w 0xba408382e70c32 0x3b44658125000e 0x1fc00c800f02c6 0x544224801102be)) (q (w 0x11f2007c0cb05ea 0x46086804703f2 0x1fc00c80ed001e 0xba417a80cb02a2) (w 0x460768010801f 0x255200cc5851025 0x236c4af40219302 0x7440ed819f0a52))) (q (q (w 0x1466578936808f 0x265203fc97f126d 0x3c242800f0ec6 0x1fe007876300fe) (w 0x4ca02ec05d0081 0x1352042c6e9028a 0x155402040cb899e 0x1d3c4c5808481bf)) (q (w 0x79c02040858e8e 0x49652b80408203 0x49e23480bb0619 0x4ba0a8c0ef0595) (w 0x22241bd83791156 0x14e46228652825f 0x4bc358860f0c0e 0x1c0a097c6c30b42)))) (q (q (q (w 0xbf44a6418f85ba 0x53a0e6c9530a56 0x243c62181d5944a 0x150c4448615092e) (w 0x3bc16b863483af 0xadc2f9864a83b7 0x359400741e786ba 0x3e3f1863b159e)) (q (w 0x18ec00781e711f1 0x3e3f18755033e 0x79e26f84d9029d 0xe741ac82530e81) (w 0x7e61258791072e 0x119a125c1631085 0x1b408a85f701ee 0x2c94529813306e2))) (q (q (w 0x10f438989a10f1a 0x1ff43f987f90882 0x210c445832d09aa 0x12a40b2882302c6) (w 0x133c3b1896911e2 0x3de03f8629015e 0x346a142c0250d05 0x54a173c4e70e96)) (q (w 0x1a32174c4d709ba 0x18c4373430b8a82 0xc3e00583b2861b 0x48a199c55d0081) (w 0x338c03f41238ce6 0xcfe005867c867b 0x1e4a1a0c6410dfd 0x137416343598c76))))) (q (q (q (q (w 0x276315809c858f 0xf7a1bac63b15ad 0xdec0a3438d8c4a 0xe8e3348b7c828f) (w 0x21ba0cdc52d0335 0x2a7c49943a585ae 0xef631489a28767 0x29ba0f6c00b03d9)) (q (w 0x18ec07c43c98786 0x936296824c81f3 0x2e1a1efc5811389 0xc843e343f18116) (w 0x7de0ff81f68813 0x26220ffc5611575 0xff42a444298c8a 0x3d607a816887fb))) (q (q (w 0xe2a0b4c53d0b69 0x18f403a438b8016 0x112631b89b480eb 0x8b222ac17f178d) (w 0x1aec148422d8c8a 0x1647880048523 0x2472106c32d0419 0xbdc02044598c6e)) (q (w 0x102238c65905ef 0x99c02044798ab6 0x9a6134804084cf 0x102135c26b0081) (w 0x60c0204185830a 0x98613080408307 0x102137c26f0081 0x155c02044858a7e)))) (q (q (q (w 0x125e2a28040891f 0x102171c2e30081 0x9c402042db85b6 0x98e131804084e3) (w 0x102033c0670081 0x18c020406b80d6 0x6260c4804080c7 0x102170c2e10081)) (q (w 0x6ac02042d585aa 0x6b60d680408357 0x1020d7c1af0081 0x6cc02041b5836a) (w 0x61e0c380408367 0x1020c6c18d0081 0xbb402041b18362 0x78e0f1804085db))) (q (q (w 0x1020f0c1e10081 0x79402041e983d2 0x7160e481c48083 0x6fa0e0c1c90381) (w 0x7240e141bf8392 0x6560e481948387 0xbe20f2c1c904e5 0x153c05341c98392)) (q (w 0x140c10d819484e7 0x195a17cc62d0db6 0x12b631684a585ee 0xee4490867705f2) (w 0x9ce5038273061e 0xf9a17cc06b07cd 0x7aa187c06b0666 0x6fa083c1070212)))))) (q (q (q (q (q (w 0x2c1394109847a 0x12de1b7835884e7 0x168400583b50a3d 0x125c3cd83b9014e) (w 0x9c40b343b5814e 0x12f62ee858a8773 0x9ca264c2e10ded 0x184c1b144d38362)) (q (w 0xd8e2138c6518e6 0x1366045876311f5 0x137e13582630401 0xfe41f788991785) (w 0x13de0b0882287f3 0x1f643b885079a1e 0xc383451b86ba 0x1fea001c35d04b2))) (q (q (w 0x17243b3850b1316 0x110c12e8d111a1e 0xd7428d81611046 0x6c4610451b8c8a) (w 0x43459883d10a3f 0x1486170806b01de 0x210a21dc43b0999 0x2e9a266c4ab02b2)) (q (w 0xfe15d8a95007e 0x14de035833307d1 0xae229fc6bb1791 0xb222a0c35f0c82) (w 0xac28242c98362 0x174139402b8832 0xd6456e834c8833 0xd36471895706de)))) (q (q (q (w 0x12fc2fd8bd108fd 0xd642248697019e 0x290c3f6875d06de 0x188c32587e11342) (w 0xb3a224c58f0c6e 0x2fa22a2c1b101fa 0x49c1e785b1085e 0x1ac4a6872b036a)) (q (w 0x14a4298852b039a 0x2fa413941cd8b72 0x13d42d8842f0ace 0x15261e7872b0a7a) (w 0x33c07784b711c5 0x12de31186370de6 0x155605d86910a91 0x2522abc3c307cd))) (q (q (w 0x156e2aa8543079e 0x23544f881d717e5 0xf3c05d85550ab6 0x111c4d741d79112) (w 0x174423e85bb121e 0xf0c2adc8d51112 0xc3e0a08691061e 0xdbc187852f02d9)) (q (w 0x75c4a686230c6e 0x16ec4878d1482db 0x238c0778b0308fa 0x504348854f02da) (w 0xc8451b416d9112 0x285c638885c861f 0x1cd41d8894d079e 0x18ec32587ed0ee2))))) (q (q (q (q (w 0x5ec471853104b2 0xaac15782d705da 0x118a155c07f11f2 0x464a982a10022) (w 0x14c455b81611039 0x217400882a705da 0x1864141899f11c6 0x1fc47c89530556)) (q (w 0x254c29885728023 0xf0c01942a18c76 0x43446a813d0312 0x238c150806b05da) (w 0x2224188834503b6 0x4209ec07f11f2 0x46310813d0b02 0x300c16583870385))) (q (q (w 0x17c13980bb0516 0x3bc086806500d6 0x53c2c2830a827b 0x1f2426e83c304aa) (w 0x18c4334809b0d6e 0x33b402a89570dbe 0x1f3c40e83110642 0x9040bd817f02c2)) (q (w 0x70c0e981d90446 0x253c48881971352 0x1cd412c80ef1196 0x253431c864b0fda) (w 0x254c09e82e10a62 0x255a04dc16311f2 0xc44190800904aa 0xf0403d87cf0066)))) (q (q (q (w 0x267c3e4814f0216 0x21c30c828b16b2 0x3bc46581fd070e 0x4f417082590a62) (w 0x18e40b188f912a6 0x1302004c09b129a 0x2d64100814f04aa 0x21c30686190512)) (q (w 0xc44190835312ae 0x192444487cf0736 0x1fb43b880ef1196 0x42e0b188f90c96) (w 0x186430a830308fd 0x7f60778d5d079e 0x253400486390215 0xb8412c853103fa))) (q (q (w 0x58c47c8953027a 0x103419d84348013 0x105c358888f0da2 0x2f840a785170782) (w 0x1844305890f02c2 0xf3c16381b90f92 0xb0404d80bb1aba 0x58c32488890012)) (q (w 0x2609e80ef1196 0x1b4418882550869 0x16cc31c86b10f9e 0x6dc0de82c1129a) (w 0x275a04dc8f90c92 0x105c04d811d02aa 0x18640b084dd029e 0x17c5e686110c16)))))))) (q (q (q (q (q (q (q (w 0x9640048b9d07a2 0x23e409e82e10a62 0x254c07781631196 0x584299881c8013) (w 0x254c04dca39146e 0x752004c00911c6 0xf3c163810b980a 0x14c4295806b129a)) (q (w 0x2400841b98a52 0x254c0dc892d0c42 0x26c47140099302 0x141204dc1b10023) (w 0x7041df81f3032a 0x1fb20e0c2b30a7a 0xefc32585051382 0x23e44a682590c72))) (q (q (w 0x7044718163037a 0x254c0dc81970136 0x105c23e86150c16 0x11fc26e8013144a) (w 0xf4402f80ed1196 0x6540f9808c8137 0xefc1f28505089e 0x185430589f7082e)) (q (w 0x11fc26e801308fa 0x17c4eb83d11196 0x132400841bd81da 0x11f430c809b037a) (w 0x31406380ed07a2 0x254c0dc800919ea 0x2649686211302 0x17aa008c11b0519)))) (q (q (q (w 0x4426f85e50d4a 0x2354139845f08f6 0xfac51a83c10826 0x2224512844d07a2) (w 0x174204dc33300d6 0x235413988cb16c2 0x356429b411b9112 0x40c08041bd96c2)) (q (w 0x17641d740318062 0x63402041038bbe 0x232c01883eb0206 0x1ac444811b037a) (w 0x2604004809b0666 0x14dc223814e8063 0xc407683d11196 0xc600489810136))) (q (q (w 0x111c2e8890f135d 0x22240a78b6116b2 0x67c214864a8207 0x253447186390a5e) (w 0xf1c1e780cf01de 0xf2208dcc051196 0x6f608d88d500ca 0x253429786390149)) (q (w 0x2adc51c40a5879e 0x2942978ce111f2 0x20741e7894d0b72 0xc842b540a582c2) (w 0x215c0e0c8f912ae 0x29447181630a7e 0x253440e86390a5e 0x6f444483cf02c2))))) (q (q (q (q (w 0x4740b08154814b 0x51c55b88f8823b 0x238c0b0881d011a 0xf0413989d7023a) (w 0x1864487852f07ca 0x11fc51f885d129a 0x285c2e88b8b08fa 0x40c22681bd014a)) (q (w 0x260444480310236 0xc6004892d0c42 0x11f4305861509f9 0x702046c09b037a) (w 0x14fc20f86390a5e 0x70c4a6881d02c6 0xf441e78161038a 0x222404d81bd011a))) (q (q (w 0x118422e814e811b 0x111c29b409b933e 0x1ada08ecb61014b 0x3bc0e388c70b52) (w 0x135c33787bb079e 0x40c22e8c051196 0x18840048031011a 0xbb2004c981125a)) (q (w 0x245c32540318abe 0x40e1ae89e0811b 0xd743fd89ff1139 0x6f606f84ac82ab) (w 0x19140cf81551471 0x1ae4471895312ae 0x31ac0bc8caf0e86 0x1d8c47c808b129a)))) (q (q (q (w 0x286c67a41c192aa 0xb7c47141c5821a 0x19dc0e280cf01de 0xbdc03580df139a) (w 0x1d8c47c8a390382 0x2554045894d0d22 0x137423f41c18012 0x232c4448b61029e)) (q (w 0x7f60318418838b 0x482146cc3b12ad 0x1cb41d841218642 0x30041aa8455052e) (w 0x4844c580d3056e 0x189413c819f0642 0x238c33b895305ee 0x154c3a18c27125a))) (q (q (w 0x24f4321894f195e 0x23e4045894d0382 0xa3400489550ec6 0x287a004c00912aa) (w 0x182c42441218c46 0x7062848d5d01de 0x25542988ca912a5 0x7bc47c428d8116)) (q (w 0x192c3f1855100fe 0x254a0f7c6210c76 0x31cc5bf88f90262 0x186430a80b7065a) (w 0x238c6ae80ef0382 0x255434884b303de 0x7061e7828d0116 0x3574487853d1449)))))) (q (q (q (q (q (w 0xb1c0a780bb1112 0x22c4aa86210236 0x96466142a1879e 0x1dc42c9839b13e6) (w 0x226c3f68311063e 0xaae1ae863b0c96 0x223a157c08b12aa 0x4bc69282291412)) (q (w 0x238c15788f91992 0xa340e089570542 0xf3c0a78a1710ba 0x2604310811b058e) (w 0x20ec444808b12aa 0x27ca0e0c92d0012 0x3324318800f0f2a 0x255a007c2790a5e))) (q (q (w 0x14bc310800f03de 0x3e47c807f016e 0x255c3aa8a290835 0x53c0678b8106ea) (w 0x26ea0f7c889038a 0x23e403f81ef001e 0x25340cf86210236 0x14bc05b8d56801f)) (q (w 0xac0c9803283df 0x27c1e081ef0192 0x182c30a845f121e 0x22244cf89f70136) (w 0x254c12c8aee8057 0x7140a780cf0b4e 0xd741f989570556 0x67c007802b10ba)))) (q (q (q (w 0x46c4a6852f0c72 0x18cc4f9400f8c42 0xfcc354860b12ae 0x70c1a980430f76) (w 0x175c20f82b1047e 0x18e444482d710ae 0x7141f7894d0a5e 0xc32015c8e301de)) (q (w 0x185c18640338c2a 0x30540e186ad010e 0xa442088033173a 0x124c1c889f30d0a) (w 0x3bc0e2844d0afe 0x188443d40338cd2 0xc7c4a6852f0c72 0x70c04340439076))) (q (q (w 0x15fc01984930c1a 0x3bc0e286bb089a 0x15cc4a940878cd2 0x21c3058b9c8137) (w 0x10c1a986bb0066 0x14bc41d831f0136 0xce310894d0c72 0xc7c05b84b30241)) (q (w 0x10c01989568087 0x14bc31c883b0056 0x482015c8e3129a 0x2c344ab84b3065a) (w 0x4f440081c30482 0x1fc16e8c65016e 0x238c077802b11f2 0x260431c852f001e))))) (q (q (q (q (w 0x253449680091076 0x1df401a400f8382 0xae2a98c2718d6 0x290c3fe862f17b1) (w 0x1ada019c7470dd6 0x2f642c6860116f2 0x19144c58a430a26 0x2bec0994035833e)) (q (w 0x1d8c01588f88087 0x3e004800f12aa 0x26044cf84e11331 0x2fba015c9550da2) (w 0x1384074861112ce 0x1b440158981133e 0x3c2dc81bd12aa 0xae33a85090722))) (q (q (w 0x2852043c6bf08e1 0x117c48781c50096 0x26044cf80e9142e 0x3c444808712aa) (w 0x254a025c00f0666 0x355a015c04b0056 0x4340dd88e3015e 0x267c30c80e913be)) (q (w 0xc7c43a88e2810f 0x21c17682e1016e 0x4ec4aa806b142a 0x267c2708a1708be) (w 0x12c01589571286 0x3c004883b1112 0x254a015c85d125a 0x2552025c52b0096)))) (q (q (q (w 0xac0258087837a 0x1492015c85d001e 0x285a025c3d3036a 0x22c4aa8981079e) (w 0xae42e802b129a 0x19e086806702cd 0x238a04dc4510131 0x46e170809f8206)) (q (w 0x2dc314802b001e 0x4ee49680091076 0x2554322808b1299 0x1d1c4c583590572) (w 0x238c6a4835d04f2 0x19a0e0c0cf01de 0x5041c8800f0276 0x20ec015892d0382))) (q (q (w 0x3c0de40678012 0x8fc20a80988277 0xccc13881e907d6 0x21ea0f7c44f07de) (w 0x1fbc4a683530c72 0x113c03083eb147a 0x1bba030c9530372 0xd4c37582cb04ee)) (q (w 0x18e4325887b0fda 0x18a40308485129a 0x254c0dc81c500d6 0x7140b381ef013e) (w 0x3c09d895500d6 0x2dc31481410722 0x20ec015892d0382 0x46c00480671002))))))) (w 0xac0078629016e 0x18649680091076 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456759799952514301659015063176339587286056964),(1,34155954726156674259034143),(2,2150148362716445149295238034014212),(4,17114046560),(5,163),(6,119860593524869),(7,17113546793),(8,7748474770410060284051),(9,119860593524871),(10,15503646772),(11,119860593524883),(12,77078356169956921603448952),(16,16644751456),(20,108314244595845),(21,140194175524894),(24,458075597821178028334170570774),(25,51343966925626357035674394081697914921),(26,8377266591294229977744454587965481),(27,77682782190751096734187585),(28,9335151503865624060082),(29,4685909879624235917343),(31,28317910111544479158702226548901871791285265907716),(32,8560081975006121230376),(33,3166850113202627131669033295454389267786342420),(35,402935533451752783364038463569854342660104),(37,1071984270166253608),(38,896320791733747847),(40,12281905236),(44,76775681921134051743604901),(45,1085495066833854599),(46,9195020328),(48,9408807804292676681781),(49,9195003944),(53,1122344),(57,262466260059102798556430442500),(58,314470925933361357588751745032),(59,139101979517073),(62,72845898136035275568423069),(63,1581108),(64,515044718053547153251739172996),(65,389300641935232441916208542080267184160785),(66,51343824889324709633204323279142363156),(67,8053850152),(68,14362280022),(69,2040039),(70,2454463750953809626543319939473449),(74,15570878597),(77,72845344589564887233036424),(78,9408979025201693687970),(80,9335070434673411792948),(81,896314743211597958),(82,132505044303912),(83,131951194325124),(84,100067571884085),(85,1044962122311172231),(86,4361238061264168407081345621328004),(93,15503909011),(94,160627235399148843309524930660456449933333),(96,10000425012),(97,1080950232232017972),(99,10537312308),(100,10000310324),(101,38388006895676051561898013),(102,702643465285042229),(105,1396163716931960851),(107,38387674800231283058712605),(109,11437373169107428777991),(110,38387859353240412939870237),(111,16712015912),(114,7932964723096904826934),(115,16174915748),(120,440756830273768545390720196671),(121,122060220391571),(122,594281042255993991428075192433),(123,477889892336973441700675100703),(124,11437526295343385714695),(125,633902378470293667067024654493),(128,8560118003803140194344),(129,35061247115800046077206548),(131,1044931881580273704),(132,860287595594170409),(133,77077581258069993990455392),(139,14093884489946423287870),(140,1139531116677685405),(142,72845824380585278170218536),(143,9039904516195933970589),(144,309521584181288437595578474516),(145,990912328974688415),(146,8892199939422297325608),(147,1040449720550473860),(151,1148550411634352224),(152,309519165370242858526209024020),(154,1022420481855356980),(158,1148536114828992660),(161,1032478867289171909012273487901),(162,93696104699462275607814171),(163,1148555360107765935),(167,119860593524832),(168,968378385838825650),(169,131956026753228),(170,2535593388460282881308258346516511),(180,9298258023415591657605),(181,633902075796053850299794063534),(182,596752086003840255688073191455),(183,9408979020801700765858),(184,9445872508950931800237),(185,14698602655),(186,8560329699926749085863),(187,631425893781194083677647396917),(188,2039860),(192,1148557009374953524),(193,95118829191208),(194,95118829854760),(195,11611185192),(196,90718635196456),(197,11073388584),(198,11074052136),(199,968380035508920486),(200,11611185204),(201,11074052148),(202,774709854475821097),(204,1072091741169988442425332670500),(205,108203214796074095909134377),(206,93696104699460626541699079),(208,2150190453584585897409895756611588),(211,4686022490505305563183),(212,17614339910880350967769306588158156806),(213,100617059360808),(214,96218475716648),(215,127005338427432),(216,100616522227752),(217,127005875298344),(218,127004801294376),(220,9408807818039793623136),(221,101165137174580),(222,2039848),(223,819750800901324841),(225,1035923583015108649),(226,1148536116170899552),(227,1035927981531652230),(228,9150449853405432553513),(229,8782575547291691768124030245576745),(230,9371914329892374519904),(231,38388006954214600514904086),(234,8560271148182985048160),(235,127008022454368),(237,9408807852128613974068),(238,9445881522747994726607),(239,20771641885506934479092479140827562013),(240,6789194543930004275240),(241,8560118009300832780328),(242,7084346957107567919145),(243,1004420928095117408),(244,8560118009300832550952),(245,8560118009300698333224),(246,1080990919061856388),(247,72845344625600831278874664),(248,122060220588179),(250,118209782341684),(251,631424986754742959876469121207),(252,123624471543818438381576233),(253,140204713058492),(254,9799016488),(255,33853944744784538091667500),(256,102266259734690),(258,93091568025197764837515309),(261,940931148534693700615275003949),(262,309520072064697645889489379357),(263,11474428817081627369510),(264,77380624486820780614983845),(265,105016045478050),(268,16711860310),(271,16644751446),(272,4361195961628732665867532608397353),(275,108210298305266000844955695),(276,1153060606586691772),(277,14020088513048594620445),(278,1052364497245899770231578312751),(279,139653412757623),(280,15237542063728671211558),(281,314473646274736963220765335593),(282,16107708528),(284,1049456924771401865),(285,15385147559110341468186),(287,113260906135695),(289,314470019275912664308439752745),(293,136352394838044),(294,13577312601638340780073),(298,1139542661952815261),(304,106114751782952),(305,132503030849576),(306,1139516820878729328),(307,106114751766568),(308,97318390079528),(309,132503030833192),(311,132504104607784),(312,132503030603816),(313,9798992004),(314,6287839156976330528628998995689493),(318,419247152002633912475140212974032112369668),(319,7933045796687364374660),(321,12282388532),(322,3099219652964123844614),(323,1098981675520647220),(327,139654957023358),(330,11363487112520941248532),(335,14130714927699797540944),(337,103916265316404),(338,101715899752500),(339,846777896022474804),(340,9002857885867223318580),(342,1098979475155214388),(344,855785096552300596),(346,1396149973036613654),(350,819740900598718518),(351,100615448461398),(353,864776898751397949),(355,140203236450511),(356,7010591510958326210600),(361,35061247124809444355358740),(362,101717106917416),(363,12416639028),(364,73751559374979630942552116),(365,106115288719400),(368,12416639016),(369,136901614297128),(371,633902076238811731916429426846),(372,1148549861341847756),(373,37783101313557161721692201),(374,12415565864),(375,16711622708),(376,12953526312),(377,1080969473349263401),(378,1753174),(379,16711622696),(380,127556637982760),(381,71947041444919404058380947140167041046),(382,15503909030),(384,38387674710156541732233236),(387,860288146155643045),(388,1117010915222388856),(390,139104396001476),(391,707133867416854581),(397,14020088509750529450013),(401,1441187617906696221),(404,262463237855265752723526688774),(407,14020088508101261893661),(408,35665710034614559919284246),(409,16175145000),(410,1139516821281816738),(411,9002853371271070253108),(412,139100906020916),(414,106109315227669),(415,139104395731132),(416,11437553313092724973609),(417,981897982155620454),(419,139100905906228),(420,139100905775156),(422,421992010025068974157000794454993706328095),(423,14647097636781151133702),(424,9298010295745312423989),(428,11437526295343385714710),(429,14352044306644888641580),(433,631419243692949433795942473878),(441,869299743725289634),(446,1148557007630377119),(447,860288145685758111),(448,1148522920622260386),(449,1148522919883980959),(450,122060220391495),(453,633902378470266644921584967837),(454,1711436583985127484),(465,1148557008100139170),(466,896316942033526836),(469,63473212919793457863606151971569352748),(470,1491011),(471,1153061708313092311),(472,89464680079549716725309476),(473,7121271975400315388054),(474,8523053361275547402280),(475,950348591616016516),(476,8892195431973842550824),(478,11363577188362450542621),(482,348491518001460447787023959742123198349365),(484,132505781993605),(486,34894767849227302456351525277814587190979089252396),(490,15975411826677053300774),(491,122060220784775),(492,126451958202465),(493,103366374359080),(495,8560172056894273388596),(496,139102583783488),(497,314473948543080836582510903340),(502,15053020595190753755202),(504,77078319285472674836906174),(506,9408924972109419520162),(507,1085495067304034440),(508,9150584977888606601336),(509,15385147558008749203492),(510,8191336271657133768734),(512,1639378441399312428),(516,73751264200020963558432829),(517,4259929638372505564529667108835480893705797676),(526,9335178530961013309619),(528,886400735498763035597200941135),(529,33550864654078496276004868),(530,1135007168165814326),(531,968389931314954423),(533,8560325195772399239301),(536,138548934877277),(538,626472622282310627745756348604),(539,1044962121572483205),(541,12987016787981905813535),(543,14832754844),(546,277330608654923736974124138512),(548,4361032538129263103672664084357151),(554,51509734987502575441508606129801043986),(556,4888575750733817389420529746165820),(557,17047625854),(560,14430101663),(565,1837534626181881896),(566,1085498367583903910),(568,140754200363048),(572,136905372803112),(576,999917327729803447),(578,15638257704),(581,100063679094838),(582,86869539561502),(583,1908776),(584,9371648620262064889941),(585,77380661420846272885686447),(587,132506789404712),(589,140200686117036),(590,589390163151646873623953309622167633428498),(593,139104396001444),(594,136905574121512),(600,8053899348),(603,532359858528421957916154044447),(605,16913244316),(606,1135037412252459180),(610,2150098843603716459575852614696964),(612,968374537145335848),(614,9150301198877897498709),(616,11400551742402673942569),(617,824250550828695592),(618,38388006895683749955411997),(620,16710942784),(621,314474553079777631738687561757),(623,1085469776657268776),(625,9408956470914706243636),(626,633902377990588238713339887775),(628,15385147558008749203476),(635,136349978918928),(638,134156593676493),(640,129757942939812),(643,96723215861362013692764222),(649,108202919607636518030991401),(650,11363757332347545362452),(652,38388006841624609830600733),(653,337586196519157194261549890360742982885407),(654,7647018130938571280943393435738153),(655,7932991765588678336552),(656,9150553435095673274408),(657,1148557007093506231),(659,139103792021709),(665,299616552525263421529078882321),(667,132505111412776),(669,16710533160),(671,77078356138414129341022365),(672,11437553318590417354774),(674,7932955736791659372584),(675,37782510824075525559132180),(676,1144046262251348114),(677,314474552710793193074127724585),(680,1878069769794920477),(682,131956899242111),(683,127556637491333),(685,76775681844555262737809504),(687,37783285587326621494714390),(692,9445881515601102069975),(694,132506654990534),(698,1711436585126035516),(699,4575283464424686731308),(704,2007092),(713,16980549684),(719,12282011700),(721,1720444882952609847),(722,42540427911505465924779328036943560866),(723,1148557009375387855),(728,1144046262788219086),(731,1144045712428351662),(733,9371914376627323388054),(735,77078245444448234050519202),(736,14093884491595690663998),(742,500916249433725888358710319855722331242540),(743,9002857885867558862900),(744,14430027923),(747,140200014766132),(749,139654150996065),(752,9445818464107210014865),(756,9445881516150992003248),(758,11843354688055209811990),(760,2576165632589140860415081416417321),(770,1000293939306801620495058313269),(782,1139514621251829812),(806,9482747984896851370134),(807,828760197904244788),(808,1022420481855488052),(813,9335151509363719110844),(814,132506655056079),(817,1022418281489924148),(824,1337635617702314088),(827,16712007732),(829,9408884439714182652111),(831,1157531219388579990),(832,1135011021691519029),(837,1153060608667254972),(839,134698496589876),(842,115457101795695841048772687),(844,93696104915636158239940630),(845,1720444884026638398),(846,1445725306757038142),(847,7748766872050519959116362566647870),(849,1148555359906676929),(853,11363757328498919055401),(855,8707863120119778803849),(869,13245334269153927553118),(873,8032775075259130361906439567818796),(874,124826276857169123924820030),(875,25994340227052891329839108),(876,1787965337157812228),(879,1823994134176776196),(880,1842008532686258180),(881,7748326147773932134452),(882,828762948361232436),(884,3514653),(885,3547445),(886,11437553318590417354790),(887,11363577191111095369757),(888,140203907670182),(890,3318029),(892,3481873),(894,15975240682192081371144),(896,9335178535360133824573),(899,11437445230550093045801),(900,14093884498193834369086),(902,3416349),(903,2352987313126665153439487945244684),(904,140203907670151),(905,3547421),(906,3383583),(907,292182261315754679271159971862),(909,421969742839352174943318742096617521856516),(911,1720444882952634419),(912,7261652348470038079608838326902822),(913,309519165997544756919495245870),(914,1153061707843297487),(915,89464975227449398050234376),(916,314474553190377013793184473117),(917,15973802199),(918,2531625),(919,3449129),(920,77380661434356521609183406),(922,3547433),(923,1769972931565568044),(925,1783483730447679532),(926,118207835955252),(927,1819512527466643500),(929,17114800369),(932,828762946816958515),(934,140204712665261),(937,11363739315200122454036),(939,3137847),(942,3547447),(943,14942340130748496445506),(944,314473344338429959794820833318),(945,2040001),(952,3547457),(953,59487313999912299240833095701996822626),(956,8191322743814277611670),(957,122060220711071),(958,140204713124072),(960,14610298737421724516418),(963,120410952949910),(964,81922609545268),(965,3416405),(968,15089914069593136472110),(971,2576175535806559587752570792615984),(975,8322211925),(976,8855473070164419616798),(977,134156593717453),(981,3514721),(982,14020088509750731038780),(984,136904834941012),(987,93091752515155400356765716),(992,1022421581367271574),(994,2576145825246059586599376894042143),(996,80273342496864),(997,828762947757178932),(998,279808000370424893023302664236),(999,36574359997418663731232816),(1001,3481969),(1002,38387859407305049750503455),(1005,1153060609606951132),(1006,115461677007078480159907902),(1007,1117012568181407864),(1010,3449209),(1011,85770296369245),(1016,4612068860133399461917),(1018,15790975927630359339028),(1019,1116993323036344440),(1021,93696104744499372399837215),(1023,3137845),(1024,85771907293237),(1031,8892402629997193773108),(1033,9408956492909435781240),(1043,386275075358352202930248392745),(1044,968374535534575763),(1045,77380661380303427321823394),(1047,124826276857168573564903465),(1050,139100503121972),(1055,11843381719552337100862),(1063,2576175539736011313440872974442549),(1066,4611978786491584626724),(1067,100616455241780),(1077,140200551833772),(1081,38387564200849226951163935),(1082,4464580473187998277652),(1084,77075810226508334890238102),(1085,36574359997418663731249212),(1086,36574359943354026920640541),(1089,14093884489946423025695),(1091,134155922079877),(1093,14020097521897922011165),(1094,314470925933343350887830331423),(1095,1080990918592037060),(1096,4685909879623765975069),(1097,314474553264218049226603929629),(1099,1130525566690705558),(1101,36574286156377732552253471),(1103,4612208498112744398893),(1104,140753663271088),(1105,131948912320599),(1119,16913186940),(1120,1035874097474904103),(1121,14020088513048594522141),(1122,633902378470167539338148495518),(1124,6789185535631103860788),(1125,140202431144086),(1126,37783433413493434687594525),(1127,1139543209829343394),(1128,1085494518219407493),(1129,9445818460806594437293),(1130,118207634505824),(1139,876598),(1144,67),(1151,127558516514868),(1157,123314344747336099095494722),(1159,116009349562505),(1161,7084410015748688412725),(1163,113945095885355379990126633),(1164,140204713058524),(1168,1116972980930379896),(1169,122060489285782),(1171,1441187619047645213),(1172,14093884494344469831742),(1184,828762947891413044),(1185,16980295776),(1192,3568263527607189246879915393821370851401130001),(1205,16912449588),(1214,1441187618913443871),(1216,1753209),(1218,7647102322954005687761189808300073),(1221,3383607),(1222,14093884498192760234015),(1223,3416445),(1224,104465886789684),(1225,421971238626495623837783361260723659489286),(1227,14093884496543895789647),(1229,13023973324872827199510),(1230,1148557009912430812),(1231,140202162667679),(1232,3383679),(1234,314474553264204533479919493149),(1235,93998668456996079970009126),(1237,101712879157288),(1238,130300450308180),(1241,139103657705574),(1243,77078356151939224357576866),(1244,1139532215585316948),(1245,12952797214),(1246,1157565308677881920),(1247,1157494381789249600),(1249,1148557009912299708),(1251,81919253839900),(1252,314471832295536067992506245140),(1253,1148557009912398008),(1257,9482743479098401587320),(1258,6442975262),(1260,136902486327429),(1261,36572293687334791633207316),(1262,38387195225417763256680495),(1266,9887797135016103903245),(1267,299617157098853693286393389073),(1268,14020088513050138124341),(1269,314471831225602389870454898708),(1270,1932097572764876880),(1272,127008023134358),(1273,9445881522748867059900),(1274,14899929223),(1275,140202162249863),(1277,14093884496544365289527),(1278,12952256540),(1279,2629943),(1280,13208422760010325221414),(1281,140754200436920),(1282,4686035998006323879967),(1283,729663412976517241),(1285,631424382144263702471448166520),(1286,13872514559911377379369),(1287,262470492037476332793191841836),(1288,1044956623343747208),(1290,968383332164452484),(1291,140202162569375),(1293,9187523502030755905671),(1296,175934678769712),(1298,127557107761288),(1299,51177732271744540592822693277680771078),(1300,3416373),(1301,828762946683338873),(1303,16107044928),(1304,4686035992508765700127),(1307,10536878144),(1309,11437553318590417379350),(1312,1441214007528095785),(1313,3383655),(1314,1144051206965936168),(1316,950360688727212182),(1317,9335052421375286984858),(1318,9482495749782144172182),(1319,9187577554567837777960),(1320,38388006922689403123310633),(1324,170978420703292),(1325,9003056067341779640453),(1328,7261870196599025378302320429162534),(1329,138546787590241),(1331,2576175539735826751410799137669158),(1332,4685765761687045423142),(1334,9003056067342384005256),(1337,16912449657),(1338,16712007864),(1339,314473948506191866878059012134),(1340,4686035980413466746918),(1342,38387896201690914952200230),(1343,2629929),(1344,35061247115798946364391460),(1345,314470925970277376929588224038),(1348,487304788603388880635069062198890726785062),(1350,314466089898014505589604278294),(1351,11363716799950899028004),(1352,17181909175),(1353,9335151503865019850899),(1354,11437512784544503603238),(1355,37783285587326621494714406),(1356,11437553318590417379366),(1358,1148538315932745878),(1362,38388006895662307465281567),(1365,37783433390982034291671069),(1366,35061247124809994111172628),(1368,9372081033455854944439),(1369,1139548160517701820),(1370,129757942939685),(1375,6247437775173062303560509300318228),(1376,57730672530152915487694908),(1380,10536615966),(1381,279807093712985205293581991984),(1382,1157565308677881968),(1385,60150848751903525773131908),(1386,1157562001754292308),(1391,14093884498193834369118),(1392,35061247124809994111172644),(1393,1441187618913329169),(1394,7084252354570109820981),(1396,139650191532151),(1398,1445689568937689110),(1399,2398355982998929981462),(1402,1080986520142839952),(1403,16712007863),(1404,14093884496544566927454),(1409,118210789040275),(1411,1035927981732978822),(1413,314470321470415540720478142508),(1414,1148557009173881015),(1420,16912425077),(1421,122113314206249757130080309),(1422,1080990362929848404),(1431,4686036011203080994878),(1432,1116979029250982008),(1434,63477898356985088577031112086896042078),(1438,8818399452329718177942),(1439,1080943081043664937),(1443,14093884498194169970750),(1445,14093884496545103724606),(1450,122060220457095),(1451,139104932995304),(1452,140202162667727),(1453,9150589481488032718968),(1454,118207567093831),(1456,981902929958592674),(1460,14020088509750529458235),(1461,1148557009375576286),(1463,1148557009375445182),(1466,14020088509750529499195),(1467,626470506219363903182596628668),(1469,14093884495993535733819),(1471,1148550411634622679),(1472,1148557007093506210),(1474,10920940888539839766533),(1477,1148550411634393254),(1479,1441187618040832017),(1481,1441221704109490231),(1482,8191322751510859112615),(1484,31434469665959508711882760),(1485,1117025212765765648),(1486,118211594346631),(1489,4685968442362645954608),(1490,9335169515514481582200),(1492,15938558905564990767164),(1493,15237582613718174720022),(1494,9408924967160811716770),(1496,299617156655956188533417549841),(1498,1085494518219407496),(1499,1117025213370474616),(1501,1080990362929848399),(1504,122408425186410819356295234),(1506,1004420922860011550),(1510,122060220588167),(1516,108202698242201285109932073),(1517,136347495702615),(1519,1044949476517675141),(1520,8855482103757121126536),(1521,127008492937366),(1525,8707854109071897763973),(1526,31132238211059700178690070),(1527,77380661420845722727334094),(1529,8523395679379461947524),(1532,4685968444011913281567),(1536,11437445232199360462895),(1537,968375087236694163),(1538,140202431144134),(1540,14020088505352482988085),(1541,12986944728738600427537),(1545,130872307921278477994967060),(1546,122060220809399),(1547,77380661434358720095813794),(1548,1148557009173881022),(1549,11806488200064608313361),(1553,111225344855152483302244369),(1555,2039992),(1556,14093884491596093440062),(1562,16980582641),(1564,1135044007711178792),(1565,17114833145),(1568,38388006981247194066567197),(1569,132506655146191),(1570,1148545463832297679),(1574,118211594543254),(1581,1148544913002610895),(1582,35665710034617308832743446),(1585,1441187619047546897),(1586,1148524020133838998),(1587,37783285587322773069676575),(1589,2097401),(1592,1441187618577842207),(1593,1148524020133937302),(1595,1139543212446990500),(1599,9445818464107209818161),(1602,1044953324808372359),(1603,9445881516150320914622),(1607,1855549574849921128),(1611,11806488200064943972400),(1615,7084369465202650300469),(1616,111225344864159681416273961),(1617,111229993457177055105392681),(1618,15680241429891399680048),(1619,89464347848994209547993124),(1623,2039991),(1626,140203907670231),(1627,1441220604597878837),(1628,119860593524820),(1630,16712081591),(1631,139104395755684),(1634,11806208975238309740589),(1636,1157565308946088000),(1637,1153060608398819533),(1638,77078356138405333248000157),(1641,15385147558008279416877),(1642,131957436235919),(1645,1148550411634622662),(1654,14905446628856040955950),(1657,6442696732),(1658,86321663098976),(1659,1153060609606656157),(1663,3023169),(1665,122610379227292),(1669,126456051982423),(1670,111225344864159682556985361),(1671,1441214007528112145),(1672,111225344855152483302383633),(1674,1085495067438268552),(1676,1080995317645164711),(1678,21103786620225480697445307646606786604),(1679,136349240860792),(1680,314470925933343354736255344681),(1682,9408979015304142626978),(1685,136905574121655),(1686,386578382959305066761281567924922548912145),(1688,9445818463007429484711),(1689,4685896368825353822246),(1692,9335151509363181977757),(1694,968382784489316518),(1696,586817734613034031755032862737),(1698,75262347457872778935148598),(1700,11363577191111229612061),(1704,14093884489946221633567),(1705,8855473069064907989020),(1706,8855473088856117289024),(1708,132505782591621),(1709,1080995317645107374),(1710,127008023134391),(1712,37783433390988081605623861),(1714,1693419988264484917),(1715,945851176566060885467527635054),(1716,134705074331846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613037 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac0e281ef02cd 0x59c13881ea80cf 0x19c46a8189013f 0xe44004806b0666) (w 0x3c176802b0282 0x18840dc889a80cf 0x6c43e4411b92a6 0x4f44a080c90182)) (q (w 0x255408d88e301de 0x18403382ed0a76 0xae496802b001e 0x32407f861904fd) (w 0x18614382a70552 0x255c17685930316 0xac1888327063e 0x3c004883b1112))) (q (q (w 0xac4c080868057 0x6c4632402b801e 0x1d8c010406781d6 0x712010c02b11f2) (w 0xdec0e388d301da 0x1b0c09783790936 0x28941e881c6810f 0x135c182814f02a2)) (q (w 0x85c3408bad06a2 0x7ac04383a902de 0x1ac19985e903d2 0x9bc097807f1112) (w 0x3c00482f10d86 0x21e010802b11f2 0x42a075c00f00d5 0x3c62d8485079e)))) (q (q (q (w 0x75207fc0eb0042 0x117424283cf058e 0x3ac010800f01fe 0x11d421786a281ff) (w 0x28941f481c5029e 0x41a085c45d0c22 0x4345f7802d074e 0x11dc1e58a1508e6)) (q (w 0x184417888890216 0x42e47c848f08be 0xecc133848f03d5 0x11f463981ab0146) (w 0x3bc09e806718ca 0x255c196887511c6 0x1d8c4aa852b05e2 0x1fc41d892d016e))) (q (q (w 0x90424781e88237 0x126c3988c1904c2 0x42c08d8cc905e2 0x254c07580ff129a) (w 0x3c47c8021010e 0x46c3a6802b0012 0x8400780090216 0x254c07f894d01d6)) (q (w 0x2601588f9010e 0x24007c0bb0a91 0x253422489d48043 0x7344ac807f0042) (w 0x23e43b1895512a6 0x65c39040218012 0x268459a8d67097e 0x323c015c58f1486))))) (q (q (q (q (w 0xb740eb894d010f 0x73401088e301de 0x18dc03f862312a6 0x256447c876312aa) (w 0xe842f340218012 0x16dc136844d0b06 0x248c1bb837316c2 0xf2c1e780ef0902)) (q (w 0x268434a8d2c81d7 0x1ff43f983710e26 0x2dc46184b3134a 0x253c48889bb125a) (w 0x197c0b2881d0c6e 0x9944ab832d12b2 0x20ec2dc876312aa 0xf3c4a6807f02c6))) (q (q (w 0x23e401080eb097e 0x2692075c8890012 0x12fc213892d06a6 0x255c075847f08fa) (w 0x255431b807f04ca 0x16e400489590ec6 0x58c41d80ef0042 0x28940f340eb91f2)) (q (w 0x25640b6854f10ba 0x1d8c4aa807f0012 0x11fc02f802111f2 0x256207fc0ed07a2) (w 0x1f22085c00903ae 0x25607f80950ba2 0x276a07fc54f0041 0x7ac0cb817b067a)))) (q (q (q (w 0x1fc178826f03d2 0x23208dc76312aa 0x24b408d808d8a5e 0x244ac86370c46) (w 0x1fc07588e30042 0x253447c876312aa 0x3fc04a83c70216 0x84046806a8043)) (q (w 0x244ac86370c46 0x255403f80eb11c6 0x42c4a688f90ec6 0x8607f8095078e) (w 0x2564010836f13a9 0x8607588e30012 0x260202cc0590329 0x23e43b189550042))) (q (q (w 0x35740d98a488043 0x137a046c2e101de 0xb8426481e90512 0xd94631881c812b) (w 0x256441d8cf302c2 0x1322075c0210012 0x3044c087c90362 0xb5c51582830192)) (q (w 0xac2ad895281ff 0x4344a683a50a5e 0x222416b859f002a 0x42e00489590c6e) (w 0x192c3f6877101d5 0x75c4a6852f01ba 0x244ac885d0c6e 0x42c08dc6230042)))))) (q (q (q (q (q (w 0x11fc0f78b608217 0x14ac25f89531246 0xc7c06e81671392 0xd941c888890256) (w 0x84004895910ba 0x285428f412f8c46 0x2fc67a80c50277 0x2344a6812f1076)) (q (w 0xb8407f810d015e 0x296a046c8890216 0x2b4c30586150052 0x9dc60a81f108fe) (w 0x27245568529097e 0x2bc311863710f6 0xa424785028217 0xa2c23e80cd0146))) (q (q (w 0xb2c3e0860d0c32 0xc7c08583530a8a 0x3fc086815919e6 0x244ac888905c2) (w 0x53a085c1410042 0x253432e8bb5089a 0x4be298852f12a6 0x5461df854f07ed)) (q (w 0xac16b887d19e5 0x16c412c872b129a 0x11840a7815112a6 0x244ac80210c6e) (w 0x1e1c085812f0282 0xf442ad408d811a 0x43467a80c512a6 0xb8441d894d0a56)))) (q (q (q (w 0x46c49381d70c96 0x18843f087670c6e 0x21741b2808d125a 0x46e010800912b2) (w 0x544a6852f0c95 0x244ac863701fe 0x1e1c097810a81ff 0x188407f864b0236)) (q (w 0x18dc04687e1125a 0x2604077800912b2 0x79c3c383fc811b 0x254c0a8814108c2) (w 0x3fe0048981039a 0x7ac32f8d6105d9 0x15bc2be84bd12ae 0x14bc0c68501197e))) (q (q (w 0x11741f589f1129a 0x238c1af83c90786 0x18840108959011a 0x26040e689530a52) (w 0x1cf2085c009125a 0x255c24c865f1ac2 0x140465f847b0ade 0x1174010800912b2)) (q (w 0x6ce69c883a8237 0xc4418f86310af2 0x9e442a8ae112ae 0x285408d817b0316) (w 0x238c1af888907ce 0x18840108959011a 0x240e689530a52 0x27c44a6852f0216))))) (q (q (q (q (w 0x46e496898108ba 0x255c188831f0365 0x13ec13c885515c2 0xd7c0bd818b09f2) (w 0x6ce010800912b2 0x31dc4ab830f08b1 0x2b4008861709be 0x84004895919ea)) (q (w 0x222450a83d108ba 0x35c41d40119302 0xd7c0b683dd0022 0x2604010800912b2) (w 0x24b431081b310ba 0x7ac06383b88023 0x6cc00882ed021a 0x27c44a6852f0236))) (q (q (w 0x238c010839108ba 0x5442948621011a 0x244c081cd12a6 0x2b608580ff125a) (w 0x53c5b0812f0149 0x7344a98151015a 0x2964c080091112 0x22240a78b611a29)) (q (w 0x2b422e847c815b 0x35e4c0854f02a2 0x6cc00882ed03d5 0xd7c1e389170786) (w 0x2b422e89f1129a 0x18dc325854f02a2 0x260406b87d50492 0x244ac808d11c6)))) (q (q (q (w 0x84496862110ba 0xd341764011814a 0x1fb43ae8cbf03d6 0x25341af83c7122e) (w 0x544056845d13e2 0x92431b864b0a9e 0x238c4c080d70faa 0x21740048959011a)) (q (w 0x294010892d0c42 0x2cc24e40118022 0x440bd818b0ea6 0x253c42e87d5044e) (w 0x1fb4375875d08d2 0xf1c48b87e11486 0x27c44a6835f01ae 0x153c0a880ad08ba))) (q (q (w 0x18dc052864b1302 0x244ac892d0c42 0x1e1c04688e30042 0x26042a78151015a) (w 0x30a45ae86d48023 0x3c4a640ad9342 0x1f840088953015a 0x24b431080a50c96)) (q (w 0x234471835f0c6e 0x2604010800912b2 0x67c176864e8023 0x25342a082b504ee) (w 0x192c3f688870eba 0x3240c9892d0c42 0xd7c31b84b70b02 0x33c010800912b2))))))) (q (q (q (q (q (q (w 0x2604074885d11aa 0x255c01881ea814b 0x140465f857d097a 0xf3c4a6852f031a) (w 0x7341f383eb12a6 0x25641af86370786 0x235406780210012 0x4405285291302)) (q (w 0x29d2008c08d11c6 0xc600889550a52 0xbdc177819f152d 0x22c4a6863d0062) (w 0x14a457b88e306be 0x244ac801112aa 0x14b44a940318042 0xc44ab8c35037a))) (q (q (w 0x444aa808b129a 0xd7c12186768063 0x842a98af711c6 0x244ac89530b1e) (w 0x444aa808b129a 0x25544ab8c350062 0x444aa81bd0022 0x1b3406f8470811b)) (q (w 0xe4400486750b72 0x11e452740a58042 0x255404680a512a6 0x444aa862d0022) (w 0x4457b8954814b 0x35c2a68ab081af 0x255401083910012 0x35e04686750022)))) (q (q (q (w 0x43406387291075 0x238c010800912b2 0x444aa82ef01ae 0xad207fc08d0c4a) (w 0xd7c07f80cf14b2 0x67c010800912b2 0x22c4a680d711c6 0x3fe0088955014a)) (q (w 0x4340678aed01d5 0x25641af883b018e 0x238c0cf80210012 0x294045894d01ae) (w 0x3ae008895505de 0x3ac19380ff1259 0xf32075c021011a 0x1d9c4f4820b080e))) (q (q (w 0x262c3fe880b0f5a 0x1c1c0e58a7d14ce 0x3ac190862704f2 0x67c119859b0b1e) (w 0x29406b88e306be 0x2444018808d0cbe 0x253431e8021129e 0x256400889550116)) (q (w 0x5ec02040118012 0x117c50a4031832e 0x23605687668083 0x2964ab8c3512a5) (w 0x29206bc05f0021 0x19dc25f87971a42 0x24b4488823908f6 0x1a440e825711aa))))) (q (q (q (q (w 0x2ec4a6845f00d6 0x35c00880650f92 0x84004895906be 0x14bc3388726814b) (w 0x14c05289550c42 0x1a440e8257125a 0x253431e802100d6 0x4403287c90176)) (q (w 0x296004895901ae 0x2d2c16b831d07c5 0x3c460183950d3e 0x7645bd83ff032e) (w 0x1cd452189a103ce 0x1fb43f0885d0ee2 0x1884297864b0faa 0x95c49680531222))) (q (q (w 0x840358069103a 0x256405d894d0c7a 0x305425f828b0012 0x238c58183c708be) (w 0x4403287c9014a 0x8f40e140eb81ae 0xb9460182cb01e3 0x238c14580eb12aa)) (q (w 0x1f2446a80bb014a 0x35c008806b00ca 0x28c428c8cf2814b 0x24b440e88e304ae) (w 0x244ac8069195e 0x255449e80110042 0x255a010c0a51302 0x8605280211286)))) (q (q (q (w 0x84008c06b0021 0x7ac58381008043 0xb3418381e881af 0x6ac10040eb859e) (w 0x21e41c08289059e 0x42e0c587ca81ff 0x46e070828b18e5 0x402097c0df1395)) (q (w 0x6c402e814f81d6 0x14b40cf8a8282db 0x6e627a830c8367 0x1a1430e840d0925) (w 0x164c334857f13e6 0x231408f8c168383 0x47e26b84b50232 0x12e19985a10095))) (q (q (w 0x114100818303d5 0x16840e14183835a 0x31cc30981470d62 0x51e1bc818f01de) (w 0x7162bc85a5067d 0x7120e6c17d0009 0x29820e2c8cf0a72 0x290c3f6875d033e)) (q (w 0x5c13941d58fc2 0x20aa006c00d0026 0x62c280401382e2 0x60c0f140178666) (w 0x60e1b7870682e3 0x13fa0ebc32d0779 0x78e3188587030e 0x7aa0f3c06304e5)))))) (q (q (q (q (q (w 0x134a105c2150436 0xb62075c0eb030a 0x2502070c0e10182 0x3f616a81b101fa) (w 0x98c0b881e703d5 0xccc06388c9066e 0x62c1768581055a 0x79e261823a830b)) (q (w 0x42a10ac5710f99 0x30e07e82d50186 0x2162085cac10595 0x3a41ac821b86ba) (w 0x15fc0064227819e 0x20dc21881de8473 0x320efc9391212 0x1aec2d3811f01f6))) (q (q (w 0x4ec50340fb8cd2 0xb8409e80bf018a 0x2d842e88a06823f 0x61c28083bf0786) (w 0x3a4465800c8277 0x974686423b88c2 0x135c25a8012847b 0x169c29f8ccd001a)) (q (w 0x122400440138d76 0x1edc3a483968013 0x4f441b80af063e 0x2c17080ef023e) (w 0x2162130c6eb0ee2 0x5840ac88190a66 0x237c49a88f50c46 0x9740ae881884db)))) (q (q (q (w 0xc7c4be887d10b2 0x188c32587ed0ee2 0x9dc136883684ef 0x1fb449a826111be) (w 0x14ac47a86230c96 0x244978639126a 0x24e407d883684c3 0x23d40058321063e)) (q (w 0x5b42be813a84db 0xb8407788cb01fe 0x4ee00588df0666 0x33c465811d0019) (w 0x8ec42c835d18ba 0x9e4136806b02a2 0x2c130813b0566 0x24497863911ea))) (q (q (w 0x8dc30e411d9302 0x62c0f580610202 0xbb40358593091e 0x267c0dd804080c3) (w 0x35a020c0e9142e 0xbb44648101035a 0x123c0c5813b80d6 0x30c0048881023a)) (q (w 0x220403040c3823a 0x4f2030c009023a 0x226c46f80fd0f12 0xb0c176804110b2) (w 0x30c0308b191272 0x14ac47a8881023a 0x186004892f126a 0x62407680e304e5))))) (q (q (q (q (w 0x47c063813b021a 0x184199806b05da 0x30e004811d1102 0x1ac1768041013d) (w 0x1840c580c30666 0x2604004811d1102 0x40402780d68083 0x15a44f9800c809f)) (q (w 0x2c35e8b810c62 0x3ac133810680c3 0x46c077813d01fe 0x27e16d800b00d6) (w 0xefc2c28ab5151d 0x1842b481530622 0x30e00586bd1702 0x123c061816303bd))) (q (q (w 0x192c3f686eb125a 0x24bc295863911be 0x188c02082350012 0x10ac13940c39302) (w 0x1ac08d8067013e 0x1040618067891e 0x7aa04fc04100fe 0x2eb40c3857d0d5e)) (q (w 0x228400684d708ba 0x1b0c199826f0bd2 0x10404f82f10187 0x6a2020c9810016) (w 0x8941cb80f9040e 0x27e3fd835d18e2 0x1ac17c83c3024d 0xbf40da83cf090a)))) (q (q (q (w 0xed40c6888681c7 0x34100845d1526 0x1214293863103c6 0xbf40d781b509ea) (w 0xb1c512815281d7 0xf3c242806b180a 0x49c6028d5881fb 0x12c24b806b02ea)) (q (w 0x18541e785a108da 0x95425c404b96fe 0xe8c4db89f309ae 0x7740058d250c62) (w 0x311407541078d7a 0x3ae242869109ea 0x70408ec3af0019 0x10208fc5a70d76))) (q (q (w 0x260209dc98101fa 0x106020813b0096 0x7cc1c38b3d0b7d 0x1adc6ad8b948097) (w 0x12e02582cf0596 0x33c1e388970d65 0x1c1c34c898506a6 0x319209dc7ed0eba)) (q (w 0xe8a0a9cb0d1a32 0x184c025416d8016 0x18441e380348313 0x70a01ac47b08fe) (w 0x13435b82d10482 0x1a640678034809b 0x13630c804c8353 0x1f0c65084010b8d)))))))) (q (q (q (q (q (q (q (w 0xde41b141ad8b1a 0xd3c13e41af81de 0x13d429e8526836b 0x3bc51082ca8377) (w 0x1ada0e1c28305ae 0xc8c1a9835b035a 0xeda0d6c2590736 0x4f40f88bcd0192)) (q (w 0x2a22064c2d7182a 0x1dc17441dd833e 0x171c40c858d0d6e 0x24d412c85311a22) (w 0x1de33480410012 0x3bc60a804d08fd 0x13744dc8ab2809b 0x20dc03b856f009a))) (q (q (w 0xe6c43e831106a6 0x1fa43b887d30f9e 0x24bc31c864b0fda 0x2449a82590a62) (w 0x1de31186690082 0x1dc5f181bb05d1 0x1aa44f9407781de 0x324158834705d2)) (q (w 0x1dc34782d703b6 0x237c005893901de 0x1caa03bc009125a 0x19e449784ef1946) (w 0x17d431c898f0fa6 0x29043e787690eda 0x187c12c85310642 0x28342fa8aaa8193)))) (q (q (q (w 0x4f43f28353138e 0x70c16b876b0562 0x1dc30f80ef0192 0x237c49a804104b2) (w 0x54a03bc009125a 0x148c07784271aba 0x6bc02540c986f2 0x31cc30982dd06f2)) (q (w 0x18e4090404b81de 0x27c419680af125e 0x109c41b87e7027a 0x58c03f80ef05ba) (w 0x23d41bc80c91272 0x24d4298892d00ee 0x1de00488df0082 0x2f140d48be3125d))) (q (q (w 0x1dc43ae8c71044e 0x188c32587ed0fc2 0x1dc31d85310d22 0x104004893504b2) (w 0x28541e580a08193 0x232c23f861508be 0x17b2050c00b08f6 0x3a442c8c7106ba)) (q (w 0x230415b4121819e 0x1f9432585f30376 0xd743b3876b1316 0x2845e282e918e2) (w 0x14c434880c90242 0x24d412c80770c76 0x28600489390082 0x3261c882c31481))))) (q (q (q (q (w 0x31c4090c15910b1 0x1fb43b880c904b2 0x24d403b863b141a 0x28605080410012) (w 0x24050816d11e9 0x34400e81cc8193 0x1a643938875151e 0x27cc49783110e0e)) (q (w 0x11a44988631020e 0x67437587350d7a 0x188c32587ed0eba 0x216431d89350a62) (w 0x1fc13c804106fa 0x1dc00480a111ea 0x289a00ec0c905d2 0x1fb437582790332))) (q (q (w 0x32631d86230c96 0x10400e8165167d 0x7600480a111ea 0x5a2030c10700c1) (w 0x24bc1e781ed1ad2 0x2e143a941078352 0x67c068800502fe 0x1bac39a87070d32)) (q (w 0x1d7413c863b033a 0x2ac2d681be82a7 0x1cac17e853d09ea 0xeec44740ab877e) (w 0x54c055892e82d3 0x11a4498810705d2 0x1aac3ae87e10566 0x28447a807f04f2)))) (q (q (q (w 0x192c3f686eb1272 0x24d4298801d1632 0x1dc31d80410012 0x6645e281068333) (w 0x28447a807f0d22 0x192c3f087ed0eba 0x1dc31d801d1632 0x10400489350a62)) (q (w 0x3bc4c8401d9302 0x6740da873a80ef 0xacc1d6836b06ce 0x1c4408440a184f2) (w 0x9e435541078de2 0x66618c8b688213 0x7ec08f85a90c39 0x5d4226800c823f))) (q (q (w 0x135c1f841af980a 0x203c2bd800d0cde 0x41e2d0865d020e 0x182c30a84fd16c1) (w 0x74005847b08fe 0x22820dac0ef1196 0x70441b887d0492 0x2c49c86bb0026)) (q (w 0x6fe00e86390012 0x2b8c40c806902a1 0x192c3f687710642 0x160c63f41c18c3e) (w 0x76c0e186ad0d52 0x1fb43b881c100ee 0x11340df861f0c96 0x232c0da84dd001a)))))) (q (q (q (q (q (w 0x7400588df01de 0x2449786390082 0x16341a981d4836b 0x6020dfcb6b16de) (w 0x7400581bf1aca 0x2449786390082 0x3a410d82b4837f 0x1f843ae8035019e)) (q (w 0x6fc58c864b0fda 0x24497819f0c72 0x9b443d41bf8082 0xe44004801d0c46) (w 0x20640b082c28383 0x2c6449c89e710f6 0x2f141ae81c10302 0x1a440da82b3037e))) (q (q (w 0x1041c8801d0016 0x2604004892f0c72 0xf3c30a81ae8303 0xb1c2a1846d16fe) (w 0x6040d7c5a11302 0xc840e54181803a 0x14bc0d7892e836b 0x2400e80410302)) (q (w 0x6be5f581948303 0x1fc0a98bc50275 0x14bc31c86c31262 0x88410184690fda) (w 0x60447a80410d22 0x4ee00e85b90012 0xde40a384271739 0x4ec32541478d86)))) (q (q (q (w 0x18ec03f86230a5e 0x23d44c0814711be 0x24020801d0302 0x1c941fa811c8083) (w 0x2604020892f0b42 0x60447a86c30016 0x2e02004c01d0012 0x62416540418016)) (q (w 0x6340f5411d8016 0x6061908ae48277 0x20520c4c4911275 0x27ec47341bf82c2) (w 0x7aa0e0c5650ac6 0x7e448541c3830e 0x354450741cb8996 0x9ec16941cd9616))) (q (q (w 0x19a467b82e883ab 0x195a0efc09d0d72 0x78e06f862b05c6 0x7b66878cff0479) (w 0x1df20f1c1e30a41 0x7e647588ef01be 0x37c3be8a450cad 0xd3c55642078c56)) (q (w 0x1fec60081a50f22 0x1e0458d87671316 0x1284314890b0ebe 0x19141ae8279094e) (w 0x16440f684f68437 0x21944af835d0436 0x25e44b4815901fa 0x78c1d681f9040e))))) (q (q (q (q (w 0x18ac06f84a483db 0x17042ca829e83f3 0x1814345875f0ade 0x13bc27583010622) (w 0x1284314849f08ca 0x1b3c1af8969094e 0x7b434881f911d6 0x7b60f183ad0722)) (q (w 0x7b60f681f912e1 0xe5c0fcc9ff04e9 0x81e320835f0076 0xf5210dc47916ad) (w 0x1a6c5d1880b044a 0x19041af84cb0b3a 0x68c10781a68443 0x69e13c8b0b1802))) (q (q (w 0x1bac54c80310535 0x202c018c2490eba 0x33b45e0869b1746 0x38c4af8b0b034e) (w 0x25a418081d5063a 0xccc1af8279123e 0x86c314846500d6 0x69e25084a703da)) (q (w 0x23ac0d3891912f1 0x69e24f81ed0436 0x208a0eac6130839 0x69a0adc24f02b6) (w 0x1e4423541a783c6 0x25a431484650602 0x81c18041ed8b72 0x56c1cd42078c52)))) (q (q (q (w 0x262c267876710ca 0x1efc29a8c0113ba 0xd7c0f682210ebe 0x23ac07d827912f2) (w 0x247c4b484a70942 0x2c1c881a70b72 0x1194081415b83c6 0x146c2b784350622)) (q (w 0x18c43148391093e 0x21920f6c15b12e2 0x257a0f6c1ed099a 0x3ae00581ed01d6) (w 0x3ac0f1c1e311d5 0x2e8c232803081d7 0x2f042e085951016 0x12843148ced141e))) (q (q (w 0xc741af8279094e 0x13b465240318626 0x165c1cd8ba30eda 0x1ac2b7803104a2) (w 0xd7c10383110d16 0x78c48f8969093e 0x11a407589790d9e 0x25c40d385290722)) (q (w 0x2c0ef403182b6 0xc60de803081d7 0x56e2c2865b0a4d 0xba2018c031126d) (w 0x69e4ce809d0b0a 0x24da018c1bd0061 0xc601888430956 0x267404e84d70471))))))) (q (q (q (q (q (q (w 0x244a0efc00b0b4e 0x1ae417483c50b12 0x22c4ce809d1386 0xc204ec00b0c56) (w 0x77c04e4031837a 0x191405e8854813b 0xc8413c810306ba 0x12a449b40bd8c4e)) (q (w 0x10920efc03112ee 0x12c40958051017a 0x78e01884310952 0x12a442c81590861) (w 0x309a0f1c03103c6 0x77c01881e31872 0x80414482ca8063 0x6ba0efc00b06fe))) (q (q (w 0x2f4090407d80fa 0x12c40288425017b 0x19d425484af0862 0xe416280a8835f) (w 0x3422e8a4b153a 0x14f40dd82fd0cf6 0x3ea01cc3cf09ea 0x39a009c00b0026)) (q (w 0x173203ec3bf00fa 0x1db451487d3052a 0xe2054c2590ed2 0x18c40dd85491026) (w 0x25dc24f895f0176 0x119449b4039835e 0x78e2a18b7681f7 0x27c418483c30371)))) (q (q (q (w 0x6e601d831103c6 0x2edc4f8890f1769 0x6e4432811901d2 0xe405d801312f2) (w 0x6bc4bb8391093e 0x257c49b84ab1086 0x164465040398016 0x14b43b680a90fa6)) (q (w 0x13400c868c8153 0xe6c52083530622 0x19a427786310152 0xc43988eb12f2) (w 0x6bc4bb891f093e 0x142449b84a70942 0xc44b882590072 0x564432401981f6))) (q (q (w 0x12ac421801901f7 0x95c27b4019926e 0xc741898b0b17f2 0x6e64bc891f0076) (w 0x2edc006857f00f9 0x6e4432811908c2 0xc41c8849f0026 0x129c25081af12ee)) (q (w 0xe449b84ab1086 0x2eec68e40198032 0xec5fc831d0626 0xe64ae891512b6) (w 0x258c01c815910bd 0x12ac253883d01d6 0x257412c84b10942 0x6bc4b08031093e))))) (q (q (q (q (w 0x258461a80190116 0xe600c808b035e 0x237a03ec0eb1275 0x1f40d981b9995e) (w 0x14446f407d926a 0x1f404e81890366 0xe4424f8939126a 0xe400c81af0062)) (q (w 0x626075897480fb 0x1a6c58582531989 0x1d9c40581cb0b46 0xd7c54c898b0eba) (w 0x56443341e3833e 0x7b665784250006 0x80631585531a55 0x23bc001815910d1))) (q (q (w 0x127c0f6820101d6 0x3ac0c4897281d7 0x2a4447640eb893e 0x6cc34883910d9a) (w 0x183c3808a408313 0x110c2c285270152 0x118408c81bf001a 0x127c657855310a2)) (q (w 0x11940d9825910e6 0x62431584a1094e 0xeaa054c8f101d6 0x202c14a81cb0b46) (w 0x262c3ae8a290ece 0x67c1af8a990eaa 0x246c4b28caf11d2 0x129c25080eb0152)))) (q (q (q (w 0x32bc15e40a988ca 0x210404e88470366 0x1f425580a90862 0x6bc0188391093e) (w 0x24e203ec0390032 0x6bc00c807d186a 0x10940f1897a813b 0x129c2508cbd0e86)) (q (w 0x27461a896d11e2 0x6bc00c803900fa 0xe5a00cc0a50062 0xd7c2684031907e) (w 0x12a448240399a92 0x69a03ec8f511f2 0x3464358409d8016 0x29616582cf0c26))) (q (q (w 0x240c49b84ab0495 0x2232054c9550032 0x58c48140eb899e 0x11ec24c87de8313) (w 0x6f405441a7989a 0x20cc25588f4835f 0x2a43b1801911f2 0x3bc172802a837f)) (q (w 0x3ac2e588d90fa2 0x14b4483863d0b1e 0x110c26c87631202 0x2b240b0881705e6) (w 0x127c04e87631202 0x6bc0df807d186a 0x64054876311f2 0x1f6188833e8033)))))) (q (q (q (q (q (w 0x4542018d2d0889 0xdc40998137132e 0x135444987131342 0x18f426787fd0fe6) (w 0x276196888b0cbe 0x321a054c7870019 0x2c19a411589ba 0x6fe005861c835f)) (q (w 0x2fca0e5c00b16c1 0x2c69241e38016 0x806005838283db 0x233a107c00b121d) (w 0x2c109421b8016 0x8860058ad28427 0x76a112c00b1429 0x2c0c241db8016))) (q (q (w 0x30e00580c2830b 0x137a04ac00b0129 0x2c0b842278016 0x5be005816e82e3) (w 0x3fa0e2c00b0389 0x2c02540ff8016 0x2e005811e8097 0xbfc011840500e5)) (q (w 0x1ba41cb8133026e 0x1fd412e82510ed2 0x227c3f8820d0aa2 0xc7c314896912e2) (w 0x28c281402392ee 0xeec23e810d0f82 0x151423380ef0596 0xd4c2fe88eb084e)))) (q (q (q (w 0x163c6148af91106 0x123c31880e312be 0x57c43284cf126e 0x26843d3878b00d6) (w 0x18a400c84f10f4a 0x57c43284cf126e 0x110c0b2882280e7 0xefc5088cca823f)) (q (w 0x1062478041001a 0x29607783790149 0x26fc07e85690081 0x2dc08f807312f2) (w 0x210c4d5806b126e 0x19d4481895512e2 0x19ac24a868c8083 0x8de0af886480e7))) (q (q (w 0x8e616e88eb01d6 0x144c25f838510c9 0x1eac47584f101d6 0x1f443eb8a430056) (w 0x594411825b0b96 0x18f42c7852d0032 0x23ac07588648483 0x902075c0ef01d2)) (q (w 0x3ae08f80eb0472 0x18418880850531 0x23ac13c819f0c8a 0x18a400c82dd00c3) (w 0x2161be8865016e 0x137404280a500c1 0x26fc1be816d10ca 0x644af80eb12f2))))) (q (q (q (q (w 0x2dc314867512e2 0x25544818041126e 0x1dec43240419086 0x223a030c4bf099e) (w 0x2f8c2dd8029085a 0x2ec1e780ef01ea 0x2162aa80408053 0x223c207840d1415)) (q (w 0x7b460287df0452 0x2144bc89bf058e 0x240c33a8041079e 0x21622f847a8083) (w 0x35c0c6830904e6 0x296247806b13ea 0x28943d78c13009d 0x29425f881309e2))) (q (q (w 0x19c24788eb04f2 0x25c408f806b0032 0x32c4bc8937016e 0x26ac08f815f10ca) (w 0x25c419686271206 0x120428988ea80cf 0x12fc0308353078e 0x290c4d08adf0e12)) (q (w 0x14b4445858f0fe6 0xe341ff81dc814b 0x204c19781990cf2 0x1d1c37581a90ffa) (w 0x15441de87550f66 0xb744758645126e 0xcb4313891f0032 0x15c40ee40eb8a5a)))) (q (q (q (w 0x66433c8575071a 0x1bac3d987fd065e 0x247c47583bd0aa2 0x3d6296832d0c4e) (w 0x208c1df8d410a09 0x1f0430680cd005a 0x4f40b284bf1026 0x12c08d837918e6)) (q (w 0x3ac49b80f501de 0x19c29680a512f2 0x240c421801912be 0x32c432402d92e2) (w 0x3f408f815f12f2 0x3572025c90312e2 0x1f7c0558379084e 0x19e00782c7180a))) (q (q (w 0x25dc01683cf0096 0x255442189030082 0x11a41038936805b 0x43c0ab4041863e) (w 0x138435b813319aa 0x19a41a986e901d2 0x2ab44bc874f10ca 0x81c6a481030046)) (q (w 0x9e449b8629016e 0x8e18f801908d2 0x163c01587d10479 0x61c280404b8c7a) (w 0xefc0ef80a58416 0x12c294814f0356 0x1e1c0ae87df1046 0x3bc448886508c2))))))))) (q (q (q (q (q (q (q (q (w 0x472025c2e100d6 0x70a065c4e10712 0x13741fc40cd891e 0x1e4227809881d7) (w 0x9a407587df011e 0x232c0f980cb02ce 0x2004025897901fe 0x25c403582e1021a)) (q (w 0x23ac077895f0722 0x210c4aa802d0046 0x24dc30086ee8097 0x18f405683530ee6) (w 0x23e52180ef0b1e 0xe244cf86110099 0x66c02140ad89c2 0x1bbc14a85f90c02))) (q (q (w 0x219421d8937016e 0x3ac3ef83ff015a 0x1eac04789791196 0x1dbc521870d1452) (w 0x14b41ce87670ed2 0x23ac077804b04b2 0x25a400c895f0046 0x210c18f8971123e)) (q (w 0x1dea011c955005a 0x25e4448886516b6 0x1ac24280fd144a 0x352449b4043879e) (w 0xc7c52087691452 0x119c21c81688097 0x12fc31480b709e2 0x1eac5f18457126e)))) (q (q (q (w 0x1dbc0778d5d0f16 0x12c52088eb0ed2 0xb418f80230086 0x25c4421801912aa) (w 0x2c405a871a8047 0x1e404d402d84f2 0xb8407f816704d6 0x88c0e3404381de)) (q (w 0x43436f88010e7e 0x33c06a80d10226 0x1c5437480830266 0x1d3c037807100da) (w 0x9e414e870f0e8e 0x2dc314882300fa 0x224c4bb893702ca 0x247c00c88eb06de))) (q (q (w 0x7ac0bd81e912d2 0x210c011833304de 0x25e4267895f0c7a 0x12e035815f10ca) (w 0xecc07b89d30421 0x3bc0d5810d126e 0x7a40f589790096 0x2194011833304de)) (q (w 0x26ac061806b02be 0x2192025c9030046 0x1a641b780cf02ae 0x262c24a8d030e0e) (w 0xef433587470fb6 0xc445db8247048a 0x17ac2f1816b1142 0x153c10d8579067e))))) (q (q (q (q (w 0x8c42186c9126e 0x257c4bc863d1206 0x1be4aa804b11d6 0x1ff437583bd126d) (w 0x1bc4bb832d1116 0x25e44aa884311d6 0xe7c698818e80df 0x86c2bc833f02d6)) (q (w 0xb9a038c6c90a9e 0x1de41e5839f0c1a 0x3bc69e818f059a 0x1c4011407985ba) (w 0x8da037c90300de 0x2dc0378977013a 0x247c00c8979126e 0x8c2dc884312d2))) (q (q (w 0x1be4aa890312be 0x652038c16f067d 0x234c0738151004e 0x33c08a88cb0fbe) (w 0x262c383869906a6 0x1c44bb81d70e8e 0x23ac32289370a9e 0x12c03781470d86)) (q (w 0x255401188431206 0x104421402792be 0x9ac2f2404192f2 0x6ac0ef85b70b06) (w 0xccc03582e1012a 0x162025c46101d2 0x153c0a880e700ca 0x2edc3ef804b00b3)))) (q (q (q (w 0x118402088eb0f0e 0x25e401d886501d2 0x106421831f0046 0x1d1436c806d04bd) (w 0xe4c10487370e76 0xd740898111034a 0x3004322831f028a 0x2f7c490406d84f2)) (q (w 0x27dc11d80f3089a 0x1be035833309c2 0x1da4099806d026d 0x1d3c514898b0dd2) (w 0x24dc05b8d490e8e 0x16e44b4891f0032 0x1b6421831f0046 0x232c11f80430fbd))) (q (q (w 0x23ac077809501d6 0x1ac037886500da 0xe444af80230666 0x10e4aa80270082) (w 0x8ec079820f02a1 0x1fec43284e1133e 0x24dc6a487471316 0x8c421819f0c8a)) (q (w 0x1a410b81e480db 0x54407381fb1142 0x1aec2bf84930d76 0x2792037c3910cd2) (w 0xc8c39f81370dea 0xd5c1b086e915c6 0x15442a387f50ed2 0x18a40378977041a)))))) (q (q (q (q (q (w 0x1f7c1ff8937016e 0x3ac4658865176e 0x1b447580ef015a 0x9c18f80410086) (w 0x210c4b4801912be 0x2ed2013c9550046 0x1e1c4f88bb7041e 0x712020c0bb01d2)) (q (w 0xdbc44989770d92 0x219442188eb0c82 0xf3c4bc80610082 0x8c013890312aa) (w 0x16ec30a8c428087 0x1b61e780ef1aba 0x25e403688910085 0x10443289551086))) (q (q (w 0x5d2021c023004e 0x2e2c6028615176e 0xf3c021806f99b6 0x8e01180270a86) (w 0x8a013c4cf0f89 0x170c28d40438312 0x564432802717f2 0x8c00c852111d6)) (q (w 0x21cc07d40278b1e 0x25e4021802704b2 0x9e4b889550046 0x2441f6801b0dc1) (w 0x3440a584c30126 0xae421d84f1034a 0x262c37c87ab0ff6 0x110c3b3876d0ede)))) (q (q (q (w 0x191413c825d1a1e 0x1f7c1ff84f706ba 0x247c00c80eb1196 0x1484475804312d2) (w 0x1d9c283401b8046 0x6c06782b91316 0x19140ac886506ba 0x148402188eb04f2)) (q (w 0x27b200dc9710046 0x1c8a038c733097e 0x10ec12684f10986 0x14b412d84431846) (w 0x8c00180fa80fb 0x4fa041c01b12e2 0x21ac094807b0696 0x7c402681f7044a))) (q (q (w 0x3bc46580ad08fe 0xc742bb404d8cd2 0x318c5208b8f06ae 0x13c456587af0ee2) (w 0x1ee2218259097e 0x1f7c4fa8b310099 0x3bc0758ba51196 0x13403d84f6809b)) (q (w 0x14b4011801912ee 0x6c056886512e2 0x3ac46587df07fe 0x10c04188eb01de) (w 0x1364af802712aa 0x1eac4118b7500f9 0x1dbc0b0898f0fa6 0xc841ce87690eda))))) (q (q (q (q (w 0x23ac0568865009a 0x96449b86290106 0x25c4013801b0086 0x257c011891f0032) (w 0x564011401b92aa 0x18c42bc8d38804f 0x111c1e58536809b 0x35406886d880f7)) (q (w 0xec188804c8107 0x2482047ca0512ee 0xfac4fa83c1010a 0x23c5db87df09ce) (w 0x8c013886500f6 0x25544bc833300d6 0x11044948950810b 0x13c43b3880b1046))) (q (q (w 0x266c5d582fb02c2 0xc741898085019e 0x133c01d8a0513ba 0x247c00c897906be) (w 0x191413c812b12d2 0x1484013886511d6 0x1b4a042c9550046 0x1da4041898f19a6)) (q (w 0x32dc55680250346 0x189c42a8a970abe 0xd7400989770642 0x19140138865010a) (w 0x6429088eb04f2 0xe440118969123e 0x1d9c60d84f6804b 0x9e40cf86ed1316)))) (q (q (q (w 0x1643ef40838046 0x23ac07784610f0e 0x10c01289790106 0x732041c95f0036) (w 0x26843d589291816 0x2fe43b3876f0b32 0x133c31e825718c6 0xc4c27b808586ca)) (q (w 0x20c432803b063a 0x25a448f801912f2 0x6c01289550046 0x319a041c04312be) (w 0x7fa047c645033e 0x79c604817d087a 0x263c1fd87ab09e2 0x1da43b784bf021e))) (q (q (w 0x2cc457181f11052 0x19402f88231242 0x641ff815100d2 0xc842dc8023123e) (w 0x3ac46587de8123 0x23ac04880ef0127 0x24dc0138865011e 0x94041801312ee)) (q (w 0x255400d80430722 0x2a32009c95f0046 0x38c009401b899e 0x9600780128047) (w 0x8c00983cf00cd 0x30140dd87de804f 0x4c01282c7079e 0xefc55a83fa8087))))))) (q (q (q (q (q (q (w 0xbac3b4856f0a7a 0x10c4bb83211482 0x941638c050fbe 0xf3c00c80271206) (w 0x8e01189710026 0xc2400d843911a1 0xdbc2b685bb019e 0x644bc806d11d6)) (q (w 0x8c0208865079e 0x1ba00dc9550026 0x8c00d8543079e 0x161c10040138026) (w 0xc840da8ba88037 0xe6a011c35f0c82 0xc7c5c94025811a 0x1063138022804f))) (q (q (w 0x19e41c681a11511 0x15c4521898f16ea 0x1d9c3b480b30172 0xfac22782f28087) (w 0x1d439a805303a6 0x1404287817b0f72 0x14b4293858509e6 0x1b341df858f0c7a)) (q (w 0x214c2308173001a 0x23640cf824306de 0x14b46578c6b0aa6 0x28bc3b189070b1e) (w 0x29b2033c1bd09b2 0x185422f820f077e 0xba2037c99f0476 0x1d541e381a9144a)))) (q (q (q (w 0x145427487470066 0x28438340758c8a 0x1f2041c6450c52 0x263c3e987ab0332) (w 0x20c3aa87590eb6 0x2f841e380330212 0x28bc29688fd102e 0x20cc0b0862911f2)) (q (w 0x23c403a80b70172 0x26f40de8a2f0a5a 0x236447a862918d6 0x1bc42984d9195e) (w 0x1d8c03385530c5a 0x110c03881d88067 0x41440b82f308f6 0x2d64019805300d2))) (q (q (w 0x23e46138a2f0a5a 0x32bc46c819f00ce 0x1c626c81bd0ec6 0x13744ec83d7014d) (w 0x117c10780330796 0x1f2019c07100ce 0x1d643ad87d30f56 0x15c37e87ae80e3)) (q (w 0x5340a4800509e2 0x1c1c0ce869901a2 0x205c179844300e2 0x191413c88fd11e2) (w 0xc64195818102c2 0x23e403788530066 0x154c31688d9137a 0x1d8c2348caf18d6))))) (q (q (q (q (w 0x19c26c8a2f037a 0x27ac0fc8394800b 0x18a41af86410076 0x11fc49181ca8067) (w 0x33c50784bf07fe 0x28ec49485c109e2 0x262c4d087ab0682 0x306c22187670ede)) (q (w 0xc7c41e8161103e 0x2534019831d0626 0x24bc12c864106be 0x256c4ae896311ca) (w 0x14478808b08d2 0x2a3a019ccaf037a 0x14040bd83b10e5a 0x5cc00683bf0b0a))) (q (q (w 0x24ec434862908c2 0x19e2a981b30006 0x14343dc87711481 0x1854279847d078e) (w 0x11840b9800d0a4e 0x18f4439885101d2 0x32bc03388ef1a8a 0x19e29682590aa6)) (q (w 0x5cc006825502b5 0x211c434807188c2 0x18b42a981b30006 0x1b34033831f0622) (w 0x214203ac76318d6 0x23bc64f887300e2 0x1b34033831100ea 0x154c6358caf0ec6)))) (q (q (q (w 0x238a033c2590c5a 0x32bc03389590366 0x306c0b0882080cf 0x2104376898b0ece) (w 0x23a401c8279033e 0x32bc0338975126a 0xce00281bd0066 0x19e426285f502a9)) (q (w 0x2cc05c898f16ea 0x31c4081889f0ed2 0x217c12c86290642 0x2574472892f12c2) (w 0x13cc5ec403992b6 0x262c52184ff007e 0x15bc0bd817f0166 0x2a04098889f0ece))) (q (q (w 0x9644068ae305d6 0x19140cf82790a5a 0xc84314800310c2 0xc42c886702c2) (w 0x10a01fc06f11e2 0xbac098839d113e 0x237c47686290642 0x964296803f11ce)) (q (w 0x1bc01c8c27006e 0xcc35c862d0aa6 0x6f40028caf18d6 0x218a01bc08b11e2) (w 0xdc56688e9011e 0xcc35c806f0072 0x32bc63585530c5a 0x140de88f10116)))))) (q (q (q (q (q (w 0xaa002c0190026 0x30d448240338c7a 0x23ec13c819f154a 0x1d8c47c40378116) (w 0x24bc42789608073 0x164006403f92c6 0x214c021c46102e6 0x241c04581bd006e)) (q (w 0x3c416640378ec6 0x280c50d860d0c9a 0x22c07782e51a56 0xdc46c40678ab2) (w 0xde0de80670ec6 0x9c41281611089 0x2a644c587671836 0x1c64b0897b033e))) (q (q (w 0x258c047804310d1 0x22c03886270046 0x8e0de8037186a 0x23b4502804310a1) (w 0x19c01b802311de 0x8e61a808b037a 0x30d44ab804112b1 0x238c0de80230072)) (q (w 0x1d0c01181bd00ce 0x1600c8013000a 0x4e0028bdb128d 0x66190865f0061) (w 0x2552011c48f0149 0xca414d40138026 0x140444031852e 0x1e7c263893a806f)))) (q (q (q (w 0x22c00289b28073 0x1d8c47e40418026 0x19e3b189068087 0x2582038c1b31275) (w 0x106009808b0082 0x26ac32c86c707c1 0x1d600980df000a 0x163c1af869d1725)) (q (w 0x1d603a831f1276 0xc428985ef0d95 0x36c069845508de 0x1d1c1b683690576) (w 0x163c4178d21134e 0x342c1d6804300ce 0x67c29682790116 0x1b34238403180e2))) (q (q (w 0xc406f80750ec6 0x4c01c879f0082 0xdc3cf88df006e 0xc601b879f126a) (w 0x140098c3b117d 0x32bc00940318062 0x23d2018c0310073 0x10e24180418ec6)) (q (w 0x6f400940678026 0x237c0cd800080e3 0xc6c14985fb125e 0x290c4c783fb0cf2) (w 0x15843b387691316 0x227c3f880b1016a 0x96409888271482 0x342c1d6832d0c4e))))) (q (q (q (q (w 0x19c03888a30116 0x4c01b8031095e 0x120c41b40018072 0x8400080051072) (w 0x8643cf80408003 0x45a018c0050026 0x9e41af85410eae 0x4bc14740378b1e)) (q (w 0x24e404589b3006e 0x1410c879f0372 0x48201bc01305ee 0x6e4000803701b2) (w 0x4c00282190f3e 0xe2c00d8176806f 0xc14788590d72 0x18ac0dc80370366))) (q (q (w 0x22c49c89b3125a 0x4c10c879f0002 0x24d40188391000a 0x1400982190f3e) (w 0x1402180888007 0x237a00dc0210026 0x22c4978caf017a 0xc000812b0026)) (q (w 0x6c01080890906 0x11440064001800a 0x20642c685e08007 0x202c60d869b135a) (w 0x2b544c5875d0ece 0x131c1af8a510dda 0x22400085b91276 0x6e40cf8279000a)))) (q (q (q (w 0xc6009808b125e 0x11e423885b915a9 0x400980210906 0xd7c00c80050112) (w 0x18fc01084c70036 0x176c0dc80050112 0x400980210906 0xc200cc0050112)) (q (w 0x42dc80130f62 0x6601080190036 0x22400c84830041 0x4c0008743000a) (w 0x1600488ee8003 0x241a009c00910d1 0x244ac40198012 0x188c1af887a8037))) (q (q (w 0x325a018c0010c6e 0xc740008623040a 0xc61908030806f 0x108201cc00912e9) (w 0x27ec205869b0bf6 0x24ea020c35f0382 0x2442340438012 0x1c613380cc80cf)) (q (w 0x431b80370081 0x37401687b68083 0x3e413c86eb11e2 0x192c3f6875d06be) (w 0x27a03ac0010c46 0xa62041c0010c76 0x43118297050a 0xf44c5802c8113)))))))) (q (q (q (q (w 0xcc453483010ece 0x188c18f8891004e 0x431d827911e2 0x2604000402786be) (w 0x2a201ec0e3005b 0x2aca045c0e908c2 0xc4403d89b9135a 0xec49c8837126a)) (q (w 0x70424480830892 0x1f743b8846900ea 0x1fb43ae8a3b019e 0x192c3f089a106be) (w 0xf4004822f0c46 0x2041c02d0002 0xffc585408d94c6 0x46418984611972))) (q (q (w 0x23c441b808910b2 0x1fa411680410912 0x11a403a82791486 0x28ec3758771006e) (w 0x24a43f6875d01f2 0x192c3f089a106be 0xb4004822f0c46 0x2341ec8001007a)) (q (w 0x122c000803d0106 0x122400040378002 0x2401b893b0083 0xc446f40378002) (w 0x24ea018c0010912 0xdc01880758912 0x23d2018c0010012 0x401880378912)))) (q (w 0x34e465c40318042 0x24d4318815100f6 0x1ac49c8837135a 0x20e000852b005a) (w 0xec1888041125e 0x3b807a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,1085487370991157393),(2,100064014835766),(4,2089081),(5,1148557009375387700),(6,14631420108),(7,139654084747479),(8,786472),(9,86869875302430),(10,15503646772),(11,1085497265722130472),(12,105561572974656),(13,8456708192),(14,17114726521),(16,96),(17,882806693645320232),(18,4361089485184458960587253877293104),(19,38386973828460081723121693),(20,628946084029514194540286951537),(21,68625756456078315395662742737931534439),(22,1753141),(24,864791190993018920),(25,8377167536142372484822111815008359),(26,8377266582831491193191153260748841),(27,105561237233728),(28,131949852041328),(29,2576173060531386644146906907009052),(30,15502581800),(31,42208100602878679869259147054854627381),(32,6510256181),(33,8456708180),(35,402935533451752783364038463569854342660104),(37,5152328795947627505629410574458920),(38,1139543211574263965),(39,574473698805677192465142054952),(40,12281905236),(44,9372031483412243456041),(45,1085495066833854599),(46,9195020328),(48,74961333807841257200558175),(49,9195003944),(51,85770363674652),(53,1122344),(54,9372031483962671423646),(55,1148552060969083039),(56,869295894763208744),(57,9335151509363181977755),(58,139646433435745),(59,118210252169268),(60,633902076238681111033017581726),(61,132505581248552),(62,4103816254873738940868619684906624216276918289),(63,1581108),(64,515044718053547153251739172996),(65,465502935345991209290157064220),(66,1416241616946047114659289559685935325293830161),(67,292673411507962509511479667937373129080935),(68,762596453855854163665596112902),(69,14430077087),(73,9408956488510650630264),(74,72846340889406145347780648),(81,896314743211597958),(85,9408879927317052702761),(93,15503909011),(96,10000425012),(99,10537312308),(100,20106723629176317131498320186482860038),(102,828759100070363176),(107,574473698252265853157117050920),(110,38387859353240412939870237),(112,9002875900266068205620),(113,15503908904),(114,7932964723096904826934),(115,16174915748),(125,136349978918942),(128,8560118003803140194344),(131,5172638443557279785688045040599081),(133,30575956024762526500949625563968446524),(140,1139531116677685405),(145,990912328974688415),(146,8892199939422297325608),(147,1040449720550473860),(154,1022420481855356980),(157,8560118009298819260456),(161,1032478867289171909012273487901),(167,70124486763717618589302824),(168,16174915720),(169,589389166230694606219403856973695744811039),(181,633902075796053850299794063534),(184,574460400068223070638363279400),(188,2039860),(193,93696436957029485011869727),(194,132501687664680),(197,11073388584),(200,11611185204),(201,11074052148),(206,93696104699460626541699079),(211,74961333861926786275917944),(213,100617059360808),(214,33618106124972089155614883517547667432429186261021),(215,139101174472878),(216,100616522227752),(223,139100905914420),(228,9150449853405432553513),(229,119861197504711),(231,38388006954214600514904086),(234,1139540462862303411),(237,1148536114761793588),(239,6789226073525979439254),(240,6789194543930004275240),(241,1040453574142902404),(244,8560118009300832550952),(245,8560118009300698333224),(247,72845344625600831278874664),(250,118209782341684),(254,9799016488),(264,77380624486820780614983845),(265,12819341489),(266,2535581008457050647369805965246508),(271,16644751446),(272,7342632904285098229892),(274,118210855846020),(275,132503634845736),(277,14020088513048594620445),(279,139653412757623),(280,15237542063728671211558),(281,314473646274736963220765335593),(282,16107708528),(287,113260906135695),(305,132503030849576),(306,1139516820878729328),(311,132504104607784),(312,132503030603816),(313,9798992004),(321,12282388532),(323,1098981675520647220),(337,103916265316404),(338,101715899752500),(342,1098979475155214388),(351,100615448461398),(355,140203236450511),(356,7010591510958326210600),(363,12416639028),(364,73751559374979630942552116),(368,12416639016),(374,12415565864),(376,12953526312),(378,1753174),(388,1117010915222388856),(409,16175145000),(412,139100906020916),(417,981897982155620454),(420,139100905775156),(454,1711436583985127484),(470,1491011),(472,89464680079549716725309476),(473,7121271975400315388054),(492,126451958202465),(493,103366374359080),(495,8560172056894273388596),(516,73751264200020963558432829),(529,33550864654078496276004868),(539,1044962121572483205),(543,14832754844),(548,4361032538129263103672664084357151),(557,17047625854),(560,14430101663),(581,100063679094838),(582,86869539561502),(583,1908776),(593,139104396001444),(605,16913244316),(621,314474553079777631738687561757),(625,9408956470914706243636),(626,633902377990588238713339887775),(635,136349978918928),(638,134156593676493),(654,7647018130938571280943393435738153),(655,7932991765588678336552),(677,314474552710793193074127724585),(680,1878069769794920477),(683,127556637491333),(698,1711436585126035516),(704,2007092),(719,12282011700),(733,9371914376627323388054),(743,9002857885867558862900),(747,140200014766132),(749,139654150996065),(760,2576165632589140860415081416417321),(808,1022420481855488052),(817,1022418281489924148),(831,1157531219388579990),(837,1153060608667254972),(875,25994340227052891329839108),(881,7748326147773932134452),(882,828762948361232436),(885,3547445),(886,11437553318590417354790),(899,11437445230550093045801),(907,292182261315754679271159971862),(911,1720444882952634419),(917,15973802199),(919,3449129),(922,3547433),(926,118207835955252),(942,3547447),(944,314473344338429959794820833318),(952,3547457),(976,8855473070164419616798),(977,134156593717453),(981,3514721),(1001,3481969),(1019,1116993323036344440),(1023,3137845),(1024,85771907293237),(1050,139100503121972),(1063,2576175539736011313440872974442549),(1067,100616455241780),(1085,36574359997418663731249212),(1093,14020097521897922011165),(1096,4685909879623765975069),(1097,314474553264218049226603929629),(1126,37783433413493434687594525),(1144,67),(1151,127558516514868),(1205,16912449588),(1214,1441187618913443871),(1216,1753209),(1221,3383607),(1222,14093884498192760234015),(1223,3416445),(1225,421971238626495623837783361260723659489286),(1232,3383679),(1238,130300450308180),(1261,36572293687334791633207316),(1278,12952256540),(1280,13208422760010325221414),(1298,127557107761288),(1300,3416373),(1303,16107044928),(1307,10536878144),(1313,3383655),(1318,9482495749782144172182),(1337,16912449657),(1339,314473948506191866878059012134),(1340,4686035980413466746918),(1343,2629929),(1351,11363716799950899028004),(1354,11437512784544503603238),(1358,1148538315932745878),(1362,38388006895662307465281567),(1365,37783433390982034291671069),(1375,6247437775173062303560509300318228),(1376,57730672530152915487694908),(1396,139650191532151),(1399,2398355982998929981462),(1402,1080986520142839952),(1420,16912425077),(1422,1080990362929848404),(1431,4686036011203080994878),(1443,14093884498194169970750),(1450,122060220457095),(1466,14020088509750529499195),(1484,31434469665959508711882760),(1485,1117025212765765648),(1496,299617156655956188533417549841),(1517,136347495702615),(1521,127008492937366),(1526,31132238211059700178690070),(1538,140202431144134),(1549,11806488200064608313361),(1568,38388006981247194066567197),(1585,1441187619047546897),(1592,1441187618577842207),(1595,1139543212446990500),(1602,1044953324808372359),(1619,89464347848994209547993124),(1623,2039991),(1626,140203907670231),(1628,119860593524820),(1631,139104395755684),(1679,136349240860792),(1688,9445818463007429484711),(1689,4685896368825353822246),(1705,8855473069064907989020),(1706,8855473088856117289024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613037 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x46423081511971 0x216449c8837126a 0x4295806b0912 0xb423480270076) (w 0x217c0ac883c811b 0xf4013803b011a 0x84018802d08d2 0x23624580008077)) (q (w 0x201dc03b11c6 0xee01d88f9006e 0x73c5a387ff0111 0x9e419081a50a16) (w 0x29e4013803f06be 0x8bc2348623109e 0x401e802d0012 0x4401d86750062))) (q (q (w 0x237c24488e28023 0x28da008c0010022 0x23d446688330082 0xec32f801111b2) (w 0x10400d40118002 0x400480111276 0x28bc0cb81248023 0xe441b78449152a)) (q (w 0x192c3f6875d05e2 0xf4004822f0c46 0x1234035802d0002 0xf41ec815f0002) (w 0x20a013c0110002 0x33c1888717025a 0x28a4244810d151e 0x2a544ed8755015e)))) (q (q (q (w 0x7a40f5819702f6 0x188c2958a2f04de 0xe4401e8009045e 0x14a413c800105e2) (w 0xf64267836f00d6 0x7a2018c001007a 0x9bc364816b1a62 0xc443387a10af2)) (q (w 0x2401e806b02be 0x9c29482f10002 0x26344fe40278022 0x1f844c789a11116) (w 0x9bc6a940318fc6 0x133c0cb889303d2 0x9e4178836f154a 0x58c311864b0a52))) (q (q (w 0xf4004822f0062 0x1ac0af88590002 0x4401380010912 0x400480748023) (w 0x122c008c0210022 0x4600888e30002 0x4013c489106d 0xc444880368063)) (q (w 0x1134025403b8002 0x24246803f8116 0xb40088001007a 0x24bc04389348083) (w 0xf4004822f0c46 0x4407782e10002 0xec0208489005a 0x89428f403b8002))))) (q (q (q (q (w 0xacc05f80c501ca 0x3bc170806b021a 0x12e06e80008083 0x44020803b0041) (w 0xccc09d403b805a 0x2bc55f887a8107 0x241178623021a 0x4407782e1007a)) (q (w 0xb2043c001005a 0x21a020c0110082 0x1bac008828b03fa 0x8bc311864b0fda) (w 0xc7c000803d0012 0x104033831f0216 0x8bc311803b0032 0xb84000803d0012))) (q (q (w 0x66016801101de 0xee04180cd0101 0x1ec1388453047e 0x59c4488d5502a2) (w 0xf400081410062 0xb84035814f0082 0x64294802d01de 0x7bc01d40678022)) (q (w 0x8fc0b3827108a6 0x2401e807b007e 0x1ac0a780410002 0x14a401680ef05c2) (w 0x8a01dc0110032 0x1e840ef808b077e 0x53c0d580670076 0xb8401e800100d6)))) (q (q (q (w 0x14a4016801101de 0xe2011c0210032 0x8c4b1852b08b6 0x401e80090032) (w 0xb2c1d082108033 0x16ec0d580a30766 0xccc03d809503d6 0x1ac086815f04de)) (q (w 0x1e2011c0ef05c2 0x1a2a01cc0ef0cfe 0x6ac0d781d5149a 0x13c42b7849f0072) (w 0x1e943e889390b8a 0x2c7401984db0886 0x9c244892f1032 0x8d40af8165099e))) (q (q (w 0x1ac08688010046 0x440b180ef05c2 0xf401680010012 0x40af848d0032) (w 0x2562011c0210032 0x24011802780ea 0x1c41d940238002 0xb84035814f0356)) (q (w 0x64016801101de 0x2062008c0230a52 0x441b2848918c6 0x66000848d0002) (w 0x584246804b0061 0x192c3f687710032 0x6600086230c6e 0x440c8bb1106d)))))) (q (q (q (q (q (w 0x5740ac84890022 0xdc00c80010c6e 0x9a00cc0210002 0x6600c80010012) (w 0xb2c33681b7071d 0x8e0ea868d059a 0x264c33383170285 0x67415c80c901a2)) (q (w 0x1f8c478827906de 0x18dc32587ed0eba 0xb600080110c46 0x16ea018c3d91299) (w 0x11fc019c3e9085a 0x4294800907a2 0x56401cc05f01da 0x3b402f810d1002))) (q (q (w 0xf601880008077 0x42978529086e 0xf201fc0190022 0x14bc03282730176) (w 0x9ca020c0110002 0x49a025c0650176 0x14bc020803d007e 0x432481c90076)) (q (w 0xf201dc0190022 0x44000803d8a5e 0xf3c0198be2807f 0x2401c8041007e) (w 0x3212019c5290002 0x257201cc52900be 0x4297853100b2 0xf3c512403f8022)))) (q (q (q (w 0x22c01c803f0096 0x14a400080090066 0x6601d801901de 0x2534471818310b9) (w 0x6e00880010036 0x1d74383836f0919 0x24574864b0fda 0x23400080110c46)) (q (w 0x5f46538a8e8067 0x4c0028153033e 0x1cd4234803312de 0x2ba432587ed0dd6) (w 0x400886230012 0xb40b1883c800b 0x217c4b188e512b6 0x1d7400c801b000a))) (q (q (w 0x24574864b0fda 0x1caa002c0010c46 0x3b40f185bb0866 0x155a003c3cf000e) (w 0x2ec13983cf0a86 0x400480070096 0x140008009001e 0x12244458836800b)) (q (w 0x154441d40138002 0x45398013125a 0xc2009c7e3131e 0x58c00982650056) (w 0x14077801905ba 0x24117864b0fc2 0x2401380010c46 0xa411a40138002))))) (q (q (q (q (w 0x1416e801300da 0x1600c80010012 0x460008011007a 0x1c139804b0aad) (w 0x2400880bb079e 0x57c00080050a52 0x600089810032 0x152a002c4bf0a39)) (q (w 0x163c1194011864e 0x4625780108027 0x9ca00cc00105d9 0xbc13181710182) (w 0x194433181bf0672 0x62c2bc8c77002e 0x59a00bc0010666 0x3402d82270246))) (q (q (w 0x39c02781eb01ae 0x62c03d80e300d6 0x3600081850666 0x6e139806301ad) (w 0xe440c284bb0019 0xbd400c80170002 0x289404b8af4801b 0x4040278b5507d2)) (q (w 0x123c035801b03d6 0x62c2c082ad01c6 0xbd400680190002 0x192c0028b2e801b) (w 0x9ca002c35f0a5e 0x2ec47f808b000e 0x153c2c084f50f46 0x1449740078002)))) (q (q (q (w 0x2ba42ed848911be 0x3ea002c0071632 0xc940b08823010a 0x24dc2548969062a) (w 0x462a580111086 0x24dc47589790952 0xeb4003800512be 0x16000800d12d6)) (q (w 0x133c23f80e910b1 0x17c41e38761097e 0x24bc1af852f033e 0x1c00bc4891276) (w 0x89200ccae90916 0xc240d3847d0e7a 0x39c65f86150786 0x72a00dc0010946))) (q (q (w 0x1c7c029806102a2 0x268439786ed03a2 0x95c3b3876b1316 0x1340b088231836) (w 0x9e00d817b06be 0x72c22f80730dc5 0x114c0a883e9044a 0x153c2bc858100d2)) (q (w 0x133c36b40298002 0xa0438f805500ae 0x268439786ed03a2 0x1d9c3b58aef1316) (w 0xa44118c1b04ae 0x64c15282a30612 0x257c0cf801b02f6 0x44bc835f000e))))))) (q (q (q (q (q (q (w 0xeb4002801911d6 0x2e6c1f54005801a 0x41457783c304ae 0xa62a780cf0612) (w 0x95c6318a7f008d 0x5ec02980691046 0x15ec0738151077e 0x21941ae80290126)) (q (w 0x242c0854f00de 0x17fc11840298002 0x25f4555802b8ece 0xe5a016c32706ba) (w 0xae1938aab0056 0x41c4af819f0051 0x14004800b11d6 0x160008391001a))) (q (q (w 0x9cc11280ed08f9 0x128c65f86150786 0xa60008581055a 0x257a00cc0090031) (w 0x12a44bc80070022 0xf0c1844011926e 0x153c07383df0126 0x4e4371402f8002)) (q (w 0x13f468f8615026a 0x64c1848093021a 0xb442180c7005e 0x257c4328645033e) (w 0x153c2c08cb500de 0x4400089370c4a 0x25e41a480268023 0x2c003895f033e)))) (q (q (q (w 0xa1c11240278002 0x1a4229831107d2 0x50426781671a66 0x1b5a016c0010722) (w 0x744140805500ae 0x2bbc4c5872f056e 0x306c12b87670ed6 0xb4432815d1046)) (q (w 0xd7c4af819f004e 0x1c0bd81930c82 0x25ac005801b12f2 0x42a785810022) (w 0x1400c83ad11d6 0x5a002c21f001a 0x2ba40068009001e 0x122c4c080050012))) (q (q (w 0x462968012800f 0x1a4432f800f12be 0x1f427b401392e2 0xf3c6028342802f) (w 0x664af82c70156 0x2dd400b802b1085 0x1dbc4c787d30f56 0xd7463887690eda)) (q (w 0x5e0cf864504b2 0x2194270846109c9 0x25e400c8509002e 0x1b4431284a90026) (w 0x24dc1c883ad12d6 0x4e000897111d6 0x440cf852d14ed 0x1a44007895f0b1e))))) (q (q (q (q (w 0x108c287400f92e2 0xec4300801f0a22 0x262c521872f056e 0x1d9c3b580d501a2) (w 0xd746388bed1732 0x14b40cf864504b2 0x1d9c3e881ac8023 0x3a40ac80351086)) (q (w 0x14b4008886509c2 0x3c4bc80190cd2 0x341d680130cea 0x25c44a388eb12d2) (w 0xda002c005000e 0x1e000800500fe 0x14003807f1205 0x2f6c24380058002))) (q (q (w 0x40bc4005800a 0x42c04005800a 0x360008282800f 0x173a007c0010321) (w 0x42eb40118002 0x5e00081be8027 0x167a00cc0010dc9 0x441a401b8002)) (q (w 0x9e0008856803f 0xb62015c00109c5 0x400a402d8002 0xbe00082d6802b) (w 0x62a018c001018d 0x403f40338002 0xde00081da806b 0xab201cc00103e9)))) (q (q (q (w 0x41ed403b8002 0xfe00080e0807b 0x1da005c0010015 0x1401040018002) (w 0x10601a88f4800b 0x2552021c043126d 0x8200ec959003a 0xec13940478912)) (q (w 0xb8401980070036 0x84c0f0403b800a 0xec02e81b10592 0xf41708033001a) (w 0x10fc2dd4033800a 0x4400781df0046 0xe41398221002e 0xbc00f82bf007e))) (q (q (w 0xe4400680070036 0x26b4005800508d2 0x92005c939126a 0x6c15f800106a6) (w 0x14b412c800508d2 0x2c02180238066 0x32bc0028015125e 0x1024560400b800a)) (q (w 0x34003802f0002 0x19d458c8009045e 0x24bc019852f0016 0x32bc49b8005002a) (w 0x77c0b3400b800a 0x9cc110800f00b6 0x7c01f80390052 0x34003801b005e)))))) (q (q (q (q (w 0x4200fc54f000a 0x2a00bc017001e 0x1fdc00f4025808e 0x25dc1c880050036) (w 0x200fc02512e2 0x1fb43b8839b06a6 0x8bc31085310c96 0x2c00280150053)) (q (w 0xee348803304b2 0x5401d802312bd 0xa2011c01f000a 0x2c00280150012) (w 0x26019801f04b2 0xbc01c8017006d 0x8c4bc8005000e 0x210a004c00912ee))) (q (q (w 0xb41a980311882 0x6c01787f70002 0x2c3128391000e 0x5e00280250012) (w 0x59c04c844b0005 0x1140088213043a 0xc40078a9d0092 0x4c110802704e6)) (q (w 0x401f802b006e 0x1c00d802f0fee 0x25e40028391001a 0x944b88025002e) (w 0x15d410a8a008007 0x263c1158b75071a 0xe643b387691486 0x80c4218197064e)))) (q (q (w 0xdc00c802706a6 0x6c01787f70002 0x2c312801d0952 0x16e400b8979123e) (w 0xc296800904b2 0x1400a802512be 0x60028caf0066 0xbd4241898100a1)) (q (w 0x60008021000a 0x122447c40038082 0xc00080351206 0x5195e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h76 h80 h100 h106 h112 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613037 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),(R Z3996 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R Z2222 u123 123),Z3198⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4075,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1470,(R u114 Z2590 114),Z3415⟩,⟨(R Z906 u50 50),Z1592,Z2794,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2949 57)⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1316,Z2330,Z3239⟩,⟨⟨Z657,Z4098,Z657,Z657⟩,Z1513,(R Z2642 u123 123),Z3493⟩,⟨Z946,(R u80 Z1642 80),Z2837,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3957,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2026,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z488 76),Z4035,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1372,Z2385,Z3297⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,Z1539,Z2678,Z3525⟩,⟨Z984,(R u100 Z1751 100),Z2871,Z3800⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3975,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1213,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z541 76),Z4055,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u76 Z1428 76),Z2427,Z3327⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4152,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,Z1561,(R u37 (R u21 Z2710 21) 37),Z3591⟩,⟨Z1036,(R u100 Z1854 100),Z2906,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1079 21),(R u37 Z1915 37),(R u121 Z2932 121)⟩,⟨⟨(R Z323 u5 5),(R Z4000 u112 112),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1274 121),(R u44 Z2235 44),Z3207⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4081 u106 106),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,(R u85 Z1488 85),Z2594,Z3446⟩,⟨Z923,Z1598,Z2799,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),Z1983,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1336,Z2341,Z3247⟩,⟨⟨(R Z670 u69 69),Z4102,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2647,Z3505⟩,⟨Z959,Z1654,Z2841,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u100 Z2044 100),Z3052⟩,⟨⟨(R u76 Z499 76),Z4040,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1389 u123 123),Z2389,Z3305⟩,⟨⟨Z741,Z4131,Z741,Z741⟩,Z1545,Z2682,Z3564⟩,⟨Z989,(R Z1787 u36 36),(R Z2883 u64 64),Z3818⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3980,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1220,Z2170,(R u121 Z3132 121)⟩,⟨⟨(R u76 Z545 76),Z4061,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u76 Z1432 76),(R Z2433 u112 112),Z3337⟩,⟨⟨Z830,Z4156,Z830,Z830⟩,Z1566,(R u101 (R u85 Z2742 85) 101),Z3615⟩,⟨Z1040,(R (R u100 Z1869 100) u108 108),Z2910,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨(R Z377 u16 16),Z4008,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1288,Z2299,Z3211⟩,⟨⟨Z619,(R Z4085 u112 112),Z619,Z619⟩,Z1500,Z2618,Z3456⟩,⟨(R u114 Z927 114),Z1606,Z2812,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z465,(R Z4025 u112 112),Z465,Z465⟩,Z1340,Z2346,(R Z3259 u123 123)⟩,⟨⟨Z690,(R Z4118 u106 106),Z690,Z690⟩,Z1525,Z2665,Z3512⟩,⟨Z970,(R u37 (R u1 Z1678 1) 37),Z2853,Z3784⟩⟩,⟨⟨⟨Z139,Z3965,Z139,Z139⟩,Z1191,Z2053,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,(R Z1393 u123 123),Z2401,(R Z3316 u112 112)⟩,⟨⟨(R Z748 u16 16),(R Z4136 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1551,(R u114 Z2686 114),Z3570⟩,⟨(R Z1010 u28 28),(R u100 Z1800 100),Z2888,Z3826⟩⟩,⟨⟨⟨Z262,Z3984,Z262,Z262⟩,Z1227,Z2196,(R u121 Z3144 121)⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,(R u76 Z1437 76),(R (R Z2459 u16 16) u64 64),Z3352⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4162,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1573,Z2767,Z3619⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u57 Z2916 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3907 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,(R Z1311 u28 28),(R u101 Z2317 101),(R Z3234 u64 64)⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,Z1507,Z2630,Z3467⟩,⟨Z941,(R (R Z1630 u16 16) u64 64),Z2823,Z3726⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1157 85),Z2011,(R u57 Z3001 57)⟩,⟨⟨Z479,Z4031,Z479,Z479⟩,(R Z1364 u28 28),(R (R Z2377 u106 106) u112 112),Z3291⟩,⟨⟨(R u80 Z700 80),(R Z4122 u106 106),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1533,(R u114 Z2674 114),Z3519⟩,⟨Z980,(R u101 (R u65 Z1704 65) 101),Z2859,Z3792⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3970 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1200,(R u57 Z2067 57),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,Z1424,Z2421,Z3321⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4140 u112 112),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1557,(R u100 Z2690 100),Z3577⟩,⟨(R Z1014 u28 28),Z1811,Z2895,Z3832⟩⟩,⟨⟨⟨Z289,Z3988,Z289,Z289⟩,(R u57 Z1239 57),(R (R Z2217 u108 108) u123 123),(R Z3181 u64 64)⟩,⟨⟨Z556,(R Z4070 u112 112),Z556,Z556⟩,Z1442,(R u114 Z2586 114),Z3395⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4166,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1586,(R u114 Z2790 114),Z3645⟩,⟨(R u85 Z1064 85),(R u101 Z1895 101),(R u57 Z2922 57),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨Z308,Z3997,Z308,Z308⟩,(R u121 Z1265 121),(R u44 Z2224 44),Z3199⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4076,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,(R u85 Z1475 85),(R u114 Z2591 114),Z3424⟩,⟨Z920,Z1595,Z2795,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u37 Z1970 37),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1325,Z2335,Z3240⟩,⟨⟨Z660,Z4099,Z660,Z660⟩,Z1514,(R Z2644 u123 123),Z3495⟩,⟨Z954,(R u80 Z1646 80),Z2838,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),Z2031,(R u57 Z3013 57)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,Z1375,Z2386,Z3299⟩,⟨⟨Z735,Z4128,Z735,Z735⟩,Z1541,(R u100 Z2679 100),Z3540⟩,⟨Z985,(R u114 (R u100 Z1754 100) 114),Z2875,Z3810⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3977,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1215,(R Z2112 u106 106),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z542 76),(R Z4056 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1429,Z2428,Z3328⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4153,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,Z1562,(R u37 (R u21 Z2716 21) 37),Z3602⟩,⟨Z1037,(R (R u100 Z1865 100) u108 108),Z2907,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨(R Z349 u69 69),Z4003,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3208⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4082 u106 106),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,(R u85 Z1490 85),Z2601,Z3449⟩,⟨(R u114 Z924 114),Z1599,Z2803,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3941,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2342,Z3252⟩,⟨⟨Z671,(R Z4114 u106 106),Z671,Z671⟩,Z1518,Z2652,Z3508⟩,⟨Z967,(R u37 (R u1 Z1666 1) 37),Z2849,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2047,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z502,(R Z4041 u112 112),Z502,Z502⟩,(R Z1390 u123 123),Z2390,Z3308⟩,⟨⟨Z742,Z4132,Z742,Z742⟩,Z1546,(R u100 Z2683 100),Z3566⟩,⟨Z990,(R u100 Z1796 100),(R Z2884 u64 64),Z3820⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3981,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1221,(R u44 Z2175 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z546 76),Z4062,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1433,(R u44 Z2436 44),Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4157,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1570,(R u101 (R u85 Z2745 85) 101),Z3616⟩,⟨Z1041,(R (R u100 Z1870 100) u108 108),Z2911,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨(R Z378 u16 16),Z4009,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1296,(R u101 Z2304 101),Z3231⟩,⟨⟨Z621,(R Z4086 u112 112),Z621,Z621⟩,Z1501,Z2619,Z3458⟩,⟨(R u114 Z929 114),(R (R Z1627 u16 16) u28 28),Z2813,Z3719⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,(R u21 Z1145 21),(R u101 Z1998 101),(R u121 Z2979 121)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1341,Z2348,(R Z3260 u123 123)⟩,⟨⟨(R Z694 u16 16),(R Z4119 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1527,(R (R Z2668 u36 36) u50 50),Z3514⟩,⟨Z971,(R u101 (R u65 Z1692 65) 101),Z2855,Z3786⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z1193,(R u100 Z2056 100),(R Z3100 u123 123)⟩,⟨⟨Z528,Z4047,Z528,Z528⟩,Z1421,Z2402,Z3317⟩,⟨⟨(R Z749 u16 16),(R Z4137 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1553,(R u114 (R u100 Z2687 100) 114),Z3572⟩,⟨(R Z1011 u28 28),(R u100 Z1801 100),Z2889,Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3985,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1229,Z2207,(R u121 Z3150 121)⟩,⟨⟨Z551,Z4066,Z551,Z551⟩,Z1438,Z2488,Z3375⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4163,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1580,Z2768,Z3620⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),(R u57 Z2918 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),Z1957,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,(R Z1312 u28 28),(R u101 Z2320 101),(R Z3235 u64 64)⟩,⟨⟨Z650,Z4095,Z650,Z650⟩,Z1510,Z2636,Z3488⟩,⟨Z943,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2824,Z3727⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3952 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1159 85),Z2019,(R u57 Z3003 57)⟩,⟨⟨(R Z480 u12 12),Z4032,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1365 u28 28),(R (R Z2378 u106 106) u112 112),Z3292⟩,⟨⟨(R u80 Z710 80),(R Z4123 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,Z1536,(R u114 Z2675 114),Z3521⟩,⟨Z981,Z1712,Z2860,Z3793⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3971,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1201,(R u57 Z2070 57),(R Z3104 u108 108)⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,Z1425,Z2424,Z3322⟩,⟨⟨(R u80 Z805 80),Z4148,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1558,Z2691,Z3578⟩,⟨(R Z1015 u28 28),Z1817,Z2899,Z3833⟩⟩,⟨⟨⟨Z291,Z3990,Z291,Z291⟩,(R u57 Z1242 57),(R (R Z2219 u108 108) u123 123),(R Z3182 u64 64)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,(R u21 Z1449 21),(R u114 Z2587 114),Z3397⟩,⟨⟨Z883,Z4167,Z883,Z883⟩,Z1588,(R u114 Z2791 114),Z3651⟩,⟨(R u85 Z1065 85),(R u101 Z1898 101),(R u57 Z2923 57),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u57 Z2929 57)⟩,⟨⟨Z309,Z3998,Z309,Z309⟩,(R u121 Z1268 121),(R u44 Z2226 44),Z3205⟩,⟨⟨(R u76 Z599 76),Z4077,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u85 Z1478 85),(R u114 Z2592 114),Z3427⟩,⟨Z921,Z1596,(R u114 Z2796 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z441 65),Z4018,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1328,Z2339,Z3245⟩,⟨⟨(R Z666 u69 69),Z4100,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1515,(R Z2645 u123 123),Z3500⟩,⟨Z956,(R u80 Z1648 80),Z2839,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R Z2034 u36 36),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z496 76),Z4037,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1381,Z2387,Z3301⟩,⟨⟨Z736,Z4129,Z736,Z736⟩,Z1543,Z2680,Z3546⟩,⟨Z986,(R u114 Z1757 114),(R Z2880 u64 64),Z3816⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3978,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1217,(R u44 Z2130 44),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z543 76),Z4058,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u76 Z1430 76),(R Z2431 u112 112),Z3331⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4154,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1563,(R u37 (R u21 Z2720 21) 37),Z3613⟩,⟨Z1038,(R (R u100 Z1866 100) u108 108),Z2908,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨(R Z350 u69 69),Z4004,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u121 Z1280 121),Z2276,Z3209⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4083,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u85 Z1493 85),Z2615,Z3452⟩,⟨(R u114 Z925 114),Z1600,Z2806,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),(R u101 Z1986 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z455,(R Z4023 u106 106),Z455,Z455⟩,Z1338,Z2344,Z3257⟩,⟨⟨Z677,(R (R Z4115 u106 106) u112 112),Z677,Z677⟩,Z1519,Z2654,Z3509⟩,⟨Z968,(R u37 (R u1 Z1672 1) 37),Z2850,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1189,(R u100 Z2049 100),Z3091⟩,⟨⟨(R Z510 u106 106),Z4043,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1391 u123 123),Z2391,(R Z3314 u112 112)⟩,⟨⟨Z743,(R Z4134 u112 112),Z743,Z743⟩,Z1547,(R u114 Z2684 114),Z3568⟩,⟨Z992,(R u100 Z1797 100),(R Z2885 u64 64),Z3821⟩⟩,⟨⟨⟨Z258,Z3982,Z258,Z258⟩,Z1223,(R u44 Z2177 44),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4063,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u76 Z1434 76),Z2437,Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1571,(R u101 (R u85 Z2746 85) 101),Z3617⟩,⟨(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2914 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨(R Z379 u16 16),Z4010,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1309 u28 28),(R u101 Z2311 101),(R Z3232 u64 64)⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,Z1504,Z2620,Z3460⟩,⟨Z930,(R (R Z1628 u28 28) u64 64),Z2814,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1154,(R u101 Z1999 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,(R Z1362 u28 28),Z2365,(R Z3262 u123 123)⟩,⟨⟨(R Z695 u16 16),(R Z4120 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1530,(R Z2672 u36 36),Z3515⟩,⟨Z972,(R u101 (R u65 Z1698 65) 101),Z2856,Z3787⟩⟩,⟨⟨⟨Z147,Z3967,Z147,Z147⟩,Z1197,(R Z2061 u112 112),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,Z1422,Z2405,Z3318⟩,⟨⟨Z770,(R Z4138 u112 112),Z770,Z770⟩,Z1554,(R u114 Z2688 114),Z3574⟩,⟨Z1012,Z1808,Z2892,Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3986,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1232,Z2209,Z3158⟩,⟨⟨Z554,(R Z4068 u106 106),Z554,Z554⟩,(R u76 Z1439 76),(R u121 (R u114 Z2516 114) 121),Z3378⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4164,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1583,(R Z2776 u50 50),Z3632⟩,⟨(R u85 Z1061 85),(R u101 Z1892 101),(R u57 Z2919 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3909 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u37 Z1960 37),Z2946⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1313,Z2325,(R Z3236 u64 64)⟩,⟨⟨Z651,Z4096,Z651,Z651⟩,Z1511,Z2639,Z3489⟩,⟨Z944,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2826,Z3729⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2020,(R u57 Z3010 57)⟩,⟨⟨(R Z481 u12 12),Z4033,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1366 u28 28),(R (R Z2381 u106 106) u112 112),Z3294⟩,⟨⟨(R u80 Z711 80),(R Z4124 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,Z1537,(R u114 (R u100 Z2676 100) 114),Z3522⟩,⟨Z982,(R (R Z1735 u36 36) u50 50),Z2863,Z3797⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3972 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1202,(R u121 Z2102 121),Z3105⟩,⟨⟨(R Z534 u12 12),Z4052,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u76 Z1426 76),Z2425,Z3323⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4150,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1559,(R u100 Z2692 100),Z3579⟩,⟨Z1023,(R u100 Z1845 100),Z2901,Z3835⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,(R u57 Z1245 57),(R (R Z2220 u108 108) u123 123),(R Z3184 u64 64)⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,(R u21 Z1452 21),(R u114 Z2588 114),Z3399⟩,⟨Z894,Z1589,(R u114 Z2792 114),Z3661⟩,⟨(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨⟨Z320,(R Z3999 u112 112),Z320,Z320⟩,(R u121 Z1271 121),(R u44 Z2229 44),Z3206⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4078,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u85 Z1482 85),(R u114 Z2593 114),Z3441⟩,⟨(R u114 Z922 114),Z1597,(R u114 Z2797 114),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1335,Z2340,Z3246⟩,⟨⟨(R Z668 u69 69),Z4101,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1516,(R Z2646 u123 123),Z3501⟩,⟨Z957,(R u80 Z1652 80),Z2840,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u100 Z2043 100),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z497 76),(R Z4039 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1384,Z2388,Z3303⟩,⟨⟨Z737,Z4130,Z737,Z737⟩,Z1544,(R u100 Z2681 100),Z3563⟩,⟨Z988,Z1765,(R Z2881 u64 64),Z3817⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3979,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1219,Z2142,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z544 76),Z4059,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1431,(R Z2432 u112 112),Z3333⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4155,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,Z1565,(R u101 (R u85 Z2736 85) 101),Z3614⟩,⟨Z1039,(R (R u100 Z1868 100) u108 108),Z2909,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4006,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1282,(R u37 Z2278 37),Z3210⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,Z1496,Z2616,Z3454⟩,⟨Z926,Z1603,Z2811,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z2976 121)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,Z1339,Z2345,(R Z3258 u123 123)⟩,⟨⟨Z678,(R Z4117 u106 106),Z678,Z678⟩,Z1520,Z2656,Z3510⟩,⟨Z969,(R u37 (R u1 Z1677 1) 37),Z2852,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R u100 Z2050 100),Z3096⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R Z1392 u123 123),Z2392,(R Z3315 u112 112)⟩,⟨⟨(R Z747 u16 16),(R Z4135 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1550,(R u114 (R u100 Z2685 100) 114),Z3569⟩,⟨Z993,(R u100 Z1799 100),Z2887,Z3823⟩⟩,⟨⟨⟨Z261,Z3983,Z261,Z261⟩,Z1226,(R u44 Z2179 44),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z548 76),Z4064,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u76 Z1436 76),(R u44 Z2446 44),Z3351⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4160,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1572,Z2753,Z3618⟩,⟨(R u21 Z1045 21),(R u101 Z1889 101),(R u57 Z2915 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R u80 Z399 80),Z4011,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1310 u28 28),(R u101 Z2313 101),(R Z3233 u64 64)⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1506,Z2627,Z3465⟩,⟨Z936,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2815,Z3725⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3950 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z3000 57)⟩,⟨⟨Z478,Z4030,Z478,Z478⟩,(R Z1363 u28 28),Z2375,(R Z3263 u123 123)⟩,⟨⟨(R Z697 u16 16),(R Z4121 u106 106),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1532,(R (R Z2673 u36 36) u50 50),Z3517⟩,⟨Z979,(R u101 (R u65 Z1703 65) 101),Z2858,Z3789⟩⟩,⟨⟨⟨Z153,Z3968,Z153,Z153⟩,Z1199,Z2064,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z530,Z4049,Z530,Z530⟩,(R u76 Z1423 76),Z2420,Z3319⟩,⟨⟨Z776,(R Z4139 u112 112),Z776,Z776⟩,Z1556,(R u114 (R u100 Z2689 100) 114),Z3575⟩,⟨(R Z1013 u28 28),Z1809,Z2893,Z3831⟩⟩,⟨⟨⟨Z288,Z3987,Z288,Z288⟩,Z1235,Z2211,(R Z3180 u64 64)⟩,⟨⟨Z555,Z4069,Z555,Z555⟩,(R u76 Z1440 76),(R u114 Z2583 114),Z3385⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4165,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1584,(R Z2778 u50 50),Z3644⟩,⟨(R u85 Z1062 85),(R u101 Z1894 101),(R u57 Z2921 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3911,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u57 Z2947 57)⟩,⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1314 u28 28),Z2329,Z3237⟩,⟨⟨Z654,Z4097,Z654,Z654⟩,Z1512,(R Z2641 u123 123),Z3491⟩,⟨Z945,(R u80 Z1635 80),Z2829,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2025,(R u57 Z3011 57)⟩,⟨⟨(R u76 Z486 76),Z4034,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1370,Z2382,Z3295⟩,⟨⟨Z722,Z4126,Z722,Z722⟩,Z1538,(R u114 Z2677 114),Z3524⟩,⟨Z983,(R u114 (R u100 Z1750 100) 114),Z2869,Z3799⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3974,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1205,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z539 76),(R Z4054 u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1427,Z2426,Z3325⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4151,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1560,(R u100 Z2693 100),Z3589⟩,⟨Z1029,(R u100 Z1848 100),Z2905,Z3854⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3995 u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1248 57),(R (R Z2221 u108 108) u123 123),Z3197⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4074,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u21 Z1461 21),(R u114 Z2589 114),Z3412⟩,⟨Z897,Z1591,Z2793,Z3663⟩,⟨(R u85 Z1069 85),Z1905,(R u57 Z2925 57),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
