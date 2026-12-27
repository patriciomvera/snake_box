import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2534202 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 7449600047) (lf 1008921229322190992) (lf 7986667575)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 11363716799950764670996) (lf 139103322218653) (lf 1157564759124213952)) (node (lf 999903581619609742) (lf 9298010295745849426076) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 127004935774343) (lf 13758931077) (lf 132507191861423) (lf 138548129792016))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 35737416605737) (lf 120960373522580) (lf 16980598971)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 135252682399910) (lf 69825364353055) (lf 3178773)) (node (lf 15100813471) (lf 69823216672799) (lf 7047274569) (lf 3539303)) (node (lf 97318121824393) (lf 1794253) (lf 141303419363565) (lf 15771861020))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 106114751766697) (lf 794697) (lf 1153060608667254972)) (node (node (lf 1310868) (lf 16913358972) (lf 1310868) (lf 1310868)) (lf 33539064504349) (lf 9371954918371161129118) (lf 3195179)) (node (lf 417827) (lf 140200551833775) (lf 1941739) (lf 3424633)) (node (lf 1532077) (lf 15906480325) (lf 958515) (lf 10604077086))) (node (node (node (lf 87420906365063) (lf 138551351017536) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 51129505521685) (lf 103916399665309) (lf 1859683) (lf 3473719)) (node (lf 12148056197) (lf 141300197728417) (lf 16980484269) (lf 3473791)) (node (lf 12685025453) (lf 16040845519) (lf 1859763) (lf 589859)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1761491) (lf 16577781975)) (node (node (lf 1220629) (lf 15033172040) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 139103053652125) (lf 3195139)) (node (lf 35736342749213) (lf 69823350956091) (lf 128108608413863) (lf 3359063)) (node (lf 6715398561535624495238) (lf 98531217785703672605851654) (lf 140203773255855) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 6376054807) (lf 9372081034554964132026)) (node (node (lf 12147990677) (lf 15772418144) (lf 12147990677) (lf 12147990677)) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3522847)) (node (lf 12953329821) (lf 106115691405471) (lf 7584161833) (lf 3211631)) (node (lf 792726454291169416) (lf 1925327) (lf 141303419347121) (lf 10603487262))) (node (node (node (lf 9731907719) (lf 131953610063926) (lf 9731907719) (lf 9731907719)) (lf 132504104607917) (lf 6241869907) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 139654083887216) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 6510321697) (lf 3326251)) (node (lf 1466531) (lf 9371810785588751483038) (lf 1941613) (lf 3539321)) (node (lf 1925295) (lf 5436465223) (lf 1007667) (lf 139648580960286))) (node (node (node (lf 113810124955783) (lf 14362001475) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 68725718491165) (lf 141304359002353)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 15637979301) (lf 3277117)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 62129856897071) (lf 9663963152)) (node (lf 15906218149) (lf 53331750395921) (lf 958517) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 12819226767) (lf 14430134419) (lf 2056315)) (node (node (lf 10537312403) (lf 16107044936) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503578662) (lf 69825498701903) (lf 3293443)) (node (lf 35736342732817) (lf 35738356146207) (lf 8781695141208057757862) (lf 3318163)) (node (lf 1384489) (lf 127008023044231) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 91880723694654925561987088) (lf 135804653068487) (lf 14020088513050675216444)) (node (node (lf 30238650327047) (lf 15435915366) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 140202833862863) (lf 3211559)) (node (lf 12953329809) (lf 140200686117047) (lf 132506789404841) (lf 3441009)) (node (lf 1044931881915957384) (lf 1679437) (lf 9445818464107210014928) (lf 100066161770526))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (lf 132504104607889) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 120409073901723) (lf 33538661785629) (lf 123709890896033) (lf 3375413)) (node (lf 29139809902597) (lf 1441187619047702560) (lf 13429788191944845393964) (lf 3391869)) (node (lf 1417261) (lf 7449862223) (lf 2056439) (lf 12080930868))) (node (node (node (lf 82209907429036952849055752) (lf 15435874371) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550824083) (lf 123709890977949) (lf 141304358904001)) (node (lf 52229017165851) (lf 139101174472861) (lf 127558517031076) (lf 3440961)) (node (lf 56628540203047) (lf 581699) (lf 69826438291503) (lf 9664225296)) (node (lf 1433647) (lf 62128917192721) (lf 974951) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622121) (lf 14832672917) (lf 8523833435)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 104465887019174) (lf 69825364451359) (lf 3547567)) (node (lf 88521357631633) (lf 69823216705591) (lf 1908841) (lf 3309923)) (node (lf 10920940888539839889416) (lf 4899528713) (lf 13577312605488510992464) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 135254360342726) (lf 1153060609606910172)) (node (node (lf 10256777031044682629126) (lf 139653412798566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3424553)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 893035) (lf 3391859)) (node (lf 483373) (lf 14027432133) (lf 9445818464106941382832) (lf 10603790366))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497320592) (lf 16846119067) (lf 140204578824383)) (node (lf 981886983818403986) (lf 95509714830349899919622172) (lf 1153045214564941984) (lf 3522869)) (node (lf 11611218085) (lf 106115691421873) (lf 139104396091597) (lf 3359103)) (node (lf 4094009381) (lf 14027448463) (lf 2056419) (lf 12886237248))) (node (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764785700) (lf 16980386013) (lf 141304224555201)) (node (lf 122608365609119) (lf 139100905906333) (lf 61029942616103) (lf 3342663)) (node (lf 100617059377319) (lf 1630403) (lf 132507192058063) (lf 123154966773776)) (node (lf 4228243495) (lf 132506252353741) (lf 8523800663) (lf 16107462768))))) (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 91277957943850287122137102) (lf 1080978823360118928) (lf 17114783975)) (node (node (lf 14161191059) (lf 17046683715) (lf 14161191059) (lf 14161191059)) (lf 103366241173668) (lf 16980353229) (lf 1157564758318907584)) (node (lf 999903581552459918) (lf 1564735) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 127005875364007) (lf 1613957) (lf 140203773452495) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 26941055115281) (lf 14765555860) (lf 17114816731)) (node (node (lf 1220741) (lf 139652339056726) (lf 1220741) (lf 1220741)) (lf 1107989974220161190) (lf 105784551419033653416149022) (lf 3293461)) (node (lf 123705863954577) (lf 69823216607263) (lf 7047274537) (lf 3178861)) (node (lf 97318121808009) (lf 1925325) (lf 132507192107217) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 189122443133000) (lf 2089087)) (node (node (lf 1212552) (lf 17046683755) (lf 1212552) (lf 1212552)) (lf 68723570860085) (lf 9371950412022486253726) (lf 3244331)) (node (lf 811043) (lf 140200551833759) (lf 1958123) (lf 3449251)) (node (lf 1925293) (lf 13758931085) (lf 1007735) (lf 15771877406))) (node (node (node (lf 96216999387271) (lf 139650862661696) (lf 96216999387271) (lf 96216999387271)) (lf 3959873587) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 51129237020685) (lf 139100906021045) (lf 13060772241828601151522) (lf 3522871)) (node (lf 6641602578041397330052) (lf 141300197630113) (lf 9298240007368015970476) (lf 3539327)) (node (lf 15906250925) (lf 16040714383) (lf 1728691) (lf 1335368)))) (node (node (node (node (lf 1335429) (lf 11274879016) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 1794259) (lf 16577781943)) (node (node (lf 29139004465171) (lf 15435874376) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 9298167940976811278492) (lf 3227907)) (node (lf 53328528793629) (lf 35738356211759) (lf 131407143297191) (lf 3211609)) (node (lf 8486322024707362447522) (lf 127008023109831) (lf 8855513644349823500462) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 52232641470487) (lf 2072701)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 12819341499) (lf 123710025162959) (lf 3178789)) (node (lf 15100813469) (lf 140200686117051) (lf 7047028777) (lf 3285391)) (node (lf 1044931881915957412) (lf 1794243) (lf 132507057660081) (lf 10940039198))) (node (node (node (lf 92918464454791) (lf 138550679928886) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 8255168603) (lf 14093884496544902529118)) (node (node (lf 50029859676187) (lf 139654889193596) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 12986944728738600452128) (lf 3457327)) (node (lf 1859747) (lf 9371806279240076607646) (lf 68727060930637) (lf 3187075)) (node (lf 1532067) (lf 6376005711) (lf 811059) (lf 11274616867))) (node (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 12839366271999406604316) (lf 141304359002337)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 15906414757) (lf 3277119)) (node (lf 30239321546759) (lf 1153027620231053472) (lf 69826572574799) (lf 10939924496)) (node (lf 12684992653) (lf 62128917192777) (lf 8389566517) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 14698569875) (lf 8523849851)) (node (node (lf 12147925139) (lf 16912449608) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578646) (lf 69825498701855) (lf 3326211)) (node (lf 53330676293661) (lf 69823350956079) (lf 9076843046387410583718) (lf 3490145)) (node (lf 26940786663461) (lf 963883583311200390) (lf 62129856946281) (lf 10469531676))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 91882494582086001678942224) (lf 1108007568553951430) (lf 14020088513050138345532)) (node (node (lf 47830836371463) (lf 15772467302) (lf 47830836371463) (lf 47830836371463)) (lf 16845889723) (lf 123710025097375) (lf 3227943)) (node (lf 15100813457) (lf 106115691307167) (lf 16175145129) (lf 3457393)) (node (lf 1044931881915941000) (lf 6241787981) (lf 9445818464107210014896) (lf 105563719991326))) (node (node (node (lf 11342585993) (lf 12885491776) (lf 11342585993) (lf 11342585993)) (lf 7084346957107568115856) (lf 16846151899) (lf 14093884494345342271550)) (node (lf 837756402579759250) (lf 68723570810925) (lf 141302345474209) (lf 3391797)) (node (lf 10773096719422698307588) (lf 11806208975238779502624) (lf 16980517101) (lf 3416479)) (node (lf 3288703013) (lf 14027448519) (lf 2023651) (lf 12214255651))) (node (node (node (lf 114908697059465) (lf 15436636262) (lf 114908697059465) (lf 114908697059465)) (lf 6863008549520194945170) (lf 16980353243) (lf 141304358772929)) (node (lf 52231030431767) (lf 103915996946589) (lf 129757540286628) (lf 3473729)) (node (lf 56628540137479) (lf 680003) (lf 110620845065368920025317422) (lf 13087408144)) (node (lf 3288719399) (lf 132506252353743) (lf 974935) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 26941189333009) (lf 14765670596) (lf 8523833403)) (node (node (lf 10537312389) (lf 14362173526) (lf 10537312389) (lf 10537312389)) (lf 1107989974220161190) (lf 69825364418639) (lf 3383707)) (node (lf 123705863954589) (lf 69823216705567) (lf 7584161895) (lf 3359079)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 135254830145734) (lf 1153060609606910140)) (node (node (lf 10805747849) (lf 16107044971) (lf 10805747849) (lf 10805747849)) (lf 1548349) (lf 140202699579599) (lf 3457321)) (node (lf 1335331) (lf 140200551866551) (lf 909419) (lf 3252619)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 9445818463007429755056) (lf 117658348077086))) (node (node (node (lf 918828892453707908) (lf 12885778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 981886983952621714) (lf 106115557187765) (lf 9445746397716005126304) (lf 3359031)) (node (lf 12148088997) (lf 106115691323553) (lf 139104396091565) (lf 3383707)) (node (lf 7315234853) (lf 14966972615) (lf 2056403) (lf 1597475))) (node (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 11363716799950764785684) (lf 15101304989) (lf 141303419248833)) (node (lf 855771900802187406) (lf 7084401006900703232156) (lf 61029808365607) (lf 3162443)) (node (lf 127005338443943) (lf 1728707) (lf 132507192058031) (lf 126453501706256)) (node (lf 3154436111) (lf 123709085556881) (lf 8523800631) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 1728595) (lf 17114783959)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 103366241173652) (lf 14832738461) (lf 3162371)) (node (lf 1318945) (lf 35738356244535) (lf 135805726957799) (lf 3227987)) (node (lf 127005338427527) (lf 1630279) (lf 140203773452463) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 12080185396) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 1761367) (lf 17114816699)) (node (node (lf 1482901) (lf 126458870415456) (lf 1482901) (lf 1482901)) (lf 1531963) (lf 123710025195735) (lf 3227927)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 57731273269289) (lf 3260781)) (node (lf 128104984289445) (lf 1695939) (lf 132507192107185) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 1794139) (lf 69827243663455)) (node (node (lf 1310856) (lf 17047576702) (lf 1310856) (lf 1310856)) (lf 35738221977645) (lf 1843297) (lf 3260715)) (node (lf 1351843) (lf 7084410014100092207262) (lf 1925347) (lf 3473785)) (node (lf 1433763) (lf 15906480269) (lf 974899) (lf 131951999451166))) (node (node (node (lf 96217938927759) (lf 589891) (lf 96217938927759) (lf 96217938927759)) (lf 3691405331) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 88521223397525) (lf 139100906021021) (lf 1892579) (lf 3391803)) (node (lf 1368103) (lf 1153027620231151792) (lf 1957999) (lf 85771570872336)) (node (lf 12684992677) (lf 1712209) (lf 1126035161941164210) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 1728659) (lf 16577650871)) (node (node (lf 29139004465157) (lf 876616) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 1826911) (lf 3252619)) (node (lf 35736342749201) (lf 35738356211743) (lf 9076870068535266394310) (lf 3178845)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 9372026984762365821102) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 52232641372183) (lf 14020088513050675347548)) (node (node (lf 30238650327059) (lf 138553498501216) (lf 30238650327059) (lf 30238650327059)) (lf 12685107355) (lf 140202833862871) (lf 3227941)) (node (lf 123705863938193) (lf 106115691372719) (lf 16175145191) (lf 3342703)) (node (lf 8560081976655523119240) (lf 1925339) (lf 141303419314353) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 139650191573046) (lf 11342520455) (lf 11342520455)) (lf 132504104607913) (lf 14967087323) (lf 14093884496544902529086)) (node (lf 87421711769747) (lf 68723839311917) (lf 123710025212065) (lf 3178801)) (node (lf 1351717) (lf 1581121) (lf 68727060930605) (lf 3219847)) (node (lf 1925307) (lf 7449747535) (lf 679987) (lf 11275624488))) (node (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550856883) (lf 15101305051) (lf 141304359002305)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 129757943185604) (lf 3375425)) (node (lf 56628540153895) (lf 1153027620096835744) (lf 69826572574767) (lf 92368640737296)) (node (lf 15906349229) (lf 53331750363153) (lf 2023543) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 15771959336) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 14832787653) (lf 8389615707)) (node (node (lf 1220755) (lf 17046683720) (lf 1220755) (lf 1220755)) (lf 11437512780695877238806) (lf 69825364451415) (lf 3350935)) (node (lf 53330676293649) (lf 69823350956063) (lf 9076870068535266164902) (lf 3514795)) (node (lf 57727112241189) (lf 1035941177349128326) (lf 62129856946225) (lf 13087506460))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 122060220809414) (lf 14020088509751603462204)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 12550824091) (lf 140202833862815) (lf 3309863)) (node (lf 15101075617) (lf 140200686117039) (lf 131957033582760) (lf 3482023)) (node (lf 385069) (lf 7315529805) (lf 8892402629997261095088) (lf 10603749406))) (node (node (node (lf 756683911430455428) (lf 117660629778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 8855301943827497320616) (lf 14967070875) (lf 141304358887615)) (node (lf 981871590655615122) (lf 68723570810909) (lf 1153045214564942032) (lf 3424565)) (node (lf 99517413531813) (lf 1441187619047604256) (lf 16175177933) (lf 3441021)) (node (lf 4094042157) (lf 14966989007) (lf 2023635) (lf 12215148598))) (node (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 14832853149) (lf 141304224686305)) (node (lf 86441664369572614550798358) (lf 139100905971885) (lf 129757942939812) (lf 3522881)) (node (lf 88858040197222780681601030) (lf 811075) (lf 110621361574202983892762670) (lf 9664266256)) (node (lf 4228259887) (lf 123709085573265) (lf 974903) (lf 1925283)))) (node (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 14765670548) (lf 17114833147)) (node (node (lf 12147990677) (lf 15772336214) (lf 12147990677) (lf 12147990677)) (lf 135252682399922) (lf 52232641437727) (lf 3457297)) (node (lf 10805829777) (lf 34638307647519) (lf 62129454243913) (lf 3424615)) (node (lf 10920940892388331913224) (lf 1695949) (lf 13577312605488242360368) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 12214403126) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 794711) (lf 1153060609606779068)) (node (node (lf 10738630792) (lf 16108052592) (lf 10738630792) (lf 10738630792)) (lf 35738222026805) (lf 122609976598687) (lf 3522857)) (node (lf 303139) (lf 140200551866527) (lf 876643) (lf 3375481)) (node (lf 1433773) (lf 15906513101) (lf 1007733) (lf 123155906297886))) (node (node (node (lf 25840603766799) (lf 15772155968) (lf 25840603766799) (lf 25840603766799)) (lf 3691421747) (lf 1810525) (lf 9445881521099734106334)) (node (lf 1286173) (lf 106115557187741) (lf 1153045214564843680) (lf 3408183)) (node (lf 11342749829) (lf 141300197744817) (lf 132507057627309) (lf 3408255)) (node (lf 7315365933) (lf 16040714439) (lf 2056371) (lf 1335363))) (node (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 11363716796102272647188) (lf 139103322218701) (lf 1157564759124345056)) (node (lf 999887088878043278) (lf 9298023808194401697964) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 100616656707719) (lf 1859779) (lf 140203907735759) (lf 15771762704)) (node (lf 7449468967) (lf 132506252353681) (lf 7986798679) (lf 16912769148))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 12470404365078690807826) (lf 17114783927)) (node (node (lf 945853788618653843) (lf 14362001480) (lf 945853788618653843) (lf 945853788618653843)) (lf 99517749035156) (lf 16980353181) (lf 3187075)) (node (lf 18144022470673) (lf 35738356244511) (lf 131407277777095) (lf 3277139)) (node (lf 127005875298439) (lf 56629748359175) (lf 131407143362735) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 6376054855) (lf 16846119099)) (node (node (lf 10537312389) (lf 15033262176) (lf 10537312389) (lf 10537312389)) (lf 4228358203) (lf 140202833862875) (lf 3277079)) (node (lf 10805813393) (lf 106115691405495) (lf 7584161865) (lf 3309933)) (node (lf 128104984289417) (lf 1794255) (lf 141303419363537) (lf 139648446742556))) (node (node (node (lf 40134926016521) (lf 15772074038) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766673) (lf 6376104027) (lf 69826975227999)) (node (node (lf 10738630792) (lf 138554572243056) (lf 10738630792) (lf 10738630792)) (lf 35738221977629) (lf 6510338129) (lf 3309867)) (node (lf 1368227) (lf 9371810785588751548590) (lf 2056427) (lf 3506553)) (node (lf 1532079) (lf 1695823) (lf 1007715) (lf 138549069316126))) (node (node (node (lf 113810124972175) (lf 1597512) (lf 113810124972175) (lf 113810124972175)) (lf 12282405043) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 103914654638229) (lf 106115557138605) (lf 15906709701) (lf 3522875)) (node (lf 30239724216359) (lf 1153027620231151776) (lf 69826572574823) (lf 86871082516496)) (node (lf 11611185293) (lf 62128917192781) (lf 1024117) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14698602707) (lf 206716105818216)) (node (node (lf 1243008891726479364) (lf 1925192) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11437260579116744491030) (lf 69825498701915) (lf 3260675)) (node (lf 53330676293663) (lf 69823350956087) (lf 9076870068535266394278) (lf 3211615)) (node (lf 8486322024707295297670) (lf 127007486173319) (lf 9372022478413690945710) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 103367511432038389123694614) (lf 14020088513050675347516)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 123710025162911) (lf 3309861)) (node (lf 123708011454621) (lf 106115691372703) (lf 15638257833) (lf 3375473)) (node (lf 1044928033423917192) (lf 1053962173398220994) (lf 132506789224625) (lf 98966650126366))) (node (node (node (lf 9731907717) (lf 12885450816) (lf 9731907717) (lf 9731907717)) (lf 132503030800529) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 102815008792731) (lf 68723839311901) (lf 141302345490593) (lf 3211569)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 13429734148749316948012) (lf 3375485)) (node (lf 1053944579064430754) (lf 7449731143) (lf 111830139851395718072385586) (lf 12080021539))) (node (node (node (lf 82209907429036952849072136) (lf 15033983072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282388627) (lf 139103322218715) (lf 141304358904033)) (node (lf 1302559) (lf 139101174472877) (lf 129757943185572) (lf 3408193)) (node (lf 56627600613383) (lf 1597507) (lf 69826438291535) (lf 98965710602256)) (node (lf 15906218125) (lf 62127843385361) (lf 1040503) (lf 15436374118)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14161584277) (lf 8389615675)) (node (node (lf 10537312403) (lf 123159664394326) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503480342) (lf 52232909938719) (lf 3416479)) (node (lf 10805829789) (lf 34638576148511) (lf 9076870067985174806694) (lf 3228003)) (node (lf 10920940892388331929636) (lf 5436416071) (lf 62129856913457) (lf 10469572636))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 135254830145746) (lf 141304224653533)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 140202699612375) (lf 3375401)) (node (lf 123708011454609) (lf 140200686117023) (lf 1925227) (lf 3359091)) (node (lf 368675) (lf 7315628109) (lf 9445818464107209818288) (lf 13087522846))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 8855234388183685070992) (lf 14698569883) (lf 141304358756543)) (node (lf 981886983952629915) (lf 68723570745373) (lf 1013431976714698912) (lf 3473717)) (node (lf 95119098552453) (lf 1441187618913386528) (lf 16175177901) (lf 3539325)) (node (lf 7315267629) (lf 16040730831) (lf 2023603) (lf 12885426211))) (node (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 15101305037) (lf 141304224686273)) (node (lf 86441664369572614550765582) (lf 139100905971869) (lf 1892455) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 1614019) (lf 140203907735783) (lf 117657408552976)) (node (lf 7449485359) (lf 132505178595473) (lf 8523800679) (lf 16107044899)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 14094467220) (lf 16980599003)) (node (node (lf 1286293) (lf 131955757547606) (lf 1286293) (lf 1286293)) (lf 135252212596902) (lf 69825364418591) (lf 3522833)) (node (lf 12953329823) (lf 69823216672815) (lf 62129454243881) (lf 3457383)) (node (lf 97318121824421) (lf 1679555) (lf 13577312604388730732592) (lf 10469859356))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 712777) (lf 1139548160517701820)) (node (node (lf 10738630792) (lf 16912449643) (lf 10738630792) (lf 10738630792)) (lf 68723839311931) (lf 140202699579551) (lf 3162411)) (node (lf 319523) (lf 105015642808479) (lf 1007723) (lf 3408249)) (node (lf 1417379) (lf 14832738501) (lf 958563) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 131954281152576) (lf 43432789811215) (lf 43432789811215)) (lf 3959857203) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 51129237069845) (lf 139101174472891) (lf 1153045214430625952) (lf 3424567)) (node (lf 12148121765) (lf 141300197744801) (lf 16980484301) (lf 3441023)) (node (lf 11879686309) (lf 13893165199) (lf 1859795) (lf 1597603))) (node (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 123709890863261) (lf 1157564759124345024)) (node (lf 999903581619609754) (lf 9298023808194401632412) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 127005875314855) (lf 1679557) (lf 140203907735727) (lf 131951059927056)) (node (lf 4228243471) (lf 1080987069898670284) (lf 7986798647) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2336084830d06a1 0xa6614c85d70541 0x193a150c2670539 0x17ec19088cf8c26) (w 0x7940f380e891a3 0xcac19a81ce83cf 0x1661e180588657 0xf0e30284bb0865)) (q (w 0xa52384c75b0e11 0x1b6a469c5010b96 0x124c46848d58eb6 0x23663a9875091af) (w 0x6ec18f81670521 0x1a3435586c302a6 0x14342868b0d0e 0x178428748db8bf6))) (q (q (w 0x159c32648dd8bae 0x17542ed865c91bf 0x238e2a9863891c3 0x1fc06948e58c3e) (w 0x176c20e40d381ca 0xa4a473c63901cb 0x23ae05a88e984ba 0x10da476c61d0c71)) (q (w 0x1d6c3ac48ef8c0a 0x18c4327874f11e3 0x23ce30985f9093e 0x10d621a85d50875) (w 0x10ee137826d01b1 0x23d641885531065 0x31247bc5d10c71 0xccc0e748f98242)))) (q (q (q (w 0x47c06243298652 0x1d643ad873c8667 0x1874336863c91f7 0x23fe052841c91fb) (w 0x1bf2480c7530ddd 0x1cac39249038e9a 0x4d408f87bc8e4b 0x18f2483c0c5120b)) (q (w 0x1cdc2e749098c3a 0x19cc26c47378d36 0x243609284b51217 0x23ba36ac7430da9) (w 0x1672487c409097e 0x16fc30749118a36 0x241e48388569227 0x241c09a81210f65))) (q (q (w 0x23543684907818a 0x197a48bc291122b 0x182c30e83310aee 0x181c1a1829c9233) (w 0x1a6e34d86d09237 0x1b4a389c7150e25 0x183414e47159202 0x247e2578436923b)) (q (w 0x193a490c61d0c75 0x1d6c3764923861e 0x24263358908924b 0x1bb2493c1290f09) (w 0x5540e7492991aa 0x24ae052878c82ab 0x73a496c5d70509 0x7ec148492f8482))))) (q (q (q (q (w 0x97413e41fb83fe 0xa042e0827683ff 0xa06052880284ef 0x1cba498c0a51049) (w 0x1902499c71b0eb6 0x1c4438049358aa6 0x24de0dd839b0d8e 0x40249cc2eb0c79)) (q (w 0x1a54364493b823e 0x245c0ff46c98376 0x1b4c3a9873e922f 0x24fe204841c927b) (w 0x245e12e85f5122d 0xa724a0c6070539 0x18840e7494384de 0x251e08b80be928b))) (q (q (w 0x24aa352c73b0d49 0x121c20e492b813e 0x252e0ef81ce9293 0x73a4a6c7530da5) (w 0x24943ac494f8676 0x207a4a8c355124b 0x21524a9c829026a 0x215a4aac897026a)) (q (w 0x1ef24abc12b0252 0x6ba4acc12b022e 0x1d024adc145028e 0x257e378895d8e86) (w 0x258e1aa89618c1e 0x10d24b2c12b017d 0x1d6c38d4967895e 0x25a630c864e8e37)))) (q (q (q (w 0x25ae2ea85e3053d 0x13524b6c61f08b5 0x181c14f496f88fa 0x1b1e36381ba92e3) (w 0x13724b9c4791211 0x163a4bac121096a 0xefc1d7497787ba 0x137426f83db089a)) (q (w 0x25ee126836a92f3 0x1ede3d587b70031 0x5243ea860d053d 0x24a41a8497d828e) (w 0x260601584f092ff 0x1d5236ac6d50ea9 0x119c31849838e86 0x261e0828356930b))) (q (q (w 0x18c24c4c383083d 0x1bb43a783510992 0x17ec14886db0eb6 0x106a264c613061e) (w 0xc3c14846db86fe 0xc3c4bf82908eb7 0x24043a8497f8bf6 0x30a4c5c3511203)) (q (w 0x1d0c378498d8112 0x17ac26446b98d72 0x189c2f244c98592 0x263e24186da8c4f) (w 0x26461cd89030e51 0xc541aa49938ae6 0x187432e4995821e 0x1d7c3a186de932f)))))) (q (q (q (q (q (w 0x266632782910dbf 0x14361873b0d15 0x13c40f485629337 0xbd40e7499d89da) (w 0x1d4431842e385c6 0x554143499f8d2e 0x26761c1899c82ab 0xa1a4d0c25d04f1)) (q (w 0x17ec3ad49a384ce 0x269612e82908eb7 0xbe40e749a78bf6 0x56c27742e585ca) (w 0x3f4158834685f3 0x1a5434949a98202 0x1a5613580868d27 0xa1419c81e5039d))) (q (q (w 0x26ae13382a1050e 0x73a4d6c26d0bc9 0x184c31649af84da 0x269e18789a69363) (w 0x17924d9c30f1331 0x184c31849b58c3e 0x26e61938366936f 0x18c24ddc74f0c61)) (q (w 0x1c541a849bd9316 0xeba4e0c27b137f 0x16e42d983d30aba 0x78c2d8455d86f2) (w 0x180447549c38b72 0x271631281ce91d7 0x18ba4e3c54d0c5d 0x1a2c00249c98b2a)))) (q (q (q (w 0x10042d8468b8d1a 0x1a1c391854e8d1b 0x20ba4e5c39b0df6 0x1a6435e49cd84ce) (w 0x1b8e34c86e28d7b 0x1b624e7c17b039d 0x266c0dd46998d32 0x1b0e36181ba8db3)) (q (w 0xe6a4cdc5cb0521 0xb6c0e746ff8dfe 0xbcc17081ce93a3 0x1774157815485c3) (w 0x1cd439941558a8e 0x274e0f282848e67 0x27561f583f10ee9 0x193a4ebc56109dd))) (q (q (w 0x1a1400249d98b92 0x1bbc1ab46858d0e 0x1aee39a86ba8d0f 0xa5a4e2c5471389) (w 0x197a4edc601061a 0x171414749dd8c3a 0x97414a428f852e 0x22422e841c852f)) (q (w 0x27861c184f093bf 0x199a4f1c3210f89 0x123421b49e58686 0x9ec2e4863093cf) (w 0x1a5e34b86d30ea2 0x1b4e12d83031381 0x17923a8c3830845 0x26ca4f4c40d04de))))) (q (q (q (q (w 0x41406049b38bf6 0x27b603f80fc93d7 0x9e24f7c30d1349 0x102421b49bf937e) (w 0xadc15a85e493e3 0x1534169862e856f 0xe6c481870e93e7 0xbf615682fc8e1f)) (q (w 0x2742481c2d50f21 0x58414349d185ce 0x27de48a827a93eb 0x107a4fcc3d309ad) (w 0xc5432749fb8812 0xef42d949fd893e 0x83403649ff8b72 0x28062b3864a80db))) (q (q (w 0x32e06480cb126d 0x95a501c7430ebd 0xdac1b3820903c2 0x281e2558432940b) (w 0x1834504c4110871 0xdb40ef828a9417 0xb7417681ce941b 0xbb6021829e85bb)) (q (w 0x24da507c3dd0b19 0x143a508c56f0ae2 0xec0624a1389ca 0x285e24f88d0942b) (w 0xdac1b6832d05b9 0x73c16e89b89433 0xb7650c8249047a 0x1d624dcc5c709f9)))) (q (q (q (w 0x280c38e469b8d36 0x280e24684dc8eb3 0x137238fc7350e3d 0x12bc26e4a1987e6) (w 0xfcc25584dc9437 0x32e02e80ca943b 0x30250fc4e9083d 0x108a510c0c50046)) (q (w 0x8141b54a2388ba 0xcb412481ce944b 0x289e1b3836d064e 0x18c43a0c9830e81) (w 0x28a633d85b29307 0x73a515c4790c79 0x33c15c4a2d864e 0x8c012828a819f))) (q (q (w 0x14ac291888a8573 0x28c62a484f2945f 0x2302519c5530c75 0x81c4a54a358c76) (w 0x28de01e85129297 0xa1414582691295 0x29420f4a3986da 0x28f62f082869477)) (q (w 0x28ea51fc6090a2d 0xef426f4a418812 0x1a4e34980049487 0x10d2522c4a50869) (w 0x18242894a47895a 0x2742524c4e50a5a 0x289414d4a4b847a 0x61c14f4a25865a))))))) (q (q (q (q (q (q (w 0xdac19689d0949b 0x17e44fe49d186da 0x29461558348949f 0xbfa4a7c341129d) (w 0x82c14f4a53838e 0x194a52ac2670542 0x295e2b38353124a 0x29461508a5514a1)) (q (w 0x23ba4e9c9d3050d 0xc5452b4a59895a 0x159c2cd4a57893e 0x27d605089f494b7) (w 0xd4c37ac6f70de9 0x81414c43538ec6 0x297e4a782a094bb 0xa1452a89ab14a1))) (q (q (w 0x181c52f49ab84ce 0x297e4e2865e94a3 0x2986092832906d5 0x25f238ec7430e39) (w 0x11e420e4743851a 0xbbc16f81ce94c7 0x6f40e3830094cb 0x29a62ee865e94cf)) (q (w 0xdaa535c4e50a19 0x107a52ec32d14ba 0x1bdc3544a6d804e 0x29be27386388d53) (w 0x27f2538c6130c99 0xb3c3c749fd8c26 0xb3c3ce4a739096 0xb3c3cb4a75916e)))) (q (q (q (w 0xc544a84a779126 0x14a4448495193fa 0x99c48d4a798a56 0x27445258a269237) (w 0x17742a0863a93a3 0xbac1b382851472 0x198c2e886649473 0x199624f88ce8cc7)) (q (w 0x1b202cc02900b1 0x51c0c5406d807e 0x9ce0a482728317 0x163a314c5470c51) (w 0x150c2c5458f8a86 0xe561bc83948b17 0x6221c9c3790725 0x51c0c74189828e))) (q (q (w 0x6360a3818c831f 0x158a2c6c5430b19 0x5140b145638a82 0x25de2a1897682c7) (w 0x283a4a5c1451295 0x14e42a84a0f8a86 0x153e29c854e8aa3 0x5da0bac13f02e9)) (q (w 0xdcc2034177827e 0xe261b88388880f 0x15ca2bac53b0ae9 0x14f427145738a76) (w 0x54e09e815289c7 0x237a0ffc5e903fd 0x17bc3274a4b8bee 0x248e2fd892294f7))))) (q (q (q (q (w 0x276a48bc5e9122d 0x17e44fe49db816a 0x19962fc866493fb 0x15724bcc37712f1) (w 0x17ec4cc455d8386 0x295e2fe8a569333 0x28424a8c5f912a1 0x4f446d4a118a76)) (q (w 0x1a46348800491b7 0x12344c6890009 0x1afc0dd40058d1e 0x1afe36081ba8d1f) (w 0x80a0ddc6c50375 0x1b9415442038d96 0xaa637382a88d83 0xe6a362c6fb0735))) (q (q (w 0x1c041cd46cb8dfa 0xe6e381839a8dcb 0x101a373c705080d 0x1c5c27144078e0e) (w 0x138e38c84e28df7 0x1b022e7c7390b9d 0x1d4c2e746c18ea6 0x1a7639a869c8b9f)) (q (w 0x1a7a101c7350405 0x1bdc154469f8dee 0x1a3e3a5868e8553 0x1a22362c74b0d89) (w 0x1d3435f46898e9a 0x1b2e3a686ca8d7f 0x1aca356c73b0d59 0x1cec37346b38e76)))) (q (q (q (w 0x1bde39d86fa8dcf 0x6ea002c72b0009 0x1c4435141bb8e56 0x1a4638886908d47) (w 0x62372c7110dc9 0xe9400c46fb90f2 0xdee1bd8018874b 0x621bbc3770031)) (q (w 0x21dc00c46fd8fb6 0xdbe1b780188e03 0x621bcc3790031 0xe7c00c437d86fa) (w 0xeae1d58018873f 0x62381c8090031 0x214400c470590ce 0x1c4644080188e0f))) (q (q (w 0x6238bc8850031 0x21ac00c471990fa 0x1cd641d80188e57 0x6239cc8730031) (w 0x208c00c473b90de 0x1d363b980188e97 0xeba00cc7950031 0x1f7c1d74017802e)) (q (w 0x3600683ae8ea7 0x1d4a009c013075d 0x1fd437d43af8fea 0x1bf609d86fc8df7) (w 0xdba380c7f30e01 0x52c1be436f8fba 0x138e0a184e286fb 0x1c0a37bc1430ded)))))) (q (q (q (q (q (w 0x1f8c38247038f9a 0x1c1e3ec87068ea7 0x1c5a388c7fd0e21 0x1fe438c47179002) (w 0x1cae3f3872a8e33 0x1ce239ac7d50e69 0x1fac39d47398fde 0x1d2e3e8874a8e77)) (q (w 0x623a6c76b0e99 0x28c431a40198f12 0x108c20f845d0bbe 0x1dce4b083568ed7) (w 0x1e923c4c31512c5 0x1b623cac2c70592 0x9ec0a8826104be 0x2d4149426184ee))) (q (q (w 0x182c28946d9861a 0xa4a3efc17f0fb7 0xc8450b87630dc6 0x20262f980b504ba) (w 0x13bc134855705fd 0x56c51e828b050e 0xfe42d848238a66 0x12c4009483b8aaa)) (q (w 0x7b431e4851894e 0x21ae19088ea90cf 0x974307893d04f5 0x21ce4a7894090df) (w 0x1dca43bc95f06a1 0x21dc3074879858e 0x1c0a43ec31510ef 0x1b92440c0950146)))) (q (q (q (w 0x20aa24bc49d092e 0x258a442c8310ace 0x2584466493d845e 0xb24167878c92c3) (w 0x25ac0be837a92c7 0x28c61f984d4942f 0x10341bb4a7d8962 0x20f253fc42311fe)) (q (w 0x3da540c7b9061a 0x3dc02f80f50196 0x9744fb88ea80bf 0x5fc28740cb861a) (w 0x8ec1238a2c81eb 0xdaa07bc36d06ce 0x299411d89f7865a 0x78c4a240f781ee))) (q (q (w 0x19820f1c6410c7a 0x8ec0e749458c3a 0x123c4b4423b848e 0x9a613480ce92d3) (w 0x65a516c22b06ad 0x1542541c13f027a 0xa4a2a8c6e50e4e 0x18144a2472784ca)) (q (w 0x2a1e0b68500950b 0x2a2619084930ca5 0x2a2e24380a90839 0x3400980170e0d) (w 0x2a3e2e48290951b 0x13f2548c16b0529 0xc6c3274a938ace 0x14e429d8598952b))))) (q (q (q (q (w 0x14fc31788be952f 0x14fc3164a998a72 0x2a7625e84349537 0x10ca54fc6170c61) (w 0x7dc3264aa18c12 0x19b44904aa383ea 0x7cc5478aa29243 0x99c1424a8f83ea)) (q (w 0x2a9e3348996954b 0x1402554c6691509 0x7d41484aab8b96 0x2a6e29c8a9a955b) (w 0x2abe09f813d0331 0x1402558c2bf153d 0x16e2559c033006a 0x14ec3254ab58aee))) (q (q (w 0x186c53d4ab78a7e 0x10242104ab98612 0x2af62a486389577 0xdda55fc30906a1) (w 0xc1c1a84ac1805e 0x7c0cc4ac3857e 0x2b1e30682a0958b 0x2b02564c1870545)) (q (w 0x123421a4ac1828a 0x2a3642e8a8c9597 0xd52566c3851595 0x186c3264acf8622) (w 0x107c1df848a95a3 0x2b5638f874495a7 0x2afa56bc72d0ae5 0x60c2874abf857e)))) (q (q (q (w 0x4c3954ad98af6 0x2b6e44e8017001a 0x66a192c6eb0649 0xd42375c3550d72) (w 0x170c3284add8dea 0x172449146518ca6 0x194e46a88f10526 0x92411e832b14bd)) (q (w 0xe1421a4a5f8ce2 0x262e4c589b695bf 0x188431d4ae1861e 0x1f1c24988ca95c7) (w 0x1c86371872095cb 0x26f623382cf1379 0x2b9e248848f0dfd 0x1ee2574c5fb0c99))) (q (q (w 0x73a575c895097e 0xa0a576c249047a 0x192a141c149028a 0xe4421c4ae795ce) (w 0x2a1e2ff8a8695df 0x2bc637688d50525 0xde2329c5fb0ca5 0x26d41d74af38132)) (q (w 0x26d61be83790292 0x1baa329c30f0ca5 0x84c2c546eb82da 0x18a257aca85132e) (w 0x10441bd4af7889e 0x2bee309864a95f3 0x2bf62ac848311d9 0x199a57fc3d70b19)))))))) (q (q (q (q (q (q (q (w 0x8745674b01868a 0xc2c0b88290843b 0x5cc14a4acf8bfe 0xf341e484fc9607) (w 0x2c16164862e879b 0x141e28383dd0729 0x16a583c7130e8d 0x8603b80790042)) (q (w 0x1aa584c09d0509 0x84607f80fd0422 0x19cc19582e71419 0x283633c8a3885cf) (w 0x29ea51cc60713b9 0x19d431c4b0b891a 0xa72587c553161b 0x11e42114b118692))) (q (q (w 0x299457689f69627 0x293258aca2705be 0x15dc52f4a4d8c16 0xab406c4a5f8c06) (w 0x2c6601e8394962f 0x2c6e21b84390956 0x278251bc03b146d 0x16944904b1d804a)) (q (w 0x27742bf8a6506ca 0x184c4cf875c8b4b 0x2c7e23382d5119e 0x2c52590c66d13b9) (w 0x13c0634b158cee 0x2c964b584389647 0x10dc593c3db0729 0x159c3284b298872)))) (q (q (q (w 0x202c29088109657 0x28415c80c2965b 0x2cbe30d864e8573 0x2cc62ab815f09dd) (w 0x1082599c527102d 0x17742f1863f09d6 0x13942774b35850a 0x2ce62048438966f)) (q (w 0x106a500c5f71401 0x11e43204b3b8812 0x3de09b80f6967b 0x2cfe09f81410521) (w 0x10725a0c4e50bc9 0x2b025a1c41b005a 0x2d16145828504d6 0x10745a3c07f06dd))) (q (q (w 0x2d2622884571686 0x2d1a4e4c9c90c99 0x10dc4344b478146 0x11044324b4b8db2) (w 0xad40b08288969b 0x197215ac36f01b2 0x26ea5a7c6030aee 0xdcc12e82c90e6e)) (q (w 0x2d3443649bb86ea 0x2d4e1f284d696a3 0x3524fcc4ab13f1 0x10725aac12b0242) (w 0x2d5e5aa807f010a 0x3025acc43f10c9 0x2d245a88b57168e 0x2d6e0cf850e96af))))) (q (q (q (q (w 0x15f45aec4b10cc5 0x35c00b82b116bf 0x341b74b6181aa 0x2d961f98b63802e) (w 0x2d825b3c8750776 0x19bc4ba847708f6 0x6f402d4b6190ea 0x5c03389a900ee)) (q (w 0x2c5c15a4b698012 0x233c10b848d16d2 0x1dc437a88f1069e 0x20843ab874f0f6a) (w 0x18c408281090222 0x184c167898b1376 0x11ec43f87930bce 0x117443a847908ee))) (q (q (w 0x2d84441830f0bea 0x2d245a88b5716ce 0x31a15ac839109e 0x158c2ef84f3004a) (w 0x3641c181c1083e 0x965a4836f16aa 0x26ee52c843f10d1 0x1cfc46c89b71106)) (q (w 0x21443285270c1e 0x21fc3c982cf004a 0x117423c847708f6 0x17d44278b5116ae) (w 0x9615a887b1072 0xad62f3847910fd 0x2d5c15a8b470049 0xf64080402596a2)))) (q (q (q (w 0x2d2608f80c0962f 0x2d5e060813516a1 0x2d5a5b0c44110d9 0x10e2012c025168e) (w 0x1cfc3074b478c12 0x2d9e30985cf16af 0x2d925b4c5830a2d 0x12d43314b6587f2)) (q (w 0x2db6243863e96d7 0x158430e82ef0c75 0x1cdc2fd888296df 0xdd41b986110c3a) (w 0x2dce1fa84dc96e3 0x2dd621b83db0871 0x2f25bbc1350181 0x2dee08e8b7980a6))) (q (q (w 0x2df620e83bf083d 0xf0a569cad30839 0x9744104b7f8716 0x2bc41a84b818b9e) (w 0x2e0e114835495e3 0x248a5b2c87516c9 0x1d6427e49238c26 0xdc42b38a4b170b)) (q (w 0x11dc2114b8786ea 0x2e2e1c684349713 0xd525c6c47d0026 0x13ba5c7c30d021e) (w 0xfe40094b918aa6 0x136426f845507aa 0x9742f5827a9727 0x534044876a972b)))))) (q (q (q (q (q (w 0x9ea5cbc27904f6 0x1340d84b998112 0x2e76163827a9737 0x10244a4c09f1291) (w 0x2e8616a827a973f 0x10725d1c24d1735 0x18f25d2c45708a2 0x12bc06a4ba78bb6)) (q (w 0x176c21b40d588aa 0x19d45c94ba98ba2 0x290e52186409727 0x2eae0078b9f01a9) (w 0x8bc27e89331221 0x213c44187710ace 0x19ac1f283fb10f6 0x136426b8b930cf2))) (q (q (w 0xdc45aa8b8d0026 0xe34007837510ea 0x21941c888710a42 0x16f43074771886a) (w 0x24ce2fa830f1496 0x2e3633c813509b1 0x2242f482c710dd 0x25245d288210f26)) (q (w 0x11445c6884f11fe 0x21c4290877108ae 0x2eac21a839110ca 0x17d40128b5910d2) (w 0x1dc65a6886d1072 0x183c47f8b810e7d 0x21c430988650a42 0x10dc47786091106)))) (q (q (q (w 0x179c2fa837506e6 0x2e4e5ac88689703 0x115422b887f1702 0x97413d445588a2) (w 0x27c23d841c88af 0x102421a80d51703 0x3541fc84d69757 0x2e1c04f847710f6)) (q (w 0x21c405f80130a42 0x2eac1c8803d071a 0x29644418613061e 0x21d421f88690812) (w 0x21940078b550bea 0x21b441c802508aa 0x3563b8887f169a 0xf421f8bab10d1))) (q (q (w 0x4d4062438d801e 0x3544278865071a 0x960128b4d10da 0x2d9206ac24d0b75) (w 0x102447f438d8026 0x1dc621f886908ab 0x24c1358411010d 0x2d56206841c969b)) (q (w 0xdaa5b1c01316c5 0x2b8a5b2c1ab0416 0x21d41c64ae38aa6 0x2d8a1c6c3bb07e6) (w 0x1cf43074b6390ea 0xdbc2558b8a970f 0x29045a68b630706 0x10fc434846d08ee))))) (q (q (q (q (w 0x2eb60f785629757 0x24e25d7cad50c1d 0x2eac3b849398cf2 0xd3a3b8c865004a) (w 0x188c22d4bab861e 0xf5c3314bb1894e 0x1cc1084bb387aa 0x3f405f803907b2)) (q (w 0x10544dd886480e7 0x184c0a688830ed6 0x1a6446c85cf04f2 0x183c04487490e7e) (w 0x9741ba837310de 0x11ec3c982d50bd2 0x8462fa847910fe 0x846108852710c9))) (q (q (w 0xe2c20484ab1541 0x148421f887110d2 0x11dc2368b6310ca 0xdd41b98b6687b3) (w 0x1ed44b0884e882b 0x12c426e8975026a 0xf6420a88830cde 0x1e4c16a821110f6)) (q (w 0x11ec23b887f16c6 0x9742fa847908da 0x84443d43d98bd2 0x8461ec846d071a) (w 0x219421f843510d1 0x2d2a1c6c3d507a6 0x148446a88710c12 0xb1c46689610dda)))) (q (q (q (w 0x4843c9884f0f6a 0x12ac26b812b026a 0x17d421f88690812 0x8441c685e904ba) (w 0x18fa1c6c82110ca 0x21bc39e82bb16e2 0x17a412e85f50c1e 0x129436d8b6287b3)) (q (w 0x8445ac88690812 0x20e43b8838d1042 0x106c2ed8638882b 0x25b21dec3b9077a) (w 0x1e4a3b5cb630816 0x1b4413d82d5013e 0x184420e87370112 0xdd41b9840b08b6))) (q (q (w 0x10245c9496d8bd2 0x10544b68b630db6 0x208412e8211071a 0x9441c85f50ee2) (w 0xf6428c84ec8db7 0x108c20d80890bbe 0x1dac108837f0abe 0xe3420a86db10fe)) (q (w 0x1dc44108211004a 0x4d426e40259072 0xe3616689c68423 0xf6612e830f0525) (w 0x105611783ef0b39 0xdba207c40f086d 0x8ac2ce46db812a 0x1dc616482788ed7))))))) (q (q (q (q (q (q (w 0x1b6a41cc30301fd 0x16042d946db8146 0x25d6089835092db 0xdba4ddc0a31311) (w 0x2d821b7c04d00a2 0xa8a012c865004a 0x5940cd49c78606 0x28c0614aa18546)) (q (w 0x2d6630689f09697 0x102420d847716c1 0x2d9e137829e96c3 0x104414f817f1635) (w 0x94306836f04de 0x2dc6163835086df 0x2d8a5dac17f035d 0x10e421b844d07b6))) (q (q (w 0x18342048b610836 0x2d865c98865004a 0xa8a5b1c6751269 0x19a431c4bb78c1a) (w 0xa625dcc61d0aa6 0x178c14e4bbb8662 0x2efe23c841a977b 0x11e45e0c66b11d9)) (q (w 0x2f160bf829e9787 0x21fa5e3c0a5050d 0x21a422e82b511e6 0x183418a88ff14c6) (w 0x213c4d587b50baa 0x294409a81211106 0x274c14282bb0182 0x99c43a87dd014a)))) (q (q (q (w 0xb406142b5804a 0xdbc02a47dd804e 0x1f7406180c10266 0x21f21b7c6db16c2) (w 0x219443885ef0a42 0x2ce452c83911106 0x213c3c982c7082e 0x41409a812b0f6a)) (q (w 0x20842f480c511f2 0x1b6e5b080250c1a 0x183401d803d1649 0x1e4c36d80c28f27) (w 0x2e4c15a802506de 0xe8426042b596a2 0x1e4c098805486df 0x1b6e3ee80c30182))) (q (q (w 0x1ed60ad8093050d 0x2a4a410c4ad0cb9 0x27921b8c37506e2 0xd0c151484f8c0e) (w 0xcf413448718c0e 0x10dc1c88af884d3 0x24ba19ec609086a 0x180c286487f846a)) (q (w 0x144430483929107 0x111c1cd492f8a1e 0x182c4d649e5876e 0x2be60178162935b) (w 0x1f7a5a8c4ed03ca 0x26434a47df89ca 0xac406c4695881a 0x148429388b496c3))))) (q (q (q (q (w 0x28e64a78a389727 0x18e40f682ab039d 0x1a4c4f24bc98c7a 0x18c413d862f003e) (w 0x2d8407e49e584f2 0x184c16a898496c3 0x2f2e29787de930b 0x1ab405b8a9102a5)) (q (w 0x2f3636386c30d22 0x162a5e7c1db0c69 0x9e210ac21507c6 0x23644a682d3179e) (w 0x28962ee8a2487c7 0x1dc21e4c3c90711 0x1dc62f5813d0282 0x1fb25e7c121018d))) (q (q (w 0x10fc3f04bd18a5a 0x13fa5eac7e517a7 0x42443b4bd78ace 0x1d143074bd9859e) (w 0x2b5427f4bdb8d76 0x28437e4ad58c1e 0x4241a84bdd8126 0x284e0c18a1297bf)) (q (w 0x1e25f0c4ad13e1 0x30203cc3fd0266 0x29447f8437099a 0x1f8422087e90812) (w 0x1bf25f1cbd50c1a 0x2f964288017001a 0x2a0a5f3c7930189 0x1f82541c5290456)))) (q (q (q (w 0x2fae3e58be98a56 0x2e1a5f6c47908a9 0x178c1434bef91aa 0x2fce29387e097e3) (w 0x1bf25eacbed17a9 0x2fd60068013002e 0x1f825fbc11f06cd 0x2fee3f48bf98882)) (q (w 0x180c4ee4bd597aa 0xe145234bfd8aee 0x1c6c3ad85010ffe 0x50c0a0813f11aa) (w 0x12e425e8bf4948f 0x4d41b54bff8fe2 0x50c09f8bd69803 0x1ffc30989b297af))) (q (q (w 0x50409f848d095a 0x2f8c3e98bd50ff6 0x1cf24d9cbd30fca 0x179c2fa860f148e) (w 0x2f8c3e98bd50ff6 0x1f82523cbd30fca 0x2fec5238c038a42 0x102448f4a478fda)) (q (w 0x291c603c609180b 0x30265fd8bd30fca 0x26cc5e984350fc9 0x11ec47f49b397f6) (w 0x1fdc4118c0b8812 0x1f845ee8beb0a4e 0x1cf430789b30722 0x1ea41868b3f11aa)))))) (q (q (q (q (q (w 0x1f945238bfb1812 0x1f4c2fa834d17a6 0x2f543fd85e717c6 0x14441e9892e9367) (w 0x291e22087e8925f 0x4fc0228bdb0331 0x2ddc3f44bd5827a 0x1f5c5eec7e10882)) (q (w 0x1e1a4d9c0a51366 0x22404f827f05aa 0x1f3c2f5813d0282 0xf741c9427f9366) (w 0x1dc43e74be38a1e 0x55c0d947719366 0x21fc37e81cf00a2 0x9bc136817d02f2))) (q (q (w 0x1fc409d89410532 0x14a430749418662 0x17ac5f9860e9813 0x1ffa5f9c9b30f9e) (w 0x4c41b549199232 0x2d5e4a68b56981b 0x298a607c57f14c9 0x137a5d3c479174e)) (q (w 0x4d45c68c1187aa 0xb1c1e087d70026 0x187c37e8787177e 0x28c04f80950bb6) (w 0xaec5d38b3d0c7a 0x11e44d987cf0fe2 0x305618a83509827 0x157c25387f117c9)))) (q (q (q (w 0x253c51c894507c2 0x181c48488ed03da 0x2f9623c87f10276 0x305e05180950df9) (w 0x284a60cc60b14d5 0x9b40674a138c16 0x1445b386fc819f 0x182c0bf81b11736)) (q (w 0xe5260dc24d0a62 0x2fd260ec3db02fe 0x2ebc5eb4bf58fe2 0x17c44d987cf0bd2) (w 0x2f943ff4baf8a36 0x183c2fa85ef0fa6 0x1fa44d987cf0bd2 0x2f9629387490882))) (q (q (w 0x17a409e8c1304f1 0x291c0a089b30f9e 0x1632523cbe50d32 0xa641c588dd065a) (w 0x18340bf8b25053e 0x1fdc52387e0964b 0x16ec1eb858e948f 0xc9c0e7855b0b66)) (q (w 0x163e3f8813b065a 0xd9414c817914c9 0x4ec12689410b1e 0x1144c6458f8fe2) (w 0x1af434c8aaf04fa 0x1f2c291860f0e92 0x5043f685f10b1e 0x26cc3e785e9027a))))) (q (q (q (q (w 0x1b6c20f458f948e 0x2f4c3f280890812 0x183c2f789188db7 0x9f44a6873f17d2) (w 0x163c60d87cb0db6 0x1f3c2f4813d0282 0x1ea22c7ca471366 0x1b6e3ff811f0642)) (q (w 0x26cc3e785e917dd 0x47c5ea80be9233 0x1ffc4a0c3210f52 0x246459f830317fa) (w 0x17d44d987cf0bd2 0x1ea4202891e9233 0x2d5c13e498d8e6e 0x2fa448c8089167f))) (q (q (w 0x1f3c2f4813d0282 0x1f4c2fa8a471366 0x1b6c1b549198b1e 0x5a36dc30317fa) (w 0x1bf419e843907b6 0x102420e8b7d08e6 0x224061804d00a2 0x1f2c12686db122e)) (q (w 0x4ec09f86091232 0x26cc3e7813d0fe2 0x1f4c5238bd30fca 0x2245ee46db8b1e) (w 0x1ffc30285a49233 0xdac08f87a90642 0x93448c89170606 0x4f43f8813b027e)))) (q (q (q (w 0x2f4c3f289b30f9e 0x16962c787d3148e 0x17a409e8141167d 0x24662fa89b30f9e) (w 0x29945fa85591241 0x2a142bf857d096e 0x1f943f8813b13ba 0x17a44a0457f97a6)) (q (w 0x148c2fa89b30f9e 0x1ffc302857e8fe3 0x2f4c3f283030fe2 0x15fe29189190112) (w 0x15fc3f8cbef1349 0x1fb42d287cb0a46 0x163c3e985f50db6 0x26cc3e785e9027e))) (q (q (w 0x2e7c3c3457f948e 0x50413c82c70b1f 0x17a45e987e5027a 0x25d22d2c9b30f9e) (w 0x10244a48787058e 0x2f4c3f289b30f9e 0x1ea41fe8a1a8db7 0x41408881090ed2)) (q (w 0x26cc3e782c706a2 0x1fa42c78bd30fca 0x16944a686ef0db6 0x15fc3eb8bd30fca) (w 0x120c31c45a5948e 0x12ec25b8bf50ab2 0x1b6e5e987e50c3a 0x253410b81130d0d))))))))) (q (q (q (q (q (q (q (q (w 0x122413c85bb0f0e 0x18ec31c82bb0776 0x1f3c2f4813d0282 0xa72244c5591366) (w 0x18343f484890bba 0x1ea43e984af17fe 0x1b6c3ff8315061e 0xc0c5238bd30fca)) (q (w 0x12262bf87d70b4a 0x1ffc1878b590fa5 0x169418184891552 0x2f4c3f2857f0fae) (w 0x11f45214489948e 0x28842088a168aff 0x183409d8135086e 0x1f922d2cbd30fca))) (q (q (w 0x28ca343cbd316b2 0x9e421b82bb0bb6 0x4f40a087490d32 0x1f3c2f48bd30fca) (w 0x17a43078a471366 0x122428c89b30f9e 0x1c6c56f85008db7 0x18243f6860f0e7a)) (q (w 0x1a1c3e985f50db6 0x2f4c3f28143027e 0x14644d987cf0bd2 0xff426e46878912) (w 0x102453146db8266 0x12242f88bd08ed3 0x21f43eb4919948e 0x190408281350576)))) (q (q (q (w 0x11f42ac83f909be 0x12943ff8bf50f52 0x1fa425684ab095e 0x291c343891917f2) (w 0x1f943fd84890a32 0x26cc3e785e917a6 0x17c4601860e8913 0x1cfc4d987cf0bd2)) (q (w 0x15662448771129a 0x112420387250a9d 0x26dc3178737076e 0xc0a085ef0c26) (w 0x17a45e981b70286 0x26cc3e782c90b22 0x1dc434c87570da2 0x238452c40038912))) (q (q (w 0xc3ff84ad0aee 0x2f4c3f285590fda 0x302001cbf90fd2 0x122416a8787025e) (w 0x2fd20dbc9b30f9e 0x2fd2203c47708da 0x136426f84a507f2 0x101c5e987e5143a)) (q (w 0x1fa45e987e5143a 0x2fe43f4813517f2 0x1fda001c0030fae 0xe244800317e6) (w 0x1f942f78a590ffd 0x6dc3eb440797a6 0x1a643b8827904fe 0x50420380030e92))))) (q (q (q (q (w 0x26cc3e785e9027a 0x10245fc87e90912 0x1fea001cbd30fca 0x1fb20dbc7d70ee2) (w 0x1fdc592827f975e 0xc5e987e50cee 0x1d6450044078c86 0x1fb4246851b17ae)) (q (w 0x1fdc33e8b250b4a 0x190c0018bd30fca 0x101c3fd86130bde 0x101c33d8bfa880f) (w 0x2dd45fa44078006 0x183420e8b7d08e6 0x11265e987e50812 0xd7e062835f0531))) (q (q (w 0x10e437e803d02fa 0x102422480a3012a 0xc5e987e50c1a 0x1314299867c8893) (w 0x112622486430006 0x19ec3fb852f04fd 0x101c00184490fd2 0x1b44190898c84ff)) (q (w 0x182404481ff122e 0x2ebc3f681350182 0x19ec3fd87f70c26 0x4f40a0813f0cf2) (w 0x17a45e987e50286 0x9fc3e985ef0006 0x50e5fd89b30f9e 0x1dc4163858f0ff5)))) (q (q (q (w 0x4f40a086d104f2 0x1f3c2f48bd30fca 0x9fe0a187d71366 0x9bc21b8c1d053d) (w 0x14437e84111416 0x1f4c30680c30f26 0x4fc13f88d50eb6 0x1f5c5e987e50282)) (q (w 0x101e044827f8286 0xe443f085210fd9 0x10e460b8bd30fca 0x17bc4a6873f0c1e) (w 0x9fc5e987e50c1a 0x1b4446a875b0fa6 0x4f42f4840704fa 0x50c3eb813f0282))) (q (q (w 0x1e1a224c9b30f9e 0x26c181810516e2 0x104450b829d1442 0x183413f84490bc6) (w 0x2354377875b0fa6 0x101c13e86d1129a 0x50409f81430fae 0x2f4c3f2813d0276)) (q (w 0x4ee4d987cf0bd2 0xc3358673036d 0x102452c8bfa8287 0x2f4c3f2813b0ffe) (w 0x2fa0dbcbeb0277 0x2f4c3f28437099e 0x22435e8aaf008a 0x183c3a4869904fa)))))) (q (q (q (q (q (w 0x17a409d87cb0006 0x4f44d987cf0282 0x19ec3fb413d836e 0x1fb43ad8baf0fae) (w 0x4f430686090fa6 0x1b8c34c81430ffe 0x4fc0db860f0e92 0x17a45e987e50282)) (q (w 0x10244d987cf0006 0x2a0a09ecbd30fca 0x1fdc3eb86d70d76 0x1ffc33786730286) (w 0x1f2c001813d0bde 0x138a001cbfb0276 0xdd437b413b86ea 0x4fe1e28bac827b))) (q (q (w 0x29f20a0c66d16dd 0xeec1de41438cde 0x9f63068b38836f 0x239213fc5f706e1) (w 0x17ec544437188e6 0xf1630086d8877b 0x261210ec10d0439 0x17d443744078bd6)) (q (w 0x12260528a7e8893 0x26f2267c5390aa1 0x17ec54744e38226 0x15663028af48aa3) (w 0x24ca11ac23516c9 0x19e407b458f8a36 0x16962f4887881ef 0x258233ec5ef10f9)))) (q (q (q (w 0x17bc3c446878bea 0x14442e985148daf 0x145613587b48a23 0x2c7a224c5e90891) (w 0x25f450b46d98bd6 0x1bde505860d0872 0x265a37eca2f1659 0x266c27f47258cd6)) (q (w 0x7d60fb81f50eb3 0x1dc6026817d035d 0x302055c0ab15e5 0x4d406347878126) (w 0x17bc2fa884c8f13 0x17cc2fa883e8f53 0x10f422088868f6b 0xfc41f688908f97))) (q (q (w 0x132612e84c88f9f 0x4c00680170e99 0x304426c474d8efa 0x1f5e240863e8fa7) (w 0x1f861fc847f09b5 0xa4c14880330171 0x1fa602184348fcb 0x183a3f6c03d0869)) (q (w 0x17bc46887f791f6 0x24257833c8ff7 0x125432547ff802a 0xfd4006486f8c32) (w 0xc508487987f6 0x986001826090fb 0x12342c0030d09 0xc34440058006))))) (q (q (q (q (w 0x1a4e00186928d13 0x1a42345c0030d15 0xc36346918006 0x17e001805e8d8f) (w 0x1b0a364c0030d91 0xc34746c38006 0x1afe00186be8d1f 0x24da0ddc0030375)) (q (w 0xc4f248e58006 0xe0018bcc91f7 0x6c248bc5c513b1 0x1e7248cc04d02fa) (w 0x43c4e04921973e 0x124c32785bd122e 0x1ad40bb4933862a 0x7f427c86b58d22))) (q (q (w 0x194c4d3807d0162 0x4e2329c8d50926 0x2e7c06180c100a6 0x110444984c50f96) (w 0x124c46780ef069a 0x24de18a89330112 0xf6c4a0c44d0981 0x10244f8841d0872)) (q (w 0x203440289618c1a 0x190c307843d0ca6 0xad404484c501de 0x13144b088868ca7) (w 0x2694220883d0882 0x194c307843d032a 0x16f432880ef0c86 0x22418a84930c9e)))) (q (q (q (w 0x1bc44ae86ed11aa 0x1bbc4a68279003e 0x245c087893706a2 0xc54249864f0b7a) (w 0x237414f41959266 0x5fc297850e8ca7 0x17bc0ca493389ca 0x224c1f68780832b)) (q (w 0x24de56e876287db 0x6560878315032a 0x25860f481df0b69 0x25f60a986910d5d) (w 0x5d636186b302e9 0x5c00680130e75 0x183421b46b39152 0x2c824c6c411130b))) (q (q (w 0x177431c499b981e 0x17bc2f888b89367 0x276609a84de937b 0x27960f781ed01d9) (w 0x2fa4e7c147139d 0x175414e4a118fda 0x1c342354a178bc6 0xe5421a4a438d8a)) (q (w 0x7c4be4a47867a 0x16624bec27904f6 0x23c42b5864b0796 0x29f63a287330e7a) (w 0x29fe0de81c705f5 0x18240c083910a25 0x2a160fb85729507 0xa644398179135d))))))) (q (q (q (q (q (q (w 0xa4c49488cc935f 0x182c5e24a89861a 0x22f41268814951f 0x15042a3863a9553) (w 0x22f256ec8c1155f 0x182c4994af3849a 0x2c7e220888e95eb 0xe8c1d48b258d66)) (q (w 0xb543d04b2d875a 0x11ec46c8631167f 0x199426c875d08ba 0x23143e184c30c26) (w 0xeb41d48331065e 0xe4a5abc89d0606 0x2cfc2244b65807a 0x211c0608089013e))) (q (q (w 0x2cfe2f4842516ae 0x9cc3ff8a590695 0x1bea139c1cd0392 0x27a421c83911442) (w 0x182420485e504e6 0xe8c2a38b3f15b6 0x9d42a283ad0752 0x2abc460835b165a)) (q (w 0x2bca139c35d06b2 0x13b44478af90a4e 0x70c139851909de 0x9ce13a85450a82) (w 0x7fa07ac60b01e9 0x19943e1434b8112 0x27a6296850e8fff 0x2d6a579c0a50181)))) (q (q (q (w 0x2cfe2a28543034a 0x2d5e28780430a19 0x2bca5adc5450a86 0x9cc4178b6f86b6) (w 0xb5404f87a084e7 0x253413d8aaf1182 0x9740b682910dba 0x30404485e90be2)) (q (w 0x1e4c21f889c96e3 0x2dc4423888f018a 0x1340624b718606 0xd741ad8b71102a) (w 0x20bc13988b306b2 0x254060427396de 0x9cc37d835b06b3 0xd7621f888e84e7))) (q (q (w 0x9ce1ad8a2104e5 0x1a325b7c16d1349 0xea41d1854304a2 0x148c554468d8a82) (w 0x184c46f4aa98a36 0x2dc64ae860e91bf 0x1a345d6c13515e5 0x70c27684ef15f2)) (q (w 0x1aca346c5450a82 0xeb41d483a30882 0x20bc175863a975f 0x151c2f385e91182) (w 0x260c3074bc58a82 0x230446289838c26 0x117423c82bb095a 0x4d44ec836709ba))))) (q (q (q (q (w 0x2ebc5e2843f15b6 0x9cc34685af111e 0x17c41d183ad0752 0x2bcc57c468d9552) (w 0x16b41b184ed09de 0x15142a081c30d1a 0x13bc27b85348d1b 0x15142a08197029a)) (q (w 0x2f3640a88bd0a3e 0x5b45e8c299108d 0x85c5e68165102a 0x20ba5e6c68d04e6) (w 0x17c430785e915e6 0x2f3435d874517a7 0x205434688bd0a3e 0xf945014bcd86c6))) (q (q (w 0x13ba501c59d0c96 0x2f562a285410a6a 0x211c0b68bdb032d 0x150c2a3865f0c0e) (w 0x2b9a5ebc5f10a3e 0x22c2e483e70d16 0x9dc13c859d02de 0x1a644788733032e)) (q (w 0x1d2439e87450d7a 0x11e400d86b30c1e 0xaec3d0882f02c6 0x2abc17882eb0c72) (w 0xea41d185470386 0x21d42a08537075a 0x2f142f888150a3e 0x16720b7c567029a)))) (q (q (q (w 0x23c4399864b098e 0x17c428f873d0e8a 0x13721f3c6130ace 0x1ccc50144c787ca) (w 0x183c39e874511e2 0x184c45e8bc5026e 0xf9c3074a039182 0x5bc4608a030d66)) (q (w 0x5345eb88c50ace 0x85c2f88bc517aa 0x9cc1d683a90746 0x7240e1825709ee) (w 0x205434688bd0a3e 0x1534472416f979a 0x150423c863887cf 0x25437d451f8a8e))) (q (q (w 0x280e0b6819a8d1b 0x22723c4c0a30f11 0x197c3028aaf86ba 0x2c92573c5470a86) (w 0xeb41d48ae70ce6 0x22a2139c2730746 0x1ccc48883f108f2 0x2f1431c860f0e8a)) (q (w 0x1d342a08547042e 0xe8c1d683a90496 0x2aa446085670bee 0x23140b7824d117a) (w 0x25745e94ae784e6 0x1acc1f889110e62 0x2aa457383630cf2 0xea4125874d042e)))))) (q (q (q (q (q (w 0x23142b383a3075a 0x5bc12688bd04e6 0x18342f243639182 0x99c2a285470812) (w 0x24445b8873087e3 0x159c2fb821707de 0xea4125874d111e 0x93445e83a3075a)) (q (w 0x92e13988c502de 0x22f4125851d111d 0x5bc1b185e7049a 0x92e301865e82df) (w 0x9ce4608b6d0f41 0xd8e2778af909d9 0x1bea28ec0890891 0x180c59047319286))) (q (q (w 0x24c05086fa8e9b 0x27404980d88143 0x110460288a89223 0x2eba4a1c609111e) (w 0x223c0608aa9826a 0x8c04a837895cf 0x1fd45548ae7018a 0xe445574023911e)) (q (w 0x8e0b788b30046 0xd7444e86091671 0x8e011816f1166 0x9520b7c1090dad) (w 0x8c0e481c30a5a 0x96409980c49553 0x22a455481a70a62 0x7240e1888f0882)))) (q (q (q (w 0x2540614aa98046 0x2b9c4f0837895cf 0x143c3fa81a1167e 0x150c554850d16b6) (w 0x179c3fb4af98a8a 0x17bc18a88c1119e 0x29642d888c50cea 0x14ac22088a907fa)) (q (w 0x2d6444787c3091a 0x15042a184091286 0x94c12a81890726 0x2d6c2868af9102a) (w 0x150c0e18aa90a1e 0x21742a283a90392 0x18245574aa98046 0x1044d44aa99552))) (q (q (w 0x40c08c80d895f3 0xeb4007804115f2 0x40e0e481cd068e 0xbe62a2854105f1) (w 0x3d62a2854301e9 0x1b8c47889170521 0x1e82590c7490e7a 0xb1c4608b258fae)) (q (w 0x2efa59fc82f0592 0x10245a14b5b8812 0x25ac21b4b6d88f2 0x1a0c46f8a3492d7) (w 0x4543be824f117a 0x21742a085471152 0x2aa445985f10046 0x2b3c47246838c86))))) (q (q (q (q (w 0x18641da81dd079a 0x167456885c90b8e 0x146c2b38a4b14b6 0x17c410b88750a6e) (w 0x1c6c46a8aa91166 0x8c42e830f11e2 0x2304164882e83bb 0x4443d087d71612)) (q (w 0x77445e824f0efa 0x2eac1aa82bb0d06 0x85c2a08547061e 0x23c42eb802310ba) (w 0x1d1439987490dea 0xb1c1648272879b 0x9ce2a085470576 0x186646284bf0ccd))) (q (q (w 0x150c2a384ad0ccd 0x10b6216828e8ccf 0xc3418786190f85 0x18662a185470606) (w 0x18645d586051189 0x1866011885d042e 0x1f5e02687870df5 0xd3c181861917a1)) (q (w 0x1866011885d042e 0x1862584c521111d 0x2c2430787490dea 0x2aa445985f104e6) (w 0x217417c882f0bd2 0x208230ccaaf0046 0x20862a185470c0a 0x1d6a38ac715069d)))) (q (q (q (w 0x1b8c2fb816d1556 0x2aae39e871b0e92 0x12343e1831514f5 0x10243068b59123e) (w 0x280c1cc8aaa96e3 0x10fc44e8b71108e 0x1af43098217111e 0x183c39e88f10e92)) (q (w 0x16c433a88c10bce 0x150c2a0825307fa 0x22a40e481c304aa 0x22cc2fb88150a46) (w 0x8c42e86191552 0x16944e68bb68733 0x4641aa87a10606 0x8c42e8217020a))) (q (q (w 0xe6658f83988233 0x150c1fe866f0b61 0xe644628baf0a82 0x70c30c825304aa) (w 0xe6644780230392 0x2bca30cc2cf0f41 0xe0c27949cd8266 0x96c303829a975f)) (q (w 0x224224827b108e 0xd3c0828303018e 0x273441782c90ee6 0x183c3a486f50d32) (w 0x23042f881a70bce 0x16b4335825904aa 0x217410b81c90386 0x146455488b30046)))))))) (q (q (q (q (q (q (q (w 0x273658f88a90732 0x22a44e68821155d 0x11e447149cd963e 0xc0c1878bd0978b) (w 0x2cb62578b2c979b 0x273446283cd0e79 0x2ac0818258879b 0x10d441782870a66)) (q (w 0x175c1e6860f0bd2 0x70c0d28b2d13e2 0xe6428c81c90fea 0x231455488b30bee) (w 0x2ae011828d139a 0x2aa41d481030729 0x70c129828d139a 0x2ac21a81c90046))) (q (q (w 0x17042de89988207 0x12340d2cb210c1e 0x20540b6810304b3 0x17dc1cc85190156) (w 0x23141878aa91166 0x2ae011885d139a 0x2054246816d1641 0x16b42d7824f09ba)) (q (w 0x43445488bd0efa 0xd544ca81dd020a 0x1d1437a87331756 0xe6410b87490e7a) (w 0xc3c55488b30bee 0x8c42e89cd118a 0x22f429988148207 0x23c43ad858f02da)))) (q (q (q (w 0x4241aa86ed11aa 0x20bc2048a8b0f42 0x17042f385e91182 0x146410b81030c1e) (w 0x2aa445985f70732 0x21744e688c5061e 0x2ac3e141038046 0x18344b540ab8206)) (q (w 0x12344678adc8207 0x2aa445985f70206 0x1cf447880ab108e 0x7240e182550b5a) (w 0x85c1a782bb0732 0x2734462802310ba 0x28d20eec7490dea 0x15042a382bb0592))) (q (q (w 0x10e458c80be879b 0xf3413d808912d7 0x178c133882f0bd2 0x1f0c08c82a304b6) (w 0x16b40ee8303062a 0x7240e1825304aa 0x17dc1cc85190752 0x8c42e8aa91166)) (q (w 0x211c30689cd118a 0x1d2434c86f50156 0x99c59f86828233 0x8c42e85410a8e) (w 0xa7c15d89cd118a 0x4645e68355069e 0x1d2439e86f511e2 0x2314011885d042e))))) (q (q (q (q (w 0x2ac423860d139a 0x17a41f8882e8233 0x146408c860e83bb 0x2aa445985f70732) (w 0x211c0ee89cd118a 0x10b2055caaf0156 0x1d245558b210dc6 0x4660b6830f0bee)) (q (w 0x223c21f827d1139 0x7240c6818b0086 0xa2a0c5c0ab1552 0x20bc0528bed05fe) (w 0x41409587a10b4a 0x110444e88a9018a 0x7340e18521087e 0x2aa445985f1042e))) (q (q (w 0x67c0d0802310ba 0x8e44780ab0316 0x12b43338b590689 0x243c30281cd0392) (w 0x62e02184388157 0xe520cfc6c90e59 0x184c31741a18086 0x77605282848387)) (q (w 0x143c4238165134d 0x3d62a2854301ea 0x1df212ac2f91029 0x27c06042f980a6) (w 0x484510833c8733 0xfc602480c4879b 0x672216c30f0dd5 0x1041ca45ad8d72)))) (q (q (q (w 0xae01581628ccf 0x192a341c25f04f1 0x1c8a248c4910ade 0x5ac34546b98d1e) (w 0x8ac1a746eb8d86 0x1854223862c8e5b 0x185c161862e932b 0x28d60ea88e4939b)) (q (w 0x233a545c6131401 0x2aa62f385ef0fee 0xd3a557c7f71515 0x2c9256ec2cd044e) (w 0x1afc3584b19858e 0x18b41d985989643 0x1ccc39f88d90a96 0x2c840bb43b38e8a))) (q (q (w 0x1b1a590c56d0c5b 0x292a592c3130612 0x4441a84a4b9372 0x22f433a851e965b) (w 0xd745f6889c967f 0x27406c4bcd9182 0xfc01d80fd017a 0x7340e4818d001e)) (q (w 0x484579409d875a 0x23c44fe87c301b3 0x2f342f3860f0e7a 0x27207ec85d0bde) (w 0xf3447c8a210fae 0xa7c1a48121095e 0x3f444e860d0542 0x7340e487f504ce)))))) (q (q (q (q (q (w 0x134035409d8c86 0xea40e48b7b017a 0xeb44d480ff1222 0xd1e0e481cd068e) (w 0x22cc05f804f0679 0x2be455580a100d6 0xd1c21a8815070a 0x7243fa81211352)) (q (w 0x248c24686430752 0x23c442e809d108e 0x17bc2f3860f0e7a 0x1ae07e889d179a) (w 0x22cc050c60913e1 0x123418785ef11be 0x27a21a3c85d1246 0x22cc30483910312))) (q (q (w 0x7242a181911556 0x123421a83850a8a 0xd1c45e885d1246 0x27442380fd113a) (w 0x179c307873d11e2 0x1f5a04ecbcd0bde 0x27440a80c51442 0x4ac30c8c14813b)) (q (w 0x1ac3e1809d020a 0x183c3a486f510ba 0x1ae2f78bcd0bce 0x276181832f0ffd) (w 0x1f0a035cbad00d5 0x3f624684af11a2 0x31451087ed0df5 0xeb615d8b18868f)))) (q (q (q (w 0x108c2a2c027018d 0x8bc36b46198146 0x48409987c30efa 0x1ac41785e9020a) (w 0x8bc17c80be8faf 0x1bd42248bab0112 0x17bc2f4860f0e92 0xbe62a08547075a)) (q (w 0x1cc4041891f0691 0x288406087930df6 0x7340e487d7018a 0x2cfc306885d0c86) (w 0x72659086508107 0x1f5c03582f9105d 0x8ac1398baa839b 0x1d2437a81cd102a))) (q (q (w 0x17bc2f4885d0c1e 0x1ac4178083108e 0x73615d851c8107 0xd7444e8083167d) (w 0x2272041c8a91182 0x1cf4478835d16e2 0x20bc2f4860f0c26 0x21742f788a900d6)) (q (w 0x38452142f98106 0x19341a883d1088e 0x211c18789230892 0x18bc4db83b705f2) (w 0x23c404186130592 0x1cfc39e86f511b2 0x14dc42e860f0e92 0x20bc2f485ef10ea))))) (q (q (q (q (w 0x147a041c8a900d6 0x285434642f98cf2 0xeb614c8a210182 0xeb2053c0a70ea1) (w 0x1cf44788135013a 0x17a417c88c10c1e 0x2762f7806b105e 0x288406087930d19)) (q (w 0x4d404e889d018a 0x100c0278a46813b 0x135c508867b017e 0x112422e808909b2) (w 0xea41d187f50c62 0xd1a1d1c1350bd2 0xb543d080c10122 0xd7444e80fd0746))) (q (q (w 0x2364478809d108e 0x184c307873f0e7a 0x20c09a82f91182 0x22a4035882f0bd2) (w 0xa4076406b8bde 0x208433980aa8053 0x1ac462835d113a 0x14ac12a406b9152)) (q (w 0x20e035888f0a32 0x276035852b111d 0x22f2055cb0900d5 0x150c44785271452) (w 0x146445480230a82 0x43460a40fd80d6 0xff43e1877d04e6 0x1bb445e85b51286)))) (q (q (q (w 0x3d444788d50a4e 0x150c1ae889d0c12 0x22cc45480230a82 0x146404e88150156) (w 0x2174041882f00d6 0x149c45e402381fa 0x2274410866f111e 0x1ac01188c506ba)) (q (w 0x8a42d240239152 0x20e2e384fe80d7 0x1a2a04ec5671402 0xc1436140ab816e) (w 0x8e58f802281eb 0xd3c4d2819304f1 0x3f637a86e30d32 0x9563f280050d4d))) (q (q (w 0x2e0a139c1290731 0xf2c2ce4115822a 0x184432542f987a2 0x166445d43478c7e) (w 0xe8e117859e86bb 0xb6616c81bb0dd1 0x144a1d4c3310539 0x51c0e743ad830e)) (q (w 0xa7414f8327065a 0x7456243cb8046 0x4840998766803b 0x53c16282768a3b) (w 0x14de30d8a948a3f 0x2cba2a0c56d0ca1 0x53c46d45438632 0x1394441454784ba))))))) (q (q (q (q (q (q (w 0xea22cec52d0aee 0x4ec39b43a98c0e 0x192e16186828277 0x1e12341c0790edd) (w 0x19dc42b468d8242 0x19e445746e98cea 0x19b433588568df7 0x1cc437d88628e63)) (q (w 0x1df6022819a8df7 0x1e860a782d104ed 0x92a3e1c25f0e6d 0x15dc4f4424b8aee) (w 0x19823ebc60309ca 0x140a3f2c6070662 0x19d4418450382da 0x159c09d47f59052))) (q (q (w 0x76c0ce413b8c8a 0x274c0a28a50833b 0x212c46582671346 0x13b2322c0231066) (w 0x14b427647ff8bb2 0x1c9e0578726902b 0x2052410c22b0b3d 0x8c195481589ca)) (q (w 0x73e01181ce8657 0xca2417c02312f1 0x8c4ce43298046 0xb9601182e4908f) (w 0x2742170c02305c1 0x8c4a5485d8046 0x223e011894e90eb 0x298244ec023144d)))) (q (q (q (w 0x8c53248a98046 0xb8e01182e29167 0x21ca45ec0231355 0x8c00648738046) (w 0x78e01181e2801b 0x4a11dc0230475 0x8c00b40138046 0x21460118850802f)) (q (w 0x2bb2173c02305cd 0x8c52f48c18046 0x236e0118b14918b 0x3da16ec02305b9) (w 0x8c5e440f78046 0x250e0118a389223 0x21e243fc02310fd 0x8c4e748798046))) (q (q (w 0x253e011899a9297 0x1e6a011c023135d 0x21724bcc129026a 0x343a5499b8cf6) (w 0x4f609e8736933b 0x1cd239bc30b0d8d 0x1c424d1c00d002e 0x4c39c49ab802e)) (q (w 0x26724d7c00d002e 0x273e00b899d8026 0xd9c1b682410655 0x27a616f887e93a3) (w 0x1c0e00680170e05 0xb7c195887f06d5 0x274633689d105de 0x6ca493c11f124d))))) (q (q (q (q (w 0xc9c43f4a2782b2 0x27da514c36d06ce 0x28a416f88b310fe 0x1a45b0810093ef) (w 0x3400989aa80d3 0x25f40e9834e9357 0xb143634a2984f2 0xb3c3c54a39857a)) (q (w 0x5240a2828694a3 0x85610a810094bf 0x1a364ac868d0f35 0x47608b811d0ec9) (w 0x4743c281270ecd 0x8e412281ce8ecf 0x1aae355815292b3 0xce619f8339039d))) (q (q (w 0x8a530c3dd0cb9 0x4c00c4023911e 0x1902532c00d002e 0x25c43ea4a9583ca) (w 0x2a3a3eac149028e 0x4cc3b2497184de 0x4c38147658256 0x268e00989a28e07)) (q (w 0x5da193c327039d 0x904194417783f2 0x22a20fccbf706da 0x7e417782df10fe) (w 0xcb419341f98cf2 0x22a62b6864c864f 0x182c5e58a0f1265 0x7e609081f89267)))) (q (q (q (w 0xd3a562c1db04f1 0xb72542c64d150a 0x2a8c1a742dd8cf6 0x1f7e29887de95db) (w 0x238c29985530ffd 0x2be609080c08fff 0x143a584cbe30a25 0xf2c45e4b15941e)) (q (w 0x6c258cc26713a6 0x5644eb4b1f96ca 0x15ee2bd850e9643 0x9a60e789c504d1) (w 0x16da597c3fd09bd 0x159c4dc45818b02 0x154c29984ee967f 0x144026871096c3))) (q (q (w 0xf9e2a583e696e3 0x11fe238847f002d 0x19325bdc22f0edd 0x180c39241fd83fa) (w 0x11fc4ce47258b06 0x11f44e7447188e2 0x256458f447f88de 0x1f7c13688dd07ba)) (q (w 0x2bb23efc17f151e 0x109c50048dd8626 0x26762c18392884f 0x2a3e37a86991451) (w 0x2bd2576c2ed06f1 0x1ae42a74b1f8aca 0x2eb62ab85b68d73 0x137a5e4c3dd16c9)))))) (q (q (q (q (q (w 0x9741e24bcb87f2 0x2f461098298979b 0x24ce0bf8af51266 0x90e1218237039d) (w 0x242239bc3050e6d 0x2caa5e9c48105ca 0x2d843fc4bd5862a 0x5442a34b61828a)) (q (w 0x78e10381e28a8f 0xcaa5ebc0410725 0x2f763308bdb8282 0x187432f83e11289) (w 0x2f8e2b387c4928b 0x23025f2c7a104c1 0x29e44054ae395c6 0x256c43f81b097d3))) (q (q (w 0x22cc2c2874c92b7 0x1614287474d97b6 0x204429488b497d7 0x256e4a5895a97e7) (w 0x27638d88f10139 0x144a104c2091425 0x12a421d4b15962a 0x1d4a07dc10101f6)) (q (w 0x10ee00b800d0026 0x180c0e7894b17d5 0x2fae2ad81ce9297 0x73a329c60b0ca5) (w 0x249448b40cf819e 0xd8c0ef84ee97eb 0x2cde2968b3683bf 0x2772074c1ef01d1)))) (q (q (q (w 0x1a4451c41ef8b16 0x158419c80ce8b17 0x17641b140cf8c7e 0xed426743398c72) (w 0x7be4a281ee876b 0x275a267c2ab05f5 0x13ca4ebc561152a 0x161450941e583ca)) (q (w 0xd0c10a884e8b0b 0x213e0a78278842b 0x9ea4eecbf51381 0x1c5612e830f0e2a) (w 0x27d251cc38f0a25 0x17e443749f584ce 0x21be2f78afa8bf3 0x1c9a4d8c5e71361))) (q (q (w 0x17ec1ec47278c02 0x2a560a58b6087b3 0x2b6222bc5e908ad 0x179c6044ad98c16) (w 0x296e28d8a5a96c3 0x237a501c5231405 0x17fc5b748df8bee 0x140e2ff850296df)) (q (w 0x12424f9c5eb13e5 0xb8413444918bee 0xb7609782dc84d3 0xf8a170c5eb1609) (w 0xa3437b43e38bd6 0xf3625783cc8def 0xf9a007c00f00d1 0x17dc04e40698a72))))) (q (q (q (q (w 0xf9e52f88bc813b 0x7d23fdc5e90ff5 0x14c43ef41f582e2 0x4ee323813a8fbf) (w 0xa02fc10700bd 0x17ac47d40038c02 0xa2c2438b348c8f 0x3a054c2f70152)) (q (w 0x17fc0fa400f874e 0x33e17280ce83eb 0x18f4320862117d5 0xb9624f8bd48517) (w 0xbde2e885dd0545 0x177614887210a01 0xd420cfc19f0ae9 0x148c40b457593ba))) (q (q (w 0x2ccc5f447218a36 0x178414e48bd94f2 0x2d4459b48fb8ba6 0x15744a549dd89ca) (w 0xaf44be455d92b2 0x146c44541b98372 0x187c31c494b9122 0x154c4ee8b62960b)) (q (w 0xfd426b4b338a5a 0x2d463a688fc966b 0x219e30e886711d9 0x73a1b4c23d06d1) (w 0x19c0804be98306 0xdfc2794beb8966 0x74c2cf4bf58abe 0x78c1b64bf783b6)))) (q (q (q (w 0x6ec19241e386ce 0x2bfc1e985168377 0x11cc2418a64864b 0x5744f04487890e) (w 0xf0420d4a6589ca 0xb0416886c695ff 0x2fee12f827a97f3 0x89e16282270e29)) (q (w 0x2dc2148ab90391 0x72618783d9134e 0x1662214c3d70a2d 0x5c1bb47158a4e) (w 0xe0c1bf83af0026 0xa5fec4231573 0x102c55c4003829e 0x9412e8002829f))) (q (q (w 0x120c4e74003851a 0xab417d4bff88e6 0x8ac10f86b485f7 0xf645d589a7016e) (w 0x23a10fc6e30dea 0x1a1615a86850d42 0x1a8618f81671349 0x137c2a483e51041)) (q (w 0x18407d48218c72 0x300e045869081f7 0x301604a80a30e75 0x1cd400c82c708ad) (w 0x18e03180749813 0x2ae203ac67903c5 0x7c10f41e38fa6 0x9742f4845704f2)))))))))) (q (q (q (q (q (w 0x1b8c1ec80af0d32 0x2de05b8a90843f 0xa4c327842b0275 0x1a4418c861b15a2) (w 0x97405b88f10a8e 0xdec1bb8bbe8857 0x3400b8a91875e 0xdc41fc801315a3)) (q (w 0x19d423c84df0fa6 0x2b5e3648ad6981f 0x3046045808d0d21 0x2fe2609c03104c1) (w 0x102c20d4bf99822 0x2f6c4a24c1188e6 0x305e1ea85b6928b 0x253a4eec52d13b9))) (q (q (w 0x1e3a4a7c2ef0656 0xd1260dc837058e 0x2ae21a2c1bd0382 0x1ffe47187ff0c3e) (w 0x222260ec135181d 0xac2104c1f887e 0x23042c0402b89e6 0x2d3a210c2df1166)) (q (w 0x10fc44a44f3894e 0xa2e459828a8b03 0x308623984830d65 0x2c844ac896d039d) (w 0x14cc2a985d90c42 0x11e454a88e30ffe 0x2a56602841c92db 0x2e34253885115a1)))) (q (q (q (w 0x21465e1855f08f2 0x2ec447f894905f5 0xbee23c89090816 0x18e1d5804900c5) (w 0x11e4568c1350fa5 0x238447f84ce9763 0x135409583d71766 0x145a611c4b10fa6)) (q (w 0x161c0c28c25871e 0x161e5c9894a830b 0x2e623bec2170ef9 0x252e31e841d0576) (w 0x29be30f8a6f1821 0x236a5c9c3af06f5 0x12c439248db826a 0x2e6621e8c1e8e4b))) (q (q (w 0x8fe0de823f0041 0x8210cc21906a9 0xc4c10c402180ce 0x307e29588888433) (w 0x27255ec6111579 0xa0c3e8409d82da 0x22c04680028507 0x6ee10081ba984f)) (q (w 0x23c45008abd14b5 0x2af63a287330e7a 0x296c2a485350671 0x29458c433989ee) (w 0x30ae55b88c29853 0xd5a032c065047d 0x1a1211fc2cb0442 0x19dc06a42cb803e))))) (w 0x1ab 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,1805979735667294212),(6,119860593524869),(7,8191286701821508419719),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(16,4219253766397522424581977686638737),(17,1148518521837527202),(18,1491011),(20,66498188942734347585355909),(21,584376010969020972418928574632),(44,108313439240333),(47,389300641935232441916208542080267184160785),(49,4442283510990026350577335271522436),(50,596749970605233053198351302801),(52,309519165997544756919495245870),(53,292185283740975168139364114449),(54,113260906135695),(57,8191295709020763144340),(58,76472860116356498109776032),(60,8892344050210917433480),(65,108203399286036679835312166),(78,1022576860013929463193736241193),(80,15503966423),(83,14765236357),(84,16980025501),(85,119989097627488584571437060),(91,93696104843578564000686087),(101,287228385649131817761157406740),(103,626473225859519980254772060317),(105,837758051981418645),(106,76473450484245892672528553),(108,15100977311),(114,16846127252),(116,71635791567149200395419796),(122,119687567144360528807575596),(123,9335065917328345809041),(125,4564012633351515192303627992703111),(126,71946858883413538964472055771764768809),(129,122060220588198),(138,11806353092076256960529),(140,933445176853336177676560818217),(142,88521356574736),(157,8377635460247557398709697350615090),(158,1022658462838857901531946696754),(159,138554573168781),(160,140204712665261),(161,1148550411231920335),(167,14161658053),(169,1315075283132653572),(170,75867068865325044331724948),(177,810742502202318980),(183,38387674885799675508809757),(186,262460819745340580137078677510),(187,10847144917140509089798),(194,9076838540037728886919),(196,819750800968704134),(197,1108003719927357575),(198,1035923583082487942),(199,1035927981531652230),(202,4685909879624235917343),(206,89464532510091380156342280),(207,311994441502579288907440308268),(208,126457663250599),(210,38387748672791914205339686),(219,140754468610253),(220,51177630760661017107759202681168740358),(221,311994441502403637526588129310),(225,14020097521899197530172),(228,4259864304158117591572888042621919925507555368),(230,851262250169065525),(231,102266259734690),(238,12617949362),(239,8707908162161353302184),(241,9445746396616359190688),(242,1062973770028261549),(243,6383316631413488566420),(247,633902378470275652120437309614),(250,108210298305266000844955695),(252,9335065917327406284959),(253,11437512780695877312527),(254,115457101795695838296924199),(255,1387138925356941332),(257,128452426897000134244352014),(260,1044962119425335471),(264,1153045214564843713),(266,631424986754742959874925396127),(268,11806488200064071442464),(270,1441187618040832017),(271,71947041417683515079989255748767375413),(275,314471832996512338944708681748),(282,77379812613877415105822880),(285,869296994543485073),(287,11806208965891655467037),(289,837766848812695697),(293,9445881521099398504638),(298,421969742839352174943318742096617521856516),(300,67402300447992233511542822),(304,419247152002633912475140212974033521770502),(308,77075699505508196780597405),(313,1581213),(315,1387141674136010772),(318,14430027959),(319,13208440776058102145091),(320,92368976379944),(321,12617801780),(325,77380587593326033643094178),(327,1396149973036613654),(331,11437512780696078565398),(332,12752183462),(336,135252682399925),(340,130870721258093759498174490),(346,67),(347,1108009767241474203),(348,12617949317),(357,166648580784930822),(364,307041168638452088749129302044),(366,8892344059559316570269),(368,14020088513050138124341),(369,1139514621721690274),(370,115457101755155196991250463),(371,631417429234200762587020525716),(374,1107994922022486151),(379,138001461469350),(380,13577312602189103489072),(381,9408979012007352598700),(382,9298023808193998979227),(402,5152341178370925285346085134778534),(403,869299743725289634),(404,869299742987010207),(405,1148524020670759074),(409,12953313416),(412,4103685607715065388780024833136569457956413488),(414,1040453574143000708),(418,864796144030818462),(419,7748506937589557275769059312255070),(421,1387190602537803812),(425,14130498728526183006240),(428,1310867),(430,111230030337156604477898832),(431,1157531219388579976),(433,8707908162161353261224),(436,77380144655278989490118816),(439,9371954918370355814558),(440,140754468872411),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(452,12027736546106405347334),(454,114852565098911132782436397),(457,117661570228358),(458,126457663250566),(460,1310877),(461,15053020595190753755202),(463,923326993851793540),(465,111225344855152482161532945),(466,932334193106534532),(468,140200686051506),(469,986377388634980484),(470,74357498236005667501957255),(471,119860593524899),(473,933444573054567718107344601165),(474,37480722203630075017445420),(478,14093884489946423025695),(481,1148536116574019782),(482,11437373174605322534943),(484,12027736547755672788998),(485,1107991623487602860),(486,1040455223410442399),(492,11437553318590417379350),(497,15385147558008279416877),(499,9372053980518184034452),(502,1134986279256858705),(504,10738606215),(515,14020097521897922011165),(519,135254830178519),(522,111225344864159680946511889),(528,5192923329041194462796328870584482),(531,115457101795693092269645895),(532,74357461319990176701268134),(533,2531914614652310703109717544622806953771328973428498776068),(534,2576123542324171682469133957726216),(538,14899929286),(541,119860593524808),(548,468407350286786580),(554,14765711541),(555,1387141674270367764),(568,68010231742057156204273716),(575,9335065932723052249140),(579,139103053660188),(580,990891434696556676),(584,14093884496543895789647),(587,122407650373614628820762655),(611,1153045214564450385),(612,38388006895667805359087654),(615,7084410015749225414812),(625,37783433390982034291671069),(633,77380661420846272550281435),(641,108202919607636518030991401),(643,131407277514886),(648,1071984270166769830),(650,12148088979),(654,123705862897680),(655,11363487112520941248532),(667,14093884494344268242975),(672,14093884491595489198127),(673,14093884494344268242999),(674,108312633966725),(675,421971238626495623837783361260723659489286),(679,1639371844329504812),(680,14094708658021262041135),(684,633902378470248625024578281678),(686,2854842513474000280329566383196065650500247714),(689,1135039063399170220),(697,13503521126143398363182),(698,2576153250165031468994611160285204),(701,74357830281905344559308966),(703,9445872500153832145056),(704,17046683735),(706,1148545463831945391),(707,16108011625),(709,2150098845719558045365482201071620),(710,1144046262788145326),(711,115466288296759797763022903),(718,140203907670214),(722,35667148894162008299274269),(726,11843278096073809494024),(743,126035018231867610875183154),(750,2393581855892524201324165458182182),(764,1720444884026613847),(780,14765260933),(787,9076816018191502762162),(788,1144052860663316666),(790,262474118076930293647676858374),(802,9297825615172019339316),(803,34714098371530974360876913147404806476809793323014),(805,11363757363134139375652),(808,1720444884026638398),(809,1071984270166646950),(817,1153061708313116862),(818,14093884498192089202719),(819,126457663250575),(830,38387674885799676314124319),(833,596755107654527193536763691024),(834,126112335646474244),(835,35062685984358542472372253),(836,1769950938648330244),(837,1787965337157812228),(838,88517128732700),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,12147966099),(843,126035128903311657187844116),(844,3547445),(845,3137845),(846,3481873),(847,3547409),(848,93696437024583479422476329),(849,3318037),(850,3252503),(852,3547423),(853,1747420847360221188),(854,3252517),(857,1008926177124515936),(858,252559716987521837668862312452),(860,33853944816841031409844268),(861,3481897),(862,3547433),(863,1769972931565568044),(864,126035017979635242799349786),(865,1783483730447679532),(866,14352044320389790793794),(867,1819512527466643500),(868,1842030525603495980),(869,14499618272979467206722),(873,472947198717380411732334477332),(874,3121461),(875,38387674885799675508817951),(876,314474553264218049226603929629),(877,1153054010859307153),(879,3137847),(881,3547447),(882,14942340130748496445506),(883,1787978535861379090),(884,1157564208629153856),(885,17613609726801645310645872814238875652),(890,3547457),(891,968382783818113156),(893,1157564200911634496),(894,15436415081),(895,14610298737421724516418),(896,80273342496875),(897,981897982156013608),(898,729663412976517192),(899,864771401797632064),(900,3383639),(903,12950091770787864870978),(904,1134987379439861884),(905,3514721),(906,13577312605488510795849),(907,1143994578694602878),(908,1080944183911415920),(909,3383655),(910,3449191),(911,3481959),(912,131952670482535),(914,1148557008704381135),(915,1396163717401862163),(917,963850593599782998),(918,11806425149670295044137),(920,1157565308946088000),(921,3481969),(922,819735405523927094),(923,14905446628856175190060),(924,1035908187637710950),(925,1008886589873487968),(928,3121529),(929,14429905059),(933,810728206269186100),(934,9408979015304142626978),(936,14765162629),(937,80273342496840),(940,7261870196599025378302320429162534),(941,11437553318590417354790),(946,123705862881296),(947,88512699531280),(948,139103322169492),(949,111225344864159681416273961),(952,1044935730206638215),(953,35667591791666760671166496),(958,10921269704093625294886),(963,12148015251),(964,123708011249797),(969,118209782030471),(970,1134992872366907445),(976,11363433064927097757716),(980,17047142519),(986,14362787959),(987,711649014467035166),(993,1022575349041176426090307477557),(997,1753185),(999,131947905556497),(1001,1153045214430617760),(1002,17114095670),(1003,140203907670182),(1005,8560329705973257527462),(1006,1613957),(1007,8892371092701952942242),(1008,77380144799411770892746909),(1010,9445881521098123124919),(1012,122060220457095),(1014,122060220211335),(1016,35667591791665111068221478),(1018,9482765963555997745204),(1019,210564396515432),(1021,38388006927208945669283871),(1023,9445872508950931947689),(1028,4686035992508094652447),(1034,132506990731460),(1040,500938184535555203279730292714988961800233),(1041,76171218831155811610493076),(1047,9445746390018014355616),(1052,999887088878043199),(1053,9445818464106941522125),(1059,9298240004618700030085),(1063,93091568025196665124528169),(1064,1148557008301572289),(1070,77380144655275140729553056),(1075,1153061709319733421),(1077,11437553330685045284895),(1079,1720444885033402462),(1080,1148518522240155807),(1081,1148518522240204962),(1082,105015844151461),(1083,35667591791666760805482528),(1084,1013429776952729733),(1086,314470321470415540720478142508),(1087,869296994543542434),(1088,92368977051688),(1089,9408911461862038323398),(1090,8855473082259450224692),(1095,1148522920622260386),(1102,77380144655277889642840224),(1108,115457101795695841719599151),(1113,1139516821281816738),(1118,16107503721),(1120,1085473625552068770),(1122,9408924972108614082722),(1126,11806208974138932191261),(1127,14093884498194169839678),(1128,14093884498192558907423),(1129,7261870196598804012851693875413014),(1130,3383607),(1131,14093884498192760234015),(1132,3416445),(1133,9335137992515241042082),(1134,945882908765622199109221318703),(1135,14093884498193834369086),(1136,1153061708313116883),(1137,1153060609606951132),(1138,262470492037476332793191841836),(1139,1153060608667254932),(1140,11437512784544503603222),(1141,11437373172956055117855),(1142,1153061709319864540),(1143,140202632470738),(1144,3383679),(1145,314474553190408551085338230815),(1146,1067452076055724084),(1147,1153060609405583580),(1148,15100797064),(1149,15235268791),(1150,1148557007965921468),(1151,14765670581),(1152,3121473),(1153,7084252354570109820981),(1154,106113677393950),(1155,74773233664030),(1156,1148557008301686972),(1157,9408852909568585900192),(1158,1148541614803132575),(1159,17114521759),(1160,77380587633858430155210914),(1161,206716105719907),(1162,2548021),(1163,1720444882952634419),(1164,1044935730676441223),(1165,140200014946463),(1166,118210252169394),(1167,1108009217821393055),(1168,1139537163991171100),(1169,14093884498192558989367),(1170,3137857),(1171,106113676853276),(1172,2629943),(1173,9999646748),(1174,135802303979668),(1175,71939646596776409890603142),(1176,9999810612),(1177,1144046262251085993),(1178,1153060609002799292),(1179,1724914395572043808),(1180,9335178524913699397813),(1181,999905232900317326),(1182,292188912289551139880153907217),(1183,14765711508),(1184,9371954918371362455710),(1185,77380661434355418943291554),(1186,77380661434359818600587426),(1187,87421711712392),(1188,16980263069),(1189,6247616059698611058846026351157298),(1190,3416373),(1191,77078356160951919358484642),(1192,38388006850631808615448607),(1193,810736450055700532),(1194,963858837386477632),(1195,88521222914112),(1196,1085469776657326242),(1197,70126220802707540153802888),(1198,3449209),(1199,3088705),(1200,8892402627796626940069),(1201,810733703222796349),(1202,123705595429000),(1203,123709488152735),(1204,14093884494344469831742),(1205,74357424376962983069483156),(1206,9445872508951267188848),(1207,9445872500154973159629),(1208,127005875314835),(1209,140204712927420),(1210,11806353092076257116189),(1211,1144045712428294318),(1212,106113677393948),(1213,9445818439365110866080),(1214,51177630760659505729110241412768743430),(1215,38385793119740276106379296),(1216,1044959371518451845),(1217,38388006990271438369030204),(1218,122060220809399),(1219,1441240395807162416),(1220,14094073989),(1221,314474553190408538990710325280),(1222,122060220588179),(1223,16980263117),(1224,13540387581146570522690),(1225,2271904730338006202848682145497134),(1226,14020088509751603486811),(1227,9445881522749001547998),(1228,38387896201690914952200230),(1229,72846082535909922618753184),(1230,9408915964910768808070),(1231,15385147574505182036028),(1232,11363716799950899028004),(1233,981897982156128310),(1234,11437512784544503603238),(1235,11437553318590417379366),(1236,628940642424331266672850886798),(1237,1135026966690889852),(1238,9224412492627606724791),(1239,1035947774888738918),(1240,1711437685778645084),(1241,1153060608667254963),(1242,5132058759699407531524040141357188),(1243,14020097521899197399100),(1244,108203399286036679835312198),(1245,1720453),(1246,17047535735),(1247,287221736446443471758726299680),(1248,287221736446443471758726266900),(1249,9445818464106941382829),(1250,1148555905367113890),(1251,1107986125593821247),(1252,520014597561169297226174272228399463759921),(1253,277331515939624790701357154348),(1254,14020088509751603191861),(1255,981897982156111924),(1256,9408978994411810865312),(1257,99517749108884),(1258,79172421296209),(1259,9445872504003532390573),(1260,1153045214430625985),(1261,11437373174605322436639),(1262,8892393620046341374120),(1263,14093623317),(1264,127558516768901),(1265,8855148793948214386743),(1266,8744747577974843482260),(1267,135254360342623),(1268,9334921799940844101794),(1269,1212449),(1270,8191075032088595030158),(1271,93696104744499372399837215),(1272,16510599383),(1273,14020088513050473570349),(1274,12282404997),(1275,77380587377132908953485472),(1276,8302025743298712887456),(1277,14430011540),(1278,14093884498192089227295),(1279,9445818464106941358256),(1280,14093884496544566927454),(1281,10920936392637465042952),(1282,633897844481704544924962390160),(1283,9076811512392852299974),(1284,135254360244371),(1285,118210789040275),(1286,76472859994752709356159124),(1287,1144046262788087982),(1288,999917325514866823),(1289,1071984270166646959),(1290,11208491143),(1291,14161526967),(1292,9445818456959444705440),(1293,9445746393866908729503),(1294,9445818456958974943392),(1295,128107198849172),(1296,1310853),(1297,13154549853),(1298,77380513828852892863684768),(1299,1044931882184417416),(1300,3568538478916091037698768639644746277009375238),(1301,1153060609606820028),(1302,11806425149670160670752),(1303,15435898921),(1304,9445818456959444811983),(1305,1153060609606951100),(1306,2150158270771006118243477641109550),(1307,9076843046387410083975),(1308,74357498236005668105797767),(1309,14094467253),(1310,124806717800596),(1311,8781690634858913120422),(1312,14430011573),(1313,262472305979671133941301526556),(1314,123709756727494),(1315,8191322755907495968900),(1316,1085494518219325606),(1317,63477898215840277688793395428265082942),(1318,127005875388551),(1319,14093884496542821785631),(1320,6198808639032118452264),(1321,9298023808193663434908),(1322,135252212621487),(1323,2576145825245690521095919175467039),(1324,140202833797330),(1325,13577375657532561612848),(1326,1153027619761283232),(1327,12148039828),(1328,77380661420849020725223623),(1329,139103322128532),(1330,127558852354181),(1331,1135011022027219100),(1332,9445881518900173586611),(1333,1108016365787996358),(1334,115458654150789),(1335,1153060608465928411),(1336,14093884498194169970750),(1337,9297978754048064987190),(1338,9298194926832661831741),(1339,1134992872836702269),(1340,16106987561),(1341,1720444884831944766),(1342,933445177517486532621052477519),(1343,864795044384989340),(1344,819741998432395327),(1345,8560329705974398263431),(1346,4259940559476217273453168278638742062718500924),(1347,108202698242201285109932073),(1348,292173496529775496914805170198),(1349,14093884498193834369118),(1350,981897982156210240),(1351,589388334651804284785403324724320158236678),(1352,626465669999464011810621931652),(1353,886403455877045606638934573126),(1354,1008927276904005728),(1355,1657386792460812368),(1356,1711506404651393084),(1357,1711436585663029340),(1358,118211393142943),(1359,14020088509750529458235),(1360,6004202366610951594307411742367752),(1361,14093884496544902029359),(1362,103366375415956),(1363,9408979023553701462238),(1364,572025879132880958),(1365,933445176853336168330711982121),(1366,93696104699460627078701094),(1367,314474553264303628067703414878),(1368,14020088509750529499195),(1369,108203214755541699262603271),(1370,77380661380308928101482672),(1371,1720444884563615838),(1372,14631420101),(1373,120960709066900),(1374,7647102322349469094565871585312816),(1375,11806488233050628382752),(1376,108312969494662),(1377,11806479192865621934111),(1378,93091568245876895357747245),(1379,118210252169397),(1380,9076838520244908998791),(1381,14430027871),(1382,14429184071),(1383,11437445232199360462895),(1384,1153045214430617793),(1385,9298167939327006572692),(1386,35667591818709801798221862),(1387,277332120402588641210264829996),(1388,8892375605650314944687),(1389,981902380337037398),(1390,11806479219254303899693),(1391,14899929159),(1392,314474553190408538990576066592),(1393,77380587593311189900599458),(1394,9372080983420290474079),(1395,1204360),(1396,14093884496544365264951),(1397,1004420922859913246),(1398,74356280534697629862477956),(1399,1108012516356276359),(1400,292173496603584993957834391574),(1401,1482912),(1402,130857387352233),(1403,1144052860663341242),(1404,15100797076),(1405,14093884498194169970782),(1406,1153061709319905485),(1407,130306893562061),(1408,42374213577183544972308164667814297758),(1409,93696104915636158038458375),(1410,1153060608667255003),(1411,3088737),(1412,74357498236005668575559814),(1413,1720497661725851710),(1414,9335178533710866424028),(1415,1139548160853287132),(1416,628947895979266973795419013278),(1417,139103322013844),(1418,628947897750361596845895303334),(1419,8191295734861366821023),(1420,9372053975570247336084),(1421,9076834035888882860169),(1422,127558516547717),(1423,127005875314799),(1424,1139538264241578153),(1425,87970863521925),(1426,14905541226988472623148),(1427,126458804101254),(1428,1108011966600462470),(1429,14093884491596093440062),(1430,11806208975238779346961),(1431,9445818456959310102673),(1432,1085495068713197741),(1433,76473450461724047050178728),(1434,8302034753246746378385),(1435,132506990731428),(1436,16510542022),(1437,14765711556),(1438,1153060608667295932),(1439,886403456061535570322036416582),(1440,1126035162276708530),(1441,14765670533),(1442,887312492832915590),(1443,127008023134406),(1444,12953313428),(1445,1114245),(1446,118209647952019),(1447,9445881521099398504670),(1448,9408979015305954599074),(1449,1013431976714305617),(1450,14765162643),(1451,9076870068535266394247),(1452,14899929271),(1453,139103322169540),(1454,9445881514501254799550),(1455,9445881516150522241214),(1456,1693422187287814185),(1457,1139543211977179324),(1458,117661570228361),(1459,135252212498579),(1460,77078097838972647616594086),(1461,9445881514501254660255),(1462,139103322169477),(1463,11437445230550093045801),(1464,1135000024628928636),(1465,9445746397715132317841),(1466,135254360342735),(1467,15101075604),(1468,92919471177873),(1469,6641476447008549404721),(1470,14094540948),(1471,1148544913002610895),(1472,15101214877),(1473,11806208975237504303121),(1474,115759001155155279460712518),(1475,226507315118184),(1476,123708817047700),(1477,122060220784775),(1478,1139534415682830529),(1479,11806353092075787255839),(1480,1139543212446990500),(1481,65894242622850078675615876),(1482,11363757332347545362452),(1483,940927524376686025993053708338),(1484,1835095),(1485,1044931881915957383),(1486,93091568047714663261249556),(1487,16980304029),(1488,93091900318791571029073940),(1489,8892375584755768672391),(1490,14698111124),(1491,1153060607928795284),(1492,16846143703),(1493,11806488200064943972400),(1494,9445818464105330507949),(1495,129757540024453),(1496,1153060607928950977),(1497,1153061706366836926),(1498,8560329682331811217544),(1499,968378385771675814),(1500,140204713058524),(1501,140200686051494),(1502,135254091743415),(1503,139103322128580),(1504,1148557009039925468),(1505,140204713017569),(1506,1153060609606951137),(1507,12148162724),(1508,131406002446473),(1509,9445818456959310471328),(1510,11437373174605322559519),(1511,123705729646728),(1512,131403921875110),(1513,9408979012004332454045),(1514,115457101755155197461012511),(1515,117661570228367),(1516,309520677413136735485586300957),(1517,1148557006153965730),(1518,633902378470293669816944828578),(1519,11806208975238779363357),(1520,140204243165399),(1521,8855148793948147605534),(1522,419247152002633912475140212972383449022470),(1523,118209782218887),(1524,8523233532201361793186),(1525,8301967182756507279505),(1526,139103322169525),(1527,170981977915496),(1528,116010624778388),(1529,1080990365681262694),(1530,139103389196452),(1531,13577312602188096577573),(1532,262463237855265752723526688774),(1533,11363716799951167463444),(1534,120960910475412),(1535,1139532215585505332),(1536,1153045212618539184),(1537,122406174444905658178387972),(1538,123155302629472),(1539,127008694263967),(1540,6247432815252508386790799877513236),(1541,123709488013469),(1542,1153027620231053457),(1543,139104395993248),(1544,16980336836),(1545,419250309122047034703644909542538930888724),(1546,11806488200064943783967),(1547,77380144857966263838302384),(1548,1071984270166769847),(1549,7084369465202650300469),(1550,139104395993281),(1551,123152349528105),(1552,1139533865859792992),(1553,633902377437140872257898782892),(1554,74357719596934552620417159),(1555,421967749017621098016838501415330152423445),(1556,1144049557564727458),(1557,1720514703551979614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2534202,get4 s2534202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2534202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd72055c0af0155 0x1afa057c5390a76 0x149c41e435d860a 0xdf42764c2d9092) (w 0x5c55c800d0026 0x16cc1b881b707ae 0x154c126867701aa 0x22e42908894985f)) (q (w 0x20ac29088249863 0x30d621f88529867 0x112461bc43f1049 0xaec23c88e70112) (w 0x30e62a98675167a 0x30e461dc43f1079 0x176c47f8b990dfa 0x154c5cc8479161a))) (q (q (w 0x17443108b10961b 0x2c3c5dc89b314fe 0x484310c55316c6 0x11e460e8c0f12ae) (w 0x2e64586843d0cea 0x2c4c27588e692af 0x19d423c80a5178e 0x2c344ab88e784ce)) (q (w 0x4ac31049579732 0x19d423c8c0f0242 0x7940154621869a 0x2e643108b0c8057) (w 0x2e6458688e712ae 0x18865d8885083cb 0x166421d85491609 0x1d141f281b70e66)))) (q (q (q (w 0x4d4568860f09be 0x224441285670bd2 0x22f42f9843f112a 0x2a322ccc62108f2) (w 0x219c2af8c2305f6 0x214623c8bc31212 0x222a2ccc5991869 0x7942cc88e7887e)) (q (w 0x19e461a45999732 0x23fa2cccb990b32 0x2e6423c89390bb6 0x261a2cccc350b32) (w 0x187448488210576 0x7441da48218456 0x296c3b585f90936 0x22542b38abd0672))) (q (q (w 0x1bd447887331042 0x183c3a4873d0e8a 0x2244412822b0bd2 0x18ac15a843f1016) (w 0x79423c88bd0be6 0x1ee219cc5991732 0x2254082812114ae 0xbd455c8c230fa6)) (q (w 0x2e9c589840b0576 0xd3423c80a511fe 0x10fc40588910456 0x16645cc81e50672) (w 0x13b42ef8bbe85eb 0x135c25984a91572 0x1ee42a483e50242 0x1ccc1728a5b0ed6))))) (q (q (q (q (w 0x11e439e874511e2 0x13f219cc5670456 0x159c38d88f1084e 0xd5a1dac5bf0b7a) (w 0x152431f82bb13d6 0xed4376872f14b6 0x209449888ff0bb6 0x17cc19c860f0bd2)) (q (w 0x224444a822b08f2 0xbd4335843f1016 0x2e640f28535117a 0x21420f2c8e70b32) (w 0xb1c5ef42f58c42 0x1a440558b028673 0x2ae18287370d86 0x25b213fc27f10f5))) (q (q (w 0x27a41b543b58b22 0x218c09a880100ea 0x1bec5cc847905ea 0x2f6c4574427887a) (w 0x18e224dc7eb10ae 0x29bc608823509d6 0x1d426188b30c3e 0x7e409a8ad1171a)) (q (w 0x11e417a88631002 0x109437d84270936 0x2ae45894235887a 0x24243358c2305f6) (w 0xbd65e1856108f2 0x25405180131521 0x19ac17a8c2305f6 0x15842af84791212)))) (q (q (q (w 0xd342c082f59786 0x8d65cc81e5046a 0x214c3f181f90f71 0x4d44fb41f9887e) (w 0x214c41e87e30cf2 0x21ac0fc42fb887e 0x17cc30787490dc6 0x2e640f282fb0bd2)) (q (w 0x19d41da41f9846a 0x23e4026875285f7 0x1ee457c80950146 0x8d421f889105ca) (w 0x7e4307873d11e2 0x2e6417d85e90be6 0xbec44441f983ca 0x23fa11ac5870a42))) (q (q (w 0x2094498815b17e2 0x8d40fc843f05cb 0x7945cc8479087a 0x6e612f81b883cb) (w 0x1a120f2c1e511cd 0x13ac14441f980fa 0x61417142358c7e 0x5845d742e386ee)) (q (w 0x8ec1818c0c876b 0x18f44a582df122e 0x10ec201861f0816 0x225426f848d036e) (w 0x2d4409a8b8d15a2 0x109e3f184790cf2 0x2fc2f180451541 0x304c3a9449b94c6)))))) (q (q (q (q (q (w 0x22404a80a30a3e 0xc0c189860b0936 0xd5c1a7883d020a 0x223415a84f7043e) (w 0x214c11586bd0dea 0xbd444a880b1122 0x1a6439e88f1084e 0x22f42f9860f0e92)) (q (w 0x11e459988250bd2 0x126e21f8b9903ca 0x27c261c12b0181 0xb1c2b0c7970a3f) (w 0x23c421388530936 0x183c3a4873d0d32 0x2ccc41288bd0bd2 0x2e6423c81e50be6))) (q (q (w 0xb8c11a4427887e 0x102c5898ab90706 0x17542ed85e3081a 0x1f8c21388ff014a) (w 0x11e40f284e5087e 0x14c4ad42359732 0x1d40db840305be 0x19e409a8ad109be)) (q (w 0x60451c407588f2 0x1034205837b1572 0x13945318b130baa 0x722171c52f14ca) (w 0x89c22b8763122a 0x20f20e4c5e9043e 0x1e5c16381c91266 0x22541718089013e)))) (q (q (q (w 0x224403a885305ea 0x10fc44687e305ca 0x64423c84f7056a 0x14bc5908b9905f6) (w 0x1d611a81e509ca 0x2be45d83eb015d 0x229a0e4c4091311 0x29640f2c88d0882)) (q (w 0x87e461889b0812 0x2232113c5e90c1d 0xce43cf42358882 0xb962568b5885c7) (w 0x216a17ac7410c1d 0x1c021f5c82d05c2 0x148444644278f26 0x126e29e853b09fe))) (q (q (w 0x40c181848d0ca1 0x109c06245998532 0x14ac44644279442 0x2adc3af895d0c1e) (w 0x17e62f78437091a 0x14f429d852315a9 0x17a420485f88a7b 0xae438045f98c1a)) (q (w 0xac615582b1169a 0xd2215cc787084d 0x8d445383cd026a 0x22c40c382b10572) (w 0x19343af871d0936 0xa8414f830302ca 0x14fc3f9826714aa 0x17bc321860d0a76))))) (q (q (q (q (w 0x1bd4171885a846b 0xc0c3b181350256 0xa642cc84270f82 0x1fcc0bf8971079a) (w 0x249432642a18a76 0x1f043cf83150672 0x14ec29f81210256 0x109c2088b1a8563)) (q (w 0x216a15cc60d018a 0xa8415c81350562 0x17e440981e50bde 0x7964228235105a) (w 0x106a11ac57914d5 0x79410f42a19572 0x59c37541e59136 0x1bfc2308684843f))) (q (q (w 0x1b02158c2b50d16 0x11b420e40c98192 0x12a423684d68573 0xf362598b3485c7) (w 0x109e2598b1709ad 0x143c28680430311 0x156633585588937 0xe841d383710805)) (q (w 0x11bc26a84d90246 0x17e6163867c8b33 0x34a310c07510a9 0x102c531845b055a) (w 0x187c31e846f0c3e 0x16662cc846f09b2 0x1792035c11100d5 0xa8a342c1490296)))) (q (q (q (w 0x12942cc468b8086 0x156c17786408dd7 0x190625387e485df 0x2fa237dc5ef1145) (w 0x145e2728517028e 0x1f9a37fc3231151 0x183421c47018e86 0x15fc52e88b28e5f)) (q (w 0x19e43e984df0806 0x3de07b88db026a 0x11e407b80750e01 0x1c060b687f081ef) (w 0x1cde1e980130729 0x5c1d7837716b5 0x1d061fd88790026 0x1d0460781b70805))) (q (q (w 0x276426c87d3094a 0x1d0609a867908f2 0x18d23c3c4ab16e5 0x220a319c6330b7a) (w 0x25f23cfc5830716 0x27c09c47c18a9a 0x40c07c8349095a 0x90c0d380c50186)) (q (w 0x1d0c14c820710fe 0x40e306829f04da 0xa7c13688750ee2 0x2ed20d3c2990c1a) (w 0xe541bc810300a2 0x21d4137874307b6 0x183414f826d0532 0xcbc48e4103834e))))))) (q (q (q (q (q (q (w 0x167402187d6834f 0x2ae423b841a8087 0x1dc6169884e8487 0x176c3088b0b086d) (w 0x178c5be47e58ba2 0x117e22f839a8fe3 0x6523f9c4410ea5 0xb240ca4813858e)) (q (w 0x185c30a8068832b 0x2086164834e8c2f 0x20b625d84b7139d 0x28fa427c075104d) (w 0x2f1a428c14b028e 0x2cda43cc1450292 0x1024342487b8aa6 0x51443d8a0e90ff))) (q (q (w 0x18242878513038a 0x2c3fe80750e56 0x51c0a58011002a 0x21fe30e887e9177) (w 0x1d439586091176 0x54008800b0ffa 0x1c5c48787aa9177 0xa8c39a830f061a)) (q (w 0x52400a87ab8606 0x51c30480110016 0x114c26a87ea917b 0x16842d18441089e) (w 0x1a1459b85770c52 0x72c0a285270e32 0x4400587530fde 0x1932227c62b002a)))) (q (q (q (w 0x179c30985ef0fee 0x11045f087ea89ab 0x102422784d50e2e 0x18242878565117a) (w 0x2c3a9814b028e 0x1fbc45d80150022 0x51c0088b08889f 0x10fc3f345a18296)) (q (w 0x1d4c383844f1177 0x113e00a80110016 0xb3c3e8892b0511 0x5140a482bb0592) (w 0x236e45d8752917b 0x242600a80110016 0x245620489e71551 0x24543fe8bf51369))) (q (q (w 0x2c204814b028a 0x1faa48ac011002a 0x1124271873505ca 0x29404f874b0032) (w 0x188c1d78b7d0112 0x4400580150c22 0x2c0248ec5e70812 0x11043f584ad16b2)) (q (w 0x21fc3fe88bd123a 0x71448a8717121e 0x5400587070396 0x51c0a487ab0022) (w 0x4400580150e0e 0x128e38784a2838b 0x1824428838b0389 0x2c3a987ef1212))))) (q (q (q (q (w 0x113c28c80150022 0x442838b38838b 0x1fbc22781c50a0a 0x2c00a87531176) (w 0x51427741c58022 0x10fc3a9444f8296 0x4400580150a0b 0x2d6459384388a0f)) (q (w 0x1f8a387c4090c1a 0x181434247ab8a42 0x26dc31887170c22 0x115c044841d08ba) (w 0x540058409117a 0x1faa342c5e90022 0x30240448a630882 0x1cd434287fd173e))) (q (q (w 0x2c20487530e1e 0x1a6446c8011002a 0x1eac30787490e7e 0x7142f884f70bd2) (w 0x2c00a87070e56 0x11ec17f41c58022 0xa243f987eb08f2 0x7143e880a508aa)) (q (w 0x72c0a28149037e 0x4400580150e56 0x17c4555860e837f 0x15bc25141c58a46) (w 0x6fe28381be85ff 0x622b7c3df0201 0x54044809f1742 0x1f8a00cc0110016)))) (q (q (q (w 0x1d043f586858882 0x2c00a80750e56 0x302383c1bf0022 0x183c3a486990032) (w 0x1fac09a87e30a42 0x9742ff81bf0d0a 0x6638387fd0bd2 0x236a383c3d30729)) (q (w 0x5400c87350e86 0x1f4200cc0110016 0xbac14147ab90f2 0x2f1c3e842838fa2) (w 0x660a281490032 0x52633984ad09b9 0x136243fc47b0845 0x11b426c48bb8776))) (q (q (w 0x1f8a484c4a5117b 0x27245d549158a4e 0x24762f38613061e 0xebe23b846d075d) (w 0x52c0a383d30851 0x5243f784d9075e 0x6fc3398019026a 0x1a143f58605095a)) (q (w 0x5400585070e56 0x1fec3db41498022 0x10244f8891f091a 0x4439588010c12) (w 0x1d0c39a80150016 0x643a087ef0ffa 0x21e43a586850fd6 0x524283872b122a)))))) (q (q (q (q (q (w 0x6fc00880150016 0x52e30487388293 0x10a628d856709a9 0x10e2283ca410e95) (w 0x524342c37b06f2 0x9741648af09003 0x183c2f4850690f3 0x1acc220843a8a0f)) (q (w 0x1cd419087b712ce 0xdec1bc84390c1a 0x5241cf83ab074a 0x1434107858c922b) (w 0x146428d87390a26 0xe941bc837d0b22 0x190c28d814b0292 0x23c45658b2a8297))) (q (q (w 0x182439c85070e7a 0x24540a4837906ee 0x52e400814b0bde 0x52c38b86050d09) (w 0x224511414b8292 0x10fc0a48704841f 0xe941cf814b15b6 0x3a0a5c1490756)) (q (w 0x10da007c4b30242 0x4d448545078956 0x1c1608689508b1b 0x188c312855d1105) (w 0x2d3c2bb85310bb2 0x103415b455d8cde 0x19ac2cc46258d2a 0xbe42b5886e8b33)))) (q (q (q (w 0x2c942a086c685f3 0x1a416b862e8a83 0x67431746958d92 0x10da0cec2d70446) (w 0x1caa111c5df0ba6 0xd5a16bc04d00a2 0x136239cc229021a 0x244c280480188f6)) (q (w 0x1adc35d871b0e8a 0x8d61c582348d6f 0x13b214bc16d052d 0x12e420746bb8aaa) (w 0x17ac16489be90df 0x208611588209107 0x242e1e5826d039d 0x17b62f68aef1379))) (q (q (w 0x1cda489c533185d 0x136426e846d08ee 0x24962208894922b 0x10e422683db1571) (w 0x24c63048409067a 0x182428683e10865 0xf741f084349273 0x18241c58a069297)) (q (w 0x255e20482b892a3 0x256e0de897712c1 0x1f6a4b6c4771795 0xbf4076497189ca) (w 0x11405f40eb81d6 0xb3c088835681db 0x261e3058ac885fb 0x2ae24c4c4a5081d))))) (q (q (q (q (w 0x27c3d349b38972 0x272623a841c936b 0xb1c3d389491195 0x27c43f49d98592) (w 0x248c1e8864c90ff 0x22c01988f10562 0x2bc423486ed003e 0x2b841a888831382)) (q (w 0x17ec309825d12fe 0xac616785eb061e 0x2ad2441c10d1705 0x123452349e98cde) (w 0xf541dd89ce93ef 0x24ac20e4a07889a 0x2e22511c45d08ce 0x11b44e74a3986fe))) (q (q (w 0x1c1e3838434947f 0x262a52ac5e3123d 0x281432f498b862a 0x295e0998b2e940b) (w 0x207a382c2290e09 0x28c0e44a5d823e 0x1b8c38e87588393 0xfcc1fc89ce8e3b)) (q (w 0x1f8423884d88eb3 0x12bc08d8471943a 0x137c25287588237 0x25b451f47e189b2) (w 0x4d43f0c7e1143a 0xe4413e4a3f8cf6 0x29be5d984dc94d7 0x1d7a4d9c4bd1365)))) (q (q (q (w 0x17ec32687630e3a 0x179422c86288e3b 0x22cc57142b7856e 0x30dc4134459847a) (w 0x20a44a987e08c53 0xd3441284410fc3 0x43436b4a918c52 0x2a8622088248daf)) (q (w 0x18a408d8ab59052 0xbf43c686d70f5e 0x17bc30787490dea 0x170c4cf411b8bce) (w 0x44417e87730dde 0x267e2f3878d12c6 0x2ad4256812b08e1 0x77a238cc37104e))) (q (q (w 0x20ac31784e50a92 0x1bbc2e185f111b2 0x258c08882fd0ee6 0x46c41a84710f1a) (w 0x207c2f382170322 0x12b42ae41df9522 0x17cc414882b104e 0x267c3b984670be2)) (q (w 0x4444b185e70fa2 0xd4c467455d8f1a 0x46e08d883486a7 0x157640f82170aba) (w 0x200c2ae84710235 0x2a4440f821703be 0x77e12189ce8237 0x20421b84530bc9)))))))) (q (q (q (q (q (q (q (w 0x1074498841e8103 0x139430484090102 0x8d630482348103 0x90e55c85551029) (w 0x1d2c0408235139e 0x200c4188a8314ca 0x30cc295852709ca 0x11c628c87d1104a)) (q (w 0x77a2aeca070869 0x26240ef4931894a 0x267e304840912a2 0x1d2a004c0090101) (w 0x2ad2040c60915de 0x2ae420f499f933e 0x28fc167881e94cb 0x288c20e88291256))) (q (q (w 0x102431789b108ba 0x23d430985e70a92 0x17c423882f50b22 0x23d42f3899f1056) (w 0x20b44774a3f8b22 0x2a0e2208828905b 0x664023876f07fa 0x5b40a6895b0d6e)) (q (w 0xe1440e84ef06c6 0x11c421a8b590446 0x200c4cf882b0be2 0xdfc4168835147e) (w 0x2ad20ccc8250812 0x2ae40cc86b7894a 0x20d4204882c8333 0x1cdc21a495b86fe)))) (q (q (q (w 0x13bc1b1896107aa 0x28fc5ba894b0ba6 0x10240cc83a712b6 0x2b9a0ccc37f133e) (w 0x68e27785b50346 0x179c2dac2f51361 0x11740d1854911ea 0xf4c3a58095083a)) (q (w 0x17c4238894b1716 0x20d42c8899f1056 0x664204837f105a 0x68e1c184350446) (w 0x93c2d4811b0edd 0x164447a84eb035a 0x5bc2f388328237 0x34415687af0c7e))) (q (q (w 0x30c20c892b08b6 0x85c1268959103e 0xbec54140d18fa2 0x1dbc1678b2c835b) (w 0x1a044ab80791256 0x2ea402080d10b66 0x13542b28409009a 0x20cc554848d086a)) (q (w 0x12345238471106a 0x2ae43e8830f1246 0x1d2437a862b069a 0x179c307873d11e2) (w 0x267c41585f108e2 0xdfc1c1882d106a 0x2462068c1990812 0x1bdc387818b0206))))) (q (q (q (q (w 0x40e204860d16b2 0x209406881ad1065 0xe0c0cc8103103a 0x1fa45cd40d1933e) (w 0x23443d74223948e 0x23c4111848d0972 0x20cc2f3860f0e7a 0x34440f824d185e)) (q (w 0x20ac2f884710fa2 0x10241bf882d106a 0x664081881d1572 0x2a0a068c99f0706) (w 0x13408d4103894a 0x3440818a470fd2 0x209423887d11572 0x2a0a068c1990706))) (q (q (w 0x3440d181038956 0x149c41840d1904a 0x1574427411b904a 0xe4a0cccbff07a6) (w 0x46a0d1c59d0086 0x20a208dc46d0eb2 0x11c4413811b087a 0x11b44a889ce8237)) (q (w 0x110441388290812 0x88e1dd8825087e 0x1a1a20cc671169d 0x13522aec5e712c6) (w 0x1ebc41a8321110a 0x10244b383c3103a 0x209421f882716b2 0x11b44e7875907a6)))) (q (q (q (w 0x66441983bb140e 0x2a8441482230236 0xf4c47083c28237 0xc3c574419987ae) (w 0x1c6c4788a4a8447 0x16fc5c243bb8ace 0xeec39e860f0b1e 0x10d440e8385061e)) (q (w 0x156441a8567130a 0x164420583a7094a 0x213c2f8851b09ee 0x16441d083a707fe) (w 0x179c2f789828743 0x207c28c868687ff 0xaec21085b10f1a 0x28cc08d848108fe))) (q (q (w 0x19443088565161e 0x17bc3e883210c9e 0x5ba23fc8330aa6 0x16dc3c68519042e) (w 0x2c3c08d84810b62 0x29ec32886110aca 0x207407b881f062a 0x11fe419855308fe)) (q (w 0x1162240cab31605 0x18144a244598cee 0x19b43028bdc8ab3 0x156633685588b53) (w 0xdba328c38509f9 0x1814553436f873a 0x8d237bc57d0976 0x7ac02d42358a5a)))))) (q (q (q (q (q (w 0x137408d84d880b7 0x7ae55089528237 0x2d1a3acc1590351 0x18345b3476f8722) (w 0x15744a980c08fa3 0x1074419847b0f1a 0x13143a5809514c6 0x20b60518a6c904f)) (q (w 0x209c04a8af90f5d 0x11c4204882d0e96 0x24c2413cb59103a 0x209e20488270956) (w 0x1fb452284ab03bd 0x20a42048827007a 0x15743c641df9542 0x102452c8ab4904f))) (q (q (w 0x106c35b8ab8909f 0x10242f3883317fe 0x200c29980d08d6f 0x140427e816d110a) (w 0x20ac2df85ef08e2 0x2c3c54140d1933e 0x14062f38833104a 0xc0c190893b0f5d)) (q (w 0x22142c7864d103e 0x1cf43b085011062 0x104068871b0e3e 0x2d6421a881d070a) (w 0x2ae43a5861f0d6e 0x2d0c20e841b012a 0x20d42f7840917fe 0x179c41985bd109e)))) (q (q (q (w 0x2972068c99f1056 0x1ebc08087450b1e 0x1d8432683030642 0xe141ef84fd0e3e) (w 0x20c44428103086a 0x2a0a081c82b0bde 0x20cc412850108f2 0x207408185d10bce)) (q (w 0x3442048b750c1a 0x16f42df899f104a 0x346238884f106a 0x2a8441487f508fd) (w 0x1cf447888cf1066 0xc842c880d10bde 0x40e40e884f106a 0x2ad223fc333103d))) (q (q (w 0x123408187af095e 0x20d42f780d10c1e 0x1a0a280c471109e 0x21dc1a78111042e) (w 0x1bd427182cf1052 0x251a341c60f0e92 0x1a0c35bc78d1256 0x48424540418082)) (q (w 0x2df420e8ba5019a 0x175c04a8087017e 0x45c4b18ae08d07 0x2d0c05f845d020a) (w 0x104341874b0146 0xc3c2f7862b0c26 0x20cc0d688248083 0x11fc0e288030082))))) (q (q (q (q (w 0x20d4068881d03be 0x10d41c28471109e 0x140421b86091056 0x1fd45e240418812) (w 0x1f820d6c8290b22 0x716414881f0cf6 0x28aa23fc09f12c9 0x1a1c41982bb0fea)) (q (w 0x71423f878d104e 0x1ebc08184931052 0x140421b85d10082 0x77c204881d0c1e) (w 0x213c41a85ef08e2 0x6b2020c59101a2 0x263c4e7861f1542 0xc5455441038812))) (q (q (w 0x3120d6c48d08e2 0x20d20e2c1df03d6 0x119c1ff41ad835a 0x6b43d786b7059e) (w 0x20cc0e2847103be 0x10243068b750206 0x213c41a804116b2 0x258c084867c835b)) (q (w 0x247c23f87af0f1a 0x20cc0e281ad1052 0x1043068b750206 0x20d423881df0812) (w 0xd4a020c0d1109e 0x314246813316f6 0x258c084881d16b2 0x77c23f878d104e)))) (q (q (q (w 0x10441885ef08e2 0x40e4278835062a 0x40c41484931551 0x213c41a8471062a) (w 0x12bc090811a8207 0x40c3d78aa11052 0x104427834d0cfe 0x2b3428141038c56)) (q (w 0x40c0e2409d813a 0xee41d087368207 0x48430484d71056 0x10244b3891f095e) (w 0x2f5208dcb5b08f2 0x2e1c47883bb159a 0x2043d7882b062a 0x2db453180950236))) (q (q (w 0x20cc0e28aa11052 0x34402088310206 0x102442788350bde 0x250420e404188e2) (w 0x34633d896c8103 0x2aea081c5e70385 0x19a457e411b8706 0x4b609684d6835b)) (q (w 0x1f020e1c30f0229 0x18c431a85c70902 0x1b8c34c88d90e36 0x1d2439f873d0116) (w 0x179c28d860f0892 0x71616a825d0bea 0x17ac1c685c90ee1 0x1cfc46c87490d32))))))) (q (q (q (q (q (q (w 0x7ae2f986fa83bf 0x9d418a830d0c89 0x293c3224353814a 0x183c2e085bd078a) (w 0x1bc446a88f112ba 0xd521c6c5f30dda 0x29413a838d06a6 0x1d446388190456)) (q (w 0xc44183868e86a7 0x104e20986268743 0x284c109c2130545 0x2a92238c60b0306) (w 0x10342f282af0132 0xabe13384e50c16 0x7b4280c0990511 0x60c0e7815f09de))) (q (q (w 0xabc00a826709ca 0x189e133829e855f 0xa22157c60b055e 0x18d60af84ef03da) (w 0x5140a4887b0ff1 0x2ae435d80128c8b 0xa8c15985e50816 0x73c133850b0726)) (q (w 0x16842728ad91662 0xdda159c5790c16 0x1caa1c9c4f113c2 0x61c1c981610a0a) (w 0x139415782b30a26 0xe4a159c60b0b42 0x14340c3837902c2 0x168415784e50a1e)))) (q (q (q (w 0x52c38c450b8c16 0x5861c981610297 0x57c31a841709e1 0x283c32c888f0bca) (w 0x61c3ed84710546 0xabc13384e502c2 0xacc285860b0b42 0x2b0452041618a16)) (q (w 0x13940b082af0726 0x1f5c57b8454855f 0x72c0a487f90c8a 0x10242f282af028e) (w 0x182c272826702c2 0x182c1c883ac8397 0x13940b081cb055f 0x72e0a487f882c3))) (q (q (w 0x584284860b0c4d 0x145c0c182128567 0x72c133860b039e 0x274c15981610a5a) (w 0x182c04c82670c4a 0x99c526409989ca 0x84c4fa814a8427 0x26604c81610a5a)) (q (w 0x99c4e9887307cd 0x84e55c84ec82c3 0x2284159c43f1125 0x182c1c78b688723) (w 0xdd43e14187830e 0x1ca436586bf06e6 0x165c1db81d70ae6 0x2a641e8844703ee))))) (q (q (q (q (w 0xd3c30789b705c2 0x1cfc3ab8a7b0c9a 0x253434c88f10dde 0x179c31585ef0da2) (w 0x264a1b9c2c90c26 0x7dc2ca83d1088e 0x17bc1a78a7b0c9a 0x1cf447887490dea)) (q (w 0xb841db862b1532 0x179c16489b70c26 0xe921bac73f11b2 0x1c0a1c7c0950146) (w 0x21d21c9c46d08ee 0x8a417e43ad84da 0x105e48d8c2887cf 0x1d6a238c12105c5))) (q (q (w 0x17bc2e485bd17de 0x2a141db89908a17 0x17bc2f383ff0c5e 0x184c31884470c26) (w 0x1cfc46c87490dea 0x17bc307873d11e2 0x135455483d10bce 0x12b41d7858c8a2f)) (q (w 0xe2c3f184410fd6 0x643f7857710a2 0x4446d81490ff2 0x52619580150016) (w 0xa52195c60517c1 0x18ba0bbc29302ee 0x75e166834f03ae 0xb3c1a78901136d)))) (q (q (q (w 0xc844cc4573861e 0x1c845f9459584ba 0x168623c8c208b2f 0x16622dec4af16b1) (w 0x48c5f54599894e 0x189631186408bcb 0x150a313c5eb1399 0x12ec0cc45438bf6)) (q (w 0xa2e33b828a8333 0x1dc205bc601016d 0xe2c49c46358bd6 0x17b62f681ea8c83) (w 0x2c62322c53b15ad 0x19dc210465994be 0x14f62f8853c8843 0x5821ddc5f70775))) (q (q (w 0x17fc240416194be 0x19a65ba896a8903 0x2472016c02d0a89 0x17f405545458bde) (w 0x10ae2fd842a8157 0x17f64498521116d 0x1a0e41e85211085 0x4fe09f89e501d5)) (q (w 0xfaa02cc05901d5 0x188c27940eb8a72 0x81428743eb8cde 0x81630185d9138a) (w 0x13ce4d785210875 0x1ade3cb85210f39 0x206235dc00d0295 0x2682365c8930a56)))))) (q (q (q (q (q (w 0x179c169810303b6 0x1cfc46c87490d32 0x1a5423589b08df7 0xe6c30985e700d2) (w 0x2032235c6c50e1a 0x6f4529469596c2 0xdec39787348d8b 0x111c318470d86f2)) (q (w 0x2ab40cb46158c2a 0x11b423b843a8e33 0x1ca633a8b3c8e43 0x1f4c26b83f30cfd) (w 0x25e04b8b548e5f 0x1d2e25788bb1435 0x22623b0c60d1085 0x13ca3b8cb9f00ea))) (q (q (w 0xf5c3ff848308e6 0x154c06a86770b66 0x161c37e824d0a32 0x12a625488bc81ab) (w 0x2702279c13316f1 0x177c27745b384ba 0x1b8c38d88d28f1b 0x2dc23d7c7490e7a)) (q (w 0x257c08a47c18a2a 0x2b3c05541158c1e 0x281451282568157 0xcc41b5836703c2) (w 0x1a4e0a8869284af 0x17a44d08bf903fd 0x102c23688fe8f87 0x1f860528a388fb7)))) (q (q (q (w 0x94a3fac4550721 0x139c2dc4207840e 0xd1420f82070b6e 0x15f436d866311c2) (w 0x81e1f9866f0962 0x183c2e085bf0bb9 0x94e0b685f51556 0x22821a2c8cb15be)) (q (w 0xa3410383530656 0x1f6c3f089ab014a 0x81e07788610d96 0x81c425860702c1) (w 0x29443087a50212 0x81e45687f508f6 0x29ba06cc0d91159 0x81c09a867305ce))) (q (q (w 0x26ac05287fd0962 0x1f1c45687db0fc2 0xd1445b420781b2 0x2d6420489511096) (w 0xc54441838d1142 0x4cc26688610f02 0x81c4658af3026a 0x29413a88190d96)) (q (w 0x22b43ed87e11356 0x81e06c87c70fea 0x25742c78823118d 0x305437686f111e2) (w 0xf0a173c861116e 0xb9c465860514c2 0x4d426986c502aa 0x1e0408389510ffa))))) (q (q (q (q (w 0x261442587a509e6 0xaec15988a10956 0x5543e080c682ab 0x10242558b8b168a) (w 0x81c15988a11482 0x1fd423d80d90f8e 0x22b43ed87e11356 0x110444940c7814a)) (q (w 0x2282063c0c701b3 0x14b424d4155887a 0xb9e2088a58840f 0x17d4307895f1105) (w 0x8bc17e4345861a 0x15a40b484fe85fb 0xd4e1c0842282d3 0xffa1c0c30f12e9))) (q (q (w 0x19cc312438d88ba 0x73c4e289ac8937 0x26e04d8b2289a7 0x1a3a020c0410c51) (w 0x19c44bd44f38616 0x148c56f8aaa8ad3 0x4b623d812c8b1f 0x17d4186810d1279)) (q (w 0x28442b78394821b 0xf7e1ef86668adf 0x59c37186bd0e31 0x16fe2588a188b6f) (w 0x154c210c4210c75 0x177616a84568b83 0x180c2bb84e5040d 0x11b4253858c840f)))) (q (q (q (w 0xbae17580408b1b 0x18a625384b115b5 0x137423683f315b5 0x1c7231dc96d09b2) (w 0x142e187816d0a16 0x141e4c485070025 0x199e272852d1661 0x198630186230cc1)) (q (w 0x582362c67512dd 0xc2c07a46cb8baa 0x1ab4351808f0e4e 0x23e00f81530d5e) (w 0x215a07ac075110d 0x20dc431885505ca 0x17d42f785f30882 0x1020a9c5270c1e))) (q (q (w 0x1dbc0a540998132 0x1ab659f8a008d47 0x298c5b680950295 0x25451c46af8812) (w 0xe7c05183528de3 0x1ab442c876f0de2 0x54c39e871b11e2 0x11dc47f80410bd2)) (q (w 0xe144318a8d0bde 0xcac4c48b75091a 0x1f643068b590872 0x10fc42a84090a4e) (w 0xd4a378c44110ae 0x11b408d435388ee 0x25440518353151a 0x2624546411b8812))))))))) (q (q (q (q (q (q (q (q (w 0x2543b7839e8e33 0x254408d87191472 0x46e20487d90c12 0x18fc1a3848d1751) (w 0x2efc2b388f10782 0x54c43088630e7a 0x17a415d82d514b2 0x27c02084490f22)) (q (w 0x11dc51c88ff0112 0x1bc441b85f50812 0x10fc42a811b10b2 0x1c66293844110ae) (w 0x1a3c28186cd0461 0x1c540fa83ef072e 0x1c6c399854914b6 0x11e42b3863f0dc6))) (q (q (w 0x17443a4873d0e8a 0xb44160886110c6 0x296428381530576 0x52c2f4844905aa) (w 0x27c04a80410f22 0x102442d8089014a 0x216437888370b22 0x215c21f88550236)) (q (w 0x8c638c85270882 0x2a2c546848d1715 0x218452c886312ae 0x24521cbc40914c6) (w 0xc8421a87b30242 0x19fc54688df0956 0x52c173895710c6 0x54c39e88f1072e)))) (q (q (q (w 0x8c453188610bce 0x20dc2c884090e32 0x215408d88590de2 0x8c62208857087e) (w 0x1ecc4b381210add 0x2a2c1818321091a 0x218a173c85911be 0x1cf447882e70656)) (q (w 0x2db443085e702a6 0x20dc08d82310146 0x215c21f88550de2 0x99c5e3411b8882) (w 0x8c616a844882a7 0x15c40b881f50405 0x80a0fac31f03f6 0x7ec2b881710aa2))) (q (q (w 0x4bc4004171863e 0x181425b840e825f 0x40a101cad303f7 0x17a416a82e785ea) (w 0x17cc2f8889885eb 0x141e01d8298872f 0x224433d813512d9 0x18945af843a8aa3)) (q (w 0x174c1b1456f8cf6 0x17410d806e86c7 0x1d4c026880b17ca 0x3040228089012a) (w 0x17c0598a21018a 0x137c3ba83e5020e 0x1aa434c869f14ae 0x23cc3b1845d08d2))))) (q (q (q (q (w 0x1ee444a849f119e 0xc9c197833103a2 0x179c44688650606 0x1042f980f71126) (w 0xaec16e879710ba 0x17633d87e3113a 0x16bc2d583631215 0xb7444e8a6709be)) (q (w 0x25ec3f1885d01ee 0x17e33d836b0492 0x183c28c8c190df9 0x13744ae83e107b6) (w 0x1c8431883f30eaa 0x2254309805f08ba 0xaec02e856f12f6 0x17cc2a88135113a))) (q (q (w 0x1f8c448867b110e 0x17607b88930bce 0x28744b689090875 0x224402e867b026a) (w 0x17e31388e480bb 0x2392037c1db04ed 0x225a059c31b0646 0x7b4074410780ea)) (q (w 0x5a074c1e709de 0x172417041db8826 0x86e253866083cf 0x9ea124c2cd0d91) (w 0xf8428841e783ce 0xd8e135850084ef 0x2fc04d804906f5 0x104e2528ab88137)))) (q (q (q (w 0x17a280c2c91729 0x6d44e5405f93e6 0x160c5ae41b59326 0x154604f89468a23) (w 0x6d207ec25d01f9 0x193422383b707a2 0x2e7c3cd41b59246 0x2a640da82e087a3)) (q (w 0x3f43ab8763136e 0xa3401285fb0c26 0x27220dac5eb0592 0xc3c0da456f8816) (w 0x345c941b58c56 0x201c52888188b57 0x215416787988b5f 0x5c00986ba8ba7))) (q (q (w 0x1a7e36f82228cc3 0x16aa354c7cf0efd 0x15ac03445ab8026 0x1b3615e862c8d77) (w 0x1b7e23984830cc1 0x59431681f11629 0x9c40ed46f189ee 0x184c34f83d883b7)) (q (w 0x1a7e186887884e3 0x13641fd84a70cc1 0x18ba09bc13709be 0x1c562f582d3158a) (w 0xac44db80e104f5 0x1c6616785eb04ba 0x270204bc47b012d 0x13ca3bfc25d061e)))))) (q (q (q (q (q (w 0x165c26a44f3860a 0xba617480408b2f 0x265a3c0caf30081 0x181425d83c307ba) (w 0x1f06220880a8787 0x2ff23e7c60513e1 0x1f8624287d9813e 0x1f8e04f84850839)) (q (w 0x137426f84b10725 0x206c3e0880f0ce6 0x6641c984d88feb 0x10fc4064199895a) (w 0x19cc3fa880b0332 0x4d440d87c1101e 0x165a0ccc7c1101e 0x205c0cc88110ace))) (q (q (w 0x1fd604485dc8b2f 0x1044078bed1019 0x17a4220843f1032 0x202c37e860f0bce) (w 0x220420e47f98bf6 0x1ff64a883930ede 0x1ff2400c4090dfa 0x16bc34347fd8812)) (q (w 0x1e2c40c85e7100e 0x165c33d8a1c8b5f 0x16bc0cc81350642 0x2be43d641999032) (w 0x200449f847b0332 0x10720ccc40914c6 0x6660cc85978726 0x6622d7c4091102)))) (q (q (q (w 0x1cfc3fc41998812 0x206c16a827b129a 0x17ac12e8a590f16 0x6640448281013e) (w 0x302c02041998812 0xfe61fc86c48503 0x1b162a98ab91029 0x1a5a3fcc37f1675)) (q (w 0xdfc21146978bd6 0x200e04f8423890a 0xd4a135c26b0081 0x19dc17743538146) (w 0x11ec014887e85df 0x2bcc02082d50f32 0x1cfc46c86310576 0xa605185e70c1e))) (q (q (w 0xa445084791719 0x22842e983fe8053 0x2fc0138b1310fe 0x9e2f780a30052) (w 0xe94531808500e5 0x11e426b800f071e 0x169402040298242 0x1ddc5898111014a)) (q (w 0xa2039c3fb0772 0x1e640398adb004e 0x17bc223844b088a 0x123423c84d70fce) (w 0x303c44f822b0a52 0x125424c87bb0242 0x9e24a88550a3e 0xa63dd81210731))))) (q (q (q (q (w 0xa43cc82d50f01 0xa645087bb0242 0x2574307852b110d 0x179c01486150eaa) (w 0x12542f784991142 0x11e45c680268053 0x102013c48d0052 0xa1c020402985e6)) (q (w 0x216142804080e7 0x102142c2db0081 0xa2402040a5814a 0x24e0498040850f) (w 0xc02133c2670081 0x56c020428984ea 0x57e0af804082b7 0x1020b1c27502c5))) (q (q (w 0x28ec02042db91fe 0xc06520804085e7 0x299a1dcca3d0081 0x1224020444784ea) (w 0x122656380408897 0x10230acb450081 0x2fb40204755969a 0x115622a8040903b)) (q (w 0x29fa28ac5150081 0x1964020481f84ea 0x9a613480408cb3 0x102411ca0d0081) (w 0x24b402048259336 0x2a60548040904f 0x27720eec1dd0081 0x9d4267482984ea)))) (q (q (q (w 0x105e20b8040899f 0x102015c2750055 0x9d407543b5876a 0x5860b0804081d7) (w 0x4fa02cc27500b1 0x9d42ae413f84ea 0x15763ed804084eb 0x102063c0c70081)) (q (w 0x54c02047db97e2 0x1b2e365804082a7 0x1021b1c3630081 0x2d434f40418cce) (w 0x81e10388988ccf 0x2ce25084990165 0x1ccc39e88f105f1 0x1df405e42f98e8a))) (q (q (w 0xc7436340bd86d6 0x1a4435380b9062e 0x1f7c4064005800a 0x1f9c290852b1132) (w 0x30404a82d68d23 0x21f234fc135018a 0x20a40238899033a 0x118423482a50eee)) (q (w 0x18c457d88c104a2 0x1af446c88f106d6 0x1cfc39e85490606 0x183c17a8aa90e92) (w 0x228c309869f101a 0x123431482bb03d6 0x34431d889d0f32 0x21a43f3813505ba))))))) (q (q (q (q (q (q (w 0x3dc45085e70cf6 0x67644f805d0d22 0x1f9c0ce81351049 0x19cc537419d913e) (w 0xe3a128c4b10662 0x1f9c0608299142a 0xe3e1a6895505bb 0x11ec31882d50f31)) (q (w 0x1394192463b88ba 0x11c116819b02ca 0x135c1fa88870eee 0x226430587810c76) (w 0x159c35e88d9091a 0x13543a4873f1552 0x179c40686950a52 0xcb4181819d0b22))) (q (q (w 0x3dc45088a30c26 0xe3c499833103d6 0x190c2c8834d12aa 0x225c0ce85671132) (w 0x159c58f8898845b 0x27c2b74325833a 0xbd456d8799071f 0x226c23580690762)) (q (w 0x183c39f88d910d2 0x15b42b585e70bde 0x152c06f8a428d23 0x189c360863104f6) (w 0x8b434882c304be 0x1a64434889b0c92 0x226404c856b0e92 0x183c39f88d90ace)))) (q (q (q (w 0x6742f386130bde 0x37e44b80f71142 0x9ec3dd808915f1 0x1a44161825f0636) (w 0x37c467830305ba 0x1d2434c834d12aa 0x17bc307873d11e2 0x26407b88a10bce)) (q (w 0x225c0ce85671132 0x2ae45de841a81bf 0x9c467830305ba 0x26431d80df088a) (w 0x2364309834d12aa 0x203439e88f10e7e 0x179c2f7860f064a 0x226430580f71142))) (q (q (w 0x9e44b819d0ace 0x26541538aa31469 0x23641738a7d0b36 0x13543a287330e7e) (w 0xecc39e88f115f6 0x184c2f385ef0c1e 0xc6c191846a81bf 0xe4395422d8946)) (q (w 0x2be40808a21012a 0x128411640398666 0xe43dd822d8932 0x2bec1d98303091a) (w 0x2364478802709aa 0x17bc307873f0e7a 0x2554434889b0c26 0x22842f3819d069a))))) (q (q (q (q (w 0x95a013c89701ee 0x198423b81370046 0xd9c1b5862503c2 0x181c198867304a2) (w 0x203429480268047 0x304062809505ae 0x6742c880231146 0xd344aa88970fce)) (q (w 0xd344aa80c08047 0x20fc2248089098a 0x25543c084c50046 0x1982013c4c5069a) (w 0xe633c857f0fa6 0x35a09bc5e90bf1 0x170c041419d88a2 0x78615f82488107))) (q (q (w 0x79a124c0a30ea1 0x79e2f5894d11b2 0x112412bc2d50f09 0x1a5c39f42a78ff6) (w 0x1a2438542dd8c1e 0x11ae3fb8b2a864b 0x1354554846105fd 0x11a41ff42ff87fe)) (q (w 0x2a1a17fc2cf05fe 0x1b8c38d82910b96 0x19722bfc7490e7a 0x166e3028623096e) (w 0x212a2fcc5530e51 0x22b43e388a10b7a 0x1ecc2de86208c47 0x1bac0f140f781ee)))) (q (q (q (w 0x2d6c23c81250cf2 0x3dc41f87b1106e 0xd1c29387f681ef 0xa2c20d83c11156) (w 0x10dc2d086b3091a 0x22cc2f78b7510de 0x12242f484090c1a 0x1ef442087eb1112)) (q (w 0x188c07b889710ae 0x1d4449843f01ef 0xc8c18f820101ee 0x3de18181f10626) (w 0x2d6c5ba89891571 0x175c03941e38812 0x8062f786fe83e3 0xd1e0b685ff0afd))) (q (q (w 0xa560b580b10529 0x6e454782c50c59 0xb1c57841b98d32 0xedc2a7448984ba) (w 0xb242f5863105c2 0x15fe3e588968a9f 0x1e04311c44112a9 0x1f2c4aa4625910e)) (q (w 0x1c7c04146278182 0x27ba316c6e10e3a 0x1eea31dc8cd1252 0x13cc3554649861a) (w 0x5b43168b6e89e7 0x5060a088a08c5b 0xb542248519144d 0x274412082d71142)))))) (q (q (q (q (q (w 0x81c44f42418fce 0x81e40685290a46 0x81c22482d50281 0x27c04a87990482) (w 0xcd40a4828d014a 0x15fa0a0c0c10112 0x15fa120c2bb004e 0x50412083670ce6)) (q (w 0x149c44342419146 0x15a444f82410cbb 0x1e62120c8a30282 0x15a6044809f0bba) (w 0x1d2434c834d0c4e 0x17d4120880d16c2 0x1d2435e80bc8c4f 0x1124307816d0112))) (q (q (w 0x231415d82071132 0x19c41b58367047a 0x5042fa828d0fce 0x2f2103c5e9101a) (w 0x112444c808902da 0x1af41b382bb0e9a 0x183c45087490cda 0x81c44f85290c4e)) (q (w 0x5042fa87e70bd2 0x2f6120880d1146 0x2f40a0c34d0c49 0x1f2c5318896817b) (w 0x4842bf42079142 0x8f605287bb0182 0x29428a82d70185 0x14ac2f386868483)))) (q (q (q (w 0x298c44387991142 0x1f6c2bf883f0986 0x8f431280a502a6 0x1ce216bc241101a) (w 0x1ddc11480470b5a 0x14ac22088970266 0x203411e87810c4a 0xb5e16b814d0482)) (q (w 0x81a1b3c2bb110e 0xd12103c34d0ba6 0x49c45087770bce 0x81c31240a98152) (w 0x14ac16b80a9014a 0x178c133883f110e 0x9044068367010a 0x294312823d0f02))) (q (q (w 0xd413280b8810b 0x148c1a3875b051e 0x1b0c32286a502da 0xd618787490dc6) (w 0xb243ca847b1159 0x2e605280c28153 0x5a2103c5c90c5d 0x1e8413d82610b96)) (q (w 0x1d2439e86990e36 0x1e6c4538b6105aa 0x17a440788a51156 0x11e40834169915a) (w 0x103420585aa847b 0x1c607180708483 0x38e50e896d0e05 0x17a42f3881d018d))))) (q (q (q (q (w 0x996195881a84c3 0x4d433d84a501c5 0xc54402880716b2 0x201a071caa911a2) (w 0x303c3a08105026e 0x1ff40cc428f903a 0x38c2468985100a 0x1cf4478828f1032)) (q (w 0x1e2c13285ef0c1e 0x2e02071c2610812 0x38e07181998812 0x18242d787ed11f1) (w 0x16f448f84af100a 0x102407187ad04cb 0x996204826481c7 0xa3e2d787ed0189))) (q (q (w 0x254419e83930c31 0xa3e20487cd051e 0xc843fe8b2b1021 0xa3c24684ad1036) (w 0x17d4307873d11e2 0x205c13287ad04c2 0x22042cb428f81c6 0x23c4356881114d6)) (q (w 0x17bc307873d0e36 0x12ac59c881b070a 0x2d64306848d095a 0x984204828f100a) (w 0x206a147c0e3102e 0x4340b7880505ca 0x1e2c3b68807045e 0xa3c0958133026a)))) (q (q (q (w 0x1eb413080e3102e 0x202a071c80104ca 0x38e071880d087e 0x1072086c66f16bd) (w 0x57c143416f8482 0x38c3e0880e84c3 0x99625d8ab881c7 0x1222147c5e91739)) (q (w 0x24da16bc30d016a 0x5d2172c9fd062a 0xaf45fd4037806e 0x74e0e989a082eb) (w 0xcae24c84a10735 0xd9e2768ac109dd 0xdae4d2803311d1 0x35e04382df01ad))) (q (q (w 0xaa1c9c6791761 0x17642ed861f1572 0x11e42a98b63161e 0x19e43ff402b8726) (w 0xae1c984790056 0x19e431e861f0071 0xe623c802b026a 0x8ec531809500c5)) (q (w 0x100c02d86610482 0x22cc26f8249036e 0x11e401c82df05e2 0xe4c01581cb026a) (w 0x294411402b8cf2 0xae01581350506 0x303a01cc55f0cc1 0xc2c1ae405b8242)))))))) (q (q (q (q (q (q (q (w 0x1f40bb88e90d62 0x18e2fa825d0002 0x414090864906a9 0x29436582da80fb) (w 0x6de2b3841482ef 0x8ee300810905ad 0x18740f7881f0c79 0xb5e18b88ea8507)) (q (w 0x223c2c4858303dd 0x26920f7c9430c0e 0x17ec46a88f103fa 0x2bd407141fd863e) (w 0xbc64ef863085bf 0xdd218bc5e717b1 0x2674289431f861e 0x56c071435d8a1e))) (q (q (w 0xe4e1f783a282b7 0xb6a1d1c02b0afd 0x1eea201c67d0bd2 0x221c295840300b6) (w 0x24d445185db0576 0x11e40828bb911c6 0x215417d80e30cea 0x15d217dcc0f0056)) (q (w 0x6743aa4403858e 0x18541bb82e9050a 0x2d2418084550f56 0xbac2454285814a) (w 0x1fb459c844d104e 0x30c1398135007a 0xc041df80a50182 0xe0c14242e988aa)))) (q (q (q (w 0x5060a0830105d2 0x38a142c3211551 0x292451741b38366 0xbae22087b885d3) (w 0x643f743bf91ae 0x24c13580728033 0x102e220883c8127 0x235a20ac9d50d51)) (q (w 0x235c3dc44c38eba 0x4c609883f08a2b 0x5021f8c4c51731 0x38a0a0cb771732) (w 0x2940a0404d809a 0x23641788b948283 0x1c3a178c5eb129a 0x2494457457f97ce))) (q (q (w 0x165e20588408b13 0x1c34302818b1776 0x11043cb45ab8032 0x16be06c86d90b5b) (w 0x161c2d7875902d1 0xd6c4888977175a 0xa641818327065a 0xad42f6859706be)) (q (w 0x9cc01880190282 0x30c04480c5026a 0x13044a0840108a6 0x2ce45ba848d06de) (w 0x16ac2c484370316 0x1c3406281350262 0x5a61998ae70032 0x4d40b4860d0b2d))))) (q (q (q (q (w 0x1d0c3864169818a 0x1dbc0b443278e6a 0x24920b4cae7064e 0x36606c82a7854e) (w 0xcb631c83610c7d 0x22521adc1af01c5 0x132c232844110fa 0x1d1c38d87130a06)) (q (w 0x112430782d10e7a 0xa9406c828b082a 0x34c07186fd038e 0x13ac222845b035e) (w 0xad41e0801309ce 0x17d404481050022 0x161a069c1410bd2 0x71e28c86fd1746))) (q (q (w 0x36419680d30b59 0x34e0e381410112 0x3cc2818be30f91 0x1cf41a387af0e36) (w 0x6bc071860f02da 0xcb427384eb0aa6 0x124c49340f38bea 0x2b94224892505aa)) (q (w 0x17a404480d301e6 0x22b2069c1c70282 0x159c31640f38462 0x154c0d788ab01c6) (w 0x3cc19684e709d6 0x24144bc88af0642 0x504044813501a6 0x110444540d3838e)))) (q (q (q (w 0x34c118c8a5035f 0x1fa45c58435070a 0x1dbc19988ef1752 0x4d4061813104e6) (w 0x34e20d8169018a 0x119448984150995 0x2dbc4b4887d01c6 0x50415a8321077a)) (q (w 0x7d42a182d90a86 0x24940a0825d069a 0x7fc61581d905d6 0x1a6438d88f10e26) (w 0x1cf43a387450dc6 0x17d4224860f0e92 0xa9c0d781410bd2 0x12340a0876f01b2))) (q (q (w 0x6bc0fd8264835f 0x1dbc0b48333038e 0x314082813104e6 0x34c20d80c30112) (w 0x101c36a85dc83b3 0x3542fe8c310d6e 0x7640c58605035e 0x1dbc0b483330282)) (q (w 0x314082813104e6 0x6be06980c30112 0x504061808901e5 0x2294444852112f2) (w 0x7663b780c5026a 0x1acc2d08aff11d9 0x9960fd84bb0e62 0x2dd41ea85d10b81)))))) (q (q (q (q (q (w 0x22ac33b83710982 0x994457832108d6 0x2224482852103b2 0x44199834d114a) (w 0x17d406281350ede 0x76624681410bd2 0x132a152c6770b81 0xa9420a860f160e)) (q (w 0x2dd41ea80d50ba2 0x441b789410916 0x4d408281310ede 0x5042f485f5018a) (w 0x113422e81d9091a 0x1e5a152c2730666 0x132c22083ed05aa 0x112430787470e26))) (q (q (w 0x71c24185e90bea 0x181425d818b0026 0x6bc22e844d054a 0x9cc3b7848d03b2) (w 0x22406281050262 0x4c60a081690186 0x2494224849304ad 0x4a06cc0d915ca)) (q (w 0x25e20d7c48308e6 0x71c0d780d901e6 0x23bc3f48b8b01a6 0x5a419981410262) (w 0x31409a82730ede 0x16e2069c0c30112 0x15dc0d188c507a6 0x36629686710b3a)))) (q (q (q (w 0x8d429689ff0d65 0x1e7c2ec84188263 0x166c09841c78976 0x1fac46286710aee) (w 0x4c43f580d88263 0x12f425c86b281b3 0x76617d889e8263 0x7e207bc0f71151)) (q (w 0x43c3c241f9803e 0x2944f542578226 0xa9e088879a854b 0x131a168c0750f31) (w 0x1d441f42d9820a 0xcb61c2834685d7 0x621afc52d0031 0xdf422785a3125e))) (q (q (w 0xd7c0a58377028e 0x52a1b0c3770296 0xeba1e0c37706be 0x137c26e882f04ee) (w 0x51c1e08019026a 0xd840a5867b06ee 0x271a00cc377037e 0x1fcc39d41478c1a)) (q (w 0x9da00cc01904ef 0x9de388801916b6 0x1c4413b80750e55 0xd86256862884ef) (w 0x1a82098c4af0261 0x14fc07543778bf6 0xebe2fa88e881d7 0x90a1e0c5eb0c95))))) (q (q (q (q (w 0x48c1e64243873a 0xf3630e85a8873b 0x67a1e9c1cb0679 0x17d41b5419f8a76) (w 0xf5629c86b886d7 0x3ea174c2e914f1 0x17fc3d740fb8246 0xfb62f785b48247)) (q (w 0xb9a17ac5ef05e9 0x37413a42e78bde 0x4de084813684eb 0x79a200c56d0d75) (w 0x5040bb41e78592 0xd76301835c82ef 0x142a20cc24105e5 0x184c46e44458a46))) (q (q (w 0x26e093809a889f 0x1ab2210c6770841 0x180433344538bee 0x11962f7846a88b7) (w 0x7d2001c1510005 0x17fc0b841f58bee 0x1615a800482e3 0x11ae14687d510e5)) (q (w 0x38a122c24501c5 0x934071415782ae 0x122e29980e2849b 0x38a263c52f01c5) (w 0x93c07144dd8a62 0x8e611c80e2849f 0x38a11bc23701c5 0x144071405380a6)))) (q (q (q (w 0x12e02580e280a3 0x38a0bcc17901c5 0x604071417b82f6 0x5fe0bf80e28303) (w 0x38a0acc15901c5 0x5f4071415d82ba 0x6ae0d580e282fb 0x38a0d4c1a901c5)) (q (w 0x6440c440e38362 0x6360c8818c8313 0x14d20b1c19102c5 0x64402a41b18322) (w 0x6464fb828480ab 0x137e0a5852d0e1d 0x1a140c886050e2d 0x110439d89670f6e))) (q (q (w 0x14641d2837904ee 0x64626f87350ea6 0xc0226fc15b09e1 0xd8421944e78032) (w 0x58a219c4250c0a 0x7a627684f103d2 0x64400c837d09ce 0x7fc36a89b089cf)) (q (w 0x22422e8717029a 0x106c21984f10a92 0x1cec386821313f6 0xdec1bc82770882) (w 0x137c1d283ab073e 0xdf400c819109ce 0x122c27841918ea6 0x2ee05d81b284ef))))))) (q (q (w 0x6460c8843f0e55 0x6ce3038a690535 0x642144c2ab0511 0x52c13b8753028a) (w 0x7a20a2c37d0032 0x640a584e706be 0x516395814506fa 0x5120a5c52b0ea5)) (q (w 0x82c0c441458a0a 0x64613381dc8313 0x6fc1cf83a50831 0x6600c81450282) (w 0xa2c0510fa2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509734987502575441508606129801043986),(2,2150148362716445149295238034014212),(4,1040451924875559059),(6,119860593524869),(7,1013423726283423879),(9,119860593524871),(11,119860593524883),(12,9798992004),(14,10920940888539839766533),(16,4219253766397522424581977686638737),(17,963876435411075158),(18,1491011),(19,8301998709599407620156),(20,103915459944500),(21,16980385985),(22,13221757061),(26,282116493962399353027904520016708133466542633772195870),(27,262464748901864310168371920935),(28,1139542663026655438),(32,132506654711860),(33,140203907670151),(37,79723788034088),(38,9195020328),(40,9195003944),(41,9731907624),(42,648593671881523241),(44,41875144485144063628145144922815725621),(45,139104395993247),(46,1013416031312281672),(47,4237311749177297981555786200275051154778791982),(49,51509735024642892240254338878251638803),(50,596749970605233053198351302801),(52,309519165997544756919495245870),(53,35667148894162007829487633),(54,113260906135695),(55,11363685274753373151252),(56,5517045693220848859899575601864712),(57,97867541938228),(58,2072663),(60,8892344050210917433480),(62,792349635115928289197573988400),(64,76775054691292153923223700),(65,13208422760010325221414),(66,14362001460),(71,51509734987504691061652396035407052821),(73,11007057972),(75,15100780691),(76,15503646772),(77,7785255668566660890769),(78,68628656917386993693616709084740247593),(80,15503966423),(82,1220660),(83,14765236357),(84,9298154361448183603253),(85,3456759802611396243640586916833859183545827332),(87,13577884560991651110985),(89,314468810017930061362114166815),(91,11437373169107428777991),(92,1114164),(93,8560081973906408382504),(94,7896075746245157240887),(99,16912449588),(100,1032478867289171909012273487901),(101,287228385649131817761157406740),(103,626473225859519980254772060317),(104,1085491219013312672),(105,7933045813728854990980),(106,139103657533545),(107,42041257451984714689062427565229244563),(108,9408924972110694588512),(111,314474553079809162984198832194),(113,1044931881714384936),(114,16846127252),(116,70126036245180515852959892),(117,1711473419906539573),(118,10738630665),(121,623989483483085220918883229716),(122,16980295752),(123,945824577984145328812505956399),(125,557130448407167381323044233351),(126,8782575547291691768124030245576745),(129,1711437685778645052),(131,139103255052384),(134,1148550411231813822),(138,292188911957478221355990458385),(140,933445176853336177676560818217),(141,105560700166208),(142,88521356574736),(145,113945095885355379520225302),(150,1013431975908974737),(151,1153045214564720797),(152,1004420928095117408),(155,4685941404821157568541),(157,8377635460247557398709697350615090),(158,1022658462838857901531946696754),(159,5111761502976050173704969630416949),(160,1581108),(161,1148550411231920335),(162,7932924201695576113192),(163,968374537145335871),(164,140200686117036),(165,657599221734383657),(167,14161658053),(169,12282265652),(170,138552827412577),(171,95118829854760),(172,11611185192),(173,11073388584),(174,11074052136),(175,11611185204),(176,1107991073731543092),(177,774709854475821097),(180,7933045813728854966326),(183,120960105152660),(184,1052364497245899770231578312751),(186,11363716802699946532884),(187,14765449268),(188,100617059360808),(189,127005338427432),(190,100616522227752),(191,127005875298344),(192,127004801294376),(194,9076838540037728886919),(195,9408879933364500881543),(196,860287595594170409),(197,1108003719927357575),(198,1035923583015108649),(199,1035927981531652230),(200,12617965620),(202,4686035998006323879967),(204,15101255837),(206,995397782834741403),(207,38085258954455229361668140),(208,126457663250599),(209,1148550411634524366),(210,38387748672791914205339686),(211,968380035039117471),(212,792724804889280552),(213,1044931881714614312),(214,140204713058509),(215,139103053660295),(216,131957033582633),(217,9445881514498905792678),(218,314474553042879622396837797929),(219,911162256478245238451405856785),(220,324019664058660844095517334153770692080337137172627462),(221,311994441502403637526588129310),(225,96718751479049957876768785),(226,2535581006038571652189612952322077),(227,77077913376038259464462529),(228,1761413),(229,1966243),(230,851262250169065525),(231,102266259734690),(233,93091568025197764837515309),(235,940931148534693700615275003949),(236,1139534415145074774),(237,9076816011044274528403),(239,113945870693639722681868329),(240,15089999660526313381934),(241,139104731537623),(242,7181353014),(243,15385147566805177770004),(244,8560307171478016008233),(245,17047404663),(247,633902378470248612377576964258),(248,135800693096500),(250,8620910540316525224013882622099503),(252,166648580919173126),(253,17114554583),(254,15237582629110666403887),(255,1387138925356941332),(256,14093884496544566468639),(257,77078319168370287626649748),(258,631425288912419899384035377314),(259,14020088509751603200051),(260,1044962119425335471),(263,13154099221),(264,1153045214564843713),(265,1062977070576648398),(266,631424986754742959874925396127),(268,11806488200064071442464),(269,9445881510652964200638),(270,1441187618040832017),(271,2150098843603716459575852614696964),(273,14093884496544365289527),(275,206716105719861),(278,4237314471934693842528055072423750118110912543),(280,15436873830),(282,132506655056079),(283,97318524297256),(284,132503030849576),(285,3210026233041367851037),(286,139103053725792),(287,11806208965891655467037),(288,14161658060),(289,132506655080653),(290,132503030833192),(292,1802373),(293,9445881521099398504638),(294,132504104607784),(295,132503030603816),(296,9408852901320436670624),(297,314468205850141137079292583977),(298,421969742839352174943318742096617521856516),(299,711654509541597217),(300,67402300447992233511542822),(304,846774598091571252),(306,631425892858780331444229898304),(307,12282388532),(308,77075441242078467832651828),(309,12013690932),(312,38388006954214600514904086),(313,1581213),(314,37782769078488709202173981),(318,14430027959),(319,13208949690512576405571),(320,123709487816756),(321,348491518001465399547181101263222794846261),(322,4686036001856560750623),(323,846774597487591476),(324,9298019304593834606645),(325,9335137989766461898914),(327,11363487112521276694548),(330,93696104699460626541699079),(331,93696104915636158239940630),(332,12752183462),(336,120960910508238),(338,426017),(339,8264843959344669401105),(340,130870721258093759498174490),(343,8560329705974398378119),(344,314474552821352054828417941533),(345,16912449623),(346,67),(347,76776087812551869449257115),(348,123709756686484),(357,166648580784930822),(360,139102583488540),(363,11437373171306787676191),(364,1153045214563803169),(365,14765670452),(366,309520677413136750328859238420),(367,130857387352104),(368,14020088513050138124341),(369,1013430326641557663),(370,38388006850631809420754975),(371,4686036008454570442812),(372,968382782676738089),(373,139102583701558),(374,1107994922022486151),(375,1139543211641413805),(376,126038264890353077132386357),(377,14094467124),(378,4686036004056255078429),(379,138001461469350),(380,113945944534685604750417968),(381,1139543211977130070),(382,11806479219254303629329),(383,1416267478904535608512830372912762623734562845),(384,14430011444),(395,37783285762968656699187229),(399,933445177628094913627862523957),(402,1553778156534546436),(403,968354193227153462),(404,869299742987010207),(405,123315119551120690450546719),(406,113948600771251126374162473),(409,12953313416),(412,11806208975238309601309),(414,1040453574143000708),(418,35062685984355792753778705),(419,113945095885355379990126633),(421,1387190602537803812),(425,15101173893),(428,1310867),(429,1044926384022028328),(430,77077581330138584218648710),(432,1148541615004549206),(433,103365100068916),(435,1062977070576058502),(436,77380144655278989490118816),(437,1396149973036736519),(439,1144037465621373086),(440,140754468872411),(441,93394205601230858849075253),(442,933445177628094913627862581301),(443,11437553313092724973609),(445,950348591616016516),(448,96718751479049958212427805),(452,12027736546106405347334),(454,995365345026703420),(455,1794205),(456,16913186940),(457,111225344855152481691770897),(458,126457663250566),(459,15436791927),(460,1310877),(461,15053020595190753755202),(462,1013430876330254481),(464,14352044306644888551455),(465,139102583791702),(468,140200686051506),(470,860288146155643045),(471,1396149973036736534),(473,933444573054567718107344601165),(474,129757539770420),(476,124805576818740),(477,124826276857169123924820030),(478,14093884489946423025695),(479,14094024110882599739447),(480,1387177408666705956),(481,9445881522746920943823),(482,11437373174605322534943),(484,12027736547755672788998),(485,1107991623487602860),(486,9408979010357816729762),(488,1139533865456238620),(489,1080990919061856388),(490,4132561606655657492524),(492,11437553318590417379350),(495,15436669071),(497,15385147558008279416877),(499,11806479192864413949969),(501,1148550411634614491),(502,4686036008454570442844),(504,794711),(508,1139543211977195725),(511,572025879132864572),(512,314474553079813667132507963450),(513,2576153250165031468990761460277268),(515,14020097521897922011165),(517,12214607926),(519,135254830178519),(521,1013432526134952133),(522,131951059804241),(523,1107986124520022068),(528,626473226634521940825541714082),(529,13758603412),(531,8302025738899525206175),(532,572025879736934462),(533,309071608233921923618160052616493259210473781279735812),(534,2576123542324171682469133957726216),(538,14899929286),(541,119860593524808),(546,4685968447310448222249),(547,1135011021691519029),(548,468407350286786580),(549,990880987457028148),(551,945882908765635709908103430191),(553,945894393560867997995703713862),(554,14765711412),(555,1387141674270367764),(556,1139543209829343394),(557,37782141889190203077427231),(559,1010196854899879905402200621122),(562,38387674926353516323389502),(565,140200014921900),(568,123709756670111),(575,15100780680),(576,886458763716739102561779728391),(579,139103053660188),(580,292173496603562474858977927190),(581,16175145000),(584,14093884496543895789647),(587,122407650373614628820762655),(589,1148541614736023735),(593,2150173131189928875084353894891550),(596,1153045214363123871),(609,15348263095205009743903),(611,15638257704),(612,38388006895667805359087654),(615,7084410015748688412725),(617,631419243840500862888850063522),(618,572025879535616062),(622,132506789404712),(625,37783433390982034291671069),(633,262462935697606831461552660484),(640,11363757335096324431892),(643,104465886683271),(648,9445881510652964102334),(650,115458245516350257065689143),(651,21104030011616605112678070520719589436),(654,123705862897680),(655,1843357),(667,14093884494344268242975),(670,522476387559612454),(672,8195039304452853096163089016373292),(674,7748821399743546596133909719121975),(675,421971238626495623837783361260723659489286),(679,940944446718709459337173442604),(680,10671595656),(684,9408979006508989161634),(686,15101288500),(688,15100084252),(689,1135039063399170220),(692,93095183987895063867220021),(695,14698127508),(697,314474553190408538990240464925),(698,2576153250165031468994611160285204),(701,74357830281905344559308966),(703,126458267099296),(704,17046683735),(706,1148545463831945391),(707,16108011625),(709,2150098845719558045365482201071620),(710,140202833830081),(711,933473892936837304670130462761),(714,38387896201687066527186975),(715,15033876534),(716,140204712927451),(717,1153061708313092311),(720,139103053660256),(722,35667148894162008299274269),(726,10469777436),(729,287221736446443472858439221268),(731,1072091741169988442425332670500),(734,123709488029855),(735,9445881516150522241184),(743,126035018231867610875183154),(745,7896071240446439505981),(750,11363757329598631878676),(754,1013423728363823249),(764,139104395993276),(766,138553901154409),(779,37783470270965980770877486),(784,139102583783488),(785,963858836715282496),(793,1711436585126035516),(794,11363757328498919055401),(797,292173496529775498564542390301),(800,8560329705974398599375),(802,33854018585804027250196524),(803,34714098371530974360876913147404806476809793323014),(808,108206203191135883687157858),(809,1071984270166646950),(812,1144049557564457012),(814,117655328333910),(816,131956026753228),(817,1153061708313116862),(818,14093884498192089202719),(820,9076834030390988767380),(830,38387674885799676314124319),(833,126456051867702),(835,35062685984358542472372253),(837,9076694405056833142919),(838,88517128732700),(839,1751958533056086060),(841,123615100264526885496700934),(844,3547445),(845,3137845),(846,3481873),(849,8855477605106101403780),(855,1139542662221324422),(857,1008926177124515936),(858,252559716987521837668862312452),(859,126454307037212),(862,3547433),(863,1769972931565568044),(865,1783483730447679532),(866,1139543212379816142),(867,1819512527466643500),(868,1842030525603495980),(870,17614339910880350967769306588158156806),(873,472947198717380411732334477332),(875,38387674885799675508809745),(877,1153054010859307153),(879,139104328851662),(881,3547447),(882,14942340130748496445506),(883,1787978535861379090),(884,1157564208629153856),(885,1153060607929049303),(888,2832529517943985306995213925517512490407485446),(890,3547457),(891,1148557009375387855),(893,13909417057452846129197),(896,292188911957505241304017575977),(898,38388006850631808145678353),(899,1035949974516015238),(900,3383639),(903,126458267099270),(905,3514721),(906,114859316620756203868667949),(908,7708078258839841491549495354630173),(909,3383655),(912,123709890871368),(914,1148557008704381135),(915,1396163717401862163),(917,963850593599782998),(918,11806425149670295044137),(919,628949710585643654533508235424),(920,1157565308946088000),(921,3481969),(923,1035947775090065607),(925,1008886589873487968),(928,139103322169537),(933,9445746393866707402911),(938,118207835955252),(941,11437553318590417354790),(944,1112515566226948150),(946,123705862881296),(947,88512699531280),(948,139103322169492),(949,111225344864159681416273961),(951,127008023134343),(952,139103657238630),(953,35667591791666760671166496),(959,314471831225602389870454767636),(963,9445746393866841620625),(964,123708011249797),(966,129757943062692),(969,118209782030471),(970,1134992872366907445),(980,17047142519),(986,14362787959),(993,6247244621162348395399592877989894),(997,1753185),(999,17114579159),(1000,118209782268051),(1001,1153045214430617760),(1003,140203907670182),(1004,120960910475421),(1005,116009483796532),(1006,1613957),(1008,119860593533085),(1009,14094540957),(1010,1720513060794261566),(1014,122060220211335),(1016,13758783636),(1017,80273342496865),(1018,11363865454472730157085),(1020,14765711565),(1021,38388006927208945669283871),(1025,1679517),(1028,4686035992508094652447),(1033,4685909879623765975069),(1034,132506990731460),(1038,139103322169396),(1040,96718677764131257546350633),(1046,14093983877),(1052,999887088878043199),(1053,9445818464106941522125),(1059,9298240004618700030085),(1075,1153061709319733421),(1077,11437553330685045284895),(1079,135254628819103),(1080,1148518522240155807),(1081,1148518522240204962),(1083,35667591791666760805482528),(1085,139104396042404),(1086,314470321470415540720478142508),(1087,15101100189),(1089,11806208975237504294929),(1095,1148522920622260386),(1127,14093884498194169839678),(1128,14093884498192558907423),(1130,3383607),(1131,14093884498192760234015),(1132,3416445),(1139,15435874391),(1141,11437373172956055117855),(1142,1153061709319864540),(1144,3383679),(1147,1153060609405583580),(1148,15100797064),(1149,15235268791),(1150,1148557007965921468),(1153,7084252354570109820981),(1154,106113677393950),(1155,74773233664030),(1156,1153045214363574432),(1158,1148541614803132575),(1159,17114521759),(1162,9445768917363543564448),(1163,1720444882952634419),(1168,1139537163991171100),(1170,17046683745),(1184,9371954918371362455710),(1188,16980263069),(1190,3416373),(1191,77078356160951919358484642),(1192,1040455223410835663),(1194,963858837386477632),(1198,3449209),(1203,123709488152735),(1204,14093884494344469831742),(1206,1153054010859167904),(1208,1044962120432017574),(1209,140204712927420),(1212,106113677393948),(1214,51177630760659505729110241412768743430),(1215,38385793119740276106379296),(1216,1044959371518451845),(1218,122060220809399),(1219,1040435979809603719),(1220,135255031505111),(1221,314474553190408538990575878175),(1222,122060220588179),(1223,16980263117),(1232,11363716799950899028004),(1233,981897982156128310),(1234,11437512784544503603238),(1235,11437553318590417379366),(1236,628940642424331266672850886798),(1241,122609976516767),(1242,139647976980508),(1243,14020097521899197399100),(1244,108203399286036679835312198),(1245,1720453),(1246,17047535735),(1247,287221736446443471758726299680),(1248,287221736446443471758726266900),(1249,9445818464106941382829),(1259,9445872504003532390573),(1260,9371891814639795150901),(1261,11437373174605322436639),(1263,14093623317),(1264,127558516768901),(1265,8855148793948214386743),(1267,135254360342623),(1268,77077913376038260135559344),(1270,8191075032088595030158),(1271,93696104744499372399837215),(1273,14020088513050473570349),(1276,8302025743298712887456),(1277,14430011540),(1278,14093884498192089227295),(1279,9445818464106941358256),(1280,14093884496544566927454),(1281,10920936392637465042952),(1284,135254360244371),(1285,118210789040275),(1288,999917325514866823),(1289,1071984270166646959),(1291,14161526967),(1293,9445746393866908729503),(1294,9445818456958974943392),(1295,128107198849172),(1296,1310853),(1297,945824647734861876),(1300,3568538478916091037698768639644746277009375238),(1302,11806425149670160670752),(1303,15435898921),(1304,9445818456959444811983),(1305,1153060609606951100),(1307,9076843046387410083975),(1308,15101173908),(1315,8191322755907495968900),(1322,1108009217821139103),(1329,139103322128532),(1330,119860861976724),(1333,127008022913159),(1336,14093884498194169970750),(1337,9297978754048064987190),(1338,9298194926832661831741),(1339,1134992872836702269),(1340,16106987561),(1344,819741998432395327),(1347,108202698242201285109932073),(1348,292173496529775496914805170198),(1349,14093884498193834369118),(1353,886403455877045606638934573126),(1354,1008927276904005728),(1355,1657386792460812368),(1356,1711506404651393084),(1357,1711436585663029340),(1358,118211393142943),(1359,14020088509750529458235),(1364,572025879132880958),(1367,314474553264303628067703414878),(1368,14020088509750529499195),(1371,1720444884563615838),(1372,14631420101),(1375,11806488233050628382752),(1377,11806479192865621934111),(1382,14429184071),(1385,9298167939327006572692),(1389,981902380337037398),(1390,11806479219254303899693),(1391,14899929159),(1392,314474553190408538990576066592),(1395,1204360),(1397,1004420922859913246),(1398,74356280534697629862477956),(1404,15100797076),(1417,139103322013844),(1418,628947897750361596845895303334),(1422,127558516547717),(1428,1108011966600462470),(1429,14093884491596093440062),(1430,11806208975238779346961),(1435,132506990731428),(1436,16510542022),(1437,14765711556),(1440,1126035162276708530),(1441,14765670533),(1444,12953313428),(1445,1114245),(1447,9445881521099398504670),(1449,1013431976714305617),(1451,9076870068535266394247),(1452,14899929271),(1458,117661570228361),(1461,9445881514501254660255),(1463,11437445230550093045801),(1466,135254360342735),(1470,14094540948),(1471,1148544913002610895),(1472,15101214877),(1477,122060220784775),(1479,11806353092075787255839),(1480,1139543212446990500),(1483,940927524376686025993053708338),(1484,1835095),(1487,16980304029),(1490,14698111124),(1493,11806488200064943972400),(1499,968378385771675814),(1501,140200686051494),(1504,1148557009039925468),(1505,140204713017569),(1508,131406002446473),(1510,11437373174605322559519),(1511,123705729646728),(1512,131403921875110),(1513,9408979012004332454045),(1515,117661570228367),(1522,419247152002633912475140212972383449022470),(1523,118209782218887),(1527,170981977915496),(1531,13577312602188096577573),(1533,11363716799951167463444),(1536,1153045212618539184),(1537,122406174444905658178387972),(1538,123155302629472),(1539,127008694263967),(1546,11806488200064943783967),(1547,77380144857966263838302384),(1549,7084369465202650300469),(1551,123152349528105),(1554,74357719596934552620417159),(1555,421967749017621098016838501415330152423445),(1558,131953610006582),(1560,139653412798569),(1562,12885614656),(1565,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2534202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fe1228239039d 0x13d20d9c17d0365 0x227a0eec55506fe 0x177c27685550cba) (w 0x2cec28c837f0836 0x228a11cc47706fe 0xaca13bc8a105ce 0x10fc3dc429b9012)) (q (w 0x1b0c202813c8557 0x1a209ec2c3083a 0x141c00c435f88c2 0x304062809506f3) (w 0xe7e028878886fb 0x1e5a1bcc3790189 0x2f2407143a5887e 0x29e44b882091426))) (q (q (w 0x2c520c1c1830a32 0x182c28c818309ca 0x31402680188307 0x4d4510837c8757) (w 0x2aa4181831510a6 0xa6c41e849f14f2 0x10662c880751126 0xc0c1cf813506f9)) (q (w 0x224c4fe866510a6 0x60c307437d80ea 0x5fc1be875f12ba 0xa6c41e8b990832) (w 0x17a421f87b900ea 0x10942c885ef0c86 0x2abc449418391ce 0x17bc2f4843f00ea)))) (q (q (q (w 0x127c155429b8a36 0x1ad20c1c1830536 0x191c00d82c3043e 0x26941b580ad07a6) (w 0x1b8c34c88d9075e 0x1d2439f86fb0ada 0x183c26a848d0942 0x16442f785e9050a)) (q (w 0x974309888d10ca 0x6e19084291116 0x10ec42380090031 0x126446c805f0762) (w 0xe2c4d285950dba 0x143c5ab850d02ca 0x15942b6856b0b26 0x223443285910396))) (q (q (w 0x182419088930c26 0x25f20e5c4e50a32 0x1c5405686f10586 0x23641d789a506d6) (w 0x1d8c3ae86e30d32 0x29e427281cb14e2 0x222c304801b0a32 0x17a412e83210852)) (q (w 0x21942c885ef0c86 0x6e4498613111a 0x72e58a8bd10a1d 0x146453c817f09ca) (w 0x20f430685910c86 0x9bc1b3421f8036 0x10e43b7829d0a12 0x18341818a170532))))) (q (q (q (q (w 0x97c09d429b89ca 0x10dc20086e5080a 0x2aa42b5848d0932 0x15242a5829b14e2) (w 0x1834446886505ce 0x17a4307873d11e2 0x24400c413b8bde 0x4a40608a2117ce)) (q (w 0xb2416a88530f2e 0x20f4449821f0276 0x1284034401b8036 0xc6c4788a8b0932) (w 0x10a439e80df0646 0x161c445860f0ace 0x16442f785e90036 0x6e449888d10ca))) (q (q (w 0xa6450b818b1651 0x6c44340918c1a 0x37e0288b4a8037 0x210445689e70509) (w 0xd4c15c86608253 0x198209dc4090146 0x6425280951472 0x4ee4a8813b07a6)) (q (w 0x1644204876f0252 0x6c29386090882 0xc541ba41298306 0x9bc4dd8326843f) (w 0x10241468303053a 0x641378b408537 0x18444c4866106a6 0xa6c467864f115a)))) (q (q (q (w 0x29ac5ac8b75091a 0x182422085910812 0x149c307873d11e2 0x6c09485ef0bd2) (w 0x79411641298306 0x10a454583b30642 0x23c439f88d90ace 0x184c2f7860f0e7a)) (q (w 0xb545c0879c845b 0xa1405684a10c8e 0x97419083af06d6 0x46c09a857f1086) (w 0x8b445888a5043e 0x1b8c15a84410c26 0x1cfc46c87490d32 0x17bc2f485270c1e))) (q (q (w 0x194421a429b8812 0x1194326848d0b8e 0x1cf4478871b0642 0x159c2f785e90c1e) (w 0x12341c284528573 0x212c3068b591672 0x23c414d88b70572 0x17a4307873d0e36)) (q (w 0xa6e00d85270bde 0x37c191c04d01a5 0xa621b3c4090e1e 0x4a414d437d82fa) (w 0x11ec09e41298306 0x20fc3cc825d0ad2 0x804013802305aa 0x2364478885513e6)))))) (q (q (q (q (q (w 0x1cfc39e821f0d32 0x184c307822d0e92 0x4a444d88a1112e 0x6c2208527056a) (w 0x6e0c185ef0bd2 0x46c09b851f0f31 0x1f2c44b85270056 0x4a600d8183110e)) (q (w 0x161c09b84650f39 0x2d0c20e80950d46 0x2e7c5ba848d0b42 0x16442f4840916b2) (w 0x312100c3150c1a 0x46c429421f80a6 0x4dc5cf878e8237 0x8062c88201185a))) (q (q (w 0x1e74204876f0d5d 0x4dc15c8b9f0f36 0x2222116c11b0b22 0x161c293860903c6) (w 0x46c1008591045a 0x30120f1c01b0252 0x2d0c20e81690f26 0x21043068b750b42)) (q (w 0x1682100c4090e82 0x301420e822d96ea 0xae445286090ede 0x149c3a084090402) (w 0x6c0f187411112 0x25400c41e38252 0xa6e5a1841d0403 0x1dbc5ba84058dbe)))) (q (q (q (w 0x164415c888b0c12 0x1e4c3f944198812 0x2d0c20e8169012a 0x20f43068b750dbe) (w 0x1012219c4090882 0x3543b784e50c82 0x214c21984190a32 0x10245cf87971026)) (q (w 0x6c2c881e30882 0x10245ba401b8252 0x1aca094c8970c0a 0x2df444b812903f6) (w 0x2e6444b809f0812 0x78e18685b28253 0x1e32202c3830031 0x1a1a09fc41d027e))) (q (q (w 0x9941e644198bd2 0x99642b84090fd6 0x2ae454384e103d1 0x17743688b750e36) (w 0x22b456980890146 0x7ec3de841904ca 0x2e6444b8409121e 0x225a219c1290f36)) (q (w 0x114e30284399732 0x2ce2219c5250866 0x2e6444b8433070a 0xc0c18b443388a6) (w 0x120c2f088ad176e 0x102455c841b03d2 0x2eec42b86b3000e 0x21043878b750316))))) (q (q (q (q (w 0x1ef4204879b0866 0x7ec2f88525121e 0x4a42298b99112e 0xf0c2d0443389ee) (w 0x22b442b873111fa 0x102415d82d5058e 0x1dbc60282028787 0x107224fc40908cb)) (q (w 0x1dbc602849f0b42 0xf0c21988a516fe 0x1e6c5cc88970812 0xb72219c8890252) (w 0x106c22e82dd8bd2 0x2b4c0448b751572 0x146445285f103f6 0xf0c20486050866))) (q (q (w 0x119445681290f36 0x2a52232c4090252 0x10245bf876f0b42 0x137e37b81b0893f) (w 0x168420d81fb1571 0x1024232849f09be 0x80a219c4390866 0x102422a822d0812)) (q (w 0x10cc21c80a50c0a 0x243c21c42038252 0x14c09c422d8f7a 0x1b4a219c0c30182) (w 0x2bb41be85e90786 0x22404a8c05014a 0x1fac59c80df0866 0x1062232c34d0f36)))) (q (q (q (w 0x1dbc1e188a50a42 0x10662048c05014a 0x10ca24fc3830601 0x42423288410832) (w 0xd34077879b1112 0x8b42298b99112e 0x1aca116c1290406 0x62c0c7441996fa)) (q (w 0x62c24580e28317 0x1fac1b2894f088e 0x102412686710c0a 0x10e4101812906ce) (w 0x8b442b814101b2 0x55c069873a831f 0x52419a818b0352 0x9343028ae7031e))) (q (q (w 0x10e410183670812 0x526116885701b2 0x10240a4804d1651 0x8b442b820301b2) (w 0x106206cc4390c0a 0x7ec2088b75180a 0x80c028804d0032 0x27820a4c4390c0a)) (q (w 0x55e26384e502ba 0x80c3b78ae70e76 0x10e420481490872 0x215c06f81688317) (w 0x277c22441698812 0x9944568169038a 0x229428d83c30812 0x36445581490316))))))) (q (q (q (q (q (q (w 0x8b442b81410872 0x4a43cd886d0406 0x22bc00d87bc81b3 0x4a642b814101b2) (w 0x1e6c5f380f31081 0x22404f8c050906 0x4c455c8b7d0836 0x10240a084b9097a)) (q (w 0x1932079c857023e 0xc0c38d88f11372 0x183c2b381010e7a 0xe1430488a507be) (w 0x5042f48435086e 0x149c06c88af0bde 0x215c08f88890812 0x13448341498252))) (q (q (w 0x4a4079814882d3 0x4a645588890a4e 0x1024003879301a5 0x30145a4808081a7) (w 0x10245ac8b7501a6 0x52642b80d90c1a 0x3643f58081148d 0x20b40c5cc050812)) (q (w 0x1024416418f8812 0x28cc156819c83f7 0x107456980870dd2 0x9cc5ba85d10bae) (w 0x63c1d381fb0e76 0x30145a484090252 0x2b9c202412990ae 0x4a46028409083e)))) (q (q (q (w 0x63e1ef81008253 0xc0c0798203886a 0x5040a4884116de 0x4a43b788a50a42) (w 0x24143de88890812 0x17a40b48bef10ae 0x50406c88af0bde 0x4a43b788a50a42)) (q (w 0x3ce42b88890812 0x10dc5c581af11ed 0xf8460b41af8812 0x154c22c81af0982) (w 0x1c2048322835f 0x3cc1908701000f 0x4a43b788a50a42 0x17bc2f488890812))) (q (q (w 0x52442080d9115e 0x3ce21c88570282 0x49c18a88830ef1 0x364457879b0d1a) (w 0x27c3cd412781e6 0x1234201879a8253 0x3644578b59013e 0x17a4082808901e6)) (q (w 0xc5405c80c3018a 0x36445780f30f7a 0x177c3ee89808293 0x26144c6843515da) (w 0x270428c848d04b6 0x18342f788770aea 0x3012116c0890bd2 0xb1c116830306fa))))) (q (q (q (q (w 0x30c06281050d1a 0x36445787eb0172 0x3012116c0ef01e6 0x229c4368be50062) (w 0x3cc16380890bd2 0x1cfc60f860e84cb 0xc4c1328323929a 0x3cc06c88af0bde)) (q (w 0xc8a132c22d0bd2 0x17a406c88af0bde 0x245c2468b588647 0x22bc1328323051e) (w 0x3cc0a4822d01b2 0x4c45be81290112 0x5242048b59082e 0x89a0a4c60d0fd6))) (q (q (w 0xdbc1168417183e 0x36445785ef0fd6 0x4a2113cb590c1a 0xc5422a841d0672) (w 0x89c09887bd1282 0x3cc2048b5916ea 0x1bb430680d9115e 0x10e40a488f10e7a)) (q (w 0x8d43b7818a8253 0x14ac29088a502ae 0x52644484390812 0x22b422e80a9136d) (w 0x27c4a488d9083a 0x4dc307879b0e7e 0x17a400d88ab0292 0x36445780f30bde)))) (q (q (q (w 0x6e3de84390812 0xb1c43b41498172 0x62e2f481050d1a 0x22404f828f0f35) (w 0x1d2434c818b017e 0x2e42f4825d0c1e 0x4a4420830f0bde 0x3bc07980d9115e)) (q (w 0x90c09840b98292 0x18240ab833d10de 0x149c29088ab114a 0x22240a480b90a56) (w 0xeea05cc4390fd6 0x4a64788b2b159a 0x6820a4c0ad0b15 0x56c039418b87b6))) (q (q (w 0x89e2048b2880e7 0x512116c03d1671 0x2df4098426582fe 0x18345ac86590036) (w 0xc8e602840901b2 0xb1c3cd81270731 0x183c3a486f501fa 0x210418785ef0bd2)) (q (w 0x3cc06c88af0646 0x10d2093c8890a56 0x94c0b6838504b2 0x2ae45ba8609114a) (w 0x7ec39d8755174a 0x2e429581270602 0x222460285ef0812 0x22bc1918841061e)))))) (q (q (q (q (q (w 0x1ca093c0f301b2 0xb1c596407384d6 0x3343a4879b0dea 0x175c29080870c1e) (w 0x4c419e8437114a 0x10243f58b7d0036 0xc8c420830f0bde 0x1de407980d9115e)) (q (w 0x1cec03985e900a6 0x301409380b900a2 0x2524153401b9112 0x2aa411488ad085a) (w 0x13402482e90ef2 0x1dbc452803b008a 0xc3c3f6848d0812 0x2e401e827d1082))) (q (q (w 0x3cc06c88af0036 0xa74105818c8037 0x10e2039c26f0fa2 0xeb4071401b8036) (w 0x73a05cc299053e 0x223c136829902f2 0xadc04340cd90e6 0x151428b40f3881a)) (q (w 0x1c9c5144127861e 0xc2c12e80fd06d6 0x1a6437186f50be6 0x7ee13783a882f3) (w 0xeca105c2c317f5 0x1a4c1cd419f833e 0x966034854b0782 0x9ae0bf84c712e1)))) (q (q (q (w 0x29c205cc0b906b5 0x6aa13ec3130ae2 0x26320d5c14d0916 0x51400c8a0b0316) (w 0x15ea0a2c04d00a2 0x23b20bdc4dd02f6 0xf3436f84b70072 0x5c00c40398ab2)) (q (w 0x11bc006c00d0026 0x8a4501401388fa 0x12ac5184017808e 0xc8456f83468317) (w 0x275c0178162854f 0x155c12285ba805f 0x14b441d41638916 0x27a44e18204856f))) (q (q (w 0xd4c33042058aee 0x4d40fd825106f2 0xdb20fdc49b0662 0x86c3304251826a) (w 0x16fc006421b8a22 0x25b42c6800c85d3 0x129c26d4313826a 0x4400c432388da)) (q (w 0x2dba005c0150016 0x212c3e380118642 0x3200ac8cb116e 0x11b4006433592da) (w 0x8444b684d907e6 0x2874006433d826a 0x496092874b0952 0x4d41ac839f0755))))) (q (q (q (q (w 0x28744848334868f 0x12a4259800c866b 0x5642ab8b3686a7 0xc4e258831286b7) (w 0x621b2c15909dd 0x9bc028c04d00a2 0x5f402581a886db 0x2be057888c8097)) (q (w 0x21da0d4c0eb117d 0x5cc091436f8222 0x79a058c3870162 0x1b32091c20b07aa) (w 0x7cc1a8836b03aa 0x27bc087830d171e 0x5fc13280b883ab 0x79e26384e5055e))) (q (q (w 0x7ce279836b12f9 0x15dc26e817f0ca5 0x166c0e3800c855f 0x13744ff85770ce2) (w 0x71e12686710aee 0x25c41ae803d0171 0x5fc30184e5098e 0xdf61d1885486bb)) (q (w 0x6321c3c1090b49 0x52407e418d841a 0x27bc1868167075e 0x17d412e86e3052a) (w 0x8362af8bc08293 0x1daa014c02904c1 0x17c416e4261879e 0x9742db87c285bb)))) (q (q (q (w 0x17a430787490d32 0x740ff43998bea 0x5b4056800502a2 0x1a6435e8b6f052e) (w 0x1b8c12e85f5052a 0x765108378800b 0x85417b803f0319 0xa94516403f8202)) (q (w 0x1d2437a81df059a 0xf241308388831b 0x12740cf849683bf 0x1b1c37c81df085e) (w 0x59c0b6816b03c2 0xf144ed85c90b9a 0x1c243a486e3016a 0xafc3a287330e7a))) (q (q (w 0x67e0a0883682d7 0x10e3eb80430311 0x2a7a0c4c25d0c69 0xadc00641df8586) (w 0x7fe16480fc83c3 0x15dc33783eb03c1 0x1e8c163868683c3 0x3210ac5e90f8a)) (q (w 0x46c42f426188e6 0xa9622088528237 0xe215bc55706c9 0xe600581ad0cda) (w 0xa62166c0a30031 0x36214cc09102fe 0xbde3e784ad0882 0x2ae4278815909a5)))))))) (q (q (q (q (q (q (q (w 0x2c28c858509ca 0x342aa821286cb 0x14643e784bb096e 0xcec0df89fe86f3) (w 0x17845db865b0cae 0x12dc006851906f2 0x2c0be87cf0976 0x10240528b7c837f)) (q (w 0x21845cf87908677 0x22b2087c10f0216 0xde616482c707a2 0x34204898f1125) (w 0xbdc3e784bb096e 0x12dc3f0800c8713 0xb721cdc7cf0976 0x1dbc3cb888b08ce))) (q (q (w 0x22404a80a30032 0x299216ec2f70812 0x10243e784bb096e 0xbdc42982c905ba) (w 0x78a1d1c3890736 0xb242cb8b7d0112 0x34429858706ca 0x10241d183890bd2)) (q (w 0x1f3c25d84b7095a 0x1f3c3218aeb05ee 0x244540436585ee 0x222c2f888770606) (w 0xe8e17b87cf097e 0x165c54085f510ed 0x214c16483a3055e 0xbdc3e784bf095a)))) (q (q (q (w 0x6fc2cb42af8bd2 0x22404a81e30032 0x10240ee8b7d02ba 0x214c16485e9095a) (w 0x34157851905ee 0x2bac3e784bb096e 0x224c17b87cf0c86 0x12dc0068365035a)) (q (w 0x57617b87cf0976 0x12dc00680391125 0x6b617b87cf0976 0x2df20dfc3310531) (w 0x71444581570402 0x1e5c23381bf107a 0xbdc448800d0812 0x12ec25b800704e6))) (q (q (w 0x5740d682b50f9e 0x18140038226835b 0x5760ae81ad038e 0xe6c0d6c2dd16f9) (w 0x342048a79037f 0xb243e784bb096e 0x7161c482f710a6 0x12dc0068409037d)) (q (w 0x6fe16487cf0976 0x6fc0e3c243145d 0x12dc0068853038a 0xe2417b87cf0976) (w 0x7161648902837f 0x224a0dfc1bf02b9 0x340df803905ee 0xe63e784bb096e))))) (q (q (q (q (w 0x1f8c3cb82d50359 0x12ec25b800d0812 0xe601c82f70f9e 0xe429481c71121) (w 0x1f3c25d84b7001a 0x1e5a01cc15d05ee 0x190c575810b0fc6 0x12dc00682f70812)) (q (w 0xcec01c87cf0976 0x1f3c25d84b7001a 0xe63e784ad01b2 0x14fc29d822303c9) (w 0x42e30481e681b3 0x5763b581bb1041 0x51e12d8147122d 0x13ba0d6c1f70c89))) (q (q (w 0x27c3ce41bb898e 0x78e0b689a6837f 0x4a20fbc4ab0825 0x157c0064129861e) (w 0xfd41fd800c8487 0x7de0fb8b3a8533 0x17e433a80e70669 0x23c453840e78ed2)) (q (w 0xb7651b8054855f 0xfe4375818b0019 0x4cc10f418b8cea 0x1c1cf8200843f) (w 0xbde33d83348403 0xcc624284750019 0xcd616182d30d85 0xca20e7c00b039d)))) (q (q (q (w 0x2c44743298016 0xdee005837a86cb 0x2f4a134c00b04d1 0x2c06743898016) (w 0xa2e005828a819f 0x26a004c00b0011 0x2c210409b8016 0xe7e005844a8737)) (q (w 0x8120f7c00b03dd 0x2c0d742058016 0x2e00580cc835f 0x33623c81f70315) (w 0x2dd443786df0541 0x26cc20d418b8812 0x102454e84350dbe 0xe8e04a80508543))) (q (q (w 0xbda199c3331692 0x23412a42f7826a 0x30212ac25d0116 0x11dc0064117822e) (w 0x1cda0fbc4ab03ee 0x4844b38a1b0e96 0xea60fb8b58874f 0x6ea1c0c2c70701)) (q (w 0x13c1bd41bb89ca 0xca41b440498092 0x2e2027c2ef0516 0x13740bf829f06da) (w 0x254166428b8c16 0x82030c061012b 0x254060402187ee 0x184060416982d2)))))) (q (q (q (q (q (w 0x484127805300f2 0x11fc04b805080c3 0x93e1d180c480f3 0xb9214fc12115f2) (w 0x3ec4c342cd8212 0x25c04d841c81f7 0x44415842ef813e 0x15f44e183648563)) (q (w 0xb2c4d04369821a 0x6a165c25d04f6 0xb443d2436d8882 0x82c10781de85a3) (w 0x23643a486990bd2 0x18243b0420f8e7e 0x88c015885a86f7 0x14ec0f288c3117e))) (q (q (w 0xac42a41e58a7e 0xc6c07882a88447 0x1d24161825f0a6e 0x184c2f7873d11e2) (w 0x13f401b84fe81e3 0x88e11188a0806f 0x9ec5f285c901ed 0xcdc5b540f78bd2)) (q (w 0x81c13d425f8ce6 0xbec45042078bd2 0x20fc01c884c8553 0x22e401c88988587) (w 0x232c01c88a085f7 0x1eec01c87c88637 0x218c01c8854866f 0x225c01c88ae8747)))) (q (q (q (w 0xbae175884a8757 0x81a1d6c62110c1 0x5d2037c2d300de 0x74c5d541758bd2) (w 0x7e20e9c2c50bd2 0x1c6428089a106d6 0xb242f4830f07b2 0x183413783ca840f)) (q (w 0xb4e11a86c4858b 0x154c40a8013005d 0x8d4272852d10f6 0x120c13040138cea) (w 0x14441b48042805f 0x19bc0d1852d07e6 0x22dc3b8879c8087 0xda6111889684c3))) (q (q (w 0xda401c802b115d 0xe4464402b8636 0x39c44843bb913e 0xf0603a836881cf) (w 0x1e5a015c02b0745 0xe444a40e781ce 0xa0e26782828787 0x1e621e4c3c3110d)) (q (w 0x117a1e5c7a70072 0x1a6403743cd88c6 0x1be39f88d90e92 0x2802092c67b0249) (w 0x23c44f9827f0166 0x1cf41d988d90e36 0x146c214860f0e7e 0x17bc2f485910ace))))) (q (q (q (q (w 0x1bc09140b38c26 0x1d2434c873f0bd2 0x18d42e489f280df 0x9fe2f48b968247) (w 0x182c0f3828b113d 0xea64c483a88767 0x229444c83cf8c1a 0x79c44343d18766)) (q (w 0x164429385870c16 0xaa400d43d187a2 0xdac03181b88553 0x1b8c0fe81d3134e) (w 0x40c3ab874f0dea 0x9ec0a681bb0a92 0xc3c164837304f2 0x184c12e82b50bd2))) (q (q (w 0x300414482508207 0x6e6126867b0a3e 0xfcc0fec205169d 0x68c337823906c2) (w 0x6e442a81031146 0xaa444d851906b6 0x6c44f81d9107e 0x28e40ed420587a2)) (q (w 0x73c3b780950032 0x8d40ab835b0812 0x5ee30484e502f6 0x55c1e984a503ed) (w 0x6c0bdc17b039f 0x18c51441db840a 0x1bbc36e81d306d6 0xb241b982f104f6)))) (q (q (q (w 0x97415a85e9061e 0xbdc42c42058c26 0x22c420482050473 0x81406688b6840b) (w 0xbec44c88b51086 0x76e1e881db114a 0x73c44442058cba 0x76c2938591040a)) (q (w 0x76c2c88586840b 0x95414741db840a 0x97434c82b5026e 0x1d24371830f06d6) (w 0x20da102c5e90c1e 0x1efa128c84b0e82 0xc0c18a829d14aa 0xb1c1b742898c1a))) (q (q (w 0x1dec144837504c2 0x17a430782b5043e 0x982144c039137a 0xa244218207040a) (w 0x1cfc371869911b2 0x76c2f4860f0e92 0xe44de82fb1162 0x4d410080c084c3)) (q (w 0x21541ad81b88403 0xfcc25881fc8513 0x228c0d1866f03fb 0x1ed43078289063e) (w 0xaa426383b3107e 0x17a444c889f03b2 0x8e20d1c1db056a 0x5ec0d188b504c2))))))) (q (q (q (q (q (q (w 0x5fc0e5417b8346 0x68e27284c70c16 0x17bc10280790f31 0x190c0d1883f03b6) (w 0x1e60bd85911132 0x147c3cc82d5004d 0x7ca0d1c85506d2 0x6ec2b181d100c6)) (q (w 0x28e44d0814d003e 0x18ac16484490112 0x18e12e82b50bd2 0x2f0c39285990485) (w 0x1b8c34c80631142 0x20fc3da860f0e92 0x68c03c88a306ba 0x76c2f4889b1132))) (q (q (w 0x73a031c17b0b22 0x1e6031817b0b22 0x1e4130834710b1 0xcf2031c01b00c6) (w 0x4d433d80d106a6 0x27c3ca844880f3 0x10fc44640d18112 0x30ec0bdc2b30206)) (q (w 0x68e03180750516 0xf745b2820901c5 0x5fc16f826b162a 0x38e27284c70c16) (w 0x48425487d30425 0xb9c0c1845d0a92 0x30b442482c907fe 0x19fc21285e905d6)))) (q (q (q (w 0x5ec1a6864300ea 0x131c21281a301c6 0x18c00d807509ca 0x6e461a417b8c86) (w 0x18c00d807506b6 0x10fc448417f82f6 0x4840b441a380c6 0x5fc0d1818301de)) (q (w 0x5a6031801b02f6 0x5ee33781fd03c1 0x38a0bfc4c70b02 0x5a40bf8c3b06ba) (w 0x38e03184250036 0x13645eb86550201 0x6045ab87210a26 0x48404f8095001e))) (q (q (w 0x225406084b50c06 0x10fc03141018242 0x26840a6813e8303 0x414044894d08f6) (w 0x116c06586dd0f2e 0x4043dc8bcd0476 0x10942f482c90302 0xd3403a84e5098e)) (q (w 0x18c00d816902fe 0x18c03a82b301c6 0x5ec0dc886281c7 0x302080c4c706b6) (w 0x4d408d413f849e 0x27c2ee879082f7 0x5ec09f417f8112 0x1d40b480e30202))))) (q (q (q (q (w 0x18c47380630036 0x40613280c281c7 0x2540048b7d1345 0x19043b781e7064e) (w 0x131c3e5840906f6 0x13dc071815709ca 0x13dc21e80e282af 0x17d40ea80e282d3)) (q (w 0x60622083c882f7 0x68e27b80e302d2 0x17a413c81f904f5 0x254017841c8373) (w 0x40c3b786411126 0x11043e5888d0812 0x13dc07184e5098e 0x952081c1a302ae))) (q (q (w 0x1dfc376803311aa 0x204c1c0848912fe 0xad42f48113058e 0xce18785f504ba) (w 0x40c27b82a501c5 0x110413987968227 0x44c27b80e302af 0x23c419985148377)) (q (w 0x6ec203874f0882 0x44c0d184f701c6 0x6ee3e580e28347 0x2dd401741cb89ee) (w 0x2542208893083a 0x72c20480070c12 0x44c0d184f701c6 0x215408588368227)))) (q (q (q (w 0x254080840a8217 0x13dc07181cb000e 0x40c0b481130216 0x25f4045808e8203) (w 0xf94337889117ee 0xad42f484d709b2 0x48428082c904ba 0x23e5e687b9096a)) (q (w 0x2ac43cb8c030d8d 0x1b8c047845d08f6 0x236415a888d02f2 0x7c3a287330e7e) (w 0x183c3a486991342 0x224c16484490bd2 0x2ac1b5410380ea 0x97415a81030002))) (q (q (w 0x268400f86e3111a 0x17a430787490d32 0x1d444982c90892 0x171c240808e8003) (w 0x41f1871508ba 0x236438d87331342 0x1cf43a286e30d32 0x17a430787490e7e)) (q (w 0x224c164888d04ba 0x16fc21d400180ea 0x19bc09084a912da 0x15bc2df8ab8811f) (w 0x1e5c082808910fe 0x1ee411d845b0196 0x42c3866f011e 0x214c44a88930592)))))) (q (q (q (q (q (w 0x1f2c071801b087e 0x1d408083970bd2 0x1f2c1a3801a8003 0x6e414940018002) (w 0x97413a830d0162 0x183c3a486990dc6 0x23e16485e90a42 0xe4c26c81330eed)) (q (w 0x2f0c106854906c2 0x22841dd823d0cd6 0x2ae44b88a30552 0x15a40478af90f75) (w 0x21543e588970156 0x1d1439987490d32 0xbec1e485210c1e 0x4041cb85e90002))) (q (q (w 0xd3431180bc8163 0x600083c90162 0x484254896d05d1 0x25407240b18cde) (w 0x2f6303865f0366 0x159401b85c70a9d 0x1c8c39080bd006f 0x22441d0866f021a)) (q (w 0xd5c181822f044a 0x41410e8ac306a2 0xa7c09f87750f72 0x10fc41e8895043e) (w 0x1bd446c871b0352 0x183c3a4873f0e7a 0x32e16480750bd2 0x2e00588fb056d)))) (q (q (q (w 0x2ec26883f302dd 0x564122816303ba 0x19bc09f800b06ca 0x14642c386831862) (w 0x6ec3e5801b0196 0x40808397186a 0x2e62005c0750566 0x2e00580bb868e)) (q (w 0xdc33184cd0179 0xeec1d0866f0e46 0x1dcc181822f044a 0x41410e8ac310ee) (w 0xa7c09f87770f76 0xb243e58897043e 0x441f889b1146 0x1cfc46c87490dea))) (q (q (w 0x1484307873d0e36 0x17a400582fb0792 0xa0a01bc101072e 0x19ac4b9851f10ce) (w 0x1f2c44b82a9047a 0x181c08080371142 0x2154000883f1146 0x1f2c01140378016)) (q (w 0xdc000883f017b 0x14405f40018016 0x2e090809f012e 0xde15880610ee9) (w 0xa7c61a82e50555 0x4fc09581c5020a 0x2ec000843d0036 0x3052030c0750566))))) (q (q (q (q (w 0xa7c09f87bb020a 0x1d2437a87cb112e 0x17a444385210c1e 0xe5c00088990592) (w 0x4fa05dc0610202 0x18405d87cb12aa 0x227c0db87768177 0x1f2c44b82a9043e)) (q (w 0x17a430787450e66 0x148405d8001072e 0x4040308899110e 0x4111836c8003) (w 0x605d8061110e 0xcac07881d70d91 0xad42f483150cfa 0x1d2437a82c90c26))) (q (q (w 0x262a030c73f11b2 0xe449240bb8212 0xdac12a82ca8197 0x80c028830300f6) (w 0xcdc09084af017e 0xf0c3b4831b011e 0x115c04480cb0756 0x22e416183a313b2)) (q (w 0x1a643718425056a 0x26f42f4860f0e92 0x420481010072 0x1f1c08b87a480f7) (w 0x26f4212820501a2 0x1ec08080010072 0xbc423d81c4811f 0x1cfc309817f083a)))) (q (q (q (w 0x38e20487490d32 0x3365cf80cd0f45 0x33406880a90839 0x4a41b581b906f2) (w 0x974187820507b2 0x1d2434c86e30e7a 0xe44de85e90c1e 0x109403184090202)) (q (w 0x81c41e40a98002 0x23643a486990dc6 0xa9406c84410e7e 0x17a4307873d11e2) (w 0x1ec0808039137a 0x1e5a066c001084a 0x334220808f173e 0x1ec1528425040a))) (q (q (w 0x40808039137a 0x18fc2a98214811f 0x132c22e8893173e 0x1afc367823307d2) (w 0x124c1de817110fa 0x43c0bd82b9171e 0xaec15e808f01de 0xdac4b481b90fca)) (q (w 0xc3c10281d307b2 0x1bd43a282b504ba 0x1c4c3a486990dc6 0xa9406c84410e8e) (w 0x17a4307873d11e2 0x1ec0808039137a 0x20f40668001084a 0x2a4c424408f8882))))))))) (q (q (q (q (q (q (q (q (w 0x1ec44b3805b070a 0x306c13d81370b96 0x1da45cf80890f1e 0x1d2434c80a91096) (w 0x17a4307873d0e36 0x1ec0808039137a 0x6c000842500c6 0x184554405b811e)) (q (w 0xb2431883b7062a 0x236430982e10bd2 0xbfc3c740618e7e 0x63c3f6830308fe) (w 0x48425789f9072a 0x117403087b112ce 0x81c13e82c90c62 0xad406c805b0c26))) (q (q (w 0x23643a486990dc6 0x183c39e88f10e7e 0x40401c89bd0bd2 0x6c212806300f6) (w 0x17e202dc001011e 0x38c4308769039a 0x6c02d88370236 0x17a4307807b011e)) (q (w 0x4040008039137a 0x186073888880b7 0x224a03dc6eb074d 0x40435b808f973e) (w 0x22da054c5210002 0xcc05440cd9242 0xcc0668001084a 0x16c00084250202)))) (q (q (q (w 0x148403088928153 0x109405480630a36 0x110a030c05b0002 0x2b43bf801f064a) (w 0x2a2408489bf02e6 0x17a403082c70c76 0x40401c89bd056a 0x18c290830f04ba)) (q (w 0x16c00084250152 0x1ee433a807a803f 0x7c44985871112 0x40405480630a42) (w 0x7e02d8001084a 0x7c080868300b5 0x21642908852803f 0x16c00f810100c3))) (q (q (w 0x29c434d81b8803f 0xb240b984f904e2 0x45a03dc30f04ba 0x1ec3df879d037e) (w 0x109426481950066 0x4040008039137a 0x222203dc01f00b6 0x148408086b70332)) (q (w 0x2a6000842500c6 0x18ec37684f9055d 0xe44de80a90672 0x18c18782c90202) (w 0x2222054c001084a 0x1ada005c7b90016 0x22343dc800b006e 0x148405485871112))))) (q (q (q (q (w 0x1094080807b00c6 0x1a0c00f805b0002 0x404030805b0202 0x40402d8c3100b6) (w 0xe6a005c0010072 0xf9420a8a330c6e 0x132c1568ad31572 0x21c22e819d08a2)) (q (w 0x4142eb841d13f6 0x9cc113801900a6 0x184406f80c3027e 0x26f419084930c9e) (w 0x102426281010072 0x400380950666 0x1c1b687b8800f 0x1d1c47887130666))) (q (q (w 0x26f42f4860f0e7a 0x2c08080010072 0x3542fe4007898a 0x1e0058101000e) (w 0xb543dc82f10985 0x11040ab84090666 0x2c00080070c26 0x1c0658000800f)) (q (w 0x1e6c3a087a4800f 0x1f0c12681aa803f 0x4fc09a88a71156 0x26941b58165056a) (w 0x7d434c83210572 0x18c12e873d0e36 0x1d143a486e3084a 0xe44de85e90c1e)))) (q (q (q (w 0x4139801f0202 0xf7c4f68050806f 0x259c5a484af11f2 0x408088ad0f8e) (w 0x1d0400d4051920a 0xde000803700a2 0x173c32386e70669 0x126429d84fb015a)) (q (w 0x2694149836b0942 0xad419087fb09aa 0x1cfc46c8699084a 0x97439e871b03ea) (w 0x183c3a287490dc6 0xe44de86130bd2 0x1e12028c1010002 0x302029c2730666))) (q (q (w 0x241402985dd0112 0x1d2434c803700a2 0xe44de85e90c1e 0x421280630202) (w 0x224417b8888806f 0x18c01b85210a36 0xeaa01bc001084a 0x109400380370402)) (q (w 0x165c003c00b0002 0xd1c0054037898a 0x1e00380371082 0x4e411b84e90095) (w 0x9b420d809f0692 0x3e44a080c30172 0x2dd40a2817d05da 0x1c3c0488b591672)))))) (q (q (q (q (q (w 0x4042628409027e 0x4003860d0072 0x1c30683a90036 0x4041b3400b8002) (w 0x600580070002 0x36410c82c717c9 0x1bd400082b50bd2 0x1cf447887490d32)) (q (w 0x81c10280cc800f 0x1d2434c86e303c6 0x23c406c873f11b2 0x42f4860f0e7a) (w 0xe43d4840b084a 0x474040400b854a 0x1bd401c81c3040a 0x183c04a84090e92))) (q (q (w 0x102c21280010bd2 0x18240508b750182 0x1ea4204876f012a 0x60400582a50072) (w 0x16b2005c01b084a 0x95c20e8089000e 0x10942608941071e 0x1e01884090072)) (q (w 0x19a43f880f90d15 0x341138b3916b2 0x18342048b7510de 0x26cc243841a806f) (w 0x22413d828f0f2a 0x51c0038551006e 0x17a411381a1045a 0x2ce439e88f10d32)))) (q (q (q (w 0x1234306840916ea 0x2992003c74916b2 0x29ac04a808110de 0x17bc3078039000e) (w 0x10245ba8b590bd2 0x6c152800b0c1a 0xe406588ae800f 0xde5ba8a648017)) (q (w 0x664003c0070015 0x5441a580c08017 0x1e3c44181490eca 0x1bd415a8137062a) (w 0x17bc30787490d32 0x1ec2025c0010bd2 0x12c2f78785040a 0x183c39e88f101b2))) (q (q (w 0x2c1e785e90bde 0x2025c425000e 0xf3c426405180d6 0xf2c16385e90d0e) (w 0x12c01c8425066e 0x252025c00b000e 0x259c47c80c1007a 0x12e003804b0242)) (q (w 0x151c30d82c10191 0xa541498399015a 0x1cfc15a825d0642 0x17bc30787490dc6) (w 0x1a029c0010bd2 0x1ecc0298837079e 0xe4431800b0f22 0x20e2005c04b10b6))))) (q (q (q (q (w 0xf400c8b6f00fe 0x23e40608a2110b2 0x1d243718837180e 0x12c43185ef0c1e) (w 0x259c00085e90072 0x1c00584af0242 0x1e003800b0b7a 0x4204876f145d)) (q (w 0xf604787968017 0xf2441e8033036a 0x14a429584251112 0x224a019c0010a46) (w 0xf2441e8013036a 0x10940198a79145e 0x429185290a56 0x65401e4013800e))) (q (q (w 0xce21283c91026 0x1ee401983a91111 0x1c000852b0c1a 0x71c00640338026) (w 0x28bc11a803310de 0x1834000800714f2 0x1c29588530026 0x443de40078002)) (q (w 0x41d588a51082 0x4e029879c8023 0x183c39e871b0139 0xce2b380010bd2) (w 0x17442eb80d71465 0x72404a82270032 0x25243a08039035e 0x1c33b83710812)))) (q (q (q (w 0x183c3a486e3002a 0x42f480390f52 0x80c257836c807b 0x224c45b8b6f0606) (w 0x47c3a486e30002 0x734027404b800e 0x13e33b811f083a 0x1744194855b0735)) (q (w 0x12f45ba87370406 0x13c241802f153a 0x1024025867706e2 0x17a43078007023e) (w 0xf601c87a9007a 0x183c39e88f1077d 0xbdc008404b8bd2 0x1b8c00384250096))) (q (q (w 0xe43d4860f0e92 0xf52025c03d0bd2 0xf3400683ed0762 0x80c36484bd0972) (w 0x124429e83030632 0xad42f4816d16de 0x1a640c4873d11e2 0x1d24371800106ee)) (q (w 0x8c4003811f0c26 0x11741f6404f898a 0x2ae41d8841b07aa 0x80c25e84b90262) (w 0x17a45b783030632 0x41bb86990312 0x1c08f87490dc6 0x229202dc04f0812))))))) (q (q (q (q (q (q (w 0x1c027805b024a 0x183c01e804b0b22 0x12e2f480390f52 0x9fc4fd82d51369) (w 0x80c25e84b91572 0x23643a486990072 0x13e003811f0e7e 0x145b783370606)) (q (w 0x62402588c31172 0x1a643718425007a 0xe43d4860f0e92 0xf612e80010bd2) (w 0x1b8c5b7803313c5 0x42f4860f0e92 0x12c00987be8097 0x1d0400880af173e))) (q (q (w 0x1b8c0038425002a 0x183c3a287330e92 0x42f480390f52 0x120c3fc4013807a) (w 0x80c25e84b9001a 0x2dbc0198303118e 0x17a430787490dc6 0x56003811f0002)) (q (w 0x222c45b874106d9 0x1ea40038013002a 0x32009c03d0072 0x11741d889f9071e) (w 0x10d412c83ed00be 0x12342508499015a 0x25e43ce83af0022 0xc8446b88d1052a)))) (q (q (q (w 0x1efc45888b500a6 0x1c21282b50096 0x1cf4478873f11b2 0x1b8c1bb803d04ba) (w 0x1ea430787490d32 0x184c00085e90072 0xcc02d40118026 0xdb200ac5e90c1e)) (q (w 0xbc416a879d0332 0x54445873f0812 0x183c00986130022 0x462f480390f52) (w 0x140c484410055 0x1a64003834d084a 0x401c88951186 0x80c218818a8027))) (q (q (w 0x47c212831b0542 0x4c19b804f000e 0x4445c8b6f0606 0x1b8c212825d007a) (w 0xe43d4860f0e92 0xdb2008c0010bd2 0x20f4003834d04a2 0x4420540138022)) (q (w 0x5417b8840802b 0x4c0598849000e 0x21143d88039109a 0x2122019c0111086) (w 0x80c33d83030852 0x21044b384af122a 0x210c01c884d002a 0x1c019811f0022))))) (q (q (q (q (w 0x20405040118026 0x1dbc04a860916ea 0x4e00880390812 0x21bc01b4015898a) (w 0x25430480150067 0x5600884090ede 0x11dc02987d9003d 0x1d040f2800d0f8e)) (q (w 0x2dd40508013094a 0x1ea4307873d11e2 0x102430485e90072 0x1c1a6802b0022) (w 0x7da009c015084a 0xa143de801f9312 0x4430480a1091a 0x282009c013002a))) (q (q (w 0x4c1d58609003e 0xcc00a8011084a 0x1824204876f012a 0xbdc00340138022) (w 0x10243b7813a803f 0x54420801f0022 0x250414d40118026 0x10245ac80d316ea)) (q (w 0x1c01c84c50c1a 0x72009c01b0022 0x47c19781a704de 0x3402b8076802b) (w 0x1f441c5824700da 0xa645058073058a 0x3145f380550032 0x4c09a89891442)))) (q (q (q (w 0x4430680070002 0x1e0038011002a 0x640f480091571 0x139428c800b0392) (w 0x1c5178a79046a 0x1d43e340078002 0xeb2005c0070f76 0x1c3e54011800e)) (q (w 0x4c28f81068027 0xf1419c88a105a2 0x1d2437186f5061a 0x97400385e90c1e) (w 0xb1c04f82d0802b 0x17a418780fd0182 0xe4200fc0070002 0x2ac07a402b800e))) (q (q (w 0x48400f802b00ea 0x5400580130036 0x1d1439987490022 0xbac2f487b50c1e) (w 0x1c0aa4011800e 0x5403a837c802b 0x56008834d000e 0xd341b483c10565)) (q (w 0x460088015000e 0x1b8c003820710a9 0x236407587490d32 0x2be419b40158e7e) (w 0x15a400a81ff061a 0x1d2434c800710aa 0x5600085e90c1e 0xc045868d0181)))))) (q (q (q (q (q (w 0x34418583051342 0x7fc1e282c90a02 0x183c3a486990dc6 0x97431580010bd2) (w 0x7e57c87b28007 0xae00d851f0f21 0xac2ee8c270731 0xad447582d7063a)) (q (w 0x1b8c12e80b70d32 0x6c00a80030e92 0x1cfc46c80eb0026 0x4400085e90c1e) (w 0x5fc00f80070f6a 0x1d2434c80150006 0x183c39f88d901d6 0x6c00885e90f6a))) (q (q (w 0x20fa001c0070026 0x5641e8007087e 0x109c3dd40038006 0x9045b780050606) (w 0x108c23d841d027a 0x184c01382d50f32 0x974371873d06ee 0x4c00d81350312)) (q (w 0x1d2434c85691136 0x1c00085e90c1e 0x108c1b0812e800b 0x19cc01382d50796) (w 0x1a642b480051146 0x6c2f4860f0e92 0x1ee2002c0070026 0x10fc448801f80f2)))) (q (q (q (w 0x1b8c43580130036 0x142f4860f0e92 0x22c046842a804f 0xad42f485dd0732) (w 0x97405b86990e7a 0xae3a486e30002 0x6c015843f0ac1 0x11742468b528057)) (q (w 0xac54d8ab7152e 0x23c439f88d9004e 0x183c3a287330e7a 0x4c00d81350bd2) (w 0xc4c44a4027800a 0xae448867b067a 0x44001843f0009 0x6c01580070f6a))) (q (q (w 0x4400180270026 0x1e5a015c0070f6a 0x86c4018a390fea 0x10fc44a86731116) (w 0x23ac05a8303052e 0x143a486990dc6 0x183c0158591004e 0x4c00d80010bd2)) (q (w 0x4400387b50006 0x1c841eb82108057 0x243425a825f0ce6 0xac21f87b9112a) (w 0x4c00d8027000a 0x4400387b50006 0xe740b74003802a 0x83c044845d06fe))))) (q (q (q (q (w 0x1a642f4820b03be 0x1639f88d90e92 0x4600382a9113d 0x5600387cb0035) (w 0x1b5c005833f019d 0xe22013c0030bd2 0xa8c01388a30682 0x26c23f87770076)) (q (w 0xb42ea85e30032 0x21fc04b894901ca 0x11e4001812b013e 0x1c111822b1142) (w 0x5426280110002 0x2c4c0a78a62804f 0x25401880f68057 0x1a64478802b0112))) (q (q (w 0x1d2439e8777073a 0x4dc30780510016 0x415a85e90bde 0x4445084791136) (w 0x9c3cc82c7098a 0x2e00380150446 0x7b40f7820d15b5 0x25cc3358bc30b32)) (q (w 0x11e4154800b1146 0x22840018015098a 0x12cc1a4400b800e 0x135c0de81c10546) (w 0x50c1f980590076 0x904395809b08fe 0x107404b85d50bc6 0x8c0958a390706)))) (q (q (q (w 0x21fc04f8007098a 0x6c4074401188f6 0x704438818701b6 0x1f4c02c803b0cfe) (w 0x904395809b08fe 0x25c2b785e30bbe 0x28e41c18011083a 0x404f887f08f6)) (q (w 0x1e64095800b0c56 0xc00a84c50046 0x10c1cb4011800e 0x56003800103d6) (w 0x224011ca3915b5 0x1eec037839d08e2 0x4dc227845d08d2 0x1bd400582d507fe))) (q (q (w 0x183c39e88f10e92 0x1443bb83fd0bd2 0x4c00d8011002a 0x25b2013c007113e) (w 0x19bc36d83610266 0x1443bb80271146 0x4c00d8011002a 0x18c200ac007113e)) (q (w 0x236434e827b00e2 0x1bcc2e285c3129a 0x4441f780470dde 0xb542f483e700a2) (w 0x4115800b0022 0x23c40ba8540804f 0x118425186e50d32 0x15343a4873d01c2)))))))) (q (q (q (q (q (w 0xe1c1ff82f90a96 0x228c13b860f0ee6 0x226c15a85e903d6 0x4416a862b000e) (w 0xae000822b0016 0xf9404a84710045 0x179401f815d01f6 0x1ccc1a184b5000a)) (q (w 0x1d140c687bb0dea 0x17a430783870e92 0x37444d8003051a 0x4cc11585910022) (w 0x444380270eee 0x190c003801b0016 0xc600980150056 0x107405f840d0091))) (q (q (w 0x9ec318808908ba 0xd5c377894d11b2 0x2e9401140338bd2 0x179407d80ff012a) (w 0x4243dd8343096a 0x17142e183970066 0x1ddc099802b0062 0x541158887004e)) (q (w 0x1c00080130036 0x4416a80dd0006 0x2f442a400b8016 0x2e00180070016) (w 0x15bc55c40119732 0x2c03a82b2802b 0x9e23d82ee8047 0xd3c114843f0ee9)))) (q (q (q (w 0x11fc01d82a30606 0x6401385d50bc6 0x11ec04b8383083a 0x1bd4001809f10fe) (w 0x17a42f9860f0e92 0x8c164800b0002 0xc8c00640238022 0xae33785bf12da)) (q (w 0x8e00580230749 0x10fc011827310a5 0x8e00583a50016 0xc600580751125) (w 0x38411f8abf07a9 0xffc227846900de 0x23c43a486f505ea 0x2c2f9860f0e7a))) (q (q (w 0xce16a80010bd2 0x64c2b280831115 0x184413c824b0cbe 0x1a3c391854f0b92) (w 0xc1c18183110442 0x2c43dc8317070e 0x1c6c3a486990cde 0x1d446c81a90e7a)) (q (w 0x214c01988950c0e 0xc416a801100ba 0x17cc307873f0046 0xc00085e90016) (w 0xc241af40339122 0xbd41ff844f05f2 0xb5439e88f1056a 0x183c3a486f51042))))) (w 0x8ac2f4800b0be6 0x378002 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,12214665269),(2,113949560249664032748298293),(3,1761333),(4,127008291610771),(5,6980026421),(6,14631420108),(7,1013423726283423879),(8,15033237557),(9,794677),(10,113262919393428),(11,89464311009560253713162257),(12,9798992004),(13,1835104),(14,104465886871698),(15,1085491218207014942),(16,4888573283318027548572236979077265),(17,6979756060),(18,1491011),(19,15100780689),(20,801735851965055028),(21,1148550411231821984),(22,13221757061),(23,16980353230),(24,68176700833845),(25,61579631067189),(26,282116493962399353027904520016708133466542633772195870),(27,38388006967746840544845853),(28,2089175),(32,132506654711860),(33,9408924972110761869353),(38,9195020328),(40,4353900011494385623057),(46,1013416031312281672),(50,596749970605233053198351302801),(52,309519165997544756919495245870),(58,2072663),(62,792349635115928289197573988400),(66,14362001460),(73,11007057972),(74,1220742),(75,15100780691),(76,15503646772),(80,15503966423),(82,1220660),(83,14765236357),(88,140203907621023),(93,314474553190408538990575869981),(99,16912449588),(118,10738630665),(121,76776087812551867301527699),(122,16980295752),(138,292188911957478221355990458385),(140,933445176853336177676560818217),(141,16107700288),(145,114859316620751256066301993),(147,4259959615288764853431135390722284227186360375),(150,1013431975908974737),(160,1581108),(165,657599221734383657),(169,12282265652),(173,11073388584),(174,2256072900093568039018618189265635848134810929226922139678),(175,11611185204),(176,1107991073731543092),(181,155095132612409018360328211991417026175621318395374347340430516255),(187,14765449268),(192,8456511574),(193,711638567696916533),(194,9076838540037728886919),(200,12617965620),(207,100059853537332),(210,38387748672791914205339686),(214,33854018585804027250221100),(218,314474553042879622396837797929),(235,940931148534693700615275003949),(244,8560307171478016008233),(248,135800693096500),(251,123710025187543),(253,1148549861475885239),(257,8486502191233921974431),(292,1802373),(297,314468205850141137079292583977),(307,12282388532),(308,9408623198495705374772),(320,123709487816756),(323,846774597487591476),(332,123709689569425),(338,12885696576),(339,7647018130938571204382199099236383),(353,100064014549046),(358,38388006850631809420746781),(361,1139543212379816151),(364,1153045214563803169),(365,14765670452),(366,609136625549358398486132850729),(369,1013430326641557663),(377,14094467124),(381,126452293746774),(382,11806479219254303629329),(384,14430011444),(406,113948600771251126374162473),(408,14832746653),(411,86869875015710),(413,14430085172),(418,35062685984355792753778705),(428,1310867),(432,1148541615004549206),(433,103365100068916),(438,1835081),(451,35667148894162008299266077),(454,995365345026703420),(457,111225344855152481691770897),(462,1013430876330254481),(463,120955272724532),(465,105561572687936),(469,123153758814294),(474,129757539770420),(476,124805576818740),(477,131949851967574),(484,8456421448),(485,85770363387932),(487,15101255863),(489,1080990919061856388),(499,11806479192864413949969),(502,4686036008454570442844),(504,794711),(511,572025879132864572),(512,314474553079813667132507963450),(519,135254830178519),(532,572025879736934462),(538,14899929286),(546,4685968447310448222249),(554,14765711412),(565,140200014921900),(575,15100780680),(581,16175145000),(591,14429495348),(596,1153045214363123871),(618,572025879535616062),(625,37783433390982034291671069),(651,21104030011616605112678070520719589436),(654,123705862897680),(686,15101288500),(697,314474553190408538990240464925),(711,933473892936837304670130462761),(745,7896071240446439505981),(754,1013423728363823249),(779,37783470270965980770877486),(793,1711436585126035516),(800,8560329705974398599375),(802,33854018585804027250196524),(812,1144049557564457012),(835,35062685984358542472372253),(844,3547445),(862,3547433),(881,3547447),(890,3547457),(898,38388006850631808145678353),(899,1035949974516015238),(912,123709890871368),(918,11806425149670295044137),(919,628949710585643654533508235424),(921,3481969),(941,11437553318590417354790),(946,123705862881296),(947,88512699531280),(951,127008023134343),(963,9445746393866841620625),(980,17047142519),(997,1753185),(1005,116009483796532),(1028,4686035992508094652447),(1038,139103322169396),(1040,96718677764131257546350633),(1087,15101100189),(1132,3416445),(1144,3383679),(1170,17046683745),(1236,628940642424331266672850886798),(1261,11437373174605322436639),(1281,10920936392637465042952),(1284,135254360244371),(1288,999917325514866823),(1295,128107198849172),(1297,945824647734861876),(1302,11806425149670160670752),(1303,15435898921),(1307,9076843046387410083975),(1308,15101173908),(1337,9297978754048064987190),(1338,9298194926832661831741),(1339,1134992872836702269),(1340,16106987561),(1356,1711506404651393084),(1358,118211393142943),(1364,572025879132880958),(1372,14631420101),(1390,11806479219254303899693),(1392,314474553190408538990576066592),(1422,127558516547717),(1449,1013431976714305617),(1451,9076870068535266394247),(1466,135254360342735),(1480,1139543212446990500),(1493,11806488200064943972400),(1511,123705729646728),(1554,74357719596934552620417159),(1562,12885614656),(1565,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2534202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x17940ae872116a5 0x225425a8775000a 0xe1c08287b9006e 0x20841158a2d0606) (w 0x1bd4001828d00a2 0x48c00887450e66 0x2a6401987490d32 0x2364011803105aa)) (q (w 0x42f9860f0e7e 0x162f4800b00ea 0xd640c1832f0039 0x214c0fd8135112a) (w 0xc0198591000a 0xaa001c0110016 0xa002c13307fa 0x3d2001c00b087e))) (q (q (w 0x4001852b000e 0x14ac00388868017 0x214a008c0010006 0x22540da8809003e) (w 0x14a453c8a2f0086 0x14ac00588930a46 0x6c00880010006 0x1e5a00ec0070026)) (q (w 0x1c141668775004e 0x17442982c90022 0x224c294801d107a 0x29e402188950016) (w 0x1c009801b145e 0x4600080030a56 0x54016839d05b9 0x27c43f847b08fe)))) (q (q (q (w 0x28bc30584e50a32 0x1ee4090801d107a 0x4001852b0022 0x3ca00ac0130036) (w 0x28dc58e801904de 0x10c0058519017e 0x28bc30584e514f2 0x1ee4090801d107a)) (q (w 0x4001852b0022 0x1e00380130036 0x2ae417185a70951 0x2540f4800f16ae) (w 0x48400a80070146 0x139430580110f72 0x6c28c8a79145e 0x14ac00e883d0026))) (q (q (w 0x2e42000c0010006 0x40ad848b0772 0x1ee424981a48007 0x5b41298385153a) (w 0xbc41e888b061e 0xe43d480c708aa 0x249451784410002 0x1944d440078072)) (q (w 0x1c152400b80ce 0x50405282d30006 0x4063845508e6 0x56c0f88b748007) (w 0x3e0008409014a 0x31c40e80030035 0x282400c40038002 0x46304876f0716))))) (q (q (q (q (w 0x40a080070235 0x22942b38444800f 0x215c42088af1156 0x20740a08003000e) (w 0x11540178011001e 0xe4204849f018e 0x183432c40038002 0x405280390006)) (q (w 0x31c03a80848007 0x9a2001c0010006 0x113420740078052 0x3c22a81f1001a) (w 0x4042400f814a 0x40ad800e8027 0x30a007c0010676 0xbcc1c18019009a))) (q (q (w 0x56c05287db0126 0xd8c00c40158002 0x124c15d87671422 0x2aa41ff8115091a) (w 0x138c2048a23014a 0x7600086130bce 0x1e5c27286410661 0x102428c852b145e)) (q (w 0x1c1a00fc00108aa 0x287c50885b10142 0x124c2b285490ece 0xfb408a801d091a) (w 0x138c00f8aa909aa 0x127c05286130bce 0x400184091446 0x22d200ec30f0bf6)))) (q (q (q (w 0xafc1e9858f0802 0xfb41ff848d091e 0x29e43078aa909aa 0x17ec14680250bce) (w 0x1024511849f061e 0x1f2c00e80010006 0x190c2628681002a 0xcb200ec0030c56)) (q (w 0x74152401f8606 0x22941408a74803b 0xffc307848d0b1e 0x17ec3158a2f1552) (w 0x8e00085e7061e 0x6400480111571 0x127c18084090ede 0x117401180098002))) (q (q (w 0x46000800308aa 0x174c3cc845d0175 0x4cc09684d7006a 0xa443bb83f304c6) (w 0x5b42b88017113e 0xf1c26a889b0852 0x1af43718aa9091a 0x184c3a486f503ae)) (q (w 0x183c39f88d9061e 0x662fd852b0bce 0x174c095847b0e5d 0x23644788019024e) (w 0x1cfc39e848d0dea 0x183c0068aa90e92 0x179c2ae8a390a56 0x4444d8897110e)))))) (q (q (q (q (q (w 0x94001862b061e 0x542fd8643051a 0x46000801d014a 0x10d4090801f0405) (w 0x183c42c82a70f66 0x14ac004855d03ee 0x214c42a88570bce 0x17ec001801d0022)) (q (w 0xa1a008c001002a 0x1d6c0cb825b029a 0xafc0d6864502ce 0x236428b81d70576) (w 0x46437a86e30d7a 0x183c29d87490e7e 0x184c146802509aa 0x42f3830f0bf6))) (q (q (w 0xb6c2ea8b568033 0x25c23d80a70296 0x451784e50a32 0x85c0108774803b) (w 0x117457085730222 0x1ee409084b309ae 0x743cb8a77059a 0x14ac51785790082)) (q (w 0x18ac2c883f30032 0x28e42ae800d078e 0x400185e7014a 0xafc034859e803b) (w 0x1ccc1aa8bab05b2 0x1d243a2822b0dea 0x6424684950ada 0x29e455484d50c1e)))) (q (q (q (w 0x18ac2f3801d0cfe 0x17ec321828d004a 0x28e42ae800d078e 0xc1f8801b014a) (w 0x4461a8001061e 0x460008141002a 0x1d94140802b1145 0x1e0a00cc0010796)) (q (w 0x147405884b30016 0x3741678687066e 0xe8c2f3828d0032 0x157400683f30282) (w 0x2c4451400b8002 0xd1417d83370012 0xeac51c800b002e 0x5041d180a50302))) (q (q (w 0x14ac30787490d7a 0x17d400185e70792 0x4cc3c3400b8002 0x50401c867f0f06) (w 0x1f407640198002 0x18ac00b8a030032 0x183c3a486bd0dea 0x8ac2fa85e70a56)) (q (w 0x40a083a30776 0xed4612839e802f 0x66c2a4847b02ca 0xbf402383930796) (w 0x8ac1e4852b0006 0x160c27281410746 0x15740528a39001a 0x400488a30c06))))) (q (q (q (q (w 0x18cc18586168033 0x174c22e872d0c62 0x1ddc14c812d09ae 0x228c03e83610032) (w 0xf1c00b82fb0012 0xeac2ae8a39001a 0x2c1dd822b0302 0x1bd435e88d90e66)) (q (w 0x183c3a4873f0e8a 0x941d183c90a56 0x179c0a080a5051a 0x2600085f50006) (w 0x2e0088015087a 0x1ee451783450ee9 0x179c0588043000a 0x40a088530006))) (q (q (w 0x1145e787b8800b 0x2940b68a0313b6 0x50442988910456 0x183c3a486bd0dc6) (w 0x17d400185e714f2 0x5ac39640178002 0xa34012830d15ba 0x1a00cc7490dea)) (q (w 0x9241cf85e3030a 0x28e4006847b05b6 0x180c272855d014a 0xc0c2f240078002) (w 0x29dc1f3872d0eea 0x643dc80070f2e 0x1d2437a80171116 0x1453c88910c1e)))) (q (q (q (w 0x18ac44a888d10a6 0x17d400185e70282 0x28e40068009084a 0x10fc000855d014a) (w 0x44004800b0036 0x54c41e4005802a 0x4c21f800102b6 0x18340b04007801e)) (q (w 0x20f40528141110e 0x29cc1c640098002 0x18ac0cf82c305b6 0x102414083cf0002) (w 0x241b6852b0006 0x140098001000e 0x240028c3a8013 0x11ac1ff88948017))) (q (w 0x28bc0af82bb08ba 0xc0a9819102ee 0x10fc00082670132 0x24002800b000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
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
  intro h28 h44 h60 h64 h75 h76 h92 h100 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2534202 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R Z2059 u100 100),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1314 u28 28),Z2371,(R Z3313 u124 124)⟩,⟨(R Z775 u75 75),Z1551,Z2618,Z3668⟩,⟨Z972,(R u106 Z1756 106),Z2842,Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1193,(R (R u106 Z2168 106) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z499 76),Z4131,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1392 u75 75) u92 92),Z2402,Z3412⟩,⟨(R u76 Z810 76),Z1572,(R u60 Z2655 60),Z3792⟩,⟨Z1021,(R u101 Z1891 101),Z2887,Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1219,(R u60 (R u44 Z2240 44) 60),(R Z3210 u122 122)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z4159,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,Z1506,Z2432,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1597,(R u101 (R u85 Z2736 85) 101),Z3860⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R u57 Z2918 57),Z3975⟩⟩,⟨⟨⟨Z331,Z4077,Z331,Z331⟩,(R u57 Z1245 57),Z2339,Z3260⟩,⟨Z684,Z1532,Z2488,Z3577⟩,⟨(R u114 Z929 114),Z1648,(R u114 Z2797 114),Z3884⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R u121 Z2943 121),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3039 121)⟩,⟨⟨Z459,(R Z4105 u100 100),Z459,Z459⟩,(R Z1339 u122 122),Z2375,Z3319⟩,⟨Z780,Z1557,Z2630,Z3716⟩,⟨Z983,Z1788,Z2852,Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1199,(R u44 Z2177 44),Z3155⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1470,Z2412,Z3467⟩,⟨(R u76 Z815 76),Z1582,(R u60 Z2665 60),Z3820⟩,⟨(R Z1036 u92 92),(R u101 Z1896 101),Z2900,Z3961⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4061,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1223,(R u37 Z2281 37),Z3231⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,Z1513,(R u44 Z2448 44),Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),Z1603,Z2753,Z3864⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R u57 Z2925 57),Z3980⟩⟩,⟨⟨⟨Z344,Z4083,Z344,Z344⟩,(R u121 Z1268 121),Z2349,Z3292⟩,⟨Z718,Z1538,(R u114 Z2583 114),Z3602⟩,⟨Z943,Z1656,Z2813,Z3898⟩,⟨(R u85 Z1109 85),Z2026,(R u60 (R u57 Z2950 57) 60),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3105⟩,⟨⟨(R u76 Z486 76),(R Z4110 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1363 u28 28),Z2390,Z3325⟩,⟨Z791,Z1561,Z2643,Z3756⟩,⟨Z989,Z1811,Z2859,Z3946⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1203,Z2213,(R Z3181 u64 64)⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R u85 Z1487 85),Z2416,Z3500⟩,⟨(R u76 Z820 76),Z1586,Z2680,Z3828⟩,⟨(R Z1040 u92 92),Z1905,Z2906,Z3965⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4066,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1228,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z660,Z1517,Z2476,Z3563⟩,⟨Z897,(R (R Z1629 u28 28) u64 64),(R Z2778 u50 50),Z3874⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z2935 121),Z3984⟩⟩,⟨⟨⟨Z379,Z4089,Z379,Z379⟩,(R u121 Z1280 121),Z2359,Z3299⟩,⟨Z728,Z1542,(R (R u114 Z2591 114) u122 122),Z3616⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),Z2824,Z3904⟩,⟨Z1129,Z2031,(R u60 (R u57 Z3001 57) 60),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1187,(R u106 Z2161 106),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z495 106),Z4126,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1388 u75 75) u92 92),Z2398,Z3339⟩,⟨Z805,Z1566,Z2647,Z3773⟩,⟨(R Z1013 u28 28),(R u44 Z1827 44),(R Z2880 u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,(R (R Z2220 u75 75) u108 108),(R Z3205 u122 122)⟩,⟨⟨(R Z534 u12 12),Z4153,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1496,Z2421,Z3510⟩,⟨Z827,Z1591,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z2910,(R Z3969 u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1232,(R u101 Z2322 101),Z3252⟩,⟨(R Z669 u69 69),Z1524,(R Z2484 u108 108),Z3570⟩,⟨(R u114 Z922 114),Z1634,Z2793,Z3880⟩,⟨(R u21 Z1081 21),(R u101 Z1988 101),(R u121 Z2939 121),Z3988⟩⟩,⟨⟨⟨Z404,Z4094,Z404,Z404⟩,(R Z1310 u28 28),(R u106 Z2367 106),Z3306⟩,⟨Z760,Z1546,Z2601,Z3651⟩,⟨Z967,(R u101 (R u65 Z1698 65) 101),Z2838,Z3909⟩,⟨(R u21 Z1140 21),Z2051,(R u57 Z3011 57),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1154,(R Z2060 u100 100),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2372 106),(R Z3315 u124 124)⟩,⟨(R Z776 u75 75),Z1553,Z2619,Z3670⟩,⟨Z980,(R u114 (R u106 Z1758 106) 114),Z2849,Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1194,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4132,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1393 u75 75),Z2404,Z3418⟩,⟨Z812,Z1573,(R u60 Z2656 60),Z3810⟩,⟨Z1027,(R u101 Z1892 101),Z2888,Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R u44 (R (R Z2245 u12 12) u42 42) 44),Z3211⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z4160,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,Z1507,Z2434,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1598,(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),(R u57 Z2919 57),Z3976⟩⟩,⟨⟨⟨Z332,Z4078,Z332,Z332⟩,(R u57 Z1248 57),Z2343,Z3261⟩,⟨Z689,Z1533,(R Z2511 u50 50),Z3579⟩,⟨Z930,Z1652,Z2803,Z3886⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2944 121),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3040 121)⟩,⟨⟨Z465,(R Z4107 u100 100),Z465,Z465⟩,(R (R Z1340 u92 92) u122 122),Z2379,Z3321⟩,⟨Z781,Z1558,Z2639,Z3726⟩,⟨Z984,Z1808,Z2855,Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,Z2183,Z3158⟩,⟨⟨(R u106 Z505 106),Z4137,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1475 85),Z2413,Z3488⟩,⟨(R u76 Z816 76),Z1583,(R u60 Z2667 60),Z3823⟩,⟨(R Z1037 u92 92),(R u101 Z1898 101),Z2901,Z3962⟩⟩,⟨⟨⟨Z173,Z4063,Z173,Z173⟩,Z1225,(R u37 Z2290 37),(R Z3232 u64 64)⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,Z1514,(R Z2459 u64 64),Z3540⟩,⟨(R u85 (R u65 Z875 65) 85),Z1605,Z2767,Z3866⟩,⟨(R u85 Z1069 85),(R u37 Z1960 37),(R u57 Z2927 57),Z3981⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R Z2351 u42 42),Z3293⟩,⟨Z719,Z1539,(R u114 Z2586 114),Z3610⟩,⟨Z944,(R Z1657 u92 92),Z2814,Z3899⟩,⟨(R u85 Z1110 85),Z2028,(R u57 Z2953 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z488 76),(R Z4112 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1364 u28 28),Z2392,Z3327⟩,⟨Z793,Z1562,Z2644,Z3762⟩,⟨Z990,(R Z1813 u100 100),Z2860,Z3947⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1205,(R Z2217 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z530,Z4149,Z530,Z530⟩,(R u85 Z1488 85),Z2417,Z3501⟩,⟨(R u76 Z821 76),Z1587,(R u114 Z2686 114),Z3829⟩,⟨(R Z1041 u92 92),(R u37 Z1907 37),Z2907,Z3966⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4067 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1229,(R u101 Z2316 101),(R Z3236 u64 64)⟩,⟨(R Z665 u69 69),Z1518,Z2477,Z3564⟩,⟨(R Z906 u50 50),(R Z1630 u64 64),(R u114 Z2790 114),Z3875⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z2936 121),Z3985⟩⟩,⟨⟨⟨Z386,Z4090,Z386,Z386⟩,Z1282,(R u106 Z2361 106),Z3300⟩,⟨Z743,Z1543,(R (R u114 Z2592 114) u122 122),Z3617⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),Z2829,Z3905⟩,⟨(R u21 Z1130 21),Z2045,(R u60 (R u57 Z3002 57) 60),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4033,Z35,Z35⟩,Z1188,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z496 76),Z4127,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1389 u92 92),Z2399,Z3341⟩,⟨Z807,Z1569,(R u60 Z2652 60),Z3784⟩,⟨(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R (R Z2221 u75 75) u108 108),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z602 76),Z4154,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1500,Z2425,Z3512⟩,⟨Z830,Z1592,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2911,Z3971⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4073,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,Z2325,Z3257⟩,⟨(R Z670 u69 69),Z1527,Z2485,Z3572⟩,⟨(R u114 Z924 114),Z1640,Z2794,Z3881⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z2940 121),Z3990⟩⟩,⟨⟨⟨Z406,Z4095,Z406,Z406⟩,(R Z1311 u28 28),(R u106 Z2368 106),Z3310⟩,⟨(R Z771 u75 75),Z1547,Z2607,Z3661⟩,⟨Z969,(R u101 (R u65 Z1703 65) 101),Z2839,Z3911⟩,⟨(R u21 Z1141 21),Z2052,(R u57 Z3012 57),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),Z2064,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2373 106),Z3317⟩,⟨Z777,Z1554,Z2625,Z3701⟩,⟨Z981,Z1765,Z2850,Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4038 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,Z2170,(R u121 Z3144 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4134,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1447,Z2409,Z3425⟩,⟨Z813,Z1579,Z2657,Z3814⟩,⟨Z1028,(R u101 Z1894 101),Z2889,Z3959⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,Z1221,Z2276,Z3225⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4161,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,Z1511,Z2435,Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),Z1600,(R u101 (R u85 Z2745 85) 101),Z3862⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R u57 Z2922 57),Z3977⟩⟩,⟨⟨⟨Z334,(R Z4079 u100 100),Z334,Z334⟩,(R u57 Z1251 57),Z2344,Z3262⟩,⟨Z698,Z1536,(R u121 (R u114 Z2516 114) 121),Z3591⟩,⟨Z936,(R Z1654 u92 92),Z2806,Z3896⟩,⟨(R u85 Z1107 85),Z2011,(R (R u121 Z2945 121) u122 122),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3041 121)⟩,⟨⟨Z476,(R Z4108 u100 100),Z476,Z476⟩,Z1341,Z2382,Z3322⟩,⟨Z785,Z1559,Z2641,Z3742⟩,⟨Z985,Z1809,Z2856,Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,Z2188,(R Z3179 u64 64)⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,(R u85 Z1481 85),Z2414,Z3491⟩,⟨Z818,Z1584,(R u114 Z2674 114),Z3825⟩,⟨Z1038,(R u101 Z1901 101),Z2903,Z3963⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4064,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1226,(R u101 Z2304 101),(R Z3233 u64 64)⟩,⟨Z645,Z1515,Z2465,Z3545⟩,⟨Z883,Z1606,Z2768,Z3868⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1274 121),(R u106 Z2356 106),Z3294⟩,⟨Z723,Z1540,(R (R u114 Z2588 114) u122 122),Z3614⟩,⟨Z945,(R Z1658 u92 92),Z2815,Z3900⟩,⟨(R u85 Z1111 85),Z2029,Z2999,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),(R u106 Z2148 106),(R u57 Z3111 57)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4113 u100 100),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R Z1365 u28 28),Z2394,Z3328⟩,⟨Z797,Z1563,Z2645,Z3763⟩,⟨Z993,(R Z1814 u100 100),Z2863,Z3948⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,(R (R Z2218 u75 75) u108 108),(R Z3184 u64 64)⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,(R u85 Z1490 85),Z2418,Z3505⟩,⟨(R u76 Z822 76),Z1588,(R (R Z2698 u100 100) u124 124),Z3830⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),Z2908,Z3967⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4069,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1230,(R u101 Z2317 101),Z3246⟩,⟨(R Z666 u69 69),Z1519,(R Z2482 u108 108),Z3566⟩,⟨Z920,(R (R Z1631 u28 28) u64 64),(R u114 Z2791 114),Z3876⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u121 Z2937 121),Z3986⟩⟩,⟨⟨⟨Z400,Z4092,Z400,Z400⟩,Z1288,(R u106 Z2362 106),Z3304⟩,⟨Z747,Z1544,(R (R u114 Z2593 114) u122 122),Z3619⟩,⟨Z957,(R u37 (R u1 Z1678 1) 37),Z2832,(R Z3906 u100 100)⟩,⟨(R u21 Z1131 21),Z2046,(R u60 (R u57 Z3003 57) 60),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1190,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z497 76),Z4128,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1390 u75 75) u92 92),Z2400,Z3395⟩,⟨(R u76 Z808 76),Z1570,Z2653,Z3787⟩,⟨(R Z1015 u28 28),(R u101 Z1889 101),(R Z2884 u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4053 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,(R u60 (R u44 Z2229 44) 60),(R Z3207 u122 122)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4155,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,Z1501,Z2426,Z3515⟩,⟨(R u21 (R u1 Z836 1) 21),Z1595,(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u57 Z2915 57),Z3972⟩⟩,⟨⟨⟨Z308,Z4074,Z308,Z308⟩,(R u57 Z1239 57),Z2329,Z3258⟩,⟨Z671,Z1529,(R Z2486 u108 108),Z3574⟩,⟨(R u114 Z925 114),Z1641,Z2795,Z3882⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1312 u28 28),Z2369,(R Z3311 u124 124)⟩,⟨(R Z772 u75 75),Z1548,Z2615,Z3663⟩,⟨Z970,(R u101 (R u65 Z1704 65) 101),Z2840,Z3913⟩,⟨(R u21 Z1142 21),Z2057,(R u57 Z3013 57),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),(R Z2086 u42 42),(R u121 Z3038 121)⟩,⟨⟨(R Z455 u75 75),(R Z4104 u100 100),(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2374 106),Z3318⟩,⟨Z779,Z1556,Z2626,Z3703⟩,⟨Z982,Z1775,Z2851,Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u44 Z2175 44),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z503 106),Z4135,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1449 21),Z2411,Z3427⟩,⟨(R u76 Z814 76),Z1580,(R u60 Z2664 60),Z3816⟩,⟨Z1034,(R u101 Z1895 101),Z2893,Z3960⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,Z1222,(R u37 Z2278 37),Z3228⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4163,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1512,(R u44 Z2440 44),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),Z1601,(R u101 (R u85 Z2746 85) 101),Z3863⟩,⟨(R u85 Z1066 85),Z1958,(R u57 Z2923 57),Z3979⟩⟩,⟨⟨⟨Z335,(R Z4080 u100 100),Z335,Z335⟩,(R u121 Z1265 121),Z2345,Z3263⟩,⟨Z709,Z1537,(R u114 Z2579 114),Z3596⟩,⟨Z941,(R Z1655 u92 92),Z2811,Z3897⟩,⟨(R u85 Z1108 85),Z2025,(R u60 (R u57 Z2947 57) 60),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4109 u100 100),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1362 u28 28),Z2385,Z3323⟩,⟨Z787,Z1560,Z2642,Z3752⟩,⟨Z988,Z1810,Z2858,Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2196,(R Z3180 u64 64)⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,(R u85 Z1482 85),Z2415,Z3495⟩,⟨Z819,Z1585,(R u114 Z2677 114),Z3826⟩,⟨(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),Z2904,Z3964⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4065,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1227,(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨Z647,Z1516,Z2471,Z3546⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),(R Z2776 u50 50),Z3873⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u57 Z2929 57),Z3983⟩⟩,⟨⟨⟨Z378,Z4086,Z378,Z378⟩,(R u121 Z1277 121),Z2358,Z3298⟩,⟨Z724,Z1541,(R (R u114 Z2589 114) u122 122),Z3615⟩,⟨Z946,Z1659,Z2823,Z3901⟩,⟨(R u85 Z1112 85),Z2030,(R u60 (R u57 Z3000 57) 60),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u106 Z2152 106),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z492 106),Z4124,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1366 u28 28),Z2395,Z3331⟩,⟨(R u76 Z804 76),Z1565,Z2646,Z3769⟩,⟨(R Z1011 u28 28),(R u44 Z1823 44),Z2866,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,(R (R Z2219 u75 75) u108 108),Z3198⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,(R u85 Z1493 85),Z2420,Z3508⟩,⟨Z823,Z1589,Z2700,Z3833⟩,⟨(R u21 Z1045 21),(R u37 Z1913 37),Z2909,Z3968⟩⟩,⟨⟨⟨Z289,Z4070,Z289,Z289⟩,Z1231,(R u101 Z2320 101),Z3247⟩,⟨(R Z668 u69 69),Z1520,(R Z2483 u108 108),Z3568⟩,⟨Z921,(R (R Z1632 u28 28) u64 64),(R u114 Z2792 114),Z3879⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z2938 121),Z3987⟩⟩,⟨⟨⟨Z403,Z4093,Z403,Z403⟩,(R Z1309 u28 28),(R u106 Z2366 106),Z3305⟩,⟨Z749,Z1545,Z2594,Z3620⟩,⟨Z959,(R u101 (R u65 Z1692 65) 101),Z2837,Z3908⟩,⟨(R u21 Z1133 21),Z2047,(R u57 Z3010 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4129,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R (R Z1391 u75 75) u92 92),Z2401,Z3399⟩,⟨(R u76 Z809 76),Z1571,Z2654,Z3789⟩,⟨Z1016,(R u101 Z1890 101),(R Z2885 u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,(R u60 (R u44 Z2231 44) 60),(R Z3209 u122 122)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4158,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,Z1504,Z2427,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1596,(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨(R u85 Z1061 85),(R u101 Z1936 101),(R u57 Z2916 57),Z3974⟩⟩,⟨⟨⟨Z309,Z4075,Z309,Z309⟩,(R u57 Z1242 57),Z2332,Z3259⟩,⟨Z678,Z1530,(R Z2487 u108 108),Z3575⟩,⟨(R u114 Z927 114),Z1642,(R u114 Z2796 114),Z3883⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1313,Z2370,(R Z3312 u124 124)⟩,⟨(R Z773 u75 75),Z1550,Z2616,Z3665⟩,⟨Z971,(R u114 (R u106 Z1755 106) 114),Z2841,Z3914⟩,⟨(R u21 Z1143 21),(R Z2058 u100 100),(R u57 Z3014 57),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
