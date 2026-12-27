import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2686759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 16107044931) (lf 123705863954585) (lf 123705863954585)) (lf 1564833) (lf 57731273252903)) (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 128107132035209) (lf 876643)) (node (node (lf 14161191059) (lf 13087473688) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 132505178579145) (lf 974899)) (node (node (lf 10805780629) (lf 15435874339) (lf 10805780629) (lf 10805780629)) (lf 16711606453) (lf 68725718491165) (lf 1007679))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 55530505183301) (lf 1908841)) (node (node (lf 15944059559941) (lf 3506547) (lf 15944059559941) (lf 15944059559941)) (lf 385059) (lf 1925327) (lf 139104396091597)) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (lf 132503030833321) (lf 1794259) (lf 1859763)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 123710025162959) (lf 1729450434685173856))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 15772450916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 47833655336967) (lf 57731139051561)) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 1695823) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 103367511432038939215052822) (lf 974903)) (node (node (lf 846763051944411276) (lf 126455917625396) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570745373) (lf 6510223393) (lf 3490055))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 56627600613383) (lf 138554572243056) (lf 56627600613383) (lf 56627600613383)) (lf 127008023044231) (lf 132506789388489)) (node (node (lf 82209907356971112272592904) (lf 123154966773776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719399) (lf 8781650092566125265038) (lf 132507057856721)) (node (node (lf 118208171532435) (lf 12080021539) (lf 118208171532435) (lf 118208171532435)) (lf 12148056213) (lf 66526963769417) (lf 1024123)) (node (node (lf 8191210140627843104910) (lf 136351656640566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1564735) (lf 107598382910851810972958756) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 10805813401) (lf 16912449603) (lf 10805813401) (lf 10805813401)) (lf 1450145) (lf 108203214782563847118569510)) (node (node (lf 92918464454791) (lf 3178861) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331929636) (lf 1044945627757707400) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688745) (lf 132506252353737) (lf 811091)) (node (node (lf 32437673631771) (lf 1925283) (lf 32437673631771) (lf 32437673631771)) (lf 16711606425) (lf 6510338135) (lf 7449862207))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (lf 13758963909) (lf 57731273498665)) (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (lf 1417379) (lf 1679437) (lf 139104127590573)) (node (node (lf 12147957909) (lf 117658213859356) (lf 12147957909) (lf 12147957909)) (lf 11879653521) (lf 1720516) (lf 8121131109)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 122609976598687) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 125906229469349) (lf 15435915366) (lf 125906229469349) (lf 125906229469349)) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 113809185431687) (lf 3211649) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 47830836371475) (lf 109961766567966) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 1108007568553951430) (lf 16712130791)) (node (node (lf 86441664369572614550798358) (lf 136351522422836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980091067) (lf 123709957996704) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 1646665) (lf 128108474212521)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3154436111) (lf 44535388905489) (lf 1085498367919587536)) (node (node (lf 118209782210711) (lf 548899) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 6241869851) (lf 16846119099)) (node (node (lf 18144022470673) (lf 14362001475) (lf 18144022470673) (lf 18144022470673)) (lf 4228309023) (lf 130307497681093) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 125357748158536) (lf 15100813469) (lf 15100813469)) (lf 581699) (lf 131407143526599)) (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (lf 11879653543) (lf 647235) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 8265082710607389065360) (lf 2056439)) (node (node (lf 87421711769747) (lf 16644333688) (lf 87421711769747) (lf 87421711769747)) (lf 12148088985) (lf 6376087639) (lf 1024097))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 24741763391493) (lf 126458870415456) (lf 24741763391493) (lf 24741763391493)) (lf 125907571875973) (lf 66527500755017)) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (lf 1532079) (lf 7315496973) (lf 9298240007368015970476)) (node (node (lf 12147925125) (lf 10469859356) (lf 12147925125) (lf 12147925125)) (lf 1466419) (lf 1605780) (lf 7852564533)) (node (node (lf 33537319477269) (lf 138549740404776) (lf 33537319477269) (lf 33537319477269)) (lf 9224227824150620029082) (lf 1008928926440472734) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007486189767) (lf 128108608659625)) (node (node (lf 113810124955783) (lf 10939924496) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 16040730831) (lf 62129856946225)) (node (node (lf 47832446984199) (lf 126454441230366) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764785684) (lf 1108007568553853078) (lf 16577781943)) (node (node (lf 88521357582479) (lf 109963377180726) (lf 88521357582479) (lf 88521357582479)) (lf 12685058205) (lf 15101198496) (lf 3375385))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 40133852209159) (lf 40133852209159)) (lf 127005338443943) (lf 99135164195684672269221896) (lf 136904835670185)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 7449468943) (lf 62127843385361) (lf 1085498367650955440)) (node (node (lf 1253401) (lf 13422362659) (lf 1253401) (lf 1253401)) (lf 11437512784544503480342) (lf 14967070875) (lf 8389501021)) (node (node (lf 18143888220177) (lf 15301640259) (lf 18143888220177) (lf 18143888220177)) (lf 12819292335) (lf 128108474179749) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 131954818023496) (lf 15100813457) (lf 15100813457)) (lf 1630403) (lf 8781695141208057757862)) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15637815465) (lf 1794253) (lf 110016824881924623630434348)) (node (node (lf 29139004465157) (lf 10469269532) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 5839151123) (lf 2056419)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (lf 2039977) (lf 6376054815) (lf 8389599345))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 136354475212896) (lf 55528088969221) (lf 55528088969221)) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430754) (lf 15906480325) (lf 7449927759)) (node (node (lf 30238247673875) (lf 138548935098396) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 103367511432038939215151174) (lf 8121147479)) (node (node (lf 88521223397525) (lf 109963242962996) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860061) (lf 6510338129) (lf 3482023))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 16644923512) (lf 30239724216359) (lf 30239724216359)) (lf 127007083520135) (lf 136904835915977)) (node (node (lf 927837190414786694) (lf 9664225296) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 13893165199) (lf 7583965233)) (node (node (lf 118208171548823) (lf 136350046027806) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 53332287348761) (lf 8121032793)) (node (node (lf 122606218076303) (lf 126456051843126) (lf 122606218076303) (lf 122606218076303)) (lf 16980091037) (lf 8634112179769926238370) (lf 3490073))) (node (node (node (lf 40133852209157) (lf 3506533) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 99135754527527676485861384) (lf 9150666052578913616040)) (node (node (lf 82814444134824463330082835) (lf 92369177608216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 132506252353743) (lf 958547)) (node (node (lf 10330573015638421454868) (lf 15033172003) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819292311) (lf 53332555816989) (lf 139105000063164)) (node (node (lf 10625756950164884652048) (lf 876611) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015642808479) (lf 1044961022799544484) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 10805829777) (lf 16107724912) (lf 10805829777) (lf 10805829777)) (lf 1548465) (lf 108203214782563847118798918)) (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663461) (lf 1044949476249747652) (lf 1941739)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 132506252353741) (lf 1007715)) (node (node (lf 720660063086346376) (lf 15436374118) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499305) (lf 1826911) (lf 909407))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 55530236715013) (lf 62129454243941)) (node (node (lf 24740957921293) (lf 3539315) (lf 24740957921293) (lf 24740957921293)) (lf 483375) (lf 1794243) (lf 139104396091565)) (node (node (lf 12147925139) (lf 10469531676) (lf 12147925139) (lf 12147925139)) (lf 11879686289) (lf 1728659) (lf 1728691)) (node (node (lf 981886983952629915) (lf 123156577386536) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228358203) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 131956697071716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56629748359175) (lf 66528037642313)) (node (node (lf 9961593105864873598982) (lf 3441023) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009381) (lf 5436465223) (lf 132507191861423)) (node (node (lf 30238247673863) (lf 100066161770526) (lf 30238247673863) (lf 30238247673863)) (lf 12550856883) (lf 103367511432038389123694614) (lf 7986798679)) (node (node (lf 846764701413179532) (lf 12080472116) (lf 846764701413179532) (lf 846764701413179532)) (lf 11658900734477227884572) (lf 106389051217826615441096736) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 125353990062096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 1712209) (lf 132507057856689)) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 53332287234073) (lf 8255135803)) (node (node (lf 8191210140627843072142) (lf 138550679928886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341815) (lf 107598678058756990325784612) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 16913031292) (lf 123705863938201) (lf 123705863938201)) (lf 104466222547104) (lf 108203214782563297027211302)) (node (node (lf 110510650499207) (lf 3309933) (lf 110510650499207) (lf 110510650499207)) (lf 10920940888539839889416) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 123709085524113) (lf 811059)) (node (node (lf 50029859676187) (lf 16107044899) (lf 50029859676187) (lf 50029859676187)) (lf 1482921) (lf 53332690001951) (lf 14093861976347205419070))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 1859747) (lf 136353804124246) (lf 1859747) (lf 1859747)) (lf 125907840344261) (lf 66528037642343)) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (lf 1532077) (lf 5436448837) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (lf 16174686377) (lf 1720468) (lf 8121131061)) (node (node (lf 33537319477275) (lf 15771959336) (lf 33537319477275) (lf 33537319477275)) (lf 12819325083) (lf 1008928926708973774) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3539273) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 15772467302) (lf 125905424130181) (lf 125905424130181)) (lf 98531217785703672605851654) (lf 132506789404901)) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (lf 90673421238059478307602444) (lf 5302181903) (lf 1076488969238724782)) (node (node (lf 47832446984211) (lf 117658348077086) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 999917328870719638) (lf 16712130775)) (node (node (lf 86441664369572614550765582) (lf 138550545711156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021045) (lf 15101313184) (lf 3457297))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 40136939708425) (lf 136905372803273)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 53331750395921) (lf 1085498367919587504)) (node (node (lf 118209782145159) (lf 1597475) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503578662) (lf 8255135771) (lf 1135045110511911098)) (node (node (lf 53328528793629) (lf 14362894422) (lf 53328528793629) (lf 53328528793629)) (lf 4228243487) (lf 130307497681061) (lf 3490079)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 126457259802696) (lf 10805780625) (lf 10805780625)) (lf 680003) (lf 131407143297191)) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289447) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 136349643374616) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 8855378520966094717072) (lf 2023651)) (node (node (lf 102815008792731) (lf 16912449571) (lf 102815008792731) (lf 102815008792731)) (lf 16711590057) (lf 52232909938719) (lf 991345))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 15033262176) (lf 55528357437477) (lf 55528357437477)) (lf 15369609413) (lf 66527500754985)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 1925295) (lf 100344827939109294114897932) (lf 9298226494919463764140)) (node (node (lf 6641530511650192507012) (lf 15771861020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691421747) (lf 1761367) (lf 2023543)) (node (node (lf 51129505521685) (lf 100067638165556) (lf 51129505521685) (lf 51129505521685)) (lf 1548349) (lf 1004422578034032798) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 16107044971) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 113812943986823) (lf 136905372803303)) (node (node (lf 113811198697607) (lf 92368640737296) (lf 113811198697607) (lf 113811198697607)) (lf 11611185293) (lf 14027448463) (lf 7584210993)) (node (node (lf 87421443301523) (lf 10604077086) (lf 87421443301523) (lf 87421443301523)) (lf 11363716796102272647188) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 122606352326807) (lf 117659958689846) (lf 122606352326807) (lf 122606352326807)) (lf 16980091061) (lf 1859683) (lf 3408153))) (node (node (node (lf 13745036271621) (lf 3375461) (lf 13745036271621) (lf 13745036271621)) (lf 127005875314855) (lf 99135754491495030974873608) (lf 8855486620552901755048)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122137102) (lf 101553901350691461298487312) (lf 1085497268139327664)) (node (node (lf 13745439023113) (lf 13423108168) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730988573316399126) (lf 14698569883) (lf 8389500989)) (node (node (lf 53328528777241) (lf 15302418532) (lf 53328528777241) (lf 53328528777241)) (lf 12819292319) (lf 130307497435301) (lf 3309861)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 9076843046387410583718)) (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637749897) (lf 1925325) (lf 139104396091621)) (node (node (lf 10182836931262867980292) (lf 10940022812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16174686383) (lf 6107586579) (lf 2056403)) (node (node (lf 120407194820755) (lf 11274838056) (lf 120407194820755) (lf 120407194820755)) (lf 2039961) (lf 6375989279) (lf 8389599329))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 138553498501216) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 62129454227497)) (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 13758931085) (lf 7449927727)) (node (node (lf 47830433718291) (lf 10603487262) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 103366625961301253300994070) (lf 8121147447)) (node (node (lf 103914386186389) (lf 117659824472116) (lf 103914386186389) (lf 103914386186389)) (lf 33538661785629) (lf 6510321753) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 56628003282983) (lf 16912449643) (lf 56628003282983) (lf 56628003282983)) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 927837191354310790) (lf 13087408144) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 16040845519) (lf 111225344864161882050265136)) (node (node (lf 118207768879239) (lf 138549069316126) (lf 118207768879239) (lf 118207768879239)) (lf 103915996995749) (lf 66526426882121) (lf 13872496543863466164312)) (node (node (lf 7010483411371519295630) (lf 12214689846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971885) (lf 1876069) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3539301) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427527) (lf 114912455614661) (lf 1925227)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 123709085573265) (lf 958515)) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12282290327) (lf 68725718605853) (lf 16980590780)) (node (node (lf 10805829789) (lf 1925187) (lf 10805829789) (lf 10805829789)) (lf 1564861) (lf 1062975421309026468) (lf 3375401))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 123705863954577) (lf 16643981379) (lf 123705863954577) (lf 123705863954577)) (lf 1548449) (lf 108203214782563847118798886)) (node (node (lf 79791760605864921497911300) (lf 3506535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 936859236700815496) (lf 1958123)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 123709085556881) (lf 1007699)) (node (node (lf 1269787) (lf 1925155) (lf 1269787) (lf 1269787)) (lf 1499289) (lf 53332690034775) (lf 909375))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 14362173526) (lf 1351843) (lf 1351843)) (lf 11953832472922519257092) (lf 66527500755045)) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (lf 10994736881380318609442) (lf 1925339) (lf 132507057627309)) (node (node (lf 10537345173) (lf 13087506460) (lf 10537345173) (lf 10537345173)) (lf 16174686381) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124083) (lf 123710025097375) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3424585) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 136354743648356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687948871) (lf 66528037642281)) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 6376005711) (lf 131407143362735)) (node (node (lf 47830433718279) (lf 10603749406) (lf 47830433718279) (lf 47830433718279)) (lf 12282388627) (lf 135804653068487) (lf 7986798647)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 12685107381) (lf 123710025113761) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (lf 56628540137479) (lf 8486430125394151096454) (lf 136904835899593)) (node (node (lf 6493974569610265067656) (lf 126453501706256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449485359) (lf 53331750412361) (lf 132507057660081)) (node (node (lf 100615985488007) (lf 12214255651) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 66526963769369) (lf 16980599003)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 34638307647519) (lf 107598678076771388835266596) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 117661166649416) (lf 10805813393) (lf 10805813393)) (lf 1597507) (lf 131407277777095)) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (lf 10920940892388331929608) (lf 1044949476249731208) (lf 68727060930661)) (node (node (lf 15944596496403) (lf 10201423896) (lf 15944596496403) (lf 15944596496403)) (lf 62125695672361) (lf 132505178546321) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 16107462768) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1482905) (lf 6510338127) (lf 1024121))) (node (node (node (lf 78582687194285503361908741) (lf 3195197) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 15369576645) (lf 62129454243913)) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (lf 1925293) (lf 6241755205) (lf 139104127393965)) (node (node (lf 10537312389) (lf 125354795368476) (lf 10537312389) (lf 10537312389)) (lf 16174686353) (lf 14094467220) (lf 8389566565)) (node (node (lf 33537051025429) (lf 131952670539816) (lf 33537051025429) (lf 33537051025429)) (lf 12550824091) (lf 1008928926708973726) (lf 3260675))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 98531217821735768159698950) (lf 136904835916005)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 14027448519) (lf 1974385)) (node (node (lf 47830836371463) (lf 123155906297886) (lf 47830836371463) (lf 47830836371463)) (lf 11363464594523139899412) (lf 1108007568553951382) (lf 16712130743)) (node (node (lf 86441664369572064459407374) (lf 12214362166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139100906021021) (lf 123709957996704) (lf 3391763))) (node (node (node (lf 22541129293831) (lf 3490145) (lf 22541129293831) (lf 22541129293831)) (lf 100617059377319) (lf 57729259986953) (lf 136905372803241)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243471) (lf 62128917192777) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 1335363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578646) (lf 14967070931) (lf 2072701)) (node (node (lf 18144022437905) (lf 15033172035) (lf 18144022437905) (lf 18144022437905)) (lf 12819325111) (lf 130307766132933) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 13422649416) (lf 123705863905425) (lf 123705863905425)) (lf 811075) (lf 9076870068535266394310)) (node (node (lf 110512261111941) (lf 3309935) (lf 110512261111941) (lf 110512261111941)) (lf 15637749927) (lf 1695949) (lf 59930162339885)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 1728595) (lf 2023635)) (node (node (lf 120407194837147) (lf 16912769148) (lf 120407194837147) (lf 120407194837147)) (lf 16711590041) (lf 6376087583) (lf 991329))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 29139809902597) (lf 15772418144) (lf 29139809902597) (lf 29139809902597)) (lf 13758931077) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 1532067) (lf 14027432133) (lf 1957999)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 48934106488855) (lf 991351)) (node (node (lf 85837127663781805736280084) (lf 12080144436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 1843297) (lf 3416479))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526040113556504708) (lf 16108052592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 113811198828687) (lf 98965710602256) (lf 113811198828687) (lf 113811198828687)) (lf 15906218149) (lf 14966972615) (lf 7584194609)) (node (node (lf 118207768879251) (lf 15771877406) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025196665124454420) (lf 53332287348809) (lf 1117028512710705334)) (node (node (lf 122606352326799) (lf 123157516910646) (lf 122606352326799) (lf 122606352326799)) (lf 12684992669) (lf 6913040483) (lf 3424537))) (node (node (node (lf 22541129293829) (lf 3391845) (lf 22541129293829) (lf 22541129293829)) (lf 127004935774343) (lf 99135754527523827993837576) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 10200834072) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 123709085573321) (lf 974965)) (node (node (lf 48929945346057) (lf 14362001443) (lf 48929945346057) (lf 48929945346057)) (lf 12282388631) (lf 16846119067) (lf 114852565098911132447113276)) (node (node (lf 53328528777233) (lf 15435874371) (lf 53328528777233) (lf 53328528777233)) (lf 12819226783) (lf 1062977070778040516) (lf 3211559)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 1859779) (lf 9076870068535266164902)) (node (node (lf 7379454317793297612932) (lf 3391859) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 1695939) (lf 132507057823949)) (node (node (lf 10268876947) (lf 92369446043676) (lf 10268876947) (lf 10268876947)) (lf 132503030849681) (lf 12470404365078690807826) (lf 2056371)) (node (node (lf 120409073901723) (lf 13087604776) (lf 120409073901723) (lf 120409073901723)) (lf 16711491737) (lf 123710025195735) (lf 8389533793))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 126459138850916) (lf 55528357404677) (lf 55528357404677)) (lf 47834058006599) (lf 66527500738633)) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 17044108140551) (lf 10940039198) (lf 17044108140551) (lf 17044108140551)) (lf 12282405043) (lf 103367511432038939215151126) (lf 974951)) (node (node (lf 720662262378037388) (lf 123157382692916) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 6510321745) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (node (lf 30239321546759) (lf 16913358972) (lf 30239321546759) (lf 30239321546759)) (lf 118211393151111) (lf 128108608430249)) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (lf 8707709976289488437388) (lf 14966972559) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 11274616867) (lf 118209782161559) (lf 118209782161559)) (lf 12685058213) (lf 48934106505241) (lf 16712122600)) (node (node (lf 8191075032088930599054) (lf 15772074038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971869) (lf 107598678076773038304280644) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298439) (lf 128106595147913) (lf 893035)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 132505178595473) (lf 1007735)) (node (node (lf 10330573015638421454856) (lf 15301640227) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9076653868811560468630) (lf 53332555702301) (lf 139105000063164)) (node (node (lf 123705863954589) (lf 1597547) (lf 123705863954589) (lf 123705863954589)) (lf 12819341473) (lf 1062977070777794724) (lf 3408169))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813471) (lf 16644595832) (lf 15100813471) (lf 15100813471)) (lf 12685025441) (lf 108203214755541699262988326)) (node (node (lf 84122371432583) (lf 3539303) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663433) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 26941189333009) (lf 132505178579089) (lf 1007667)) (node (node (lf 17044376608787) (lf 1335403) (lf 17044376608787) (lf 17044376608787)) (lf 2039991) (lf 6510338139) (lf 778303))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 11953940561512599404548) (lf 57731273498697)) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433773) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 10268876933) (lf 109961632350236) (lf 10268876933) (lf 10268876933)) (lf 132503030833297) (lf 14430134419) (lf 8389599349)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 8254873627) (lf 122610245099679) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 56630687883271) (lf 62129453998121)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 7449747535) (lf 1080995317913796814)) (node (node (lf 47832447000599) (lf 13087522846) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 135804653068439) (lf 7986667575)) (node (node (lf 17044242358287) (lf 131953475846196) (lf 17044242358287) (lf 17044242358287)) (lf 12685107357) (lf 15101313232) (lf 3211535))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 136904835899561)) (node (node (lf 7674566190327676371080) (lf 9664552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243495) (lf 53331750395977) (lf 132506789224625)) (node (node (lf 118208171532423) (lf 12215148598) (lf 118208171532423) (lf 118208171532423)) (lf 34638307581975) (lf 66526426767385) (lf 16980598971)) (node (node (lf 18144022470681) (lf 13423370312) (lf 18144022470681) (lf 18144022470681)) (lf 4228309039) (lf 107598678076773038304034852) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 123158724870216) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 128108608413863)) (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331913224) (lf 630851) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 15771828248) (lf 29138736029715) (lf 29138736029715)) (lf 62125695639569) (lf 132506252353681) (lf 111830139851395718072385586)) (node (node (lf 10404369013426501148690) (lf 16643981347) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2039989) (lf 6510338079) (lf 1024113))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 13490495621) (lf 62129454243881)) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (lf 1433763) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (lf 8855234388183685070992) (lf 14094467220) (lf 8389566517)) (node (node (lf 51131384569883) (lf 136350717116456) (lf 51131384569883) (lf 51131384569883)) (lf 16845856923) (lf 1008928926708908190) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 118211393167559) (lf 128108608659657)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 14966989007) (lf 7584211053)) (node (node (lf 47832447049751) (lf 125354929586206) (lf 47832447049751) (lf 47832447049751)) (lf 11363716799950764785700) (lf 1108003719927611542) (lf 16577781975)) (node (node (lf 105014166282395) (lf 13087719478) (lf 105014166282395) (lf 105014166282395)) (lf 12685058221) (lf 123709957996704) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (lf 96218610196615) (lf 99135754527527676485877828) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 53331750363153) (lf 1085498367919390896)) (node (node (lf 7896026202252887867526) (lf 1597603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437512780695877238806) (lf 16846151899) (lf 8389615725)) (node (node (lf 53328528793625) (lf 15033983072) (lf 53328528793625) (lf 53328528793625)) (lf 12819325087) (lf 130307766132901) (lf 3326241)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 15772221512) (lf 15100813465) (lf 15100813465)) (lf 1614019) (lf 9076870068535266394278)) (node (node (lf 110512261177481) (lf 3375473) (lf 110512261177481) (lf 110512261177481)) (lf 15637749925) (lf 1679555) (lf 110016382146554406048989228)) (node (node (lf 29138736029701) (lf 86871887822876) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849705) (lf 6107619411) (lf 2023603)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 1384601) (lf 6376054863) (lf 925793))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (lf 15369543813) (lf 66528037642341)) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925307) (lf 15906513101) (lf 7584211047)) (node (node (lf 17044108140563) (lf 136349911810076) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 52232641470535) (lf 8121147495)) (node (node (lf 85837127663781805736230924) (lf 13087703092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 6510338137) (lf 3457285))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 118210990497927) (lf 132506789404841)) (node (node (lf 927828394321764486) (lf 100065222246416) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992653) (lf 16040714439) (lf 62129722499121)) (node (node (lf 87421443301511) (lf 131951999451166) (lf 87421443301511) (lf 87421443301511)) (lf 11363716799950764670996) (lf 66526963769431) (lf 2039929)) (node (node (lf 122606218076311) (lf 125356540198966) (lf 122606218076311) (lf 122606218076311)) (lf 16980091053) (lf 15504023779) (lf 3473689))) (node (node (node (lf 22541666164741) (lf 3457381) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360903) (lf 99135754527527676485877768) (lf 9150666052579047833768)) (node (node (lf 5570256915) (lf 10939990040) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 132505178595529) (lf 958563)) (node (node (lf 10330320810210796666888) (lf 14362632278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819292327) (lf 1126021967331868826) (lf 16980590828)) (node (node (lf 53328528744465) (lf 15436636262) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 1062977070778040484) (lf 3227943)))) (node (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 1613893) (lf 9076870067985174806694)) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (lf 368675) (lf 1794255) (lf 132507057823917)) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 1761491) (lf 1859795)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116992775226982552) (lf 123710025195679) (lf 8121098337))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 15301697636) (lf 55528894275589) (lf 55528894275589)) (lf 56630687899719) (lf 66527500738601)) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 1062963875027648652) (lf 132507192058063)) (node (node (lf 30238650343447) (lf 92369580261406) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 103367511405016791359471638) (lf 974935)) (node (node (lf 846764701413228692) (lf 125356405981236) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810909) (lf 6510288929) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 56628540153895) (lf 136355548954736) (lf 56628540153895) (lf 56628540153895)) (lf 127007486173319) (lf 136905372803301)) (node (node (lf 44533509529617) (lf 117657408552976) (lf 44533509529617) (lf 44533509529617)) (lf 1433647) (lf 16040714383) (lf 132507192107185)) (node (node (lf 100615985488019) (lf 11275624488) (lf 100615985488019) (lf 100615985488019)) (lf 12685058197) (lf 66526426882073) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 131953610063926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 107598678076773038304280612) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 40134926016521) (lf 40134926016521)) (lf 6715398561535624495238) (lf 128107132035269) (lf 909419)) (node (node (lf 12013707411) (lf 10201096216) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 123709085556937) (lf 974931)) (node (node (lf 10330573015638421438472) (lf 15302156388) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1499317) (lf 68725987057693) (lf 16980476092)) (node (node (lf 10805829785) (lf 1925315) (lf 10805829785) (lf 10805829785)) (lf 1564849) (lf 1892455) (lf 3457321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299621f85550a71 0x14ea43ac8bb10e9 0x217c29dc5410dfe 0x5f43e885418f7e) (w 0x299e2c585590dff 0x217a534c4bb016d 0x29ae420885f9182 0x10fc31a84750a76)) (q (w 0x181c385836e94db 0x1ee43dd88831052 0x97c29d886310ca 0x1ee63a3843f0c6a) (w 0x1f44537c8c11041 0xccc0bc836d14e3 0x22e645d88b894e7 0xa941f3825906d5))) (q (q (w 0x1eac3f888070486 0x1c3d187a90f4a 0x32407442438e82 0x10e2064c4a70172) (w 0x14a4295869b007a 0x29d629087650eee 0x29de0dc80fd033d 0x29e629e885f0fa1)) (q (w 0x29ee03e855d02fa 0x29f62d2859f094d 0x29fe380870d0a79 0x1ddc540c71b0a55) (w 0x2a16199836c9507 0x230445f4a87829e 0x54c0ab801a9513 0x2a360a7853e9517)))) (q (q (q (w 0x152e2a587150aa1 0x14b22a8c5a1089e 0x1c6c547c131085e 0x2a4e08a83509523) (w 0x2a561a283430349 0x256a54bc7110eed 0xae254cca3b040e 0x180a1f7c3ef07ea)) (q (w 0x22ec3f04a9b8baa 0x2a76094852a8fc3 0x2a7e51c820712b1 0x26ba427c8b5109d) (w 0x2532550c39b072e 0x171a551c21703fe 0x226c3874aa58a12 0x19643ae489b8f7e))) (q (q (w 0x22644314aa78e92 0x29bc40b4aa99106 0x17d2556c36b1557 0x21bc4364aaf8cd2) (w 0x15ac1d3818e90db 0xe9e22a854e831f 0x2a8447c83991225 0x2ac62d1854c8ad7)) (q (w 0x2ace1c6838b11f1 0x152a55ac4290a51 0x18945174ab788ae 0xc7e18f82b89573) (w 0xba617682e906d5 0x174255dc82106d5 0xccc1a94abd8a12 0xd5c37d834c957f))))) (q (q (q (q (w 0x21f44608896869b 0x225e34d877e86af 0x214a3ddc7bb0fc9 0xa94249880b10d2) (w 0x2b06091801a8fcb 0x2032561c3d30ef5 0x2afa406c2a50f66 0x22ec4544aad955a)) (q (w 0x147c2954ac59032 0xccc39d8aac958f 0x2b2638585e2955b 0xae21eec3dd0ef5) (w 0x12d42454acb8ece 0x22ec40c4acd8912 0x2644503801a959f 0x2b46350877e940f))) (q (q (w 0x153a569c86f1039 0x4842984ad588ae 0x2b6610b89bc95af 0x2ada56dc68b0efd) (w 0x230443e4add8b3a 0x181c570c87315bf 0x2b963b2857695c7 0x1ba2405c80b0549)) (q (w 0xcac3784ae78972 0x1a8c19086f295d3 0xdb43da882295d7 0x1cac55f83331032) (w 0x251c00d47b58e76 0x56c0aa8947927a 0x2a2c4a54aed82b2 0x2a2e576897713d6)))) (q (q (q (w 0x2b02576c57f036d 0x147c2a64ac18262 0x2bc63a4875c95df 0x22ec3fe460f8c1e) (w 0x15c42d54af39032 0x150c3de886695eb 0x10b42fc4af79056 0xf407d801a95f3)) (q (w 0x15bc294852b0a9a 0x213c4474afb8a3e 0x2112427c6bd0926 0x22ac41248459156) (w 0x1fc46548259186 0x2bfe45287a895fb 0x1ac2580c007100e 0x2c0e2fa85f905aa))) (q (q (w 0xf2e1e583db0571 0x124c0038aff10a1 0x2c16199834e95ff 0x2c1e39f85890a71) (w 0x17d2584c1950aed 0xccc1b54b0b8d4e 0x39e05780e6961b 0xf361e683df0571)) (q (w 0x1ec2587c2370bc5 0xd0408447b18f66 0x1f14459884c8f67 0x21bc4324b118926) (w 0x5ba589c82910cb 0x8dc144416f8206 0x8dc32085e2962b 0x2c661d9840a962f)))))) (q (q (q (q (q (w 0x2c6e37882cf0dd1 0x2a1a58ecb130a75 0x2c6c3594a878e8e 0xa4413f4b1f8dd2) (w 0x2c4c1b7429185ea 0x299e0a08a669643 0x1f6a424c86f1091 0x1ea400347db8f7a)) (q (w 0x1efc55d47a98f56 0x2aee3e9817e8f57 0xbe617c82f50815 0x1bac37884b70d65) (w 0x2c9632084749647 0x5f2593c4e30de1 0x2045924b2980f6 0x20063de8800964b))) (q (q (w 0xae2415c7bd1055 0x191c23b4b2b84e2 0x207a596c08109da 0xca407747bd8f7a) (w 0x2c0658082a4903f 0xdaa403c8070549 0x20423a4b2f8e16 0x2cce3208a429663)) (q (w 0x124a59ac1e502fd 0xf1415c485190a2 0x206445d87d2878b 0x1ff259bc17f1033) (w 0x22644234b3990ea 0xd1a59dc7d7108f 0x1f44694105820a 0x1aa42fb4b3d8102)))) (q (q (q (w 0x1d0409f8370967f 0x1e943d180069683 0x1e961f48b408f47 0x1ffa5a1c85f102d) (w 0x2d163eb87ff9132 0xccc5a3cb210a7d 0x14ea5a4c747028e 0x50c0be4b4b826a)) (q (w 0x299e0f78a66969b 0xec23eac8ab0fa9 0x89c1484b4f8686 0xdc438083688523) (w 0xdc61c389d286d3 0xd4a5a8c1411285 0xccc1b74b539032 0x2d5e085852a96ab))) (q (q (w 0x14fa5acc4370bf1 0x45c0bf4b5b8e1a 0x8dc320828a96bb 0x1efc410836e96bf) (w 0x1f6456983508f7f 0x70a5b0c6f515a7 0x2cec0be40b18162 0x2d8e21b85309677)) (q (w 0x2d7a5b2c10b0a5d 0x16244d04b678102 0x148c1a2872496d3 0x4840c8810896d7) (w 0x7840b781e296db 0x2dbe460884082df 0x6fa5b8c8c10ff5 0x1d1c5a34b73832a))))) (q (q (q (q (w 0xebc1d68724968f 0x2dde17d80d896eb 0x1d1c1b98b130a7d 0xf161e783c496f3) (w 0xd421e7c1e50b99 0x107c2984b7b9556 0x2dfe400828896fb 0x21ca5c0c51f0a59)) (q (w 0x17744108b839182 0x2e1638585de9043 0x53c5bc4b8786a6 0x12dc3754b7987d2) (w 0x2041464b898de2 0x1e3c4e34b8b8c8e 0x10fc2cc853a971b 0x1c243014b8f8aba))) (q (q (w 0x32c0764b918a7e 0x6240c587e49727 0x22fe5c188be972b 0x297a5c1c78f14c5) (w 0x175c30d4b978f1e 0x15225ccc7490c9a 0x16742a44b9b8b42 0x149c2a74b9d8a4a)) (q (w 0x2e863a98163173f 0x281a5d1c51f0a9d 0x14840d24ba582c6 0x20403d88dc974f) (w 0xf4c52e83c49753 0xf1c1ea82b89757 0x2ebe20f85fa975b 0x70a41ac8b51069)))) (q (q (q (w 0x1aec3f24bb185a6 0x10645604bb38d72 0x2ed653584749583 0xdca5dbc7090a85) (w 0x230c413878b0e0e 0x220444188ab1132 0x220627f85d086e7 0x29521b9c3730c09)) (q (w 0x21e2455ca170cd6 0x1a2c3bc48c390de 0x271453e89409773 0x22644414a7d936e) (w 0x2eee27c85ce9107 0x173a5dec5a30b9d 0x172a5dfc4f90b42 0x2dc443e4bc18b3a))) (q (q (w 0x2ec05e8b0096e3 0x7240e58189030e 0x16644ad4bc383d2 0x226443b4bc5945a) (w 0x2f1e065830290ef 0x2f2612b843b0c35 0x6fa5e5c78d1229 0x18cc5094bcd8326)) (q (w 0x1a6c3bc4bcf8c92 0x28a421f8a1897a3 0x2f5602e861a97a7 0x1bc25ebc4b70ba1) (w 0x1a5ecc6610a12 0x28c5ca47b18f62 0x2f6e0f481b5036e 0x152a5eec25f149d))))))) (q (q (q (q (q (q (w 0xf045ed4bdf8b3a 0x72405f80bd172a 0x7a43f187e90396 0x1fa603f84788fc7) (w 0x2e56322863f1485 0x18125f0c0c501d9 0xdc0e14be38baa 0x2f9e2ea860697cb)) (q (w 0x11d25f4c743087e 0xc3c5304beb887e 0xc3c4724bed91de 0x19542454bef949a) (w 0x230c3ec4bf18a12 0x2fce2ae8a1a9187 0x2fd6521830f11c5 0x21f643e8b6f08e9))) (q (q (w 0x2dbe1eb83c90571 0x18525fbc78d1395 0x10fc29c4bf98bae 0x1fb641987ec97f7) (w 0x2fc2419c5ed0eed 0x191450c4bfd88b2 0x1c642fd4bff8c92 0x2762601c7771803)) (q (w 0x29a2602c951029e 0x1845bb4a698072 0xd1e114834696ef 0x1b2a3b5c6890ed5) (w 0x1a1436346cb8d0a 0x119e20c84668d8f 0x1762232c41908c9 0x106423145d9883a)))) (q (q (q (w 0x10e620b843888c7 0x1b2213fc22704fd 0x1a0c35746c98d0a 0x1ac634186b08d5f) (w 0x94a359c6830d65 0x8941284253844a 0x956112825484a3 0x412603c74b0eb9)) (q (w 0x19f434c4105875a 0x1a5e33e8696875b 0x9aa133c21f04cd 0x87c134426b843e) (w 0x1476209851c84d3 0x1122213c40f084d 0x104422644498822 0x112e208844a889b))) (q (q (w 0x1092120c21d0481 0x19fc35e4425881e 0x91610e82448d33 0x2fa235ec72b157d) (w 0x1d0c5324abf8c4e 0x2ab63958aac94cb 0x2cb258bc731162d 0x5045c74b2d8ac6)) (q (w 0x29d62518a74971f 0x2eca57dc4a315f5 0x1d141b94bb38cfe 0x32600a80c886e7) (w 0x1a121c21d0485 0x1e9c00347af8f5e 0x1e3d680068f4f 0x152016c7b70059))))) (q (q (q (q (w 0x1f3407c40558f82 0x1eb640182a481f3 0xa923dbc8050549 0x203c16542a59012) (w 0xbce40882f28597 0x124a3e0c84d0925 0x215424947cd90a6 0x12ce42b84b28927)) (q (w 0x1c3a28ec85d0a39 0x228c3874803913a 0x2026450870e900b 0x1f9a387c89f0e1d) (w 0x22ec07c47e79182 0xb2e45d82ca81f3 0x200a259c8bb0965 0x22643e548039176))) (q (q (w 0xb644c802c8f97 0x1f62179c89905e5 0x21bc3f547d990de 0x15643780548fd7) (w 0x1f023d6c8b30f59 0x22d441647c19166 0x1e9e45a87a6901f 0x1fda3dbc8b50f6d)) (q (w 0x229441b47f7914a 0x1e44980069023 0x1f22152c8930549 0x21a441c47c990d2) (w 0x20de434885a905b 0x1f323d7c8690f5d 0x20c43f747cd90d2 0x20c64ff801a8fdf)))) (q (q (q (w 0x6a24ec49d0035 0x105c00d441b8836 0x20e64b5801a882f 0x6a426c9fd0035) (w 0x106400d440d881a 0x107620e801a8833 0x6a24bc4970035 0x267400d44a38946)) (q (w 0x21564f9801a90a7 0x6a42bc9e70035 0x280c00d485b9416 0x21a64f5801a90bb) (w 0x6a437c9cf0035 0x240400d489393ee 0x22764f7801a9133 0x6a44fc9b70035))) (q (q (w 0x249400d48a191b6 0x6600c84a68037 0x129a451c96f094d 0x54253400f801e) (w 0x129e4c488a2802b 0x1762418c9891061 0x8a408245d98456 0x20e610d8838820b)) (q (w 0x1032426c9871099 0x8ac20e440d92da 0x214e4af8852883b 0x215a42ac97f10a9) (w 0x265442d485792e6 0x21764c6885c90b7 0x21ba434c97710d1 0x260c449486f92ce)))))) (q (q (q (q (q (w 0x226647b88989127 0x227a44ec97b1139 0x2344450489f92c6 0x6e48d801a9143) (w 0x2bea451c49914e9 0x2406448a58e22 0x22ce11b8b868193 0xd3a45ac2370bcd)) (q (w 0x106a45dc2371592 0x14ac2988523085e 0x192431f8a109183 0xcdc19a8b0091a3) (w 0xd341a8823511b7 0x1984216848c9203 0x21d445d49258a12 0x281a45dc731159e))) (q (q (w 0x296400780150032 0x25be3a8861a92d7 0x262634e85030dd1 0x267635782d90ef5) (w 0x14ac29884b90e36 0xfa454349b79506 0x279e5628350939f 0x27ae284866f0915)) (q (w 0x19f416084af0fc9 0x27024f7c5df0bc6 0x1ea24f9c9b9087e 0x14f429d85190882) (w 0x29427484b293ef 0x12ce34885810842 0x27f64e38637137d 0x27fe31b86431421)))) (q (q (q (w 0x280e4eb863d13a1 0x282e31286371499 0x291a4cec99d0eed 0x171a53ac7270e52) (w 0x1cac4df4ac589f2 0x18f44df4afb8e52 0x18f450e4b879372 0x2dec5434be9948e)) (q (w 0x107c2974c098666 0x1dec1678aca9817 0x98458042cf8efe 0xc6415c425b84b6) (w 0x4e43d443238646 0x1c2c19c89ee9597 0x1adc12f860493df 0x1c6c2a74c0d8baa))) (q (q (w 0x304612f8be2981f 0x304e10f821d0511 0x1d942d385251611 0x149c0b08108982b) (w 0x47c0c88341182f 0x6460a187b0823f 0x306603b806f0f61 0x1ec419c813906d9)) (q (w 0x8cc12e8259101a 0x306e147828d0472 0x4e460ec33b06d9 0x307c60c8c1a983f) (w 0x306e1bf89e09833 0x2912610c7ff1159 0xdb2611c6450c76 0x1d9c3bd4c258e1a))))) (q (q (q (q (w 0x1f3e00387ce984f 0x14aa614c4bb0171 0x30b628f8c2b825e 0x30be09c810d02f1) (w 0x1032618c25f0c0d 0x3032619c1230262 0x4c42954c0d8e82 0x16a42d3896a986b)) (q (w 0x1d4c0b4854d186f 0x106261cc51f156a 0x153422b8161186a 0x2ad461b89910a92) (w 0x9741b74c358a3e 0x2a404880ee9877 0x2f860458be0987b 0x30fe2ea86b70c05))) (q (q (w 0x87411185df12f9 0x2b2e0a18aca9883 0x2ada621c08102f9 0x48c5038ab782ce) (w 0x147c294852b085e 0x5f40898190988b 0x2d920c8c17f185e 0x11e40bf8b65883e)) (q (w 0x147c61a8a1b0102 0x1fb63f681c8985f 0x27c4504868d0bb9 0x102a61ac40f082a) (w 0xe421c4c4787c2 0x70c29784bb1893 0x59c56a4c4b825e 0x30f45f08a0695ab)))) (q (q (q (w 0x5840b38a0697c3 0x2e960b58ba4987b 0x313635183ef0815 0x204a627c45d0029) (w 0x179a409c3110f5a 0x1f0442c4c518052 0x216622a85488f83 0xb041d64c538e9e)) (q (w 0x10943d8883a875b 0x315e207802918ab 0x20fa62cc3f9178d 0x1a042ef4c5b8f62) (w 0x317e385860698bb 0x318617182e106d1 0xa2a631c2e306d5 0x46a632c21f043a))) (q (q (w 0x144303411b8f9e 0xb941708be280a3 0xf4c1e889388f9f 0x146027805098cf) (w 0x5f4634c7db1161 0x17542ee4c6b8eb6 0x31be040828a98db 0xc42628c23918a1)) (q (w 0x113423b4311902a 0x1a8c1f7444d884a 0x3136626877e902b 0xd8c638c71d0ef5) (w 0x223263ac3d318e7 0xeb633e83ad101a 0x1ec441d883f0899 0x22360858ac6889b)))))))) (q (q (q (q (q (q (q (w 0x14263bc4550c29 0x177a63cc7370baa 0x1cdc5f34c7b8ba6 0x31f6040847697cf) (w 0x105a62ec67d18b9 0x2040bf4c7f807e 0x320e27784789903 0xa2a5a6c06f1699)) (q (w 0x5442a4c85804e 0xa3a643c00f0032 0xa32644c23900ee 0x32363eb8c8b8ffe) (w 0x2d160bf8b45051d 0x2eaa647c849115d 0x69a5d5c3d3132a 0xcb46264c9183f6))) (q (q (w 0x25cc50b88dd1292 0x31fa649ca1d1432 0x8b42f34c7f844a 0x325e28f8c4a992b) (w 0x1a0633e86810bb9 0x22b264cc13f06dd 0x3aa456c75b1106 0x106264dc0cd09fa)) (q (w 0x222c34b4c9d8032 0x2054379488b8f9a 0x9e430b48158816 0x544344c9f8d82) (w 0x32865138019001e 0x328e3a98ba50a99 0x1d4c22b816b0a9d 0x329e091852a994b)))) (q (q (q (w 0x147c5478ca5140e 0x32ae12b828a9953 0x27823e3c7c70181 0x30dc2a54ca99952) (w 0x187c5ee4cad987a 0x32be3a28c1097bb 0x13bc3eb884708f1 0x116c30f4cb182fa)) (q (w 0x32d638d85289967 0x1ea421d842308e9 0x4d409c81430aa6 0x178c59c828a996f) (w 0x1f9259cc5d504be 0x32dc185836f0672 0x29bc3ff8847051a 0x124c0c887d10fae))) (q (q (w 0x24dc476857d10a2 0xc0c0fd820304ae 0xc6c06a86c30816 0xfbc15c896b05be) (w 0x1c4438d87670eca 0x1dfc3bd86a10d46 0x296452b898f1322 0x2043208563140a)) (q (w 0x32e63b2877a996f 0x3044527845b12d6 0x124c42084a915be 0x24dc21d819108ee) (w 0x263c28f8c2d0aa6 0x29143208a0514ae 0xa2a0c8ca1b0102 0x8b412f8c1116e2))))) (q (q (q (q (w 0x1c5c3a78363149e 0x19040bf810b0322 0x64650d8081148a 0x11e4211842115fd) (w 0x50c0c887d7108e 0x295c4c781350272 0x2045228641140a 0x1bec4f741919436)) (q (w 0xda41b68c610506 0x1f4c3e8887514de 0x1e1c3c1819102fa 0x19042b18a05131e) (w 0x161c60d87410102 0x298c1e985830b1a 0x29145158a1b0f22 0x80c62642838f2a))) (q (q (w 0xa0c27788ed13df 0x286c52c8991060a 0x297c3c88a6307a6 0x1e542c789590f2e) (w 0x11e421084928507 0x29bc3ff88471832 0x6440be87d10fae 0x295c4c787870f06)) (q (w 0x29143208563140a 0x16342c18a1b0102 0xa0c2dc87410b0e 0x298c1e98a2b1836) (w 0x11320c8c7950f22 0x13412f84ad0846 0x1e9460f847908ee 0x1f9c53788470396)))) (q (q (q (w 0x4fc0be87d10fae 0x204320856307d2 0x7ec49b42838e82 0xfbc65b840b0af2) (w 0x1a844b584c1186e 0x1a8c15c831b0eca 0x29643bd87670efe 0x16f4141444d9322)) (q (w 0x25ac260844d12b2 0x1dfc3bd86a10eca 0x1d045158a05131e 0x113612f828a8507) (w 0x1d3c1b18a4f045a 0x4fc4ac8c2f0e2e 0x21140bf817d0216 0x21c443587db1002))) (q (q (w 0x20432085630b86 0x1f2444a8698895b 0x96438380c10f16 0x1e941b6804b04be) (w 0x1f9c5378a890396 0xfa409f817d0fa2 0x27bc4ac404b8e82 0x1394476832d0096)) (q (w 0x278414184ad09de 0x298c1e9819106fe 0x286c2b180810f22 0x28ac5228a591322) (w 0x12e3cb879514be 0x30619682030815 0xcb428682031029 0x163c62289588323)))))) (q (q (q (q (q (w 0x12c3ca8a2b0b06 0x304426486068507 0x97c3a285d50c52 0xcec1f28b00895b) (w 0x4fc64c83690672 0xa2416085de87cb 0x32641f286fb0466 0x21fc415880110ea)) (q (w 0x147c62943e5910e 0x1d940648a068993 0x14ac3bd86a30246 0x2ad46158a590efe) (w 0x2a3c3c88a6307a6 0x1434196806b0a3e 0x28ac52f807b11da 0x32602587970f2a))) (q (q (w 0x161e31484c9149d 0x16360be8a710f49 0x186c30a82fd0571 0x1dec35187190ece) (w 0x1afc4b545b98efe 0x163609f858c8b7b 0x13407a8c5b0891 0x5dc0e581c90472)) (q (w 0x1f643f5828b0c0e 0x20a435c87ff1106 0x97c3d28373104e 0xfa409f8a4f0baa) (w 0x263c62289590992 0x1d042348a2b140a 0x291465480c90b0e 0xa0c02587951456)))) (q (q (q (w 0x195422a848a81eb 0x1c1c35a878a8b0f 0x2a2412b836d0c3a 0x1f441f4858d14de) (w 0x4d461e817d12b2 0x1d0428f8a8f0a9e 0x25aa38bc4550e9e 0x1c5a40ac4f70a02)) (q (w 0x1e4453147178caa 0x21ae28f8ab4908b 0x16344ac8895986e 0x32438b8a4f04be) (w 0x12c14180f51952 0x1e54515879714be 0x24dc0c387a68193 0x112461581c9107a))) (q (q (w 0x20a425686070fd6 0x25641f487a507ca 0x18a42ea825f112a 0x23b42868587149e) (w 0x1dc037807b02ea 0x281452b898f00d6 0x28ac28f874108d2 0x298c1e985b882eb)) (q (w 0x1d3c32a84550f22 0x2c021f2ca591322 0x8cc0868189009a 0x5dc0e481cb0472) (w 0x1f643f5828b0c0e 0x20a435d87ff1106 0x4fc3d28373104e 0x30dc49b895907d2))))) (q (q (q (q (w 0x175412f8ab51856 0x5d41f28a4f0c52 0x32a43a080c90a3e 0x263c025828301ea) (w 0x28ac5228a0514ae 0x12e3cb879514be 0x2f82064c3d1192d 0x47c19680c90a1a)) (q (w 0x7dc49b895911da 0x12c0f281f303de 0x1e5c3ca8a2b14be 0x3263b387788097) (w 0x10e207ac01518fd 0x20ac443411f801e 0x5f4538836882eb 0xa0e3d587fa8473))) (q (q (w 0x107c1f2c51f0a51 0x1c5e3108c068b73 0x5da3d5c653180d 0x27be41488958fb2) (w 0xae2538c6471665 0x3272192c3250636 0x30c257fc44f08ae 0x5442e4b338e8a)) (q (w 0x2a3a5f0ca550032 0xbf413f4c198a3e 0x176217ec61b0c2a 0xd42414c2f8d0e) (w 0x48c2964c458916 0x316e3c88a60989b 0xda25dcc3b31771 0x149c20d4c6182ea)))) (q (q (q (w 0x327605781c2992f 0x32a618e80cb01d5 0x1c543bd835f0a55 0x252a65bc75d0e22) (w 0xe3c0254cbb827e 0x320e03e8c828097 0x1cb421086910bb9 0x15942b18a1a997b)) (q (w 0x330625c8438997f 0xdba661c22d0539 0x201c3d78acb04ca 0x130c3014cc59016) (w 0x11bc4f244c7898e 0x3312663c411081e 0x183c30b4cc58e8a 0x135c232460f8c2a))) (q (q (w 0x17cc297460d8c1a 0x3b401780b88be7 0x13d42e7402f81d6 0x26c2665c5a51993) (w 0x13542334ccd8f1e 0x334634d8776999f 0x2ac2669c3a90349 0x16c5ea4ab182b2)) (q (w 0x33563c689b097ab 0x335e4d286371359 0x106a588cb11014d 0x13542324cd9811a) (w 0x149c66dc54f0a9a 0x18c44d34cdd8e96 0x17c41294cdf933e 0x9342fb45f1807e))))))) (q (q (q (q (q (q (w 0x190c4d6424d8d3e 0x338e2eb85f699c3 0x17d2672c85f0a79 0x1bba673c64d0bae) (w 0x10fc29d4ce989c6 0x19342eb860e99d7 0x5143d84ced8e92 0x214424989f70276)) (q (w 0x14ec554860299df 0x33ce554860699e3 0x14aa67ac41f0a51 0x10b42944cf781f6) (w 0x217c56f8b9099f3 0x33ee42084769723 0x177a67ec5090de5 0x6f267fc5d50c46))) (q (q (w 0x171a0e9c1d303ae 0x340e2d08d0189ea 0xdaa682c5090b9d 0x14fa683c21f0442) (w 0x1f446c4d09828e 0x1044271850f08e2 0x29bc4534d0b881e 0x343e2eb87249a1b)) (q (w 0x3446294803d0a55 0x85c2e54d13881a 0x345e3ed81789a2b 0x14aa68cc11502f1) (w 0x3f42064d1b9866 0x15cc688852b1a3b 0x27d4618899a9a3f 0x13b450086530cda)))) (q (q (q (w 0x103c208862108de 0x34864418847082a 0x3472691c2010b95 0x34244f44d1d824e) (w 0x4b421785309a4b 0xd4408a89229a4f 0x28243bd83b307b2 0x1ca431e85dc9a53)) (q (w 0x103c345869b13e2 0x143c2e64d2b882a 0x34be28489e49a5b 0x2a3620984111519) (w 0x78a698c4510c29 0x1fb44334d3381aa 0x34d621b811e8fdb 0x150a63bc74f18ed))) (q (q (w 0x1fb620984110fda 0x34de00c800f0819 0x1e544f64d3989f2 0x104432484749a77) (w 0x1d3c2a74d3d881e 0x35063c68a089a7f 0x1dfa6a1c2d504a1 0x1d3c1d34d4587b2)) (q (w 0x10542088c30874f 0x351e1ec877a9863 0x14c425a84cf1a6d 0x27ec10b85d10b96) (w 0x34e268ecd1d1a76 0x347c68e4d398a06 0x17ce2f9877e9a3b 0x30cc127840d020e))))) (q (q (q (q (w 0x27c43938a0907a6 0x10dc2974d498e52 0xd8c3918341081a 0x27c41e98c331a92) (w 0x352639387291412 0xcfc1a083dd0349 0xf4c68f83630e3a 0x353663f85309a97)) (q (w 0xe2c12982d50efd 0x35361e98d4d0016 0x27946a7c42d0a59 0x16946994d518ace) (w 0x1d3c22d82fc9a67 0x342461889e913ea 0x1d6c453885f15be 0x17ac50080190c8a))) (q (q (w 0x104434d86a70bde 0x273439d841313f6 0x41c6a8877f1336 0x35341c5824f081a) (w 0x23fc6a483d31a96 0x30cc6a08d1f1a3a 0x1e343bd8a088bd7 0x4b40d283a9075e)) (q (w 0x347c07e840d01fa 0x40c0eb816c8bdf 0x27944fa84c9074e 0x147c68e863d0c4a) (w 0x352e1ec8d409a93 0x28246a6ca810ef5 0x34a26a5cd4b0f1a 0x34ac38d887b0f7a)))) (q (q (q (w 0x2304541852b13ca 0x1db4395833312da 0x1b344db4d299402 0x35246924d299a52) (w 0x21dc3b785dd0eb2 0x205c40d885f1136 0x34a450483bf06a2 0x10446a58923022a)) (q (w 0x1cec20a840f0826 0x27341998d1d11fe 0x27c42f589b50e56 0xf5c3bc45ef8bde) (w 0x198c4c480188edf 0x78c1cf80d50602 0x40c1f785a3040e 0xf5c5b781a50346))) (q (q (w 0x282444b83a907b2 0x1d5c4fd896d0f1a 0x1e544f685eb1a3a 0x28020d1cd1f0bde) (w 0x68e0d185ef8f26 0x20ac401878106d9 0x34240a3886710c2 0x10440d189e90abe)) (q (w 0x23fc39d84150826 0x1cac4e683331a3a 0x10320d1c5eb136a 0x34ba2f5c0fd025a) (w 0x12dc69a49899a16 0x174446085310b4a 0x6940fe85eb0b96 0x1dec3bb83a9034e)))))) (q (q (q (q (q (w 0x27ec4b68d110e36 0x19644fa4d0b881a 0x10542078b0e9a3b 0x2dfe5bf887a961f) (w 0x226a692c8750bc9 0x1054209875f0e82 0x70c01c852e9a53 0x1d9c0d381fb0bd6)) (q (w 0xf64206877b0e36 0x13ec2e745eb9a3e 0x34be3de887a9a57 0x8dc2f28d3586a6) (w 0x28026a4c415081e 0x352e3bc869b0f2e 0x352c4f887311a91 0x1de434583991336))) (q (q (w 0x23fa6a5c333022a 0x27b46a58d518736 0xebc1c789b51a16 0x17ac49181a50752) (w 0x68c5028d1f139a 0x153426a854e8bd7 0x352e3a5854c9a17 0x354e07e81070a55)) (q (w 0x3556199813f06d9 0x17aa6abc7fd051d 0x1e444f645eb9aa6 0x34843874d539412) (w 0x354e2f58d528e1f 0x35663a286351861 0x30d269cc9fb1a71 0x28026adc9f10e5a)))) (q (q (q (w 0xe6c5024d5d8f1e 0x1cbc4014d5f8346 0x21fc1c789b50666 0x1d843a084150826) (w 0x358e1cc899a9ac3 0x35863a08d611862 0x1d246b2c6530eb9 0x35866b089f51acf)) (q (w 0x1fb26b4c38f1369 0x2bc23f6c3e90b32 0x11544f44d6b8c9a 0x28246b08d5c9adb) (w 0x27340d18a050bd6 0x35c60a385429adf 0x35c26b9c78f1411 0x35526b8c4130822))) (q (q (w 0x168c4a28d7587d2 0x21944158d7113d2 0xccc3978809100a 0x1d843a084150826) (w 0x20226b8cd690b06 0x105420983330e5e 0x171a404c7610e82 0x2bc44fa4d779a72)) (q (w 0x266c500862f1af3 0x18846b883991aee 0x281468f89cd1ade 0x354c2f58a090346) (w 0x30c20d1cd5f11fe 0x34d22f5cc3515c2 0x1522570cb0f046e 0x19c2a64c358a3e))))) (q (q (q (q (w 0x35cc50040678a92 0x347e50486211ac2 0x273269ac64d13e9 0x2dd40d34d1f9a3e) (w 0x199432c8ad50bb2 0x1d2c03385710022 0x357e56f8c3e9aa7 0x69421985d916e9)) (q (w 0x5456381250a52 0x56c2a7846108ba 0x147c03385710022 0x1d7c387445d8e96) (w 0xccc39887250ac6 0x168c4da810513da 0x2dd40d281a71856 0x105420989f10bb2))) (q (q (w 0x19c2b88011139a 0x147c6a989e50e96 0x27ec0d1845d11fe 0x168c3d28944820b) (w 0x20ac4248b2d13da 0x30c412f8887110a 0x197c3338a011336 0x273420889f5020a)) (q (w 0x27943a580670c42 0x117447f851f1aa6 0x1aba082c9fb0346 0x1df4294845d8972) (w 0x69c15583a9075e 0x194c326854f03ae 0x19c2b8810508c2 0x1d2c0d180110a3e)))) (q (q (q (w 0x18b450041059a3e 0x1d2c28f806683af 0x1c3e3f588288bb3 0x52082c105180d) (w 0x149400a4d1f899e 0x2b342a7854b099e 0x16c032874b0916 0x354e34d85f680b7)) (q (w 0x4164e687410209 0x3422404c8091369 0x2042ae847514d6 0xe544cd88ff0c8e) (w 0x103c20984110726 0xecc3bd43938e8e 0x34a46b7c34f1ac3 0x2c5c43d88730f7a))) (q (q (w 0x266c4f88731046e 0x103c3ae865b0c9a 0x35cc1998749082a 0x28026b8c393136a) (w 0x2a9c4f28d711aca 0x1d2408289e9139a 0x35ce1c98a009ae3 0x17da6bbccb70cbe)) (q (w 0x4bc669435d86ba 0x682669ca830efe 0x174429885a50372 0x1b8421c80150b8e) (w 0x444518cd30d42 0x35dc65b8d730012 0x6e64f6846913f6 0x1dec430875f1005))))))))) (q (q (q (q (q (q (q (q (w 0x4cc2ae81bb1a12 0x19cc398839d11fe 0x1054209841113e2 0x26d4199874708d2) (w 0x1a9c1d4877e8dc3 0x16942b88015034a 0x23fc4a28d23024a 0x20ac1b78147029e)) (q (w 0x266c12f8c31110e 0x444fd86e10cce 0x26d419987470012 0x280431689ed0372) (w 0x15c469146e193ea 0x6ec0d2819f0266 0x1d74388877b0752 0x6e400480110dc2))) (q (q (w 0x17b43ae46e193da 0x32de54185310e2a 0x1b84669c52b136e 0x1a6c35084388dc3) (w 0x35ce54185311a47 0x4cc38881bb0ef5 0x266c336839d0eba 0x27c4313873115c2)) (q (w 0x11a46b9810b136a 0xea40dd81a49aef 0x228c6b98d77112e 0x11a400480110dc2) (w 0x27d40dc89b50666 0x133c28180148373 0x6ee2e585d10ae2 0x2364370c07d02f9)))) (q (q (q (w 0x11ba6b9c1e5040a 0x6ec27181d783ae 0x1f6c4238d730ba2 0x1574684886710c6) (w 0x104c4fd8411028e 0x35726b9c747081e 0x35cc47f82010376 0x133c2d941bb93f6)) (q (w 0x35762e585d10ae2 0x35ce2b882110341 0x171c271898903ad 0x342443188471ae6) (w 0x357410b88ff0aba 0x10440dc8a090376 0x1d1c008840f0826 0x6e64f489f513da))) (q (q (w 0x6146ae81e50fd9 0x25140a789ed0e8e 0x15c42e541bb93d2 0x81c6658881002a) (w 0x6e44f281bb13f6 0x68c0828d7113da 0x1cb42f541b9939a 0x19c44f88a011336)) (q (w 0x282431086650cd6 0x156412f8b488377 0xe644da88ff1336 0x104c208838f0736) (w 0x10442ac8d0883af 0x27a22f5c7470826 0x27d44e6810503ae 0xd42082c1b91ae2))))) (q (q (q (q (w 0xd420dcc3330e5e 0x15d40d247ed8216 0x4942954b498ece 0xd426b8c51f1abb) (w 0x13dc2464d73877e 0x4143ca8a049aef 0x15ce2b9852a9af7 0x172a6bec6490eb5)) (q (w 0x67c2b88d7f840e 0x27b43bd83a9034a 0x68c0088b491af6 0x172c25c8d1e9b03) (w 0x14c438d87770ba2 0x82c09285730a56 0x27b46c081a313f6 0x2ba44cd4d1f9af6))) (q (q (w 0x54310863f09b6 0x27c42b887290bba 0x262444b8ad10b9a 0x84420a840f13f6) (w 0x17bc1ec877f0d16 0x21844318875108e 0x347c47f855f1a12 0x68c20984111b02)) (q (w 0x27340828a050e76 0x313a4c4cd7b13da 0x59c2e68553096e 0x1d9c2ba81a70b46) (w 0x1dec00887110e36 0x27ec10883d90efe 0x15c42d181a095d3 0x67c1d4877a8343)))) (q (q (q (w 0x440d08b491afe 0x1c6c03341a195d2 0x6844f44ae98e22 0x68c6bd89ed1312) (w 0x724387836c8343 0x1c3e5eb877e8347 0xd424c4c5a3156d 0x323c69e4bd78666)) (q (w 0x3502627c6490eb6 0x4160828a050342 0x68610883d1037d 0x2ed2647c32b0de5) (w 0x156c546864900fe 0x147c21689e913ca 0x266c0948a9d0a62 0x8544a288d90722))) (q (q (w 0x1cec20784110402 0x42c5414391939a 0x28243ed869b02fe 0x313c23a87271096) (w 0x10442b386490102 0x17420d4bb5881e 0x2be401984830a46 0x1424492842d19f2)) (q (w 0x1cec4b68bb513ca 0xe2c4cd4bb583ca 0x27341c888ff176a 0x2ed628f8cf88723) (w 0x159c2af89e513d2 0x347e00a8d38989f 0x282434d87770eca 0x174428184f90f1a)))))) (q (q (q (q (q (w 0x147c54e4d3993f6 0x14c26bdc55b13d2 0x4a60948d7f885a 0x2a721c8c3911a71) (w 0x345a54ec3910e3e 0x1d6c4a288b1027e 0x1ddc5048727040e 0x279408585e90c62)) (q (w 0x79467c852b0a52 0x2a7447f8c4f1a72 0x1c6438f85d713ea 0xe464e6873b0722) (w 0x23fc46c82150ba1 0x331c040807f09c6 0x23fa10ac9e51a7a 0x212410a85671af6))) (q (q (w 0x27944cd8d59110a 0x192c330866313ea 0xe464e683910c42 0x14242f4c2170ba1) (w 0x313e6bd89e5153b 0x2b762a88add0029 0x97c443882b0f49 0x18844fa899b1862)) (q (w 0x1642458bf113d6 0x115c4c4894515ba 0x14ac2948c330852 0x27944f485090a3e) (w 0x313c47f85670abe 0x2b764e6873b13f6 0x22b639d88ad1861 0x2a3447f82011289)))) (q (q (q (w 0x2a3620984111a12 0x2a3442f88a70eb5 0x266c4f5845713d2 0x2ff44fa8625115a) (w 0x171a5f8c7290e76 0x345e2338c4f89aa 0x1a2c3098cc30bc9 0x10542078cfd0de2)) (q (w 0xcac68b866f0a12 0x21d42998bf113d6 0x14242e88a8d10c2 0x1d6a309c7290e76) (w 0x184c4cd89eb8c7e 0x1cec546885f114e 0x184e28485d10e52 0xae25f8c73b0eb5))) (q (q (w 0xc8418b87ad0742 0xbac12086ed0fe2 0x181c34582c50d6a 0x2b7c2f185dd0c06) (w 0x2fc445488a710ea 0x1894456899b0cde 0x184c4f4858713ea 0x25a44fd896d0822)) (q (w 0x1054207800513f2 0x142439483490e76 0xe86291852a85d7 0x23c206c40d1866) (w 0x27c456e82eb006a 0xe9a309c9cd0722 0x4d44f486ed8a3e 0x1f6c42f817d1a12))))) (q (q (q (q (w 0x27d445888a711fe 0x18fc456875b0bd2 0xbac03586131336 0x1ca439d84130822) (w 0x17440f2839113e2 0xbae4e68add0a12 0x120c47f8d091ad9 0x229c32a821710be)) (q (w 0x18fc456875b13ea 0x1cec20984111336 0x1032309c5090e52 0x19bc246808f012a) (w 0x14242e882eb0c26 0x2b741c889f1139a 0x1f410b88fe85d7 0x12443f9883709e6))) (q (q (w 0x902206c5b5091e 0x138c2e8840d042a 0x17746638475058a 0x22bc43a88490bc6) (w 0x279431e8bf11152 0x27c43948add05d6 0x103c00284110722 0x1b341a489cd082a)) (q (w 0x85600a8d36800b 0x347a064c69b0191 0x27aa120c4f913f6 0x27ec10a42c58e76) (w 0xbae2918d4e842b 0x17ba1c8c59d15c9 0x168410a4005800a 0x2d0c1a8440d8b3a)))) (q (q (q (w 0xecc08585d1151a 0x1dec295850913d2 0x282445187650722 0x1cec08285210f1a) (w 0x26d439589cd0666 0x19bc4cd4391800a 0xc6c3618d490de2 0x27c421c8241042a)) (q (w 0x1a2c34d84b916de 0x27ec4b687770ef6 0x171c26d86f0891f 0x1dfc25c8241042a) (w 0xd443ad83b30c42 0x34a41928817114e 0x14a4085848f0ece 0x27ec4b6852b1a22))) (q (q (w 0x123e39583330e76 0x2514181825716f1 0x171c2d284dd07fa 0x85418d86c30ba2) (w 0x27a43508b6f0482 0x1c6c28f87770ef6 0x10443c68a09091e 0xccc20989fb12da)) (q (w 0x273400289b50722 0x19c20c43918bde 0x123e228848287fb 0x152c0ad81551a25) (w 0x156c47f89e90a3e 0x13d426689e50ace 0x273a248c5c7099e 0x27a42f7c14f15ee))))))) (q (q (q (q (q (q (w 0x160c2d285a1128a 0x1cec20984110922 0x10442f74491936a 0x852309c73b0826) (w 0x1244100859f1102 0x156c4f289cd000a 0x1fce1c8855f11fe 0x26d43f986131289)) (q (w 0x184e2c189cd000a 0x85c3f9c4b50ba1 0x2794294856711fe 0x147c2ce821510d6) (w 0xe44248861313d2 0x1dda309c9cd000a 0x22b629488378e36 0x2b924b4c4b5096e))) (q (q (w 0x27ae4b482150a42 0x124430985c71a82 0x27340028391020a 0x1d3c22a861c800b) (w 0x124610085b28723 0x8042d98181158d 0x126424a85c70ba2 0x355403d89ee8403)) (q (w 0x4fc1cc87411336 0x2514491811507d2 0x864103821111b2 0x80447f85d103ca) (w 0x8064e68005140a 0x194c4f28d5913e9 0x8046b446138cd6 0x27c2100c005140a)))) (q (q (q (w 0x1d1461849ef9a6a 0x27a420685c693f3 0x27d432c89e50726 0x27ee56f862113f2) (w 0x3542546c2110ba1 0x2b845468923022a 0x27ec4da83330e62 0x27e44fa864d13e2)) (q (w 0x8040028a05139a 0x30fa491c62115be 0x199c4fa89f10e8a 0x1044491899b0cb6) (w 0x2b7c0028a05139a 0x97c6b149238c42 0x1d244fa86b70c16 0x1d7420a84110e66))) (q (q (w 0x273456f89230c17 0x2812491c005140a 0x358a4fdc00515e2 0x105420886030c5e) (w 0x27ec4fa89cd0e8a 0x23fa56ec005140a 0x97c1b7839b028e 0x221c41583991336)) (q (w 0x27343a2833315ba 0x28143ae874b13d2 0x27ec4fa86b7000a 0x27ee0028a051ad2) (w 0x2b7600283991409 0x51c1038bbd13d1 0xe6c1f488ff128a 0x266c12f8b0d06de))))) (q (q (q (q (w 0x14502833315ba 0x1adc30188871056 0x1d1420889fb0c42 0x28146b48415139a) (w 0x5b46a54ae1800a 0x176428f8ca7040a 0x173c23984f111b2 0x27a447f840d0102)) (q (w 0x2c5c4da8393072a 0x196c4f289f11336 0x2b844fa86590c9a 0x210443989fb0c42) (w 0x105420784111246 0x8040028a05139a 0x17be2f789448727 0x160c20984110b3e))) (q (q (w 0x8542d285ee9247 0x160c20984111246 0x1d146b4840d13d2 0x28046b389f50b8e) (w 0x1450282010726 0xb643584201939a 0x148468d88088727 0x103c20884711092)) (q (w 0x8042718081139a 0x149445285768bdf 0x25b42f7855d13d2 0x149403345ef820a) (w 0x342453584709013 0x20244f487470aba 0x104c20880810bde 0x80427189cd081e)))) (q (q (q (w 0x11c468a88fe88e3 0x6ec68e447193ca 0x149442c41bb8eba 0x1d143a389f513d2) (w 0x28144e684710376 0x27d20ddc76d000a 0xa346ac82570c3e 0x212c420880115be)) (q (w 0x191c187807f08e6 0x133450089e511b2 0x90427a84fb09a2 0x103c20881bb042a) (w 0x6ee10084e3139a 0x95c4fa8b991ab5 0x21d456f828d1ab2 0x212c42188411002))) (q (q (w 0x191c187807f08e6 0x133450089e511b2 0x85412084f509f6 0x1db4271840f0822) (w 0x1c6438f857688e3 0x80423881050376 0x6ee4e68005140a 0x41438887150aed)) (q (w 0x28144e684710376 0x26720ddc201000a 0x27d45cc861f0e32 0x2b7c1468d5904ae) (w 0x11cc42588411002 0x279446c830f00fe 0x13ec26884cd1402 0x104410a824109ea)))))) (q (q (q (q (q (w 0x27aa238c4e3081e 0x1d743108471093e 0x28241008105139a 0x11c60028a050376) (w 0x1adc6ac83570db5 0x279446c8647061e 0x90427a84fb1402 0x1ddc2bb868b042a)) (q (w 0x27d42718105139a 0x11c438887150e92 0x1450281bb1412 0x1b3c50041058402) (w 0x27c431086130bba 0x1e2c3a48d0f0eba 0xcc437d870713ea 0x23141b4836d04be))) (q (q (w 0x219441588751106 0x150c433886110c6 0x167c4a2814f07d2 0x8543a3856d0ade) (w 0x160c20684cf13d2 0x103c2098411020a 0x1450289cd082a 0x2b744cd41058402)) (q (w 0x357c4204105820a 0x25a46ad8a088377 0x2b7c6ac89f519ce 0x11cc421884110ea) (w 0x2b744cd864700fe 0x28144e6840f0822 0x12dc25a84e3000a 0x140c50084ff13ca)))) (q (q (q (w 0x804082850511b2 0x416202877e800b 0x26d46ac8b1713dd 0x23fc1ce83951336) (w 0x11a42768cc70ac6 0x27b44e68415081e 0x21dc4238621000a 0x27e44fa42019106)) (q (w 0x279433886591336 0x18844e688830402 0x8563988b0e8403 0xe5447f85eb0095) (w 0x90600289ed139a 0x21fc43a8215136a 0x266c4fa89f113f2 0x273433886590cca))) (q (q (w 0x85610088630c42 0x80610088630481 0x2124596839511fd 0x19344fa8d59110a) (w 0x27944e684110402 0x80600289ed042a 0x9064248b2d1aa1 0x27942088d59110a)) (q (w 0x273400289ed042a 0x2c5c120887886af 0xd5c4fa864d13e2 0x103c2088201136a) (w 0x27b410a89e5082a 0x6ec6634201800a 0x10441ce88ff0ac6 0x8544f284ed0c42))))) (q (q (q (q (w 0x199c4f8800513da 0x266c32d89f50e8a 0x182c0ddc9cd0402 0x17ac4318883139a) (w 0x144f6839b11fe 0x301c4f44201939a 0x6ee0dd8201042b 0x186a100c527074d)) (q (w 0x11543a582fd00b6 0x301a02dc5d70cb2 0x6ec50082418cd6 0x75c3a489f486af) (w 0x144f689cd0eba 0x28041ab89e90cd6 0x2bc07741d78376 0x266c6ac8d7886af))) (q (q (w 0x218c4418d210732 0x158c4e687470bd6 0x75c4f2839b11fe 0x85610a800513da) (w 0x854310887d0c25 0x273420784110102 0x23fc2b181bb1402 0x27b40eb89e50736)) (q (w 0x19b410a41d7800a 0x6ec50081d71336 0x28140028d3a8377 0x1b0c37540058376) (w 0x75e14086748377 0x153210ac4650a91 0x350c2fa43958a4a 0x103e38f840d8bf2)))) (q (q (q (w 0xbaa20ac5090919 0x22a43ad42eb823a 0x11ce1c2800488e3 0x11c2276c4990b5d) (w 0x1fdc135447190ea 0x17be16982508bd7 0xdba305c0910909 0x118464b461394fe)) (q (w 0x1b6e3a7854b0a9a 0xc7a364c2f70d91 0x174233431f8626 0x1c1e241848d09ae) (w 0x185c30c874f08c5 0xf8c1f387e49013 0x212e01f82509083 0x17dc42cc5f505a2))) (q (q (w 0x225c43cc7770e32 0x1bd41b6487d8d36 0x6444c48a58df6 0x2316487800f002a) (w 0x1ece29181230f65 0x521d5c3ab0349 0x293246cc4f509fe 0x1d6a491c6310c86)) (q (w 0x29fc1b649458e56 0x29bc0a3874712db 0x3c5f049cd90be 0xd641a349e594aa) (w 0x79c68c435981fe 0x236e46d835093d7 0x14fa0eec3ab03b9 0x20ac42f836f00a6)))))))) (q (q (q (q (q (q (q (w 0xeae0a888b1114e 0x27be0bc8c690eb5 0x10fc55f8aa90a75 0x27d65b8860493e3) (w 0x27e6040843f14cd 0x87c3a1843f0c0d 0x1adc30249fb8446 0x87410f8c6e94cf)) (q (w 0x2aa63c6898e94d7 0x25e256ec795131d 0x31a40bf4ae18f2a 0x2bde3c9898a95cb) (w 0x25f2587c78d1325 0x1ec0bf4b178bc6 0x92434d8ce2965b 0x18f4318897d1302))) (q (q (w 0x220c30242498c42 0x34341b74b43904e 0x88410f875b16f3 0x5400c883897c3) (w 0x143c2e84c31801e 0x190c124898a9867 0x20e40478bfc8493 0x48c4ae89811316)) (q (w 0x14ac31f86250c6e 0x2ed428f8c1912fa 0x924324895c8c6f 0x20ac64c893a8493) (w 0x5443d85c70b4a 0x25f441c85e111b2 0x33e455a8123083e 0x1d94548852b0a52)))) (q (q (q (w 0x1dfc561868b0e36 0x8744c28221043e 0xe3447a873b0446 0x17861e9837f12ca) (w 0x2004535838b12b9 0x259439d875b1162 0x2bda548c56706fe 0x1ca44be877f0d36)) (q (w 0x23d42f089711522 0x34922f0c3d3071a 0x25f420f88230e52 0x51c67c852906de) (w 0x2b0c34589750e36 0x88410f877f0c6e 0x23d439d8223043a 0xf4c1bf8965071a))) (q (q (w 0x9262f0824912e2 0xdba2f0caf11301 0xe3c4c74637828e 0x301c4ba42498492) (w 0x2ff628f8d4e9523 0x2b82634c6f90a79 0x9261c7898f0492 0x20435b89f518c9)) (q (w 0x199c326895d1302 0x31be3108223043e 0xe3c4c78249161d 0x2c3e26d80148493) (w 0x310264bc1350aa5 0x2022661c97d0d1a 0x5fa663c619099a 0xefc48c4ce783e2))))) (q (q (q (q (w 0x884085812506aa 0x9244b0872f043a 0x177c348842486ab 0x88c10e80030bc6) (w 0xe12489610e5e 0x145456783550a55 0x9244b0872f1006 0x330a1aac2210446)) (q (w 0x1a4612489610e5e 0xc661cd4f12f9 0x200c28a8875106a 0x2b3c1a9810b0446) (w 0x1cbc4b8821d0442 0x353a001c24912c2 0x302c2f148358a2a 0x18fc66189709a27))) (q (q (w 0xc1884cc38c92 0xa8414f88350d22 0x304c535897110ea 0x22c4400828b00f6) (w 0x42c661855f0eb6 0x14541c3898f06a6 0x9244b0872f1006 0x87410f82210446)) (q (w 0xd5447a838312ba 0x157c5f04003959e 0x107c58b429f828e 0x88c10e852d1a9e) (w 0x29ac1cc895c8543 0xa7c4c782a112e2 0xdbc41387ff0e5e 0x87c1248961028e)))) (q (q (q (w 0xe64554429f8442 0x18d42f0898e8543 0x1884150895d0c92 0x25f431485e08543) (w 0x1884661898f1a9e 0x17862848a8c8623 0x1e6c3cc89791316 0xc444ae8399131e)) (q (w 0x246414f82a112e2 0x25941a9810b022a 0x14541aa88f50006 0x88c10e82211006) (w 0x2b3c12489610e5e 0x2aa2001c76110ea 0x18dc4b2429f870e 0x208c110821f053e))) (q (q (w 0xe6c55440038006 0x17d2001c00311ea 0x87c31b429f896e 0xecc56d42a18442) (w 0x12f416d86ae8623 0x18de1cd88f486ab 0x205c53786918542 0x25941d9810b069a)) (q (w 0x1c543a6877b0a56 0x258410e875d0e22 0x20d600189930492 0x2df256dc71b0a5d) (w 0xc441a74b178216 0x208c56788750bbe 0x1cc41cd88f50542 0x2584111821d0442)))))) (q (q (q (q (q (w 0x264c1c389650492 0x2df641a86210006 0x27ec443882b0d21 0x1934332898112e2) (w 0xe1c4b28b7d12fa 0x30c2348c8350c42 0x172c4b485a50b3e 0x7fc57089850ba2)) (q (w 0x87c1b7814f1276 0x263c00189930442 0xc545c948358d22 0x20d641a88f4862b) (w 0xd3c08583b31a99 0x20d44118acf0d7a 0xc4c9821d0442 0x2584348898f0e56))) (q (q (w 0x17944be48358492 0x17422f2c41f0d16 0x85c68a89fb899e 0x14a425c801516fb) (w 0x47438d87651072 0x35343bf877b024e 0x23d25f0c9850766 0x20d641a8965070a)) (q (w 0x2594324838312b9 0x29bc45482a10eb6 0x25843958817159e 0x263c41a855f0492) (w 0x312429742a18d22 0x225c56881c30e36 0x4541d989190ef6 0xa841a9834f0216)))) (q (q (q (w 0x262c150cabd12e2 0x87411082070f26 0x2584348898f0e56 0xc4c988350492) (w 0x87411082a09893 0x2584348898f0e56 0xc4c988350492 0xe348898f15ee)) (q (w 0x246408a8b5313d5 0x24ec0a080030422 0x1cac10e82211892 0x20d42af824912c2) (w 0x263c5708691131e 0x2592001c73f0d22 0x11ac1c486070e8a 0xa2c53585e311ea))) (q (q (w 0x206c56f87ff10ee 0x88c10e821f102e 0xa8612489610e62 0x1cc41508b5706a5) (w 0x194c4be89711302 0x301c310865f0cd6 0x9244b0821d0442 0xa8600189750a3e)) (q (w 0x25741c4c66d180d 0xa8600189750542 0x1a46001888d12e9 0x25f43328c6f12e1) (w 0x1a441a986f50e62 0x25d410e8221180e 0x2584150898b0006 0x1b4460846918492))))) (q (q (q (q (w 0x26043988cff0e8a 0x199432c896512fa 0x258410e8c07070e 0x262c00189750492) (w 0x304c53589710542 0x21dc3ff881715be 0x2e62348c6911036 0x1bb422a805b06f6)) (q (w 0x18bc4be89711302 0xa04348863b0c8e 0x262c0018975130a 0x1c5c4ba405b8542) (w 0xc54846918006 0x21d467a85e28da3 0x1adc39e860510fe 0x196c4be89810e62))) (q (q (w 0x257434886d10cce 0x88c10e821f00b6 0xa844c5824912c2 0x18dc00189750a3e) (w 0xa864c28c3080b7 0x18de21880930911 0x2c3a100c1550401 0xe9c2a58acd0a4a)) (q (w 0x80441c815b17aa 0x175c22a86150c6e 0xc4ba89850e9e 0x259439d836e8c6f) (w 0x88410f813502ba 0x16c4c7800312ea 0x16c3c9898e8d23 0x1bd65f089788da3)))) (q (q (q (w 0x1cac10e8be1069d 0x9244b0805b131e 0x1b444c547178442 0x1bcc26886ca8da3) (w 0x18dc4b848358dd6 0x263c31f864912fa 0x1c5c570463780b6 0x20e64118717959e)) (q (w 0x1ff2535c05b131e 0x60c0358c650e2e 0x341c1f4893b03fe 0x16c4c7873b14d6) (w 0x24ec28a8ab08e2f 0x1e041f489791136 0xd4c55688170f2a 0x87c31b87170216))) (q (q (w 0x1cac111821d0442 0x259439d824912c2 0x1d3c02d898f070a 0x257231bc00312ea) (w 0x181231bc637072e 0x205c38bcadf0f0a 0x88410f8353155a 0x25843958223043a)) (q (w 0x16c4c7873b0492 0x319438b87fa8f03 0x24ec0ff818300d6 0x1cec111821f07d2) (w 0x42c02d898f0c66 0x16c4c786330f02 0x1c5c41c8b0c8e2f 0x18dc4c0839712ba))))))) (q (q (q (q (q (w 0x87c1c289650e76 0x9244b0805b131e 0x18de2878bbc843f 0x1bd438bc05b15b9) (w 0x1a444118acf069e 0x1cac10e8221043e 0x9244b0805b131e 0x1b0c25a82a0843f)) (q (w 0x94418b86eb0de6 0xf342fb85f5007e 0x225c38c876507be 0x261410d869b19a2) (w 0x8846b743df8492 0x16c4c7872b043a 0x25c2348c24912c2 0x25f4620863d157a))) (q (q (w 0x8446a283df0d16 0x1e4c3ca898b12f2 0x258402d898f0e56 0x42c54043df8492) (w 0x21ec3de83530d22 0x1cac10e822107be 0x9244b0805b131e 0x1a8428186f287bf)) (q (w 0x1a8c36182b88d23 0xa8427c86f30de2 0x1e4c4c583250d22 0x16c4c789850436) (w 0x1dda10dc7650ece 0x147c2948cf90bca 0x25d4111856712e2 0xd4c40d88770006)))) (q (q (q (w 0x88402d898f0e56 0x1c5c4bc821b043a 0x25841ef8919022a 0x88e10f88f50492) (w 0x161c2e8806b1669 0x18944b889810a12 0x25d4668897d0c7a 0x86c40e87d90006)) (q (w 0x22a44a2871712f2 0x8741108353159e 0x1cd411187931316 0x1cac1ef8919022a) (w 0x9244b0821f11ea 0x25e210dc05b131e 0x22341a9421f8e2e 0xc4ba821d0442))) (q (q (w 0x258402d898f0e56 0x228c150421d8492 0x171c23f896909f2 0xc4ba851f0a52) (w 0x1c5c4bc86d10436 0x159c43589708443 0xa8456788a90eb6 0x25d42d0859d043a)) (q (w 0x16c4c7872b0006 0x188410f824912c2 0x263c39a82210436 0xf64568421b80b6) (w 0x87e28185e8843b 0x25e42d0859d0542 0x88410d88f50e2e 0xc4ba89930da2))))) (q (q (q (q (w 0xc02d8aa88007 0x16e23988fe8007 0x2f9a10dc51f1a95 0x189463c42218c4a) (w 0x9263a4860e8447 0x3032150c7290589 0x188c61f42c58c5e 0x11ce39888b487bf)) (q (w 0x33722f2c5631905 0x1d1c684460f8022 0x1bd63a18b908da3 0x22ca1d5c7470755) (w 0x18a459c47178e62 0x184e3a386128f03 0x16b62d6849f0b61 0x16c630c87130c39))) (q (q (w 0xf7a30cc629195d 0x148c65343df8e7a 0x20e632f887c8c3b 0x21f6319863f1479) (w 0x226e4d7808f140d 0x178a459c0fb173d 0x22d62ea82370e62 0xf7207ac01901e9)) (q (w 0x337a1eec12f1502 0x2bf448148f5979e 0x11c445a48ff9752 0x70a238c7370c4a) (w 0x24ee3bf891986aa 0x257639589e71289 0xe8c07980511601 0xa241a9834f05c6)))) (q (q (q (w 0x20043de8b0d06de 0x97c3a283331056 0xafc1a749618006 0x20043de89610512) (w 0xa224b0c25f0666 0x18a43e782ef0506 0xa0e30c825f0e8a 0xa402880f30f5d)) (q (w 0x29bc1a985e306de 0x1ff43fd8acf10ea 0xd9400283330e62 0x18a411b87450baa) (w 0xd4a028c00304be 0xccc3de89610042 0x1092079c365000a 0x177c012846b095e))) (q (w 0xa2c079887b0bc6 0x1cc4405882d00a2 0x1d1412f86290c0e 0x8dc19982830baa) (w 0xbbe00186190cfe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,1491011),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,128450877253388956818538501),(23,515044718053547161499015979150),(37,8412530502476195242009),(40,1002839641639843438053548269609),(42,129659876868988179732037639),(45,548888),(51,1108007568553951367),(88,6936754982421794029701),(96,1085471976418697361),(100,1139543212245352635),(115,62871706505693199774892168),(121,4828598639107266825844091419660092787478790153),(122,8634058124478226407589),(124,126033542186047456325828627),(130,16980476065),(141,163423802475829895813851561988),(143,70730573144651400432124101),(148,125907571744921),(183,4503224827778176744075024441393286),(186,2941239),(199,1270082716897075218),(200,5132046387553528812584053972918417),(208,1013409432498028692),(209,2393557084698662332589892580884502),(220,11363757332347545362452),(221,8892393620597305114799),(233,8227964015537009361036),(235,9150634525732254580777),(238,4503234731599910820776388678795406),(256,1040449724912705683),(266,609136020754357694537387278470),(269,136904097587350),(270,139104395829405),(271,132506252320921),(272,13208413748962578186278),(273,13208413748962577801223),(284,217896187293743957622208512008),(288,136905372655817),(289,3456759802112509794809503356636015011421011972),(290,10773348927599370608644),(292,1121527164670107874),(294,8892375604550803300525),(296,810742502202318980),(297,1026915284316102788),(298,1026919682631049348),(301,17614360195764927671581866039235985412),(307,10846928735012546469894),(308,10847144907794660253702),(309,10847144912193109417990),(319,819750800968704134),(321,886396201694677381888801579044),(328,100067437764742),(335,8560320698774741164228),(336,13872496534515737878569),(338,14794766160564486242338),(354,13208377720165559099433),(357,126034501461787381667758092),(359,9335106446975810519202),(372,11437512780695877312527),(373,125907571515539),(375,886396201694690895436865437737),(377,128452426897000134244352014),(380,103365838430368),(382,609136625549358428175966994566),(392,16979435581),(394,62870599741582824055120008),(399,1053944579265732770),(401,1053944579265675409),(402,1085496165540438178),(419,837769598330101906),(422,1387141674136010772),(426,131957302001805),(427,62871706577752443885592712),(428,102266796662933),(430,8707908163813707849909),(436,1396149973036613654),(440,136903559659574),(441,2231322579063310946018978504687638),(452,136905372655785),(456,8781695141207319584934),(457,1135039063399170237),(458,1108007568822427798),(464,1212563),(467,1040449725517078678),(469,113944505517494023846510599),(470,2515296122367639808584604935618594),(482,1053946228801650850),(485,9335106447525834768546),(486,9335106447525364908189),(487,123709957996577),(494,16980025501),(495,1612350795918647366),(498,1761476),(503,1053947327709200543),(510,609133602644441524198700105860),(518,70126147164355531113824388),(519,70126147096801536703266948),(522,8892375602350102446216),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(530,1459208065542299652),(531,1459221259950268420),(540,1026932878649892996),(548,12027664488512367419398),(549,12027736546106405347334),(550,89464348038150891455676424),(558,1080994217999245484),(561,963883583378350214),(562,1035941177416278150),(563,1035945575865442438),(568,299616552156315041901262053417),(569,107598382910851808959569961),(583,8560329696078257004740),(584,68010305583082145873928345),(585,15053020595190753755202),(587,923326993851793540),(590,932334193106534532),(593,986377388634980484),(595,119860593524899),(598,13208332683068297371689),(601,126035128835749417312296977),(611,108203214755541699263078479),(612,127008492937417),(630,1008928925903593630),(654,1801489334743490578),(669,12617996333166656798742),(672,15237433991633413128214),(677,122060220711062),(680,1013428127551529110),(693,8053391384),(697,14698111124),(707,8892371093253386739848),(710,26598397344524330000916488),(726,123160269340830),(728,1071984270166769830),(732,1761349),(734,74962293223237856001622136),(748,136904097587335),(752,132506252288157),(754,99135754568056224505602065),(756,15101198489),(757,14647174191377277050886),(759,810740302977540228),(760,1049447026616762533),(761,9335083941073039696020),(773,7674750867053080617093),(774,1076488417469587590),(775,9187514494832574906515),(777,846844682090604492249092112406),(780,13208364209366676987945),(782,1482899),(795,8892344071652400947345),(832,13134604256868827963460),(840,9335137996365679403184),(843,13429734148748914294828),(844,13503521126143398363182),(855,1080994217999302828),(856,1135039063399170220),(857,1135037413527748780),(862,11363739315200122454036),(867,131957436235982),(868,131957436039345),(869,131407076245678),(872,103366404595866019574505497),(877,8523395679379461947524),(880,84628054328761381772509201),(886,127008023060630),(890,1022571721747150195846537592854),(895,232759326963731751916120752136),(899,72241878047169870420320452),(903,1139534414541717664),(907,881506399244266231986032812052),(949,138555311210682),(951,139105000063149),(960,287233222680611878381157646344),(977,14351864145614343290884),(978,1396146123605008409),(979,14499438098204019703812),(980,14647012050793696116740),(981,136905372786903),(982,14352044302795457003554),(983,14942159955973048942596),(984,15089733908562725355524),(985,99516138307731),(986,36572293687334791498874900),(987,14499618255385133416482),(988,255044061096568090691153240086),(989,3514653),(990,3547445),(991,15237542059880044871702),(992,12433582936723997425730),(995,14462598659849064669190),(996,3318031),(997,3481873),(998,14942340130748496445506),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3416349),(1009,314292731255246468189317730161955249549109068986220561),(1010,2150158270771006118241827568320546),(1011,3383583),(1012,812120101089506725772176728081),(1013,3514655),(1014,11363865449525263376434),(1015,3350817),(1017,123708817055904),(1019,3252519),(1023,3481897),(1024,3547433),(1025,126035018231867610875183154),(1026,130568490055422470280331314),(1027,14610298719827390726178),(1028,589329584920792348176835461254),(1029,14905446625006743552034),(1030,15089914065743839068194),(1031,3219773),(1032,3252549),(1033,277330607474187983474303189008),(1034,9150670547930928717944),(1036,2531609),(1039,7674606730970861240456),(1040,93998262606108460088836164),(1042,3137847),(1045,3547447),(1048,129202415255684),(1049,1139548160316448965),(1050,8892393620598848618670),(1051,16980476115),(1052,9335174030110768922792),(1056,2150158270771006118244576951369762),(1058,138555109081185),(1059,3481929),(1060,3514697),(1061,887308094182588581),(1062,80273342496875),(1063,2271904730338006202848682145497134),(1064,14610298737421724516418),(1065,756685010740740136),(1066,1026900988382969956),(1067,900800198816596040),(1068,584377824689863841435209760933),(1069,1134987379439861884),(1070,1080944183911415920),(1071,3383639),(1074,3514711),(1076,963850593599782998),(1077,14430085321),(1078,3514721),(1079,819735405523927094),(1082,3416421),(1083,3481957),(1084,76473265998789106524913832),(1086,1035953266741813289),(1088,123708817088672),(1089,3481959),(1093,2271899778577775274351287710793772),(1094,1761301),(1097,1035908187637710950),(1098,15827450544176243048456),(1099,139104396026044),(1100,684627416702812184),(1101,74960817064825511073480744),(1102,1008886589873487968),(1103,810728206269186100),(1104,657604719426961424),(1105,139104395944136),(1106,1396180210076278806),(1109,1121525515468800072),(1110,16980476100),(1113,1108003719121903763),(1114,107598235332395619655786537),(1116,3416445),(1117,126034354072493372836585513),(1119,3137893),(1120,110511791440006),(1121,2924825),(1122,981897982155882520),(1128,1026930674324283433),(1132,8634089656273023344775),(1133,3434472669205577010996348624683278762053255172),(1146,1035937876733272169),(1151,900803498021822473),(1152,3434472669205577010996348624683282611283591174),(1164,72544293960492768682025108),(1169,1080990362527146057),(1170,1085493419378811016),(1181,76473413554704755757129876),(1186,13872496543862660726837),(1187,711649014467035166),(1198,299617156656059775173943246868),(1204,16980254925),(1205,1117012568181407864),(1206,6937351642940008283642415571984406),(1207,8560329705973257527462),(1220,1013428127148531847),(1230,1139548160786202828),(1243,139104328908948),(1254,124825059259460919809728537),(1255,1396163716932083743),(1266,1080983771162443888),(1269,84628054238688839737745430),(1271,2454463750953809558968432324689940),(1272,255046176938117856474140295190),(1273,8486403092793753395252),(1274,89767096033440752204529702),(1275,540425225560827177691266369660657860788228),(1276,31133418915280303409061913),(1277,123710025097376),(1278,8855464075059792781364),(1279,1026930674324349033),(1281,8412616117600708796470),(1283,1116972980930379896),(1285,1080990362527146085),(1330,103366958043230825345597513),(1331,108203214796074646000910374),(1332,108313439240333),(1334,2089320948503085798949074168365064),(1335,3383607),(1336,1080989261941514281),(1337,2393542229418190921537392270819348),(1338,138553766912117),(1339,837758051981418645),(1340,84931392682915844300881942),(1341,2393557092255444932944096265420817),(1342,8302039248048467902494),(1343,12617996333166656643094),(1344,2056340),(1345,16980476052),(1346,11437512784544503603222),(1347,11437373172956055117855),(1348,3383679),(1349,689133764974657566),(1350,15101198493),(1351,115462211281029),(1353,93091568025196665124397081),(1354,981885336094474395),(1355,16980566252),(1356,1134995625105686558),(1357,108203214782563847118823494),(1358,132506252288153),(1359,1116981226327769118),(1360,10268639272),(1361,88520954478622),(1362,132506252460233),(1363,16711999689),(1365,2548021),(1366,36572293687334791633207316),(1367,8707894651363880632489),(1369,12147032088),(1370,14094541001),(1371,999917328266420359),(1372,8412724170455587283040),(1373,15348087403687419478024),(1374,132506252288160),(1375,13208332683068834390054),(1376,896315842521899142),(1377,16980590773),(1378,132506252460239),(1379,1761428),(1380,107598678058756988312379428),(1381,119988322814686348131360772),(1382,1044947826982305928),(1383,3416373),(1384,139104395829436),(1385,10367592619970448998420),(1386,9076766473647195152519),(1387,13154623635),(1388,810736453881167924),(1389,16845930644),(1391,3383655),(1393,107900983300638041969311782),(1394,13909241365938074451976),(1395,8892402627796627202245),(1396,138003609215111),(1397,9335137996364538290345),(1398,703187724824897537175839735820),(1399,135254830145686),(1400,16712007911),(1401,2531625),(1402,1008928926440472731),(1404,1044961022799585444),(1405,125356406153333),(1407,579421832775745762476176982148),(1409,623994323983129723818510745796),(1410,11363716799950899028004),(1411,12618009843965539008582),(1412,9224371956382669463709),(1413,9335097462319832735940),(1414,11437512784544503603238),(1416,2150158270771006118234128973406212),(1417,2810167),(1418,89464348029142593159110694),(1419,565269),(1420,104465417109565),(1421,1085498367650955437),(1422,11474298200596664598550),(1423,623994626362167588914137268428),(1424,12654997889560707645462),(1425,623994626362167588914137006252),(1426,812119194395110487953636663321),(1427,1085498367650693201),(1428,84628054184646193696653329),(1429,70730683680981960566825122),(1430,84628054184646193696636945),(1431,11437512804885938495526),(1432,812120101089475198925517692953),(1433,108202698242201285109932073),(1435,11400484171913575432200),(1437,12138353934861957513224),(1438,756683907134595081),(1439,9335097462319832473764),(1440,11437260579115939127321),(1441,93998336402091954316001318),(1442,2109588490735310581555671108583432),(1443,217903744076384856869003640854),(1444,1139548704904274066),(1445,12618253041644019048518),(1446,84628054247701536751951879),(1447,9224227824150620070042),(1448,6715326459403781218327),(1449,10367592616121956859924),(1450,11437512780696078565398),(1451,1720341),(1452,1044961022799282309),(1453,103367511405016790554009622),(1454,84628054238689389224984581),(1455,89464237222577360865640456),(1456,10367606130769331109908),(1457,15369142405),(1458,14093426709),(1459,89464237222577360865640473),(1460,963862685744357416),(1461,1126035161940942995),(1462,7748434239113395355795),(1463,1139539361270186146),(1464,2941225),(1465,8080520668986331078804),(1466,1108009767241474203),(1467,113260906021007),(1468,13909376486572957155350),(1469,11474397264393022095380),(1470,15101190297),(1471,13171443669380897226788),(1472,14430011540),(1473,138555109081201),(1474,107598678076773038303895588),(1475,8412616116501197168692),(1476,1085498367650930864),(1477,89464679944432381115809817),(1478,131953475952692),(1479,12618036865012607475737),(1481,62870636662092569238446216),(1482,1080989263015518249),(1483,136355548995704),(1484,1121523316177813670),(1485,9076811512392852299974),(1486,1108009218089869510),(1488,118210789040275),(1489,135254360244374),(1490,9150553435095270719608),(1491,950361786426810514),(1493,103915996954748),(1494,1053946228331790493),(1495,1062975421308764229),(1496,6936754985170774499476),(1497,274853821881965740856030101538),(1498,15369691337),(1499,103367511454560235886788630),(1500,139104999022653),(1501,1085491220154278048),(1502,1013428127618302111),(1503,1085491219684516000),(1504,123709756727456),(1505,3189150858733221330172583010611119795462086660),(1506,1135024764445753439),(1507,71938096822548198350643345),(1508,9076843046387409543207),(1509,138548666638360),(1510,6936818032816711508116),(1512,1139548160853319868),(1513,8855401035659521876039),(1515,11363716799950899027988),(1516,8892402626148500578480),(1517,25942836127355921462632720756362311845709443399697),(1518,41211057931422660685249863994376003623),(1519,1013430327111630998),(1521,108203214782563847118823462),(1522,6936718953624775065733),(1524,9298185943824139755625),(1525,812120101642945084477399400456),(1526,9298239956233342033961),(1527,8855473062466562695209),(1528,13872496542763149099063),(1529,9150485846462082768921),(1530,8855464055267173736489),(1531,138550545686580),(1532,9076870068535266418886),(1533,846786653983331405525146026057),(1534,125908511432852),(1535,1080973869852729385),(1536,1130533264211607716),(1537,1139540463466348708),(1538,8486322015906839584791),(1539,16712007895),(1540,287228385538451353318900097044),(1541,14094073925),(1543,1130538760830238870),(1546,1139531116677685405),(1547,7932901679850289528979),(1548,118210990350469),(1549,136351589531702),(1550,11437512784544503349267),(1551,11437512784544503373843),(1552,3088681),(1553,1117018059497611305),(1554,11437512796089845473302),(1555,16980082875),(1556,887303695062114436),(1557,14094344349),(1558,14429888669),(1559,15436906723),(1561,132506251952273),(1562,135254830145734),(1563,9150589481488032718968),(1564,9150553444993023074424),(1565,93696104699460626541625351),(1566,9150553421901131186296),(1569,84628054328766330044620822),(1570,1044949476249747589),(1571,103365905481791),(1573,68916520251368112685056157),(1574,115461875736723),(1575,123709018464455),(1576,881448370804924729784841445381),(1577,1040453574143393993),(1578,188188649182078803550041849860),(1579,22972247214591635890520070),(1580,71937838568131166416920721),(1581,138554572144737),(1582,13134604256868827963428),(1583,108203214755541697383784486),(1584,1616826354777767958),(1585,93696104699460627078701094),(1587,103915996545052),(1588,103367511535625029246705686),(1589,2454463750953809558968432324689928),(1590,107598678076773038438522948),(1592,16980082867),(1593,1139514071965794452),(1594,139100368961684),(1595,8781695141208057897161),(1597,107602773289988398068310052),(1598,812120101089506725772310945817),(1599,108312969494662),(1600,84628054328766330044620820),(1602,89464347758918367367462917),(1603,8634103167071704154212),(1604,89464348029139843910148101),(1605,15680200863405396246536),(1606,10367538570177045381128),(1607,1085497268139327657),(1608,8043618174189278814354),(1609,495232841131190609049194577936),(1610,107600485893723258083909700),(1611,9076798001593970114583),(1612,93696104699460626340372505),(1613,72845418376549429549342860),(1614,7564011834922329342097),(1615,74357830281905344559374511),(1616,981902380337037398),(1617,74961592138865116760277112),(1618,968389382095954055),(1620,72845455265533977341075596),(1621,10921224649951181832200),(1622,74961333834901890245099640),(1624,17281931556834972879116832989650231304),(1625,74357719596934553157623974),(1626,2056388),(1627,1139547610292052116),(1628,16980336828),(1629,7895918079571503816727),(1630,107599010100150317097787465),(1631,1117002665260949529),(1632,1067478469435760772),(1634,28317776302989068642130713059196548773031746617348),(1635,589329584920792349826102902918),(1636,1013431975842226336),(1637,1013423729102028959),(1638,138549740314664),(1639,1035950524204638342),(1640,139105000104165),(1641,139104932987028),(1642,138549740380200),(1643,8855464068462723014696),(1644,63778253305456582278062212),(1645,74357424376962982666748038),(1648,8855193826645483528232),(1649,1062977070912282788),(1650,124825944730198607066185750),(1651,84628054130599149541924872),(1652,1085498367919128657),(1653,103366958029716727928528918),(1654,136905171460325),(1655,255925562459833196645845100537817212301548029609189380),(1656,19608344260406572436277187413438677014),(1657,103669742931986839857840166),(1659,14094098579),(1660,15369650377),(1661,124523196739434889154707464),(1662,8892393620598513279152),(1663,107598678099293235598630948),(1664,123709957988553),(1665,123709488226505),(1666,1085491220154228896),(1669,1108003719927685270),(1670,3088695),(1671,9224480049372071608498),(1672,1720453),(1673,881476782037479244316034220068),(1674,15101313177),(1676,84628054238689389493559318),(1681,9335137999112780685444),(1683,13490167941),(1685,1013431975841890449),(1686,1085491220153893009),(1687,2924853),(1688,74357719601440902302261449),(1689,68009715161149554038136982),(1695,1040449725517054102),(1698,16980476061),(1699,16980590749),(1703,125908175888532),(1705,9335137996365948010660),(1706,93696104730988573517668377),(1707,15348159470078624301064),(1710,14094147737),(1712,16980590653),(1714,136905708413159),(1715,16712081639),(1717,16711999717),(1720,14429692057),(1721,93091900318791571029073940),(1722,11437512780696078508057),(1723,8892375592454497796232),(1726,113643491687329513744179241),(1727,15369576596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2686759,get4 s2686759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2686759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146e3b1851b1009 0x12bc42888110849 0x1d8c28d8c548ec7 0x11ac25782c105de) (w 0x3cc43d85e30bbe 0x12b41b280050e62 0x12414486190cfe 0x97c31486070516)) (q (w 0x11ae00185d50e8a 0xa2a28dc23f06a5 0x1bca3b1c26100de 0xdba193c6a3064e) (w 0x12e43bf47cf84be 0x29bc42f8612900b 0x258635a8b26905b 0x178a4b2c50b0ba1))) (q (q (w 0x25c639883531a5e 0x25d61d183a506d5 0xb941718b2f0c09 0x1ce43a18a4e85c7) (w 0x180e21f860285cb 0x275451886191345 0x25f62ea860292f3 0x29824c0c14702f5)) (q (w 0x28ba4c2c7930f1a 0x2904643498b8f2a 0x1a8c1ed877e931f 0x264e023826687b7) (w 0x14fa4f3c13b0a79 0xdba535c743087e 0x2a463a38abf02ea 0xdba554cac10a55)))) (q (q (q (w 0x912558c14b0676 0x20b44534245857a 0x2b762af81470542 0x2b862c785891295) (w 0x28623cfc79f14c1 0x27fe4ff8a430c7a 0x274a3cfc79b0f3d 0x28aa57bc7390e76)) (q (w 0x2bf657b89e10e8e 0x28ea580c793146d 0x644504b0f8f1a 0x2c9e4748015001e) (w 0x17324fdc9fb0b95 0x21d438b4b2f8a06 0x194034854a966b 0x1d3c22a8b9c9673))) (q (q (w 0xfa40a783689723 0x182e217860a973f 0x164e0a085930a79 0x3a225c83f0895) (w 0x1dda41fc50509f6 0x14ba5d4c99d0d52 0xc5e14bcf8e3e 0x1f8e00187e29787)) (q (w 0x2eca5eac00317b5 0xc4804bb38006 0x96e001825a9203 0x1a3d1c0030f45) (w 0xc3d340078006 0x1ec600187b08f4f 0x1eba3d4c0030f51 0xc40547af8006))))) (q (q (q (q (w 0x2036001880c9017 0x1eb2403c003100d 0xc3db47ad8006 0xa9600182a48f6f) (w 0x1f924fbc00313ed 0xc40947e58006 0x2f6e0018c569027 0xeb208dc0030235)) (q (w 0xc56543ad8006 0x2f860018cc49597 0x21025f3c00319dd 0xc46d48418006) (w 0x236e60389a08007 0x1222606c74913b1 0x1fe41344c11885e 0x18944ec47f98f5e))) (q (q (w 0x8dc4d04c1393ae 0x1e8c3e14c319442 0x2272042c0850f87 0x28d400c800f002a) (w 0x1a8428086e8987f 0x31263d884929883 0x181262ac20d0815 0x20ac56f836f0e16)) (q (w 0x153262bc8b1114e 0x3196293875302c6 0x14e2637c23706a5 0x7c448b4c798ab6) (w 0x1cd44ae4c8383da 0xb6c16c81c2990f 0x2cae1138b2a994f 0x152a083c107174d)))) (q (q (q (w 0x186a5d3c6db08ca 0x9d63a7827508c2 0x32be21781270a61 0x10bc29880310909) (w 0x3316098852e9987 0xdb266ec78f14b9 0x337e1998747028e 0x1cfc2cc81410a79)) (q (w 0x295419589aa99df 0x1a1428486e899eb 0x1a243bc4d078d06 0x190c67a4d098d06) (w 0x1742314cf58c92 0x346e3c68a5c9a2f 0x185268ec237051d 0x1a1c342861700d2))) (q (q (w 0x29646848d1a80d3 0x347e149827e9a37 0x34863ad8c210519 0x2d02692c25f1619) (w 0xe3c4254b4184be 0xab432f85f50bee 0x2eba694c6870d06 0xa3c23c8baf845a)) (q (w 0x22c445788011092 0x1a0c3958d359afa 0x1a0c69a4d378d0e 0x2eac3bc4d358d0e) (w 0x34d44e2872714ba 0x1a0c15986891a6e 0x27141e987789a6b 0x1a24393872b14ba)))))) (q (q (q (q (q (w 0x7b40be4d378d06 0x34a42018d1a9a73 0x176428f82149a53 0x1e3c52a42158e96) (w 0x1dda694ca411a52 0x30fa69dc6890d06 0x34ec52e4d3d8f2e 0x2b72694cd291a77)) (q (w 0x1e4c52a4add84be 0x1e343bb8a5c9a83 0x27126a1c6830d12 0x30fa6a4c23706fe) (w 0xedc4054d4b8f2a 0x177c0288283058e 0x2b3c43a8adf069e 0x8dc14487fd0ff6))) (q (q (w 0x97c1998a5d0e62 0xe3c4ee8d09138a 0x19ec18283870806 0x26ac69486290baa) (w 0xf8c16382ee80a3 0x1cf41998d25069e 0x1fec56f8a6f159e 0x8dc3fe88750bbe)) (q (w 0x2962141c6290baa 0x177a028cd4300a2 0x2eac684467b96fe 0x27aa5bfc2b314ba) (w 0xa0c1444bab8fb2 0x34ee3c78d3a9a53 0x146028832b14aa 0x142c0b1860b1061)))) (q (q (q (w 0x1954032832f04fe 0x1d3c63b861f0cba 0x328451a86ed08aa 0x159c2af8565142e) (w 0x126c1598685055a 0x20c634384a50942 0x292a148c3870521 0x10e251ac051154e)) (q (w 0xd641a3852d0016 0x1c941c3838f0c9a 0x1574650851f0eba 0x29643a48a35142e) (w 0x126c15b86891062 0x292c34384a50942 0x342466e42b780a2 0x194c344ca550806))) (q (q (w 0x1742418c0511496 0x1a41484a358432 0x1a1c34288310c2e 0xa460288a4b0e92) (w 0x9fc19480d902dd 0x5be1ff84a10566 0x5bc030806503c5 0x5be2c18955040e)) (q (w 0xa4452c8d071a81 0x12941488a591a96 0x20b2418c49b0942 0xca44744c77828e) (w 0x31f423b89ab00fa 0xa4452c8cf5056e 0x128424d8d4a99bb 0x341e1488a59094a))))) (q (q (q (q (w 0x20ac41687a502dd 0x51c3ad88b1114e 0x1d443a789dd144e 0x1a1c2d8861504ae) (w 0x292c39a8d37056e 0x33d434283ff00a2 0x341c1488a59142e 0x126c25084a5118a)) (q (w 0x35360a3853a82df 0x95c4048461144e 0x26ac2e78b8b0b06 0x13c447483290432) (w 0x337427186e914aa 0x22bc400885f1092 0xc143ad88b1114e 0xadc34386830942))) (q (q (w 0x14452587351a6e 0x296450b8cf50d0a 0x202621d8d070522 0x9cc4d580811a41) (w 0x27743a8861704ae 0x285c67a816f1012 0xadc34383051062 0x14452587351a6e)) (q (w 0x23141488a590d0a 0x5be24d84a1094a 0x11d2139c7b10895 0x19e4040828f175e) (w 0x13c447483291356 0x1a1c341830514aa 0x285c66e88b11002 0x34dc3ad88af1092)))) (q (q (q (w 0x5bc31082b70e6a 0x1294462829114b2 0x289a225c49b0942 0x145428f858318f2) (w 0x2c9420f85290b8e 0xcac32589ab131e 0x285c66e84e30896 0x22bc42488a710be)) (q (w 0x292c39a8d370eb6 0x5bc31082b700a2 0x1294462829114b2 0x3502225c49b0942) (w 0x10ec22588098caa 0x144525829114b2 0x95c3d2444b82de 0x1d3c2d1861f12aa))) (q (q (w 0x292a418c6870d0a 0xa4452c80511012 0x16cc10385d091d3 0x255629984a50942) (w 0x8640be807d164d 0x1294250849b03ca 0x289c4aa85ce944f 0x1d6c45887db028e)) (q (w 0x34d24aac7351a6e 0xca44d586790102 0x255427186e70a26 0x1cd4250849b060a) (w 0xa4452c8621056e 0x1b9e4ee88e9142e 0x20c430f8b391a3d 0x112c3738ca10e9e))))))) (q (q (q (q (q (q (w 0x22c441586870566 0x1cd469b89dd0eb6 0xadc34280511496 0xa4452c816f0c42) (w 0x126c25084a5118a 0x12941488a591a96 0x2d2a225c49b0942 0x1d4430f837d0876)) (q (w 0x2044048a168dcf 0x1d6c4588801051a 0xc1412b82931356 0x292c39a8d37056e) (w 0x18841488a5900a2 0x23fc6a4828e8527 0xcb43258655131e 0x292c18289ab0d12))) (q (q (w 0x126c25084a500a2 0x1a26225816f0c42 0x295450b84f119b9 0xca4195865d164e) (w 0x1d6c45788490d12 0x296439a8d37056e 0x187c21d86210522 0x1294462816f0526)) (q (w 0x1a1c342849b0942 0x144525844b0ea2 0x5bc310875b1842 0x296415b8d370e6a) (w 0x128425288c50522 0xd421c40518936 0x17dc42585f482df 0x1a1c34182ad0523)))) (q (q (q (w 0xab60a5853c8527 0x144201839b1a35 0xf407e841880a3 0xade61286d081fb) (w 0x217c458882b028e 0x147c688444b914e 0xb0c16385de8937 0x8dc3988d288943)) (q (w 0x96a252c62904be 0x1d72278c335066e 0x1f0c04146898e9a 0xdae62f836a8107) (w 0x2f8a3e1c081051d 0x9fa404cb1516e2 0x1a63a4861700d2 0x205c56f82c51496))) (q (q (w 0x290408a8237069a 0xa4c4d5890f1266 0xe641cd83d9138a 0x295434382b316fe) (w 0x1a0c34280510dd6 0x34241d9868913ba 0x1a14034483194ba 0x1862034c6870566)) (q (w 0x19ec369887315be 0x8dc34685d519fe 0x97c31782931482 0x26ac39780691496) (w 0x27741c78399138a 0x1443758a551062 0x14634486830d0a 0xd32034c85f14d5))))) (q (q (q (q (w 0x10e42944293845a 0x1a0e116828e8567 0x1ee2342caab069d 0x1cc41a746878aba) (w 0xa0c5af4689846e 0x27144ee873104be 0x1822418c38f070e 0x51c21f836f02ea)) (q (w 0x24ce031846491d3 0x1a1611b87310d09 0x19b44d588311155 0x197c52086531496) (w 0x22ac040805114aa 0x14452a866d1356 0x1441cd890e80a3 0x2b2c40340519a76))) (q (q (w 0x22ae01d82509063 0xd3a487c5891a99 0x1eb44444955866a 0x222612d86068f5b) (w 0x2db2279c7c109e5 0xd16291834502be 0x88613084470441 0x1ea2130c08108f1)) (q (w 0xd4a3e0c80704ba 0x5143d849ab94fe 0x1edc3fa49c58276 0x4b45b149dd84d2) (w 0x1446a18a58942f 0x289e28786ee80a3 0xa2a381c7030c09 0x3ce11b85d501e6)))) (q (q (q (w 0x5ea12ac2550539 0x9aa520c06f028a 0x292e145828f05c2 0xa2a52ac07b051d) (w 0x1c4430d4a5980a6 0x7ec108894c94bb 0xa2c122828c94d7 0xf0c152882e848b)) (q (w 0xb3c17c837c854b 0x1443bd840b0e22 0x19542848482905f 0x2c9e27f89e4964b) (w 0x216a59cc3391015 0x17ac403408d811a 0x31cc3458c948bd7 0x846424b4b8efe))) (q (q (w 0x2dc63fa8a4a96db 0x2dfe1bf838d11f9 0xd32183c307100d 0x187a5d7c22f057e) (w 0x31c44174be38d82 0xccc11782429843 0xafc1444243846e 0x24821e1c3670786)) (q (w 0xc244034c2587b2 0xc2c1834c5f861a 0xb84041828a860f 0x16c3d48807060e) (w 0x25561db89548107 0x16c12d80830511 0x20e17680c280b7 0x225c1d982931805)))))) (q (q (q (q (q (w 0x12452c40c38d36 0x13c022828a8527 0x17ba022c2930a7e 0xd3201bc5fb006e) (w 0x1822149c22f0776 0x1c642fa42ed84be 0x296632585f48bdf 0x94260ec14b1839)) (q (w 0x175c52c4c718d52 0xae602882b894b3 0x2c8a1f7c05107dd 0x1441e64b2380a2) (w 0x2c0e0288b02879b 0x2eb21e2c0510789 0x14458f4bad80a2 0x2dbe0288b6e963f))) (q (q (w 0x3a1e5c0510795 0x144167400f80a2 0xc8e0288322859f 0x6200ac0510029) (w 0x1440c8401980a2 0x47e028811e8323 0x2bfa192c0510649 0x14418f4aff80a2)) (q (w 0x236602888d8863f 0x3d241fc051107d 0x14459540f580a2 0x241c10388f280a3) (w 0x3c44f4b2b9546 0x31e61ec893a98e7 0x3216007801910dd 0x3c64ac01910b5)))) (q (q (q (w 0x337627f84f511b2 0x3c00c80151125 0xeae19983aa99eb 0x29ac4958207122d) (w 0x6400a8c7294d7 0x3c00c885298e7 0x341e2ea85de99ff 0x55c06881dd03c5)) (q (w 0x3c00a8c9481a3 0x32562ea85e283bb 0xae22f3c68d0bcd 0x27aa190c3170642) (w 0x81c4a14d098282 0x5040f389ee9a37 0xae2690c7391a3f 0x1dfa694c3f907ee))) (q (q (w 0x19bc3784d3585a2 0x5467f4d378a12 0x321600a8c8499ff 0x9a269dc3ed0571) (w 0x346c4ea426985ce 0x19bc3838d369a37 0xfc469d4d418656 0x167c2d28c729a77)) (q (w 0x352634d85ee9a87 0x1b2a6a5ccd10cc6 0xc942054d4d89ee 0x5940af8a069aa3) (w 0x356e1238b3e9ab3 0x54e0a98157140d 0x25aa0abc6c10c2d 0x1b426afc4fb0a0a))))) (q (q (q (q (w 0x51c0bc46d199e6 0x358e2d2896a99e7 0x25aa6b4c5a51775 0x35b63bf87650d42) (w 0x17f26b7c6c30ddd 0x198c2fb4d798d62 0x1aa415c4d7b8d36 0x174424885c69b03)) (q (w 0x1ddc24a8499096e 0x14345c94491933a 0x25ac3618d369b07 0x1d9435083210572) (w 0x26443bd877f0ece 0x2bae337850915d6 0x293a6c2c19512d5 0xa640764d878b62))) (q (q (w 0x20ac45242998536 0x1e3c51b429b90ce 0x55a6c5ca3b1b13 0x1d9c028c2b900a2) (w 0x1c40bd4d8d8e32 0x10fc1ef4d8f828a 0x13d427f896a87bf 0x364e2208c489b23)) (q (w 0x5e26cac7130bf1 0x59442d4d979032 0x1bd467d4d9982be 0x337a67dc6b7087e) (w 0x1eb434b4d9b9056 0x1eb65cc8a308d2f 0x17421fcc3f906f9 0x1e1c6cd4d9d8a06)))) (q (q (q (w 0x367e28086f29b37 0x36863a1874713b1 0x31220cac1950379 0x3b2223c447088a) (w 0x36140ef4c49819a 0x368e231861e9b0b 0x1dda6d2c313059d 0x17be353842b0bde)) (q (w 0xa9258cc3e11631 0x13bc23b42a58586 0x6360c681cc9b4f 0x7361128d7b1319) (w 0x90a6bdcadf08d5 0x2c8429e4243846a 0x90c1e1834e9643 0x20043de8d2507c6))) (q (q (w 0x1fa21e1c3331056 0x30943bd47e989de 0x35ea6d4c7110e9a 0x177c43d88731002) (w 0x21ce19985d5046e 0x2cb26bdc1f71651 0x1fdc62f41f783ee 0x2402596ca4b051e)) (q (w 0xe1c4d949018526 0x1c5a6d6c38f1b57 0x1d7238bc34d0622 0x1d0c3014daf8cca) (w 0x36c635f85b08c07 0xc526d9c24306a5 0x20640bd4315812e 0x36de35183ee9b6b)))))))) (q (q (q (q (q (q (q (w 0x17dc1eb83d31095 0x1a6c5e88db98bea 0x1c4c38889091222 0x36f6103893e9b77) (w 0xc946dfc6bf0de1 0x1d943b3896b102a 0x10ac425876f1322 0x175c34d85f50bee)) (q (w 0x31c42fc476f8c9e 0x93c2fc484b8bea 0x19430d4c718862 0x3d427b86f29b83) (w 0x17d43b283250856 0x18fc51740f58bee 0x2e5466b4dc39346 0x335e5ff899e972b))) (q (q (w 0x2f44064871901e9 0x18fc4cb40f58d36 0x2945ea4dc5937e 0x167c54a4bd5836e) (w 0x3d254ac1e303b6 0x2d0c1b740f58cc2 0x28ba5a1c6fb0dee 0x28dc5078dc781ea)) (q (w 0x372e1f78d509b93 0x215a6e6c1e50815 0x373e00c800f002a 0x346a6d2cda50815) (w 0x311a6e8c1470282 0x1b0469b4c4783ca 0x280c4ea89d91ba7 0x375e40c834c9bab)))) (q (q (q (w 0x3766521862b1479 0xc926edc2df1201 0x11446d840c98192 0x2c2e2158b0a9b63) (w 0x1bca6eec4f71b7d 0x129c15c4ddf8d42 0x1d9c12486c10d7e 0x1a8435187190eca)) (q (w 0x378e35182b89bc3 0x1c643b38c9f0efe 0x195450d4de58ef6 0xc745c94de78ca6) (w 0x2e4e35f8d30863b 0x21dc683c6291a0d 0xa4416685f69a63 0xcdc19a88889bd3))) (q (q (w 0x37ae12b85b09113 0x2862671c64b19c5 0x16942e34ded954e 0x1d9c6c04def89ea) (w 0x37c63e981f69b03 0xa426f9c6a70eed 0x14f26fac7770e32 0x1bc0be4b139626)) (q (w 0x172c4408d429bef 0x37ee25b899c9bf3 0xf343bd8d810efd 0x2fee3a18bfa9b03) (w 0xfe26fdcdfb0eed 0x34d459f43f984f2 0xb442fd4b3f8d52 0x37f620f884a9a6b))))) (q (q (q (q (w 0xd3a6ffc9cd0fa1 0x1d441fc4e01845e 0x69e2b881a687f3 0x35406783011b45) (w 0x30a601c8c289b47 0x22d26d8c6551b61 0x1d1c55848b58c52 0x2fc63958bf09563)) (q (w 0x2ef260ec7471839 0x8ac0e64e0383fa 0x2f5e3958bd6839b 0x2e4a64fc751193d) (w 0xb041d64b938caa 0x11c63948470875b 0x146a2c9c5170b25 0x1d0c4be451b8e62))) (q (q (w 0x38162af898092fb 0x34926bec72b1af9 0x10441394d258e8a 0xbb63a282ec84e7) (w 0x179a487c559121d 0x194c6f045e78e5a 0x112e3a3844a9bc3 0x111a068c01101a1)) (q (w 0x1d145a144478822 0x368e17d8da29687 0xb8a678c74319e1 0x18a440442e384c6) (w 0x348608a8d209013 0x2c82439c62910e5 0x8dc2354b218e8e 0x23a63a188e888d7)))) (q (q (q (w 0x25f25f3c55d17cd 0x1cc4141497d8c4e 0x34624f80d08507 0x3482171c74505c5) (w 0x1cd44a24d218abe 0x21ce39888729c0f 0x1d724c0c0811301 0x18d45264e098e22)) (q (w 0x1d9c6f14e0b8c8e 0xf346f1c77b0efe 0x13dc36186f0879b 0x2b443b28c849c1b) (w 0x34c440d4ad18ef6 0x383e1f08d249a63 0x3492708c7650921 0x1ffc2354e139556))) (q (q (w 0x14d41764e1595be 0x97c411887f06de 0xda429a86069c2f 0x14d63a1882310fe) (w 0x3866388871d06f9 0x26ba6b1c59f1ac5 0x5d43034c819902 0x1efe3df87d09c37)) (q (w 0x2d1a70ec23506a5 0x51c3a386d10e16 0x97c63082c48da3 0x318635a8618858b) (w 0x16640a78b13173d 0x358c2e64b138e8e 0x220c1b54e1f83fa 0xdae43388631056)))))) (q (q (q (q (q (w 0xc52710c4fb12d5 0x23444cf43158a1a 0x269431289a69c47 0x18cc518487d90fa) (w 0x18f44d24e259346 0x335a468c8d11c46 0x26925ffcbff19c2 0x172a66bc63d0c92)) (q (w 0x21646714ce18b3e 0x18944e048598bae 0x2ae45184e23937e 0x2424312890a9573) (w 0xf2c61382b89c4f 0x25fc31289828797 0x18f43128a12984f 0x28443188a3c9c53))) (q (q (w 0x282c6ec4e299c52 0x376638c877a9417 0x38ae4e3862b1381 0x38b650c862b1425) (w 0x1c5a717c75d1225 0x1c5e11b8acf10ea 0xd4a53cca7902f1 0x38c619b813b1b2e)) (q (w 0x38ce28c813b14f1 0x297a59acacf1669 0x1d944ce4e358eba 0x38e6290896a9c6f) (w 0x2aea1d0c1210741 0x15740408abb8e2e 0x38ee1c389d713a2 0x27ec4b48e371909)))) (q (q (q (w 0x7941c389d50ba2 0x1b043784e3b9c76 0x228c21985bc9c7b 0x1a6c2fa8de90dd6) (w 0x16f62eb876f0c96 0x1f44567885f1355 0xec29849ab8fa6 0x25926f4c43716b2)) (q (w 0x1ec0a088ed153e 0x32040bf81791436 0x172a640ca39135e 0x2a7c4ac88811ac6) (w 0x8644b24e3f9472 0x5dc03d88ed1c83 0x157450d8e3f0282 0x390e51c89af1902))) (q (q (w 0x39165228c230e2d 0x391e2058319059d 0x17440f6850b11d9 0x39260f28a391c7e) (w 0x21dc23c86d708e5 0xd4c3d3881b0846 0x292c09d83350fea 0x29040bd828f165a)) (q (w 0x8dc3e987fd1086 0x295c5228e450e62 0x4ee3238081140a 0x37945c986a1094d) (w 0x1dfc6ec87510caa 0x2dba36bc77b0eca 0x376c5b74a4b8196 0xf3418d840a965b))))) (q (q (q (q (w 0x32ac70c4ddb87b2 0x392e198837c9957 0x2cd2726c2790571 0x4b40e14e4f8c7e) (w 0x193c57c4e518152 0x133c0764e538bae 0x17ea076c0cd03c6 0x14aa72ac6a70866)) (q (w 0x2dac6888e578266 0x386272cc7650a42 0x102c3bd82cf04f2 0xb3c1138e18859f) (w 0x37e46d142cf8ef6 0x2dbc1fc8721152a 0x25041f982cf07b2 0x1d4429981350282))) (q (q (w 0x1ec46742cf92c6 0x1dea54ac141127e 0x2ad44b54de19bc2 0x187a6fcc71b0eca) (w 0xe456d4e5b899a 0x12342908d909cbb 0x364621780951a22 0x397e2eb824b16b1)) (q (w 0x39861da83bb1015 0x398e1a6823b0005 0x8fc28d84231591 0x399625a84389593) (w 0x2ad2733c0250bc5 0x376a41bc6a1106e 0xd426dbcd451b6e 0x14643fc4e69866a)))) (q (q (q (w 0x148c6a381329cd7 0x10b467c85310e36 0x39be090889e9cdb 0x39aa738c121140d) (w 0x2734416853d07ce 0xd94002874710be 0x38840774e6b828e 0xfbc3b282db0d5a)) (q (w 0x2644723877f0ef6 0x31be3988c6e9c43 0x14f437c85191b65 0xd94002858907c6) (w 0xccc3a3836f04ba 0x29bc42f8cdf1b67 0x51c3e987d1159e 0x33fa739c55914ae))) (q (q (w 0x33842e889fb12d2 0x37f273ac93f040e 0x118c32384750012 0x38d430b843b09ae) (w 0x175c3268d671732 0x11d62348749145e 0x23125cccaa7141d 0x2cac6658ce11102)) (q (w 0x23126fec5b511e6 0x33844fd85d112d2 0x38d62da88f31656 0x16cc26d84d50c3d) (w 0x39de38887190eca 0x34b25f9c55f17e5 0x83c6964e79840a 0x39f627183ce9cf7))))))) (q (q (q (q (q (q (w 0x129c00a8019082d 0x14ba73fc4370866 0x3c08f80190836 0xf32740c4a7002a) (w 0x364a741c22704f2 0x108623c84770842 0x391a23cc7a716e1 0x70c6538a691a76)) (q (w 0x5146fb4b7187b2 0x1dec5b88ada9b27 0x2dc61ec82111a8a 0x14aa6fbc5211611) (w 0x1fe41d58e858a2a 0x157c1b280050502 0xccc0a3873f06de 0x22c44158cdf07ce))) (q (q (w 0x39ac029890e8757 0x16240a3885f105a 0x39ac029853a9d0f 0x39ae42f8147105a) (w 0x29c450c863b1421 0x3a266f08d4494e3 0x329c1f78e4714d1 0x25ec4a68a6b0386)) (q (w 0x3a22534c92b07b2 0x1f440be4e8987b2 0x2d460a38b509d17 0x1c6430f82950c29) (w 0x145c29e42958e22 0x27da747c5911d1b 0xab20a6c7a9029a 0x96458642ad8a32)))) (q (q (q (w 0x49c44e4e9187ce 0x31c0724e93823a 0x12d426880149d2b 0x30ee0a88c3a9d2f) (w 0x106c74cc4170a51 0x540078019094e 0x27ec45185031d37 0xae274ecabd0ba2)) (q (w 0x2e143444e9f87f2 0x1ddc517868b046e 0x2d9445d4b8599a2 0x42c2984b658e2e) (w 0x22ec58b834c9d43 0x1d9c3518dca962f 0x1eba6e5c77b0efe 0xd32751c1110232))) (q (q (w 0x3a8c7304af395e6 0x1c743b38e9e9d47 0x3a7e3bf877b0d52 0x37b2752c3330d11) (w 0x2b3c6374ded9ace 0x2a1c0d18823035a 0x15ac0d6c14f0666 0x29141c289e107d2)) (q (w 0x264439f83b301ea 0x7fc4ac8209126e 0x1a1454342099226 0xd24140876f148a) (w 0x27841f489e10666 0x8241c289590d0b 0x8262b5891303fe 0x24dc0c28125037d))))) (q (q (q (q (w 0xfa40a781ad0346 0xecc4f083330e7e 0x6b66e58958830b 0x26441c283b3030a) (w 0x105c13d85b0830b 0x14ac294811d08f6 0x3104378896b0a42 0x2dbc19286c11c1a)) (q (w 0x1a144ac8dcb0792 0x8241c28caf030a 0x15ac140876f148a 0x264452f8a1b1bce) (w 0x15643cb8ded1226 0x16dc2df85550aae 0x148429542098692 0x1a6c43c80f488f7))) (q (q (w 0x385c3c285348d0b 0x18a42ea8689159e 0x1a123b7c25f0666 0x21ca342c6611322) (w 0x84c34588ed00ea 0x18a414581850efe 0xecc141825f046e 0x29141c289e10ede)) (q (w 0x16fc2b582810d0a 0x156448983490b6e 0x155c52785551436 0x297a0c2c20905ca) (w 0x155c0c285b78f2e 0x16fe3cb89ac830b 0x1e5c43cc39b1221 0xbba6f6c559030a)))) (q (q (q (w 0x35843b742ef95be 0xe6c4858dbb11fa 0x1d743a687330e22 0x1b34335856b0502) (w 0x8242ab85591bda 0xe6c4814209830a 0x15542ac81850412 0x244c1c689c8830b)) (q (w 0x8260c285570ab2 0x24422abc797138d 0xe3c47d4d618f2e 0x15640c282090736) (w 0x82608c851a830b 0x1cc440486cf0cf5 0x14a233dc5d5046e 0x1e542db46cf8a42))) (q (q (w 0x97c3df81788b6f 0x11aa404c1470666 0x1ffc4418c6f0232 0xccc4118827159e) (w 0x14f40858e849bdb 0x3a1626786ee9c2f 0x3a9e0bc881917ad 0x1f444328e1702f1)) (q (w 0x7bc66f89cd1052 0x2d5c6044e17829e 0x219429e86f90a2a 0x3aa60a78a871052) (w 0x286c755c6851489 0x37b449b4ead9bda 0x14543428d5d148a 0x34943dc8b131436)))))) (q (q (q (q (q (w 0xfa41a489af04be 0x385c4898397029e 0x16dc0c2895907d2 0x357652785890e7e) (w 0x2b3c42f8c6906a1 0x4540bc87d30fa2 0x31a6199814703e6 0xd243dc8ead06dd)) (q (w 0x3ab64d7825f0666 0x78c0ed85710349 0x14ac08e8417019e 0x16aa757c5291a22) (w 0x41c0ef81db09ba 0x3ab409a8eaf0a42 0x31a448981ff072e 0xf245b7893707de))) (q (q (w 0x14cc1d983d907ae 0x16244c8873f0b6a 0x13ac04180e08b57 0x1f943e480730142) (w 0x111428b8e6117c2 0x14ec29e83e704ca 0x217c4e6882d0f96 0x5e43e887d714de)) (q (w 0x4541dd83b51c66 0x80c49b88ed18d2 0x295c50281e503f6 0x51c0e283330b12) (w 0x26441cb89131b96 0x3861a4839e8107 0x7fc6e5444586ca 0x16ac041844509d7)))) (q (q (q (w 0x1cfc2db81851aba 0xd42041ca4f1322 0x217c29e8a7f0df2 0x11163e987d1159e) (w 0x16ae0a0811513d6 0x24dc1c287c99226 0x25642c483b307b2 0x286c6378eaa8fcb)) (q (w 0x2b3c42f8b8f14fe 0x4544f587d30fa2 0x244c0a08349135e 0x114c40a84e09abb) (w 0x105c66086c301a6 0x1d942948d1112d6 0xf343bd88970e36 0x264410e8d450742))) (q (q (w 0x24dc1c28d5c81a7 0x25643f2838301a6 0x1cfc2da85330b5a 0x5e23f2ca4f0b12) (w 0x1ac6c14445888a 0x1f4c0fb817f11da 0x1a1452286290e2e 0x29926aec9af0692)) (q (w 0x2b3c42f89010df2 0x2040bf87d30fa2 0x23b2532c1f3022a 0x80c31487171be2) (w 0x286c3428d5d148a 0x7cc222814514ca 0x28141a48913022a 0xf6449b83b314ae))))) (q (q (q (q (w 0x2dbc16f83c9064a 0xe141c189af1322 0x42c38b8df0828b 0x1c6c522852b0c52) (w 0x304476877b112e 0x244c0a28383135e 0x27843f283f3070a 0x16dc0c28a4f0106)) (q (w 0x3aa2041c5890e7e 0x5161d9858907d2 0x514342c38513c1 0x162439f89590f92) (w 0x5161ec89370766 0xe0c4898c6913c1 0x1f640fb47e5872e 0xd3462c881d11da))) (q (q (w 0x29144f0823704f2 0x244c2de8c69022a 0x1f944d786c10692 0x20542908eae94cb) (w 0x195465786f102a6 0x21620a9c6c11322 0x108242cc69b0c96 0x170c211843d0af2)) (q (w 0x1fc27787e908ee 0x41c0ed44218c82 0x95c1b781351d5e 0x7d42104d5d8606) (w 0xab46ae80cb11da 0x29bc42f884710da 0x1a2440b881b103a 0x54c50d8859148a)))) (q (q (q (w 0x7fc1c289e10666 0xfbc3f289af14ca 0x24dc19286c1028a 0xf641eb83c916de) (w 0x281439f83490766 0x5162c4899114ae 0x54e2c483e91c2d 0x244c0a9838313c1)) (q (w 0x54e39f839712b2 0x342439882371355 0x16f40a08115148a 0x7d64d783491226) (w 0x1e9c3db81190525 0x1e2c1788699111e 0x14f4265804d0e0a 0x219446381cb0a76))) (q (q (w 0x61c0c48acf0fd6 0x68c41188291056 0xccc1f4814f150e 0x26bc0fa86850997) (w 0x34c49b81eb02a6 0x16d429985ad12b2 0x295c502873f0d9a 0x34e0a285ff0b12)) (q (w 0x20b400083e713b9 0x5e43e88e87139a 0x4540f983bb076a 0x17fc2c48a570fca) (w 0xe0c4f081470502 0x372a000c3971226 0x39cc0bc415383f6 0x1b5c50d41f5828e))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c42388710842 0x30447681f70fae 0x38cc0fa89e107e6 0x16f408a81f3148a) (w 0x295c50283491226 0x26bc4c88153126e 0x54c49b800109d6 0x1624041814501a6)) (q (w 0x1cfc2db81851322 0x2eac41440018f2a 0x34e0a78cdf0107 0x51608a81f31011) (w 0xfa40a78b1d150d 0x16240f584ca83eb 0x14543848d128997 0x76c57a81e289d7))) (q (q (w 0x1f4a076c0cb01da 0x42c4f745ad8e2e 0x9ce04082728b7b 0x37641e5871117c5) (w 0x1a161e98ac307b6 0x229c415885f12d9 0x1f9639c875b1162 0x1d6a404c7290c7e)) (q (w 0x35ea436cb4318ae 0x1f450d488f828e 0x1ae43e3496d91da 0x1e2c3d381cb0d76) (w 0x1bc03d87eb118e 0x20ac382851900ee 0x2d04589858d1052 0x1ae60a083e904be)))) (q (q (q (w 0x26bc4ac8a051836 0x1b041e547c79226 0x379c28686f1064e 0x23b4040832d1436) (w 0x27343e88d7b02fa 0x7ac2c5899107d2 0x306c0a083dd126e 0xe3448987c7149e)) (q (w 0x25640f5858b135e 0x2b0a0f5c3dd126e 0x7aa2c5c3d31ada 0x61439f85b70716) (w 0x7ae00087951392 0x1ac101832d1891 0x20546bd817d11da 0x1ee44168a1b0fa2))) (q (q (w 0x1f1e24f814704be 0x1f4441682570d09 0x13f426688ff02fa 0x108227ec14709ee) (w 0x29ec42388710a32 0x5f447687d70fb6 0x29141f780810182 0x1bc434d86a31bce)) (q (w 0x264452b8a050dde 0x37ac416468583e6 0x1bfc3e886e30876 0x1d9c03d8d7b0ef2) (w 0x1a14196832511da 0x1f1c52786bf09fa 0x7cc1bf89e1028e 0x16244d7838d1226))))) (q (q (q (q (w 0x16dc1c583d30b16 0xf7449b81eb0e7e 0x43ca89911392 0x205c3444001830a) (w 0x13f60058cc083d7 0xd661ac83470a5e 0x1a1648e8c6911f1 0x1b8e48b8c6911e5)) (q (w 0x1f1e4978c691215 0x23ca4d5c9cd1d15 0x2d824eec14f028e 0x111622281790e02) (w 0x51c496882d03d5 0xccc3428c6904be 0x106c099852e83d7 0x129c00c800f002a))) (q (q (w 0x14a2380c6a71cfe 0x29963bb8d111982 0x24fc4cf843f03e9 0x25fc252898295eb) (w 0x2c4e182832512be 0x242458ecded173d 0x1b8c0f5825f11e2 0xecc1ec87c70d0a)) (q (w 0x34a0f5c53315c2 0x24742b580d387d2 0x2db463747c7927e 0x341c43d88010f7a) (w 0x1cc4314823710e6 0x1dea439c25f0666 0x1d24399871103d6 0x309408a844496c3)))) (q (q (q (w 0x7bc3bd8bab8766 0x2d844a188fd0282 0x14cc57087110e9a 0x2f8e53789ce96c3) (w 0x306e4968a3f0995 0x17fc5f188170d12 0xf640f586850dc6 0x14cc57086cd0766)) (q (w 0xd9400283330e8e 0x247406988f883d7 0x2c7447846e3927e 0x1ae258ec25f11e6) (w 0x51448b8be383de 0x143a3853315c2 0x2c744844c4986ca 0x29242654c499892))) (q (q (w 0x143a38951125e 0x132c4784a4986ca 0x143a3890d11e6 0x206463744cb86ca) (w 0x31a608a89eb18af 0x249c1f480811355 0x51c19981ef18d2 0x7cc62b817c9357)) (q (w 0x252448b8081022a 0xccc2998ae11356 0x306c4a74917828e 0x292455384cb122e) (w 0x143a386e31892 0x19ac70644cb86ca 0x269c67f83cd15ea 0x2f8c48446e392be)))))) (q (q (q (q (q (w 0x14cc5708873129e 0x245e1b280050e8e 0x2d34087811704e5 0x27343e8817902fa) (w 0x7d41f481ef0982 0x25444858c0519ea 0x1d9458986e3122e 0x35143bd868b0ece)) (q (w 0x7ac2658e89043a 0x14cc57086cd06ca 0x9ce1c3899883d7 0x23f2265c70d160d) (w 0x217c53f46e3870e 0x34240a087d118d2 0x26ae1c38920922f 0x132c6374917922e))) (q (q (w 0x1f4c3e88acf10be 0x132e21f808102fe 0x2b8448b83871285 0xe1c4eb49178a66) (w 0x9cc37189171493 0x19ac3ae491783d6 0x250c4fc89d095c3 0x1b8c570838713b2)) (q (w 0x7ac48b8e8904e6 0x7ae1cd883916c2 0x146c1738be11d0d 0x2b3c537882d139a) (w 0x38cc0bc87d30fa2 0x7cc1dd83b5028e 0x269447c8685022a 0x14cc5b489a9123a)))) (q (q (q (w 0xd9400283330e8e 0x204c03a87a88d0b 0x3a4416083e3100e 0x2c341458ab11876) (w 0x12943148ded10e6 0xccc3a3825f0506 0x245e11b8365000a 0x92443b868b18f5)) (q (w 0xd3c360881b0dd6 0x1cc41d98b6f0806 0x1d2471742498ca6 0x242448b890b0ca6) (w 0x1b343ab890d11e2 0xa2c03b846a93f3 0xa0c11b86291106 0x5141b7892d104e))) (q (q (w 0x51c199874704be 0x7cc6cb8c6e9563 0x28f44978af5822a 0x9246f0877e960f) (w 0x2bd448d89270c82 0x2732124caa7046e 0x2b3c537885f1b66 0x5e4589c7d30fa2)) (q (w 0x24b42c4811503e6 0x2ac45838249147e 0xccc34289f9028e 0x25fc43989828493) (w 0x35146e5868b12be 0x92474481fb07b2 0x235c20280ec8493 0x1f640bf81f700d6))))) (q (q (q (q (w 0xfbc1928135103a 0xf245b78bab069a 0x16d429983b307ae 0x7cc08a858912ce) (w 0x3040fb88d681db 0x1a8c59a83ef0fa6 0x45407687790d16 0x1c443a689671242)) (q (w 0x2742076c629046e 0xe1c0f981150996 0x9cc07689ab15c2 0x3b612486e31492) (w 0x204a0fbc74d1819 0xa2c210833505c2 0x211c4388c6f175e 0x1f5c3ed8acf0ffe))) (q (q (w 0x2040bf8b450fa6 0x276c4e885890c82 0x7cc08a8e31000a 0x1b341c382370e62) (w 0x2b844d58a490dc6 0x92413980ed03ee 0x9ce1c3896681db 0x3b40fd83d91b96)) (q (w 0x20e41cd81eb0492 0x7ae1cd800081db 0x2a9c0be80811371 0x1ae44e689c10fa2) (w 0x50439f89b507d2 0x40c281ef1b5a 0xc0401742498b12 0x64437883d916de)))) (q (q (q (w 0x80c196850d064e 0x35ec38a88d5156a 0x26e43e8866b15c2 0x258c12f87b9105a) (w 0x2dbc0604191828e 0x10842d888d50d82 0x21c415683e104ae 0x217c4e6882d108e)) (q (w 0x10ec3e887d70fb6 0x2040f986ff02fa 0x2a9c74489b9123e 0x51c0c889c10ca6) (w 0x36b44da89631386 0x7ac47d82491282 0x265c4df873f0b12 0x40c2883901da))) (q (q (w 0x21cc5dc868881db 0x197c3ae41918666 0x9266eb817e83d7 0xc9e388871514c9) (w 0x39fa210cb3b08ed 0x132e6688d4b0eca 0x3b6000839901d9 0x97c43986d50cf5)) (q (w 0xdbc3848e1a8cf7 0x16b44c04685968e 0x1ae636a8b348b5b 0x83420f8cb111d5) (w 0x42c48c852f03ca 0x286453880810b5a 0x1c6c4398a4d154e 0xf646a28d470d16))))))) (q (q (q (q (q (q (w 0xccc5218af5126a 0x199470446d5828e 0x1ee449a8a191a8e 0x51636a8147028a) (w 0x51c2c48b131301 0x26ae3b289e49233 0x36046a386a70d8a 0x45459f89350522)) (q (w 0x33b42eb8a191232 0x5145268aa70c9a 0x162439f88790daa 0x5164d6898d14a6) (w 0x51436ac38713bd 0x3b400081850f2e 0x407685570732 0x1b44386868481db))) (q (q (w 0x3b41c78000828b 0x101455e8cc08003 0x1ddc3bd85291a22 0x4ca076c7110e2a) (w 0x290448041858032 0x1b4645887db0f7a 0x2e124dac2171d39 0x22c43de8b650e36)) (q (w 0x11ca4fcc8a910ea 0x1a2c2978a41883e 0xecc3bd877f0e36 0x21d438b810b13f2) (w 0x290436749f99152 0x31043758c3f0d16 0x21dc32a86c11c1a 0xd3c3b7881b1462)))) (q (q (q (w 0x1cfc1d9840316de 0xccc11b800112f6 0x21cc5c98a308edf 0x1d9434586a1187e) (w 0x1dec6ec877f0e22 0x283c1c289d50ede 0x1d6c2af855b120e 0x1cac39f800113f2)) (q (w 0x27e61c289068edf 0xd34199811513aa 0x30ec7514a41869e 0x1cfc1998e910d7a) (w 0x27b441587bd1482 0x1dba532c72b1466 0x28e44d18a2f1b86 0xa3b7c001137a))) (q (q (w 0x140c67f40039b1e 0x2af42e889fb1146 0x18846f2887c94e3 0x1c6c29585bd1563) (w 0x101449f877b0282 0x3b453881e5040e 0x257c47c8afb0abe 0x29c64da839f135e)) (q (w 0x3a040c2c00f0309 0x17444fd88a30a06 0x26d41ec8405157a 0x16c03a828a960f) (w 0x242c19a83bb0442 0x31bc48688f11196 0x1d6c3de855f069a 0x1ff443f88a910f6))))) (q (q (q (q (w 0x18fc11b871708e6 0x253c690890880b7 0x2bec02d8ab1125a 0x1c5c3fe828a80b7) (w 0x2914489807b046e 0x95c02d88ed0c42 0x3ec26d8e190de2 0x4cc2d9801701e2)) (q (w 0x81c10c84010812 0x2af42f08aa50dae 0x107c66084690a12 0x14ac2948d110216) (w 0x1dec345871b0eca 0x29c40768b070efe 0x26d41cf873f0a66 0x258463e405b8ede))) (q (q (w 0x19d44e089f312fa 0x157c6e289bf132e 0x235203ac9b91392 0x79c0f8894118b2) (w 0x1b0413c82cf02fa 0x100c5b7891f00ea 0x258c1cf83d9080a 0x26e404089c90abe)) (q (w 0x3c64da88fb132e 0x9e40be81351c31 0xc94205807503ca 0x1a8c3b38d3b0572) (w 0x204078877f0ef6 0x265c4b1839f1372 0x27244da88fb0abe 0x23540a08b2880eb)))) (q (q (q (w 0x79410382191282 0x2b7c4248075157a 0x22c445388af0fb6 0x371457d855f0eb6) (w 0x16c4e4899711f6 0x16e39f876f136a 0x11ba03ac5990b55 0x30fc20f86c319d2)) (q (w 0x29041168e550bf6 0x22c445787bd1092 0x283c2ad843f0eb6 0x37d438c87650cc2) (w 0x1a6c6a2892b19a2 0xf5c1d989bd0e56 0x28c44bd8b6f0806 0x28c2078c8591c4a))) (q (q (w 0x2a8c671840b1c1e 0x275453289cf045a 0x3732110c82b070a 0x2044a6817f07e6) (w 0xe7c48381151a42 0x1d6c45887db0442 0x3724064855b0c92 0x176c39f86cd01e2)) (q (w 0x351449589a312f6 0x26f451c872b0d36 0x2eec26d86ee81e3 0x22ac297422189f2) (w 0x348449e42cf8bf6 0x2dbc237c91b11ee 0x88437782070d86 0x11ba110c72b09f2)))))) (q (q (q (q (q (w 0x88420383251ad2 0x35ba110c3c90e56 0x101e1e48b6f064a 0x101c4c8822112c5) (w 0x18841678e7f09f2 0x1c6438d87650522 0x26d43bf877707ae 0x16c34d8d4501e2)) (q (w 0x136c2e3405b8002 0x88612f8abe81e3 0x28c44bc878315b9 0x2602148c9d51346) (w 0xa445c98a0f16ae 0x22c445387db15be 0x2754483855f0eb6 0xdfc1c686a1187e))) (q (q (w 0x1dfc388871b0eca 0x1ce44d18ac31bb2 0xf4c51787291b86 0xa4602d80011472) (w 0x253447083ef0181 0x11be4bd81e703e2 0xa44239c3d3112d 0xfa43f2429180b6)) (q (w 0x81c6b445ab8b32 0x18842d5893f0daf 0x1ca427c86c30de2 0xf2c192855f028e) (w 0x2acc4d28cff1332 0x1d943b383db12be 0x2e7c6fe476f9586 0x1e0e485867504be)))) (q (q (q (w 0x35a22d5c14f0b55 0x208242cc8f31656 0x195448587830baa 0x156c2948903083e) (w 0x1b0c37888590b56 0x23141e5832509f2 0x1c6c1c688f716fe 0x1a2c56187650ece)) (q (w 0x1a843b7863f0e52 0xf6c1bf83d30efe 0x251c1038dca8f07 0x540078019094e) (w 0x14ac0f285bc9043 0x14ba43fcabd0b7b 0x2b0c38d8c750be2 0x79403d8c928be3))) (q (q (w 0x51c0bc898102f6 0xf4c6058b4a9197 0x232a478cac30e36 0x1db40a385ab10fe) (w 0x1d6c45887db0d9a 0x157c68f49478abe 0x346c6e5894292c3 0x251c4b3892112c2)) (q (w 0x22a443a88f10216 0x18fc3c1855f0eb6 0x1c6c39f83dd0e52 0x1dfc350876f1586) (w 0x29e23c1c37f07a6 0x253a4bcc59903ce 0x251c37c89790dae 0x1bc431085f10216))))) (q (q (q (q (w 0x157c0a384f90d86 0x275c4c783cb064a 0x1e0c4bf892d1212 0xe341ee80010ede) (w 0x1c6c39f83db06fe 0x1a8456187650ece 0xa4402d83d30efe 0xfa46ff8c808daf)) (q (w 0x6b23b7c59903ce 0x293a0d6c991153e 0x1f4432a8a6f1682 0xfa43b78e4317e6) (w 0x17c408581ad03ce 0xc9427c86c30de2 0x162c48989e10796 0x1b5c4c889af126e))) (q (q (w 0xe34561837f0ece 0xf6c1ee800107a6 0x2f72148c05b0522 0x162e0a7836904ae) (w 0xa42275c6f909d5 0x378a02dc05b08e6 0x1ce403a429196de 0xccc4ea40758abe)) (q (w 0x9c41368ab9190e 0x25341f780d50606 0x45461f86c300ea 0x1ddc49583b30d42) (w 0x1c6c2908d470ef6 0xa44153832b0a56 0x241c2af89bd12f6 0x2382239ca39072e)))) (q (q (q (w 0x7940f88a0f062a 0xccc4ae8ea70c7a 0x18f47068a0e862b 0x1d944f78c3f0c42) (w 0x1dfc3bd846f0d42 0x34c4a683150766 0xcac3948739028e 0x157c4bd8291054e)) (q (w 0xc541c189d4862b 0x2ae218ac9bd145e 0x16ac137862102ae 0x2534388889d13aa) (w 0x4b40908dd90706 0x24ac1ec81531a8e 0x157c239810b062a 0x28bc3948397120e))) (q (q (w 0xe2c4bd82911472 0xc563c28cde84df 0x51c66f8c4713dd 0x157c4a288b11056) (w 0x9bc02d446f8e72 0x13dc245426f8002 0xc840dd82b888e7 0x1a6c38c87671ab6)) (q (w 0x6ec5b743218cc6 0x132c1908bd10656 0x9bc0ddc69b0cc6 0x9be02d800112f6) (w 0x1d5432b82710b61 0x174c1a384630e4a 0x10e42ee800b0012 0xd44085852f083e)))))))) (q (q (q (q (q (q (w 0x1ddc3bd868b0766 0xac424c87650a42 0x20841ec81328643 0x26d4740800f0032) (w 0x1a8428186ee8be3 0xcac69b83210be2 0x3fc46083588643 0x1ddc39283470022)) (q (w 0x21fa1a3c7650a42 0x642f8841b028e 0x26d400a88c5001e 0x240a1accafb0e72) (w 0xeaa2f8c90b12fa 0x337c08783e317c2 0x14bc20f86810be2 0xd3c085823f0476))) (q (q (w 0x19bc1d9871b06a2 0x1a84348877f0eee 0x30bc3aa834706b2 0x2b7c19086b50d82) (w 0x229c41587bd10ea 0xccc5f888b11152 0x26d419585330b56 0x2bec14882df0562)) (q (w 0x1b82190c365000a 0x1a446a1435983e2 0x143c69680cb0532 0x247c4dc835911aa) (w 0x81c1fa8ddb157a 0x16ac45889410fb6 0xcac47d81470eb6 0xa661488739136a)))) (q (q (q (w 0xecc1d5c11517ad 0xfd46ed8dcb125a 0x24244a787bd040e 0x16ac5f883211162) (w 0x2bec14889b50532 0x30bc3aa83468643 0x2a9469b85b30d82 0x156c71a8903038a)) (q (w 0x14cc1b283210abe 0xa4415889b50656 0x17c66128ad08643 0xd3411d8ac90005) (w 0xc55e89d08007 0x250c68d8dcb0766 0x21d42f881151a42 0x22c445487db0f7a))) (q (q (w 0x1447e89db128a 0xa4416f8739136a 0x26cc47e89d70abe 0x26d41c18afb0642) (w 0x389c6e989028007 0x1dec1fd83028643 0x16c43b2846300c6 0x38a46e786c104e2)) (q (w 0x24ba2f8c6210656 0x81c360895101a6 0x17c455e85e11a6e 0x14cc31e86250642) (w 0xcac3108691136a 0x167c69688e28643 0x3a9c4a781e503e2 0x24b41d9811500ea))))) (q (q (q (q (w 0x51c3b28d470ef6 0x26d41908909131e 0xc8619586210d22 0x17c65c38dd31c45) (w 0xc8460985ff1ba9 0xe0c00187590be2 0x9bc148832b0002 0xe02d838b00b6)) (q (w 0x1c244a4860312a1 0x95c181853d01aa 0xdbc1f087870f0a 0x20ac42f8adf19be) (w 0x216445888a7028e 0xa642d58bf10666 0x34dc39c89b50002 0x13e437886570c42))) (q (q (w 0xa6614886c30656 0xc862af855b1205 0x2e3c4a18d1b1ad1 0x27644a288a710be) (w 0xa644d988fd13a2 0x1ce40008afb0706 0x13e437886570c42 0xa443618d370642)) (q (w 0xc1c589b50656 0x246a001c26f00b6 0xecc1ec895d022a 0x24f41f082070816) (w 0x20ac2d5833319be 0x1ce42af89451162 0x17842908e568533 0x18f43488973094e)))) (q (q (q (w 0xe0c4b382990c42 0x3400b832b12c6 0x26d447b897f0e52 0x18846df8c268be3) (w 0x17c44b384f90532 0x1ca41c589630706 0xcac001897f11ee 0xe13789b500b6)) (q (w 0xd620fac59903e9 0xd44476881d0fb2 0x24dc18181150196 0x6b46db83f50766) (w 0x95c0fa8a9f12b2 0x26441488a91087e 0x6b619981470e62 0x118c68b800904a9))) (q (q (w 0x293c32b82710b62 0x29141958533035a 0x27244c88291054e 0x2a7c2e642559436) (w 0x25ac0fa85830a06 0xd1c2ea843f19e2 0x1b046178a4f0eaa 0x291450d82550d6a)) (q (w 0xe0c4f081470562 0x244c29989910522 0x24da14cc9c9136a 0x178471f834781a6) (w 0x27844e489130532 0x302214cc9b50706 0xfa449b83b3022a 0x2fcc71f85e115d6)))))) (q (q (q (q (q (w 0x1732231c9b51226 0x358c12a85f18dba 0x34c54f8959157a 0x1d946a38777126e) (w 0xa64310869112d6 0x2784489832b08c6 0x272439889b50706 0x6b45274255948a)) (q (w 0x1bc450d8bf30cae 0x95427c86c31a6e 0xcac1c189c913c2 0xa444da8913148a) (w 0x4001838b1322 0xaca001c26f00b6 0x10fc67841ad9a22 0x6ee0e681ba84ab))) (q (q (w 0xe366805b0006 0x16e5fd87090c05 0x28e20a2c1470289 0x73600180011602) (w 0x512137c25f0289 0x3a6214cc25f087e 0x4744b484a7002a 0x1744708871b024e)) (q (w 0xace10b8491136e 0x31e2231c9ab1339 0x42c08a89350422 0x32d2248ca430e2e) (w 0x271c1e98ac3100a 0x1d6c45484630922 0x26b452189110e52 0xacc3c98b950e72)))) (q (q (q (w 0x180e2998003039a 0x157c340c7931221 0xc29982b30c06 0x21c74a4603839a) (w 0xc8c36bc4a3010f 0xf245b78513023a 0x33e4688852b1852 0x1b3c3bd8d471752)) (q (w 0x26344f287650a42 0x1e4c10b85d112d2 0x1cac36889448dc3 0x271c5ff82df022a) (w 0x33e41d98b6f126a 0x14843bd8d471586 0x28044d687390eca 0x1b462af898d14a6))) (q (q (w 0xf4c38c871b059d 0x1d563bf877707ae 0x1b444f28e7f0d4e 0x180c37087931222) (w 0x255a301c1cd0006 0x277c4b088cb1bde 0x23c449a837f0216 0x12444e383dd07a6)) (q (w 0x22c445487db10ea 0x2444394855f0eb6 0x1ce43b689ad1486 0xc3c98b7d172a) (w 0x692248c603039a 0x3540f181e10206 0x255c10385a507de 0x2dbc49a89c700ea))))) (q (q (q (q (w 0xf5c1ec83d30792 0x6964c6849f0766 0x20ba1cfc365073d 0x5fc0bd81e5026a) (w 0x4545b889348da3 0x277c69d86d10216 0x251445887db073e 0x157c4c68739138e)) (q (w 0x2ffc38e877f0d52 0x1c6c67c8a190102 0x1b4648889ad0ef6 0x14cc12f8bd30289) (w 0x1c6c2f98c74828b 0x117c30f45f38ef6 0x277a3c1c6c504f6 0x1e0c526814506fe))) (q (q (w 0x17cc0988123093a 0x33e415c8bff0da2 0x1aa4388871b0ece 0x6943bf877b1bb2) (w 0x26b44c689110abe 0x12443c98b7d0e72 0x12460e680030c06 0xeae49a83ab138d)) (q (w 0x38b2301c38313bd 0x1b8415946d19246 0xecc1ec83aa8dc3 0x255c10388219b4a) (w 0x337c1f087930b56 0x2514458882b0f7a 0x157c39c83490e56 0x124429986e10d02)))) (q (q (q (w 0x271a417c003039a 0x124441787930716 0x1e4c301482f8006 0xc248882f10b3) (w 0x21fe3c9898c905f 0x12642e382070b65 0x1e4c23189691102 0x21fc299882f13fe)) (q (w 0x2082231c003039a 0x1ef41038cdf07c2 0x16ac45889571056 0x271c395894510b2) (w 0x1a042af87390f26 0xc43f85330dc2 0x20860e684910716 0x259429d846d1431))) (q (q (w 0x337c70288eb0f0e 0x217c3ec81e503e2 0x205c40e8ea714de 0xf6449a83ab022a) (w 0x1e4c4e3855f0766 0x1a040a3838b1042 0x73424885330dc2 0x1a9c4d543ab8006)) (w 0x370c77f0ef6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979337303),(1,139104865886295),(2,1491011),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,128450877253388956818538501),(23,515044718053547161499015979150),(27,71335072983970160288530573),(34,56830500705233119050761780671291883527),(37,8412530502476195242009),(40,4990069519723467428909853051265186),(42,129659876868988179732037639),(45,7261949422343466637973225424478281),(51,1108007568553951367),(52,124825391300854247923982358),(58,36573216047056474777821209),(65,93997229340702215841718294),(66,178283314408939000453610389508),(67,53199193144129544780873863),(70,76169742915970285777748092),(88,6936754982421794029701),(96,1085471976418697361),(97,93096623248321160916934676),(100,9335137994713928704162),(104,67103020661321796974485639),(105,26599578012717785949642777),(112,1116992774421545013),(115,62871706505693199774892168),(118,1139546511585870049),(120,131406740717775),(121,4828598669015099560052797649971023293461110822),(122,9335137994714801209506),(124,126033542186047456325828627),(126,7342691439533838475398),(130,16980476065),(131,116010960257179),(141,19949194611137382822494212),(143,8412697195593711812805),(148,125907571744921),(157,189339731911122776353692228348430761935358199433732116),(162,326704305337597211057230989142499912917017),(166,540425225560827177691266369660657659428868),(169,9335137972172195356829),(171,74357830281905344559308966),(183,1026932878649893001),(186,2941239),(194,65894058146388948857061525),(198,389329884951174371177438964367626783047694),(199,1270082716897075218),(200,762647537981720837778584281129),(202,8080394567646874599564),(208,1013409432498028692),(209,2393557084698662332589892580884502),(210,5132043908952444756406870529990681),(211,1004404982089474194),(214,125358420099272),(220,11363757332347545362452),(221,1139543212245196912),(230,139104865747031),(233,8227964015537009361036),(235,9150634525732254580777),(238,1135026966690889852),(245,136905708413157),(250,3247018808627060711455),(251,136905774383158),(256,1040449724912705683),(260,11363649242107862032389),(266,9187514498681872695496),(269,136904097587350),(270,139104395829405),(271,132506252320921),(272,108202661339699891323461673),(273,13208413748962577801223),(284,217896187293743957622208512008),(288,136905372655817),(289,51509734935509093791522631834990166022),(290,6004316231099598000573751083728900),(292,217895582757038166813528195080),(294,8892375604550803300525),(296,810742502202318980),(297,1026915284316102788),(298,2231322579063310946033274303619094),(301,2150190453584585897409895756611588),(304,812120101089506725772176728089),(307,10846928735012546469894),(308,10847144917140509089798),(309,10847144912193109417990),(311,2393581855892155343008282978885657),(313,16711442486),(314,8560329705974398263431),(319,819750800968704134),(321,10957829906074121445417),(328,139104395575458),(329,11363433064927097757716),(330,1130534363857469609),(332,2393581855892155343009932246327321),(333,1544798997779505174),(335,8560320698774741164228),(336,13872496534515737878569),(338,37480611392548597034950684),(342,103367511432038939214929939),(345,76473413554725100346523801),(347,56830784658962734433899197080849817622),(348,102266259734690),(354,34155954888290109269286934),(357,126034501461787381667758092),(359,584376917884746612275324223656),(369,108210298305266000844955695),(370,136354877857879),(372,11437512780695877312527),(373,125907571515539),(374,108202919607636518030991401),(375,1022569606016082725675769102377),(377,128452426897000134244352014),(380,103365838430368),(382,609136625549358428175966994566),(387,14610298719827592028177),(392,16979435581),(394,11437481273091007356953),(398,72845455265533977341075592),(399,102266461036706),(400,900803496478711895),(401,102266460979345),(402,132503634845858),(403,139104798671048),(418,100615985537171),(419,5030423855268892911023942675980313),(422,1387141674136010772),(426,131957302001805),(427,62871706577752443885592712),(428,84628054328759732505067537),(430,8707908163813707849909),(436,1396149973036613654),(437,849262534098836176721727119398),(440,136903559659574),(441,2231322579063310946018978504687638),(452,136905372655785),(456,8781695141207319584934),(457,1135039063399170237),(458,1108007568822427798),(463,1116991674909917239),(464,1286291),(467,1040449725517078678),(469,76473708603531290445799479),(470,37480832969660160073408558),(481,21745817578541712468471337912974786226691783964806281489956870),(482,103915996954786),(485,1139510223205400738),(486,1139543208554152093),(487,123709957996577),(493,139104395632813),(494,16980025501),(495,13208377720165559361609),(498,1761476),(503,105014904504479),(508,8523220018653901873302),(510,609133602644441524198700105860),(515,76473450484232698465853602),(518,70126147164355531113824388),(519,70126147096801536703266948),(522,8892375602350102446216),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(528,2109588500407897883215809248149512),(530,1459208065542299652),(531,1459221259950268420),(540,1026932878649892996),(546,1906764406486521671394827677384724),(547,262474421489161483201370275844),(548,12027664488512367419398),(549,113944505517487427246546969),(550,89464348038150891455676424),(558,1080994217999245484),(561,9335169519362771984471),(562,1035941177416278150),(563,1035945575865442438),(565,7261835529744121302002566739337220),(567,31240427904652317900379542143763685396),(568,36573806527533662142373929),(569,8892375592454497812616),(570,16472666025487030271735660093073206624962457079615995014094856),(572,402911604467305548626650698080924291088388),(573,1794196),(583,8560329696078257004740),(584,1139547056441860183),(585,15053020595190753755202),(587,923326993851793540),(589,1761413),(590,932334193106534532),(592,107598678058756990325727277),(593,986377388634980484),(594,3800484172986658979881),(595,119860593524899),(598,13208332683068297371689),(601,126035128835749417312296977),(611,108203214755541699263078479),(612,127008492937417),(613,1139543212245500073),(629,13134748370407434903588),(630,1008928925903593630),(632,2150190453584401461496005454520324),(633,2271892347914856037619194541916176),(638,1067478469435760787),(653,11363649242107861958661),(654,1801489334743490578),(666,8437739917780722073242583626604582),(669,12617996333166656798742),(672,15237433991633413128214),(677,122060220711062),(680,1013428127551529110),(683,131953475723316),(693,8053391384),(697,14698111124),(707,8892371093253386739848),(709,3456953106758820801374368201897268241896906783),(710,26598397344524330000916488),(713,103367511418528140332621849),(725,36574286156390378747912223),(726,344383037336676202643845840939853159800852),(728,1071984270166769830),(731,16644964449),(732,1761349),(734,4259704670033860678896105562513430),(735,131952670416936),(748,136904097587335),(752,132506252288157),(754,99135754568056224505602065),(755,107599010140684363212816420),(756,15101198489),(757,262474118076966323544475885574),(759,1139538264443166921),(760,8892407134146174632096),(761,1139536612424065172),(769,131952737648694),(773,936859236700397701),(774,1076488417469587590),(775,9187514494832574906515),(777,846844682090604492249092112406),(780,13208364209366676987945),(782,1482899),(795,8892344071652400947345),(829,292188005263140551772613287977),(832,131951596871704),(833,10921215642752396894216),(834,19608222563468536569923854163635388438),(835,255044061059611542252406644758),(836,11363649245956354228265),(840,9335137996365679403184),(843,277331515939669825596911108140),(844,13503521126143398363182),(855,1080994217999302828),(856,1135039063399170220),(857,1135037413527748780),(860,1032476148755788922574353014804),(862,11363739315200122454036),(867,131957436235982),(868,131957436039345),(869,131407076245678),(871,1794244),(872,1080990367828877417),(874,136905304703030),(875,36391186522030295863961056291794813060),(877,8523395679379461947524),(880,9335133491115509383280),(881,136899398647832),(883,465545827166514644037136952800634645184599),(886,127008023060630),(890,1022571721747150195846537592854),(895,232759326963731751916120752136),(896,626469297182805269617078141080),(897,108203399286036679835312166),(899,72241878047169870420320452),(903,1139534414541717664),(907,126039851215756278637076500),(938,1139540463466348712),(945,89464348038143194538647559),(949,138555311210682),(951,337588024207609302514319847112721926660116),(960,287233222680611878381157646344),(961,9076838540037728886919),(975,138554572218465),(977,1751936540138848260),(978,1396146123605008409),(979,1769950938648330244),(980,1787965337157812228),(981,136905372786903),(982,75264081888711604423147616),(983,1823994134176776196),(984,1842008532686258180),(985,99516138307731),(986,36572293687334791498874900),(987,1769972931565568044),(988,255044061096568090691153240086),(989,3514653),(990,3547445),(991,10367601624420723245078),(992,17613609726801645310645872814238875652),(993,89464347903039054343864345),(995,3407836049618429391302834101067816),(996,337585365751672203857728363271920713719837),(997,3481873),(998,14942340130748496445506),(999,93696104915636158038614038),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3416349),(1009,38365811920806453636391324482660539411576364630033),(1010,2454458795566506023752210066104342),(1011,3383583),(1012,812120101421584147895967621137),(1013,3514655),(1014,11363865449525263376434),(1015,3350817),(1017,123708817055904),(1019,3252519),(1020,252559716987521837668862312452),(1023,3481897),(1024,3547433),(1025,126035018231867610875183154),(1026,139101979844796),(1027,1783483730447679532),(1028,2454421654342791547861161648398358),(1029,1819512527466643500),(1030,1842030525603495980),(1031,3219773),(1032,3252549),(1033,33853833920188962826453008),(1034,9150670547930928717944),(1036,2531609),(1039,7674606730970861240456),(1042,3137847),(1045,3547447),(1046,124825059259460919339827222),(1048,2150098843603716468584700197396484),(1049,1139548160316448965),(1050,8892393620598848618670),(1051,139104395829449),(1052,9335174030110768922792),(1055,1013429776952729733),(1056,262470492037476332793527459884),(1058,138555109081185),(1059,3481929),(1060,3514697),(1061,626467786025566774630070681732),(1062,80273342496875),(1063,2271904730338006202848682145497134),(1064,14610298737421724516418),(1065,756685010740740136),(1066,1026900988382969956),(1067,900800198816596040),(1068,131952737722422),(1069,1134987379439861884),(1070,1080944183911415920),(1071,3383639),(1074,3514711),(1076,963850593599782998),(1077,14430085321),(1078,2454463749140420897131271312162838),(1079,819735405523927094),(1081,3984960646211910934569),(1082,3416421),(1083,3481957),(1084,136905304703000),(1086,1035953269896061033),(1087,16107462777),(1088,123708817088672),(1089,3481959),(1092,32702415023542671729326757736682542253991788879876),(1093,2271899778577775274351287710793772),(1094,1761301),(1095,693275741697957409080779939857),(1097,1035908187637710950),(1098,15827450544176243048456),(1099,139104396026044),(1100,684627416702812184),(1101,74960817064825511073480744),(1102,1008886589873487968),(1103,810728206269186100),(1104,657604719426961424),(1105,139104395944136),(1106,1396180210076278806),(1109,810742502202318997),(1110,16980476100),(1113,1108003719121903763),(1114,13134545706772720951337),(1116,3416445),(1117,126034354072493372836585513),(1119,3137893),(1121,2924825),(1128,1026930677478531177),(1132,1013429776953188487),(1133,1121523861839069224),(1140,2231322579062905023069916093530137),(1146,1035937876733272169),(1151,900803498021822473),(1152,419247152002633912475140212972383449022470),(1159,12618009843414642122777),(1163,2271892350030882077323369044582429),(1164,17614238555785433272282474879794749460),(1170,1085493419378811016),(1177,1035941177416278159),(1181,76473413554704755757129876),(1186,13872496543862660726837),(1194,11363757363134139375652),(1198,299617156656059775173943246868),(1204,16980254925),(1205,1117012568181407864),(1206,9150485859658302169097),(1207,8560329705973257527462),(1208,257522057164172478927826354196),(1210,11437512783995016241190),(1216,693273021577906737622934560788),(1218,16913399929),(1220,1013428127148531847),(1221,125359358943332),(1225,10846928735012546469897),(1230,1139548160786202828),(1242,139104395993241),(1243,139104328908948),(1250,15089828501747556081668),(1254,124825059259460919809728537),(1262,711652309847171095),(1266,1080983771162443888),(1267,846786653651262990050518048787),(1269,84628054238688839737745430),(1271,2454463750953809558968432324689940),(1272,255046176938117856474140295190),(1274,89767096033440752204529702),(1275,65969876167093161339265914265216925700),(1276,123157584019480),(1277,15101190304),(1278,8855464075059792781364),(1279,1080989268317249641),(1281,8412616117600708796470),(1283,1116972980930379896),(1285,1080990369707925609),(1291,15369216133),(1299,8892402629996791070865),(1306,15101198481),(1316,136904499298358),(1317,9334903770697719488655),(1322,89464347790445215033270289),(1324,1085497268072390852),(1326,9261310487124506099878),(1331,108203214796074646000910374),(1332,626469296998243221396332462108),(1333,88517128732700),(1334,2089320948503085798949074168365064),(1335,3383607),(1337,2393542229418190921537392270819348),(1338,138553766912117),(1339,837758051981418645),(1341,2393557092255444932944096265420817),(1342,8302039248048467902494),(1343,12617996333166656643094),(1344,2056340),(1345,16980476052),(1346,11437512784544503603222),(1347,11437373172956055117855),(1348,3383679),(1349,689133764974657566),(1350,15101198493),(1351,115462211281029),(1352,255046176679795867854066466838),(1353,93091568025196665124397081),(1354,50780714243507894331039753),(1355,16980566252),(1356,1134995625105686558),(1357,108203214782563847118823494),(1358,132506252288153),(1359,1116981226327769118),(1360,10268639272),(1361,88520954478622),(1362,132506252460233),(1363,16711999689),(1364,945865335302799494),(1365,2548021),(1366,36572293687334791633207316),(1367,8707894651363880632489),(1370,14094541001),(1371,999917328266420359),(1372,8486529217774857560160),(1373,42038944987387230513524863158764863496),(1374,132506252288160),(1376,896315842521899142),(1377,16980590773),(1378,132506252460239),(1379,1761428),(1380,7221300425026880611669835067326469),(1381,14647012062339038109700),(1382,1044947826982305928),(1383,3416373),(1385,10367592619970448998420),(1386,9076766473647195152519),(1387,13154623635),(1388,810736453881167924),(1389,16845930644),(1390,299612623073582792313586130969),(1391,3383655),(1392,136905708413129),(1393,107900983300638041969311782),(1394,13909241365938074451976),(1395,8892402627796627202245),(1396,138003609215111),(1398,703187724824897537175839735820),(1399,135254830145686),(1400,16712007911),(1401,1337602078234935316),(1402,2048763556934763688188181169250326),(1403,117659958976631),(1404,1044961022799585444),(1405,125356406153333),(1406,136353804632183),(1407,65894390187793823386845316),(1408,131956428709984),(1409,76171182117838041390874820),(1410,11363716799950899028004),(1411,9335137994166656016564),(1412,9224371956382669463709),(1413,9335097462319832735945),(1414,11437512784544503603238),(1415,138553498476640),(1416,2150158270771006118234128973406212),(1418,89464348029142593159110694),(1419,1032535083889495139595179073572),(1420,96767761178685),(1421,1085498367650955437),(1422,26255417349015163659681151779357401112),(1423,76171219038349435975893196),(1424,232759326963785807757710770198),(1425,76171219038349435975631020),(1426,8892371098750475092164),(1427,72543851193610551338541168),(1429,88517128732696),(1430,28136727820167883911414437484299584897203130499078),(1431,1085491220154261664),(1432,812120101089475198925517692953),(1433,108202698242201285109932073),(1434,126034501659974902867107860),(1435,11400484171913575432200),(1436,14905446623357811671084),(1438,756683907134595081),(1439,1139538264443338925),(1440,93695551328666361425813529),(1441,35365138975855109248172054),(1442,2109588490735310581555671108583432),(1444,1139548704904274066),(1447,9224227824150620070042),(1448,819741999438700567),(1449,10367592616121956859924),(1450,11437512780696078565398),(1451,1720341),(1452,1044961022799282309),(1453,103367511405016790554009622),(1454,84628054238689389224984581),(1455,89464237222577360865640456),(1457,15369142405),(1459,89464237222577360865640473),(1461,1126035161940942995),(1462,10920940888539839766533),(1463,139100905914530),(1464,9335065911829378343060),(1465,8080520668986331078804),(1466,1108009767241474203),(1467,113260906021007),(1468,13909376486572957155350),(1469,11474397264393022095380),(1470,15101190297),(1472,14430011540),(1473,138555109081201),(1475,8412616116501197168692),(1476,1085498367650930864),(1477,89464679944432381115809817),(1478,131953475952692),(1479,12618036865012607475737),(1480,1040455223679312073),(1481,9076883578784056991945),(1483,136355548995704),(1484,1121523315841433672),(1485,9076811512392852299974),(1486,1108009218089869510),(1487,1396163716931960863),(1488,118210789040275),(1489,135254360244374),(1490,9150553435095270719608),(1491,549710364806472495737670254724),(1492,1139548160786006189),(1493,344397162027021450854000132027015711891478),(1494,103915527094429),(1496,6936754985170774499476),(1497,33551491928950896100589612),(1498,15369691337),(1499,103367511454560235886788630),(1501,1085491220154278048),(1502,1013428127618302111),(1503,1085491219684516000),(1504,123709756727456),(1505,389300641935207681905832873525591345864708),(1506,1135024764445753439),(1507,71938096822548198350643345),(1508,9076843046387409543207),(1509,138548666638360),(1510,6936818032816711508116),(1511,15235317908),(1512,1139548160853319868),(1514,3166850113202627106908418604445470220431294481),(1515,11363739317949035880468),(1516,8892402626148500578480),(1517,2804229396311583113222),(1519,1013430327111630998),(1520,3456759802610970293228846808983953707041439748),(1522,6936718953624775065733),(1523,3813588059840100953665745196412329075820142596),(1524,9298185943824139755625),(1525,812120101642945084477399400456),(1526,9298239956233342033961),(1527,8855473062466562695209),(1528,13872496536165005320245),(1529,1117002664724062233),(1530,8855464055267173736489),(1531,138550545686580),(1532,9076870068535266418886),(1533,103366958029716727928602697),(1534,125908511432852),(1535,1080973873006977129),(1536,1130533264211607716),(1537,1139540463466348708),(1539,16712007895),(1540,287228385538451353318900097044),(1543,1130538760830238870),(1544,1044945627757215877),(1546,1139531116677685405),(1547,7932901679850289528979),(1548,118210990350469),(1550,1396163717401862163),(1551,11437512784544503373843),(1552,76471568700150651062321302),(1553,1117018059497611305),(1554,1139514621787815964),(1555,1035953269560516713),(1556,108313439338637),(1557,14094344349),(1558,14429888669),(1559,15436906723),(1560,8412679160296561352741),(1561,132506251952273),(1562,135254830145734),(1563,9150589481488032718968),(1564,9150553444993023074424),(1566,9150553421901131186296),(1567,1008926177124515936),(1569,84628054328766330044620822),(1570,1044949476249747589),(1573,68916520251368112685056157),(1574,115461875736723),(1575,123709018464455),(1576,881448370804924729784841445381),(1577,1040453574143393993),(1578,855787295105851537),(1581,138554572144737),(1582,13134604256868827963428),(1583,14610330271413866733609),(1584,13208945173718607781929),(1585,93696104699460627078701094),(1586,122060220588179),(1587,103915996545052),(1589,2454463750953809558968432324689928),(1590,107598678076773038438522948),(1591,11363649242107862130708),(1592,8560320698774204096645),(1593,981897982156111924),(1594,139100368961684),(1595,124825059259460919339827225),(1598,812120101089506725772310945817),(1599,108312969494662),(1601,711654505246302225),(1602,981897982156128310),(1603,36573843362459620236214292),(1604,89464348029139843910148101),(1605,15680200863405396246536),(1606,10367538570177045381128),(1607,1085497268139327657),(1608,8043618174189278814354),(1610,107598678058758090038738980),(1611,9076798001593970114583),(1612,93696104699460626340372505),(1613,72845418376549429549342860),(1614,7564011834922329342097),(1615,8892375605650314944687),(1616,981902380337037398),(1617,74961592138865116760277112),(1618,968389382095954055),(1619,1067448230181314708),(1620,72845455265533977341075596),(1621,6004214746011344322009370697433096),(1622,74961333834901890245099640),(1623,13490135173),(1625,74357719596934553157623974),(1626,2056388),(1627,1139547610292052116),(1628,16980336828),(1629,7895918079571503816727),(1630,107599010100150317097787465),(1631,1117002665260949529),(1632,1067478469435760772),(1633,114362699792517),(1634,115461875736709),(1635,589329584920792349826102902918),(1636,1013431975842226336),(1637,1013423729102028959),(1638,138549740314664),(1639,1035950524204638342),(1640,139105000104165),(1641,139104932987028),(1642,138549740380200),(1643,1026913082138239049),(1644,63778253305456582278062212),(1645,74357424376962982666748038),(1646,9298172442926567202940),(1647,11437373172956055117849),(1648,123709756276895),(1649,1085497268072390820),(1650,124825944730198607066185750),(1651,84628054130599149541924872),(1653,103366958029716727928528918),(1654,136905171460325),(1655,12617969311018800898073),(1656,2231322579063310946033274303594518),(1657,84628054391824421409202196),(1658,1035947774888738918),(1659,14094098579),(1660,15369650377),(1661,2292169807873896990894045488398344),(1662,8892393620598513279152),(1663,981897982156013608),(1664,123709957988553),(1665,123709488226505),(1666,1085491220154228896),(1667,107598678076772488547999780),(1668,84628054391823321830498329),(1669,1108003719927685270),(1670,3088695),(1671,9224480049372071608498),(1672,1720453),(1674,15101313177),(1676,84628054238689389493559318),(1677,819743649310359582),(1678,89464348029142593159110664),(1680,299616552193145460409961259033),(1681,9335137999112780685444),(1682,11437445230550093045801),(1683,13490167941),(1684,860288145685758111),(1685,1013431975841890449),(1687,2924853),(1688,93393799696300595745202212),(1689,68009715161149554038136982),(1690,8707894651363545030829),(1691,8892402623947866505385),(1692,84628054139606348930883592),(1693,105015642783906),(1694,1008926177124515953),(1695,1040449725517054102),(1696,596756620472179851531178770601),(1698,16980476061),(1699,16980590749),(1700,9335183037310225391812),(1702,8892407130296810021038),(1703,125908175888532),(1704,8892186430823780860064),(1705,9335137996365948010660),(1706,93696104730988573517668377),(1707,15348159470078624301064),(1708,9150409306713055330424),(1709,9335097462319832473769),(1711,9150598490336890331256),(1712,131951596675096),(1713,9150598493085333971064),(1714,136905708413159),(1715,16712081639),(1716,1085491219147260063),(1717,16711999717),(1720,14429692057),(1721,93091900318791571029073940),(1722,11437512780696078508057),(1723,8892375592454497796232),(1724,623994323909329222978881552548),(1725,84628386437713650757320721),(1726,113643491687314119574593577),(1727,15369576596),(1728,1139536611484385437),(1730,41210571074357361143712565876545994872),(1731,74962182511230070920511590),(1732,131956428742752),(1733,138554573062240),(1734,5132071149981424160061994871103650),(1736,74961961118777638483173496),(1737,84628054391816724827807751),(1738,1112516666678870180),(1740,9297983259302731743356),(1741,15975308257629519126553),(1742,132506252320928),(1743,8892393620597171101872),(1744,126456051982423),(1745,609136323133382041685091147919),(1746,9334908288591669248160),(1747,812120101421584147896101642248),(1748,1139547611498725404),(1749,136901277696052),(1750,16710549556),(1751,136905708314825),(1752,1085494517682479270),(1754,11400484168065083408392),(1756,76473265998789109008015528),(1757,626472319607809560959525879832),(1758,1013402285939949598),(1760,74357498236005667501695111),(1763,626470505924080872418678964320),(1767,981897982156275784),(1768,6715339975152680247319),(1772,16980402364),(1774,8892375605649040023728),(1775,9335137996364538552496),(1780,127558718603397),(1782,93997782959210404992327709),(1783,123708951306399),(1785,139105000005837),(1787,1126021967331451037),(1788,9335183041156771029112),(1789,1139548160786202833),(1791,84930507212178157044424729),(1792,93091568025196665124528169),(1793,1013428127618293917),(1794,84629271876933285769805832),(1795,1693419987324829749),(1796,16846364904),(1797,1080990361453142057),(1798,8892375592454497632431),(1801,11400551742402673942569),(1802,8621046651157975999391358970568708),(1806,93091567993669817861308421),(1807,74961702787801061480702072),(1808,42041865961409513780765625782549676152),(1809,8486529193585601749044),(1812,1035953272043544681),(1813,8855473082259047522356),(1818,1139534410983653400),(1819,1139542662422683852),(1820,1117008719890710648),(1821,23112771409781078755397123917403642935107018498068),(1822,8892375605649106927791),(1823,1117003216560324638),(1824,15101141137),(1825,5679688758061265342107091086811156),(1826,8458391277344438041103804378980372),(1827,9334908288591199469713),(1828,9150490350062179459097),(1829,9076653868810755031091),(1830,8523233532201361793186),(1831,126034981293335217824931860),(1832,846764701413154949),(1833,127008962584740),(1835,7748443244663047078020),(1836,626472017155223429045707571352),(1837,74357719596934552754970790),(1838,137998642552965),(1839,1044962122512277637),(1840,14905446626656480772125),(1841,419247152002720570091537204958547650068484),(1842,1026935627428962436),(1843,881448370657337264746679836677),(1844,11363716799951167463444),(1845,8376887734489157882410459524702212),(1846,9335083936124700393604),(1847,6641535013599545688116),(1848,9150292207624044707960),(1850,1139534412057477150),(1851,76473819396604421326815390),(1852,1085491220153884817),(1853,1085491220153868433),(1854,123709956956193),(1855,125908712800453),(1856,8412697195593711812756),(1857,9335137995813104705693),(1858,8892402629996657107120),(1861,15200513451097743081480),(1862,103367511432040588549742614),(1863,12618104421207048380438),(1864,11437512780696078639145),(1865,1008890439170834528),(1867,1076480171736342663),(1868,945844991988646020),(1869,14631420108),(1870,139104395993248),(1871,626467483793940727038903312534),(1872,1605653),(1873,262463237855265752723526688774),(1874,11363649245956488470569),(1875,2454389457624683023001919437324308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2686759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c37083ab0c05 0xeae248800308c6 0x2164237810b136d 0x290c394838b138e) (w 0x1d9c18f8793034a 0x1a0443f8495133a 0x7341d58b7d0922 0xfbc6d2431f8006)) (q (w 0x1aa42d58957040e 0x271c3bf872b10b2 0xc7c1c58793034a 0x1244340855f10fe) (w 0xc0e683ab16fa 0x13d40788614863f 0x282c4ff80f188a2 0x9c430b44638c42))) (q (q (w 0x33e415c86d10d8a 0x1c6c3b384630d52 0x1dfc3bd8dd90e22 0xc7c3108793034a) (w 0xeac5be887f0d02 0x69624881cd0006 0x95218fc0fb0265 0xa6212aca1b17e6)) (q (w 0xeae3a38a1b17e6 0x118e67c8d011c71 0x12346c885231135 0x18e44d78a1b156a) (w 0x37ec5228c230972 0x11be3108a5f133a 0x23b2159cb7d0565 0xa3403d89fb0432)))) (q (q (q (w 0x39dc3c582570da6 0x20ac52787ff118e 0x26bc2c582c5104e 0x244c0a38a450e7e) (w 0x1c442998a5f0566 0x136c2c1875f0e32 0x16944ac83e909aa 0xc4ce876512d6)) (q (w 0x6b2248c1a5039a 0x1adc52786150cba 0x337c41588c70f16 0xfa4248838b1392) (w 0x169426d84d512b2 0xacc489873f0b06 0x1c64388853314be 0x1d944b5875f0e36))) (q (q (w 0x6940e68003133a 0x173426886148923 0x1dbc5038a9f08be 0x31d408581310246) (w 0x24dc3bf86af05aa 0x293c1cf83dd07a6 0x1c444d786790756 0x25ac6808bf30e32)) (q (w 0x117e489899d0eca 0xf7c12a8d9b110d 0x286c0a385d50d6e 0x134426682948b17) (w 0xd1c54f42958b9a 0x293c14a83478422 0x117c1c589c90b16 0x25ac2488d0117e6))))) (q (q (q (q (w 0x2914000899d0eca 0x73452f82b31226 0xa560d285330006 0xbe420586c90c2d) (w 0x1d9c35682b907de 0x293c3bf8dd90e22 0xe7c1d583d31586 0xacc48989910cf2)) (q (w 0x26bc10384950a66 0x1f6403c817a88bf 0xd4440b881d1cd6 0xecc1ec8937022a) (w 0xfba248c333028e 0x12443bf8da50d5a 0xe2c4e487310b16 0x286c5f9845f0502))) (q (q (w 0x16cc0e282071c7e 0x29144c880010b06 0x73452f82b31226 0x12540d285330006) (w 0x3a2a301c2950932 0xfa449b89cd03ce 0x2044ac83dd0b32 0x286c5f9845f073e)) (q (w 0x14cc1598913028e 0x13fc2e3445f935e 0x1abe5bd8cde8cf3 0x124449b8787022a) (w 0x124619983b307b2 0x1dfc25b83470b99 0x4398858b0922 0x244c5f98a1b148a)))) (q (q (q (w 0x117c14085330566 0x297c14a86030cf2 0xd1e00181cd034a 0x117c1a3838b1391) (w 0x73414a86030cf2 0x31f214ac1a50006 0x2004424828f0db2 0xf7c21f8887110a)) (q (w 0x2dc449b43478102 0xd1c09d810b022a 0x27845228991046e 0x244c5f98a1b052a) (w 0x14cc0018a5f0566 0x4ee0d289af039a 0x4ec1a3c37f1391 0xe0c0d2829513c2))) (q (q (w 0x4ee0d2829513c2 0x390c3e98e45068d 0x26dc0858383135e 0x244c000813b1c92) (w 0xc0e68a5f0566 0x69414a89e10a66 0xc6404384168277 0x34445b78c29023a)) (q (w 0x1dec5d48d470a56 0x25ac3b285210d9e 0x2df42e889690a26 0xe7c043c991042e) (w 0xa560d281cd0006 0x1b643fd86830bf1 0x33ec37a841f0ba6 0x25640a08a6d04aa)))))) (q (q (q (q (q (w 0x2045f985831ac6 0x286c21f86b7135e 0x2dbc065851284ab 0x4d40f18c2109a6) (w 0x17341f984e319f6 0x297c4c88a9f12b2 0x39f437f42b39436 0xacc2cc814119f6)) (q (w 0x17fc21f867704aa 0x2045f9813b0002 0x73452f80871226 0x6944d78a1b0006) (w 0x1d9c7268e7684ab 0xace3bf877b0d52 0xecc1ec87c9126d 0x160c6b189590566))) (q (q (w 0xace39f89910a66 0x25ac13c86c50dcd 0x1d9c3b282b91a76 0x1dfc3bd86a90e3a) (w 0x1f243e883b310be 0x175c48989911a12 0x1e0c4b543478b32 0x4840968765140e)) (q (w 0x26446a38b711b02 0x396a1cfc7510bae 0xdec289832f05ee 0x3a7c723840b0d52) (w 0xfcc3a885d70efe 0x2d241ba872485ef 0x7840f181070206 0xbdc5b783c91b46)))) (q (q (q (w 0x2a7c4ac85cd07e6 0xacc1cf8937068e 0x95452785d70ea2 0x14cc4e4829513c2) (w 0x4ec39f89910002 0x734043891317e6 0x2782081c1a50006 0x1e0c52783ab04aa)) (q (w 0x281c354896b0572 0x1c443b387650262 0x17cc091877f1bb2 0x264408183d31586) (w 0xc04389130276 0x40e0d289af039a 0x40c35384330ea9 0x1b1c5e341038276))) (q (q (w 0x388427d8b6f07f6 0x1ac03e88ed0652 0x358c2e684e319f6 0x7d412b8a9f12b2) (w 0x17fc35b843f11d2 0x51c1998a5f1322 0x360417c8a5c820f 0x10ec10883d91a8e)) (q (w 0x264406981f5126e 0x22407241e18bae 0x15dc0cd80cb140e 0x25ac28987650a42) (w 0x35426883028113 0x9c405c80898112 0x36945b783d90806 0x25646b183ef0b9a))))) (q (q (q (q (w 0x397c6ad81e1153e 0x41c52785d70ca2 0x244c5f98a1b1322 0x3961c589c9010e) (w 0x300c38c82970be9 0x39435384330eee 0x4081838313c2 0x4ec0d28003039a)) (q (w 0x2df4661813281cb 0x118c4b584cf09aa 0x1ddc6a38ac30d4e 0x10b4367871b0a46) (w 0x4ec0728d7f19f2 0x1732072c1a5039a 0x22605c8d630112 0x22435384330be9))) (q (q (w 0x2dbc1ec840304e2 0x2a7c4ac83ef1b4a 0x272459f89e103c2 0xe2c2eb8e5f0706) (w 0x26bc5278a4517e6 0x191c31686391226 0x297c4c88a1b010e 0x3c46fc40878c42)) (q (w 0x1dda044c7110e32 0x188c527808908de 0x2263108a5f148a 0x37a44b58b7d0265) (w 0x148c2908d471586 0x33e42f7871b0e3e 0x188404380891afe 0xc0e681a501ca)))) (q (q (q (w 0x52c1e140038002 0x245c4438a9102a2 0x1cfc199822104be 0x359c51840878e62) (w 0x26f41c389d5010e 0x27b43b689a3071e 0xe643668a2f1466 0x1b343d088c9101e)) (q (w 0x400187570eda 0x22664881c0810f 0xf6400580391276 0x454297892b0872) (w 0x1d943b3871b0216 0x16b471d40e5933a 0x268c1c789bd01ca 0xe6c483855d145e))) (q (q (w 0x45078003010e 0x2b6a043c0030732 0x24ac1ec8d47100a 0x15742d6810b022a) (w 0xe3c4de839b120e 0x451780031346 0x283c04380030732 0xe1c4ea40878002)) (q (w 0x4001808701cb 0x3c65a98980810f 0x40e1c783991071 0x225c41c871906b9) (w 0x41e32f869b19a2 0x28c209dc39b120d 0xdbc12b825f08ea 0x1f443eb8a6f108e))))))) (q (q (q (q (q (q (w 0x1d1c4d187570a66 0x1eb20a5c9bd0666 0x16640fa87b90876 0xbe438d852f14d2) (w 0xf646a28d471b02 0x42c08a81e51256 0x51c0a5898102fa 0x2042ae85db12f6)) (q (w 0x4ec07289bd1346 0x40018a0f010e 0x4ee3a1826e810f 0xe64001838f010d) (w 0x351449540878006 0x21cc1b7868b1bda 0x1d0c0a3833304be 0x28c44d1838f137a))) (q (q (w 0xe641c389d5154e 0x14ac1d987ec8297 0x208c567877b034b 0xe6c0a58906839b) (w 0x40018087145e 0xd841cc82508297 0x17d46a7803b0d52 0x1c4c38a8d9503c3)) (q (w 0x52c21686650eba 0x268a043c003010e 0x359c51b414b8732 0x18d43238a310443) (w 0xc00083991346 0x18a40a54255810e 0x10b40f08af884df 0x1c4c38a826f145e)))) (q (q (q (w 0x283c5cc875d1462 0x4043862104aa 0xe6c37140878006 0x95638d81ac83c3) (w 0x2c1c3bf877b0d42 0xa5620285d084df 0x201214bc77b1bf6 0x6b42948969052a)) (q (w 0x9be13782970e36 0xa56001838f010e 0x9ba159c6cb0ddd 0x25a412a42f7871e) (w 0x32dc29542559bf6 0xcbe1cd80028653 0x265c4cc855d0f8d 0x30221a3c99f11f2))) (q (q (w 0x97c0a783e91686 0x23f44858e350d6e 0x1dec1d983871b76 0x5121aec75d0e22) (w 0x51650c8a4d0aba 0x1adc1b78b430399 0x34a0e6c33304be 0x284c49789510aba)) (q (w 0x1c543888145039a 0x15740f38baa828b 0x5146d489d11286 0xe1c6d0835d16a2) (w 0x10142e585831a8e 0x5163ae87110ef6 0x23ec4e081470d0d 0xd1c0a28dab1372))))) (q (q (q (q (w 0x27ec00c85830b3e 0x101435381330b96 0x1dec3bb8d471bd2 0x1d5c3ae87110e26) (w 0x42c0818d6b0bb6 0x1b3a081c3870652 0x32d20a2c7651066 0x7363bf877b0bda)) (q (w 0x17444fd89690309 0x5140e683d9080a 0x22b2081c3290206 0x106a0c2ce7f0e02) (w 0x37cc00a8347894e 0x14a41d08a170e36 0x40a0c2ce7f030a 0xc0438295065e))) (q (q (w 0x1dec0e68e088207 0xd7c1cc8102865f 0xc14a8329065e 0x28643178a128207) (w 0x18b44d342959c16 0xa5614a89ad133e 0xc9c66883298732 0x1884578875d0e22)) (q (w 0x2672081c0030206 0x1c4438a8ab501da 0x267423f8cb481db 0x242a193c8810ba2) (w 0x23ec47c88fd163a 0x22fc3c5435d9212 0x175435b83e90bba 0x269c4cc8e750e62)))) (q (q (q (w 0xd864d289ad132e 0x2fd4413807b1915 0xccc439836f11c6 0xfa4162437584be) (w 0x26fc4e38941058b 0x1ec6ab437586ea 0x8dc1cfc30f06f7 0x277c4d988d70e2e)) (q (w 0x8dc1bd43ab93ae 0x27044728bef0e2e 0xd841d58375147a 0x171c2c1835d1ba2) (w 0x14a4345841f08fe 0x368438d875f0efe 0x101410882070432 0x2a9c1c3838f052e))) (q (q (w 0x1d7419381810216 0x40768ae1136e 0x188400180870206 0x21c00180ed0eba) (w 0x600183990206 0x21e67c87151b5d 0x600181030002 0xe2ae87470531)) (q (w 0x29bc42f843b056d 0x5f412b87d10b62 0x3b60a387470472 0xa081c3db0795) (w 0x97c07941818c6a 0x18ec33d40f39002 0x6467098190852f 0x3ce11b8c5d01e5)))))) (q (q (q (q (q (w 0x242a0a9c3d902a5 0x341a14cc92f03e6 0x19546ee42b78d16 0xd762148c3e864f) (w 0xbe07582d7005d 0x334444b87191b71 0x7cc67943618d36 0x1044209853886eb)) (q (w 0xeae65a877a86f7 0xf0e35b825f10d9 0x5264fb81490299 0xd420a6c0771389) (w 0x51c68c43cb9cc2 0x45c08787b087bf 0x2d7411f8e668823 0x104e3348af8847f))) (q (q (w 0x117e25b84b50be9 0x217c41686010a75 0x11be007841a88c7 0x11d64e086311371) (w 0xb3a23fc43f1661 0x49c20742cf9a6a 0x123402e84828923 0x5960b2837c8b17)) (q (w 0x27ba2d6c55f19e5 0x140400745ef822a 0x14644f345f389ee 0x6ee36681ba8a33) (w 0x2b7c37a83670c11 0x18060f3817c86cf 0xc3c52a46038282 0x19de1f68b4e8c47)))) (q (q (q (w 0x40a0b2c27d02c9 0x25ca13ec2b50562 0x213233dc97f0c7a 0x5400786838032) (w 0x1b161c289da8d0f 0x32942d0859d0d05 0x21ac28f849b154a 0x159c5198a53142a)) (q (w 0x295a341c7950f26 0x1d6a341c683070e 0x292c06046c795ca 0x239c2d183f303c6) (w 0x24c40f381f112a6 0x28fc09a869b1a8a 0x5fc727817b03ca 0x22c445487db111a))) (q (q (w 0x270c4d48d7d0102 0x19f450a837f0706 0x167434346c9930e 0x1b4e4408d05177e) (w 0x167434386a10209 0x142436985c70b42 0x296c5198a530d92 0x1cd43c687950f26)) (q (w 0x2434341838714ae 0x1a0e35f8bf8820b 0x276c51286c50209 0x1a1e10885ca820b) (w 0x1722362c2590f81 0x124429445c98b3e 0x12c405344918a62 0x291c4928a1c814f))))) (q (q (q (q (w 0x1c2429c44b19476 0x1192262c4c7098a 0x131e2a6854f0b52 0x144a29cc7411ae9) (w 0x1b2624c849f1146 0x1b242848cf91bf5 0x171c364c5210eca 0x67a369c5cb040a)) (q (w 0x4fc4f746d9856a 0x15dc1d48a768dc3 0x1dec3b285210a56 0x1b4e36985cb0eca) (w 0x2882285c50b0d91 0x1b1a364ca2919a2 0x8ac39246e383e2 0x5c36c42298452))) (q (q (w 0xf5e1eb877e8db3 0x167436946e78d46 0x1d563958d208e03 0x1d943b7c4050ef5) (w 0x1dec1d98b2c8f07 0x1b1c458806f0f7a 0x4544f489770eb6 0x1be56189bb0e56)) (q (w 0x1b26322863f0d91 0x159c2e8850b1419 0x167c4a581e700de 0x28ac39a86c90da6) (w 0x4141c28387120a 0xe0c4d0876506ca 0x1e4c514406f8e02 0x1c040378928820b)))) (q (q (q (w 0x1d946a380010f06 0x142e227854880df 0x1b2628f849b1cad 0x84440289fb094d) (w 0x25dc1f286c907b2 0x2e8420b4783802e 0x9bc4358ca515fe 0x1bc28f83e50936)) (q (w 0x1dec03d8caa8f43 0x864202840111be 0x328438b89fb0ffa 0x14ac55a810b01f6) (w 0x18fc4dd806f04de 0x148c51083871456 0x4545b889288e2f 0x10bc72b47ad8216))) (q (q (w 0x2c1c3bd83ab0e36 0x1c5c3c98a290bc2 0x26845158c3104de 0xe1c3d089bb120a) (w 0x2d7c170828e8e2f 0x1c5a170c2370102 0x1bc000837f0f06 0x328c2d081848e2f)) (q (w 0x1e86515851f0936 0x168461a8c6507f9 0x1d4c28f849b030a 0x7945dd810487fb) (w 0x159c32480810d8e 0x1ee64d08d01141a 0x159c5068cc31cd9 0x1cd44fd81e50d8e)))))))) (q (q (q (q (q (q (q (w 0x1eb41c387a10e56 0x135426789bb120a 0x28a23e0c06f07fa 0x2684310864506c2) (w 0x237c7208a0c8f8f 0x1ee23e4c07b0102 0x1eb439587350f82 0xe1c3d087c71376)) (q (w 0xff448289a10f92 0x1c6c16747a180de 0x1a9c3bb877f0e32 0xff43d08e7f1942) (w 0x1bc1bf87830e2e 0x1bba037c3830002 0x168428542cf89ae 0x23344f588ce87fb))) (q (q (w 0x22c43ed89ef1906 0x1684664450b8eb6 0x1e8603d8d388e2f 0x33d420b8aff1649) (w 0x5400c800f13ca 0x28ac31f8a208f5b 0xe1403747b99342 0x1f0611b878080df)) (q (w 0x1f1e266801508c9 0x64253841707c9 0x1f26282883f002a 0x1f2474e89690a25) (w 0x17a42e589fb0b3a 0x168469547ed842e 0x1c044408e9a901f 0x1fb610b87ed0e2e)))) (q (q (q (w 0x1c0474c8d030029 0x1544103816c9043 0x20be00984a70e2e 0x1bc417851f1041) (w 0x303a410c7010fda 0x20ce3bb882f8e22 0x5b2410c86b1041 0x4422484d8012)) (q (w 0x153c2b685ae90b3 0x1e7451c486d8a96 0x58c20b487f94c6 0x840bc488582d6) (w 0x8f42ef48ad82fa 0x22fe73f8528847b 0x3632460c3bd1c01 0x12430348c58cae))) (q (q (w 0x126111817d008e 0x88e20c841b0a91 0x181e40787c90ba1 0x1f2628b859117f5) (w 0x186a357c3330d5d 0x1d3c22a82270456 0x44dd461b92ee 0x103632f840c9193)) (q (w 0x1e344bd88211329 0x232e00680170f2a 0x338a467c665180d 0x8942fb48e38d36) (w 0x2be44b948e58456 0x8ac11286210c62 0x994221860891cf 0x239c61346098e8a))))) (q (q (q (q (w 0x198457c48e78bfe 0x78a474c22b044a 0x131c232854509b2 0xbb435b885d11d2) (w 0x4c00680170876 0x22fa2a2c51f0bfe 0x152c478c5a70b52 0x214c69283e10a8a)) (q (w 0x239c28f81ff072e 0x3447b839b140e 0x25ea2a2c013002e 0xe5c4af490d8f2a) (w 0x2b7c2a2885501e6 0x22a4453882b10ea 0x239c3a2875b1162 0x3447b839b140e))) (q (q (w 0x281c3958013002e 0x5c4348a8b0736 0x24f447b8013001a 0x245e6b9801a8a8b) (w 0x257c48dc39711ed 0x22a443a88b101e6 0x239c3ad88a715be 0x49448b40f38e8a)) (q (w 0x4c00680170216 0x107c5f58856922f 0x60c2988d7f00d6 0x245c009800d002e) (w 0x1ef442480f312fe 0x26543ad88b1115e 0xccc3a2800111ce 0x3ce47b893d03fe)))) (q (q (q (w 0x3cc48bc39b1321 0x1cac48b40f391ee 0x3ce079891791ee 0x239c3ad825f16f1) (w 0xe6c1cb8a0710a6 0x23dc009800d002e 0x245c07981350e8a 0x23da079c5450666)) (q (w 0x16ac4bb45458736 0x2432473c72b11ce 0x23dc3c689950fda 0x151450380f311ce) (w 0x3ce0098017001a 0x25ec2b088cb12e5 0x5c00088690fda 0x232e47b8013001a))) (q (q (w 0x3cc465878d1329 0x232e3328af881e7 0x3ce07985451321 0x3cc2a2c38510dd) (w 0x23dc009800d002e 0x239e1c6896281e7 0x14ea079c8f701e6 0x127c3b54917887a)) (q (w 0xad43a582150452 0x20ec21249238a3e 0x8ac11288ca884b 0x205c70a881a9077) (w 0x1d1414b48cb8666 0x2bc4498c893052f 0xe3c44f838710de 0x4c006839910a6)))))) (q (q (q (q (q (w 0x1964498493d802e 0xe1c44f886f127a 0x4c0068853071e 0x2652498c399002e) (w 0x1e5c4bd826f0f1e 0x3442a8931071e 0x1daa498c013002e 0x8a415a89230b3a)) (q (w 0x1e0a114c74b0a3e 0x21a41c782290e02 0x5c41cc88530006 0x224c437862d01e6) (w 0x1e5c4bd8d6b070e 0x34498883b10ae 0x172a001c0170026 0x81c5de476b8ede))) (q (q (w 0x20ee2d08c348f07 0xc429c793140d 0xe0098017001a 0x1d4c0b483f306f9) (w 0x24c63a585489247 0x168c2a7839b02d9 0xc20d84191262 0x127469e83870e96)) (q (w 0x24c600184a3092e 0x1e3c42d485390a6 0x12744298ca10002 0x214e00184a3092e) (w 0x2ec249ec6651605 0xb4665385fb05a2 0x19a4a3c5a100cd 0x4531494f8b3a)))) (q (q (q (w 0x257e3238a5e92a7 0xa7e241829f1605 0x12dc1288033090d 0x258658185f505aa) (w 0x14b24b2c50f1469 0x337c08d4973824e 0x46e1b28005183a 0x25e64f2800f10a5)) (q (w 0x25f627f88d90032 0x20d24bfc45b0d05 0xb3615382cd05aa 0x17d2078c33301e1) (w 0xe524c3c65f0d3a 0x10fc342498f8b4e 0x5f2342c74704be 0x99603882650f7e))) (q (q (w 0x212a1bac55906e9 0x167445f47bf8076 0x267628f85a11097 0x26ae26b84db0a95) (w 0xbf2226c0810899 0x116c5cd42fd9b82 0x159c36349b38e9e 0x159c4a249b78102)) (q (w 0x3a40ea80ee9387 0x7562ea897081d3 0xd324b7c5d712dd 0x31324e2c115077e) (w 0x331c37849cf8a46 0x279e1db86c493b7 0x109a4f9c6490f85 0x8dc0ea44278956))))) (q (q (q (q (w 0x27ec0c2826e83ab 0xc7c10888210e02 0x147c29580fb0936 0x28062ce83949043) (w 0x39fa505c5631885 0x11545924a158b4e 0x25ce2178972947f 0x175445a825f15c5)) (q (w 0x108c4654a418c52 0x1d1419986891482 0x295632f8c069497 0x2e9a1c9c3d30725) (w 0x1a946cf4a5d8b46 0x11fe2ae847e94cb 0x3a534c1550a9d 0x26e2538caff089e))) (q (q (w 0x1b343218e2b0992 0x31dc5e4853a94ef 0x14c253cc14710be 0x13ec6394a8b8866) (w 0x44e544fb8a0a 0x2ad4216893c9523 0x36a49ec7150e26 0xb144e040db8602)) (q (w 0x19644cb813f137e 0x23ec1cc8dad0cca 0x271c3a5839b0eba 0x29c42a742c58482) (w 0x21ac57785a70603 0x2a444dd46598a3e 0x58468889309563 0x271c4a0865915aa)))) (q (q (q (w 0x1d2c28f8241058a 0x272c46489b912c6 0x19662838dde858b 0x1b6c0b381610445) (w 0x24c600481328447 0x342c30784650a56 0x183e28f874b0a9e 0x3444559c31f0a55)) (q (w 0x147c2ab8d670c1e 0x26ec162846902e2 0xe6c47d45579522 0x33046a245578aae) (w 0x183e28f85291a22 0x351255fc64d180d 0x147c2948c070bda 0x155c54889bb1396))) (q (q (w 0x2a444dd85570c1e 0x155e16284691396 0x2a4627c850318e5 0x26f4162846904dd) (w 0xb162ed89cb0aae 0x147c0c288211a15 0x79c2c648218e02 0x2ac43a588208b1b)) (q (w 0xe6c4e582c5137e 0x2a42162c557137a 0x155e2e585d10b3a 0x4fc558c88d02ed) (w 0x2a443c1894103ce 0x1d2c1cd88fb1402 0xe6c55888fa95a3 0x250431b88d49563))))))) (q (q (q (q (q (q (w 0x2ac40f281e703e2 0xe6c47d8ad1026a 0x2ac610885568c6f 0x359c4e083e91681) (w 0x29bc2ab82071282 0x2ac448f86370fa2 0x23ec1cc89970102 0xb1231bcdad0736)) (q (w 0x18dc4dc4ab18f1e 0x1d7455889c70cd6 0x6046d646378e96 0x19b433589971372) (w 0x27045c6839b11f6 0x2ac631b89bb058a 0x2be46a78b1b1155 0x20ac463878b0d6a))) (q (q (w 0x2b461f485990f4a 0x341453e842b130d 0x14245688941040e 0xe6c47d82c50ec2) (w 0x36bc38a87131b5a 0x1db439e8daf127a 0x6044dc825f058a 0x23ec4cb8ab11b5a)) (q (w 0x18dc4dd89c10736 0x81c68249878732 0x20ac5cf894114fa 0x2c7c35a8619110e) (w 0x1e3c4e38509156a 0x261c3ae89bf0e2a 0x36b412f81811372 0x26ec5588399132e)))) (q (q (q (w 0xe6c3b688fb0c6e 0x2fda30cc9c1058a 0xc6c36546379192 0x340c63948878dd2) (w 0x26fe5d6840a930f 0x1bca19cc3390d89 0x1e441624887910e 0x1b0459149c19392)) (q (w 0x271a53ecbad07aa 0x1d24162878f1aca 0x27244e089bd0c32 0xc6c5b780c88c33) (w 0x26f456c85568193 0x2e442148c728aaf 0x270628f89b3147e 0x27064e08bb51c45))) (q (q (w 0x227c45f8cf71401 0x26cc4cb82751cbe 0x2e1c324874f0bae 0x147c4e089b908ea) (w 0x15bc39242758c42 0x3fe07d80ff0a9a 0x296223ac74f12fd 0x227e73f87258d3a)) (q (w 0x27f453b89b31095 0x26f413a89c71c56 0x36a13ac51f0f2a 0x1c43d440db89be) (w 0x1d2c61a407180f2 0x212e34f8a5889bf 0x25fe24f859d0429 0x26f24e0c7951379))))) (q (q (q (q (w 0xba4fec8c90e02 0xbe18c82030196 0x232218cc09319b1 0x12542764a3f90d6) (w 0x29de3ca89c889db 0x26f44fe8a3f130d 0xb1453b48c99192 0x3152464c8c90eda)) (q (w 0x192c23a4987865a 0x27f654885c688eb 0x34fa05cc2d70171 0x10b456b42d788c2) (w 0x289e1968a2688c3 0x23244e5878d0c31 0x271a51fc9b91193 0x18643ca87930aae))) (q (q (w 0x18663ab86188aaf 0x1062548c12d1cdd 0x137c2ec821b01f6 0x106630c8a768437) (w 0x176630c89c11391 0x29de2b387d902fd 0x1f446a8219103d 0x29dc0358081132e)) (q (w 0x4452e894103ce 0xf425a84bb0266 0x6a424a810b12c6 0x155c1f288fb08d2) (w 0x176456386191392 0xf4457875a807b 0x23ec46489b90ace 0x2bec39a82750aae)))) (q (q (q (w 0x126428f8495117e 0x351201ec6191392 0xf448f83e50972 0xf630c89c917ee) (w 0x7b446a84fb01cd 0x159c4a089ef03ca 0x28fc02c816700be 0x9d42ab88fb1522)) (q (w 0x1b2409a84990216 0x155c28f88bf15f6 0x125430c89c90e6a 0x2b1c01e80fb0932) (w 0xf630c89c91382 0x15da073c0111261 0x31ca07ec52901fa 0x271a13ac59d0b42))) (q (q (w 0x272a27dc79313fa 0x9d43c684fb0da6 0x272401e8419137a 0x86c563403d8c32) (w 0x1bb213ac51f1a22 0x131220cc42f110a 0x2ddc0ed44c38986 0x13161a1819306fa)) (q (w 0x24a201bc037097d 0x26ec27dc905022a 0x12c62588a608aaf 0x12fa2ecc59f03b9) (w 0x1ea2055c4350156 0x2632364c137027a 0x1b4e112800311c6 0x105a40fc78d140d)))))) (q (q (q (q (q (w 0x2172464c5f916b2 0x2324127885d90a6 0x2356001898c9193 0xc8619085671419) (w 0x59247dcbf31456 0x1e6451d41658ea2 0x297a3ccc79f146e 0x39fc2fa479f90fe)) (q (w 0x26bc4af8a1a90ff 0x49c24e491f97fe 0x10b4425449d823a 0x203e10c880e9097) (w 0xf5a498c11519cd 0x19842fb43d78d5a 0x263411582250d36 0x14c08d40038006))) (q (q (w 0x112c2d68369115a 0x22c43ed882b028e 0x18417d827e8237 0x18542d884e10ea2) (w 0x89647488d480c3 0x23ea053c2c9014d 0x1d1c156422b82e2 0xb263258682855b)) (q (w 0x29a217dc525129d 0x1cbc46044e18a4e 0x16b638888c48a4f 0x11fa111c74f0445) (w 0x1d14520447f8c6a 0x1ab62ac888e8d07 0xdaa235c33308d5 0x129c3d6436b8e8a)))) (q (q (q (w 0x130e3a184c28f5b 0x752226c6350899 0xdec4fb41d58c52 0x23063988ac8911f) (w 0x17ba0a4c37b0291 0x1d141b3437b8e56 0x17be31a868486cf 0x9921e1c62f0785)) (q (w 0x7a45ea42658286 0x8fe398823e83d3 0x2942024c6250091 0x291a342ca1d0c62) (w 0x2982462ca510c4a 0x2942322c9b10c8a 0x19da315ca610c56 0x65e3b48bad032e))) (q (q (w 0x173233bc2171a09 0x1c92474c5b514d6 0x18fc4d847258856 0x2b9c58f48fb948e) (w 0x287432489b09283 0x27fc19588d0929f 0x28bc45a8a3092bf 0x26360a38a4892c7)) (q (w 0xa2215ec2bd0bbd 0xefc549499798c6 0x56c44e49b98e5e 0xe8c1b649bb82aa) (w 0x30045e843a5874a 0x844b849bd8d36 0x2c1414588cb004a 0x1754199825f0506))))) (q (q (q (q (w 0x168c2e54021846e 0x152427f8464804b 0x1c4424a85c715d2 0x134426544658e36) (w 0x188434d8c8f0dd6 0x1b4447a832b1c52 0x1b4600089b08997 0x2e2a44ac8951039)) (q (w 0x29845f68a5104be 0x8dc5238a551ad6 0x27061cc89b09197 0x924e3c6411a39) (w 0x16d409f895b1532 0x27de28f88be93df 0x232c523880f12fe 0x209c3ff844d16be))) (q (q (w 0x272c19989ef06de 0x2040c08a2d071e 0x17fc1cd891508d2 0x203e4e0825f0e8a) (w 0x1dc465c88308d5 0xa0c1b7828b104e 0xccc4bfc629046e 0xe3c6d789cb148e)) (q (w 0x31bc08b846a93df 0x220c3ff8823159e 0xe3c16249fd904e 0xe6c4f78914858b) (w 0x28744e0825f0e8a 0xccc16249ef901e 0x270412f874506de 0x2874366893c947f)))) (q (q (q (w 0x27f452389ef101e 0xe3c4e58a3f0666 0x24f64e0839b122a 0x353c21680310819) (w 0x29845238a1d0962 0x272c19989fd127a 0x1c4c38a8a3f071e 0x270414085b513de)) (q (w 0x24f6407839b122a 0x1d2c5008cdd0f05 0x51c09f8a2d12b6 0x203c50e893d026a) (w 0x2942407c39b122a 0x3a0249ec80f154e 0x14ac29884b50a42 0x24e410885d113f6))) (q (q (w 0x3c24f7c10b022a 0x338441f40f18aba 0x256c2d182230f06 0x8640788a2d0a72) (w 0x29bc3ff828f17da 0x27bc63788171036 0x190411b87311ace 0x35ac1628a470666)) (q (w 0x2044078a51132a 0x24544e0893d143a 0xe1c4f140f18736 0xe4a078c0f10447) (w 0x42c6bf43938cc2 0xd8c1c985fa8f07 0x93c391871f15f2 0x265442d8ac1151e))))))))) (q (q (q (q (q (q (q (q (w 0x33e2127c42d139e 0x4ec4d843938a42 0x2494246862b0cd2 0x3374216855f0bfe) (w 0x18ae0788a630726 0x14ec4e587871509 0x1254537885f049e 0x17470284670fa2)) (q (w 0x17fc3c1862b00d6 0x298c2af81470e86 0x93e21d8a2d01e2 0x18ae37a87890a75) (w 0x1d6c453844b10be 0x10ec1278a75118a 0x157c0a387430bfe 0x93e51680f114c6))) (q (q (w 0x217c0a3862b0895 0x17fc462875b114e 0x298c3a18a750abe 0x16f42e5444b81e2) (w 0x16f60788a630a42 0x2734315c3e912b5 0x16f43c1c5830b3e 0x1d6c453814719ba)) (q (w 0x29d42af85ff118a 0x16f60788a630e86 0x3c4531855f0f05 0x23143ad88a70b8e) (w 0x1d0c53a855f0bfe 0x1e0e2de80f114c6 0x38123c4c5bd0b8d 0x1a3c2238023004e)))) (q (q (q (w 0x1f6c2ea85e30bba 0x1d6c45488751162 0x3812013c7430abe 0x107c242806b1d42) (w 0x22c43ed8a5b004e 0x145c15685bd0896 0x229c42f81470a7a 0x157c2ff88c50eb6)) (q (w 0x1e242c1874314ea 0x9e52380f114c6 0x10a44a084db03b9 0x9c530866f0906) (w 0x1e242c18add1362 0x298c52385bd0f06 0xf0c530402781e2 0x120c33486611362))) (q (q (w 0x9c216839319ba 0x3c4531855f049e 0x9e51681470e86 0x1be437d85891641) (w 0x97c1c589b0849f 0x28ec39589cb049e 0x112e3ca8a3a849f 0x3392046c0930119)) (q (w 0x1be43ad45bd8df2 0x177642f88af0a7a 0x9ec2d880630605 0x3a8c35e40638c96) (w 0x353a13dc72b160a 0x77442d85210076 0x123424484f708b2 0x10b472982eb011a))))) (q (q (q (q (w 0x1424225408d8e4a 0x343a35ec645129e 0x7741a187690a42 0x1d4464f8b930572) (w 0x1c9442585d7132a 0xe4c24781dc8df7 0x188421687250d7a 0x29444a788fb0c8a)) (q (w 0xbf2247c9b10c66 0x11542eb86ed0df6 0x1fec14542fd8e9e 0x121c2c1806b105a) (w 0x13dc35f806104ae 0xe4c0ee40619b62 0x157c0a38061090f 0x234392822d122a))) (q (q (w 0xbf45168e53085a 0x123c4d886fb13c6 0x1c9424340618bae 0x22aa030c06108a2) (w 0x216a046cd4f1552 0xb5404685231bd2 0x1164729842d0bea 0xa7a046c5d7132a)) (q (w 0x175c030808d085a 0x2362c4853c80c3 0x268217ecb930209 0x274c69b83e91682) (w 0xa4419286c31296 0x287c5148def00de 0x20ac4bb87950f26 0x288c3128c6d10f6)))) (q (q (q (w 0x1a2c3bd876705fa 0x5340bf42fd8e52 0x12f4359414d82f2 0x2d6c1b642db85b6) (w 0x121e3a38a6f10be 0x174221ac4350a61 0x192463e44bd8a0a 0x19161038abc8a0b)) (q (w 0x18da35ec1410a75 0xf630c89c9007a 0x186603e81ed18d5 0x24ca31bc1590305) (w 0x129c53844d989b2 0x1c963b483b08df7 0x265a3c1c6251445 0x1e2612c882b1002))) (q (q (w 0x287a407c4070ef1 0x252a416ca2d1d3a 0xf1401e483f83da 0x212e56d8d46878b) (w 0x1bc426a861f0ce9 0x328417f84f91776 0x1d9418d82f91aa2 0x40c13e86a10e22)) (q (w 0x2af456188971bb2 0xe2c1e989770efe 0x1e344164103807a 0x1e0a17cc1050f2a) (w 0x1c4451087b900a2 0x225c6ec83db04fa 0x1d5c4bb83d31586 0x20c29c40518c42)))))) (q (q (q (q (q (w 0x24a43ac8051007a 0x81c4a5813f0422 0x274c17c8217120a 0x1cc5e1405180de) (w 0x2f5c0bb85830586 0x2b3c3ec87eb154a 0xdec41188290456 0x1d5c08a85390f6a)) (q (w 0xbf2039c3e9027e 0x1d5c11583ab083e 0x2682041c77f1bb2 0x31ac506807b1a6e) (w 0x1ca436180830c32 0x1d9451086a11942 0x2b0c44b877f0e22 0x2894039803d07a6))) (q (q (w 0x84449481e513d2 0x4fc57b821911be 0x85c48282071296 0xc6c03789d305f2) (w 0x14602889770522 0x21ec3de8b5717ad 0x1443ca8a1e80e7 0x14246a04051820a)) (q (w 0xc2c05182ca8107 0x21d434984a10466 0x4163c68a2c8147 0xf4c01e423380a2) (w 0xb0e3c98a6084fb 0x1d6a165c37f13c5 0x1f6453788af114a 0x23217ec73b0fa2)))) (q (q (q (w 0x182046c1470e76 0x14dc04640618c9e 0xbf2046c85f18ee 0x251c00a437b8f0e) (w 0x23445343d385f6 0x97c09d824f0eb6 0x23651d81470e76 0x93209dc3e905f9)) (q (w 0x2f12126c5d70c96 0xcc41b182d307de 0x229c41589cd06da 0x28b40a389951162) (w 0x93e1f0838d122a 0x2f14528824d07dd 0x21940c0853d130a 0x22946bf8829143a))) (q (q (w 0x93c3ad86f914ea 0x70c39d899507c2 0x157c0a38211025e 0xe3448a8c2d145a) (w 0x64c1928984849f 0x23bc196898487b7 0x102c1ed895b0f42 0xbf410881bf132a)) (q (w 0x28b42af8147025e 0x93c1c68915185a 0x123c63389390896 0x18aa29bc9b10596) (w 0x93c29b840b07b6 0x4bc2258211037e 0x26c44ca8c671272 0x1f420dfc2cb091e))))) (q (q (q (q (w 0x157c0be8c6b0b7a 0x1ac04084b0849f 0x1e543c9824f1012 0x4fc39d855f0b32) (w 0x1fcc29443db87d2 0x28742b383c28963 0x26cc38b8a6114a2 0x2f0425881dd177e)) (q (w 0x147c39d838d122a 0x12c44d981dc8787 0x282a258c51f1782 0x12c0308a1d0276) (w 0x14cc2588a3b0aca 0x24544ad81e7027e 0xb2c24781bf071a 0xf6c51640619362))) (q (q (w 0x24544ad81e700c2 0xb2c24781bf071a 0x9c04640619362 0x28b42af8181143a) (w 0x256c09f83c2804f 0x9c225838d122a 0xe3448a806114a2 0x9e4d882cb091e)) (q (w 0xb5a030c51f0359 0xcec19c408d82b6 0x6fe1c7803c8277 0xdbc4fe80871485) (w 0x21e0a3833304be 0x21c19ccaa71499 0xe6c0df86d51222 0x1cfc50c8399135a)))) (q (q (q (w 0x17442ce8b26810f 0x21c51487170b96 0x1ec409433b9432 0xb1c1458e910787) (w 0xa0c25289fd12ea 0xccc12f88730042 0x18a439e838713be 0x26b411b873114a6)) (q (w 0x36bc52183990672 0x1efc14f43db8e96 0x10ec2168d4f15f2 0x36bc3898715121e) (w 0x27f44328a430cca 0xd2412f836f1052 0x51c3a38333135a 0x28a41c389df0672))) (q (q (w 0x28dc1cc891107b6 0x6fc1cd8a190676 0xce612f897e853f 0xcee3c88001148d) (w 0x353c20680310911 0x29421edc66b085a 0x2d5c637444b8f22 0x243c21d83db0676)) (q (w 0x208c4148acf10ca 0x2b8438a87130692 0x351c225433b8666 0x51c1998af5125e) (w 0x2be401d840c87b7 0x1036335842d1a9e 0xccc19dc33b0f9d 0x2a9c4eb8a3d131a))))))) (q (q (q (q (q (q (w 0x1c4c38a840d0e66 0xcea258c34915c2 0x2b843998333028e 0x1e4400089e28677) (w 0xa7c1cc83870676 0xf6c0fb433b837e 0x2b8438884b10676 0xa7c1cc8387154e)) (q (w 0x1e4436841f7837e 0x820fbc39903ee 0x27f458683051632 0xccc12f84a50c52) (w 0x26841b88a230e62 0x1ccc20681f71442 0x2a9c57087130e2a 0x6fc14f83990692))) (q (q (w 0x3a444ba83c283ef 0x84145867d0582 0x21cc252828313fa 0xccc39e82370c52) (w 0xbfc6a6433b84be 0xbfe1ff86eb0de6 0xa7c3358c0703ed 0xfd434f883483ef)) (q (w 0x28321e1c3ff07de 0x100c53e43db980e 0x26e440c893087ff 0x16f6398833a8a6f) (w 0x194c32f8a131422 0x45068c070c33 0x187e50e8399133e 0x7dc1c389d10f22)))) (q (q (q (w 0x267a0fbc29f037e 0xe1c33689d10c32 0x6fc5068c070c57 0x1d2c5114675853e) (w 0x236c2de8aa70eba 0x288238bc5590cd6 0x301c3898715081a 0xdc23acc66b15c2)) (q (w 0xe643ac8717180e 0x7dc2ac86750cd6 0x7de14f81bf0692 0xc141d982ff0815) (w 0x21cc25280210d16 0x23e4553890b0c52 0x19ac1c388fd0732 0x1c5420642ff8e62))) (q (q (w 0x242438bc1eb0e26 0x240c1cc81bf0692 0x1d6614f839b03ee 0x7dc3ac82ff1205) (w 0x7de14f81bf0736 0x1c4c38a840d1211 0xe641a48ae105fe 0x2af44ea42ff9206)) (q (w 0x1d6614f81f7070e 0x28ba3c1c1ed02ed 0x97c1b789fd0e2e 0x51c4d183330692) (w 0x1ed45538a308f6b 0x1ed63a08241143e 0xbfc1cc8759157a 0xe6c0df829f03ee))))) (q (q (q (q (w 0x167c0f689488eb3 0x23fc45f810b02ee 0x25944fd852b11ba 0x1f644dc89270d0e) (w 0x208c4148a11159e 0x97c397836f0676 0x438a8a13143a 0xccc0a3875d1ace)) (q (w 0xe644cf86190e82 0x7dc17f8759141e 0x19d40df829f0736 0xe6c0df829f05fe) (w 0xe1c4e841f78eb2 0x7de3ac81f7053f 0x4544dc813f1129 0x864493894911fe))) (q (q (w 0xccc0f28211040e 0x1866537853885ff 0x19d619989b9102e 0x1f42356c6ad07b5) (w 0x237435686198c32 0x19d633a8927041a 0x23fc29b855907b5 0x7ec101892711ba)) (q (w 0xbfc50786751292 0xe1c4e883330c56 0xe6c0fb8399133e 0x1dea14fc29f0c3e) (w 0xf6e57084050e22 0x1c5a2acc3e90d5d 0x271230fc29f0692 0x2484315c68b1a62)))) (q (q (q (w 0x19d611b821119fa 0x24ba356c7b513a9 0x24b448e89210676 0x1d663c886ac8e2f) (w 0xefc38bc7170422 0x1ed61c38aa70e5e 0x291c52885bd13c5 0x81c35647b99362)) (q (w 0x29bc29c89510f22 0x1cbc19d8689102e 0x2b3c4dc47bf8666 0xdbc1088823125a) (w 0x28f4258825f0d5a 0xccc3df8a21131a 0x301c5538ae10e66 0x12c63da866b070e))) (q (q (w 0x275c4ec86750eb1 0xe1c55384090962 0x1c5a258c72f0cd6 0x19d61c3872f154e) (w 0x1f646de83750d59 0x26e4357881d07d2 0x26841998675022a 0x1cbc3da84b11332)) (q (w 0x2a9c60383870f72 0x19ac0fb83db0c3e 0x820fbc399053e 0x242443986290ee6) (w 0x242c3898715081a 0xd243978aa715c2 0xe641c388fd11f2 0xa7e1cd81f71206)))))) (q (q (q (q (q (w 0x7dc14f80011229 0x301c482429f8736 0x7dc481866b053e 0x21c0fbc1bf0736) (w 0xccc3a28338810f 0x2a9c19d8a4c853f 0x28a44678a430e62 0x277c1cc89ad010e)) (q (w 0x24441c7803d070e 0x21e1cd81f71432 0x1c044358d0313c9 0xdd62cf8b088673) (w 0x1aec13182e305e5 0x28a2131c3e705d2 0x1e5451b80010672 0x21c52f8a19130a))) (q (q (w 0xba6229848285c7 0x76e0ef84dd03b5 0x3112179c37f0079 0x2cd219cc65508aa) (w 0x21ac00743db822a 0x20ea1f3caa50b3a 0x1d4c1f3840d889e 0x19e432285b287cf)) (q (w 0xf9c24a84990963 0xc432a84148c3f 0x1424661853108ce 0x2c9220ac42f0012) (w 0x1e344ad445188a2 0x157c28581410cd7 0xf40828bcb14ea 0xb54020810b0262)))) (q (q (q (w 0x188423e82db0d66 0x102437886ef17b2 0x19dc2e782070432 0x242848ccf09ae) (w 0x11440378d270e6a 0x2332020c42f082a 0x504301817d1906 0x1d6c45887db0cd6)) (q (w 0x1cd45e5806b0abe 0x37bc0378a750466 0x121431086610126 0x10540208c450c16) (w 0x187c2848d27085e 0xf2020c2e307ce 0x1e340ee41059a12 0x41449c413180de))) (q (q (w 0x1f6c3c6802712b6 0x198453a875b1162 0x2c9424180830c42 0x1ce42f0850900de) (w 0x11c401e40838abe 0x9c4d88a51148e 0x250433786550f1a 0x1354041841f085a)) (q (w 0x1bc2e78ccb09b6 0x1b1a013c55f0a12 0x22c43ed8179152a 0x20e39c855f0eb6) (w 0x23340a087a11239 0xdfc01e811514d6 0x1d6c45887db0106 0x157c39c86210cde))))) (q (q (q (q (w 0x10b4462408383ca 0xc9c01e87070eaa 0xcac337838b1a6e 0x4162f089390a12) (w 0xb2c24787550079 0x1e3454c8939020a 0x1bc2da8365004e 0x2452013c1310bc2)) (q (w 0x2a745e54105870a 0x395a013c06f004e 0x122c04c801106fe 0x18445b584a28133) (w 0x1acc154809908b2 0x2a942b785210bc2 0xe0c0378b1f0ea2 0x142454e89650726))) (q (q (w 0x2642048cfc8133 0x1aca04cc5090ba2 0x2643658887054e 0x127c284806f163e) (w 0x20c5e540998726 0x19144b28a750132 0x9c54e83930ba2 0x1784284806f0b6a)) (q (w 0x9e02082e30466 0x58c5d08a0114e1 0x154400a40838ea6 0x2663a9816b05f6) (w 0x1bc041878d10b5 0x167455240998132 0x26428f83fd094e 0x10417180270ea6)))) (q (q (q (w 0x10632a861a804f 0xfc419286a50565 0x26624a83ed1a76 0x125424c886b0961) (w 0x2872013c2e3004e 0x9c03781318f1a 0x9c3ca8a0e804f 0x1a6c06486f282c7)) (q (w 0x13f4044416b8c96 0x1c6c2ba83af0a5e 0x31c18140898382 0x2eb45e640c784ee) (w 0x9de0fd831b064a 0x262154c38d1229 0x2662808a650caa 0x10041bc830105f1))) (q (q (w 0xfb419280990002 0x1de43b2871b0e22 0x14204ccd3b0d46 0x2640b140518002) (w 0xfc44868b6f05c6 0xa441714099804e 0xb2e0008a1e8567 0x74402f850d01ad)) (q (w 0x1c8418186f106fa 0x327c3608279064e 0x241a02fc6550ea2 0x22cc44e40d78f2a) (w 0x2b1c6888ca514e2 0x287c3a9851f1cb2 0xd2401387950002 0x17c617838505e6)))))))) (q (q (q (q (q (q (w 0xacc18d82b11aa2 0x1a840b180f50132 0x227202fc2e30efe 0x147c68883a1194a) (w 0x9c02f80510f2a 0x1d8c5ed405f82c6 0x4542ef892f095e 0x22ec1a6870b066e)) (q (w 0x1ef440082370d12 0x26645488751162 0x454024823f1cc5 0x269c48e85d503e6) (w 0x2b7c04c89a91336 0x229c3ed87bd10ea 0x15943ad88b11152 0x13dc20340498e56))) (q (q (w 0x107c34586cf187e 0x21ac43b89631a0e 0x8dc08a834d1036 0x268c5188a1f1256) (w 0x21f44c580490002 0xf641d9872b0e6a 0x142024cb6f05be 0x1b0413c85b108aa)) (q (w 0x1265b780490caa 0x288204cc38501ad 0x12404c40d78002 0xb8c02f8163004e) (w 0x19841b0404985e6 0xe0c17181630092 0x28ea024c027121a 0x196c578405f81e2)))) (q (q (q (w 0x58e3c789de8133 0x1841f2835f1009 0x1f4a030c9d319a6 0x7cc0bf8b450d72) (w 0x183c4ea89210ac6 0xf4137823716ae 0x2044e9851f00c2 0x18ec55389d10002)) (q (w 0x275c4ef80991332 0x1860b189e31ad6 0x23f20b1c68f0bbd 0xb5a030c0610736) (w 0x2b3c58b41d182ce 0xe1c030423f846e 0xac659b8c6e80c3 0x282a025c04b0079))) (q (q (w 0xace50e895b03de 0x351449d83550111 0x28b42ab83d91a8e 0x45449c42f98216) (w 0x1866b380608603 0x74a1aac3810079 0x7f40078b2f0166 0x116c2d840b386ea)) (q (w 0x8dc4b841d38d7e 0x161474641fd8666 0x1b046768b2286f3 0x179a153c653054e) (w 0xdfe11b8c6f1a5e 0x2f9a1c0c55d1301 0x10d400743af922e 0x70c0e781c087cf))))) (q (q (q (q (w 0x110429d40b5816a 0x3a5c245415182a2 0x21e20e0c4890b62 0x1d243ae86530f1e) (w 0x1d7432682f6839f 0x17c1cd8907154e 0xda20e7c749039e 0xd94002836d0276)) (q (w 0x46b88a1e8277 0x95612a85d085ef 0xd9400283bd13cd 0x1e3c4ab43ed869e) (w 0x43c889148803 0x342a20ac1cf0736 0x1e5c0e7442f826a 0x24143d5839b1222))) (q (q (w 0xf20e7c39b082a 0xd6c3be44158f66 0xd6e3b285211a1e 0x11ba21ac1471975) (w 0x114627f84f511b2 0x702007c00f068d 0x25e2032c05900ca 0x12f20e0c019002a)) (q (w 0x2dd4392420f841e 0xf761ee803c868f 0x3a097c12f0079 0x206428d400f802a) (w 0x5ea22dc07916ba 0xac2237c8290fb2 0x45c22d42b18102 0x11c66da8c6e88b7)))) (q (q (q (w 0x35141d5812d1981 0x359c1ec8aa719a6 0x24d223ec5db0757 0x359c0e781f30f2e) (w 0x23ac2f28086891f 0x3bc40d88470f2e 0xecc202840306a2 0x27421c877f0976)) (q (w 0x42c20f8e651982 0x74456383e51a22 0x73c030833302e2 0x6fc39885db1ace) (w 0x2bc43108aa70732 0x4fc57a44038a3e 0x24d44ab89ad0ac6 0x6fc19981cf010e))) (q (q (w 0x359c201879700c2 0x158c15844038732 0x100c50682f91342 0x1841998399154e) (w 0x6fc1a480010eda 0x176c6b381cf02e2 0x181a17cc47d091e 0x12ec07444038432)) (q (w 0x34447328439013a 0x23840e8827507ca 0x271c311894d060a 0x206c53787ff0a72) (w 0x8dc08a8c6f102e 0x268c495851f0102 0x188450f8a0f146e 0xeac5538af104de)))))) (q (q (q (q (w 0x403083330732 0x73c0b881bf0692 0xbe42ed8d6711aa 0x2a9c1378a2e81d3) (w 0xbe60df83491ad6 0x359c6b587971485 0x92074c0e905f2 0x1dc2384025840e)) (q (w 0xfb41b742f9822e 0x1cbc199882b0f7a 0x29c03e80868757 0x1f140c787750f3a) (w 0x7c00387a30fbe 0x6d409f81390286 0x22f40bf817915da 0x20743de87d90f76))) (q (q (w 0x1cbc4dc83bf0afe 0x1841998365000a 0x73c0f981bf022a 0x359c46a8274803f) (w 0x168c29c8400814f 0x6fc0e78061014e 0x1e3c51440a79ace 0x26e440b8a6f014e)) (q (w 0x6fc0e780610666 0x16e41bf40a79ace 0x1840df8333022a 0x17c31c814b039e) (w 0x52e5538a0f01d2 0x8840a58d6b145d 0x3a402f80a7143e 0x359c3ce8a18814f)))) (q (q (q (w 0x2a9c0e7801f0ac6 0x1e5c6b38a60803f 0x7e07480a7003e 0x7bc15880991361) (w 0x48442d81d112b6 0xccc523852b0216 0x28742b18061037e 0x147c0e780e9154e)) (q (w 0x3a449c8d6b0936 0x217409a82d68133 0x14ac085812108e2 0x26b424d85630102) (w 0xccc49a82e31486 0x147c0e78061037e 0x11c2053c3991ace 0x1e74053414b8102))) (q (q (w 0x26600f8abf0132 0x74453785391299 0x484637889d102e 0xe6429589a30216) (w 0x24ac517851f0936 0x73c03081bf0666 0x39942e840a79ad6 0x2a9c28f85290936)) (w 0x18f8422 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,139103590490275),(2,1491011),(3,1805979735667294212),(7,981900731069595794),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,136904700510237),(16,287233524986002379870711488553),(18,15101255839),(19,1013410529593393224),(22,128450877253388956818538501),(23,62871669742819338093822097),(27,584376917884737610024945615016),(30,1474612),(32,1085494517279514710),(34,56830500705233119050761780671291883527),(36,1139511319159767112),(37,8412152194057900466201),(40,16980295801),(42,129659876868988179732037639),(45,7261949422343466637973225424478281),(47,138555176222816),(48,16711999542),(49,596759038545247553771170816135),(50,70126220915305778919956615),(51,1108007568553951367),(52,124825391300854247923982358),(55,16980385975),(56,14647043593583743614985),(57,13171921091074848120885),(58,36573216047056474777821209),(65,68010010372119423368839315),(66,178283314408939000453610389508),(67,16711024712),(68,5091471663011341809089660205564044),(70,1040449725516685447),(76,1121523315237462102),(81,69288544868722721246115820953237954577),(83,9187519003381010792476),(85,1062963875027230853),(88,6936754982421794029701),(89,41543263486129594965541750688483278981),(90,61964495758257750625460372),(92,918838238302544004),(96,1085471976418697361),(97,93096623248321160916934676),(99,71938096854073946101915783),(100,1139543212245262498),(104,67103020661321796974485639),(105,26599578012717785949642777),(107,139103523487844),(109,131402243891334),(112,1116992774421545013),(114,136904230830134),(115,810733705035423879),(116,16980582631),(118,39549238965584192134316546891953938440),(120,138555177050236),(121,10939588632),(122,9335137994714801209506),(124,126033542186047456325828627),(126,619037123106298518987569537158),(127,74357276821027540949966995),(129,626472622171562597210433175604),(130,138550747037720),(131,1139547611097505960),(141,7646768028665764856098722242854937),(143,8412697195593711812805),(148,125907571744921),(151,10537312308),(152,138551887863880),(157,6287839163020111044943508718927876),(162,139103859155163),(164,8052963399303364421297108674666500),(165,2048741269480584727788373311406100),(166,8296198800915111078599154133573652),(168,103366625961301252696891399),(169,1139543207748821149),(171,74357830281905344559308966),(177,881448370989392170525762625572),(178,8523251546600273862791),(181,9335137995816192049314),(183,1026932878649893001),(186,2941239),(192,3800421132487614603289),(194,9335083945472294289560),(198,389329884951174371177438964367626783047694),(199,9187519005580706111645),(200,626473221542612510257459929129),(202,8080394567646874599564),(203,8080516178032094101661),(208,1013409432498028692),(209,2393557084698662332589892580884502),(210,11364140209238465486898),(211,1004404982089474194),(214,125358420099272),(220,11363757332347545362452),(221,139104396026025),(223,2039860),(224,131956026753228),(230,139103859155132),(231,16711999512),(233,8892375605649576943782),(234,31133566403653505653219348),(235,9150634525732254580777),(237,7637807818416556556438),(238,1135026966690889852),(240,16710549528),(244,386578382959305066761281567924922548912145),(245,136905708413157),(250,3247018808627060711455),(251,136905371811912),(254,257522057164172480027539349524),(256,1040449724912705683),(260,11363649242107862032389),(263,123708816728209),(266,9187514498681872695496),(269,9187478466033005797508),(270,139104395829405),(271,132506252320921),(273,138555176222774),(274,15369576611),(276,76171514150221969146577059),(277,1117010368754556953),(281,14362288214),(284,217896187293743957622208512008),(286,881448370804924729788666847237),(287,15385052987364376748073),(288,136905372655817),(289,51509734935509093791522631834990166022),(290,6004316231099598000573751083728900),(292,217895582757038166813528195080),(294,1085494519158710445),(295,2454463747326663160739470982168584),(296,810742502202318980),(297,1026915284316102788),(298,9335133490567028736160),(301,2150190453584585897409895756611588),(304,812120101089506725772176728089),(305,8620910540316193182620555850170415),(306,2393579375478051402244477753171975),(307,10846928735012546469894),(308,10847144917140509089798),(309,10847144912193109417990),(311,1139536065151434932),(313,16711442486),(314,136904097587362),(315,8892127869733161902228),(317,51177732271744540592822693277680771078),(318,16980090932),(319,819750800968704134),(321,10957829906074121445417),(328,139104395575458),(329,11363433064927097757716),(330,1080990367829262441),(331,4169428086949006450729),(332,8486204919017993150497),(333,1544798997779505174),(335,31133566345106709893292054),(336,13872496534515737878569),(338,37480611392548597034950684),(339,9298280541963484004527),(340,138550612819992),(342,12617996333166656675859),(344,2048741269480584727788373781192724),(345,5679698671254388260722213331869718),(347,107603142224867123278454820),(348,102266259734690),(350,881448370804924729788666880045),(353,138554572243065),(354,16711122996),(356,9076883578784258318534),(357,139103255052384),(358,1085495068981567653),(359,8892393607403165769904),(360,69219341984059482428383380),(365,138554371768461),(368,732891939054826197901163962393),(369,16107044936),(370,136354877857879),(372,8560226112736668975239),(373,125907571515539),(374,108202919607636518030991401),(375,1022569606016082725675769102377),(377,1499188),(379,1139533861564391520),(380,250090486259258411707713896453),(381,1108009218089869447),(382,84931503408416281153953814),(383,37388594262034125702552475287484178457),(384,9297861642864761708565),(387,14610298719827592028177),(392,16979435581),(394,11437481273091007356953),(396,7785431311701242953865),(398,72845455265533977341075592),(399,6641530511650326749316),(400,7896107267044166803481),(401,102266460979345),(402,132503634845858),(403,1085494517682479280),(404,1121528264047263849),(407,139104932896956),(412,8892371093253386739845),(413,287235942837641606380147515417),(418,100615985537171),(419,609134811717835086471494066354),(422,1387141674136010772),(426,16711606324),(427,62871706577752443885592712),(428,84628054328759732505067537),(429,626472017524212379006811938981),(430,8265123243003834048608),(432,1139543212447015080),(435,8376907544552654404374835960995895),(436,1396149973036613654),(437,103669226418631032005124134),(440,136903559659574),(441,2231322579063310946018978504687638),(442,9224385467181551575197),(444,103367511445551387431854102),(445,84931503408420131189481494),(448,84628017435285879810891796),(452,136905372655785),(456,8781695141207319584934),(457,15369724105),(458,1108007568822427798),(463,125732454672478996179132433),(464,1286291),(466,11437512783995016241174),(467,1040449725517078678),(469,589389831088086351172990111941535461425156),(470,37480832969660160073408558),(471,31240913386210107012432263249171464682584049631236),(481,72846340956985430203711647),(482,103915527094324),(485,8194856086002234362810171000070164),(486,1139543208554152093),(487,123709957996577),(489,9076811512392852275335),(491,16980222125),(493,1032474637598514404287347662873),(494,16979828788),(495,693273021577825671729526317081),(498,1761476),(499,119860593066117),(503,105014904504479),(508,8523220018653901873302),(510,9076811512392852299977),(511,623994626140793147029099659421),(513,123709689618577),(515,76473450484232698465853602),(518,1108009217821368521),(519,70126147096801536703266948),(520,15089733919008555704326),(521,1031448572972048548),(522,84672462872628),(523,887298196832829572),(524,8523364146487838040226),(525,950348591616016516),(526,124804368744580),(528,2109588500407897883215809248149512),(530,1837510434241421316),(531,1459221260285812740),(535,1108003719927685143),(538,963857185367072791),(540,1026932878649892996),(546,1906764406486521671394827677384724),(547,262474421489161483201370275844),(548,12027664488512367419398),(549,138553900974177),(550,89464311009554755215458329),(552,68010121084113462272213138),(557,250090486997141690403250184197),(558,1080994217999245484),(559,1044961022799651021),(560,125907571548307),(561,1022570210552941657016003649558),(562,9261301476626448179405),(563,1035945575865442438),(565,886454532439467932373360123908),(567,11474271144359921614856),(569,8892375592454497812616),(570,1085494519158989007),(572,402911604467305548626650698080924291088388),(573,1794196),(575,99135717629532080812924953),(579,124824837894019089818902550),(584,8560320682280120287385),(585,15053020595190753755202),(587,923326993851793540),(589,1761413),(590,932334193576419462),(592,107598678058756990325727277),(594,3800484172986658979881),(595,119860593524899),(598,13208332683068297371689),(601,126035128835749417312296977),(609,886468435123296014099766976591),(610,40877939517238254298639882952757133456),(611,609136020496080754006604038278),(612,127008492937417),(613,1139537162984693865),(620,126457260597391),(623,136904097587398),(624,1108003719121936531),(629,13134748370407434903588),(630,123160269267102),(632,2150190453584401461496005454520324),(633,2271892347914856037619194541916176),(637,7895909108658213396501),(642,812125239024240087946303447065),(652,103367511432038939214684179),(654,1801489334743490578),(659,11363757328498919055401),(666,8437739917780722073242583626604582),(667,309511608144956658305802051592),(668,1396146124611641369),(669,12617996333166656798742),(672,15237433991633413128214),(674,689131016330182710),(677,122060220711062),(680,1013428127551529110),(684,287228385464641857924936966164),(693,8053391384),(697,14698111124),(707,8892371093253386739848),(709,1044949476249731207),(710,26598397344523780110884872),(713,103367511418528140332621849),(725,36574286156390378747912223),(726,76473819441644812828483746),(728,1071984270166769830),(731,16644964449),(734,33853723433382603550695449),(735,131952670416936),(740,1013430326641557663),(748,76170628674970787597508732),(750,8681893885409724608926462415396886),(752,132506252288157),(756,15101198489),(757,262474118076966323544475885574),(759,255042247670882120309248696342),(760,8892407134146174632096),(761,1085487370991116421),(768,84628054139608548155506696),(769,84628054391811227068342280),(772,108202919607636518232317959),(774,1076488417469587590),(775,1139536064480346269),(777,846844682090604492249092112406),(780,1265541735417896985),(782,1482899),(789,39380914963561811874122594257046052889),(795,7932820615056929751176),(802,132506252288159),(812,9335137996364336988305),(828,123709957972169),(829,1026930677142986857),(832,131951596871704),(833,31133566412668951580811305),(834,9298194951023394496617),(835,15101313181),(836,11363649245956354228265),(840,9335137996365679403184),(843,277331515939669825596911108140),(844,13503521126143398363182),(855,287228385538451353318900047892),(856,1135039063399170220),(862,103366625961301252495368217),(866,2150098843603716459575852614696964),(867,2454463750953809558968432324673544),(868,14647012049144898576388),(869,131407076245678),(871,1794244),(872,92367298945064),(873,139103724937379),(874,136905304703030),(875,36391186522030295863961056291794813060),(876,89620802142363),(877,8523395679379461947524),(880,20106967047813607907172984244184227860),(881,20106967047813607907055886804843634696),(883,16980517037),(886,127008023060630),(890,1022571721747150195846537592854),(893,8043748803320638677191),(895,232759326963731751916120752136),(896,139103322202327),(897,108203399286036679835312166),(903,1139534414541717664),(938,36573843357952170841579545),(949,139104999973086),(951,16980590753),(960,287233222680611878381157646344),(961,84625951183758698876117000),(964,1072091741169988442425332670500),(972,138554573062265),(975,1135043461647171704),(976,84628054184645643940839441),(977,1751936540138848260),(978,1396146123605008409),(979,1769950938648330244),(980,1787965337157812228),(982,557138912068617926376648736870),(983,1823994134176776196),(984,1842008532686258180),(987,1769972931565568044),(989,3514653),(990,3547445),(992,287233222680611878381962993672),(993,89464347903039054343864345),(995,8486484173537817460935),(996,12618036867212637823049),(997,3481873),(998,14942340130748496445506),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3416349),(1009,38365811920806453636391324482660539411576364630033),(1010,2454458795566506023752210066104342),(1011,3383583),(1012,812120101421584147895967621137),(1013,3514655),(1014,139103322169497),(1015,3350817),(1019,3252519),(1020,252559716987521837668862312452),(1023,3481897),(1024,3547433),(1025,126035018231867610875183154),(1026,139101979844796),(1027,1783483730447679532),(1029,1819512527466643500),(1030,1842030525603495980),(1031,76473782548159416604680354),(1032,3252549),(1033,33853833920188962826453008),(1034,9150670547930928717944),(1036,2531609),(1039,1116972980930379901),(1040,76473634920157584555409560),(1042,3137847),(1045,3547447),(1047,138003139313814),(1048,2150098843603716468584700197396484),(1049,1139540462526840982),(1051,139104395829449),(1052,9335174030110768922792),(1055,7895918079570027421713),(1056,262470492037476332793527459884),(1058,138555109081185),(1059,3481929),(1060,3514697),(1061,139101375537300),(1062,6715326495144419672197),(1063,2271904730338006202848682145497134),(1064,14610298737421724516418),(1065,80273342496881),(1066,1026900988382969956),(1067,900800198816596040),(1068,136347495702615),(1069,1134987379439861884),(1070,131951194325124),(1071,3383639),(1074,3514711),(1076,963850593599782998),(1077,14430085321),(1078,74357203016031898994720918),(1079,819735405523927094),(1081,3984960646211910934569),(1082,3416421),(1084,136905304703000),(1087,8707908163813708087502),(1088,123708817088672),(1089,3481959),(1090,7932987261437885997188),(1091,8892393620598848880846),(1092,32702415023542671729326757736682542253991788879876),(1093,2271899778577775274351287710793772),(1094,1761301),(1095,8052963399303364421297108674592772),(1097,1035908187637710950),(1098,11400231966485950660616),(1099,139104396026044),(1100,684627416702812184),(1101,74960817064825511073480744),(1102,1008886589873487968),(1103,8892371100950639263949),(1104,657604719426961424),(1105,139104395944136),(1110,10330573015638421454853),(1113,1108003719121903763),(1114,13134545706772720951337),(1116,3416445),(1117,126034354072493372836585513),(1119,125908712833230),(1120,881506399096678753204311326725),(1121,2924825),(1124,594281345004146879235148103814),(1125,1052338497703708889209842769924),(1128,1026930677478531177),(1130,1966243),(1133,1121523861839069224),(1137,1139543212379906212),(1138,129757943210147),(1139,10939998260),(1140,1013431975907934236),(1144,1031446924644466847),(1146,1035937876733272169),(1152,419247152002633912475140212972383449022470),(1159,12618009843414642122777),(1164,17614238555785433272282474879794749460),(1165,11342733336),(1167,1117024662406365289),(1169,968374537145335967),(1176,84628054238687739957616648),(1186,13872496543862660726837),(1193,136347764326487),(1194,11363757363134139375652),(1198,299617156656059775173943246868),(1199,1026930678082510953),(1200,343044507402265591544174252189366915236005),(1202,16175079569),(1204,16980254925),(1205,1117012568181407864),(1206,9150485859658302169097),(1207,8560329707622524969126),(1209,115462211051653),(1214,8855450585157538005193),(1218,16913399929),(1219,1085471976418680977),(1220,1013428127148531847),(1223,1108005919286091926),(1225,10846928735012546469897),(1230,125909182701783),(1237,131406069620886),(1241,1040455223410835663),(1242,139104395993241),(1243,2454463750953809491419386186244116),(1244,11363757328498918924313),(1245,8265109703064537825376),(1246,9335137994714465665188),(1247,7010555477212431384733),(1249,113643491687322915667615769),(1250,11363757328497979400217),(1251,89464237222577361335427080),(1254,124825059259460919809728537),(1255,13154820243),(1261,4888650044064973364516164249895046),(1262,711652309847171095),(1269,84628054238688839737745430),(1272,255046176938117856474140295190),(1273,89464975092337560468619289),(1274,89767096033440752204529702),(1275,125908712874190),(1276,123157584019480),(1277,15101190304),(1278,770029838001851637697752670233),(1279,1080989268317249641),(1280,1108009218089869462),(1281,8412616117600708796470),(1283,1116972980930379896),(1285,84628386370159656816549910),(1290,8449613206687204286623),(1291,15369216133),(1299,1085498367919530129),(1306,15101198481),(1317,255046176163273525740431646761),(1324,1085497268072390852),(1331,108203214796074646000910374),(1333,88517128732700),(1334,2089320948503085798949074168365064),(1335,3383607),(1336,8043748802220925706402),(1337,2393542229418190921537392270819348),(1338,138553766912117),(1340,68626385329632782282434230964862771225),(1341,2393557092255444932944096265420817),(1343,12617996333166656643094),(1344,2056340),(1345,16980476052),(1346,11437512784544503603222),(1347,11437373172956055117855),(1348,3383679),(1349,15369609364),(1350,15101198493),(1351,115462211281029),(1355,16980566252),(1356,1134995625105686558),(1357,108203214782563847118823494),(1359,1116981226327769118),(1360,10268639272),(1361,88520954478622),(1362,132506252460233),(1363,16711999689),(1365,2548021),(1366,36572293687334791633207316),(1367,8707894651363880632489),(1369,7748443244663047118980),(1370,14094541001),(1371,999917328266420359),(1372,8486529217774857560160),(1373,42038944987387230513524863158764863496),(1374,132506252288160),(1376,896315842521899142),(1377,16980590773),(1378,132506252460239),(1379,1761428),(1381,14647012062339038109700),(1382,1044947826982305928),(1383,3416373),(1385,10367592619970448998420),(1386,9076766473647195152519),(1389,16845930644),(1391,3383655),(1399,135254830145686),(1400,16712007911),(1401,1337602078234935316),(1402,2048763556934763688188181169250326),(1404,1044961022799585444),(1406,136353804632183),(1408,131956428709984),(1409,76171182117838041390874820),(1413,9335097462319832735945),(1414,11437512784544503603238),(1415,138553498476640),(1416,2150158270771006118234128973406212),(1418,89464348029142593159110694),(1420,96767761178685),(1429,88517128732696),(1431,1085491220154261664),(1433,108202698242201285109932073),(1434,126034501659974902867107860),(1436,14905446623357811671084),(1438,756683907134595081),(1440,93695551328666361425813529),(1448,819741999438700567),(1450,11437512780696078565398),(1451,1720341),(1452,1044961022799282309),(1455,89464237222577360865640456),(1457,15369142405),(1459,89464237222577360865640473),(1462,10920940888539839766533),(1463,139100905914530),(1465,8080520668986331078804),(1470,15101190297),(1472,14430011540),(1473,138555109081201),(1476,1085498367650930864),(1477,89464679944432381115809817),(1479,12618036865012607475737),(1480,1040455223679312073),(1481,9076883578784056991945),(1483,136355548995704),(1486,1108009218089869510),(1489,135254360244374),(1490,9150553435095270719608),(1491,549710364806472495737670254724),(1494,103915527094429),(1497,33551491928950896100589612),(1498,15369691337),(1499,103367511454560235886788630),(1503,1085491219684516000),(1504,123709756727456),(1505,389300641935207681905832873525591345864708),(1506,1135024764445753439),(1509,138548666638360),(1511,15235317908),(1512,1139548160853319868),(1515,11363739317949035880468),(1519,1013430327111630998),(1520,3456759802610970293228846808983953707041439748),(1522,6936718953624775065733),(1523,3813588059840100953665745196412329075820142596),(1524,9298185943824139755625),(1528,13872496536165005320245),(1529,1117002664724062233),(1534,125908511432852),(1539,16712007895),(1540,287228385538451353318900097044),(1544,1044945627757215877),(1546,1139531116677685405),(1547,7932901679850289528979),(1548,118210990350469),(1550,1396163717401862163),(1551,11437512784544503373843),(1554,1139514621787815964),(1557,14094344349),(1558,14429888669),(1559,15436906723),(1560,8412679160296561352741),(1561,132506251952273),(1563,9150589481488032718968),(1564,9150553444993023074424),(1566,9150553421901131186296),(1567,1008926177124515936),(1570,1044949476249747589),(1573,68916520251368112685056157),(1575,123709018464455),(1576,881448370804924729784841445381),(1577,1040453574143393993),(1581,138554572144737),(1583,14610330271413866733609),(1584,13208945173718607781929),(1589,2454463750953809558968432324689928),(1590,107598678076773038438522948),(1591,11363649242107862130708),(1592,8560320698774204096645),(1595,124825059259460919339827225),(1599,108312969494662),(1601,711654505246302225),(1602,981897982156128310),(1603,36573843362459620236214292),(1604,89464348029139843910148101),(1606,10367538570177045381128),(1610,107598678058758090038738980),(1611,9076798001593970114583),(1612,93696104699460626340372505),(1613,72845418376549429549342860),(1614,7564011834922329342097),(1615,8892375605650314944687),(1616,981902380337037398),(1618,968389382095954055),(1619,1067448230181314708),(1620,72845455265533977341075596),(1622,74961333834901890245099640),(1623,13490135173),(1625,74357719596934553157623974),(1628,16980336828),(1630,107599010100150317097787465),(1631,1117002665260949529),(1632,1067478469435760772),(1634,115461875736709),(1635,589329584920792349826102902918),(1637,1013423729102028959),(1638,138549740314664),(1640,139105000104165),(1642,138549740380200),(1643,1026913082138239049),(1645,74357424376962982666748038),(1647,11437373172956055117849),(1648,123709756276895),(1649,1085497268072390820),(1653,103366958029716727928528918),(1655,12617969311018800898073),(1656,2231322579063310946033274303594518),(1660,15369650377),(1663,981897982156013608),(1665,123709488226505),(1667,107598678076772488547999780),(1669,1108003719927685270),(1670,3088695),(1672,1720453),(1674,15101313177),(1677,819743649310359582),(1681,9335137999112780685444),(1682,11437445230550093045801),(1683,13490167941),(1684,860288145685758111),(1689,68009715161149554038136982),(1693,105015642783906),(1698,16980476061),(1699,16980590749),(1700,9335183037310225391812),(1703,125908175888532),(1704,8892186430823780860064),(1705,9335137996365948010660),(1706,93696104730988573517668377),(1708,9150409306713055330424),(1711,9150598490336890331256),(1712,131951596675096),(1713,9150598493085333971064),(1714,136905708413159),(1715,16712081639),(1716,1085491219147260063),(1717,16711999717),(1720,14429692057),(1723,8892375592454497796232),(1724,623994323909329222978881552548),(1725,84628386437713650757320721),(1726,113643491687314119574593577),(1727,15369576596),(1728,1139536611484385437),(1730,41210571074357361143712565876545994872),(1731,74962182511230070920511590),(1732,131956428742752),(1733,138554573062240),(1737,84628054391816724827807751),(1738,1112516666678870180),(1740,9297983259302731743356),(1742,132506252320928),(1744,126456051982423),(1745,609136323133382041685091147919),(1747,812120101421584147896101642248),(1751,136905708314825),(1752,1085494517682479270),(1754,11400484168065083408392),(1758,1013402285939949598),(1763,626470505924080872418678964320),(1767,981897982156275784),(1768,6715339975152680247319),(1772,16980402364),(1780,127558718603397),(1782,93997782959210404992327709),(1787,1126021967331451037),(1788,9335183041156771029112),(1791,84930507212178157044424729),(1793,1013428127618293917),(1795,1693419987324829749),(1796,16846364904),(1798,8892375592454497632431),(1806,93091567993669817861308421),(1807,74961702787801061480702072),(1819,1139542662422683852),(1822,8892375605649106927791),(1828,9150490350062179459097),(1829,9076653868810755031091),(1831,126034981293335217824931860),(1832,846764701413154949),(1838,137998642552965),(1842,1026935627428962436),(1844,11363716799951167463444),(1845,8376887734489157882410459524702212),(1848,9150292207624044707960),(1852,1085491220153884817),(1853,1085491220153868433),(1855,125908712800453),(1857,9335137995813104705693),(1858,8892402629996657107120),(1863,12618104421207048380438),(1864,11437512780696078639145),(1865,1008890439170834528),(1869,14631420108),(1870,139104395993248),(1874,11363649245956488470569),(1875,2454389457624683023001919437324308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2686759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c6b3878f1269 0x3a402f8d6b014e 0xe7a04cc01f0132 0x83c08588df166a) (w 0x399436780150a62 0x29e51083a110d2 0x3444096852107cd 0x28a4510868d014e)) (q (w 0x27ec31089a11862 0xe646b38d6b0ba2 0x73c0df87490eba 0x8440748a2d154e) (w 0x7e00f80991252 0x287c07487911459 0x271a00fc099003e 0x20640dc4099860a))) (q (q (w 0x36d44dc40a782f2 0x79c053418f822a 0x1e3c3cb805e814f 0x186415941d181d2) (w 0x1afc0ee420f92b6 0xffc25485b116e6 0x175c12b83af0876 0x29e463b8379121e)) (q (w 0x1d1c1b2800510be 0x158c52d8995028e 0x772110c1fb0b12 0xfbc05a80ad1936) (w 0xa9c5d680c116e6 0x1f446bd88ef065a 0x24e410781fb0442 0x24640858117022a)))) (q (q (q (w 0x158c32983991362 0x265450e8a5b14c2 0x3a40df874900be 0x73c00f8147154e) (w 0x26b2056c1d100c2 0x2d60e886530cb6 0x294a074c7910159 0x83e0e887491aca)) (q (w 0x1a1c2c184eb0a79 0xeac49a886710f6 0x8dc0c7810b021e 0x290c040814b05f2) (w 0x194c32680b5146e 0x15741078af10c42 0x51c3a381bf0666 0x74403081cf003e))) (q (q (w 0x286200fc0e9015a 0x2a9c3a4801f1aca 0x1b34043401f83a2 0x1234291845080c3) (w 0x2b6216839319f2 0x14aa05ac59d19fd 0x369a074c76501fa 0xf20a5c8d3167a)) (q (w 0x1e444d141cf87a2 0x344455984c683a3 0x85429584ed01ce 0x147c3a5801f19fe) (w 0x52a107c0011342 0x137c1d9843b0182 0x2b3c42385a906a2 0xf843e987d702da))))) (q (q (q (q (w 0x29cc0bc800b0012 0x83c68581351566 0x26643988333022a 0xb14451856303e6) (w 0x23e448e8387071e 0x1d2c1cd860f0a3e 0x1cf423480011342 0x189c2ed89b11346)) (q (w 0x1b340fb801f134e 0x52c08389a48297 0x9ba0a5c1d11362 0x1b340fb8469020e) (w 0x7460a58107871e 0x33846ce8d6919fd 0x33fa107c93f1b7a 0x2f0410acbbf1b3a))) (q (q (w 0x2e3c48e89a10422 0x20a456788651372 0x26c410785391046 0x266401e833303a2) (w 0x1d5c1c3856b071e 0x1b340fb801f134e 0x25a4666414b8296 0x172c2d28cff0ba2)) (q (w 0x81c0a589ad19c2 0x19e428f85b283a3 0x7460e88cff156a 0x26b40fbc78f0da1) (w 0x1d2c206420f8296 0x88410789a08443 0x88624c8e36841f 0x83c0e88393199a)))) (q (q (q (w 0x33320e8c14b135a 0xe3c1cd86731042 0x7dc4d088db0e96 0x7440a589ad003e) (w 0x7442df89a283a3 0xcb41ab414b8296 0x45c0bd41d1841a 0x1cec37041f780f2)) (q (w 0x26843c686d0841f 0x3352153c14b135e 0xace0a589af106e 0xa9c15980b51549) (w 0xe4205ac2a71a06 0xf5405b42a78caa 0x12640fd8b73032a 0x23d423a88d08567))) (q (q (w 0xbe6216849085af 0x2b121abcc2d0079 0x1fb466a43798b42 0x29621bfc14b135e) (w 0x23d416b869b1cfe 0xfa41ac82fd19ae 0x159c48e88d3027e 0x267c10882191b7a)) (q (w 0x1c0405a8999042a 0x23e44d889ad00de 0x26bc1bf878d0f26 0x26c400089a10296) (w 0x2d60a589af0f1a 0x2d605a87951345 0x2d605a814b135d 0xf20a5c3410079)))))) (q (q (q (q (q (w 0xb5e1df8215871a 0xf21a0c15b0dd9 0xd24099436386c6 0x4ae095803c8267) (w 0xf2091c1230079 0xe2c01e435f86be 0xcf619e803c86ff 0x94219fc33f0079)) (q (w 0x30ac01e42518692 0xe36625803c8717 0xf21c7c61d0079 0x4a401e4391951e) (w 0x6860d0803c8253 0x20e21cfcac30079 0xd2420743ab8692 0xf4660c803c875f))) (q (q (w 0xf21eacac10079 0x31c401e43e7998a 0x9be1a4826e87db 0xc7a0c2c3490309) (w 0xd244b0431f8692 0x10364e7803c8803 0xda207c8c90079 0xd2407340378692)) (q (w 0xaa6154803c81cf 0xf2126c24d0079 0xd2417c403d86b6 0xd261198a2a85f3) (w 0x24c21adc22f0699 0x3a44418447180fa 0x3e223ec33306de 0x2b2c3d481770356)))) (q (q (q (w 0x2045c5860918be 0x174c2fc8665141a 0x18bc35b86050e12 0x8b411a89bd1452) (w 0x1d1419989e9144a 0xe644d0837104be 0x6fc1da801f1446 0x209c44187ff1046)) (q (w 0x299a07cc8290fb2 0xd4c04386f70c5e 0x97c3a280f9089a 0x31bc510801f1446) (w 0x26840df83710666 0x209c44187ff0732 0x1adc4fa828a81f3 0xb3412841ab8c5e))) (q (q (w 0x6ac51489bd0cbe 0x8d403b83530dee 0x288c12f8745003a 0xccc6378a21003e) (w 0xe644d081bf06e2 0x197c6a48bd08357 0xed407c847c859b 0x97c3a289e9144a)) (q (w 0xdc4149801f1446 0x6ac1cc89a1037e 0x6ae3cb8a1e81f3 0x1e2c50f85830d0d) (w 0xd4c15283a30f2e 0x231c30286f706a2 0x2894413882b1106 0x1db412f87450666))))) (q (q (q (q (w 0xb7c3bd875f0352 0x1adc31789771b02 0x21cc51082cd1452 0x26840df877f0d16) (w 0x7c51183710732 0x34cc0d541a987b2 0xf844a5813503f6 0xccc5868c9906de)) (q (w 0x6a4085884a8357 0x1a9c5148ca10356 0x21cc51082cd1b02 0x1dfc3bd868b0eca) (w 0x97c3a281bf12ee 0x288c1cc89a106e2 0x351a0d4c3d9003e 0x5c408584fb1502))) (q (q (w 0x17b470441ab837e 0x2884152c77f0ef6 0x6fc19981ab03aa 0x107c1cc89a106e2) (w 0x299a166c01f1446 0xb341d983510dee 0x220c1d58a290c5e 0x1d144118827159e)) (q (w 0x6ac0ea8a2104be 0x26841b881bf0666 0x7c511841f0732 0xc3403b847c859b) (w 0x1ffc1d1c2890516 0xf8c121834d1036 0x2c344f48a250766 0xb341b781430272)))) (q (q (q (w 0x28a4317825f0e8a 0x6ac0ea8a210756 0x107c1b881bf0666 0xe644d0801f1446) (w 0x6ac0ea8a21054a 0x26840df8333083e 0xdc400f8a230732 0xa961f182428357)) (q (w 0xd4407cc3b301f1 0x18bc35b86050dee 0x24a427d80c31452 0x2b3c4418a210352) (w 0x5c4411882713fa 0x97c3a281bf0666 0x288c1cc89a106e2 0xd32166c1ab003e))) (q (q (w 0x6a449484fb01f2 0xf8c12181ab02e2 0x27a45128139161a 0xccc166836f0286) (w 0x268412f8745037e 0xdc400f8a230732 0x21c31783a281f3 0x3e440d87ff089a)) (q (w 0xf8c09c81430486 0x28941668b0d06de 0x1d140df833313d2 0xe644d0837104be) (w 0x2f8207cc01f1446 0xc34184807707c6 0x21c31782890516 0x1ffc4f48a25089a))))))) (q (q (q (q (q (q (w 0xdbc09c8b0d1036 0x6fc199881714de 0xe644d0825f0e8a 0xa941b8801f1446) (w 0x2c341b781390286 0x27a4512881714de 0x97c3a281bf0666 0x288c1cc89a106e2)) (q (w 0x7ac5144077803e 0xd4c08b8be08353 0x2c3474882a507c6 0x4e412f87450666) (w 0x2d5c1a841438286 0xc140d2840a8357 0x50c41387ff051a 0x197c0d487150786))) (q (q (w 0x97c4f48977144a 0x18d451485270e5e 0x21c040801f1446 0x10d40fd83991342) (w 0x28b403b89b91252 0xdc40df833301f2 0x255417787fa8287 0x97c5108c3116ce)) (q (w 0x268419985270e5e 0x6a639781aa834b 0x30cc1f7883f11bd 0x158c0f28a1f0816) (w 0xecc1a5817b02ee 0x1c542fb869f0352 0x28a432f89770e26 0xa34182844d045a)))) (q (q (q (w 0x18d404088270ffe 0xccc1b788290fb2 0x6940a1825f0e8a 0xdc407c8a2d00ee) (w 0x21c0df801f1446 0x6940f583991342 0x7c5118a29010e 0x3e4516837100ee)) (q (w 0xdba03bc1bf0732 0x1e3c516414388de 0x387203bc07701f2 0x27ec0e040f9822e) (w 0x13d44be41a58e1e 0x120c22c840e8353 0x6ae20685d70c9e 0xf54207871f1a9d))) (q (q (w 0x1034241848d00ba 0xbe01783c48487 0x212144c6fd0e05 0x72c1dd80431786) (w 0x216104835102ee 0x2d8a152cd271ce1 0x48424b42cd824e 0x344442942ef9a4e)) (q (w 0x34445034309804e 0x11a418483870a3e 0x20a184c51f194a 0x20e184801710d6) (w 0xc263d686cd0381 0x293c55287931499 0x2e442ce898304ea 0x147c55a8d030612))))) (q (q (q (q (w 0xc364c28b828613 0x1e344f1434b85c6 0xe8e688831e86e3 0x152c00b80fd0031) (w 0x344418f81330aa2 0x3f6435851f0e22 0x277a1d5caa510b9 0x1bec2a743c38f26)) (q (w 0xff41e9816d1402 0x129c2ce857687fb 0x5b420b85510db2 0x52207c3fd0e22) (w 0x116622b855117be 0x11743be84690695 0x67e0cf82ab0752 0x67c2bb8d030381))) (q (q (w 0x103c22c8547154a 0x1c443a58d110a52 0x20c5da851f07fa 0x3f41ca419f90d6) (w 0x3ec2a880190b3a 0x464358011071e 0x262428f8d110755 0x46008819f0b46)) (q (w 0x14a420b815b08b1 0x5c4657811d01e6 0x3f643583090a3e 0x21ac22c85470d0d) (w 0x21720cfc0fd0022 0x484693819f0bc2 0x380a0cfc0fd0022 0xf4c1fe885d0a12)))) (q (q (q (w 0x446938121033e 0x21ac041851f01fa 0x2cca008c51f0a56 0x1c2c59940838892) (w 0x48616082bc81fb 0x1dfc24d8d2307c9 0x371c51d419f8022 0x11e2155c97b141e)) (q (w 0x24c60842bd827a 0xc2656981788583 0x10ac34e86610be9 0x1dc1cd89048697) (w 0x11aa1d4ca2b072b 0xccc63788b50052 0x1de03b83488757 0x28aa1a4c3950691))) (q (q (w 0xc3402883fd8002 0x198428f846905c6 0xbac18c848d0cca 0x1e7a186c225085a) (w 0x114417c86650cc2 0x8941758521061a 0x205425b86b0881f 0x104c1ce8aaf048e)) (q (w 0xc34290871f085a 0x19843cc439d881e 0x894186845105f2 0xbe61ce82eb0a42) (w 0x122425b84cd001d 0x1c7c2168669155e 0xbac11283190a42 0x41d442eb861a)))))) (q (q (q (q (q (w 0x147c1cec051061b 0x28e2175c2eb05f2 0xbac09442f98b6e 0xbae4228a388253) (w 0x2c3a094c12919f1 0x37a4099440f8f2a 0x14a4298871f0a46 0x104e3308129085a)) (q (w 0xd2c0478d770029 0x1c7c29083af0836 0x8942948a170742 0xebe2098661085a) (w 0x5600a84f705d1 0x1034112841b0a51 0x162a174c42d075e 0xe4200ac0150a02))) (q (q (w 0xba21c8c3ed0e3e 0xebc1c8842d002a 0x274a00ac3930cc2 0x3a174cb51086a) (w 0x103a007c5230a42 0x97c6c343918596 0x392448943af84ae 0x542db43ed8252)) (q (w 0x254a1f6c3ed0827 0x27ec51c442b8f3a 0x28ac00a8a5f0856 0x10ac5154435976a) (w 0x2c2c2008af88857 0x28e2200c015085a 0x1a9c531879d0ba2 0x10b42008481006e)))) (q (q (q (w 0x297c503808f00ba 0x4bc00a8461025a 0x1b3c0e040379afe 0x5421a842d006e) (w 0xdc38f8cf8806f 0x1765da842a806f 0x297c01b82111472 0x32340bb4037802a)) (q (w 0x2782200c14704be 0x23b4187840105e6 0x90c0458a4f0c42 0x4cc44d885d0356) (w 0x10b4112810b0062 0xfb4094891314be 0xe4c0d4803700d6 0x28e40088a2b002a))) (q (q (w 0xde21685310826 0x10b401b85230a51 0xf44091885c806f 0xdba045c01517fa) (w 0x218c415888301fa 0x3f62c1854310ce 0x17600a805d14bd 0x19e40a3825f01f9)) (q (w 0xb9452782f313c2 0xf5422989af001e 0x145431086690876 0x35fc05684850356) (w 0x28e41c981a919f2 0x8945da8a2b00ba 0x4a44898015085a 0x2a34073405d806e))))) (q (q (q (q (w 0x3a056c49508ce 0x33e46bf80ad189e 0x1214008805d0252 0xe4c0d4848d0c9e) (w 0x10b401b80151472 0x5346c98410806f 0x3f65cb8a62815b 0x1f1a01bc413006d)) (q (w 0x1c6c2a485c708ca 0x16542cd84928247 0x3a7411081c0829b 0x85c440812916fa) (w 0x6ac00089048357 0x2c42641ab8022 0x6ac00080768487 0x25141d740778022))) (q (q (w 0xc0c18980b5123e 0x29bc457836f04ae 0x29cc3e887d907c2 0x23540d5c2b902f2) (w 0x1aa43b38afd0456 0x1dec0e6832f112e 0x135417484050efe 0xd942d084dd09b6)) (q (w 0x81c0f2833300ee 0x8ac0d5430f93f6 0xcbc354876715fa 0xd943bf877b039a) (w 0x101446a833300ee 0x81c0f2836505d2 0x73618f854a8357 0x134426681ab0936)))) (q (q (q (w 0xc3c2e384f909a6 0x42c4fd821116fa 0xc3e38d876e8357 0x125403b81ab035a) (w 0xc3c29541ab93f6 0x28aa0d5c9fb0356 0x732187ca1b19d6 0x1a1c2e3852b099a)) (q (w 0x24142d0849b0a3e 0x6ae5be81ab0002 0x1a420e6c3970169 0x373c189c9ff12be) (w 0x283428f8701117e 0xa52197c6210002 0x286c00f8399020e 0xa560d58077065e))) (q (q (w 0x406b81bb1451 0x614189811e865f 0xcbc3f683e50e02 0x192431e8643016a) (w 0xa5431081ab00ee 0x293c2d680b4823f 0x189c320877714be 0x291466083d70c72)) (q (w 0x1c044c8818512d6 0x18841f2849b180e 0x6ac14a811f0fda 0x7c194431380ee) (w 0x47c18983fd00ee 0x6ec31083608653 0xc4c1cc83fc8377 0x190406b411f823e)))))))) (q (q (q (q (q (q (q (w 0xca40dd811f016a 0x20ca06bc2950626 0x1a8434886ef0c1a 0x25ac073831f12d2) (w 0x1c0429583d90636 0x126c28f819f0522 0x1fb40d580771322 0xe24083411f873a)) (q (w 0x4ca083c39d023e 0x14ac6ce83d90032 0x126c28f819f1782 0x8cc0cf8405136a) (w 0x660d581070002 0x25742b3879305c5 0x70440283b30d02 0x147c29587010216))) (q (q (w 0x35c0d5833307ca 0xc34028873b0032 0x1c040c2826e80a3 0x1460d5807700a2) (w 0x85c3bd87650349 0x1b5a06bc0510032 0x3c191852b023a 0x25a428980b90382)) (q (w 0x2dbc12a85d1059a 0x85c06b83c907b2 0x6ac00c88d500a2 0x35e10a805180ee) (w 0x1d9413e82070349 0x40a083c051073e 0x41c0cf81bf0002 0x40e028827d040e)))) (q (q (q (w 0x1dc35088970359 0xe7c38d827d0efe 0x1441bf410780a2 0xfa417e817c823f) (w 0x204174832103ce 0xea4494894b0c92 0x1dc1b28a0d120a 0x40c02883dd01ae)) (q (w 0x1de08f80b50002 0x20141c783d3082d 0x235403b83e50936 0xe7c388871b020e) (w 0x14ba028c05104fa 0x1ec42124077801e 0x4fc1f48a7281af 0x1dfa081c74103de))) (q (q (w 0x27c0db410796de 0x3ce0798982813f 0x281a08fc1751665 0x12fa0aac15502b6) (w 0x4a451741758d16 0x69600a8a0e830b 0x6ae4ea8a4b145d 0x6b611b8af3138d)) (q (w 0x1bcc3bc87670649 0x69454d8a2e8377 0x257440b856715be 0xccc39a811517ae) (w 0x69451741c193aa 0x1cac1cb80b50042 0x9560e0890713aa 0xe5c05a83610355))))) (q (q (q (q (w 0xecc0e0890704aa 0x1ad41ec892b04fa 0x25ec5b786c11462 0x69455c41ab8876) (w 0x1b0451881ab0c62 0x30fa0d2c97b16de 0x15b418c8b93159a 0x6ae32a897b0e3e)) (q (w 0x20e2ea84ad0105 0x208c10a83e91a49 0xda20e0c13f120e 0x208c12f81c107d2) (w 0x16a42d38c3e8383 0x21ac0458ab704ab 0xb2c3958729145e 0x21ac0748a708117))) (q (q (w 0x1dea074c4570a3e 0xc5c36542959bf2 0x16ba166c6e90de6 0x34344e1430d9972) (w 0x143c37843139aaa 0x7540b98780862f 0x1cb411b8333053e 0x8a20b9c8550096)) (q (w 0x7c40f41d5803e 0x2d442b81811306 0x79455e4229882e 0x157c3a3814718d6) (w 0x1ec4b288a08633 0x89442a863f0632 0x105c05a885d0e4e 0x264218cc8690452)))) (q (q (q (w 0x8a42348319010e 0x8a620b885310d2 0xc66037805110dd 0x105c3b681d5103d) (w 0xc644ca41d58022 0x1ba20eac41703aa 0x3cc36582290cda 0x105c157885d003e)) (q (w 0x1254437881f03aa 0x442d84b9096a 0x2642190c1d510d2 0xc84191c78d070e) (w 0x754434800110b6 0xc8c4b34321882e 0x26c14e82298452 0x1b9466380f302e2))) (q (q (w 0x31fc20e88e50dba 0x216c0ea8417044e 0xc8428484390632 0x207a04dc85d0a1e) (w 0x142421c809b0cbe 0xc6442d832110ba 0x216c11484168137 0x207a0eac1d50632)) (q (w 0xc6442d81d50732 0x7542f488f683ab 0x2d204dc09b082e 0xecc13e86571176) (w 0x107c19688050cb2 0x26c3ca889c83ab 0x8a61c4885c844f 0x8a405a817304e5)))))) (q (q (q (q (q (w 0x224c04d889d083e 0x21a41138991003e 0x1ff404c4173882e 0x1b2c45d80810dde) (w 0x12541d9835f016a 0x330429588050cda 0x301c42b84391cca 0x21740b989950482)) (q (w 0x147c42a82af083e 0x105c1138991003e 0x8a405a409990d2 0x7c44980990c52) (w 0x215420b82271322 0xb5c00d409990d2 0x754109885b0386 0x1fa41d9810b1142))) (q (q (w 0x246c05a868918de 0x22a445787bd1092 0x158425d875b1162 0x215c21c867b0e76) (w 0x1043988333140e 0x3cc47385450736 0x107c42e809911ee 0x215404d889d082e)) (q (w 0x43cd885a8037 0xe6c04cca070083 0x26c44e841711ee 0x21c04c41738036) (w 0x6c04d889d10a6 0x22d41aa409988d2 0x604421896710ea 0x107c00f889308fe)))) (q (q (q (w 0x5cc00d8855082e 0x5cc3cd8a0682e7 0x26442b800110b6 0x26600d809b113a) (w 0x6c04d80411139 0x330424a82cc8037 0x217433684391cca 0x264400f8099016a)) (q (w 0x21a020c4170036 0x2644429804108d2 0x2d200dc4170036 0xe1c1cc886f0302) (w 0x89442b8c0710d2 0x7c449841701e6 0x6e42e801b0cbe 0x6e00d8227140d))) (q (q (w 0x4434404187ca 0x2d204cc85b0082 0xe6405a409b8cde 0x5ce28481a881e7) (w 0x21620d4c0010729 0x168c12a41d58f2a 0xe00180f48427 0x65a07ac7411d21)) (q (w 0x1cec5424197856a 0x89e3978954844b 0x227a0b5c6d302d5 0x141c0e84229892a) (w 0x95639d8b5483a3 0x1412139c64105c1 0x1b04031429d8ace 0xabe33e869680c7))))) (q (q (q (q (w 0x213a07fc10101fd 0x19f444541018cfe 0xb363808402856b 0x992017c1cf005d) (w 0xfdc26242658e8a 0x86314802085af 0x28a127c739049d 0x4413740a38e5a)) (q (w 0x46e2af811a85c3 0x48a131c73d04c5 0xbfc48141238e22 0x22604481c285ff) (w 0x2d218cc66d0169 0x199c05a43218656 0xca633880b48647 0x2d2195c6630169))) (q (q (w 0x19a405a432f8ca2 0xd7e32b80b486ab 0x2d21b0c65d0169 0xdfc05a43838706) (w 0x25e04b80b486ff 0x2d2047c08f0169 0x9c405a426d84da 0x91e12380b484e3)) (q (w 0x2d2125c24b0169 0xa0413f4095812a 0x94e1408252816b 0x19ca128c28104a1) (w 0xa0404e427f8502 0x38614080e0813b 0x281c140c78d0131 0x17e416a82508713)))) (q (q (q (w 0xfa411242d58bea 0xa041cd8a068727 0x27ec0078528872f 0x217400d82111b3a) (w 0x1d740c083188733 0xe1c449871510de 0x214c00f852d010e 0x21741cb88990036)) (q (w 0xe5c1cc81330712 0xc8200dc04110d2 0x2621c4c305138e 0x6e00d889d0f22) (w 0xe5e00d81bf140d 0xb6c37742818502 0xe762d285d88733 0x51c67783e90535))) (q (q (w 0x17040fc429b8df2 0x44c014830b04c2 0x2004424817b13e6 0x1d6c45888af0fb6) (w 0x9a4118864918d6 0x1c421f83e91082 0x14ec4e6888f0df2 0x14f415681510c26)) (q (w 0x124c3f788510fee 0x51c7478365000a 0xa653785670e72 0x51c386878706d9) (w 0xa60148a6f0e72 0xdd41598e5d0329 0xd640bd89390216 0x3c0ee88ef00fa))))))) (q (q (q (q (q (q (w 0xf3c27c85030a1e 0x7942b3895b1476 0x1ec51a88ee80e3 0x36740ee41f98a12) (w 0x256c54c8ccb0b92 0x22c43ed81f90c06 0x142452389390542 0x298c2af80150bc2)) (q (w 0x31aa0fcca3b00be 0x8a46ce8a7503ca 0x81c5e2824e8463 0x192451d814703ca) (w 0x278c0fc8a1d0102 0xdfc1548a2d05e6 0x13e42e8805f14c6 0x8c40ee42619476))) (q (q (w 0x28b42af87391476 0x93a118c05f14c6 0xd640f882fd0f0e 0x25941c588ef1272) (w 0x157c13082310a42 0x2043248a3b028e 0x7e450e818114a2 0xaa451682f313c6)) (q (w 0x7e602f8a6306fe 0x157c127837b02f9 0xdec0384231828e 0x298c2af85830b32) (w 0x93e516814700be 0x1ce43e887d90bb9 0x167c11481dc84c3 0x1e544ad80710b4a)))) (q (q (q (w 0x1d6c53a829b081e 0x604528855f0e72 0x9a6516879314c2 0x256c51d839d00e1) (w 0xa425481d500e3 0x14ec29e83e9087a 0x9a4453885f139a 0x1d5c52d879314c2)) (q (w 0x28b42af82610e72 0x7dc73588a68053 0x157c13087391386 0x229c21f854084d3) (w 0xa41bf89c304d2 0xa6516855f0e72 0x14c21f81f70ff1 0x5ec011835280a7))) (q (q (w 0xf8c4054023822e 0x1cac01187af14b6 0x1ce44a288b10f7a 0x45e5048a2d0abe) (w 0x12a421683551af1 0x291c2238a1d002a 0x8bc11d87f900a6 0x28b452d8a090576)) (q (w 0x45c3f24053845a 0x1cac53f802300a6 0x14f428b88b10f7a 0x229c42f853b0a32) (w 0x157c1308739128a 0x353c50e4117945a 0x9ac11b843f148e 0x145429d811704ce))))) (q (q (q (q (w 0x28243d387f50a7a 0x217c53f80230a32 0x22c43de872b114e 0x157c1308739128a) (w 0x291a08bc10b145a 0x58e5308d4f02c6 0x291c64a84af0bbd 0x111c50e8163002a)) (q (w 0x58e5168a5b087e 0x10b41068c9d1605 0x2874477864f002a 0xa3c3e185d700f6) (w 0x201c25082bf148e 0x29443fc826b074a 0x4541d9893902c6 0x296c1a9834f0216))) (q (q (w 0x22a443a88011056 0x145c38485150a76 0x1e9c3fa87a90a7a 0x29fc01185191412) (w 0x1ef439588a710be 0x98439c89451162 0x264a0b1ca2d0abe 0x5ec4ae83a5050a)) (q (w 0x58c02981171016 0x145c29d882b14b6 0x1e9c3fa87af0a7a 0x29fc01185191412) (w 0x1ef439588a710be 0x98439c89451162 0x338a029ca2d0abe 0x167c0ef41178d3e)))) (q (q (q (w 0x1a2c59a41638336 0x251452384bf1152 0x105467c84290216 0x148c0cc809d0212) (w 0x298c0b8800b02be 0xb0a084c34301e2 0x22a459a8a470d3a 0x1a2c39c81151386)) (q (w 0x6f41d88939078a 0x57e0788a63132a 0x2b6c0af81d90b99 0xd401880ab143a) (w 0x81408480990122 0x3c4531855f0e72 0xd0c69480c5145a 0x4264ca80cb0572))) (q (q (w 0x167c0ce87690aed 0xae4084800f03ba 0x42606680cb132a 0xd8c00782d90155) (w 0x11e2055c33d07ce 0xcdc19a825b008a 0x1a245b382370e1a 0xb742fd83b3148e)) (q (w 0xaec5168a0914b6 0x291c3558076808b 0x1a2c653893907b6 0x20043de885f008a) (w 0x270c45888a9114e 0xc450e8bcf0156 0x740488033006a 0x28b42af873906ca)))))) (q (q (q (q (q (w 0xf6a00ec0ef00d6 0x291c21488a902ea 0x33e449c81dd128a 0xd141f98163071e) (w 0x366404e885b0a46 0xe0c0848171003a 0x298c2af873901de 0x3340628a2d01e2)) (q (w 0x203a00ec20501d6 0x1bb44178a4f056e 0xce01b8a451322 0x3ec01880590131) (w 0x22d420f8b81090a 0xc611b8a630066 0x242a019c7651a8d 0xa9201ac01f0736))) (q (q (w 0x11628f852b194a 0x16634e84330bf9 0x1de190832b0de5 0x1da048c85f171d) (w 0x3aa03bc5030d3a 0x356202bc0ef00ae 0xe144ea4099825a 0xe4c4ea409d8fda)) (q (w 0x9c2055c13502ba 0x376414883b31d4a 0x1ad4062c2a70c2a 0x25ec39a878b081e) (w 0x33632a84550e9e 0x195422a874f0189 0x1b0436e8106818b 0x28ec062c97b018a)))) (q (q (q (w 0x2b3c46380cd0ec2 0x208c415858307d2 0x2ac2a48a2f13aa 0x21b4292843102ba) (w 0x24c27b85f30912 0x11543a781c50672 0x1b6a049cb010caa 0x24c4dd83a70356)) (q (w 0x1d3c22a82011602 0x26ec5d1409392f6 0x28ec0c881cc8157 0x28c4077ca2f0f1a) (w 0xfa44dd882f0126 0x2ae055875313aa 0x11a4078c049081d 0x223463740fb8d9a))) (q (q (w 0x24aa083c823159e 0x7b40bb81150742 0x23c04b816d11c2 0x41c04d848b00d6) (w 0x253429c88290fb2 0x27541998135120e 0x28c414f809a8213 0x59c1408339188a)) (q (w 0x3ec4ea810902c2 0x3ee4838a2f026a 0x149462941099746 0x140427b8213187e) (w 0x41c29c894d0212 0xcec518874f0666 0x28bc39489070d9a 0x1b3419d8a3108aa))))) (q (q (q (q (w 0x2c044838a2f0e52 0x13c40278478820f 0x31bc460817b066e 0x21d43de87db046e) (w 0x20045b380811152 0x322406b41099162 0xd4a06bc63f13e6 0xa7a0aec10f066e)) (q (w 0x2b544ea894d027e 0x103444e415f994a 0x13dc61f416387a2 0x5d61948c0682db) (w 0x2d620c8c1a900bd 0x66619785d70496 0x1bcc3778c610135 0x152c0b0889c8357))) (q (q (w 0x4846444161956e 0x20c41e87b70f4e 0x7240268189030e 0x220c3f58b330396) (w 0x20a443a86bb0ffe 0x1e940e08373104e 0x25341f4813f03ce 0x28cc4f685830426)) (q (w 0x97c39485d5143e 0x1524388839e809b 0x21ac495804d01d2 0x2ae41bf840f0716) (w 0xbcc00a89d5145e 0x147c2ff897b146e 0x157c50f8567141e 0xd72026c1bf1472)))) (q (q (q (w 0xf540a58c170ae6 0x58444e8163089e 0x20e1e8897b156e 0x6fc51c87930099) (w 0x4863c98a38809b 0xbd405a414b803e 0x127c6d8832700ca 0x115413e830d06fe)) (q (w 0x52c51b86550992 0x157c50f86ed05e6 0x7c51c8567141e 0x84c207804d1462) (w 0x283c2af8a1f0992 0x28c400f8a390ace 0x1940b140b5809a 0x195405a84990852))) (q (q (w 0x1bb422a814b146e 0x157c2b38a1f141e 0x134518801f1472 0xcc18f8ac6809b) (w 0x231c06687611476 0x14e4411882b159e 0x5c44ea824307d2 0x21c51c8015145e)) (q (w 0x160c37684690d9a 0x2c3a05ac94d0992 0x84c61f80b50092 0x132407d850109ee) (w 0x540b886ed08aa 0x11a436680871472 0x3c451c40b5809a 0x33623486cd010e))))))))) (q (q (q (q (q (q (q (q (w 0x4d463688c302ed 0x26ac345811503e2 0xe8437886f31256 0x23c04b889d11c2) (w 0x122c622841f00d6 0x30fc53884f70906 0x26c517873112f6 0x21ac0b881070642)) (q (w 0x5455c80cd13aa 0x21c51c80b51462 0x23e02684690d9a 0x1a2c1d9807318d9) (w 0x1d9420f87770ef6 0x103c039c7310d9e 0x2ae406689d5011e 0x28bc51c80b51462))) (q (q (w 0x1343668015010e 0x882047c51f08d2 0x1d2c3c78a3b1b5e 0x23c51b8b011472) (w 0x4d414f8a2e812f 0x28c46858daf13aa 0x7c3a5838701e6 0x25c4358c3f0242)) (q (w 0x13428f808f146e 0x51c14f80f2811f 0xec16a80f2812f 0x10b43328d4f1b2a) (w 0x1d344ea8097145e 0x28c402687130e2a 0x287c2af8a39003e 0x36bc51c403b811e)))) (q (q (q (w 0x25c07240b58abe 0x28c401d80b5145e 0x287c2af8a39003e 0x113201dc04d011e) (w 0x8dc1c389d50506 0x159c51c801f1462 0x28e40798a2f141e 0x2532047ca0f0ace)) (q (w 0x160c2d4878b07d2 0xbb4144843b09be 0x209c4158883118e 0xccc685813506de) (w 0xc8c4ea89f704be 0x362c3ae8387028a 0x7ac51b862d0d6e 0x147c518873d011e))) (q (q (w 0x28e450f801f0e96 0xec50785670aba 0xe6c090403b809a 0x23c2026c03b120e) (w 0x13451b408f8a3e 0x25e01d89f8809b 0xec4838e93158d 0xb1c03f8812816b)) (q (w 0x129443982830516 0x1fe12f82370042 0x23c2a584d903c5 0xf841f1807f145e) (w 0x1cac51980f51a4a 0x25c4ea804d0d9a 0x28c4318815b042a 0x283c28f80b5011a))))) (q (q (q (q (w 0x2a8c4a6839b1472 0x19a03fc03b120e 0x23c34d8067952e 0x220c1d58a2f081e) (w 0x209c56788750ffe 0x25340e6807f1046 0x85404b89d5009a 0x147c05a808d1462)) (q (w 0xec483839b1472 0x19e28f806680ff 0x19c2d784db1d09 0x228c033c69b0192) (w 0x220c1d58a2f081e 0x209c56788750ffe 0xfa40e68d251046 0x234518807f038a))) (q (q (w 0x1344bd851f016a 0x28e410a809713aa 0x1fe01d89070736 0x2ac4a6886b0425) (w 0xe6c51c82150252 0x1fc22b854b0012 0x2601d890702b6 0x31140ac898f0be5)) (q (w 0x1d3c32a894d0502 0x854049820108aa 0xec483839b1472 0x23e004807f009a) (w 0x24e4a68aa30c6d 0x1fc01d82c1120d 0xfa409480ee8157 0x28e410a809713aa)))) (q (q (q (w 0x23c518807f0736 0x241c05589bb105e 0x107c3e040b58076 0xd2c241806b145e) (w 0x7341098501159a 0x138438980b5129a 0x2ac4dd889d0a96 0x25c4ea804d0e56)) (q (w 0x241c1cd8a39042a 0x28c4004807f0076 0x2db446540ab811e 0xfa46928aad104e) (w 0xa2c0358e930126 0x97c51782370506 0x134310809b0cc2 0x28e410a809713aa))) (q (q (w 0x1fc01d89070736 0x2d60478a310012 0x734066c11f1a49 0x61410a86250baa) (w 0xe6c51c809713aa 0x28c403f803b120e 0x2d4055843b011e 0x3240d286ea81cb)) (q (w 0x25ec20780030d36 0x25c05a80ab009a 0x241c1cd8a3900fe 0x1ac04940038076) (w 0x8dc1418e930516 0x18cc12f8003145e 0x28c407283e9039a 0x25c4ea8009011e)))))) (q (q (q (q (q (w 0x241c1cd8a39042a 0xe6c51c83910076 0x11ca001c03b120e 0x264bd8c3f14e2) (w 0xe4201dc51f19b5 0x1361cd8a390a66 0x29c203fc3b71cd1 0x2b1c1cb88b301fe)) (q (w 0x25ec28f815f10d6 0x30bc5178a310eae 0x23e1cd8907003e 0x1cbc349823b0bbd) (w 0x25e000840e8127 0x2dbc26482130619 0x2ae419386c1081e 0x25ec04b8233002a))) (q (q (w 0x188437984b90de2 0x5ac20740978642 0x18cc31f8a31145e 0x2ae422a84828157) (w 0x25c20782cb0d36 0x188405583210de6 0x1b045b78778812f 0x2aac11240ab8dba)) (q (w 0xe7c1f48a2f018a 0x4d4109894d19a2 0x14943b283a718a6 0x13dc2808c3f0596) (w 0x11a4207804913aa 0x334455c40b58d9a 0x30fc2078765016a 0x25e04b84f70a02)))) (q (q (q (w 0x1bac61f87650155 0x5ac34d847508be 0x28bc2eb840f0596 0x18c431e83211462) (w 0x25ec04b8a0f0c92 0x392a04bcb010c42 0x4544f5895d026a 0x1f6c1d983d91256)) (q (w 0x2ae00189451162 0x22c44158b4106fd 0x28ba05ac73b0eb6 0x21fa062c729112e) (w 0x175c3258475007a 0xf63a7869b11c6 0x178c2ef869501ad 0xdfc116813b050e))) (q (q (w 0x31ac085804706c6 0x24ac0f3820f115a 0x9f451989ed07ba 0x22a443a880105fa) (w 0xdb43858331183e 0xc3ad88b11056 0xf4517813f0e76 0x22c4518882b0f4a)) (q (w 0xfa4062875b016a 0x9f439d82cb0006 0xc940d58a30807b 0x1de40dd87670caa) (w 0x1db423482ab12f6 0x14040b6404784fa 0x9f43bc80470eca 0x1a841098082808f))))) (q (q (q (q (w 0x1d6c4538adf008e 0x1cec16580030116 0xe7a023c03d129a 0xfc1f340838e3a) (w 0x20c1b1837f04a6 0x1f40f886c70216 0x1a8c1f780c111c2 0x147c13e897b0d36)) (q (w 0x1cec1ee892b0596 0x133416740838006 0x9f4041877e8117 0xf44a6827d018a) (w 0x2201ec047141e 0x26c2648a3100e6 0x11c44988a0f00d6 0x84c63780c111c2))) (q (q (w 0x1a8c3508a2f07de 0x2f5c1d9877f0d36 0x147c0a9892b022a 0x1f6c3de8539129a) (w 0x381c19988b11056 0x25c001897b007a 0xa32004c2cb1602 0x204c480817b009e)) (q (w 0xb7c0408293066a 0xecc5b7838306a2 0x1ef423888e10182 0x45445887db1002) (w 0x54c024892b1c0e 0x25ec51989ed07e6 0xf639586cd0006 0x45405589b704d9)))) (q (q (q (w 0x24ac1f8873503ce 0x25ec1ec8b6f0092 0x1cac16587530d9a 0x4544db8382808f) (w 0xf44a6872b03ce 0x341c15e404f8e6a 0x393c3d08c5102ba 0xe0c4708081046e)) (q (w 0x1a6c1f88a2f130e 0x24ac6a283cd0d16 0x20043de8875009e 0x381c45888a90fb6) (w 0x1cac001897b13da 0x275401e894d008e 0x25c4ea86cd0092 0x275417980091602))) (q (q (w 0xd9404e40098012 0xbdc483403d8596 0x1b440940478012 0x4443628b150516) (w 0x1e241dd83b504f6 0x2004752823718de 0x73419987bd0412 0x225c51780471256)) (q (w 0xf44ea8bf11162 0xc51989ed0e6a 0x85458086cd012e 0x2f5a01ec009120e) (w 0x2fc445887bd111a 0xecc10a82cb0006 0x241c01e82cb013a 0x2620780970012))))))) (q (q (q (q (q (q (w 0x154a01ec0390111 0x9c40ab4047899e 0x1e54004404986be 0x1cec03789d88013) (w 0x1bc1e1404f8e6e 0x942036c00900a2 0x1cac371403f807e 0x1b40cf827d184a)) (q (w 0x2b1c08584cb009e 0xb3446b807d0ace 0x1bc47e801113a2 0x411987ed00a2) (w 0x320c363404f8012 0x275c012821d0e52 0x321403687351406 0x1f402789b31cfe))) (q (q (w 0x23f44e888d70ace 0x1443f6806f059a 0x441f2810b0e02 0x4119851f158e) (w 0x1cdc189404f8012 0x294448a89e312b6 0x29440c089e280db 0x1f60c089de80e7)) (q (w 0x229c42f815100a5 0x51c12a8cdf05ce 0x156c5f888b11056 0x20e027898480a7) (w 0x26fa044c211165d 0x4c00d40978422 0x1a1204ec017001a 0x4c2055c04f0f1a)))) (q (q (q (w 0x30447740b5809e 0x321c238895b0766 0x24e429c8333022a 0x20c02789e3122a) (w 0x22c43ed882b016a 0x1cd4055872b0eb6 0x2434380c58f1a 0x3960278bca81af)) (q (w 0x1674077cd9d1d35 0x14c4f140f18b42 0x160c07882330f1a 0x159c06280d70422) (w 0x13c00481cd01ca 0x3d604180ab016a 0x2d4027878d00d9 0x337c1b8406d8156))) (q (q (w 0x20ac03680250466 0x3942b389451162 0x1cd405a804f0012 0xdc2036c3e10156) (w 0x159c06b40fb809e 0x2468a80e500da 0x1e1402d40d7816a 0x2b7c3c68a511a4a)) (q (w 0x22c4453882b10be 0x2d4027855b17e2 0x159c072405b8156 0x3c41088217018a) (w 0x2407a805b0466 0x160c07d80b50106 0x16c0e640c581ae 0x1b410b80f10466))))) (q (q (q (q (w 0x2406b8583018a 0xd6202dc0fb0106 0x1b61f4813f05fa 0x9449c858d12b5) (w 0x1cc12f823306ae 0x159c027800914a2 0x39405a808101f6 0xdfc3c6805b042a)) (q (w 0x13c082805b80b6 0x2efc5e080ee818b 0x84418089b681af 0x1cac027800903ca) (w 0x271c11a842681df 0x2b440880df13e6 0x130c249885109e6 0x1f2423f829d0956))) (q (q (w 0x3bc06b8233087e 0x2b7c42483830102 0x22bc3ed880110be 0x159c4a288b1114e) (w 0x282452d8a51018a 0x1b3402780090b6a 0x2ac39a80b50106 0x16c179878d00b6)) (q (w 0x33842d28e9a80b7 0x16ac1c289e28157 0x73432480ab12b6 0x35c6ce82330ab6) (w 0x2d4041804f1a2a 0x2407282170e56 0x2f0410f8e9a815b 0x2b2062c217177e)))) (q (q (q (w 0xbf41ef40ad8f1a 0x2fc43c3824f0236 0x20c00485b500a6 0x51c02780b50ace) (w 0x16c2029c0ad0466 0x10ec04b86c104e2 0x2403a81f51272 0x2b405a8567013a)) (q (w 0xc8402d835f009e 0x18c4ed40758106 0x175c1af86c104e2 0x20743ec807081bf) (w 0x24e408a8bd71d4e 0xecc03a80df012e 0x27402d85b50816 0x51c19080b50ace))) (q (q (w 0x2fa403b80ad0466 0x20c02780d700a6 0xc5c47740718012 0x5f43c581ed0d6a) (w 0x1664677846d0e0a 0x21943ec814703ea 0x337c41588c71052 0xfbc123811680eb)) (q (w 0x1c41f0807512b6 0x35c119805317d2 0x2d42b3809d0012 0xd7c0278735015a) (w 0x1c6041832100b6 0x4fc1f4811514e5 0x7941088a991272 0x159c00485b500e2)))))) (q (q (q (q (q (w 0x13c39a80b5015a 0x1c41c189e280e3 0xddc04b4071809e 0x192c2eb896f193e) (w 0xcb423c8237148e 0x1464477843b0882 0x1e8435e893903ee 0x17fc3aa81410b32)) (q (w 0x204504809d00b6 0x22c440087db0466 0x159c6be88a710be 0x3bc06b805313c6) (w 0x240418735015a 0x13c05a80710c92 0xdf409680b280eb 0x1c64390871f0036))) (q (q (w 0xc0c6d180d5019e 0xd1404b86c104f2 0x6e1f98751013a 0x175c02c8b590171) (w 0x8b4287801d0c96 0x4241a688ef148e 0x24e408a84710526 0x282420583b30036)) (q (w 0x1ef43ed80d714b6 0x764f183f31162 0x175c67186df0c2d 0x291c11682570c96) (w 0xc141c489f3051a 0x1d4403a895b003a 0x22c4029880113c6 0x2040778d7d01ae)))) (q (q (q (w 0x2439a80710c92 0x159c02d8083009e 0x763c680ad016a 0x93c014405386fe) (w 0x16d411981470462 0x20432480090106 0x85407280b500a6 0x3ec06b804f003a)) (q (w 0x74004808305e6 0x16e00e82f28053 0x23bc02d806d01f5 0x84410c8a991272) (w 0x159c02785b50052 0x2400e821501ca 0x1e3405a80530c92 0x13c55e8984803b))) (q (q (w 0x24e2014c01d0012 0x157c3c6895b01a6 0x9c07d80110466 0x81c10b879301ca) (w 0x13c00480290422 0x7e2013c01d08d2 0x9c00889850f1a 0x242da804f003a)) (q (w 0x241c0268a1e8013 0x4ac5f28362803b 0xa61998526804f 0x5c00680130501) (w 0x4e09f8600801b 0x25429582ef063d 0x1154376848900ca 0x5e00684290a3e))))) (q (q (q (q (w 0x354474d819303b5 0x7ec1ec8c15043a 0x117c74d404d801a 0x1bcc37587190d86) (w 0x30dc0748cac809f 0xe5a029c86b1a22 0x16e28f811d011a 0x2ed474d8c2f01fd)) (q (w 0x4cc01d8d0b10d6 0xee28f831f01ce 0x19623a822912d5 0x297a036c5a91429) (w 0x19043238a4500ca 0x354c01f85f480cb 0xea01fccd10e32 0x7c28f8ac71a22))) (q (q (w 0x1a6c01f40718e96 0x2ed4047403f8cbe 0x20e1d1852a80eb 0x301c32f82410c1d) (w 0x1a0c523408d80e2 0x2752047c9e314a2 0x1e445188a2f0d06 0x59c5d1843b011e)) (q (w 0x301c21c831909da 0xe1c0f5808708d2 0x1c41d0841f0082 0x7c28f83e51a22) (w 0x10604686cd0e96 0x13e668869b009d 0x106006804104e9 0x11a403a8797010d)))) (q (q (q (w 0x3cc60385ed0c1e 0xf9468880711a8a 0x8203ac74b0a3e 0x23639888730622) (w 0x1d4047c79718b5 0x362402f40958082 0x1060208075012a 0xbe203ac3bd06b5)) (q (w 0x282a04ac3d9112e 0x1f6c26784cd192e 0x341c0eb887b0de2 0x3a0c659409d8bfe) (w 0x7bc361809d149e 0x874192895912d6 0x1d4c28f829102a6 0x1a2c1ec8dd90066))) (q (q (w 0x286c6a387671a8a 0x16dc0068a45008a 0x2545228731046e 0x11c20340339472) (w 0x10dc73f88850116 0x32466880c30eca 0x1d4c28f88970d36 0x1f4c56785b7001a)) (q (w 0x286c65f808102fe 0x190455d4047806e 0x25650d8cbf0102 0x14a468884190075) (w 0x291404a803b958e 0x24dc0f98115008e 0x244c51c87530066 0xce00680410a3e)))))))) (q (q (q (q (q (w 0x1b461e808b0aa5 0x2a5c3b284371cfe 0x1a6c0648cd10186 0x382023c00d0a3e) (w 0xea019c0410066 0xee00687530a3e 0x1b61ec88970b6d 0x5f428e8043000d)) (q (w 0x16ec07b80230396 0x2b3c3ec87eb0ad2 0x208c41481a31006 0x14e409f83e90baa) (w 0x2564527858f03de 0x281414881530092 0x1d7c38883d91bb2 0x1d0419987311a8e))) (q (q (w 0xe0c4f085b7001a 0x28e4299806d148a 0xcac3b2804e800f 0x34148832119a2) (w 0x10e51c85b70047 0x126006851f00a5 0x68c56781af06a1 0x14e409f83e91046)) (q (w 0x13e08a83330e82 0xf2a029c04105f1 0x13043e987cd159e 0x23b44b6896b1262) (w 0x1dfc06087650d42 0x4545028a570ef6 0x1b9c1f7829105be 0x141c61b406d801a)))) (q (q (q (w 0x22e065831d03c6 0x5fc476806b0406 0x207409a87d908e2 0x1b41d983510612) (w 0x1241f78a1b197e 0xa44373811503e6 0x163c027406d801a 0x15f4199806d12b2)) (q (w 0x2782036c1f30af2 0x28e4036809d8706 0x29143988007126e 0x14c48980330086) (w 0x10451c88450082 0x102c05883ee800f 0xce00681fb07fe 0x2a41e381a70379))) (q (q (w 0x4b4005820d1ca2 0x1ac0e8896c8017 0x14403789e08083 0x1c029cb830087) (w 0x4450d406d94be 0x20c0738ba680df 0x3428f8d110a56 0x1b400383790107)) (q (w 0x2b610880d68153 0x11a403680070152 0x1cbc027809c8153 0x168c4ac81e70b06) (w 0x244c0218a63126e 0x1b405680070152 0x18ac44340a9800e 0x171452281d7046e))))) (q (q (w 0x244c5278083133a 0x24dc0218a630e5e 0xb2058c37901ae 0x4f423c80a10846) (w 0x1ff440d8177026e 0x8dc11f89c50fa6 0x26740278065148a 0x17fc04185830b3a)) (q (w 0x25640f288ed0162 0x9406b896506f2 0x281449b8115077e 0x2040218a630e5e) (w 0x1b40088a1b0152 0x1b40568913000e 0x2d800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,15033172057),(2,1491011),(3,8265109702512701317173),(4,121),(5,1004389588859494533),(6,163),(7,14161658060),(8,15101255881),(9,84628054247696038992486408),(10,16175112393),(11,4706091022239727576340185552953384),(12,1139543211975827509),(13,40047679166776736796387510854769418293),(14,123159664394264),(15,2040039),(16,35062649252999981638787113),(17,139104396025896),(18,15101255839),(19,6936777500419930759220),(20,11363757329598632009769),(22,9150553418050759794741),(23,62871669742812191268151348),(24,2182459247841193488586122375044405513139085322665981288489),(25,41875570502413332156049304642108162181),(26,16710942744),(27,136354811420792),(29,7933005275835992834101),(30,5091471663011341849636900258873477),(31,76473745654667418477699113),(32,614091104830246274223847972873),(33,139104865755256),(34,9150553444993023058040),(35,51180409901440090695171375331197493268),(36,9335169512215611170936),(37,8412152194057900466201),(38,76473450389647207464935574),(40,16980385847),(41,136354542321777),(42,129659876868988179732037639),(43,7674638256168252833927),(44,1085495068914720932),(45,8523364120096337330296),(46,1117018615159128116),(47,138555176222816),(48,16712081480),(49,72846304058972241673969799),(51,5132046386042076466736625223975047),(52,124825391300854247923982358),(55,1117016417075396680),(56,1121514515185467445),(57,623991299749632836744430034969),(58,11363757328498583478292),(59,1085493419378843688),(62,594266229114309588685242572825),(63,11363757363134139375636),(66,69664075223289610520500923970706688307282865135611185081255175610047324651538),(67,16711024712),(68,1085491220154261661),(69,337600155340132511242784705811553010647160),(70,9334516427587680903209),(71,16913399905),(72,15237474523479363805209),(73,107599010100150317097590829),(74,344406965448638114285713549128252868730900),(75,8301890613867200135325),(76,74960153040596649077022840),(77,132506789158952),(78,136347495350312),(79,85838935588831610712334356),(81,8458074321168365905515481684746257),(83,20770972434753861260879126160298131476),(85,1013432525396377759),(86,132506252402845),(96,1085471976418697361),(98,132506252402841),(99,71938096854073946101915783),(102,257522661627091298389806456873),(104,67103020661321796974485639),(107,132506252402848),(109,131402243891334),(112,1116992773346992169),(116,9335052418625299865762),(118,39549238965584192134316546891953938440),(121,2039848),(124,93091567993669817861349381),(126,138555110064248),(128,277332120254960645426268094510),(129,29319698000338849011802132),(145,75868581696523863687094472),(151,10537312308),(157,6287839163020111044943508718927876),(161,2393542227302386202213211216969736),(162,139103859155163),(164,8052963399303364421297108674666500),(166,15053020597939398524959),(169,1139543207748821149),(170,9150553418602596302968),(178,8523251546600273862791),(183,1026932878649893001),(185,123709689569481),(186,136903627710504),(192,3800421132487614603289),(198,389329884951174371177438964367626783047694),(199,309511608144956658305802092552),(200,136903559970912),(202,8080394567646874599564),(203,986391135013683357),(204,127008962027560),(208,1013396238157119540),(209,2393557084698662332589892580884502),(212,16980582614),(214,250085953045702788528489005064),(220,11363757332347545362452),(223,2039860),(230,1253416),(231,12684861492),(233,8892375605649576943782),(234,16643792983),(240,16710549528),(244,386578382959305066761281567924922548912145),(250,3247018808627060711455),(251,84628054328772926644600837),(254,257522057164172480027539349524),(256,1040449724912705683),(266,1253428),(269,9187478466033005797508),(270,139104395829405),(273,138555176222774),(275,1387177408666705956),(276,1085494519159013581),(277,1117010368754556953),(284,217896187293743957622208512008),(286,881448370804924729788666847237),(288,136905372655817),(290,6004316231099598000573751083728900),(292,217895582757038166813528195080),(294,1085494519158644788),(297,1026915284114505769),(301,2150190453584585897409895756611588),(305,1052357243690878499665100554287),(306,255042247154292218702101422087),(311,1139536065151434805),(312,127005338427432),(313,89464237222577361268318233),(314,136904097587362),(315,8892127869733161902228),(318,16980090932),(319,8855486620552901754921),(328,139104395575458),(329,11363433064927097757716),(330,9335169507267809083512),(331,4169428086949006450729),(332,8486204919017993150497),(335,31133566345106709893292054),(343,33853944789819433645621292),(344,2048741269480584727788373781192724),(345,8080390062947131588740),(346,277331515718263861816842534956),(348,102266259734690),(354,16711122996),(356,9076883578784258318534),(360,69219341984059482428383380),(363,4989982850318530796942535959953552),(365,138554371768461),(368,1139536065151557685),(369,16107044936),(370,136354877857879),(372,963870386418819095),(373,138555109933176),(377,1499188),(380,136355549806712),(381,1108009218089869447),(383,4564037385502212610174862705991721),(387,14610298719827592028177),(391,6937198167393267421107041015103510),(394,11437481273091007356953),(400,16174686248),(402,132503634845858),(403,1085494517682479280),(412,8892371093253386739845),(413,287235942837641606380147515417),(415,12550823988),(416,1040449724912705671),(419,609134811717835086471494066354),(420,1753174),(422,1387141674136010772),(427,14429691956),(428,84628054328759732505067537),(431,132506789404712),(432,128108608430120),(433,846774597487591476),(435,8376907544552654404374835960995895),(436,1396149973036613654),(437,103669226418631032005124134),(447,426024),(448,84628017435285879810891796),(449,1499176),(454,68916520251368111275745332),(458,16711860310),(460,76171219038347235610198157),(468,14362280022),(470,37480832969660160073408558),(471,614090199131996715687700930599),(482,103915527094324),(485,8194856086002234362810171000070164),(486,1139543208554152093),(490,896305396288897076),(493,1032474637598514404287347662873),(498,1761476),(503,105014904504479),(508,8523220018653901873302),(510,139104865665144),(511,623994626140793147029099659421),(525,950348591616016516),(528,2109588500407897883215809248149512),(535,1108003719927685143),(540,1026932878649892996),(546,1906764406486521671394827677384724),(549,138553900974177),(557,250090486997141690403250184197),(561,1022570210552941657016003649558),(568,84628054328772926913060881),(572,402911604467305548626650698080924291088388),(573,1794196),(579,124824837894019089818902550),(585,15053020595190753755202),(589,1761413),(590,932334193576419462),(601,126035128835749417312296977),(612,127008492937417),(620,126457260597391),(652,103367511432038939214684179),(659,11363757328498919055401),(666,8437739917780722073242583626604582),(667,309511608144956658305802051592),(668,1396146124611641369),(669,12617996333166656798742),(677,122060220711062),(684,287228385464641857924936966164),(707,8892371093253386739848),(713,103367511418528140332621849),(728,1071984270166769830),(734,33853723433382603550695449),(752,132506252288157),(757,262474118076966323544475885574),(759,255042247670882120309248696342),(760,8892407134146174632096),(775,1139536064480346269),(802,132506252288159),(835,15101313181),(844,13503521126143398363182),(855,287228385538451353318900047892),(862,103366625961301252495368217),(868,14647012049144898576388),(874,136905304703030),(883,16980517037),(890,1022571721747150195846537592854),(895,232759326963731751916120752136),(896,139103322202327),(903,1139534414541717664),(949,139104999973086),(961,84625951183758698876117000),(976,84628054184645643940839441),(977,1751936540138848260),(978,1396146123605008409),(983,1823994134176776196),(984,1842008532686258180),(989,3514653),(990,3547445),(996,12618036867212637823049),(997,3481873),(998,14942340130748496445506),(1002,3449113),(1004,3514649),(1005,3547417),(1008,3416349),(1009,38365811920806453636391324482660539411576364630033),(1011,3383583),(1013,3514655),(1014,139103322169497),(1023,3481897),(1024,3547433),(1030,1842030525603495980),(1033,33853833920188962826453008),(1042,3137847),(1045,3547447),(1056,262470492037476332793527459884),(1058,138555109081185),(1059,3481929),(1068,136347495702615),(1071,3383639),(1074,3514711),(1077,14430085321),(1082,3416421),(1084,136905304703000),(1088,123708817088672),(1092,32702415023542671729326757736682542253991788879876),(1094,1761301),(1098,11400231966485950660616),(1099,139104396026044),(1105,139104395944136),(1116,3416445),(1119,125908712833230),(1140,1013431975907934236),(1169,968374537145335967),(1202,16175079569),(1205,1117012568181407864),(1206,9150485859658302169097),(1207,8560329707622524969126),(1209,115462211051653),(1223,1108005919286091926),(1230,125909182701783),(1241,1040455223410835663),(1244,11363757328498918924313),(1250,11363757328497979400217),(1251,89464237222577361335427080),(1254,124825059259460919809728537),(1262,711652309847171095),(1272,255046176938117856474140295190),(1275,125908712874190),(1277,15101190304),(1283,1116972980930379896),(1299,1085498367919530129),(1317,255046176163273525740431646761),(1333,88517128732700),(1334,2089320948503085798949074168365064),(1335,3383607),(1337,2393542229418190921537392270819348),(1341,2393557092255444932944096265420817),(1343,12617996333166656643094),(1345,16980476052),(1347,11437373172956055117855),(1348,3383679),(1349,15369609364),(1355,16980566252),(1359,1116981226327769118),(1360,10268639272),(1362,132506252460233),(1374,132506252288160),(1383,3416373),(1389,16845930644),(1391,3383655),(1399,135254830145686),(1402,2048763556934763688188181169250326),(1406,136353804632183),(1416,2150158270771006118234128973406212),(1420,96767761178685),(1429,88517128732696),(1436,14905446623357811671084),(1440,93695551328666361425813529),(1451,1720341),(1455,89464237222577360865640456),(1459,89464237222577360865640473),(1463,139100905914530),(1470,15101190297),(1472,14430011540),(1473,138555109081201),(1476,1085498367650930864),(1479,12618036865012607475737),(1483,136355548995704),(1486,1108009218089869510),(1490,9150553435095270719608),(1497,33551491928950896100589612),(1499,103367511454560235886788630),(1504,123709756727456),(1505,389300641935207681905832873525591345864708),(1511,15235317908),(1512,1139548160853319868),(1523,3813588059840100953665745196412329075820142596),(1529,1117002664724062233),(1539,16712007895),(1540,287228385538451353318900097044),(1550,1396163717401862163),(1561,132506251952273),(1563,9150589481488032718968),(1564,9150553444993023074424),(1590,107598678076773038438522948),(1595,124825059259460919339827225),(1615,8892375605650314944687),(1620,72845455265533977341075596),(1630,107599010100150317097787465),(1631,1117002665260949529),(1640,139105000104165),(1647,11437373172956055117849),(1649,1085497268072390820),(1656,2231322579063310946033274303594518),(1667,107598678076772488547999780),(1669,1108003719927685270),(1672,1720453),(1674,15101313177),(1677,819743649310359582),(1682,11437445230550093045801),(1693,105015642783906),(1698,16980476061),(1699,16980590749),(1711,9150598490336890331256),(1712,131951596675096),(1713,9150598493085333971064),(1716,1085491219147260063),(1720,14429692057),(1730,41210571074357361143712565876545994872),(1733,138554573062240),(1742,132506252320928),(1744,126456051982423),(1751,136905708314825),(1768,6715339975152680247319),(1780,127558718603397),(1782,93997782959210404992327709),(1787,1126021967331451037),(1791,84930507212178157044424729),(1798,8892375592454497632431),(1807,74961702787801061480702072),(1822,8892375605649106927791),(1838,137998642552965),(1842,1026935627428962436),(1845,8376887734489157882410459524702212),(1852,1085491220153884817),(1853,1085491220153868433),(1855,125908712800453),(1869,14631420108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2686759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x171c3b581730245 0x8441ec870e809f 0x13c2d08e9b00e2 0xb2027c01f0e02) (w 0x12d41f2402d80e2 0x27ec2e88bc11d36 0x1e003802d0422 0xb64ce800d04e9)) (q (w 0x342a032c1cd000d 0x34442948e7f02aa 0x334454b871b0eca 0x7f44f0406d8d36) (w 0x293c1c285d50c52 0x14a4085805b083e 0x1c28f852b1a22 0xbe40e6806d148a))) (q (q (w 0x24da036c00714c6 0x1b42bf80839ae2 0x172a036c0071472 0x27840108a45133a) (w 0x49c02d8a4f070a 0xefc032872f042e 0x1b400387ed14c6 0x1c041851f0a56)) (q (w 0x5a003c0070736 0x13241b08c370b4e 0x2dbc04f8ca8802f 0x23b406082030766) (w 0x21c42e184e309de 0x1f4c3ed87870fc2 0x25640f9817914e6 0x19600681150206)))) (q (q (q (w 0x29bc56f82630795 0x1f4c3e887d7159e 0x22c5b7406d8666 0x23b403580c10406) (w 0x1ebc036847102fe 0x1c03281350272 0x25643a28a0514ae 0x7cc13281150206)) (q (w 0xa42032c00d0666 0x192036c00d07ea 0xccc50d845b0c4e 0x1b40118a450e62) (w 0x7cc08a810312b2 0x40c4ac8049126e 0x8e4228937022a 0x1f643f581870109))) (q (q (w 0x208c41481a3159e 0x7cc29c858f07d2 0x4fc3988333022a 0x281452b804912b2) (w 0x2114024c015148a 0x1d140118cbf0ac6 0x28e4527809d126e 0x1442011c2f91226)) (q (w 0x2e2437883030196 0xd7c13886c103a6 0x34190806d0522 0x5e17c8023002e) (w 0x40c65f85630091 0x25641c189e10e82 0x24dc08a8a39002e 0x28e442282f91226))))) (q (q (q (q (w 0x5c0a982f8802f 0x38341e64023801a 0x3465f809b052a 0x8c08189588093) (w 0x5c1ec8049111a 0x244c51c82f90642 0x152a00bc2eb013a 0x256409a8c3701d2)) (q (w 0x454199810315ea 0x344358037148a 0x132419d8a4e8047 0x1cc461c8c3713c2) (w 0x1264358037148a 0x4fc01dc03b13c1 0xa7c01d40659226 0x23b42868587149e))) (q (q (w 0x1ae0bb806b00f6 0xa5418d8327149d 0xf644f083cd011a 0x3401b8a45008a) (w 0x351c01e8438808b 0xf6444b8d451702 0x5a4026403d843a 0x11a026c0e107e6)) (q (w 0x2040bf87d3159e 0x95c49189e0808f 0xac45b383310666 0x1f5c3ff8047148a) (w 0x2c42023c08102fe 0x6d40db82350316 0x2b3c14987e10492 0x1b608a817f0fa6)))) (q (q (q (w 0xf6c13983ad138d 0xed444b8a450c82 0x1394277806d0766 0x25642c785c309ce) (w 0x281452b8007008e 0x1f5c3ff87d30d9a 0x2040bf87db10e2 0x21143b6811503e6)) (q (w 0x8c01d40479436 0x24dc00b8a391226 0x5c17c8937008e 0x28e442289131472) (w 0x2e9419c8a4e8047 0x113c27b8d0b0062 0xecc4f082950ea6 0x21d4537834d0a72))) (q (q (w 0x147c3e987d1159e 0xdc52282370e62 0x2564032806b0eda 0xbe436680170092) (w 0x291449b811503e6 0x28e40118cbf006e 0xc1c07140239226 0x2840bb86c9038e)) (q (w 0x2112018c18900f6 0x252011ca390046 0x25640858a4503de 0xf64026803d112e) (w 0xbe400b8a391226 0xde51c88450046 0x5c51c80451089 0x5e01b802305f2)))))) (q (q (q (q (q (w 0x8645e08d5f0ba1 0x45444a81b88047 0x14c00b4037877e 0x3415c403b94be) (w 0x11600683ee807b 0x106a023c00d0789 0x341924049801a 0x14e00683d4809b)) (q (w 0x86a032c00d1a75 0x3424e406b801a 0x20e006827680db 0xba042c00d07fd) (w 0x3404b402f801a 0x3600680668117 0xda033c07b0f05 0x2a7c06b4037827e))) (q (q (w 0x29bc01d85b50a72 0x298c19989b9102e 0x25648980170086 0xec04a80ad126d) (w 0x289a04ac09d002e 0x15e02b80eb01b6 0x7941088037126d 0x244c01280d712b2)) (q (w 0x5c01d804314c6 0x244c04a808113c2 0xfac2cd8bc2806f 0x28405282af056a) (w 0x1d403f87750316 0x22e43f381b5036e 0x1f4c3e887e1159e 0xefc08a872f02ee)))) (q (q (q (w 0x267457740978ec2 0x1c2ed8097026a 0x10c5318a0514ae 0x244c04a80810d9a) (w 0x944ac80370ea6 0x24dc01188ed03ca 0x5c01d80d70422 0x6dc06e8030806f)) (q (w 0x1f2c3ec87bb036a 0x6b44e2881b103a 0xefc08a8081046e 0xc401b8a448063) (w 0x79410888ed126e 0x9406b802312b2 0x244c5028a57000e 0x5c01d804314c6))) (q (q (w 0x15a003ca1b012a 0x143c108869d015e 0x440034031865a 0x263c45f4007802e) (w 0x16a00bc51f1a16 0x2e0a01bc52b1a22 0xbe452f80070fda 0x15e55080068077)) (q (w 0x78c52283fb17a1 0x10ec26c87111496 0x293c50d854b0a9a 0x1c0ff81590a3e) (w 0x14a42198a4480b7 0x2f440b74095811a 0x1c441d98b810306 0x153402d80d100da))))) (q (q (q (q (w 0xec0ac81ff186e 0x2a0a02dc0070a3e 0x2914006869b00da 0x25641f48d251bda) (w 0x15c04a896b00b6 0x278401d89371146 0x2114003851f149e 0x147c01b400d9472)) (q (w 0x1a006c00d000e 0x1c062800d070a 0x234522400d8076 0x2784006803b002a) (w 0x291201bc057149e 0xefc3978021002a 0x24dc4f0803714c6 0x15c527800d0076))) (q (q (w 0x281a010c007070a 0x8041a0851f12e6 0x36003800d0042 0x1e0068d71000d) (w 0x9fc3ae400d81e6 0x50c09a80168043 0xccc081825f12ae 0x158c3a586d50e7a)) (q (w 0x223400f8a4d0102 0x7c3a580210f2e 0x5e003800d1ac2 0x5e00b87971431) (w 0x27da01bc78f00bd 0x97c0a28143085e 0xe1c4ea875d0666 0x28c4001851f0e96)))) (q (q (q (w 0x28c439e888d003e 0x26740354003803e 0x147c001852b0936 0x1a001c0811b16) (w 0x1c00b8003005a 0x343a58021001a 0x241a001c007003e 0xb8401b4021805a)) (q (w 0xc48889070042 0x172a001c007002e 0x9fc50e899d05fe 0xe1c4e8875d00a2) (w 0xc507874b003e 0xe6c003800d002e 0x1c0ba8003800e 0x28c414b8a2e802f))) (q (q (w 0x1e5c3c7805f00a2 0x1c3a5801f1b5e 0xc23482e3002e 0x11a43cb82e2802f) (w 0x17c02789d48043 0xb8a010c021070e 0x5c01084690f1e 0x1c1cd8003000e)) (q (w 0x24bc08a82b08007 0x112a00bc5630532 0xd451e80170c1e 0x197c3668087003e) (w 0x183c03840178666 0xb60038a470043 0xde39886cd0675 0xb401b808d1229))))))) (q (q (q (q (q (q (w 0x5c3c8800d0006 0x3400180070cbe 0x860108006802f 0x197c01087910445) (w 0x301c00b8003000e 0x16f45174017800e 0x35c10880708043 0x27540108906805b)) (q (w 0x7c1c3802d1462 0x5c603865f0d9a 0x9040068003000e 0x1c1cd80070006) (w 0xc42c8a2a8007 0x28e402180fc800f 0x454053400d800e 0x1f443868068802f))) (q (q (w 0xb600183fc8043 0x2b3c2438b190371 0xde0bd87d30fa2 0xee24a84f91c3d) (w 0xacc0ca8e5d1bed 0x13e2818d6312d6 0x2040c7802102f5 0x286c51581150706)) (q (w 0x8648980030456 0x1f2423b84e91765 0x1bd4423807f00ea 0x1f443eb8acf10be) (w 0x1cbc21f817b0fa6 0x1742028c6350102 0x23b4028810b009e 0x8ac50d8a2b140a)))) (q (q (q (w 0x298c52789130006 0x30cc00689370076 0x13e4f080210706 0x1e143c3846306cd) (w 0xefc4dc86af102e 0x146199872f022a 0x25b40208d631cf5 0x20ac18a8cf08083)) (q (w 0x291443385d50c4e 0x387c2c18077061e 0x8ac0e2800d11d2 0x6040ea8a39087e) (w 0xc5158a1b1226 0xe41594057926e 0x6546fb8adb0a1e 0x15c2818d6312d6))) (q (q (w 0xec02080370216 0x6041908051126e 0x10fc489822b001a 0x28ac0ea8a391436) (w 0x28e454f804f0006 0x298c0e2800d03aa 0xc5158a4f005a 0x1e43c38e6a805b)) (q (w 0x26e40c786af102e 0xe6199872f077e 0x1b0466f83e10115 0x95c3e885b114de) (w 0xdc0a1817b0876 0xd7c01c89370082 0x17fc1158a1b0642 0x34515800114c6))))) (q (q (q (q (w 0x2784199800315fa 0x66401940379226 0x25aa019c35f0642 0xec0448e7b0566) (w 0x1bcc16d81c28073 0x167c1148503010a 0x24dc01980391ac6 0x4489810b022a)) (q (w 0xd7c19080031456 0xce0708037001a 0x175c67185f10c29 0x160c522843b0c96) (w 0x29fc11682370a7e 0x244c4dc89c50e1a 0x28ac0008a63001a 0x217c3e98acf0006))) (q (q (w 0x26416b40018fa2 0xcb402680830076 0x6e3a880030036 0x24dc08a800102f5) (w 0x1cfc1c180810036 0x28e454f80330ea2 0x34515802d000e 0xc1158a1b038a)) (q (w 0x2b7c44440019226 0x1f443858235045e 0x7c423885370492 0xefc08a86350102) (w 0xce4b288ec805b 0x295c5028937005a 0x298c00689130456 0x293c21f82e50086)))) (q (q (q (w 0xb650d80031456 0x358a01bc0891b09 0xb401d80371b3a 0x35a4006402d801a) (w 0x78c02c8d62806f 0xfe452280d90c96 0xcc4116823702ca 0x23b40f885370492)) (q (w 0xefc4898115001a 0x6c49b803712ca 0x298c1c18081005a 0x1c51c8a9f0086) (w 0x8ac50d81c5001a 0x51c4f083f3026a 0xc51589130002 0x6e71e808a8003))) (q (q (w 0x400386451471 0xefc00b4001801a 0x286c21f81f4802f 0x44ac80031456) (w 0x632016ca4f013a 0x224434c82a305e2 0x14643c581490fba 0x219446381f70b26)) (q (w 0x20a441587d10fd6 0xfa429c843d139a 0x1d840a081f5002e 0x1cfc04e80178b32) (w 0xc515802d0bfe 0x44ac86cd1226 0x28e40218a63001a 0x5a016ca1b000e)))))) (q (q (q (q (q (w 0x1b344f08afd0302 0xc515800112b2 0x10c531800d1226 0xb450d80071472) (w 0x136c063808a806f 0x148c00780650092 0x844018852f05a2 0x2e5e78e7b0016)) (q (w 0x27c4049822704b5 0x2c52285d5046e 0x7dc0bd810b021e 0x1f6c3de887511da) (w 0x219c430841f03da 0x16645c78a6d0dfe 0x2040068a57140a 0x24dc50d8635087e))) (q (q (w 0x10c53180370042 0x50401680071472 0xc515800112b2 0x1e82005ca4f1226) (w 0xcb447680910fa2 0x5040068a4f0016 0xc515800112b2 0x2e0168a1b1226)) (q (w 0x79c1df85990889 0x44ac8141022a 0x10c53180031456 0x8648980071472) (w 0x25bc64f83770115 0x32f2018c64b0bae 0x1c240188a450c82 0x164c29e80f917ce)))) (q (q (q (w 0x2b3c43a885f14fe 0x1f4c3e8843b087a 0x295c502817d0dfe 0x298c3978141001a) (w 0x2040038a390086 0xdc4898a1b005a 0x1cfc01089370016 0x28ac00089590b32)) (q (w 0x1a7c03240318006 0x6e325801b0de6 0x9cc22085270bd5 0x89c29d8a7f16be) (w 0x1f5c567885f0ffe 0x8dc04087d30fa2 0x2f9c3848cbc8073 0x21d442f85930a7a))) (q (q (w 0x110423c87fd0ff6 0x19040408141087a 0x149c38580928077 0x9cc4e382271026) (w 0x218440087bd10ea 0x43c01d86bd10ce 0x190401c81f702f6 0x143c00d8a45046e)) (q (w 0x166401881ed11da 0x1b3452b8a050e7e 0x44ac8141001a 0x10c53180031456) (w 0xb404080071472 0xdc1b289131436 0x8449b800b0bfe 0x145416488be8037))))) (q (q (q (q (w 0xe453d843b148a 0x7b43d085990dfe 0xc6c476873f032e 0x24dc00d832d009a) (w 0x2c2ff87510042 0xb4040803706ca 0x5040068a571436 0xc515800112b2)) (q (w 0x28e40218a631226 0x178449b400b800e 0x1c51c800d0042 0x156404e400b8016) (w 0x454397800112b2 0x342f08937077e 0xc515800b17e6 0x28e40218a631226))) (q (q (w 0x19c019401b800e 0x8dc4e2881d0fb2 0x291449b81150036 0x2c5f980150bc2) (w 0x1c51c804314c6 0x28ac00089590282 0x600689130006 0x2f0c019400b839a)) (q (w 0x46456787eb0052 0x2a1c60488231052 0x358c4ac814f07d2 0x345439783bf0b06) (w 0x85c0218d9d14c6 0xc5158a57140a 0x40038a390016 0x11ec4b5400b926e)))) (q (q (q (w 0x4941058d9d16fa 0x28e400689e10016 0x2003c001000e 0x2762000c007070a) (w 0x1e00f8035028e 0x2e00080030351 0x2e005808f1b15 0x642006c39b1229)) (q (w 0xc1ca40158006 0x16d400a401b8002 0x861c38000802b 0x2c3c780150001) (w 0x17bc1cd89dc8017 0xe6c47940158666 0xe1c03e80f28053 0x286400f8a4d10f2))) (q (q (w 0x400580031452 0xb423482e2805b 0x3674055400b8016 0xc60798000805b) (w 0x1e2a016c02d0b95 0x1b9c01f4033904a 0xc0d48072806f 0x6c0188001003e)) (q (w 0x1b3400080870f22 0x644ec40398016 0x2c000801f1462 0x275401b826e8033) (w 0x2c00080190302 0x6623480310036 0x24bc6ce80ab0d0d 0x5c0c78a6b12a2)))))))) (q (q (q (q (q (q (w 0x28c44ec80070666 0x15746d0800b0d9a 0xe400c80730102 0xc4000801f0036) (w 0x138c68d85ce800f 0x1bfc21085830b32 0x10fc31a80810aba 0xba200bc18113aa)) (q (w 0xc00b8dd1005a 0x6c018818113aa 0x30cc46b40178016 0x794016894303da) (w 0x1c0c089d5002e 0xe400d80310016 0x2c3668001010e 0x6a400640078042))) (q (q (w 0xc00380010f22 0x4030800a801b 0x54103802c802f 0xc00383a9006a) (w 0x78200ac00b0002 0xc400a8001000e 0xc003800d003a 0x2cac016400d802e)) (q (w 0xdac5db40158052 0x1d0c2cc83e9019a 0x78400a814f04be 0x155421f8635003a) (w 0x2c366808701e6 0xd400680030752 0x3a6a000c0070002 0x4450c40038452)))) (q (q (q (w 0x172c44080aa800f 0x600480008017 0x41bf400d842a 0x241628a62802b) (w 0x9f444b40178002 0x10c17c40198002 0x6fc00480170032 0x2448940178002)) (q (w 0x16942cf80028033 0x410a80188007 0xdb412c8b388033 0x1c514401b86d2) (w 0x763c88016800f 0x40048357126d 0x2ec22180548043 0x44c12287f10f46))) (q (q (w 0x1ffc3ec8177021a 0x4fc3d288271052 0x35c4ac88ed03ca 0xd9400280250046) (w 0x431a825f0102 0x5c2ed8a1b172e 0x8402e80150032 0x24515801d1472)) (q (w 0x14c5ce40218002 0x26cc45f852b05f6 0x28e40108a4f0e9e 0x24515851f003a) (w 0x1afc74d40218002 0x143c73d86f10ae2 0x6840e180b7065a 0x192c6f481cf0422))))) (q (q (q (q (w 0x60452785d7049a 0x286c00a80190042 0x7451c8a8b00ba 0x2e5c000812f0012) (w 0x18a00ec009002e 0x674503803d009a 0x37a44b585770336 0x11400185d70c96)) (q (w 0x438a8711049a 0x143c01780c08007 0x37fc009402991da 0xeba009c3e90b32) (w 0x1e1c37f8c770876 0xd1a016c14701da 0x3c4b58003067e 0x1b0435f8047007a))) (q (q (w 0x412680450bae 0xd6401687d08007 0x293c0a3808103e2 0x28e400180290302) (w 0x4c4ac80450f22 0x7449b864b049a 0x845f98181149e 0x5402e8a1b0102)) (q (w 0x400480170032 0x28e40098a9f1b3a 0x2fcc04080170f22 0x64010801d126e) (w 0x2402e8a1b002a 0x210400d40038002 0x3e1b280050f9a 0x2400b8003172d)))) (q (q (q (w 0x5e00082f28007 0xc00dc00913c2 0x6fa001c001037e 0x41b1401d8002) (w 0xa6000812e8043 0xe32016c001008d 0x4025402f8002 0xd600083568063)) (q (w 0x9a01bc001039d 0x60450d40018002 0x17c53140279456 0xee00e89128073) (w 0x203201ec0091471 0x5201fc3c10772 0x2451c89130062 0x75400e8003001a))) (q (q (w 0xc600e803d003a 0xc004801d1489 0x460088030807b 0x36004800d0075) (w 0x10a003c469000d 0x16d40048039003a 0x2f408040398062 0x72c636878b017e)) (q (w 0x160c43a87e71512 0x5dc2e387d30fa2 0x344420f810b1cca 0x15ec3b883e50a56) (w 0xf439687610b02 0x4fc1b280050e82 0xc018851f07d2 0x96401f81e88077)))))) (q (q (q (q (q (w 0x1f8c3d2859b029a 0x1f543f084b314de 0x140bb87d30fa2 0xfa409f808106ca) (w 0x23b40f2803b16ae 0xd401180d7126e 0x2040188a570a3e 0x256450d803d002a)) (q (w 0x2400680390022 0x6c00e8031004a 0x19040374005803a 0xf40048031002a) (w 0x143108c07000a 0x3cc52f40058692 0x9fa006c0050012 0x28a43a5875d000e))) (q (q (w 0xc40068003003e 0x16002800914be 0x401082d304a5 0x1c8c00180290386) (w 0x84401b85e1005e 0x2af401840018006 0x341c0158bc2800f 0x21d405187eb18da)) (q (w 0x97c5a085351052 0x19543458a4f0baa 0x295c37886ef0c42 0x363968147140a) (w 0x1f6c295810b00cd 0x1e2c2d988c70a42 0x102400686b509b6 0x1cfc299803d154a)))) (q (q (q (w 0x298c3b08019028e 0xfa400285990086 0x54000893713c2 0x1c10c88ed0a12) (w 0x4c004803112b2 0x1c10c88ed00f6 0x25644f08019000a 0xc400a8001126e)) (q (w 0x20400940078012 0x24dc0038bf31436 0x5400280310002 0x244ac89e10032) (w 0x4ec35a8032800f 0x1dd43458693144e 0x23b408981b10366 0x1f441ac838102fa))) (q (q (w 0x295c39f89cd116e 0x1cb43b089e1028e 0x2fcc01e804314c6 0x2040008937000a) (w 0x1c103800b1436 0x5400c80090062 0x1c2c349823c801b 0x30741b6800f0f62)) (q (w 0x21d42598a6f0926 0x8e43e987d104ba 0x1cb40a381f106b2 0x23b2007c0810c82) (w 0x165c2c8800f1cf2 0x1cfc01e800d0b06 0x10c5318a0514ae 0x449b8a1b17e6))))) (q (q (q (w 0xc400382070016 0x1400c801513c2 0x28c420400d8012 0x1c2428b843d0966) (w 0xd6453d86ff0fa6 0x140a3873f03e2 0x3e040803d0c82 0xb436083991951)) (q (w 0x81c287832d0182 0x1e1c00740038006 0x341f0800311da 0x286c0138937149e) (w 0x14cc005800117e6 0x27845028a57002a 0x10c53180050032 0xc40048007040e))) (w 0x297a000c01d002e 0x600e80010012 0x878f0071 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h92 h96 h106 h108 h110 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2686759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z4095,Z810,Z810⟩,(R u96 (R u92 Z1638 92) 96),Z2604⟩,⟨⟨Z161,Z3787,Z161,Z161⟩,Z989,Z1863,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3927,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),Z2049,(R u57 Z2922 57)⟩,⟨⟨(R u92 Z603 92),Z4003,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1424 92),Z2349,(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1724,Z2647⟩,⟨⟨Z258,Z3840,Z258,Z258⟩,(R u21 Z1049 21),(R u101 Z1896 101),Z2793⟩,⟨⟨(R u106 Z492 106),Z3945,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1221,(R u121 (R u106 Z2096 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R Z666 u69 69),Z4024,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1447,Z2413,(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨Z904,Z4143,Z904,Z904⟩,Z1774,Z2663⟩,⟨⟨(R Z323 u5 5),Z3881,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),Z1958,Z2839⟩,⟨⟨Z519,Z3964,Z519,Z519⟩,(R u121 Z1271 121),Z2195,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z722 u110 110),Z4043,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1520,(R u64 Z2455 64),Z3347⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z946,Z4163,Z946,Z946⟩,Z1811,Z2685⟩,⟨⟨Z375,Z3909,Z375,Z375⟩,(R u21 Z1130 21),Z2009,Z2897⟩,⟨⟨Z551,Z3983,Z551,Z551⟩,(R u92 Z1328 92),Z2240,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z774,Z4062,Z774,Z774⟩,Z1553,Z2564,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z815 96),Z4099,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u96 (R u92 Z1649 92) 96),Z2619⟩,⟨⟨Z173,Z3810,Z173,Z173⟩,(R Z1011 u28 28),(R Z1868 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,Z1189,Z2054,(R u57 Z2926 57)⟩,⟨⟨Z621,Z4008,Z621,Z621⟩,(R u92 Z1430 92),(R u63 Z2388 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4129,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u106 Z1749 106),Z2651⟩,⟨⟨Z284,Z3859,Z284,Z284⟩,(R u85 Z1061 85),Z1905,Z2797⟩,⟨⟨(R u106 Z501 106),Z3951,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1225 96),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u57 Z2948 57)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,(R u85 Z1481 85),Z2426,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z924,Z4148,Z924,Z924⟩,Z1787,Z2667⟩,⟨⟨Z333,Z3888,Z333,Z333⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,Z1288,(R Z2217 u108 108),(R u121 Z3027 121)⟩,⟨⟨Z747,Z4047,Z747,Z747⟩,(R u96 Z1530 96),(R (R Z2483 u108 108) u110 110),Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,Z959,Z1818,Z2689⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,(R u21 Z1141 21),Z2024,(R Z2906 u128 128)⟩,⟨⟨Z557,Z3989,Z557,Z557⟩,(R Z1362 u28 28),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨Z779,Z4083,Z779,Z779⟩,(R u63 Z1572 63),Z2573,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z819 96),Z4106,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2632⟩,⟨⟨Z180,Z3821,Z180,Z180⟩,(R u92 Z1020 92),(R u37 Z1878 37),Z2770⟩,⟨⟨Z465,Z3936,Z465,Z465⟩,(R Z1206 u32 32),Z2059,(R u121 Z2935 121)⟩,⟨⟨Z645,Z4012,Z645,Z645⟩,(R u92 Z1434 92),(R u63 Z2394 63),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z4134,Z895,Z895⟩,Z1754,Z2655⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,(R u85 Z1066 85),(R u37 Z1915 37),Z2803⟩,⟨⟨(R u106 Z505 106),Z3955,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1235,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u57 Z2955 57)⟩,⟨⟨Z683,Z4032,Z683,Z683⟩,Z1496,(R Z2433 u127 127),Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z930,Z4152,Z930,Z930⟩,Z1797,Z2677⟩,⟨⟨Z344,Z3899,Z344,Z344⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2863⟩,⟨⟨Z532,Z3974,Z532,Z532⟩,(R Z1311 u28 28),(R Z2221 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z755,Z4053,Z755,Z755⟩,(R u96 Z1538 96),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3432⟩⟩,⟨⟨⟨Z150,Z3764,Z150,Z150⟩,Z969,Z1840,Z2693⟩,⟨⟨Z406,Z3918,Z406,Z406⟩,(R u21 Z1145 21),Z2030,(R Z2910 u128 128)⟩,⟨⟨Z565,Z3993,Z565,Z565⟩,(R Z1366 u28 28),(R u101 Z2317 101),(R u64 Z3172 64)⟩,⟨⟨Z788,Z4087,Z788,Z788⟩,(R u96 Z1584 96),Z2583,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z823 96),Z4110,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2643⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,(R u92 Z1033 92),(R u101 Z1891 101),Z2777⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,(R u96 Z1216 96),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z656,Z4018,Z656,Z656⟩,(R u96 (R u92 Z1438 92) 96),(R u63 Z2401 63),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z4138,Z899,Z899⟩,Z1761,Z2659⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u63 Z2823 63)⟩,⟨⟨Z515,Z3959,Z515,Z515⟩,(R u57 Z1248 57),Z2191,(R u57 Z3002 57)⟩,⟨⟨Z698,Z4038,Z698,Z698⟩,Z1510,(R u64 Z2443 64),Z3335⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z4157,Z941,Z941⟩,Z1801,Z2681⟩,⟨⟨(R Z349 u69 69),Z3904,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u64 Z2879 64)⟩,⟨⟨Z545,Z3978,Z545,Z545⟩,(R u92 Z1317 92),Z2230,(R u64 Z3069 64)⟩,⟨⟨Z765,Z4058,Z765,Z765⟩,(R u96 Z1542 96),Z2537,Z3437⟩⟩,⟨⟨⟨Z156,Z3782,Z156,Z156⟩,Z980,Z1844,Z2699⟩,⟨⟨Z429,Z3922,Z429,Z429⟩,(R u85 Z1166 85),Z2045,(R u57 Z2917 57)⟩,⟨⟨(R Z588 u28 28),Z3999,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 Z1373 92),Z2333,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z801 u32 32),Z4091,(R Z801 u32 32),(R Z801 u32 32)⟩,Z1596,(R Z2591 u122 122),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z811 96),Z4096,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u96 (R u92 Z1643 92) 96),Z2615⟩,⟨⟨Z163,Z3789,Z163,Z163⟩,Z990,(R Z1865 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3928,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,Z2051,(R u57 Z2923 57)⟩,⟨⟨(R Z613 u108 108),Z4004,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 (R u92 Z1425 92) 96),Z2382,(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1728,Z2648⟩,⟨⟨Z261,Z3841,Z261,Z261⟩,(R u21 Z1050 21),(R u101 Z1898 101),Z2794⟩,⟨⟨(R u106 Z495 106),Z3947,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1222 96),(R u121 (R u106 Z2100 106) 121),(R u121 Z2944 121)⟩,⟨⟨(R Z668 u69 69),Z4025,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1449 21),Z2415,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,Z4144,Z906,Z906⟩,Z1775,Z2664⟩,⟨⟨(R Z326 u5 5),Z3883,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z2842⟩,⟨⟨Z520,Z3965,Z520,Z520⟩,(R u121 Z1274 121),Z2196,(R u57 Z3013 57)⟩,⟨⟨(R Z723 u110 110),Z4044,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1524 u32 32),Z2457,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z954,Z4165,Z954,Z954⟩,Z1813,Z2686⟩,⟨⟨Z378,Z3910,Z378,Z378⟩,(R u21 Z1131 21),Z2011,Z2898⟩,⟨⟨Z554,Z3984,Z554,Z554⟩,(R Z1339 u122 122),Z2241,(R u57 Z3124 57)⟩,⟨⟨Z775,Z4063,Z775,Z775⟩,(R u63 Z1566 63),Z2565,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4100,Z816,Z816⟩,(R (R u96 Z1656 96) u128 128),Z2620⟩,⟨⟨Z174,Z3816,Z174,Z174⟩,(R Z1013 u28 28),(R Z1869 u108 108),Z2753⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,Z1194,Z2055,(R u57 Z2927 57)⟩,⟨⟨Z622,Z4009,Z622,Z622⟩,(R u96 (R u92 Z1431 92) 96),Z2389,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4130,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1750,Z2652⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,(R u85 Z1062 85),(R u37 Z1906 37),Z2798⟩,⟨⟨Z502,Z3952,Z502,Z502⟩,(R u96 Z1226 96),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u57 Z2950 57)⟩,⟨⟨Z674,Z4029,Z674,Z674⟩,(R u85 Z1487 85),(R Z2429 u127 127),Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,Z4149,Z925,Z925⟩,Z1788,Z2674⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,Z1102,(R u37 Z1971 37),(R Z2858 u127 127)⟩,⟨⟨Z528,Z3971,Z528,Z528⟩,Z1305,(R Z2218 u108 108),(R u121 Z3028 121)⟩,⟨⟨Z749,Z4048,Z749,Z749⟩,Z1533,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3395⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,Z962,Z1822,Z2690⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,(R u21 Z1142 21),Z2026,(R Z2907 u128 128)⟩,⟨⟨Z558,Z3990,Z558,Z558⟩,(R Z1363 u28 28),(R u37 Z2296 37),(R Z3155 u127 127)⟩,⟨⟨Z781,Z4084,Z781,Z781⟩,(R u63 Z1573 63),Z2574,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z820 96),Z4107,(R u96 Z820 96),(R u96 Z820 96)⟩,(R u37 (R u1 Z1677 1) 37),Z2639⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,Z1022,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z470,Z3937,Z470,Z470⟩,(R u96 Z1213 96),Z2060,(R u121 Z2936 121)⟩,⟨⟨Z647,Z4013,Z647,Z647⟩,(R u92 Z1435 92),Z2395,(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,Z4135,Z896,Z896⟩,(R u106 Z1755 106),Z2656⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R u85 Z1068 85),Z1931,Z2804⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,(R u57 Z1239 57),Z2170,Z2999⟩,⟨⟨Z684,Z4034,Z684,Z684⟩,Z1500,(R Z2434 u127 127),Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z932,Z4154,Z932,Z932⟩,Z1798,Z2678⟩,⟨⟨Z345,Z3900,Z345,Z345⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u64 Z2868 64)⟩,⟨⟨Z539,Z3975,Z539,Z539⟩,(R Z1312 u28 28),Z2222,(R u121 Z3041 121)⟩,⟨⟨Z757,Z4055,Z757,Z757⟩,(R u96 Z1539 96),Z2488,Z3433⟩⟩,⟨⟨⟨Z152,Z3775,Z152,Z152⟩,Z971,Z1841,Z2696⟩,⟨⟨(R u1 Z408 1),Z3919,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1154,Z2035,(R Z2911 u128 128)⟩,⟨⟨Z567,Z3994,Z567,Z567⟩,Z1367,(R u101 Z2320 101),(R u64 Z3173 64)⟩,⟨⟨Z790,Z4088,Z790,Z790⟩,(R u96 Z1585 96),Z2586,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z830,Z4111,Z830,Z830⟩,(R u101 (R u65 Z1703 65) 101),Z2644⟩,⟨⟨Z189,Z3833,Z189,Z189⟩,(R u92 Z1035 92),(R u101 Z1892 101),Z2790⟩,⟨⟨(R Z484 u42 42),Z3942,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u96 Z1217 96),(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨⟨Z657,Z4020,Z657,Z657⟩,(R u96 (R u92 Z1439 92) 96),(R u63 Z2402 63),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z4139,Z901,Z901⟩,Z1765,Z2660⟩,⟨⟨Z305,Z3875,Z305,Z305⟩,Z1076,(R u101 Z1938 101),(R u63 Z2824 63)⟩,⟨⟨Z516,Z3961,Z516,Z516⟩,(R u57 Z1251 57),Z2192,(R u57 Z3003 57)⟩,⟨⟨Z703,Z4040,Z703,Z703⟩,Z1517,(R u64 Z2447 64),Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z943,Z4158,Z943,Z943⟩,Z1808,Z2682⟩,⟨⟨(R Z352 u69 69),Z3905,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z2882⟩,⟨⟨Z547,Z3979,Z547,Z547⟩,Z1319,Z2231,(R Z3076 u28 28)⟩,⟨⟨Z771,Z4059,Z771,Z771⟩,Z1544,Z2541,Z3439⟩⟩,⟨⟨⟨Z158,Z3783,Z158,Z158⟩,Z981,Z1845,Z2700⟩,⟨⟨(R u65 Z434 65),Z3923,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),Z2046,(R u57 Z2918 57)⟩,⟨⟨(R Z589 u28 28),Z4000,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u92 Z1375 92),Z2339,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u96 Z806 96),Z4092,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u96 (R u92 Z1633 92) 96),(R Z2592 u122 122),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z812,Z4097,Z812,Z812⟩,(R u96 (R u92 Z1644 92) 96),Z2616⟩,⟨⟨Z164,Z3791,Z164,Z164⟩,Z992,(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3930,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,Z2052,(R u57 Z2924 57)⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,(R u96 (R u92 Z1426 92) 96),Z2383,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4127,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1734 u42 42),Z2649⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2795⟩,⟨⟨(R u106 Z498 106),Z3948,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 Z1223 96),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1452 21),Z2417,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,Z4145,Z908,Z908⟩,Z1782,Z2665⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2851⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,(R u121 Z1277 121),Z2213,(R u57 Z3014 57)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,(R u96 Z1527 96),Z2470,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,Z956,Z1814,Z2687⟩,⟨⟨Z400,Z3911,Z400,Z400⟩,(R u21 Z1133 21),Z2016,Z2901⟩,⟨⟨Z555,Z3985,Z555,Z555⟩,Z1341,Z2242,(R u121 Z3137 121)⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,Z1570,Z2566,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z817 96),Z4104,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1659,Z2626⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,(R Z1014 u28 28),(R Z1870 u108 108),Z2764⟩,⟨⟨Z460,Z3934,Z460,Z460⟩,Z1195,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z4010,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 (R u92 Z1432 92) 96),(R u63 Z2390 63),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨Z61,Z3599,Z61,Z61⟩,⟨Z883,Z4131,Z883,Z883⟩,(R u106 Z1752 106),Z2653⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u106 Z503 106),Z3953,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u96 Z1228 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z2951 57)⟩,⟨⟨Z677,Z4030,Z677,Z677⟩,(R u85 Z1490 85),(R Z2431 u127 127),Z3323⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z4150,Z927,Z927⟩,Z1791,Z2675⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2859⟩,⟨⟨Z530,Z3972,Z530,Z530⟩,(R Z1309 u28 28),(R Z2219 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z750,Z4051,Z750,Z750⟩,Z1536,(R (R Z2485 u110 110) u128 128),Z3403⟩⟩,⟨⟨⟨Z147,Z3762,Z147,Z147⟩,Z967,Z1828,Z2691⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,(R u21 Z1143 21),Z2028,Z2908⟩,⟨⟨Z559,Z3991,Z559,Z559⟩,(R Z1364 u28 28),(R u101 Z2313 101),Z3158⟩,⟨⟨Z782,Z4085,Z782,Z782⟩,(R u96 Z1580 96),Z2579,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z821,Z4108,Z821,Z821⟩,(R u37 (R u1 Z1678 1) 37),Z2641⟩,⟨⟨Z183,Z3824,Z183,Z183⟩,(R u92 Z1024 92),(R u101 Z1889 101),Z2772⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,Z1214,Z2064,(R u121 Z2937 121)⟩,⟨⟨Z648,Z4014,Z648,Z648⟩,(R u92 Z1436 92),(R u63 Z2398 63),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4136,Z897,Z897⟩,(R u106 Z1756 106),Z2657⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R u57 Z1242 57),Z2179,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z694,Z4036,Z694,Z694⟩,Z1506,Z2435,Z3331⟩⟩,⟨⟨⟨Z113,Z3670,Z113,Z113⟩,⟨Z934,Z4155,Z934,Z934⟩,Z1799,Z2679⟩,⟨⟨Z346,Z3901,Z346,Z346⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u64 Z2874 64)⟩,⟨⟨Z542,Z3976,Z542,Z542⟩,Z1313,Z2228,(R Z3050 u127 127)⟩,⟨⟨Z759,Z4056,Z759,Z759⟩,(R u96 Z1540 96),(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨Z153,Z3776,Z153,Z153⟩,Z972,Z1842,Z2697⟩,⟨⟨(R u1 Z411 1),Z3920,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),Z2042,(R u57 Z2914 57)⟩,⟨⟨Z574,Z3997,Z574,Z574⟩,(R u92 Z1370 92),(R u101 Z2322 101),Z3183⟩,⟨⟨Z792,Z4089,Z792,Z792⟩,(R u96 Z1587 96),(R Z2588 u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u21 (R u1 Z836 1) 21),Z4112,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2645⟩,⟨⟨Z191,Z3835,Z191,Z191⟩,Z1038,(R u101 Z1894 101),Z2791⟩,⟨⟨(R u106 Z489 106),Z3943,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1218,(R Z2086 u42 42),(R u121 Z2941 121)⟩,⟨⟨Z660,Z4021,Z660,Z660⟩,(R u92 Z1440 92),Z2409,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z902,Z4141,Z902,Z902⟩,Z1770,Z2661⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2829⟩,⟨⟨Z517,Z3962,Z517,Z517⟩,(R u121 Z1265 121),Z2193,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z719 u110 110),Z4041,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1518,(R u64 Z2449 64),Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z944,Z4159,Z944,Z944⟩,Z1809,Z2683⟩,⟨⟨Z369,Z3906,Z369,Z369⟩,Z1128,(R u101 Z1999 101),Z2888⟩,⟨⟨Z548,Z3981,Z548,Z548⟩,(R u92 Z1325 92),Z2232,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z772,Z4060,Z772,Z772⟩,Z1545,Z2562,Z3445⟩⟩,⟨⟨⟨Z159,Z3784,Z159,Z159⟩,Z982,Z1854,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3924,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),Z2047,(R u57 Z2919 57)⟩,⟨⟨(R Z590 u28 28),Z4001,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1393,Z2344,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z807,Z4093,Z807,Z807⟩,(R u96 Z1635 96),(R Z2593 u122 122),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z813 96),Z4098,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u96 Z1646 96),Z2618⟩,⟨⟨Z172,Z3792,Z172,Z172⟩,Z995,Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3931,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1188,Z2053,(R u57 Z2925 57)⟩,⟨⟨Z619,Z4007,Z619,Z619⟩,(R u96 (R u92 Z1427 92) 96),(R u63 Z2385 63),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1737 u42 42),Z2650⟩,⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R u106 Z500 106),Z3949,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1224,(R u121 Z2106 121),(R u57 Z2947 57)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1467 21),Z2421,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z4146,Z922,Z922⟩,Z1785,Z2666⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R Z2853 u127 127)⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,Z1282,Z2215,(R u57 Z3015 57)⟩,⟨⟨Z735,Z4046,Z735,Z735⟩,(R u96 Z1529 96),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,Z957,Z1817,Z2688⟩,⟨⟨Z401,Z3912,Z401,Z401⟩,(R u21 Z1140 21),Z2022,Z2904⟩,⟨⟨Z556,Z3986,Z556,Z556⟩,Z1358,Z2243,(R u121 Z3138 121)⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,(R u63 Z1571 63),Z2567,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z818,Z4105,Z818,Z818⟩,(R u37 (R u1 Z1666 1) 37),Z2630⟩,⟨⟨Z177,Z3820,Z177,Z177⟩,(R Z1015 u28 28),(R u37 Z1874 37),Z2765⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,Z1201,Z2057,(R u57 Z2929 57)⟩,⟨⟨(R Z644 u5 5),Z4011,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 (R u92 Z1433 92) 96),(R u63 Z2392 63),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,Z4133,Z894,Z894⟩,(R u106 Z1753 106),Z2654⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,(R u85 Z1065 85),(R u37 Z1911 37),Z2802⟩,⟨⟨(R u106 Z504 106),Z3954,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1231,(R (R (R u106 Z2168 106) u110 110) u122 122),(R u57 Z2953 57)⟩,⟨⟨Z681,Z4031,Z681,Z681⟩,(R u85 Z1493 85),(R Z2432 u127 127),Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z929,Z4151,Z929,Z929⟩,Z1796,Z2676⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u64 Z2861 64)⟩,⟨⟨Z531,Z3973,Z531,Z531⟩,(R Z1310 u28 28),(R Z2220 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z753,Z4052,Z753,Z753⟩,(R u96 Z1537 96),(R (R Z2486 u108 108) u128 128),Z3417⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,Z968,Z1839,Z2692⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,(R u21 Z1144 21),Z2029,(R Z2909 u128 128)⟩,⟨⟨Z562,Z3992,Z562,Z562⟩,(R Z1365 u28 28),(R u101 Z2316 101),(R u64 Z3160 64)⟩,⟨⟨Z784,Z4086,Z784,Z784⟩,(R u96 Z1582 96),Z2580,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z822 96),Z4109,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u101 (R u65 Z1692 65) 101),Z2642⟩,⟨⟨Z186,Z3826,Z186,Z186⟩,(R u92 Z1030 92),(R u101 Z1890 101),Z2776⟩,⟨⟨Z473,Z3940,Z473,Z473⟩,Z1215,(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z654,Z4017,Z654,Z654⟩,(R u96 (R u92 Z1437 92) 96),(R u63 Z2399 63),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z4137,Z898,Z898⟩,(R u106 Z1758 106),Z2658⟩,⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1073 85),(R u101 Z1934 101),(R u63 Z2811 63)⟩,⟨⟨Z513,Z3958,Z513,Z513⟩,(R u57 Z1245 57),Z2181,(R u57 Z3001 57)⟩,⟨⟨Z697,Z4037,Z697,Z697⟩,Z1507,(R u64 Z2441 64),Z3334⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,Z4156,Z936,Z936⟩,Z1800,Z2680⟩,⟨⟨(R Z348 u69 69),Z3902,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z2875⟩,⟨⟨Z543,Z3977,Z543,Z543⟩,(R Z1314 u28 28),Z2229,Z3052⟩,⟨⟨Z763,Z4057,Z763,Z763⟩,(R u96 Z1541 96),(R u121 Z2516 121),Z3436⟩⟩,⟨⟨⟨Z155,Z3780,Z155,Z155⟩,Z979,Z1843,Z2698⟩,⟨⟨(R u1 Z424 1),Z3921,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u85 Z1159 85),Z2043,(R u57 Z2916 57)⟩,⟨⟨(R Z586 u28 28),Z3998,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1372 92),(R Z2325 u110 110),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z795,Z4090,Z795,Z795⟩,Z1591,(R Z2589 u122 122),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,Z2646⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,(R u21 Z1045 21),(R u101 Z1895 101),Z2792⟩,⟨⟨Z491,Z3944,Z491,Z491⟩,(R u96 Z1219 96),(R u121 (R u106 Z2093 106) 121),(R u121 Z2942 121)⟩,⟨⟨(R Z665 u69 69),Z4022,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1444 92),Z2412,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4142,Z903,Z903⟩,Z1773,Z2662⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,(R u21 Z1078 21),(R Z1957 u110 110),Z2838⟩,⟨⟨Z518,Z3963,Z518,Z518⟩,(R u121 Z1268 121),Z2194,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z720 u110 110),Z4042,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1519,(R u64 Z2454 64),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z945,Z4162,Z945,Z945⟩,Z1810,Z2684⟩,⟨⟨Z373,Z3908,Z373,Z373⟩,Z1129,(R u101 Z2000 101),Z2889⟩,⟨⟨Z550,Z3982,Z550,Z550⟩,(R u92 Z1326 92),Z2233,Z3105⟩,⟨⟨Z773,Z4061,Z773,Z773⟩,Z1546,Z2563,Z3446⟩⟩,⟨⟨⟨Z160,Z3786,Z160,Z160⟩,Z983,Z1856,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3926,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1170 85),Z2048,(R u57 Z2921 57)⟩,⟨⟨(R Z591 u28 28),Z4002,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u96 (R u92 Z1421 92) 96),Z2345,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u96 Z809 96),Z4094,(R u96 Z809 96),(R u96 Z809 96)⟩,(R u96 (R u92 Z1637 92) 96),Z2594,Z3512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
