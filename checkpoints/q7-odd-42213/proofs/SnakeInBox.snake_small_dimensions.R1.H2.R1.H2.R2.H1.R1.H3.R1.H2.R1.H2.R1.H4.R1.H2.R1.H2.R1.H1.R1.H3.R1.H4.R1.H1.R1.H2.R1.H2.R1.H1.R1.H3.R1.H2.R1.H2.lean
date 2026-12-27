import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1966069 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115557138589) (lf 3211529) (lf 9518817198302440767492)) (node (lf 46731190509587) (lf 8560262142083443753096) (lf 3391859) (lf 46731190509587)) (node (lf 8117414157133615890572) (lf 123159866671256) (lf 105564391079976) (lf 8117414157133615890572)) (node (lf 1532077) (lf 1062977070777794724) (lf 16912449643) (lf 1532077))) (node (node (lf 1006706695) (lf 12819325087) (lf 3408201) (lf 1006706695)) (node (lf 117110136348821) (lf 15906513101) (lf 86871619387416) (lf 117110136348821)) (node (lf 106113677910169) (lf 139103322218715) (lf 12080627764) (lf 106113677910169)) (node (lf 12819226767) (lf 15906676909) (lf 12819226767) (lf 12819226767))) (node (node (lf 40133852209157) (lf 1630403) (lf 3539285) (lf 40133852209157)) (node (lf 10671546503) (lf 53331750363153) (lf 10201579544) (lf 10671546503)) (node (lf 55528894275589) (lf 69825364451415) (lf 15033172035) (lf 55528894275589)) (node (lf 3557187603) (lf 811091) (lf 3557187603) (lf 3557187603))) (node (node (lf 1171471) (lf 56630687899719) (lf 3342691) (lf 1171471)) (node (lf 972865490711134344) (lf 12544200348022960848916) (lf 10603905054) (lf 972865490711134344)) (node (lf 95668787273862) (lf 123709890896033) (lf 15033172054) (lf 95668787273862)) (node (lf 434201) (lf 14093884496544365527102) (lf 434201) (lf 434201)))) (node (node (node (lf 1204359) (lf 139101174472861) (lf 3408153) (lf 1204359)) (node (lf 46731190509573) (lf 1679555) (lf 3219847) (lf 46731190509573)) (node (lf 86441664369572614550765582) (lf 6241869851) (lf 11275165736) (lf 86441664369572614550765582)) (node (lf 15906250925) (lf 1612345298024710182) (lf 16912466044) (lf 15906250925))) (node (node (lf 4764917767) (lf 532513) (lf 3162443) (lf 4764917767)) (node (lf 1237015) (lf 14832738445) (lf 105563317338136) (lf 1237015)) (node (lf 106113677893785) (lf 139103322218709) (lf 116561118134336) (lf 106113677893785)) (node (lf 106114751783081) (lf 1957999) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001325703) (lf 55531042054213) (lf 3473751) (lf 92919001325703)) (node (lf 88520954929301) (lf 15101206735) (lf 105563585773596) (lf 88520954929301)) (node (lf 125906229469349) (lf 69825364418591) (lf 16913031292) (lf 125906229469349)) (node (lf 3557072917) (lf 2072701) (lf 3557072917) (lf 3557072917))) (node (node (lf 44531361898505) (lf 109964519030918) (lf 3506533) (lf 44531361898505)) (node (lf 10404369013426366930962) (lf 120960776315028) (lf 15771877406) (lf 10404369013426366930962)) (node (lf 92919941079177) (lf 1013431976714698912) (lf 125359358771296) (lf 92919941079177)) (node (lf 4228341787) (lf 1024097) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 1089541) (lf 9298023808194401632412) (lf 3440927) (lf 1089541)) (node (lf 99516071190675) (lf 1794243) (lf 3383707) (lf 99516071190675)) (node (lf 1318945) (lf 122060556427418) (lf 105565196386356) (lf 1318945)) (node (lf 12684992653) (lf 893035) (lf 12684992653) (lf 12684992653))) (node (node (lf 13355786375) (lf 106115624304816) (lf 3293515) (lf 13355786375)) (node (lf 47830836371475) (lf 7449862223) (lf 116558433779736) (lf 47830836371475)) (node (lf 123705863905425) (lf 139103053717709) (lf 12885737536) (lf 123705863905425)) (node (lf 106114751766697) (lf 131407344681134) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110511187370117) (lf 55531042021381) (lf 3178845) (lf 110511187370117)) (node (lf 119307280507017) (lf 15101206673) (lf 10469818396) (lf 119307280507017)) (node (lf 1026919682631049348) (lf 123160269373646) (lf 15772221512) (lf 1026919682631049348)) (node (lf 12617949348) (lf 16980476124) (lf 12617949348) (lf 12617949348))) (node (node (lf 1204243) (lf 1477220814650114056) (lf 3506535) (lf 1204243)) (node (lf 981886983952629915) (lf 1540282755446358086) (lf 12080021539) (lf 981886983952629915)) (node (lf 128104447385737) (lf 106993846205060452603936802) (lf 138553498501216) (lf 128104447385737)) (node (lf 1548349) (lf 3195139) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074183301) (lf 106115691405471) (lf 3522869) (lf 11074183301)) (node (lf 99516339658901) (lf 6241755205) (lf 105562780467216) (lf 99516339658901)) (node (lf 87046201075363972785569808) (lf 53332555767837) (lf 123157382692916) (lf 87046201075363972785569808)) (node (lf 12819243183) (lf 1958123) (lf 12819243183) (lf 12819243183))) (node (node (lf 1122313) (lf 565315) (lf 3391829) (lf 1122313)) (node (lf 10268893331) (lf 16040714439) (lf 10201382936) (lf 10268893331)) (node (lf 8264866511433774596240) (lf 1826911) (lf 12885934144) (lf 8264866511433774596240)) (node (lf 106114751733905) (lf 130857454665904) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1155085) (lf 8412634141899923931268) (lf 3318163) (lf 1155085)) (node (lf 119307817394313) (lf 51132995510293) (lf 92369580261406) (lf 119307817394313)) (node (lf 11745435815) (lf 123710025212121) (lf 123159530176596) (lf 11745435815)) (node (lf 1368215) (lf 139104060407996) (lf 1368215) (lf 1368215))) (node (node (lf 10134659219) (lf 7969930299079227113608) (lf 3309935) (lf 10134659219)) (node (lf 85837127663781805736230924) (lf 123709622493385) (lf 1925155) (lf 85837127663781805736230924)) (node (lf 1044931881915957384) (lf 1603340847750594596) (lf 15301853284) (lf 1044931881915957384)) (node (lf 139101174472891) (lf 3326211) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1106053) (lf 139101174472885) (lf 3522835) (lf 1106053)) (node (lf 46732801122323) (lf 745551) (lf 3252619) (lf 46732801122323)) (node (lf 86440483642843358226989070) (lf 119311240331416) (lf 116559507521576) (lf 86440483642843358226989070)) (node (lf 1925295) (lf 129757741613220) (lf 16913358972) (lf 1925295))) (node (node (lf 4764803079) (lf 12819226783) (lf 3424585) (lf 4764803079)) (node (lf 117110136283269) (lf 14832738501) (lf 10200834072) (lf 117110136283269)) (node (lf 123705863954585) (lf 139103053766869) (lf 12885450816) (lf 123705863954585)) (node (lf 16040583343) (lf 16980484301) (lf 16040583343) (lf 16040583343))) (node (node (lf 40133852274697) (lf 1613893) (lf 3359063) (lf 40133852274697)) (node (lf 711652314142883974) (lf 12396644407632502292496) (lf 86871887822876) (lf 711652314142883974)) (node (lf 99517413531813) (lf 52232909938719) (lf 15033983072) (lf 99517413531813)) (node (lf 1482805) (lf 811059) (lf 1482805) (lf 1482805))) (node (node (lf 17043571204103) (lf 47833655336967) (lf 3375461) (lf 17043571204103)) (node (lf 972865490711117960) (lf 121510599237829) (lf 123155906297886) (lf 972865490711117960)) (node (lf 1384489) (lf 123709622460577) (lf 1925206) (lf 1384489)) (node (lf 532521) (lf 1040509) (lf 532521) (lf 532521)))) (node (node (node (lf 1597575) (lf 139100905971885) (lf 3522841) (lf 1597575)) (node (lf 46732801187861) (lf 1794253) (lf 3416479) (lf 46732801187861)) (node (lf 8191075032088930599054) (lf 6376087579) (lf 15771959336) (lf 8191075032088930599054)) (node (lf 12684992677) (lf 1612349146650951718) (lf 12684992677) (lf 12684992677))) (node (node (lf 9597689991) (lf 106115691421857) (lf 3195211) (lf 9597689991)) (node (lf 47830433718291) (lf 1695823) (lf 10201096216) (lf 47830433718291)) (node (lf 123705863938201) (lf 123709890928797) (lf 12885606464) (lf 123705863938201)) (node (lf 11879702697) (lf 13503516619794991923246) (lf 11879702697) (lf 11879702697))) (node (node (lf 110511187370119) (lf 46734143692805) (lf 3490135) (lf 110511187370119)) (node (lf 119307280507029) (lf 123709085556937) (lf 109961632350236) (lf 119307280507029)) (node (lf 125906229502117) (lf 105785658228184424664121374) (lf 1032259) (lf 125906229502117)) (node (lf 11363464594523139899412) (lf 8389615725) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 44532435656713) (lf 113263053914246) (lf 3359079) (lf 44532435656713)) (node (lf 87421711769747) (lf 118761551593620) (lf 138549069316126) (lf 87421711769747)) (node (lf 128104447402149) (lf 1013431976446263456) (lf 15033221216) (lf 128104447402149)) (node (lf 12819341499) (lf 1024065) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 10000343173) (lf 9298010295745849426076) (lf 3522847) (lf 10000343173)) (node (lf 117108257235091) (lf 1925339) (lf 3506559) (lf 117108257235091)) (node (lf 18144022470681) (lf 1810525) (lf 109963242962996) (lf 18144022470681)) (node (lf 1433647) (lf 909419) (lf 1433647) (lf 1433647))) (node (node (lf 11208351879) (lf 106115624304800) (lf 3342667) (lf 11208351879)) (node (lf 47830836371463) (lf 14966989007) (lf 10201251864) (lf 47830836371463)) (node (lf 123708011454617) (lf 139103053717661) (lf 12885778496) (lf 123708011454617)) (node (lf 11879686313) (lf 130857723297968) (lf 11879686313) (lf 11879686313))) (node (node (lf 110512261177481) (lf 117111747322053) (lf 3277149) (lf 110512261177481)) (node (lf 88520954912905) (lf 5839167571) (lf 15771861020) (lf 88520954912905)) (node (lf 1368103) (lf 122610177917086) (lf 138551887888456) (lf 1368103)) (node (lf 12617949332) (lf 16980476092) (lf 12617949332) (lf 12617949332))) (node (node (lf 1543675923) (lf 1477224663142154248) (lf 3178861) (lf 1543675923)) (node (lf 1286173) (lf 1540282755446358038) (lf 12885426211) (lf 1286173)) (node (lf 792726454291169416) (lf 1876069) (lf 15033417824) (lf 792726454291169416)) (node (lf 33538661785629) (lf 3227907) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 13221666949) (lf 12953575599) (lf 3350935) (lf 13221666949)) (node (lf 99516071190661) (lf 7315628109) (lf 138548129792016) (lf 99516071190661)) (node (lf 88521357631641) (lf 51132995575837) (lf 12080472116) (lf 88521357631641)) (node (lf 12819226791) (lf 1941613) (lf 12819226791) (lf 12819226791))) (node (node (lf 13745036271623) (lf 581699) (lf 3424597) (lf 13745036271623)) (node (lf 10671562903) (lf 16040845519) (lf 10201423896) (lf 10671562903)) (node (lf 319523) (lf 69825498701911) (lf 13423370312) (lf 319523)) (node (lf 12953460905) (lf 129757943038128) (lf 12953460905) (lf 12953460905))) (node (node (lf 15944059559941) (lf 8412670172895966150788) (lf 3408225) (lf 15944059559941)) (node (lf 720660063086346376) (lf 1531274456545771588) (lf 98966650126366) (lf 720660063086346376)) (node (lf 96218610196615) (lf 123710025212065) (lf 15772319828) (lf 96218610196615)) (node (lf 12752044182) (lf 8523833455) (lf 12752044182) (lf 12752044182))) (node (node (lf 10403094675) (lf 8560226109437932765320) (lf 3342703) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 123709622493337) (lf 16912449571) (lf 6936696433977169445004)) (node (lf 1044931881915941000) (lf 1603336999258325028) (lf 1925222) (lf 1044931881915941000)) (node (lf 139100906021045) (lf 3350935) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1204357) (lf 106115557073053) (lf 3211543) (lf 1204357)) (node (lf 46731190542357) (lf 12175328519692063703106) (lf 3449251) (lf 46731190542357)) (node (lf 86441664234464075638292494) (lf 123159866572952) (lf 11274993704) (lf 86441664234464075638292494)) (node (lf 128655344124076) (lf 1612349146651181126) (lf 1032299) (lf 128655344124076))) (node (node (lf 2617368583) (lf 532543) (lf 3457353) (lf 2617368583)) (node (lf 7822122132367603810436) (lf 15906480325) (lf 92369177608216) (lf 7822122132367603810436)) (node (lf 123705863954577) (lf 139103053766813) (lf 13087801408) (lf 123705863954577)) (node (lf 16040452239) (lf 16980484269) (lf 16040452239) (lf 16040452239))) (node (node (lf 40134926016521) (lf 46734412161093) (lf 3408215) (lf 40134926016521)) (node (lf 1253401) (lf 123709085573321) (lf 92369446043676) (lf 1253401)) (node (lf 125905692598437) (lf 69825364418639) (lf 1925187) (lf 125905692598437)) (node (lf 3557187621) (lf 1666398938913718322) (lf 3557187621) (lf 3557187621))) (node (node (lf 113811198828687) (lf 56630687948871) (lf 3391845) (lf 113811198828687)) (node (lf 17044376608787) (lf 121510330671253) (lf 125354929586206) (lf 17044376608787)) (node (lf 2751782949) (lf 1013431976714764496) (lf 16912449622) (lf 2751782949)) (node (lf 532505) (lf 1040481) (lf 532505) (lf 532505)))) (node (node (node (lf 1597587) (lf 139100905971869) (lf 3162395) (lf 1597587)) (node (lf 46732801122309) (lf 1925325) (lf 3441021) (lf 46732801122309)) (node (lf 8191210140627843104918) (lf 104576584825608357357961242) (lf 138549740404776) (lf 8191210140627843104918)) (node (lf 11611185293) (lf 15638241449) (lf 11611185293) (lf 11611185293))) (node (node (lf 10134560903) (lf 106115557105825) (lf 3244363) (lf 10134560903)) (node (lf 47830836387863) (lf 6376005711) (lf 13087473688) (lf 47830836387863)) (node (lf 123708011454621) (lf 139103322218701) (lf 123158187999296) (lf 123708011454621)) (node (lf 106114751783057) (lf 13503584176538449985582) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92918464454789) (lf 55530236715013) (lf 3539287) (lf 92918464454789)) (node (lf 88520954929289) (lf 15101206733) (lf 123155772080156) (lf 88520954929289)) (node (lf 125906229436549) (lf 123710025195679) (lf 1597566) (lf 125906229436549)) (node (lf 103915996881045) (lf 14020088513050138345532) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 6493974569610265067656) (lf 1646665) (lf 3408231) (lf 6493974569610265067656)) (node (lf 102815008792731) (lf 120960574849172) (lf 10604232734) (lf 102815008792731)) (node (lf 97318121808009) (lf 1013430876934635680) (lf 15033262176) (lf 97318121808009)) (node (lf 12685107355) (lf 794689) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 3326241) (lf 11074084997)) (node (lf 117110136283283) (lf 1053962173398220994) (lf 3342721) (lf 117110136283283)) (node (lf 18144022437905) (lf 51133398294557) (lf 116560312827956) (lf 18144022437905)) (node (lf 7449468967) (lf 876643) (lf 7449468967) (lf 7449468967))) (node (node (lf 13356032135) (lf 106115624206496) (lf 3342673) (lf 13356032135)) (node (lf 10256524826167014998022) (lf 14027448463) (lf 123155503644696) (lf 10256524826167014998022)) (node (lf 123708011454609) (lf 8265136760400524181660) (lf 15772155968) (lf 123708011454609)) (node (lf 106114751766673) (lf 1071986469257216176) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 110512261243017) (lf 125908377215173) (lf 3342685) (lf 110512261243017)) (node (lf 119307817394325) (lf 5839151123) (lf 138548935098396) (lf 119307817394325)) (node (lf 56627600613383) (lf 1843297) (lf 13422805064) (lf 56627600613383)) (node (lf 12148048020) (lf 16980345020) (lf 12148048020) (lf 12148048020))) (node (node (lf 1812127763) (lf 1477224663142137864) (lf 3342701) (lf 1812127763)) (node (lf 51129237069845) (lf 1540278906820018198) (lf 1597475) (lf 51129237069845)) (node (lf 1044931881915957412) (lf 59930162520101) (lf 15772450916) (lf 1044931881915957412)) (node (lf 106115557187765) (lf 3252619) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13221798021) (lf 12953575583) (lf 3547567) (lf 13221798021)) (node (lf 117108257235077) (lf 14027432133) (lf 9664708624) (lf 117108257235077)) (node (lf 106113677910173) (lf 68725718556701) (lf 15772057652) (lf 106113677910173)) (node (lf 11745419407) (lf 13429788191944845393964) (lf 11745419407) (lf 11745419407))) (node (node (lf 40133315338247) (lf 811075) (lf 3473749) (lf 40133315338247)) (node (lf 10268893319) (lf 8781650092566125265038) (lf 15771828248) (lf 10268893319)) (node (lf 811043) (lf 53332690001951) (lf 14228676692) (lf 811043)) (node (lf 11879653521) (lf 1007715) (lf 11879653521) (lf 11879653521))) (node (node (lf 42333143965709) (lf 1630279) (lf 3440993) (lf 42333143965709)) (node (lf 972865490711134356) (lf 1531274456545771540) (lf 105563719991326) (lf 972865490711134356)) (node (lf 11342766215) (lf 123709890961617) (lf 138552693194836) (lf 11342766215)) (node (lf 532533) (lf 8523735135) (lf 532533) (lf 532533))) (node (node (lf 84672462880915) (lf 8560262138234951729288) (lf 3482023) (lf 84672462880915)) (node (lf 8117288054694580748428) (lf 119311307448473) (lf 1032227) (lf 8117288054694580748428)) (node (lf 385069) (lf 1603340847750348836) (lf 16912449638) (lf 385069)) (node (lf 139100906021021) (lf 3547567) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1597573) (lf 139101174472877) (lf 3375385) (lf 1597573)) (node (lf 46732801155093) (lf 1695949) (lf 3187075) (lf 46732801155093)) (node (lf 86441664369572614550798358) (lf 6376104027) (lf 123156577386536) (lf 86441664369572614550798358)) (node (lf 11879686309) (lf 1612349146651181094) (lf 1925246) (lf 11879686309))) (node (node (lf 2617434119) (lf 532541) (lf 3490121) (lf 2617434119)) (node (lf 7822230220957683957892) (lf 15906611405) (lf 98966247473176) (lf 7822230220957683957892)) (node (lf 123708011454623) (lf 123709890928845) (lf 109964048269376) (lf 123708011454623)) (node (lf 8781505959783715618958) (lf 9298226494919463764140) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 79790579942186610048679940) (lf 55530505183301) (lf 3424599) (lf 79790579942186610048679940)) (node (lf 10330320810210796666888) (lf 14027448521) (lf 98966515908636) (lf 10330320810210796666888)) (node (lf 99517145063557) (lf 52232641437727) (lf 16912449603) (lf 99517145063557)) (node (lf 3557187605) (lf 8523833435) (lf 3557187605) (lf 3557187605))) (node (node (lf 927837190414786694) (lf 56630687883271) (lf 3457381) (lf 927837190414786694)) (node (lf 50029859676187) (lf 120960776315076) (lf 10604036126) (lf 50029859676187)) (node (lf 97318121824421) (lf 1013431976714764448) (lf 1032278) (lf 97318121824421)) (node (lf 335897) (lf 1040449) (lf 335897) (lf 335897)))) (node (node (node (lf 106662426886276) (lf 139100905906333) (lf 3522845) (lf 106662426886276)) (node (lf 86321931657363) (lf 1925327) (lf 3506557) (lf 86321931657363)) (node (lf 8191210140627843072142) (lf 14832853147) (lf 11275321384) (lf 8191210140627843072142)) (node (lf 15906218149) (lf 15638012073) (lf 15906218149) (lf 15906218149))) (node (node (lf 11208302727) (lf 869299194305052832) (lf 3260747) (lf 11208302727)) (node (lf 47830433718279) (lf 6375989319) (lf 109961363914776) (lf 47830433718279)) (node (lf 106113677861009) (lf 139103322218653) (lf 125357211287616) (lf 106113677861009)) (node (lf 12953460911) (lf 16040714415) (lf 12953460911) (lf 12953460911))) (node (node (lf 92919001325701) (lf 55531042086981) (lf 3440987) (lf 92919001325701)) (node (lf 119307817394327) (lf 15101206729) (lf 125354795368476) (lf 119307817394327)) (node (lf 1026915284316102788) (lf 123710025097375) (lf 123158724870216) (lf 1026915284316102788)) (node (lf 103366241058964) (lf 139104127525053) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 7674638256168252833928) (lf 1477224663142154308) (lf 3457383) (lf 7674638256168252833928)) (node (lf 120407194820755) (lf 990910679573102740) (lf 11274616867) (lf 120407194820755)) (node (lf 128104984289445) (lf 6913040483) (lf 15772418144) (lf 128104984289445)) (node (lf 104466222637210) (lf 1729451534465105984) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 11074117765) (lf 12953575611) (lf 3309863) (lf 11074117765)) (node (lf 86321931657349) (lf 6241787981) (lf 98965710602256) (lf 86321931657349)) (node (lf 18143888220177) (lf 68725987057749) (lf 12080300084) (lf 18143888220177)) (node (lf 11879702695) (lf 1941739) (lf 11879702695) (lf 11879702695))) (node (node (lf 7305658333200028598407) (lf 106115489988768) (lf 3375445) (lf 7305658333200028598407)) (node (lf 87421443301523) (lf 14966972615) (lf 125354526933016) (lf 87421443301523)) (node (lf 7084274890716363292816) (lf 9298167940976811278492) (lf 138551351017536) (lf 7084274890716363292816)) (node (lf 12953460909) (lf 130857723101360) (lf 12953460909) (lf 12953460909))) (node (node (lf 7379382255801213173892) (lf 117111478853765) (lf 3211615) (lf 7379382255801213173892)) (node (lf 119307280490633) (lf 1744981) (lf 10470015004) (lf 119307280490633)) (node (lf 10846892702916925472774) (lf 12986944728738600452128) (lf 14227783764) (lf 10846892702916925472774)) (node (lf 1564839) (lf 139104060407996) (lf 1564839) (lf 1564839))) (node (node (lf 82814444134824463330082835) (lf 8560262142083443769540) (lf 3285391) (lf 82814444134824463330082835)) (node (lf 85837127663781805736280084) (lf 1540282755446259734) (lf 15033172003) (lf 85837127663781805736280084)) (node (lf 1044928033423917192) (lf 1603340847750594628) (lf 138553766936676) (lf 1044928033423917192)) (node (lf 106115557187741) (lf 3293443) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1105927) (lf 106115691307167) (lf 3375433) (lf 1105927)) (node (lf 117110136316053) (lf 14832771277) (lf 85772107743256) (lf 117110136316053)) (node (lf 123705863954589) (lf 105181121531399715726917660) (lf 138550545711156) (lf 123705863954589)) (node (lf 16040452263) (lf 16980484325) (lf 16040452263) (lf 16040452263))) (node (node (lf 13745036271621) (lf 1614019) (lf 3490133) (lf 13745036271621)) (node (lf 10671546515) (lf 1712209) (lf 138548666662936) (lf 10671546515)) (node (lf 1351717) (lf 69825498701855) (lf 1597526) (lf 1351717)) (node (lf 12953460881) (lf 1007699) (lf 12953460881) (lf 12953460881))) (node (node (lf 918828891648401540) (lf 47834058006599) (lf 3514795) (lf 918828891648401540)) (node (lf 972861642219094152) (lf 1531270608053633044) (lf 109961766567966) (lf 972861642219094152)) (node (lf 11745419399) (lf 123709890961569) (lf 14228111444) (lf 11745419399)) (node (lf 434217) (lf 8523735103) (lf 434217) (lf 434217))) (node (node (lf 1220629) (lf 8560262142083443769480) (lf 3359091) (lf 1220629)) (node (lf 8117414157133615939732) (lf 123709622395033) (lf 98967321215016) (lf 8117414157133615939732)) (node (lf 1433773) (lf 128108474179749) (lf 1032294) (lf 1433773)) (node (lf 106115557138605) (lf 3383707) (lf 106115557138605) (lf 106115557138605))))))
set_option maxRecDepth 65536 in
private def p1966069 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca2c5c26105e1 0x144007458d85a6 0x122c232404b8096 0x163e10081d288cb) (w 0x107c2c8c4910885 0xe7c00d82588b27 0x16561e882e705d2 0xb72203c591080d)) (q (w 0x26c007459785a6 0x95c17545998122 0x49c275459b8146 0x6122cec5710a6e) (w 0xe1210cc219043e 0x27c174421f86de 0x110c24884368b3f 0x4cc09084e28b43))) (q (q (w 0xbc42d082de8b47 0x11fc1e245a585a6 0x11f422443ff87fe 0x122c21c447f88de) (w 0x10ee242843a8b4f 0x14b2129c25305cd 0x15ca2d4c52705fe 0x2d22d5c55505fe)) (q (w 0x6c40c240b5880a 0x16b60dd8236880b 0xdb2085c11b0215 0xbfc26645af859e) (w 0xe7c1ec45b18996 0x16d60a4817a8b67 0x8c22dbc09503a5 0x80c1ea45b98376)))) (q (q (q (w 0xd601a81768b77 0x8742dec15d03b5 0x170610683d48b7f 0x10f22e1c1870309) (w 0xb7c2e2c46708fa 0x8340e945c786f6 0x172e0ac81da8b93 0x144221fc45f087d)) (q (w 0x138a2e6c5190266 0x11aa08dc12b0236 0xae41d8446b8922 0x6c40a1817a8b9f) (w 0x174e0dd82348ba3 0x17561d281b30775 0x175e094809901c5 0xe3c0bd818f0765))) (q (q (w 0x2f405c800e8bb3 0xe3c0dd81788bb7 0x177e2a685da8bbb 0x17860948209046d) (w 0x108a2f1c079001d 0xfca211c45d090a 0x82c0c2445d8906 0x1174216448383f6)) (q (w 0x108222ec2850002 0x9bc2f2c4390916 0x7f410781848bcf 0x83e1fd83f883fb) (w 0xb721fcc45f0895 0x8ca1fdc3190116 0x92429345e9842e 0x117c21345eb8a5e))))) (q (q (q (q (w 0x102e1fe840a884f 0x131a2f6c24905b5 0x10ec24645ef810a 0xfd41f980008877) (w 0x66c0cb823087e7 0xee415083a687eb 0xff420c42a18766 0x1066216828487fb)) (q (w 0x1082216c1f50309 0x640e9448d88ca 0x17ce0c581d28be3 0x17ba212c47d0849) (w 0x169c20445ef810e 0x17d610e822e8813 0x1032204c40905b9 0x171416e440d890e))) (q (q (w 0x15407145c586f2 0x17e605482f48bef 0x842216c1ff0859 0x124423145fb8316) (w 0x9841a482f68bfb 0xbd41e083848bff 0x6260c483d28c03 0x101e2ff8407018d)) (q (w 0x742301c1af0469 0xc7416e45f18be2 0x1400180c28c0b 0x17962f282748187) (w 0xb72303c1270465 0x10b22d0c58d0b42 0x612304c2030b06 0x31a0fbc1f7040a)))) (q (q (q (w 0x6dc0c242058816 0x18360db82368c17 0xb7a204c409018d 0x53c0e8460f8bd6) (w 0x122c23641818302 0x1236246827088db 0x5961c4816506f1 0x9c2308c2cf0501)) (q (w 0x540ea46138b26 0x7da30ac09b01c6 0x185e11a82370436 0x6bc0c281f70bd1) (w 0x10b20dbc617036e 0x7fc30641af835e 0xc36073830c83ef 0x10ee170843b0799))) (q (q (w 0x10e2237c47d08dd 0xd24275443988da 0x119a236c5650b12 0x4c06e446788fa) (w 0x7ac2fd447d81c2 0x182a2f4c1d503a6 0x8cc11b82170436 0x12fc1f184c08bf7)) (q (w 0x77c25382030c17 0x185e1f184be8c1b 0xf5409683290149 0x13041f184bf0466) (w 0x76c2f881d300f2 0x77c253821b07ea 0xca419780a487eb 0x1866001800907aa)))))) (q (q (q (q (q (w 0x185a30dc2170309 0x77c25381d30c32 0x17c42f181d28c3b 0xf4c25f45e383b6) (w 0x6140e8818f07c6 0x130430e85e3042e 0x77c25384bd095a 0x186430544ad87ea)) (q (w 0xfd425681d302c2 0x12a40ef84a70c1a 0x8ca1fac1e702c6 0xf8c2c344ad8266) (w 0x65c305c42d0c12 0x12b62568133046a 0xf4a306c187046d 0xf4c2c14619873e))) (q (q (w 0x61c0c283970c3b 0x61e30481d1046e 0x159a0ebc1d70959 0x742256c55f05a6) (w 0x18360c2842d0c1a 0x187e2b182170436 0x178c10183e30ac9 0x187e30f81db017a)) (q (w 0xbec25681330a7e 0x80c1f1855c8c43 0x14f40ed80bd0bc6 0x86c1f181868a7b) (w 0x1884169853d042e 0x12b617d8133095a 0x86c10b8133030d 0x161c30645e387c6)))) (q (q (q (w 0x4cc10b821b0bc6 0x1244231837a8bc7 0x15e4221836f0492 0x177c130814d05ea) (w 0x2a42af85550afe 0x17f4221460d827e 0x92417a85fd86f6 0x154a310c36f04c2)) (q (w 0x2a429e862107c6 0xf8c2bb453d83b6 0x18961f1857c8c47 0x5342ed83e30a91) (w 0x1834312853d0c46 0x754101813f03b6 0x178c0ed80cb03a6 0x75c25682ff05f6))) (q (q (w 0x14f60cc85c2895b 0x12b429f861f0acd 0xbaa256c1d70266 0x80c2a445c3813e) (w 0x177c2ed83e30466 0x4cc30a85e303b6 0x83e10780008bc7 0x14f213ac04504e9)) (q (w 0x75c2f1460d842e 0x86c21641d7895a 0x160a256c237046a 0x540a745e387c6) (w 0x5360a681d48c3f 0xb7c16d80f5020d 0x124424284370822 0x9241798443088e))))) (q (q (q (q (w 0xca417442f385a6 0xc401582bc8823 0xa5403e83af001e 0xc841b0835b01e2) (w 0xae1cf83d1065a 0x37c0ea8015029e 0xd6e0c2812b0246 0x117c231847102c9)) (q (w 0xdbc221844b0922 0x188e1d283d282cb 0x188c312c619029d 0xc3422e462783a2) (w 0xb740aa83db0102 0xc4c1c483850556 0x9e41e8825d04d6 0x149c127839b059e))) (q (q (w 0xdbc310837b06f2 0x118c22784710a62 0x1244242845f086e 0x163422184470896) (w 0x14dc208852905a6 0x75409f801d07c6 0x14cc29184f30a4a 0x53429780110152)) (q (w 0x4629583490992 0x14e20aac36f070d 0x137409580cd0022 0x2f42cc85db0176) (w 0x18540f181d70a4a 0x75c0f185250bb6 0x7ac1ad82108023 0x612186c02f03b6)))) (q (q (q (w 0x14d429281fb0056 0x540a7812b0246 0x7540c5816301be 0x7b403e402b83a6) (w 0x62c095802b0422 0x3a015c1d303aa 0x62c00a802b061a 0x58c06f81d503a6)) (q (w 0xae09585250a6a 0xe6c1cf81650a5d 0xb7418983d102cb 0xbc42218491086e) (w 0xd24169803704ba 0x76c298852b0342 0x189a01bc1e302be 0xde0b180370906))) (q (q (w 0x62e0f184dd0a6a 0x62c186c3e30a6d 0x27c06985990a52 0x1494015807f0136) (w 0x75c0f181230022 0x62e2f981d48057 0x75c0f1802b0a71 0x17ac1cf83828057)) (q (w 0x13741a485a50486 0x14d40e684830446 0x149c298826100fe 0x14ac186835b8c4e) (w 0x14a401781db0a72 0x24404f85990096 0xac06e80e108fa 0x58c0f185250022))))))) (q (q (q (q (q (q (w 0x984298401183ae 0x4fc31085308057 0x176c0a6852f03aa 0xb4c29280a90196) (w 0x76c0ce810e8097 0x137409180cb8446 0x76a0a6c3390692 0xedc29e819d832e)) (q (w 0xc841ae8295075e 0xbc40b283d1065a 0x7ec2988261029a 0x14940ea81d30906) (w 0x14ac02582d30a6a 0xd542d482fb0a52 0x75c18681d70022 0x43c1ac83d4829b))) (q (q (w 0x76c0af80330906 0x58c01b84dd06b6 0x14a4295804b0a6a 0xbfc1aa85a905f6) (w 0x35c04d80d500fe 0x14940a685990022 0x460eb830d03ae 0xce130836f0711)) (q (w 0x78c0eb80110a71 0x9540a7401187ea 0x8d201bc1d505d6 0x42025c1270432) (w 0xb4c302401183c6 0x61410d860281af 0x14440a6c20703f2 0x14740f183550b9a)))) (q (q (q (w 0x14820afc01103be 0x57c0b2c51f07c6 0x6120afc01103be 0x144212ac20703f2) (w 0x78c1aa85cd0bf6 0x57c00881df0a3a 0xcb6045860482bf 0x67610d819d0469)) (q (w 0x9ca1acc2d30b41 0x8740ed435b8b26 0xe1e20e84128707 0x57c0ef81e7094d) (w 0xca42cf40118022 0x6bc2fd415f85f6 0x80c0e941af895a 0x154c124857687b7))) (q (q (w 0x5c0c6814e87eb 0xec61cc83b0831b 0x96a135c24104d5 0x8fc12c425b847e) (w 0x9a6120826884b3 0x173a1d3c397074d 0x2642c744118732 0xe761c8839c8827)) (q (w 0xeb209dc13b02ad 0xe4c1d541578726 0xdc61ca83708727 0x17fa1cac0c10b7d) (w 0x82c0c443ab815a 0xeb60d985d88313 0x2221c2910b29 0xfc400043f787ee))))) (q (q (q (q (w 0x1de20180768003 0xa121f8c4290509 0x10bc14244038856 0x10ae21882848853) (w 0xdc2142c4330509 0x12041e2437188c2 0x107420743c58916 0x1de20e8076881f)) (q (w 0x21f8c48707e1 0x122420140018912 0x107623b84288807 0x10aa1fbc45907ed) (w 0x106c20a442988b2 0x8fe11f800e882b 0x3a20dc4f5001d 0xa2400742418482))) (q (q (w 0xa46148800e8513 0x3a215c53b001d 0x1524007442f8a4a 0x10ce2a6800e8863) (w 0x3a223c53f001d 0x3414a400f8a86 0x1e0038294801b 0xdc2005c00b0529)) (q (w 0xa2c221413d827a 0x2f405c842e852b 0x7540c5861e86e3 0x112e0a481d48887) (w 0x9fe167838f04fd 0xd0e1a383430851 0x10a62bc82490aa9 0x1622227c14703a9)))) (q (q (q (w 0x186a22cc3eb07ce 0x8dc11981ad036a 0x117e10d823488bb 0x117622e8255035a) (w 0x1b60cc81a100d9 0x6060c0801903a1 0x8cc0c48199030a 0x4020ccc3db046e)) (q (w 0x662080c1cf031a 0x6040e9418d8406 0x6d40d681848303 0x6b610e84ec8333) (w 0x1c005800d085d 0x1c0058432836b 0x11cc1ce44618b0e 0xe221c8c39107e2))) (q (q (w 0x80426a43f18052 0x9c1f844738406 0x11de10181d087e3 0xa6e14c829b06f9) (w 0x8fa1f8c36f07e1 0xe940a74481803a 0x121e00e825a890b 0x3a2244c0a30861)) (q (w 0x3a6082810903d2 0x14da0dac5350369 0xcda0f4c3ed07d2 0x8c2245c2eb0546) (w 0x87411844918436 0x2540c58036895b 0x93413840378b36 0x80405081d289eb)))))) (q (q (q (q (q (w 0xbac15182588143 0x1404a852585d2 0x14ee0038258800b 0x11862c3800d08c1) (w 0x74229fc09505d5 0x12161e985f1090a 0x17222a1c2a504b1 0xf8c28745498132)) (q (w 0x14404d80e28a9b 0x163e2a6850c80a3 0x164e28083e70a1d 0xe7c1e845958266) (w 0x164c28581ae8b33 0x5342fd45938b2a 0x14042cac133029b 0x142c2c984ff03ba))) (q (q (w 0xf0421d458f8b1e 0x10fc17043bd877a 0xf341bb83bf08d2 0xf8c28643bf877a) (w 0xf361f2850e8783 0x74a21dc58f0a0e 0xb4071458f813e 0x19c087459381ba)) (q (w 0xbdc23f838480cf 0x16fe12485c68b43 0xf02280c1e50a01 0x18021e0c50f0406) (w 0xd622e7c59108d6 0xc7428280ad0692 0x1416287843b094a 0x131428284850a19)))) (q (q (q (w 0x136411b814b025a 0x87410b853d030a 0x1fc0e8850b0436 0x141c28183c103a6) (w 0x65c0b0414b879a 0x294004807903b6 0x52c1198231025a 0x141c21d81d30be2)) (q (w 0x7420a5c3c1079a 0xb3c1dd41618c1a 0x143419483d4832f 0xf041e685070a9a) (w 0x4d422e414b8296 0x52c0f084fe8783 0x1294280843b094a 0xdaa1e6c43b0297))) (q (q (w 0x124430d443b859e 0x6c174445d8462 0x694087448585ce 0x69617d859e821f) (w 0x1782252c20907b1 0x4cc06e44c58376 0xba415182ea89b3 0x122e24582e889ff)) (q (w 0x5e2037c1bd00dd 0x4cc1b345018092 0x141610185ac8a07 0x6ac0ba819b0469) (w 0x110e02a84428337 0x152a29ec3af0765 0x152a2a0c54107ca 0x15140a6854707c6))))) (q (q (q (q (w 0x148c1f3854a8a8b 0x151a2a2c5450a8f 0x15062a085450266 0xb9a2a2c3a10701) (w 0x27c0ea42e78652 0xf6a2a6c1490a8f 0x15407045d9813e 0x37a2f0c2ff0bb7)) (q (w 0x5240e844438886 0x10160d484048be7 0xa0415c803104d5 0xb9412d403184ee) (w 0x834264401b8036 0xe240ca813a84b7 0x234107413b870a 0x25403e41958106))) (q (q (w 0xa060f5818484ef 0xae600c801302e5 0xbda129c32704a5 0xce130803308fe) (w 0x113a172c01109dd 0x79427943278146 0x11fe0f284a28713 0x11722fdc3e309f9)) (q (w 0x80c23b814302de 0x5be2fd84fb09f2 0xb922ffc3e509f9 0x5be2ff84f702de) (w 0x106a172c09b089d 0x13f2300c0bd0172 0x5be0b784f307ce 0x7340b083e709e5)))) (q (q (q (w 0x1240ed817902ee 0x24404d841b02ba 0x58627e816f09f2 0xf8c27983db09f5) (w 0x58627e816107ce 0x5860b082e50c01 0x4e0a3801302ed 0x5e40f281bb09e5)) (q (w 0x764009841b005a 0x584251816f00f2 0x50c0dd845c8027 0x172a0b7c4f9039a) (w 0x744216841b8436 0xe2400984f902de 0x11fa009c1610946 0x17ec27d416182c2))) (q (q (w 0x4c0b084f307b6 0x5862ff84f68027 0x4e00984ef0022 0x17ca0b7c1210465) (w 0x12406d438983ea 0xbfc2d7445d817a 0x13be17f85f688ff 0x1652159c2b306d9)) (q (w 0xbe41b644f789f2 0x13dc0b044f9859e 0x7740f084f30946 0x4c27885fb09f6) (w 0x58602780e28027 0x128e1d182cd0775 0x4f2255c5410955 0xa8c00d413d847a)))))))) (q (q (q (q (q (q (q (w 0x8f619182948037 0x11da0f1c1e30799 0xccc2e042958286 0x13c62f282da8667) (w 0x1322279c2d30492 0xc942e044f7865e 0xb5405582f4864b 0xb3c18142d584c2)) (q (w 0x962181c36706d2 0x7627f801d06fe 0xdbc1bfc2610709 0x15a41f28578870b) (w 0xe9410583d889f7 0xb3c17c836489fb 0x1240ae817689ff 0x2400180a682ef))) (q (q (w 0x100c22b834a8007 0x29e13082f48013 0xd2e17d813301c5 0x8fc19bc33705d9) (w 0xbb2144c2890522 0xcf42b3429184b2 0xcec276433f867e 0xa2219fc33f09c2)) (q (w 0x80410180bd0172 0xcda201c09f064e 0xa34149833784b2 0x80410182fd013e) (w 0xa240ad81da88af 0x115c21682010406 0x36c115854d064e 0xa42270c09f0806)))) (q (q (q (w 0x9dc078828b061e 0x36c09084e101e3 0x7d417e8327013e 0xa462a684030402) (w 0x43a187c09f0511 0xa7c087c3b506a2 0x43a14fc287054e 0xa7c17682a5053a)) (q (w 0x3bc10c8337050e 0x124187827701e2 0x101414880d902e2 0x15342a38457085a) (w 0x80c0fa82010806 0xbf4193809f03fe 0xe5c1f4861c81b3 0x27c06c81d281e3))) (q (q (w 0x43e06781da81b3 0x37a13bc21b02b2 0x36404f8049017a 0xc9c280830e8523) (w 0x38a14ec2010406 0x120b6c22d02da 0x5240bc829d00aa 0x5b604f80d902da)) (q (w 0xa4c0c2819f0541 0x52410181f50916 0x175c0b581670286 0x36404f854702d2) (w 0x120b5c09f03a6 0x5c414882890bba 0x163c101820102da 0x3642a3814902d6))))) (q (q (q (q (w 0xd9a06cc09f064e 0x644140416b8566 0x42c07e80ff0342 0x176c1e640fd821a) (w 0x2085c2ff0022 0x4c10740018026 0x64600983f282db 0x6520d0c01307ed)) (q (w 0xb0424d40138026 0xdbc2df41958aa6 0x1c005800e841f 0xa12140c56f001a) (w 0xdd41de428982da 0xff41ff82918396 0xa761708441086e 0xeea148c3c30521))) (q (q (w 0x12fc25a82cf073e 0x12fa14fc3e307ca 0xa86189831707ae 0x560bc801502e9) (w 0x2d2153c48d06ed 0xbf417740b58002 0xf4a12bc257013a 0x163c25e42b3872e)) (q (w 0x1e407142e183ce 0x78428e40e381c2 0xf441f4858285df 0xa3c1408397066a) (w 0x1472187c293051a 0xc3c078820103be 0xa4c146828f0502 0xb841f4860881e3)))) (q (q (q (w 0x3c40ef851d0306 0xa4c147828d0502 0xd2a078c50b0022 0x6ec078428d813a) (w 0x60c30482b281e3 0x441e641838b06 0xb8604980dc8567 0x76a187c39707a1)) (q (w 0xf9c29a43358176 0x3c62c380f1066f 0xbfc2b182610aa1 0xd4609f81748697) (w 0xd9e09d81a1082d 0x60a1a8c35106f1 0xbbc2c3818387c6 0x5e2177c4bd0a6a))) (q (q (w 0x79417743758072 0x2bc0b642ef897a 0xca418740ab8156 0xc3e10e8234815f) (w 0xcda1bcc32f0949 0xc4c1e841838306 0xbc422285a70b2e 0x15ea19bc2d3072e)) (q (w 0xcda1a5c2ef0696 0x134c274808b0692 0x3c41cb8379061e 0xbbc17d855b0266) (w 0xcde28e85e30696 0xe41c684f30ae9 0x42c07083b30aa2 0xc4c15f83590152)))))) (q (q (q (q (q (w 0x22c1a4850306d6 0x134c2ad84e906a6 0xe641bc80af061e 0x3c41cb8293051e) (w 0x14d419b82ef0266 0xacc0c1851d03ba 0x2be2b785630bc6 0x9fa078c2bf09e1)) (q (w 0x2bc2c3418380aa 0x2bc1f28586815f 0xa3e1c68150815f 0x2ac0b6826705e9) (w 0x1074229831e84cf 0x9ec16783008527 0x80c12d427d84fa 0x11dc00c80a484b7))) (q (q (w 0xcbc18142ef87b6 0x79c1e64301825a 0xd2e1c184ea866f 0x47608e812d09c5) (w 0xcbc1b5c20907a9 0x264100810086f3 0x92c12f82888133 0x14dc2a484c88203)) (q (w 0xe662a484d6872f 0x26626b81290131 0x11dc2f88623029d 0xf8c2b883b58406) (w 0x18621dec3730ae6 0xf8c2b883d78406 0x14b41de85690ae6 0xe5c25443bd8a32)))) (q (q (q (w 0x78c1f283bc872f 0x26426043f38022 0xc641f98521072e 0xef419b8313062e) (w 0x2661b9801103c6 0x155406a80d304f1 0x127400d82c107b6 0x4bc1ab82bf07b6)) (q (w 0x2bc1ea818d0222 0x14e426085890406 0xbc412e852101a7 0x10dc2d3859108b6) (w 0x26416e83e907ca 0xef419b82d306e6 0xa8204cc01103c6 0x11cc25b84bf073e))) (q (q (w 0x135206ac3170632 0xcdc06a85bb0826 0xe5c18b83190626 0xc6418b8099066e) (w 0x26600881e3077a 0x144428f836b098d 0xc4c18b83190132 0x26600881e3077a)) (q (w 0x14e42c483d701a5 0x116c178825d0a42 0xf9421b85a70b22 0xef404c82dd07d2) (w 0xcdc169801103c6 0xc5418d82888133 0xe6426040898112 0xf1c1c983e081a7))))) (q (q (q (q (w 0xf8c2b840d58506 0x78c296818d87b6 0x70c04c807f0022 0x87610e823284f3) (w 0x4cc0a6c0af0299 0xc361f3830c8543 0x9e400881df0a31 0xdae1ed84a684f3)) (q (w 0x154a13cc3e504f1 0x13dc296439388fe 0x5b424a83ee872f 0x9e40088572877b) (w 0xfbe0a6852e87c3 0xfce2c483db0a41 0x1fc0f183e90a72 0xf8413c81df0132))) (q (q (w 0x135c09481b68133 0x40213cc0af0982 0x10ea080c24504c6 0x48c261424585fe) (w 0xfde13c853887c3 0x130c1ffc2090b65 0xfba201c4dd09ca 0x133220ec1230b32)) (q (w 0xffe2b4852d07fe 0x10742548379093d 0x12d21bcc40307fe 0x11dc28c43038606) (w 0x14621ffc5710a5a 0x15c42b4852d07ae 0xf5e0f1801103be 0x80c1198121067d)))) (q (q (q (w 0x14e426081ad0a42 0xcf419d858903c6 0x77c04c833707ae 0xf5e05e84308467) (w 0x20404444038172 0x22605781848103 0x7f20c2c0af0431 0x2bc0d741fd815e)) (q (w 0x12e057804a835f 0x120a10cc0af04a9 0x2bc0034255815e 0x6660578198800f) (w 0x32005c0af0015 0x2bc29d400d815e 0x6de05781b6883b 0x10121e0c0af0781))) (q (q (w 0x2bc07e4405815e 0x12ac03980b4815f 0x58c1f4823280e7 0x10b61f1857281fb) (w 0x128207ec0fd0022 0x10ee2d184b5024e 0x114e09481330999 0x3f60b180fd0465)) (q (w 0x76a119c3e90ae5 0xacc2b944578182 0x120e0b183e907c6 0x122e2b883db0a31) (w 0x162429083b50a71 0x15ca1dac1630676 0x77c1da448d8692 0x3f41b981630132))))))) (q (q (q (q (q (q (w 0x12342d143b58906 0x6040a7817f030e 0x146424582030032 0x14b42b883ff096a) (w 0x26419b8011076a 0x3f41b9816303be 0x20416f40998906 0x53e05c843081fb)) (q (w 0x60616582c508c1 0x2660b181e30131 0xfa42c4414b8296 0xb2e0dd830e830f) (w 0x13b429c8127035d 0x1da19bc1870ae6 0xa941d3407781ca 0xe3c1dd827b0ba2))) (q (q (w 0x16b2152c1bb059e 0x80610083b5825a 0x1644152825d05e9 0xe402184370aaa) (w 0x214204849d05ba 0x6bc26b8111026a 0x2b426082d30402 0xcf426085730a72)) (q (w 0xcde0a58373066e 0x12a21ffc1e10a3d 0x122e288848383c2 0x1484246c1e10981) (w 0x9ba19bc337092b 0x12a156c2af055a 0x9e20fbc1bb03ee 0xb2a252c0c50116)))) (q (q (q (w 0x143c27685390242 0xf3225ec3370132 0x71414e44d38132 0xefc14883cb06f6) (w 0x91411b842903e2 0xff4233848f0376 0xb74220843d087e 0x4cc0eb8521094a)) (q (w 0xb4c28785890ae6 0xcdc1b983390132 0x18420e2c4bd067a 0x17e20f8c055071e) (w 0x15413f80df04ba 0x6c1b2427f85fe 0xa461c782cf0c22 0x130a0e2c1c50a71))) (q (q (w 0xa7608e84cd024e 0x5d40e881590c15 0xe240a4838d080a 0x12540a581c50af2) (w 0x17340458452866f 0xe340a28544877f 0x5240cd860a8797 0x90c01c80f08337)) (q (w 0xe841e5817b0776 0x7ac0db8213028a 0x8dc11a85550336 0x6ec2b98133048a) (w 0x16242bc83e9071a 0xce4169833709a6 0x8ba078c539038a 0x66e0c28145880a))))) (q (q (q (q (w 0x71619f81bb0959 0xb5c042830109ad 0x6b430341eb8982 0x6041b4424589da) (w 0x606197812d064a 0x60417780710779 0x8c01f80430aaa 0x2b408a840905ea)) (q (w 0x16441e0849d048a 0x15cc0f582dd086e 0x152c24a8203038a 0xce416982d70982) (w 0x8e0a580f10792 0x53201fc1f90809 0x117a08ac33f0242 0x52e0fc8219080a))) (q (q (w 0x15cc09981818b5a 0x8c2878115038b 0x1322011c0f10132 0x8c29c40f18b92) (w 0x4560ee85208047 0x7ae26081e50045 0x60a122c3eb0045 0xc962a9818385fe)) (q (w 0xe02122c2450b11 0x130219bc38d073e 0x98c17a438183ca 0x132c09184ee8743) (w 0xbfc0f843bd8986 0xa4617f829083e3 0x106400480e50321 0xb44037430b8616)))) (q (q (q (w 0x16ac221406f8262 0x15e416d85ed0852 0xdec13f84288813 0x10dc21e859108ce) (w 0x4fc2bc836f0812 0x15cc16981d50896 0x1d405a427f8afe 0xc2c157834705ea)) (q (w 0x1bc24e805b00ba 0x8a407b80f900b2 0x1242078591044e 0x10cc2208437003e) (w 0x9fc03f809105ba 0xb941cc85730bbe 0x31425583ed09a6 0x91401182d303d6))) (q (q (w 0x127c04584a680b3 0xf84266405b8bde 0xe3c0cb405d8236 0x8c02c811480df) (w 0x6f41c781788047 0x1d60f2853680b3 0x2d602a82ff01bd 0x144206fc25d0305)) (q (w 0x18c08140f783ca 0x18e04080f50166 0x16f207ac1e10969 0x6cc04440f9817a) (w 0xe5421841038356 0x46e28684eb0a6e 0x4ae099812b0991 0x6ce2d485db0a4d)))))) (q (q (q (q (q (w 0x6ba0f5c0b30741 0x135c18b8573025a 0x89e2908023063a 0x8a611182210111) (w 0x14e209dc36f0275 0x784113c22707d6 0x2c4053857e848b 0x7ac2a5824b0322)) (q (w 0x91413c40a785a6 0x14e2122c023063a 0x89e113824503ba 0x162418985bb0a41) (w 0x8242d642458a72 0xfc187412d825a 0x8c0f08244807f 0x13040f284c1044e))) (q (q (w 0x8240768144848b 0x48405d84d7021a 0xcf419f8319035a 0x51629c81c50672) (w 0x51418c83990229 0x143c1138589048a 0x15520d6c0230132 0x1fc04080b503d6)) (q (w 0x2d2040c54b05a6 0xb7a0e2c0550522 0x1554214837f0872 0x64c1b78157038a) (w 0xf542cc82550af2 0xc4c19c82d30102 0x143c17285df0afe 0xd0c23c83470132)))) (q (q (q (w 0x6b42b9812309da 0x89c2c483990636 0x55e2a58023048a 0xb7c2cc81c50851) (w 0xe1c2d3822500c6 0xd1c0ab844d088a 0x48c09884ed093a 0xc4c19c82d30222)) (q (w 0x15cc01181450a96 0xb942ef8399035a 0x26428782270b12 0x179c16f4063848a) (w 0xda413080a7057e 0x24040810b0aaa 0xc4c19c82d30832 0x6b42b9854b060e))) (q (q (w 0x15fc01183990636 0x89c2c482e50bbe 0x18c04c850f048a 0x20611182548013) (w 0x15e40a985f3066a 0xab2053c21f0716 0x42c2cc85550852 0x13b40538471084e)) (q (w 0x15cc15782b1068e 0x143c17285df0afe 0x166421440a78132 0xda413082bf04de) (w 0x1124212810b0aaa 0x15fc03180a70012 0xc4c19c82e50bbe 0x143c1138589048a))))) (q (q (q (q (w 0x6b42b980230132 0x8c1228145022a 0x89c2c480990a1e 0x8e0a483368013) (w 0x742031c08d00e5 0x3ac05740738286 0x2be12181f0814f 0x42e167838f0771)) (q (w 0xb4c12f810101f9 0x70403b40fd862a 0x4060c1852680ef 0x222098c5e10aa5) (w 0x8c42488145842e 0xa5410181bb02af 0x143c1f485890327 0x78429041ad8132))) (q (q (w 0x15cc0d684948383 0x135c04280d6838b 0xc4c2dd40d78402 0x16241f9807f05ba) (w 0x163422285a701ae 0x26428784c105a6 0x59c2fa40d78a42 0x49c0ac860b03a2)) (q (w 0x2a405684ed0706 0x143c260852101ae 0x13040e281e10132 0x148206bc5390012) (w 0x59e29c8573035a 0x6b62d585db0aa9 0x35c29081d702cd 0xe8c24341678a72)))) (q (q (q (w 0xeec0bd827b073e 0xb042aa8055071e 0xd5c0dd825d057e 0x169c2c8845b05e2) (w 0x127418c83fb086e 0x444094812f09ae 0xfa42c482d305ae 0x4a604c850f0a72)) (q (w 0x16220e2c2510511 0x15cc09483e9029a 0x35c29c800902ce 0x75e19683f68253) (w 0x169c0eb814b0b11 0xb4c2c684450b5a 0x7ae29c80990a1e 0x75a100c2610afd))) (q (q (w 0x80417884450b4e 0x7ac05481ad05a6 0x4cc00480c502ce 0x35c29c812906aa) (w 0x8620d6c0990a1e 0x16240cec5ad033a 0x4cc0f580a9035a 0x35c06281670252)) (q (w 0x26428780090a72 0x35a094c38101af 0xfb413f416787d6 0xb942ef807f01ae) (w 0x6b609480990a1e 0x2d42c8858b0aa9 0xc641bd857308c6 0x15fc1b781ad05b2))))))))) (q (q (q (q (q (q (q (q (w 0x7542bc85df027e 0x1624069844b05ca 0x24169807f02ce 0x2642878129018a) (w 0x9740c1855481a7 0x16442bf82f104c2 0xfb416e8573086e 0x4a406b800905a6)) (q (w 0x59e06980990a1e 0xfa418c83990b11 0xb4c06f82f0835b 0x15cc04c850f0aaa) (w 0x59c0048129035a 0x169c05782de81bf 0xb4c2aa80df088a 0x15cc06980990a1e))) (q (q (w 0x2be0948167035a 0x10a40a4833708b1 0x9b413085a50486 0x24069857f015e) (w 0x45406b80990a1e 0xdac25f400981ae 0x3c429b40af8952 0x35e1f2800881a7)) (q (w 0x3fc06fc0ed0335 0x3c61f1800881db 0x8bc15481b900bd 0x37c0c280ed01f6) (w 0x138c180846c80bf 0x135202fc33900be 0x51c02f80df87b6 0x11cc14e81cf0286)))) (q (q (q (w 0x2141ed84be80bf 0x17e03f82d700be 0x14dc042825b03a5 0x17e03f805f0952) (w 0x46a076c3db0ae1 0x5641a580bf089e 0x74c101860909d6 0x56404440fb8132)) (q (w 0x3fe0c2838303de 0x6ec1c780310215 0xd841af801b09be 0x139427385bb041e) (w 0x1e403d80ff09c6 0xa5417785f3027e 0x47416982d708ee 0x3ec0d7859d0406))) (q (q (w 0xd24078805f0037 0xc626980d70012 0x30407dc0bf085d 0x9540ac822303b6) (w 0x81207fc44f03a6 0x99c0b6844d0076 0x93c12882850156 0x1c4298836f0b8e)) (q (w 0x17c4297813f014a 0xb4c16b85f303a2 0x12a400483450682 0x6ac15c403b8a46) (w 0x88c0ed8079014a 0xec038c25502b2 0x44408f81250932 0xd2426e80ff05ae))))) (q (q (q (q (w 0x57422b403b8012 0x1e403d810c814b 0x50c11480a5085e 0x1c2055c1d10be2) (w 0x3fc01d80ab041a 0xc4296853709ba 0x35c26982d700be 0x3c400483490672)) (q (w 0x49c01f85ac8063 0x144428f84db0077 0x35c26980310a32 0xc607880090692) (w 0x37a01fc60b03a5 0x3b40428473076a 0x35c078807f015e 0x35c00d405f89a6))) (q (q (w 0x6e02f80f109a6 0xa94038c1590821 0x2be0dd810b0bba 0xdbc189839b0b89) (w 0x12dc25c85bb07a6 0x80c23b85f3027e 0x16d405740df897e 0xe40218553071e)) (q (w 0x44409a80c70936 0x16ec2b881bb035e 0xd6422683130816 0x6c06f80ad0b1a) (w 0x3c406b84d305a6 0x12da00dc03100be 0xf8c069405f838a 0x3ea042c07f010a)))) (q (q (q (w 0x5640d581db0572 0x8a405283d504aa 0x3fc1ac831309fa 0x1ec0f78088815f) (w 0x2940ed842f02b2 0x7442f881430452 0x8a42e5407b81fe 0x2a403d820b04aa)) (q (w 0x6ac1ba407b815e 0x9541c780c702b2 0x34c0e9860f0226 0x5ca057c5370896) (w 0x5640d580c70072 0x96c12a81cd0226 0x102c2d380af07aa 0xd6422684450626))) (q (q (w 0x1ec26e80ad0b1a 0x12a404280f10a6e 0x134c00482d30036 0x4b428f401b8062) (w 0x1ee288805b07c6 0x42c2ee807104f9 0x10c1218513071e 0x6ec06382df0072)) (q (w 0x1134222840b0b4e 0xec26d80ad0b1a 0x4b424b84c7022e 0x1ec078851f0782) (w 0x6c28c8511094e 0xb4c16b80d70062 0x11b200dc4d30012 0x138a018c50503ee)))))) (q (q (q (q (q (w 0xcec1a485a3043a 0x168c01840438012 0x3c4004833b0692 0x15c410180428063) (w 0x3c4004833b0062 0x29a018c01b09a6 0x3fc26e4043816e 0x3c429b80090692)) (q (w 0x2ac04080f880e3 0x1ee048809b085e 0x8e12180230bd5 0x3c429b807b00e1) (w 0xc429684dd0246 0xcec19c801b09a6 0x612018c0090692 0x1c60b782370362))) (q (q (w 0x81c0fc84050095 0xf8c28f404b80e2 0x173428884db0096 0xcec1a480310a32) (w 0xc600d84d30012 0x12e09983e50319 0x3e4038c21b0289 0xf940078571052a)) (q (w 0x12c048809b01e2 0x6c26980090266 0x1240b9404b835e 0xbcc293407b82b6) (w 0x172c29780b5042a 0x206172844b06e2 0x8e12181f10045 0xbc2040c0810a59)))) (q (q (q (w 0x4fc130836f0bfa 0x112c0ea852f0a62 0x20405480b50a4e 0x14b409184dd0046) (w 0x74c12d825507ca 0x206088800905a6 0x9740c1802b0a4d 0x14b4015c0230b4a)) (q (w 0x14dc040807f07ca 0x6c269800901e2 0x14b2040c04b0062 0xe6c153408587ca) (w 0x14c41d9826106de 0x36c0d1803902e2 0x7541b8852f03b6 0x40c172844b02b2))) (q (q (w 0x74c0fd82550046 0x13bc29380f10a6e 0x6c02580850102 0x14da011c00909a6) (w 0x8c03f80f10056 0x134c004804b010a 0x1732011c0310036 0xa3c0bc402b87ca)) (q (w 0x53428f403182e6 0x8c015851107c6 0x4ea00dc0090036 0x8e25b84b907e2) (w 0xcd2015c0430855 0x48c09840438452 0x16c42ed404b8ae2 0x22040c05d0996))))) (q (q (q (q (w 0x166425b408587ce 0x241f3801a8123 0x26e2d1814c8037 0x72a053c4eb09ba) (w 0xdf41e1839103e6 0x119c22083fd0b8e 0x15da055c2df087a 0xec2be40af87de)) (q (w 0xf8c1f380b58a62 0x14b404d8570816f 0xe2c01380628137 0x169c23585cf05be) (w 0xafc1378421083e 0x48c05b836904c2 0xf8c1ee80a70136 0x6c16980c507ce))) (q (q (w 0x241a4833b0672 0x10ec18140278626 0xb5c1f381e10952 0xd2419d83390036) (w 0x9e01383130012 0x1752031c2610169 0x8841868089071a 0x2bc0a983350706)) (q (w 0xafc05a83850716 0x48c065806304de 0xce4053809b0176 0xf741f183490676) (w 0x34e01d84be818f 0x31c24584b50942 0x7841a4833b0386 0x10f4212843708d6)))) (q (q (q (w 0xb6c1f1801b03ba 0x9e00482d3004e 0x2ec06d804f0055 0x117427783bd09be) (w 0x31e01d81b28057 0x29c05d804b0246 0xd2419d801b03ba 0x9e004802707c6)) (q (w 0x1fc045805d01b5 0x26e0ee809a81bf 0xcec00d83e3004e 0x6ca013c0090692) (w 0xec25440ed8596 0x3fe25080fb897e 0x7741f180d30915 0x9c07a81e10942))) (q (q (w 0xd2419d801b0386 0x9e04c83cd0012 0x36c001822900cd 0xb2416882730072) (w 0x32c1e58369057e 0x18c05781230176 0xec1fa40038246 0xf2c04440678bd6)) (q (w 0xe2c0a983350442 0x107c23583dd016e 0x48c05d80cb0006 0x19c001c0630672) (w 0x3c414980f3010a 0x6c0e182d70492 0xa6418982430676 0x8e400483450682))))))) (q (q (q (q (q (q (w 0x48c05d85e1004e 0xe540ee8526816f 0xac04b808f0856 0x1784189831d0102) (w 0x31a015c1230176 0x2dc015804b010a 0xce400d81230176 0xae00483490676)) (q (w 0x6c0ee81b709b9 0x17426180090692 0x241a4833b063a 0xcec04280a68097) (w 0xac00483490096 0x12e09183688057 0xf2c07582290219 0x12c19783f50862))) (q (q (w 0x117405d85e10486 0x5a4021404b8246 0x135426783cb066e 0x12e02782430096) (w 0xde400181b70619 0x37c06e804b06ba 0x70c16b807f0116 0x19c06282430036)) (q (w 0xce419d834907ce 0x1784124800901e2 0xe01381230176 0x10c0a9838b0169) (w 0xb7421b846b0796 0xf7403380630006 0x3c412182d307ce 0xac09180bb0bc2)))) (q (q (q (w 0x3b2001c009004e 0x48c05d800307ce 0x29a001c0090676 0xc078802787ce) (w 0xe00483490676 0xcec1a4809b0035 0xe00180f10012 0x12d2015c1e10035)) (q (w 0x3fc25a404381f6 0xd2419d80850056 0xf3407880030012 0x184c17840038132) (w 0x872025c0630057 0x4c426585270412 0x2ec06d80390096 0x14c2025c12b09de))) (q (q (w 0x8542e9805d87ce 0xdf41ce817d01aa 0x11ec1e383c5027a 0x984009829308ea) (w 0x24169826304be 0x6c0e381c90116 0xfe4249844508ca 0x1a408240678b1a)) (q (w 0xc7c023830900d6 0x4c00084550802 0x23404580830956 0x105408c80e88003) (w 0xc7c2288455081a 0x10d420a81188027 0xa0c18482c3020a 0x401e80210026))))) (q (q (q (q (w 0x264033827104de 0x20c00483e70956 0x11341c3801b0116 0x62c68449084a) (w 0x2bc13085990af9 0x414b829b04de 0x241f3831301e2 0x1114232801b0392)) (q (w 0xc2c68449084a 0x149c09685528003 0x31405480010996 0x12c053812b09de) (w 0xc03f801b0116 0x2407883e705a6 0x6dc26a400186aa 0x86298819d0027))) (q (q (w 0x149a015c2610055 0x840158131033a 0x13bc00080db0072 0xb4c03f808b0256) (w 0xf9c07880030036 0x4cc0ce40018012 0x98402e857d0043 0x6740d9402b8152)) (q (w 0x40201ec3550262 0xac01ec03d0266 0x16442c6802b8152 0xb7c2d2843704ba) (w 0x2416983e70002 0x13ea000c0f10006 0x4fc10c80ab0b66 0xe3c2ee817b02b2)))) (q (q (q (w 0x984132854f00aa 0x169418d83150ad6 0x5340dd83bf08a6 0xf9c1f2852d0ae2) (w 0x70c00482d30002 0xc4c07880030036 0x12a2000c0c50956 0x21c02d84bf025a)) (q (w 0x50405540478386 0xe3c0c8829f096e 0xc6c18a84af0832 0x127c058826104ca) (w 0x4b40dd84a10972 0xa425f84a901f6 0x8ec2c8858d03c2 0x11c16f85a5086e))) (q (q (w 0x6c00482d307ce 0x3d400080f10006 0x600d800101ae 0x12e268812d0a61) (w 0x3f403b8063004d 0x98c130857d0096 0xd5416c823905a6 0x534009402787ce)) (q (w 0x40415083248027 0x113422285a7004e 0xac12e83e70b1a 0x183a013c3e704ba) (w 0xae1f3830d0b32 0xf2c11a82170425 0x4c079814b0376 0xac09980af0b5a)))))) (q (q (q (q (q (w 0xf9c121826d0492 0x12e0f885268057 0x12c099814d0725 0xbc422285a70056) (w 0x2416983e7004e 0x3c4001801b0386 0x416c82430626 0xe7c132805e804f)) (q (w 0x12840cb84b90162 0x12bc02181bb071e 0xa41aa8239097e 0x12fc096849e8053) (w 0x12e04884be8057 0xc4c00d824903c2 0x54c0aa84b880b7 0x540a8817480bb))) (q (q (w 0x17541d4805d002b 0xe3c167810b06e6 0x12a4025846f0376 0x78422484bf095e) (w 0x6a02fc1c30b1a 0x11bc01140638906 0x68417884170892 0x94405880b30052)) (q (w 0x12c250831506e6 0x26416980430056 0x18c1aa82990472 0x16c00d831300be) (w 0x4013800907ce 0x6c0f0800301e2 0x154c26284ca8047 0x63c04440278a4e)))) (q (q (q (w 0x86411883d9042e 0xe3c2ee817b02b2 0x13ec124854f00aa 0x15c429681bb0b32) (w 0x3c400483e707ca 0x601180010626 0x40f083e50969 0x600d80090046)) (q (w 0x862be80210a61 0x77401082610079 0x163417880a904ba 0x6c16984370b22) (w 0x1662010c0f10006 0x2bc009830d072e 0x4ac27780270492 0xb7403f808b07ce))) (q (q (w 0x241aa802105b6 0xb4c00d800101e2 0xeb416383b08027 0x8c410b80890baa) (w 0xe3c0bc81590432 0x15ac130854f00aa 0xb7421b859105e2 0x15c40dd814d077e)) (q (w 0x4c1f383e50a5a 0x6c0e1800905a6 0x4e00080f10006 0xe6c02e836f06a1) (w 0xa7c0cb83a9096e 0x984257838f0216 0x11ac23382f10972 0xb7421b843d0b22))))) (q (q (q (q (w 0x122c25a81bb008e 0x2400983e707ca 0x78407880030386 0xf34169801b0002) (w 0x64c2c040018132 0x14241f383e30a66 0x1614000851b0132 0x78425d40038002)) (q (w 0x4e0ee80028013 0x15b40a681330011 0x16141f183e50b02 0x400180130a66) (w 0xe02980588003 0xd2004c3af076d 0x4e02a8183071e 0x10c200dc0490865))) (q (q (w 0x55a010c0bf0182 0x612011c1bb074a 0x9e1e98231074a 0x1c2014c1df0799) (w 0xb402b402b852a 0xf60f3850e806b 0xd9200ac1590029 0xd92021c2c5069e)) (q (w 0xf52023c34d0642 0x1074176404b84aa 0x24c04e800e80a7 0x3411f82e6801f) (w 0x8f4166800b000e 0xca423f836d02d6 0x964173400785f6 0x3601183d28017)))) (q (q (q (w 0x8b400440238432 0xbaa004c219079e 0x33406481730902 0x56407c85cb0172) (w 0x784260818100e2 0x340dd82070432 0x14e202ac3e50052 0x15402bc3ed07ca)) (q (w 0x564038810e80ab 0x3410382190302 0xf9402a8029091a 0xa613b8180801b) (w 0xf2006c00d00ad 0x13040df82310056 0x80c0d785d90272 0x341aa85210666))) (q (q (w 0x9a015c05707ca 0x1892013c2030376 0x11dc25680a30312 0x1484101802707e6) (w 0xac1f2800d0792 0x77c283400d80ae 0x4cc00340278a32 0xacc00680268057)) (q (w 0x79c2ec84b4804f 0x9c2b983e70a5a 0x9e159800d0a0e 0xf52014c02905d1) (w 0x54403d40558432 0x6ec014800f013a 0x146407a805502fe 0xad4004400f8b76)))))))) (q (q (q (q (q (q (w 0x56403885b9034e 0xebc0bf81bb0302 0x8c19883230502 0x34013800f001a) (w 0x14b41f385728013 0x260068009001f 0x166419183310501 0x6ec29e82188047)) (q (w 0xe340118619001e 0x9c0068009073e 0x30c01a80308013 0x540ac85cb071e) (w 0x6ec01d83c100e2 0x36194805502fe 0x3e01380090056 0x6ec00782030921))) (q (q (w 0x9c004832900aa 0xf441d18052801f 0xb341b24015847a 0x8f4230802386a6) (w 0xca417d80070246 0x5440bb826a8053 0xe3c0c182570baa 0xca42608029059e)) (q (w 0xa40f080f68053 0xbec04f80148053 0x6941c040158652 0xa4015c3290a72) (w 0x8f401181b48053 0xca417d80070246 0x902003c5110906 0x54417480930026)))) (q (q (q (w 0x122c17c818304ae 0x1c167838f0baa 0x101c29840078652 0x1fc0e681730072) (w 0xc9c0ac825905da 0x4e29380ad0226 0xc9c11480a5085d 0x13741a6831101de)) (q (w 0x132414583d50026 0x13f402581ab0666 0xe8c1e840138652 0x542548013036a) (w 0x4da009c329000e 0x6d402381a50006 0xe3c08584a3033e 0x4c17c82cf09f2))) (q (q (w 0x1c199804b0356 0x1e194802907ce 0x4e01581150a71 0x6f41ea81fd026d) (w 0xadc08581830356 0x13e427f80430576 0x1214005401585f2 0xa1c24582fb0652)) (q (w 0x39c07282888017 0x41c1268247004a 0x11941ef83770212 0x111401985a1070e) (w 0xeac0568113089a 0x8e130836f0692 0x9a40ad8229034d 0x13741a78065057a))))) (q (q (q (q (w 0xedc1cd85310046 0x132425481ab075e 0xccc27e815f0096 0xaac19485270016) (w 0x14bc29185330592 0x54003801307ce 0x240078329000e 0x241948599004e)) (q (w 0x1c1f2855e800f 0x1c00085590002 0x1452005c2b30013 0xa8425881e10326) (w 0x1c2af83e70a52 0x1e004800b0002 0x32004c3a906fd 0x24c00d400b8326))) (q (q (w 0x13d2006c47d01c2 0xb541b3400f8082 0xca42cc401384c2 0x6e0f084b2802b) (w 0x155c00a800b0565 0x6c28b400b800e 0xacc00580010326 0x7b4108400b8542)) (q (w 0x6e0ae8172802b 0x159c130800f0025 0x7c1b781630a96 0x4e00e82ea801f) (w 0x79c29081490a1d 0xe9c037401d83c2 0x3600680dc803f 0x8e2db815d0865)))) (q (q (q (w 0xfa42b9835f035d 0x1c2c4853f05da 0xe3c1dd40258ace 0xa8c1b08005074e) (w 0x241db400585c6 0xbe41b185550a86 0x6bc2b9800505d2 0xdec231846b07d2)) (q (w 0xfc0d480250486 0x159c003858900f2 0x162bc857f06de 0x109c2ee800f0aa9) (w 0x118c234859108d6 0x16e2004c36f06f6 0x3e12182ed039a 0x5e41af81cd0025))) (q (q (w 0x6ec2ee81af0b72 0x8cc0a18071001e 0x14219802d0012 0x50c0a3857f03b2) (w 0x78428785790a42 0x162409f81e7003a 0x162af8567000e 0x172c0ed860b0045)) (q (w 0xf40a1814700e2 0x162af80050382 0x1600281e50a71 0x262b3800708b1) (w 0x15cc007c007030d 0x6600c81608027 0x4cc00c85df0019 0x159c2af801305f6)))))) (q (q (q (q (q (w 0x1426080090a72 0x15cc0078566800b 0xba2002c0050566 0x108c13a40098656) (w 0x7fc039400d86ae 0x4e17c8252801f 0x135200cc4590a71 0x42b2401d800e)) (q (w 0x9617d80238aba 0x5241c4840502e9 0x13403c8430804f 0xa60b981d5005a) (w 0x73409a83050a49 0x15740018231046a 0xa40a481470002 0xffc2b281b903b6))) (q (q (w 0x1622001c075018a 0x100a014c57107ca 0x62c00a402b889e 0x10c200ac07d0b6e) (w 0x5422785e901f2 0x56000855d0056 0x364018c02509b1 0x42ae802b002a)) (q (w 0xa60188028802b 0x5401b859b07ad 0xa406780010aba 0x90c189800c8057) (w 0x154c0ca85c30b3e 0x126c275833d0056 0x33c09781210ae2 0x42ae81110266)))) (q (q (q (w 0x3601480150a1a 0x164c0148615029d 0x1b411a402b801a 0xd6c17b40318332) (w 0x13ac2be833d04c2 0x65402280a90176 0x7d400b80310936 0x14340e981d50c12)) (q (w 0x3442a98015001a 0xac01285710052 0x10c200bc0290806 0xbf401b80510b26) (w 0x42ae800d002e 0x540f1400d802a 0x18240e840178a6e 0x2400a82b2804b))) (q (q (w 0x15c42b282fb013e 0x5a004c41303d2 0x27c2b28009001a 0xb400d40098046) (w 0x1482006c41b0862 0x2c0b2401587ce 0x148200ac0150a22 0x5600a851907ca)) (q (w 0x2c2b240178c16 0xf941f1852b0ac2 0x52005c56707ce 0xfa42ae401b8406) (w 0x2540064029800e 0x10142258327004a 0x16dc244400d8712 0x7a012c60b007e))))) (q (q (q (q (w 0x9c11a81390026 0xc050838f0376 0x76c0108009097e 0x1c193800f00e2) (w 0x1c0a4800c8027 0x182403081a6801b 0xe1c2dc81bb0212 0x168422683a907be)) (q (w 0x13ac23681170756 0xc05480210936 0x742c4807103b6 0x12fc19380a1001e) (w 0x4c2a982610012 0x15f4006857706de 0x5740124003800e 0xe003800302b2))) (q (q (w 0x2425f81e70a19 0x159c000855e8013 0x3e0d78014801b 0x4e017802d03b5) (w 0x3601183e30019 0x159401180030011 0x26003800a8007 0x5200ec1d10029)) (q (w 0x74c00a401f83aa 0x8e04f80148043 0x52012c0950029 0xc00a40278146) (w 0x56099800e8007 0x15c200cc30d0031 0xf940c3402b885a 0x1c30b402b8056)))) (q (q (q (w 0xaa016c4b30982 0x6e00a80210036 0x6c01180290ab1 0x2c000800b002a) (w 0x2e02483cc8003 0x1e2188007088d 0xf3200ac04f0799 0x5cc1e6401b82b2)) (q (w 0x1c1f184328043 0x5600a828c800f 0x38c07080bd000d 0xa605c82e08047) (w 0x2e011800b000d 0x62011c0090055 0x2400640198012 0xa400a800a801b))) (q (q (w 0x2e00882fb0266 0x3400c8023097e 0x1302008c1e10012 0x3400c80230016) (w 0x2e0f0801107c6 0x6400580090005 0x6c00980208007 0x9c01281e7000e)) (w 0x7c115822d002e 0x3416b8005003a 0xb400183e3001e 0xc800b0002))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1966069 : (runProg 5 (evenMask 217) (s1966069,get4 s1966069 0) p1966069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h81 h91 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1966069 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1538,Z3352,(R (R u1 Z18 1) u5 5)⟩,⟨Z466,Z1870,Z3835,Z466⟩,⟨Z723,(R (R Z2272 u107 107) u124 124),Z4019,Z723⟩,⟨(R u85 Z1062 85),(R Z2590 u113 113),Z4158,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z89 1),(R u91 Z1591 91),Z3653,(R u1 Z89 1)⟩,⟨Z504,(R u101 Z1934 101),Z3919,Z504⟩,⟨Z809,Z2358,(R Z4049 u127 127),Z809⟩,⟨(R u85 Z1169 85),(R u120 Z2792 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1698 65) 101),Z3715,Z156⟩,⟨(R u91 Z555 91),Z2029,(R Z3939 u127 127),(R u91 Z555 91)⟩,⟨Z903,Z2394,Z4085,Z903⟩,⟨(R u57 Z1245 57),(R u57 Z2926 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z300,Z1773,Z3774,Z300⟩,⟨(R Z616 u92 92),(R Z2142 u58 58),(R Z3971 u107 107),(R Z616 u92 92)⟩,⟨(R (R Z985 u81 81) u115 115),Z2476,(R Z4124 u107 107),(R (R Z985 u81 81) u115 115)⟩,⟨(R u60 (R u28 Z1410 28) 60),(R Z3237 u59 59),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1542,Z3433,(R u65 Z25 65)⟩,⟨Z477,(R u101 Z1890 101),Z3868,Z477⟩,⟨Z749,(R u37 Z2285 37),Z4028,Z749⟩,⟨(R u85 Z1106 85),(R (R Z2618 u52 52) u59 59),(R Z4167 u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u64 (R u28 Z1625 28) 64),Z3661,(R u1 Z103 1)⟩,⟨Z512,(R u101 Z1940 101),Z3925,Z512⟩,⟨Z815,Z2367,Z4068,Z815⟩,⟨Z1213,Z2806,Z1213,Z1213⟩⟩,⟨⟨Z175,Z1726,Z3721,Z175⟩,⟨Z592,(R u120 Z2045 120),Z3946,Z592⟩,⟨Z924,Z2401,Z4100,Z924⟩,⟨(R u28 Z1302 28),Z3158,(R u28 Z1302 28),(R u28 Z1302 28)⟩⟩,⟨⟨Z360,(R (R Z1815 u107 107) u115 115),Z3782,Z360⟩,⟨(R Z643 u5 5),(R (R Z2166 u105 105) u122 122),Z3976,(R Z643 u5 5)⟩,⟨Z1018,(R Z2485 u128 128),Z4133,Z1018⟩,⟨(R u21 Z1461 21),(R u64 (R u60 Z3276 60) 64),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨Z35,Z1550,Z3463,Z35⟩,⟨Z488,(R u101 Z1898 101),Z3881,Z488⟩,⟨Z777,(R (R Z2325 u105 105) u125 125),Z4035,Z777⟩,⟨(R u85 Z1110 85),(R u37 (R u21 Z2710 21) 37),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1654 u92 92) u128 128),Z3668,(R u65 Z118 65)⟩,⟨Z525,(R u37 Z1972 37),Z3929,Z525⟩,⟨Z821,Z2372,(R Z4072 u115 115),Z821⟩,⟨Z1219,(R (R Z2858 u115 115) u127 127),Z1219,Z1219⟩⟩,⟨⟨Z182,Z1732,Z3742,Z182⟩,⟨Z600,(R u120 Z2057 120),(R Z3954 u115 115),Z600⟩,⟨(R Z934 u81 81),(R (R Z2429 u107 107) u127 127),Z4109,(R Z934 u81 81)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z406,(R (R Z1842 u44 44) u52 52),Z3791,Z406⟩,⟨(R Z668 u69 69),(R (R Z2191 u44 44) u59 59),Z3983,(R Z668 u69 69)⟩,⟨Z1031,Z2511,Z4139,Z1031⟩,⟨Z1500,Z3319,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1582,Z3570,(R u65 Z69 65)⟩,⟨Z497,(R u37 Z1910 37),Z3903,Z497⟩,⟨Z803,Z2342,Z4041,Z803⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),Z3708,Z141⟩,⟨(R u91 Z541 91),(R u101 Z1996 101),(R Z3933 u115 115),(R u91 Z541 91)⟩,⟨Z825,Z2382,(R Z4078 u127 127),Z825⟩,⟨Z1225,(R (R u120 Z2910 120) u128 128),Z1225,Z1225⟩⟩,⟨⟨Z247,Z1761,Z3756,Z247⟩,⟨Z609,Z2135,Z3963,Z609⟩,⟨(R u91 Z967 91),Z2462,Z4115,(R u91 Z967 91)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z3210 u122 122) u128 128),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨(R u65 Z434 65),Z1866,Z3824,(R u65 Z434 65)⟩,⟨Z697,Z2260,Z4006,Z697⟩,⟨(R Z1040 u92 92),(R (R Z2563 u52 52) u58 58),(R Z4147 u127 127),(R Z1040 u92 92)⟩,⟨Z1530,Z3327,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1539,Z3410,(R u65 Z19 65)⟩,⟨Z469,(R u37 Z1879 37),Z3854,Z469⟩,⟨Z745,(R (R Z2273 u107 107) u124 124),Z4023,Z745⟩,⟨(R u85 Z1068 85),(R (R Z2592 u113 113) u122 122),Z4159,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1596 91),Z3654,(R u1 Z92 1)⟩,⟨Z505,(R u101 Z1936 101),Z3920,Z505⟩,⟨Z810,Z2361,Z4065,Z810⟩,⟨(R u85 Z1170 85),(R u120 Z2793 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z159,Z1712,Z3716,Z159⟩,⟨(R Z560 u107 107),(R Z2035 u56 56),Z3940,(R Z560 u107 107)⟩,⟨Z920,Z2395,Z4086,Z920⟩,⟨Z1288,(R u57 Z2927 57),Z1288,Z1288⟩⟩,⟨⟨Z305,Z1774,Z3775,Z305⟩,⟨(R Z617 u92 92),Z2154,Z3972,(R Z617 u92 92)⟩,⟨Z989,Z2479,(R Z4128 u107 107),Z989⟩,⟨(R u60 (R u28 Z1412 28) 60),(R u64 (R u60 Z3265 60) 64),(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1544,Z3439,(R u65 Z27 65)⟩,⟨Z478,(R u101 Z1891 101),Z3875,Z478⟩,⟨Z772,(R u37 Z2291 37),Z4029,Z772⟩,⟨(R u85 Z1107 85),(R (R Z2619 u52 52) u59 59),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1635,Z3663,(R u65 Z115 65)⟩,⟨Z516,Z1958,Z3926,Z516⟩,⟨Z816,Z2368,(R Z4069 u107 107),Z816⟩,⟨(R u120 Z1215 120),(R Z2829 u56 56),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z176,Z1727,Z3722,Z176⟩,⟨Z595,Z2048,Z3949,Z595⟩,⟨Z927,Z2406,(R Z4101 u127 127),Z927⟩,⟨(R Z1313 u58 58),(R u64 Z3160 64),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z371,(R (R Z1817 u107 107) u115 115),Z3784,Z371⟩,⟨Z645,(R (R Z2167 u105 105) u122 122),Z3979,Z645⟩,⟨Z1019,(R Z2486 u128 128),(R Z4134 u115 115),Z1019⟩,⟨(R u85 Z1475 85),(R u64 (R u60 Z3277 60) 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1551,Z3467,(R u65 Z63 65)⟩,⟨Z489,(R u101 Z1901 101),Z3885,Z489⟩,⟨Z778,Z2329,Z4038,Z778⟩,⟨Z1129,(R u37 (R u21 Z2716 21) 37),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1655 u92 92) u128 128),Z3670,(R u65 Z126 65)⟩,⟨Z530,(R u101 Z1986 101),(R Z3930 u107 107),Z530⟩,⟨Z822,Z2374,Z4073,Z822⟩,⟨(R u120 Z1221 120),(R (R u120 Z2907 120) u128 128),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z186,Z1749,Z3746,Z186⟩,⟨Z602,(R u57 Z2067 57),Z3956,Z602⟩,⟨Z936,(R (R Z2434 u107 107) u127 127),Z4112,Z936⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1843 u44 44) u52 52),Z3810,(R u1 Z408 1)⟩,⟨Z671,(R (R Z2193 u44 44) u59 59),Z3987,Z671⟩,⟨(R Z1036 u92 92),Z2541,(R Z4140 u127 127),(R Z1036 u92 92)⟩,⟨Z1517,Z3321,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1584 91),Z3613,(R u65 Z70 65)⟩,⟨Z499,(R u37 Z1913 37),Z3916,Z499⟩,⟨Z804,Z2347,Z4044,Z804⟩,⟨(R u85 Z1166 85),Z2753,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z146,(R u37 (R u1 Z1672 1) 37),Z3710,Z146⟩,⟨(R u91 Z544 91),(R u101 Z1998 101),Z3934,(R u91 Z544 91)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2388,Z4080,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1226 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z258,Z1763,Z3759,Z258⟩,⟨(R Z612 u92 92),(R (R Z2138 u44 44) u58 58),Z3964,(R Z612 u92 92)⟩,⟨Z968,Z2465,Z4119,Z968⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u64 Z3213 64),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1867,Z3825,(R u65 Z437 65)⟩,⟨Z718,Z2262,Z4013,Z718⟩,⟨(R Z1041 u92 92),(R (R Z2565 u52 52) u58 58),(R Z4149 u115 115),(R Z1041 u92 92)⟩,⟨Z1533,Z3328,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1540,Z3424,(R u65 Z21 65)⟩,⟨Z472,(R u37 (R Z1888 u5 5) 37),Z3861,Z472⟩,⟨Z746,(R (R Z2274 u107 107) u124 124),(R Z4024 u107 107),Z746⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2615 u52 52) u59 59),(R Z4160 u127 127),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u64 (R u28 Z1613 28) 64),Z3656,(R u1 Z100 1)⟩,⟨Z507,(R u101 Z1937 101),Z3922,Z507⟩,⟨Z812,Z2365,Z4066,Z812⟩,⟨(R u85 Z1171 85),(R u120 Z2794 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z160,Z1723,Z3718,Z160⟩,⟨Z565,Z2042,Z3943,Z565⟩,⟨Z922,Z2399,Z4092,Z922⟩,⟨(R u28 Z1290 28),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u28 Z1290 28),(R u28 Z1290 28)⟩⟩,⟨⟨Z346,Z1782,Z3776,Z346⟩,⟨Z619,Z2161,Z3973,Z619⟩,⟨(R u28 Z991 28),(R Z2482 u128 128),(R Z4131 u107 107),(R u28 Z991 28)⟩,⟨(R u60 (R u28 Z1413 28) 60),(R u64 (R u60 Z3270 60) 64),(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1545,Z3441,(R u65 Z32 65)⟩,⟨Z479,(R u101 Z1892 101),Z3876,Z479⟩,⟨Z773,Z2299,Z4032,Z773⟩,⟨(R u85 Z1108 85),(R u120 Z2686 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1646,Z3665,(R u65 Z116 65)⟩,⟨Z519,(R u37 Z1960 37),Z3927,Z519⟩,⟨Z819,Z2369,Z4070,Z819⟩,⟨Z1216,(R Z2830 u56 56),Z1216,Z1216⟩⟩,⟨⟨Z179,Z1728,Z3724,Z179⟩,⟨Z596,(R u120 Z2051 120),Z3952,Z596⟩,⟨Z929,Z2412,(R Z4102 u127 127),Z929⟩,⟨Z1331,(R Z3183 u58 58),Z1331,Z1331⟩⟩,⟨⟨Z400,Z1818,Z3786,Z400⟩,⟨Z647,(R (R Z2168 u105 105) u122 122),(R Z3980 u127 127),Z647⟩,⟨Z1027,(R Z2487 u128 128),Z4135,Z1027⟩,⟨(R u85 Z1481 85),(R u64 (R u60 Z3283 60) 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,Z3475,(R u65 Z64 65)⟩,⟨Z495,(R u101 (R Z1904 u69 69) 101),Z3892,Z495⟩,⟨Z782,Z2336,Z4039,Z782⟩,⟨(R u21 Z1142 21),(R u37 (R u21 Z2719 21) 37),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1657 u92 92) u128 128),Z3696,(R u65 Z130 65)⟩,⟨(R Z533 u27 27),(R u101 Z1988 101),Z3931,(R Z533 u27 27)⟩,⟨Z823,Z2377,Z4074,Z823⟩,⟨Z1222,(R u120 Z2908 120),Z1222,Z1222⟩⟩,⟨⟨Z187,Z1752,Z3749,Z187⟩,⟨Z604,(R u57 Z2080 57),Z3959,Z604⟩,⟨Z946,Z2435,(R Z4113 u127 127),Z946⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1844 u44 44) u52 52),Z3817,(R u1 Z417 1)⟩,⟨Z678,(R (R Z2194 u44 44) u59 59),Z3990,Z678⟩,⟨(R Z1037 u92 92),Z2548,Z4143,(R Z1037 u92 92)⟩,⟨Z1527,Z3322,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 Z1585 91),Z3620,(R u65 Z71 65)⟩,⟨Z500,(R u101 Z1932 101),(R Z3917 u127 127),Z500⟩,⟨Z806,Z2348,Z4045,Z806⟩,⟨(R u85 Z1167 85),(R Z2777 u56 56),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z148,(R u37 (R u1 Z1678 1) 37),Z3712,Z148⟩,⟨(R u91 Z546 91),Z2009,Z3935,(R u91 Z546 91)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2389,Z4082,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z1227 120),(R u57 Z2923 57),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z262,Z1765,Z3760,Z262⟩,⟨(R Z614 u92 92),(R (R Z2140 u44 44) u58 58),Z3966,(R Z614 u92 92)⟩,⟨(R u91 Z970 91),Z2472,Z4122,(R u91 Z970 91)⟩,⟨(R u60 (R u28 Z1407 28) 60),(R u64 Z3219 64),(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1868,Z3830,(R (R Z455 u89 89) u105 105)⟩,⟨Z719,Z2264,(R Z4015 u127 127),Z719⟩,⟨(R u21 Z1044 21),(R (R Z2567 u52 52) u58 58),(R Z4152 u115 115),(R u21 Z1044 21)⟩,⟨Z1536,Z3339,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1541,Z3432,(R u65 Z23 65)⟩,⟨Z475,(R u101 Z1889 101),Z3866,Z475⟩,⟨Z747,(R u37 Z2278 37),Z4025,Z747⟩,⟨(R u85 Z1103 85),(R (R Z2616 u52 52) u59 59),(R Z4161 u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u64 (R u28 Z1619 28) 64),Z3658,(R u1 Z102 1)⟩,⟨Z510,(R u101 Z1939 101),Z3923,Z510⟩,⟨Z813,Z2366,Z4067,Z813⟩,⟨Z1180,Z2804,Z1180,Z1180⟩⟩,⟨⟨Z162,Z1724,Z3719,Z162⟩,⟨(R Z587 u44 44),(R u120 Z2043 120),Z3944,(R Z587 u44 44)⟩,⟨Z923,Z2400,Z4099,Z923⟩,⟨(R u28 Z1291 28),(R u57 Z3117 57),(R u28 Z1291 28),(R u28 Z1291 28)⟩⟩,⟨⟨(R Z349 u69 69),Z1785,Z3780,(R Z349 u69 69)⟩,⟨Z622,(R (R Z2164 u105 105) u122 122),(R Z3974 u115 115),Z622⟩,⟨Z1016,(R Z2484 u128 128),(R (R Z4132 u107 107) u127 127),Z1016⟩,⟨(R u60 (R u28 Z1414 28) 60),(R u64 (R u60 Z3271 60) 64),(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1546,Z3458,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z486,(R u101 Z1896 101),Z3878,Z486⟩,⟨Z775,(R u101 Z2311 101),(R Z4033 u127 127),Z775⟩,⟨(R u85 Z1109 85),(R u120 Z2692 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1653 u92 92),Z3666,(R u65 Z117 65)⟩,⟨Z521,(R u37 Z1969 37),Z3928,Z521⟩,⟨Z820,Z2371,Z4071,Z820⟩,⟨(R u120 Z1217 120),(R u120 Z2842 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z181,Z1729,Z3737,Z181⟩,⟨Z598,(R u120 Z2054 120),Z3953,Z598⟩,⟨(R Z932 u81 81),Z2417,Z4105,(R Z932 u81 81)⟩,⟨(R (R Z1335 u89 89) u92 92),Z3204,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z405,(R (R Z1839 u44 44) u52 52),Z3789,Z405⟩,⟨Z657,(R Z2169 u122 122),Z3981,Z657⟩,⟨Z1028,(R u57 Z2490 57),Z4136,Z1028⟩,⟨(R (R Z1496 u89 89) u125 125),(R u64 (R Z3288 u56 56) 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1580 91),Z3505,(R u65 Z67 65)⟩,⟨Z496,(R u37 Z1907 37),Z3901,Z496⟩,⟨Z788,Z2341,(R Z4040 u107 107),Z788⟩,⟨(R u85 Z1156 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z139,(R (R Z1658 u92 92) u128 128),Z3707,Z139⟩,⟨Z539,(R u101 Z1995 101),Z3932,Z539⟩,⟨Z824,Z2379,Z4077,Z824⟩,⟨(R u120 Z1223 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z189,Z1753,Z3752,Z189⟩,⟨Z606,Z2117,(R Z3960 u127 127),Z606⟩,⟨(R Z957 u27 27),(R Z2457 u44 44),(R Z4114 u107 107),(R Z957 u27 27)⟩,⟨(R u123 (R u91 Z1385 91) 123),(R (R Z3209 u122 122) u125 125),(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩⟩,⟨⟨Z429,Z1865,Z3823,Z429⟩,⟨Z694,(R (R Z2195 u44 44) u59 59),Z3999,Z694⟩,⟨(R Z1039 u92 92),(R (R Z2562 u52 52) u58 58),Z4146,(R Z1039 u92 92)⟩,⟨Z1529,Z3325,Z1529,Z1529⟩⟩⟩,⟨⟨⟨Z88,Z1587,Z3652,Z88⟩,⟨Z501,(R u101 Z1933 101),Z3918,Z501⟩,⟨Z807,Z2353,Z4048,Z807⟩,⟨(R u85 Z1168 85),(R u120 Z2790 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z152,(R u101 (R u65 Z1692 65) 101),Z3713,Z152⟩,⟨(R u91 Z550 91),Z2011,Z3938,(R u91 Z550 91)⟩,⟨Z883,Z2392,(R Z4084 u107 107),Z883⟩,⟨(R u120 Z1228 120),(R u57 Z2924 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1770,Z3763,(R Z296 u69 69)⟩,⟨(R Z615 u92 92),(R (R Z2141 u44 44) u58 58),Z3969,(R Z615 u92 92)⟩,⟨(R u91 Z979 91),Z2474,(R Z4123 u127 127),(R u91 Z979 91)⟩,⟨(R u60 (R u28 Z1409 28) 60),(R u64 Z3220 64),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨Z459,Z1869,Z3833,Z459⟩,⟨Z720,Z2267,Z4017,Z720⟩,⟨(R u85 Z1060 85),Z2583,(R (R Z4153 u115 115) u127 127),(R u85 Z1060 85)⟩,⟨Z1537,Z3341,Z1537,Z1537⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1966069 ok1966069)
