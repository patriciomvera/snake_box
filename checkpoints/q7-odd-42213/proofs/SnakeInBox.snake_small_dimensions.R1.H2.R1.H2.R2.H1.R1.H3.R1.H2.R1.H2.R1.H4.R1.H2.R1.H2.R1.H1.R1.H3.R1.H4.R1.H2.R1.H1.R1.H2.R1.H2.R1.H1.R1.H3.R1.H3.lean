import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2695758 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (lf 792726454291169416) (lf 1053962173398220994) (lf 909419)) (node (node (lf 95118293082253) (lf 9664266256) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 14430150867) (lf 974965)) (node (node (lf 14429708423) (lf 12885426211) (lf 14429708423) (lf 14429708423)) (lf 12685107379) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 138551351017536) (lf 53328528777233) (lf 53328528777233)) (lf 141300197744817) (lf 123709890896033) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 82209907429036952849072136) (lf 589848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320616) (lf 117112149942421) (lf 2056371)) (node (node (lf 102815008776339) (lf 876579) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 123709890928845) (lf 141304224686273)) (node (node (lf 1008894837821505680) (lf 16912449603) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1614019) (lf 107598678076773038304280612) (lf 3473717))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (lf 15906218149) (lf 16040714439) (lf 7584210991)) (node (node (lf 1728659) (lf 10469531676) (lf 1728659) (lf 1728659)) (lf 4094074917) (lf 999917878962176198) (lf 8121147479)) (node (node (lf 6936696433977169445004) (lf 117659019165736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103915996946589) (lf 53332690034775) (lf 3326211)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182341) (lf 15637995687) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 101553901350691461298487312) (lf 13577312605488510992432)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 4362510377) (lf 14832853203) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 12080472116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575599) (lf 122609976598687) (lf 3277077)) (node (node (lf 11745435815) (lf 15301697636) (lf 11745435815) (lf 11745435815)) (lf 12101424440460528091144) (lf 66528037642281) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 7315529805) (lf 1958123)) (node (node (lf 112711552835717) (lf 15771762704) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607919) (lf 14430134419) (lf 974947)) (node (node (lf 2214797333) (lf 1335363) (lf 2214797333) (lf 2214797333)) (lf 16845889723) (lf 51132995575837) (lf 1139548160517701820)) (node (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 141300197630113) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 7449747535) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 15301640216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 990910679573217428) (lf 137454121795762)) (node (node (lf 1286173) (lf 16107044899) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 123709890863261) (lf 141303956119745)) (node (node (lf 319523) (lf 15033172040) (lf 319523) (lf 319523)) (lf 1613893) (lf 125909316706469) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 16175194287)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 93091568025196665124454420) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 8117414155484147122316) (lf 15771959336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084401006900703232156) (lf 53332690001951) (lf 3449251)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 47834058006599) (lf 130857454813350) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 132506252353741) (lf 13577312604388730732592)) (node (node (lf 117108525670533) (lf 117658348077086) (lf 117108525670533) (lf 117108525670533)) (lf 8120606761) (lf 16846119067) (lf 68726792364093)) (node (node (lf 35736342749213) (lf 138550545711156) (lf 35736342749213) (lf 35736342749213)) (lf 12819226783) (lf 1585320401457348688) (lf 3473689)) (node (node (lf 1384615) (lf 138553766936676) (lf 1384615) (lf 1384615)) (lf 12101532530700077006856) (lf 16712016101) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 483363) (lf 14027432133) (lf 68727060930661)) (node (node (lf 9961593105864873598982) (lf 10603446296) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030833321) (lf 51132995624981) (lf 1007699)) (node (node (lf 1269787) (lf 14227767331) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 1720442135784439870)) (node (node (lf 123705863954589) (lf 15301640259) (lf 123705863954589) (lf 123705863954589)) (lf 9445602264933595480224) (lf 13060772240729089523746) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 5302181903) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 16643981336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 1761367) (lf 8121131061)) (node (node (lf 33537050976269) (lf 16912449571) (lf 33537050976269) (lf 33537050976269)) (lf 139100906021045) (lf 139103053717661) (lf 1157563658807279808)) (node (node (lf 1368227) (lf 16107044936) (lf 1368227) (lf 1368227)) (lf 46734143692805) (lf 1062977070778040516) (lf 3277119))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 62128917192783) (lf 1974385)) (node (node (lf 46731190542357) (lf 15771861020) (lf 46731190542357) (lf 46731190542357)) (lf 103366241173652) (lf 136354476007636) (lf 140754200363224)) (node (node (lf 10551960982613844549658) (lf 105565196386356) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 4362592315) (lf 52232909938719) (lf 3383707)) (node (node (lf 125905692565637) (lf 136353804124246) (lf 125905692565637) (lf 125905692565637)) (lf 14430101703) (lf 1908841) (lf 3490121))) (node (node (node (lf 79174032212100) (lf 9663873040) (lf 79174032212100) (lf 79174032212100)) (lf 62125695688745) (lf 1008921229322190992) (lf 141303419363505)) (node (node (lf 954848892909928580) (lf 15771877406) (lf 954848892909928580) (lf 954848892909928580)) (lf 8120705049) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 53328528793625) (lf 116561118134336) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260897) (lf 1585320401323032608) (lf 3293467)) (node (node (lf 1384489) (lf 16644923512) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 16712016041) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 15906480325) (lf 68727060930605)) (node (node (lf 927837191354310790) (lf 12080021528) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607913) (lf 12544308438262509879316) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 15033172003) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977629) (lf 123709890977949) (lf 141304224751857)) (node (node (lf 106113677893777) (lf 1925315) (lf 106113677893777) (lf 106113677893777)) (lf 565315) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 10940022812) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1540295949585891398) (lf 7852564565)) (node (node (lf 121506840682645) (lf 11274838056) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472885) (lf 9298167940976811344028) (lf 3219847)) (node (node (lf 55528894308389) (lf 123159530176596) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3408193))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (lf 7449468943) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 10603487262) (lf 29139004465157) (lf 29139004465157)) (lf 1564851) (lf 8255152219) (lf 8389615675)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 4228243487) (lf 6375989279) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 15772418144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 40136939708425) (lf 66527500738633) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 1302675) (lf 11274616867) (lf 1302675) (lf 1302675)) (lf 4228358203) (lf 68725718605853) (lf 139105067180253)) (node (node (lf 18143888220177) (lf 12885778496) (lf 18143888220177) (lf 18143888220177)) (lf 106115691421873) (lf 123709890961617) (lf 3359007)) (node (node (lf 7046766601) (lf 138554572243056) (lf 7046766601) (lf 7046766601)) (lf 1794255) (lf 136905372803241) (lf 3359067))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 1044931881915957412) (lf 1679437) (lf 876643)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 14698586323) (lf 1007733)) (node (node (lf 1761439) (lf 12886237248) (lf 1761439) (lf 1761439)) (lf 12685107355) (lf 53332555702301) (lf 1153060609606910172)) (node (node (lf 53330676293661) (lf 1597512) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744801) (lf 141302345441489) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 82209907429036952849055752) (lf 14227767320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855234388183685070992) (lf 121510599237781) (lf 1859795)) (node (node (lf 837756402579759250) (lf 1925155) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 139103322218709) (lf 141304224555201)) (node (node (lf 1008911880453079196) (lf 16913031292) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1630403) (lf 107598678058756990325784612) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3375481) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 13893165199) (lf 7449731119)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 123709622509781) (lf 974935)) (node (node (lf 8117288054694580748428) (lf 123156577386536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971885) (lf 6510338139) (lf 3350935)) (node (node (lf 95119098552453) (lf 136353669906516) (lf 95119098552453) (lf 95119098552453)) (lf 954875284410613892) (lf 15235342503) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 132506252353743) (lf 111225344864161882050265136)) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (lf 4362510361) (lf 16846135515) (lf 16846119099)) (node (node (lf 1318945) (lf 15772057652) (lf 1318945) (lf 1318945)) (lf 12953575583) (lf 1008928926708908190) (lf 3375385)) (node (node (lf 96218610196615) (lf 15772450916) (lf 96218610196615) (lf 96218610196615)) (lf 99135754491495030974873608) (lf 62129453998121) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 6241755205) (lf 1925347)) (node (node (lf 918828891648401540) (lf 136349106503696) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 8043744303020015894674) (lf 974931)) (node (node (lf 1677893641) (lf 1597603) (lf 1677893641) (lf 1677893641)) (lf 16845856923) (lf 68725718556701) (lf 1153060608667254972)) (node (node (lf 53330676293649) (lf 14362894422) (lf 53330676293649) (lf 53330676293649)) (lf 869299194305052832) (lf 9445746397716005191840) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 5436465167) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 876568) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 972894631594852500) (lf 8389599349)) (node (node (lf 51129237069845) (lf 16107462768) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187741) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 417827) (lf 15301640264) (lf 417827) (lf 417827)) (lf 46734412161093) (lf 130307766132901) (lf 3309885))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 1712209) (lf 132507191861423)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 99517816152213) (lf 123159866687700) (lf 17181909224)) (node (node (lf 8117414157133615890572) (lf 131952670539816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401697964) (lf 6510338127) (lf 3482023)) (node (node (lf 125905424130181) (lf 14362173526) (lf 125905424130181) (lf 125905424130181)) (lf 47833655336967) (lf 127558517047462) (lf 3408201))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452239) (lf 123709085556881) (lf 141303419363565)) (node (node (lf 117110136348821) (lf 123155906297886) (lf 117110136348821) (lf 117110136348821)) (lf 8120606745) (lf 9224371956933029675162) (lf 14020088513050675347548)) (node (node (lf 53328528793629) (lf 12885450816) (lf 53328528793629) (lf 53328528793629)) (lf 864796144299262110) (lf 1585320401457348640) (lf 3490073)) (node (node (lf 11342766215) (lf 16107044971) (lf 11342766215) (lf 11342766215)) (lf 647245) (lf 15638241449) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 14832771277) (lf 62129722662989)) (node (node (lf 96217938927759) (lf 286744) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 51132995510293) (lf 1007667)) (node (node (lf 17044376608787) (lf 14228414548) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311931) (lf 105181121517887267174711324) (lf 1720442135247568958)) (node (node (lf 106113677910161) (lf 15302418532) (lf 106113677910161) (lf 106113677910161)) (lf 1153027620231053472) (lf 1876195) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 7449731087) (lf 139104127393965)) (node (node (lf 1204243) (lf 16912449560) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 12618104422856248672326) (lf 8389566565)) (node (node (lf 85837127663781805736280084) (lf 16912769148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 139103053652125) (lf 3162371)) (node (node (lf 1466531) (lf 16643981384) (lf 1466531) (lf 1466531)) (lf 55530236715013) (lf 1062977070778040484) (lf 3309887))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 3154436111) (lf 53331750395977) (lf 62129856946281)) (node (node (lf 29138736029701) (lf 131951865233436) (lf 29138736029701) (lf 29138736029701)) (lf 99517749035156) (lf 1794139) (lf 2056315)) (node (node (lf 86441664369572614550798350) (lf 12080144436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4362592303) (lf 6376087583) (lf 3211529)) (node (node (lf 125906229436549) (lf 138552827412566) (lf 125906229436549) (lf 125906229436549)) (lf 14430036103) (lf 66528037642341) (lf 3162443))) (node (node (node (lf 92368171745412) (lf 85771570872336) (lf 92368171745412) (lf 92368171745412)) (lf 62125695672361) (lf 1080978823360118928) (lf 132507057856721)) (node (node (lf 954862087519248530) (lf 131951999451166) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120508441) (lf 53332555816989) (lf 114852565098911132447113276)) (node (node (lf 35736342749201) (lf 117660629778496) (lf 35736342749201) (lf 35736342749201)) (lf 4362592289) (lf 141302345490653) (lf 3326235)) (node (node (lf 3288670245) (lf 16912449643) (lf 3288670245) (lf 3288670245)) (lf 1794253) (lf 136905372803301) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 13758931085) (lf 62129722466349)) (node (node (lf 44531361898505) (lf 12885426200) (lf 44531361898505) (lf 44531361898505)) (lf 132503030800529) (lf 12544308434414017740820) (lf 111830139851395718072385586)) (node (node (lf 87421711769747) (lf 15033720928) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 123705863938193) (lf 16107724912) (lf 123705863938193) (lf 123705863938193)) (lf 581699) (lf 59930430971973) (lf 3211569))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 3557187621) (lf 1540295950055694406) (lf 7852564533)) (node (node (lf 103914386137229) (lf 13087604776) (lf 103914386137229) (lf 103914386137229)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 15638225095) (lf 3506497))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 53331750363153) (lf 62129722695761)) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (lf 1466535) (lf 6241869851) (lf 1007707)) (node (node (lf 10671579279) (lf 117659824472116) (lf 10671579279) (lf 10671579279)) (lf 11732417495893935505438) (lf 123710025195735) (lf 3375377)) (node (node (lf 8412526040113556504708) (lf 131956428636256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729796874311) (lf 66527500738601) (lf 3293515))) (node (node (node (lf 9887797121271134814221) (lf 98965710602256) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62126769446929) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 14429708435) (lf 11275624488) (lf 14429708435) (lf 14429708435)) (lf 4094124083) (lf 53332555767885) (lf 139105067180221)) (node (node (lf 35736342732825) (lf 15772155968) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 141302345474265) (lf 3440927)) (node (node (lf 89464347790445215167578120) (lf 138555109113976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1925327) (lf 1117024664621449384) (lf 3391835))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 5436448837) (lf 1007723)) (node (node (lf 95118293049477) (lf 117657408552976) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 14295916691) (lf 958547)) (node (node (lf 1761415) (lf 548899) (lf 1761415) (lf 1761415)) (lf 16845873339) (lf 68725987057693) (lf 1153060609606910140)) (node (node (lf 35736342700049) (lf 14227767363) (lf 35736342700049) (lf 35736342700049)) (lf 106115557105825) (lf 141302345441441) (lf 3375401))) (node (node (node (lf 78582687194285503361908741) (lf 3342701) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925307) (lf 5436465223) (lf 139104396091621)) (node (node (lf 97316510998665) (lf 14362001432) (lf 97316510998665) (lf 97316510998665)) (lf 8855301943827497320592) (lf 121510330671253) (lf 1859763)) (node (node (lf 981871590655615122) (lf 1335403) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570745373) (lf 123709890928797) (lf 141303956250849)) (node (node (lf 1335331) (lf 14227767368) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 107598678076773038304034852) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 16040845519) (lf 13503521126143666798638)) (node (node (lf 1220629) (lf 10469572636) (lf 1220629) (lf 1220629)) (lf 3557072917) (lf 136903762043093) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 125355600674856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 53332690001999) (lf 3391749)) (node (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878448541828) (lf 16040648871) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 123709085573265) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 10603790366) (lf 117110136283283) (lf 117110136283283)) (lf 8120705077) (lf 14832853147) (lf 1135045110511911098)) (node (node (lf 18144022470681) (lf 131953475846196) (lf 18144022470681) (lf 18144022470681)) (lf 106115691307167) (lf 1843297) (lf 3408153)) (node (node (lf 11745435815) (lf 131956697071716) (lf 11745435815) (lf 11745435815)) (lf 12101532526851584983048) (lf 66527500509225) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 385059) (lf 7315497029) (lf 2056427)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 1744981) (lf 974899)) (node (node (lf 2214797321) (lf 589859) (lf 2214797321) (lf 2214797321)) (lf 9224227824150620029082) (lf 68725718491165) (lf 1720442135784570974)) (node (node (lf 88521357631633) (lf 15033172035) (lf 88521357631633) (lf 88521357631633)) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 6375989319) (lf 139104127590605)) (node (node (lf 7674638256168252850316) (lf 1925144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482931) (lf 990909030104334484) (lf 8121131109)) (node (node (lf 51131384569883) (lf 16643981347) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472891) (lf 139103053717709) (lf 1157563659344281824)) (node (node (lf 811043) (lf 876616) (lf 811043) (lf 811043)) (lf 55530505183301) (lf 128108474179749) (lf 3326269))) (node (node (node (lf 1171591) (lf 3506553) (lf 1171591) (lf 1171591)) (lf 4228259887) (lf 53331750412361) (lf 16040714415)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 103915996881045) (lf 136354006221012) (lf 17181909208)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 6510338079) (lf 3514795)) (node (node (lf 99517413499013) (lf 15772336214) (lf 99517413499013) (lf 99517413499013)) (lf 12027628456416746422278) (lf 130857454583974) (lf 3424585))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 117110136283269) (lf 125354929586206) (lf 117110136283269) (lf 117110136283269)) (lf 4362412057) (lf 1810525) (lf 14020088513050675347516)) (node (node (lf 18144022437905) (lf 13087801408) (lf 18144022437905) (lf 18144022437905)) (lf 1581121) (lf 12986944728738600452128) (lf 3522841)) (node (node (lf 1433767) (lf 16108052592) (lf 1433767) (lf 1433767)) (lf 12175328519692063703106) (lf 16712081641) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 15906513101) (lf 62129722662957)) (node (node (lf 113810124972175) (lf 1335320) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607917) (lf 12544308438262509879364) (lf 811091)) (node (node (lf 32437673631771) (lf 14362001443) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 123709890978005) (lf 1720439936224313406)) (node (node (lf 123705863954577) (lf 1925187) (lf 123705863954577) (lf 123705863954577)) (lf 1153027620096835744) (lf 1876069) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 100949364644900102929432590) (lf 9298240007368016167116)) (node (node (lf 10109185075051814354963) (lf 86871887822876) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1466515) (lf 1540282755446358086) (lf 8389566549)) (node (node (lf 85837127663781805736230924) (lf 98967321215016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138605) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 1859747) (lf 16912449608) (lf 1859747) (lf 1859747)) (lf 55531042086981) (lf 1044961022799544484) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 136349911810076) (lf 46730922074117) (lf 46730922074117)) (lf 846776247694688404) (lf 6376104027) (lf 1024123)) (node (node (lf 10551960982613844549646) (lf 13087703092) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 4362592287) (lf 6376054863) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 125359358771296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 963883583311200390) (lf 62129454227529) (lf 3195211))) (node (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 954862087049461892) (lf 136350046027806) (lf 954862087049461892) (lf 954862087049461892)) (lf 1405189058732654632) (lf 68725718605909) (lf 14020088509751603462204)) (node (node (lf 53328528793617) (lf 123158187999296) (lf 53328528793617) (lf 53328528793617)) (lf 4362575921) (lf 123710025212065) (lf 3391773)) (node (node (lf 3288670217) (lf 16913358972) (lf 3288670217) (lf 3288670217)) (lf 1925325) (lf 132506789388457) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 15906611405) (lf 68726792429645)) (node (node (lf 44533509398543) (lf 548888) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607889) (lf 102762974726246480931749908) (lf 2056419)) (node (node (lf 102815008792731) (lf 15301640227) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311917) (lf 121510733455517) (lf 141304224751809)) (node (node (lf 123708011454621) (lf 16643981379) (lf 123708011454621) (lf 123708011454621)) (lf 680003) (lf 59930162274341) (lf 3326257))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (lf 12684992677) (lf 14027448463) (lf 1957999)) (node (node (lf 1269907) (lf 98966515908636) (lf 1269907) (lf 1269907)) (lf 3557187605) (lf 14967054551) (lf 7852433461)) (node (node (lf 121506572181645) (lf 11274879016) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3252619)) (node (node (lf 55528894275589) (lf 14227955796) (lf 55528894275589) (lf 55528894275589)) (lf 117111747289221) (lf 15638225063) (lf 3522881))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (lf 12819243183) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 46732801122309) (lf 92369580261406) (lf 46732801122309) (lf 46732801122309)) (lf 1564839) (lf 104576584825608357357961242) (lf 1007675)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 12953575611) (lf 123710025162959) (lf 3522833)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 44535120437257) (lf 57731139051561) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 91880723694654925561987088) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 1761427) (lf 12080021539) (lf 1761427) (lf 1761427)) (lf 4094124059) (lf 68725987057749) (lf 141304224653501)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744829) (lf 123709890961569) (lf 3522847)) (node (lf 97318121824421) (lf 1794243) (lf 1925227) (lf 3440987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 6241787981) (lf 1941739)) (node (node (lf 112710479093893) (lf 123154966773776) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 14698602707) (lf 1007735)) (node (node (lf 117658348568710) (lf 1597475) (lf 117658348568710) (lf 117658348568710)) (lf 12819325083) (lf 68725718556749) (lf 1153060609606779068)) (node (node (lf 53328528744465) (lf 14228676692) (lf 53328528744465) (lf 53328528744465)) (lf 141300197728433) (lf 141302345375905) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 6376005711) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 15033171992) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 990910679573217476) (lf 1728691)) (node (node (lf 981886983952621714) (lf 1925283) (lf 981886983952621714) (lf 981886983952621714)) (lf 95507501207548606221221916) (lf 139103322218701) (lf 141303956250817)) (node (node (lf 303139) (lf 14362001480) (lf 303139) (lf 303139)) (lf 1859779) (lf 128108474425509) (lf 3211577))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 15906218125) (lf 16040714383) (lf 16175194319)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 33538661720085) (lf 136904298930391) (lf 1693419988264583272)) (node (node (lf 8117414157133615939724) (lf 11275165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 6510338135) (lf 3416479)) (node (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 1630279) (lf 130857454813382) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 132505178595473) (lf 13577312605488242360368)) (node (node (lf 99516339626117) (lf 116558836432926) (lf 99516339626117) (lf 99516339626117)) (lf 3557105689) (lf 14698569883) (lf 2072701)) (node (node (lf 18144022470673) (lf 136351522422836) (lf 18144022470673) (lf 18144022470673)) (lf 12819325087) (lf 53332690051153) (lf 3424537)) (node (node (lf 11342766215) (lf 136354743648356) (lf 11342766215) (lf 11342766215)) (lf 12101532530700077023240) (lf 16175145189) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 483375) (lf 7315628109) (lf 1941613)) (node (node (lf 9961593105863934074886) (lf 10469212184) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 51132995625029) (lf 1007715)) (node (node (lf 1261025489527668744) (lf 1335368) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 105180088500219139439820828) (lf 1720442135784570942)) (node (node (lf 106113677910173) (lf 15033983072) (lf 106113677910173) (lf 106113677910173)) (lf 1153027620231151776) (lf 1859683) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 7449731143) (lf 139104127590573)) (node (node (lf 7674638256168252850312) (lf 16107044888) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 990910679573102740) (lf 8121131093)) (node (node (lf 51131384602653) (lf 16644333688) (lf 51131384602653) (lf 51131384602653)) (lf 103916399665309) (lf 121510330736797) (lf 1157563659344150720)) (node (node (lf 1351843) (lf 1925192) (lf 1351843) (lf 1351843)) (lf 55531042054213) (lf 130307497435301) (lf 3211583))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (lf 3288719375) (lf 62127843434569) (lf 1080995317913600174)) (node (node (lf 29139004497941) (lf 10469859356) (lf 29139004497941) (lf 29139004497941)) (lf 103366241173668) (lf 136354476007638) (lf 16712007896)) (node (node (lf 10551960966121102983182) (lf 138549740404776) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 1564735) (lf 6376087639) (lf 3547567)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (lf 12027664488512300269574) (lf 130857051930790) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 1080987069898670284) (lf 132507192074417)) (node (node (lf 810733704834072708) (lf 10604077086) (lf 810733704834072708) (lf 810733704834072708)) (lf 8120705065) (lf 53332555817045) (lf 14020088513050675216444)) (node (node (lf 35736342749209) (lf 12885491776) (lf 35736342749209) (lf 35736342749209)) (lf 4362592317) (lf 1585320401457250336) (lf 3277083)) (node (node (lf 1368199) (lf 16643981419) (lf 1368199) (lf 1368199)) (lf 1695949) (lf 16175145129) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 14832738501) (lf 68727060930637)) (node (node (lf 113811198713999) (lf 11274616856) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 50029859676187) (lf 14362632278) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860061) (lf 139103322218715) (lf 14093861976347205419070)) (node (node (lf 123708011454623) (lf 1597547) (lf 123708011454623) (lf 123708011454623)) (lf 1597507) (lf 59930162520133) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 1220755) (lf 10469269532) (lf 1220755) (lf 1220755)) (lf 12550824083) (lf 1540295950055694418) (lf 8389566517)) (node (node (lf 103914654638235) (lf 105564391079976) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3375425))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 62128917192781) (lf 62129856913489)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 6241869907) (lf 8389615707)) (node (node (lf 10805829787) (lf 12080185396) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 6376054815) (lf 3293455)) (node (node (lf 8412490009117514285188) (lf 15033262176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535120453701) (lf 62129454227497) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 10939924496) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446953) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 954862087519248516) (lf 138549069316126) (lf 954862087519248516) (lf 954862087519248516)) (lf 1531963) (lf 51133398294557) (lf 141304224768221)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 141302345490593) (lf 3522845)) (node (node (lf 7046832169) (lf 136355548954736) (lf 7046832169) (lf 7046832169)) (lf 1695939) (lf 136904835899561) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14832738445) (lf 68726792429613)) (node (node (lf 26939175837705) (lf 1597464) (lf 26939175837705) (lf 26939175837705)) (lf 7084346957107568115856) (lf 12544308438262509764628) (lf 2056403)) (node (node (lf 120407194837147) (lf 15302156388) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311901) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 123708011454609) (lf 16644595832) (lf 123708011454609) (lf 123708011454609)) (lf 811075) (lf 107598678076773038304280644) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14966972615) (lf 7584211023)) (node (node (lf 1466515) (lf 105563585773596) (lf 1466515) (lf 1466515)) (lf 33538661834773) (lf 14564384967) (lf 991351)) (node (node (lf 121508719730829) (lf 116559507521576) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472861) (lf 1826911) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 15772319828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125907840311429) (lf 16040927399) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 83418980840616371454885892) (lf 98966650126366) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12752142502) (lf 14967087323) (lf 16980599003)) (node (node (lf 12819095695) (lf 125356405981236) (lf 12819095695) (lf 12819095695)) (lf 106115691405471) (lf 122610245099679) (lf 3522835)) (node (node (lf 1324083581831888902) (lf 138553498501216) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 12101532530700077023300) (lf 66528037642313) (lf 3359055))) (node (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (lf 91882494582086001678942224) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 1302663) (lf 12080930868) (lf 1302663) (lf 1302663)) (lf 12819341499) (lf 53332555767837) (lf 141304224522429)) (node (node (lf 35736342732817) (lf 136352327729216) (lf 35736342732817) (lf 35736342732817)) (lf 106115691323553) (lf 141302345474257) (lf 3227941)) (node (lf 128104984289445) (lf 1925339) (lf 893035) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f63b388491011 0x39c0e6834105ad 0x39c0e382d693ff 0x280e36a87109403) (w 0x502502c477096d 0x1252503c23d047e 0x1fa4504c6eb0d22 0x20743a4874b10b6)) (q (w 0xebc2ea85a51036 0x1a44388474b8c22 0xb444b34a0b8d16 0x216440c4a0d8d7a) (w 0x12ec34584b4941f 0x12ee20d808a896b 0x1fb2508c5490969 0x216442b4a1390ca))) (q (q (w 0x1bac50bc807142b 0x140450dc56b1433 0x1a942e44a1d8c3a 0x28865098762943f) (w 0x218a511c4770931 0x289e42a8a2590ca 0x1b0c2ab86ef0e22 0x28544184a298daa)) (q (w 0x25a4312895e9457 0x1c6c4ba4a2d92ca 0x1ca44c04a2f8e3a 0x23da518ca2f13be) (w 0x28ce4ef8981032e 0xd961af8365044d 0x210a3bac8590ee9 0x1f8a51ac86310ca)))) (q (q (q (w 0x25fa51bc7ed10ca 0x28e64ee88f5032e 0x201251dc8530fa9 0x28fe4318a3d90ca) (w 0x20ec34d4a418ade 0x214c3c8483b8ea2 0x291641b87f29487 0x1f92523c6950b45)) (q (w 0x292e4038a4990b2 0x24dc4bf85f712ed 0x28f651e87ec949b 0x1eec406c80f1019) (w 0x1c32527c3770ade 0x21243f34a518daa 0x294e348870c8fcf 0x1d344364a558966))) (q (q (w 0x1d1c40385708e9b 0x278c1134a578fca 0x29660d781c10392 0x89a52dc6e10619) (w 0xa641ca4a5d851a 0x2986210870894bf 0x1c2a531c865105d 0x200c3ed4a658c4a)) (q (w 0x299e10983ed0f2a 0x394534c2b105a1 0x29b6072801a94d7 0x2956218843314a9) (w 0x1c1a537c2990719 0x1a1424f4a718672 0x1d0c3cb4497892e 0x120425447978426))))) (q (q (q (q (w 0x29d61a2870694e7 0x12a253bc6e1044d 0xab41684a798a62 0x29f611a822694f7) (w 0x6a3cfc8590f3d 0x1fa253fc92f133e 0x126c540c81d106e 0x174c4544a838b46)) (q (w 0x7a42e64a85915e 0x2a261a282d0950f 0x18444544a8b81d6 0xb2434c849c951b) (w 0x127e52b849e8d33 0x22ca52bc80f0fd5 0x15dc3834a8f89fa 0x6bc0d882068aef))) (q (q (w 0x2a4e42488469523 0x1c4254aca491089 0x1a4c3884a978db6 0x2a6636f84ea8d27) (w 0x218a3cac7950425 0x7ac1044a6394c6 0x2a7611b82269537 0xe4a54aca950d8d)) (q (w 0x282c25b4a9f8532 0x236c471801a9543 0x2a261568a8891c7 0x29b2551c84910b5) (w 0x14143774a6d81da 0x2a9e2e086ce954b 0x1bb2554c6d50ddd 0x1a1c3774aab8daa)))) (q (q (q (w 0x2abe51386ec955b 0x1aa2558c8590f0d 0x151c25946e38dc6 0x2ad60bb88909567) (w 0x19141f68a3b104d 0x58c05788709477 0x2ae642487f0956f 0x21243e64abb90d2)) (q (w 0xf9c55fc809157b 0x2ada561c56f1583 0xf9c2b7805700ce 0x21c255bc7c9100a) (w 0xf9c1498ac580ce 0x1cea563c7c9156e 0x16c45464ac99082 0x9bc31c83a90cd2))) (q (q (w 0x20bc55b8ac707be 0x116432888ad0f92 0x12d2546c5e31166 0x2b1e3a88ab78fda) (w 0x2a362a383c7151a 0x16c42da82410c71 0x8ec120820a9597 0x7a444b4acd8c72)) (q (w 0xfbc44d871d151a 0xf5422184370d96 0x1542e188a10746 0x2a9c26288a50b82) (w 0x2b3e1a18226951b 0xe8c53682e11131 0xcc45674ad1912e 0x7b4569c2d1159f)))))) (q (q (q (q (q (w 0x2b441708899055a 0x1cc445680550362 0x225c2b2865106da 0x17043658a8d03d2) (w 0xf7c56387c8951b 0x2b1e4528547078e 0x15ac088816302c1 0xfb4278847d09ba)) (q (w 0x224441387390faa 0xd3c1aa83530c8a 0x20244348a030e1a 0x1b0c44e88ab0ffa) (w 0x1f5a088c6d50a8e 0x1ce61f680071592 0x1ff63a487f10969 0x2b1c564c4530222))) (q (q (w 0x2b1e4528547078e 0x2b4645985471591 0x2014088840b0ad1 0x1fb43f887510e92) (w 0x2b4456ac4b50a8e 0x22942a383c7158e 0xf1c56a4ac79166 0x15a2568c8b30a8e)) (q (w 0x151c40481110a02 0x2b56406856e8223 0x1d243e681f907c1 0x22841e38ad10222) (w 0x2b1c56488971166 0x110c21188a1078e 0x1541d183d5087e 0x7a445988a50a8e)))) (q (q (q (w 0x22bc39387191136 0x2a9c26286cb151a 0x28642b441118b82 0x1d1c42b86ee83f3) (w 0x2a3650b86ee9433 0x2b2a553c1cd05a5 0x21043eb4ac78782 0x2b4634785a09593)) (q (w 0x2aca56bc2ad05a5 0x21643e54ad98d86 0x132c3674adb8fca 0x17042b284b115bb) (w 0x1bc10541118222 0x47c28f84ea95bf 0x2b8e31685b295c3 0x2b962e084bf0d9d))) (q (q (w 0x2242088c111114a 0x7b41134ae78206 0xccc1a3822695d3 0x2bae51f87108667) (w 0x2bb61aa854d0ade 0x167a3a0c7430e81 0x206424a87438d2a 0xdda577c7470fca)) (q (w 0x38400d4af1863e 0xab4579c2d101ce 0xc6c18f8899111e 0xacc3544af5861e) (w 0x2be6509885495ef 0x29a23fac80f0fe9 0x3845444a6981c2 0xd3c369871095f7))))) (q (q (q (q (w 0x2bfe0738a8895fb 0x15ac37783711405 0x1d24402885510d2 0x12cc3f687f10ea2) (w 0x1ad436a84770d86 0x1b54375437189fa 0x2c0615686a88e93 0x1262581c6df0d51)) (q (w 0x2c1635e84ff01b6 0x15ba583c5c10d95 0x285c2b84b0988b2 0x6e42ee85a2942f) (w 0x2c361ae838e9617 0x2c3e4bb83af12dd 0x15c2588ca4b0ad5 0x2a342b54b1388b2))) (q (q (w 0x2c5651e856a951b 0x1db258bc80f0fa1 0xcec1b2476d8e9e 0x2c660c783950726) (w 0x24fa58dc45f0add 0x2c764ac82e703d2 0x22f258fc3af0929 0x1f9c42d4b2181a2)) (q (w 0x1cf439d80069647 0x126451b8ab28e77 0xe3239ec4770d86 0x18ea559c26104b6) (w 0x2c9633b867d082a 0x26c2593c30f0ddd 0x23a2594c9ab0c22 0x1b8a595c5470a9a)))) (q (q (q (w 0xebc4af46e3890e 0x1e5c4164b2d92ae 0x2cc620686ea965f 0x21ea599c2ad059d) (w 0xab44b14b3588b6 0x1e363a7878c966f 0x2ce617681e91269 0x7941134b3b85c6)) (q (w 0x18443938964967b 0x252a59fc95f12a2 0x24dc4a287270c22 0x11642f183e69683) (w 0x1e925a2c0691687 0xa5c058474f8e9e 0x2d1e0e78b328f4b 0x15c25a4c0fd0035))) (q (q (w 0xb8c49a4b4b957e 0x1e4e3c98212969b 0x2d3e3758b230931 0x167a5a8c1e91279) (w 0x17744f24b538d1e 0x1f5e3eb83ec96ab 0x29ea5abc329044d 0x6dc16b4b59866e)) (q (w 0x89a5aec5a316b7 0x22fc1a0c341065e 0x1a443774b5f92f6 0x1d1c3f28857092a) (w 0x2d8641b88348e8f 0x47c2754b639016 0x2d9e50787ca96cb 0xb425b4c2ed12dd))))))) (q (q (q (q (q (q (w 0x8f41684b6b806a 0x2dbe38c86ca96db 0x1f3a5b8c71d0d95 0x2dd63b48b73906e) (w 0x16ca590c0d71641 0x5f445f4b778c5e 0x29243b24b798312 0x1cd4399800696f7)) (q (w 0x1cd6176894e8e67 0xe2a5bec7270d95 0xd045794b7f86c6 0x13fc2b54af3855a) (w 0x2e0e0be856a9703 0x12621b8c54706e1 0x7b45794b8596f6 0x64c1c54b878362))) (q (q (w 0x17042b28adc9713 0x2542572cae5091a 0x25ec45f82e7170e 0x22ea5c5c1e9126e) (w 0xbb44a48935170e 0x2e2e0f48b8b05c6 0x25cc5c6c2ed1281 0x2e46159830c971f)) (q (w 0x2e4e2a38b1515b1 0x95c3228351165d 0x2ada597c70d0e22 0xbb449f4ab78a8e) (w 0x1c744b881e9172b 0x2e5e0888ae5160e 0x25425a6c2ed1699 0x2cec38e893705ce)))) (q (q (q (w 0x2cee0f48111160e 0x12a420b851b0801 0xf5426284810956 0xab45694b998746) (w 0x29b40f68ad38362 0x2cec1d181b100aa 0xbb44bd4b9b972e 0x1c740888b9b173b)) (q (w 0x219455b4b9b960e 0x151c5cfc56f100a 0x11641e88b8f1743 0x252c0c4893d1732) (w 0x29b41e389371292 0x7a41d181b100aa 0x1c645cb8b3b1736 0x2c1e0888b070e3a))) (q (q (w 0xc1435484751725 0x8f40be8505044e 0x2e1c56b82d11176 0x6c41e383a3055a) (w 0x2cee4a485c300aa 0x2cea5c7c8050ad5 0x1b3c262894103da 0x15453681110b82)) (q (w 0x7a44a783a30362 0xf042da4b3b960e 0x2e5e26286ce9727 0x25ca5ccc0390035) (w 0x17744bb4b9b85da 0x2da403481fb05da 0x2e6c55b87510f0a 0x74c31d867904de))))) (q (q (q (q (w 0x1aa439884850036 0x10dc1138329060a 0x13141ea83ef07f6 0x1b3c16881b7047a) (w 0x7b41568ad70d96 0xf1c1d18a6d1676 0x1540ee81b10aca 0x4442e185c50b82)) (q (w 0x14145c745c5960e 0x2adc463875102fa 0x1541e383a3170e 0x27142a389bf0222) (w 0x1e165728b070b8a 0x170436784bf136d 0x17163c28ae50b8a 0x1e160888ae5163a))) (q (q (w 0x52a55bc11b0289 0x3a4113833b010a 0x3e40b0801b023a 0x1f245a288dd1176) (w 0xb7425a87ed0ea2 0x1540d883c70746 0x2b961e084ae8ea3 0x1aa258ec5471281)) (q (w 0x2e3e2428b3b856a 0xea42ea8acb12bd 0x21943e483e107ce 0x12d45d087ed021a) (w 0x11642a383ef07f6 0x2ce44a8872712ca 0x17041e3895b12ae 0x171458381110b86)))) (q (q (q (w 0x13b43a843e187a2 0x15a40b1817102fa 0x7b44a584590ade 0x1fb4432880503d2) (w 0x15941e38731096a 0x10fe221843f07f6 0x25022e1c1e9126d 0x2d441e88b1d087e)) (q (w 0xb8c2e1872703d2 0x2c1c08883e105ce 0x4462e086cb0f0a 0x4441d18b9707a9) (w 0x44602a85c10f0a 0x22ea1f0c6d50de1 0x13fc39e443f89fe 0x2a322e2c0db0d7a))) (q (q (w 0x1cf635b832302d6 0x1bb23a8c6110dd5 0xdda3c2c6190642 0x1fbc25c4b0784f6) (w 0x2d4642f87509673 0xb445abc33516ad 0xd325d0c1ed1737 0xca45744ba3847a)) (q (w 0x3042454ba5866a 0x1b5428281f8974f 0x231c2a384590c22 0x26dc4d289bb1382) (w 0x1c3453186609753 0x16ca5d5c64104e2 0x12525d6c5b50832 0x2ebe1d786f51646)))))) (q (q (q (q (q (w 0x1c425d8c4810955 0x1bba5d9c55706aa 0x142c5118bb59646 0x2ede35b832301b6) (w 0x6a131c2630131 0x2ccc16880b7006a 0x7b41568b571773 0x2eee02a83a30362)) (q (w 0x75a5dec3d10995 0xb3c1ca80e7046a 0x2efe0ce833705a2 0xa1c1498301044d) (w 0xc061c9838f05be 0x73c5e0cbbf01e1 0xb445998035016e 0x2f0e1568b57044e))) (q (q (w 0x182c4cc8ba70d51 0x41a5d3c60d07fe 0x2f0c5e2c0170026 0x1b3426384c9174e) (w 0x1ca41b1835d06c2 0xa1c5ab4bc7855a 0x288a5e4c393071e 0x2f360688bcb8a16)) (q (w 0x1b325e7c0b701e1 0x8d41674bd1898e 0x2f4e11d87050d42 0xf9a510ca21021d) (w 0x2ed424c4bd588ba 0x1b545ecc50b17af 0x27ec5eec6b517b7 0x2354068830f0672)))) (q (q (q (w 0x142c24c4bdf866e 0x43c03489b297c3 0x2f8e3f688650ec6 0x2f9608a811714cd) (w 0x1c345f3ca630ccd 0x2dee5bd810e97d3 0x29fc5f5c1cd1665 0x89c5ab810501fa)) (q (w 0xd7449789f106c2 0x28125f6c2ad05be 0x290c3c04bef97c6 0x45412c81df0426) (w 0x5540a8871703f6 0x1a443bd88690f16 0x1dac25b8849101e 0x5940878be30ece))) (q (q (w 0x155c361892d13de 0x222c0b68bee822b 0x67407580a71386 0x1a42ee811511aa) (w 0x26cc01d8047009a 0x31405b89e7020e 0x8d411f82d1039e 0x1b0c2ab8b33036e)) (q (w 0x89c1148bed13a2 0xd741b088f516ae 0xab416f834f06c6 0x27c4497897f12ce) (w 0xab45e382de822b 0x29c43d887d0e2f 0x1b323c0c16302da 0x290e394878b8992))))) (q (q (q (q (w 0xab45f6c95101ea 0x1dac3a68a0297df 0x1a4517810f1302 0x1594264896f0d9a) (w 0x1a44b7474d8d86 0x1d8c5f9c10f17e3 0x25c450287ed10ca 0x155c36187810e9a)) (q (w 0x2f1c0268047018a 0x245f68bef05be 0x53425880b7020e 0x1c94365478183e2) (w 0x8641504bf58bda 0xdaa5fbc25d06d6 0x172a5fcc2150432 0x1d325fdc5e90b26))) (q (q (w 0x4ec45f80f102ca 0x1e045fc81d71666 0x2fb45e38bf517ee 0x4c0048bef05be) (w 0x7c406280b7020e 0x4ee2ab814d0962 0x89a3a6cad712a1 0xc041ae878186c2)) (q (w 0x1174590887b033a 0x1f243f183e90936 0x1ae403487ed10ca 0x255c23b8a05165a) (w 0x258c4af896512b2 0x1b2c26485d115ae 0x2fd43a687290d9a 0x240834bed85ce)))) (q (q (q (w 0x8f453d4bfd8016 0x2ff45e281d903ae 0xcec040814a83b3 0x2c84276887b033a) (w 0xfa424d849508ba 0x1fb443287c90fc6 0x281459686b900d2 0x13244ac895708ee)) (q (w 0x1ca44af86cd0bae 0x2fd43a68ad712ca 0x7c425881d905ce 0x4ec5f6c1d917da) (w 0x2f145fd82e703e2 0x155c36184b1029a 0x2dc5f782de8277 0x4ec1a78bed17fa))) (q (q (w 0xb9c0f886c30aae 0x12c40a68bc517f6 0x237c38b88e08277 0x97c11b82a297db) (w 0x65c1808393071e 0x173c4b189510e52 0xb7c0d986a5055a 0xc065fa82e703e2)) (q (w 0x2b6e24d8adb07d1 0x142c30886d5169d 0x25c44c084770d72 0x2ccc0628a6d0686) (w 0x89c0e688bf154e 0x25dc4be801b15e6 0x25b4481895112f6 0x3fc16c836706d2)))))))) (q (q (q (q (q (q (q (w 0x2fd4180836301f2 0xb9c09d8bed17f6 0x2dec24d413b83e2 0x2f420e6c16501a2) (w 0x1c5c4ad43018e52 0x206a553c72917a2 0x16943768af39546 0xb440db830f17db)) (q (w 0x2fbe35989510e9a 0x2ccc5ffc2ff0699 0x25c2600c03501ce 0xe45d8cb0f1762) (w 0x1844600874d17de 0x260400d8bf90daa 0x28bc082810301fa 0x175c2638bd105be))) (q (q (w 0x25dc4be8973055a 0x2a9c4b6890312a2 0x7c4173856517ea 0x300e2ae84c0954f) (w 0x4545fd813b154d 0x256a08ac2f305ce 0x43a602c9510602 0x59406888370ed2)) (q (w 0xcdc0fd88c90f12 0x2dc56b82d1036e 0x2d5a603c8e9020e 0x65c1c9838f04b6) (w 0x77402882dd180e 0x17444e682ad0362 0x1a426489b70d96 0x1ca45e886cd134e)))) (q (q (q (w 0x2dae5b58b32980f 0x1d945f94c09855a 0x142c377885710b2 0x25c445f86b502ca) (w 0x25b40628a6d01ce 0x2fc40fd4bf38daa 0x1bb442b88590f0e 0x74c4bb86b30c22)) (q (w 0xc3c5f9874d036e 0x3f400d88e11812 0x25f436a80510206 0x28bc39285d11302) (w 0x25cc2638bd10d9e 0x15946028c0712da 0x4540d881dd05ce 0x27c40d88ba097e3))) (q (q (w 0x2e945994bf3855a 0x2fcc4f881b1006a 0x291c24d4bf392ce 0x29fa605c6b9075e) (w 0x2fcc0288c0d81fa 0x303e34786ea97e7 0x2fc44bf8bf313a1 0x2fc608a82f305ce)) (q (w 0x1fc442488691405 0x142c5a74bf3940a 0x41c05b82d09823 0x3e45b58a7e9827) (w 0x305602882ad1826 0x2f6a60bc5571471 0x30525edc6b501a2 0x25fc258847717be))))) (q (q (q (q (w 0x270c5368ba097bf 0x27c40d8805117be 0x267e156897f133e 0x28de5028a370931) (w 0xbcc173899f12cd 0x22024cfcbf1022a 0x2f325d0c06900c6 0x2ec2454bcd8d6a)) (q (w 0x18341ff89990d52 0xab45998ad716ae 0xce44fa8b56982b 0x30245e782d09833) (w 0x13245e68c191837 0x1ca41568bbf0d9a 0x126c06282d0979b 0x234435c83af16ae))) (q (q (w 0x20dc3f48bcd119a 0x77403481fb0f12 0xab42f48bbf0ba2 0x7c42de8c15036e) (w 0x1b3426481ed0d96 0x11dc0d884b10e52 0x2f365ab8c1a8f13 0x17a45df8789135e)) (q (w 0x7b436581f1055a 0x6c439486cd0992 0x1e244df8bcc8f13 0x7c40f685e9177e) (w 0x132436582ad0362 0x30423c4c7290d9a 0x1ae423b8bbf9642 0x25944af89590c22)))) (q (q (q (w 0x1b345fa85e90992 0x22f44b486d50d96 0xd74113833b067a 0x22f25e6c9630e52) (w 0x11dc0e682270676 0x1a41d783050d72 0x255c354895f12b2 0x1b342de85e90992)) (q (w 0x258c39481b10d96 0xcac19d82269823 0x41c0608c10982b 0x2efa608c4b1029a) (w 0x256430884750d72 0x13244b286a912be 0x1b345fa85bd0bd2 0xcb44b486d50d96))) (q (q (w 0xe4c11b8227060a 0x1ca460888df032e 0x258c60a88bd179a 0x7bc16d87890362) (w 0x1db408745bd85ce 0x16f60f685bc977f 0xfa4149845d10f5 0x21940ce87c9072a)) (q (w 0x28140e687ed117a 0x1a41d786b908ee 0x25944ab895f12b2 0x2fd42e885e90992) (w 0x1b0c2ab86cb0d9a 0xd8c1ae88df044e 0x732608c9630e52 0x25641d786b908ee)))))) (q (q (q (q (q (w 0x17a4264895712be 0x43a0e6c6cb0d9a 0x18c0e64b85970a 0x67c45e88df10f6) (w 0x30441c7819d032e 0x1ca43c485bd1566 0x126a031c1b105ce 0x25dc58781cd8d72)) (q (w 0x7bc05b801a8b7b 0x30244b681b11567 0xb9c4a882ad05a2 0x4545f8899f00c6) (w 0xcc41a18ae89837 0x2f5a574c97b0362 0x7bc5c5850b01a2 0x2ba44c086b50daa))) (q (q (w 0xb9c031895112da 0x2602574c477061e 0x7bc5c58bdd159e 0x25ec4b681b103da) (w 0x2ac442b4bd7861e 0x18440db86ed03f6 0x25dc034874d0d66 0x7bc2f4896f14da)) (q (w 0x25c44b681b103ba 0xb9c4a886cf0ba2 0x1c944c0897d0daa 0x25c426486cd145e) (w 0x18c60d830f15d2 0x4542b28bf1133e 0xabc0eb82ce80c7 0x6741ca41158432)))) (q (q (q (w 0x1c5c3c48c06933f 0x2dd4087478983e2 0x291425c4ab187ce 0x29b416847cf8f9e) (w 0xd840298b571786 0xab41d182df06ba 0x24bc4f881f11776 0x27c45dd4a458f12)) (q (w 0x2dc01a8a7e96eb 0x2eee15682d11666 0x2eea5f8c4410c9d 0x29145ba82df06fa) (w 0xab4029878905e6 0x291611f814a8f13 0x18a5bac50b1551 0x1f3c1f247898f12))) (q (q (w 0x25641d7847707cb 0x17442f484c912be 0xf1c60286cb0d9a 0x1e244b3872900c6) (w 0x1f3e03482f305ce 0xd8447f8bcd1821 0x301e26386d0979b 0x30144ab86c30f9d)) (q (w 0xbcc173878912ce 0x11dc58783e48f13 0x8f41b4822687cb 0x1d3416881d905fe) (w 0x240c1f2897114da 0x254415682df12f6 0x164c2e443e58962 0x11041f285e90f9f))))) (q (q (q (q (w 0xf1c03485e307aa 0x25fc17380530746 0x1b0c25881f105e6 0x25fc4b78bf512fa) (w 0x131c36743e585e6 0x2a9c4b98c118bd2 0xf96179897f07ca 0x25cc4b88ae91771)) (q (w 0x170436784c70992 0x14c48183a307ca 0x25fc1738951055a 0x18e031878905e6) (w 0x199a3c4c8491065 0x142c34c4833905e 0x305234cc0db0646 0x2a9e1c9839506c2))) (q (q (w 0xa241138c151619 0x1bca574caa7052a 0x206a586c49d1646 0x2a042cf481b9092) (w 0x306e30787049773 0x28a25f4c6d517d1 0x1bb260ec3230a16 0xf1c2e74c1f8c22)) (q (w 0xf8c0ee8c218c7a 0x19c22e81fb0cc6 0xf8e0628bdc83bb 0x198e1d7861117d9) (w 0x2fb64e9855711ed 0x308e1138293154d 0x30962d28af30de5 0x1a663f487a10d31)))) (q (q (q (w 0x21a442487f1096d 0x309e34787108f43 0x2072614c7290d99 0x17a43674c2b906e) (w 0xb4417f8ba2985b 0x1e243e64ba385a6 0x19c22e83e90cd2 0xc3c0628b5a8f9b)) (q (w 0x1bb424d85a5185f 0x21743f488191863 0x20d4418883710b2 0x215c61848358d72) (w 0x30c635c87e51032 0x2d5c1b2825b0725 0xa4c1b24c33866a 0x9b261ac38f072a))) (q (q (w 0xd941438c378126 0x30d419a8b571866 0x30e62ab84b69867 0x21643f78c331122) (w 0x20d4330863d1862 0x22b444a86d50d86 0x21c40cf861108ee 0x20d630883af0f9a)) (q (w 0x1c1c618c6a105a1 0x125424d84ed018a 0x1a8460d85a49877 0x306e16b82d1036e) (w 0x15f431b823b0729 0x30f63828707083a 0x8d4385857d0729 0xd42d281d70c1e))))))) (q (q (q (q (q (q (w 0x30f435082cf036e 0x1fac407881f1836 0x20d445983391876 0x11dc45483af0d72) (w 0x17442f488af1146 0x2fd426488a1114a 0x7c43668bd10d96 0x20d639488ad112a)) (q (w 0x224443385570e21 0x1f941a7836310b2 0x13b42be8495071e 0x1f9636186b908ee) (w 0x223c1c783611845 0x126c43880db033e 0x1f2c41887e903ba 0x207442c88370f0e))) (q (q (w 0x1c2c30785a51032 0x1a7436986e10fca 0x22bc4568895187a 0x6e435c83af08ee) (w 0xc1c11347e59152 0x5141c7825d0472 0x3140ce8aa70296 0x125424d888f09da)) (q (w 0x207441b87e90d32 0x1f9445986110b4a 0x22a41d786b90372 0x17a445788a308ee) (w 0x132445088a50ba2 0x1b345e886cb17ea 0x226439488ad112a 0xa5411347e5906a)))) (q (q (q (w 0xe3c1ca835d06c2 0x30f63d182c89847 0x1fac585880f0d2e 0x36c41b8495103a) (w 0x6e41d786990a16 0x20760f682de8d33 0xb7c43886a503b9 0xa1c3c387cb1062)) (q (w 0x305442c837903da 0x223c40c819d154e 0x225430886990b4a 0x6e435c830f115a) (w 0x203c61e41dd875e 0x126c16f87eb054e 0x89c06d836103da 0xcf419f832d111e))) (q (q (w 0x6e41d781dd1166 0x228c23b88a90d72 0x228445285d10bd2 0x1b345e886cb0992) (w 0x1f941878bf5115e 0x226c39488351132 0x7760318895115a 0x1b1c3778aa3108d)) (q (w 0x1e1e35586d50d33 0x1f961b082ad1039 0x206645687eb96ae 0x22c41748899112a) (w 0x20de5098842906b 0x1afc551c50b0f0d 0x1e1e35f87869617 0x12a425780c11731))))) (q (q (q (q (w 0x2a8e55188a29733 0x12da51aca350d8d 0x20de23b86c7106e 0x226261ec3611039) (w 0x89a61fc2e90fca 0x148c5e14c4186ba 0x2f0e45987230e16 0x310e35f8a351405)) (q (w 0x1ab42ed8c458aae 0x9044548bc3188f 0x89c4528b33039e 0xd8c1ae81051122) (w 0x22540f882df069e 0xba444c82ad115a 0xab416f4bc3987e 0x304e2588c129893))) (q (q (w 0x215c42c88450d8d 0x3f45f5801a9897 0xd741138c13114a 0x22545e18c4906c6) (w 0x226415688ad113e 0x168a5e1cc3f05d2 0xac16b4beb8752 0xd45594c138052)) (q (w 0x20d45e18b3305a2 0x22c41748899055a 0x18c44a889f1136 0x2a54511483583ba) (w 0x2f0e31287049447 0x29f261fc70513e9 0x12c2e54a7d84ba 0xb5c1578a7c989b)))) (q (q (q (w 0x1b1a627c39505a2 0x1f463e8880f109a 0x20de35786c1106d 0x28ae3758a2b0cd1) (w 0x2aba628c02d0b69 0x2d6c2d24c53861e 0x315e35282ce98ab 0xb4a62cc45d07d1)) (q (w 0x1d040034c5b8d4a 0x4d403b8be48e83 0x28aa03bc1670266 0x8ec2db4c5d8daa) (w 0x31861a7838e98bf 0x2792631c28916ad 0x2d5a632c5e10bb6 0x319e1ca839306c2))) (q (q (w 0x2eca634c55711cd 0xd545144c6b8d86 0x31b628586ee9453 0x542637c1d305a5) (w 0x126c24a812b8256 0x219442487e30ef6 0xebc25b87ed0fe2 0xb7a3f6c6b908ee)) (q (w 0x2a545f04c7184ca 0x25ba639c6af08ee 0x2db41694c758bca 0x1e263c4884696db) (w 0x31ca423c30f16b5 0x1e846354b5b8d82 0xc143544c738aae 0x142c35a8a2898ef)))))) (q (q (q (q (q (w 0xc7c5ee4c79863e 0x1ef63df87bc98f7 0xb7a63ec86f06ee 0x32060f68c7f869e) (w 0x1fb2641c45d0cd1 0x1b546394c8582d2 0x8d41504c878d86 0x322e120870a9913)) (q (w 0x2dc07882270a46 0x6741ae8361006a 0x319c1c682d1059e 0x323615687230672) (w 0xb7c0288a6d1545 0xcdc5ab888f06c2 0x1afc156889f061e 0x2a8e4568c8d1166))) (q (q (w 0x89c0e78c471151 0x22941a7835d06c2 0x3fc08282df1122 0xb3c01a801b00a2) (w 0x22cc156889f1546 0x2a8e05b88ad191a 0x22ba622c6ab1889 0x2d22623c87104f2)) (q (w 0x206453d4b49820a 0x20641378aa29033 0x20d40fb82f31136 0x2e2c0688bd69033) (w 0x1122551c96d08ee 0x17042df81d9012a 0x15cc2bf84010bd2 0x25c45cc85210a2a)))) (q (q (q (w 0x25ec4b680511546 0xae43a686cd0d9e 0x7622b9c4b11136 0xbfc1138369185a) (w 0x25ec258857305be 0xab45b682b90e9a 0x18445d88bee8ae7 0x6c637803912ee)) (q (w 0x15cc4b9810501fa 0x25b415682b90e9a 0x260436a872512fa 0x25c22b9c6cd0e36) (w 0x25b40288aa314da 0xf961f2813a8b7f 0x21f42b9889b0b7e 0x1b34392897d04f2))) (q (q (w 0x20d40fb881912fe 0x1d9408745bf83e2 0x594377885710b2 0x39c35a88bf0a16) (w 0x29b400d88e112e2 0x16fc4b981050206 0xc3c2b980c5016e 0x226c0fb81f503e2)) (q (w 0x1c6c4c086d512da 0x1c944be827910fa 0x20d440c897f0d9a 0x14c09d89728ae7) (w 0x2dc00d8051020a 0xab42b98c0905a2 0x20644bf896d1136 0x34423b8bd68ae7))))) (q (q (q (q (w 0x16fe1f28345117e 0x2f6c5af81ed07c9 0x11dc44d85bf1302 0x131c4b984c912e2) (w 0xc3c40c897f0ae6 0x144029813a87cb 0x302416880b70036 0x15cc263897307ca)) (q (w 0x206444d896d12fe 0x30f45ab413b855a 0x15ce15683e593e2 0x4ec1568c2907c9) (w 0x2e9c5d243e59032 0x15cc38b84c70992 0xab440c81f107ca 0x2f7c16f43e58276))) (q (q (w 0x155c5f94573855a 0x15cc1a7836311ea 0x2f922b9c6c31162 0x5442d0824f0c3a) (w 0x1a543bd881f02aa 0x12dc424880f0792 0x2f8c3b3876b096a 0x279c35989b3021e)) (q (w 0x155c1138229039e 0x5941a7835d06c2 0x3fc46a82df11ea 0x2eec06280eb00a2) (w 0x15cc4e182d1059e 0x27bc45882ad0d86 0x32344fd892d133a 0x2eea2b9c26f13e2)))) (q (q (q (w 0x15ce2b989d1020a 0x15cc3948bc70719 0x7d413781f107ca 0x206441a81f703e6) (w 0x11dc5ed413b8276 0x65c1b2839283ef 0x9dc5fa88ae87cb 0x4ec17682ef1162)) (q (w 0x223c64288a88ae7 0x321c45983450bd2 0x11dc36183550aae 0x14416f45bf9122) (w 0x22842df86ca8e9b 0x22c436684c91146 0x16fe09d82ed05de 0x20723b3c5e91151))) (q (q (w 0x22b4567876b86d2 0x1ad4331477b855a 0x174436a87670cc7 0xc3c365877b1166) (w 0x223c1f18b6c8ecf 0x2b3c1a082271166 0xab445682ff06d2 0xf8c447480f861e)) (q (w 0x22cc0db8b8715ae 0xb7c07f877b0ece 0x227c18785bf101e 0x2fd44578477115a) (w 0x1b3445084c91146 0xbb417788b1055a 0x2acc16f43e38276 0xdb42f481d717f2))))))))) (q (q (q (q (q (q (q (q (w 0x2ccc60486cb113e 0xf8c0f882ad05a2 0x4ec17782ed1162 0x3e407f801a8b7f) (w 0xf8c60485bf0ecf 0xf8e09d82ed113e 0x2b5c0ec85ad095d 0x132407585250d9e)) (q (w 0x5a44478a051146 0x1b0c258830f06ee 0x16fe448855706aa 0x2bc23bdc4770f41) (w 0x228c075888f02d2 0x1fc42df82d10ef6 0x21a443288490f6e 0xd542ab8bb310c6))) (q (q (w 0x1b0c15681f11122 0x198c45445bf8daa 0x31456b8c6f036e 0x1d9c5c3888f17ba) (w 0x11dc40782df01fe 0x1b5415688ad113e 0x216459c477b861e 0x3094515885707ae)) (q (w 0x1acc30884751552 0x2e6445484ab09da 0x29b456b8c6f0072 0xab444f80ff0ece) (w 0x2b5a1ebc6d50d86 0xf5c53687f1836e 0x228c264889f01fe 0x1d9a1ebc30f0ef6)))) (q (q (q (w 0x178c2df83d71812 0x1c9445988af1142 0x22c444f83e30e36 0x15cc09d82ed05de) (w 0x223c0b4837687af 0x2b5c42c80e70f72 0x198c37681b710ae 0x2b5a0b4c6110d6a)) (q (w 0x120453684ab0072 0x30b445481691146 0xc3c08280fd0036 0x1b5436785d1113e) (w 0x2d220b4c89106aa 0x131c44f81691812 0x1c94457871b1166 0x2294450810317a2))) (q (q (w 0xbb4458857307ae 0x2f2a09dc13b05de 0x1c5c49741698d56 0x7c4481889505e6) (w 0x22521ebc13b0362 0x4ee09d83d705da 0x89a1ebc5230951 0x310a1f1c33d065a)) (q (w 0x36c5f045738d56 0x164c2e345bf8d7a 0x1d9e23b8a368e2f 0x2eca3bdc6b71839) (w 0x1b0c1aa86d518fa 0x206636a8662901f 0x280a3bec7bf0ef9 0xbcc4b34835955e))))) (q (q (q (q (w 0xb9c45848499132 0x2126424885785d2 0x21ec13c8bf512c9 0xbb44a88063033e) (w 0x2f341c948638276 0x2544394806304de 0x4ec424889905da 0x4ec424889910c6)) (q (w 0x212444c82ed180a 0x2fd442440638276 0x7740cf8c470276 0x4ec42482e11136) (w 0x22ca431c06305ce 0x223c44883e30ef6 0x2a9c1a7836306c2 0x22b44318393072a))) (q (q (w 0x1e2c45181dd04de 0x2124170889b0e52 0x77603182e70276 0x1ca40ee8bd11149) (w 0x18c17082e71136 0x2252031c13b1092 0x4ec03188ff05ce 0x4ee36a8bb280c7)) (q (w 0x7761f68ac90f85 0x318c611477b8772 0xa541ca47c398ce 0x1a742db4863866a) (w 0x1a843038704946f 0xce41c782d1189e 0x26d41d789e894db 0x2abe2ab8a029547)))) (q (q (q (w 0x2ace018823f03ad 0x98a25dc0330975 0x6bc559404f809e 0x1b9630686e484c7) (w 0x122a1eac3a307a9 0xe841e1448b874a 0xf161d083c48787 0x18d2327c6090c9d)) (q (w 0x181c31b46358c0e 0x18e630386388c6f 0x75a31dc6070c75 0x6bc0ea41d7835e) (w 0x76e0d781da83ab 0x2fc253ec1af14f9 0x17fc3114ab38c12 0x18862ff86208c47))) (q (q (w 0xee20d4c1a903bd 0xe6c1e741df8732 0xf361cd83cc8773 0xeda0dfc1a7037d) (w 0x180432243b78732 0x16463018590879f 0x2832322c90316bd 0x1afc3884a0d8d5e)) (q (w 0x2bc635a8be09593 0x2f4a09dc6c30275 0x1b0c5574b398686 0x2b363038acc955f) (w 0x30d208ac2230229 0x175440c4b498326 0x28763598a1c9033 0x29523a5c6b30e95)))))) (q (q (q (q (q (w 0x141439e4a558aaa 0x2d3e35a8b4e8e7b 0x198a3e6c2790f99 0x64c61946638baa) (w 0x2bd644f8af496bf 0x1a39bc737000d 0x1d1401240078e7e 0x2d63af80b4804b)) (q (w 0x84a39fc78f0425 0x1f4c1f642138f22 0x1d7e3ea83ec8e8b 0xfb23c7c7d907d9) (w 0x1f741f647918fb6 0x10d63ef843487db 0x13723e9c7f909b9 0x20542c844dd8ff6))) (q (q (w 0x164640985908fab 0x1a6a3ecc83d0d35 0x21943bc469b907e 0x10d643284348ef3) (w 0x923e9c8650fa5 0x216426e402590b2 0x1f6642c87d889bb 0x1d723bbc7bf0eed)) (q (w 0x1efc05a475d8f7e 0x1cfe428873e816b 0x1cda3a2c8510e89 0x214c109473790a6) (w 0x1d7e429875e8427 0x1f123bfc8410efd 0x20a400347bf9082 0x1e3e414878e800f)))) (q (q (q (w 0x1dc23abc8030ead 0x200c3c847719006 0x1d663da87588f23 0x1eb23b9c7b50ee5) (w 0x1ed43ce47ad8f6a 0x1ed64cc801a8f3b 0x6a1fbc3f70035 0xe8400d43a5874a)) (q (w 0x1f16483801a8743 0x6a3edc9970035 0xe8c00d4397872e 0xe9e1d3801a8747) (w 0x6a1f8c3f10035 0x24ec00d43fd87fa 0x1f7e4c9801a8fbb 0x6a3fcc9830035))) (q (q (w 0x25b400d47fb930e 0x204e4d1801a9007 0x6a40ac99b0035 0x227c00d48299316) (w 0x20fe4c7801a907b 0x6a420c9550035 0x230c00d485190fe 0x6600c84008037)) (q (w 0x1002429c90b0801 0x54200400f801e 0x10064938852802b 0x1f123dac9270f69) (w 0x24943ed47c5834a 0xe5e48483968fb7 0x1f521d3c1b5074d 0x6b42c847d5835a))))) (q (q (q (q (w 0x1f7647d87dc8b23 0x1fe23efc91f0fbd 0x244c3fd4853921e 0x200e48188028ff7) (w 0x2052409c9331025 0x245c41448159256 0x20f644a883c9053 0x210241fc91b107d)) (q (w 0x21dc428484191fe 0x6e45c801a90a3 0x2bb242cc6c314a9 0x178c3e6486582ee) (w 0x21de44a8af48f9b 0x26aa43fc1b90b49 0x75a44fc5e50bb6 0x230e1698b6d0056))) (q (q (w 0x3c00a801914fd 0x1acc60f490793e2 0x242e0f485ca9213 0x19fc37082910691) (w 0x17d4312870b0e06 0x24ee5d182de8693 0x255631b82450e0d 0xb4a152c25d0549)) (q (w 0x320a4b6c1c90562 0x26ea4c1c27b0c22 0x299a4c3c6af0d5a 0x168c2ff822f081a) (w 0xf2c39d498b8b42 0x263e25b84b508fe 0xab44c9c1c705a5 0x25942e9895e932f)))) (q (q (q (w 0x23b42ec88e49333 0x174c2ef89aa9337 0x26ec2e989c09347 0xc6c18f88bc94ab) (w 0x25564aa870295db 0x2bd635586ad13d1 0x2e1e35686b112bd 0x2e2e4ab85d912bd)) (q (w 0x117436387890cd1 0x7a42e447898bbe 0x2e9e61585a09733 0xe3c14382931881) (w 0xd841c94bb1872a 0x2ec41f182871767 0x2f2e1d484ac978f 0x2f362e7863d0e1d))) (q (q (w 0x2f4e12e8267014d 0x4541578035059d 0x2ce412e8227022b 0x2f5e5368395071e) (w 0x283c50a8c0f0b41 0x11e439c4bdf8d66 0x34424b447b88f6 0x2f8622c83e88e73)) (q (w 0x2f8e27f80d1093d 0x168a5a5cb4b07d1 0x1a545ae4bef836e 0x1ae424b8495018a) (w 0x2fc6120863696bb 0x2d765248a0f16b9 0x1c2c383823b14ed 0x29de26286cc8477))))))) (q (q (q (q (q (q (w 0x75a5ebc33917ad 0xb3c16880350482 0x2fce38587070d42 0x456157811505a1) (w 0xa4e1498287044d 0x2a5a602c34f0715 0x115c1f64c0f8a86 0x1b6c3e94c1d88a2)) (q (w 0x309607087fa983f 0x30ce2ff86010cc1 0x1b7c2af848715c1 0x2b8608a82928abf) (w 0x23d261aca3f0ad5 0x13bc24a4c438206 0x318e2a1856a989f 0x29245128a0b0931))) (q (q (w 0x31f62b58807100a 0x1d82641c6e10e0d 0x13cc6314007800e 0x318e07584a88ec3) (w 0x3c00a80191005 0x1a41d783e8990b 0x323e1ab8710991b 0x69c0d685a11239)) (q (w 0x324e08188e09923 0x3256437877d02a1 0x26444d086110b3d 0x27ca64bc399073e) (w 0x32662ff86050dda 0x26ec64dc6d51211 0x1ea41934c9d938a 0x30763cb8c1c8f53)))) (q (q (q (w 0xc5c64fc6d90ddd 0x1acc30887489943 0x30360828c0c9947 0x329612682510e1d) (w 0x329e12682510e29 0x30da3f0c7450fc1 0x180c2d04c3786d2 0x41407e88129953)) (q (w 0x32b63ce83ec9957 0x327a17dc2fb0fb1 0x1c06f4c9f8626 0x37e615884a800f) (w 0x32be19c833711ad 0xeda658c33914f5 0x4640a943b7880a 0x32ce19c8b3282a7))) (q (q (w 0x32d616a86a10e0d 0x18043864cb78672 0x93c0aa4cb98c0a 0x103c2cf424d849a) (w 0x32f624084ac9977 0x1c3265fc06907cd 0x33062a5856f0852 0x1bb2654c5ff1951)) (q (w 0x1bb2661c61f045a 0x11341f34cc596a6 0x332601c83a0998f 0xfa2631c48118c5) (w 0x15342b54ccb88b6 0x6400a87de999b 0x15342b94ccf801e 0x334e076881299a3))))) (q (q (q (q (w 0x306619c89331831 0x12b266ac18f024d 0x332266bc48101d6 0x25ec6424cc9835e) (w 0x33660db85a4990b 0x2bba66dc30f0f0d 0x167a66ec4050812 0x89a66fc5ff0c06)) (q (w 0xf442244ce1822a 0x158404a84670c8e 0x1e4441186208893 0x208e41683ce8ac3) (w 0x20b632481ed0b91 0x6400780151051 0xd841c64ce3939a 0x339e1b1838c99cb))) (q (q (w 0x15bc55fcabf07d1 0x33ae1878aa899d3 0x1252560cac10ae1 0x2b3c6704ced88f2) (w 0x1c54343871299c3 0x1c2238aca250e27 0xf442e74cef8dc2 0xcdc0758a7a99e3)) (q (w 0x33d6579859e99e7 0x1c1267bc63d0e19 0xc1408a4cf98cda 0x12ac20b83c499f7) (w 0x2c0728cfd8952 0x3406370870499ff 0x2cca681cc351405 0x341657f834503ae)))) (q (q (q (w 0x341e5998c0903ad 0x1c12684c6490b99 0x342e1138acf0c56 0x1534686c6d51519) (w 0x1f5a688c30f1a1f 0x31f2689c54b0a86 0x313a68ac4ff01a2 0x1c54402447988f2)) (q (w 0x120426284a88e2b 0x345e31e8712989f 0x12aa5aac5e316a9 0x33a268ccad71992) (w 0x3b456b4d1b8752 0x2f241348b569a3b 0x2d7e0c98b4916be 0x15aa5e4c4fd0ad5))) (q (q (w 0xa241134d1f8a0a 0x6bc1674d21852a 0x4e40784d238366 0x2afe55f85689a4b) (w 0x349e5ae830f0e8d 0x1ae427e861115dd 0x3ac076801a9a53 0x34b619b82d69a57)) (q (w 0x348a697c29d0729 0x2b245cc8b9066e 0x3941d14d318516 0x34d636b86ea9a67) (w 0x1262695c0e51a55 0x34e62b58d379496 0x2b5c599834501e1 0x34f6406856a9a77)))))) (q (q (q (q (q (w 0x28fe2b58a3f0e19 0xb4269fc0830295 0x32226a0c0eb0682 0x98c05880a90126) (w 0x350e25282d49913 0x1d2a6a2c43b0c9d 0x1946654d4789fa 0x24fc63188ba9997)) (q (w 0x6fe3bf81be98c7 0x28223bfc4190789 0x2924359861d076a 0x1bc4014d49942a) (w 0x1acc6934d4b80da 0x2bc01380ac9a4f 0x353e0f082de9a9b 0x1a626a8c6af0ecd))) (q (q (w 0x1b1a34cc68b0d22 0x2a3440486871526 0xc243724d538ad6 0x355e060848a9aab) (w 0x14e629e83f30a71 0x286a29ec80d1099 0x15ba6acc17d0a0a 0x2326adc18708b6)) (q (w 0x357605680af004e 0x1b326afc1831701 0xdd43304d618e36 0x1d9a1bac6111212) (w 0x1c8c5364d638aae 0x15de2ba857694db 0x2eca6b2c6250e05 0x308c19683e31a42)))) (q (q (q (w 0x1b1c42f8aac9847 0x2ab6524884514ae 0x2c3634786951619 0x1a4440f8a570939) (w 0x1acc58686f30b3e 0x1260248c4c893b 0x1bce2b58a3d096d 0x12da586c60f0b3d)) (q (w 0x14f42b74c4d9426 0x174c4a54d678d8e 0x28644334d69928a 0x14141918a030daa) (w 0x35ae2ef86c69433 0x359a611c7211845 0x1b326b3c5df08b2 0x117c3344d6d8e3a))) (q (q (w 0x35c622c88649adf 0x127a6b9c3af1279 0x1a1c363449f875e 0x202450a8a930dd6) (w 0x1c9c3664d75900e 0xe42d681d69aef 0x2a3434886f29af3 0x1ccc3e081de9af7)) (q (w 0x285e50b86f48e67 0x35f61698b6d03ad 0x10bc32086dd14cd 0x289425987130e22) (w 0x126449f4d7f9426 0x1b1c29e85689b03 0x1f5a6c1c6c10a92 0x164c5c74d85931e))))) (q (q (q (q (w 0x362650f82de9b0f 0x362e31381cf0b65 0xf3a6c6ca131409 0x1b2a1f5c62107d6) (w 0x4442e44d8f8bda 0x15242b74d918b8e 0x1ae458f4d9382ee 0x365638c8d8e963f)) (q (w 0x1b2a6cbc5930b65 0x164c2d84d998be6 0x36763078d9b8bd2 0x367e049825b014d) (w 0x318a6d0c6c31405 0x12b2631c4ed0a0a 0x11d407c80ff1992 0x1b5463584b711ba))) (q (q (w 0x313c4a08da38d86 0x141445d80eb15ae 0x2f2449f856b09da 0x6243f7880710ce) (w 0xbc44a682e3126a 0x9a46384da5912e 0x3e407f87dc98e3 0x321c4a288dd03a6)) (q (w 0x23726d3c6850d66 0xab46438da98ed6 0x21e414586789b57 0x24f43658d5b0e62) (w 0x2b5c2b284ad1af2 0xa2c23a8daa8517 0x1b546d386ed0c1e 0x2b5c6d28a150dce)))) (q (q (q (w 0x31c4168830f16da 0xab44a488fb1a82 0x25042b7844b06da 0x141445d80eb189e) (w 0x2534171893509da 0xa2e44b818905e2 0x20145098a251b45 0x2b5c62789410516)) (q (w 0x13b428288bb01d6 0xbc44a682e3126a 0x369c4a0428b912e 0x36ae56b8c4f1b47) (w 0x1aa42d38b971b45 0xd346d5851d0dca 0x1b9c10f82ad05a2 0x1acc4a2821506da))) (q (q (w 0x12046d145a795ae 0xb441878aa90b4e 0xbc44a682ad15ae 0x169e44b82e3126a) (w 0x2ccc4a08da71551 0x22ec1a68105063e 0x2dc07680eb0fba 0x87c10a86e70b4e)) (q (w 0x225c171893506da 0x2dc07687dc8b4f 0x369450a85a69b47 0x1acc55445a78516) (w 0xc7c0768c6f128a 0xab447d8d411176 0xc146c34dab9292 0xb445b681d7044e)))))))) (q (q (q (q (q (q (q (w 0x23ec6d187dd15ae 0x169c6d58949055a 0x24d46d28a150516 0x21e26c3c89705c6) (w 0x9bc04fc09f014e 0x1db403a8377021e 0x31440881350f7a 0x68c1a78ba30ad6)) (q (w 0x13407f804705be 0x6242b28d8700a2 0xa2c6d287750dce 0x169c6a088bb063e) (w 0x25241b682ad11f6 0xa2e44b82e3126a 0x23742d3c34f155d 0x14407f894105be))) (q (q (w 0xb8c49a82ad020a 0x24fc5e48805144a 0x1dd644b81890516 0x24d41568ceb05a1) (w 0x1ad46d28a1505c6 0x225c145893f09fa 0x1a445938c0899d7 0x31405b84990fba)) (q (w 0x2924171893519d6 0x1ad444b8da5142a 0x1dd4145893f09fa 0x22ec07087dc8517) (w 0xddc0d1809e8eeb 0xd3c1b4826704ba 0x207403a805706da 0x1db43bb810f026a)))) (q (q (q (w 0x27e2b588110f7a 0x22ec0c4856501a2 0xb44567830f1512 0xa2c4a78949055a) (w 0x225c171893511f6 0x29dc37f8c4e964f 0x1a446358da899d7 0x201451286c30de6)) (q (w 0x23ec4a48acf0ad6 0xab41688ceb1282 0x253c0c48b27127e 0x253417189350516) (w 0x41a593c89705e2 0x12b42428d878ed6 0x2db456b86cb1af2 0x33ac47d8949159e))) (q (q (w 0xb8c49a82ad05a2 0x35e644b82f1129a 0x1dac0f68bfb03b1 0x24f422c8b9f078e) (w 0x25046bc87191296 0x13b427f893f19d6 0xb4445d8acf164e 0x23ec4a48a8915ae)) (q (w 0xb8c49a82ad0312 0x253c44b82f1129a 0x13fc04f41d98516 0x302445d830f159e) (w 0x159447d894915fe 0xa2c4a782ad0312 0x7646d1893f018a 0x27e44b82e3126a))))) (q (q (q (q (w 0x76404f80b70fb9 0x7660f78bfa813f 0xab43a64ceb80a6 0x369607f8bf89af3) (w 0x36a66bc836d1a0e 0x36a26d5c4591279 0x34ec02982cd03b2 0x253c1718935091a)) (q (w 0x225c178894d0516 0x34ee04f80110012 0x34ec544843f164d 0x253c44b82e3126a) (w 0x2bc43c443f8516 0x366269dc45b164f 0x117c5934da98e32 0x1a446264b278896))) (q (q (w 0x1b0c2b78865100a 0x19445fb8b2690cb 0x24f412e8d3a964f 0x2c9c4a58da919c2) (w 0x68c5fc88650896 0x3fc023894111ba 0x23ec4a48105009a 0x27c6bc81890aca)) (q (w 0x24fc54582f1129a 0xab4145894f087e 0x225c171893506da 0x183c225867a813f) (w 0x10fe1d787388517 0x225c1758cf31269 0x1acc2e98d748e73 0xa4c58c4b278c22)))) (q (q (q (w 0x1ce445d4bf78656 0x1ce627e8505127e 0xb7c05b80510fb9 0x27c49b8cb119c3) (w 0xbac49a82ad16d6 0x2bac2b54d3b912e 0x1c1427686d31aeb 0x89c0b882410e16)) (q (w 0xd8c1b0835d11ba 0x34ec47d8949069e 0x27c49b8cb30d7e 0x34ee44b82eb126a) (w 0x30726d6c2ad19c1 0x1c442b786410dba 0x28944068713181e 0x174c3638843109a))) (q (q (w 0x8a40e789450d5a 0xd7446e822702e2 0x36b41a7836306c2 0x2dac69d87211296) (w 0x23e44a48cb11966 0x24dc47d89471272 0x24d415686bf013e 0x34f260ec89705d6)) (q (w 0x280c46e886d02e2 0x252a69dc34f06c6 0x196c1c58879053a 0x15ac2b48163030e) (w 0x2a4c40686eb0d8e 0x219c434886d142a 0x1ce469d86ab0daa 0x24dc35f8c1d129e)))))) (q (q (q (q (q (w 0x1cb232dc897013e 0xe3c1c58879053a 0x34ec2b28163030e 0x1afc60e894f0e72) (w 0x225c04f8937129a 0x24f42ec83ea9b5b 0x209c41086c70ca6 0x2024109873f1526)) (q (w 0x2a342b5823305f2 0x1c3412b8dad1436 0x1aac39c865b1406 0x23e460e894f0daa) (w 0x1afc04f8937128e 0x5f454643eb929a 0x22ec36a86ab0e72 0xc3c19c8337129e))) (q (q (w 0x2534175893507d6 0xfae04f8937112e 0x196e2f485931b21 0xbd239cc63d128a) (w 0x280c12b82130f4e 0x27c4a388f9147e 0x15ac4028a250d8a 0x1b545468a1b0466)) (q (w 0x73c5a04c1d87d6 0xd7449f822714ee 0x3146708af106c2 0xab46048b3314f6) (w 0x307434586c31282 0x24dc47d8949062e 0x15ac4038a49013e 0x1b54546830f1436)))) (q (q (q (w 0x36026d6c3eb126a 0x1a2c53d8cf3018a 0x280c17c8c1c9b03 0x24d46d688bb1b02) (w 0x201c524809f126e 0xc3c2b58805144a 0x43a60ec6d5151a 0x21e449e8d8180ca)) (q (w 0x36b644b838f0332 0x1ce26d7c4c51859 0x1db46d68b410b2a 0x286c45d830f1022) (w 0x225c51f8d3b0ad6 0x2a3460e83230586 0x27c49b83eb0daa 0x13146168b409a77))) (q (q (w 0x12644a0893f14ee 0xb0c69d868b0d86 0x27c5468a1b183a 0x15ac4038a4907d6) (w 0x18f432d42c38daa 0x1acc39c8a3e983b 0xfac36a82c30d02 0x1ce62f486ca8587)) (q (w 0x42c55f4d3b8e3a 0x36126d6c3af092e 0xecc1d683c908fa 0x42c1f48ac10de6) (w 0x202455e88051426 0x2efc4084ac18ad6 0x12d26d9c56b1b63 0x20145098db307b2))))) (q (q (q (q (w 0x2b063618ac10ad6 0x11f42cf86130fad 0x1bcc4c786850d2a 0x2afc1ef805f0792) (w 0x29dc4a086c31582 0x252c22c8dad127e 0x1b2c2e885ed127a 0x253c38e8d3b128a)) (q (w 0x283c5098abd0586 0x201c40288091492 0x251c49c88f90ad6 0xfac04f8937112e) (w 0x167c20787d68587 0xf24342869509ae 0x2afe36184b7131e 0x253c560c71d14ed))) (q (q (w 0x36b627d8501127e 0x318c2d282c11269 0x1b5435986111212 0x29dc262871d129e) (w 0xfac04f8937091a 0x36ce31f870c98c7 0x126c345869108f6 0x36b4631893f0d72)) (q (w 0x2af41ef8abf1282 0x283c50a8a13144a 0x42c02d805f1492 0x33a440388051012) (w 0x24e447c84590ade 0x27c49b8897128e 0xe3255fc2c307d6 0x17b44a547818f02)))) (q (q (q (w 0x36b61f585d1157e 0x36d636184d7096d 0x18fc1e488590869 0x361221aca251426) (w 0x201450984351b6a 0x17b44a584590ade 0x23e453b89410d86 0x102c1f589471272)) (q (w 0xebc49f83b30586 0x10d46c248599b5a 0x250440286c31426 0x13c422c84810ade) (w 0x1b244a7894b094e 0x24fc42c871d0e4e 0xea420583af0766 0x251c49c88f91b5a))) (q (q (w 0x13b41f5809f126e 0x14046c248598586 0x2afc27883b3086a 0x253c4a584590baa) (w 0x284c365871d0e4e 0x24dc4a3893911f2 0x216416183eb013e 0x2df44a54abf8d86)) (q (w 0x2afc402856f08b2 0x21641f5809f126e 0x13f45b8894e957f 0x2afc4a08b97127e) (w 0xfac04f893710b2 0x36bc49f48598586 0x1ce438e894f09fa 0x2dc660e870c957f))))))) (q (q (q (q (q (w 0x15bc5bec805144a 0x253c4a586d508b2 0x1b0c39c871d0e4e 0x25141618abf1282) (w 0x27c49b83eb10b2 0x66414983948587 0xb0e161893c90b3 0x9f2531ca630cbd)) (q (w 0x8b431f8641195a 0x2d84484865f0cd2 0x1b54433886b142a 0xcdc1648934957f) (w 0x16841c5874f0d2e 0x8b4115836510c2 0x9bc13e82291986 0x25246158b610cd2))) (q (q (w 0x8ae359893711f6 0xd9449a8ae10715 0x23ec4a482290642 0xc5417a4ae1861e) (w 0x21744848ae114ce 0x1d7c3cd87a70456 0x24dc47c863f0c82 0x251c4a286d510f2)) (q (w 0xea4253422b9272 0x2854262848118c6 0x1b0c4188941141e 0x2afc115870d0cbe) (w 0x13c428084fd127e 0x11642ea81f909da 0x25145a086b3127a 0x58c36289471272)))) (q (q (q (w 0x5c446e8109030e 0x225c161817d1176 0x253c36a87271296 0xfac04f89370e3a) (w 0x1c3436189408457 0xbd62f48a25172e 0x2dfa3cdc65f105e 0x1a1413786ed061e)) (q (w 0x2ae45b084b70cca 0x1b0c386886910d6 0x1e6c2e88b971282 0x1ec01246658daa) (w 0x135c3a28d850eaa 0x12d425b85690792 0x21a44368ab9101a 0x6dc361870d10ce))) (q (q (w 0x16cc49e89410752 0x17a42c98b970b62 0x199430786190c2e 0x58c4a3893911f2) (w 0x434084817d030e 0x225c161817111ba 0x307438e894f0daa 0x24dc393894b0456)) (q (w 0x252c6d583eb013e 0x27c49b83eb0e4e 0x1ee3618766804b 0x289424c868b0e19) (w 0x43640388051492 0x1ad40868dab0ad1 0x43660e86d509fa 0x24fc01282f510a9))))) (q (q (q (w 0x1b541158c1d021a 0x1c74393894f1296 0x4241f5809f126e 0x2d22012c8970586) (w 0x22ec012810d97ee 0x23740c3887902fa 0x23ec44b82c302e2 0x9604f89371292)) (q (w 0x2c742a6810311b9 0xa4c1c54025804a 0x338453d409f8326 0x24f2115c2ad16d6) (w 0x25243f542c38bb2 0x12143ee42f591f6 0xfae6d18c6f0952 0x43a26bc06518b1))) (w 0x21e445d806501a2 0x225c0b1819f033a 0x332c0251286 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,11275083816),(36,127558516547719),(39,113260906135695),(49,1843241),(59,25942836127355921462632720756362311845709443399697),(61,4280068014048962846740),(79,579414276066963901515499298961),(90,15975249690491451768851),(111,3088741),(134,77379886400846562447302801),(136,136902553690209),(138,1026924081684324520),(149,708130115659372099509044879381),(157,1720443782971269151),(169,389329884951174371177438968872876080513038),(180,102763306898245296610058260),(212,161631296610310),(223,14646949005897947717636),(230,12544240880419607183380),(234,810742502202318980),(235,1026915284316102788),(236,136904567210119),(237,1026919682631049348),(238,11990861078954968186946),(239,11953940561512800755716),(251,4612077878328240087065),(252,309521886338974382107604516944),(265,14499618255385133416482),(277,855787295441485864),(285,633901773306272447823716139170),(294,10551960975468025610271),(305,125355601207437),(325,9445818464103182475345),(329,8633945523490613641361),(338,8855301951524280041616),(353,756671264898981928),(378,869298644079411240),(381,1032478869355459468289500487739),(384,136904298913985),(409,9335106447525364908189),(416,8633927506343123763357),(420,42540427911503349861769561325069213852),(434,8633945526239057166495),(440,4612122915425703477313),(442,7708226811039982178460666096820289),(459,80273342496835),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(475,11953868506667541897220),(476,1468220762757849094),(481,116561924366468),(482,125358017388676),(486,1468216364308684806),(487,1648379043718479918),(490,117661570228358),(491,9335065929974743187604),(496,1711436585126035516),(497,9335106449725394895010),(498,633896030576466281221019943071),(501,4645216558143371481819652226596904),(502,15053020595190753755202),(504,923326993851793540),(507,932334193106534532),(510,986377388634980484),(512,119860593524899),(538,124825760262757319745069129),(543,102762421323924269040902169),(548,1085485721589112977),(572,12544308441011691626564),(573,2150145892881844370974053398265860),(581,981902380739747986),(587,1531274456545656852),(590,63140865368410444705342629295335899156),(591,2353009607231375125407684507205652),(602,188022797295686),(605,108313439240333),(619,99136086640974748669124625),(622,126035018123768025208995866),(668,1135030266232471708),(670,3088737),(687,1139531116677685405),(688,2271899778577775274351287710793772),(697,563016480854884414),(699,9335178524913900683425),(712,222108060508226),(723,1720480069405302815),(734,102767107247278954608328724),(735,12544348966810663952413),(737,105564323971112),(738,3579060210201176481821),(784,13429734148748914294828),(785,13429788191944442740780),(794,1135039063399366860),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(802,7084401004151520624668),(807,131957436039342),(813,136905171443809),(817,309521886228262385869476298788),(818,84631928572929747905486888),(841,1720439935150309427),(844,37783396497497736975376444),(845,129359564235807841105625138),(881,1017933926738911410),(882,138555311210682),(889,35666890770370808653692960),(905,210014103650366),(906,194071185047614),(907,130857454837958),(921,2028429149014349121198275170451460),(922,1134999473396129817),(923,14499438098204019703812),(924,17181909221),(925,14647012050793696116740),(926,37783433305411991298629661),(927,14352044302795457003554),(928,15089733908562725355524),(929,107598678076773038304157764),(930,14352044320389790793794),(931,126035128903311658865688636),(932,1711436585663037532),(933,37783101282031965672382500),(934,12752142471),(935,3547445),(936,114852565098911132782731356),(939,3318031),(940,3350799),(942,3547409),(943,14499618272979467206722),(944,1585320401255530525),(947,35667591746645609616678932),(949,11946811551),(950,3547417),(952,3318043),(953,3350811),(954,54710092114680757180760092),(955,3547421),(956,3383583),(957,2150183033198643116711202311913476),(958,3547423),(959,130307430326404),(960,633896029395852148003298443426),(962,114852565098911132782338093),(963,563016480854868028),(964,299617157098894249323277975569),(965,140754200305877),(966,3547433),(967,14794766178158820032578),(968,14942340130748496445506),(969,14610298719827390726178),(970,14905446625006743552034),(971,15089914065743839068194),(974,3350833),(975,3416373),(976,1724943534777884754),(978,62871263824369476659413128),(980,117268165960611931365933084),(982,3350845),(986,129202415255684),(990,3547457),(991,3252551),(993,77380144839928223009882272),(994,80273342496803),(998,4169450589554852831249),(999,130857454837926),(1000,1481750805778169960),(1001,124826092304153396034289690),(1002,224307083763778),(1003,14610298737421724516418),(1004,126035018231867610875183154),(1005,80273342496875),(1006,756685010740740136),(1007,1026900988382969956),(1008,12433582936723997425730),(1010,12953493679),(1011,3449173),(1014,19608161693956502602547372067530203165),(1016,12147916837),(1018,3514711),(1020,729663412976517192),(1021,954843394345042004),(1022,231453506592838),(1025,864771401797632064),(1030,3514721),(1031,37782141889192951520952351),(1033,1134987379439861884),(1034,1080944183911415920),(1036,37783101282028116576272420),(1037,3449189),(1038,12752142511),(1041,1837530228068040750),(1044,963850593599782998),(1046,132506722255023),(1049,15200626083974682902576),(1050,309521886412797393246775394364),(1051,544992735825420373),(1053,124826092412252981700476978),(1054,80273342496792),(1055,1008886589873487968),(1056,810728206269186100),(1059,99515734925349),(1060,16644472873),(1064,657604719426961424),(1065,80273342496840),(1067,16643432489),(1068,633896029395852148002358796433),(1073,9445818439364506919072),(1074,29319919505397767291011103),(1083,603551073906958360),(1087,881448370804924729786653646889),(1103,125352446599209),(1116,106115020120092),(1121,8412530547011919970441),(1137,711649014467035166),(1155,1117012568181407864),(1156,14020088513050473963580),(1157,127558517047465),(1181,76169411000695342704590996),(1194,77380587633869427754893516),(1206,1031423831812767891),(1217,911161652015335430037306875921),(1219,125358553636981),(1221,32519705015408352836630375904680141983094006906914),(1223,8052963399303364416785811996164100),(1225,815249400431542405),(1227,99517144924293),(1228,8855464075059792781364),(1229,1026907584580100126),(1231,9445746381770938777757),(1233,125352446664809),(1278,2892057),(1279,99517413433477),(1280,846776247090651269),(1281,1720443785051881534),(1282,1540295950055694421),(1283,6383316631413488566420),(1284,940937193163764747767149928516),(1285,210013029818430),(1286,9150431835156351197269),(1287,3416421),(1288,1540284404713701407),(1289,3383639),(1290,3416445),(1291,309520072655047512638869700640),(1292,309520677413105226231113490461),(1293,309521886338974382107604516896),(1294,37783433323428041827393568),(1295,130857454428326),(1296,1544752266052009992),(1297,299617157098853708131478446100),(1298,3383679),(1299,3137917),(1300,37783211921961261162004511),(1301,2535603292889062655211326757535792),(1302,8744567407048492089396),(1303,1157564209166024768),(1304,1157562001754161216),(1305,9297884160865784561694),(1306,1724945185656176744),(1307,1130533264211607716),(1308,9150310206077084893214),(1309,277332120402534598015944507438),(1310,2892119),(1311,36876591425296876916408352),(1312,1724931989905735712),(1313,136904298897601),(1314,66497856833789775383339156),(1315,107598678058756989319151652),(1316,3416405),(1317,2892117),(1318,8597047495454515265576),(1319,240188780329896536974230421536),(1320,1720443785052012638),(1321,1720439936224313427),(1322,8855464092651978825812),(1323,3514709),(1324,6863004042621361627236),(1325,9334908288592877338778),(1326,70729281728435107755532450),(1327,9445818439364976648352),(1328,9335178522163913654413),(1329,14130714927699797540944),(1330,9445872508951536042172),(1331,2150158270771006118241827568320546),(1332,103366241001619),(1333,117110606307475),(1334,76472859994752709356159124),(1335,9445818439365111021737),(1336,9445872513898734166197),(1337,990910679707459732),(1338,9445872513898734067869),(1339,140754200223957),(1340,9335025395928627650708),(1341,12617949332),(1342,1053947328648847525),(1343,1116972980930379896),(1344,2924885),(1345,2353017036080758018233946767392788),(1346,1080989263015518232),(1347,130857454583977),(1348,139100368904340),(1349,1139527815861256349),(1350,309521886338924840862301519904),(1351,1134960438653132824),(1352,127554691555464),(1353,3449209),(1354,1535794001306615912),(1355,1720439935150547006),(1356,9335052421375286984858),(1357,1044931881915711623),(1358,8633927509092104257698),(1359,9445818439365110866080),(1360,14094852768264153129022),(1361,1135032458745126981),(1362,114852565098911131708653597),(1363,77379886400854259230048413),(1364,1711436585662906428),(1365,1711436585663037500),(1366,103065538353164898097922108),(1367,1720443782971244575),(1368,257515709381291294091886362632),(1369,131957435981998),(1370,711622071800832024),(1371,66497856775239681491239059),(1372,3449175),(1373,3137879),(1374,3449161),(1376,1139547609352544449),(1377,257520848090832965900962103304),(1378,648558481267425289),(1379,5111761502069798697521240633606277),(1380,1720442135985766462),(1381,623994323983129723818510745796),(1382,76171182140357687318487176),(1383,9335106447525834768546),(1384,107598936367221066481573924),(1385,9335106443127318438036),(1386,1932097572764778528),(1387,12148048020),(1388,1540284404713799750),(1389,2353017031244464421442125423607816),(1390,1121523865598214356),(1391,8560081976655388745861),(1393,9335097462319832735908),(1394,8449599696438547349637),(1395,14428651544),(1396,77380144839928221734797469),(1397,1589837746590695486),(1398,810733703222796349),(1399,1032477055597741123325957677124),(1400,12544348966810663755796),(1401,3121509),(1402,138553766912117),(1403,137454121795771),(1404,3121495),(1405,139100368904339),(1406,1720513059183575134),(1407,139100368904325),(1408,137454121795765),(1409,1139534965237235890),(1410,12544222866021097578525),(1411,96718234826099057001496593),(1412,12987016787982039982112),(1413,4612231011162609123357),(1414,107603142224867673034735684),(1415,1026926273861558336),(1416,1535780805556273184),(1417,12987016787981905764384),(1418,1544788004811014176),(1419,3514697),(1420,77379886400854259230040221),(1421,12987016787982039646225),(1423,12544240884268099321929),(1424,810733700538114069),(1425,3121493),(1426,5192920853161189796119410466226348),(1427,13023964332520402362460),(1428,1080989263283986504),(1429,117658348167263),(1430,1026919676791791668),(1431,63473111544889081540380588062842126370),(1432,114852565098911131373248581),(1433,12617949348),(1434,6641476438213530296372),(1435,15772049460),(1436,1153060604975915181),(1437,137454121795731),(1438,8633913990596103823522),(1439,636376444237482486235549663284),(1441,99136086609449551411879944),(1442,99136086609449551411879961),(1443,125906699329709),(1445,257520848017045989605989679112),(1446,98967321321497),(1447,37783433354950489835978772),(1448,129359674934286682879205468),(1449,107598936367221066481573956),(1450,1080989261941514281),(1451,8633945525140149616802),(1452,106115020071060),(1453,37783396443445195127889940),(1454,1032498818955718821412696924228),(1455,77379886400857008009109649),(1456,3481969),(1457,3023201),(1458,75566055071195379098968221),(1459,2924873),(1460,105557948440601),(1461,103366241173637),(1462,99517749108884),(1463,139104932995304),(1464,115461603283137186337923166),(1465,3481929),(1466,14020088509750059696157),(1467,9335097462319832473764),(1468,864776896871931929),(1469,1535745066797269000),(1470,106696891090931124821303390),(1471,869298093987987615),(1472,12986944728738130296861),(1473,12986944728738600034329),(1474,287229897544375165541547147272),(1475,125356406153333),(1476,7121298999746992791697),(1477,1026919679208005684),(1478,963862685005914137),(1479,137454121820307),(1480,1126004373065261210),(1481,8560320698775009263749),(1482,954855485616955417),(1483,136904768676053),(1484,130857454813353),(1485,70729281705917659374436500),(1486,129205501501465),(1487,3579091736498750930976),(1488,79167588868105),(1489,76169411045732989051043988),(1490,8633945525140149559458),(1491,128452648465125391567962148),(1492,4868342870219668506652877137911892),(1493,302093037066762025235068084265),(1494,1044961022799618212),(1495,2535588435190296797492960519856188),(1496,77379886400860856299815057),(1497,1153027619291521184),(1498,12581242475301330190396),(1499,4612235505416387600413),(1500,103065206253218178899132484),(1501,1116996073828696184),(1502,1008925627771379911),(1503,1950076232515354632),(1504,2854805760319389388181549241382350562689958020),(1505,9445872513900143747260),(1506,14362632350),(1507,77380587561785990764036241),(1508,12987070831177568526368),(1509,990909030103941189),(1510,115460754593322396774481982),(1511,116558702747780),(1512,140754200305879),(1513,7047444454062500708488),(1514,99136086640974748803276808),(1515,5192923326925279062997258722361504),(1516,309521886338870791067555569684),(1517,4612068869479717904409),(1518,4612068869479717904404),(1519,126035128867289459990429732),(1520,99136086640987943144554504),(1521,287231408701640696420439924761),(1522,17613853160286055090968586459025743899),(1523,14130714927699528908848),(1524,309520677302483314083717840944),(1525,107601666485341776270606372),(1526,1135024764445753439),(1527,107600485893721058859302980),(1528,1080994217999302821),(1529,77380587534779238151790760),(1530,16712081633),(1532,105565935476894),(1533,136904567210150),(1534,14362591365),(1535,9298023809294114586780),(1536,76169411045732988648333445),(1537,8302007728900404797638),(1538,869298093987987519),(1539,1153058409375604951),(1540,12617949317),(1541,881516070503235676836121051156),(1542,136353871331448),(1543,1720439935351873598),(1544,136904567431383),(1545,103366240837765),(1546,8633945525139679756445),(1547,74959341208183481526050880),(1548,869298644079460476),(1549,59155838735741777242160202555335680068),(1551,15237433993832704917530),(1552,124255954919495),(1553,9335137997463043195040),(1554,64079746868077093224218708),(1555,1720439935486115902),(1556,136904298922177),(1557,3481957),(1558,16711983320),(1559,99509896257557),(1560,138001327235220),(1561,1657386792460812336),(1562,1724931989905834016),(1563,8781442908838572581009),(1564,1540295949585891359),(1565,6896653167013176940455133813817412),(1566,12953469103),(1567,9445858995404277252220),(1568,8633945526239191466146),(1569,136353871233054),(1570,4612231011162743357471),(1571,1080943078694789144),(1572,12752167078),(1573,1715937986401435752),(1574,1860051523598999634),(1575,1121517267924459668),(1576,8560320698771720708229),(1577,14131057209518754529388),(1578,7221003339064120070193309094289476),(1579,124807187701924),(1580,99136086640974748669059080),(1581,124806717800596),(1582,309520072839564499569741529136),(1583,8449626707038779580580),(1584,1153027620096704575),(1586,1080989263015518249),(1587,77379886400857008948658336),(1588,954849988797194324),(1589,1720442133703827487),(1590,114852565098911130903347229),(1591,1031423832416747653),(1592,16040476847),(1593,4501537026575419580447),(1594,864757655955570729),(1595,1017928977191755954),(1596,4612077878328575647773),(1597,4612068869480053448724),(1598,287231409033736142290602426388),(1599,11946737727),(1600,11946811455),(1601,1153060607593251003),(1602,981897982156210240),(1603,562997787680579615),(1604,39881464777978199748879759016652316808),(1605,9445872497403912102053),(1606,812120101569144593535388164121),(1607,14093861976346131390495),(1608,13135108664975164244003),(1609,118210385412126),(1610,14130629332913497563162),(1611,107603696131599640461901891),(1612,1711506404651393084),(1613,1711436585461653564),(1614,114857251049340192068108348),(1615,14020088509750529499195),(1616,14020088509750529450013),(1617,1711436585461653596),(1618,1720442135784071215),(1619,1720439935150202927),(1620,13134604256868827963428),(1621,138552894587004),(1623,869298644079050780),(1624,139101174407316),(1625,139101174407332),(1626,77380587498732848476881044),(1627,77380587498735597255950484),(1628,210014640627806),(1629,881448370657337264750505599044),(1630,990910129817288852),(1631,99135754491495030974652441),(1632,115465402830529009944223776),(1633,114852565098911131976998957),(1634,7708197100478817945883887129886780),(1635,99135754568059523376398344),(1636,108312969494662),(1637,99135754568056224505602065),(1638,1585320401322639391),(1639,8634103167071704154212),(1640,4612231011163414446111),(1641,76170185763930494244798588),(1642,65893578449967793822720146),(1643,8117535783463230546077),(1644,107600485893723258083909700),(1645,851249057170784348),(1646,1032477055450153654989127032909),(1647,13134604256868827963460),(1648,7010564481112278597672),(1649,981902380337037398),(1650,1153027620096835759),(1651,1153027620096835743),(1652,257520848090832965900827885576),(1653,16711983239),(1654,12544308438262912557124),(1655,1139540462862303419),(1656,1071980970558218406),(1657,117110941851805),(1658,115154464449364470646194244),(1659,1720506457483296862),(1660,77380587633869978248642737),(1661,1130528863346401448),(1662,8412688192243149996164),(1663,8412688192243150266515),(1664,1153060608666992827),(1665,37783285731459404239716384),(1666,9335079421529420005533),(1667,1026924081281597608),(1668,1085495066834100390),(1669,5192923331761462141452026243301538),(1670,37783211944483109401493536),(1671,37783211944482007742152735),(1672,57126357185280545155973151),(1673,14610298741271156064322),(1674,287231409033704604446813823001),(1675,210022760693822),(1676,65289853518020813186547846),(1677,487779811128841541318787465224),(1678,117110136406149),(1679,12987070831177568092189),(1680,8892384591956164354210),(1681,12617949347),(1682,8154415732221310812292),(1683,1032496701269499159556171407428),(1684,1032479775865302696979031826500),(1685,959366236432547868),(1686,869294244891959444),(1687,9445818439364976574609),(1688,72845455265533976401526924),(1689,64382642513860942950875268),(1690,14020088509751603462235),(1691,13023923784178958221332),(1692,287231409033736142291944603668),(1693,139104932896961),(1694,1932097572764876832),(1695,66498484090639526938181777),(1696,70730019575680607756501149),(1697,66801010733996155004666020),(1698,131957436063918),(1699,37783101282034714451451940),(1700,15385147562958699274317),(1701,7084310912915574169664),(1702,7674638256168252850309),(1703,104465551450281),(1704,36574359898332876335915028),(1705,2535600817008651993512356727980064),(1706,138555311210687),(1707,119861130461395),(1708,309521886338974382107604000793),(1709,12986944728737324933137),(1710,515044718053547161499015979150),(1711,12986944728738130567197),(1712,139104932864216),(1713,35667591737635661448208404),(1714,9445872513900143747292),(1715,299617157098894243277373513760),(1716,8855464068462723014696),(1717,13872496543863466238025),(1718,139104932790465),(1719,111225344855152483302244369),(1720,36876591438807674389012511),(1721,756660268440264744),(1722,36876591366748432358686752),(1723,136905372664001),(1724,12752167047),(1725,2535593389368158013301776670228512),(1726,8412530547011919970436),(1727,37726326911395888908875659220119012957561662308386),(1728,10330505461644010881041),(1729,299616552193190517850470219807),(1730,3813588059840100953665745196412329075820216324),(1731,963868188537405574),(1732,130857454518438),(1733,8892375604550803300525),(1734,1860051523598999637),(1735,17181909233),(1736,1121527164670066785),(1737,12986944724889504325663),(1738,16980582641),(1739,129757943210148),(1740,140754200436965),(1741,136905037226180),(1742,136904567193709),(1743,52896666541324006669254792),(1744,1720443783441211454),(1745,7859128219301800099880),(1746,105565935476871),(1747,448185075193720032543663202344),(1748,139104932995301),(1752,1589788262325714952),(1753,14093861976347406745679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695758,get4 s2695758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23743b185571b19 0x944a181970cca 0xebc56d46658d86 0xe523aac5e9128a) (w 0x8ac1ae8a7d0cca 0x2f444a0893d1666 0x944a189490e52 0x6745e7466585ea)) (q (w 0xab45b580251286 0x29f23cdc2f514f6 0xe3c63387a786ba 0x2ccc47d89490f36) (w 0x35cc2d2479b85ea 0x18443638845141e 0x89c0e789450ba6 0x1abc47d894906c2))) (q (q (w 0x2ccc11581b70d7e 0x199617a8665129a 0x252c332835d0455 0x1e6c391872b129e) (w 0x24fc17a80251286 0x1e6e3d38b328ccb 0xbd44a4838f072a 0x1fae3e483e68f4f)) (q (w 0x130249cc5230e15 0x130c2408abf80a6 0x250c29f85571282 0xb0c2b98adb804a) (w 0x290c4a68939129e 0x89c0e78241128a 0x29ec1b0835d1b46 0x23ec4a4834f1666)))) (q (q (q (w 0x65c46e866505ea 0x8ac01289430f4e 0x4b40a842c385ea 0x25142e985728f4f) (w 0x23741138adb039e 0xd3c1b0836306ba 0x2ccc53d8da30456 0x1cac4a7894d1296)) (q (w 0x199416187230e52 0x250c47d894905ea 0x2ee424d42c3804a 0x16941608cc485eb) (w 0x1fa452b8c2b10be 0x9461489428ccb 0xb0c49a82eb129a 0x17b44a64adb912e))) (q (q (w 0x225c161893505d6 0x944a187290d96 0xb0c49a82eb129a 0x199424d4ae1912e) (w 0x35c35e83af0c22 0x131c4a08477127a 0x2b844a5878b127e 0x1ca436585d115b6)) (q (w 0xbac4a680251286 0x199644b82c3126a 0x126c3f18a130971 0x17a44a24adb88ee) (w 0x250c39486cb0cca 0x24d4175894d004a 0x2f1a332c8970586 0x11743aa4b1d833e))))) (q (q (q (q (w 0x11dc58e887900ca 0x24f44a0894b0ba2 0x35842638ae10d96 0x1af406b8665129e) (w 0x2534394878b127e 0x2524161893505d6 0x944a1889711f6 0x253c5678b328587)) (q (w 0x167c2d18611036e 0x252c2e888fb1292 0x1fa4615821517ea 0xab45b680c50936) (w 0x251435c893d075e 0x250423b86cb0bd2 0x24fc171893517a2 0x253401289430f16))) (q (q (w 0x225c161893705e2 0xf1c16e8bcc8ccb 0x1a243478adb0b1e 0x126c3f18a250cca) (w 0x11dc1568b6d018a 0xebc35c8bd11282 0x24f436585e9128a 0x1e2c49f82e3126a)) (q (w 0xbc44a680251286 0xd3c44b82c3126e 0x253c68288ba8ccb 0x5bc2ab8c870fda) (w 0x89c361836911ba 0xd3c3328d0705fe 0x250423b88fb1292 0x24f43c5893f17a2)))) (q (q (q (w 0x17a44a280251286 0x253417189350d96 0x225c161893705e2 0x2b4c6048ce08ccb) (w 0x7b447d8949159e 0x24d4156866505be 0x225c161893705c6 0xb8c11589348eab)) (q (w 0x8ae44b82c3126e 0x142c5788b230939 0xc3c1a088bb01a2 0x1d544a786110456) (w 0xebc33282df03da 0x2fd42f4894b128a 0x250449f8477127a 0x1b2c5e8878b0ba2))) (q (q (w 0x944a188fb1292 0x25341718935055a 0x225c161893705e2 0x33242bf84ae893b) (w 0x3e456b88c31912 0x23742648da3032a 0xab40fb8c6b127e 0x1c6c4a786d50e4a)) (q (w 0x35e40128943093a 0xbc44a682e3126a 0xc3c44b82c3126e 0x120468c41958456) (w 0x131c17189351b46 0xb0c49b82f1129a 0x19960128943112e 0x199449f850b087d)))))) (q (q (q (q (q (w 0x21e40ca894101fa 0x28943f38b611306 0x242442a885b10ba 0x1c944a585950baa) (w 0x127438d894f0daa 0x25241a088bb061e 0x35e449e822b11f6 0xbc44a682e3126a)) (q (w 0x250c44b82c3126e 0x7dc4a04195804a 0x30b426484c7127e 0xd0445d8195128a) (w 0x1c6c4a788fb1292 0x24d40128943093a 0x24dc178894d05c6 0x8ac18788970586))) (q (q (w 0x8ae0738c6e832b 0xab416f81ed0329 0xb0c49b82e3126a 0x13241f54195912e) (w 0x11dc514893f09da 0x250446e8c871b4e 0xb4418780fd01f2 0x8ac3ee80e115ae)) (q (w 0x127438d894f055a 0xbc44a682e3126a 0x250c44b82c3126e 0x30444a043eb804a) (w 0xc7c6d1893f03ee 0xab41f588bb1746 0x1c6c4a782e3126a 0x24dc178894d093a)))) (q (q (q (w 0x944a188970586 0xbc44a68ceb032a 0x7de44b82c3126e 0x2fe409d8c531a0d) (w 0x4144a080ff11ba 0x65436a82e3126a 0x7dc4a286110d66 0x1c6c4a787251296)) (q (w 0x24dc178894d093a 0x944a188970586 0xa411b80a687d7 0x1f745b6807f1812) (w 0x3e40af8159044e 0x23ec4a483670ed6 0x260c43c83eb055a 0x24f42ea885d16c2))) (q (q (w 0x25141718935032a 0x252c38d894f03ee 0x944a1849d0e4a 0xb0c49b82f1129a) (w 0x230c5e9407f912e 0x1f740cd80e700fa 0xbfc07e836b069a 0x2fe409d8d071282)) (q (w 0x260c43c807f11ba 0x28945b0893d0baa 0x24d4156885510ba 0x253c392894b05c6) (w 0xbc44a6849d0e36 0x250c44b82c3126e 0x7dc4a28195004a 0x1dd4168407f87d6))))) (q (q (q (q (w 0xab4187831f1812 0x1c6c4a782e3126a 0x24dc178894d093a 0x944a188970586) (w 0x1d0c24d415f87d6 0x57c03f86ec832b 0x7dc4a286b30c22 0x1c6c4a5894f0daa)) (q (w 0xbc44a6849d0e4a 0x944a182c3126e 0xebc24b4025912e 0x57e23e86f280ff) (w 0x1b1a0cdc4f10a82 0x26442e98c9701be 0xe346728c4081bf 0xb0e2c986a883ef))) (q (q (w 0xd3625380370951 0xb5c16882b11991 0x13fc24b43eb895a 0x151c6af449d81a2) (w 0x1d560ba8b1a8ccb 0x20ea3bac1c905ad 0xcfc38547ed8daa 0x230e19f870690f3)) (q (w 0x12aa46ec5310e11 0x15aa47dc4a9082e 0xf0c2da498382ee 0xe741cd8ad895b7) (w 0x2bc60c38b1a95c3 0x2d0627681630ad5 0x12a25a4c1710ad5 0x18946804bc7890a)))) (q (q (q (w 0x2f462c985b4979b 0x29c25e9c55b1531 0x2afc1d14bf78e46 0x307634f87029823) (w 0x1b42614c2450c71 0x1c4a620c7250bf2 0x2a5424a4a419482 0x314e2ec86c6952b)) (q (w 0x1b1a631c1e9040d 0x31c45594c678d5e 0x1afc6334c899216 0x32b629184a6992f) (w 0xc32670c5d10d9d 0x72456b41218242 0x3c00c87fa9a03 0x193a682c9bf002a))) (q (q (w 0xabc1674d1984be 0xa0452e4d5f8392 0x1924142867694bb 0x8226b9c70b0666) (w 0x286a6c6c1e5050a 0x369e35a84fd0daa 0x22fa6d5c03903a9 0x15c0874dad868a)) (q (w 0x36d62c9890a9b5f 0x36de15680eb05a5 0x36e627e86d5147d 0x1c2a55ac1891569) (w 0x33ba6ddc33f0e42 0x1d026dec2270666 0x1d1a6dfc0cb01ba 0x6441e4dc189fa))))))) (q (q (q (q (q (q (w 0x370e456800f002a 0x2f4e28b848717a5 0x1c0c12282ff044d 0x9c1004dc58e0e) (w 0xa41004dc78062 0xc8c5524dc9806a 0xc843774aa58daa 0x70c14782049b97)) (q (w 0x17ac6da4dcd80de 0x1a7419f87049b6b 0x374621283cc9b9f 0x1a6c6e9c7f51409) (w 0x6ac23b86c30a8e 0x209c1e7469b835a 0x1b841208780904f 0x1c1c3858bf303fe))) (q (q (w 0x1b2c6598d6d0946 0x694658871d0672 0xc7c54647819246 0x350445b4dd58a0a) (w 0x37661e384b49baf 0x2ae42f88ddb8b9a 0xb7c1a78a0310d2 0x22dc6a08c7103c2)) (q (w 0x15ac5e485051222 0x1b0c1568923034a 0xbb401281890a8e 0x14140f08dd69bbb) (w 0xd3c1b78aa905be 0x12dc50189110d0a 0x28545098a25140a 0x6946ee8807100a)))) (q (q (q (w 0x151c36182ad1246 0x30221b7c2ed004a 0x3e40f087c5159e 0xd3c46c8d7905be) (w 0x12dc3488a0b18d6 0x248c0d28a13144a 0x1f126ebc6c3055a 0x377660482d1016e)) (q (w 0x35e416f81e1159e 0x377e1568923034a 0x183c49486571921 0xb3c38487190392) (w 0x248c0d28acf1b8a 0x4b404e83768caf 0x54404ec08f0232 0x195c1b488d902aa))) (q (q (w 0x1fdc3b787590efa 0x10a425b878f07da 0x282c60786d30d06 0x1400187110e26) (w 0x24844828211041a 0x377c1a786c3055a 0x15bc20388170f6e 0x375c402856b09da)) (q (w 0x1d6404e412d8a8e 0x136c3c783ed0ede 0x15bc2b584070856 0x84410680050006) (w 0x5540a88921120a 0x21b43de877d101a 0xe2a6817710de 0x822002cdc9132d))))) (q (q (q (q (w 0x4b204ec0470be2 0x1b2c38d89190006 0x224c0b780038be2 0x2743e280fd122a) (w 0xbb44494005800a 0x236400288f9025b 0xda4130825d1202 0x452002c34f06c2)) (q (w 0xdb40b7836b0006 0x3fc46c8893069e 0x2dc3e28105122a 0x2b3c60482ad05a2) (w 0xe0d28923000a 0x3c404e813917e5 0x1c743c0879b072a 0x1f1416e80031202))) (q (q (w 0x302415682d1016e 0x6944918005159e 0xd7409689008007 0x73c0e4822711f2) (w 0x1456782cf0006 0xe1568923034a 0xce4002c2ed1201 0x35e405b87c51812)) (q (w 0xc4498ddf11f2 0x4b46588004825b 0xc4498ddf11f2 0x1617688f88007) (w 0x2454096c477190d 0x1f1407f810511b2 0x24c407580e71222 0x272130c0b70006)))) (q (q (q (w 0x2a7232bc05103fe 0x2ccc10082ff04ba 0x1b3c17680250cae 0x1440238923034a) (w 0xdbc48c476f9af2 0x3c448a876f0992 0x98405b8009020a 0x3722130c0031262)) (q (w 0xb74600876f846e 0x24a43a5890c8f03 0x69c2fb85f9123a 0x37160f482de953b) (w 0x30241b682ad0f02 0xc05b82610f8a 0x34040024261800a 0x24245798c908f03))) (q (q (w 0x247435985d50c22 0x24a436a890d0f02 0xc3c00189310e4a 0x123c0c2ad05a2) (w 0x1e063c086cb0be2 0x246427e8a9d0009 0x98400189310f02 0xdbc48a4a9d8d96)) (q (w 0x246454e891114ee 0x98400189310f02 0x142fc8730953b 0x3f43e2400586da) (w 0x8241b78047122a 0x7a416f82ff14fa 0x141768025038e 0xb443c089191246)))))) (q (q (q (q (q (w 0xc4988ad7055a 0x2e92002ca9d04c2 0x69400289011246 0x98615680511bba) (w 0x21b445b880d1a3d 0x1a6c4888da101d6 0xdbe2ab86d502e2 0x246452187291781)) (q (w 0x414359891506de 0x2dc0e787c5123a 0x89c60482d1059e 0xd8c1ae8b5711b2) (w 0x98416f834f06c2 0xab449181a503e2 0x1448080031262 0x195c3cd82088007))) (q (q (w 0x1f146bc804700a2 0x302416882cf016e 0x353a130c2ad1246 0x9845ab836f86c2) (w 0x14480800311f2 0xe1568923034a 0x224a002c06311f1 0x2bcc37540038006)) (q (w 0x98648e86111922 0x195e17985eb11f1 0x24a234dc0ed1325 0x324430888f90bde) (w 0x195c507891d05e6 0x1afc44986c7108a 0xc49686ab0ba2 0x1e061d785a28caf)))) (q (q (q (w 0x283c48681ad034e 0x1ab42e886c7108a 0x7741db49938d7e 0x1d842b7861308a2) (w 0x20346b38c910b46 0x2114426854d141e 0x5f407f86c711b2 0x39445b88930f8a)) (q (w 0x44c989111516 0x248448281ad034e 0xce45b58cb10ba2 0x1afc0e4891d0d5a) (w 0xab432b89311966 0x7da000c003125a 0x7fc00089290e42 0x69419c8cb30382))) (q (q (w 0x632b89311246 0x24b40eec2f11125 0x448083b78006 0x1d8617988928003) (w 0xc496800111f2 0x7040ff81f68003 0x1c8c19c8923034a 0x24c465980011232)) (q (w 0x448c80050cae 0x40ee89008003 0x2402000c003125a 0xa4103400585e2) (w 0x1e6c00241dd838e 0x11c1038209059a 0x248c16e81dd0f8a 0x224c0008003125a))))) (q (q (q (q (w 0x61568dc5016e 0x162a381870add 0xab449181a51735 0xdbc1db89010002) (w 0x615683b71202 0x24b20d2c1ed0f9d 0x447c80030ec2 0x13fc0b58c7c8003)) (q (w 0x7de52984b68007 0xede29386370e09 0x80a32bc1cf16ed 0x10641e147618382) (w 0x247435982608f8b 0x1b542a3870c84c3 0x349c4228c668f9f 0x342245bc3af0bb2))) (q (q (w 0xca46af48d983ca 0x172422083d49247 0x9845be85689327 0x290e31e865e84c3) (w 0x2dc4435865b16c2 0x1adc13086e91922 0x1ba62a3800111fa 0x247464886111251)) (q (w 0x1adc2e885f70bf2 0x12b2529c00111fa 0x314084810b1a36 0x1ba413082c909da) (w 0x11d4507879f034e 0x447e86b70fb2 0x151c22c81ab035a 0x346402482088dd3)))) (q (q (q (w 0x7a46da844107aa 0x175448e865b0b26 0x1c9c49484b10dd2 0xb9c47c8a530d96) (w 0x1ba6507800111fa 0x1b3c37484c91231 0x23f417388f914a6 0x23f2374ca0f0002)) (q (w 0x2432529c00105c6 0x1ba652989010dd2 0x242a545c63d0f9d 0xbac4964a9d9326) (w 0x23f448886e915e7 0x1ba636a88930002 0x447e82eb1125 0x1c9c171890096fb))) (q (q (w 0x447e85ed0d96 0x224c5cdcb7d125a 0x1e3c3d8835a974b 0x13c4280836d02e2) (w 0x1cc4501856f0c7e 0x1b542a387cf04c2 0x24844828211041a 0x224c43388070dce)) (q (w 0x132448c84590d96 0x24b4374890d0d9e 0x2e94494891116fa 0x17c417388f8841b) (w 0x834108c00111fa 0x8365be892d1126 0x98600082e711f9 0x175448e8a8b0cb5)))))))) (q (q (q (q (q (q (q (w 0x132448c8b9b1252 0x24b437488670d9e 0x8342e8891116fa 0xb7a106c893121a) (w 0x72c2dc46e98566 0x24161e38db48f63 0x24862f887290d95 0x240427e88f91232)) (q (w 0x1f8c529849905ce 0x23f406b84770d6e 0x6b40d587ed0002 0x447e84770d6e) (w 0x224c579820d1126 0x18da0d5c00111fa 0x264a0d6c421048e 0x7a46da85930bd6))) (q (q (w 0x10865be892c841b 0x15a2108c2111125 0x24b622c87ed8a8e 0x294e21082110d95) (w 0x224a545c5f10d95 0x2df600088fd05c6 0x24c438e8b9b9202 0x6ae2108a530356)) (q (w 0x1c1a210c5471409 0x10e42c64a538a56 0x2e9620385128b1b 0x3304212869115b1) (w 0x2f0602983d495b3 0x7a42f585c90882 0x12c4648cdb50b26 0x12d461081f69a13)))) (q (q (q (w 0x30862a382df0d4a 0x1b2a0d5c6c30355 0x347e3938d1b8bf2 0x224a480cb7d1202) (w 0x23f448088f905ce 0x2e5c48a49018002 0x98447c85f10356 0x12fc4854b7d9126)) (q (w 0x24c46a3891d0b26 0x131c38e8919121a 0x24540d386cf0d96 0x84448089290356) (w 0x2df4488826111f2 0x23f45798b9b1126 0x1b1a000c8930002 0xe7c2c841a78d62))) (q (q (w 0x8461cf87d48357 0x3632130c2eb1139 0x17bc46c439f8bde 0x1f5635d887e8b23) (w 0x352243fc6b31985 0x1adc55248938a0e 0x23e62ee8c8c91b3 0x2bba3a3c6b50e8d)) (q (w 0x1ae466e48fd8d72 0x24363608a229203 0x1a62488c6ab1559 0x1b046a846998d0a) (w 0x37e57a80de922b 0x2f8a48cc7231639 0x1acc662491d82fa 0x10d62aa84349253))))) (q (q (q (q (w 0x34520fbc6c303ed 0x1aac6a9493182fa 0x21962a388649447 0x3082552c5ef1ae5) (w 0x2c07b4aad8d82 0xbbc01240f381e6 0x2bbe2428cfe81ef 0x24023e7c6c30f9d)) (q (w 0x1abc4864901880e 0x286635b8a18921b 0x32ca21ac44f0869 0x13ec1f64af38382) (w 0x30c453a4af589de 0x29d629880eb068a 0x2b165d08ac51141 0x2c7638581ad0295))) (q (q (w 0x22fa399c0010e65 0x17e45b74b7d8a56 0x2e8620c870a9737 0x2c7c24d8dbf15e9) (w 0x162a5f1c0010d7a 0x17dc1014c21899a 0xe42d683c49863 0x184450b45ad91f6)) (q (w 0x11d45e54a1788b2 0x210c50984b307be 0x22a2646c84d162e 0x278c6674cc385e6) (w 0x18ac1a1870a998b 0x33763c881aa999f 0x14f6363853d0ae1 0x1a141d686130b3d)))) (q (q (q (w 0x3b46994cff8d2a 0x141c59884949a2b 0x1a6a598ca151492 0x14146874d27855a) (w 0x352622d853c9a67 0x14602880530b9d 0x359a6a8c3c50959 0x17644d84d5382d6)) (q (w 0x24224d1c9a313ca 0x60445a4ad195a2 0x5d4439487590ea 0x2202439c87502d6) (w 0x116422f89af0526 0x3c00c885090eb 0x162a440c889002a 0x28f4502458d8b1a))) (q (q (w 0x28f627e85691113 0x35ce348868b1b65 0x1bba6c6c4c31959 0x25b45774db3863a) (w 0x2f9c389496d81ca 0x103430a8a6697cf 0x375e00085a30b42 0x377636d854f0e19)) (q (w 0x12da6efc55703ed 0x11940074de18aa2 0x1a8c2564de388d6 0x15bc203856a9bcb) (w 0x2cbe0008b2e9bcf 0x1da5f2c00117c9 0x44c540778002 0x1cde00087369317)))))) (q (q (q (q (q (w 0x1d0223dc00108f5 0x439d47418002 0x1e5600087948e77 0x1e4a3cbc0010f2d) (w 0x439f47938002 0x84e00082128e7f 0x299a4c7c001131d 0x40034a678002)) (q (w 0x35fe0008d7e800f 0x36fa6c2c0011b09 0x1a3434940018002 0x22c426288a48d1b) (w 0x19642148a3a8d27 0x2274300856f1bce 0x2bd42b64dbf84a2 0x9d432c863f0f2e))) (q (q (w 0x76a57ac2510c02 0x36fc1bb4de997f2 0x1e8c3cf880d0f72 0x1534607871302ee) (w 0x7a4012479f86aa 0x9410182e10f47 0x6dc2f8826f05c2 0xb84012879f0592)) (q (w 0x1c44341868d05c6 0x923cfc3550a9a 0x293a3dcc2e10be2 0x22ca6dfc8a108b2) (w 0x36fc6f5c8af1736 0xb8401282e31406 0x1e7c1aa81770a9a 0x22cc5b788ae8f3f)))) (q (q (q (w 0xb8c3cf88b09b7f 0x1e3c400479f85ca 0x37be08c81509bdb 0x1ffc0958ba50196) (w 0x10a41f687450ee6 0x18042b5856f1bce 0x1eec40687b70ef2 0xb8c17288b08257)) (q (w 0x1eee17080248ef3 0x22ca5d2c5f10d9d 0x280c6df4b6f96de 0x36fe2f883550a9a) (w 0x1e543be87711bdd 0x36fc57a82751022 0x18040bb80db0196 0x227438886dd181e))) (q (q (w 0x15341aa871304a2 0x1b1434988a28ee3 0x284c5d284b715eb 0x5dc32c856f100a) (w 0x15341aa87131416 0x4ac1bb87711bd6 0x5dc171889d0f76 0x1b746078a030e26)) (q (w 0x1e7c1aa854d0e22 0xb8c452412b8ef2 0x173436784bf0ee3 0x1c4c31e81e90be2) (w 0xd542a6812b0d86 0x17ac2e447798f76 0x22c23cfc59303d2 0x4ac35f82e30ef2))))) (q (q (q (q (w 0x93c05981528257 0x1b413f883d041e 0xfb443887730f3a 0x8bc450844d08b6) (w 0x1cf427886ed0cba 0x22742a686b70daa 0x116445040b39156 0x2cc5b788af02a7)) (q (w 0x80c015856f1bce 0xb843be81e90412 0xb8c3dd87b90ad6 0x21bc3de837704de) (w 0x2854436880d06aa 0x15340bb812b10ce 0x2ce17182e51162 0x4ae4d9845913ed))) (q (q (w 0x2f9a107c4c71ac1 0x1164333424f88b2 0x19762fb86ce84ff 0x20fa39ec54718f9) (w 0x276400c800f002a 0x1e763a083ec8ef3 0x1ee6299851f1b85 0x2dbe22683c907bd)) (q (w 0xe424cfcc15133d 0x105c5d04be78332 0x82401582029743 0x36fe35087029ac3) (w 0x2eba6f3c8490049 0x9140a54baf8d66 0x6c459e4247848e 0x143a6f5c5cd167b)))) (q (q (q (w 0x197a6f7c7450ffe 0x289431f870d084e 0x37c64258b611086 0x37ce0f583d30b95) (w 0x260a6fac6c3181d 0x17c4683498389fa 0xe0410d86cb0e72 0x1b0c61c4df786f2)) (q (w 0x17c417389489873 0xfec1fa86cb1b86 0x37dc4b1838107fe 0x37e617489489bef) (w 0x2e626fdc04b07a9 0x1e225ccc60b0c12 0x17ac66286110d7e 0x27c4358826f1732))) (q (q (w 0xfec14b88811bee 0x27b44d783f507fe 0x181c3068c3f0532 0x27c46fc838106f2) (w 0x1542e347899bee 0x15630586090b92 0x146305860900a1 0xb4435480bb0f69)) (q (w 0x2ee305860d16d6 0x1e244b1837900a2 0x1f5c3df83cc9103 0x258c1568880987f) (w 0x183438247898f12 0xd8c47848818c0e 0x37e617989489bef 0x299a6fec2eb12c5))))))) (q (q (q (q (q (q (w 0x30644404dff8c32 0x1aa2440c22113ea 0x3806305860d0902 0x2cdc16f4e03855a) (w 0x341c1c386cc966f 0x17a410d82e712c6 0x28aa702c5f11292 0x184435988d10a0a)) (q (w 0x220468383370daa 0xb9c3bc896310ea 0x249c10d826f00c6 0x17b44f685d1044a) (w 0xfd41ff85e9198a 0x1b242f8894907f6 0x1ca460348759c0a 0x1546c883d513b2))) (q (q (w 0xfec30488750b8e 0xc3c64d40558c16 0x249e6ec85ce90eb 0x25240f482eb166d) (w 0xdc1e14b3785e6 0x15459b89f0980f 0xffc1fd83f51b86 0x36ac2d840558f12)) (q (w 0x18c01243f58b66 0xc3c5ba8c1887ff 0x1c9423686748f13 0x181c3048d9113b2) (w 0x3dc4f846758c16 0xa7c150867516eb 0x1544bd82210436 0xa7c2f68b74853f)))) (q (q (q (w 0x25ec110821b0542 0x151c4e6429f80aa 0x19d62408d8c8543 0x2dd629184810699) (w 0xdac59bcb371159 0x15411282210206 0xa7c5cc85f113e2 0x15402883d480ab)) (q (w 0xfec30481e90b9e 0x22b2028c29f0c16 0x2fac256405585e2 0x8c411985a0853f) (w 0x2fae12b8a6687f7 0x363636b84f50dd5 0x27626eccb991291 0x182c30487291b22))) (q (q (w 0xbb46ec46098d96 0x1826456860912f6 0x2af46c283b307d1 0x215442d8a13086a) (w 0x182e36189950bfa 0x3ac16886a70951 0xf243e48b449bb3 0xc8418a8a67086a)) (q (w 0x24241878dd912c6 0x14044df88d10c16 0x13b427e84f10a0a 0x1b0c2a38bab03f2) (w 0x18242e889950bfa 0x1b5422c86110d66 0xcdc46845fd80d2 0x1440b1817d072a))))) (q (q (q (q (w 0x258c17388ac8c17 0x18242f889491102 0x376628288d0932b 0x341c1878337142e) (w 0x22b417389630c16 0x252410d89950d66 0x27b44d785e913c6 0x17c41ff89d90bda)) (q (w 0x13f450b460b8c12 0x23c418789bf02e2 0xab40818d071c02 0xb9c2fe8963139a) (w 0x1c744fa86b3115a 0x27b44ec860b0d92 0x25241ff89e3135e 0x86c2f885e90bda))) (q (q (w 0x2d9c1ef421b8c12 0x17c44a445fd8b3e 0x86c5ce46098c12 0x7c43dd421b8c12) (w 0x86e10d88ac8c13 0x182e30a861314cd 0x25263758b23163d 0x7524cac5ef1bf1)) (q (w 0x2e646fc49af806a 0x22da50bc21b13e2 0x37643c34b6789fa 0x86c4f8830f066e) (w 0x27b44ca8a16973b 0x2656456821b13e2 0x27b61d784f519d9 0x1182410c73f1041)))) (q (q (q (w 0x842d144618fc2 0x184c48086688043 0x109c31f86668fc3 0x285e03483e89203) (w 0x25ec468833f11b9 0x181c306818902fa 0x27c46fc88ac91bb 0xc543764ced8436)) (q (w 0x1544f846d98db2 0x17445cc40558436 0x1c8c4408dfc9733 0x86c4f8805512f6) (w 0x1564fa89d9115a 0x1e4a5cccb9919d9 0x2cdc4f84dd98c82 0x15259bc34f0436))) (q (q (w 0x2e6410d89f10ae6 0x23744df4055966e 0x2034505856b0932 0x210c4268a49144a) (w 0x13b435686c7108a 0x1c2452c80c50d7e 0x258c6598cb11832 0x2e6417882eb12f6)) (q (w 0x88430689f5166e 0x1546768607044a 0x896456821b13e2 0x2344303c5051705) (w 0x203441b89bf19e6 0x1aac36086c7109a 0x2ea306c21b13e2 0x5c427e8a23061e)))))) (q (q (q (q (q (w 0x380c08288f1137e 0xab430689cd0206 0xbc4175897b12c6 0x27c402a82251732) (w 0x2ea02ac8ad0436 0x15c2112c2ad020a 0xa844ec460d89f6 0x220460c8723044a)) (q (w 0xbc4175897b12c6 0x22b410d89f10442 0x19a2112c9f500aa 0x1e2446842a1880e) (w 0x8943558221066e 0x2ec110c21b13e2 0xab47018105137e 0x1e26308865e8177))) (q (q (w 0xd461a983510f29 0x1ed2440c3630725 0x278c34d8d0101ca 0xc3c1108909137e) (w 0x3fc0cb8a150716 0x155c36388f1108a 0x26543558ced00a2 0xbac4b182ad1732)) (q (w 0xbc44bd86d50d7e 0x15410d89f1115a 0x285405d4221844a 0x89435586c7108a) (w 0x1afc5cc82eb12c6 0x27c445682f112f6 0x37dc11040bb8436 0x25ec05d89cd0aae)))) (q (q (q (w 0x86c4f888ad05e2 0x339c47840bb80aa 0x2764396854d173a 0x25ec4b18b990176) (w 0x89437382f105d6 0x22b44ca865100aa 0x14610d89f100a2 0x2b9202ac4771661)) (q (w 0xc8c58540bb81d2 0x886019814a8437 0x15ba112c46d0cf5 0xb41e1469b82d6) (w 0x22b611986688f6b 0x1f7a468c3af148d 0x12e246ec0e701c2 0xd1452948f1987e))) (q (q (w 0x32ec24a49638e3e 0x10bc52843b5876a 0x14424bdc5550966 0xf32288c78f1002) (w 0x1d043e383ed13da 0x1e3e30f86ec879b 0x3c23e3c3391b59 0x20066588cb3006a)) (q (w 0x674391852b1841 0x26fe1798024932b 0x2dfc1ca872311d5 0x197c4f549cd8672) (w 0x63c0ce88ea93b3 0x27b665889e893c7 0x155436a805507d9 0xc743c749f18a9e))))) (q (q (q (q (w 0xec41e4879c8f1f 0xce439183948763 0x288e623866893eb 0xe3a523c1ef0b95) (w 0x3362529c70715fa 0x29663858cb50c1e 0x2b9630286031075 0x1096212842f0cbd)) (q (w 0x173a57ec6dd191d 0xf341084b318c92 0x32c444c42118e82 0x1b7417c8710966f) (w 0x2e661e48cdc9707 0x2e7613982710f25 0x308628384f50fad 0xec25becb7d12e9))) (q (q (w 0x25d21d8c3ab0796 0xa82647c71f0e42 0x240426a8511081e 0x6cc0d882de8543) (w 0xfb421684b8881f 0x644e84770002 0x277c4ba8cb312b9 0x24062a3883689ab)) (q (w 0x18c65ac9bf114d 0x336634e85b09977 0x33b62c985e70b61 0x36b64af8a2d12ca) (w 0xd92113c051044d 0x144563436580a2 0x2c660288b18958f 0xcca592c0511649)))) (q (q (q (w 0x1441a0433380a2 0x2b2e0288aca8683 0x30525abc05116ad 0x1445694c1580a2) (w 0x2a9e0288aa695a7 0x29f23e1c0510f85 0x1441f24a7d80a2 0xf8e02883e287cb)) (q (w 0x3a567c051159d 0x1445eb400f80a2 0x2ec60288bb097af 0xa4a11dc0510475) (w 0x14400a429380a2 0x660288018802b 0x3502685c0511a15 0x1445af4d4180a2))) (q (q (w 0x34860288d2096bf 0x2ba2611c0511845 0x14404f4ae980a2 0x436028810c813f) (w 0x1e6a48cc0511231 0x14442c479b80a2 0x29760288a5c90b3 0x36f2552c0511549)) (q (w 0x1446f14dbd80a2 0x267e028899e9bc7 0x2cf26f5c0511bd5 0x2d5c16b405180a2) (w 0x24040f88cba967b 0x229c0cb88909977 0x37e65ac88ca9bef 0xe2a6fec72b0f85))))))))) (q (q (q (q (q (q (q (q (w 0x3c4204e0184de 0x381613b86689c07 0x1bd65ef88470de9 0x2f5a3d4c73f0f51) (w 0x204a423c3391a46 0xa644404e078032 0x2d608980b49c13 0x1b1c4228a150de9)) (q (w 0x218c1f246f58c22 0x22d2431c72b0532 0x382e4f188cb032e 0x380a706c1e116ad) (w 0x16ca701c019002a 0x383e2fa81c50c4e 0x38460d981af05a5 0x384e1b28a5d0715))) (q (q (w 0xeda70ac32d14b9 0x297411d89230dc2 0x27d452f82811672 0xd7452e43b78672) (w 0x2eca4fac395071e 0x27d419683e314ba 0x224406b88de94bf 0x2f462f58bd09767)) (q (w 0x381e00780151c0d 0x385e45380d712b9 0x16e62fa86250b71 0x2c8444780db1131) (w 0x20404186369c33 0x169270dc14b0e12 0x7245e84e1d8c22 0xa1414882269c3f)))) (q (q (q (w 0x20408e82269c43 0x388e199814b028a 0x23dc712c0ff1025 0x38a613d82a09c4f) (w 0x38ae0c8819d11c1 0x89a716c1c91665 0x27d2717c36906ce 0x2202718c19d067e)) (q (w 0x72470d48819c2a 0xd1416882d70d42 0x386e0e08b329c2b 0x3c00c80150035) (w 0x384073883c9c67 0x1b5c26e4e35911e 0x1b5e15a884089bb 0x80205ac2ab0169))) (q (q (w 0x166441d4e37808e 0x38e61ae82268b33 0x920b4c0d102d1 0x2cdc4594e3b9976) (w 0x2a2445f4b379136 0x1a845304e3d9302 0xb4470a81c10116 0x298650082d70296)) (q (w 0x1d44187849318a9 0x22a445786111212 0x22446fb8d0110c6 0x31435788a7112a) (w 0x165c17d83268927 0x1d243c381df0c3e 0x285452486d5092a 0x77e35786c7108a))))) (q (q (q (q (w 0x22d417dc3631b89 0x239408d885290c7 0x218c19b8a01028a 0xf2c15681df09da) (w 0x1eac3e0873b0076 0xe6c3c887450fae 0x1542aa854f08ee 0x382c06a80c9018a)) (q (w 0x283c50a849302d2 0x21145248e3b0daa 0x240436086af0d8e 0x284c23b84b90aae) (w 0x1b0435786c71086 0x1914500880283bf 0x22fc01d876b01f2 0x32406a82ad0e82))) (q (q (w 0x226c47089f102d2 0x155c71d81df12d6 0x1abc36388451492 0x29745bf41df8d82) (w 0x30fa249c337023a 0x23b447183af0076 0x5140d780bd0926 0xcdc3ba82d71402)) (q (w 0x1542aa854f0aae 0x1b5436086c7108a 0x218a249c3990d5e 0x124c25c47ab855a) (w 0x210c5098e3b0f56 0x11dc24d849909da 0x1b0436388451492 0x2d6c2ab8e0b0d5e)))) (q (q (q (w 0xbee15682fa8927 0x238c1d7803b11e1 0x39c71682fb11da 0x38ec23b833701c2) (w 0x15541cc88431426 0x1b04363884500aa 0x155c2a786af0daa 0x126c71d84930f56)) (q (w 0x1b1c4228a4908ee 0x155c48086af0d82 0x384a17dc1df16b6 0x3fc401411d823a) (w 0x28040a2811b0927 0x1eac3b586448f57 0x22fc2ab88e109da 0x39c2494645855a))) (q (q (w 0x22fc715864501c2 0x2d6c17d897511c2 0x38ec23b81df0932 0x211452485571202) (w 0x77e36086af0d8e 0x51217dc6a505bd 0xf2c4ab4493823a 0x32406a87410972)) (q (w 0x27c44218a1308ee 0x1b1c422889912a6 0x3260ef86c10d5e 0x19161c5828d0925) (w 0x18446b085eb12bd 0x1cac07c89651082 0x1bb414081e107ca 0x1b541878c150676)))))) (q (q (q (q (q (w 0x21021f2c0ff11fe 0x4740a3802f016e 0xf941c58645051a 0x126427680ff06c6) (w 0x65c0b488bd0192 0x25744a8889911be 0x38ec23b81df11fe 0x285452485571202)) (q (w 0x1b0435786c7108a 0x107c14b808a8193 0xd9424981410716 0x26545f6408b823a) (w 0x22e29f808b11d6 0x22c4658a6d11ad 0xb5c0d781c1038e 0x29b2045ccaf1c16))) (q (q (w 0x229c44a88b31bee 0x314246808b01a2 0x1a844b18a608117 0x2df445f82d11c56) (w 0x226c4c080d10f8e 0x22e062808b12ea 0xeda08eccb11465 0x225445981478e46)) (q (w 0x32c44ef41df914e 0x23dc07c8e26876f 0xb5c0d781c714da 0xd840f08c4887cb) (w 0x4741db83e51832 0xede05b8800823b 0xf9651989e3091a 0x20fc52e80b914b5)))) (q (q (q (w 0xab44e68339038e 0x277c26a80ff06c6 0x30fa05cc91b11d6 0x5e408784b900b2) (w 0x126c3f082a1075e 0x1db45248a1316c2 0x2114421884b111a 0x24341378297109e)) (q (w 0x27a44fc8b7f0d8e 0x51c6fe89a111ee 0x155c36086af08ee 0x38b40ef85550a9e) (w 0x6bc659893283bf 0x372405b8e268543 0xca460c8a5d03c2 0x2e4150814703be))) (q (q (w 0x1b14045811d07ca 0x24042ab80c90962 0x3e4401408b9c76 0x2b3a05cc99701fe) (w 0x2dc401411d8ed6 0x4741568b6b01fe 0x260447082ad0172 0x155c71d808b1206)) (q (w 0x22044fa408b8192 0x237c0efc723032e 0x25744a8896907cb 0x240471d808b11fe) (w 0x22e41b80c90aae 0x20ea064c7231c61 0x1b84113441f9732 0x135614683648927))))) (q (q (q (q (w 0x51a3a0c3611c71 0x38bc6a741479a46 0x28044ff87ab8682 0x3fc41f47c1855a) (w 0x218e4cb87e181f2 0x20f2440c2f1114d 0x23c64cb80ff01f2 0x24064f48a891199)) (q (w 0xbc44b1c8f11121 0x26562ab8e3b0116 0x22841d78db51151 0x1b0423b84b9078e) (w 0x126c42182f11426 0x21145248477018a 0x265435786c10d8e 0x1c3a4cace3b0116))) (q (q (w 0xf2c25c49cd8c82 0x8024f8c8431426 0x107a519cacf04ba 0x1abc23b86d509ea) (w 0x20da20fc39b0d82 0xbc444c4995932a 0x36d4559879e94b7 0x29b631e879e94c3)) (q (w 0x22e4ca8a5b0115 0x1c7c44d8e29115d 0x22cc1f4806b0e46 0x141c20387530b16) (w 0x2ecc00087370322 0x36c06e8e191c2e 0x2d8424d80d70196 0x27c45248a13162e)))) (q (q (q (w 0x2114421884d1096 0x1abc23b86c704c2 0x22c15c8cbb0d82 0x153c2ab85470a7e) (w 0x1b1425884cd09da 0x1abc23b8a95091a 0xb9404540018d82 0x126c06b88a080d7)) (q (w 0x11dc36388451492 0x404586c10d5e 0x22cc0ef889a8003 0x101e3958ae884c3) (w 0x13361b1872b153d 0x162e395871f1301 0x24ca2cbc59719b9 0x107a2dcc1af0b72))) (q (q (w 0xebc1cc83b10556 0x1542a786c10972 0x1abc23b8a130daa 0xec6175808a8557) (w 0xbac41e441f9142 0x210c155841e8e6f 0x1b0435786c7108a 0x190433042ab8116)) (q (w 0xaae1558000883f 0x1d2415f85971075 0x153c1558787121a 0x285400083990aaa) (w 0x211442186d500aa 0x22c36086af0d8e 0x2254130400188ee 0xec445388910117))))))) (q (q (q (q (q (q (w 0x42ab854700d6 0x641b8cbb004a 0x3362035c2e51135 0x16e449542618c4a) (w 0xafe175889a8557 0x223a1d8c2eb1141 0x165e45988950192 0x16e66b081db0405)) (q (w 0xa64330c7210719 0x20de225856e8ea7 0x3712486c34f1c01 0x210c512870f069e) (w 0x180430286c10d8e 0x181442287d9054e 0x1abc363860308ee 0x1b040008cbb128e))) (q (q (w 0x1f6617588aa8003 0x2a9c4cac2811829 0xab449d49f193ea 0x6bc56b88fe9277) (w 0xb445b687aa952b 0x3e453f47ab855a 0x2c7c4ab4a9f81fe 0x30c442d895f0fce)) (q (w 0x13b418782371552 0x281c04281430282 0x210416f8e2f02ba 0x7a4503c0ff01f2) (w 0x259c0c88a9508ee 0x2a543d58b5b8002 0x264c2e54b7d818a 0x12c45ccc5f11327)))) (q (q (q (w 0x2ece07f800112ce 0x2fd460ccab30b91 0x2eca618c5f10b96 0x1eac5be86a503d2) (w 0x23ca5bec0c5152a 0xc3c472881917ea 0x340416881b711da 0x23d446f8ad7055a)) (q (w 0x235406888b09767 0x38640f4893a98ab 0x1b9c1b68bb316fa 0x24ee00080c50aae) (w 0x229c3d580d11195 0x2a5449d895d11d6 0x24ee2ab8547018a 0x25a45bec71b1515))) (q (q (w 0x2a543d589671977 0x2a2447b4cd98002 0x218c4ae4cdd91be 0x6a431ccdd19b2) (w 0x3fc47880f901a2 0x31415682d3038e 0x22d4068896291e3 0x218c0628e1911e2)) (q (w 0x3142a385571276 0x23c602985ca90c7 0x27ea49dcb630ccd 0x40628a89025a) (w 0x23d43e08a9e99b3 0x31454a8cd90f83 0x33660008c550002 0x1a3c6fbcaa30b45))))) (q (q (q (q (w 0xd3c6d0871113d2 0x2a241a081e105be 0xb4468086c3152a 0x31456b81b7055a) (w 0x35e407c801a9c03 0x2aa45d18bb30a16 0x71c23b86e7190e 0xab4168830f15ae)) (q (w 0x37dc4f44e0b86da 0x22d26fbc68f16fa 0x3446bc801b01f2 0x31ac3888963069e) (w 0x6dc6808e0b1bee 0x380450a8ad7038e 0x1fbc50787f510da 0x1b0c0628001140a))) (q (q (w 0x142c27e88ca9bef 0x19944ef4e0b9552 0x19944754e1391ae 0x3444534e15916a) (w 0x19641bb4e279196 0x199455a8d9311a6 0xda43898e151c4e 0x2b3c0f082df069e)) (q (w 0x37dc7058e131736 0x2854402886d1c02 0x284c3fa87bd141e 0xc3c50287f70fde) (w 0x2a541568cd905a2 0x19663618863018a 0x2d6c35282db1731 0x12c46438bb301fe)))) (q (q (q (w 0x314000896708ee 0x19644b38cbb0cb2 0x62444c4cd98002 0x13f436186f31b27) (w 0x11644ab4df788ee 0x22640c48e018ade 0x1b0c5028a13100a 0x382e4b48b9b12ca)) (q (w 0x12c4709c4cb1749 0x374e3618dd29c2b 0x33644ae8df71c15 0x432c896710c6) (w 0x238232cc6591c32 0xab416887ab066e 0xb7c706880290c7 0xab407f8e2f01f2))) (q (q (w 0x22d4068889099b3 0x2db40e3886319b2 0x3142ab8ad705a2 0x21b43884df7855a) (w 0x382e502834f0fea 0x26040f086d505be 0x1b0c54483370682 0xb7a714c2ad05a2)) (q (w 0x142c1a788bf1c1a 0xab436a86ef1b42 0x32bc45f4e2b861e 0x21b47158b3701a2) (w 0x28143f787f5142a 0xab46fb82d11c52 0x37de36180c5152a 0xd8c1c9899513e9)))))) (q (q (q (q (q (w 0x257446f89e30e52 0x27c24cac5470aae 0x1ea24f1c19d0e52 0x38ae12b89f58466) (w 0x294437786eb05f2 0x38c636a84fd1406 0x25a471cc4cb1ad9 0x374c42f886d1c62)) (q (w 0x4a44ca89e312ba 0x254436184b1091a 0x374e38e8a8a932b 0x37dc4b389951c31) (w 0x2d5a4cac0c5152a 0x19644ca4df786de 0x321c3e046598002 0x24bc23b8a8913f6))) (q (q (w 0x2a7c47a47c18002 0x1442718c557132b 0x1c4c21984db0816 0x21b40aa81510936) (w 0xd540b7877d1492 0x1fdc3f787f5190e 0x2a7c3b38a0511ea 0x38ee361899d08ee)) (q (w 0xda471783411c35 0x15947188e3a9c37 0x26ca718c1290002 0x2924087849b07ba) (w 0x1fdc3f788650eda 0x11dc54f8a0511ea 0x27740c485470d86 0x1f0407388b11c62)))) (q (q (q (w 0x34da1eec0010cb2 0x199623b866509fe 0x1f06219868f1315 0x2f624c5c2cd1465) (w 0x2daa519c6d5063e 0x24bc1568a9f023a 0x423b8a3313f6 0x1e7208ec00111aa)) (q (w 0x7c0898433007a 0x5440aa849b0e26 0x1df4524886d021e 0x1fdc3f787f50eda) (w 0x1d9c502850909ee 0x47447a855706aa 0xf7446a88b102f6 0x267432c84770d86))) (q (q (w 0x13f439e41138002 0x2244475811d8312 0xf7623b8c871766 0x2bf438984db0f81) (w 0xddc0a8815518d6 0x1ef43be8a0f10da 0x5bc3fb87ef0fea 0x2fb466e8767140a)) (q (w 0xf7445989e91342 0x92c0f082df069e 0x1eac0db830f0682 0x34045448ad705a2) (w 0x415684b1152a 0x38dc083424b8d86 0x78416f8e1b04ba 0x20fa1eec2ad0682))))) (q (q (q (q (w 0x6c4009811d1862 0xd3c499821d036a 0xb341ee8895081e 0x39c07084b1068a) (w 0x13de7178dc4823b 0x2a0c2f8858f0b95 0x79c02988e5075e 0x321c27b810711da)) (q (w 0x6dc15684770962 0x784249473d8382 0x204c1d282df0d52 0x124e07f8e2f074e) (w 0x1b6c320863f1bad 0x31ac57e87130d1e 0x1fbc3fa8a0f10da 0x2e6c2ab88af140a))) (q (q (w 0x227445988a91122 0x26c04747ab8d86 0xfb4288875910ca 0x96421983990816) (w 0x55424d871309b6 0x2924436810f02a2 0x1fbc3fa876d0efa 0x5bc3b38a050fee)) (q (w 0x23e36184770aae 0x1b2c367871b0995 0x23dc1ccc5f10137 0x35e41a787ab011e) (w 0x1cf424981070076 0x38b469181b70382 0x384073811d1666 0x1964258848d0496)))) (q (q (q (w 0x4760898129055a 0x92e07082cd07b9 0x173438d8bbd07a9 0x12342f886cb0d9e) (w 0x29f4638809d0962 0xb745d182ff159e 0x2b5c15682d106da 0xab46e28113023a)) (q (w 0xb743b78e2e813b 0x2ff4249cdc50227 0x136e05b80f11812 0xab4258848d013a) (w 0x3c4708409d823a 0x27439ec017001a 0x346a04ec11d091a 0x24078411d8e4a))) (q (q (w 0x169c16f4759816e 0x126c1d789b28b4f 0x38a23b7c7ef1492 0x1eae54a88630aae) (w 0x28143f78a490b79 0x3fc2dec8e10aae 0x1f0636184771006 0x1d046bc84f7020d)) (q (w 0x70415684b10f82 0x12c41258b331c5a 0x240a125c0e701c2 0x4a43d5824b1172) (w 0x16f2125c09d0cb2 0x2db40e386c319b2 0x11dc6808ad705a2 0x12c424684db055a)))))))) (q (q (q (q (q (q (w 0x1d046a744db855a 0xab41688b6d16ae 0x16f61568df689ef 0x2dc2de8c0901e1) (w 0x1cf424684db09ee 0x196404e824b091a 0x8dc2f88202813b 0xf40aa424b847a)) (q (w 0x1fdc3b6877d021e 0x5bc2ab808f140a 0xd2c71786e711be 0xbfc1a7836d11fe) (w 0x564503403d8d86 0xd1c5fc896909b7 0xb6416e836d11fe 0xf601e8898868f))) (q (q (w 0x259c0948477068e 0xd1e32c809d0002 0x3fc46f8355011d 0x97c6b0408f8076) (w 0x23c42085f1143e 0xd2c11386e71132 0x2744b388ff0cb2 0xad4094836d0002)) (q (w 0xb7c125834b8566 0xd1c04e800112ce 0x151c27e807a8497 0x321c46f8b5b12ba) (w 0x78416d833312d2 0x23fc32c84770496 0x44c07a424b813a 0x2fe401e4113816e)))) (q (q (q (w 0xdb447f848d0226 0x8dc6e480f4807b 0x123401e82df0696 0x27412580b70252) (w 0x237a01ec1e90cb2 0x23fc23b8c8709b6 0x9d41bb411385b2 0x299c4af817707f6)) (q (w 0x1a3c26c879f0a22 0x102c31e863f0c82 0x126c389871115fa 0x1ef45248a0f10da) (w 0x28143fb87ef0fea 0x254c23b855700f6 0x25a45cd89650d86 0x502125c00112ce))) (q (q (w 0x5740ac8841010a 0x237c07f80f91c5e 0x19641a781130496 0x27447f800112ce) (w 0x2e6201ec03d0252 0x12c464388df01fe 0x1a94000896708ee 0x22640478b988227)) (q (w 0xf416f86a50226 0x2744b386590962 0xf60f481290002 0x70c01485f1040d) (w 0x237c16f8e2f01ea 0x2dc47f8c870226 0x123423b800112ce 0x23c1cc8968811f))))) (q (q (q (q (w 0x2744b384b1091a 0xf60f4803d0002 0x2572047cdfb0411 0x11dc3328a331976) (w 0x259c32c803d117a 0x385201ec001013a 0x254447f848d13c6 0x151c27f876681eb)) (q (w 0x17c4365872912ba 0x254400089670d86 0x259c01e80f5117a 0xf60008659013a) (w 0x12c405b87591b0d 0x2b3c1a28d01055a 0x27ec4f3892f1c5a 0x3d66808900813b))) (q (q (w 0x38b41ee83451265 0x35c44f241138392 0x2df45cd88ed13aa 0x44c4f487df01fe) (w 0x3d407380e10962 0x2df44f4424b8252 0x3c40f481dc84eb 0x9d42fb8d01016e)) (q (w 0x60c3794275891a 0x23344ea854709fe 0xd1e35c868108ee 0x9d41a385f715b9) (w 0x1ad435c809d0962 0x274125848d0002 0x1a0434186b50d72 0x26a125c48d0002)))) (q (q (q (w 0x92c4d589b50bee 0x1ad435c809d0962 0x35e204dc48d0002 0x275446e85471c16) (w 0x3d407084b10226 0x278c13a40f58252 0x1b2c2fb8a4d123e 0x7c400085651462)) (q (w 0x2dc07a88008497 0x12344f4897713da 0x784567898081eb 0x3c400681dd0b7a) (w 0x340471680b70226 0x12c424680f50bee 0x1ae404e809b0496 0x434086830d6a))) (q (q (w 0x7145bb409b891a 0x2ae448284b2813b 0x25742a38b7110d2 0x257c2fb86cb0e36) (w 0x1ae404d896712d2 0xf434086830d6a 0x172201ec00108ee 0x5dc379409b8c92)) (q (w 0x78c10440f58a92 0x192c33d4113850a 0x78e5678701050a 0x222a125c1871115) (w 0xf243f54275815e 0x2c4c4d94347886a 0xe6638f8d648697 0xf7631285f50b65)))))) (q (q (q (q (q (w 0x89a205c62f044d 0x2b3c6af8c5716ee 0x81e103820b04b6 0x1d4226cc1990715) (w 0x1f142d944db96a6 0x2a0461d45118b6a 0x2c7a32cc6b91836 0x2a4410347019496)) (q (w 0x2b8c1e142078392 0x79414182028e7b 0xbd635c82f48eb3 0x1b4220fcca5083d) (w 0x1f123d5c5f90e32 0x1f062da85b3006e 0xb5c15781c1044d 0x1fae1a087c585a2))) (q (q (w 0x37fa431c1710de5 0x14a400c48dd8c2e 0x2ee424a49018a32 0x295c3478b50920b) (w 0x184435a8495120a 0x218e2a4886293db 0x2dba503c68f1bad 0x2542519c4350f92)) (q (w 0x2b2a526c8bd067e 0x72c1e14a818786 0x2d460ce89f0952b 0x240a0f1c46303c5) (w 0x17ac3e04b538542 0xf725b7c59316b7 0xebc4824b778b26 0x145c2938e02920b)))) (q (q (q (w 0x417188b09767 0x38846b04bb9807a 0xf2c0658210977b 0x12e424d859f084a) (w 0x284c3f3881b16c2 0x6f442a885b10ba 0xebc35e86631212 0x11dc3088baf0a0e)) (q (w 0x10941e583cc837b 0x284c52b88310972 0x37440b881f141e 0x1a3c17a859f0196) (w 0xebc5d78507037a 0x32e30886bd08ee 0x22ba06ec0c505e9 0x6f601e872505c6))) (q (q (w 0x84636a86631141 0xb1415d85990935 0x215442d87e70422 0x11dc17186d51212) (w 0x6f401e831b0d7a 0xb8c45941bd8d86 0x6f41e6c03d0423 0xb8c45441bd9772)) (q (w 0xf22ccc03d0973 0x6f42cc466385c6 0x16661e5879c837b 0x164c3cec1e91731) (w 0x12c444880ff103f 0x2ebe23b8663190e 0x2f666da8053103d 0x8445dc8baf0379))))) (q (q (q (q (w 0x1a1c54641bd807a 0x2aa457c8a048d0f 0x229a57cc4fd0a8e 0x2be20dec1bd0cc6) (w 0x1b0c01e831b0d7a 0x14c1d141bd837a 0x6f60de83cc8cc7 0x36221e6c0f91c49)) (q (w 0x5740a24af983d2 0x32c276830f0c8a 0xf423b83af13da 0x37241598a5c8197) (w 0x449781e905be 0x32c10689e68c8b 0x3fc1b18a9f0c8a 0x27dc497899d0962))) (q (q (w 0x23540ce86c30e56 0x401e86d5176e 0xd6431f8a668197 0x1e14557870d15fa) (w 0x141c27a8a1510da 0x28143b387ef0fea 0x1b5406b86bd0aae 0x23d406589b2841b)) (q (w 0x1cac4fb86c3041a 0x44ce897f1162 0xbd2065c1bd007a 0x25dc587858f0c22) (w 0x3fc2e1881f1732 0x35c0f884770962 0x25f4361820d11c2 0xf44b5889b0e4a)))) (w 0x32e0658729037a 0xebc17a858f0f39 0x277423b84b10c22 0x6458002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,287231409033704604446746714132),(2,12986944724889503997969),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,881448370657337264748827418629),(18,1376296),(30,6235476935654773530676),(36,127558516547719),(39,113260906135695),(40,102266125492391),(42,126035128930346450903801933),(49,1843241),(53,105561236873240),(59,3166850113202627131669033295454382120826470417),(61,4280068014048962846740),(63,12544240884268099248148),(69,8301796028925820272664),(71,70125593671962976278880422),(77,1085495068713148582),(78,9335097462319832473769),(79,58337681405932862709162129),(89,436884902009806879),(90,130869245478019521155596307),(92,7084364968756425949248),(93,8449599696438547423365),(100,9335065917327406284957),(101,5213203257926592046441032162402389),(110,368938776541550601683381928004),(111,9298185900393027739715),(121,116560313417877),(122,35666890761360860284198943),(123,11275280449),(134,9445602249538486378641),(136,136902553690209),(137,8892375574860163776647),(138,1026924081684324520),(142,136905372737705),(144,75564874335441879278280851),(149,1117024657037074513),(150,562997787881906207),(157,1720443782971269151),(163,76472859994756558921998496),(169,62128917192728),(175,35666890770370808922169376),(180,102763306898245296610058265),(202,7221379653189542463486212480466964),(205,4612217496515839189024),(210,130857454837935),(211,1693419988264484917),(212,161631296610310),(213,27112800355),(214,131957302001805),(222,636377348754798118590929870913),(223,14646949005897947717636),(230,12544240880419607183380),(234,810742502202318980),(235,1026915284316102788),(236,136904567210119),(237,1026919682631049348),(238,8560104494653659848837),(239,9335065917327406284959),(241,42540427911502140972838929594485907618),(251,1720563081526624343),(252,309521886338974382107604516944),(259,9335097462316812542088),(262,20771581038279030034064051974093135897),(263,139104932864215),(264,138546787131445),(265,1769972931565568044),(269,4612231011162609066013),(272,66498188942734347585355909),(274,77380144857966263972266129),(275,102266259734690),(277,1031423832416821381),(285,77380587498732848208527522),(291,8744747577974843482260),(293,9150233644883486449689),(294,10551960975468025610271),(295,279807698175895012606894129200),(304,9335183037310225391812),(305,125355601207437),(314,614081130122143145027645145104),(319,111225344864159682557190192),(325,9445818464103182475345),(329,869296994543485073),(335,59155108469967490513573168272642949156),(336,106115020120188),(338,8855301951524280041616),(341,8449491584205611565168),(351,105561236963381),(353,137454323122354),(378,267426484283635822124312592404),(381,15235268774),(384,136904298913985),(409,1139514621251829917),(416,851279847053607069),(419,34155991718737759120728072),(420,42540427911503349861769561325069213852),(421,106394622251642011513487392),(422,990910679573217413),(424,1819512527936544812),(434,869299742987010207),(439,106114818891945),(440,4612122915425703477313),(442,7708226811039982178460666096820289),(459,80273342496835),(460,9335178533710396661980),(463,132502896582792),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(472,8120762421),(474,7221379653189394876021174654615629),(475,9335007370533055725717),(476,1468220762757849094),(481,116561924366468),(482,125358017388676),(486,138549136490620),(487,1648379043718479918),(490,117661570228358),(491,9335065929974743187604),(494,9335137994716478775460),(496,1711436585126035516),(497,1139516821281816738),(498,626465669077009695294452301854),(501,66498779337639292866560134),(502,15053020595190753755202),(504,923326993851793540),(506,71335183677961894102401192),(507,932334193106534532),(509,107598678058756990325727277),(510,986377388634980484),(511,1843368),(512,119860593524899),(515,8892344059557907267741),(517,9335119980315284979874),(519,1556643),(527,945897415690972116777819766831),(528,1540295950257021013),(530,13577312604388730724423),(538,1860048774350102601),(543,102762421323924269040902169),(548,1085485721589112977),(560,2271892347914856037619194541916176),(572,12544308441011691626564),(573,262468981064678267941168398340),(581,981902380739747986),(585,57128312778878877244235909),(587,1531274456545656852),(590,12544222866020157857817),(591,2353009607231375125407684507205652),(602,188022797295686),(604,125351036985397),(605,108313439240333),(614,8892344059558377029791),(618,7121303497298836471967),(619,99136086640974748669124625),(620,7121298999746992775313),(621,63145550647122476797166260155119796292),(622,126035128804232467466305562),(635,869294245227544724),(648,8560320698774942154884),(668,1135030266232471708),(670,299617157098853710880593018912),(687,1139531116677685405),(688,2271899778577775274351287710793772),(697,563016480854884414),(699,9335178524913900683425),(709,1157557610485874752),(710,9445746396616225054880),(712,132504440135849),(715,8301904120814435008536),(716,17614096576439607659686152916426702852),(723,14094114204315623809055),(726,70427898945374174525563028),(732,70126110063690805182537894),(734,869298644079419554),(735,12544348966810663952413),(737,105564323971112),(738,3579060210201176481821),(766,2353026940507877404997256078737476),(771,12987070831177568067609),(772,4362510377),(773,2292182188181463838263381710028846),(774,12986944723789992796192),(784,13429734148748914294828),(785,13429788191944442740780),(794,1135039063399366860),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(802,2497913515382572856656983694193620803849363476),(807,131957436039342),(811,9335097462319832539309),(812,42540427780267195930884305626088489028),(813,136905171443809),(814,136904567357609),(816,9335137974922853712048),(817,109412279795844),(818,35062427829034446907219988),(826,1139534415213011140),(835,309520979644560129890420490272),(838,210013029646387),(841,977398225181523992),(844,4612231011163079073852),(845,12986944728737794744349),(875,810746348211044404),(876,14020088509751603191861),(881,1017933926738911410),(882,138555311210682),(884,12752216230),(889,35666890770370808653692960),(890,30076785510776646253013871270965321820),(896,13023856230184547663945),(905,210014103650366),(906,194071185047614),(907,130857454837958),(921,247610980104290664207699984388),(922,1134999473396129817),(923,657599221734514741),(924,17181909221),(925,1787965337157812228),(926,626467786025566783427304521860),(927,1751958533056086060),(928,106115691282594),(929,107598678076773038304157764),(930,14352044320389790793794),(931,15385147558010427047996),(932,1711436585663037532),(933,37783101282031965672382500),(934,12752142471),(935,3547445),(936,114852565098911132782731356),(937,9335137974922853712041),(938,12987016787982039638033),(939,3318031),(940,1044931332160127121),(942,3547409),(943,14499618272979467206722),(944,8560104498502420471974),(947,35667591746645609616678932),(949,11946811551),(950,3547417),(951,849301824778328026367740493844),(952,117653516066869),(953,3350811),(954,1031427680908943508),(955,3547421),(956,1008926177124515936),(957,2150183033198643116711202311913476),(958,3547423),(959,130307430326404),(960,881448370657337264749968695332),(962,114852565098911132782338093),(963,563016480854868028),(964,111225787599531549473415248),(965,140754200305877),(966,3547433),(967,114852565098911131977130029),(968,14942340130748496445506),(969,1783483730447679532),(970,1819512527466643500),(971,1842030525603495980),(973,869299744060907697),(974,1121520566391873670),(975,15973785769),(976,1724943534777884754),(977,1368104),(978,62871263824369476659413128),(979,708130115659372115452030607389),(980,262462633392378466706752110620),(981,1139547611097399465),(982,3350845),(984,8707908163811694420101),(986,116561924366473),(988,1139532215585316888),(989,11274821685),(990,3547457),(991,3252551),(992,8560320698774942154901),(993,9445818439364506828960),(994,6936791018916199809172),(995,1139514621720789020),(998,4169450589554852831249),(999,1720443784515035223),(1000,1481750805778169960),(1001,124826092304153396034289690),(1002,107598382910851808959569961),(1003,14610298737421724516418),(1004,8121049141),(1005,80273342496875),(1006,756685010740740136),(1007,1026900988382969956),(1008,123155973701728),(1010,12953493679),(1011,3449173),(1013,6678505073937625620628),(1014,1585320401323090000),(1016,12147916837),(1018,3514711),(1020,729663412976517192),(1021,954843394345042004),(1022,231453506592838),(1024,9335007370533055725714),(1025,864771401797632064),(1030,3514721),(1031,37782141889192951520952351),(1033,1134987379439861884),(1034,1080944183911415920),(1036,37783101282028116576272420),(1037,3449189),(1038,12752142511),(1040,1643872141999194156),(1041,1837530228068040750),(1043,1765472634030112814),(1044,963850593599782998),(1046,132506722255023),(1049,15200626083974682902576),(1050,309521886412797393246775394364),(1051,1585381974309847072),(1053,124826092412252981700476978),(1054,80273342496792),(1055,1008886589873487968),(1056,810728206269186100),(1059,77380587534764394274947232),(1060,16644472873),(1064,657604719426961424),(1065,80273342496840),(1067,16643432489),(1068,77378373745327714468077713),(1073,35666890761360860283920409),(1074,3579060207452061696031),(1081,711654512695975969),(1082,1711471770639147109),(1083,603551073906958360),(1084,9445872506202152771741),(1087,14020088513049668231213),(1088,123153423269953),(1092,1589835545956769877),(1097,1878069770868924493),(1103,125352446599209),(1110,111225344837124888237309997),(1115,448172077617814162800445661257),(1116,106115020120092),(1121,9445872513898734166173),(1128,881448370657337257603008897060),(1132,1711436584387518493),(1134,2535581007852476998544656895000622),(1137,711649014467035166),(1144,127558516785287),(1148,99135643833552435346219033),(1149,972894631594926228),(1150,126034501659974905484714052),(1152,1013431426018943123),(1154,2353026940507877405003853953908809),(1155,1117012568181407864),(1156,14020088513050473963580),(1157,127558517047465),(1158,869298092913451057),(1160,12581242474750769070140),(1162,4464535454786058362900),(1164,1139534413736198289),(1166,35062427820024499074736153),(1168,136904298733737),(1169,1031430430090764457),(1171,12618644927384602263639),(1172,940942028867007175288410374204),(1174,12987016787981905879113),(1176,35062427860559644097486873),(1180,9445872506202488479932),(1181,13023910283276955811888),(1188,2535603292888878156238794730913865),(1194,77380587633869427754893516),(1201,815244451218964504),(1206,972894629648474259),(1213,115465033909158333964238927),(1217,106390084249006641368277023),(1219,125358553636981),(1221,5131922579947303091869184766943368),(1223,983027758704023976658424315908),(1225,1044959372726550662),(1226,136348301197342),(1227,99517144924293),(1228,8855464075059792781364),(1229,1026907584580100126),(1231,77379554359460933263442077),(1233,131956697145449),(1239,810742502202318997),(1247,11275280409),(1254,14093861976347406483503),(1260,111230030337156604477898832),(1265,9187491964737729872029),(1272,9445602253386978427037),(1274,269902967459890680502558244892),(1278,2892057),(1279,99517413433477),(1280,846776247090651269),(1281,1720443785051881534),(1282,1540295950055694421),(1283,32519783084352095310304041002267783739944772943908),(1284,940937193163764747767149928516),(1285,210013029818430),(1286,9150431835156351197269),(1287,3416421),(1288,1540284404713701407),(1289,3383639),(1290,3416445),(1291,99135754491495030840434713),(1292,37783285731459402226376733),(1293,309521886338974382107604516896),(1294,37783433323428041827393568),(1295,130857454428326),(1296,1544752266052009992),(1297,7464520988888170655277788430671896),(1298,3383679),(1299,3137917),(1300,37783211921961261162004511),(1301,2535603292889062655211326757535792),(1302,8744567407048492089396),(1303,1157564209166024768),(1304,1157562001754161216),(1305,34155991763777603685130308),(1306,1724945185656176744),(1307,1130533264211607716),(1308,9150310206077084893214),(1309,277332120402534598015944507438),(1310,37783285731459403904360528),(1311,36876591425296876916408352),(1312,4058720597062372016160),(1313,13577880060690827116624),(1314,66497856833789775383339156),(1315,127558517047431),(1316,3416405),(1317,2892117),(1318,9334903780586948034588),(1319,240188780329896536974230421536),(1320,1720443785052012638),(1321,7748514370367727743964418759639134),(1322,8855464092651978825812),(1323,3514709),(1324,484604630923275869447128457227154668429380),(1325,98964167204916),(1326,869296994543542434),(1327,9445872482559229968544),(1328,131956764688553),(1329,14130714927699797540944),(1330,9445872508951536042172),(1331,262470492037476332793191841836),(1332,103366241001619),(1333,117110606307475),(1334,15369314415),(1335,9445818439365111021737),(1336,9445872513898734166197),(1337,990910679707459732),(1338,1153060607123431581),(1339,140754200223957),(1340,9335025395928627650708),(1341,12617949332),(1342,105015844151461),(1343,1116972980930379896),(1344,623994323909329235074583462020),(1345,2353017036080758018233946767392788),(1346,1080989263015518232),(1347,130857454583977),(1348,139100368904340),(1349,17181909161),(1350,309521886338924840862301519904),(1351,1134960438653132824),(1352,127554691555464),(1353,3449209),(1354,8449563661043385049253),(1355,1720439935150547006),(1356,9335052421375286984858),(1357,1044931881915711623),(1358,8560307181376104611974),(1359,136350113235064),(1360,14094852768264153129022),(1361,1135032458745126981),(1362,633901773564598940041336864925),(1363,9445602257235269124253),(1364,1711436585662906428),(1365,1711436585663037500),(1366,115465034201918700304212055),(1367,1720443782971244575),(1368,257515709381291294091886362632),(1369,131957435981998),(1370,86867928686625),(1371,66497856775239681491239059),(1372,3449175),(1373,3137879),(1374,3449161),(1375,999917878962176135),(1376,1139547609352544449),(1377,257520848090832965900962103304),(1378,9664012297),(1379,623994323909329235074650570885),(1380,1720442135985766462),(1381,76171182117838041390874820),(1382,76171182140357687318487176),(1383,1139514621721690274),(1384,63145550647122476797166260155119534116),(1385,1139510223205359764),(1386,1932097572764778528),(1387,12148048020),(1388,7748752081750106455210566913482784),(1389,70126147164364328817426564),(1390,1121523865598214356),(1391,8560081976655388745861),(1392,188022998622275),(1393,9335097462319832735908),(1394,15237542093418975084594),(1395,14428651544),(1396,9445818439363231744157),(1397,1589837746590695486),(1398,810733703222796349),(1399,1026939476591943827),(1400,12987016787982039588881),(1401,1139516820744937641),(1402,1121515609998917656),(1403,137454121795771),(1404,130857454518441),(1405,139100368904339),(1406,1720439935150284831),(1407,139100368904325),(1408,137454121795765),(1409,1139534965237235890),(1410,12544222866021097578525),(1411,96718234826099057001496593),(1412,12987016787982039982112),(1413,4612231011162609123357),(1414,107603142224867673034735684),(1415,1026926273861558336),(1416,1535780805556273184),(1417,12987016787981905764384),(1418,1544788004811014176),(1419,3514697),(1420,9445602257235269116061),(1421,12987016787982039646225),(1422,5192923328738667914020240177209492),(1423,12544240884268099321929),(1424,810733700538114069),(1425,3121493),(1426,633901471333153050184327233708),(1427,13023964332520402362460),(1428,1080989263283986504),(1429,117658348167263),(1430,1026919676791791668),(1431,7748182561631967961472239753764908),(1432,1085491768299217062),(1433,12617949348),(1434,6641476438213530296372),(1435,666600918867148824),(1436,1153060604975915181),(1437,137454121795731),(1438,7121258459652959781012),(1439,636376444237482486235549663284),(1440,1585388575674605662),(1441,99136086609449551411879944),(1442,99136086609449551411879961),(1443,125906699329709),(1444,12986944728738600050713),(1445,257520848017045989605989679112),(1446,98967321321497),(1447,37783433354950489835978772),(1448,9445746381769663594653),(1449,99516742074432),(1450,1080989261941514281),(1451,869298644079460514),(1452,106115020071060),(1453,8449626715834335658133),(1454,1032498818955718821412696924228),(1455,9445602259984048185489),(1456,3481969),(1457,3023201),(1458,75566055071195379098968221),(1459,448172077617814162800781205577),(1460,105557948440601),(1461,103366241173637),(1462,99517749108884),(1463,1031440874243129493),(1464,115461603283137186337923166),(1465,3481929),(1466,9335065929974877429893),(1467,1139543212245196964),(1468,864776896871931929),(1469,1535745066797269000),(1470,139104932864169),(1471,869298093987987615),(1472,12986944728738130296861),(1473,1720439935150301243),(1474,287229897544375165541547147272),(1475,125356406153333),(1476,7121298999746992791697),(1477,1026919679208005684),(1478,963862685005914137),(1479,137454121820307),(1480,1126004373065261210),(1481,8560320698775009263749),(1482,954855485616955417),(1483,136904768676053),(1484,9187496479882229366918),(1485,139104932995241),(1486,14610330271413866733609),(1487,3579091736498750930976),(1488,1153060606586691772),(1489,76169411045732989051043988),(1490,16711876777),(1491,128452648465125391567962148),(1492,4868342870219668506652877137911892),(1493,302093037066762025235068084265),(1494,1044961022799618212),(1496,9445602263832338890897),(1497,9335065932723052249140),(1498,12581242475301330190396),(1500,74959636293042663605313601),(1501,1116996073828696184),(1502,72846340758794059572854917),(1503,1950076232515354632),(1504,14362984647),(1505,9445872513900143747260),(1506,14362632350),(1507,990910679572709523),(1508,12987070831177568526368),(1509,990909030103941189),(1510,9445872508951535780027),(1511,116558702747780),(1512,125907236102308),(1513,1139534415481462938),(1514,99136086640974748803276808),(1515,633901773084789917900367741088),(1516,136904567341225),(1517,4612068869479717904409),(1518,4612068869479717904404),(1519,126035128867289459990429732),(1520,99136086640987943144554504),(1521,3791270980257251462960290220463081835398078470),(1522,2150128559605231334346751075393563),(1523,77378373754336014173970577),(1524,309520677302483314083717840944),(1525,2251609936497372893390938420232236),(1527,107600485893721058859302980),(1528,1080994217999302821),(1529,77380587534779238151790760),(1530,16712081633),(1531,9335178524913699397813),(1532,105565935476894),(1533,136904567210150),(1534,14362591365),(1535,9298023809294114586780),(1536,76169411045732988648333445),(1537,8302007728900404797638),(1538,869298093987987519),(1539,116561924366485),(1540,12617949317),(1541,881516070503235676836121051156),(1542,136353871331448),(1543,1720439935351873598),(1544,549710667370013849059780083844),(1545,103366240837765),(1546,869298643609600157),(1547,74959341208183481526050880),(1548,8855482114752304758950),(1550,1153060608667254995),(1551,15237433993832704917530),(1552,119688268305299409180672066),(1553,1139543209829220512),(1554,64079746868077093224218708),(1555,1720439935486115902),(1556,1135039063399170237),(1557,3481957),(1558,16711983320),(1559,99509896257557),(1561,1657386792460812336),(1562,1724931989905834016),(1563,8781442908838572581009),(1564,188022327492639),(1566,12953469103),(1567,262470492037476336092599304198),(1568,1121528813467664553),(1569,136353871233054),(1570,4612231011162743357471),(1571,1080943078694789144),(1572,12752167078),(1573,1715937986401435752),(1574,1860051523598999634),(1575,1121517267924459668),(1576,8560320698771720708229),(1577,13872496543863466139721),(1578,1116978477548609557),(1580,99136086640974748669059080),(1581,124806717800596),(1582,309520072839564499569741529136),(1583,8449626707038779580580),(1584,1153027620096704575),(1585,127554691563656),(1586,1080989263015518249),(1587,1693419988264484949),(1588,954849988797194324),(1590,114852565098911130903347229),(1591,1031423832416747653),(1592,16040476847),(1593,4501537026575419580447),(1594,864757655955570729),(1595,1017928977191755954),(1596,4612077878328575647773),(1597,4612068869480053448724),(1598,287231409033736142290602426388),(1599,11946737727),(1600,11946811455),(1601,1153060607593251003),(1602,981897982156210240),(1603,562997787680579615),(1604,8855513643250043207849),(1605,9445872497403912102053),(1606,513182367407178999585857060348490175553606),(1607,1157564208629153856),(1608,15369683113),(1609,118210385412126),(1610,14130629332913497563162),(1611,206716307046485),(1612,1711506404651393084),(1613,1711436585461653564),(1614,114857251049340192068108348),(1615,14020088509750529499195),(1616,14020088509750529450013),(1617,1711436585461653596),(1619,1720439935150202927),(1620,13134604256868827963428),(1621,138552894587004),(1622,9335065929974743187652),(1623,869298644079050780),(1624,139101174407316),(1625,139101174407332),(1626,123156577591392),(1627,77380587498735597255950484),(1628,210014640627806),(1630,990910129817288852),(1631,99135754491495030974652441),(1632,115465402830529009944223776),(1633,125352446558249),(1634,1026940575633997924),(1635,99135754568059523376398344),(1636,108312969494662),(1637,99135754568056224505602065),(1638,1585320401322639391),(1639,9445872508950931742893),(1640,4612231011163414446111),(1641,76170185763930494244798588),(1642,65893578449967793822720146),(1643,8117535783463230546077),(1645,851249057170784348),(1647,13134604256868827963460),(1648,16711876713),(1649,981902380337037398),(1650,1153027620096835759),(1651,1153027620096835743),(1652,257520848090832965900827885576),(1653,16711983239),(1654,132506990715076),(1655,1139540462862303419),(1656,1071980970558218406),(1657,117110941851805),(1658,115154464449364470646194244),(1659,1720506457483296862),(1660,77380587633869978248642737),(1661,1130528863346401448),(1662,8412688192243149996164),(1663,107598567378292547061915721),(1664,125906229469332),(1665,37783285731459404239716384),(1666,981901280825409620),(1667,1026924081281597608),(1668,15369314391),(1669,633901773896662832675353378978),(1670,37783211944483109401493536),(1671,37783211944482007742152735),(1672,57126357185280545155973151),(1673,14610298741271156064322),(1674,7859209291242790887558),(1675,210022760693822),(1676,131957436039345),(1678,117110136406149),(1679,136905372475561),(1680,1085473625552068770),(1681,12617949347),(1682,8154415732221310812292),(1683,117110136447109),(1684,1032479775865302696979031826500),(1685,959366236432547868),(1686,869294244891959444),(1687,9445818439364976574609),(1688,72845455265533976401526924),(1689,37783211944464413677051933),(1690,14020088509751603462235),(1692,287231409033736142291944603668),(1693,139104932896961),(1694,1932097572764876832),(1695,66498484090639526938181777),(1696,7859128224801036189853),(1697,66801010733996155004666020),(1698,131957436063918),(1699,37783101282034714451451940),(1700,2454463750953809599533817541165073),(1701,7084310912915574169664),(1702,7674638256168252850309),(1703,104465551450281),(1704,68916889244808478203216004),(1705,2454463750954141640928243824713757),(1706,138555311210687),(1707,119861130461395),(1708,309521886338974382107604000793),(1709,12986944728737324933137),(1710,515044718053547161499015979150),(1712,1044931881915957381),(1713,35667591737635661448208404),(1714,9445872513900143747292),(1715,299617157098894243277373513760),(1716,8855464068462723014696),(1717,13872496543863466238025),(1718,139104932790465),(1719,111225344855152483302244369),(1721,1720437186371412047),(1722,36876591366748432358686752),(1723,136905372664001),(1724,12752167047),(1725,2535593389368158013301776670228512),(1726,8412530547011919970436),(1727,4605264515551255970321735744643434198921101356),(1728,10330505461644010881041),(1729,299616552193190517850470219807),(1730,465525886210949823445525536671426889138180),(1733,8892375604550803300525),(1734,14020088509751603454037),(1735,17181909233),(1736,1121527164670066785),(1737,810701263603138593),(1738,16980582641),(1739,129757943210148),(1740,140754200436965),(1741,136905037226180),(1742,136904567193709),(1743,52896666541324006669254792),(1744,1720443783441211454),(1745,7859128219301800099880),(1746,105565935476871),(1747,4612172460519766794272),(1748,139104932995301),(1749,887308094182588581),(1750,7231934393004308856884),(1751,1261083214357930004),(1752,1589788262325714952),(1753,114852565098911131373150253),(1754,15369552041),(1755,117110136406173),(1756,37783285790007848797380640),(1757,9335137998564367016093),(1758,76473265944715673285705885),(1759,1153060608667254963),(1760,126035128903314407644758076),(1761,119860593524760),(1762,12752142505),(1763,792726454290980997),(1764,792726454291046533),(1765,114852565098911131373051949),(1766,8560068465856640852101),(1767,9445872506202622533789),(1768,1468218013576126470),(1769,139104932602025),(1770,309521886338924840860489351197),(1771,32519705027659348935003224510071125509804759826468),(1772,14610330274165867102252),(1773,12618644930683137146967),(1774,1720439936224288855),(1775,1720563081526566943),(1776,12618104421206981230623),(1777,1013429776952729733),(1778,1022438075987951764),(1779,16644473000),(1780,68915856128044663374594180),(1781,8781695123063431332009),(1782,12876304794493026664514),(1783,2150173130585465956269840052797468),(1784,113945760035719670531948623),(1785,1044959372793684103),(1786,1720428390077095998),(1788,8265010639265696841756),(1789,117661570228361),(1790,8892344059559182352544),(1792,106392113462913993328197664),(1793,981897982156111924),(1794,111225344855152482161532969),(1795,1135026966690889852),(1796,9445818439363701506207),(1798,7121294492298605027490),(1799,1085493419445690537),(1800,12148039828),(1801,1121519466880598185),(1803,1008905279020638229),(1804,98966516178965),(1806,881451091183207301929778053156),(1807,125907236200617),(1808,1085469776657326242),(1809,5131994375935408803559223275454609),(1810,1134994527070748796),(1811,1008892084881104917),(1813,2251617368972795316747496375877660),(1814,125906699329705),(1815,105014904504479),(1817,981897982155915292),(1818,815233455163146264),(1819,792726454291169415),(1820,9335174020763913715905),(1822,7084364957209204359196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc322865d13a9 0x1234265800113ba 0x23ac15c8e170962 0x263445386c3041a) (w 0x1c9c4ed89a9007a 0x406589dd12ea 0xc8c5ed40cb837a 0x32c51889fa8c8b)) (q (w 0x3012065c1bd0002 0x21b43778a03061e 0x58c3f787f5142a 0x1cb43798a050532) (w 0x11dc36186d50a8e 0x13f44bf85650d7a 0x40de803d13f6 0xad453f481f8196))) (q (q (w 0x28c6410862093db 0x25bc1d7831504ae 0x1bac6e587cf1406 0x15443684950dde) (w 0x1fbc3fa8a49142a 0x13f435e8477140a 0x194401e85470daa 0x6f44c085650e62)) (q (w 0x1c9c45740558196 0x151c0a98a3c837b 0x1f3c32a8b4e82a7 0x15a427e84770daa) (w 0x1f8c5248a25100e 0x54c0de4a3d8932 0x54e065881f00aa 0x6f627e84771479)))) (q (q (q (w 0x2f8a51ec3a91b39 0x28cc5f083df007e 0x292423b8aa313d2 0x11643f98b730fde) (w 0x54e0a988b29467 0x329c31186dd1041 0x9fc32f870d045e 0x196c496863d09f6)) (q (w 0x2d84402886d0b2a 0x1fcc50987f51466 0x1d9a117c4590a8e 0x1af406b84fd0a8e) (w 0x6f62a381bc8c47 0x1fce0c3845f0ae1 0x2684502822f1369 0x54c311854713f2))) (q (q (w 0xf440f80550e4e 0x5f458840558196 0x1ba2065cb0509fe 0x1520a9ca5d0702) (w 0x445840558d86 0x188e2208dfa845f 0x207e0008bb912fd 0x235406d850b00f5)) (q (w 0x36e49786bd080e 0x36a410c4631bf5 0x470488f50aae 0x1264525856881b7) (w 0x28ce0cb8e089343 0x142c46a819d01b5 0x28cc47a855700f6 0x36e06b86bd0002))))) (q (q (q (q (w 0x1bac2b4863d0515 0x217c36a85470f9e 0x2894524880714ae 0x11dc06b84990fc6) (w 0xa6406d89dd09fa 0x154000803d0d7a 0x8bc40f800113f6 0x235449789f081b7)) (q (w 0xf400084770c8a 0x207c4fd8055032e 0x832145c001045e 0x27ec4fb899d0d86) (w 0x8bc000828b11ea 0x2772106c0db007a 0x36c4fb820d037a 0xf435e822f01ae))) (q (q (w 0x1b4206dc00113f6 0x154545420d8be2 0x6ec533405581b6 0x6bc0d8820281b7) (w 0xa2e4448b1a8377 0xa0e1478283044d 0x25fc391854713b9 0x402a82e3051f)) (q (w 0x25fa322c03d045e 0x2774391881f85c6 0xf4117800100aa 0x1af423b876e9113) (w 0x35c32286c3140a 0x1dbe000822f007a 0x222c47a829716fd 0x27c60b1818702e2)))) (q (q (q (w 0x7c22c84510ef5 0x126c4f8810f0ade 0x284c3b68a49100a 0x13ec27787f70fde) (w 0x1b0c03d89f7140a 0xb8c4bf8721067e 0x235406b899d0d7a 0x1dbc00fc4770196)) (q (w 0xf411786451112 0x241a065c00100aa 0xf72228c5170a4e 0x1e9a1ccc3990d3a) (w 0x1944d9412f825e 0x1fdc3b6810f0c8b 0xf406b86c3140a 0x297c0b189191116))) (q (q (w 0x23d42ab822f0196 0x2ee44bf892f03be 0x1cca3b7c00100aa 0x126c02c805d00ca) (w 0x1db405a8a49021e 0x281428487f70fde 0x1af423b86c300f6 0x1dbc4ee405981ae)) (q (w 0x1d041c6405d8002 0x126e14c862b016b 0x1c2a145c6c30515 0xa2c27689f70936) (w 0x66444586c30ece 0x24bc52f8163067e 0x13fc03d428b8a8e 0x1af42a3828b11aa)))))) (q (q (q (q (q (w 0x25fc02e828b81ae 0x4065822f1772 0x229a02ec055007a 0x123470940cb85c6) (w 0x17402a871b0962 0xebc5e888a880ab 0x10d4417865e8a13 0x154545805c8e67)) (q (w 0x197c5b1856e8edf 0x1e9e26586cc8ef7 0xe3a3fbc0551515 0x13560cb839509aa) (w 0x132a444c25d0475 0x35b4519c48d00c6 0x15a2525c8970962 0x31343f14aa38e02))) (q (q (w 0x292e3fb8a4a9623 0x226a3e9c1170fa5 0x19c5a14a4b9496 0x19661d7865880cf) (w 0x1fdc58dc2e70049 0xcb41494b439496 0xd8c0c98bb10726 0x12341ff8e3896c7)) (q (w 0x2dc25d7c7f70962 0x151c50287f510da 0xffc3d34bb78d86 0x1e9e3fb84b1091a) (w 0x1a0c35c8bb712ed 0x3140688e3c8fef 0x7646eb8976976f 0x18fc320868f0dba)))) (q (q (q (w 0x35e41a787130e22 0x2ccc40181b700a6 0x22fc3e38afb15fe 0x25ac3b384ff09de) (w 0x25445db8d9512fa 0x283c5258baf1686 0x28143fa886d0fde 0x28bc37385470d86)) (q (w 0x28bc5d787f70f4e 0xebc17a44ef8f4e 0x37236ec9e105eb 0x17a44f08659075e) (w 0x37630185ff08ee 0x337c15e8ae5102d 0x1b0c4f083af05ea 0x11dc35e89ad0bd2))) (q (q (w 0x1c7436586030bfe 0x26b215ec4ef12f2 0xce438e86cb01ba 0x13bc4bc82bd12c2) (w 0xaf6326822681bb 0xbd61538c7f0d19 0x13be258848d15b9 0x19662b280dd0ba2)) (q (w 0x1964346ca2f0d95 0xd9206ec0dd0ba2 0x1966382838d0c56 0x2e823b3c1f11635) (w 0xe46d583c3067a 0x18942f385b10b66 0x3744d947a78b26 0x190431f8a068fdf))))) (q (q (q (q (w 0x1fde57e87130e22 0x27da117c0dd045d 0xf0a503c9e70baa 0x2b960e98a4b9742) (w 0x164c3ba81c90f81 0x17544a689e70eeb 0x22c25a1c5d10bc6 0xa041c64baf81ba)) (q (w 0x2f6e5308741176f 0x35a25f1c2e90049 0x29741044bed98ca 0x17844574a919522) (w 0x32c260dc897180b 0x7245bb4c31818a 0x164c04e8bda96ef 0x16c419c8ae497b7))) (q (q (w 0x164c31287a70b66 0x1e9e2e8894b128a 0x18940e58a4b0b61 0x22a4525c59307ba) (w 0x2f6a572c5d1091a 0x174457289a31256 0x17942ef85d90f4e 0x18944544ae5891a)) (q (w 0x6ec1f186490cee 0x1e9c57288af0532 0x22842f285df0bb2 0x2ebc11785d1091a) (w 0x2f6e403856895cb 0x171427f8a4907b6 0x17162a38477160a 0x2c1645085df115d)))) (q (q (q (w 0x8bc5d78ae50e42 0x4d403c8076845f 0x1e63708b9080ef 0x172a572c25f0349) (w 0x151c60b4b919832 0x1ae4276807a975f 0xb7a60bc9e717e6 0x7a45798c198e82)) (q (w 0x18dc3844c3b855a 0x319606e884898af 0x1c2635caf30e81 0x329e6b08ca5808e) (w 0x255a65dc9190412 0xa640dd4cd985d6 0x33761b1840e8377 0x8ba2dcc1e10b71))) (q (q (w 0x30ea66fc7ef19b2 0x337c179893d1a46 0x337c19c87ef045e 0x7a465d89dc8fdf) (w 0x17544fb82990516 0x27bc02e85d1125e 0x222c2ab80589977 0x24640b18a3911aa)) (q (w 0xa2c4ee8a5f16a2 0x259c632894d1976 0x8bc06e899d125e 0x19241f140598fde) (w 0x28b414c8a4b0cee 0x1b9c47f8b8b12ca 0x1cf4155428b8ba2 0x340d781b5123e))))))) (q (q (q (q (q (q (w 0xbac14542ab8dce 0x17942ef85d90f4e 0x8bc24680590002 0x175400f40598fde) (w 0x2774424894d00ba 0x27bc4b3828f13ee 0x1c843f7822f01ba 0x23a00fc0590e46)) (q (w 0x1e7c0f48ae50c9a 0x23e2c9890b14c2 0x177c4d185d11296 0x1c8400f80010bca) (w 0x7e3f784b100b2 0x2eea02ccbcd1a41 0x73c3a082df03de 0x32cc156892f0672))) (q (q (w 0x2f5c5d78c168517 0xce40f88c310516 0xa2e06e892f003e 0x7c1458c3b1299) (w 0x2812145c0dd125e 0x2a7c47a81711442 0x1a41568c3116d6 0x17239ec3390d86)) (q (w 0x277439e894d1686 0x1c84391828f13ee 0x37424689ef0516 0x7c19c87ef045e) (w 0x1e9c1558c3a80bb 0x17642ef85e5091a 0x252a117c0010ba2 0x8bc39089a30eea)))) (q (q (q (w 0x42f285df0ba2 0x123400f833900ba 0x191c642401f8fde 0x2e845e186770dbe) (w 0xfd42d8823d046a 0x25f431285930b66 0x7c42ed85e112ee 0x7c4b7405d8ba2)) (q (w 0x105c5528348845f 0x16c40e583c30822 0x25dc312859307ba 0x240c2ef85d912fa) (w 0x8bc02e89370ba2 0x7c4bf8001091a 0x17644b7405d81ba 0x3744bf80010517))) (q (q (w 0x7246cb42ab803e 0x25dc3128c75126e 0x25fc00085d10556 0xd2602e80dd003e) (w 0x89c028864d0b91 0x240c36f86e1190a 0x79457282028e7b 0x25dc0e48e2d159e)) (q (w 0x25f42f085d3126e 0x1744481805d0692 0x37400f897f0002 0x1924142867880bb) (w 0xf0c20b84111b7a 0x2741ee85b10396 0x8bc2e288bf0b26 0x323c3128c65126e))))) (q (q (q (q (w 0x42e88903091a 0x254402e80dd12fe 0x79600f82ab12ee 0x44be85df12dd) (w 0x37400f81e512fe 0x25fc63a800083cb 0x25da155c0dd003e 0x411785d916ee)) (q (w 0x24dc0f280dd12fe 0x38b2117c01f0556 0x7242c985b30dfa 0x8bc4be85d312ee) (w 0x1740f282ab126e 0x7c4bf80010ba2 0x176176801f81ba 0x1c2c06ec62b044d))) (q (q (w 0x1c1c34e86e1105a 0x1b7c28f870883cb 0x183c1e385fc845f 0x20b411342ab8896) (w 0x365a1a4c69d0dc2 0x1b8420543dd8bce 0x18b429987028817 0x17163dd801e882f)) (q (w 0x178631e865b12bd 0xccc383840b0e15 0x89c319870a8817 0x8f42db43338666) (w 0x10d431f88328bfb 0xdcc56a46fd889e 0x116413f824f1072 0x1dd60bb886486e7)))) (q (q (q (w 0x7c3d3c2ed1131 0x122a2e2c5c5126a 0x3812061c0c309ce 0x30c18644e796c2) (w 0x2dd2061c2b315ee 0x1b0c6ee47ef8986 0x21262ea8cfe9067 0x1d22432c6bf14a1)) (q (w 0xe7423d47498d56 0xde61bc879a88f7 0x37823cdc6b71b95 0x1aac6b54a2188fa) (w 0x292e3738dac945b 0x1d423c2c6b70f09 0x1acc70e4aa58d5a 0x101e0ce840695ab))) (q (q (w 0x1faa3a8c6b30ea1 0x15343aa47eb9c22 0x1f1669187c48eab 0x30fa57bc6b51b81) (w 0x32c405c4b438736 0x23762ff88dc8173 0x126a305c5ff0c15 0x1ae4541449b8e42)) (q (w 0xed635c83b49507 0x78a1a3c44f068d 0x1a7439e41e38e3e 0x2cbe65c8b2e8e7b) (w 0x35fa37ac6ad0de9 0x243bf4b758d86 0x1a9c25685af07d6 0x14c416886a10e12)))))) (q (q (q (q (q (w 0xfae1a280eb05ae 0x51a2d7c71b0f15 0x1afc0d341478672 0x1bd62e986f4834f) (w 0x35e20e6c3af0399 0x2a246838e351b4a 0x1ae4332888f068a 0xd16453836d1152)) (q (w 0x1b0c23b8b110399 0xffc02e83448ccb 0x132c616405d803e 0x1741ff84b1091a) (w 0x1dba02ec5c5004a 0x3721a2c5d1135a 0x376383870b0dc2 0x1b2a3c5c2e3003d))) (q (q (w 0xd14588c4ef0e36 0x180c36e4b7780ba 0x17442fb876f0bfe 0x2592301cb1108ee) (w 0x180c5bb46dd9b2a 0x1e2c458405d80ba 0x1e2e02e860392ce 0x174588c2ed1161)) (q (w 0x2dbc6804b77803e 0x19944f38b6f8392 0x1742a3848d1366 0x27745bb894d0f16) (w 0x2ebe1ff8b7780ba 0x7841428d61153d 0x2a7c5b5892f159e 0x1744332855711ea)))) (q (q (q (w 0x17400f89ef1772 0x2ddc1ff878b055a 0x1142332c05d1366 0x724716839903c6) (w 0x19944f38baf125e 0x78e5bb805d0f16 0x175401e82ed1299 0x1e2c15c89ef1366)) (q (w 0x22c400f81e313ee 0x2d6c68041e380ba 0x12342c983ff0392 0x78c4f38b770f16) (w 0x2b8c3da405d80ba 0x22ea0f1ce1f040e 0x2a2400f80d105da 0x13fc3794207818a))) (q (q (w 0x81c44786c30a8e 0x81e0628a8908ee 0xe660c18189111d 0x3145448e27040e) (w 0x81e02e85c5003e 0x81a228cb111299 0x298c65c420787fe 0x275c4f5854708b2)) (q (w 0x1b0c3b785ff0c02 0x81c1a284ee8b8b 0x1eac67085c4868b 0x12c424683450996) (w 0x81e1038b7d040e 0x2b3c71081e10411 0x1f121a2ca7b0662 0x81c30144ef959e))))) (q (q (q (q (w 0x1740628a888b8b 0x81c02e8c550b8a 0x81e44f893c80bb 0x227c10385d91289) (w 0xf7411e83f4840f 0x3dc00f45c58b26 0x151c626460380ba 0x1745c580008ccb)) (q (w 0x1dbe02e801f05ca 0x1dbe3b78d090c05 0x1e2e4478e351511 0x22a43d5c5d91141) (w 0x7c00082f10f6b 0x320c113489f80ba 0x37ec6f548bb959e 0xe7e10f8649073e))) (q (q (w 0x298e48f85d9121d 0x247a544c69d0e0d 0x29825adc92b0ba6 0xb9452d4b7784d2) (w 0x25942ef8956975f 0x12342c981e29773 0x72402e80010ba2 0x176301889f0ede)) (q (w 0x78e49a85dd12bd 0x2552301ccc1165d 0x1e9c012476f8dbe 0x24ec2b747a78f76) (w 0x38c2428a78913f 0x237c5b1887a9277 0x15ba5ddc171030e 0x2eec22c80691b62)))) (q (q (q (w 0x25442a3871d12ae 0x1e9c17386dd11fe 0x25642d7895c9777 0x9402e8bbb1636) (w 0xcfc0c0888e9777 0xd8c5b1838f10e2 0x2ec25ebc163112a 0x5d44478871067e)) (q (w 0x58c5eb889102d6 0x1d5c3c14bd7912a 0x94c21881a90122 0x28403381fb0082) (w 0x2d8c4388ac5188e 0x11642f188951122 0x21e2020cbd7115e 0x11f460f40678a62))) (q (q (w 0x190457e8be50c16 0x14b46e184230d86 0x22ac44e84ed0a36 0x223c3098615144a) (w 0x174451860f00ce 0x182c27981328123 0x19041878afd17ca 0x24438586c3086a)) (q (w 0x18543098067111e 0x227444f86690c1e 0x1ddc02e88a31156 0x2d844028a251022) (w 0x226c2a3856f1016 0x263c3c9409188b2 0x33a41d986c315fa 0x2440fa827104e6)))))))) (q (q (q (q (q (q (q (w 0x284c5128abd0082 0x2014404878d0eba 0x151c5eb856f1022 0x11642f488a90372) (w 0x1b2c45788a70bc6 0x1c746ca85af1142 0x225c45588a31136 0x1745dd889d1132)) (q (w 0x192433e40918f4e 0xe44143823a8143 0x2460488de68267 0x89a0d4c42f17d5) (w 0x3a40a5423b83da 0x378c054425380fa 0x16da0adc11f02b6 0xe52218c62d0776))) (q (q (w 0x379a30ac38f1112 0x14c48547578d8a 0x76a3c1c5f10f3a 0x1e4e1018d610482) (w 0x222628d852d120d 0x7da44fc25d044d 0x17345098a250c7a 0x2e7c2b783c7100a)) (q (w 0x37344014ac58a8e 0x21f407f80f91c5e 0x2b140b8818711c2 0x1e0c22c86a505be) (w 0x17c45cd897d12de 0x7a4258897f1206 0x255c22c8ac49777 0xb8c4b386dd0be2)))) (q (q (q (w 0x2eee0f48bbb0312 0x25745f5c2e312e9 0x2a7260bc0911776 0x207c4b34a9d83d2) (w 0x305e0488c1716fa 0x12ac0168cc90401 0xacc52e8dc9099e 0xb7c07c8a9f0d4e)) (q (w 0x24bc0f480ff06c6 0xa6424d867e983f 0x30fe22c89b29863 0x2b142258c310255) (w 0x4ae6e9892f03d2 0x16e403685931539 0xf8c1c281a11522 0x4ac19f833d065a))) (q (q (w 0x277449781e914be 0x1746e989c3183e 0x30fc562412b8962 0x7a4095872113ee) (w 0x3612095cdd313ba 0x168c30986891442 0xa5c10081b70b4a 0x19402f83d91116)) (q (w 0x283c509810f00ae 0x201c40283c90eda 0x1aec2b78b9f1022 0x27dc4d989e708b2) (w 0x4ac2e885ef0bd6 0x307c47a854902e2 0x27bc0f484b113ba 0x374c4b389c3133a))))) (q (q (q (q (w 0x16e41f1412b80ba 0x79414c8c91067a 0x17220f2c7230a46 0x1c1c54486a11912) (w 0x11c4f643d983d2 0xe1454882df1ac2 0x7941ec832d06f6 0x1c8c52f852303d2)) (q (w 0x36122dccdd3125e 0x12dc62c88490766 0x283c5098b731442 0xd1c3b287630ed2) (w 0x26cc4f38065021e 0x17442f785eb13ee 0x155c0b286c30b72 0x246446a88f51116))) (q (q (w 0x270c09580c903be 0x374c4f7899d125e 0x24460b805d0962 0x2ebc17589508193) (w 0x164c0e58b928257 0x184e09580c88b73 0x1a44386863d1bb5 0x289450985470cca)) (q (w 0xe9c1d1890a8ccb 0x38bc0e18c628d13 0x27b607f80f90d12 0x56a5bbcb770f3d) (w 0x1f5a0adc07d0322 0x12dc4c7847d1092 0x284c2a384350323 0x307e20883c4982f)))) (q (q (q (w 0x2ab25e2ccdd1789 0x359c0b888df06c6 0x21ec0b18d809863 0x30fe391891914be) (w 0x30fc4ae85471861 0x2894175896512ae 0x213c421876d1426 0x17bc2f58b870d8e)) (q (w 0x30c60f486c10ba2 0xb7c6b080470dad 0xcb41bd83851522 0x256429181e507b2) (w 0x12c43918a5f05d6 0x1b5a1ecc1e900ba 0x16e43a082df00a6 0x7a42c98db5013a))) (q (q (w 0x2e2c5c386c68daf 0x257433288430dae 0x30c41ec82eb12b2 0x12c40f48613178a) (w 0x324360809100ba 0x3245d7889a8193 0xd3c17d85ce87b3 0x7dc50583c70c7a)) (q (w 0x284c51284b7096a 0x177c0f288ae8c27 0x184c42186c70ba2 0x22540ef88910aae) (w 0x1b0402e88a303d2 0x30c625888990d62 0x69c2ec8c911151 0x229c2a386131086)))))) (q (q (q (q (q (w 0x1b040f488991862 0xf64618c8a10962 0x20f21ecc0910192 0x3fc07c887100de) (w 0xb7c448818b13da 0x11643528775158a 0x228445387831136 0x2e6c5be8dd3115e)) (q (w 0x7a41ec88b10be2 0x12c404880c9112a 0x32607188408123 0x249a1ecc0e3156d) (w 0x1b0c34e86d319ee 0xe823baca13144a 0xeec20080150032 0xbac40f49278782))) (q (q (w 0x1b0c0f48664903f 0x242a61fc5ef156f 0xf9c1d483c71bca 0xeb42cc4c4d87d2) (w 0x184a2ccc3e907ce 0x1d040994c658aae 0xcfc0a582470976 0x4cc0ce84ce8267)) (q (w 0x1c1c34f84ad14f2 0x235419f853100ce 0x12c4175892f1386 0x24406780c500ba) (w 0x2c244d94133903e 0x27c430984bb900a 0x2c6c4ee86c303d2 0x235414789f7067e)))) (q (q (q (w 0x4cc391872105d6 0x244067881f06da 0x259c5d789508267 0xf944ae428f8266) (w 0xf9647f85470aae 0x1b1c62685eb170d 0x255c43d85df08ba 0x27c647f85231232)) (q (w 0x210c4f88e0112b9 0x42c30987c9100a 0x1744ac86c3018a 0x379c08483e503d2) (w 0x259414789670122 0x201441b49f18266 0x25743c98c3f0cfe 0x297c0f286d702c6))) (q (q (w 0x7a42f7829907ca 0x17447f89590962 0xa3c4f88de70e42 0xb8c34641338266) (w 0x374c2f886c51776 0x175c4d541e58266 0x2c6a147cb551362 0x1b0c55041e583ca)) (q (w 0x257c2ea8be087cb 0x1c5b88023003a 0x12dc1e5869108fe 0x284c4a986c3173e) (w 0x202455e8805144a 0x1e2a384590ade 0x254438e833f0c29 0x255c00381630312))))) (q (q (q (q (w 0x257447f88bd0a62 0x1e02e89590b5e 0x1b0c60b85e103ed 0x284c2a3895312c2) (w 0x201c4028a0f144a 0x3342a384590ade 0x16bc4ae800702fa 0x1b744ab805d12b2)) (q (w 0x1e0f280910266 0x380a00ec76b1c45 0x2a2011c51b0a5a 0x12da099c033005a) (w 0x37620f2c54f08fa 0x115433486670c36 0x226a0fbc7d7173a 0x22c46f38baf1862))) (q (q (w 0x13b400e43cb800e 0x288a00ec871111e 0x19c529860f0332 0x153e4578531067e) (w 0x60c0c5801d1259 0x20143528163156a 0x2adc44d8783158a 0x12c42f88dd303d2)) (q (w 0x16bc4538459112a 0x1f4a00ec05d1146 0x7dc23e86db09e6 0x2bf444780d9131e) (w 0x2af45b080410a9e 0x1d745098a25086a 0x2014404880b0f1a 0x1c745eb856f1022)))) (q (q (q (w 0x225c3d385e31136 0x226444e82c5003a 0x11642a386c31156 0x228c1e585af114e) (w 0x22bc04880c500ba 0x365400388a1000e 0x3194421401d8796 0x2465fc82a48083)) (q (w 0x32b206cc7971045 0xae46f341f7878a 0x18942f385c4854b 0xf2e35382de858b) (w 0xa7e23a8695053d 0x333c5448b311175 0x704167454f8672 0x17866a185b68b8b))) (q (q (w 0x19641b286a10b89 0x185619c829914de 0x186e59c805903ad 0x19ea322c6451115) (w 0x222431584670c8e 0x14c1c6854f0e82 0x68453f829d03de 0x32c43e180e501da)) (q (w 0xce453a892f0aca 0x339c5b5861a88cf 0xce430a8cb3055a 0x19663bf84ac8c37) (w 0x12b2333c00b0efd 0x3c00a83a501de 0x18b449384010032 0x1b5e3bf84a68d1b))))))) (q (q (q (q (q (q (w 0x1b6e58d87bb1135 0x1c123aec5311185 0xb4416b86a117e2 0x1f4e5f9852d0946) (w 0x12b2411cd6d0672 0x75a41bc5b7135e 0xce41568cb316d6 0x225e17988a69113)) (q (w 0x1a7c19c8bcb14b1 0x1a1414f49af94e2 0x3761f180dc853f 0x6bc0d98339059d) (w 0x288e178895093e3 0x200a15fc2bf12a1 0x12b407282cd1c6e 0x1c1c69381e1078a))) (q (q (w 0xa141f986df0906 0x148c66789031176 0x19ee638867a94a7 0x321431484691b7e) (w 0x240c45d828514a6 0x294e29182bf199e 0x7de291834d03ed 0x29c40e486a1059d)) (q (w 0x2dc0774a598672 0x171431b893894df 0x148c4aa86a10672 0x255666a81489273) (w 0x249c3468c1d1959 0x10041d2468d8a46 0x2ec34f8417002a 0x249c3468cad1276)))) (q (q (q (w 0x333c45d40bb8a46 0x1a3614d8208882f 0x1b5a49dcb41108d 0x26bc385869f01da) (w 0x211a36bc33914e2 0x1b5a4d7c56b02c6 0xbcc44d46d79276 0x7426786d71277)) (q (w 0x211450786c50962 0x176c363884d101a 0x1b043568547004a 0x251236bc0f7196a) (w 0x22d236bc6d71986 0x90c6ae4aa182fa 0xce46f34b31815a 0xb1259cca651136))) (q (q (w 0xd3c57542c58672 0x58c1c68aeb8ad6 0x2d0647f8c231a42 0x348c0e78d210169) (w 0x1b4c2a38b410bc2 0x2f0c5e6869d0d42 0x13b431286c1058a 0x2f8c01282f31672)) (q (w 0x94179889b0d8a 0xb1665a80f70dae 0xbcc3ab83391135 0x2fcc00e45e1804a) (w 0x2dd44b246d78bc2 0x16842cf81b9080a 0x2dd2202ca251416 0x8a420289e508ae))))) (q (q (q (q (w 0x1a3c382860f0c6e 0x1c446078a0b0da6 0x289465c8a1315c2 0x15a40b18c610a8e) (w 0x2134507880d0ad6 0x2e1c36388451086 0x22a2202c5470d82 0x2b8636382f30d5a)) (q (w 0x2b84426880d135d 0x1b5c276852d080a 0x151c0128bed0d82 0x2542202c2c50bc2) (w 0x25ba36bcbe317e6 0x203436b84ed125a 0x25f435686c7109a 0x1b042f0840512ee))) (q (q (w 0xb1607b82c517da 0xe6e1cd839d0965 0x1d321cec7c71499 0x20f40e784058e82) (w 0x3940768cb3055a 0x379c259c895166e 0x1b9c5f1802505e6 0x23fa162c2c50d8a)) (q (w 0x24ec49b45e19a46 0x32d407b82c50daf 0x144e6f68512858b 0x2f823e3c0490161) (w 0x15a2030c0610766 0x7222bc4570a06 0xf3a4d7c88f07d6 0x1b5a1e7c70d04ae)))) (q (q (q (w 0x3dc2b282c50e42 0x37d45058b74858b 0x203422b874d069e 0x2134114883d144a) (w 0xd416580e51086 0x32cc5708889135e 0x226c4558b37115e 0x1b0436286e71bce)) (q (w 0xbcc44e80f717c6 0x226a165c2c5004a 0x1b9c1658de70966 0x9417985470d8a) (w 0xb146028be301ee 0x1c4a162c02505e6 0xf240c842cb86b2 0x17fc30089d88323))) (q (q (w 0x12ce390861488af 0x2b2230ac2b90039 0x1b1c34186850f42 0x1c3635686c68daf) (w 0x1d4e19c8c6b0ea5 0x1b5a3d0c1c91965 0xb7c1a786131086 0xab416286c103d2)) (q (w 0x16c236bc547003a 0xf924d7c4150822 0x25da1f2ca13144a 0xa14050428b8516) (w 0x1d4c14540a1882e 0x1b5c373801d16a6 0xb142588c91058a 0x1b5c1728b8a93b3)))))) (q (q (q (q (q (w 0x19c467c4a4d93b2 0x8241a2898b0692 0x14c0238bf90b9a 0xab416f868901fe) (w 0x6d454e434583d2 0x133c4b683450026 0xbc444a43459a4e 0x12c41a28a4c92db)) (q (w 0x1b5c2e885650d8a 0x324416289d906da 0x1ba21a2c2c50962 0x1b5a374ca9106ba) (w 0xb1464883451346 0x17f441b42c58962 0x17f63518cac868b 0x1a9c1f1837b1a9d))) (q (q (w 0x20de4f888fe8daf 0x12da4ecc0ed1079 0x1c8c52c447f88fe 0x2b2616288a6949b) (w 0x2b86162894305e6 0x2b845648c3b000d 0x2b26162891b12ea 0x2b220c8c1910969)) (q (w 0xffc162c2c51102 0x18dc5d084ac9103 0x2fdc38582410d3e 0x148c3918339196e) (w 0x2b3c64588ba9593 0x88c10f841695c3 0x294c23180a09673 0x17bc00e85231206)))) (q (q (q (w 0x294e162871f1102 0x67c6b0804b00e1 0x51c14c8a910a9e 0x2ce40288a53106e) (w 0x148c2f7871f199e 0x220400e82b9058a 0x51e63288e08097 0x210c0f885c30172)) (q (w 0x2b244bb86ad0d8e 0x220400e82c50d82 0x20dc61d404b8096 0x2e6440801d0572) (w 0x1b1c42180ff028d 0x25dc40186ad03d6 0x12c07280ed0172 0x12e440801d0d82))) (q (q (w 0xe7a05cc9f11205 0x28620b80a108c6 0x148c66785ef112a 0x17bc05041478e3e) (w 0x1b1a050c71f199e 0x1ab40f489630082 0x220400e86c11152 0x1b1c02088908a9f)) (q (w 0x20f435681e901fe 0x153c07280ed1152 0x106440801d0d82 0x1022a7c1e91891) (w 0x72020c04b05e2 0x268c16284b1028e 0x282025c041040e 0x81c025800714c6))))) (q (q (q (q (w 0xb1429184b11346 0xf042db40078082 0x97c102404183a6 0x1441138049143e) (w 0xac415788030097 0x51e0e482d28143 0x2840a384a10d51 0x2742dc80b90e7a)) (q (w 0x10c42918a4d1c3e 0x742f585930392 0x28600382c51102 0xac4157804b0741) (w 0x2204680801c8097 0x1bec35440b9800e 0x72470f804b0b66 0x38b42c985eb013a))) (q (q (w 0x387c2dc80b90942 0x1c440801d0bd6 0x25fa003c0a112da 0x34f2025c7190e42) (w 0x1cfc3cc40a189da 0x51e176897e8173 0x25fa103c2ed0049 0x1c4a6825f9622)) (q (w 0xac430d84668563 0xac6003892f003a 0x1c1440281ef0ee9 0x2dac120856f14fe) (w 0x151c4448cb302c6 0xce44238aef055a 0x1164258801d099e 0x26cc4ee82b113ee)))) (q (q (q (w 0x1c4a6825f000e 0x20145078c1684bf 0x33a42b783b3100e 0x22c4034817d0563) (w 0x1b0c2a383eb11aa 0x279c2ee89ef133a 0x27744fb8459129a 0x1c4d9801d000e)) (q (w 0xb14588804a858b 0x97e003894d04be 0x29d400e42c59b2a 0x2b3c6408a4e8863) (w 0x22bc44a845904ee 0xab401282ed1142 0x151c36687d3061e 0xb1400e84310732))) (q (q (w 0xbb4453446784be 0x119c30dc9430943 0x1cf654b87f688cf 0x3946d182ed1079) (w 0x7b45678ad31812 0xab46bc840f05be 0x381239fc34f003a 0x28945b08c0f0c16)) (q (w 0x190418888051016 0xdcc37e8a4f0ade 0x1b0c2a3827708b2 0x228445788a9111e) (w 0x94176828f113a 0x741f583990e7e 0xac213bc2c50c36 0x226c1f58b7900d2))))))))) (q (q (q (q (q (q (q (q (w 0x151c1478459003a 0x25dc4bc897d0d86 0x1c7449b896f12d6 0x2012158c27704be) (w 0x151c0f6856f0c26 0x1b343e98acf0d86 0x11640be88231206 0x25bc4be88bf1136)) (q (w 0x10c413b801d1046 0x72158c25f0562 0xac451789751046 0xffc12f82771b2a) (w 0x17541d78d2884bf 0x27ac22c845684ef 0x120426184c08563 0xac615889ac858b))) (q (q (w 0x131c188cba507fd 0x142c45b89ac86e7 0x280469388cf137a 0x38b408289e10fb6) (w 0xffc4b089790b7a 0x249407e82eb05e2 0x27cc1b989ef0d7e 0xe321b9c9cb1156)) (q (w 0xce439182df03fa 0x25e41568c6b1966 0x27bc17582f112c2 0xdcc49283ff041e) (w 0x1f6a0fec9cb1156 0xa640f480fd1ac2 0x1b1c2e885d313d6 0x32e435688691526)))) (q (q (q (w 0x23bc716854d13c2 0x25e408281030b7a 0x1afc17982f1128e 0x4143ed4373924a) (w 0x77462d443181fa 0x10c425f85cb038e 0x115e5d285f103d2 0xce44678d3313e5)) (q (w 0x10c2305c30f066e 0x23bc0b8860b16d6 0x251c17689790206 0xdcc4f782ad08ae) (w 0x1c9c6c7460b9396 0x10c660484308e7f 0x14145288a270de1 0x23bc46789f30a9a))) (q (q (w 0x17fc08183370672 0x181618786010c0a 0x25e41768457128d 0x182c34084310c0a) (w 0x22ac4e5837313de 0x1f644b0437393ae 0x2582218c1fd06e6 0xb8c4bc44579636)) (q (w 0x369c4f986cb0e3a 0x15342f88b97137a 0x115c08188ef02e2 0x115e4f789610bfe) (w 0x115a302cb9b1635 0x7f44eb83730862 0x27e20fec9cb1156 0x9fa1b9c9df0e4a))))) (q (q (q (q (w 0x1034310427f8bc6 0x4ec5138c9c881b 0x12fc5e044318dce 0x115e2e485cb0c8e) (w 0x2f418181370245 0xbc44b8413782ae 0x182e175895a82af 0x228a09bc1370e0d)) (q (w 0xbac451462185e2 0x1dd617589588de3 0x656596819512bd 0x6ce0d981b50d51) (w 0x1c1a3cccd6107fd 0xc0e36f81230606 0x18ac3e9c33d0e15 0x2f4c05e83028fb3))) (q (q (w 0x40c46187230a2e 0xc0e28b87230dbe 0x145c36f8723026d 0x1fde36b8706826f) (w 0x208e4ac805d12b5 0x211e45282eb13a1 0xffc3fb857709d5 0x4dc28b86df0e46)) (q (w 0x8042d581da826f 0x2ff43818ca50412 0xcf41c283e303c2 0x1b7c28b8a71026e) (w 0x67c0cb83030e46 0x4de1818bc507fe 0x13ae44180651349 0x16ae003805d0ff5)))) (q (q (q (w 0x245c3fbca5f07fd 0x4de09b83030e46 0x1b7c28b8a710039 0x1fda09bc1370e46) (w 0x16bc49743038e46 0x7228bc913000e 0x723fbc25f1876 0xffc291872314b2)) (q (w 0xe323fbc5170fee 0xedc658488194ba 0x145c181819d076f 0xf5a181c01d0fee) (w 0x120426187ef01de 0x2e842c6840087af 0xf5c291833f033a 0x245c48984c30cea))) (q (q (w 0x3032200c723002e 0x304228bc9d10fde 0x2ec2ae82c501fa 0x2ee24084c30fde) (w 0x2ec45287a10c15 0x1c8c3d085170802 0x16bc1ff8303026e 0x16bc18188468177)) (q (w 0x22ea162c30312b6 0xce45798c6b176e 0xc0c3918917058a 0x24e2162c52307fe) (w 0xa8419c87531742 0xf5a28bc7230dce 0x145c2008b5101fa 0x1c8c05d82c50cea)))))) (q (q (q (q (q (w 0x2ee1ff8303026e 0xb1610787751385 0xb141ebc0fd1001 0x26dc48988a316a2) (w 0x1c8c18183ff0176 0xacc16c88808177 0xe341868a5c858b 0x13042dd86a88607)) (q (w 0xc3423a8b84861b 0x904101820100ae 0xc0c3a0837f05ba 0x15dc38384ed0afa) (w 0x49452f81630e0a 0xb1409b81df16a2 0x371c12441df8e46 0x1be426083a30386))) (q (q (w 0xc0e34f85750afa 0xc3648382eb1c05 0x26cc200c3af18b1 0xbac4f3888b13ee) (w 0x29245078b73032a 0x145e08787650ed2 0x1e4c10085d100ae 0x374307862f0482)) (q (w 0x1d0416e83030e16 0x1b8452e838d06c2 0x58c48c820f03be 0x1c8c5a88b2114be) (w 0x83c1628a0d020a 0x9b20efc72301fa 0xe8c00784430882 0x149c2ba857d0982)))) (q (q (q (w 0x10dc20a800e8483 0x21ea136c4c10b12 0x19466c42c585d6 0x279a162c645058a) (w 0xc0e28b8b870d72 0x3c314862d058a 0x35842e8826d0aba 0xc32136c60f041e)) (q (w 0x83c13683f707e2 0x9b61208b2102c6 0x822186c5d11215 0xc0a20acd6100e2) (w 0xc3416285911b6a 0x36fc307826d097e 0x78416f86a50482 0xdec1c283e30dae))) (q (q (w 0x2c8407e810503be 0x24640b183d701e6 0x4dc3918b5114be 0x77e10780bb091a) (w 0x2d4c47f82eb125d 0x83c1b686e703be 0x29741c2807883bf 0x1004454407986fe)) (q (w 0x92402b862f1142 0x35846e382010ba2 0x126c45787d10386 0x35846e385d10492) (w 0x70c35f86af112a 0x22c41c6874103d2 0x1e448c8871041e 0x20f43918a5f024a))))) (q (q (q (q (w 0x2ec07e8895020a 0x165c094836d0116 0x90609b86e703be 0xb4450850918b1) (w 0xb240db820100ae 0x213c426874f162e 0x1afc35788af0d8e 0x17bc6b085d110e2)) (q (w 0x78416f8d61054e 0x904187837b07c6 0x246470c820f1162 0x297c09280791132) (w 0x2254082883d0e46 0x2ec24683d701fa 0x165c094836d0116 0x1e609b86e703be))) (q (q (w 0xedc4ad8dd3108d 0x1c8c246891716a2 0x1e603c80bb00ba 0x8ea045c5d10405) (w 0x4962c985cf0362 0xffa09bc3591399 0x174682407980f2 0x1a8c2e741df99c6)) (q (w 0x1a8c260423b8982 0x1ac44ac42418b6a 0x18fc389426d8d5e 0x3f41d042c58a96) (w 0xcb40904303820a 0xe9426041218dc2 0x335c00d430d8746 0x13b427e85050ff6)))) (q (q (q (w 0xdee0008972865b 0x2ca1c2c5f107fd 0x17a42da43198632 0xf5e60a814a876f) (w 0x802059c31b0165 0x30541c744018386 0x17e4367449b833a 0x132c5d28b948a13)) (q (w 0x145e45184b10aca 0x239c4378171177d 0x35e41a783631406 0xb445b580c50ff6) (w 0x228c156833714d2 0x149c58d89588a4f 0x35dc4e286b31752 0x1a428b89711c72))) (q (q (w 0x151c2658ba5127e 0x228c25889bb0aca 0x18c4dc45178d86 0x124c56b45278a2e) (w 0xab44898c09038e 0x3fc07c87fa8927 0x1b541ba44938926 0x271442a882f0c7a)) (q (w 0x17c45be86130b9a 0x244c07889e312e2 0x239c2ab85d50d86 0x41c02981e717fa) (w 0x12c408e89c10926 0x10c45be89c483cf 0x13dc53d8971061e 0x270424988e71226))))))) (q (q (q (q (q (q (w 0x24fc28b89b9023a 0x2dc0f343758a4e 0x145c4dc89bb06ea 0x318a0f3c527127e) (w 0xb8c4b843758be2 0x124e0cb84cc8863 0x13366b082911c5d 0x228c54587290861)) (q (w 0x149c49f85171372 0x31020f3c1e712b2 0xb456644f7898e 0x17400389b88a2f) (w 0x15de31d86788a4f 0x1bfc17f8a7d0e62 0x12d44ad82d105a6 0x2cac2b588051426))) (q (q (w 0x1b2416f84ed17f2 0x35545c7457d8cb6 0x119c16f86cb0b76 0x196c08880bf07f2) (w 0x2a2c02983d50882 0x16265c688a488cf 0xf1c2be8a8b08ce 0x44405f84370992)) (q (w 0x110432d83c5095a 0x14c1ea83ef0016 0x2ad41b680c1016e 0x78c50b40bf81f2) (w 0x25645968957126a 0x6c40da85ca8223 0x256c003882283c7 0x6d40d885ce88cf)))) (q (q (q (w 0xf7631283dc8afb 0x6d40d880131325 0x6d40d785b28b1b 0x16ee31685b68b2f) (w 0x2192305c6990931 0x6bc5d6462d946a 0x16cc31c863b836a 0x344b68a7e8ceb)) (q (w 0x236a33cc013002e 0x20a42a686998206 0x4c00b800d0a8e 0x1be617687dc8daf) (w 0x3400b85c90be2 0x22540da81b10026 0x15bc4028a251a2e 0x22540c484590dae))) (q (q (w 0x1a6236bc96d125e 0x1be234cc6d706aa 0x3400b86991732 0x22540da81b10026) (w 0x5c444a46798cf2 0x2d4c42086b11ace 0xd3c2ef86bf0ae6 0x103c1b188e30a9a)) (q (w 0x5c00986791206 0x2d143ee4699801a 0x17242be85f1078e 0x289455e87130c7a) (w 0x5c42b788051012 0x11640da81b1107a 0xd8c471854d069e 0x24bc33c8903081e))))) (q (q (q (q (w 0x5c009800d0d32 0x19e652185ce8afb 0x6d40d782170ce9 0x13f413b8bda842f) (w 0x2e605c827c8ceb 0x282213ec4590ce9 0x240a33ac3ab0c2e 0x1a6617882eb106e)) (q (w 0x34d236bc2f11005 0xbcc3ee46ff89e2 0x1da63478ba68e47 0x2e422bec57d121d) (w 0x8740da81b10ca2 0x6d62be891b070a 0x29fa0d9c6e50365 0x22540da821d8d32))) (q (q (w 0xe1600680170026 0x1dd62e8821716b5 0x247c10b85eb07fd 0xc3c2be891b1212) (w 0x1aac3638845142a 0x1afc32887751266 0x340da8a7f070a 0x24cc36a8013002e)) (q (w 0x85e15c85e1070a 0x182a1c2c2f114fd 0xbac44a457d8d5e 0x6d453f82171082) (w 0x6d60098017001a 0x20f210bc4c70981 0x40c471460b85e2 0x1e4e2f886888eeb)))) (q (q (q (w 0x1be637c87a1836a 0x1c4c31e85f10b8d 0x1f460da83a3074e 0xe1233ac5070ce9) (w 0xfdc1f88dc30df2 0x29fa37cc1b507fa 0x17a42f587238e46 0x99432747ef907a)) (q (w 0x29fa132c5cb0b8e 0x1f743fbc83d05e6 0x1314255480183d2 0xab45ab82d09103) (w 0x1b9438e838c9113 0x1aa408a82cf046a 0x230e1568b571a0e 0x20044618b1b1081))) (q (q (w 0x32141d281ed03d2 0xd3c1f883fd0df2 0xfdc13287ef107a 0x19441d381b50746) (w 0x230e58d883c9003 0x230c3c982eb14fd 0x21023c9c1b5107a 0xd3c40087931892)) (q (w 0x196c47c87de9003 0x1c4c3e8863d0fba 0x20144048a25157a 0x214c3fd84590ade) (w 0x15340b8830d098a 0x40c41e88e30ac6 0x20040da83f707fa 0x24c60a47d18aca)))))) (q (q (q (q (q (w 0x1f4418087789187 0xff41fb86f9190a 0x38ca3e8c1b507e2 0x31406882d1066e) (w 0x9942e887869233 0xfdc1d183a70ca2 0x247e3e88a7f036a 0x1de43fd84c3094d)) (q (w 0x247c276832d0a16 0xce419b88130036 0x32141d283a1061e 0xfc41fe83f70df2) (w 0x2b2c662491f836a 0x249632885d10ba6 0x1fcc4718b5f10a1 0x1de4396832d0a9a))) (q (q (w 0x203437c8c850ca2 0x1aac363883d109a 0xfc449285730d7e 0xe9c1fe83a107ee) (w 0x200440987d114fe 0x7a41ff4939836a 0x1c3c31e85cf1272 0x24943638843144a)) (q (w 0xe9c40986d50d56 0xff41fb83a30742 0x1afc40081b507e2 0x3212492c7d114fe) (w 0xff41fb86f900f2 0x1be649281b507e2 0xe9c38886d31601 0x29fc35f8801074a)))) (q (q (q (w 0x1dd2400c1b50fa2 0x1be43bc88010a9a 0x6d41fe83f107ee 0x19442e882648df3) (w 0x6d41fb83a3074e 0xbcc71687dc9003 0x20043868cc5107a 0x1f4453f891f0d7e)) (q (w 0x6d41fe83f707e2 0x1be637c88691526 0x20062a681711acd 0x210448fc2eb1b85) (w 0xff43e88a7f0df2 0x1be60da83f107ee 0x12645a787690fd1 0x1fe60da87f88ed3))) (q (q (w 0x13b42828d2b0959 0x24e62f88264924b 0x251e3d080630fb9 0x87c638812503ad) (w 0x34ac6db8d4116da 0x9924a6c2ad1c66 0x36c24b1c25f0bd2 0x24942568b13018a)) (q (w 0x5f44b188130a76 0xe9c328894d0252 0x1e843ee80690746 0x1fe41d083a5107a) (w 0x251c3bc86f919c6 0x6d41fe83f107ee 0x1b942f48cfa8a77 0x194415686a904ca))))) (q (q (q (q (w 0x1e841d283a3074e 0xff437c853b03be 0x77e0da83f707e2 0x291229dc6b51291) (w 0x91e12385b7047a 0x7342d282c71251 0x1af45248a0f142a 0x24e43ee45a5875e)) (q (w 0x1e8611a8c5e8ef3 0xfc41fb82e71b85 0x77c42081b507fa 0xe8c1d386510ef2) (w 0x299a0efc1b507ee 0xc5c1928779883e 0x34ac49cc50d09f2 0x184448484ed095a))) (q (q (w 0x10d470f87df154a 0xe841cb87db0daa 0x177c00087fb074a 0x210c5128845142a) (w 0x204c516884b16c2 0x1be467186c10b56 0x6d41fe83f107ee 0x21043fc81df14fe)) (q (w 0x29fc17987dd0f26 0x17ea1cbc83d03be 0x16ae2e785c703d2 0x17ee02e86b513f5) (w 0x1e5c46e83250dd9 0x1a3c34189048f27 0x24e448447f98d22 0x184436a87491be2)))) (q (q (q (w 0x210c5128845142a 0x1baa482c84b16c2 0xbc445249398ff2 0x252628588b6928f) (w 0x12524a6c5db0d8d 0x1ae45248a0f11a2 0x1a362fc868c91a3 0x12aa4b1c06d1535)) (q (w 0x10f405345ad8b5a 0x1c9c6cc443d8162 0xa1e1438c1492db 0x264e2a2844d173d) (w 0x22024d1c4811101 0x22062408039006a 0x26b62e384450981 0x37124f1c3d11805))) (q (q (w 0x27ae0f48a910566 0x280605b80bd0281 0x3522504c4e5024d 0x6060c086ab0a0a) (w 0x28361ee8a9519d9 0x80a1dbc593076d 0x3942544a178532 0xd345374a2f890a)) (q (w 0x145426184a9146b 0x151c6864a43890e 0x10e42098e02948b 0x1194701443989be) (w 0x9ac04c44df88d6 0x9ae3fc853a8133 0x254229dcbe502a1 0x744b44a4d9ada)))))))) (q (q (q (q (q (q (w 0x294e08188de949f 0xd3c46f854d1481 0x1a9431e8dc50206 0x7a425f890b0b9a) (w 0x25446c985f114b3 0x293c4ad89691ba6 0x297e4ab896508b2 0x40608080fb0619)) (q (w 0x297e2f88a5f0d9d 0x127421f83a91495 0x365452f4a6389fe 0x1b744b44a5f92d2) (w 0x34ec4a846dd8ca2 0x11645a58b2d05da 0x13fc36e89650bc6 0x24d44ab806912d2))) (q (q (w 0x29c645e817d14be 0x293626282ed1499 0x256253ac00901dd 0x256c4b48a71149a) (w 0x226452f8935149e 0x29c652f87a6949b 0x13b406281991639 0x1f3447e819510f6)) (q (w 0x29244af89650bc6 0x1dfc0334195941e 0x120429884a7069a 0x1fa3e6c71d098a) (w 0x1c2c2768b130212 0x292440581950c1e 0xe745f087cb16e6 0x1c7444c80690252)))) (q (q (q (w 0x24d436e89650bc6 0x1f344ac86b914be 0x256c5268a7112a2 0x257c4b48957149e) (w 0x1f344ac8b2d0cb6 0x293c4ad89690cb6 0x4265388951149a 0x9e4370885910f5)) (q (w 0x20e4307827f0e0a 0x1ae43e58b17032a 0x1f344ac8111165a 0x4a41ce88ff12be) (w 0x254438e8899149a 0x293c4ad896914e2 0x259422c8a5f126a 0x42431e89570dba))) (q (q (w 0x29c44a8871d0e72 0x664697410992d2 0x118c2348e028223 0x25741078968832b) (w 0x16bc41142798212 0x4244ae896904f2 0x9e6591843e8213 0xffa13fc4f707fd)) (q (w 0x1a2c24a44639242 0x216c38787e708d3 0xd3c3a386ef10ce 0x1b541ca8393061e) (w 0x16be59a891c89ef 0x145a36ec29715bd 0x72c2d985b50832 0x145e2a68a528833))))) (q (q (q (q (w 0x25743a3c54712b6 0x82a3e6c96708c6 0xb4664814b070e 0x208e004800b0066) (w 0x2e942628de50f39 0x208c1c4820a8f3b 0x3a43ce802d1992 0x141445e8a8b0be2)) (q (w 0x18444ac81f909da 0x42436a86b304fa 0x257468f896508b2 0xe26004800b08c6) (w 0x257c2fb85930831 0x347c08486e70712 0xea42348b708713 0x20146cd8a49144a))) (q (q (w 0x15a44af860f100e 0x13f435a827d03f2 0x11a622c81090daa 0x28943a88b7112bd) (w 0x24b44038805142a 0x17de36181090daa 0xecc02f85d507d1 0x2af45b88d8512be)) (q (w 0x20245098a25086a 0x1b544b08953100a 0x13c428086c308b2 0x2e623cec1090bee) (w 0x1443ac83c50b52 0xcec1958c150106 0x46c1ec84ad0286 0x258c0ef848501c6)))) (q (q (q (w 0x5c443d88df052e 0x1e742b78d5b02c6 0x17dc2768505117a 0x25645cb895b1132) (w 0x116408488ff08d2 0x25943e683890be2 0x259c231895d1a3e 0x1fe40f98a2a83bf)) (q (w 0x11642f184fd1a8e 0x30d20f9c6110d66 0x153427b871302c6 0xd8c3a088df052a) (w 0xcae27e88ff069e 0x36e42b5868b0e01 0x2ba445e438989fa 0x15341c4816302d6))) (q (q (w 0x16bc44c438991fe 0xe4c58c8193117a 0xcac1c4866f11be 0x23fc0f98b2d12ca) (w 0xcae35985950c7a 0x17b44b284590f11 0x256c3e7886b16c2 0x25741958959098a)) (q (w 0x174431e810908c6 0xcac39c895e8657 0xcae49a86cb0d9a 0x257c0f98d8f12c9) (w 0x42453b89590cb6 0xcac49a846312ba 0x5c408688de8657 0x1e746ad856f10f6)))))) (q (q (q (q (w 0x17dc28288bd1132 0x151c6c7896508b2 0x257447f832b12b6 0x30da086c10908c6) (w 0x27c195cc1503da 0x18f41ad82f70526 0x1b541b687cf0e22 0x64217bc3630d86)) (q (w 0x283c55c8abd00c2 0x2eac17b886710d2 0x25844a9895f167e 0x178c36a836d11fe) (w 0x17dc28288bd0d86 0x237c084872712ca 0xea4307834485ef 0x2f8432f838b08ea))) (q (q (w 0x2af45b0826f096e 0x21a44358be91572 0x196c5b885930c7a 0x1ebc46f836305ee) (w 0x1d7c43d816302e2 0x1e741a38d5b0ade 0x25844a9889900d2 0x116449a85e30daa)) (q (w 0x13c428084ed0d86 0x25942fb84fd12b2 0x118c4ae810d0e4e 0x4143e842f78212) (w 0x313c1a688bd01c6 0x1acc0fc84ed0a0a 0x1204616895f167e 0x256c2348959098a)))) (q (q (q (w 0x42436a836d05ee 0x434393896508b2 0x25743a3846312ba 0x4364b381df08c6) (w 0x1ee2a386b500f5 0x13f435a84771a71 0x436086895683bf 0x256217bc3a91345)) (q (w 0x1924592434588d2 0x178c1398668868f 0xe2634a8cf484e7 0xa1e55382871761) (w 0x16614483e300b1 0x2dc25484e31675 0xff21ecc5930902 0xa640f480fd1ac2))) (w 0x2102231c8ff0256 0x11a66f985b901fa 0x255c2f289350ba2 0x23acb8b0b26))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,287231409033704604446746714132),(2,12986944724889503997969),(3,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16980017239),(15,139094060081216),(16,881448370657337264748827418629),(17,9335047913926496256052),(18,1376296),(30,6235476935654773530676),(32,8707894651364685815941),(36,127558516547719),(37,1157564208629350464),(39,113260906135695),(40,102266125492391),(42,9482387620504831451221),(44,77380587593330981445443746),(46,16979255381),(48,812122821762991257833175326725),(49,1843241),(51,9445872506201683009693),(53,105561236873240),(59,3166850113202627106908418604445470220431294481),(60,16980385985),(61,4612122918174616887316),(63,12544240884268099248148),(69,792726454291169385),(71,1080991469287424169),(72,8855301951524279926928),(76,1076473571243581574),(77,1085495068713148582),(78,9335097462319832473769),(79,58337681405932862709162129),(80,1932165742687141920),(89,563003284097769503),(90,9445602263833278513314),(92,262462633281657466569179332624),(93,139103321989204),(95,5050857321971706349257379367362612),(97,75566202618122521378521275),(100,64381941429492603098791988),(101,123151745294389),(108,33854018603818425759678508),(109,17614319690372888063741565640496234533),(110,77380587593326033643094178),(111,9298185900393027739715),(121,116560313417877),(122,35666890761360860284198943),(123,11275280449),(128,8191327264454925869188),(132,136901278269492),(134,106114952658996),(136,9445818439364976550033),(137,8892375574860163776647),(138,1026924081684324520),(142,136905372737705),(144,76471679389624492671361171),(146,1071982618684637356),(149,105565196853273),(150,562997787881906207),(151,86441664509200697687007261),(153,7674732831760427630725),(155,14093861976347406360607),(157,1720443782971269151),(163,1116998268757549081),(169,9482495745932913852578),(171,954868682239672345),(173,68007944125088694094856325),(175,35666890770370808922169376),(180,102763306898245296610058265),(192,309521584181288440345229762577),(200,484618917385840316845448570179328858931204),(202,8892344073304956895284),(205,4612217496515839189024),(210,130857454837935),(211,206716307046453),(212,2251609936497299083896645445173292),(213,27112800355),(214,131957302001805),(217,1135026966959177891),(218,1335409),(221,1085495066498506915),(222,37783212016542352371523604),(223,14646949005897947717636),(230,12544240880419607224340),(234,810742502202318980),(235,1026915284316102788),(236,136904567210119),(237,1026919682631049348),(238,8560104494653659848837),(239,37782510954693660795731988),(241,15570878627),(242,188024407941207),(243,9187505485976468881481),(249,37783101282034714451451945),(251,76472970819351584565772492),(252,309521886338974382107604516944),(254,876630),(259,11274821657),(262,140754200232105),(263,139104932864215),(264,138546787131445),(265,1769972931565568044),(267,9187491980683735875782),(269,4612231011162609066013),(270,76473708409852867841654809),(272,66498188942734347585355909),(274,77380144857966263972266129),(275,102266259734690),(277,1031423832416821381),(279,1139540462795194525),(285,8781650096964708647078),(288,574473397422916649530787659940),(291,567044850418962585529831628948),(293,9150233644883486449689),(294,10551960975468025610271),(295,279807698175895012606894129200),(297,66498779238544706290983045),(303,1139536064345866327),(304,9335183037310225391812),(305,125355601207437),(306,1080991469086032070),(309,309517654655852345189689081929),(310,116560313131125),(313,111225344855139287552073769),(314,614081130122143145027645145104),(315,126035128889805808591347785),(316,115153910974974218081640473),(318,37783101282034715055530057),(319,136905372737751),(321,837766848812695697),(323,9445602249538553487505),(325,1026926276277772352),(327,131956697014313),(329,869296994543485073),(335,881479806750249125659288428580),(336,106115020120188),(338,16644374581),(341,4807448595150206818313201607319620),(344,1657456611449176161),(350,1076474122878681250),(351,105565196853312),(353,137454323122354),(354,1720437186572705854),(357,1720435537103675423),(378,210017861746739),(379,1121514519010639941),(381,15235268774),(384,136904298913985),(385,118210721759364),(390,67103352950414751847989380),(392,16711950552),(396,436884901539864605),(405,589317796344299399177403867281),(406,4361203391989789400602839052197981),(409,633901772789696058665725083805),(416,851279847053607069),(418,616558219273895778871977517108),(419,633901471333126026384050086060),(420,9335183037310224924834),(421,106394622251642011513487392),(422,990910679573217413),(424,1819512527936544812),(434,869299742987010207),(439,106114818891945),(440,4612122915425703477313),(441,9482761497890326970464),(442,136900540399752),(444,106115691356337),(445,7896071221203576725568),(450,9150242659781671657497),(452,115154464449364470646071364),(459,80273342496881),(460,85768417058849),(461,1540295950055694403),(462,1139514613868953628),(463,72846340884915190708404393),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(472,8120762421),(474,881516070503235683983752314957),(475,136904567193764),(476,1468220762757849094),(481,116561924366468),(482,125358017388676),(485,14161526950),(486,138549136490620),(487,945896811228062308912536862783),(490,117661570228358),(491,544751954376560335575319740556),(492,8449595192839054729363),(494,139104396026020),(496,1711436585126035516),(497,1139516821281816738),(498,227055460081726),(501,139102516584605),(502,15053020595190753755202),(504,923326993851793540),(506,71335183677961894102401192),(507,932334193106534532),(509,107598678058756990325727277),(510,986377388634980484),(511,1843368),(512,6494033129601170997381),(514,869292596161429639),(515,1085491218207752349),(517,77380587539282836839481501),(518,13429734148748914237484),(519,1556643),(522,8560081976655522955398),(523,77380587593326032837787810),(524,76171182117838041390588037),(527,945897415690972116777819766831),(528,1540295950257021013),(530,13577312604388730724423),(536,954868679756390425),(538,1860048774350102601),(540,1004424226965717044),(542,7637744768020833730696),(543,102762421323924269040902169),(548,1085485721589112977),(552,136350717116481),(555,1085495068713492646),(560,2271892347914856037619194541916176),(561,40047699434331361470155438725064458265),(563,1139528365549494324),(564,574473397570486097420116893748),(570,7933059317379904643124),(572,12544308441011691626564),(573,32039670540121858879045636),(575,1540295950055694355),(581,981902380739747986),(585,1085491218207809695),(587,1531274456545656852),(589,77379554359468629844836509),(590,12544222866020157857817),(591,2353009607231375125407684507205652),(592,123151745294377),(601,76473450290563068531589279),(602,188022797295686),(604,125351036985397),(605,124528509545861449134096416),(614,596757223680508376757923209349),(618,77379554359467529997664415),(619,99136086640974748669124625),(620,7121298999746992775313),(621,63145550647122476797166260155119796292),(622,126035128804232467466305562),(623,8302016732799110881332),(627,128452537784660947901095977),(629,954842291477094409),(631,9334867748498441519252),(644,136905372663977),(648,8560320698774942154884),(649,2515281262251981731506388558430236),(651,968372882441494580),(659,1139533859148005463),(668,1135030266232471708),(669,3189150858733464753756798055739965689267740701),(670,299617157098853710880593018912),(679,12752167081),(687,1139531116677685405),(688,2271899778577775274351287710793772),(697,563016480854884414),(699,5111763979158803083382923770331308),(702,841837010110502034875311685652),(708,117659019165761),(709,1157557610485874752),(710,15571009699),(712,132504440135849),(715,129757943210147),(716,29961965646353279914391515904291907012083186728964),(722,8458074322377402419127344983253045),(723,14094114204315623809055),(725,9150666055327692898502),(726,8597155632980245651604),(732,1044961021926908037),(733,9335083949870273822884),(734,869298644079419554),(735,12544348966810663952413),(737,105564323971112),(738,846776247694762153),(752,12617801780),(765,1116958686137999445),(766,9335074942122001604804),(769,63477776509003255348965008553082716192),(770,1139547611096064025),(771,12987070831177568067609),(772,4362510377),(773,657599221734514753),(774,12986944723789992796192),(777,1860077913488736343),(778,16979255349),(781,123156577386561),(784,116556353404993),(785,131406002446473),(790,37783396506511534508015710),(794,1135039063399366860),(795,1080994217999302828),(796,1135039063399170220),(797,127558718431395),(802,1116971880478351369),(807,131957436039342),(811,9335097462319832539309),(812,71637267518373420260819076),(814,136904567357609),(816,9335137974922853712048),(817,109412279795844),(818,15238055531265024335959),(819,130307430326419),(826,940937193163764750515459170377),(828,911192180528506421730907848784),(829,77380144848943668400619695),(835,309520979644560129890420490272),(836,8560050447608498405508),(838,9187564009137426800776),(841,977398225181523992),(844,139099160649753),(845,12986944728737794744349),(875,7084207323526202335257),(876,14020088509751603191861),(877,12886278197),(878,8560158537849054044293),(881,1017933926738911410),(882,138555311210682),(884,1044941227764793480),(888,116556353404981),(889,35666890770370808653692960),(890,448179029088864419654016999516),(892,968354193227153521),(894,4169432582853663203376),(895,14020088509751603503195),(902,1693419988264484965),(905,210014103650366),(906,194071185047614),(907,130857454837958),(913,9150341745570678341657),(921,279807698323500486546141339721),(922,1134999473396129817),(923,657599221734514741),(924,17181909221),(925,1787965337157812228),(926,34897321284553198907828764710588942595021013811231),(927,16712081601),(928,106115691282594),(929,107598678076773038304157764),(930,14352044320389790793794),(932,1711436585998581852),(933,37783101282031965672382500),(934,12752142471),(935,3547445),(936,14020088513050473963612),(937,9335137974922249576610),(938,1585329197751197713),(939,12080971897),(942,9445872513898264404125),(944,8560104498502420471974),(947,3557105689),(948,20771540461079818391499963724577669140),(949,11946811551),(950,3547417),(951,77380587588826833874542796),(952,117653516066869),(953,3350811),(954,968354193227153438),(955,3547421),(956,285879952133892016286159076835422305820011334675677228),(957,279807698323500492044639010848),(958,3547423),(959,130307430326404),(960,881448370657337264749968695332),(961,136904366014633),(962,14020088513050473570349),(963,563016480854868028),(965,1139510220519866392),(966,3547433),(967,114852565098911131977130029),(968,14942340130748496445506),(969,37363872916020383205422857533858124810202204454941),(970,1819512527466643500),(971,1842030525603495980),(972,1044958820420599941),(973,14020088513049064284205),(974,58657236079693292034048798136591613977),(975,15973785769),(976,1031448572636569773),(977,1368104),(978,62871263824369476659413128),(979,12080971841),(980,262462633392378466706752110620),(981,66527500738584),(982,3350845),(984,8707908163811694420101),(986,125352446599192),(988,1139532215585316888),(989,11274821685),(990,3547457),(991,3252551),(992,8560320698774942154901),(993,9445818439364506828960),(994,846776247426293908),(995,574472490211862930269817372807),(999,1720443784515035223),(1001,9445872506202152771757),(1002,107598382910851808959569961),(1003,14610298737421724516418),(1004,9445872508950931841197),(1005,80273342496875),(1006,756685010740740136),(1007,1026900988382969956),(1008,123155973701728),(1010,12953493679),(1011,3449173),(1013,815247201408360596),(1014,1585320401323090000),(1015,1049464617057697924),(1016,12147916837),(1017,12987016787981905371153),(1018,3514711),(1019,1116972980930379817),(1021,954843394345042004),(1022,231453506592838),(1024,299617157098894243275963883545),(1025,864771401797632064),(1030,3514721),(1031,37782141889192951520952351),(1033,1134987379439861884),(1034,1080944183911415920),(1036,37783101282028116576272420),(1037,3449189),(1038,12752142511),(1039,136352327180313),(1040,8892344071105933795465),(1043,1765472634030112814),(1044,963850593599782998),(1046,132506722255023),(1049,210014103625815),(1050,309521886412797393246775394364),(1051,139101174259764),(1053,124826092412252981700476978),(1054,80273342496792),(1055,1008886589873487968),(1056,810728206269186100),(1059,136353803845685),(1060,13134590742770001485897),(1064,657604719426961424),(1065,80273342496840),(1067,16643432489),(1073,35666890761360860283920409),(1074,1720443785253339230),(1081,711654512695975969),(1082,1711471770639147109),(1083,603551073906958360),(1084,9445872506202152771741),(1087,14020088513049668231213),(1088,1121514519010779269),(1092,869294245563089044),(1097,1878069770868924493),(1099,123153423269929),(1103,860289795288826018),(1110,111225344837124888237309997),(1115,448172077617814162800445661257),(1116,106115020120092),(1117,77380587498728999716487330),(1121,58337644395336281235792015),(1128,1032473428561973810413603160100),(1132,1711436584387518493),(1134,309519165997544756919495245870),(1137,711649014467035166),(1144,127558516785287),(1148,99135643833552435346219033),(1149,972894631594926228),(1152,1013431426018943123),(1154,62642404902181773957577158608607002653),(1155,1117012568181407864),(1156,14020088513050473963580),(1157,127558517047465),(1158,869298092913451057),(1160,12581242474750769070140),(1162,4464535454786058362900),(1164,4422075386554587787901693809860629),(1167,981897982155628597),(1169,1031430430090764457),(1170,527425932573040667241065750621),(1171,1031444175731146949),(1172,940942028867007175288410374204),(1174,12987016787981905879113),(1176,35062427860559644097486873),(1180,7707625169460289840142740357816393),(1181,105561236963369),(1187,117655865049153),(1188,448172077617814162799975800861),(1190,13872496543863466139689),(1194,36558191927280464109599749622318907532),(1201,1044931881915785351),(1206,136905372770497),(1213,115465033909158333964238927),(1217,106390084249006641368277023),(1219,125358553636981),(1221,5131922579947303091869184766943368),(1223,983027758704023976658424315908),(1225,3579060206902843064352),(1226,136348301197342),(1227,99517144924293),(1228,8855464075059792781364),(1229,1026907584580100126),(1231,77379554359460933263442077),(1232,287231409033736142291944996884),(1233,1121514519011033236),(1238,70126036438865539956859078),(1239,1044961022799651021),(1247,11275280409),(1254,14093861976347406483503),(1260,7859128208856238309400),(1265,1013428677844287695),(1269,1044941229174104200),(1270,8560149530649665200264),(1272,139101174407331),(1274,269902967459890680502558244892),(1278,2892057),(1279,99517413433477),(1280,846764701413171340),(1281,1720443785051881534),(1282,1540295950055694421),(1283,9150666049822886010953),(1284,995397782834733202),(1285,210013029818430),(1286,76473450484244243673612457),(1287,3416421),(1288,1540284404713701407),(1289,3383639),(1290,3416445),(1291,8892375584755768672420),(1292,37783285731459402226376733),(1293,309521886338974382107604516896),(1294,37783433323428041827393568),(1295,130857454428326),(1296,1540295949854367775),(1297,864790092622233625),(1298,3383679),(1299,3137917),(1300,37783211921961261162004511),(1302,13872514559911377379401),(1303,990910679572979859),(1304,277331515939669825596911108140),(1305,119311373606953),(1306,66498890031626628566843541),(1307,1130533264211607716),(1308,9150310206077084893214),(1309,277332120402534598015944507438),(1310,136904566480965),(1311,36876591425296876916408352),(1312,4058720597062372016160),(1313,8302021239699488014492),(1314,37783211944482009554321440),(1315,127558517047431),(1316,3416405),(1317,9334935305787561246772),(1320,1720443785052012638),(1321,118209580007454),(1322,8855464092651978825812),(1323,3514709),(1324,4706056359010641786709590806003744),(1325,98964167204916),(1326,869296994543542434),(1328,131956764688553),(1329,56497321716180916115766363700710318105),(1330,9445872508951536042172),(1331,262470492037476332793191841836),(1332,103366241001619),(1333,117110606307475),(1334,15369314415),(1335,98966516703364),(1337,990910679707459732),(1338,810733704834072711),(1339,140754200223957),(1340,9335025395928627650708),(1341,12617949332),(1343,1116972980930379896),(1344,623994323909329235074583462020),(1345,257522057164249056065618214932),(1346,1080989263015518232),(1347,130857454583977),(1348,1153060608063275196),(1349,17181909161),(1350,309521886338924840862301519904),(1351,1134960438653132824),(1352,8560158547195238596744),(1353,3449209),(1356,9335052421375286984858),(1358,1044959372726575238),(1359,136350113235064),(1360,5829873742162616893465),(1361,250093207855174734044971270217),(1363,9445602257235269124253),(1364,1711436585662906428),(1365,1711436585663037500),(1366,115465034201918700304212055),(1367,1720443782971244575),(1368,257515709381291294091886362632),(1369,131957435981998),(1370,86867928686625),(1371,1860114200795029591),(1372,3449175),(1373,3137879),(1374,3449161),(1375,999917878962176135),(1376,1139547609352544449),(1377,257520848090832965900962103304),(1378,8560036901071528525856),(1379,623994323909329235074650570885),(1381,76171182117838041390874820),(1383,1139514621721690274),(1384,63145550647122476797166260155119534116),(1386,107599010140684363212816420),(1387,12148048020),(1388,7748752081750106455210566913482784),(1389,70126147164364328817426564),(1390,1121523865598214356),(1392,77380587498728999716429986),(1393,9335097462319832735908),(1394,127558718202031),(1395,14428651544),(1397,57730709423630616875466784),(1398,810733703222796349),(1399,1026939476591943827),(1400,12987016787982039588881),(1402,1121515609998917656),(1403,15385147560759206117436),(1404,130857454518441),(1405,139100368904339),(1406,1720439935150284831),(1407,139100368904325),(1409,1139534965237235890),(1410,131949516365848),(1411,96718234826099057001496593),(1412,12987016787982039982112),(1413,4612231011162609123357),(1414,107603142224867673034735684),(1415,1026926273861558336),(1417,12987016787981905764384),(1418,1544788004811014176),(1419,3514697),(1420,9445602257235269116061),(1421,11274723353),(1423,12544240884268099321929),(1427,13023964332520402362460),(1428,1080989263283986504),(1429,117658348167263),(1430,1026919676791791668),(1431,945823066605464832448760651820),(1432,515044718533180521813973803150),(1433,12617949348),(1435,666600918867148824),(1438,7121258459652959781012),(1441,32039854985043498058178566),(1443,125906699329709),(1444,12986944728738600050713),(1446,98967321321497),(1447,37783433354950489835978772),(1448,9445746381769663594653),(1451,869298644079460514),(1452,106115020071060),(1454,1032498818955718821412696924228),(1456,3481969),(1457,9445872482558760181905),(1458,75566055071195379098968221),(1459,448172077617814162800781205577),(1460,105557948440601),(1461,103366241173637),(1462,99517749108884),(1463,125908309942441),(1465,3481929),(1467,131956764827817),(1468,864776896871931929),(1469,1535745066797269000),(1471,869298093987987615),(1472,12986944728738130296861),(1473,1720439935150301243),(1474,287229897544375165541547147272),(1475,125356406153333),(1476,7121298999746992791697),(1477,1026919679208005684),(1479,137454121820307),(1480,1080991469085769894),(1481,8560320698775009263749),(1483,136904768676053),(1485,139104932995241),(1489,76169411045732989051043988),(1490,16711876777),(1493,302093037066762025235068084265),(1495,12080586817),(1496,9445602263832338890897),(1497,9335065932723052249140),(1498,12581242475301330190396),(1500,1080962874736451636),(1502,72846340758794059572854917),(1503,1950076232515354632),(1504,14362984647),(1505,9445872513900143747260),(1507,990910679572709523),(1508,12987070831177568526368),(1511,116558702747780),(1512,125907236102308),(1514,99136086640974748803276808),(1515,9445872482554397073432),(1516,136904567341225),(1518,4612068869479717904404),(1519,126035128867289459990429732),(1521,11275280437),(1522,2150128559605231334346751075393563),(1523,77378373754336014173970577),(1525,1008911876090142745),(1526,1080989266169765993),(1527,107600485893721058859302980),(1529,77380587534779238151790760),(1530,16712081633),(1532,105565935476894),(1533,136904567210150),(1534,14362591365),(1535,9298023809294114586780),(1536,76169411045732988648333445),(1539,116561924366485),(1540,12617949317),(1541,881516070503235676836121051156),(1542,136353871331448),(1543,1720439935351873598),(1545,103366240837765),(1546,869298643609600157),(1548,869292596161462434),(1549,1080956277666684952),(1551,125358352932996),(1552,119688268305299409180672066),(1553,1139543209829220512),(1554,64079746868077093224218708),(1555,1720439935486115902),(1556,1135039063399170237),(1557,3481957),(1558,16711983320),(1559,99509896257557),(1561,1657386792460812336),(1564,188022327492639),(1566,12953469103),(1567,1860119148597354583),(1569,136353871233054),(1570,4612231011162743357471),(1571,1080943078694789144),(1572,12752167078),(1573,1715937986401435752),(1576,8560320698771720708229),(1577,13872496543863466139721),(1578,1116978477548609557),(1579,626473226597592430477972045996),(1581,124806717800596),(1582,309520072839564499569741529136),(1587,1693419988264484949),(1588,954849988797194324),(1590,114852565098911130903347229),(1591,1031423832416747653),(1592,16040476847),(1593,4501537026575419580447),(1595,1017928977191755954),(1596,4612077878328575647773),(1597,4612068869480053448724),(1598,287231409033736142290602426388),(1599,11946737727),(1602,981897982156210240),(1603,562997787680579615),(1606,513182367407178999585857060348490175553606),(1608,15369683113),(1609,118210385412126),(1610,14130629332913497563162),(1611,206716307046485),(1612,1711506404651393084),(1613,1711436585461653564),(1615,14020088509750529499195),(1616,14020088509750529450013),(1617,1711436585461653596),(1618,9664798852),(1619,8560081976655522955401),(1620,13134604256868827963428),(1621,138552894587004),(1622,9335065929974743187652),(1623,869298644079050780),(1624,139101174407316),(1625,139101174407332),(1628,210014640627806),(1630,990910129817288852),(1631,99135754491495030974652441),(1632,115465402830529009944223776),(1635,99135754568059523376398344),(1636,108312969494662),(1637,99135754568056224505602065),(1638,1585320401322639391),(1640,4612231011163414446111),(1641,76170185763930494244798588),(1645,851249057170784348),(1650,1153027620096835759),(1652,257520848090832965900827885576),(1653,16711983239),(1655,1139540462862303419),(1656,1071980970558218406),(1657,117110941851805),(1662,8412688192243149996164),(1664,125906229469332),(1665,37783285731459404239716384),(1667,1026924081281597608),(1669,633901773896662832675353378978),(1671,37783211944482007742152735),(1672,57126357185280545155973151),(1673,14610298741271156064322),(1674,7859209291242790887558),(1676,131957436039345),(1678,117110136406149),(1679,136905372475561),(1680,1085473625552068770),(1682,8154415732221310812292),(1683,117110136447109),(1685,959366236432547868),(1686,869294244891959444),(1688,72845455265533976401526924),(1689,37783211944464413677051933),(1695,66498484090639526938181777),(1696,7859128224801036189853),(1698,131957436063918),(1701,7084310912915574169664),(1702,7674638256168252850309),(1704,68916889244808478203216004),(1705,2454463750954141640928243824713757),(1707,119861130461395),(1708,309521886338974382107604000793),(1709,12986944728737324933137),(1710,515044718053547161499015979150),(1712,1044931881915957381),(1713,35667591737635661448208404),(1714,9445872513900143747292),(1715,299617157098894243277373513760),(1718,139104932790465),(1719,111225344855152483302244369),(1721,1720437186371412047),(1722,36876591366748432358686752),(1724,12752167047),(1725,2535593389368158013301776670228512),(1726,8412530547011919970436),(1729,299616552193190517850470219807),(1730,465525886210949823445525536671426889138180),(1733,8892375604550803300525),(1734,14020088509751603454037),(1735,17181909233),(1736,1121527164670066785),(1737,810701263603138593),(1738,16980582641),(1743,52896666541324006669254792),(1744,1720443783441211454),(1747,4612172460519766794272),(1748,139104932995301),(1751,1261083214357930004),(1753,114852565098911131373150253),(1754,15369552041),(1755,117110136406173),(1756,37783285790007848797380640),(1757,9335137998564367016093),(1759,1153060608667254963),(1761,119860593524760),(1762,12752142505),(1763,792726454290980997),(1764,792726454291046533),(1767,9445872506202622533789),(1768,1468218013576126470),(1770,309521886338924840860489351197),(1775,1720563081526566943),(1779,16644473000),(1780,68915856128044663374594180),(1783,2150173130585465956269840052797468),(1784,113945760035719670531948623),(1785,1044959372793684103),(1788,8265010639265696841756),(1789,117661570228361),(1790,8892344059559182352544),(1793,981897982156111924),(1795,1135026966690889852),(1798,7121294492298605027490),(1799,1085493419445690537),(1804,98966516178965),(1810,1134994527070748796),(1813,2251617368972795316747496375877660),(1814,125906699329705),(1815,105014904504479),(1818,815233455163146264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4427bc2f31269 0xf0425580351132 0x12041ec81051082 0x24d4179889887b3) (w 0x129c20e85b10bd6 0x12041ec8e03124e 0x17ac6f343d98b26 0xf641e889ad0b53)) (q (w 0xf662c984810d8a 0x5c44b2845914b1 0x16bc07d88de8b5f 0x17ac6f985b91082) (w 0x255c44c895d0eae 0x3ee2c983d90986 0x164c07d85e708d1 0xf6644c80fb89ee))) (q (q (w 0x1cea04cc4470131 0x2ee202dc05f00b6 0x1c5c5c5446988da 0x40c23344f78ba2) (w 0x1945df884e8b5f 0x1afc63381670b73 0x22f470c887b1132 0x148c295846512b2)) (q (w 0x10ec21b84f712ae 0x178e1ec8b868a57 0x2a4c63386c712b2 0x112c2a685691012) (w 0x257421b84f709da 0x1afc233843b0a56 0x13dc2d788de89ef 0xea41d78a4a89ef)))) (q (q (q (w 0x255c23783df0ca2 0x24d2295c3c70896 0x2e2c2f28625141a 0x2dcc29545af92ae) (w 0x10e453184c10fd2 0x2574011895909c2 0x255c701851f117a 0x2ecc209846f0ca2)) (q (w 0x1b1423784d10b5e 0x2ecc44c802308ce 0x2662233c41309ee 0x13de08285d108c6) (w 0x13dc0e586dd08e1 0x23fc07e810507fa 0x104c29a83f90ba2 0x4ac3628de708ce))) (q (q (w 0x10844ad44719132 0x15c44028a1308e2 0x25644ae84ed0896 0xe2c46181608843) (w 0x23fc6f3829706c6 0x25440b888df0d8a 0x22640c3887b0312 0x14d4272842102c6)) (q (w 0x119c21c85390826 0x2e120b0c6bf12ba 0x226470c817900ca 0x25940ca8519117a) (w 0x1aac27689570bbe 0x11a443d846712d2 0x25644ad847702c2 0x65423188988843))))) (q (q (q (q (w 0x164c49a89651be6 0x255c5c585e50bbe 0x5862e881610842 0x58428a81951771) (w 0x15a455b88048843 0x255c2f289350a8e 0x25742e884ed0896 0x58423a895b0842)) (q (w 0x213440687ec82c3 0x16a44af44218d8e 0x254c35185c7120a 0x259436386c512c2) (w 0x43c06284ab0d56 0x5e403284d70752 0x137c21d843710f6 0x149428a88bd1c06))) (q (q (w 0x44ac84130af2 0x213458b884f0eda 0x40c4ad86c10d8e 0x25a4355896502c2) (w 0x118e4ab889908ce 0x2034231892d12b9 0x256c36086c7109a 0x58435584ed0206)) (q (w 0x255c233896912ca 0x2c9c07d895e88c7 0xfe42b8895b0a6a 0x257423781711b06) (w 0x1aac20984ed0896 0x119c4b4896502c2 0x3ee23188df1132 0x1b1411d81e91bcd)))) (q (q (q (w 0x31c2cc895e8477 0x43c510879f019a 0x22f43b68a13162e 0x213c421884d07fe) (w 0x1b044ac86c70a4a 0x5b411d895b0002 0x10dc232887b00ca 0x25844a984230876)) (q (w 0x58435584390896 0x255c44c846712d2 0x3ec2bc846311be 0xa5c66d8394818f) (w 0x11cc17989350256 0x3ec2bf8581018e 0x58420984ed1132 0x2262063c46712d2))) (q (q (w 0x213458b83e700ca 0x1afc26086c7078e 0x13844ac800112b6 0x6544ab887b0a2a) (w 0x10e4225857908da 0x58423389690d56 0x179c3d840cd818e 0x183c1d48b2d126a)) (q (w 0x1d241ef8cbf0202 0x5c450a8b1711be 0x1b1c29e8845109a 0x13041e388990d7e) (w 0x13444ab86ab11fe 0x31c4ae895909c2 0x13b421c896902c2 0x104c29a86c50896)))))) (q (q (q (q (q (w 0x226207dc0cd08ce 0x65628e88bd02fa 0x112443d81871131 0x153446f81951c06) (w 0x14f4426880d0ad2 0x13b422586bf0d8e 0x31c0b086ab0826 0x119c4b480cd12ba)) (q (w 0x1b0421040c781f6 0x13b422580c712b6 0x3344ae81610d56 0xffa063c46712d2) (w 0x15fc0638967041a 0x115a066c95d0af2 0x237441340fb83d2 0x327c3758db30426))) (q (q (w 0x1c4c340843304b2 0x285451281551406 0x204440388050efa 0x1b542a683550ada) (w 0x1204260416194a6 0x2a2c3d34195898a 0x31c086895112ce 0x201455b8b4c841b)) (q (w 0x62422584ed0ae2 0x1b240868951019a 0x83610680c712ce 0x31c08682ed12a1) (w 0x8ee5d289348427 0x31c4b3820d0426 0x65429a420d9132 0x65620983f9086e)))) (q (q (q (w 0x134c4b0895302c1 0x65470184ed0212 0x2544106895b0826 0x1b9c2258439021a) (w 0x159406389670212 0x25440668d93019a 0x259a063c0c7021a 0x24442be40cd8256)) (q (w 0x166390805882c3 0x6562a681710add 0x1c42106c29d17cd 0x1a2c6334213879e) (w 0x20245248a93163e 0x9662ec856b100e 0xf7c1f4803f0771 0x1bac7158864807f))) (q (q (w 0x210c17c8a15144a 0x1b1c2b98787108a 0x2be21dcc6bf0daa 0x2194501863d069e) (w 0xf3e35f8805144a 0xf9e2c985eb1be5 0x25621f4c34f0ae5 0x66445e84ff197a)) (q (w 0x371c10080b11992 0x3f4420806f1b92 0x1c8406e441389da 0x23fc282896901bb) (w 0xfa44b4442189da 0x66460a8c230716 0x104c0f08421117a 0xa7436288ff1bce))))) (q (q (q (q (w 0x13f423b886287d3 0xa7439582248827 0x1afc2a68d52844b 0x43418887308843) (w 0x4243738a770d8a 0x10cc28487a68867 0x10ce362810d12a2 0xc0a064c0e90191)) (q (w 0x1b1c5c384ab0782 0xc0e23a848111fe 0xf6621983d912cd 0x64c0c68aed12a1) (w 0x58c2b5854d11be 0x2c414e812a831b 0x21ec0168033031a 0x1e1c1d48ccb078a))) (q (q (w 0x257c36a875112ca 0x4cc0c9812a831b 0x15ac2a688df012a 0x14c401188bd02fa) (w 0xf1443d818d12d2 0x31c1ec89571996 0x211450a847509da 0xc0c426880d162e)) (q (w 0x259c35f889912ba 0x8e53983a90866 0x2d22063c17d0771 0x63652981338a9a) (w 0x203401184af09da 0x22644ae8303109a 0x8e21989670d7e 0x1454701848113c5)))) (q (q (q (w 0x23ec24084a90046 0x20340c640238902 0x1afc35586c7109a 0x1484296895d12d2) (w 0x259c23a889909da 0x624063418d8866 0x1b1c426880d0ad6 0xd6a063c6bf0d56)) (q (w 0x95c5c18a67063a 0x1ecc36a871114a2 0x67c3d2429d8f22 0xd6e08280c88607) (w 0x28d21dcc9050d8d 0x8c240835b031a 0xf6628280c6831b 0x202454985e30d8d))) (q (q (w 0x129c27681330873 0x40c53788df006e 0x4a401186bf0902 0x2264219896708ea) (w 0x10ec1ad88bc8877 0x14745b2435b8046 0x11260088a748877 0x115e2ad855d1c05)) (q (w 0xc0c36385b910f5 0xa421b89570d56 0xc342608969005e 0x379c09580bb01fa) (w 0x120424688ff02ca 0x3144b384751132 0x380c52981290892 0x8c21989670d7e))))))) (q (q (q (q (q (q (w 0x6341ad895d08ae 0xd6c4ae81291486 0x22f455f80c8805f 0xd6c4ae8457005e) (w 0x8e2408023031a 0x259c35f84750871 0x2592017c023098a 0x4cc225845907d2)) (q (w 0xbc2a6812b032a 0x259c23a8957020a 0x130c4ae8899098a 0x356a05dc8df0046) (w 0x2ec2a6887b005e 0x255c44c810311be 0x8e01184c312ba 0x32f2017c6ab1555))) (q (q (w 0x285449440bb8782 0x9a432740c9941e 0xcc20d83c2831b 0x18443a181cc8607) (w 0xd6e5078a49075e 0x1fea1e0c2f11385 0xfa605b8029008e 0x289450986c315b1)) (q (w 0x227a219c5470ade 0x1b1a21cc2ff046e 0x1afc14681c10116 0x244c2a781e90e82) (w 0x1b1a045cb6f130e 0x18844b844498d82 0x115a045c08b08af 0xdd410089c3052e)))) (q (q (q (w 0x115e0e381e900de 0xbc416b85bd12e1 0x213c3b6810f018a 0x2b5a045c9130116) (w 0x71c0f485f103ba 0x13ac0bc808a83bb 0x71c07388a3118e 0x265c44181dd1386)) (q (w 0xbfc599445788ae 0x239a141c9130506 0x16f407c897102de 0x270c04582d70ff6) (w 0x17c402b83e900da 0x244c14182030402 0x22e45181e90a9e 0x2cca141cca50401))) (q (q (w 0x244c04582830872 0x22e22b81e90a9e 0x26dc141c1e71349 0x2dc3fd810507d3) (w 0x22c0e481c70f8a 0x244c2a7843904ba 0x1d044b888a30782 0x153c489808b0382)) (q (w 0x60e0c18dd48117 0xe7c1f784370aed 0x1a946a082850b22 0xe7e2fc8b971b22) (w 0xb3a1e0c6b30dfd 0x115e0e785b3048a 0x118e2c981cf0a21 0x1aa418280b714f5))))) (q (q (q (q (w 0x30615685930182 0x164c0f68457044d 0xc160608017055a 0x73c2d9824505a9) (w 0x115c638822688af 0x30418285c9016e 0x3061568593002e 0xc160e987c118dd)) (q (w 0x172c13281ef07ed 0xab42c983050cc6 0xdc441f44678182 0x1fec41488031026) (w 0x89c2458c7686e3 0x1f0431383f905aa 0x240e985b307aa 0x34009837088d3))) (q (q (w 0x198c523837088df 0x11bc1568593060a 0x7bc47843718182 0x24aa238c59308df) (w 0xf760d781b507ba 0x11c431283a10b61 0x164c1ee830508ce 0x231223ac0c1055a)) (q (w 0x12ae4b788e518f2 0x29fa260c47506e1 0x134e40187dd05de 0x172c6da81ef060a) (w 0xab42c984c1078e 0x101440944c18182 0xc1406082a108c6 0x2452150c593055a)))) (q (q (q (w 0x238c062855709fa 0x1fec4148a7f107e 0x172c5ab81ef14f6 0x3042338663105a) (w 0xa842c982ad060a 0x5ac6dc440588ea 0x1afc489891b0aae 0x236c48b892f1172)) (q (w 0x11d426082a1080a 0x13f448c89148543 0x20f400f8e070a8e 0x20a41fe8a7f107e) (w 0xc141fb87fb07e2 0xdb41b1874d081e 0x7e06082ad0b26 0x172c6da81ef09a5))) (q (q (w 0xab42c983050cc6 0x1016150801f0182 0xdc420283c703c5 0x7e150801f0dce) (w 0x30a1b8c3dd1265 0x119c56782270692 0x195c71782ad0ed6 0xc1471240c38b26)) (q (w 0xa8400f83710186 0x7e06082ad0b26 0xb5431c8331044d 0x16cc3e083bf08ae) (w 0xe8c0e984690b6a 0x171c0d281b103de 0x30415685930b92 0x73c3e084568187)))))) (q (q (q (q (q (w 0x7a0d2c2ad0b26 0x16c433586cb07fe 0xe8c1fb83a104ca 0x3042c984710d12) (w 0x164c18280c30c7a 0x2f0200fc58d055a 0x2e4c1d040c38c8e 0x1b2c3fb42658b6a)) (q (w 0x36d43ee82a18cd6 0x172c0f7826503a6 0x16342c980c10186 0x99466485b1003e) (w 0x164c06185cb03de 0x30e00f858d0182 0x7bc1d181d304c9 0x3042c985c90b8e))) (q (q (w 0x2052182c01f0b1a 0x9940e98349872e 0x3042c9846f06e3 0xc14061801f0b1a) (w 0x16c415085c6803f 0x74c66487dd0746 0x30413283710392 0x80c3ee40c38b26)) (q (w 0x1b2c44a892f05e6 0x165c2e4866b0cda 0x6bc0d881b51256 0x164c06080c3001a) (w 0x6c61e98a468187 0x3c19886470c71 0x33241df82d50b66 0x9962c983a1006e)))) (q (q (q (w 0x1d2427e83ff107d 0x17946338845142a 0x29fc42986bf0fba 0x189433588130d96) (w 0x183c37c87fb102a 0x9942da85b103a6 0x7b40d282270dc6 0x172c6da85c703c6)) (q (w 0x6c406180c1055a 0x18e20f1c593003e 0x1aa40f6809b0df6 0x3c3718487044e) (w 0x16cc3e083bf05aa 0x6941d181d30b6a 0x6c406180c1055a 0x7c0f183d10b26))) (q (q (w 0x6bc31d8ada8183 0x6c406180c1001a 0x24aa00fc593003e 0x3f41d140c1836a) (w 0x27dc17988ae8187 0x17ac2f3894b0bd2 0x121c58141a5803e 0x3c1df85ba836b)) (q (w 0x3f437c41e383a6 0xab42c981b503c6 0x6960d283d107a6 0xab407e822b0cc5) (w 0x6d600f85e70182 0x78e00f85c11891 0x8ae0e983bf0b6d 0x73c31880890491))))) (q (q (q (q (w 0xde407e866316ae 0x3002044c3610e82 0x2e8c5b5822b048a 0x78c04480fd0cc6) (w 0x3041568593036a 0x2260d2801f0bce 0x2dac01b8c290b6d 0x3f433181d318de)) (q (w 0x179c06082ad0b26 0xde0d28089003e 0xb7c0298363020d 0xbcc4514089855a) (w 0x17a449f89c3034b 0x27420dac01f0bd6 0x1744a088a505e6 0x355c35483090dca))) (q (q (w 0xb7c02983d507f2 0x17ac2f482ad0b26 0x6d401b801f0b82 0xb7c1b08b56806f) (w 0x226156808914d6 0x17ac2f480f708a1 0xbcc49b41b5803e 0x6d60da889b12fe)) (q (w 0x17042f585e90112 0xdc00f85e70182 0x138c20e800e8113 0x1aa406180bb0082) (w 0xf4c1e884811a2a 0xab42c980370112 0xde00f85e70182 0x2d5c020cc710249)))) (q (q (q (w 0xab453d8b6d0652 0xdc00f85e70182 0x1b941fc864e8113 0x269c09d88e48187) (w 0x2d5c5a34125936a 0x3dc44d41cf8e82 0xbcc0a340f79162 0x1d3463881ce83a7)) (q (w 0x7c2f380c1055a 0xdc2c981ef0b9e 0x2d5c19a804083c7 0x2dc1a48b6b0652) (w 0x304156808903c6 0xde01b801f0bce 0x179c4a582ef12f9 0x10601b801f0bd6))) (q (q (w 0x22607080e70691 0x7c2f585e90369 0x174452401f806e 0x209420640379146) (w 0x270c02e89d0836b 0x22640b488bc83c7 0x2762115c96912b2 0xbe44fa426581ca)) (q (w 0xb5631987d28543 0x25a2182c6bf1001 0x2942184c12b00f2 0x241a194cda104ae) (w 0x17ea198c5150a42 0x6ec06043718d5e 0xde619a85c48377 0x2b821dfc9f10ea5)))))))) (q (q (q (q (q (q (q (w 0x1adc36c43d3835e 0x4861af812087bb 0x73a1afc4830875 0x1ad46c641cf86c2) (w 0xcce2998332880b 0x1e02206c5d30e19 0x1ab44a6440f8d72 0xa862ff82a0883b)) (q (w 0x18206cc60101b1 0xf244c940618bba 0x11461d788d08877 0x31ca22bc39b131d) (w 0x1b0c33244638d86 0x11a62e9890488cf 0x1da237c6b91271 0x1b0c309407782ce))) (q (q (w 0x11c635a876882cf 0xa720c8c39b0321 0x32a439e429d9972 0x176402088a88737) (w 0xbc45d788a10bbe 0x2ed40b440418002 0x1b5436283710a16 0x1d0452e876082d3)) (q (w 0x6ec0f4854f06ba 0xffc241c5d108eb 0x400f828b0002 0xc8c5da428b8082) (w 0x223c36a85bf0a16 0x237a243c2eb1166 0x284c51284d51bbe 0x8ac0b487e3061e)))) (q (q (q (w 0x121c44c8969117a 0xdc402e848d16a2 0x6ec14584770d8a 0x5a61ff80010ba2) (w 0x11c1d182b51b89 0x1cac104879916ee 0x1e7c31e816902a6 0x6ec2c981e91216)) (q (w 0x5a61ff80010ba2 0xbac24384071509 0x1740dd81691716 0x174423b86c506e2) (w 0xafc145800107fe 0x285a020c0410516 0x362c0e4892300a2 0x1d046e240518b26))) (q (q (w 0x8ae2c887ea82d3 0x46c145c00f0691 0x143c3a4411b823e 0x1b5435588dd0f26) (w 0x47e3a287ff07da 0x183215fc05d1375 0x1044b9437188a6 0x362229c97f12e2)) (q (w 0x15a412b86550852 0x2f1a243c57310ca 0x11b469844c181c6 0x10b4217886489a7) (w 0x10a42138864885b 0xacc7078226884f 0x1eb41f644298d4a 0x73623b81cc89ab))))) (q (q (q (q (w 0x2e9226fc5d500a9 0x2a2c4a744e18992 0x1386270894e89cb 0x1542ea8bd913d1) (w 0x253c4f984e1138a 0x274c272856506e6 0x131c5d244e1936a 0x1386031894f09c2)) (q (w 0x13965248a0f1815 0x7244918a5d0405 0x110425f8dfa89d7 0x287c367890b1522) (w 0x11060f486a50566 0x13de270804113f5 0xbac012848312d1 0x4178898105e6))) (q (q (w 0x2ddc4f5448393f6 0x120e24188b28a13 0x26d2287c6831ae9 0x20144fc856f08b2) (w 0x13dc4ef8a051426 0x23dc60483cc8a23 0x14440be8171195e 0x151c36184830212)) (q (w 0x253c17384f713be 0x120c39f88b31302 0x17b424143cd9302 0x120c24684b115ba) (w 0xbb4459451189ee 0x123425884ca8a3b 0xdb439886cd0a3f 0x120c27b8511079a)))) (q (q (q (w 0xf342f88482879b 0x27cc02a86d08a23 0x27a2295c3cd0906 0x132c29585d5185a) (w 0x120c27b848d0962 0x14ae4fc89b50a22 0x14ac39384cb0da1 0x120c10889810a22)) (q (w 0x84624684b109ee 0x174436784f70a3d 0x120c10889f3007a 0xbcc4594211879a) (w 0x141c23043cd929e 0x35b44e8446189ea 0x28cc17682f312e6 0x7cc4e7448393a6))) (q (q (w 0x271c4b986cd0e4e 0xbcc1ff82ed13a2 0x120e24181f11466 0x100227bc1e90dd1) (w 0x10061ae874114ba 0xba288c02312b1 0x2854507861f07f6 0x147e2a3832887f7)) (q (w 0x256c43d845f0009 0x1414b8de6800b 0x434426880d0d8a 0x7c43d340059132) (w 0x379c362810d12a2 0x1b0c4bd452b83e2 0x144627e85108a6b 0x12ba29cc3c9198d)))))) (q (q (q (q (q (w 0x132418843bd877a 0x257c2ea89568623 0x18c49a803d17b2 0x12c44b0831112b2) (w 0xf408e8964807b 0x14ac11d403d87fe 0xf44ad84c7023b 0x5dc2a68d74807b)) (q (w 0x2574288810882ef 0x9dc403423b807a 0xd540bb42779626 0xc4620d80a882ef) (w 0x25440c4879d1611 0x25742a386c5021a 0x1e0c49a44c7807a 0x4344a8889905da))) (q (q (w 0x1e5c0da45118d8a 0x1a2c1a98b1f092a 0x364431e8a510e26 0xc742f68a49144a) (w 0x259440388050626 0xd145e48da7151a 0xf44ae818912c2 0x1ad4362810d12a2)) (q (w 0x6d608486d512b2 0x12543758a3d12bd 0x8ec5248a15163e 0x47426289590d6a) (w 0x145c0da43138212 0x226408e84c50476 0x14444ab803d12ba 0x8ec13b8958836b)))) (q (q (q (w 0x62408e8109098a 0x4344a8803d12ba 0x131c4ad42778d8a 0x257c44c895704ee) (w 0x2fba13bc1b50b26 0x12d41d9820307b6 0x21ec55c84570536 0x205c22d88690fae)) (q (w 0x2b146d0819b143a 0x1b543618547156e 0x7a46e2834f0876 0xf44ae895312c2) (w 0x256c2f681090d66 0x11341e48ac2863b 0x62418e87a6868b 0x254401e895d1132))) (q (q (w 0x25944af86c5021a 0x201c3458312863b 0x25740c48bc91aea 0x1b140868951007a) (w 0x47426289590476 0x237c2a681090daa 0x1e9c6e28103069e 0x163c2c98277063a)) (q (w 0x4344a881b50d4a 0x255c01e895d0d8a 0x1064420403d9132 0x84c32a802e8213) (w 0x1b5435f87cf053a 0x43628084f10a8e 0x371407f86a51539 0x12c43638de70ba2))))) (q (q (q (q (w 0x259c00e89690d56 0x216c086411d807a 0x15bc66087911056 0x21345498a25101a) (w 0x258446f811d1086 0x259c36a86bf12a6 0x14042788547007a 0x3742086c01d12d2)) (q (w 0x84c0a784590086 0x1dcc3df882b0232 0x6541f687d70f22 0x203423f8a111982) (w 0x21343be8a13144a 0x4662a3884f1086 0x1a9415a8049020d 0x379c2e88dc509ee))) (q (q (w 0x5341ab81190d8e 0x12c435f834f021a 0xbc44a886d50d56 0x25844a9803d12ce) (w 0x25a4282850109e2 0xf6c5a14119803a 0x554508842b0086 0x237c1b1810c8087)) (q (w 0x2ae4406856f0086 0x21bc434886d0efa 0x140408c87110ae6 0x151c36a86bf09e2) (w 0x744b482f112a2 0x10e4b0803d12ce 0x15ac2e883cf1bcd 0x25a44b08043018e)))) (q (q (q (w 0x151c01e8967003a 0x4361b1811c8087 0x1aac3a482a10ddd 0xcac1c841198daa) (w 0x23fc32880050e5a 0xd8c2b284b1007a 0x210c51287cf0c7a 0x12d2002c01d12d2)) (q (w 0x1451d811d885a 0x368408c84f10a02 0x284c51287cf0a3e 0x4344228843142a) (w 0x5c443d88bd11be 0x10c0b1818702fa 0x25842a382f112a2 0x744b486bf12a6))) (q (q (w 0x472002c03d12ce 0x25a44218a13144a 0xf44b38555003a 0xffc6488b8a8087) (w 0x12c435f80430d8e 0x259c00e89690d56 0x26c2144043807a 0x2e2c0e2859302d2)) (q (w 0x23fc363812b142e 0xf44b386ab0d7e 0x2bb2086c1e90bde 0x1874701802f06be) (w 0x25441a887910806 0x257c29f88df0926 0x20cc6ef870f0452 0x191c113842910ca))))))) (q (q (q (q (q (q (w 0xacc50f809b0c7a 0x258447f86a10d4a 0x10c36a86bf12a6 0x211450a81e90bde) (w 0x4344218a251426 0x744b4804112b2 0x332017c03d12ce 0x169c46f4043807a)) (q (w 0x289401780430926 0x25a40f4810d1086 0x25741ff8965003a 0x14240248a9c805f) (w 0x237a021c5930bd6 0xe2c1a78363155e 0x22f40ce8b5102a6 0x257c4848469061e))) (q (q (w 0x254c4b088ff0086 0x259c36a84b10d7e 0x211450a8651007a 0x288c0f48843144a) (w 0x25a435f8a2d12ba 0x259c002802f003a 0x144ae83ff007a 0x8c40df400592ae)) (q (w 0x2b5406a8df11842 0xd6c3088ca31212 0x283c4a989610daa 0x1afc6338845142a) (w 0xc241d7803d12ce 0xf44b3830512ba 0xf452d8966805f 0x1e407e81088087)))) (q (q (q (w 0x17ac1f3804312a2 0x2574017895f0b26 0x25940f8826d060a 0x8c4ac8bb912ae) (w 0xf44b3800512b6 0x8e002895b14a6 0x3f46b081051081 0x4ac2f781e90532)) (q (w 0x259c002895b0046 0x226401e8de7007a 0x8e3488176800b 0x3112017c44d0add) (w 0x1024375403d86aa 0x9ca021c5010ad2 0x13c451d40498c32 0x234c06888ae819b))) (q (q (w 0x15ac0be88a481ab 0x271c46484ff101a 0x16408a8d208213 0x2fca02cc2990672) (w 0x1a04287410d94ca 0x4765ab8004822b 0x5a20a6c3390009 0x24cc0a7c2ad06f2)) (q (w 0x3946694155800e 0x1f9444481ef02ef 0x59c3b141879266 0x3144da8069021e) (w 0x61c60c8b6d0a8e 0x27ec27089df02fa 0x22cc4a78933079a 0x61e67988d7055a))))) (q (q (q (q (w 0x29dc1be8c091955 0xb4a0dac18713a6 0x6d46bc81770b5a 0x12041568b97098a) (w 0x27ea0bbc18713a6 0x22cc4a7817705e6 0x61e27f89c482ef 0xb7a0dac007057d)) (q (w 0xef20dfc1e916ee 0xd3440142318a42 0x2cac575423b945e 0x14140828d7901fe) (w 0x3b4469834902fa 0x352136c6d501d6 0x13f403d80c516b2 0x273c4e0805d0422))) (q (q (w 0x8444e2407b93b6 0x38c1a440d593a6 0x1b5441a427381d2 0x31f215fc6b704ef) (w 0x1a446ba43058a9a 0x2702184c5470de6 0x13aa189c00700ba 0x11d45f6431d9c1a)) (q (w 0xc4c4fc432b8ba2 0xd4617580048627 0xd4e08280fd0691 0x231a1afc323111d) (w 0x121c8c8c90082 0x7a465343bd8f86 0x124c1ff43cd89ee 0xd461a888a0879f)))) (q (q (q (w 0xffc14c85ef0799 0x1f0c1a843cd833e 0x243c4d8872b079a 0x15345c1848686a3) (w 0x21344068843144a 0x211450a87490466 0x13f435f86af0d8e 0xf361ee8a668467)) (q (w 0xbac1f3ccf30009 0x13f428289a5118a 0x5c41a786d51aea 0x1afc1b188e50a9a) (w 0x1b4c685800487db 0x1c2c2768d7505d6 0x26d4390862b067a 0x5c42a686bf07da))) (q (q (w 0x1d041b1836111ca 0xcf6487834f06ba 0x1c841df83390219 0x12b43338954821b) (w 0x52434f84e90616 0x153c179893c8293 0x228419e83b1000a 0xc2e1a889b11352)) (q (w 0x41a18ec31d1c59 0x5540bb433d890a 0x1d220aac9d301aa 0x2854512880d090e) (w 0xc5c4228843109a 0x1afc3c386c7064a 0x231a18bc5050d56 0x271a1dfc4fd0a0a)))))) (q (q (q (q (q (w 0x6d44e443ed8a4e 0x268423b89c8836b 0x9f627e845904fa 0x1ca44b782e31141) (w 0x10262ea89b31516 0x193a20cc4c90e61 0xeec31c44298e4e 0x17a42c983b70b66)) (q (w 0x17a407d41d583aa 0xb8c00243b78b26 0x164c0618b8e8777 0x7c0ea8219042a) (w 0xfd631c83f483ab 0x36d4215c4bf0f05 0x1eec23ac5930cba 0xb0a243c01f000a))) (q (q (w 0x3324161c2b50912 0x12262f485930362 0x121dbc3b70cb9 0x25b41db801f0db6) (w 0x124e58d8004876f 0x226c23a8495803e 0x7541fb4487890e 0x2acc1f781d9158e)) (q (w 0x3042f485930852 0xf520eac7390e3a 0x7b43268bfb19d6 0x75661684c503aa) (w 0x7662f48441037d 0x1164307854d03f1 0x16cc44884fd0daa 0x40c57a88af1142)))) (q (q (q (w 0x1adc61684b10912 0x30c56580051166 0x10a41f783f50432 0x3644638801f03b2) (w 0x1ce438e85e90b26 0x122c0058a808883 0x86406186a90882 0x10a41f783f907ea)) (q (w 0x7640ea801f18e2 0x1ce438e85931b22 0xb6c2e540c38bd2 0x30b42b284ca85b7) (w 0x164c6c881d903aa 0x12fc16d41d58bd2 0x76424a80c303aa 0x164c1db8487185a))) (q (q (w 0x1ca445340c38bd2 0x7c0028b1b0e72 0x76627089de83ab 0x25d216dc05d138d) (w 0xffc002894305c2 0x11d406181d5003e 0x75638a856a8187 0xb7c352842b1215)) (q (w 0xede2f886cf03d2 0xfd60028beb114d 0x35c17183051925 0x153412743058d7a) (w 0x22bc45088910baa 0xc14218424f9152 0x5040b183f5049e 0x13b429b8031006a))))) (q (q (q (q (w 0xc1c31b870906ea 0xdac5fc873100de 0x9bc0a984390122 0xd4c0ee8d61000a) (w 0x30426282170206 0xd3c36586cf03d2 0x11141fc83ef0c7a 0x242c351869d031a)) (q (w 0x30c1db82691566 0x1dc44b942178be2 0x93e3988005003a 0xb3c251823518ad) (w 0x132c398824f09de 0x17544e7424f8182 0x23b2182c40f039a 0x49418289c91bbe))) (q (q (w 0x29245078a13144a 0x23b2092c7650ec6 0x23ca182c9c9025a 0x17545098a251bbe) (w 0x11dc0e68a830fc6 0x11ec5414307875e 0x273c3a585d50a0e 0x17c1d7830703fa)) (q (w 0x269c09688e480bf 0x494087830500be 0x25cc26f897680bf 0x4964bc897d12de) (w 0x5bc474830711c9 0x229202fc30500be 0x22a445788ab09be 0xec092805f1142)))) (q (q (q (w 0x6dc11a83a71c5e 0x1f1416780c5016e 0x163c21181dd0116 0x93c38d84e10992) (w 0x7a406081530872 0x242c34e86a5042e 0x9a40c683ef1566 0x1b2c36783b70c7a)) (q (w 0x22ba01dc5f10186 0x326417180550812 0x12ac0e68a5710be 0x2943448a011c32) (w 0x2fe40ed8375008e 0x54c3628bfd0122 0xedc060843903d2 0xc6c35b86cf0b0a))) (q (q (w 0x1b2c38d84e1000a 0x2f7444740558be2 0xa40a28e1905c6 0x3e40ae89ed074e) (w 0x10e423b805501fe 0x15ec2c283b70182 0x1384002831b0d9e 0xa0c2f886cb0e36)) (q (w 0x1dc42f886cf0992 0x15600284b9000a 0x15402fc12512e1 0x10e412784c90076) (w 0x1b2c0f480c102a6 0x1a740c683ef0d9e 0x9a4559890b0d4a 0x85c2f880c3076e))))))))) (q (q (q (q (q (q (q (q (w 0x8fc1c180ac8077 0xbfc3e2408b97f2 0x2dc045822703b6 0x11c038868901f2) (w 0xec6b082030412 0x351436581e90182 0xedc134818d088e 0x1dc201dc5f10186)) (q (w 0x15602a8731003a 0x17c436580c102a6 0x1062048c00503d2 0x4944b98971003a) (w 0x41c05b8a7b0122 0x17c436581530d9e 0xedc060843903d2 0x11740bc8ab0803b))) (q (q (w 0x22fc43e85d5019e 0x226c4be896f12ee 0x2db40a0800500aa 0x15c014806f004e) (w 0x5644f68e2f0cc6 0x10e400e80f902ba 0x1b2c0f480c102a6 0xedc02984bf078e)) (q (w 0x26da00ec5f10d9e 0x9e4e489cf1032 0x23b4472881911cd 0x4b40f3405591e6) (w 0x4b44d34027804e 0x17c02a8027134a 0x4fc39884e11aa2 0xc3c6ae80ad15f6)))) (q (q (q (w 0x68c57d8730804f 0x76c16880270b0a 0x3e405b808b02d2 0x80c20a83a3036e) (w 0x7a4060801d1ac2 0xfbc35183b70d96 0x12fc1ea8443086e 0x7602985f10d9e)) (q (w 0x9e11b823d0405 0x2a1c2e48a1f0039 0x17c406181e90076 0xee58a84b4803b) (w 0x15630885d504d5 0x741ff405f89fa 0x24618c80048117 0x201450986c31b09))) (q (q (w 0x1164561856f0792 0x2ffc68340a580d2 0x4966bc80ff17f2 0x302453480ff0691) (w 0xab4060876b0682 0x2d5c6048352825b 0x273c176897d187a 0x22bc156894b0182)) (q (w 0x39413689f8827f 0x30f403d888904be 0x22bc15689db0182 0x1ee09f86c30962) (w 0x22bc03d82ed12f9 0x7404584931296 0xd4a03dc8af0186 0x1a4c2408531069a))))) (q (q (q (q (w 0x9209fc4b10d8a 0xebc1c44153803a 0x13f4450846f00be 0x17e45486b30c22) (w 0xbda0acc26515ad 0x206c4478ad501d2 0x328c2b6885b02d6 0x6e45ef88070a9a)) (q (w 0x13b422c8159000a 0x1204440834d1142 0x184402f88a315ea 0x17e45485d70962) (w 0x56444d8091111d 0x2464408ac1027e 0x223a09fc01d0db5 0x13b427f860f10f2))) (q (q (w 0x201c50784510faa 0x1c745eb854d0ade 0x11642eb81b9027e 0x228404888a3075e) (w 0x4141a9805f1166 0x30c454807b02a6 0x226c3458022827f 0x13fc19c854d1546)) (q (w 0x4fc002878b1812 0x228422c80911146 0xd4c454805f1166 0x54c03d80c3020a) (w 0x220468e402395ce 0x7424982ed12e2 0x17e0a983530046 0x2604524849d0739)))) (q (q (q (w 0x2c3c47c81f30f96 0x141768c0912ee 0x17c5b484591636 0xd4c011807b003a) (w 0x2d5a02fc1530186 0x2461568c09187a 0x8c1a9805f0926 0xe5a011c01d0182)) (q (w 0x6640a28253017a 0x2f600e8b1a80bf 0x4fe02e825f1145 0x51605e82e11135) (w 0x13c43c8863f0e65 0x2eac0fc87950a02 0x54e22c86c30daa 0x30c00e813f1165))) (q (q (w 0x7d429c8a66827f 0x1404024866904e2 0x2d8465483c107ba 0x283c50a8bdf157a) (w 0x116440388091016 0x12630886bb0372 0x129c1498c1f015d 0xf2c1598047009a)) (q (w 0x54a0acc1ef0e9a 0x1d0415f8229062a 0x54e3618547069e 0x3fc43881751121) (w 0x5660b1839702b2 0x12bc61e803307ad 0x5641a680e90d4e 0x58c44784c102a6)))))) (q (q (q (q (q (w 0x1fb42b784ed0a0a 0x22ac22c889d0a8e 0xc3c42e8c9a82b3 0xcc56a814b1856) (w 0x8e4151415d8752 0x30541c582530296 0x12b20b4c0e90182 0x5a40f683cb02ba)) (q (w 0x13b4282888f01d2 0x63c44740e98fda 0x15c42a485051122 0x1f1a0aec1630ade) (w 0xe5c14980830822 0xad41598d51095a 0x17a041c6a50d4e 0x20c61e874d182a))) (q (q (w 0x1d3435288f080bf 0x17c071839703de 0x326a02fc2870d92 0x20bc50a8a25053a) (w 0x5d46b786fd1062 0x223c02f8871188e 0x13b4282850109e2 0x1b0c3f680e90ade)) (q (w 0x5640ae81530a8e 0x184445180491156 0xa3c060813f03e6 0x6e44508459113a) (w 0x1ec05e81450d76 0x2f445280c3003a 0x30c05e88a90046 0x642024c01d004a)))) (q (q (q (w 0x233446288cf00c2 0x14143e488171572 0x280c6ba816710d2 0x1b540f78d79069e) (w 0x3941cb85470d86 0x24467981771afa 0x29202fc25f055a 0x286c50e83b309e2)) (q (w 0x1acc2a386d519d2 0x260422c80690c22 0x25ac4b7897712f2 0xa3c060805f05da) (w 0x139c44d406184be 0x151c2b7805f1016 0x22a445984590c22 0xa3c06080611142))) (q (q (w 0x29c439405f84be 0x8d4023804d16fe 0x341c599839704c6 0x33cc6be8b5701ca) (w 0x58c1568091187a 0x394092839680c3 0x20e1568d7d01d6 0x4b45bc83991135)) (q (w 0x20c0058009020e 0x30412f805f00c2 0xbb4452400b804a 0x186030805f92e6) (w 0x23a408789fd0329 0x394034839701fe 0x2446be88a5018a 0x269c22c806100be))))) (q (q (q (q (w 0x9415680c10016 0x229424189a68017 0xa0a02fc9c9136e 0x132c366873100ba) (w 0x186012800b00be 0x84435a854704f9 0x11c2041c1e700ba 0x17410884fd1652)) (q (w 0xa3c4d589a508ee 0x2f635a81bc814b 0x2ccc0db80830149 0x30f46be8b57018a) (w 0x2c02f80610122 0x1401282ad0182 0x7406180230092 0x2b42005c07b0116))) (q (q (w 0x18443598a0f142a 0x142c23b8b4e8047 0x22407288cb03ce 0x3144ea8611072e) (w 0x2b541d981908093 0x219c4348a0f1572 0xd3c4758aaf0aae 0x27540248d7901fe)) (q (w 0x24436a86c313ae 0x2d5c59981b71112 0x26a406082ad187a 0x27542eb861b12ea) (w 0x26e2024c9c71286 0x1244ef805d04be 0x12844ba4049938e 0xd4c060809100bf)))) (q (q (q (w 0x229a024c0491286 0x28240a040619636 0x12403080048107 0x30c005807b003a) (w 0x1cfc4ba400b8116 0x25d200ec00b0c12 0x744a180cb1a3e 0x2dc331401d8016)) (q (w 0x19c421c8a8714f6 0x1ff443440498a9e 0x8ac09d8557078e 0x2dc07e8ba3138e) (w 0x1241048047074e 0x7743f088eb01f6 0xab448d81e90a9e 0x1b3c6ca865106e6))) (q (q (w 0x17b4365872712ea 0x1b2c393805e80c3 0x1403089430bda 0x26ea00ec00b003a) (w 0x2a02fc6b50d66 0x33200ec01d17ea 0x147c219856b143a 0x1b542a386c30f9e)) (q (w 0x217c4068855144a 0x1ee324839e80c3 0x22e40388670c05 0x2ff2048cd8f0015) (w 0x3ac6a08d7d0ed6 0x4cc64940a5855a 0x30642f880d016f 0xc3c5ae8807016d))))))) (q (q (q (q (q (q (w 0x13f41d780c10dde 0x1acc2b289710996 0x7438c89810daa 0x24439389770bba) (w 0xb9c00286cf0186 0x36205bc00b0bda 0x35d4650832504ae 0x1845468345147e)) (q (w 0x1b0c45f8b790a0a 0x2e5c4b980a50a8e 0x17741738005016e 0x17b432881f100d2) (w 0x1acc4bc896b1206 0x260436a80c312ee 0x2c04887270e32 0x35046f44069803a))) (q (q (w 0x35846a5859101f2 0xa6c34683c70406 0x2ae443e88bf096a 0x20144348d5b0c0e) (w 0xb6461f85471b42 0x2e5c1db8973069e 0x260448185ed0186 0x24dc2e1801d0e32)) (q (w 0x2c048872700d2 0x15942f68adc816f 0x3582060c00b003a 0x12fc3448a870ce2) (w 0x30407e86cf020a 0x1a449b85c3016e 0x24439389030bda 0x10bc06c40698016)))) (q (q (q (w 0x1c9c034896e816f 0x1c9c44d800b0122 0x302034c00b0122 0x1fc42d140c1891a) (w 0x2c7c03f8695018a 0x1bbc42d87e71036 0xbb43d3810510ee 0x1ad400e84fd0bba)) (q (w 0x1b540348025075e 0x4141d380fa8197 0x2c2f681dd0d9e 0xb8c57340cd81fa) (w 0x7406680050166 0xbb445440e380d2 0x30407180cb128a 0x24f2065c0c300d2))) (q (q (w 0x38c06588a105da 0x1a2060c0690182 0x2e5c49f40cb85da 0x30400585ed0196) (w 0x32c5cb88a28197 0x1624060800b0bda 0x8ac5d140cb80d2 0x1a2407280bf817e)) (q (w 0xfa40248209008e 0x153c06686cf122e 0x30c00282ad03ba 0x1c9c38c801d0bda) (w 0x1260f4800b0122 0x3fc1db84cd0d11 0x17b448b88e901f2 0x239a071c1e90016))))) (q (q (q (q (w 0x38c5cb80e98206 0x2c2f680490166 0x32c0608069003a 0x24438c851c8093) (w 0x3341dd40c18016 0x274c45980c1129e 0x2c04887190092 0x2fc002404980d2)) (q (w 0x43c1718813018a 0xa6c4b1805700de 0x1a946ad888d0d1a 0x1e0c1db8763100a) (w 0x1c9c0f48c3f0d9e 0x22cc0c489b50a8e 0x17b402484b101aa 0x1a400580910e32))) (q (q (w 0x1c644598735003a 0x2fe034800b0122 0x20f2060c2e300d1 0x3e407f8367177a) (w 0x16340f483b71122 0x2cc00585ed0962 0x740248069017e 0x2ce03487bb0182)) (q (w 0x36dc6a081c100f5 0x159406184cb014a 0x16340488719003a 0x2c2f686cf055a) (w 0x1acc0c188c500f7 0x12c403480c31356 0x1b54024801d0a8e 0x2460598005017e)))) (q (q (q (w 0xecc1ed8021021d 0x115c2b7805b0d2a 0x203423f84b7096a 0x21a4436876d1572) (w 0x66c3eb8b2f10de 0x1e3c0458a0f0876 0x233c3598a1d00c2 0x151c44788c1119a)) (q (w 0x861cc86d50d86 0x14140c186850de5 0x24403d83990042 0x2fc36a80b3000a) (w 0x12425885470d86 0x2c00e86510186 0x39c612400b80d2 0x285426d401d918e))) (q (q (w 0x8630886b3141e 0x12624084c5094d 0x16e00280eb1a59 0x1692030c7850799) (w 0x1844010835b0922 0xb6c4dc40218baa 0x18441d780c880d3 0x22e168800480f7)) (q (w 0x2bc05482390119 0x29600a828a8123 0x2ce29489010a32 0x152052c0190149) (w 0x184435c8ca30712 0x113c21283de817f 0x11ca060c8310f96 0x2408d814300fa)))))) (q (q (q (q (q (w 0x30e31f8a408013 0x1ec1ad8c2f15a9 0x17541d786b9141e 0xebc2ea80be80f7) (w 0x1504279815e817f 0x146c29680a48193 0x32e19b8004814b 0x12066c3f30edd)) (q (w 0x2dac00240e3924a 0x13f4119878681f7 0x2bc6a680728237 0x3ae075800480e7) (w 0x1f62017c545005d 0x70400241258e42 0x4fe1678004825b 0x120a1c2d30009))) (q (q (w 0xcd4002414593fe 0x56616b800482a7 0x12077c2b901dd 0x38400240e781ce) (w 0x396072800481c3 0x12076c0ed0009 0xab4002415d838e 0x5a6157800482bf)) (q (w 0x120bbc32f0009 0xb3400241b98392 0x7061a18004837b 0x120e3cb330009) (w 0xd0400241c995fe 0x77656b800483b7 0x120f3cc130009 0x2e8c00241ed96da)))) (q (q (q (w 0x7d6567800483e7 0x120fccc5b0009 0x32c400241fd932e 0x8ce6598004842f) (w 0x1211bcaef0009 0x34ac00242399a82 0x93e6808004847b 0x3ca131c8b70009)) (q (w 0x349c00240f38572 0x9ae5b3800484d3 0x3862136c6f50009 0x38d400242718572) (w 0xa0e4c5800484fb 0x12145cb3d0009 0x37f4002428f9c5a 0xa8e6fc80048527))) (q (q (w 0x12156c3eb0009 0xae409542af95f6 0xafe3c580048257 0x12166c8bb0009) (w 0x153c00242cf86f2 0xb4e259800485a3 0x1216bc3d30009 0xcb400242d9882e)) (q (w 0xae615c8a6e85b7 0x12170ca6b0009 0x8ac00241cf839e 0x14602880048457) (w 0x12132c2650009 0x7c00240898112 0xb9e4a48004803f 0x1217bc31d0009))))) (q (q (q (q (w 0x8ec002414f829e 0x5560aa80048477 0x1217fc32b0009 0x164002401d803a) (w 0x436086800480b3 0x270a002c07b0009 0xed406d407b8016 0x292435785d30736)) (q (w 0x1a3c5058845141e 0x1c4c320863f0e22 0x336a06dc843144a 0xbde17b828f0ba2) (w 0xbdc4e48263134d 0x142c1ff88470d7e 0x245c362819d0722 0x98e03c80d5136e))) (q (q (w 0x272417f8c4b1945 0x273c35f891705ee 0x211400289a685ef 0xa3c4e482ff0d8e) (w 0xbdc28583910196 0x245c14986bf139e 0x1e406a89b70d5e 0x182131c3ff04c6)) (q (w 0x37c420282f7883e 0x211450a86d50c22 0x212c5b08843144a 0xc1e3628846860b) (w 0x224c182426384c6 0x23e2f5808e860b 0xc6607f80f91051 0x25020b0c50b02c1)))) (q (q (q (w 0xc1c45282f3029e 0x9845e1414f922e 0x2c4e842618be6 0xc6e35f862c860f) (w 0x9d6225845f04e9 0x27b4344802703cd 0xb4407c80ff1c5e 0x1ab4629402783d2)) (q (w 0xcae1778970863b 0x25fa108c05d0421 0x8ea196c00b0256 0x3214290832d020a) (w 0x120426189e30ab6 0x148428a8c84865f 0xcd4095823a866b 0x130c4f1832f157e))) (q (q (w 0x4ae005897f0902 0x3ea11dc2eb003d 0x352c0ae82010872 0x57c16880fd06a6) (w 0x2c3c26b887d065a 0x240c1ff81e90476 0x177c633884d162e 0x1afc4be812b12e2)) (q (w 0x4ae4b7800b12fe 0x8ee35a832318d9 0x235209bc6bf026d 0x23c1ff432d8722) (w 0xcbe3a0838a811f 0x52a19ac16b1999 0x20e10c833b0106 0x271a039c46d00e5)))))))) (q (q (q (q (q (w 0x86624684fd04c6 0x242131c48519f9 0x3da048c3ef08ca 0xd8c5c440f7937e) (w 0xc5e2a38316866f 0x34fa19cc54d15f9 0x664129433b8a5e 0x1c22129c531067e)) (q (w 0xd06369868f161a 0x5820a7c14f13a1 0xb9c4504161863e 0x314c450434384fa) (w 0x224409d88691526 0x1c13288b301fe 0x1b04356889b05ca 0x9c07a8890868b))) (q (q (w 0x11dc45385d109fa 0x225410880410002 0xd1404540278d82 0x22a40af80271146) (w 0xb9436280f7051e 0x3ec41e40f59136 0x3d44a3810501fa 0x3d644d82e502be)) (q (w 0x78414285ef0405 0x336c285888f03b6 0x3d4172815d112a 0x1b1407b8105107a) (w 0xa3e44d894701fa 0x7f40f082851b91 0x1ed414788b303ea 0x251c08280fd107a)))) (q (q (q (w 0x1b1407b8895004e 0x9e07a889b05ca 0x3d607e81051079 0xb941348007128e) (w 0x12d41e3822a851f 0x4ec2ab88691572 0x7ce0f982d08457 0x3d44528345051e)) (q (w 0x228c134815f1152 0x1b1407b82e5004e 0x3e4448822b1136 0xd1414788b3107a) (w 0xb9413480f5114a 0x228c44d86c501ee 0xf2115c8a9004e 0x225411c81130ba2))) (q (q (w 0x11c44881f302be 0x22941a2822b01fe 0x9a414788b301ea 0x3dc45480271146) (w 0x226c172815f0d8a 0x9e44d82e5003e 0x57c36281bf01ed 0xf644d82e5004e)) (q (w 0x7d40f0828305bd 0x22541a980fb0052 0x584459411382be 0x2a1400089470226) (w 0x1b1407b827d007a 0x228c013889b05ca 0x7c542403d818a 0xf40fe83528227))))) (q (q (q (q (w 0x228c0008947020a 0x9c08986c501ee 0x229201ec89b05ca 0x8c42280f50892) (w 0xa3c0db86ad1166 0x22c0a188a9061e 0x44c457815f049e 0xb9401e8269004e)) (q (w 0x8e36280f71136 0x224464d8a270275 0x229400f80ff1152 0x1c459831f020a) (w 0x3ac082888f114a 0x22bc01e802304ca 0x8e44d82e5004e 0x1ac401ec4211141))) (q (q (w 0x22bc38e88b101eb 0x22541f180dd0e16 0x44e00588b081ef 0x58603c88a701ea) (w 0x22c436986bf1ae9 0x22bc390896d1786 0x5ac07b84ed02c2 0x229c2a6889507c6)) (q (w 0xc0c0a540f780f2 0x1c241c1869d048e 0x49a0b0c62f0e16 0x29b45f141278586) (w 0x204438817503aa 0xe0c45881270282 0x15341a786f70e3a 0x73c4488079114e)))) (q (q (q (w 0x584276862f045e 0x1d041b083e3006e 0x49e44a836306ba 0x8fc04283c3146d) (w 0x74408283f6810b 0x214041837f0492 0x5843dc853301fa 0x49c3828363006e)) (q (w 0x22541f187410c5e 0x9c4001403786c2 0x228c35e8037111e 0x1e4453854d069e) (w 0x22540e783631122 0x359c0ba88708007 0x52c35f86b10102 0xe0c45088af1162))) (q (q (w 0x14c403380dd0e3a 0xd3c00180f7111e 0x229c2a6836107c6 0x73c1b1889100f2) (w 0xe44a87410c5e 0x1b1c2e8809d1835 0x1b4c38888691526 0xa9201bc6bf0d3a)) (q (w 0x1c2409e8249038a 0x1c8445886b1006e 0xf8c1a7871d0702 0x1e4453854d06c2) (w 0x18bc0e783631122 0xde00188950e82 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,9335083931727392047128),(2,126035128889805807785943092),(3,139102516093015),(4,39881302521181483182598833949612605573),(5,249),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,7822090597270244720668),(15,1876020),(16,8458074324795586099749929500573749),(17,12885893144),(18,1376296),(19,132504037040152),(23,12986944724889437282336),(27,77682818994171651866992664),(29,3579091739247999762464),(30,36574286196927719438262296),(31,812187197062818173496804843588),(32,123703179010133),(33,940940819941250617650820399181),(36,1121517267924459716),(37,1157564208629350464),(39,113260906135695),(40,8892375604548588609588),(42,37783101282031965672456265),(44,9335137974921981083700),(45,959372834509135924),(46,16979255381),(47,125358553669749),(48,4237311749177297981555786200275051154778791982),(49,1843241),(51,9445872506201683009693),(52,1139533865390080096),(53,105561236873240),(57,596755107506917222046277681286),(59,386578382959305066761281567924922548912145),(60,16980385985),(61,14228062292),(63,12544240884268099248148),(68,1080950232232017972),(69,103366039601204),(71,131956765106390),(72,557135585493246925617446846596),(76,131402243891334),(77,1085495068713148582),(79,58337681405932862709162129),(80,1932165742687141920),(82,1139542661952872654),(89,1080987620459790493),(90,9445602263833278513314),(91,4132570611106133164076),(92,262462633281657466569179332624),(93,8449599695888791535749),(94,4612194978517433884692),(95,4612194980716792684617),(96,125732454690528032190963780),(97,34155733495845924578508832),(99,2535600813986337444475783791149081),(100,4353868500592926916637),(101,106115556941876),(102,9445872508401713119451),(106,138552828133500),(108,4132570614954423861292),(109,282115945966190311794141706332903541410062612593811487),(110,9335137989766461898914),(111,9298185900393027739715),(112,86321663205428),(113,527425932572828993108897931316),(114,117107988783156),(115,86321663090740),(116,118211727753246),(117,117108525670452),(118,117107988668468),(119,702643465285042229),(121,116558702747701),(122,36574175444381493887213592),(125,103366039478324),(128,8191327264454925869188),(132,129665559258870089339551829),(134,1139543211641413684),(136,9445818439364976550033),(137,983064),(138,4316975014095111045152),(140,7707625170970856638685789620125724),(141,4612231011163414634527),(142,869298643609600052),(143,34712057847899295556631668690932042118410506027054),(144,9334921798841399500947),(146,1139543211641413805),(149,8855450583507128549401),(150,95119098552372),(151,86441664509200697687007261),(153,1585320401322631193),(155,14093861977996673802271),(157,1720443782971269151),(159,103366039732276),(161,97867541938228),(162,95118292983860),(163,1116998268757549081),(164,341682879392931493082250489583291606401164),(166,139101174472756),(167,136353804722262),(169,106115557072948),(170,9298122889581065871412),(171,954868682239672345),(172,103365100077108),(173,68007944125088694094856325),(174,92919806599220),(175,1466420),(179,227060291977303),(180,12550823988),(187,103916399468596),(192,309521584181288440345229762577),(193,37783433390982036237852701),(195,9298113844446847803421),(198,131957436039359),(200,59157582688701210552422921164468854788),(202,1585320400517324825),(205,4612217496515839189024),(210,116556353404969),(211,206716307046453),(212,2251609936497299083896645445173292),(213,27112800355),(214,131957302001805),(216,127558517186695),(217,1135026966959177891),(218,1139536064412590180),(220,125905424130100),(221,127556302217379),(222,103914923008052),(224,139100905906228),(227,12617809972),(228,139098758094900),(230,12544240881519320178708),(231,1031430430359044148),(233,136352327082009),(235,1026915284316102788),(236,138555176222816),(237,851275997957562420),(238,11007066164),(239,37782510954693660795731988),(241,1139547059529613432),(242,188024407941207),(243,103363288014900),(246,97868145918004),(250,1139514621251829812),(251,76472970819351584565772492),(252,124805576818740),(254,92918665748532),(259,11274821657),(262,77380144655278989489971345),(263,139104932864215),(264,8322211925),(265,115465919339363074818424910),(267,139101174136884),(268,64684652355611592850325589),(269,4612231011162609066013),(270,76473708409852867841654809),(272,66498188942734347585355909),(274,8892402629996791210129),(275,102266259734690),(280,8302007727800557142149),(281,139101174267956),(283,1026939476591665204),(284,7859114711802325475380),(285,14020088513048594522141),(286,959348643239198748),(288,574473397422916649530787659940),(293,9150233644883486449689),(294,10551960975468025610271),(297,9335011874131072393349),(300,299612018463099035160114962464),(303,1139536064345866327),(304,77380587629366377950249148),(305,8412688192238989238404),(306,959348643239198744),(309,309521584181274929547153317940),(310,366468035024979071254777266228),(313,1080981019094589574),(314,5030473384961714991453310915715153),(315,37783285817035493875367996),(316,115153910974974218081640473),(318,671110015247155224),(319,136905372737751),(323,9445602249538553487505),(325,7121226928957875716148),(329,8892344059557907267636),(334,63473172392112451738835725021121847326),(335,881479806750249125659288428580),(336,32945590051500394952376348),(337,8265010621120264962076),(338,16644374581),(341,4807448595150206818313201607319620),(342,139102516387892),(343,139098758209588),(344,1657456611449176161),(348,85771907268661),(350,1076474122878681250),(351,1139484376493686808),(354,1720437186572705854),(357,1720435537103675423),(358,77380587498725151291490356),(359,869292596228595764),(361,76473450290556470992035892),(362,9445872497405053116589),(363,9445872497402972512308),(364,77380587593326032367927348),(365,4361203381411245748106015319760948),(368,117110606028852),(371,309521584181274922949278072861),(378,210017861746739),(379,2341937569817568897306398711573332828208375159729540317237),(381,15235268774),(383,8855464082206618361908),(384,136904298913985),(386,567653630429020109679215172128980590936117),(387,14362280022),(388,4353868501142682976288),(389,106110993170504),(390,67103352950414751847989380),(392,62871706672328035255042184),(393,1080932088410931287),(395,4612231011163414650909),(396,117658415562838),(397,4612231017761356972126),(398,1693419988264460361),(404,14093875487145013731375),(405,954868682239672361),(406,9150598488138068492316),(407,7121289985950399873184),(408,9150598491986426708088),(409,77380587431177754084917405),(410,1585320401322631197),(411,869298093987979409),(412,1720439935351611423),(413,64382863906313925882445969),(414,963887432406909062),(416,7221164283057729681927172636057668),(417,3022410836658023881585099899568152),(419,633901471333126026384050086060),(420,131951194325124),(421,106394622251642011513487392),(422,990910679573217413),(424,1013416027151532104),(425,16107888772),(431,702630265440608280),(434,869299742987010207),(439,106114818891945),(440,12986944723789791436832),(445,7896071221203576725568),(450,9150242659781671657497),(459,80273342496881),(461,4259926914618310413552711431088751933951082527),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(472,8120762421),(476,20771641897890264655803451456788906013),(478,9445818439363231744052),(479,954848891298914397),(480,14020088505353087230043),(482,125358017388676),(485,14161526950),(487,132506252222623),(492,2535600813986337444475781106606105),(496,1711436585126035516),(497,1139516821281816738),(498,227055460081726),(499,117110941655092),(502,1139533865389334624),(504,923326993851793540),(507,932334193106534532),(509,1032479776160504647003449081901),(510,986377388634980484),(511,1843368),(512,58337718213841622091759749),(515,1085491218207752349),(517,77380587539282836839481501),(518,1693419988264558693),(521,37783285731455555479003161),(526,1693419988264460329),(527,945897415690972116777819766831),(528,36574286196927722256850973),(531,1720443785253101647),(534,1720443785253085255),(538,1860048774350102601),(540,105016045478050),(541,436896997912944672),(542,7637744768020833730696),(543,102762421323924269040902169),(548,1693419988130267223),(552,126034354072506568654004260),(553,9150598488138068787264),(555,119998505701174801838186500),(560,20771459326487225480858085001590751248),(561,549486988798468127),(563,1860114200593702999),(564,7646777942160861078805805292601373),(572,12544308441011691626564),(587,1531274456545656852),(589,77379554359468629844836509),(590,12544222866020157857817),(591,2353009607231375125407684507205652),(602,188022797295686),(605,124528509545861449134096416),(617,72846082454832482526281868),(618,11695713173775615361090),(619,99136086640974748669124625),(620,7121298999746992775313),(622,126035128804232467466305562),(624,138555177050236),(626,126034354072502719557697556),(649,2515281262251981731506388558430236),(655,14093875487145215057967),(659,1139533859148005463),(666,14094852772111974023247),(669,3189150858733464753756798055739965689267740701),(670,299617157098853710880593018912),(687,1139531116677685405),(688,2271899778577775274351287710793772),(697,563016480854884414),(709,1157557610485874752),(710,15571009699),(725,9150666055327692898502),(737,105564323971112),(752,12617801780),(766,9335074942122001604804),(770,1139547611096064025),(771,12987070831177568067609),(773,657599221734514753),(778,16979255349),(785,131406002446473),(794,1135039063399366860),(802,1116971880478351369),(812,71637267518373420260819076),(816,9335137974922853712048),(826,940937193163764750515459170377),(828,911192180528506421730907848784),(829,77380144848943668400619695),(835,309520979644560129890420490272),(844,139099160649753),(845,12986944728737794744349),(875,7084207323526202335257),(888,116556353404981),(913,9150341745570678341657),(923,657599221734514741),(928,106115691282594),(932,1711436585998581852),(934,12752142471),(935,3547445),(936,14020088513050473963612),(938,1585329197751197713),(942,9445872513898264404125),(947,3557105689),(949,11946811551),(950,3547417),(954,968354193227153438),(955,3547421),(956,285879952133892016286159076835422305820011334675677228),(957,279807698323500492044639010848),(958,3547423),(959,130307430326404),(963,563016480854868028),(966,3547433),(967,114852565098911131977130029),(968,14942340130748496445506),(972,1044958820420599941),(973,14020088513049064284205),(976,1031448572636569773),(977,1368104),(980,262462633392378466706752110620),(981,66527500738584),(986,125352446599192),(990,3547457),(991,3252551),(999,1720443784515035223),(1002,107598382910851808959569961),(1003,14610298737421724516418),(1005,80273342496875),(1007,1026900988382969956),(1008,123155973701728),(1011,3449173),(1015,1049464617057697924),(1017,12987016787981905371153),(1018,3514711),(1021,954843394345042004),(1025,864771401797632064),(1030,3514721),(1031,37782141889192951520952351),(1033,1134987379439861884),(1037,3449189),(1038,12752142511),(1039,136352327180313),(1040,8892344071105933795465),(1044,963850593599782998),(1051,139101174259764),(1053,124826092412252981700476978),(1054,80273342496792),(1055,1008886589873487968),(1060,13134590742770001485897),(1064,657604719426961424),(1065,80273342496840),(1067,16643432489),(1082,1711471770639147109),(1087,14020088513049668231213),(1099,123153423269929),(1110,111225344837124888237309997),(1132,1711436584387518493),(1137,711649014467035166),(1155,1117012568181407864),(1156,14020088513050473963580),(1158,869298092913451057),(1167,981897982155628597),(1174,12987016787981905879113),(1176,35062427860559644097486873),(1181,105561236963369),(1187,117655865049153),(1206,136905372770497),(1217,106390084249006641368277023),(1226,136348301197342),(1229,1026907584580100126),(1231,77379554359460933263442077),(1233,1121514519011033236),(1239,1044961022799651021),(1247,11275280409),(1254,14093861976347406483503),(1265,1013428677844287695),(1283,9150666049822886010953),(1287,3416421),(1288,1540284404713701407),(1289,3383639),(1290,3416445),(1292,37783285731459402226376733),(1293,309521886338974382107604516896),(1294,37783433323428041827393568),(1295,130857454428326),(1296,1540295949854367775),(1298,3383679),(1300,37783211921961261162004511),(1302,13872514559911377379401),(1304,277331515939669825596911108140),(1308,9150310206077084893214),(1309,277332120402534598015944507438),(1311,36876591425296876916408352),(1312,4058720597062372016160),(1314,37783211944482009554321440),(1316,3416405),(1320,1720443785052012638),(1322,8855464092651978825812),(1323,3514709),(1326,869296994543542434),(1328,131956764688553),(1330,9445872508951536042172),(1331,262470492037476332793191841836),(1339,140754200223957),(1340,9335025395928627650708),(1343,1116972980930379896),(1346,1080989263015518232),(1348,1153060608063275196),(1351,1134960438653132824),(1353,3449209),(1356,9335052421375286984858),(1359,136350113235064),(1360,5829873742162616893465),(1363,9445602257235269124253),(1364,1711436585662906428),(1366,115465034201918700304212055),(1367,1720443782971244575),(1370,86867928686625),(1372,3449175),(1373,3137879),(1374,3449161),(1376,1139547609352544449),(1377,257520848090832965900962103304),(1386,107599010140684363212816420),(1393,9335097462319832735908),(1394,127558718202031),(1395,14428651544),(1400,12987016787982039588881),(1403,15385147560759206117436),(1406,1720439935150284831),(1410,131949516365848),(1411,96718234826099057001496593),(1413,4612231011162609123357),(1415,1026926273861558336),(1417,12987016787981905764384),(1419,3514697),(1420,9445602257235269116061),(1423,12544240884268099321929),(1427,13023964332520402362460),(1429,117658348167263),(1432,515044718533180521813973803150),(1435,666600918867148824),(1448,9445746381769663594653),(1456,3481969),(1457,9445872482558760181905),(1467,131956764827817),(1469,1535745066797269000),(1471,869298093987987615),(1472,12986944728738130296861),(1473,1720439935150301243),(1480,1080991469085769894),(1485,139104932995241),(1496,9445602263832338890897),(1504,14362984647),(1508,12987070831177568526368),(1511,116558702747780),(1514,99136086640974748803276808),(1515,9445872482554397073432),(1521,11275280437),(1522,2150128559605231334346751075393563),(1530,16712081633),(1539,116561924366485),(1542,136353871331448),(1543,1720439935351873598),(1546,869298643609600157),(1548,869292596161462434),(1551,125358352932996),(1552,119688268305299409180672066),(1553,1139543209829220512),(1555,1720439935486115902),(1561,1657386792460812336),(1564,188022327492639),(1566,12953469103),(1569,136353871233054),(1576,8560320698771720708229),(1577,13872496543863466139721),(1578,1116978477548609557),(1582,309520072839564499569741529136),(1587,1693419988264484949),(1588,954849988797194324),(1592,16040476847),(1597,4612068869480053448724),(1598,287231409033736142290602426388),(1599,11946737727),(1603,562997787680579615),(1606,513182367407178999585857060348490175553606),(1609,118210385412126),(1610,14130629332913497563162),(1611,206716307046485),(1613,1711436585461653564),(1616,14020088509750529450013),(1617,1711436585461653596),(1618,9664798852),(1622,9335065929974743187652),(1628,210014640627806),(1630,990910129817288852),(1640,4612231011163414446111),(1650,1153027620096835759),(1652,257520848090832965900827885576),(1655,1139540462862303419),(1656,1071980970558218406),(1662,8412688192243149996164),(1665,37783285731459404239716384),(1671,37783211944482007742152735),(1672,57126357185280545155973151),(1673,14610298741271156064322),(1676,131957436039345),(1679,136905372475561),(1680,1085473625552068770),(1682,8154415732221310812292),(1689,37783211944464413677051933),(1702,7674638256168252850309),(1708,309521886338974382107604000793),(1709,12986944728737324933137),(1713,35667591737635661448208404),(1714,9445872513900143747292),(1715,299617157098894243277373513760),(1721,1720437186371412047),(1722,36876591366748432358686752),(1725,2535593389368158013301776670228512),(1743,52896666541324006669254792),(1744,1720443783441211454),(1747,4612172460519766794272),(1748,139104932995301),(1751,1261083214357930004),(1756,37783285790007848797380640),(1757,9335137998564367016093),(1759,1153060608667254963),(1761,119860593524760),(1763,792726454290980997),(1764,792726454291046533),(1767,9445872506202622533789),(1775,1720563081526566943),(1783,2150173130585465956269840052797468),(1784,113945760035719670531948623),(1799,1085493419445690537),(1815,105014904504479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695758 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e41ca8c070f41 0x19c6e7840b0666 0xd841f1835d006e 0xc44a87410c5e) (w 0x16dc01a82b8806f 0x1c14385869d094a 0x22ba041c0f30c5e 0x1c7439088b101ea)) (q (w 0xc01b888f0106 0xd8c4488741039e 0x229c1b0889507c6 0xf4447400380f2) (w 0xd0201bc8af0a62 0x1c442b48513075a 0x28944068c0f058a 0x2114421884d141e))) (q (q (w 0x228422c8421063a 0x22ac44e848d006e 0x1afc457854d0dce 0x6dc11940378d5a) (w 0xce4607839b01b6 0x21144218a0f144a 0xdc451803d881a 0x22bc54286bf0d5a)) (q (w 0x227438e87211162 0x22541f1834f1156 0x1e4453854d06c2 0xc45483631122) (w 0x22bc542803c8107 0x1ae42a688ab113a 0x1e445386bf1152 0x13b45eb8258807b)))) (q (q (q (w 0xf432881250616 0x228c03c88a70a9a 0x49201ec1131152 0x314c01b884d0142) (w 0x22c435f86ad0bb2 0x1e4453854d0016 0x229c5eb88a11152 0xc041803d00f2)) (q (w 0x1d041b0834f07c6 0xe1b18891112a 0x12bc28a89e31b85 0x10046e4802d0462) (w 0x120444a835d14ba 0xb7441e83ff0986 0xb3a01bc0fd020a 0x2d441af403d82be))) (q (q (w 0xd4448483ff007a 0x21a450a8a93063a 0xdc4528aaf10ce 0x224444a8741069e) (w 0x1afc45486d506c6 0x15ca01bc0031166 0xdc453854d0f6a 0x22cc1a783631122)) (q (w 0xde00588b10006 0x22a4458831d1141 0x21a4549800b0d86 0x92201ec8b3155e) (w 0x37246e382310c6a 0x130c0f483530386 0x3344453872b07fe 0x228445988a90bb2))))) (q (q (q (q (w 0xf4452800b1162 0xd3c01b837d0702 0xd8c44888950e82 0x179466840378006) (w 0x164c70788a1004a 0xa9201ec00b1162 0xf6005803d14c2 0xffa041ca6107fd)) (q (w 0xf445380831c1e 0xd3c01b81cf0b26 0x224444a874106c2 0xde00188b306c6) (w 0x3054124808110e1 0x35d444781c502ea 0x22c435f8a1917c6 0x22544b68d210c4e))) (q (q (w 0x228c27e854d0daa 0xf45bb8be2807b 0xc4598037039e 0x22543a083631122) (w 0x44c1a7836106ba 0x101c11d888e807b 0x22543878867142a 0x2f8a040c6bf0daa)) (q (w 0x20431e86770bea 0x22cc3958d210c4e 0x22543a08003039e 0xdc451834f06ba) (w 0x1bba040c03d114e 0xc5401f883b091e 0x19540d587bf0552 0x1843c887d714ce)))) (q (q (q (w 0x2c5c33a89cd0e1e 0x154c5248a15144a 0x2114421884d0ab2 0x22bc2ef8a2d0ae6) (w 0x227435f80410102 0x8a41b188911156 0x22cc45186b50daa 0xf445388a10b2a)) (q (w 0x1d040018037039e 0xf6089834f112a 0x101c447823b05cd 0x319c4228a15112a) (w 0x228c32883510bb2 0x319c182884480c3 0x20635f88ab113a 0x4b408283430515))) (q (q (w 0x2041ff86bf112a 0x229403088af150a 0x2c45886bf0082 0x18645488a30daa) (w 0x2c45887ab0235 0xf44548061114e 0xc45980371146 0xd841b187411122)) (q (w 0xde0118003912a 0xf61df818711ad 0x92030cc950e21 0x1443ef40818416) (w 0x17442f285d9004a 0x2c2c00d40518692 0x20e028830f0196 0xe52042c1b90049)))))) (q (q (q (q (q (w 0xcd204ec72b0512 0x1440c040a189fe 0x14600d885310a2 0x323206dc5470ae5) (w 0x210c5128555084e 0x3d6234840c81e7 0x37207bc33b0789 0x5bc4534127987a)) (q (w 0x50209ccab511d6 0x4f603e81e702b6 0xdb40a0c2f10045 0x21c40c4888682b7) (w 0x6140c588a682c3 0xac6cf82de830f 0x50c03e8e2f03b6 0x20f40c5c1ed0116))) (q (q (w 0x4a40af889504fa 0x1f84073818a8357 0x3e40d581891236 0x4e40c3816101fe) (w 0x2209cc16302be 0x134c232846b0166 0x24c073807d1a9a 0x2403983488013)) (q (w 0x3e407f81e104b6 0x57c1b482df0126 0x1ce073813c8013 0x76c039800b153d) (w 0x24e005892e80e7 0x22c2004c00900e6 0x2400588f502de 0x260ad81630272)))) (q (q (q (w 0x9f441e81fd07fd 0x5cc44880ff01f2 0x2409c812910e2 0x614005888a80e7) (w 0x260ad800900e6 0x2c46a817b1161 0x200a004c00902b6 0x1ce4df82f10376)) (q (w 0x6ca059cb9b125d 0xe8209cc4810446 0x2c391413d912a 0x1ca0b0c13d03e2) (w 0x4f41d083490bde 0xe840498161004a 0x2254103890280e7 0x225434c88128127))) (q (q (w 0x24c40983490166 0x8742fc81ba8127 0x4f63b388368167 0x20f409e80b30049) (w 0x24e40980930692 0xc32059c2d3137d 0x158c10b810d0946 0xfdc1a482eb0166)) (q (w 0x20a403c809307fa 0x97a059c813000e 0x124350882906de 0xcfc3ae80dd14ca) (w 0xd2439080730a62 0xfdc1fe80b3120e 0x126409809307e2 0x25b409ecd1f04bd))))) (q (q (q (q (w 0x1cc1a489a31052 0xfdc1fe80b3120e 0x586409809307e2 0x984560813d1051) (w 0x1240b080ef029a 0xfdc03980b3120e 0x1c8404983f107fa 0xfdc6e183491026)) (q (w 0x12604983f107fa 0x97a059cb9b0691 0x1c48380b31b52 0x24c1f883f707fa) (w 0x29da059c8130692 0xd2441e83850e32 0x20a440980491006 0xff448f40498166))) (q (q (w 0x2ce04983f707e2 0x2cc48386051079 0xfc440983fd0692 0x24a059c09307ee) (w 0xadc0904093802e 0x7611e801c81df 0x162090c1030631 0x1b0418e4059906e)) (q (w 0x5865e48210827b 0x8420b7c199050d 0x1b0c194417383be 0x616359878e82f7) (w 0x30620c3c4130421 0x1b0c28f418b82be 0x6ce28283348357 0xc6a0dcc5ff1461)))) (q (q (q (w 0x1cc16d41bb8d56 0x71600585aa837f 0x28ea0e7c6ad07f5 0x17fc2b041d18c02) (w 0x77e35f846883ab 0x11820f4c2eb07b1 0x1b0c18441f389fa 0x81e240833c83fb)) (q (w 0x52a010c6b70041 0x1ad424c41498292 0x92105c4770422 0xa34012421d8bf2) (w 0x8ae14880248447 0x920e1c1c30049 0xa04012412d825a 0x8c614b8024845f))) (q (q (w 0x9211dc2990049 0x17ac012423d8bea 0x91e2f78024847f 0x92124c29b0049) (w 0x7fc012424f850a 0x1be037802483ff 0x92036c06d0049 0x784012415d82ba)) (q (w 0x7ae0f5802483c3 0x920e5c1cb0049 0x80401242038406 0x82610480248403) (w 0x75a012c2050049 0x1b0407941d783e2 0x2c3058a7e81e7 0xef4692810c83e3))))))) (q (q (q (q (q (q (w 0x7c44018721042e 0x2cc02488130692 0x2142da40498126 0x24e11d8208810b) (w 0xe9c17982eb0109 0x2ce41e87ef00e6 0x200c17182ed0109 0xe9c53f883d12da)) (q (w 0x8163f7834900e6 0x81212dc7a30b95 0xc2c40140b38166 0x142102c39705e2) (w 0xd941c5818f0326 0x8ec2a6830f11c6 0x1cbc35f80c70f0e 0x12437383490fb6))) (q (q (w 0x214c2ec8a7f107e 0x1f7c6e182f3025a 0xe9403980e30166 0x6bc1fb83fd07e2) (w 0x1460248a7f107e 0x1fa042c23d0109 0x29242288af7058e 0x29fa03fc3af09fa)) (q (w 0x38e39b80b38016 0x4e418685750525 0x130c35484a709c6 0xe9c03983490902) (w 0xbc440180490dce 0x38c41e80b302be 0x142c5bd84968273 0x214400d806501a2)))) (q (q (q (w 0x200c024819f033a 0x4e43fd83af05e2 0xbcc04287df040a 0xe9c071883d0166) (w 0xe52068c34900e6 0x4e43fd80d10106 0xbc4401872b0476 0xd24024820505e6)) (q (w 0x20e05980e3107a 0x6c42880cb0221 0x20f41a4816502da 0x1cac041877501c6) (w 0x2cc41e86d70692 0x4b402880b48037 0x2cc36285e1027e 0x38c0af83490476))) (q (q (w 0x7c440182f31a22 0x1fec08188e302e2 0x12407181bf0d56 0x20f4059801b107e) (w 0x1f7c35f826a80a3 0x12410282f3010a 0x20f41d380730692 0x6c41f80b301c6)) (q (w 0x16341d1401b80a2 0x91c00d83a704b6 0x2cc41e82f30692 0xbc40aa89808093) (w 0x3f400d405185d6 0x28a039c02b0037 0x1e8c10440838262 0x1a5c15d85a10ba2))))) (q (q (q (q (w 0x96a042c6110d6e 0x19145ea40a39782 0x2b2068c9b31116 0x59a022c0b1008a) (w 0x44642180e38f46 0x4c645980071145 0x155c2ef81110891 0x215c17588911142)) (q (w 0x80a09cc6b10d8a 0xd3415c416d8396 0x6be11582028327 0x6fe3d182470411) (w 0xbc40f8c00b13b9 0x10e41014205914e 0x7840c5420985be 0x8020a9c153023a))) (q (q (w 0x78404d422b836e 0xaac33e409b848e 0x93c2e6858f0cee 0x91c0f086490136) (w 0x98603c897084bf 0x6400a800f0091 0x70409681c6801f 0x661bd8970802b)) (q (w 0x5620e0c22d1159 0x1e4459401d803a 0xb7421c8200845b 0x9c611884d884d3) (w 0x86e447821b1165 0x6741c9822f0935 0x4ae095889a84fb 0x22a4010c3af0041)))) (q (q (q (w 0x4fa140c8af1142 0x1bc1a4428382d2 0x4c024406d80da 0xd32006c017001a) (w 0x120407e8049097a 0x1d243cd81d48027 0x22cc2af888e802f 0x153427e84ff1122)) (q (w 0x1afc22c8d670a7a 0x75635888a3115e 0x22a411f81cb0481 0x40401f83a9075e) (w 0x224468987bf07a2 0x2c5c29f854d09f6 0x1afc4268d670a7a 0x228c45584d1192e))) (q (q (w 0x159425886c508b2 0x34211889d0d62 0x22840ea800f115e 0x164c57141d585d6) (w 0x52c4548035047e 0x40401f8087075e 0x226c459818f067e 0x1b1427e84d11122)) (q (w 0x152c29f85650962 0x116429e84ed0a9a 0x1efc172884d162e 0x212c5b082b11a26) (w 0x1afc6b3889d0d8e 0x340ea84030d62 0xec417588af1146 0x21e27f888e806b)))))) (q (q (q (q (q (w 0x1ac435f84590a7a 0xbac01a88af1146 0x153457340358762 0xebc613859e8203) (w 0x83430788a9069e 0x1c8419f8dbb14ca 0xb9444d88711166 0x116c22684ed03e6)) (q (w 0x40465c856f0ad6 0x283c44e80350ca2 0x20344218a25108a 0x1ac435f86c7109a) (w 0x7561d882eb1146 0x213440680870ae1 0x1fc00b41f3992e 0x325c4228a150daa))) (q (q (w 0x2d8a00bc5430a96 0x224444d88710e42 0x159c17280171166 0x227432881f308b6) (w 0x325c426880d06e2 0x3401a81d50a9a 0x5c5c0888e802f 0x75464b884d101a)) (q (w 0x25ba00bc6f105d6 0x5c172807f8616 0x2b9a00bc0350ca2 0xc138887102ea) (w 0x22cc19f80359136 0x22ca0bac89b09fa 0xd4187833f0f0e 0x5c172889b02ea)))) (q (q (q (w 0xd617588a305d6 0x86c44d8c23115d 0xb94043856908b2 0x1b1c426880d02c6) (w 0x1ac400b80350d7e 0x21e450800d0202 0x5c40be81031169 0x21e01a8017010e)) (q (w 0x21c463817d1145 0x80a00bc017006a 0x8ec3d181bf00e6 0x174444d8b05020a) (w 0x5e175801705ca 0x44a01ac54b0185 0x1a84384408785c6 0x192c4d7800e8187))) (q (q (w 0x3e33f86770d3a 0x2b940e58c510049 0x164c0d88b910166 0x12a2012c7a3047e) (w 0x13f44c041018326 0x3a0bac97112ea 0x33a2007cd650c4a 0x228a032c3af00ca)) (q (w 0x2c42b4193951e 0x7561178ce48397 0x6b40a4810504e5 0x1a840ea81270816) (w 0xcfc27680670eba 0x19e006808712fe 0x122093c0fd0049 0x9205dc2730176))))) (q (q (q (q (w 0x3f405d40118022 0x19c02584ed0022 0x88465e4011810e 0x3da012c2730092) (w 0x33a432282530332 0x4141398cbd0752 0x1164503854d02e2 0x4408189b311ea)) (q (w 0xcfc033804b13ee 0x21c4bf89dd09da 0x8f436f800e8023 0x12c06e823b1aca) (w 0x25fc2768127001a 0x1e8c678400f810e 0x197c16a863d120e 0x754370860f044e))) (q (q (w 0x334383870b1512 0x6544058b6113ee 0x183c33c4067801a 0xb7c35280c3097e) (w 0x8a4320853a8187 0xd3c3a080351482 0x5f4240834d0186 0x2d84408877d0a9a)) (q (w 0xd4c00681951016 0x6dc6d78200806b 0xc3c1f182c9045e 0x28943d182f5006a) (w 0x2044402876d0e9e 0x40c47a854d032a 0x27dc4d98a0708b2 0x27bc043897f09da)))) (q (q (q (w 0x27740be8503133a 0x1aec00888d5019e 0x22c40e5800f13ce 0x2aa007c00d0016) (w 0x241c3398031012e 0x1bc31480930402 0x48c0598dbf1532 0x41407e82df0026)) (q (w 0x40c3a081e10342 0x37411d821f1846 0x44007804b024a 0x21c4bf84ed0396) (w 0x34240800b1162 0x462a68c42801f 0x8c427287a30455 0x33a4445880700ae))) (q (q (w 0x11641d780650ade 0x26cc4f389f7140e 0x40c47a817101ae 0x22c4009c1270022) (w 0x25fc4ee800f1386 0x2c42b80870016 0xcfc11d80b48063 0x12c42b800d024a)) (q (w 0x13fc46a84ed0062 0x25fc4ee800f1386 0x2ea007c0870016 0xc611f85930362) (w 0xf1c2c7863d0389 0x281c56185a10ef6 0x326c4d986450582 0x3f401889e70c22)))))))) (q (q (q (q (q (q (q (w 0x1d544038a0f142a 0x222c2a6817108be 0x13b4081816f11ea 0x270c35b808712fe) (w 0x27dc28288d509fa 0x1cb442b89fb001a 0x2c4ee88b1001e 0x6fc0158202801f)) (q (w 0x303411d82470f46 0x3c42b808712fe 0xd34606400f8016 0x130c24084ed0063) (w 0x27ec46a850b1386 0x3c043897f00f2 0x130c2408030806b 0x12468c816c8063))) (q (q (w 0x6c407e85c907a2 0x12e2c987a304b6 0x1bc058844b007d 0x8fc025403f80fa) (w 0x8c401f8c0c8097 0x135c610888b0f7e 0xebc01087cb0182 0x26744f784b1140e)) (q (w 0x13b401889c3033a 0x1e44fd89e70c22 0x26cc4fb808712fe 0x3c45880350096) (w 0x34203403f90ae 0x21c4bf800f006a 0x88c3a0400f807e 0x3a01ac00d154e)))) (q (q (q (w 0x30c080400f8016 0xb2418780670706 0x8c40368201036e 0x1aec07e80cf0342) (w 0x20443a78a0708b2 0xbd4240880b16c2 0x270c08188f50a9a 0x279c4038a49087e)) (q (w 0x2c4c4028a250f46 0x5f400781271366 0x27744fb88b111aa 0x196322810e807f) (w 0xcbc03ec1c31819 0x8040db82c9061e 0xfc032823100da 0x40c47a854d05ea))) (q (q (w 0x20143b6874f144a 0x1aec4d98b131022 0x27dc007812713ce 0x235406789dd02fa) (w 0x343d180fd1162 0x217c406834a807f 0x27dc0be800f11b2 0x277401f808793f6)) (q (w 0x173a01fc8b111aa 0xb7c35282b3057a 0x80403e800d0e82 0x1db4032823100da) (w 0x3f44d98b131022 0x3c05283d10f46 0x196067817d13ee 0x279c4d98459093d))))) (q (q (q (q (w 0x1944e186bd024e 0x27740be89f7001e 0xfc45888d5019e 0x277445888d5010e) (w 0x29e41c180c2807f 0x19c0828273004a 0x1e8c09380fd140e 0x23d4099880b16c2)) (q (w 0x14c44d9810308b2 0x27dc4ee800f0902 0x4c4e14025867e 0xfc4ee88b1004a) (w 0x279c3088a1a8027 0x27dc02586d50a9a 0x23d40b886b7001e 0x22c400989fb0206))) (q (q (w 0x414039401393ba 0x91c3d181bf0406 0x207c00980258476 0x1da009c8571162) (w 0x117432f86410c7e 0x19607e806c807f 0x10f4164804f0455 0x8c40328085014e)) (q (w 0x27bc01f888b033e 0x206c4d986b7133a 0x1d442e8b6110b6 0x40c47a8165026a) (w 0x1ddc45880cf0e9e 0x27dc30883e110c2 0x4c03c89fb0646 0x12c4f38a07001e)))) (q (q (q (w 0x279a01fc8d51366 0x1494018404f8096 0x13a018c03f0026 0x1e44fd800f017e) (w 0x270c4d989f70026 0x3e42b897f0062 0xd92018c00d044d 0x3458c403f801a)) (q (w 0x19600681da809f 0x3052033c00d0239 0x340fa4073801a 0x1de0068bb080eb) (w 0x348203ec00d0471 0x346114085801a 0x24e006809e810f 0x1d0204bc00d133d))) (q (q (w 0x34717409f801a 0x29e00682cc814b 0x5ba058c00d05b1 0x3421c40b3801a) (w 0x2ee006818a816b 0x9a205fc00d04f9 0x340a940c3801a 0x360068208819b)) (q (w 0x303412387a30f31 0x4c4bf800f0476 0x2b404c8224801f 0x27c1218245008a) (w 0x67c03b839306c6 0x3a009c72b08da 0x3e45882e310ae 0x80201fc03f071d)))))) (q (q (q (q (q (w 0xfa022c23100da 0xfe027818f0446 0x2fa007c00b001d 0x2bc201ac19d006a) (w 0x2cc071888b100a 0x27ec396850511aa 0x27dc2b285470c2a 0x1b6458800f13a2)) (q (w 0x1d8a03bc85f05ed 0x1914067810f01c6 0x6740cf855711aa 0x3c4e881631472) (w 0x28a04cc97f13ba 0x1e8c5c885c90c9a 0x3c051c593047e 0x52c1c38200817f))) (q (q (w 0x12b401c8033005a 0xb646a803504e6 0x222c3228179021d 0xb240db80450067) (w 0x326c430876d0e9e 0x1adc4fb80cf0646 0xa9c15a8a9f005a 0xd8c07f82df0796)) (q (w 0x342016c07913f6 0x18f413881c5078e 0x21b46d08a51069e 0xecc2c781910fea) (w 0xb0446a8ad50b42 0x205c484830f0646 0x155c07188550f92 0x1b0c4f7802d11ea)))) (q (q (q (w 0x1adc458800f13a2 0x18444d98a070daa 0x1e44fd89f713ce 0x295c03b402d8f46) (w 0x734060883110ce 0xebc28384f50042 0x184401689c301ae 0x26405f89e7140e)) (q (w 0x277403c89fb0daa 0x27dc4f7899d00da 0x25fc27689d10d86 0x86458800f1366) (w 0xd6007861513a1 0x22c417188570041 0xd601a89fa8043 0x2774007808f13cd))) (q (q (w 0x149404a8b308073 0xe4c198857f0a42 0x8c41b1802d0716 0x1140678032808b) (w 0x155c29288f511aa 0x18c0718099005a 0x22c44bf80390b2a 0x2774430876d10aa)) (q (w 0x1bbc42f880d125a 0x8401a86d50d6e 0x3c4e889b313ee 0x270c06b820a805b) (w 0x1bbc42d87e7005a 0x84458800f13a2 0xb601a86d50d6e 0x279c01cc8570145))))) (q (q (q (q (w 0x1de2036c00f008b 0x2174512843516c2 0x1754308875110aa 0x1b0c4f7899d00da) (w 0x1b544fb802113a2 0xc8418a800f1366 0xe2036c035005a 0x1f5405c4039801e)) (q (w 0xeb462e841f09ae 0x2d8401c89e7140e 0x21745128abd1036 0x1154375885510b6) (w 0x1b0c4f7806d0c2e 0x27dc35b802113a2 0x22c400789b30daa 0xd40168321062a))) (q (q (w 0x215450981e4805b 0x11201cc00f13a2 0x8436180391946 0x2744016803513ee) (w 0x8645882e3001e 0x1e8c12382fb04b5 0x80c0158048805b 0x1e8c12381bf01fe)) (q (w 0x8407c88570476 0x2aec109403592fe 0x1f5c069882b08ae 0x2014021810f0f22) (w 0x10ec0cd88550ec6 0x1b0c02b86d508ce 0x8ec12387a3037e 0x8432889ef133a)))) (q (q (q (w 0x1524458817112fe 0x1adc4d9803511ea 0x3c4e8861513f6 0xac652400f90ae) (w 0x1e8c0df80130406 0x84015c23b048e 0x215c4bf800f13ba 0x2012007c8b105c6)) (q (w 0x8bc039402181c6 0xc201ac04f007e 0x1cb401a40398446 0xfe3438d7a806b) (w 0x1162a8811709b9 0x25fa027c52303c5 0x25d202bc9fb00f2 0x2c007406d840a))) (q (q (w 0x1ce07f8048801f 0x17602e826100d1 0x28a034c2630091 0xbac007404b8096) (w 0x2cc129872c80ef 0x1d542108871111e 0x229400b8ae706a6 0x1b1444d8003155a)) (q (w 0x284c45388af0d62 0x21344068843144a 0x1e8c0078b05034e 0xba400782e500ee) (w 0x1e44b94017801e 0x25613089c4811f 0xe2047c08f13a5 0xb7c1c582b3045e))))))) (q (q (q (q (q (q (w 0x130c1a6403986c6 0xd4c65188a309da 0x12c1e588a90502 0x22bc00780370f46) (w 0x21144528a15045a 0x5c11686bf145a 0x26603b88af001e 0x12c01c88751151)) (q (w 0x26409c81970f46 0x1afc5168845142a 0x5c11688af001e 0x3c03b806b00ee) (w 0x38a00bc00f05d2 0x119a025c8eb0a8e 0x1ae4ba85c3048e 0x226a04cc52713bd))) (q (q (w 0x1dc4528017004a 0x287a051c00f05ca 0x6fc16f802d0c46 0x8ec12387a30006) (w 0x5c03b84b11136 0xba400782e50146 0x1534165400f801e 0xb604789c6802f)) (q (w 0x252047c09f05bd 0xfb40168041000e 0x28e0a78972805b 0x25ba01cc7a30071) (w 0x35cc29a40b986a2 0x1dc45040bf8aaa 0x844098400f801e 0x7e007801e80ef)))) (q (q (q (w 0x3ca060c54d0d35 0x7444218a25085a 0x46407584ed09e2 0x6ac3e78043111e) (w 0x1b542a380db062e 0x28944228a150d56 0x3c426880d1086 0x11f427c8044819f)) (q (w 0x16e007805a808b 0x34630b850d0e91 0xbc0d584f103a1 0x151c3e780430ad6) (w 0x28944228a150d56 0x1b54426880d1086 0x4dc1ab811e805f 0x34436a8aaf008a))) (q (q (w 0x33bc0184045942a 0x1414065801c8063 0xa0a00ec00f077e 0x4fa068c00f02ee) (w 0x3c0a140d3801e 0x36e007814481af 0x562045c00f0115 0x3c07540dd801e)) (q (w 0x39600780e481d7 0xc9a076c00f01d9 0x3c0af40f3801e 0x406007816881ef) (w 0x532087c00f0379 0x3c0e34117801e 0x47600781c88233 0x772032c00f00c9))))) (q (q (q (q (w 0x3c033411f801e 0x48e00781e680cf 0x1d2092c00f03d9 0x3c0fc4075801e) (w 0x4c60078216824f 0x8da09ac00f0465 0x3c03e4137801e 0x3ee00780fa80fb)) (q (w 0x9b209cc00f04d5 0x3c59b413f801e 0x51600782a28287 0xaba0a4c00f0f51) (w 0x3c15f414b801e 0x29e00780a6829b 0x2c20a7c00f05ad 0x3c15640b1801e))) (q (q (w 0x56600782e082a7 0x31a0afc00f0541 0x3c13240c7801e 0x2ee00780ba82cb) (w 0x5520b4c00f05cd 0x3c17f4155801e 0x166007805882db 0xf9a086c00f0219)) (q (w 0x3c070416f801e 0x32e00780ca81c3 0x12044c00f0111 0x3c0734005801e) (w 0x576007815c81cf 0x4b2004c00f0011 0x3c00a412d801e 0x3e00780cc802b)))) (q (q (q (w 0x22a066c0e70091 0x7644fd41778196 0x5fe0bf8b0682f3 0x8e1b680231161) (w 0x310a061c0290185 0x30c1a9418b86aa 0x30e07b81e105be 0x235208ac11518f9)) (q (w 0x1220c8cc5518f6 0x75a0cac15901f6 0x3b4024419981f6 0x57406b40e581ca) (w 0x30340cfc0ed0337 0x5044e188b105da 0x251c4e841a181ee 0x6a0d0c1a1034f))) (q (q (w 0x6ae07b8105033e 0x25c44bf89731276 0x69c4b941a18342 0x4040cc80d0834f) (w 0x47402440d1803e 0x95c0af41018296 0x343c6dc8da71a06 0x5d44c081710a9a)) (q (w 0x4a4081810111c2 0x52e0828975091a 0xd3c0afc7a305bd 0x5d635780f71262) (w 0x22fc0ba854d1925 0x25d444d82f30296 0x68435f86af0282 0x292458f89b28297)))))) (q (q (q (q (q (w 0x13f468188070d16 0x27ec1aa854d1306 0x24081810111ea 0x5d600f810513ce) (w 0x23540c580111261 0x277435c88b102ea 0x6840a5897f13ce 0x4740904011803e)) (q (w 0x4600881a6823b 0x486111812d0401 0x52e08b823b0cc1 0x1240bac15d01b9) (w 0x41400781948333 0x69e45181a181ee 0x3b602480ed02e9 0x2f3a0bac1a10021))) (q (q (w 0x41409880fb0202 0x662080c11701ee 0x4044e241998112 0x6a0bac01102ea) (w 0x6f608281b182ba 0x2c9c0e1c5d90615 0x6f400e8133018e 0x26f44dd854d020a)) (q (w 0x5d40d080e9003e 0x5da00ec011034e 0x56407640c781d6 0x740d089b881d3) (w 0xc3c699401d8022 0x4140b281950286 0x5bc448888f02d6 0x22a435680f70206)))) (q (q (q (w 0x441b682f31146 0x7444b801f003a 0x3dc001815e803b 0x374328808881db) (w 0x32c08281bd0616 0x23b465188f68113 0x213450a880d0266 0x1b1a0a1c01f108a)) (q (w 0xc2c328814302da 0x123435f8089007a 0x22600f80ed0d5e 0x374066c0e10199) (w 0x3860658105037a 0x7c476813911ed 0xeac19281b882b3 0x1bac3778d6706b2))) (q (q (w 0x24c424e8ca10daa 0x23344f48a49142a 0x15340998259100e 0x38401e815902e2) (w 0x1abc24686bf0112 0x1234080801f01da 0xf6008801d0206 0x5a418585d30771)) (q (w 0x3744ef80cd1196 0x41400781bd026a 0xf44ea898d13ae 0x7435786bf0022) (w 0x2840a6403d803e 0x224408d81051166 0x1074426880d0206 0x1afc17988a90bb6))))) (q (q (q (q (w 0x7401e8897003e 0x2cac1878336803b 0x6040f48787110a 0x273c185823b0bb2) (w 0xbcc4e589c90d7e 0x3d400f8505114a 0x272c4e489890d7e 0x27c3a6403d803e)) (q (w 0x22608b801501d2 0x5bc464803d13a6 0x28607b88a505e6 0x194420680350285) (w 0x4e401e830b1192 0x272435f80d50432 0x229405089b705e6 0x7c00e8011138e))) (q (q (w 0x23a43aa8884806b 0x273c08b811d04e2 0xf600a809f0296 0x3bc3f980931109) (w 0x42407884ff1656 0x2134406803d1192 0x27c0a589cf081a 0x45c098801501f6)) (q (w 0x3dc05089b7006a 0x22944e489c705e6 0x7c00886bf003a 0x184401289f6803b) (w 0x5c42a689c31b4e 0x279c4588c430342 0xd600f89dd13f6 0x3cc00b864309a9)))) (q (q (q (w 0xbf40a8403d8292 0x24e2a6817106ae 0x166c2ce810b03f5 0x11e408a825104aa) (w 0x52401e8359002e 0x1df45248a250126 0x204440388050f1a 0x369c5e48d0f0c3e)) (q (w 0x4a40b789c309fa 0x1acc4f7899d06da 0x22c40b8854d143a 0x5e00f86d513ce) (w 0x270c01ec43f1365 0xc3c5248105032a 0x14140d98d0f100e 0x3dc0b8801711aa))) (q (q (w 0x27ec35980351886 0x22c44e889dd13ce 0x5e00f8011003a 0x45c07b80fb1819) (w 0x4400e89d1002e 0x3340d8811e8023 0x9e45544017820a 0x4200ec31f0a16)) (q (w 0x1dc45840118016 0xc7203bc011006b 0x582017c6c3005e 0x26ec0718009100a) (w 0xb7a049c01f0a8e 0x22c43d180f7006e 0x12c40038050806f 0x3a204fc21102ae))))))))) (q (q (q (q (q (q (q (w 0x2860f081eb00ea 0x1340238249015d 0x4dc6ad81071116 0x15bc22584cf1366) (w 0x38c05288050346 0x3dc0a980a105be 0x27ec0f18189002a 0x12c404f89f712fe)) (q (w 0x7c00880370a8e 0x4941278346813f 0x181c45f80eb00fa 0x151c0358247100a) (w 0x7c07b86e70022 0x29409681ae80d7 0x174447087a305be 0x1ac4b88019030e))) (q (q (w 0x12c407b82f112fa 0x1cbc00880370d86 0x19ea035c09f0dce 0x133c257877f183e) (w 0x93c1878a4509da 0x67c075807d0116 0x7c07b80110962 0x270c0108bc881c3)) (q (w 0x6240c188d501c2 0x279c4fb897f0d66 0x1b9c36a872f00d6 0x442a38037013e) (w 0x22c2010c00b003e 0xde00888b3000e 0x1ae4bf80071301 0x84008803705da)))) (q (q (q (w 0xdc19589c2806f 0xde00880210422 0x1f204fc2ef1161 0xd3c45f80f7103a) (w 0x25fc2ed8573062e 0x842a3809f12ee 0x74c00f80370022 0x176c00c40378042)) (q (w 0x38600f897712fe 0xdc07082ed013d 0x2c01080110962 0xde0aa89fa8043) (w 0x27da028c05113f5 0xd3c0fe409f8626 0x1640b184ed071a 0x45c3908087021a))) (q (q (w 0x84258809f006e 0xc940d440598022 0x340c51f803b05f2 0x1414064803f143a) (w 0x1b542a386c302fa 0x1a9c67e403b8d66 0x1764067831c807f 0x227445888a90616)) (q (w 0x21e00f836d0d86 0x3ac063815d007d 0xba01fc01f00b6 0xbe00f88cd1182) (w 0x12c06c842d1421 0xbe41928a13144a 0x291451f880504ae 0xbc28286071a06))))) (q (q (q (q (w 0x1aac36a85470d86 0xbe010830b0022 0x3fc01781711541 0xbe07b819f0092) (w 0x279c01dc03b11a9 0xfc017899d13de 0x12c404384cf026e 0x7c02c80110042)) (q (w 0x8402c808705e6 0x5bc01d402f8022 0xbc4ce89ef13ce 0x440108059010e) (w 0x70c000402f803e 0x7c45888a91146 0xfe0be81728077 0x61c16f83631335))) (q (q (w 0x3dc4dd87a30002 0x44418e404b803e 0xbcc2a386c30096 0x315401f404b8616) (w 0xa54068403f91aa 0x63c5bf823b010a 0x61c47a803f0196 0xec02589f71386)) (q (w 0x442a386c3005e 0x27a2010c00b0042 0xbe00f89e7036a 0x12ea01dc4b100a1) (w 0x1dc01d800701c6 0x1ac00480210a8e 0xbb401a403b8022 0xee008806b0076)))) (q (q (q (w 0x103442182ef01c5 0xbc01d89711386 0x151c36184b10422 0x22a2017c0210022) (w 0x11644b7403b803e 0x10c53381850382 0x180464d83c11706 0x28944068b6104ae)) (q (w 0x37c42b981bb142a 0x2114421884d1096 0x151c361840d0ba6 0x1844359889d0daa) (w 0x4401d803f9162 0x25da025c02f0042 0x14600f89e705e2 0xa740e786951871))) (q (q (w 0xf045c1804314ce 0x203412b86011936 0x6ec50a8a13144a 0x210c4268df10ae6) (w 0x37c20685d3108a 0x1b5437385470d86 0x10e00f86110d66 0x22c1878c7f04ed)) (q (w 0x235403e80eb03c2 0x10c4bf818301ee 0x12c02886b30c22 0x8400885470d86) (w 0x25da025c02f0daa 0xfc00f89e705de 0x7c17989e6807f 0x144021814680a3)))))) (q (q (q (q (q (w 0x84008804b007e 0x24c4bb403f805e 0x444206404b803e 0x369a028c5470d86) (w 0x1664bf89c30012 0x151c025861100a2 0x36e43298da68097 0x25dc4dd80090002)) (q (w 0x7c2a386c313ce 0x64177804a80a3 0x14430880590ba6 0x151c258802f007e) (w 0x6600580210022 0x222017c0750061 0x44258803701ee 0x9d2018c00b0032))) (q (q (w 0x13b4060814f0706 0x59c0fe88f5100a 0xd3c1b18047009a 0x3dc2a3874d03de) (w 0x5f410a8235026a 0x3ec0ca88d503ae 0xdc08b8007026a 0x12c401a80f702de)) (q (w 0xc400c80210022 0x223a003c00b003e 0x22a42e9831702de 0x2332018c01f1162) (w 0x279c0b6816f062e 0x356446a403f803e 0x1acc308804302de 0x442a38031007e)))) (q (q (q (w 0x1b5400c80210ca2 0x38a003c00b000e 0x1b0c2068843034a 0x7c10889bb0a8e) (w 0x84008821100f6 0x4fc0894031800e 0x228c0c980bd018a 0x7c37386c31152)) (q (w 0x26ec0b68000807f 0x92a025c01f13ce 0x270c46a8da70166 0x12c30880431ab2) (w 0x1b9c32885470e5a 0xc401f805f0daa 0x440108019000e 0x7c2003c00b003e))) (q (q (w 0x6600380110132 0x59a010c00700d9 0x7ac07f88eb0aae 0x1c008819f0092) (w 0x19c0ca403181ee 0xc201fc76b0e9a 0x133c421813705e6 0x229c4ee830b027a)) (q (w 0x1c4ea80110962 0xc6005801f0042 0x82021c14112e9 0x77c46580eb028a) (w 0x4436185d30d8e 0xc435989d7131a 0x7c00389d50032 0x10a00cc00703e2))))) (q (q (q (q (w 0x275400085d90616 0x1c00880191372 0x8600381f1003e 0x840f885d30001) (w 0x1c4ea80191372 0x1ca000c01f0022 0x3dc0cf800781f2 0xbc401589768023)) (q (w 0x2794000803b00c6 0x8743654019803e 0x645fa89e68043 0x6600f800113ca) (w 0x3dc08280fb0035 0xc60d589708037 0x674065809d012d 0x234a01dc23b0e56))) (q (q (w 0x26c0324043819a 0x574073812701ba 0x18c01d8141181a 0x3406e404b8002) (w 0x170c07e804902ba 0x3dc08280cd048e 0x4031803b0096 0xdb401388b08093)) (q (w 0x8ec007838c8097 0x22c401380030e56 0x1d2001c00100c6 0x1fc00d8b0f04be) (w 0xc4000858b1302 0x9e00f80190d5a 0xc401381690171 0x1afc0008063117e)))) (q (q (q (w 0x18c01282f10032 0xa410040258002 0x784606815d01ae 0x5e400d8075049e) (w 0x1f9c01e402781ee 0xc7c28586ef10b6 0x25fc0d589c30d72 0x18c01386d511aa)) (q (w 0xac013c0010aca 0x640248003004a 0x28a001c00100c6 0xc012c9d1128e) (w 0x8639280208007 0xe00080630006 0x17643d582f10171 0xc600180010032))) (q (q (w 0x57406e87a30019 0x3dc0828c0d019a 0x362e8800100c6 0x4c040812300e1) (w 0x9c11d81bd001e 0x17440008063020a 0x6401888b1001a 0xe000827f0006)) (q (w 0xc006c00b0049 0x5a402180dc8007 0x4144fc89c1001e 0x26c403c81a1037a) (w 0x1afc45782f112fa 0x273c00080630032 0x744e040138006 0x22bc00b81ab11a6))))))) (q (q (q (q (q (q (w 0x13844d8897d0d66 0x4c4fb820f0602 0x40318003139e 0xdc03540038032) (w 0x12c42b28095005a 0x377c47740138082 0x5ec05b40178c02 0x155c6ef84b515fa)) (q (w 0x73a00ec0030d86 0x7661c801d0d2a 0xc7c04580eb11a9 0x66c54f4025861e) (w 0x9e07b80ff019a 0xb605280db153d 0x76001801d0031 0xc61aa855707c9))) (q (q (w 0x192433e88210b99 0x2c41278247037e 0x12c438f804f0142 0x402582f100c6) (w 0x2f946f740378006 0x93425a861d0792 0x21fc3be8ab90dda 0x21bc434847d10aa)) (q (w 0xc4514880f00c2 0x155c1aa813b190e 0xc36180010aca 0x265400c86b30daa) (w 0x26cc01b89fb004a 0x12c17889ef133a 0x4031848d033e 0x23d2012c00901ee)))) (q (q (q (w 0x11dc0c88c87004e 0x12c17889c30422 0x40318003004a 0x9600080630042) (w 0x4c035807902f1 0x4447040278aca 0x21142ec8063003a 0x4f44218a251426)) (q (w 0xc01280010172 0x176400e40118032 0x210c5128a13108a 0x7600c8003027a) (w 0x4031802b0021 0x44015897e8023 0x40318003004e 0x744734011804a))) (q (q (w 0xc000804106a2 0x31542858d62804f 0xcb401389c311ea 0x35401d83cf0d66) (w 0x1594008805d08a6 0xc36184b10032 0x84012800100c6 0x27da008c00100c6)) (q (w 0xfa00cc01102b6 0x7447980f706c6 0x270400c897d1362 0x44fb809f0082) (w 0xe00580110006 0x35a008c00b0045 0x1d4606815d0186 0x194410780f70036))))) (q (q (q (q (w 0x15940bc80630006 0xbc418382f10002 0x66446a40198022 0x80200dc30f063e) (w 0x2c1c137888b00de 0x326c43087bd06ee 0x3f4606815d0036 0x279c00481050f46)) (q (w 0x18c00186510316 0x2c00f82f10002 0x441788019060e 0x48401483528023) (w 0x3c06e87a30176 0x1944095400f837a 0x3c00080110006 0xc00080630ca2))) (q (q (w 0x4c000400d801a 0x3e0ad800d0d8a 0x30cc38781971219 0x43008979002e) (w 0x3c36a86c30006 0x1c4764011801a 0x284c51280bf008a 0x22fa003c8451086)) (q (w 0x7ac09680eb011e 0x3dc0ca80d30116 0x38c01c8c688027 0x233400386c6802f) (w 0x27844bb816d02de 0xc32885651322 0x1aac00680410d86 0x3dc0cf815b001e)))) (q (q (q (w 0x1e00f800100c6 0xc3c00881df0025 0x284c5128b611936 0x2114421884b142a) (w 0x1c2e980df0d8e 0x1b9c00686c30006 0x4031800f0d56 0x5a003c01f02b6)) (q (w 0x210c19680cb033a 0x26144dd86c703be 0x1c22989bd14aa 0x3c355806302b6) (w 0x194400086c50082 0x3436184b10006 0x43c32c4007803e 0x1a743518a890e06))) (q (q (w 0x14c02381c50402 0x31c40cf80030ca2 0x148c00a80a704ba 0x28407b82df0002) (w 0x1b4c231400f803e 0x1dfc0db8703053e 0x39410384ad01ae 0x67c0008523001e)) (q (w 0x34018881701ee 0x1174041400f803e 0x1914019827b02fe 0x235400480031116) (w 0x1edc4d9835502a6 0x15c01887630eb6 0x67c54f88f5006a 0x5e410889c301ee)))))) (q (q (q (q (w 0x3400380010aca 0x7dc60f83108013 0x6340e286a3195a 0xc32880010122) (w 0x1a8c0e24011803e 0x106c0178cad18e2 0xc32881ad011a 0x54c000852301ee)) (q (w 0x17f45c84013803e 0x46401781ff0efe 0x4c05580b504ba 0xc32880110b0e) (w 0x540cf80010a46 0x14c05082df02a6 0x7c026804701ee 0x9740d6802e8023))) (q (q (w 0x160c2c280af0152 0x1944023804d0022 0x5400085230006 0x7c05080f705be) (w 0x106c2c280ac8023 0x1a41338c1f078a 0x81c03a80b5095a 0x2400880e901ca)) (q (w 0xb7c4d98a07001e 0x67c0508a9f11ea 0x279c07b80030ca2 0x15940bc852300ae) (w 0x1c10889c30002 0x4031801f001a 0xf244248dee8013 0x12d461c8a21025e)))) (q (q (w 0x285455c8c9b1946 0x219c434877d141e 0x23d4557855710de 0x1e8c16f8a9f069e) (w 0x1594246819f1366 0x3dc00686c30002 0x1c4f3899d13de 0x3e00f80030012)) (q (w 0xd3c557802d11e9 0x219c19687a305be 0x26cc02a80050a16 0x400789c308ee) (w 0x279c07b800d0962 0x7c0018009000e 0x5800100c6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h76 h91 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695758 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,(R Z3906 u100 100),Z287,Z287⟩,Z1213,(R u121 Z2093 121),(R u57 Z2914 57)⟩,⟨⟨(R u75 Z556 75),Z3987,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u85 Z1478 85),Z2343,Z3204⟩,⟨⟨Z792,Z4077,Z792,Z792⟩,Z1641,Z2476,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u101 Z1941 101),Z2776⟩,⟨⟨Z378,(R (R Z3928 u76 76) u100 100),Z378,Z378⟩,Z1230,Z2152,(R u121 Z2941 121)⟩,⟨⟨Z656,Z4005,Z656,Z656⟩,Z1518,Z2366,Z3305⟩,⟨⟨(R Z825 u76 76),Z4099,(R Z825 u76 76),(R Z825 u76 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2563,Z3568⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u63 Z2815 63)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3947,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u28 Z1299 28),(R Z2217 u123 123),(R u57 Z3002 57)⟩,⟨⟨Z718,Z4024,Z718,Z718⟩,Z1543,Z2383,Z3327⟩,⟨⟨Z920,Z4120,Z920,Z920⟩,Z1758,(R u115 Z2630 115),Z3632⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,(R u85 Z1166 85),Z2035,(R Z2881 u64 64)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,(R u28 Z1405 28),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨Z774,Z4044,Z774,Z774⟩,(R u91 Z1584 91),Z2426,Z3417⟩,⟨⟨(R u91 Z967 91),Z4142,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1840 u44 44),Z2665,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z292,Z3913,Z292,Z292⟩,Z1217,(R u121 Z2106 121),(R u57 Z2920 57)⟩,⟨⟨(R u28 Z577 28),Z3991,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u85 Z1488 85),Z2347,(R Z3209 u122 122)⟩,⟨⟨Z796,Z4083,Z796,Z796⟩,Z1652,Z2482,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u37 Z1961 37),Z2793⟩,⟨⟨Z401,(R Z3932 u76 76),Z401,Z401⟩,(R u57 Z1242 57),(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z671,Z4009,Z671,Z671⟩,Z1527,Z2370,Z3309⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4105 u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,Z2577,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z2009,(R u115 Z2839 115)⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,Z1313,Z2261,Z3095⟩,⟨⟨Z722,Z4029,Z722,Z722⟩,Z1547,Z2389,Z3333⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,Z1770,(R (R u115 Z2642 115) u123 123),Z3652⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,(R u85 Z1170 85),Z2051,(R Z2885 u64 64)⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u28 Z1409 28),(R u101 Z2322 101),Z3178⟩,⟨⟨Z780,Z4048,Z780,Z780⟩,(R u91 Z1596 91),(R (R Z2456 u44 44) u64 64),Z3436⟩,⟨⟨(R u115 (R u91 Z971 91) 115),Z4146,(R u115 (R u91 Z971 91) 115),(R u115 (R u91 Z971 91) 115)⟩,(R Z1844 u44 44),(R u115 Z2675 115),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1053 21),(R u101 Z1932 101),Z2764⟩,⟨⟨(R Z326 u5 5),(R Z3919 u76 76),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1221,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z618,Z3995,Z618,Z618⟩,Z1503,Z2353,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z807,Z4087,Z807,Z807⟩,Z1656,(R Z2511 u51 51),Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2798⟩,⟨⟨Z405,(R Z3937 u76 76),Z405,Z405⟩,(R u121 Z1271 121),Z2170,(R u57 Z2950 57)⟩,⟨⟨Z688,Z4013,Z688,Z688⟩,Z1533,Z2374,(R Z3314 u127 127)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4110 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1727,(R Z2588 u122 122),Z3610⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3866,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1133 21),Z2019,Z2859⟩,⟨⟨Z472,Z3956,Z472,Z472⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2275 u76 76) u100 100),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z747 u11 11),Z4035,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u63 Z1557 63),Z2395,Z3341⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,(R u115 Z1808 115),Z2647,Z3658⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3895 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1189,(R Z2059 u100 100),Z2894⟩,⟨⟨(R Z507 u76 76),Z3976,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u28 Z1413 28),Z2332,(R Z3182 u64 64)⟩,⟨⟨Z784,Z4068,Z784,Z784⟩,Z1609,(R (R Z2461 u44 44) u64 64),Z3447⟩,⟨⟨Z989,Z4157,Z989,Z989⟩,(R u101 Z1890 101),(R u115 Z2682 115),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2768⟩,⟨⟨(R Z352 u69 69),(R Z3923 u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1226,(R Z2140 u44 44),(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z3999,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1512,Z2359,Z3301⟩,⟨⟨Z817,Z4094,Z817,Z817⟩,(R u37 (R u1 Z1666 1) 37),Z2551,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u101 Z1986 101),Z2803⟩,⟨⟨(R u65 Z437 65),Z3942,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R (R Z2194 u11 11) u44 44),(R u57 Z2954 57)⟩,⟨⟨Z710,Z4020,Z710,Z710⟩,Z1539,Z2378,Z3320⟩,⟨⟨Z898,Z4115,Z898,Z898⟩,Z1735,(R Z2593 u122 122),Z3615⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,(R u21 Z1145 21),Z2028,Z2869⟩,⟨⟨Z476,Z3961,Z476,Z476⟩,(R u91 (R u75 Z1379 75) 91),(R u37 Z2284 37),(R u57 Z3112 57)⟩,⟨⟨(R u75 Z756 75),Z4039,(R u75 Z756 75),(R u75 Z756 75)⟩,(R u63 Z1573 63),(R u63 Z2402 63),Z3390⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,Z1822,Z2661,Z3666⟩⟩,⟨⟨⟨Z262,Z3900,Z262,Z262⟩,Z1201,(R u57 Z2070 57),Z2908⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z3981,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u21 Z1449 21),Z2339,Z3192⟩,⟨⟨Z788,Z4073,Z788,Z788⟩,Z1634,Z2472,Z3460⟩,⟨⟨(R u28 Z1009 28),Z4163,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u101 Z1895 101),Z2691,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1037 u92 92),Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,Z1214,(R u121 Z2096 121),(R u57 Z2915 57)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3988,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u85 Z1481 85),Z2344,(R Z3205 u122 122)⟩,⟨⟨Z793,(R Z4080 u100 100),Z793,Z793⟩,Z1642,Z2478,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),Z1958,Z2778⟩,⟨⟨Z379,(R Z3929 u76 76),Z379,Z379⟩,Z1231,Z2156,(R u121 Z2942 121)⟩,⟨⟨(R Z665 u69 69),Z4006,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,Z2367,Z3306⟩,⟨⟨(R Z826 u76 76),Z4100,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2565,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1300 28),Z2250,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z719,Z4025,Z719,Z719⟩,Z1544,(R u63 Z2385 63),Z3328⟩,⟨⟨Z921,Z4121,Z921,Z921⟩,(R Z1760 u100 100),(R u115 Z2636 115),Z3635⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,(R u85 Z1167 85),Z2045,Z2882⟩,⟨⟨Z492,Z3968,Z492,Z492⟩,(R u28 Z1406 28),(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4045,Z777,Z777⟩,(R u91 Z1585 91),(R Z2432 u127 127),Z3432⟩,⟨⟨Z968,Z4143,Z968,Z968⟩,Z1841,Z2666,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3915,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,Z2112,(R u57 Z2921 57)⟩,⟨⟨(R u28 Z579 28),Z3992,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u85 Z1493 85),Z2348,(R Z3210 u122 122)⟩,⟨⟨Z797,Z4084,Z797,Z797⟩,(R Z1653 u92 92),Z2484,Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u37 Z1962 37),Z2794⟩,⟨⟨Z402,(R Z3934 u76 76),Z402,Z402⟩,(R u57 Z1245 57),(R Z2167 u122 122),(R u57 Z2947 57)⟩,⟨⟨Z678,Z4010,Z678,Z678⟩,Z1529,Z2371,Z3310⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4106 u100 100),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1723,Z2580,Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2011,Z2842⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,Z1322,(R (R Z2271 u76 76) u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z723,Z4030,Z723,Z723⟩,Z1548,(R u63 Z2390 63),Z3335⟩,⟨⟨Z925,Z4127,Z925,Z925⟩,Z1774,(R (R u115 Z2644 115) u123 123),Z3653⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,(R u85 Z1171 85),Z2052,Z2887⟩,⟨⟨Z504,Z3972,Z504,Z504⟩,(R u28 Z1410 28),Z2325,(R Z3179 u64 64)⟩,⟨⟨Z781,Z4065,Z781,Z781⟩,(R Z1603 u127 127),(R (R Z2458 u44 44) u64 64),Z3437⟩,⟨⟨(R u115 Z972 115),Z4154,(R u115 Z972 115),(R u115 Z972 115)⟩,(R u37 Z1873 37),(R u115 Z2677 115),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2765⟩,⟨⟨Z334,(R Z3920 u76 76),Z334,Z334⟩,Z1222,Z2135,(R u57 Z2925 57)⟩,⟨⟨Z619,Z3996,Z619,Z619⟩,Z1504,Z2354,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,(R Z1657 u92 92),(R u121 (R u115 Z2516 115) 121),Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u37 Z1974 37),Z2799⟩,⟨⟨Z406,(R Z3938 u76 76),Z406,Z406⟩,(R u121 (R u91 Z1274 91) 121),(R Z2191 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z694,Z4014,Z694,Z694⟩,Z1536,Z2375,Z3317⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4111 u100 100),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1728,(R Z2589 u122 122),Z3611⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3868,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1141 21),Z2022,Z2860⟩,⟨⟨Z473,Z3957,Z473,Z473⟩,(R (R Z1338 u92 92) u122 122),Z2276,Z3105⟩,⟨⟨Z748,Z4036,Z748,Z748⟩,(R u63 Z1562 63),(R u63 Z2398 63),Z3352⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,(R u115 Z1811 115),Z2658,Z3661⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3896,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1195,(R Z2060 u100 100),Z2897⟩,⟨⟨(R Z508 u76 76),Z3977,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u28 Z1414 28),Z2333,Z3183⟩,⟨⟨Z785,Z4069,Z785,Z785⟩,(R u28 Z1612 28),Z2464,Z3449⟩,⟨⟨(R u28 Z1000 28),Z4158,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u101 Z1891 101),Z2684,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 Z1938 101),Z2769⟩,⟨⟨Z360,(R Z3925 u76 76),Z360,Z360⟩,Z1227,(R Z2141 u44 44),(R u57 Z2929 57)⟩,⟨⟨Z645,Z4000,Z645,Z645⟩,Z1513,Z2361,Z3302⟩,⟨⟨Z818,Z4096,Z818,Z818⟩,(R u37 (R u1 Z1672 1) 37),Z2553,Z3546⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z2804⟩,⟨⟨(R u65 Z441 65),Z3943,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1290 28),(R (R Z2195 u11 11) u44 44),(R u57 Z2955 57)⟩,⟨⟨Z714,Z4021,Z714,Z714⟩,Z1540,Z2379,Z3321⟩,⟨⟨Z901,Z4116,Z901,Z901⟩,Z1755,(R u115 Z2623 115),Z3618⟩⟩,⟨⟨⟨Z150,Z3876,Z150,Z150⟩,(R u85 Z1156 85),Z2029,Z2871⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,(R u91 (R u75 Z1381 75) 91),(R u37 Z2285 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u75 Z761 75),Z4040,(R u75 Z761 75),(R u75 Z761 75)⟩,(R Z1574 u27 27),Z2409,Z3392⟩,⟨⟨Z934,Z4137,Z934,Z934⟩,Z1824,Z2662,Z3668⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3901,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1202,(R u57 Z2074 57),Z2909⟩,⟨⟨(R u75 Z551 75),Z3982,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u21 Z1452 21),Z2340,Z3193⟩,⟨⟨Z789,Z4074,Z789,Z789⟩,Z1635,Z2473,Z3463⟩,⟨⟨Z1012,Z4165,Z1012,Z1012⟩,(R u101 Z1896 101),(R Z2699 u100 100),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1038,(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,Z3908,Z290,Z290⟩,Z1215,(R u121 Z2100 121),(R u57 Z2917 57)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3989,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u85 Z1482 85),Z2345,(R Z3206 u122 122)⟩,⟨⟨Z794,Z4081,Z794,Z794⟩,Z1646,Z2480,Z3508⟩⟩,⟨⟨⟨Z61,Z3817,Z61,Z61⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z2790⟩,⟨⟨Z391,(R Z3930 u76 76),Z391,Z391⟩,Z1232,Z2161,(R u121 Z2943 121)⟩,⟨⟨(R Z666 u69 69),Z4007,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1520,Z2368,Z3307⟩,⟨⟨Z830,(R Z4103 u100 100),Z830,Z830⟩,(R u101 (R u65 Z1703 65) 101),Z2567,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R Z2829 u51 51)⟩,⟨⟨Z459,(R Z3949 u100 100),Z459,Z459⟩,(R u28 Z1302 28),Z2252,Z3052⟩,⟨⟨Z720,Z4026,Z720,Z720⟩,Z1545,Z2387,Z3330⟩,⟨⟨Z922,Z4122,Z922,Z922⟩,(R Z1761 u100 100),(R u115 Z2639 115),Z3645⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,(R u85 Z1168 85),Z2046,(R Z2883 u64 64)⟩,⟨⟨Z495,(R Z3969 u100 100),Z495,Z495⟩,(R u28 Z1407 28),(R u101 Z2311 101),(R Z3155 u127 127)⟩,⟨⟨Z778,Z4046,Z778,Z778⟩,Z1587,Z2435,Z3433⟩,⟨⟨(R u115 Z969 115),Z4144,(R u115 Z969 115),(R u115 Z969 115)⟩,(R Z1842 u44 44),Z2667,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1049 21),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,Z2117,(R u57 Z2922 57)⟩,⟨⟨(R u28 Z582 28),(R Z3993 u100 100),(R u28 Z582 28),(R u28 Z582 28)⟩,Z1496,Z2349,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z805,Z4085,Z805,Z805⟩,(R Z1654 u92 92),Z2487,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2796⟩,⟨⟨Z403,(R Z3935 u76 76),Z403,Z403⟩,(R u121 (R u91 Z1265 91) 121),(R Z2168 u122 122),(R u57 Z2948 57)⟩,⟨⟨Z681,Z4011,Z681,Z681⟩,Z1530,Z2372,(R Z3311 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4108 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1724,Z2583,Z3604⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3863,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1131 21),Z2016,(R u115 Z2851 115)⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,Z1331,(R (R Z2273 u76 76) u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z724,Z4031,Z724,Z724⟩,Z1550,(R u63 Z2392 63),Z3337⟩,⟨⟨Z926,Z4128,Z926,Z926⟩,(R Z1788 u51 51),(R (R u115 Z2645 115) u123 123),Z3654⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,Z1180,Z2057,Z2889⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R u28 Z1411 28),Z2329,(R Z3180 u64 64)⟩,⟨⟨Z782,Z4066,Z782,Z782⟩,Z1606,(R Z2459 u64 64),Z3439⟩,⟨⟨(R u115 (R u91 Z980 91) 115),Z4155,(R u115 (R u91 Z980 91) 115),(R u115 (R u91 Z980 91) 115)⟩,(R u37 (R Z1888 u5 5) 37),(R u115 Z2678 115),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2766⟩,⟨⟨Z335,(R Z3921 u76 76),Z335,Z335⟩,Z1223,(R Z2138 u44 44),(R u57 Z2926 57)⟩,⟨⟨Z621,Z3997,Z621,Z621⟩,Z1507,Z2356,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z812,Z4092,Z812,Z812⟩,(R Z1658 u92 92),Z2541,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z1983,Z2800⟩,⟨⟨(R Z429 u11 11),Z3940,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2192 u11 11) u44 44),(R u57 Z2952 57)⟩,⟨⟨Z697,Z4017,Z697,Z697⟩,Z1537,Z2376,Z3318⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4112 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1729,(R Z2591 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2023,Z2862⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R Z1339 u122 122),(R u37 Z2278 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z749 u11 11),Z4037,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u63 Z1563 63),(R u63 Z2399 63),Z3372⟩,⟨⟨Z930,Z4133,Z930,Z930⟩,(R Z1813 u100 100),Z2659,Z3663⟩⟩,⟨⟨⟨Z247,Z3897,Z247,Z247⟩,Z1197,Z2064,Z2906⟩,⟨⟨(R Z509 u76 76),Z3978,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u28 (R Z1416 u27 27) 28),Z2335,(R Z3184 u64 64)⟩,⟨⟨Z786,Z4070,Z786,Z786⟩,(R u28 Z1617 28),Z2465,Z3452⟩,⟨⟨(R u28 Z1006 28),Z4159,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u101 Z1892 101),Z2686,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z2770⟩,⟨⟨Z363,(R Z3926 u76 76),Z363,Z363⟩,Z1228,Z2142,(R u121 Z2939 121)⟩,⟨⟨Z647,Z4001,Z647,Z647⟩,Z1515,Z2362,Z3303⟩,⟨⟨Z819,Z4097,Z819,Z819⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z2806⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3944,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u28 Z1291 28),(R u75 Z2203 75),(R u57 Z2956 57)⟩,⟨⟨Z715,(R Z4022 u100 100),Z715,Z715⟩,Z1541,Z2381,Z3322⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,Z1756,(R u115 Z2624 115),Z3619⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,(R u85 Z1157 85),Z2030,Z2875⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,(R u91 (R u75 Z1384 75) 91),Z2299,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u75 Z762 75),Z4041,(R u75 Z762 75),(R u75 Z762 75)⟩,(R u91 Z1580 91),Z2413,Z3399⟩,⟨⟨Z936,Z4138,Z936,Z936⟩,Z1831,Z2663,Z3670⟩⟩,⟨⟨⟨Z284,Z3903,Z284,Z284⟩,Z1203,(R u57 Z2076 57),Z2910⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3983,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u21 Z1455 21),Z2341,Z3199⟩,⟨⟨Z790,Z4075,Z790,Z790⟩,Z1636,Z2474,Z3467⟩,⟨Z1016,(R u101 Z1898 101),Z2700,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z3909,Z291,Z291⟩,Z1216,(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z3990,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u85 Z1487 85),Z2346,(R Z3207 u122 122)⟩,⟨⟨Z795,Z4082,Z795,Z795⟩,Z1647,Z2481,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2792⟩,⟨⟨Z400,(R Z3931 u76 76),Z400,Z400⟩,Z1235,(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R Z670 u69 69),Z4008,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1521,Z2369,Z3308⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4104 u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2571,Z3582⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3860,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u115 Z2838 115)⟩,⟨⟨Z460,Z3950,Z460,Z460⟩,Z1305,Z2255,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z721,Z4028,Z721,Z721⟩,Z1546,(R u63 Z2388 63),Z3331⟩,⟨⟨Z923,Z4124,Z923,Z923⟩,Z1765,(R (R u115 Z2641 115) u123 123),Z3651⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,(R u85 Z1169 85),Z2047,(R Z2884 u64 64)⟩,⟨⟨Z502,Z3970,Z502,Z502⟩,(R u28 Z1408 28),(R u101 Z2320 101),Z3158⟩,⟨⟨Z779,Z4047,Z779,Z779⟩,(R u91 Z1591 91),Z2437,Z3434⟩,⟨⟨(R u91 Z970 91),Z4145,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1843 u44 44),(R u115 Z2674 115),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2753⟩,⟨⟨(R Z323 u5 5),(R Z3918 u76 76),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,Z2122,(R u57 Z2923 57)⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z3994 u100 100),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1500,Z2351,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z806,Z4086,Z806,Z806⟩,(R Z1655 u92 92),Z2488,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2797⟩,⟨⟨Z404,(R Z3936 u76 76),Z404,Z404⟩,(R u121 Z1268 121),(R Z2169 u122 122),(R u57 Z2949 57)⟩,⟨⟨Z687,Z4012,Z687,Z687⟩,Z1532,Z2373,(R Z3313 u127 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4109 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1726,Z2586,Z3608⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1132 21),Z2017,(R Z2856 u127 127)⟩,⟨⟨Z471,Z3955,Z471,Z471⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2274 u76 76) u100 100),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z746 u11 11),Z4032,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1553,(R u63 Z2394 63),Z3339⟩,⟨⟨Z927,Z4129,Z927,Z927⟩,(R Z1791 u51 51),(R (R u115 Z2646 115) u123 123),Z3656⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,Z1182,(R Z2058 u100 100),Z2892⟩,⟨⟨(R Z506 u76 76),Z3975,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u28 Z1412 28),Z2330,(R Z3181 u64 64)⟩,⟨⟨Z783,(R Z4067 u100 100),Z783,Z783⟩,(R u28 Z1607 28),(R (R Z2460 u44 44) u64 64),Z3446⟩,⟨⟨(R u115 (R u91 Z982 91) 115),Z4156,(R u115 (R u91 Z982 91) 115),(R u115 (R u91 Z982 91) 115)⟩,(R u101 Z1889 101),(R u115 Z2680 115),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u101 Z1936 101),Z2767⟩,⟨⟨Z336,(R Z3922 u76 76),Z336,Z336⟩,Z1225,(R Z2139 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,Z1510,Z2358,(R u63 Z3237 63)⟩,⟨⟨Z813,Z4093,Z813,Z813⟩,Z1659,Z2547,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2802⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3941,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1280 121),(R (R Z2193 u11 11) u44 44),(R u57 Z2953 57)⟩,⟨⟨Z700,Z4019,Z700,Z700⟩,Z1538,Z2377,Z3319⟩,⟨⟨Z883,Z4114,Z883,Z883⟩,Z1734,(R Z2592 u122 122),Z3614⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,(R u21 Z1144 21),Z2025,Z2865⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2281 37),(R u57 Z3111 57)⟩,⟨⟨(R u75 Z751 75),(R Z4038 u100 100),(R u75 Z751 75),(R u75 Z751 75)⟩,(R u63 Z1569 63),(R u63 Z2401 63),Z3388⟩,⟨⟨Z932,Z4135,Z932,Z932⟩,Z1819,Z2660,Z3665⟩⟩,⟨⟨⟨Z261,Z3899,Z261,Z261⟩,Z1200,(R u57 Z2067 57),Z2907⟩,⟨⟨(R Z511 u76 76),Z3979,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1447,Z2336,Z3187⟩,⟨⟨Z787,Z4071,Z787,Z787⟩,(R Z1630 u64 64),Z2471,Z3458⟩,⟨⟨(R u28 Z1007 28),Z4162,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u101 Z1894 101),Z2688,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1940 101),Z2771⟩,⟨⟨Z365,(R Z3927 u76 76),Z365,Z365⟩,Z1229,(R Z2143 u44 44),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4002,Z648,Z648⟩,Z1516,Z2365,Z3304⟩,⟨⟨Z823,Z4098,Z823,Z823⟩,(R u37 (R u1 Z1678 1) 37),Z2562,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u63 Z2814 63)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3946,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1294,(R u75 Z2205 75),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z717,Z4023,Z717,Z717⟩,Z1542,Z2382,Z3323⟩,⟨⟨Z904,Z4119,Z904,Z904⟩,Z1757,(R u115 Z2627 115),Z3620⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,(R u85 Z1159 85),Z2031,(R Z2880 u64 64)⟩,⟨⟨Z484,Z3964,Z484,Z484⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨(R u75 Z767 75),Z4042,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1582,Z2421,Z3410⟩,⟨⟨(R (R Z962 u27 27) u51 51),Z4139,(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,(R Z1839 u44 44),Z2664,Z3680⟩⟩,⟨⟨⟨Z285,Z3905,Z285,Z285⟩,Z1205,(R u57 Z2080 57),Z2911⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3984,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u85 Z1475 85),Z2342,Z3200⟩,⟨⟨Z791,Z4076,Z791,Z791⟩,Z1640,Z2475,Z3491⟩,⟨Z1028,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
