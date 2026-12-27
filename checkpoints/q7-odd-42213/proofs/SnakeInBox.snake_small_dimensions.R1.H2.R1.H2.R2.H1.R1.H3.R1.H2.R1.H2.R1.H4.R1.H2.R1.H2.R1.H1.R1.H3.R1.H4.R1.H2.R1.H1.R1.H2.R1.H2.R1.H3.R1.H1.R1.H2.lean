import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 6376087639) (lf 3375445)) (node (lf 44533509398541) (lf 1581243) (lf 15638257893) (lf 92368640737296)) (node (lf 17044376608787) (lf 5436448837) (lf 1007735) (lf 14362001443)) (node (lf 123705863938201) (lf 121510330671253) (lf 3326211) (lf 123159530176596))) (node (node (lf 9463472261) (lf 1080969475564863656) (lf 1004422578034032798) (lf 3375457)) (node (lf 46732801122323) (lf 581699) (lf 909419) (lf 98966247473176)) (node (lf 85837127663781805736230924) (lf 5436465167) (lf 2072789) (lf 15771959336)) (node (lf 55528894341157) (lf 53332287332377) (lf 3522841) (lf 125359358771296))) (node (node (lf 13745036271623) (lf 4362510361) (lf 1153045214564941984) (lf 3211631)) (node (lf 86321931657349) (lf 1630279) (lf 130307497500845) (lf 98966515908636)) (node (lf 10805829787) (lf 62128917192721) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 3288670245) (lf 68725987057749) (lf 3309867) (lf 16644882534))) (node (node (lf 15944059559941) (lf 68723839311917) (lf 61029942616135) (lf 3391869)) (node (lf 10256524826167014998022) (lf 127557309087880) (lf 1974385) (lf 105563719991326)) (node (lf 35736342732817) (lf 6107603027) (lf 141304224686273) (lf 14362894422)) (node (lf 90673421238059478307602444) (lf 139103322218701) (lf 3408193) (lf 90673421238059478307602444)))) (node (node (node (lf 1204357) (lf 91882494582086001678942224) (lf 6376054815) (lf 3490133)) (node (lf 7674638247921714299016) (lf 12886425758) (lf 16712016103) (lf 116557896908816)) (node (lf 87421711769747) (lf 6241755205) (lf 1007715) (lf 16107044899)) (node (lf 106113677861009) (lf 103367511432038939215151174) (lf 3514795) (lf 15772319828))) (node (node (lf 11074183301) (lf 1482805) (lf 12986944728738600517712) (lf 3539297)) (node (lf 46730922074117) (lf 1630403) (lf 1958123) (lf 116558433779736)) (node (lf 121506840682645) (lf 16040730831) (lf 1745077) (lf 105565196386356)) (node (lf 125905692598437) (lf 6376087579) (lf 3293467) (lf 131956428636256))) (node (node (lf 9731907719) (lf 1531963) (lf 1876069) (lf 3408241)) (node (lf 117108257235077) (lf 14430101703) (lf 1957999) (lf 116558702215196)) (node (lf 1318945) (lf 14027448465) (lf 1711436585126035516) (lf 117660629778496)) (node (lf 11879653513) (lf 68725987057693) (lf 3309873) (lf 2031723))) (node (node (lf 95118293082253) (lf 95507501207548606221221916) (lf 13208400238713586335814) (lf 3506557)) (node (lf 1677910037) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 117658348077086)) (node (lf 53328528744465) (lf 1744981) (lf 141303956119745) (lf 15302418532)) (node (lf 11611185293) (lf 8265136760400524181660) (lf 3178821) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123710025162959) (lf 3424599)) (node (lf 1204243) (lf 12953559201) (lf 16712016101) (lf 126453501706256)) (node (lf 837756402579759250) (lf 14832738501) (lf 811059) (lf 105564391079976)) (node (lf 8264866511433774596240) (lf 103367511432038939215052822) (lf 3244303) (lf 123159664394326))) (node (node (lf 1543626759) (lf 33538661834773) (lf 12986944728738332016672) (lf 3457381)) (node (lf 46732801122309) (lf 11953868503918561476612) (lf 62129722662957) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 16040845519) (lf 17249018089) (lf 117659824472116)) (node (lf 1026915284316102788) (lf 122060556427418) (lf 3359007) (lf 15301697636))) (node (node (lf 92918464454789) (lf 1548349) (lf 59930162274341) (lf 3359091)) (node (lf 7822230220957885309074) (lf 14430036103) (lf 7584211023) (lf 126454307012636)) (node (lf 53328528793629) (lf 14027432081) (lf 210014909153374) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 105180088500219139439820828) (lf 3473717) (lf 16644964464))) (node (node (lf 17043571204103) (lf 103916399665309) (lf 130857454854342) (lf 3408255)) (node (lf 84628054144109948558278664) (lf 1925325) (lf 141303419363537) (lf 10604077086)) (node (lf 88521357631633) (lf 51133264076821) (lf 1157563659344150720) (lf 1597547)) (node (lf 7449485359) (lf 1826911) (lf 3342663) (lf 7449485359)))) (node (node (node (lf 2483134469) (lf 132504104607913) (lf 122609976598687) (lf 3391835)) (node (lf 10403094675) (lf 17248559265) (lf 136905372803241) (lf 85772107743256)) (node (lf 51129237069845) (lf 15906480269) (lf 2040037) (lf 117659019165736)) (node (lf 811043) (lf 14899929286) (lf 3211543) (lf 15772336214))) (node (node (lf 13355786375) (lf 3557072917) (lf 141302345490593) (lf 3408231)) (node (lf 99516071190675) (lf 13758931077) (lf 139104396091621) (lf 16644243480)) (node (lf 17044242358287) (lf 53331750412305) (lf 8389615675) (lf 12080472116)) (node (lf 1892521) (lf 53332555816989) (lf 3424553) (lf 138553766936676))) (node (node (lf 92919001391241) (lf 68723570860061) (lf 13134568224772871192612) (lf 3449251)) (node (lf 47830836387863) (lf 127557309087940) (lf 7449731119) (lf 16644276252)) (node (lf 53328528793617) (lf 16174948497) (lf 141304224751857) (lf 138551351017536)) (node (lf 15704998060) (lf 121510733455517) (lf 3178813) (lf 15704998060))) (node (node (lf 87420906365063) (lf 139101174472877) (lf 62129454243881) (lf 3539327)) (node (lf 10268868744) (lf 1794243) (lf 8892402629997261095088) (lf 11274616867)) (node (lf 123705863954585) (lf 12544182333624451366932) (lf 3195139) (lf 2031811)) (node (lf 62126769446959) (lf 6510338135) (lf 3260747) (lf 62126769446959))))) (node (node (node (node (lf 155653) (lf 62126769446953) (lf 52232909938719) (lf 3391829)) (node (lf 82209907429036952849055752) (lf 12953542815) (lf 136905372803303) (lf 98965710602256)) (node (lf 32437673631771) (lf 6241787981) (lf 974947) (lf 15033172003)) (node (lf 106113677893777) (lf 120960574849172) (lf 3350935) (lf 125358553464916))) (node (node (lf 10000343173) (lf 3959857203) (lf 1843297) (lf 3408225)) (node (lf 29139004497941) (lf 680003) (lf 876643) (lf 105563317338136)) (node (lf 88521223397525) (lf 7449731143) (lf 2072757) (lf 131952670539816)) (node (lf 55528894275589) (lf 1794139) (lf 3162395) (lf 126458870415456))) (node (node (lf 13745036271621) (lf 3557105689) (lf 1153045214564843680) (lf 3260783)) (node (lf 99516339658901) (lf 56630687948871) (lf 139104127393965) (lf 105563585773596)) (node (lf 14966595743) (lf 12396716465226540220432) (lf 1711436586065690684) (lf 12885450816)) (node (lf 7046832169) (lf 53332555767837) (lf 3326251) (lf 138553901154406))) (node (node (lf 24740957921293) (lf 68723839311901) (lf 61029808365639) (lf 3416479)) (node (lf 10256777027746147745798) (lf 127557309071496) (lf 62129856946257) (lf 10603749406)) (node (lf 53328528777233) (lf 5704933395) (lf 141304224555201) (lf 15033172035)) (node (lf 11879686309) (lf 123709890863261) (lf 3506497) (lf 11879686309)))) (node (node (node (lf 1597573) (lf 106114751766697) (lf 6375989279) (lf 3539285)) (node (lf 7674638256168252850316) (lf 1581121) (lf 136904835915945) (lf 117657408552976)) (node (lf 120407194837147) (lf 7315497029) (lf 1007699) (lf 2031651)) (node (lf 123705863905425) (lf 103366625961301253300994070) (lf 3547567) (lf 131955623329876))) (node (node (lf 13221666949) (lf 4094074931) (lf 106389051217826615441096736) (lf 3375461)) (node (lf 46732801155093) (lf 1613893) (lf 1941613) (lf 117657945423896)) (node (lf 121506840682637) (lf 14966972615) (lf 974951) (lf 12080144436)) (node (lf 99517145063557) (lf 104576584825608357357961242) (lf 3326235) (lf 16644833376))) (node (node (lf 92919001325703) (lf 4094124059) (lf 59930162520133) (lf 3441009)) (node (lf 117110136316053) (lf 15503843527) (lf 7584211047) (lf 117658213859356)) (node (lf 18144022470681) (lf 132506252353743) (lf 1153060608667254972) (lf 123158187999296)) (node (lf 15637815465) (lf 68725718556749) (lf 3227955) (lf 2031851))) (node (node (lf 112710479126669) (lf 106115557187765) (lf 13208400242012188368966) (lf 3539325)) (node (lf 2214797335) (lf 1695949) (lf 13577312605488510992432) (lf 123155906297886)) (node (lf 53330676293657) (lf 51133264076883) (lf 141303419248833) (lf 15435874371)) (node (lf 15906218149) (lf 9298167940976811344028) (lf 3227973) (lf 15906218149)))) (node (node (node (lf 106662426886276) (lf 132504104607917) (lf 123710025162911) (lf 3473751)) (node (lf 1543675923) (lf 17248559293) (lf 136904835899561) (lf 131951059927056)) (node (lf 981886983952629915) (lf 15906480325) (lf 679987) (lf 11274838056)) (node (lf 8265006124671624773776) (lf 14899929286) (lf 3440913) (lf 125358687682646))) (node (node (lf 4764852231) (lf 29140480991253) (lf 12986944727638820388896) (lf 3506533)) (node (lf 83417800140907063963435012) (lf 11953940561512599404548) (lf 68727060930605) (lf 10201423896)) (node (lf 8117414157133615890572) (lf 16040714383) (lf 17181909224) (lf 123157382692916)) (node (lf 1026919682362613892) (lf 1810525) (lf 3440927) (lf 15772450916))) (node (node (lf 92919001325701) (lf 35738222026805) (lf 13134568226422340206660) (lf 3391859)) (node (lf 7822230220957683957892) (lf 8486466157489704943750) (lf 7584210991) (lf 10469859356)) (node (lf 35736342749209) (lf 132506252353741) (lf 210014909087838) (lf 15772155968)) (node (lf 1532077) (lf 105181121517887267174711324) (lf 3506485) (lf 138554572243056))) (node (node (lf 25840603766799) (lf 106115557138605) (lf 1908841) (lf 3441023)) (node (lf 87971199090824) (lf 1695939) (lf 141303419117745) (lf 131951999451166)) (node (lf 106113677910173) (lf 48933972254741) (lf 1157563658807279808) (lf 16107044931)) (node (lf 7449468943) (lf 53332690034775) (lf 3162443) (lf 7449468943)))) (node (node (node (lf 2483200005) (lf 132503030800529) (lf 1008928926708973726) (lf 3440987)) (node (lf 10335977619) (lf 1153027620096835744) (lf 16175145129) (lf 86871619387416)) (node (lf 33537051025421) (lf 1695823) (lf 2040021) (lf 123156577386536)) (node (lf 1351717) (lf 53332287348821) (lf 3326231) (lf 131955757547606))) (node (node (lf 1171591) (lf 11363464594523139899412) (lf 141302345375905) (lf 3424615)) (node (lf 117108257235091) (lf 14295801989) (lf 139104396091597) (lf 138548666662936)) (node (lf 10551960966121102983190) (lf 62128917192781) (lf 1007707) (lf 15772057652)) (node (lf 1892487) (lf 68725718605909) (lf 3522857) (lf 15435915366))) (node (node (lf 10268844169) (lf 35738221977645) (lf 13134568226422339960868) (lf 3187075)) (node (lf 47830433718279) (lf 114362498449544) (lf 110620845065368920025317422) (lf 138548935098396)) (node (lf 53330676293663) (lf 132506252353681) (lf 141304224751841) (lf 14227767363)) (node (lf 1417261) (lf 123709890928845) (lf 3326269) (lf 1417261))) (node (node (lf 113259362508934) (lf 139101174472861) (lf 62129454227497) (lf 83572547584016)) (node (lf 10738671752) (lf 1925339) (lf 9445818464107209818288) (lf 12080021539)) (node (lf 106113677910161) (lf 12544200348022960848916) (lf 3227907) (lf 16912449603)) (node (lf 62125695688721) (lf 53332690001951) (lf 3293515) (lf 62125695688721))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695639569) (lf 6376087583) (lf 3424597)) (node (lf 6493974569610265067656) (lf 1581215) (lf 16175145191) (lf 105562780467216)) (node (lf 50029859676187) (lf 7315529805) (lf 974931) (lf 15301640227)) (node (lf 123705863938193) (lf 1761367) (lf 3416479) (lf 126458065109076))) (node (node (lf 11074084997) (lf 3557187603) (lf 53332690051153) (lf 3490145)) (node (lf 46731190542357) (lf 811075) (lf 1007723) (lf 10201096216)) (node (lf 121506840682651) (lf 7449731087) (lf 1876181) (lf 16644374568)) (node (lf 99517413531813) (lf 6376104027) (lf 3244315) (lf 15033262176))) (node (node (lf 84122371432583) (lf 4362412057) (lf 1153045214430625952) (lf 3285391)) (node (lf 117108525703317) (lf 56630687883271) (lf 9298240007368015970476) (lf 10469531676)) (node (lf 14966579343) (lf 15101206735) (lf 1711436586065559612) (lf 13087801408)) (node (lf 10920940892388331913224) (lf 68725987057741) (lf 3391789) (lf 16107044971))) (node (node (lf 42333143965709) (lf 68723570810925) (lf 108203214782563847118798918) (lf 3441021)) (node (lf 1253401) (lf 647245) (lf 62129856913489) (lf 13087522846)) (node (lf 53330676293661) (lf 6107619411) (lf 141303956250849) (lf 15033983072)) (node (lf 11879686285) (lf 139103322218653) (lf 3522881) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 123710025195735) (lf 3359063)) (node (lf 7674638256168252850312) (lf 4362575921) (lf 15638257833) (lf 123154966773776)) (node (lf 102814874558611) (lf 7315628109) (lf 1007667) (lf 16912449571)) (node (lf 123708011454617) (lf 103367511432038939215151126) (lf 3383707) (lf 16644735060))) (node (node (lf 13221798021) (lf 3557187621) (lf 12986944728738600517664) (lf 3391845)) (node (lf 29139004465157) (lf 55531042086981) (lf 68727060930661) (lf 123155503644696)) (node (lf 6936696433977169445004) (lf 16040714439) (lf 974935) (lf 13087703092)) (node (lf 125905424130181) (lf 14967087323) (lf 3440925) (lf 138553498501216))) (node (node (lf 10268778631) (lf 1548475) (lf 55531981545509) (lf 3457393)) (node (lf 99516339626117) (lf 13893165191) (lf 62129856897103) (lf 123155772080156)) (node (lf 18144022470673) (lf 15101206733) (lf 1720442135784570974) (lf 125357211287616)) (node (lf 128104984289417) (lf 51132995575837) (lf 3391797) (lf 16912449643))) (node (node (lf 112711552966797) (lf 106115557187741) (lf 13208400242012121219142) (lf 3359103)) (node (lf 2214797333) (lf 1679555) (lf 13577312605488242360368) (lf 125354929586206)) (node (lf 53330676293649) (lf 48933972369477) (lf 1157563659344281824) (lf 15436636262)) (node (lf 15906218125) (lf 9298154428528259072156) (lf 3293509) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 123710025097375) (lf 3490135)) (node (lf 1812111379) (lf 12953460897) (lf 15638241449) (lf 16644177936)) (node (lf 1286173) (lf 13758931085) (lf 13651140118577370775602) (lf 13087604776)) (node (lf 303139) (lf 1818839) (lf 3522835) (lf 126458199326806))) (node (node (lf 4764917767) (lf 4094074917) (lf 123710025212065) (lf 3539301)) (node (lf 83418980732527781374738436) (lf 14295867589) (lf 68726792429645) (lf 15771828248)) (node (lf 1302559) (lf 1712209) (lf 1024123) (lf 125356405981236)) (node (lf 1026919682631049348) (lf 53332555817045) (lf 3522847) (lf 131956697071716))) (node (node (lf 10268778629) (lf 68723839311931) (lf 13134568226422340206628) (lf 3539315)) (node (lf 7822230220957885309060) (lf 13356277897) (lf 7449927759) (lf 15771861020)) (node (lf 53328528793625) (lf 16175079633) (lf 210014640652382) (lf 131954281152576)) (node (lf 1925293) (lf 139103322218715) (lf 3522869) (lf 16913465468))) (node (node (lf 43432789811215) (lf 106115557138589) (lf 62129454243941) (lf 3473791)) (node (lf 87971199090824) (lf 1794255) (lf 9445818464107210014928) (lf 16644292638)) (node (lf 88521357598865) (lf 12544200349672429731908) (lf 3162371) (lf 16107724912)) (node (lf 1360147563827027982) (lf 6510338139) (lf 3195211) (lf 1360147563827027982)))) (node (node (node (lf 4630683653) (lf 132504104607889) (lf 1008928926708908190) (lf 3178845)) (node (lf 1220629) (lf 1597507) (lf 16712016041) (lf 10200834072)) (node (lf 33537319477269) (lf 5436465223) (lf 2039989) (lf 125355600674856)) (node (lf 55528894308389) (lf 48934106603545) (lf 3375385) (lf 16644751446))) (node (node (lf 1630343) (lf 103366241058964) (lf 1153045214564942032) (lf 3457383)) (node (lf 99516339626131) (lf 15369543813) (lf 139104396091565) (lf 86871887822876)) (node (lf 10551960966121102983182) (lf 53331750395921) (lf 1007675) (lf 131953475846196)) (node (lf 15436415110) (lf 51133398294557) (lf 3162411) (lf 15772467302))) (node (node (lf 11342585993) (lf 35738221977629) (lf 1062977070777794724) (lf 3219847)) (node (lf 47830836371475) (lf 1044949476048404616) (lf 131957436268750) (lf 92369580261406)) (node (lf 35736342732825) (lf 8855446076609906966672) (lf 141304224751809) (lf 14228676692)) (node (lf 3288702989) (lf 139103322218709) (lf 3350935) (lf 3288702989))) (node (node (lf 113260302033030) (lf 103915996946589) (lf 1621357445551783976) (lf 85771570872336)) (node (lf 87971199090824) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 12885426211)) (node (lf 123708011454623) (lf 12544200349672429617172) (lf 3252619) (lf 16913031292)) (node (lf 35737416605713) (lf 6510338127) (lf 3342667) (lf 35737416605713))))) (node (node (node (node (lf 1106053) (lf 62126769446929) (lf 6376054863) (lf 3473749)) (node (lf 7674566190327676371080) (lf 1532063) (lf 132506789404841) (lf 13087408144)) (node (lf 10404369013426366930962) (lf 5436448781) (lf 974899) (lf 15435874339)) (node (lf 123708011454621) (lf 52232775721031) (lf 3449251) (lf 14227955796))) (node (node (lf 13221568645) (lf 11289668610479358230546) (lf 53332555735073) (lf 3514795)) (node (lf 29138736029701) (lf 1614019) (lf 1941739) (lf 13087473688)) (node (lf 88521223348365) (lf 14027448519) (lf 1876149) (lf 138549740404776)) (node (lf 95119098552453) (lf 6241869907) (lf 3277083) (lf 15772418144))) (node (node (lf 92918464454791) (lf 171528109228056) (lf 6913040483) (lf 3375473)) (node (lf 99516071190661) (lf 12027736546106338197510) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 999887088878043278) (lf 16174948559) (lf 14020088513050138345532) (lf 116561118134336)) (node (lf 11342749833) (lf 53332555702301) (lf 3440943) (lf 16108052592))) (node (node (lf 9887797121270329483268) (lf 68723570810909) (lf 13208400242012188368994) (lf 3473789)) (node (lf 18143619768341) (lf 745551) (lf 62129856716849) (lf 116558836432926)) (node (lf 35736342700049) (lf 5839151123) (lf 141303956250817) (lf 15301640259)) (node (lf 15906250925) (lf 121510330736797) (lf 3547567) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 132503030833321) (lf 123710025195679) (lf 3408215)) (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 16175145189) (lf 125353990062096)) (node (lf 120407060603027) (lf 14027432133) (lf 811091) (lf 98967321215016)) (node (lf 123708011454609) (lf 103367511405016791359471638) (lf 3326221) (lf 138552693194836))) (node (node (lf 7231862348606289805445) (lf 3557187605) (lf 12986944728738600452128) (lf 3424613)) (node (lf 46732801187861) (lf 55531042021381) (lf 62129722662989) (lf 125354526933016)) (node (lf 8117414157133615939732) (lf 13893165199) (lf 7986798679) (lf 116560312827956)) (node (lf 99517413499013) (lf 14967070875) (lf 3522845) (lf 126459138850916))) (node (node (lf 84122371432581) (lf 1532059) (lf 59930430971973) (lf 3482023)) (node (lf 117108525670533) (lf 15503909063) (lf 62129856897071) (lf 125354795368476)) (node (lf 35736342749213) (lf 16174948557) (lf 210014909153390) (lf 126456722931776)) (node (lf 1044931881915941000) (lf 68725718556701) (lf 3424565) (lf 16913358972))) (node (node (lf 918828892453707908) (lf 139101174472891) (lf 15638257863) (lf 3383707)) (node (lf 1677893641) (lf 1794253) (lf 13577312604388730732592) (lf 126454441230366)) (node (lf 88521357631641) (lf 51133264076869) (lf 1157563659344281792) (lf 1925187)) (node (lf 8707709976289488437388) (lf 9298167940976408625308) (lf 3227975) (lf 8707709976289488437388)))) (node (node (node (lf 1409392645) (lf 106114751733905) (lf 122610245099679) (lf 3539287)) (node (lf 82814444134824463330082835) (lf 17248559281) (lf 16712081641) (lf 138548129792016)) (node (lf 15944730714125) (lf 14832738445) (lf 2072825) (lf 116559507521576)) (node (lf 417827) (lf 1761478) (lf 3178773) (lf 14362173526))) (node (node (lf 1122439) (lf 4094074901) (lf 141302345490641) (lf 3359079)) (node (lf 86321931657363) (lf 15369609413) (lf 68726792429613) (lf 131951596797976)) (node (lf 18144022454295) (lf 62128917192783) (lf 8389615707) (lf 126455917625396)) (node (lf 1384583) (lf 68725987057755) (lf 3408169) (lf 16644866148))) (node (node (lf 11342520453) (lf 68723570860085) (lf 13134550210374361710628) (lf 3252619)) (node (lf 47830433718291) (lf 15638077577) (lf 7449927727) (lf 131951865233436)) (node (lf 35736342749201) (lf 15101206673) (lf 1720442135784570974) (lf 16644571200)) (node (lf 1925307) (lf 123709890977949) (lf 3326265) (lf 1925307))) (node (node (lf 9961593105863934074886) (lf 106115557073053) (lf 57731273498665) (lf 3506559)) (node (lf 10738671764) (lf 1925327) (lf 9445818464107210014896) (lf 138549069316126)) (node (lf 106113677910169) (lf 12544200349672429731860) (lf 3187075) (lf 2031683)) (node (lf 1450033) (lf 53332690001999) (lf 3244363) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 864788446778294416) (lf 1008928926440472734) (lf 3318163)) (node (lf 29139004465171) (lf 565315) (lf 893035) (lf 92369177608216)) (node (lf 85837127663781805736280084) (lf 7449747535) (lf 2072805) (lf 126455112319016)) (node (lf 55528088969221) (lf 53332287348761) (lf 3408153) (lf 138552827412566))) (node (node (lf 1122313) (lf 4362510377) (lf 1013431976714698912) (lf 3260777)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 132507057627309) (lf 92369446043676)) (node (lf 10551960966121102950414) (lf 62127843418129) (lf 2072701) (lf 16644472884)) (node (lf 1384489) (lf 53332555767885) (lf 3244331) (lf 131956831289446))) (node (node (lf 11342651529) (lf 68723839311925) (lf 1892455) (lf 3375485)) (node (lf 47830836371463) (lf 127556637982856) (lf 131407344877774) (lf 98966650126366)) (node (lf 53328528777241) (lf 5839167571) (lf 141304224686305) (lf 14362001475)) (node (lf 3020201997) (lf 123709890928797) (lf 3375425) (lf 3020201997))) (node (node (lf 1187857) (lf 7084401006900703232156) (lf 136904835916005) (lf 86871082516496)) (node (lf 1269787) (lf 1679437) (lf 9445818463007429755056) (lf 14227767331)) (node (lf 106113677893785) (lf 14832804037) (lf 3293443) (lf 117661971955796)) (node (lf 62126769446957) (lf 6510338079) (lf 3211601) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfde16183f70711 0x1f5e022804f0025 0x3340d7827d0479 0x3340d5823c835f) (w 0x1f6e29a85508fb3 0x15423eec35f0719 0x4a3efc5050a16 0x18b23f0c04d00aa)) (q (w 0x1f9632487e38cc6 0xe7c1c885050715 0x19bc306438b87f6 0x1f9e33186608723) (w 0x1fae2a087e98c46 0x12d41e287ed885a 0x1fbe265854e878b 0x44609180990221))) (q (q (w 0x48e28385130719 0x197c3f8c66f0cd9 0x1fd62a285510fe7 0x1fde29a852d0812) (w 0x1fe620882c90731 0x15043fdc7e70c91 0x3641c547fd89d2 0x163433685548717)) (q (w 0x147429187d48fff 0x15742ad874a9003 0x1eb42b487589007 0x5e407d48059006) (w 0xa0e14181d8900f 0x1192404c17701f5 0x145c3a0480b888e 0x177a407c73f101b)))) (q (q (q (w 0x19bc30047ff8ffe 0x5f43ab48118c1a 0x1782409c7ab0dea 0x19bc31048158cc6) (w 0x10c440cc66d102f 0xe2440883789037 0x16343288514903b 0x1d1c28d87568ca3)) (q (w 0x1614311842e903f 0x18f432786129043 0x209624e85329047 0x188c413c6630c05) (w 0x205e40b860c9053 0x20ae35881b90d3d 0xe5a312c6270c49 0x2084301482d859e))) (q (q (w 0x14d42a6482186f6 0x20c632c8604905f 0x20ce090837b0b5a 0x10ca41ac4130729) (w 0x20de30185850c46 0xe6241cc5350a9d 0x5bc361483b85a2 0x197a41ec0fb1012)) (q (w 0x1664070483f8cde 0x210e24b85329083 0xe0a422c20b03b1 0xd542224847856a) (w 0x212e33786469093 0x1474406484d8c6e 0x1cfc065878c909f 0x214e290878c90a3))))) (q (q (q (q (w 0x187c2fd48558a2e 0x215e0e882e90b82 0x216629185170e7d 0x8ea42dc2d10025) (w 0x160c2e1485d8a1a 0x5fc07d45c383a2 0x2186364874710bf 0xb82431c2d1072d)) (q (w 0x166a432c2df061e 0x78c0ec459b8b06 0x173633185cc90cf 0x11b2434c7790025) (w 0x12ec2a5486b8a56 0x18c432786068977 0x21be22b837910db 0x1ff2438c3af0839))) (q (q (w 0x14d425684cb08ea 0x21d6313860890e7 0x1d1a42dc2a910b5 0x73a43bc781031a) (w 0x5bc37548798432 0x19bc31b487b8302 0x21fe29d855090fb 0x10f2440c50d0aa1)) (q (w 0x17040e8488387c2 0x212e425866c8b83 0xcb426f48858a9e 0xeb418882fc910f) (w 0x222622184450656 0x132c2c6863708c9 0x6940e7488b888e 0x1b94009488d8416)))) (q (q (q (w 0x223e1e481208dcb 0x22460bf827b0535 0x1512449c6590cc9 0x15743a448958792) (w 0x225e133825d0f3e 0xb3c44cc51b0efd 0x16c07a489b8742 0x227629a854481eb)) (q (w 0x227e11f81b90e31 0xb8a450c163085d 0x13bc0e28335007e 0x229602d80fa9147) (w 0x228c453c2050d16 0x8ec44b86cb02fe 0x116c28882ab06e6 0x1c640ce847b08aa))) (q (q (w 0x19242e7862f0372 0x19942c285870b6e 0x14d425685410cc2 0x227c3a485670f36) (w 0x1dfc3c983c10a66 0x146c28c879f0e62 0xb3c35585170a3a 0x1e2a44bc89b08de)) (q (w 0x1d1c3c18567095a 0x226e2a285430782 0x227e06080b70025 0x205433048a981ee) (w 0x22ae06080fc902b 0x3ec07b80b70fc1 0x1b24457c17f115b 0x22c612f82670e8e)))))) (q (q (q (q (q (w 0x22ce2c6866d0fb5 0x14b41fc889b0cbe 0x207a44dc28b0a6a 0x1c5c458889b047e) (w 0x147428c872f0372 0xe7c29986a90552 0x1e3c23788970736 0x146c28b88970736)) (q (w 0x225e1fc8388903f 0x19cc44dc6590c21 0x15ea45ac3891163 0x142df88b78cae) (w 0x1445b85f69173 0x1fac21448b785d2 0x161433085448fd7 0x22f63f485449177))) (q (q (w 0x195c2fb48bf8866 0x230e29688969183 0x115a462c58d0c1a 0x20642a848c7833a) (w 0x232e1ff84311193 0x10a22c0c5830b01 0x197a2c1c6770c4a 0x189c30a48cd8722)) (q (w 0x161c33987da8c2b 0x14b41c486118c22 0xb3c355462786be 0x234629a8540919f) (w 0x234e1e085170d75 0x23561e180af06ed 0xdd4118844b0a29 0x14d42a2854106ee)))) (q (q (q (w 0x146435d86af0782 0x163432f86010a2e 0x183c2c286530c1a 0xfe440f852d0712) (w 0x146c354835f0582 0x235c28e86a091af 0x20a421648cf919e 0x23661af837691af)) (q (w 0x168245ec8bd0859 0x9dc14145a18b16 0x10c20b9c1730536 0x6e438b48db8682) (w 0x237e397824311bb 0x1992470c0a50d81 0x142c1bb48e39062 0x199430488e58a8a))) (q (q (w 0x173c2e985870b12 0x15f42bd80048b13 0x161c30283768af7 0xddc40888968afb) (w 0x13d22c3c35f0a5a 0x3b421645cf866a 0x225c306858d0c42 0xd7c29683f90b0e)) (q (w 0x147416787310b1b 0x18261e0881f0582 0x225e1fc83ff0dd1 0x13e2473c30b0a81) (w 0x162c2dd48e9866a 0x12b42b3873c8b77 0x1c8a475c7350e52 0x1c4438e8567095a))))) (q (q (q (q (w 0x162e2c585d491db 0x7422eac8b903a1 0x238c1bb45bf8b7e 0x140428288b98a82) (w 0xddc285854091df 0x22e2478c6010cbe 0x114a479c50d0a26 0x17dc17448f58a12)) (q (w 0x23de13581d88bef 0x9f613e827103b1 0x151240ac8150a91 0x193c32648f98a16) (w 0x238605588e091f7 0x23f60b5815f0d85 0x15d62bb85750009 0x90c2bbc1b90e4d))) (q (q (w 0xd7c46148ff909e 0x23fe47f88ce9203 0x2272313c3f90c4d 0x16162f085850cc2) (w 0x1822481c2ab06e9 0x23fc0dc87190486 0xf042c688cf059e 0x233c40f82c111fe)) (q (w 0x147446f458d8a2e 0x22a2c6c8cf0b1a 0x196c2d1460980d2 0x22e10a808a8b47) (w 0x1c62010c0210025 0x42404d48cf87f2 0x163247fc0bf11bf 0xf0c2c3458d8a36)))) (q (q (q (w 0x1c6411f8748920b 0x1d1c11f8716920f 0x42408682889213 0x235445786da9217) (w 0x2404306866f0c02 0xd7c15482c10eb2 0x1e3c3cf8727047e 0x213c40f82cf0a2e)) (q (w 0x18362c6851b0372 0xd7c1e1883711a9 0x22be0b780f6906f 0x56c45e490d913e) (w 0x2741bb490f84be 0xfc40a187df01ee 0x24441ca89069223 0x198c32c86710c0a))) (q (q (w 0x189c2a286610cca 0x2446484825f0782 0x2bc16789050e91 0xb0448887470d86) (w 0x14d4154890d0a36 0x162411d4905850a 0x26c0108130921b 0x5fc144824f049a)) (q (w 0x1b2444f80f701f2 0x861d983c10792 0x4c613381511179 0x1d1c36482991151) (w 0x93c04d87e09153 0x3dc07c817f0512 0x161c3654911913e 0xa6407b82cf013a))))))) (q (q (q (q (q (q (w 0x4c445489110d86 0xaa41608021121e 0x861ff85350a36 0x8ea454c4ad0a81) (w 0x2bc256858911e6 0x159c35e86f304ce 0xf0437686e11222 0x1b74376819d047e)) (q (w 0x6e448280210dce 0xf415485190a36 0x86306858d103e 0x12ce25982650a85) (w 0x189a2c6c05f01f9 0x1cbc306881f0582 0x8416787310a36 0x183613988f68043))) (q (q (w 0x13aa010c51d0041 0x14ca40fc54d1096 0x8601088f388de 0x1a84397839d0e61) (w 0x2416337862a91ef 0x1542487c16f0b19 0x238c2a249118812 0x221644284ea9227)) (q (w 0xf3c489c91306ed 0x153248bc535122b 0xf3c1bb49198996 0x40c08288569237) (w 0x19b6482866c923b 0x1534425c84b09d9 0x247e32c8672920b 0x18ba490c1d30511)))) (q (q (q (w 0x248e2a188939126 0x90c28e83970e61 0x249e2068392924b 0x1e72494c5090a81) (w 0x1f72492c925072e 0x1e341ce892b8c22 0x102429688010a52 0x24b614286f501b2)) (q (w 0x245a497c2430e7e 0x20441bb4931814a 0x24bc3ab48118fba 0x9dc0ec492f924a) (w 0x23dc495427784da 0x39428d884f0e5e 0x364204852d070a 0x90c28e82850dbe))) (q (q (w 0x18de41f86369257 0x111c25684670a86 0x24ce28e8728907f 0x90c492892f1256) (w 0x24ae0c3829a924b 0x1984331863908d1 0x135426b8856925f 0x1024308838e926b)) (q (w 0xe7414286f501b2 0x1e321c7c52d06be 0xb3c3ce838f0a52 0xf40df81bd0582) (w 0xe3e40089250a3a 0x132c275884d08c9 0x1cd439e8447095a 0x14644278473092e))))) (q (q (q (q (w 0xb0439b852b0a66 0xe3c39f8569124a 0x23cc49246118486 0x90c1c7873f0ad2) (w 0x1964325438f8c22 0x1d5a308c63b09d6 0xe3e121838f1266 0x119a325c44708cd)) (q (w 0x23ce25686118c22 0x6f2492c03701f5 0x34a49bc397007a 0xdc07d80f90302) (w 0x24e60de800d000e 0x20fe29a84cb107d 0x19942e8885d0a8d 0x18bc31886590c9e))) (q (q (w 0x125c3aa84ad08aa 0x11cc0578267079e 0x60445645d1888e 0x1ca40ce85d10d86) (w 0x14743ac874d0e8e 0x1d1428b85190a36 0x21761c786a30e9e 0x23ce22384cb11e5)) (q (w 0x12b422a87e509d5 0x1ca43a6819d088e 0x200c3ac851d0a32 0x1d5426584790846) (w 0x1d3c42e85330aca 0x24ee2b4853290bb 0x1ada49ec4cb08c9 0x11cc22a84ad092e)))) (q (q (q (w 0x250613b829a927f 0x84c4a1c28103b1 0x13aa4a3c941128b 0x125c35b84ad0996) (w 0x24fc31686630c92 0x1abc3508447033a 0x145c28c851d0d76 0x1112316c93b08e6)) (q (w 0xeaa49fc3e1069a 0x238c2a34949820a 0xab425a837b1297 0x18be32c862e929b) (w 0x47a4a7c4970f8d 0x247c31d4951820a 0x241629a8904923f 0x110231ec64f0c79))) (q (q (w 0x24e24a9c40d07ae 0x255628e851b037e 0x1fda4abc0551155 0x256e1338959879e) (w 0x40403880730ba9 0x53409d813f0206 0xe3c4aa862c80e3 0x12b42a1462d90ba)) (q (w 0x1bbc4ad86d092bb 0x24dc14288ad0f2a 0x1db40df851d0e6e 0x1db60c6851b0f0a) (w 0x1ac43b685170f85 0x18b61c7885d0c5a 0x1bda3b6c3f10fb5 0x14ca42ec79f0812)))))) (q (q (q (q (q (w 0x25862b4895f8912 0x258e0ec82111281 0x116e22d88930a8d 0x228a237c46f072d) (w 0x116c33582ab0b76 0x1b0c13383cf0a86 0x11c401e80f7113e 0x6743a284eb0992)) (q (w 0x22b4361445b895a 0x193c3338541079e 0x12b43a2845b0c9a 0x256c361445b8e9a) (w 0x116c0bc81810dc2 0x108c40187590a6a 0x146c3a3895f0a62 0x18c222dc62d12c2))) (q (q (w 0x20b43a445478c9e 0x116e316896108b6 0x18c607d802301ed 0x19362b284830a65) (w 0x1d5423d845b1265 0x258428c874d0c9a 0x2e43eb445b8c5a 0x193e0c580fb01ee)) (q (w 0x1f5e14d82110505 0x251414d48038c1a 0x116c4b086a2913f 0x6f2316c38f0c5a) (w 0x24ce01e88a3859e 0x1e124a2c18d01ed 0x3ea4b0c78b0996 0x259e05c89658fc2)))) (q (q (q (w 0x1fec277496981ee 0x160400247fb8a82 0x1fee29a87fa8b03 0x3dc3bc818d12cd) (w 0x259e145862d031a 0x7644b5c51d0f95 0xa6c135c26b04e6 0x193e327869484e7)) (q (w 0x15ac3bc87d1040a 0x7dc0c682730ad2 0x1fdc37a427392ce 0x25b6296891092cf) (w 0x5e44b7c24d0511 0x940d8497184e6 0x25ce11e80f90a4e 0x21444bac3cf0a89))) (q (q (w 0x198c330892112e6 0x8a429a828f0bc2 0x6fc4b8875704c6 0x1b640bc814904e6) (w 0x25a63bc89690302 0x1ffe26587ff051d 0x193a4b4c9691001 0x1d5c3bc89690402)) (q (w 0x10243ff427384e6 0x9ce28e82728c9f 0x1a4e10182010d25 0x17924acc26312b1) (w 0x19e414785e58bce 0x2444458838c92d3 0x25c629685350812 0x25ce33d82050d6d))))) (q (q (q (q (w 0x1e2a4bbc52b107d 0x2124bcc689040a 0x1d5a01dc0370076 0xd7c48b497b8a3a) (w 0xe5a4bec0a5073a 0x1e740df89339266 0x25ec28e86b9125a 0x147435c492d84e6)) (q (w 0x9ce496824504e6 0x1f8231dc6590c75 0x9bc0ec47e18176 0x228c1cb426f84f2) (w 0x246a451c0fb006e 0x22b436c492d815e 0xf3c142896692f7 0x1f5413b86d904a2))) (q (q (w 0x1e324b3c7cb04de 0x3ec4b387e18fc2 0x1d5c0c6877901ee 0x259e139873f047e) (w 0x1c2408c35f1021 0x16b42d9812100c2 0x120416c4071829a 0xdec0ce82ab0f6e)) (q (w 0x16e62dc8605038a 0x1cc041833f1239 0x1c409d813f0236 0x1c60a685930b66) (w 0xdec23982ab05b1 0x7d2039c6050b72 0x4e4032891d09a6 0x20e0a6811f0242)))) (q (q (q (w 0x22da08dc53b1291 0x12043db82af055a 0x1ddc3e482ab05b2 0x11cc23841398e16) (w 0x180c33185b7038a 0x8d408d813906f6 0x186c03880df0106 0x1cc32c85ad0b8e)) (q (w 0xb2c1a284430662 0xd7c048831b1272 0x1e3406986d905fa 0xf741f283e107aa) (w 0x1f240df854b0766 0x7dc38587770ef2 0x1bd4204889f0fa2 0x1a540f381db050a))) (q (q (w 0x1f2c14081d90422 0x27431889670536 0x63407d803f01ee 0x9cc39f823f0eae) (w 0x1de44ad897a80e3 0x1bd403887d500e7 0x8fc3ab818d050a 0x3ec3f082730e7e)) (q (w 0x1d5c0c6877901ee 0x1c6139873f047e 0xa1437a80730fc1 0x1f543bc80f701f6) (w 0x1d5c0c680710ac6 0x1c6139873f047e 0x63403888a30f39 0x6fc39f823f0eae)))))))) (q (q (q (q (q (q (q (w 0x2054147407184e6 0x25643974073895a 0x1ca436f86c1109e 0x1d3a041c51b04e6) (w 0x8142e887550c9a 0x1a143ac874d0382 0x8fc484845b0d86 0x6040bc81bf0106)) (q (w 0x145c299818d0316 0x20e038851b0a32 0x116c34282050ea9 0x25a4488411b847e) (w 0x1a4c131852d0a6a 0x1ca436f86c10e82 0x20c2ad85650236 0x5e40c0818b031a))) (q (q (w 0x20e03882730292 0x1d5410288a50d09 0x14cc24489548237 0x53605789168273) (w 0x16d209cc13900e1 0x58414741c18bce 0x198c02d85e10d06 0x227436f8661100e)) (q (w 0x1b0413183cf0fee 0x1cf4101872d115a 0x20c13987290e82 0x4e42b2855b0ad2) (w 0x46c22d41f580e2 0x20c0fa831b847e 0x1c409c85650ad2 0xcfe28d872e83eb)))) (q (q (q (w 0xc6c0fa807104e6 0x20c09c85690aca 0x11bc49b408380e2 0x1ca0fac5330273) (w 0x53c131831b879e 0x1464360872f0e6a 0x3dc4b280b70176 0x80c20984390dbe)) (q (w 0x15943a0873d072a 0x1cb439881f50ab6 0x1c413981bf0e52 0x10e408d43e58106) (w 0x116c0fa83950aca 0x6fc1f2823f120e 0x1e6a08dc08300e2 0x14cc0fa8497114e))) (q (q (w 0xa2c0c6856908b6 0x6fc03880830236 0x20e12186b880e3 0x210c39e411b8e7e) (w 0xe3c0c78683040a 0x9cc12287290ad2 0x1cf44bb873683eb 0xa6c12884970912)) (q (w 0x213c299873503ea 0x7dc0e185690a32 0x1a84122838f0e52 0x7d613980710236) (w 0x15a40c7884312e5 0x12244bb86b0871f 0xa6c12888430d6e 0x146435d86af071e))))) (q (q (q (q (w 0x7dc0e185330a2e 0x90c351862d0ad2 0x1c408d81f5047e 0x14d4488407184e6) (w 0xba446085ea8387 0x183444f41f58566 0xe3e25484de84e7 0xafa169c2a905a5)) (q (w 0x12a426e42bf854e 0x116e25384c487cb 0x221a237c4a7098d 0x159442144818952) (w 0x89e0cb8226898b 0xb1a159c29f0565 0xa7c15842c78542 0x131e25084da8563))) (q (q (w 0x1fba26dc39b1201 0x14bc1fb44dd8a56 0x70e29681c287ef 0x161a26fc2a71111) (w 0xe6c31345878736 0x16b61cd88368b27 0x23ca2d9c17b0fad 0x11d441f45b588ea)) (q (w 0x16e61e5894c8b6f 0x193a098c3c90261 0x14ac3ff45c78a5e 0x17ae25089348ba3) (w 0x258a0bdc17b1005 0x15fc00246038306 0x162bc80048aff 0x74204bc595012d)))) (q (q (q (w 0x17140f041d18b7a 0x89e2e5822683c3 0xba22bcc5f305d1 0x17e417445958bea) (w 0x17162fd82e88b7b 0xeaa174c5fd05d1 0x194c28a43ab8c32 0x145632a85148b97)) (q (w 0x7822d8c66f0b61 0x198c1d541e18cc6 0x172e33185ca8757 0x25a2d7c5e70b5d) (w 0x196c0e840978bce 0x15e632d857883a3 0x1652002c65d0009 0x195c2f745958cba))) (q (q (w 0x89e32b82268bcf 0x18fa2f7c6450c85 0x19142de45f38c8a 0x16a630f85a88b7b) (w 0x15fa2f6c61f0bd9 0x187c2e2457f8c3e 0x16ae2ee85aa8b8b 0x163a2edc5dd0bb5)) (q (w 0x17742eb458f8bba 0xbce17980128baf 0x4a153c2a70025 0xa7400945dd8ee2) (w 0xaa61548012853b 0x4a176c2ed0025 0x1c5400942f985f2 0x17e63b480128beb)))))) (q (q (q (q (q (w 0x4a2fdc75d0025 0x1df400945fd8e8a 0x18363ba80128c0b 0x4a30cc7610025) (w 0x1d94009461b8d4e 0x189e39680128c3f 0x4a316c6870025 0x4417e40138d8e)) (q (w 0x2e00582fc8023 0x16d2007c00f05f9 0x14ac2db42fd8a56 0x16de0ad88ca8b6b) (w 0x2c007801110d1 0x132c325463f8f96 0x2ec06485f48c87 0xd5424d82e08c8b))) (q (q (w 0x1cf426587368c9f 0x97c13186c08ca7 0xd2e1a5843c8cab 0x250a32bc54708a9) (w 0x9bc32cc29b0422 0x19761d0878c8cb7 0x1152330c5e90561 0x198e3f187e71252)) (q (w 0xd8e1b18361116d 0x21fa337c21103b1 0xcec174468787ea 0x12bc2744693866e) (w 0x1a9e05e88de895f 0x1a1c363c8190859 0x1bd238ac3b507ea 0xed41ba472d850a)))) (q (q (q (w 0x1d161fa842c8e83 0x1f7c1bb475d876a 0x188c31088270fe2 0xee43a24761885a) (w 0x106420b863e8773 0x3c00885fc8e8b 0x111c49e47658016 0x1e403480848ed3)) (q (w 0x66422a87048ee3 0x1fc42ce4775832a 0x1df625684528ef3 0xa7c15287670ef6) (w 0x1f8629a895c8faf 0x9a23ffc78f0f06 0x15b414d45d98bb2 0x12b41e086629007))) (q (q (w 0x106620c83988cc7 0x234240ac5390a89 0x7c42a74837895a 0xa8c14f8374907f) (w 0x89e11385ca90ff 0x11a240ac2551029 0x7c43254887806a 0xac618082b09113)) (q (w 0x1532451c44708a5 0x114a453c4a50942 0xb3c23848ad861a 0xb761ac82dc916f) (w 0x1d92460c02d054d 0x13242a747658ea6 0x234600882a89197 0x18622eac2610ba9))))) (q (q (q (q (w 0x1e64008800b001e 0x154c29584c69203 0x12ac2e749078aa2 0x14f448345cf8992) (w 0x19062ca88570c82 0x154e2aa85010aa5 0x247c2a945558fe2 0x1d163a28398920f)) (q (w 0x1504488c89308a5 0x18fa48bc4b50602 0x150248ec347069e 0x1f6a494c375089e) (w 0xffc37b46c78d8e 0x24f629a88bc926b 0x3c460494987fe 0xff41fa85c4929b))) (q (q (w 0xf0c052876087eb 0x1d061b0874087fb 0x18022aac5550c41 0xf0421649558ca2) (w 0x25961e0876092c7 0x23424b3c6230855 0xb8a468c2c905a2 0x14dc2a042b98572)) (q (w 0x25ce167839892d3 0x25de43282bf05bd 0x25ee170802705b1 0xdda4bfc2bf05b1) (w 0x260e21689819052 0x206621688190a99 0xf924c2c4cb0a56 0x97c2a149878652)))) (q (q (q (w 0xfbc17783ea9313 0xfbe2b3853287d7 0xb5c222498b892e 0xf3c35f42d78a66) (w 0x156c05b87170e4e 0x13416b85f50c8a 0xecc31880f701f6 0x263e1a28442931b)) (q (w 0x14d43fe4991882a 0x1ec0a347fd8996 0x444c9c40f00f7 0x264a4cac345069a) (w 0x156c1f6499385ea 0x4420a8991087e 0x105628b872687db 0xa3c2ef87f10fb6))) (q (q (w 0x1c8c103816104ba 0xa14388455b898a 0x104c38c852d0ab6 0xfb4175807b07e2) (w 0x265435f870f1326 0x1a0404c80b70172 0x13402d85f50c8a 0x1c8431880f701f6)) (q (w 0x132c29a881e87db 0x1474387455b8a56 0x55c4528680903f 0x1464039871c9327) (w 0x263405c80b70caa 0x15402685f501ee 0x264c262872301f6 0xfb428b87270dba))))))) (q (q (q (q (q (q (w 0x1c8c4528681040e 0xcac1694073898a 0x147428d893887db 0x26362b485330912) (w 0x221625685351109 0x1ce039898d0e21 0x3ec05b804d0be9 0x1c624c6c95701ee)) (q (w 0x191438b895b1266 0x1afc07b80fb009a 0x31c07e4645931a 0x1024408493380aa) (w 0x1ce039872492b7 0x146c38e831b0e2d 0x81c39382630a32 0x1c9426287230a2e))) (q (q (w 0x63435f86810e22 0x1cc0a481810316 0xc6e137889e80e7 0x227e0cd858b0475) (w 0x1b724c6c7e9085d 0xfc41ca499387fe 0x12b44888548932b 0x205c1c6491184be)) (q (w 0xaec1c14997885a 0x266e04e823a9333 0x4c61ff85350261 0x1f6c29a88bb0ce1) (w 0x1c9245dc3c904ce 0x142c45e499d8a36 0x188c413892d04ce 0x3da4cfc3c1085a)))) (q (q (q (w 0x158418d49a1813a 0x268e0c488a48637 0x24da4d2c04f01f9 0x1c5c1cd87190912) (w 0x8dc3b049a78a66 0x26a629a83c1117a 0x26a430181590d01 0x1c844d381310d7e)) (q (w 0xffc140899d0e2e 0x145c39382850dba 0x1912301c0730e36 0x145c39386030532) (w 0x180e39282850dba 0x24da322c207051d 0x1c644d3c3970042 0x26a61e0893d0736))) (q (q (w 0x26a22c7c58f0d25 0x1c944ce871704be 0x1c44039871b02b6 0xffc39284150c06) (w 0x1d82349c0730e36 0x2dc35f83c302ca 0x3dc01b809d0bea 0xe6c467863101f6)) (q (w 0x233c21649a98e32 0xf0c46a88270c46 0x26a40a4816f0d7e 0x269c38c835f0736) (w 0x1c4439286930dba 0x1c5c039871b0c06 0x5fc07b4073933a 0x1c92349c0c30c07))))) (q (q (q (q (w 0x267638788cf8a3a 0x5d407d407380e6 0x154a022c045134f 0x26ae1ff89a98996) (w 0x26b6339863b0c95 0xaca3fec3410ff9 0x215a159c5750bd2 0x154419184d30a7a)) (q (w 0xe443f883890aa6 0x26c60108470935f 0x26924d9c3910719 0x14b43ed49a58182) (w 0x258e1d08962936b 0x26ca4dbc7f11369 0x10c42db86210a16 0x90440f45b78a5a))) (q (q (w 0x1cc34f881f8e4a 0x12ac19a84fa9367 0x9b433781729373 0x9b6464842c82e7) (w 0x1c5a23fc47f1361 0x14141bb866f8a36 0x22f44ce82370d8e 0x10b431188270e4a)) (q (w 0x105639284150a6a 0x2462411c82308c9 0x145c39248c98a56 0x1df6223877c9233) (w 0x1c9c4cec3c10cdd 0x105620a87251232 0x1cc34f83a10cdd 0xb3c16c466f8e4a)))) (q (q (q (w 0xaac40887191377 0x146c38b837d11de 0x20c4464871f0912 0x150432f86650fe2) (w 0x109e29a8335084e 0x14d4213899d0fd5 0x105407580ed11da 0x1c8c039869f0cde)) (q (w 0x1c442ae87270ace 0x2042213c7251366 0x146421348ed8a5a 0x5cc2d944278e4a) (w 0x1a040af86bf084e 0x10540aa86dd02d2 0x1c84039869f0cde 0x1c420b9c9b30e22))) (q (q (w 0x1cc34f8415903e 0x5cc1428992884f 0x3644ad4173884e 0x16ce1aa84fe884f) (w 0x14d41e782670fe9 0x61c0fb89408cdf 0x19bc38f86bf0ab6 0x14cc25684730912)) (q (w 0x1c5c39084c50e46 0x5cc38d85690a36 0x1a06467870f0e4a 0x1c9434085190e39) (w 0x1a0448c87268d03 0x1da448f854e8d03 0x1224391871f0996 0x11cc0b9871b098a)))))) (q (q (q (q (q (w 0xe4c38e82c10a6a 0x14cc28b85190e4e 0x1a041f884090e32 0x1c940b9871b0ad2) (w 0x1c7a340c2850dba 0x15a4340852b12be 0x5ce39281730e36 0x10520c7c18f0cb5)) (q (w 0x1ce039869f02e6 0x5ce2da828d05f9 0xa36223847508a9 0xedc1f98365132d) (w 0xa6c1278866882b 0x1a062b484408cb7 0x21fa34fc0531155 0x132423f46bf8782))) (q (q (w 0xf0c0b2842c88ff 0x21fa36ec39b07f2 0x56446d4711879e 0x1c7e1aa843c8e3b) (w 0xa72067c0cf1331 0x1942391c0110016 0x3da40fc6010a6a 0x17c07c486782ee)) (q (w 0x196e32d823c90ff 0x130603684c103dd 0x231a455c97b12fd 0xe5a463c2a5053e) (w 0x1192467c3950656 0x97c4ae48ef923e 0x146428e87670e56 0x132c47788c89233)))) (q (q (q (w 0xa9629a82a50542 0x13a2445c88b0c55 0x236a3f2c4530fca 0x55421648ef82d2) (w 0x25ee05c809a92b7 0x1c8e3b7800f0e45 0x1c8a0f6c1ed08b5 0xb8222dc40d0822)) (q (w 0x11d43b4472380be 0xa7605d829c8ed3 0x14ca3b7c4990ee5 0x264e2b2897f8932) (w 0x26663b3847b0fad 0xa7240dc81b0aa5 0xfec216429d8192 0x5fc061812e933b))) (q (q (w 0x26f602f89369367 0x116c1ca49bf905a 0x27061aa82e288b7 0x1d0a4e1c5190eed) (w 0x21b435f49c5847e 0xe6c28b877b0fae 0x271e0dc871290db 0x21b423a847b0ed6)) (q (w 0x146c3ad486d8ece 0x1afc28b877a9393 0x2314300851b0eb6 0x272235fc2a30542) (w 0x1afe35f88c58736 0x26f407c49c98eee 0x1d7c431882d053a 0xeb420e429d9392))))) (q (q (q (q (w 0x52404e8820875b 0xb8c07d80f9066a 0xfc424e805f0782 0xe5441689370ef6) (w 0x1ddc14e875b0a2e 0xa7c15189c90ebe 0x20864df80fa853b 0x1d8c1ca85330872)) (q (w 0x127409c49bd853a 0x3ea4dec9bd0273 0xf3c362818105ae 0xa7c151837b0766) (w 0x1c4a16bc5170ef6 0x1d9c46387d70ede 0x604362476f88e6 0x27405786c581ee))) (q (q (w 0x1dbc319887505ae 0xa743b185170a62 0x1d6c28e872b1386 0x17c40342d78a36) (w 0x266437187130a63 0x19943f8862f0386 0x97c29a895d0cbe 0x24ec2b287430ee6)) (q (w 0x147439582d70a66 0x145c3bd89bd0ebe 0xa743b189c30ece 0xac07c429d8eee) (w 0xbbc20e4027804e 0x146c0a182bf05af 0xb5416480fb0a32 0xa740138397072a)))) (q (q (q (w 0x1d7a371c77705ab 0x1d8c3bb86e3118a 0x11d429582a48dc7 0xb3c262876b0ee6) (w 0xe541cb876707e2 0x1b8c28b877b0a32 0xb4c43242a58eee 0x24e424e805f036e)) (q (w 0xbac28e82a50dc6 0x1ddc0138519057e 0x271438942a5853a 0xa9424481b91276) (w 0x1ddc371851d0e56 0x1dda152c7770a36 0x27436246e38a36 0x18cc43a83790e22))) (q (q (w 0x1dcc22d82b70fae 0xb5428b84c50ef6 0xa9414e829f0546 0x1f5a14ec6e30eb6) (w 0x14bc15087671116 0x145c26287730a32 0x1d7a152c29d0ebe 0x1d8c14e845b8d7e)) (q (w 0x15943b142a5854a 0xa743af86338d7e 0xa943b584890a66 0x1d0c29a89188d7f) (w 0x1d8c2a3893b0cce 0x1afc3b9886d0fae 0x1dac24485170ef6 0xa743af8519054a))))))))) (q (q (q (q (q (q (q (q (w 0x271a14ec6e30eb6 0xa7428c876708f6 0xa943198772854b 0x1dac14e84730a66) (w 0xa94416875e854b 0xb5422d42a58ed6 0x11d43b985650ec6 0x14cc28c8767054a)) (q (w 0xa763bb829d08e6 0x634152c05f01f5 0x43e087809a85ab 0x3c00580110bf5) (w 0x31c2fd445b8f12 0x3042fd46338172 0xb0c26d46bf816e 0xcb401c82d28d8b))) (q (q (w 0xafa01cc2d905c6 0x235a196c02b0702 0xe061e188d502a2 0x1b8e1e085350fd9) (w 0xf04388c5351031 0x5b40ad867e8e27 0x28405885808cff 0x3c008861a8ebf)) (q (w 0x22523b3c6b50016 0x1c1a3b5c53504ce 0x49c044476f8b6a 0x12b422a4127811a) (w 0x1dd444985408ee7 0x1c2a3bac705095a 0x17c0e747d78a3a 0x222e483846690db)))) (q (q (q (w 0x172a44ac3f11191 0x23160cc819706be 0x1534464847f0e0d 0x14d41fc854c918f) (w 0x23661e088d891af 0x1bea462c5351189 0x1c2a483c7d70482 0x267248cc6ff0a36)) (q (w 0x8fc37d499982aa 0x69c0e7499d8fae 0x1f5c12186fa937b 0x10a42728774937f) (w 0x14d41fc88d7118e 0xe6c1e086710c46 0x24ec38188c79232 0x65c48648c5918a))) (q (q (w 0x24363eb86fb032a 0x1c224e1c3ef0e15 0x1274462c9c3118a 0x24624e1c70b1232) (w 0x231a462c70b118a 0x6640cb85350b96 0x231424b870906be 0x1c0a462c9190e16)) (q (w 0x270c37c88c500e2 0x127411f86f8918b 0x1c2c3eb86fb0a66 0x2572463c8c50dfa) (w 0x1c2429a86510cbe 0x270e0cc81970aca 0x27411f887f0df1 0x1c0c1e0839b121a))))) (q (q (q (q (w 0x1bec12f835f1386 0x1c2c46286fd0fae 0x1c12462c8c71232 0x231638588c50a32) (w 0x15a44e1825f0df9 0x231e29987d70df6 0x1c0c1e0881f06ed 0x26fc37c849d118e)) (q (w 0x6640cb85190e0a 0x1f5c37d80ab06be 0x2464462869d073a 0xfe4214481f8e16) (w 0x1c3428b870a918b 0xc0c1e9481f903e 0x207e296881e918f 0x14cc24c899d0df1))) (q (q (w 0x1a7404e887e921b 0x2674483823b0df2 0xf042a2866b0b16 0x14d448685650e06) (w 0x145c37f870d04be 0x1bec0ca81970a36 0x159c4bf41978fae 0x24360cb86fd120f)) (q (w 0x65e0cb83ef0df9 0x1c040cb8483126d 0x1dba0cbc90d103e 0x1dbe38681b904be) (w 0x243640f81390e01 0x1dd423a81b90e0d 0x15a438185350782 0x26fc37c81970e12)))) (q (q (q (w 0x1464382851b0dfe 0x243429985170e1a 0xb3c15582de9233 0x1be4383845900be) (w 0x199423d84750c5e 0x12b429a85410eea 0x1c0c28c83c10e0a 0x1a7428b893b0e1a)) (q (w 0x1c040cc81951232 0x1bfc0cb8709103e 0x1c120cac90d0a36 0x1be428c85170ede) (w 0x1c243eb86fb047e 0x6560ca86fd032e 0x13dc27f8329071d 0x6660c680fa832f))) (q (q (w 0x1c2a34ec91f1191 0xa743524195832a 0x7b618c81ec853b 0x18ca188c3110659) (w 0x9d44d943198196 0x18ce1818916865b 0xff20c7c563031d 0xfe42db43fd82be)) (q (w 0x34400480d48b6f 0x106c17a841e8013 0x356295876881a3 0xff220dc52d11ad) (w 0xac4bb43fd8742 0x17434a441f85be 0x14ac44546a58e4a 0xed41df82e88df3)))))) (q (q (q (q (q (w 0x1bf6008894c8df7 0x13fa159c1950565 0x246a37fc4bd042a 0x1434289854511c6) (w 0x1c0e29787c08e03 0x21c2382c0d70719 0x1c1e1cb83950656 0x34e006800701a5)) (q (w 0xacc17483bb06e9 0xdd2384c1950b02 0x1f9c41383cb11ce 0x151400e85d48e17) (w 0x1f9c413837706ea 0x165c05945d5832a 0x3da059c1950aea 0x63407e45758172))) (q (q (w 0x1da61fc879c8e1b 0x154a3b7c2610a89 0x12c442b47759096 0x65422b84550616) (w 0x14ec200854c8617 0x364201838c8963 0x17c62f882c68807 0x1c43ebc2a500e5)) (q (w 0x10c4181842c903f 0x17ae0ca85ea9097 0xd8a002c1950009 0x6542c04363832a) (w 0x15ee0ca857a8b03 0x17022bfc1950afd 0x6542e145c1832a 0x16fe0ca85be8b87)))) (q (q (q (w 0x19020e8c19503a1 0x65442b4641832a 0x21c60ca89ae90af 0x13fa0cac1950ebd) (w 0x141c440475f866a 0x17fc0fe83428a0f 0x6d21a1c59510ae 0xb8c25c84bd005a)) (q (w 0x12e624d84f9039e 0x13442e186fb085d 0x7c425081ff09ce 0x64c05b88688b2b) (w 0x73c1ac81b70052 0x16543e8849b0972 0xa2c02f80f901f6 0x12e60fb84c90846))) (q (q (w 0x4d435c87d510a6 0x154429e87db02b6 0x17fe1ff8553053a 0x220624584930f5d) (w 0x222e28b89b10f85 0x3e401489210369 0x146435d805f039e 0x239e24e88d78a2e)) (q (w 0x178414781f70bfe 0xa2c2e985cd0c4a 0xffc3ed815b026a 0x17fe14588e68ba7) (w 0x7dc1ff87db026a 0x1e3c2ac878a921b 0x1ca48bc5330a36 0x8a4120823f121a))))) (q (q (q (q (w 0x246624e8072921b 0x1744445494d847e 0x13244a6891712ff 0x56c1ff87db0aa6) (w 0x145c3e9499d921a 0x1bec156837a935f 0x1ee40d085c310ae 0x135c4d785590a32)) (q (w 0x1f7c299888b09aa 0x1f6c2a984a10992 0x90414e853d0d0e 0xa3c2f088270aa2) (w 0x1f6c2a984c912fe 0x8ec486899d093a 0x90411f80730ba6 0xffc283822902b6))) (q (q (w 0x243624d87d08b87 0x26ac4bfc1b90f81 0x170c11f8073121a 0x2dc0608868921b) (w 0x3e407d8193133b 0x108c09a805f0327 0x1fe03f86b9036e 0x1a5402c821b039d)) (q (w 0x1f04265807f0fa2 0x170c35c890d0372 0x1cc2e9823b0336 0x8a41458241047e) (w 0x1fe1ff85530a0e 0xc42c045c38472 0x46404f813b027a 0xc409e409f815a)))) (q (q (q (w 0x174e08380318276 0x231c050890d832a 0x15e42d5861d013e 0x10c4425831f05d2) (w 0x177c2d884a1085a 0x1ae2463c5e30c4a 0x26be35c80f900be 0x26ce120807f013a)) (q (w 0x26cc4dfc23f00e5 0x270e24987b49367 0x4ea4e2c5591049 0x165a04ac093012a) (w 0x2d605a81070b46 0xba4192c3250279 0x12841e38119013e 0xba42d5890c813f))) (q (q (w 0xf1e28c87b88233 0x16f418284590a2e 0xdcc2d3842f063e 0x128405a810706e2) (w 0x12644e140b5853a 0xc14180891708b2 0x115c3da43058676 0x245c23984990926)) (q (w 0x138c0f085c086e7 0x78625084d309ce 0x17a40f082b106e5 0xc7c18285790b8a) (w 0x2bc04f8117085e 0x12840008031016a 0x17841ff8095053a 0x17da000c5e30c4a))))))) (q (q (q (q (q (q (w 0x15ec217831f060a 0x128405680af013e 0x7841b9409f812a 0x17142c08017003a) (w 0x128418f830505d2 0x15e40838324802f 0x12841e9861d0b46 0x26ac440888a815b)) (q (w 0xc24186837308b2 0x132400b842f015a 0xffc0ad80950aa6 0x2b6071813a802f) (w 0x2c400280b50b32 0x404f80170736 0x154c2f085e30c4a 0x14f428486870fb6))) (q (q (w 0x26fc120829d1366 0x1fc04a85510b86 0x2b2000c3ff02b6 0x142d28599020e) (w 0x17fa00bc29d0af6 0x2560fb81350452 0x13244d5849d1115 0x27e1ff87db0aa6)) (q (w 0x1f6c0008095051d 0x16c44df82411366 0x239a000c3ff02b6 0x179404ac28f03ee) (w 0x56c09a828b0c6a 0x252056c3ff0fb6 0x26fc05680010bbe 0x4d4114828b0482)))) (q (q (q (w 0x26cc1ff87db02b6 0x212c18f81188003 0xe440e086210862 0x28405784a10c2e) (w 0x10c418f86fa812b 0x5c2d88621085a 0x2bc14e84a1032a 0xd0a00bc0b10142)) (q (w 0x4fa056c4311096 0x11f444384690066 0x1bec2638375055a 0x16ac2f785f30b7a) (w 0x21f401881070b4e 0x188c31081c1104e 0x12840ad80ad0c52 0x1354445403183e2))) (q (q (w 0x2bc28480170062 0x154429e829d0142 0x154c264815b0d0e 0x5e1ff87db0fbe) (w 0x41c0fe80770279 0x16442d285bf0382 0xd4056857b0c52 0x5c461838d0646)) (q (w 0x7c425087df093a 0x25405880a1015e 0x1a1c2a8853d053a 0x5e1ff815b0aa6) (w 0x7042d485d30afd 0x16540ff86290b82 0x2bc05080b1002e 0x14f434384a102b6))))) (q (q (q (q (w 0x154c0f8829d0aa2 0x37c1c6401787fe 0x27c24e89168063 0x26fc463828f002e) (w 0x56c120829d047e 0x14f434387db0aa6 0x26cc03f83ff0aa2 0x6e43c240018002)) (q (w 0x14ac4df897f0a36 0x122c4d840178002 0x1de42d83968067 0x17c07c80c1016e) (w 0xcc3ca86d10d62 0x14ac29685530992 0x5c12087df0702 0x5e4df83ff0002))) (q (q (w 0x1fe3e0882d0f39 0x4295852d002e 0xe8428d8784802f 0x10bc0fb88e8812b) (w 0x11bc2f28625051e 0x1514177866b0cd2 0xe542b98921083a 0x222c28b82c90782)) (q (w 0x127428c8825083e 0x1ac43c2805f01f2 0xcc3ca80950a36 0x1fc28084230516) (w 0x4296852b002e 0x56c1ff85530992 0x21b2000c9bf026a 0x234c3544017893a)))) (q (q (q (w 0x235a019c2410a36 0xcc03fc28b113a 0x7dc12089bf129a 0x1f9c33c85e5051e) (w 0x4d40ad80010ce2 0x1afc07c40338452 0xf24364805f036e 0xcc28d88d70782)) (q (w 0x8a4145894d00fe 0x7dc33887e7026a 0x17944df8241051e 0xce0ad80010cf2) (w 0xf043c680c510fd 0x1ae43b5889d0db2 0x1e3405d887e80ff 0x1e74171839b1182))) (q (q (w 0x25602f82c9064e 0x25417083490325 0xec204ac05f0846 0xecc07c80d10132) (w 0x230437e842f072e 0xb8416f8865066a 0x144423640998846 0xa24124823b0972)) (q (w 0xa443480bb0f1a 0x26416080f9013a 0x6e43e0852b012a 0x1f5402f81cf0336) (w 0xa74114828b00fe 0x7dc35c81b70f96 0xc540f4806e80ff 0xb8c0448029024e)))))) (q (q (q (q (q (w 0x108c03e819301f2 0x1c8c35c406f8d72 0x144c4cd80f880fb 0xb04164879d1186) (w 0x73c0cd806f00fa 0x1be35c81b700be 0x1ba03ec38f09f1 0xa2c03f8431066a)) (q (w 0x1f9c2c583ff026a 0x19cc31d889b0ce2 0xa3c0fb86770c4a 0x17941208033137e) (w 0x1be0ad80010cf2 0x1f043e8852b0c85 0x1edc239848d0936 0x26fc019806f092a))) (q (q (w 0x600086730c76 0xce0f581e309f1 0x111c26584750df1 0xfe41cd876080df) (w 0xfcc1da898280ff 0x2c007861e8113 0x2ca04ac7a70022 0x24c01a85cb0462)) (q (w 0x1f7400e811d0896 0xdd42a285410712 0x209c3f3889b06ee 0x1c4c20d86710ce6) (w 0xfe41af829d0a6a 0x160417440998a5a 0x24c01a831d013f 0x1f74214801d055a)))) (q (q (q (w 0x18941bb83750712 0x19cc33b88271136 0x14b41fc835f0ce2 0x2b613b892a803b) (w 0x1f7205ac11b00e5 0x18741e840d1873a 0x1442040e38af2 0x2ce04980b2800b)) (q (w 0x41e15d80c90705 0xaec1c1802305b5 0x102406c838c8047 0xa5c4af41178a5a) (w 0x1f1c10c87208233 0x46608c87ca823b 0x49e2fb85e7058d 0x3ec01b81cd0379))) (q (q (w 0xa5c14a87cb0a66 0x14d43f7413d8232 0x1ef40fb88f28327 0x90c39d41cd8232) (w 0x7f639081e18a3a 0x153c3ed84050bd5 0x1f1c10c81fc8463 0xbec09e8767039a)) (q (w 0x1ef429582f105ee 0x1f2c28b87cf0232 0x11d423b811c827b 0x46608c87bd027a) (w 0x46408ec5190f65 0x2ec07b41198f96 0x736064870c827b 0x17c20fec51b0f11))))) (q (q (q (q (w 0x1c403942958b02 0xbc62448470858f 0x13d217dc0bb01f1 0x26c43d3856506b6) (w 0x8843e584a70952 0x87e08c81d5043e 0x1f2a182c90b0135 0x754110821f0906)) (q (w 0x25520eac1b90232 0x98c48d83cf0e02 0x88612086b4843f 0x150218ac05b05c1) (w 0x1cea18fc5370776 0xd0e4df83258a3a 0x72601b81c90379 0x10b21b9c4cf10ad))) (q (q (w 0xa221e8c3c10736 0x75c07d83950286 0x75e0ea81c90232 0x146c0e4841f01f1) (w 0x7540db81d705a6 0x1f2c0e5851905ee 0x1cec08c87530442 0x4643a989bf12d6)) (q (w 0x7261a187528233 0x4663e581190649 0x197c0e5c87d0c95 0x12b423a854103ab) (w 0x1e2428c83c10f66 0x1ef429584cb0a36 0x1f1c3e785351362 0x15a42b3855d0f4e)))) (q (q (q (w 0x1e620ebc5330952 0x15441f883f9072a 0xf0444e865f0fe2 0x1cec12f851b0f12) (w 0x1d4c29a852b0a3a 0x1ef428b87cf03ae 0x1ef2110c4a91362 0x1cec12f81b90b6a)) (q (w 0x1f1c0eb87530a3a 0x1f3c11087a70aca 0x1cec4df85330a2e 0x4740eb87530a3a) (w 0x75e0bf86d4823b 0x7542a083c103f9 0x14ac29a811d08e6 0x159c3e384cb095a))) (q (q (w 0x14ac0c941fd8f7a 0x886244811c8327 0x47217bc94f0239 0x145c3e74325893a) (w 0xf240eb829a8687 0x7544ae854104a2 0x1eca08cc119095a 0x14d408c81d58922)) (q (w 0x474239852b0996 0x1e9c17b82210f7a 0x4661a18325058e 0x1c8408c81e10d69) (w 0x7f40ea4119864a 0x1f3c2b487a7023a 0x46611081190aba 0x14d431e867509b9)))))))) (q (q (q (q (q (q (q (w 0x47424e872083ab 0x6fc08c81c8823b 0x6fc4df4119823a 0x14ac45a88c8823b) (w 0x111c0ce87728393 0x67c157845683af 0x7861ab843e833f 0x35e06b80db0b01)) (q (w 0x36e29c82570a85 0x1f2a0fec5351191 0xd7c38541198232 0xbde0c6881e8443) (w 0x132c464850908cd 0xd0e06480f8864b 0xdd21e9c17f0549 0x150a1f9c2ad115a))) (q (q (w 0xab41ba441d896e 0x986130841c887f 0x7d42cd800301c1 0xed4184829d0df6) (w 0x38608c89428007 0x112e18e832309d1 0xba2234c53d0aa1 0x154c2a883230a76)) (q (w 0x11f60bc86bc8647 0x762245c17901ed 0x46426f41d98232 0xa0e08c82828923) (w 0x9da13ec11904f9 0x4644a042778232 0x9ce08c82728927 0x2a137c11904dd)))) (q (q (q (w 0x46432c400b8232 0x3e08c800e894f 0x5ea008c1190021 0x46418d417b8232) (w 0x12a608c89468637 0x196a25cc11911a1 0x4640c744c78232 0x133e08c8844831f)) (q (w 0x12056c1190159 0x8f2002c29d0126 0x634366411984d6 0x15ac13944dd82fe) (w 0xa7406f80b284e7 0x7460e885d889bf 0x270204bc101012d 0x133a080c05f0936))) (q (q (w 0x9bc267c29b0502 0x13d612f854889cf 0x193a280c1810b19 0x111c22b453980be) (w 0x1a6405786a08a7b 0x2ac357454991c2 0x1b322c8c7350af7 0x187a23ec87b08fa)) (q (w 0x17f22cac0b70182 0x1b0a2cbc0b70182 0x7622ccc18d0302 0x17c41e459b850e) (w 0x61c13d84ce8b47 0x1605880048b4b 0x3da2d3c1490b19 0x3c00945a9816e))))) (q (q (q (q (w 0x13f22d5c00b0022 0x25a2d8c3550936 0x11343284097844a 0x35c18e82e8844b) (w 0x2a4218875d1096 0x2a615083f901ce 0x35e11e81a501c1 0x153a18ec5630b49)) (q (w 0x14c43d6444d89a6 0x16f623e82a48b4b 0xc8a2d2c5a50ded 0x11f407945c38b02) (w 0x12a22e2c09d015e 0x63427345d38ad6 0x178e0ed85ea8bb3 0x133a2f3c0c30a01))) (q (q (w 0x17be0bf85e984ee 0x24b41e782671295 0x17ce0c080f68be3 0x17de37a851d0dbd) (w 0x147439945ff8916 0x17fe2ff861d8f56 0x9f411e81a50b35 0x193e262873c8c87)) (q (w 0x194c32cc1d50c95 0x196439a465b8e7a 0x131428c873d0ca6 0x1cfc29681b90e6e) (w 0x1ae2329c09d0c86 0x1474052c6d9014a 0x17fc2fb86530a92 0x187404e83f90812)))) (q (q (q (w 0x200440745ff87f2 0xba2ffc5ff0ca7 0x1f02017c45d03da 0xabc00d87e30a7a) (w 0x36426f86710372 0x1edc1af897112da 0x1f5429a81150a4e 0x190c2fb401b8a46)) (q (w 0x24c12a85d483db 0x265c45e84d70c46 0x14b41af871307a2 0x164c16283c10a6a) (w 0x27400d81ec8127 0x6c43f80a48037 0x193a00dc51d013a 0x6e439a873700de))) (q (q (w 0x6c39f85ff0a32 0x5ac2c686a089bf 0x27439b80930292 0xe22049c1b90e56) (w 0x185431287dd0152 0x213a054c52d06be 0x17fc26f87330126 0x46200dc01b0e7e)) (q (w 0x2743ab80e1034a 0xa1436f40938a3a 0x5fc2c641198812 0x61c2b485e889bf) (w 0x19dc3ed884e8a7b 0x1a8429e87330152 0x14b404e811909be 0x251439940a98e52)))))) (q (q (q (q (q (w 0x18941dc45d587f2 0x1b7c33b801d02a2 0x213c39a8285136a 0x1ccc1e1872b0a32) (w 0x1b042a485d5128a 0x24c39f87290152 0x1fa00dc01b013a 0x1eac2c683c10292)) (q (w 0x24e29187d50a02 0x1fa054c0d912e1 0xee60b5807f8782 0x24c35c80a903d9) (w 0x6c1af85230faa 0x7b60db88688127 0x24e04980bd019a 0xd7c36e83c31301))) (q (q (w 0x200429a821e8a93 0x1edc0dc87c1088e 0x2564400421f8a4e 0xd7c10f45d58dea) (w 0x245210fc6d90a5a 0x20ca2fbc53504c6 0x17fe1e682ad00ca 0x147400d8093043d)) (q (w 0x35c05e81ec8127 0x14743ab82750fb2 0x1fc40e140d78126 0x246c14286010dea) (w 0x1d5c36c835f1002 0x6c04980d70a3a 0x35e1e088108127 0x1cda10fc5190e69)))) (q (q (q (w 0x52415246438cb6 0xfe41dc89650d42 0x1cd432184c50e66 0x14bc39f8519109e) (w 0x24c0dc801b0e6e 0xddc45986008773 0x1ccc42783c10c87 0xd7c29e852d0232)) (q (w 0x232c27b41198e52 0x12b439e82190932 0x22e43f884ab11d6 0xf3c48d85350c02) (w 0x1ca428c884f0e6a 0x1b0439f835f0a5a 0x24c39f83b90232 0x14c42ea401b8036))) (q (q (w 0x1d5a049c5e70db2 0x1eac02f80930332 0xe741cd851d0d72 0x4660c080fa8127) (w 0x24ec39489590d82 0x203c298849d0dbe 0x1cfc47b873300be 0xda400d839b0126)) (q (w 0x11fc39b401b870a 0x18fa049c8c90a9a 0x56c4cb43b987ae 0x11c3b8447f87f6) (w 0x14f64ac86d889ef 0xafc19582ef0841 0x40429c8355087a 0xf8415f42ef8abe))))) (q (q (q (q (w 0x14ca177c10105de 0x23d445444218aca 0x30c13e823c887b 0xc9c15f82e284fb) (w 0x171a2a6c97705d6 0x83427b45d5840e 0x13de0aa8996841b 0x179e1eb83e30021)) (q (w 0xc2a27bc3fb09ed 0x61c2f4430b8a12 0x6341aa84908c9f 0xee232dc1010a72) (w 0x8cc22b43b987c6 0x209c3f185cb06f2 0x115e12086b88467 0x19c40e186f50a62))) (q (q (w 0x14b400d835f0466 0x115a119c4470a6a 0x6c11982ab0202 0x1bd40c0853c8467) (w 0x25fa29ec531054a 0x1ae2119c7b70466 0x8cc33cc39d0a7a 0x1ad602f81188467)) (q (w 0xf3c43a866909e9 0x8cc2b744f5925a 0x1b5a119c28b0faa 0x15be04e80af0be6) (w 0x15bc2fb86b50dad 0x70c2de456f86be 0xd7c00d84f50846 0x257432f87f1095a)))) (q (q (q (w 0x6c2b7801b04be 0x90435b44f58a6a 0x16f600d85650adf 0xa3435fc1b90d61) (w 0x2574332862f095a 0x8941bc46d58a6a 0x20c436a8239045a 0x14d44ae865f0cca)) (q (w 0x6c12f835f0482 0x14b42b284f50b7a 0x1694204806e844b 0x8e621181b90f86) (w 0xb7c171832705a5 0x8e412086ba89eb 0x8942b287d30036 0x17cc36742258466))) (q (q (w 0x8a404e80af0b22 0x17dc35a86ce8473 0x904357459186be 0x8e600d82390b22) (w 0x1ee22c8c2410035 0x1b5a112c2250472 0x17c37989590232 0x232211cc6b70a62)) (q (w 0x14b4265880b070e 0x14c40dc86ee870f 0x1fc40e183870d7e 0x8e44ae865f10fa) (w 0x13d211cc39d0a6a 0x17c22982ab036e 0x159411c4387888e 0x132c37c423984be))))))) (q (q (q (q (q (q (w 0x1f0a2d2c44708a7 0x21742d285bd8372 0x8e435d87d30a62 0x8e61ce8565070a) (w 0x16964ac81190d9d 0x1abc02f85310dda 0x8941ce82390f72 0x115a112c01b0466)) (q (w 0x8ce3ea801b0a7a 0x89211cc34d0c7d 0x1b62112c2330a32 0x274119c0af0a02) (w 0x89414585708a03 0x1afe4b886ea8ae3 0x1b5644e88cd0fb9 0x1afc1e088970a5a))) (q (q (w 0x1b5235fc35f070a 0x11f236ac3c107f2 0x17c07d85c50bee 0x97c35f813506be) (w 0x165223ec25f0daa 0x1b3402f80f9036e 0x17141bb46bf879e 0x1fdc332883100be)) (q (w 0x97c1af86bf113a 0x142be45c58036 0x444e80350cca 0xf0412f835f0b26) (w 0x14b423e85c50afb 0x1b5223ec0e50036 0x89423e457d8afa 0x165401e841e88fb)))) (q (q (q (w 0x171624e805f01f2 0x11f411285910d59 0x90412f857c88fb 0x11f623e852d0036) (w 0x30405b803d0551 0x1b6c02f80f9083e 0x152235fc3690786 0xb042c346d5815e)) (q (w 0x17c07c809d083e 0xda42b984990d7e 0x11f411287ad0516 0x9c17146bf8ae2) (w 0xc9e169854d064e 0x11f435f85910d75 0x1afe0b7869e88fb 0x11f62b8851908f9))) (q (q (w 0x3e420f80d3064d 0xda428c81b90b8a 0x127400d8229070a 0xe6c1ce86ad00be) (w 0x896112857108fa 0xb563d582d50ead 0x17c28c841f10fd 0x10240e482c1093a)) (q (w 0x14d429886e1064f 0x15943aa81b90e9e 0x11f61af83690ad2 0x1e8c14283270dd5) (w 0x159c0dc87a90a6a 0xda416a847d0e96 0x70a16ac22506be 0x102406886150cee))))) (q (q (q (q (w 0xf2c1dd8856864f 0x15c6133893088fb 0x1cb42e2c0d9064d 0x1b763ab86b90a5a) (w 0x132c28c86590e99 0x1d3c2b285690eaa 0x1b742b4852d0372 0xa143754659844a)) (q (w 0x1ab429685c50dbb 0x89416a86590e96 0xb5440287d485ab 0x27432142d5844a) (w 0x1b622e2c35f0b1a 0x17140a4817f133e 0x1ae43ea83c107f2 0x8943ab82d50036))) (q (q (w 0x1fc41fc87da8b8b 0xf0405583770c02 0x6c2e2835f0faa 0x169a2e2c52d05aa) (w 0xd7c4088997013a 0x1b0a2d3c3f90782 0x1a8c04e80af121e 0x19a43b585a28cb3)) (q (w 0xd7c32c837710ea 0x1d322d1c6a30782 0xf0404c86598a32 0x15fc05886428dfb) (w 0x99437e84d70b82 0x37406f87f704ae 0x6e43a785a30dc2 0xf043a1801b06be)))) (q (q (q (w 0x15fe35185a707f2 0x132419a820f09f1 0x1b8420d84290b36 0x12ac06c87f10c46) (w 0x22e44088601104e 0xfe42bf80ab06ee 0xd7c2b984990a6a 0xf042e284230036)) (q (w 0x15fe16a82250eb2 0x1bcc09883d30dad 0x159c00d86b7050a 0x14d446486b087a7) (w 0x52433b858d0372 0x1f744cb809d0c2a 0xf041af83f91022 0x27414c858c8b47))) (q (q (w 0x106c27188b88b4f 0x10a41e0835f0a6a 0x180441387f10c46 0xd7c2d3864386ee) (w 0x169e16a83c10afe 0xddc05080b10e11 0x19c401a88270442 0x23240e482c30132)) (q (w 0x6e429a86b10996 0xf4c2d183f90b4e 0x17142bf801b06be 0x26616a83c1053a) (w 0x8861e0835f0c85 0x1aec1e9c2990549 0x1bca04cc57f0132 0xfe411045a3850a)))))) (q (q (q (w 0x5a41a084328443 0x266411085a28b4f 0xf041bb88270c46 0xc92321c0ab06be) (w 0x184c30a863d0cee 0x1bf406c87dc8dfb 0x6e414287c30dee 0x26432183f90fa6)) (q (w 0xb542e2857f0ace 0x1ae204cc52d0036 0xb560c6839d054a 0xe6c3d587570d72) (w 0x15fe1128099073a 0x1d3c0fe866d070d 0x1b8420481b9095a 0xe1428c85310e9a))) (q (w 0x1a8c4c98755093a 0x1ab21c3c8050e96 0x15fc1c3856907a6 0x89404c839d0736) (w 0x1eac29e87d48133 0x14e42488100844b 0x8943ab438786aa 0x2258d72)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,436884902009806879),(1,144296340892049234050952912644575064154118),(2,25691629156803867679301638),(4,954862087519273109),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,1121493075581239449),(13,6235476935654773530676),(14,63638940483714042273713453620039163970),(16,136904701436001),(17,990909029970133125),(19,13221699717),(23,5111761501465224958596606862622853),(24,846786653651262990050518097927),(25,8892402627796626940069),(28,8818588628804915822788),(29,792721505079361671),(34,87421443252359),(55,62129320009822),(56,1843241),(57,1376296),(59,14429601924),(61,67102983767833649421090950),(62,72846488539945770031890608),(63,4612122915425703165972),(65,136349642825769),(68,240187873930778823019364352020),(69,72845455256526777146785932),(73,63475687685751986353216215080694956084),(74,1008926177124515936),(75,1072080858955935917306779172883),(76,77682781830419692210806869),(79,262470492037476332790507159556),(82,1116978479696093205),(84,4612082383028855496729),(86,1153045212618424477),(89,163423802254450953630540414980),(90,136351522816152),(103,120960574529669),(104,103367511432038389324652566),(105,954862087519248519),(106,1612350795918647366),(107,2535593383625649662643499155243028),(109,1711436585125765173),(112,1581228),(113,2150173130585465956269840052797468),(122,87971199090833),(128,1085491218409136281),(131,120960574496901),(135,120407060545683),(136,837758051981418645),(139,12617969311018800898073),(140,123705595469960),(141,136351522684969),(142,4362510377),(145,12617996333166656643094),(147,262474119257666047147430658054),(152,4612122915973311488029),(156,16712016087),(158,117108727029907),(166,37782178872765186920849437),(185,563012082741321793),(189,1153027619626934417),(199,139103321989265),(201,210015110439015),(202,15089819494550180372486),(203,9445818463007429935280),(204,123708011389064),(207,107598235323386772274356229),(215,99517413433477),(224,3547423),(225,210015110225951),(228,302091525540489566283062984774),(229,15237542090120239046757),(230,8301994206003068993669),(232,262462633392378466706752110620),(234,197370726719591),(235,881451091072486304541118472233),(236,1523884),(240,1013431976714305681),(246,136350784438404),(250,262473514794756239832709087236),(254,1720443784716410974),(262,52292277418492987725455495),(271,136901278072884),(272,37783101264015368273960980),(274,623996740284958650981881126936),(275,8458747765990530529969706325409810),(280,63473172402023226087642788214461530143),(281,614086267798590568267424112661),(284,1117016417277452494),(304,14020088513049668362285),(309,12953559221),(310,36876591366748432358899744),(311,16980123837),(313,1085491218207908000),(315,12953559197),(318,99516809453721),(321,12953419935),(326,13134590746619634556964),(330,30830486412040401280090116),(334,548888),(338,11342708889),(339,108311694327940),(340,109411205955716),(344,1459212464192790532),(345,30225949706249592599789572),(348,1044949476517675141),(351,1026937276964839556),(355,1843368),(361,1035945575865442438),(362,614086268684106344148568301653),(363,1008928925903593630),(366,8892375587506359509128),(372,15053020595190753755202),(374,112709740839044),(375,42041723991981112420803117402031333508),(376,136905171460294),(377,113809252466820),(379,15101075609),(380,120406322233476),(381,117108257218696),(382,563012082741321776),(386,105563653570707),(389,3969700083040471654319362483739094805230501924),(392,125359158239381),(394,1044949476048052369),(396,815235655193903188),(397,139104395731104),(398,1139534413736255645),(399,1711436585126027349),(401,1010274528826552536041972621378),(402,115465624173440747640250462),(403,37783285686418456069742614),(406,8117436686676624883865),(415,136901277941812),(417,117108257128581),(421,9445818456959444811983),(433,262468981064678267941168398340),(441,18777597050402363529304283675741339692),(448,240188780625134525140777033757),(451,9445818456955887550617),(453,12618009843414641926169),(455,16040902862),(456,3383639),(469,126035018123768025208995866),(470,1008928926910234782),(476,1117016417478754461),(482,309521885785522518650746675232),(483,138555176222820),(488,106390084249006641502658592),(498,16108085454),(501,1135030266232471708),(502,1035950524204638342),(503,136905372795073),(505,7221379649562506723196548432937037),(506,14942340134597927993410),(507,103366958043227526810714191),(510,436900846605934617),(513,846786653540582525608260788249),(522,309520676712101926535528972310),(524,118211393142943),(525,1720443784515035223),(526,14020088513049668321325),(527,8560316187477793742984),(528,136905372795105),(531,292181657812219698218998636564),(542,7708197100478707265419444872773700),(543,102762421323925919114084429),(549,13577312604388730724423),(550,1720442135784595503),(553,508963939410526302),(555,136349642924085),(557,981901280825409620),(564,210014640521275),(567,1135037413527748780),(574,2535563671855448907461402672087084),(575,2393564521407059343750801901477910),(576,16040902855),(581,123705729687700),(584,9445746390018014355616),(585,1153027619291398301),(595,1153027620096704657),(596,1153054008711315613),(599,111225344864159682825683021),(600,1720439936224288855),(601,14020088513050473570349),(604,981902929958592644),(605,9445872508950931939516),(608,69218567184781239748165789),(610,16712081633),(611,77378373745324965554774164),(615,1153027620096778400),(621,1540284404713824326),(622,869283249036984348),(623,869287647352397972),(627,1153060605781156000),(634,8560325195776425787526),(635,2393564521407059343750799619727382),(640,74961702612132633499836437),(643,25636356147),(650,15938536383717355175986),(664,123706400825497),(668,1085491218543354009),(675,3481957),(676,29319698144471631555436564),(678,8560316187478397616260),(681,25636487262),(682,23690330206),(685,37783101313563761341874224),(695,1080947480969355317),(696,37782178872765186450890777),(698,99516540985491),(699,138553968263208),(700,14352044320389790793794),(701,8412399899736201928725),(702,20771580998659508610743616796749111320),(704,1842008532686258180),(705,14130642861308592717904),(706,176480005619772),(707,3579082729299831734292),(708,93394131665628081068408852),(709,3547445),(710,92919471218836),(711,81304430810679363213336642),(712,51081027056883904763404313),(713,563003285574426694),(714,8264848494286016135264),(715,7084256873568604831808),(716,1013398437112578076),(717,1409183),(720,3547417),(721,131954348261406),(722,37887561800881684114933577085186744351),(723,106389641527147773028409361),(724,87971467567251),(725,981897982155915292),(726,29319661241973535297241117),(727,3547421),(728,9445818464106471358633),(729,9445818463007429894320),(730,563012082741321788),(731,240186967199489087704200896534),(732,309521885785468468857410125844),(733,3547433),(734,138549807513702),(735,1783483730447679532),(736,1819512527466643500),(737,63473030385534664717753266030745010180),(739,279805581928377254618262143007),(741,15385134061506068627506),(742,3416373),(743,9445818460800285515857),(744,34155954856766561480736800),(745,1085491218207735965),(746,279805581928377254617188392977),(747,3350841),(748,9445872500153026683033),(749,3350845),(750,80273342496875),(753,52290137339437320069726266),(754,3547457),(755,1013431426018943123),(756,1153027618821636253),(757,33551491928950896100589612),(758,3318085),(759,1153027618821611673),(760,309521886043736398337828888605),(761,123705595469972),(762,756685010740740136),(763,37782178872765187256197140),(764,1026900988382969956),(765,954843394345042004),(766,864771401797632064),(767,2048733844561317598386226358026257),(769,106113409425556),(770,1134987379439861884),(772,62870636653085369849487502),(774,1080944183911415920),(776,292188005484524000307753795632),(778,3514711),(780,963850593599782998),(781,684627416702812184),(782,15033172020),(783,1008886589873487968),(786,3514721),(787,810728206269186100),(790,657604719426961424),(791,3449189),(792,10738671749),(793,37783433336941040001228877),(795,3121511),(797,3449191),(798,3481959),(799,136354073264332),(800,63472908691077043324271087109276024876),(802,11806425149670160597009),(805,13208400242012188368997),(806,136905372786913),(807,1153045212618367133),(808,15237560108916392214578),(809,1015860),(810,810733703222796349),(811,15680218908594258329636),(812,136902083379264),(813,9445818456957498237081),(814,1117009262330716185),(816,1747442840008957956),(817,1032479775865302696979031826468),(823,4612217494866168815645),(828,614086267798464435042399199297),(831,711647912471830561),(832,9187491980684071280800),(835,210014640545883),(841,106115020071065),(846,1616859344019447902),(847,761196308493181061),(850,136348636086288),(851,99516473909395),(858,123706400809113),(863,761195758737367173),(866,12618036870511105581135),(867,37783285731459404239929376),(874,29319698144471631555633181),(878,123158255108126),(881,37782916796577929780437024),(882,711649014467035166),(892,495453140528414814),(893,123314344747336099095494722),(894,12654997921450169262174),(895,77380587593332631719485585),(897,136354877857879),(898,846786653651262990050518048787),(899,123159732011163),(900,31058303734152935885262388348378034268950423977988),(904,309520677191744297348612423712),(905,309520677191744297348343963680),(906,4353868500592994459680),(910,106389641527148872540086289),(911,1153054010859307228),(913,1044949476048183449),(918,16644579358),(928,12544222869320035377220),(930,1117010918779699359),(943,9445818463007429492817),(944,29319919527920164816551956),(946,981897982156210240),(947,981897982155882520),(948,136353803935839),(949,1711436584387518493),(950,210021687206006),(951,14020088513049064382509),(954,4169459613798282952752),(956,3137817),(958,107599010140684363347304516),(1003,10738671656),(1005,210015110479966),(1006,103367511432038939215175702),(1007,25636356179),(1008,1711436585461653564),(1009,3416421),(1010,279807698323500494243930701892),(1011,3416445),(1012,3121505),(1013,309521886043776935682948923472),(1014,309521886043776935682948923424),(1016,3383679),(1017,3137917),(1018,4612235522459422130236),(1019,563000536795152415),(1020,15101255887),(1021,37783101313563760603562032),(1022,309519165960714332912835330065),(1023,114857251049340192068108348),(1024,1482876),(1025,623996742056093833370596147360),(1026,1157562001754161216),(1027,123705729687688),(1028,106113543643272),(1029,108203214782563847118823494),(1030,136901278269492),(1032,292182262422707962826025254932),(1033,1116981224716894238),(1034,1711436584052072507),(1035,2892119),(1036,302093036956032015699217678368),(1037,4058720597062909034528),(1038,2393557092557860909359176994029588),(1040,14429716633),(1041,103669742959008987713650758),(1042,17181909161),(1043,3416405),(1044,2892117),(1045,83569729142808),(1046,1892567),(1047,1720443785052012638),(1048,3449173),(1050,15101255839),(1051,1711436585461653596),(1052,210015110479982),(1053,14899929223),(1055,1720442135784071215),(1057,17181909233),(1059,120960574922900),(1060,1153054010859290784),(1061,12986944728738331992096),(1062,3023207),(1063,16711122996),(1064,1116976830227316788),(1065,16980574292),(1066,2072660),(1067,262470492037476332793191841836),(1068,2072628),(1069,118210855846020),(1071,106113409425544),(1072,7822108612768265928732),(1073,1761415),(1074,127557107761288),(1075,106113543643284),(1076,136349240836228),(1077,1612349146651181126),(1079,2109620692289638961272484285153300),(1080,4605264515551255970321735781559443643683061804),(1081,4612194981816908349520),(1082,3514709),(1083,7822144650911939199040),(1084,8892375584755768656008),(1085,725165861937872926),(1086,3383655),(1087,11342651540),(1089,9445872500154973159629),(1090,37783285803525795176292400),(1092,108203214755541699464142895),(1094,8560158544446727987336),(1095,703187724824897537175839735820),(1096,9445872482559699689625),(1097,3121509),(1098,1720497661390233703),(1099,117658348167263),(1100,136903559659604),(1101,3449175),(1102,208915598639164),(1103,15975623494759893843988),(1104,106389051217826614903808017),(1105,13134568226422474448964),(1106,10738671761),(1107,210014640627806),(1108,14020088513050473963612),(1109,8560316187478465282246),(1111,87421711753364),(1112,3137879),(1115,130857454854359),(1116,309521886043754414385807376404),(1117,4612217496516040237085),(1118,309521885637935054162676383776),(1119,309521885637926044763861516320),(1120,108312969494662),(1121,12618009843965539008582),(1122,12986944727638820446288),(1124,1720442135448969310),(1125,210022760923254),(1127,1761487),(1130,102762273731957281459183645),(1132,102763306790159455443656724),(1133,106389641527148872540094481),(1134,127007820775464),(1135,87421711712403),(1137,3121493),(1138,940937193163656650380506791956),(1142,28413151358217949831938068),(1143,106389641527148872540037137),(1144,124523971592764575579807764),(1148,1711436584052219964),(1149,3481969),(1150,864776896871931929),(1151,117108659953811),(1152,981902380337037398),(1153,12544673229832528240722),(1154,309520677302483314083717840944),(1155,136905372475561),(1156,954868685393788981),(1160,2535581006341135292622127065735221),(1161,309521885453440587979123294228),(1164,16712015912),(1166,136355616866513),(1167,3137895),(1168,12886319262),(1169,1607853794636169276),(1170,10738671751),(1171,123709756727494),(1172,63145226128570631463989461968174620754),(1175,14056950466104225710150),(1177,99516540985477),(1178,1134993975838253151),(1179,15436800168),(1180,8486515700382865621145),(1181,136904768757953),(1182,37782510954696409776357408),(1183,1153060607928934560),(1186,123708011389076),(1188,37782510945687009619083295),(1192,703177750965524787600768081940),(1193,9445746396066401747101),(1195,87971467567237),(1196,4612077878328575647773),(1197,106389051217826615440695321),(1198,14020088513050473963580),(1199,17181909223),(1200,1080990368634101844),(1201,106390084249006641368006681),(1203,125731864331660682236395552),(1204,1711436585126035547),(1207,12886450334),(1209,15503966423),(1210,14020088513048594579485),(1211,8560316187477793636484),(1212,8855391997672062066729),(1213,99516138332307),(1214,4612077878328240087065),(1215,16644382822),(1217,240188780772721990180549165076),(1218,302091525540503080380815573024),(1219,16108085457),(1220,14020088513050138124341),(1221,16712081601),(1222,14056855885013754445856),(1223,1153045214564835488),(1224,1153045213557817503),(1225,136905372737705),(1226,1761375),(1227,2393564522011669832017055712542742),(1230,1116979029519540358),(1231,309514329740854972839673200669),(1232,10738671637),(1233,12953264273),(1234,720662262310903941),(1235,87421443252360),(1236,210014305050718),(1238,14130737445697665949797),(1239,136350784454680),(1240,1121527164670107745),(1242,210015110283351),(1243,227057540513879),(1244,9445818464103182475345),(1245,1044962121573073092),(1246,8560081978854747472005),(1247,11274821685),(1248,1085495068646211720),(1250,139104932995241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89412f852d0af9 0x164400d87d50eae 0x17bc36c42258eae 0x1ae432d87aa87a7) (w 0x1bd409883d28a7b 0x4c629e86b9050a 0x133c36c82510299 0x5360c687d50c9e)) (q (w 0xf4e1bb88290851 0x1ae41af814d0f55 0x2bc26f86d8829b 0x133e35c8221013a) (w 0x53226fc1630b59 0x6c09887d1099e 0x4c611287d50132 0x150421484c91371))) (q (q (w 0x19a429a83f90836 0x1fc4413862310ea 0xd7c05583770c02 0x155a0a6c7ab0782) (w 0x102406886150cee 0x14d414286f501b2 0x8642d884c90a5a 0x13fe1a784fe899f)) (q (w 0x8643ea84cf0299 0x6c09882250132 0x15c42f486d8829b 0x2640be801b06be) (w 0x5f609882250faa 0x1f5406c852d064d 0x5f6098817d0dea 0x1f440be82210f55)))) (q (q (q (w 0x6c09880ab029a 0x19e43d541318faa 0x4c43ab87d50736 0xe6c16a87aa829b) (w 0x4c41ce86b9029a 0x4c404c88248263 0x4c61d988ec8133 0x3420a6c2410eb1)) (q (w 0x27a0bec8db102e 0x175204fc2c50586 0x1f0436c869504ba 0x6e40a481810316) (w 0x89629886f5054a 0x1d5c16ac7d10036 0xc9e04c85630abe 0x1a7c0f6c0b703d9))) (q (q (w 0x15c60b784cf8b1a 0x154c19081f30c81 0x18540e08677027e 0x11fc3ee83030c2e) (w 0x1c541fc835f0b6e 0x7b20f9c52d02b6 0x1b6402f80f90182 0xc9c00d87ab0daa)) (q (w 0x185433b89a883db 0x133a190c52d0fba 0x1bd41c086d902fe 0xfe400d835f050a) (w 0x7b43ab83270f56 0xc9e1a084ec83db 0x11fe16082ab1039 0xc922bec51f0f6d))))) (q (q (q (q (w 0x1ae22bfc87d0fe2 0xfe43d541ed83da 0x9042c8c7570ac6 0x16b600d81ed0132) (w 0x7b22d8c2410ead 0x25fa2dbc01b0482 0x1d5c2b087d10642 0xc862d680990b6e)) (q (w 0x1d5c19080d90e59 0x1d5a0f6c1ed0b6e 0x102437a4321850a 0x144411d45ad8a62) (w 0x16b435c451190de 0xf8431f45ad8f56 0xf5431f45b787aa 0xf5649f84411322))) (q (q (w 0x6a220c3f90b59 0x140635c87ab0a02 0xb56155810105a9 0x1f74307882706f2) (w 0x1eaa2d6c35f0a5a 0x14042d645c5927e 0x16b63d584410d72 0x16b42eac5d90ead)) (q (w 0x1eac35c81ed0132 0xe240d185c28b5b 0x162c1c887f10a22 0xd7c1bc860b0c02) (w 0xb5429687770036 0x1b6434a825d0bfe 0x6040c580df01ba 0x14c415286f50292)))) (q (q (q (w 0x18fa16ac01b06be 0x1ae2288c991081e 0x16b43d5844105aa 0x2643d585d50a02) (w 0x7ca16ac6b903da 0x20f9c00104b6 0x1b640b786f5046e 0x140604e858d0daa)) (q (w 0x133c36c458d8036 0x1be2267c01b0daa 0x6e43e084470bd6 0x94c3b083bf0eee) (w 0x22437a800104b6 0x1634267814902de 0x6c1af86d50db2 0x133441183f6899f))) (q (q (w 0xefc1da86fb013e 0x192c3e043f786be 0x13f40dc852d0992 0xd043e882190936) (w 0x21f4311842b066a 0xf0c34a8601104e 0x1b640a4818911aa 0x1d5c1af85ef09ce)) (q (w 0x6c22082d5099e 0xb5635c81ed0132 0x1eac35c817907a9 0x110610385d087ab) (w 0x5e41ea85c50a21 0x15f21eac7ab0d72 0x1b6216ac09905aa 0x90416a44cf8daa)))))) (q (q (q (q (q (w 0x1d409f45118036 0x104021858105d2 0x16840e0809701e2 0x3441e683bd0c2e) (w 0x1ddc1af852d11da 0xc7436c801b0156 0x139c0a4818f0d2a 0x102416a80d903da)) (q (w 0x14443ab82850dea 0x10c15940758132 0x209c07883790082 0x185c30785a1012e) (w 0x14b447680d1079a 0x10606c80ab06be 0x38203ac0750f55 0x14b40be4097897a))) (q (q (w 0x1f4404b854a81a3 0x14b440880d10766 0x52413d81830d2a 0x23b2068c3f909ce) (w 0x36406886d90786 0x2ac1fc82850dea 0x14443ab807501a3 0x26400d81ed05aa)) (q (w 0x4fe02e81ce80eb 0x2620bec2410d59 0xc8a04cc0750a2e 0x21d446a401d803a) (w 0xace296857e83db 0xb5646184b1013d 0x24944ab85a90bf9 0xf3649281bc8647)))) (q (q (q (w 0x6fc2c6c24300e5 0x209c21f88708b53 0x152c31186210766 0x76c0f387150862) (w 0x1a5407081590682 0x224418d84a70fa2 0x14b41fc835f02fe 0x1b62218c2850dea)) (q (w 0x16b637a843f8702 0xfe41af82850862 0x145c35c829d04de 0x17160dd88688b87) (w 0x170c2e8c5230e7d 0x1c43d545d58a2e 0x1d439285d50bb3 0x175628b857d0a2e))) (q (q (w 0xab419b84d310ad 0x10a423486870aa6 0x209c310867706ea 0x17a630783910c2a) (w 0x154426984d10615 0x260a185c4690aa6 0xb9c00e44d382c6 0x2c40ca829505ca)) (q (w 0x1a1c185401d8a5a 0x180430387f10a8e 0x230c050801c832b 0xd7c2f483770062) (w 0x6cc0f7401d8a5a 0x1a5407a80690182 0x112c3ba84ab040a 0x230c09384d1066e))))) (q (q (q (q (w 0xc2c339889b0062 0xed4438862b0c8e 0x76c0ca801d077e 0xe0436c829701c2) (w 0x1eac1af82850dea 0x67422482290a5a 0x16b200ec0750e4a 0x15f2018c17f02ee)) (q (w 0xd7c0188293003a 0x1f442c886b9053a 0x17542b187ab0ac2 0x15f200ec8590a2e) (w 0x1c92093c5170b86 0x1f0423d81958372 0x49c2be85610fa2 0x1eaa00ec517003a))) (q (q (w 0x6342738127858e 0x1ae400e87ab0ac6 0xd044b3401d8a2e 0x21a20d9c3fb104e) (w 0x742e842e5809a 0x188c214401d8a2e 0x145c3e4801c85cf 0x10fc3e48430803b)) (q (w 0x1c9414e85d906be 0x1bd420487c900ea 0x17442be86b9050a 0xcde23b857c8617) (w 0x188c21580970ebd 0xfec1af88d5104e 0xa6c0a482850dea 0x86444886d90786)))) (q (q (q (w 0x1cfc44680e08853 0x1ae402f853d0852 0x10ae23a857c8853 0xcdc39284290fa2) (w 0x145c00e830b08e6 0x184c31e864a8617 0xeaa19bc52f0fba 0x19c4216853b026e)) (q (w 0xb5436283f705d2 0x37c06e86fd0b02 0xfcc14286f5066e 0x14bc3db8447033e) (w 0x1f2403a87250996 0xacc31586210c02 0xde206fc35f0fa2 0xb1400283770006))) (q (q (w 0x1bf436288c3071a 0xacc30087c90a5e 0x229434a400386be 0x37c22480030e3a) (w 0xd7c01882b30c42 0x158c3d586b9053a 0x10ac42c85610fa2 0xc2c2b085910fa2)) (q (w 0xe137801d0a2e 0x145c00180e50105 0x216428b87c1032a 0xc072811a800b) (w 0x1f4200ec5230a2e 0x1042a58475012e 0x102436c86950262 0x52418e818f01b2))))))) (q (q (q (q (q (q (w 0x34427387ab1026 0x1d43bb80030156 0x1c9442c85170f92 0x1d2001c517003a) (w 0x1f4400e87250856 0x145c3e480030ac2 0x145c3ab826f000a 0x1602a82e48007)) (q (w 0x1b3200ec23f0005 0x74392403182ba 0x93413f401d8e7e 0x1d626683728083) (w 0x12c200ec5170039 0xa8c1b140978a5a 0x37e1b2840281a3 0xa52059c29d0165))) (q (q (w 0x11d40eb411b8542 0x4de0c385d28263 0x15220c7c29f03e9 0xa8404f41958736) (w 0x67e295857e813f 0x22203ac4a100e9 0x14ac192408986ca 0x7d61cf84f683af)) (q (w 0x832068c0d10e11 0xe6c044420d82e2 0x7d606c81f48113 0x3da126c2410005) (w 0x9be43d89250b2a 0x93213fc5190f41 0x145c39f86b9073a 0x1eac2b884ce849b)))) (q (q (q (w 0x7428b80030e7e 0x741268531049a 0x230c157809e852b 0x19cc413889b06f2) (w 0x1f042f585530ce2 0x13840f980dd0372 0x96c04487c90eee 0x260c1df800104a6)) (q (w 0x226204835f02b6 0x3763e8847512fd 0x144439f87ab0112 0xa5437a87c90006) (w 0x402044c01d0a2e 0x3741af853908fe 0x74288824d0112 0x1bd4204852d0f92))) (q (q (w 0x15f40018517052a 0x46a044c5230a2e 0x49a06ec4d10996 0x46e28b80890736) (w 0x49e07e831105b5 0xe7435c82a50235 0xbba0f9c5170112 0x25fa080c101004e)) (q (w 0x4043e882070b8e 0x1b6434a875704ba 0x5240c0818b031a 0xe141ea86f503e6) (w 0x46c1cd87ab06d2 0x1cfc044839d0d72 0x1cfa080c4490a2e 0x158c3e88757044a))))) (q (q (q (q (w 0xe7435c81010abe 0x46c044839b0f56 0x148c28b857d0a2e 0x5940b586988113) (w 0xe741cd86ac8203 0x148c1cd801c8237 0x7616385170f56 0x1eac05585010d71)) (q (w 0x22439f801d0006 0x2a001c5230a2e 0x8cc35c41f38986 0x27400e80030156) (w 0x148c28b873f0112 0xc1ce89ae8007 0x22404e801d0a2e 0x7623083888007))) (q (q (w 0x2152044c05f0d6d 0x2fc43442258006 0x21e03c80868467 0xc6a05ac2290169) (w 0xe3c27d424d82ee 0x25e2658096852b 0xa861a3834f0015 0x782151c3670e09)) (q (w 0x15843ab4185830a 0x5b433e41e18ab2 0xf043d242b382ca 0xb9602a834285ab) (w 0x3ec05b80370bb9 0x1b4c2cc80f70c62 0x129424f898904ce 0x12944ae88a905aa)))) (q (q (q (w 0xb542b387c485ab 0x1ce43c389890ea2 0x146428e851b0f62 0x127c2a986710fce) (w 0x145c3e684a1094a 0x4e429942d5932a 0x209209cc7c905aa 0x9043a882d58ad2)) (q (w 0x147439c42ef858e 0x4e43e486b305de 0xa143a842ef8f2e 0xc2e0aa816b0de2) (w 0x229c339863b08d9 0x1eec295839507e2 0x128c25082c1059e 0xfc41d086e28623))) (q (q (w 0x146c1c987cd0f0e 0xc2c188849f0a2e 0x1acc17787a50f92 0x1b8a09cc7970272) (w 0x99c45e42ef895a 0x125c1f787468617 0xd3c1c780328623 0x15943e9403385d6)) (q (w 0x1dac3c7431d8f5a 0x1e2c4c989c50f02 0x177c32f828f040e 0x42192c25d02c2) (w 0x50c0a085fb0762 0x6e40d380330a9a 0x5c28c82a500be 0x126410783eb036e)))))) (q (q (q (q (q (w 0xce2cd8115138a 0x1dac0a0c5170f1d 0x81c14785e10fce 0x1b9c0b280330f16) (w 0x201c12e87810002 0x5d434488090e8e 0x6dc18c872f0d92 0x17c07d816f01f2)) (q (w 0x145c1ca879c8067 0x152a0a1c8550006 0x50a13cc4bd04f2 0xc3c64143881a) (w 0x145c29083198f3a 0x44a1a1c143066f 0x152a140c09b0502 0xe5c21a82a903e6))) (q (q (w 0x139c1a187f9072a 0x6dc07082910ac6 0x193c142828109ce 0x148c00483430ac6) (w 0x21541b485630c9e 0xa0628b879c83e7 0x263a0f9c1f3066d 0x7cc16342918822)) (q (w 0xc22d41f385ee 0x85404742f79202 0x132c4d6421586b2 0x16c341434383fa) (w 0xd8e19d84ae868f 0x1e0a1b3c25d0001 0x5fc30443738a32 0x1d1c0fb897901c2)))) (q (q (q (w 0x8fc23d8333110a 0x1e0c26483e5130e 0x147439785191362 0x1c5c29684e10912) (w 0x22ec36443338372 0x14b428e872f0666 0xe5a199c14107f2 0x86199877f0042)) (q (w 0x24ec3a3823f11b9 0x147439780210f02 0xcc48440218912 0x97c00083338dce) (w 0x1cbc24483ef0e8e 0x1e0428b878f0a3a 0x86010878b0c9a 0x21bcc5670951))) (q (q (w 0xf563a3838984be 0x24e21bcc17f06f1 0x5bc1e643eb9326 0x22ec37386c90066) (w 0xfe4188825f0002 0x5043c2872f0a5e 0x147401083eb0f02 0x1dfc01089368623)) (q (w 0xf5437343118622 0xc4424c803307de 0x1cbc0a083eb0f02 0x1cba019c0210a3a) (w 0xc460a0851d0712 0xffc3b587f31191 0x218428b878f0a6a 0x1e1428e872f0622))))) (q (q (q (q (w 0x17c019878b0042 0x153c3f883248623 0x1cbc295853512c2 0xcc01087850a3a) (w 0x62c3c786c90d12 0x1e0443b85170302 0xc4602f80fb0622 0xfc420483950efd)) (q (w 0x11e41a18372864b 0x1e14295878b0e2e 0x8418883250066 0xa1437340218282) (w 0x8419940338042 0x8628e872f0066 0x1f2019c2410d51 0xb8a03ec2eb061e))) (q (q (w 0x15c0e784f30056 0x1ec19781468057 0x11dc1a1407b8732 0x51e1db89688283) (w 0xb1a187c5090cad 0xeec2a2431185aa 0xcbe1548396864b 0x181a199c3e508e1)) (q (w 0xc3e1bb88b9061e 0x18b41a0820509dd 0x16ac0bf80fd00b6 0x27405580af0ece) (w 0x198c3b28649061e 0x12b423d819d047e 0x181428c83c10bf2 0x17ec17b835f0736)))) (q (q (q (w 0x1c404a832f1202 0x146c17c82ed05e6 0x1741ae409590d2 0x17f217bc2d905be) (w 0xb5430d832f8482 0x127416f82f700be 0x138404a85f50c7e 0xbcc17c82a9054e)) (q (w 0x1474434409585da 0x25604a82ed8c4e 0xbce05c80c70c31 0x22aa024c049010d) (w 0x244a043c4890596 0x162411d850d0a26 0x78c0f581968597 0x78e20b8394832f))) (q (q (w 0x2572141c1a70505 0xf6400542f78a1a 0x10341ca42f987ce 0x199c17b823a86bb) (w 0xa3431a85470b16 0x12c16342f7895a 0x12fc27f43b781f6 0xf561fc893c879b)) (q (w 0xf6625c82c90015 0xccc1758329010d 0x1fcc0c9408785e2 0xa6c128854305e3) (w 0x14d425682fd03ee 0xca60ea80d48537 0x11aa199c0b70be5 0x75c1f883990582)))))))) (q (q (q (q (q (q (q (w 0x1384224808683af 0x87c28d82cf0912 0xf961e0872e8733 0x1fc445480930e69) (w 0x24e31186210fce 0xfae1fc89950e61 0x2543fd80bb07c9 0xd1c0268341040a)) (q (w 0x5dc404863101ee 0xd0a1f2c47b095a 0xffc41687370a56 0x11ec40683e50dbe) (w 0x146439a898b0e7a 0xf043fe86828687 0x146c152872f0312 0xd0c39b870f08ea))) (q (q (w 0x146439a84ad105a 0xd0e4c5873d101a 0xf241a08093085d 0x5fc0c486c10d06) (w 0x24e40685350292 0xf041cd835f09a5 0x2ec05b872f0d82 0xd1c026809d012a)) (q (w 0xd1e07d863101ee 0xf961fc839b11d9 0xfe42968093068d 0x262c39e83430e62) (w 0x11d44514093901a 0xd1e19f873e8687 0xd7c1f280ed132d 0x14b440683470782)))) (q (q (q (w 0x1ccc04986a1073e 0x260a1f9c73f0622 0x3a419f83c106be 0x20341cf83f301d6) (w 0xc4439980930d42 0x12244dd40eb8e7e 0x7f41be87370556 0x199419a87f11062)) (q (w 0x22a407687eb11e2 0x1cd429a82ef095a 0xe8440683c10a32 0x3b44c5873c81db) (w 0x3ac398851b0e5e 0xc4439980930d42 0xc4439983eb0e7e 0x21f423340938e7e))) (q (q (w 0x3b613b84a681d7 0x1ca2059c0350165 0x228213bc093048a 0xffc2a9437d8682) (w 0xe4c160846487d7 0xbac16b43f38a1e 0xf041af81f485af 0xfde42684e883eb)) (q (w 0xc2a201c3ff12b5 0x352185c5350792 0x119a20bc9a9123e 0x14ac265847503aa) (w 0x34c43f41d5888e 0x1261a880488853 0x1baa1a8c0950c19 0x196a0abc68d02ae))))) (q (q (q (q (w 0xc4c03e442b8ad6 0xae24d802a80fb 0x211a189c50507e5 0x7441743f3817e) (w 0x10c60058350803b 0xe3221ac3c90fed 0x206433980e71136 0xfe429684cb1192)) (q (w 0x1ac024443f873e 0x16c06580fc8093 0x32e10b813e80d7 0x209207ec5db05d1) (w 0xc7209fc475063a 0x15dc3e18533082e 0xe5c1ca82c107e2 0x127428c87b90846))) (q (q (w 0x108c09f431d8e4e 0x105e2a682d2827f 0x107c1718429004e 0x17c43f843b0302) (w 0xe7429986bb054a 0x1f3422f813f0132 0x1e3c28c87b91002 0x1e7c393849d0a36)) (q (w 0x1c439385bd063a 0xc7624889c0827f 0xec21efc3df019d 0x26f2085c10b07ae) (w 0x11d41e343b180ae 0x11cc1f785bd0fa6 0xfbe09f87d4878f 0x2352214c1ad039d)))) (q (q (q (w 0x1bdc34b83c30366 0x5fc0bb81890db6 0x1eb41cd835f0292 0x213c3ea41b387de) (w 0x116e39382430877 0x118630280b70c05 0x1b6c4d280690076 0x38437b82110702)) (q (w 0xfe41cd835f050a 0x118201dc3ef0f5a 0x137c36d42118c62 0x1a5c1a089250422) (w 0xfbc3d687d30076 0x116c35d843b0366 0x1f544c587590fa6 0x90c35d403b8eb2))) (q (q (w 0xec11f843a8367 0xe6c04c403b8e4e 0xfbc3d6803b0f9a 0xec1e387d48423) (w 0x209427083ef0ae6 0x8463ea803b0422 0x27405b81950db5 0x18121c0c3ef0f5a)) (q (w 0x65436d80c1036e 0x1eb407c809d0702 0x1d6401d86bb07de 0x8443e9805f1316) (w 0x65635d803b0faa 0xe6c3e683c70131 0x1f5401d83ef0f5a 0x1f544278195029a)))))) (q (q (q (q (q (w 0x5362b988248077 0x44a0cac2cf0629 0xb341704113875e 0x49e24781268423) (w 0xac2166c5790cc1 0x170442b85ed063e 0xf041a342b18602 0x1cdc23a821e8603)) (q (w 0x1c4387801b0372 0xc5639c851b0e5e 0xd1e38782770d41 0xb1c18a89930e79) (w 0x14640ea8734862b 0x1cf41cc8737101a 0xc5618a8731098a 0x9b215cc0570571))) (q (q (w 0x1b021c0c15b07fe 0x59435086df0d7e 0x24c394816b02b6 0x20321ccc3150e66) (w 0xc0618a87330602 0x1cdc1f8852b04d9 0xc54399882d072a 0xe6440685350602)) (q (w 0xa401585728733 0x1cbc1d086a110fe 0x24c1cc88250a36 0xc54399880d0a7e) (w 0x16fc1b082268053 0x21ac25a84d70bd6 0x18ec40a85410ede 0x154433886730fce)))) (q (q (q (w 0xb041f885350a56 0x111c0488397072a 0x6e443187370c4e 0x146428d87350e5e) (w 0x1ca4406872b0e72 0xa601483010126 0xc5c096402b868e 0x189c08480b7025e)) (q (w 0x94432a816f12ae 0x2460498729101a 0xb44048892f1139 0xc04295844708ee) (w 0xe5c16080290e1e 0xc5416b802b101a 0x202c25a85ea8057 0x18ec40a876f0a82))) (q (q (w 0x1f6c33886730fce 0x11dc01583d90746 0x1cac16787370a56 0x1c3c18080930e52) (w 0xe5c16083f10052 0xe5410f880d0a6a 0x113c1fc86e28053 0x5ac40685190e6a)) (q (w 0x1ccc1cf80930e52 0x146c397801b062a 0x9dc38780290e62 0x20a41e8401b8e72) (w 0xf041af83f906ea 0x5ac406851b0e5e 0x1ccc1cf80930e52 0x6c0148731062a))))) (q (q (q (q (w 0x1f7415780b28037 0x209c44d837506ee 0xf041cd835f0b26 0x26d439786710ce6) (w 0xfe4296801b0a36 0xa439883150e66 0x1cc200dc21f101a 0x98c0b2802907aa)) (q (w 0x6c1e480930e52 0x6e18a8733101a 0x1cc400d839b067d 0x6e18a87330052) (w 0x1cfa014c0690115 0x15c214401b8036 0x22e135801a8057 0x220a048c3c30f1d))) (q (q (w 0xa143a640938abe 0x6c05b86af0482 0x2ce084809b017a 0x22e441384e305cd) (w 0x22fa084c3c106ee 0x209c13388d50a16 0x4b61e084330c46 0x1efa097c98b0de5)) (q (w 0x10d4295879b105a 0x147400d82671176 0x1ea409786d707fe 0x1f4c0c6817702fe) (w 0x1ea210fc98b0a2e 0x20b449d879b086a 0x4bc13381bd0912 0xd4405b82850dae)))) (q (q (q (w 0x1f4c07b82a50c62 0x87c492898b0a2e 0x87e28e801a825f 0xec3c7412f825e) (w 0x163435b42278f3e 0xf041bb426b904a 0xabe1ff85a284ef 0x1e2c1e080ab0ec1)) (q (w 0x5542d142d18a36 0x15743e982af05a2 0xe8428d878a855f 0xc443d4826b055e) (w 0x9ae10f812f0d6e 0x9aa157c9070b19 0x14b4363426b9316 0x42a168c3c107f2))) (q (q (w 0xf6c423410b881e 0x15d4492835085cf 0x2e443f43019266 0xc5e13587d0862b) (w 0xac15c83b108dd 0xb1c10c849b0b66 0xf32015c3550ad6 0xd741ec42b98426)) (q (w 0x121414a433f872e 0x38410983cd097e 0x84e17583550ad6 0xa5646a88e30ed5) (w 0x6a1a3c0db10ad 0x1894201435d8a52 0xf041e486c88733 0xf1e3f8841a8763))))))) (q (q (q (q (q (q (w 0x6a1e6c8d90c02 0x8435443d98482 0xe7c05588d887df 0x10a609f87ac881f) (w 0x10b2219c0030f21 0x39c45c442d8aaa 0x39e1e085350dc6 0x1b0a21ac1b9058d)) (q (w 0x26fc3aa443b847e 0x6e428e801b062e 0x1224167808688b7 0x119628c851b08c3) (w 0x106c3ee803501b9 0xe6c1fc852d09b6 0x183c33880a10162 0xd61e08663061e))) (q (q (w 0x2ac3008109078d 0xfe41af839b081e 0xb0404340dd8a6a 0x1e0c00187b90b26) (w 0x21e28d84890f26 0x12b41af839b0069 0xd42c683ee806b 0x89a01ac19d08f6)) (q (w 0x21c28d80350a2e 0x14640dc845b08ca 0x140c46589b0806b 0x19c4332862f08aa) (w 0x14d41e08663106e 0x1dfc28b8227095a 0x11ec28d8489006a 0x116c2328087033a)))) (q (q (q (w 0x87c0dc80730a32 0x21e28d8780806b 0x19bc36685950c05 0x1e44375852d0812) (w 0xda40dd8461050a 0x6c38d823f0e96 0x163435641098a3a 0x42628e801b0212)) (q (w 0x424187c5170f59 0x10d428c81b9010e 0x16c4d34035806a 0x4744c5874a8213) (w 0x6e438d411d806a 0xc7208ec21f023a 0x131401a431d86aa 0xf943a4411d823a))) (q (q (w 0xf1e1e082410156 0x90405583cd0e91 0x173c07343cd8742 0xd7c1e383cd07a6) (w 0xfe41c283c10156 0x13241e6801a81cf 0x47424189b10a3a 0x1d1c41685590eb2)) (q (w 0x146c01a895f0ace 0x209c48182d8878f 0x106c2c986710582 0x1324278839b06be) (w 0x120c41689b10e92 0x1a8c28d80210782 0x15643ac811d078e 0xd601a895f0ace))))) (q (q (q (q (w 0x6c01a81b9137d 0xe6c13b40358a3a 0x476001803b06be 0x12b43f187e70879) (w 0xd1e259834685b3 0x1e021e3c893106d 0x2cc1a843d38866 0xe0629a83808167)) (q (w 0x1b2a1eac39f07a9 0x10c21f2c74904c6 0x179c1eb840f801e 0x4420743d787c6) (w 0x25d43ff43e3869a 0x147428d801b04ce 0x904358440f8a6a 0x20aa219c05f0863))) (q (q (w 0xcac16982411042 0x6c21982e1007a 0x209428e84370872 0x197c3f881fd0e9e) (w 0xb5424e81bf081e 0xd41f8813f0a32 0x6c337878a807b 0x1efc295851d0a36)) (q (w 0x4fc1f88035007a 0x7f43f987e0807b 0x1b3c28e865505a7 0xf436b86c30da2) (w 0xb541f880350a32 0x22408c403d827e 0x14741ec40898d6e 0x9ac3aa80890233)))) (q (q (q (w 0xb4c357403d807a 0x10e415286b10a32 0xfc401a8119104a 0x87a044c03d027e) (w 0x22609f808904be 0x18ec195c4750c95 0x7f428c86730e9a 0x1d3c29584cb07b3)) (q (w 0xfc401a808905aa 0x1d201ec03d027e 0x1d627584ef0606 0xf626285170079) (w 0xb7c19a82ab0fc9 0x16d2044c05f0e46 0x146400d86af04be 0x4fc01a86b10a3a))) (q (q (w 0xb04044440f8a2e 0x111c25684750652 0x16943c940898996 0x1e0c29886ed072a) (w 0x1274044851900be 0x1a42044c03d027e 0xa940a4818b0c8a 0xf3c44e866b0bca)) (q (w 0x87c12f86b50da2 0x4fc20780890f0a 0x22601a851b0a2e 0xf3c13382f10a89) (w 0xd43a786c30653 0x201416a87470a6a 0x1ad4211849d0a66 0x224351851b043e)))))) (q (q (q (q (q (w 0x264c3aa408985aa 0x25641ca879a881f 0x6040bc86d70de6 0x4fc4c9851b0f16) (w 0x10ce01e82a50a2e 0x103c21989930d6d 0x2442044c2d50112 0x262207c44708ea)) (q (w 0x8d44ae4433873a 0x18e43f187e7051a 0x6c1c982c101aa 0x11d421987490a3a) (w 0xd43a78535095a 0x264c16a87550ea2 0x1d1c32c8517027e 0xb54044851b0232))) (q (q (w 0x1fc400e403d807a 0x24a200ec52b0722 0x14d400e865f0c02 0xfe41cd809906be) (w 0x1d4401a874f0e92 0x514046401d8782 0x1741ac821b072a 0x5a40aa86850dc2)) (q (w 0xd8442b408d8292 0x135426b84b704ae 0x1fb41e288bd1306 0x1d44055808d0e26) (w 0x14d43a7852b0e86 0x9b2046c7470782 0x1a8c15281198292 0xd43a7852b011a)))) (q (q (q (w 0x147400d83c10a6a 0x1d2c0a68747003a 0xf43ac85190e9a 0x3ae075865e811b) (w 0x14ac26584751152 0x720a2c535088e 0x23401e874b132a 0x1d1c28c874d0eb2)) (q (w 0x22ec2cb86c2811b 0x1d3c295886310fe 0x7400d8995006a 0x1d2c3a3874d0a3a) (w 0x1d6404683a10d46 0x14643a3803d0e96 0xa14377401d8a2e 0x18942018145006a))) (q (q (w 0x14d41e088a90cd2 0x114a046c3a104d6 0x111c23a8285126a 0x9ac01a808d0f86) (w 0x2224158408d8aba 0x13ac274801f0896 0xa3425980db01aa 0x1f9c31d88fb0686)) (q (w 0x19c433986750fc6 0x11d429a84ad0326 0x1e94402852b0996 0xd404687a30ec6) (w 0x74412826b007a 0xfdc233408d843e 0x14ac0fe8145084a 0x5362568475088e))))) (q (q (q (q (w 0x13ac2258889068d 0x23ec0a380d506c6 0x19cc33a87e70c76 0x147400d814d0ce2) (w 0xf43c087870eb6 0xd43c284750a56 0x51e3c784ad0a6a 0x9ac01a808d12c2)) (q (w 0x74412855d1316 0xd7c21f8220811b 0x5a629a83c10742 0x7f41ff82850dd9) (w 0x15743dc80350f5e 0x9ac412803d0f42 0x32c14180b284db 0x1b3c376868f10c6))) (q (q (w 0x18943b584030b4e 0x9b433886770fce 0x5a43c9851d0036 0x1ee43d783a10782) (w 0xd404687a10f06 0x12741358519007a 0x74412855d1316 0x1dac42f86ce811b)) (q (w 0xffc0fe86710fce 0x1474404801b0dda 0x1abc3dc87af00be 0x2ce412855d006a) (w 0x2094065c2991041 0x536265814c82d3 0x5343ca426d8d62 0x1fc401a826d02d2)))) (q (q (q (w 0x9ac25685410cbe 0x139404c41698a6a 0xe6c20d88c5114e 0x18940b4852d07f2) (w 0x150432f86690fe2 0x9ac29a84ad0782 0x89c06586ba8133 0x9ac28c80b30132)) (q (w 0x23400e88250aba 0x5c0fb82fc8133 0xa340e5862a802f 0x11d425680170336) (w 0x1e84356852b0996 0x5e01a87a3100a 0x2644b081470f05 0x20942ae808d002e))) (q (q (w 0x146400e826b1316 0xdd200bc03d006a 0x761af839b0782 0x7f2046c2750035) (w 0x11d43be40998b06 0x5343f988368167 0x51e28588188197 0x10620a6c3e707e5)) (q (w 0xd4c04941698592 0x30e061801a8127 0x1daa0cdc52b0701 0x9e20e5c1fd0fe6) (w 0x19ac472426d8ac2 0x16bc09042758c16 0x6a13cc3cf04ea 0x6bc00d41a5834a))))))))) (q (q (q (q (q (q (q (q (w 0x8f611e801a835f 0x6a066c0cd0035 0x2e400d40bd817a 0x31e063801a8173) (w 0x6a141c5270035 0x9c400d41ab8356 0x6d611481b484e3 0x6a14cc6a70035)) (q (w 0x131c00d417b82f6 0xac64bd801a854b 0x6a16ac32d0035 0x8a4069432d8aea) (w 0x26114800881a7 0x6a139c2730035 0x8a4020427d84fa 0x1ae035801a8083))) (q (q (w 0x6a114c3010035 0xc5400d42f385e6 0x6e349801a8603 0xc563c680350f09) (w 0x3dc07d804d05e5 0x212409382e085e7 0x49e0c683550ad6 0xb1a069c0d301ed)) (q (w 0xd141f143538856 0x215c15682d886c7 0x12b43f3831f08fa 0xc7e0c386d885b3) (w 0xee44a982390889 0x14943c642398522 0x1f842a287b7079e 0x26343b542918a6a)))) (q (q (q (w 0x33c11943758792 0xb4c10983168467 0x149413387b70f82 0xe541f8835d0a36) (w 0x14843ea8397059e 0x146c0a686d90a36 0x21a41ef86d8829b 0xd8a109c51b10c6)) (q (w 0x1f521c0c023124e 0x3521dcc1f30a36 0x1f0416082910c6e 0xac18b4291859e) (w 0x14943db81f30522 0xee4109835d04ce 0xae28d886310d2 0xac01183550701))) (q (q (w 0x8e28d886310d2 0x8e011814d067d 0x2ec015c5b10d71 0xd7419f82e70a36) (w 0x41c015414d8046 0x218c28d835d10d2 0x8c2011c14d0046 0xf6c19f402b8a6a)) (q (w 0xc5c3aa40238046 0xee001803a829b 0x9ca109c26712e9 0x15843ea4231831a) (w 0xb1c07280888523 0x161414742e78f3a 0x83c03e82be862f 0xe24374859b004e))))) (q (q (q (q (w 0xf04155840f0f36 0x6dc3bf879f09ea 0x17c3c9821f066e 0x1e5428c849d0a36) (w 0x1d241738791006a 0x262c3cd407d8f3a 0x1e6c1bc86ca857f 0x225c295806f1176)) (q (w 0xb9c3c880350f2a 0x1e7c03e8285043e 0x1e7428c8793066e 0xcde1e080ca80fb) (w 0xafa1c0c2810f3d 0x1b2c34583750682 0x26fc3a4817f0312 0xe040a4807d0f3a))) (q (q (w 0xb9c3c88135112e 0xc5a1dcc79d043e 0x5d434582010292 0x1d241f2807d0e32) (w 0x5bc36583c902ee 0xee437482e70f22 0x1f44df43178702 0x1f418b82f280fb)) (q (w 0xbce44c879c80fb 0x1e4a18bc5170f3d 0x1e7c19b83818a32 0xbcc01a87950502) (w 0xafc3ce82e70f22 0x1f63ce807d0e92 0xa061fc84cb0e21 0x11a215fc52b073e)))) (q (q (q (w 0x256401d42e787fe 0x142c44a831285e7 0x95416c43138996 0x19c40fc81ff04ab) (w 0xb661f084ba83ff 0x3521dcc40d0c7d 0x11c43443db8d3a 0x80c042807300a2)) (q (w 0x1fcc0e1404783ee 0x6e405a40518fc2 0x2d629b8324810b 0x2461d880910db5) (w 0x70e17582f507d1 0x260a175c98b0e91 0x31c07c4147828e 0xa8615082da864b))) (q (q (w 0xc920e7c1cf00e5 0xe1c163405580aa 0x63419683510ad6 0xb6c196861e85b7) (w 0x5dc383432580aa 0xb6c30f82b1064a 0x1f4431807d00aa 0xc960c683b685b7)) (q (w 0xa0c0d5885b12ed 0xc0402f849b10f2 0x5fc15282d48603 0x15b404880c3011a) (w 0xdf2046c3b30846 0x1a541ff88370fd2 0x1edc329808d0db2 0x53400d81890dea)))))) (q (q (q (q (q (w 0x17c404828310b2 0xd74145821f0452 0xd7403e830105b6 0x249419688688037) (w 0x8a614187b6811b 0x8f4152c0b900ed 0xa9403e42d580fa 0xe52152c0f900aa)) (q (w 0x442089c8670226 0x21a4158811302ee 0xa94046804d02fe 0x15416a81b103a6) (w 0x6c114844900fa 0xea00dc21f0116 0xf0408c401d803a 0xfe429a852d0736))) (q (q (w 0x27408e885080ab 0x1544338882701ea 0x5dc2b087d50a6a 0x2360bd801b07f2) (w 0x2342b6806b0631 0xe140bb842302f6 0xbba035c01b0a5a 0x1edc1fc81510736)) (q (w 0x1f4437a86d90f1a 0x87c1ae82830f56 0x251430186530036 0x1543c6408d850a) (w 0xf0436340558f56 0x56407a86948223 0x1543c688970222 0xe141ae87ab0dea)))) (q (q (q (w 0x262c142801b0a5a 0xe6c3c64055811a 0x15400d835d0f56 0x8c4329808d1316) (w 0x14943db4055811a 0x87c13987d0811b 0xc9404a4111831a 0x15406380b90222)) (q (w 0x1eac1cd82208223 0x27410f88510076 0x44e088801b00aa 0x54434a806b0de9) (w 0x2144329807f02c6 0x27400d87ab0db2 0x44c09780550186 0x12c039401b8222))) (q (q (w 0x1b4414d86ce8097 0x2494199835080ab 0x1464097805512ae 0x9fa02ac0351316) (w 0x1b341bc87a90536 0xd426e80550f46 0xe6c4d0822080ab 0x1fe02a812f00d7)) (q (w 0x1b44088c52f0501 0x4bc03f814902fe 0xd402a839b0782 0x1b5c1cd811080ab) (w 0x5fc26e86d10122 0x1fe29f83690292 0x15a4366806b0dad 0xd402a856700fe))))) (q (q (q (q (w 0x159c03f806a8223 0x1ae097803500aa 0x10243d0814100e5 0x14bc1378519002e) (w 0x44403587a30f52 0xa2c02a85690ace 0xca202ac369006a 0x1ae02a801b0a6a)) (q (w 0xd403583110f45 0xe6c14a406b825e 0xd7c00d805500d6 0x1ae29a821280ab) (w 0x24da03fc82100f9 0xda401a828b002e 0x24da00bc05500fa 0xec03f4055920e))) (q (q (w 0x1fc44d4407f802e 0x24d434b837d0c42 0x5dc0c486db0122 0x1f0c1b4807f02fe) (w 0x5c28b8429006a 0x1fc02a87d280ff 0x5c01d807d0a2e 0x146c3c74017806a)) (q (w 0x5c01040558a2e 0x22416340178a36 0x1de17d807680ff 0x5c0bf89251339) (w 0x63c0ce82468113 0xba411d837b0bae 0x18408285070fbe 0x1fc4418888f023e)))) (q (q (q (w 0xcf419c858b0b5e 0xdd4335865f0cca 0x22436c876b04ce 0xf044d1869502b2) (w 0x1f2414580e5053a 0x6c04e83ff002e 0x22601a879480c3 0x27630f81650025)) (q (w 0x4460b2815b0d79 0xc608080310d59 0x2e4009814f0dc9 0x52407b4013818e) (w 0x40449280128203 0x52449240138292 0x31c05c82ec8203 0x4e00981010916))) (q (q (w 0x52400980c301ed 0x40633f81568027 0xacc34681610d99 0x3cc027802504fa) (w 0x960098149018e 0x272027c0130c39 0x2e408882b3008a 0x11601280130186)) (q (w 0x13c10f81650db1 0xdc46f862c813b 0x3cc04e80f50202 0x524027816d008a) (w 0x1a32009c0250026 0x1ab2012c67b02d6 0x1ae2022c16702da 0x18740b5804f843e))))))) (q (q (q (q (q (q (w 0xf4163409d8026 0x59c10f8694807b 0x13a079c013009e 0xa42cd404f8026) (w 0x21a2014c35b00f2 0x3d62cd81af0532 0x221432940298052 0x1edc023807308ee)) (q (w 0x166c1418069041a 0x1e43e0852b0996 0x1f4407a800d0376 0x54c10f86f50052) (w 0x52404e80f3009e 0x1b640ae86b8801b 0x4c0068031007a 0x4e2af82d8801b))) (q (q (w 0xd8a014c49b00e5 0x114012403186aa 0xf62c9803a804b 0xea022c1710091) (w 0xf4401d404792fa 0x13e29581408093 0xea03cc18301d9 0x37401d409d83ea)) (q (w 0x3b614f82cc81bb 0x39a079c2d10075 0xe6c0f640e78742 0x14d4109866906be) (w 0x126403940f58076 0x46610580728227 0x1ca08ec20f00e5 0x694039412f834e)))) (q (q (q (w 0x54e10b80728283 0x1ca0abc21900e5 0x121c039415d892a 0x59e246807282c7) (w 0x1ca0b5c21b00e5 0x174039405980b2 0x17e02f807280bb 0x1ca029c05300e5)) (q (w 0x6e403941718356 0x5ee0d4807282ef 0x1ca0c4c1ad00e5 0x71c039405780ae) (w 0x1ce0db8072831f 0xaa0cec1bf0379 0x17416e402b8a56 0xa416f41a58052))) (q (q (w 0xa9c1a882a900be 0x6a60898420834f 0x69c00b823f0bf9 0x69e434821f10d2) (w 0x186c04a826b065d 0x14ca04ac869034e 0x25410f41ab8226 0x2944a841ad90d2)) (q (w 0x145c3ac41b18db2 0x5c3a741b784d6 0x7620dcc0350d62 0x1cc4ce41bb823a) (w 0xba0dec05f01f2 0xb82017c189057a 0xee20c4c05f0052 0x14c0e641bf8822))))) (q (q (q (q (w 0x23c03480e0838f 0x6b2047c15300d3 0x6b20e6c0fb0096 0x3dc3188925016e) (w 0x6b20f6c17f03a7 0x12c03b41f5817e 0x16602c80fa8417 0xe0a106c0bb0359)) (q (w 0x33a0fac86303ea 0x43404d420f85f2 0x84e0dd84f8821b 0x85e07c88630b29) (w 0x2ca10cc83b0339 0x111c3f185cb06da 0x132c31c84668437 0x8ac17b42298a56))) (q (q (w 0x86c1144231845a 0x14d422384750462 0x14cc28c88050f42 0x9ac05582431232) (w 0xd43d1852b0e96 0x21c3d5821f0f56 0xc4c32840878f56 0x86e295887d0fe2)) (q (w 0x132c43e87f103ad 0x1c01b807683af 0x82e003820a806f 0x21c35680170f55) (w 0x227c0e740878e96 0x92411181bb0a2a 0x25dc01682de848f 0xb60e7886b0582)))) (q (q (q (w 0x7dc0b58101051d 0x18ec1378135005a 0x91c2f5854f0ce6 0xdc41b580b50d9a) (w 0x44c28d8781079e 0x111c25682610f52 0x1e8c29587630892 0x97c11f87ab006a)) (q (w 0x14d40438989061a 0x8b425b8458816b 0xdac12386510bd6 0xe941e5837106de) (w 0x1fc431788390aa2 0x1d8c05a865f0cca 0x1e0429a84470a56 0x16d43d481130a36))) (q (q (w 0xd43d185190f42 0x1eac043823f04be 0x166c2dc85e2816b 0x19443758223045e) (w 0x1e441af84090802 0x20e42a883f1072a 0x111c29587630fe2 0x1e8428d87810a6a)) (q (w 0x97c01a87a30a32 0x2d444e4101810e 0x1eac08085df0cbe 0x1eac187808704be) (w 0x31c0b8823c816b 0x2d605a861c8203 0x187209ac5730a65 0x5ae35680870482)))))) (q (q (q (q (q (w 0x91404340b5816a 0xd4026819c810f 0x1eac04386ad016a 0x13402f816a809b) (w 0x9c27a404d816a 0x17c01a8385000e 0x105c4bb40079232 0xd428c80730a36)) (q (w 0xe14003891900be 0x1d2c11f821e800f 0x9e3d58007002e 0x153a043c4d71071) (w 0x2d629a852b0bd6 0x248c25b81a108a9 0x6b20b5c265096e 0x2e005800f0022))) (q (q (w 0x1d1a007c4110695 0x71c0e6401183e6 0x2520e6c18d027a 0x73a029c04b00a6) (w 0x1e420f3c1e703d6 0x1b40f741eb804e 0x7de0f986ba80db 0x1f5a111c207064d)) (q (w 0x574017422d8302 0x1f9c47c8276805f 0x49a117c3c1104e 0xa402f818d063a) (w 0x7ae0f586ac824f 0x1da0cac3590329 0x69a03bc05f05ca 0x54437040c98192)))) (q (q (q (w 0x73a088c1110d86 0x17ac2a941a782f6 0x145c0de86b8848f 0x5bc07d42498482) (w 0x1f0423a808c82df 0x1b641e1885284c3 0x6b2124c5170492 0x1bd4067886311fe)) (q (w 0xf2436c83b30712 0x9243ea83c10f1a 0x4d648c813484df 0x9bc12484230516) (w 0x1aa402f816e84e7 0x146c04886e70482 0x9bc12483c10712 0x12fc240821284ef))) (q (q (w 0x2c143859b069e 0xd41cb88cf03c6 0xb0423642138226 0x18ec01684f30312) (w 0x94c2f583eb0ce6 0x14ac37b800104b6 0x5bc1da83bf088e 0x17c048878f0f72)) (q (w 0x1aec28d85190a66 0x9dc3bd87c30482 0x9bc01a82730226 0x5f4016c23f0492) (w 0x8fc02f82168123 0x1aba048c02d0122 0x15bc28c82410b6a 0x6a401a843104be))))) (q (q (q (q (w 0x10a4048823f045a 0xca048c02d0a2e 0x145c21440338a36 0x14640ea86ce82df) (w 0xf3c36881a90dae 0xcc0be823f02de 0xce0488035005a 0x5ba010c51b0041)) (q (w 0x8403f86cd079e 0xb4048803301ca 0x74a019c4570043 0xcc01687ab0302) (w 0x248402040918042 0x50c007800a8083 0x4a007c55f0126 0x3c20981bf0082))) (q (q (w 0x62c02c400f8516 0x1060bb87c08027 0x1c400986950882 0x53c1f887d104ba) (w 0x1661ca84130dea 0x24436c83b3001e 0xb401087ab0066 0xb401187aa8067)) (q (w 0xcc3ea83cf0f1a 0x8601080910db2 0xb61e780230f19 0x1aa2019c5a90d59) (w 0x8428d8747055e 0x1d2c1e087588123 0x50e2b381aa8127 0x50c0d983c10065)))) (q (q (q (w 0x8428b80910126 0x24604987468067 0x1e2a0a1c0210a36 0x1b9a0a7c7d30782) (w 0x5f61ff89350782 0x6263e183c10f09 0x62428c806f0f71 0xcac3c141ab806a)) (q (w 0x7f4339863b0a32 0x132c29581ab0782 0x53e0a780350312 0x53e0a7828502f9) (w 0x18ec28c832b0f41 0x132c29581fd0ce6 0x5f63d480350f46 0xd1c06d883f00e9))) (q (q (w 0x18f43f386470cea 0x354205822910fa 0xe4c14282c10dd6 0x111c23a84ad02d6) (w 0x5f41f885190f42 0x1e8c29587630f4a 0xf2c1dd8535006a 0x53c3c084290f52)) (q (w 0xcc28b81430a36 0x1d648c85328067 0x1cb206ac3ff033d 0x60c04740db87fe) (w 0xcd41a086950d4a 0x35623a80d4811f 0x1f0404784cb1035 0x1bd40aa87d102ee)))))))) (q (q (q (q (q (q (w 0x23e32e80db050a 0x1e341e186d90d72 0xcc3ab87ab0a42 0x50e01980830042) (w 0xecc0a1826d01c1 0x50e01080330eae 0xad4467810f0c7d 0x218c0fa80950466)) (q (w 0xf2436c83b3019e 0x1eac3ea83c10f1a 0x1302019c0330286 0x3841498297031e) (w 0x1b6204ac2b705c6 0x1d5c0f987d5005a 0x252016c0330042 0x61c11c815d069a))) (q (q (w 0xe540df80210eae 0x19c43f1828c812b 0x1f0416988c9046a 0x2543db84ad02ee) (w 0x14d4016839507e2 0x843ab81f30faa 0xb604187d10066 0x1e3422283cf063d)) (q (w 0x1f541d9802306aa 0x1d5c016856b03e6 0x382016c0330042 0x1d204ac4930232) (w 0xcc01680cf8ad2 0x466211816e821f 0xf620a1c033005a 0x132c0a1839507e2)))) (q (q (q (w 0x43c3a787550a56 0x43e01680350042 0x25844bc852b1209 0x43a0a1c3150f16) (w 0xb4262803300e2 0x7b436c402d8066 0x1f52087c3c30067 0x1d5c3d5810f10aa)) (q (w 0x18fa087c02d0042 0x53e4678395075e 0xca07bc0f70059 0x1eac08780338792) (w 0x43e0108757005a 0x5ae10581c70419 0x1b644ce804b01f5 0x3dc0b5878d079e))) (q (q (w 0x43c0f987d5031a 0x1c40108757005a 0x146c3a3404b821e 0x146c28b809081ef) (w 0xb402580170042 0x13b40eb86468123 0x1b0c2cc81d2821f 0x145c3a3813f079e)) (q (w 0x12c04880170a36 0x51a010c021005a 0x8429584cb01b6 0x1974051815f0fa2) (w 0x14843c686b90f56 0xb60bb87c10db2 0x12e01080cb0119 0x2363e887c10f1a))))) (q (q (q (q (w 0x47c03383a90b1d 0xcec1a081df0032 0x9e44cf82cb0b5e 0x2341d08275025a) (w 0x5dc01687d504ce 0x1f443bb87c90042 0x1b6405187ab02be 0x148404740198d72)) (q (w 0x6600c87ab0d72 0xb629a83ff1309 0x12e3e0804b0fa1 0x1f04025865d0059) (w 0x1bd40aa87d10042 0x643ea8177050a 0x38200cc7ab0d72 0x64401483590dfe))) (q (q (w 0xa2c0f0831b050a 0x14ac1ff88ba805b 0x12e3ea82850dea 0x1eac00c87c1005a) (w 0x6b2016c1770db2 0x26c097806780e6 0x4a4095812503de 0xc6c070826d097a)) (q (w 0xb400c815704f6 0xe8c48e84f8811b 0x14ac40c82470992 0x1edc0bb83c50f82) (w 0x99412b81570eee 0x14d43f684ab1292 0x23e01483ff0042 0x23c29287610f19)))) (q (q (q (w 0xffc20186210fe2 0x8414286f502aa 0x5540108949046e 0xe52047c2850dea) (w 0xb24150409185ae 0x83c02b82bb05ea 0x53c05f809a81b7 0x1cc04880db035a)) (q (w 0x1f54142808f0cba 0x1ae400c802d011a 0x20c35c85b10f56 0x12ac0c7806c8033) (w 0x15c017402d81c2 0xab40d080b4805f 0x12b43e08343051a 0x1b63bb87b702ee))) (q (q (w 0x26c036802f00cd 0x47c0d880ff0206 0x19942d787f10c5e 0x1ac0a5866b0cbe) (w 0x8436c800904ce 0x2ac3e881f30faa 0x1bd435c80230f1a 0x86a004c019050a)) (q (w 0x197c23a84470462 0x1edc0bb88370f82 0xb2017c5350042 0x1f9c2a082970526) (w 0x232415b82e30ce2 0x1f041f881bf086e 0xbc0ae8177072a 0x14d400481870472)))))) (q (q (q (q (q (w 0x1d5c0f987d50042 0x8c3c680ab0fa2 0x2604186b90032 0x15c0e788c11381) (w 0x382016c029035a 0x15ac014833f0572 0x643ab8009005f 0x61c11c40098106)) (q (w 0x1ae412080088033 0x14e05d80528013 0x147c3db80d50081 0xffc010842f0c42) (w 0x2402f88090dea 0xd044d1869480af 0x1bd40a8805700cf 0x1f4436c805f1012))) (q (q (w 0x15e00487570f56 0x268c34a8205021d 0x14ac26584790012 0x1f443e0800900ce) (w 0x20b43d5875700ae 0x1f04178876a80af 0x1f5441687d10db2 0x88a02bc7ab00ae)) (q (w 0x14ac26581d70c8e 0x79c0bd845c80cf 0x11d43db82b70b36 0x18fc34a806708e6) (w 0x1bd40b481e302ea 0x19e004805f06ce 0x2082035c15d034d 0x15c3e087d100ce)))) (q (q (q (w 0x8fc00486d90f56 0x1d1437a406780ae 0x17c0b3886506ce 0x19c11f82cf0012) (w 0x15e36c87ab00ae 0x243ab818d1041 0x19c02c800880cf 0xaa02bc6d900ae)) (q (w 0x34c03d40598206 0x16437a841302f2 0x48407f806300ca 0x197c2d787f1023e) (w 0x1ddc010889d0cd6 0x1a540b0800904ba 0x16636c878d015e 0x65a007c5b7001d))) (q (q (w 0x1e3407080610522 0x55c0e7807701f2 0x202437a80570052 0x1863ab800900be) (w 0xeb201bc0370339 0x674136883b0386 0xdc02b824d01c2 0x243ab87ab00c2)) (q (w 0x1d5c3e086d90096 0x47427c40378f56 0xa42cd838f097e 0x247431f823f02d2) (w 0x437a816903c6 0xdc36c825d00ae 0x15a01bc82d0f56 0x12e01b800906a6))))) (q (q (q (q (w 0xdc3fc800f00ad 0x240098058801f 0x3c3ea80370046 0x1f040258757047e) (w 0x7b43ab400f905a 0x22009c009001e 0x4c11f800f037a 0x14ac1ff81468013)) (q (w 0x1bb43da81550996 0x3e2bd86af0f5e 0x4e1ff8155028d 0x1e0a011c1870129) (w 0x32c35740378196 0x1bbc1cc86688097 0x1ebc1d08285106e 0xd40dc87c30f0a))) (q (q (w 0xa1400986f680af 0x2ac1d0852b0996 0x3a02cc6bb0f1e 0xa1419b86af0742) (w 0x15c02c8037006a 0x3e28b851b0a32 0x1e8201bc5170269 0x14643d187ad028a)) (q (w 0xd428b8037001e 0x20dc0eb865e801f 0x14ac28c874d08ea 0x145c21480cf0e9e) (w 0x3e01a800f0846 0xa2c09a85170011 0xde0108009001e 0xdc02bc24100fd)))) (w 0x3e0048021001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436884902009806879),(1,16979255381),(2,136349710696585),(3,136899466027048),(4,16644759605),(5,14631420108),(6,4362502177),(7,8855405512870936879144),(8,1139534415010627648),(9,2393596709359385616614072036565012),(11,16711688345),(12,9445849982156366422173),(13,12953264180),(14,1531277205459083332),(16,14429167669),(17,1153045212618268712),(18,1008889889078911009),(19,123155570753623),(20,16175145000),(21,945823972746265076228264656927),(22,8892344050210984476712),(23,1085491219684401192),(24,15101280465),(25,9150454339409049034845),(26,2040039),(28,8818588628804915822788),(29,8322211925),(30,53332153114694),(32,16643833896),(34,923325345322639495),(35,391859900852183065),(36,12986944728738264948768),(37,564546601707473743079279394840),(38,15033172057),(39,4612194981816908365865),(40,4612194980716456935455),(41,7859002108066067292200),(42,16711123028),(43,136904297685045),(46,9731907624),(47,10268778536),(52,62871263855894674856353928),(53,1031421083302035496),(55,62129320009822),(56,1843241),(57,1105960),(58,17181909032),(60,140750441652369),(62,14362550358),(63,16711950360),(65,136349642825769),(66,136354945237045),(67,1720443785051955247),(68,136903559790678),(69,12953559092),(73,9298167925025503092800),(75,1720437186975457367),(76,309519165776215362030210318416),(78,4353868498393769435161),(79,262474421489161483201370275844),(82,1116978479696093205),(84,4612082383028855496729),(86,1153045212618424477),(89,13134644792563942072388),(90,945823972746328132121142968364),(92,84122639949876),(94,86321663205428),(97,86321931657268),(99,84122639835188),(100,959350843269857414),(101,4612194981816908390492),(102,86321663090740),(103,136904298733608),(104,3791296842547965806306443742599900221635870724),(107,2535593383625649662643499155243028),(110,4169401057656674099225),(111,103367511418528140332621849),(112,1581228),(113,2150173130585465956269840052797468),(115,42540184500293999265374862395813830681),(117,14056950469402827743330),(118,32039855012066195602448388),(121,436897548205727776),(122,436896998315434013),(123,136902083248192),(126,11695713173775615361090),(128,846760851511083048),(131,120960574496901),(132,10671562897),(133,123709756268701),(134,102814874501267),(136,864778000343506977),(137,136905372803112),(139,12617969311018800898073),(140,16711950460),(141,1008889885388103765),(145,12617996333166656643094),(147,9445818456957498105896),(152,107599010140683813456879657),(154,9298280541413258559528),(155,132506252222621),(156,876630),(158,117108727029907),(160,95118829191208),(161,39881505352686418669973527355042955305),(166,16107044928),(169,106114751537192),(171,132504104607784),(177,132506789404712),(183,16711123040),(184,90718635196456),(185,563012082741321793),(187,1892392),(194,1013431976714281105),(201,210015110439015),(202,8892375605649576501393),(204,123708011389064),(205,37782732329136093173129247),(206,15436136489),(210,1085476375001964584),(212,136905372737576),(214,9798992004),(215,95118292983860),(218,1026915284114505781),(219,136897520074816),(220,136896043286552),(221,132503634845736),(224,3547423),(228,302091525540489566283062984774),(229,37783101291041914310008861),(230,1013427027099983912),(231,1044931881580167208),(232,262462633392378466706752110620),(236,1523884),(243,1067480666646577192),(245,123159664394264),(249,16980385985),(251,1013416029232005144),(254,1720443784716410974),(255,4270762865479570434237802202949266403081297969),(264,1044949476651892871),(265,1121528812796108840),(266,8892109854234201129096),(268,126458737123369),(271,2039860),(272,37783101264015368273960980),(274,2072663),(275,138552828133500),(278,123705595469864),(279,126035128817741066922328084),(280,37783101291044110581784596),(286,103365100077108),(291,945817323322278858333910155308),(298,38091780373336809698458905916082491790810849591340),(304,1117019165720191081),(309,16711688304),(312,103916399468596),(316,309511609325593316669022961676),(321,1876020),(326,13134590746619634556964),(332,87421711704116),(334,548888),(337,103367511432038939214684179),(344,84672664199220),(345,702640713217089569),(351,309519165776215360930362687513),(361,4612194981816908365884),(370,14295441541),(371,1720439935351611423),(373,1121528812728401984),(377,391859901187743773),(382,563012082741321776),(386,105563653570707),(389,37782510954694208404062237),(392,16711950529),(395,136903559970902),(400,16644300864),(401,864779099922702400),(411,4612194981816908390485),(415,15101255884),(419,4237311749177297981555786200275051154778791982),(430,1744948),(435,436884901539864605),(441,136903425556564),(448,136903559774294),(452,563003284097769503),(453,12618009843414641926169),(455,16040902862),(456,3383639),(469,126035018123768025208995866),(472,954848891298914397),(482,309521885785522518650746675232),(483,1607853794032132188),(486,529896369865665727575628357657),(489,1139533865390080096),(490,37782510945686459863269401),(491,1080987620459790493),(493,4501514517374651056198),(501,210014103674911),(502,1035950524204638342),(503,136903425425432),(506,14942340134597927993410),(510,436900846605934617),(522,309520676712101926535528972310),(525,1720443784515035223),(526,14020088513049668321325),(527,8560316187477793742984),(528,136905372795105),(531,292181657812219698218998636564),(532,138555176222816),(534,4058720597063177535520),(541,864776893919207452),(550,1720442135784595503),(567,1135037413527748780),(581,123705729687700),(610,16712081633),(643,25636356147),(685,37783101313563761341874224),(707,3579082729299831734292),(717,1409183),(720,3547417),(727,3547421),(729,9445818463007429894320),(730,563012082741321788),(733,3547433),(738,136354945187972),(739,279805581928377254618262143007),(741,15385134061506068627506),(742,3416373),(754,3547457),(757,33551491928950896100589612),(760,309521886043736398337828888605),(763,37782178872765187256197140),(776,292188005484524000307753795632),(778,3514711),(786,3514721),(791,3449189),(793,37783433336941040001228877),(797,3449191),(808,15237560108916392214578),(809,1015860),(814,1117009262330716185),(823,4612217494866168815645),(832,9187491980684071280800),(867,37783285731459404239929376),(878,123158255108126),(881,37782916796577929780437024),(897,136354877857879),(911,1153054010859307228),(918,16644579358),(928,12544222869320035377220),(944,29319919527920164816551956),(948,136353803935839),(950,210021687206006),(956,3137817),(1003,10738671656),(1005,210015110479966),(1010,279807698323500494243930701892),(1011,3416445),(1016,3383679),(1018,4612235522459422130236),(1025,623996742056093833370596147360),(1027,123705729687688),(1043,3416405),(1046,1892567),(1048,3449173),(1050,15101255839),(1051,1711436585461653596),(1057,17181909233),(1061,12986944728738331992096),(1068,2072628),(1069,118210855846020),(1073,1761415),(1076,136349240836228),(1081,4612194981816908349520),(1092,108203214755541699464142895),(1101,3449175),(1102,208915598639164),(1111,87421711753364),(1112,3137879),(1115,130857454854359),(1116,309521886043754414385807376404),(1119,309521885637926044763861516320),(1124,1720442135448969310),(1143,106389641527148872540037137),(1150,864776896871931929),(1164,16712015912),(1188,37782510945687009619083295),(1201,106390084249006641368006681),(1207,12886450334),(1209,15503966423),(1221,16712081601),(1235,87421443252360),(1242,210015110283351),(1243,227057540513879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3c35b82410299 0xde12181b8801f 0x145c35d85190095 0xde0a680370486) (w 0x7dc35783c70261 0x1ac435186ad0a32 0x840a680370486 0xde0078009006a)) (q (w 0x3e01b823f001d 0x5c072807f0ae5 0x1d2a01bc51700ea 0x145c3ac807f0196) (w 0x6e40a685190e9a 0xdc11f801701ca 0x3e0108009001e 0x1d8201bc51b0011))) (q (q (w 0x84c37083ff02aa 0xdc3a380ab0742 0x3c270826b0042 0x1d2a01bc2430012) (w 0x9ac01b804b898a 0x904004800f09c2 0x1a6c11f8212806f 0x1a8c28b86bb0712)) (q (w 0x1ab202cc4e104d6 0x3c01b8059098a 0x30442d40378012 0x19bc3618059816e) (w 0xe5c1ca80f907e2 0x6dc3a787470a56 0x17c00b84e1006a 0x84c37740618a36)))) (q (q (q (w 0x145c01a87c30712 0xd9c02c86da80c7 0x84c1cb80f90dee 0xe5202cc05f0a2e) (w 0x227432f87f10eda 0x97c03180658a56 0x67202cc06100b2 0x16602c803510c6)) (q (w 0x1e8a025c0170095 0x97c01a81a900ca 0x145c02c84290096 0xdc02c804b047e) (w 0x260108009001e 0x3e3ce82250fa9 0x3ac1a340218012 0xdc0fd8610806f))) (q (q (w 0xeec1e584cb0a6a 0x166204872c8097 0x18616184070391 0x18e18483030fc9) (w 0x14d4161840707b5 0x226c08b872c80cb 0xe7402c81fd0ce6 0x1e74292878d06be)) (q (w 0x18ec44440678012 0x106c01b855b0ce6 0x12b4265853507f2 0x1b6032844708ea) (w 0x1ddc07182670b69 0x243ce80650f92 0x12b423a844700c6 0x19c422640758996))))) (q (q (q (q (w 0xd7c11885cb006e 0x1ddc03680750156 0x1ae429a852d0f92 0x18c004879d00ca) (w 0x132c2568475088e 0x19c411585ca806f 0x10041d3809705a6 0x19c3db8447006e)) (q (w 0x14d4004879d0a5a 0x843ab80410d72 0x22c40fe40378fa2 0xe741af8409022e) (w 0x904041803680c7 0x2143e040378d72 0x1b64db865e80cf 0xa34319801f01d9))) (q (q (w 0x12b422388730166 0xda429282610f6e 0x7e22f85350f92 0xd7c03ac39d06ed) (w 0x101c00f878d0156 0x1fc4418862f03fa 0x243ce865f0cca 0x1fc402c81fc803f)) (q (w 0xd7c1ce83770c02 0x1edc292878d0156 0x1d5c35c801f106e 0x1e7401b802100ce) (w 0x1d200fc7d10012 0x1edc292878d0156 0x19c441387e7106e 0x19c00f8365012e)))) (q (q (q (w 0xdc004879d0d72 0x1ae412087d10042 0xb9c1328246803f 0x27c0d187770476) (w 0x1e743e483fb1096 0x212c04f80a70012 0xe2c09180df0546 0x17341c887f10c52)) (q (w 0x1f242cf859d0b42 0x1ae40aa839f01b2 0x1c0c3e086f507f6 0x24190800f0f3a) (w 0xc2c36c40378f6e 0xfec35c8155073e 0xc84007879d0dea 0x7a410a40598012))) (q (q (w 0x73c34a81b50306 0x29c078803f0086 0x1641e2809f002a 0x37c151838d0a16) (w 0xe7c06c87c90716 0x1bd41fd86b902aa 0x1c0c3e081570052 0xc8400787570f3a)) (q (w 0x149401b87b70012 0x99420e4015803e 0x14d420d82e70bd6 0x188433b84151096) (w 0x183c1c886150fce 0x1ddc29287b7002a 0x1ae40aa839f01b2 0x1c0c3e086f507f6)))))) (q (q (q (q (q (w 0x24190800f0f3a 0x1e3405580d6802b 0x364381800f002a 0x1bd41fd86b9073e) (w 0x5dc004879d0642 0xd7c2f8400f8106 0x3c43bc8556802b 0xad423781e7007e)) (q (w 0x543c685250072 0x1f5406c85350812 0x243ce870303e6 0x13f426485b30956) (w 0x55c2b583550052 0x4dc36c814b0146 0x3c3d58757003e 0x20c35c83210dea))) (q (q (w 0x1c7a00ac08302ee 0xe41c7833106fe 0x55c27e839d0f1a 0x3c3d5856b06aa) (w 0x5400f80290eae 0x5dc35c80090f3a 0x3e35c82410106 0x41c07c80bb0b89)) (q (w 0x7e0048768802b 0x14d4019806d0a89 0xfe43ab800f0042 0x4ca014c0090f3a) (w 0x10bc3c683b3018a 0x79433b86250092 0x3841a08159136a 0x15b440180790d2a)))) (q (q (q (w 0x1e743e882510846 0xc8437a801f0012 0x99c36c817f0a7e 0x3c3ab80290042) (w 0x4f400280fa803f 0xd6410e80688067 0x3cc0ac869500b6 0x1bd4019878d0736)) (q (w 0x7c004879d050a 0x8413386d902fe 0x7e00787570052 0x21a2010c0bb0191) (w 0xb9407c80bb00e6 0x5b4079878d0053 0x17c004879d003e 0x269c34a4033801e))) (q (q (w 0xce007805f0066 0x1b643c680c501f1 0x1bd40ad836701e6 0x243ce805f0066) (w 0x7c11f801f001e 0x1e3402f80288067 0x243ce80330736 0x7e00f823f001e)) (q (w 0x5e4245805301f5 0x1f041ee80148053 0x1bd402885c70faa 0x62c34a82070292) (w 0x1edc3ab825d01f6 0x1e7429281cd0052 0x1b6402f87d10012 0x3c00f87ab045a))))) (q (q (q (q (w 0x7c0cc87aa802b 0x1bd2014c00f00be 0x17c403803385e6 0x7c3d5822d0db2) (w 0x1d5c004879d001e 0x5600a878d0052 0x82014c56b024d 0x1e74179878d00e6)) (q (w 0x1bd411686d90012 0x3e40148757100e 0x7c3d5800f00be 0x7c3d58071002a) (w 0x1e6c0658380801f 0x1e7c1e480350f2a 0x5600780090a2e 0x7e35980170ea1))) (q (q (w 0x8635780170e99 0x3c014c03b00a9 0xe628d83ee806f 0xf5201bc0370029) (w 0x72a01fc3c904ce 0xfc0dc804387f2 0x53201fc00f029a 0x57c0b281b90086)) (q (w 0xa2c11f81348087 0x14fc00a800f007e 0x5401b8043006e 0x145c36d4015801e) (w 0x146c1d882be806f 0x1b5c01b80350da2 0xec28d86c8806f 0x14fc21d8134807f)))) (q (q (q (w 0xdc34c8017007e 0x5400486cb001e 0x55414286bc806f 0xaca00bc0170d32) (w 0x1b0c08886990212 0x5401b801711fa 0x11c3c04015801e 0x1b340b782670a36)) (q (w 0x2400a81eb0f22 0x4640074015801e 0xde03e86aa802f 0x1fa00bc0170029) (w 0x33c3a48747008e 0x99c00780090a36 0x5e00b801500e2 0x5c00780570029))) (q (q (w 0xfe188800e802f 0x3a021c51b001d 0xfc361804780ae 0xc5a00ac017002a) (w 0x5e004800f0052 0x11400583490421 0xa606e87848017 0x132c00982850dd1)) (q (w 0x5c1e083a10a56 0x1dfc05580350f2a 0x1d2400780090086 0xa2009c0090f22) (w 0x1ac3c14029806a 0x54c02e806f01c2 0x19dc31288ef0d12 0xe7c29a83f91192))))))) (q (q (q (q (q (q (w 0x3c06e80290e8e 0x90c00980170086 0x1e8c03186dc8053 0xa43c0874b006a) (w 0x10c00b800f0026 0x1f9c41b80d08027 0x19c419d82c5104e 0x28405880990392)) (q (w 0x8841fc80610836 0xe6c1af85350996 0xfbc00f81b90782 0xa7400480370086) (w 0x4c0f5800f002e 0x14fc09a40138012 0x4c007823f0516 0x3a009c14d002e))) (q (q (w 0x14fc009828b026a 0x4e009823f002e 0x3c2b480230029 0xd5c0a1401f8026) (w 0x1a0422283f1066a 0xdca014c569006a 0xd1422183f1009e 0x7c23c802907ae)) (q (w 0x1e143a381870ad2 0x5c00a800f006a 0x8a00fc0130086 0x2c1f640238ad2) (w 0x1a1402e818505c2 0x18445c804b0766 0x14bc1af87510e86 0x111c256839d0156)))) (q (q (q (w 0x14d428c874d08ea 0x18c370810b0062 0x1d3c00b801f1232 0x33c0048749006a) (w 0x2e0098015001e 0x33c005822d0d45 0x2e0098015001e 0x2e00580710025)) (q (w 0x2e00580470025 0x9043aa80710045 0x3c00a80130016 0x6043eb86b6802f) (w 0x2c00b80710d6e 0xbaa005c013002a 0x904007800b0012 0x3c421800a8027))) (q (q (w 0x542b380f6802b 0x2a00ac00b001e 0x1d2a00bc00f1316 0xec005811301ce) (w 0x3c00a80170026 0x5e005800f098a 0x118c3f885070ca1 0x161c1fc83cd0c02)) (q (w 0x1d3c29a852d06ee 0x15942b380930e96 0xd7c055839d002e 0x2400a80030076) (w 0x4c005800f006a 0xf4a009c2430482 0xfba001c0030022 0x46009800f0086))))) (q (q (q (q (w 0x69441882ab0039 0x227416080250cca 0x7ac1e0803d01e6 0x138413586a304be) (w 0x4401d800f0016 0x13140048013006e 0x1a8c11f800f0016 0x3c00584e104d6)) (q (w 0x146401040158026 0x1eba00bc013001e 0x7600780350a32 0xf0429a83f90fe9) (w 0xdc008803b04be 0x14bc00fc0090026 0x240098037003a 0xdc00a8027002e))) (q (q (w 0xc8a00bc0090026 0x3d407986c30292 0x9c270826b0022 0x5400480370016) (w 0x22ba00ec00f0026 0xb0437786d1083e 0x17c01e800101ea 0x540138369006a)) (q (w 0x7412f80170892 0x4c01b80110076 0x3c00581130012 0x9c00f801c8003) (w 0x4c01b852f002a 0x7411f80010012 0x2c262800e8003 0x1c40f540018002)))) (q (q (q (w 0x138413586a28023 0x56009800f0016 0xda00bc39b0071 0x4c00a8009000e) (w 0x5c0074015801e 0x40048013006e 0x2400980150022 0x46c28d86a88023)) (q (w 0x4c01b800f0002 0x2c08984210012 0xdc0078007001e 0x4411f80090026) (w 0x1e08682888003 0x822004c0010505 0x40d7400b8b92 0x46000823c801f))) (q (q (w 0x31a009c0010171 0x413440158002 0x76000821e802f 0xd7200fc00110b1) (w 0x413840218002 0x9600086528047 0xa62013c0010115 0x415840298002)) (q (w 0xd600081d08063 0x30a01bc0010179 0x406640398002 0x6e000801a807b) (w 0x3201fc00102e1 0x40a0400d8002 0x600081008087 0x1f5201ec03d0359)))))) (q (q (q (q (q (w 0x4141d540458852 0x14ec20283bd06c2 0x1d1c188878c808f 0x12e02f88068093) (w 0x132027c0890f39 0x17dc36c404d8742 0x6c3ab4051814a 0x12140ca40538d72)) (q (w 0x15e010878c80ab 0x3e400980150359 0x76200ac07300be 0xc4008824f0086) (w 0x600081ad0026 0x166a009c9730431 0x1cc01481ad001e 0x5600a86b8801f))) (q (q (w 0xe4182800501f1 0x1543e040058d72 0x80429587d10d2a 0x1fc414787db0406) (w 0x2274335865f0bca 0x4c1f8802504c6 0xf0c35c8757001a 0x1600a80050db2)) (q (w 0x1f043e88163116d 0x1b8c0cd84c9095a 0x1f541ff83c1085a 0x34007801f0dea) (w 0x2a009c0090f6e 0xa3c04383f50102 0x22fc2f08671060e 0x14d4131822f04f2)))) (q (q (q (w 0x1f043ea852b066e 0x166c0bb81db003e 0xf0c1fe83ff0dea 0x91400986d9014a) (w 0x3400280e5009a 0x1d5c3bb87b70f56 0x1e7400480570272 0x2e02180e0800b)) (q (w 0x1972009c0370079 0x6c35c87ab0042 0x2d40204015800a 0x1b6402387f104b2) (w 0x188c3108949096e 0x258c1e086e30026 0x9c3c68011078a 0x84005815507fe))) (q (q (w 0x1ae43bb872d00e6 0x1f543db85350036 0x3f2014c0090f56 0xd400b83eb09b2) (w 0x1d84074813a802f 0xc61ff81550496 0x113c22880ef0389 0xfac3a0876103e2)) (q (w 0x1fc40188035002e 0x18842dd81c1104e 0x252425b86290c46 0x1e341e086e312c6) (w 0x1ddc14581150042 0x5541ff83c50f92 0x14d43db801b0d72 0xff43c640178012))))) (q (q (q (q (w 0xffc00b86d90042 0x1f5400a80290e5a 0x1400d86b90f56 0x1b1a002c01d003e) (w 0x843c683c10736 0x1d5c00683f90a5a 0x3600e8005004a 0x1cb200ac01b0d71)) (q (w 0x8400a878d013a 0x7400680050a5a 0x1400e87aa800b 0xfc0118010800b) (w 0x4c01681ad0376 0x140398013000e 0x55c2b580ac800f 0x560178004801b))) (q (q (w 0x200bc56b0031 0x600d807312de 0x200cc01f0089 0x1403886b90096) (w 0x5c00780068003 0xaa003c00500e2 0x20b419f87c105fe 0x48408f81dd0206)) (q (w 0x17942d787f1051e 0xf3c44e866b0cbe 0x84131878d014a 0x52c07287770eae) (w 0x1421180190db2 0x1403886f5002a 0x140008835000e 0x1e72000c005098a)))) (q (q (q (w 0x60028001098a 0x4003c01d0fa1 0x201c019878c8003 0x4116805f0db2) (w 0x1ae4010800500e2 0x2a400786f4802b 0xec1af839d00a2 0x8400a80e50f1a)) (q (w 0x6a400280710002 0x109a007c00500e2 0x1bd41ce80a5079e 0xa1436c80530f1a) (w 0x1d5c113801b001a 0xe1421180210006 0x1403880010a5a 0x1403881a9001e))) (q (q (w 0xe0b98001800e 0x1edc001882d0f81 0x13a003c01d0012 0x9400387930006) (w 0xc443a640038012 0x1d5a003c0090f6e 0x64c3e0400d803a 0x20dc32f882d0fe2)) (q (w 0x4400986d9079e 0x8400580270092 0x1c039800d0622 0x9400080050006) (w 0x1e72003c00500e2 0x1c40038749019e 0x14a001c0050006 0xb4c464855b03fe)))))))) (q (q (w 0x1ddc3e4840900c6 0xc03284ad0a6a 0x43db8475004a 0x7e412a40078012) (w 0xbf43ab81db0ce2 0xa142cd81930b6a 0x19423a80070dea 0x401287770f92)) (w 0xc010878d0f6e 0x1403880410012 0x3a 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h60 h63 h64 h75 h91 h100 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u81 := (R u85 (R u83 (R u65 Z868 65) 83) 85)
  have u19 := (R u83 Z936 83)
  have u87 := (R u95 (R u85 (R u83 Z1166 83) 85) 95)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R u63 Z2394 63),Z3707⟩,⟨Z369,(R u95 (R u91 Z1580 91) 95),(R u100 Z2676 100),Z3900⟩,⟨Z619,(R u37 Z1906 37),(R u57 Z2919 57),Z3997⟩,⟨Z816,Z2161,Z3327,Z4115⟩⟩,⟨⟨(R u65 Z62 65),(R Z1230 u87 87),(R Z2434 u127 127),Z3758⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z697,(R u37 Z1962 37),(R u122 (R u121 Z2978 121) 122),Z4029⟩,⟨Z901,Z2236,Z3439,Z4133⟩⟩,⟨⟨Z146,(R u28 Z1406 28),(R Z2484 u108 108),Z3820⟩,⟨Z496,Z1765,Z2798,Z3944⟩,⟨(R u95 Z753 95),Z2031,(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨(R u28 Z1000 28),Z2341,Z3524,(R Z4151 u60 60)⟩⟩,⟨⟨Z258,Z1515,Z2600,Z3874⟩,⟨(R Z533 u27 27),(R (R u100 Z1869 100) u108 108),Z2859,Z3966⟩,⟨Z791,(R u57 Z2070 57),Z3305,Z4084⟩,⟨Z1102,Z2369,Z3615,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1205,(R u63 Z2401 63),Z3713⟩,⟨Z402,(R (R u95 (R Z1603 u87 87) 95) u127 127),(R u100 Z2681 100),Z3907⟩,⟨Z645,(R u37 Z1910 37),(R u57 Z2923 57),Z4009⟩,⟨Z820,Z2191,Z3337,Z4119⟩⟩,⟨⟨(R u65 Z69 65),Z1288,(R Z2456 u64 64),Z3764⟩,⟨Z474,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3929⟩,⟨Z710,(R u101 Z1987 101),(R u122 (R u121 Z2982 121) 122),Z4035⟩,⟨Z922,(R u37 Z2291 37),Z3447,Z4137⟩⟩,⟨⟨(R u100 Z174 100),Z1447,Z2541,Z3827⟩,⟨Z500,(R u100 Z1796 100),Z2806,Z3950⟩,⟨Z777,(R u100 Z2044 100),(R (R Z3184 u58 58) u64 64),Z4069⟩,⟨(R u83 Z1021 83),Z2345,Z3550,(R Z4156 u60 60)⟩⟩,⟨⟨Z287,Z1521,(R Z2618 u19 19),Z3878⟩,⟨(R u28 Z568 28),(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),Z3971⟩,⟨Z795,Z2117,Z3309,Z4088⟩,⟨(R u85 Z1108 85),Z2377,Z3632,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2413,Z3719⟩,⟨Z406,(R u95 Z1635 95),(R u100 Z2687 100),Z3911⟩,⟨(R Z665 u69 69),(R u101 Z1936 101),(R u57 Z2927 57),Z4019⟩,⟨Z825,Z2195,Z3385,Z4124⟩⟩,⟨⟨(R u1 Z99 1),Z1294,(R Z2460 u64 64),Z3780⟩,⟨Z479,(R Z1734 u36 36),Z2766,Z3933⟩,⟨Z722,(R u101 Z1998 101),(R u122 Z3089 122),Z4040⟩,⟨(R Z932 u81 81),(R (R Z2325 u105 105) u125 125),Z3460,Z4142⟩⟩,⟨⟨Z179,Z1500,Z2560,Z3833⟩,⟨Z508,(R u100 Z1800 100),(R u63 Z2814 63),Z3954⟩,⟨Z781,(R u100 Z2050 100),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2351,Z3568,(R Z4162 u60 60)⟩⟩,⟨⟨Z305,Z1532,(R (R Z2641 u113 113) u123 123),Z3882⟩,⟨Z587,(R u101 Z1892 101),Z2893,Z3975⟩,⟨Z805,Z2130,(R Z3313 u127 127),Z4093⟩,⟨(R u21 Z1133 21),Z2382,Z3651,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1226,Z2426,Z3735⟩,⟨(R u65 Z437 65),(R u95 Z1642 95),Z2691,Z3918⟩,⟨Z678,(R u101 Z1941 101),(R u122 (R u121 Z2974 121) 122),Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3424,Z4128⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1302 28),Z2471,Z3786⟩,⟨Z488,(R u100 Z1751 100),Z2790,(R Z3937 u60 60)⟩,⟨Z735,Z2020,(R u57 Z3112 57),Z4044⟩,⟨(R u91 (R u83 Z971 83) 91),Z2333,Z3510,Z4146⟩⟩,⟨⟨Z184,Z1510,(R Z2566 u58 58),Z3861⟩,⟨Z519,(R (R u100 Z1865 100) u108 108),(R u63 Z2826 63),(R Z3958 u60 60)⟩,⟨Z786,(R u100 Z2056 100),Z3301,Z4077⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87),Z2362,Z3598,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87)⟩⟩,⟨⟨Z331,Z1541,Z2654,Z3886⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1898 101),Z2908,Z3981⟩,⟨Z810,(R Z2141 u58 58),Z3319,(R Z4098 u60 60)⟩,⟨Z1191,(R u63 Z2388 63),Z3666,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1200,Z2395,Z3708⟩,⟨Z379,(R u95 Z1582 95),Z2678,Z3901⟩,⟨Z621,(R u37 Z1907 37),(R u57 Z2920 57),Z3999⟩,⟨Z817,(R (R Z2165 u105 105) u108 108),Z3328,Z4116⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),Z2435,Z3759⟩,⟨Z471,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3925⟩,⟨Z698,(R u37 Z1970 37),(R u122 (R u121 Z2979 121) 122),Z4030⟩,⟨Z903,Z2276,Z3441,Z4134⟩⟩,⟨⟨Z152,(R u28 Z1408 28),(R Z2486 u108 108),Z3822⟩,⟨Z497,Z1782,Z2799,Z3946⟩,⟨(R u95 Z760 95),(R Z2034 u36 36),(R (R Z3180 u58 58) u64 64),Z4065⟩,⟨(R u28 Z1007 28),Z2342,Z3525,Z4152⟩⟩,⟨⟨Z261,Z1516,Z2606,Z3875⟩,⟨(R Z536 u27 27),(R (R u100 Z1870 100) u108 108),Z2862,Z3967⟩,⟨Z792,(R u57 Z2074 57),Z3306,Z4085⟩,⟨(R u85 Z1103 85),Z2370,Z3618,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1219,(R u63 Z2402 63),Z3715⟩,⟨Z403,Z1606,Z2682,Z3908⟩,⟨Z648,(R u37 Z1911 37),(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨Z821,Z2192,Z3339,Z4120⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1289 28),Z2457,Z3775⟩,⟨Z475,Z1712,Z2753,Z3930⟩,⟨Z712,(R u101 Z1995 101),(R u63 (R u57 Z3010 57) 63),Z4036⟩,⟨Z923,Z2299,Z3449,(R Z4138 u60 60)⟩⟩,⟨⟨Z175,(R u21 Z1455 21),Z2547,Z3828⟩,⟨Z501,(R u100 Z1797 100),(R u63 Z2811 63),Z3951⟩,⟨Z778,Z2045,(R Z3208 u125 125),Z4070⟩,⟨(R u83 Z1022 83),Z2346,Z3557,(R Z4157 u60 60)⟩⟩,⟨⟨Z288,Z1527,(R Z2619 u19 19),Z3879⟩,⟨(R u28 Z571 28),(R u101 Z1889 101),(R Z2881 u64 64),Z3972⟩,⟨Z796,Z2118,Z3310,Z4089⟩,⟨(R u85 Z1109 85),Z2378,Z3635,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1223,Z2415,Z3721⟩,⟨(R u1 Z408 1),(R u95 Z1636 95),Z2688,Z3914⟩,⟨(R Z668 u69 69),(R u101 Z1937 101),(R u57 Z2928 57),Z4020⟩,⟨Z827,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3394,Z4125⟩⟩,⟨⟨(R u1 Z101 1),Z1296,(R Z2461 u64 64),Z3782⟩,⟨Z480,(R Z1735 u36 36),Z2768,Z3934⟩,⟨Z723,(R u101 Z2000 101),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4041⟩,⟨(R Z933 u81 81),Z2329,Z3463,Z4143⟩⟩,⟨⟨Z181,Z1501,(R Z2562 u58 58),Z3835⟩,⟨Z510,Z1817,(R u63 Z2815 63),Z3955⟩,⟨Z783,Z2051,(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4074⟩,⟨(R u85 Z1062 85),Z2354,Z3569,Z4163⟩⟩,⟨⟨Z308,Z1537,Z2647,Z3883⟩,⟨(R (R Z612 u75 75) u92 92),(R u101 Z1894 101),Z2905,Z3977⟩,⟨Z806,Z2132,(R Z3314 u127 127),Z4095⟩,⟨(R u21 Z1145 21),Z2383,Z3661,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1227,(R Z2431 u127 127),Z3737⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R Z1658 u92 92),(R u100 Z2692 100),Z3919⟩,⟨Z679,Z1958,(R u122 (R u121 Z2975 121) 122),Z4025⟩,⟨Z883,Z2224,Z3430,Z4129⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),(R Z1313 u58 58),Z2481,Z3787⟩,⟨Z489,(R u100 Z1753 100),Z2793,Z3938⟩,⟨(R Z747 u31 31),Z2025,(R u63 (R u57 Z3117 57) 63),Z4045⟩,⟨(R u91 (R u83 Z982 83) 91),Z2335,Z3515,Z4148⟩⟩,⟨⟨(R u100 Z185 100),Z1511,(R Z2567 u58 58),Z3866⟩,⟨Z521,(R (R u100 Z1866 100) u108 108),Z2829,Z3959⟩,⟨Z787,Z2057,Z3302,Z4081⟩,⟨Z1076,Z2366,Z3604,Z1076⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z1542,Z2660,Z3895⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1901 101),Z2909,Z3983⟩,⟨Z811,(R Z2142 u58 58),Z3321,Z4099⟩,⟨Z1192,Z2389,Z3668,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1201,(R u63 Z2398 63),Z3710⟩,⟨Z400,(R u95 (R u91 Z1585 91) 95),(R u100 Z2679 100),Z3903⟩,⟨Z622,(R u37 Z1908 37),(R u57 Z2921 57),Z4001⟩,⟨Z818,Z2170,Z3331,Z4117⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2437,Z3762⟩,⟨Z472,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3926⟩,⟨Z701,(R u37 Z1974 37),(R u122 (R u121 Z2980 121) 122),(R Z4031 u60 60)⟩,⟨Z920,(R u37 Z2278 37),Z3445,Z4135⟩⟩,⟨⟨Z172,(R u28 Z1411 28),(R Z2487 u108 108),Z3823⟩,⟨Z498,Z1785,Z2803,Z3947⟩,⟨(R u95 Z770 95),(R u100 Z2042 100),(R (R Z3181 u58 58) u64 64),Z4066⟩,⟨(R Z1012 u19 19),Z2343,Z3528,Z4154⟩⟩,⟨⟨Z262,Z1518,Z2615,Z3876⟩,⟨Z565,(R u37 Z1873 37),Z2865,Z3968⟩,⟨Z793,(R u57 Z2076 57),Z3307,Z4086⟩,⟨(R u85 Z1105 85),Z2371,Z3619,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,Z2409,Z3716⟩,⟨Z404,(R u28 Z1617 28),(R u100 Z2683 100),Z3909⟩,⟨Z650,(R u37 Z1913 37),(R u57 Z2925 57),Z4013⟩,⟨Z822,Z2193,Z3341,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1290 28),(R Z2458 u64 64),Z3776⟩,⟨Z476,Z1729,Z2764,Z3931⟩,⟨Z718,(R u101 Z1996 101),(R u63 (R u57 Z3011 57) 63),Z4037⟩,⟨Z925,(R u101 Z2304 101),Z3454,Z4139⟩⟩,⟨⟨(R u100 Z176 100),(R u95 (R u85 Z1475 85) 95),Z2551,Z3829⟩,⟨Z502,(R u100 Z1798 100),Z2812,Z3952⟩,⟨Z779,(R u100 Z2048 100),(R (R u63 Z3232 63) u64 64),Z4071⟩,⟨Z1034,Z2347,Z3564,Z4158⟩⟩,⟨⟨Z293,Z1529,(R Z2620 u19 19),Z3880⟩,⟨(R u28 Z577 28),(R u101 Z1890 101),(R Z2884 u64 64),Z3973⟩,⟨Z797,Z2119,(R Z3311 u127 127),Z4090⟩,⟨(R u85 Z1112 85),Z2380,Z3639,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1224,Z2417,Z3722⟩,⟨(R u1 Z411 1),(R u95 Z1640 95),(R u100 Z2689 100),(R Z3915 u60 60)⟩,⟨Z671,(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),Z3410,Z4126⟩⟩,⟨⟨(R u1 Z103 1),(R u28 Z1299 28),Z2465,Z3783⟩,⟨Z481,(R u100 Z1749 100),Z2770,Z3935⟩,⟨Z724,Z2011,(R u63 (R u57 Z3106 57) 63),Z4042⟩,⟨(R Z934 u81 81),Z2330,Z3467,Z4144⟩⟩,⟨⟨(R u100 Z182 100),Z1504,(R Z2563 u58 58),Z3841⟩,⟨Z511,(R u100 Z1848 100),(R u63 Z2823 63),Z3956⟩,⟨Z784,(R u100 Z2054 100),(R (R u63 (R Z3236 u31 31) 63) u64 64),Z4075⟩,⟨(R u85 Z1064 85),Z2358,Z3570,(R Z4165 u60 60)⟩⟩,⟨⟨Z309,Z1538,Z2648,Z3884⟩,⟨(R (R Z613 u75 75) u108 108),(R u101 Z1895 101),Z2906,(R Z3978 u60 60)⟩,⟨Z808,(R Z2138 u58 58),Z3317,Z4096⟩,⟨(R (R Z1154 u19 19) u31 31),(R u63 Z2385 63),Z3663,(R (R Z1154 u19 19) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1228,(R Z2432 u127 127),Z3742⟩,⟨Z459,Z1659,(R u100 Z2693 100),Z3920⟩,⟨Z683,(R u37 Z1959 37),(R u122 (R u121 Z2976 121) 122),Z4026⟩,⟨Z898,Z2227,Z3432,(R Z4130 u60 60)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z1335 u89 89) u92 92),(R Z2482 u108 108),Z3789⟩,⟨Z491,(R u100 Z1754 100),Z2794,Z3940⟩,⟨(R Z748 u31 31),Z2026,(R u63 (R u57 Z3118 57) 63),Z4046⟩,⟨(R (R u83 (R Z985 u81 81) 83) u87 87),Z2336,Z3517,Z4149⟩⟩,⟨⟨(R u100 Z186 100),Z1512,(R Z2590 u113 113),Z3868⟩,⟨Z525,(R u100 Z1867 100),(R (R Z2856 u87 87) u127 127),Z3963⟩,⟨Z789,Z2061,Z3303,Z4082⟩,⟨(R u21 Z1079 21),Z2367,Z3613,(R u21 Z1079 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u87 87),Z1543,(R (R Z2673 u36 36) u60 60),Z3896⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 (R Z1904 u69 69) 101),Z2910,Z3987⟩,⟨Z813,(R Z2143 u58 58),Z3322,Z4100⟩,⟨Z1196,(R u63 Z2390 63),Z3670,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1202,(R u63 Z2399 63),Z3712⟩,⟨Z401,(R u95 (R u91 Z1591 91) 95),Z2680,Z3905⟩,⟨(R Z643 u5 5),(R u37 Z1909 37),(R u57 Z2922 57),Z4003⟩,⟨Z819,Z2175,Z3333,Z4118⟩⟩,⟨⟨(R u65 Z65 65),(R Z1256 u27 27),Z2450,Z3763⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨Z708,(R u101 Z1985 101),(R u122 (R u121 Z2981 121) 122),Z4032⟩,⟨Z921,(R u37 Z2281 37),Z3446,Z4136⟩⟩,⟨⟨Z173,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R u57 Z2490 57),Z3826⟩,⟨Z499,(R Z1788 u36 36),Z2804,Z3948⟩,⟨(R Z772 u75 75),(R u100 Z2043 100),(R Z3183 u58 58),Z4068⟩,⟨(R u83 Z1018 83),Z2344,Z3539,Z4155⟩⟩,⟨⟨(R Z270 u5 5),Z1519,(R Z2616 u19 19),Z3877⟩,⟨Z566,(R u37 Z1879 37),Z2869,Z3970⟩,⟨Z794,(R u57 Z2080 57),Z3308,Z4087⟩,⟨(R u85 Z1106 85),Z2373,Z3620,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1221,Z2412,Z3718⟩,⟨Z405,(R (R Z1630 u31 31) u64 64),(R u100 Z2685 100),Z3910⟩,⟨Z651,(R u101 Z1932 101),(R u57 Z2926 57),Z4017⟩,⟨Z823,Z2194,Z3380,Z4122⟩⟩,⟨⟨Z87,(R u28 Z1291 28),(R Z2459 u64 64),Z3778⟩,⟨Z478,Z1732,Z2765,Z3932⟩,⟨Z720,(R u101 Z1997 101),(R u57 Z3013 57),Z4039⟩,⟨Z926,(R u101 Z2317 101),Z3458,Z4141⟩⟩,⟨⟨Z178,(R u95 (R u85 Z1487 85) 95),Z2553,Z3830⟩,⟨Z503,(R u100 Z1799 100),Z2813,Z3953⟩,⟨Z780,(R u100 Z2049 100),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4072⟩,⟨(R Z1041 u92 92),Z2348,Z3566,Z4159⟩⟩,⟨⟨(R Z298 u69 69),Z1530,(R u83 Z2630 83),Z3881⟩,⟨(R u28 Z579 28),(R u101 Z1891 101),(R Z2885 u64 64),Z3974⟩,⟨Z804,Z2128,(R Z3312 u127 127),Z4092⟩,⟨Z1128,Z2381,Z3645,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1225,Z2421,Z3724⟩,⟨Z429,(R u95 Z1641 95),(R u100 Z2690 100),Z3916⟩,⟨Z676,(R u101 Z1940 101),(R u122 (R u121 Z2973 121) 122),Z4023⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z3412,Z4127⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),(R u28 Z1300 28),Z2469,Z3784⟩,⟨Z486,(R u100 Z1750 100),Z2771,Z3936⟩,⟨Z725,Z2019,(R u57 Z3111 57),Z4043⟩,⟨(R u91 (R u83 Z970 83) 91),Z2332,Z3509,(R Z4145 u60 60)⟩⟩,⟨⟨(R u100 Z183 100),Z1507,(R Z2565 u58 58),Z3854⟩,⟨Z516,(R u100 Z1863 100),(R u63 Z2824 63),Z3957⟩,⟨Z785,(R u100 Z2055 100),(R u63 (R Z3237 u31 31) 63),(R Z4076 u60 60)⟩,⟨(R u85 Z1073 85),Z2359,Z3587,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1540,Z2651,Z3885⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1896 101),Z2907,Z3979⟩,⟨Z809,(R Z2140 u58 58),Z3318,(R Z4097 u60 60)⟩,⟨Z1182,Z2387,Z3665,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1229 u87 87),(R Z2433 u127 127),Z3756⟩,⟨Z465,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨Z694,(R u37 Z1961 37),(R u122 (R u121 Z2977 121) 122),Z4027⟩,⟨Z899,Z2230,Z3433,Z4131⟩⟩,⟨⟨Z141,(R u28 Z1405 28),(R Z2483 u108 108),Z3797⟩,⟨Z492,Z1763,Z2795,Z3943⟩,⟨(R Z749 u31 31),Z2027,Z3158,(R Z4047 u60 60)⟩,⟨Z989,Z2340,Z3521,Z4150⟩⟩,⟨⟨(R u100 Z187 100),Z1513,Z2594,Z3873⟩,⟨Z530,(R (R u100 Z1868 100) u108 108),(R (R Z2858 u87 87) u127 127),Z3964⟩,⟨Z790,(R u57 Z2067 57),Z3304,Z4083⟩,⟨(R u21 Z1082 21),Z2368,Z3614,(R u21 Z1082 21)⟩⟩,⟨⟨Z353,Z1547,Z2675,Z3897⟩,⟨Z618,Z1905,Z2911,Z3995⟩,⟨Z815,(R u122 Z2160 122),Z3325,Z4114⟩,⟨Z1197,(R u63 Z2392 63),Z3690,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
