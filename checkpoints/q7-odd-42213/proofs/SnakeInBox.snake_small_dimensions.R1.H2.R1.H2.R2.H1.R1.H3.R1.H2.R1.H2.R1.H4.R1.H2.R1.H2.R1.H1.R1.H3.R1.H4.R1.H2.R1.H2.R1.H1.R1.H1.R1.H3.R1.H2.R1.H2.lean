import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2677558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 4228341815) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 13356277897) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 15771861020) (lf 99516339626131) (lf 99516339626131)) (lf 12953460911) (lf 14430134419) (lf 8120901689)) (node (node (lf 118757524684936) (lf 138550679928886) (lf 118757524684936) (lf 118757524684936)) (lf 66524279136297) (lf 16846119067) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 4362575921) (lf 1908841)) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 1679555) (lf 974899)) (node (node (lf 7822230220957885309060) (lf 138549069316126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 1761367) (lf 16846119099)) (node (node (lf 120409073868947) (lf 15302418532) (lf 120409073868947) (lf 120409073868947)) (lf 4228341787) (lf 16980353229) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3539285) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1630403) (lf 16712016101)) (node (node (lf 1543675923) (lf 15771762704) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 14832738501) (lf 1728691)) (node (node (lf 118207768879251) (lf 11274838056) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 1777753) (lf 139104999932092)) (node (node (lf 103914386186389) (lf 125358687682646) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977645) (lf 14967038111) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 125908377182341) (lf 1941613)) (node (node (lf 46731190509587) (lf 10201423896) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 16040845519) (lf 8121147447)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 135802505322647) (lf 14564368537) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 16912449643) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472885) (lf 57731139264549) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 4228243487) (lf 108203214782563847118798918)) (node (node (lf 86321394720901) (lf 3539315) (lf 86321394720901) (lf 86321394720901)) (lf 876603) (lf 14564237449) (lf 1076488969238724782)) (node (node (lf 99516339658901) (lf 92369580261406) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 51132995510293) (lf 16712122584)) (node (node (lf 32437673631771) (lf 117660629778496) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 51133398294557) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 106115624304816) (lf 66527500738601)) (node (node (lf 927828394321764486) (lf 3441023) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094009357) (lf 1794255) (lf 811059)) (node (node (lf 30238650343447) (lf 12885426211) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 103366625961301253300994070) (lf 8389615709)) (node (node (lf 981886983818403986) (lf 1925315) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 139103053717661) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 55531042086981) (lf 16712016041)) (node (node (lf 10403094675) (lf 86871619387416) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 14832738445) (lf 8121131093)) (node (node (lf 100615582834823) (lf 125355600674856) (lf 100615582834823) (lf 100615582834823)) (lf 846776247694688404) (lf 66526426865689) (lf 909407)) (node (node (lf 990895282651873428) (lf 138552827412566) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570810925) (lf 14899970264) (lf 3375401))) (node (node (node (lf 9731907719) (lf 3506533) (lf 9731907719) (lf 9731907719)) (lf 89464347790445215167578120) (lf 56630687883271) (lf 16980484325)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 184723389923404) (lf 7986798679)) (node (node (lf 48932092846089) (lf 136351522422836) (lf 48932092846089) (lf 48932092846089)) (lf 1107989974220161174) (lf 16711884953) (lf 3293443)) (node (lf 18144022437905) (lf 103915996946589) (lf 59930162274341) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (lf 88255274414894044026257412) (lf 106115691372703) (lf 131407277777063)) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (lf 1925293) (lf 1044953874094915720) (lf 130857723297968)) (node (node (lf 99516339626117) (lf 10603749406) (lf 99516339626117) (lf 99516339626117)) (lf 12953460905) (lf 102762974726246480931749908) (lf 1024123)) (node (node (lf 10404369013426501148690) (lf 15772155968) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953443865) (lf 12839492372788972978204) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 12953567408) (lf 128108608659625)) (node (node (lf 82209907356971112272592904) (lf 92368640737296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686309) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 47830836371475) (lf 15301640227) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 103367511432038389123694614) (lf 8389369917)) (node (node (lf 51131384569883) (lf 16913031292) (lf 51131384569883) (lf 51131384569883)) (lf 16845889723) (lf 6376087639) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 14295867589) (lf 893035)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 5436465223) (lf 8389566517)) (node (node (lf 118208171532435) (lf 136350717116456) (lf 118208171532435) (lf 118208171532435)) (lf 93694038668630720082395158) (lf 16711885015) (lf 8255168575)) (node (node (lf 86441664369572614550798358) (lf 136354743648356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187765) (lf 1818840) (lf 3522857))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824421) (lf 13893165191) (lf 16980484269)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 5704933395) (lf 16712130775)) (node (node (lf 84628054252196339615170568) (lf 13087719478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558581) (lf 6376087635) (lf 3514795)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 107598678058756990325784612) (lf 3506485)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 864796144299262110) (lf 9076870068535266394278)) (node (node (lf 9961593105864873598982) (lf 3187075) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 128655344124076) (lf 745551) (lf 974965)) (node (node (lf 6641530511650192507012) (lf 125354929586206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 990910679573217428) (lf 1007675)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 581699) (lf 15638257833)) (node (node (lf 792713258540826760) (lf 13087408144) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992677) (lf 6241755205) (lf 2056403)) (node (node (lf 47832446984199) (lf 16912449571) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025198314593337364) (lf 8191327264458147414166) (lf 139105067049149)) (node (node (lf 85837127537679366701088780) (lf 14227955796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1548349) (lf 6376054815) (lf 3227941))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 14295801989) (lf 1941739)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 7449862223) (lf 2023543)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407757334) (lf 1777877) (lf 1024065)) (node (node (lf 999886538786652302) (lf 136354877866086) (lf 999886538786652302) (lf 999886538786652302)) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3260715))) (node (node (node (lf 11342520453) (lf 3211625) (lf 11342520453) (lf 11342520453)) (lf 792726454291169416) (lf 127008023109831) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11215908654132681342992) (lf 14430150867) (lf 16577650871)) (node (node (lf 84122707067016) (lf 126456051843126) (lf 84122707067016) (lf 84122707067016)) (lf 35737953558569) (lf 14832853203) (lf 3227913)) (node (lf 319523) (lf 35738356211743) (lf 1062977070778040484) (lf 3473719))))) (node (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (lf 55528357437477) (lf 4228341791) (lf 57731273252903)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 15638143175) (lf 16040911055)) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (lf 11879702673) (lf 14698569875) (lf 113643491687329514818043960)) (node (node (lf 118757524668552) (lf 12885450816) (lf 118757524668552) (lf 118757524668552)) (lf 66524279136281) (lf 9224371956933029675162) (lf 3408145))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 4362477601) (lf 66527500755045)) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (lf 4094009381) (lf 1794253) (lf 1007699)) (node (node (lf 1237015) (lf 11274616867) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 48934106488855) (lf 1135045110511911098)) (node (node (lf 837756402579759250) (lf 15435874371) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959840795) (lf 14832738461) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1728707) (lf 136904835899561)) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (lf 15906218125) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 87421443301511) (lf 13087604776) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173668) (lf 66526426882133) (lf 139104060407996)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 35738221977629) (lf 14966972575) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3391845) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241161) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 15771828248) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 14966972559) (lf 974951)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 135801968320663) (lf 2040025) (lf 3227907)) (node (node (lf 18144022470681) (lf 16913358972) (lf 18144022470681) (lf 18144022470681)) (lf 106115557073053) (lf 59930162520133) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 106115691405495) (lf 108203214782563847118798886)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 127557845958852) (lf 16040927409)) (node (node (lf 99516071190661) (lf 98966650126366) (lf 99516071190661) (lf 99516071190661)) (lf 12953460909) (lf 102762974726248130400632900) (lf 136905708339416)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 31339638497305) (lf 68725718556749) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 106115624304816) (lf 1621353597059760168)) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 1925327) (lf 679987)) (node (node (lf 47830836387863) (lf 1597475) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 103367511432038939215151126) (lf 8389615677)) (node (node (lf 981886983952621714) (lf 16643981379) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 139103053652125) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 55531042021381) (lf 1908905)) (node (node (lf 14161191059) (lf 10200834072) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 15906480269) (lf 8121131061)) (node (node (lf 118207768879239) (lf 126455112319016) (lf 118207768879239) (lf 118207768879239)) (lf 103366241058964) (lf 14564384981) (lf 909375)) (node (node (lf 990895282651824268) (lf 126459138850916) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570810909) (lf 14899970264) (lf 3408169))) (node (node (node (lf 92919001325703) (lf 3539301) (lf 92919001325703) (lf 92919001325703)) (lf 89464347826474012186542088) (lf 12027736546106338197510) (lf 15906676941)) (node (node (lf 29138736029701) (lf 10469269532) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 1728595) (lf 7986798647)) (node (node (lf 84626873552489231146975240) (lf 138550545711156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1107986125593821334) (lf 1794139) (lf 3326211)) (node (lf 35736342749209) (lf 139100905971885) (lf 107598678076773038304280644) (lf 3391797)))) (node (node (node (node (lf 106662426886276) (lf 3522881) (lf 106662426886276) (lf 106662426886276)) (lf 99517413531813) (lf 106115691307167) (lf 135805726941383)) (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 127557845958792) (lf 15973843120)) (node (node (lf 117108525670533) (lf 13087522846) (lf 117108525670533) (lf 117108525670533)) (lf 11879653521) (lf 121510599237843) (lf 8389615707)) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 14832853205) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 12953551024) (lf 16712016103)) (node (node (lf 82209907429028706310520840) (lf 98965710602256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12685025453) (lf 1679437) (lf 2023635)) (node (node (lf 47832446984211) (lf 15435874339) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 33537319477269) (lf 117661971955796) (lf 33537319477269) (lf 33537319477269)) (lf 12550824091) (lf 52232909938719) (lf 3326241))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (lf 1035927981531660455) (lf 15369609413) (lf 909419)) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (lf 91277957943850287122137102) (lf 6375989319) (lf 7852564565)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855654) (lf 14564384921) (lf 7449862207)) (node (node (lf 86441664369572614550765582) (lf 138553766936676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557187741) (lf 1802456) (lf 3162411))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 97318121808009) (lf 15503909063) (lf 15906480301)) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605737) (lf 6107619411) (lf 16712130743)) (node (node (lf 84628054252200188107210760) (lf 116560447045686) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 8255135771) (lf 3547567)) (node (lf 10625612834976808796184) (lf 9298010295745849426076) (lf 107598678076773038304034852) (lf 3522869)))) (node (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 860289795624386718) (lf 8781695141208057757862)) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 876635) (lf 958547)) (node (node (lf 7822122132367603810436) (lf 126454441230366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 972894631594852500) (lf 8255135803)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 4228358203) (lf 14832804045) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 680003) (lf 16712016101)) (node (node (lf 96766755192972) (lf 116557896908816) (lf 96766755192972) (lf 96766755192972)) (lf 11611185293) (lf 7315497029) (lf 2056371)) (node (node (lf 84022336846697872777953286) (lf 98967321215016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568007182266614972436) (lf 9076798002144061571222) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 14967070935) (lf 3309861))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (lf 31338833174565) (lf 15369543813) (lf 1958123)) (node (node (lf 15944596496403) (lf 117657945423896) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 7449731087) (lf 991351)) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730988573316399126) (lf 16711885013) (lf 991297)) (node (node (lf 999903581552459926) (lf 138553901154406) (lf 999903581552459926) (lf 999903581552459926)) (lf 139100906021021) (lf 15504023779) (lf 3309867))) (node (node (node (lf 10268844169) (lf 3178861) (lf 10268844169) (lf 10268844169)) (lf 1044931881915957412) (lf 118211393151111) (lf 1957999)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 14698586323) (lf 2039929)) (node (node (lf 972861642219094152) (lf 12214689846) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558553) (lf 14832853147) (lf 3326217)) (node (lf 417827) (lf 4362592311) (lf 1044961022799544484) (lf 3506487))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 4228309039) (lf 61029808365639)) (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 385069) (lf 14564253833) (lf 16040911023)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 8043744303020015894674) (lf 136905708339416)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 1810525) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (lf 810742502202318980) (lf 96716463925156082222497824) (lf 57731273498665)) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (lf 3020201997) (lf 1925325) (lf 1007667)) (node (node (lf 30238247673875) (lf 12080021539) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 52232641372183) (lf 2072701)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254873627) (lf 16980353181) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1859779) (lf 15638241449)) (node (node (lf 82814444134824463330082835) (lf 138548129792016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 13758931085) (lf 8389599349)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 103366241173652) (lf 48934106603545) (lf 1007711)) (node (node (lf 121508719730843) (lf 15772336214) (lf 121508719730843) (lf 121508719730843)) (lf 35738221912093) (lf 1004422578034032798) (lf 3309863))) (node (node (node (lf 9739988966106397196292) (lf 3424613) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 57727112224777) (lf 1630279) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 136349643374616) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 16040714383) (lf 974935)) (node (node (lf 18143619768341) (lf 12080472116) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 1777817) (lf 3252619)) (node (node (lf 18144022470673) (lf 138555109113976) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472877) (lf 55531981545509) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 106115691405471) (lf 108203214755541699262988326)) (node (node (lf 918828892453707908) (lf 3375481) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 118760544960648) (lf 15973843176)) (node (node (lf 117108257235077) (lf 100066161770526) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 102762974726248130400632852) (lf 16712007896)) (node (node (lf 10404368998033204142098) (lf 126456722931776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 51132995575837) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 12953567420) (lf 15638257893)) (node (node (lf 927837191354310790) (lf 3539327) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234829) (lf 1794243) (lf 111830139851395718072385586)) (node (node (lf 47830433718279) (lf 14227767331) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 103367511405016791359471638) (lf 68727732019293)) (node (node (lf 1286173) (lf 16644595832) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 9298154428528259072156) (lf 3178785))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 11953868503918561476612) (lf 16712016041)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 1062970472097415308) (lf 8389566565)) (node (node (lf 118209782161559) (lf 11275165736) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 14564384981) (lf 778303)) (node (node (lf 1302559) (lf 15301697636) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 14899970264) (lf 3424553))) (node (node (node (lf 10268778631) (lf 3359079) (lf 10268778631) (lf 10268778631)) (lf 89464347826477860678582280) (lf 14430101703) (lf 15906676909)) (node (node (lf 46730922074117) (lf 92369446043676) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 5839167571) (lf 7986667575)) (node (node (lf 84628054144109948558278664) (lf 105565330604086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1107989974220062870) (lf 6376104027) (lf 3350935)) (node (lf 18143888220177) (lf 139100905971869) (lf 107598678076773038304280612) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 105015911309471) (lf 131407143297191)) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (lf 1925295) (lf 127557845942408) (lf 15973810352)) (node (node (lf 117110136348821) (lf 116558836432926) (lf 117110136348821) (lf 117110136348821)) (lf 12953460881) (lf 121510330671253) (lf 8389615675)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 16980353243) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (lf 56627600613383) (lf 1597507) (lf 1908967)) (node (node (lf 82209907429036952849072140) (lf 100065222246416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686285) (lf 5436448837) (lf 2023603)) (node (node (lf 47830836371463) (lf 1925155) (lf 47830836371463) (lf 47830836371463)) (lf 93089501971846011145191444) (lf 135804653068439) (lf 114852565098911132447113276)) (node (node (lf 51131384602653) (lf 125358553464916) (lf 51131384602653) (lf 51131384602653)) (lf 16845856923) (lf 6376054863) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (lf 1035923583082487942) (lf 13758931077) (lf 876643)) (node (node (lf 14161240211) (lf 10201096216) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 7449731143) (lf 7852564533)) (node (node (lf 100615985488007) (lf 100067638165556) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407855638) (lf 14564384921) (lf 14093861976347205419070)) (node (node (lf 122606218076311) (lf 15435915366) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472891) (lf 1859683) (lf 3195179))) (node (node (node (lf 92919001325701) (lf 3539303) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 14430036103) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 10469531676) (lf 46732801187861) (lf 46732801187861)) (lf 26941055115281) (lf 5839151123) (lf 16577781975)) (node (node (lf 84628054252200188107194376) (lf 117659958689846) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 104576584825608357357961242) (lf 3383707)) (node (lf 10625612834976808763408) (lf 1564735) (lf 130307497435301) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 1581121) (lf 9076843046387410583718)) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 12175328519692063703106) (lf 958515)) (node (node (lf 7822230220957885309074) (lf 15771877406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959857203) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 120407194820755) (lf 14362894422) (lf 120407194820755) (lf 120407194820755)) (lf 8254890043) (lf 16980353237) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (lf 88859811120685952352403462) (lf 811075) (lf 1908965)) (node (node (lf 96766755192968) (lf 117657408552976) (lf 96766755192968) (lf 96766755192968)) (lf 15906218149) (lf 5167947789) (lf 1859795)) (node (node (lf 87421443301523) (lf 100066832859176) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025196665124454420) (lf 9076770979996205891734) (lf 139105000063196)) (node (node (lf 85837127663781805736280076) (lf 136353669906516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 14967070879) (lf 3326245))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 125908377247941) (lf 1925347)) (node (node (lf 46730922074131) (lf 125354526933016) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 14966972615) (lf 8121147495)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 14564368537) (lf 3162371)) (node (node (lf 999903581552459918) (lf 16643981419) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115557138605) (lf 1053968771944571074) (lf 3326251))) (node (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (lf 8560081976655523119240) (lf 127008023044231) (lf 7449927759)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 14295916691) (lf 8121032793)) (node (node (lf 118757524684948) (lf 15772074038) (lf 118757524684948) (lf 118757524684948)) (lf 66524816023607) (lf 14967070875) (lf 3211535)) (node (lf 811043) (lf 4362592303) (lf 1062975421309026468) (lf 3522871))))) (node (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 4228309023) (lf 61029808136231)) (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (lf 483375) (lf 15638143173) (lf 16040714415)) (node (node (lf 86321931657349) (lf 10603487262) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 1744981) (lf 16712122600)) (node (node (lf 17044376608787) (lf 116561118134336) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 68725718605909) (lf 3490067))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102788) (lf 106115691421873) (lf 66527500754985)) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (lf 7315234853) (lf 1695939) (lf 811091)) (node (node (lf 47830433718291) (lf 12214255651) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 103367511432038939215151174) (lf 8389615725)) (node (node (lf 981886983952629915) (lf 1925187) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 1613893) (lf 2040041)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 15906611405) (lf 8121131109)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 99517749035156) (lf 66526426882073) (lf 1007679)) (node (node (lf 846763051944411276) (lf 136353804124246) (lf 846763051944411276) (lf 846763051944411276)) (lf 33538661785629) (lf 14967087321) (lf 3326247))) (node (node (node (lf 9740061023700435124228) (lf 3457381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 89464347826477860678582308) (lf 56630687948871) (lf 13429788191944845393964)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 1071978770998018190) (lf 974903)) (node (node (lf 13745439023113) (lf 15772057652) (lf 13745439023113) (lf 13745439023113)) (lf 1107989974220161190) (lf 16711884953) (lf 3260675)) (node (lf 35736342749213) (lf 139101174472861) (lf 57731139018789) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 106115691372719) (lf 108203214782563847118569510)) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 127556637982856) (lf 130857723297968)) (node (node (lf 117110136316053) (lf 105563719991326) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 102762974708232082422267924) (lf 2056315)) (node (node (lf 10404369013426501156891) (lf 12885778496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119897) (lf 68725718556701) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 106115624304816) (lf 15638257893)) (node (node (lf 82208726765350394861289480) (lf 85771570872336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 90673421238059478307602444) (lf 1925339) (lf 2056439)) (node (node (lf 47832447000599) (lf 14362001443) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 103367511432038939215052822) (lf 8389501021)) (node (node (lf 33537051025429) (lf 16912449603) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 1826911) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 11953940561512599404548) (lf 1925227)) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 1695823) (lf 8389566549)) (node (node (lf 100615985488019) (lf 15771959336) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 1777879) (lf 8255299679)) (node (node (lf 34636696870927) (lf 15772450916) (lf 34636696870927) (lf 34636696870927)) (lf 95509714830349899919622172) (lf 1818844) (lf 3457321))) (node (node (node (lf 11342520455) (lf 3408231) (lf 11342520455) (lf 11342520455)) (lf 89464347826477860678565896) (lf 15503843527) (lf 16980484301)) (node (node (lf 46732801155093) (lf 98966515908636) (lf 46732801155093) (lf 46732801155093)) (lf 26941189333009) (lf 6107603027) (lf 16712130791)) (node (node (lf 84628054252200188107210772) (lf 12214362166) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9076653868811560468630) (lf 8255152219) (lf 3416479)) (node (lf 35736342732825) (lf 139100905906333) (lf 107598382910851810972958756) (lf 3473717)))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 105015642808479) (lf 9076870068535266394310)) (node (node (lf 9961593105863934074886) (lf 3539321) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925307) (lf 647245) (lf 15839592624)) (node (node (lf 117110136283269) (lf 117658348077086) (lf 117110136283269) (lf 117110136283269)) (lf 7084346957107568115856) (lf 990910679573217476) (lf 1007707)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 14832853149) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 565315) (lf 15638257833)) (node (node (lf 79724123619464) (lf 105562780467216) (lf 79724123619464) (lf 79724123619464)) (lf 15906250925) (lf 6241787981) (lf 2056419)) (node (node (lf 47832447049751) (lf 16643981347) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593337380) (lf 9076798002144061571270) (lf 139105067180253)) (node (node (lf 85835946946058649289785356) (lf 126458065109076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9224227824150620029082) (lf 52232641437727) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (lf 1035927981531652230) (lf 15369674949) (lf 1007723)) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 5302181903) (lf 7852433461)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 93696104703966975552176150) (lf 136903762043033) (lf 1024121)) (node (node (lf 855771350710796430) (lf 15772467302) (lf 855771350710796430) (lf 855771350710796430)) (lf 103916399665309) (lf 6913040483) (lf 3244331))) (node (node (node (lf 10268778629) (lf 3178857) (lf 10268778629) (lf 10268778629)) (lf 128104984289417) (lf 15503777927) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 13087506460) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 6107586579) (lf 16577781943)) (node (node (lf 84122774184073) (lf 125356540198966) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136309) (lf 14967087323) (lf 3178761)) (node (lf 303139) (lf 4362592315) (lf 1062977070778040516) (lf 3408183)))) (node (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (lf 99517413499013) (lf 35738356260897) (lf 9076870068535266164902)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 1695949) (lf 974931)) (node (node (lf 7822230220957683957892) (lf 136350046027806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 990910679573102740) (lf 16980598971)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 4228341811) (lf 14832803997) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 1614019) (lf 15638241449)) (node (node (lf 96766755176584) (lf 125353990062096) (lf 96766755176584) (lf 96766755176584)) (lf 12684992653) (lf 7315628109) (lf 1859763)) (node (node (lf 100615582834835) (lf 105564391079976) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593222676) (lf 9076798002144061472918) (lf 139105000063164)) (node (node (lf 85837127663781805736230924) (lf 138552693194836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 14967038159) (lf 3162407))) (node (node (node (lf 22541129293829) (lf 3342691) (lf 22541129293829) (lf 22541129293829)) (lf 57727112241189) (lf 125907840311429) (lf 2056427)) (node (node (lf 29139004465171) (lf 126454038577176) (lf 29139004465171) (lf 29139004465171)) (lf 11745419407) (lf 16040714439) (lf 8121147479)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 135802505322663) (lf 16711885013) (lf 3187075)) (node (node (lf 999903581552427150) (lf 16644923512) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115557138589) (lf 1876069) (lf 3522861))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 1044928033423917192) (lf 8486466157489704943750) (lf 7449927727)) (node (node (lf 117108257235091) (lf 10469859356) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783057) (lf 14698602707) (lf 8121032761)) (node (node (lf 972861642219094152) (lf 136351656640566) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772715033) (lf 14698569883) (lf 3244303)) (node (lf 1351717) (lf 4362592287) (lf 1062977070777794724) (lf 3359035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279e1c9837d1279 0xd961b286b506d9 0x14aa1b6c32706d1 0x15427349e989da) (w 0xb6c0d585c303be 0x123a4f5c29305ae 0x1dc00949ed8c72 0x227c43149ef80da)) (q (w 0x14bc34f852893e3 0x14be07783388a53 0x210a34fc31b0dae 0x229c3fa49f3914e) (w 0xd4a4fbc78d13eb 0x83c1458405045a 0x1d7c3b287b50fae 0x1b9c002875d0ec6))) (q (q (w 0x4bc2a2816e93f3 0x27f64f9878c93f7 0x1aac29549ff8a56 0x1ae428c4a018d42) (w 0xc6c1aa4a038e7a 0x4a503c137140b 0x2292504c0fd0216 0x4040e34a0b914e)) (q (w 0x50c0094a0d8326 0x4dc2964a0f827a 0x14e4359853e9423 0x14fe2df846d0a73) (w 0x45c509c4590a35 0xce250bc6b9142b 0x19a44b04a1981ce 0x1cf44f24a1b92d6)))) (q (q (q (w 0x10342098298943b 0x28862eb8608943f 0x288e2b2856311c9 0x1c32512c10f0a31) (w 0x229c41b464d8c9a 0x227c4064a279086 0x28a6513850e901b 0x1b242a18a2b8a4e)) (q (w 0x22143564a2d89da 0x22443f648858eea 0x28be4fa87e88fdb 0x28c649e864d12fd) (w 0x20e2519c8a90ea9 0x19144c54a35913e 0x19a42fb4a37927e 0x28ee1bb833a9473))) (q (q (w 0xcd4212880d0fd5 0x15cc1d28190901b 0x15ce37c8368874b 0x20ea51ec4730a79) (w 0x14443cf883b9122 0x114428b4a3f837e 0x86c4e782989483 0x11d429c4a438426)) (q (w 0x28b636f8a2c948b 0x4ea523c8a71015 0x1fb419f413b8f16 0x2034212869d101e) (w 0x2036323870c8f17 0x10ca407c3050531 0x1fd41a94a498622 0x28ee18d8a3a9497))))) (q (q (q (q (w 0xcd619f869d0669 0xcfe4a2810f1275 0x1e82526c6690e85 0x216441847718ee2) (w 0xa2c24e87a18fb6 0x29463788708949f 0xd12529c6f30e11 0x295e0828a558656)) (q (w 0x1d0252cc1050025 0xee43a04a5b87c2 0xa2c3b687dc94bb 0x297e27c85188fbb) (w 0x1d02530c6a90be1 0x1c7c14c4a6387da 0x299e158829894cb 0x4a534c89f0fd5))) (q (q (w 0x19bc3a14a6b935a 0x1fc2537c5ab14db 0x29ce41f8a7190b6 0x220c41e4a758676) (w 0x17c42878a7790ce 0x29ee197801294f3 0xd9253ec3ed0689 0x216c41f4a7f847e)) (q (w 0x2a063308742907f 0x2912541ca35111d 0xadc14c4a858b76 0x2a26453886c950f) (w 0x75a545c6690d19 0x1aac2874a8d8192 0x1f6e3ed828a951f 0x2a4631c82490501)))) (q (q (q (w 0x1a22549c5a514c5 0x130c3464a9589be 0x11dc53d836a952f 0x12c253dc2470dee) (w 0x174c26e85770982 0xc442184a998ba2 0x19c418386969537 0x2a7e3ad88d2953b)) (q (w 0x1fac1aa876f0fed 0x1b2c51d83770636 0x4240c1476f8dc2 0x244e48980129543) (w 0x29f2551c6f906d5 0x4fc0094aa5864e 0xc441404aa78292 0xf9c2194aa98c96))) (q (q (w 0x1fb63f688a09557 0x2962556c8911141 0x1bbc3824a59822e 0x2abe03d817a8e0b) (w 0x10a2558c07b0301 0x1f2a559c2dd05aa 0x2ad613387eb113e 0x17ea55bc1070305)) (q (w 0x1c843614ab988ae 0x100c204828a9577 0x2af644587628807 0xa6255fc0050fae) (w 0x20b2560c3d907d6 0x2af624e8005157a 0xd1a561c6ef0e0d 0xc6c19b4ac5843e)))))) (q (q (q (q (q (w 0x2b26445882c958f 0xd4a565c327068d 0x1b9c1b88acd8636 0xf6c1f78298959f) (w 0x1dae3b6876a95a3 0xa623b6c32b01ad 0xd1c1a284150572 0x1b0a569c32706da)) (q (w 0x111c2fb4ad5865a 0x216c4254ad78a16 0x295256cc7fb1097 0xcb414c4a558202) (w 0x2b760888aa495b7 0x10b2567c3fb159d 0x1bb42934adf8816 0x2b8e1dc842e95c3))) (q (q (w 0x1a32570c4ed15c1 0x281a572c695056e 0x2b9433c4a078dda 0x2b641ab4ae78d1a) (w 0x1e563b9879495d3 0x10cc21883e3143d 0x2bb607488ee95d7 0x1241dc83b1141)) (q (w 0x292a3b1c7650ec6 0x13fc55d47658eea 0x93456d83688eeb 0x2aee19383429497) (w 0x1ff23e8c7730fa1 0xcac00947fd8ee6 0x2bbe121829895b7 0x3bc1ba831b0675)))) (q (q (q (w 0x1dce3b987f295e3 0x2aea3f9cabf0515 0x1f5c1454abf8442 0x20b6416849c95e7) (w 0xa6257ac3d10531 0x264447983e907ae 0x1fac44f878e87af 0x2bde01983448fd7)) (q (w 0xcea57cc2b90689 0x2bb257dc6d701de 0xc641a44aed81de 0x2bfe33b85f895fb) (w 0x2c06373812906b1 0x12581ca350f1d 0x2c023aec75f0eba 0x220c3e7475f880e))) (q (q (w 0x2c164fe852c8f9f 0x13b4376812f13f6 0x2c26208842c960f 0x2c2e2868b0302dd) (w 0x2bea586cb030a19 0x1b0a587c1f703f6 0x111c28545038a06 0x25b41c8893c9623)) (q (w 0xdec1bf893e9627 0x22443c84b139626 0x2c5619683b68f23 0xd461ac86a106a1) (w 0x210a1acc12b1219 0xc6c1ab4a47948e 0x2c6623085fa962f 0xce2075c0eb02e9))))) (q (q (q (q (w 0x29c634c879314e2 0x1b0a58dc4610a3d 0x24fa58ec4fd065e 0x1c3258fc96d048e) (w 0x229c3e44b218ad2 0x13e429d4b238fea 0x2c9e16f80aa964b 0x2bd2594c07f0305)) (q (w 0x3442824b2b87ba 0x2cb651783388a0b 0x146a597c7d104cd 0x229c4304b3189f2) (w 0x1aa42f647f58fea 0x2b1457a4b338676 0xcc0094ac5868a 0x2bd655d8345018e))) (q (q (w 0x89a583c545160d 0x10cc0888b358562 0x2cde1ef83450686 0x203259cc2b10865) (w 0x158c3844b3b8ac6 0x2cdc08d4b3d8de6 0x2aec01980c70442 0xc9c5958299068a)) (q (w 0x26a428286c2966f 0x2cdc32f84af0cba 0x103c38485510ab6 0x141619386f30816) (w 0x2cfe29686a70c11 0x10c421682ff1655 0x2d0e31d87069683 0x173a528c55114a1)))) (q (q (q (w 0xac41a14b458b0a 0x2d1e15b873f0d76 0x10c25a4c221143d 0x29c0ee4b4b8602) (w 0x164c2e384b10352 0xf7c28d851d0b36 0x2b141a280370526 0x2b160098a59068e)) (q (w 0x7b446183150861 0x20e444f878f02da 0x2794367858f0a1a 0x2aea5a6c0e907c2) (w 0x2f257bc32715ee 0x18c46182ff013e 0x2cac4818b4d00b2 0x13b42a28af707be))) (q (q (w 0x1acc0098ac5137a 0xd9c091814f02aa 0x26b44ef841106ca 0x21142954ac5864e) (w 0x143441c889f0b72 0x240c367858f01d2 0x4ac1f083df13ca 0x287257bc54509da)) (q (w 0x17b428685850e5e 0x27442eb86250da6 0x7fc15e822101b2 0xc9c3578abb068a) (w 0x2d362c7850c943b 0xdaa5a7c30b0865 0x20dc4308a1d166e 0x16e42958843114e))))))) (q (q (q (q (q (q (w 0x10b4205840f0532 0x141c276854515ee 0xc9c4ef816304b2 0x2b1448f812b0dd2) (w 0x2e44614a1d9326 0x74c02c8063011e 0x22443c687a702da 0x210e4218847114e)) (q (w 0x1d54423c67b0d25 0x111c24646a38d46 0x21840b685f100b2 0x1a8c45288a70f1a) (w 0x210c295869b0ab2 0x175c2dc812b0dd2 0x62c52746a38c4a 0x8bc25d88438312))) (q (q (w 0x9a42f885ed03a2 0x20543e488610f56 0x1d5445288ad114e 0x16744f287110d9a) (w 0x1a2426784e10b92 0x24dc4d589df13ba 0x1a4c4ec86250bae 0x15040b4884713a2)) (q (w 0xaec2dc89d10d46 0xa6c15e82b10442 0xfd4205840f0532 0x4ac4ec86e913be) (w 0x78c06c8abb03fe 0xc9c1a281151206 0xe2c4b4837f12fe 0x115c2464169872e)))) (q (q (q (w 0xac411386a38ab2 0x5a41b280490856 0x2aec1a28a59022e 0x247c19389ad04b2) (w 0x25a41bf897f158a 0x146a0b4c3970716 0x1a8c22b804914b2 0x1e8420146a38ab2)) (q (w 0x1e860438085093a 0x1e840db81cf015d 0x227c44887830f3e 0x96c2f8886310ca) (w 0x1824305875508ce 0x16e4374886d114a 0x1d8a0e7c6250bae 0x100c0dd87d7030e))) (q (q (w 0x224445487550e5e 0x80c104860b10e2 0x21842f885eb04b6 0x15ac0e788a70f3a) (w 0x1a1c46184b100c6 0xc0434988470172 0x111c2288679011a 0xe4024804f091a)) (q (w 0x277406c8a59022e 0x24dc4d589ad13be 0x240c0f1838b12d2 0x1b342eb85590e22) (w 0x27942dc89d10c4a 0x73e1cb89d90dd2 0x96e28d8459044d 0x156435181cf068e))))) (q (q (q (q (w 0x103c1b283670d66 0xf841ef8b2b07ba 0x28744de81690772 0x277c12c8ac5123e) (w 0xc9c4ec8993135a 0x2cec4bf838b12d2 0x2aea0b4c37f072e 0x2cac14c81cf843e)) (q (w 0x54c205840f14d6 0x1be41b5836702b6 0x25fc1938169138e 0x2cec4ef899312d2) (w 0x5a61bf83970716 0x56c0a981cf14d5 0x103c14c8b2b06d6 0x1bdc1b3840b13be))) (q (q (w 0x156459b421f864e 0x1244ef86350926 0x10440b180c702be 0x103c1b58259043e) (w 0xc9c37b83670816 0x103c59583451326 0x25fc19386f706ce 0x87e4ef899312d2)) (q (w 0x100e37786330e0d 0x14da2b5caad10c9 0x100c10f46338b7e 0xdfc1cb838b02d2) (w 0x10b416a8b2a82d3 0x2ce455d421f8862 0x1bbe59586a38532 0x2cc2397c2dd0816)))) (q (q (q (w 0x16ec29b47838a96 0x140429e47d789fe 0x29aa431c6f902a6 0x184434b486582a6) (w 0x277c39746118d26 0x1cbe1cb838b12d2 0x57e0af80c70689 0x87a436c2d50861)) (q (w 0x29aa10fc99313be 0x21b412a48a589fa 0x289c2864aad84b2 0x2acc4c94af793d2) (w 0x2d462dc89e89673 0x264c4b4872f043d 0x1cbe0b483970716 0xb545a9c2dd0861))) (q (q (w 0xf844f18b2a96ab 0xf4c1f1829896af 0xf8e185829887a7 0x1cba586cb0d02d9) (w 0x2d54129472f967a 0xd0a129c2591626 0xa3c1948b55844e 0x25fc201825296b3)) (q (w 0x5a4397837f072e 0x15dc26e85c482d3 0x1cbe2b1870c84a7 0xe5c5adcb3b12fd) (w 0x15c1b54b5d86fe 0xcc5354b5f80aa 0xc9c1a28abb018e 0x19f433f8a4e96c3)))))) (q (q (q (q (q (w 0x103c5958b6096c7 0x2d7c4ef836706d6 0xe5c5ae8b3d064e 0x1cd4330869296cb) (w 0x2d3c14c4b678e22 0x277c595821f0816 0x88c4524b69849a 0x156422b83470a36)) (q (w 0x1a9c30648a594b2 0x954207821e8d4f 0xc9c5af825916d2 0x2d941cb8b5d167a) (w 0x20ec5b3421f82d2 0x240c367858f0a1a 0xee41f083df13ca 0x95416a82e11672))) (q (q (w 0x2874276854500ae 0x28ca5b2c9d904b2 0x21c44f288910e22 0x175c31286090e7e) (w 0xaf415889d1108e 0xa645958abb0442 0xfd4205840f0b72 0x277c5628365123e)) (q (w 0x2d944de4847967a 0x28ce22080d914b2 0x96a52cc037044d 0x96e1a38559114a) (w 0x96c4de80e916c9 0x2ce41ef89031466 0x211c02b8255051a 0xc9c220846504b2)))) (q (q (q (w 0x2cf44e38b3d13b2 0xf7412d89bc908f 0x1545b08a1d1466 0x27644e3884706c6) (w 0x1acc36c86f70df2 0xc9c59e821f0d5e 0x2d74220839704b2 0x2cf45ae416982d2)) (q (w 0xe5c1c5816912d2 0x87e2ed861882d3 0x264c12dcb3d1625 0x5a612c839702d2) (w 0xb7412a804b0301 0x14b21b1c36b06d2 0xac1a34847944e 0x283c452c10b0306))) (q (q (w 0x1d54352835a941f 0x224444188a90ff2 0x28221adc87110e6 0x604454c17d00da) (w 0x28ce2b3880c943b 0x2b1638686fb1445 0x10c4219840f07a5 0xa641e98ade9627)) (q (w 0x2b7e589830b0602 0x2d3a59cc3011655 0x288c3844b4f87ba 0x2b163238ac496bb) (w 0x182a5b2c5a10ba5 0x62c2ba435b86b6 0x20ee41d873496cf 0x80c39a856b0bd9))))) (q (q (q (q (w 0x17aa2b5c6cd0cca 0x5a45624b6994ee 0x2db60c581ba96d7 0x1e725b7c6610e7d) (w 0x2d9c0dd884f114e 0x287a3cec4f30316 0x2dc621684330616 0x1742439c88310e5)) (q (w 0xf342b54b738b82 0x2dd62df85d08ad7 0x17325bbc5a30ba5 0xd9a5bcc5bb0b2e) (w 0xc2c12a82990816 0x13843444b7b8602 0x9525bec5d10d26 0xd9c1b482d50292))) (q (q (w 0x2ade03b8ab696ff 0x61c04880930fe5 0x7940e881d30312 0x2e0635287548123) (w 0x2e0e4e485b91241 0x219a5c2ca730a21 0xa40be48679106 0x287c4364b878302)) (q (w 0x287a5c4c3dd1656 0x2e2e21684330612 0x287c17f809f05d1 0x2e2c1ee8b2b1712) (w 0x2e2635d834485d3 0x143c2c280d90e82 0x2dbc2f94b8d8a16 0xd2c1a281ff0d76)))) (q (q (q (w 0x102c20783e296df 0x2e3e21683e38866 0x2e46589830107a5 0x14b25c9c24d06cd) (w 0x1d5c47346a78d4e 0xe3446783e1172b 0x27cc4464b9791ca 0x2344207842c9733)) (q (w 0x169408d4b9b8702 0x1c00687410b3a 0x2e7e2058298973b 0x2e525d0c195076d) (w 0x1abc1a28b9d973a 0x233c1c088d1064e 0x167459b4ba3871a 0xaf43ab88e70e86))) (q (q (w 0xe3446782591576 0x238c14c838111a2 0xd9c1b5840b1736 0xe0446883271746) (w 0xd9259bc38d119e 0x239a57ac32715ea 0x2aec15e87570e7e 0x14840af4ba38d5e)) (q (w 0x54c0e7801282bf 0x2e8c1b5815f11b6 0x2bd4208840b0532 0xc9c47188d7166e) (w 0xe34467838111a2 0xc2405e415f9736 0x2bd62a58b24839f 0x234420588e30d45)))))))) (q (q (q (q (q (q (q (w 0x2e6c1c688cf0702 0xd2a351c8e5172e 0xdb2592c0290056 0x4c59bc6f7018e) (w 0x1abc5ce4ba384aa 0xcc5d1805306da 0x57c3518abb068a 0x23441938b971736)) (q (w 0x23941c68381119e 0x5a412c88d711a6 0x2a0c286415f96d6 0x2d5c3ab89de82d3) (w 0x10b421882d51656 0x1b1436489be8d47 0xc9c0258250972f 0x6025cdc34502f2))) (q (q (w 0x2e6c504804b1446 0x277c59589ad04b2 0x14c1284b9b85ba 0x1cfa1aec2dd06ba) (w 0xec45ac8b9d8cd2 0x26045b8841b1747 0x94459580070eae 0x2e9612c82dd12fa)) (q (w 0x197c32c873f13c5 0x2aec21982b10532 0x2ea63ab8ba796ae 0x2e6c1c08ba50816) (w 0x96435182dd06ba 0x1a8e3ab89c886bb 0x2ea25cdc757137d 0x1bba5d2c40b081e)))) (q (q (q (w 0x1bbe207840b13be 0x276a5d4c75713a5 0x18b44e84bab8eae 0x2ebe3ab8980975b) (w 0x2ec64ef838112f9 0x10cc533c2d714cd 0x2ece1a2834b0652 0x77a5dac3b11739)) (q (w 0xf845d74bb78146 0x102c3928ba69773 0x43c28d4ba7881e 0x10b41f089b09777) (w 0x2e941b28aa70eae 0xa625d2c327114a 0x42c16b8b471746 0xf842168bb30866))) (q (q (w 0x27925dec9811747 0x9645de83811746 0x2e8e20e8b6b1762 0x2b6e1a28b2515b5) (w 0x12342bb84c10b59 0x1c945dec5d10ba6 0x2f0635f8342977f 0x43c5048055177d)) (q (w 0x26b40c08aa10306 0x227c4228b509543 0x2cd41a548399072 0x2dac2b28aa0966b) (w 0x1afc1a34aa1883a 0x2efe16d843096a3 0x1a4c2e984c70cf1 0x2f0e180843105ca))))) (q (q (q (q (w 0x2f1639283dd1656 0x2f142198b251669 0x1a5259ac17704b2 0x132c0464bc58c7a) (w 0x10c41728bc4978f 0x1dac0024bc98602 0x6fc04288428ed7 0x2caa042c1e50376)) (q (w 0x12459a8adb1792 0x2dac4d68bb102ee 0x14e20bbcaa1083a 0xf340424adb8b76) (w 0x74404a80931086 0x7943cf87a703a6 0x26b40bb88a8810b 0x1594550841d16d6))) (q (q (w 0x13b441c8b4c8127 0x24a0bbc543012b 0x2a9a049cba30eae 0xc9c0be83cd914a) (w 0x12c37783648f4f 0x42c5048aa70302 0x15944d687a7135a 0x1bbe049841d16d6)) (q (w 0x2dac0b1835d1749 0x1bba1aec093083a 0x2e9c21646ef8eae 0x1bbc1ae89e507c2) (w 0x159420e8b6b0126 0xa6452989de8127 0x10c41e883dd081e 0x2caa1aec2eb0866)))) (q (q (q (w 0x1bbe2198431081e 0xd742b387a793be 0x278a1aec09305d6 0x1bbc1f088398eae) (w 0xd7404982eb0866 0x2cac5e48bc286bb 0x283a454c3dd07c2 0x277c20d87090d6a)) (q (w 0x10c445482951352 0xbac1ae843307a2 0x26b44f748a98126 0x5f407e81811413) (w 0x58c51188a91466 0xbac5dc84329153 0x24c1ae88a90702 0xd761d484188127))) (q (q (w 0xd1a20cc7591325 0xb841b348a98446 0xdb416e836a941f 0x1c7c14c8aa1864e) (w 0x2a9c50e4b358d5e 0x25fc19389ad114a 0x2dae049899306f2 0x182a5d1c7571329)) (q (w 0x1bdc5c94ba58bae 0xc9c4c283cc974f 0x2dac1c9838112da 0x1bdc1b643cd8126) (w 0xdb4550835c9773 0x2be657c834686bb 0xe4c4c283cd1439 0x582049c09316d6)))))) (q (q (q (q (q (w 0x24a004c009000e 0xe044b64093901a 0xde44bf43cd9326 0x204a1e6c3cd0726) (w 0xb7c0ef4813902a 0xd9250ec41706ca 0x15940494b6b85aa 0x2f0e2eb860c8127)) (q (w 0xd725e4c1631445 0xc9c1a28aa115a6 0x2f2e15e874286bb 0x234417588e30ddd) (w 0x57c1cb838111a6 0x2842734bcd8126 0x2f3459e8992979f 0x2f4e22b822697a3))) (q (q (w 0x10c25eac3470a36 0xbac12c87a70a0a 0x2f445e6809302be 0x1e9e31a84928a0b) (w 0x2ab25ebc2eb0855 0x2a841b286f70496 0x92e4ef8b2b081e 0x92c4ef83e317ad)) (q (w 0x57c2828bd1167a 0x25fa0afcbcd0126 0x10c2125c8e506fe 0x2cec12543e3943e) (w 0x57e0498bcd02be 0x2d72125c05306cd 0x23941bc88d10de6 0x24c0af83930722)))) (q (q (q (w 0x57e44888708127 0x1b142a184ed1699 0x14162b38a5286f3 0x2d2a438c59d0a31) (w 0xf941ea8299081e 0x259c1c98957155b 0x25aa5a5c093071a 0x24c5a58b5d8eae)) (q (w 0x12c0094b4b871a 0xf941ea8298979b 0x14f4026801297a3 0x2f6637c86c1065e) (w 0x259c1c98b8f12ad 0xe4e5a58093071a 0x2d2e0c08b871799 0x12c431847304a9))) (q (q (w 0xda41b5840f1696 0x5340c08b8717b2 0x27925a5c6f90aa6 0xe144c989df155a) (w 0x2f361c9809312d2 0x2f6636b80f51699 0x2f6e146829307e5 0x13b44f48a2717b1)) (q (w 0x17441298bbc944f 0x277c5c889ef0ba6 0x141c09f8521135a 0x240a129c725028a) (w 0x94c2a08a271722 0xe144c989df179a 0x1b94091809312d2 0xe4c0a2891f0b72))))) (q (q (q (q (w 0xe144c989df171e 0x289e1c9809312d2 0x1a4c20582c10531 0x2eb43464b918862) (w 0x1cd41348661040e 0x2276368889d0f92 0x2b9c5d6c5db0c2d 0x1e842798b66977b)) (q (w 0x2442048843037a 0x1e7c39a86650cc6 0x9a43e688911142 0x229c10387a5109e) (w 0x1884316889d13a2 0x2dec1b3822b177a 0xacc21383f3065a 0x13742708b9105d6))) (q (q (w 0x277c4ee82590ba2 0xe144c989371356 0x7944b483cb0da2 0x1c442dc84cf1206) (w 0x2e3c0498bdb13ca 0x25a41c2899313be 0x166c2c984b10126 0x147c2c2859d0b3e)) (q (w 0x164038802d1186 0x26f42ae810d0306 0x2a9c48f8015144e 0x277c09181450292) (w 0x10c2038c393135a 0x1842134c40f16d6 0x102c21382990582 0xcbc1b4836b06c6)))) (q (q (q (w 0x9a41e98507023e 0xfce5c3817d13be 0x13ce4de80ff13dd 0x9640be818107e6) (w 0xe144c98071135a 0x15941c9809312d2 0xfce2768af680e3 0x264c4ef8071171d)) (q (w 0xe4c0498969070a 0x1e7e1808bd080e3 0xe144c989df13ca 0x10c4129809312d2) (w 0xd841c28993085a 0x24c1c9896900e2 0x1e86016851a84a7 0x1acc3e6c10d0306))) (q (q (w 0x224412989bc9123 0xe4c03889ad154e 0xa641608b7c84a7 0x9541b2840b084e) (w 0x277c1e9811f001a 0x2e3a08fc50704d2 0x47c279489193be 0x1bdc4d682591122)) (q (w 0x6040be8b8700e2 0x25a41c2899304a6 0xd92038c3930126 0x1594038411f8822) (w 0x1c45a589c680e3 0x26b44b483851326 0x14141c9809304b2 0x94e40a87aa80e3))))))) (q (q (q (q (q (q (w 0xe4e4b4838112a9 0x13ce1c6837312fd 0x24c40683938726 0x24c03883930ace) (w 0x233c1cb896880e3 0xe341c588e48727 0x25521c9c3930f57 0xe4c467837f167a)) (q (w 0xe4a448c09300e2 0x22441c58093158a 0x11dc3d3407180e2 0x127456488188127) (w 0x29641a347a7889e 0x280c36086710cd2 0x15742ce8a250a3e 0x4dc4c04891821e))) (q (q (w 0x2ce45c7489d9242 0x1adc2fe48a18dde 0x196439f49ad8e7a 0x10b41a28bb30d76) (w 0xaec11349ef87c2 0x1445934a27805e 0x1c8e32f872294b3 0x11fa344c65b0d11)) (q (w 0x11142ee447f8882 0x118e21f84628bbb 0x19e229fc54f0a7d 0x196c54a46798cb2) (w 0x2a9e379836c952b 0x199a562c6f30e0d 0x7e411c46678ca2 0x8f60fc823c8473)))) (q (q (q (w 0xc9211dc1f90475 0x10dc227432583f6 0x11ae21c846a889f 0x1a02226c4370899) (w 0x19542ec46818ca6 0x83e0fb820e8bb3 0x1a7a108c1f70421 0x1b2c51d469f86ea)) (q (w 0x2a460378a909477 0x2d32564c6d715e1 0xfac5a34af18d9e 0x2a6621f8a9895ef) (w 0x29ea525c6f71495 0x16cc3ce4a7b8882 0x1e763298b628b67 0x2b4a16cc2d913d5))) (q (q (w 0x1bac1ad49eb9542 0x27e60fb89f886b7 0x123b4c7690009 0x1d9c00247618ec2) (w 0x3163c380c4800b 0xa2a3b3c7d30515 0x1f6414547878faa 0xabe3ef82ae8517)) (q (w 0xc92169c7e105a5 0x1f9c19247d38fca 0xe9e3ff83a6864b 0x12723eac8290939) (w 0x20bc24e47d99056 0x1f86418849c8fbf 0x15d224ec8330939 0x217c2ec4575909e))))) (q (q (q (q (w 0x176642e85d88fcb 0x1ab23f3c8870d59 0x229c3d246ad9112 0xe9e45383a68f4b) (w 0x1f9a2bac8a70ae9 0x220c16947e7913e 0x1e4e42d879285a7 0x3123d4c85b0f51)) (q (w 0x20543d140c590b6 0x1e1640a87848f47 0x1efa157c815055d 0x22643b347bf9132) (w 0x1f5644c87d48ecf 0x1d823dbc89b0f6d 0x226c3c347619136 0x1f6644d87d88f0f))) (q (q (w 0x1ee23bcc88b0ef1 0x222c3e147b99116 0x1ffe44588188f87 0x206a40ac88b1045) (w 0x21fc002481990fe 0xa2e43f828a800b 0x20723efc87f0fbd 0x2164412481b90b2)) (q (w 0x208e42c8854903b 0x1f823b4c8590ed1 0x20243c047e190b2 0x1ef640487bc8f03) (w 0x1f1a3cdc8090f35 0x20243bd47c79012 0x1ece40487b28ef7 0x4a404c9a90025)))) (q (q (q (w 0x110c00944a7894e 0x10fe21f80128887 0x4a412c92b0025 0x11040094435886a) (w 0x111622280128883 0x4a250c4a10025 0x250c00944ad895a 0x20ae4d080129053)) (q (w 0x4a417c9990025 0x26c40094831930a 0x213e4ce80129067 0x4a42ac9710025) (w 0x235c0094859934a 0x21764ad801290b7 0x4a42fc8b90025 0x44258401391ee))) (q (q (w 0x2e00584b08023 0x1f92007c00f0961 0x7f42ec44b183fa 0x1f9652583648bb3) (w 0x2cca16cc00d05b1 0x81c2f9487f840e 0x81c53083369107 0x24e0368092910f)) (q (w 0x147c27e84590885 0x1fca444c59d0a32 0x814445c31f063a 0x125244cc3350672) (w 0x89a44dc63d08ae 0x227e1a38af90056 0x1b5453489f1110d 0x3c0088a6a910f)))))) (q (q (q (q (q (w 0x17b2453c9df0016 0x116c24a48b993e2 0x4fc21f48d78c7a 0x4fc53548f78292) (w 0x1bdc30e492b8292 0xd524adc2471287 0xc1c1f849718ffa 0x1d0c39e86970e3e)) (q (w 0x281a4c2c63f0cd2 0x124a4ccc40706ee 0x1b1c4da499d8c96 0x12ec52749a18d92) (w 0x17b42f886510542 0xc9c10c8346934b 0x1b7c2a189e89353 0x1b1436389d29363))) (q (q (w 0xc6c5968a069497 0xfe61fc837114c3 0x2b4e0a4813f1051 0x10b417f8309173d) (w 0x103c2184b338866 0x2ccc5e882ff1673 0x2d2e0198342968f 0xa645a6cb590652)) (q (w 0x10cc2168af705ae 0x205c2264b5993de 0x2d9e51381ca96c7 0x13bc55e4b6b8696) (w 0x2a3c19c4b7b89e2 0x2992547ca69146a 0x29963a18741056e 0x2df611782350fe5)))) (q (q (q (w 0x89a5acc3e116b1 0xd0c1a28033057a 0x2e463a187410d76 0x2d361948b4d0689) (w 0xc2618482ff0531 0x2e925cfc6b90a79 0x13042314bb38466 0x1c7c1948ba0977b)) (q (w 0x99a5e6c42f0612 0x230a5eec1f903ee 0xc225efc9df0612 0xd5245ac8b512fa) (w 0x4960928be18646 0xd525f1c5851501 0x13140464be58d56 0x2f9e119860c898b))) (q (q (w 0x45c21a4be98bae 0x169c5204beb820a 0x2fb606d87688b4f 0x2c00780111061) (w 0x2fc6118835697df 0x24c25f9c4110851 0x2fd60fb81fd0bda 0x29125fbc12906a9)) (q (w 0x282c3c64a4582ae 0x2fee1fa842e97f3 0x142a432c15b10c9 0x199a5fec43b086e) (w 0x2ffe32887d510f6 0xbe617c87670fc5 0x14da3f1c40106a5 0x199a600c6f508e6))))) (q (q (q (q (w 0xc843f14c038542 0x11343b5881e8fc7 0xd12602c4370046 0x7fc57e4c07864e) (w 0x302632a85ec95fb 0x302e32d82e11581 0x30360ad81531065 0x303e16482c706a1)) (q (w 0x30460fc81f704d5 0x2e92609c0430c19 0xd22165c2cb058e 0x3b40ba4c1587c2) (w 0x219c4494c1780c2 0x1b742eb87030bda 0x13643044c198d8e 0xf841ef890489b3))) (q (q (w 0x30761f08c069837 0x225a609c0411825 0x1c0c0b98c1f8f2a 0x308e1f08aba9843) (w 0x309625c84bf0be5 0x1d02613c671143d 0x30ae1a48c298d76 0x306c1a54c2d87c2)) (q (w 0x12fe25f85ea985f 0x30c636e85d71825 0x30225e1c6dd1785 0xdc21f46518ca2) (w 0x30ce33882269813 0x20aa61ac02104d5 0x30de0058011001e 0xdb261cc6dd1749)))) (q (q (q (w 0x45c4194c3b8df2 0xcc5e58226987b 0x2fba5e5cc1d1846 0x4a41ab4bef9322) (w 0x1c0c4398892987f 0x310e00884409883 0x1a5a622c71f1741 0x1f6a613c42f184e)) (q (w 0x1862176c2ed05e6 0x213a623c685049a 0x2714008800b001e 0x3126207842a938b) (w 0xcac0828af917a9 0x56c29e4bd5942a 0x142a625c6f908ea 0x1bac5d94c4d89de))) (q (q (w 0xf7c08a8c06989f 0x314e18a842898a3 0x1832613c315184d 0x175c3128bb309aa) (w 0x30025d9c2330dd6 0x1d7a600c54d09f2 0xa624fbc17313ee 0x1c7c30e861705c2)) (q (w 0x1d0c3a086710d6e 0x315e34188a698ab 0x124a4fbc12913ed 0x1d5262cc63508e6) (w 0x229a62dc6a50cf6 0x1c7c39f4c5d94de 0x3186342861e98bf 0xa6456086710e7d))))))))) (q (q (q (q (q (q (q (q (w 0x21d63fe887498c7 0x5aa3b2c7650f91 0x1e440b54c658f26 0x2d041728b2a8f23) (w 0xa62174cb8b05d2 0x23025c5c30b0602 0x11d46214c67862a 0x4142204c4388da)) (q (w 0x31ae22a849498d3 0x187430b82e104a1 0x177632e85dc98db 0x31be249802d0915) (w 0x146a638c4630915 0x2d2c1a24c73820a 0x11d40ad85389697 0xc0c04f80ba98eb))) (q (q (w 0x2e4e20b8b9298ef 0x1cfc5a58c330685 0x2bc2619c6af0d6a 0x2844534c7981d2) (w 0x31f65fe899698f7 0x21a6434883f0a15 0x2fc04d80891061 0x1b241f94089817a)) (q (w 0x1bc42ab870898ff 0x32062af880c8aaf 0x2ec05e80270119 0x32162e185d09907) (w 0x2f2643ca531279 0x137423f4c89811e 0x103c5e88b8e9917 0x2d6449d8377127a)))) (q (q (q (w 0x323659d8951129e 0x3f4647c06d1051 0x2b4c648c17d0302 0x279c49d8327114a) (w 0x2ed414c4c938712 0xf8421982d715ee 0x2b4c1b14c95929e 0x17e42fe862f08b6)) (q (w 0x1cfc35786b70d76 0xa6421986770562 0x24f4207840b17a2 0x323464a893b06ee) (w 0x15944a78c93127e 0x323a1b1cb3b12a2 0x2b4c0be818101f6 0x42c0c140fb956e))) (q (q (w 0x19de64885fd80ee 0x150c55bc5b907e5 0x20a42c7814b128e 0xcfc08480fd11da) (w 0x1b8409186c501b2 0x17f433b8ad3127a 0x1d5c4a9433f9276 0x2cec4a88363191b)) (q (w 0x24ec4f78c8c86c7 0x24f44f38377127e 0x5f40c1807715a6 0x279e59d89510aca) (w 0x2cec4a88565067d 0x251219fc9e71212 0x534086894702ee 0x1b1406c812315a6))))) (q (q (q (q (w 0x2f6c55941778db6 0xda437b825515a7 0xd940368829065e 0x23b40bb8b870302) (w 0xe2449e893f01f6 0x1c9419f833106ee 0x242459d89510aca 0x10c207dc9e706c6)) (q (w 0x324c49f842d0f3e 0x253c1b180fb12a6 0x3ee59d89510aca 0xd940ed84e3164d) (w 0x32449f841103ae 0x1ec49d88290712 0x5f40c0867700da 0x20a20bbc145170e))) (q (q (w 0x17f433b813d0286 0x5dc49e83771276 0x159459d895101f6 0x5de2ce851e81f7) (w 0x2e3a19fc6690e79 0x16142e64363955a 0x1e7e1ef88ec8cef 0x20a24f3c66b0d2d)) (q (w 0x185412a4aad8016 0x110a30ac05705c2 0x3c5564b2780da 0x4dc4d84aad8022) (w 0x5f4024818297b7 0x2f4e22c8bd2991f 0x205e3ae8817089d 0x324e1a38af9044d)))) (q (q (q (w 0x325633682210bf1 0x17e264bc3e11919 0x27cc2954c998bb6 0x283e1728a0e9937) (w 0x32760a781551051 0x27a2080c1011051 0x2f4c28f4c9f8dd2 0x1bcc1258aa69943)) (q (w 0x14c12a424b864e 0x328e1158364954f 0xfca652c6bb0e79 0xee40df4ca78dca) (w 0x32ae0c281ba9953 0x32b62ac84570a2d 0x297a650c5591941 0x32841a34a5f8a96))) (q (q (w 0x27cc5448b3e9943 0x32be59d8950967f 0x4ac55b4c97992e 0x1bbc2058a669963) (w 0x1bbe55d894f085a 0x158c4a88383127a 0x32ce64b80fb119a 0x89a377cc970ddd)) (q (w 0x10cc1588cb58c82 0x1c3435a8b4b0686 0x24f41c189510e12 0x3ec4668cb30dde) (w 0x156c52946ef992e 0x325e2ce87428ab7 0x32ce1b2805103bd 0x321a65bc1b103a1)))))) (q (q (q (q (q (w 0x24ec1c7895106ea 0x321e07d88cd0dde 0x24ec1c7856312a1 0x321c07d88cd0dde) (w 0xfa61f48abe8ddf 0x24fc1ca825b12a1 0x3ee07d88cd0dde 0x1722080c1110201)) (q (w 0x153c2e8425b8b7e 0x15b42b8850c8ddf 0x321e097852c8ae3 0x10cc21683af14cd) (w 0x32ee4fa888c9973 0xd5265ec5db0d85 0x1d044d74cbf87f6 0x145c01a85189983))) (q (q (w 0xd141958c089987 0x39c0b74cc58696 0x332652d89ae998f 0x15f42bd85630b91) (w 0x333606484349997 0x10ec21c8545190d 0x29cc19c4ccf8dda 0x33360868ccc99a3)) (q (w 0x15ec669c5650b99 0x1d5c4d74cd58afa 0x16043ab8cc899af 0x1d5c4d54cc98af6) (w 0x153c2e44cd99996 0x1dcc52e869e99b7 0x1524077850f1082 0x297636584370876)))) (q (q (q (w 0x145c06480350231 0x15fe2bd857f0a32 0x152c66ecc871335 0x1fa44f9857f0a82) (w 0xf9c47a80e70672 0x29744cb87410772 0x10ec21c8cd9135e 0xe0c370857b0b02)) (q (w 0x33244ac86cb0636 0x26ac4b78cd511aa 0x116428f457f9996 0x1d6c4c14a5d8226) (w 0x33563ad89aa9993 0x15fe2bf89831996 0x284621d84391421 0x77a665c46f0c2d))) (q (q (w 0x18a42f840a7814e 0x44005843499b3 0x26bc2ce899699bf 0x10b2670c6c50d92) (w 0x6a41d58ce3875e 0x339e06481c319cb 0x71465cccb90695 0x150c5ba899a838b)) (q (w 0x1c444424ce98aca 0x33a45fe883719d7 0x2c0e289590636 0x33942d285a3135e) (w 0x10f421d89a7086a 0x339c36485850dc2 0x339607a8338838b 0x334674c56502f9))))) (q (q (q (q (w 0x7164cb8ce7038a 0x339e1d583df0351 0x33b6066855d02f9 0x15fc664855d0389) (w 0x1dc0c14cef92de 0x33b46778cf1886a 0x33244b781c5199a 0x81c66c41c58afe)) (q (w 0x3336365843d086e 0x89266cc59d19ad 0xf9c3a14ced857a 0x5f40668cf099df) (w 0x28f637a8a3c99e3 0x2f9e21e843917cd 0x692679c3e70e81 0x10d40838b87028e))) (q (q (w 0x15fc2a98cf10192 0x33de2ae85d299eb 0x33c42d780d91459 0x10dc21c85650b9a) (w 0x33d44cd8cf7132e 0x17d428e41c5838a 0x10d406a8ce1192e 0x1b244cb8beb0446)) (q (w 0x267c36289af07c2 0x118428e40d58d8e 0xcac0d484350b52 0x3541a486c10652) (w 0x267c4cb83e117d6 0x1b1436386c9135e 0xcac54981a881ab 0x15fc1a486bb0652)))) (q (q (q (w 0x5dc4cb45f587c2 0x223c38185410a92 0x250431485f113e2 0x10dc21a8c090432) (w 0xd12678c1ff087a 0xf844cf8cf101a6 0x33c622b851a81a7 0x33d62a08549132e)) (q (w 0xa6450f85c3014d 0x168438f81a70022 0x269c3a1873f0b4a 0x88421a8669019a) (w 0xf842fa80d30446 0x235406a83830dc2 0x335c4b7857f038a 0x265c27c899a814f))) (q (q (w 0x34e2a4854719ea 0x4440d483b31695 0x29c064843519ce 0x1cac66040a78afe) (w 0x1dcc44283390e1e 0x15242878841106e 0x7040e18113132e 0x1b2c21e84370876)) (q (w 0x16743a040d581b2 0xeac1da8757135e 0x1b8406a81a9023a 0x256418d88d50706) (w 0x32421a896f0192 0x35605381c50afe 0x28f406681d502b9 0x188c4d1854d1802))))))) (q (q (q (q (q (q (w 0x335a066c4f9038a 0x156428c411d87ce 0x26bc2d487410d72 0x222208ec11d0eae) (w 0x33466e41c18ab2 0x219c39385eb0dfa 0x1fa43f789f3110a 0x7044d783cb0672)) (q (w 0x10e408e88f501ce 0x1b8421e84370876 0xc6c0e288d50706 0x29c4ac86cb12de) (w 0x31c2066c0d5133e 0x153c33780d598de 0x268c18884730d2e 0x25043108623135e))) (q (q (w 0x3334381872b1336 0x219c447869f199e 0x28d43b989f3110a 0x143c4208837107a) (w 0x3344cb854901de 0x10f421b843b133e 0x71446a83830dc2 0x2564365896f0636)) (q (w 0x20dc5fe40cd814e 0x1c3c4cb88850a92 0x293439f8c970b0a 0x476334843d0876) (w 0xf945c583e3034d 0x26bc08e83ab07ce 0x235437089a70eae 0x1b2c4b7831b038a)))) (q (q (q (w 0x15fc06680a712b2 0x3364b8884c814f 0xce2053c0a71991 0x2cbc435411d8ee6) (w 0x1c3c37388848383 0x5ea0e1c43d0876 0x9e08381cb004e 0x2a1a0e2c77310d5)) (q (w 0x269c216843305ae 0x10e4376852c83ab 0x338c0ea43b38876 0xed60748b0683ab) (w 0x15fe44287e90671 0xc6c094837506a9 0x3d45c283388beb 0x1c9e21b843b0dae))) (q (q (w 0x222628c84c10a35 0x26aa4b8c3f50861 0x29e0538a879676 0x147a2fac4070be9) (w 0x15429d4b078b36 0x11ec29c4b858a6e 0x2ff6378870688f7 0x14f2600c6690bf1)) (q (w 0x3bc287405380a6 0x31c621b843b0dae 0x77a660c63b0e19 0x15342d34cdd8286) (w 0x2edc14c4ce389f2 0x6a25dbc9a7143e 0xce2673c71f0b02 0x2cec66a4cf58796))))) (q (q (q (q (w 0x2134073811c99ab 0x50c2a083b311aa 0x15f40ef85cd0246 0x6a40d184130146) (w 0x2f4418d83770d96 0x1d044ac83b90756 0x167466a898314b6 0x2cec4d5896f134e)) (q (w 0x29c0068ce711ea 0x3a45148cce823b 0x33721d9c4370876 0x6a400783af014a) (w 0x2444669857b0b42 0x20dc2d789f31422 0x269c21c850f145a 0x3437084370876))) (q (q (w 0x1b242a183b311aa 0xf8465c4a1191ea 0x284406c80f512b2 0x265c66488f5134e) (w 0x2cec4d580a7023a 0x7543a1411d92de 0x169466a898307ce 0x17042e7411d823a)) (q (w 0x3438f85810356 0x6ae2d283e70e82 0x7562be85c10349 0x6a42c0c3ab0e81) (w 0xf943a04a1199ce 0x28a60ab819f176e 0x284451485810345 0x160600681d519ce)))) (q (q (q (w 0x55c1d780a503bd 0x16840d281a9001e 0x6ac0ea85810af6 0x266c664800d134e) (w 0x29c59d89ab023a 0x29e18d87e6814b 0xce208ec5c11489 0x29466b41a58636)) (q (w 0x1232052cb3b1356 0x167c63e41a988a6 0xf7c0e441ab8b0a 0x31c406c89591992) (w 0x23d451a81ab0a1e 0x321c36483b3108a 0x153c2ac899b132e 0x29421b843b0872))) (q (q (w 0x6ae2a0896f0dc2 0x29220eac3e11499 0x159446a43af87c2 0x115c28f41ab8356) (w 0x1b423a84928767 0x140406b4435886a 0x15ee0a080fd0656 0x3a2c0c1ab0ba5)) (q (w 0x2f9a508c53f150a 0x28a637083811882 0x29161c086290e05 0x335a542c4fd0a31) (w 0x2e7466b4bb78e3e 0x2e2c1808b2b176e 0x3c66f4bb7934e 0x1a5426384e11883)))))) (q (q (q (q (q (w 0x33562bb89a70d2e 0x18fc4d18a291281 0x3352514c6210c5a 0x16046708a29176e) (w 0x28a60d585d112de 0x33225dbc66918bd 0x1b845224a299452 0x29241f08cd6948b)) (q (w 0x266c5ba8c4098bf 0x166c2e885af0a4e 0x28d44f98c7d0b26 0x2504522888f111a) (w 0x267c3ad898318be 0x10ec4d384391452 0x16140d5896f0dc2 0x14c2514c58119c2))) (q (q (w 0x170c4cd8911026e 0x16bc21d843916ea 0x31064d38c4098bf 0x317e6208c5f0ba1) (w 0x1a3263ec5770ba1 0x2f9c33089a30c6a 0x13844f888730bd6 0x317c62088451092)) (q (w 0x3384370843d086e 0x17ae63e85d10c52 0x6ac2f585a119ad 0x267c4a0896f0b02) (w 0x12542fe8bbc8bd7 0x265c2a488d500fe 0x6ac2f5864b19b2 0x11ea2f5ca290b02)))) (q (q (q (w 0x2ef62df847b8296 0x235427e80770885 0x1345f580d319e2 0x18f444d84570916) (w 0x235e03b88d681a7 0x23544cd857b086a 0x34c4cb85490a86 0x29451485eb0c7a)) (q (w 0x6a450840d38356 0x6a6036814b08ea 0x1c0a0bdc0d902f5 0x33c221ac6c90a86) (w 0x176c2fd457b89fa 0x28462e185ca8bd7 0x1fc4ce8a990929 0x2e744cf8ccd1282))) (q (q (w 0x118a514c621134e 0xa4245812114de 0x268c4cd8c5908e6 0x267c46a8623190e) (w 0x1cac4d78b9d1452 0x1c3c38183b90c42 0x2214433888f0672 0x20f451a877313e6)) (q (w 0x3642878841106e 0x10f421b843b0872 0x1b2c1bb831b0dc2 0x118a090c99712b2) (w 0x11cc03c848b16ca 0x2354643899b18b2 0x143c41e88671452 0x1b8421b843b0872))))) (q (q (q (q (w 0x268c31089970d96 0x267c31489410c46 0x16940e4472b973a 0x1caa4cfc0f511ea) (w 0x27cc44787030386 0x267c2878837146a 0x1b8405284370876 0x256436583770636)) (q (w 0x6ac0698121132e 0x334428740a592de 0x3322090c4370876 0x48407a88f507ce) (w 0xddc18d80a50772 0x34c4ac86cb12de 0x1602052ccd7132e 0x122a052c0a519b2))) (q (q (w 0xf2c393412188de 0x16842d189af11ea 0x2dd462041c38b0a 0x266c0e18cd70b2a) (w 0xc6c66c89970a86 0x34c4ac85d306ee 0x2a1c052896f0356 0x34e1588afe814b)) (q (w 0x227a0d5c5011479 0x192438341c380fe 0x1c9e1f68a4c8b03 0x1cae31e84570915) (w 0x1a1c347489f88da 0x266e115826c92df 0x17da4cfc4ff0a75 0x268e35e85fb19da)))) (q (q (q (w 0x2944d3836319ad 0x3fc2bd49af9992 0x2a1e03681809453 0x223c3814be78292) (w 0x1c0c5cc852c97d7 0x10ee36f843b0872 0x2d0a620c6f906dd 0x15a43264c5f8de6)) (q (w 0x141628280a498fb 0x141628289af1355 0xdaa4d7c59d0a2d 0x43c1a34ccd848e) (w 0xb401a817e99ab 0x159403f8180805b 0x70e0e1817e99af 0x2fae1c689f117d5))) (q (q (w 0x2b2a66cc2bb0449 0xf7c47a4acb8436 0x364074834511eb 0x294193850511aa) (w 0x337e039848c99bb 0x122c63784c308c5 0x339e07789fa99c3 0x20ba676ca0106ad)) (q (w 0x26ec007800b0022 0x86c194834299ef 0x203e17d880e99f3 0x33ee12182fd0501) (w 0x11fa67ec6f706cd 0x122c24a84df009a 0xd428a846299ff 0x2b5637b8ad49a03)))))))) (q (q (q (q (q (q (q (w 0xae4681c0370449 0x23ca682c5f90bee 0xb5413f4d0787da 0x342656083410506) (w 0x182430682cf0471 0x1a7434c83548473 0x38c07b876a859f 0x3c008885a8d33)) (q (w 0x1c0a685c8e30016 0xd52686c38f0d96 0x4bc3768d0f9402 0x331a688c9f313ea) (w 0x5140544cc783c6 0x2a652c8365009e 0x2966019802904f1 0x60a445c88b0671))) (q (q (w 0x345603f8d138ac2 0x14b2520c59b1481 0x1ff44f98357008a 0x345e09c8897111a) (w 0x24c2268c4d108d5 0x307c3814d198436 0x16141f94c1f82de 0x347608588a89a37)) (q (w 0x24da68fc14d0a79 0x348e59e8d218eae 0x24e4692c93506c5 0x1d6c49b4d239a46) (w 0x348e6918929167a 0x24e2693c10b1351 0x42c4124d298eae 0xa413f4d2b81fa)))) (q (q (q (w 0x93410f4d2d8432 0x1d6c6928928843f 0x1ac5da8b4c9a5f 0xb5c0a581810532) (w 0x10cc2168d2b15ee 0x2d3649a83e113de 0x24a43ad8557126d 0x1bd46364b4d969a)) (q (w 0x34c62ce873c976b 0x602699c6c1068d 0x32ec1ab4d358246 0x34de0fd81f90e06) (w 0x34d43e880591821 0x1b2421a8d37112e 0x22441c0892d0a86 0x188432588919246))) (q (q (w 0x249c5a6892f0dda 0x304640689371a46 0x2d3449786ed1121 0x203449b8d23124e) (w 0x1ac695817c9123 0x346269ac1231a6a 0x111c3308cd50bde 0x21c40bb8a030d82)) (q (w 0x10d4496810f0b3a 0x1fdc4fa89f1111a 0x7dc0fd81f906ae 0x348c49386ed03fa) (w 0x224469a880d126e 0x24a20bbcb4d125e 0x22440bb837d075e 0x203449b8d23124e))))) (q (q (q (q (w 0x2b046958cc482ef 0x1fc67d8093092a 0x24dc49a86231266 0xdf60bb8c11101a) (w 0x2d445e0807f1a11 0x86c49a86690bf2 0xdf6608837d1262 0x17dc3428ac11989)) (q (w 0x24c334868d1a56 0x18a449989310bb6 0x5dc1be89230c4e 0x203449b89351822) (w 0x3c008882482ef 0x15940bb437d8016 0x1ff461f890682ef 0x3c43585c90b86))) (q (q (w 0x111c49888250bde 0x26bc65685a7020a 0x1ae438e8a1710e2 0x325c2ac8a5b0cc2) (w 0x24d40fd81f90b3a 0xe0c37081fd03ee 0x348c49381771196 0x169e3ad892907c2)) (q (w 0x1194239860d1265 0x241c2a785c10a72 0x4bc0948a89125e 0x1c0c69b888d0246) (w 0x169c49685490d92 0xe0c37081fd03f2 0x348c49381771196 0xa64180869682ef)))) (q (q (q (w 0x1adc38f85f90442 0xf8449a86690e7e 0x5dc310875b1252 0x18a452489228b4f) (w 0xf840bb85a71262 0x24da0bbc75b1252 0x24da2d3c1770e5e 0x5de2d381770c8e)) (q (w 0x2bfa2d3c12f06ad 0x153467845ef8442 0x3241db482589f2 0x2246109827a90e3) (w 0x34a2483c4ed0fcd 0x5de59d893702ee 0x2f52501c24318c1 0xf4467c4a1789fa))) (q (q (w 0x2d460f68174969b 0xe2e1c585811245 0x24da10ac2150505 0x160649687571902) (w 0x7ec0fc83750b4d 0x34820fcc177124a 0xddc38145a79466 0x2b2451781f89467)) (q (w 0x2f560bb892503ee 0x30462d388cb0b02 0x24943f4838b161d 0x7f40fd8ceb02ee) (w 0x5dc49284ed0da2 0x1bcc2c085a71196 0x14321c5cc11124e 0x1fc4442883f0e52)))))) (q (q (q (q (q (w 0x24dc1c78b0f0fd2 0x232c07785450716 0x1b442c084ed0b4e 0x5dc49281fd03f6) (w 0xe2c69789388717 0x7e64fa81f9124e 0x1cf42fb85851621 0x24c449986690bb6)) (q (w 0x1b5c31086290c4e 0x23aa2c0c177124a 0x108407a89291556 0x2f7419b833b05d6) (w 0x10d444b87d10ee6 0x24e40fb838d0b02 0x221438785430716 0x249436b81fd03f6))) (q (q (w 0x2fd2210c4ed02ee 0x23ac5ce85a51502 0xcdc19d83b901ea 0x225c447877313e2) (w 0x24e40fb81fb086a 0x5dc49286d70716 0xddc69289268b03 0x5dc49283891252)) (q (w 0x1ca62b285d28b4f 0x24ce28689298b0a 0x111c03f85650929 0x5dc49286d70a1e) (w 0x16943944a818c42 0x2a0407a88eb1557 0x108449185a70b02 0x1c3c2a1838b1272)))) (q (q (q (w 0x1b5c0fe81fb110a 0x232c2768177124a 0x3d447541f983f2 0x1b5c2c285a50a1a) (w 0x2ca2210c177124a 0x1fc0bc45818aca 0x2a06410846a91d7 0x1ca20fcc1f9126d)) (q (w 0x169c58788cb0842 0xe2c49c81f90fd2 0x150c0bb892509da 0x2e7449841f9926e) (w 0x160449144218c52 0x232c06c83b90842 0x2c3c19d83370e06 0x249436b81f703f6))) (q (q (w 0x223c38785a702ee 0x20dc51a8773110a 0x24dc2a181f91082 0xe2c49c81fd03f6) (w 0x5dc49286d709da 0x5dc590864702ef 0x249a0fbcbd51196 0x5de0bb81f7167a)) (q (w 0x77a0fbc6b90a39 0x174a04ec09d082e 0x7ee2ce81f98ab2 0xe2c49c8177125a) (w 0x7f637b821e82ef 0x5da10fca730a19 0x2ff449741778dca 0xdf21c5c64702ee))))) (q (q (q (q (w 0xee45f1437d926a 0x6ae0a081aa8843 0x1a5a2d3c05904d5 0x153c2e946b98cde) (w 0x248e0bb892f1197 0x153c0bb8b75125d 0x248c2d0859506fa 0x29ba0bbc177125e)) (q (w 0x5dc49c437d87ce 0x5dc1c58d2082ef 0xe2e28288d482ef 0x12c2282c43d0bb1) (w 0x130468044b1887a 0x2356667838a8bb3 0xe2a08ec54f0239 0x1584514492398e2))) (q (q (w 0x6ae2aa81aa924b 0x24a493c5591135 0x188c5e140938aca 0x24be3118c38925b) (w 0x2e4a498c6231861 0x1b7c21a49358dee 0x24de3638a44886b 0x33ea46bc56511ad)) (q (w 0x153444f49398c6e 0x227e31b8a028a9b 0x3062441c6d51105 0x1bb46434a038c46) (w 0x6a62aa81a89453 0x339a522c54f04b5 0x12a416c4b0f86ea 0x2a3e36b8a8e85b3)))) (q (q (q (w 0x2cfa588c6df18fd 0x1bb468b4b218dd2 0x21fe36a887e9653 0x328259fc6ed19d9) (w 0x1ac430f4b9395f2 0x1894627461b8c36 0x2c462a18b108c3f 0x272a5e1c3e71799)) (q (w 0x29aa4e5c6270c52 0x308a5e6c95100de 0x1b542f84bd58426 0x2fb25eec5d7040e) (w 0x1c9a072c17701ca 0x2fac5ee47278b4a 0x1fca5f5c6dd0c46 0xb241cd80c11826))) (q (q (w 0xd5c133833b066e 0x1ff43e88773159a 0x5dc11986eb0636 0x99c14f83368fe7) (w 0xc6c3e887730fe6 0x1d9413347f38466 0x1bac31282cb05a2 0x1da2165c61f0466)) (q (w 0xd5c0118c130182 0x27c44fa833b0be2 0x1b543e587c914d2 0x175c1a680a50636) (w 0x8cc31282070dd6 0x6419d42d182ee 0x29418d87730fe6 0x13c43564765869a))))))) (q (q (q (q (q (q (w 0x300c3b4844d0e26 0x17b44d2801d0976 0xfc3b2886b0be2 0x21ec168826b04ce) (w 0x1b543ed87671036 0x18345d9834d014a 0x175c37582330c4a 0x194c103831b0596)) (q (w 0x1ab2165c1770c3e 0x1ab2168c71b09ee 0x1ffc38a844d16f6 0x5dc25d882d17fe) (w 0x1d742778b62889b 0x113438d82d10d5a 0x17b425d82a10596 0x1b543b2886b0be2))) (q (q (w 0x194c5d9834d014a 0x9ac01f82670c3e 0x1bac11986250c1a 0x2212168c1770bae) (w 0x16c135444d8962 0x5dc40b44ef846a 0x19c4186869689e3 0x14345398334861b)) (q (w 0x1cf439f85850772 0x1ab635d8a7c89ef 0x1c5638e859914c5 0x19a45ce86b70bf1) (w 0x1d962ee86c28e37 0x2cfa3f9c4c30e85 0x2b1240bc9f513e6 0x7142f846498c92)))) (q (q (q (w 0x27a2531c6d50676 0x27624fec16f13fa 0x5c2539c6df0dd2 0x30da53ec383025e) (w 0xfac3a14b3f939e 0x15642e44b638ce2 0x15642cf85d296f7 0x49c2338abc9767)) (q (w 0x2af60bb8c9f0a4e 0xd5a5f6c11718d1 0x3e25fac1330646 0x3e60bb875d0f12) (w 0x5f23c4c29d0421 0x2232608c14101fa 0x151c0978937102e 0x2e6421a4c138702))) (q (q (w 0x1b844ba4b999362 0x1bb44e34c198dbe 0x199a60ccc1912fe 0x4442f42a7854e) (w 0x217e460800f0016 0x4bc099813901f1 0x30c62a589ae9183 0x223c3b989f110fd)) (q (w 0x15240778d0d112e 0x13429c4c37871a 0x11cc3eb4c398092 0x4dc1a84c3f8dea) (w 0x116466f4c4f880e 0x31a6413846a98c3 0x5dc2d885b5149d 0x14be18e852e98e3))))) (q (q (q (q (w 0x210a048c1770121 0x5dc042484382ee 0x1e760bb879c810b 0x2df244cc1771131) (w 0x5dc4d24b7d82ee 0x1d760bb875c934b 0x1d82002c1770009 0x5dc3b5476182ee)) (q (w 0x1d8e0bb87628ed7 0x1f6a3b4c1770ed1 0x5dc3ee47db82ee 0x2bce0bb8af28fbb) (w 0x1e1a3b3c1770ecd 0x5dc145478782ee 0x293e0bb8a4e8517 0xbe2176c17705d9))) (q (q (w 0x5dc60242f982ee 0x222e0bb888a980b 0x23420bbc1770d31 0x1da43ed46498c92) (w 0x270410389468d33 0x321e344869098ff 0x2f742f684bb0ccd 0x325e10386d50bae)) (q (w 0x1c7c1b5823f0531 0x1a42650c6af0d76 0x1dda348c2bd0562 0x1da43dd47778eba) (w 0x4bc4fe4ccf841e 0x337e0748cd58dda 0x1272673c66f0d19 0xf4c2194ced8ed6)))) (q (q (q (w 0x3406354860a99f7 0x140437c81530a75 0x345e33486969a13 0x1fca68cc75711ce) (w 0x81c19d47f38982 0x28ce3708a329a43 0x348e140802b04f5 0x34960f481ed11d1)) (q (w 0x174a694c39301f5 0xb040e54d2b8aa6 0x15144f44d2f8586 0xb0415b842e9a6b) (w 0x4ee3b0813a9a6f 0x34e60f5812b13f9 0x34ee146829307e1 0x339269ec0c101f1))) (q (q (w 0x333269fc6d70786 0x158428f4ccd8dee 0x12326a0c459021a 0x350e22c851f0052) (w 0x1bb41ba812f06a9 0x4ac2954d458636 0x253a6a3c6e50b72 0x1cfc41c4d498622)) (q (w 0x277c41cc6590cbe 0x353621384031a97 0x353e32c865b0d19 0x354632c865f0e7d) (w 0x2eea6a9c4271a95 0x323c1a28cc50d82 0x7fc1a14bbb821e 0x20b440a846a998b)))))) (q (q (q (q (q (w 0xe0459788969aab 0x1ad45a54b2f926e 0x42c2b281829aaf 0x290c4a74d59964a) (w 0xa5c14a86270c46 0x356e038894e9487 0x28d444783110e06 0x4244dd890106f2)) (q (w 0x1b1636280d9021e 0x354a41cc4271071 0x9cc1134d538ace 0x188c362834b0306) (w 0x12ac2528291167e 0x35444f18d59095e 0x150c6a689d70dd2 0x109c6a98bbb1376))) (q (q (w 0xd1406788089abb 0x17e2067cc8f02fa 0x33c36286211486 0x197432c85431aba) (w 0x26ec6a889e31ab2 0x1ba42138d531776 0x32d2067cd4d13ae 0x1c2435a834304ea)) (q (w 0x109c6ac82910e1a 0x52c54342759aa6 0x33c4e28c111012 0x35646a9827513be) (w 0x109c25784ab094a 0x6040638182819f 0x1976591826c84eb 0x253c1b98233159a)))) (q (q (q (w 0x1884175805904ee 0x19741aa42778dd6 0x1bac18d83730466 0x20240a1841a8cbb) (w 0xd3413b818104ea 0x275c1fa8297052a 0x1c3406789671a9a 0x202214bc83913be)) (q (w 0x25f2521c13f0292 0x20e44ef829714a6 0xd843848d4a852f 0xd8614b8b87084e) (w 0x354436b8cf513c5 0x41c08689011376 0x29a413b818301b2 0xc6c1b983550fee))) (q (q (w 0x41e5c381230dd6 0x60c4e780350bfd 0x99c02c81ff040e 0x1c344ef86270cba) (w 0xd543fc87cf020e 0xc444a783730466 0xd844be831b0dd6 0xbac14b8b870246)) (q (w 0x275c21383f50cb2 0x33e06789671a9a 0xdcc1198ab50675 0x8cc56641078636) (w 0x33e6a980ce84ef 0x319a14bc2331601 0x2d2c5aa436180c6 0xd4c13b831912ce))))) (q (q (q (q (w 0x8cc13687c913ea 0x19764a7829106fe 0xfd432e8b3d12f9 0x253c03185df0dc6) (w 0xbac18a831110be 0x12ac25780cf1a16 0x277c6a689d7094a 0x3522067c4271072)) (q (w 0x35344eb80cf0c4a 0x273c31d868c819f 0x196c41c89df019e 0x7a40b940cf8cb2) (w 0x20e631e8d4e8cbb 0x8ac119836712f9 0x6040a588089203 0x1e540b84a5384ea))) (q (q (w 0x20e641c89ce956b 0x304a320c6410e5d 0x9541b3472f8466 0x8cc2038350939f) (w 0x53448e897d1762 0x9b2580c123028e 0x2402591c3810466 0x25f2480c6f9064e)) (q (w 0x81c4b389011646 0x2406312826f04da 0x41a5aac361129d 0x42c4be8967040e) (w 0x60c529814d01b2 0x2d5447185530302 0x253c31282eb00b2 0xcd2083c8390d8e)))) (w 0x2d5c06c8967040e 0x2c04216817d0772 0x529c071052a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,963870386419851397),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(19,66498889919007499012456581),(22,972885831676248197),(41,74356907868128918665224327),(56,466985),(66,38365811920806453636391324482660539411576364630033),(68,475422173688420830100166082624),(72,389300641935207681905832873525591345864708),(73,15503401095),(74,20771581045701230103588048549137530900),(78,67102135285160252923846791),(82,1491011),(83,1032478869355459468289500438581),(84,7600914342913118437519),(98,129660319644891343849947155),(102,103669742742809814099181590),(103,129205569839281),(105,9335097462319832506541),(106,8560316189677756973254),(114,14942159953224739758086),(117,693273020434118520414937350149),(124,163423802254450952530827460612),(125,11274756136),(128,6678478045741919027240),(131,581896805348173457473758093321),(142,14429708423),(143,869295344537821334),(144,1044962121640173764),(146,93696104730989123407650835),(157,163424406791147737239764647940),(175,3449191),(180,113945538557683450266664980),(187,15089819494550180372486),(189,972861642218995733),(210,93091568025198314727579668),(212,1053968221315735687),(213,127008022667411),(224,107900466575600955592851492),(225,68916741526723104842367124),(226,2924853),(231,869289845570257032),(234,1139536614571647157),(251,1130524467044843668),(252,1802453),(253,2072789),(254,8781695141208258961583),(263,10773348923201055662084),(264,10773348927599370608644),(266,8560081978854747472005),(271,93393799624234754296659988),(284,59488916131983744046680402108340305926),(285,10847144907794660253702),(286,10847144912193109417990),(293,1121500773102297223),(297,3547423),(301,120960776331471),(308,106115154436246),(314,118757524660360),(315,767558491468922935149192454185),(325,1806001728584532012),(331,767553956484439344097144332313),(339,1639378441399271461),(343,130870204740245898366582796),(357,7261357684282907819923501408944169),(359,11437508280944943357974),(360,487333532955966191557898434356806246760452),(361,128452426897000134244352014),(364,932342441390071943),(372,1053948427824783505),(374,14905446628855839596585),(380,32038895664264827462058000),(388,1053948428160475281),(390,139103791587473),(402,14905230450026009223186),(410,11363464596172608667668),(415,139105000005852),(424,11437260579666835849238),(428,6715326459403781218327),(429,2231322579063310946018978504687638),(430,74357571847317936231596180),(432,8670839006681102491657),(433,139103925969079),(434,104465886920854),(438,1107989974220185750),(444,102763306898245296610058260),(446,139101979811997),(453,548888),(457,1116991673835397161),(466,1270082716897075218),(467,124826092160020613624643610),(471,139101174407337),(473,1031445275444158612),(474,215427259092119380839597580313),(486,1116998272918429737),(489,1053948428361777309),(491,7084401004151520624668),(497,1053948427489345695),(500,1031424932129906845),(505,2393611563733162676467502080507924),(508,287228385649131817761157406740),(513,2040039),(524,136352327770232),(528,139095536541757),(538,13872496536164938457144),(541,299616552193149982703702442006),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,124804368744580),(550,8377645362256788207715756328763442),(551,1459221259950268420),(561,1026937276964839556),(565,1468229558850871302),(573,8191327264457945718919),(575,1035945575865442438),(590,15053020595190753755202),(592,112709740839044),(595,113809252466820),(598,120406322233476),(600,224307217989731),(607,881448370657337264750505599044),(610,887303695062114436),(616,1468229559052197894),(620,886400735277397600364078424134),(631,732891939128536606404528775175),(632,30225949706249592599789572),(633,1116992766971650089),(635,344407298485793898796376122307242885414932),(641,9224480046622621188243),(642,222108194734179),(660,12617996333166656798742),(663,762606126184779814531544555545),(668,999917878962077846),(671,14430101654),(678,125908511531215),(683,16711868569),(685,16711852215),(693,2535603289261842429467073706270749),(696,102762974739760578751537172),(697,968378385771675798),(698,124826092304153396034289690),(701,1031443076219043987),(703,20273120547284908781218140492195577876),(704,11342651540),(723,89465565527763905669283876),(729,2474681780119004701627357191184404),(748,125359158239381),(750,15436906723),(757,1044962122512498852),(759,9335097462319832539309),(762,11437512780696078508057),(766,118759403757701),(776,129757875667111),(778,131404995559591),(781,1071984270166769830),(783,13208364209366676987945),(793,9076770979996205965510),(800,2040037),(804,1121489226148790296),(806,16711876777),(808,13134604256868827963428),(814,693273020434019437374643249160),(819,1639378441399271468),(827,14899937373),(828,1135037413527748780),(832,1648378493358686254),(836,131407076245678),(840,130857454379173),(844,262463237744553761983627837444),(847,11363577188362450542617),(849,138552827387990),(851,59489889687644719326815724927050891286),(854,1139548706582012052),(860,139103791849648),(866,2620600288891984953612497712684821120687997015),(887,1818839),(898,136904768807128),(906,139102919237789),(909,1139538264443027620),(913,138555311210682),(915,139103590326429),(916,1802393),(917,125908578640070),(919,299612623073582792313586130969),(942,1751936540138848260),(943,11437233557518174904345),(944,1769950938648330244),(945,1787965337157812228),(946,9224480048822248685746),(947,1751958533056086060),(948,1823994134176776196),(949,1842008532686258180),(950,7748447747163028619411),(951,36572293687334791498874900),(952,3514653),(953,3547445),(954,9076816018191838306482),(955,1193490186344906756),(956,3252489),(957,3350793),(960,3350799),(961,118211795779732),(962,3547409),(963,1769972931565568044),(964,10773348927599706152964),(965,1318510146938183532983522861252628),(968,127241508693904909555367944),(969,3514649),(970,3547417),(973,3350811),(974,33551491928950896100589612),(975,7121294492298536878108),(976,7969952822021810364549),(977,3547421),(978,3383583),(979,262473514794756239832709087236),(980,3514655),(981,1116976274297233449),(985,3350817),(987,3219749),(988,3252517),(990,3350821),(991,3186983),(993,3252519),(995,3350823),(998,972894631594500229),(999,3481897),(1000,3547433),(1001,14757656497436332810258),(1002,14352044320389790793794),(1003,1108005919353659590),(1004,14499618272979467206722),(1005,1819512527466643500),(1006,1842030525603495980),(1007,14794766178158820032578),(1008,14942340130748496445506),(1009,11437512782895303286822),(1010,8634116662475879710870),(1011,126035018231867610875183154),(1013,2531609),(1014,3121461),(1017,139101979844796),(1018,2924855),(1022,3547447),(1023,3252549),(1028,129202415255684),(1030,2040024),(1031,1053948428160475305),(1033,3547457),(1034,3252551),(1035,1022566885453503851782761398294),(1036,3285317),(1037,3318085),(1038,3318087),(1041,3318109),(1042,125908511531156),(1044,756685010740740136),(1045,1026900988382969956),(1046,14610298737421724516418),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1052,1925220),(1053,103065538357668497993728060),(1055,3514709),(1057,2150128559605231334346751075393563),(1059,103065279950113134065795094),(1061,3514711),(1063,963850593599782998),(1066,819735405523927094),(1068,1035908187637710950),(1069,684627416702812184),(1070,810728206269186100),(1071,981897982155816976),(1073,972895730301067411),(1074,9150553435095270719608),(1075,3481957),(1076,107900909459610304393134148),(1078,106115624198311),(1080,75564874335441879278198931),(1081,3481959),(1082,2941239),(1087,7221300422609028972431230869250068),(1089,107598382910851808959569961),(1090,124826092412252981700476978),(1091,1032473428561865710277509947433),(1092,972894631594926228),(1093,3434472669205577010997255577311419462680887300),(1096,8560104498502420471974),(1100,3434472669205577010997255577311419464090288134),(1101,125908578640008),(1102,9297978755151536250903),(1103,1108012515215138985),(1104,128655813959861),(1106,972877037260972165),(1107,1117012568181407864),(1108,1031423832416747653),(1114,7121280982050014674960),(1116,126034796825896133218549796),(1120,215421516141055859897210675204),(1125,1802455),(1130,1540278907021320247),(1131,15369183365),(1141,92919001432212),(1146,869298644078583836),(1147,887309742174822532),(1152,402933372867955841218246197700798605238280),(1155,1032478869355459468289836228658),(1161,711649014467035166),(1169,1531272257522393141),(1170,125908376821907),(1171,15369674888),(1172,1253469),(1173,9150409303414520447096),(1174,13208413748962578186278),(1175,13208413752811003355174),(1176,13208413748962577801223),(1177,102764339893395975964344340),(1178,1040432131183337631),(1179,13872496534515737878569),(1180,127005338443912),(1185,8560329705973257527462),(1197,8560329705973257527465),(1207,1062977069301235887),(1208,12953452607),(1218,76473007690308537493561500),(1228,11437526309087281061919),(1229,89466672332408328712167432),(1230,118760544739464),(1231,9076798003793396162710),(1232,125358553636981),(1233,70126147096801536703266948),(1234,3969690553638714945877731433676775144420655140),(1236,824258248953725061),(1238,9335115476717939490980),(1239,1139529467276443844),(1240,12618117933655130808342),(1250,981902380337037398),(1253,1035953266741813289),(1255,609136019573621941037566328966),(1267,127558718431408),(1268,103367511432038939215175702),(1269,74357571806784438597238932),(1270,1040440378728456328),(1271,139101174407316),(1272,3416421),(1273,3383639),(1274,3383607),(1275,217894373905014535678849130504),(1276,28317776298905680239081928889019472716925268705284),(1277,693272719272588296476533399572),(1278,19608019702233996569353263451172159508),(1279,84931392682915844300881942),(1280,12617996333166656643094),(1281,36573991003988746660413476),(1282,93696104730989123407880214),(1283,93694961032856553415680031),(1284,1116976830026424440),(1285,3383679),(1286,6936791010669057171596),(1287,1108016912255041711),(1288,120960776265887),(1289,972894631594459269),(1290,972894631594729605),(1291,972894629648466067),(1292,762606125262424593148619759641),(1293,1067452076055625780),(1294,999899734335545494),(1295,1053948428495978655),(1296,108203214782563847118823494),(1297,14563606552),(1298,8117540287063797440665),(1299,125355601207437),(1300,103366404595866019574505497),(1301,19608465930100859682899665421626540052),(1302,36573474423088291454156820),(1303,2548021),(1304,972877583123660840),(1305,113643491678315717419524149),(1306,3416405),(1307,1049444273005002792),(1308,1139538264443338948),(1309,11363739315200122454036),(1310,1040450275608510614),(1311,19275672131039408277628379748389519372),(1312,118761551708365),(1313,1058446528014901380),(1314,14765711567),(1315,2810177),(1316,12953551017),(1317,138553766912117),(1318,139103590645948),(1319,262470492037476332793191841836),(1320,2040023),(1321,28320028875645976195640174737260904621815246921769),(1322,103366241001619),(1323,117110606307475),(1324,792726454291046533),(1325,1139548159443738805),(1326,990910679572783237),(1327,120960709206164),(1328,2352974934330993490893130210467860),(1329,2109620692288900960889202582781972),(1330,9335106464568734785710),(1331,1053947328648847525),(1332,3416373),(1333,1116972980930379896),(1334,139102986543292),(1335,139101979771037),(1336,84931429423264009921380372),(1337,136354877857879),(1338,103065206019002957306298388),(1339,2924885),(1340,19275915559573569796066474858350149652),(1341,8523292078996316143748),(1342,693282995252875096854754394120),(1343,855784546259771542),(1344,1765467134257324038),(1345,3088725),(1346,990910679572709523),(1347,118757524684935),(1348,3383655),(1349,139104194724069),(1350,7010478902823754031246),(1351,1032468592268291441402105470996),(1352,127005405552775),(1353,139104999612573),(1354,131407076188334),(1355,130857454641349),(1356,128657357594821),(1357,12953567401),(1358,139103791587497),(1359,105563317805080),(1360,1107986125795221654),(1361,968374537145335958),(1362,1139511323186667668),(1363,1035923583082487959),(1364,106114214838408),(1365,16979828889),(1366,8634058124478226169896),(1367,972861642219094161),(1368,118757524684945),(1369,106115489980583),(1370,130869466852455905547681800),(1371,2393611563128552188202895053864980),(1372,1044961022799683748),(1373,103366375415972),(1374,2096542207671053905721006649448592403062715895584928088068),(1375,1031427681043259565),(1376,1139539361270243502),(1377,16712007911),(1378,16712007863),(1379,93091568025198314727579684),(1380,11363577185613537116185),(1381,1031424932129874068),(1382,93696104730989123407880230),(1383,1396151622304178214),(1384,1139539361270186141),(1385,9298028306845488439452),(1386,9224412492627606724791),(1387,56496977043998783962672026143597174866),(1388,2810167),(1389,986407080079966358),(1390,1139511323186667653),(1391,128655813959837),(1392,103366625961301253502320695),(1393,106115624206397),(1394,15973810349),(1395,9298230998519359766732),(1396,103669742715787666243502102),(1397,1053948427489239197),(1398,810733700538114069),(1399,8634116660276118233255),(1400,102763306749625409193877524),(1401,1783483730447679532),(1402,1108007568553975958),(1403,139100369068205),(1404,99517749108884),(1405,93090424309049696622772249),(1406,846776245680496677),(1407,9335097462319832473764),(1409,2793753),(1410,84931392655893696445202454),(1411,972894631259308180),(1412,106115490046111),(1413,19275672138467955724196192034754838548),(1414,19275672138467955724088101795205906440),(1415,84628017489329076144701465),(1416,36573474445607390108893204),(1417,1053948427959140509),(1418,9224227824150620070042),(1419,93696104703966975753502742),(1420,8560320698775009263749),(1421,8449599696438547349637),(1422,9224480046622218576019),(1423,8523260544995784310824),(1424,1022571721747150195846537592854),(1425,732897077100375133605813624840),(1426,103366240837765),(1427,950343643813716100),(1428,933433389199311043900706537479),(1429,1053948428361834670),(1430,93998262389909286474366996),(1431,2454429084098647300345526502080548),(1432,972895731307806868),(1433,1053948428294742161),(1434,76473819410093227761827990),(1435,8523251546600475107475),(1436,106115154444463),(1437,249),(1438,2039991),(1439,1026940575633997924),(1440,1053948428428943505),(1441,16712122597),(1442,1818717),(1443,1139539361538695313),(1444,70730609925541309285965983),(1445,103366241173637),(1446,1031430430090764457),(1447,12953493677),(1448,693273020434010430175254290440),(1449,106114684674215),(1450,8670839006689625317385),(1451,869298644079460476),(1452,9335106468967116873896),(1453,12214796342),(1454,138550545686580),(1455,1107994922022486151),(1456,74960337616136971368841336),(1457,139102986346669),(1458,16980312269),(1459,68916889132195395157598356),(1460,103065206253218178899132484),(1461,68916889132202542184505492),(1462,703177750965524787600768081940),(1463,7221164273386064983183097988948036),(1464,128655814000799),(1465,14497276063),(1466,14497276111),(1467,14497194141),(1468,120411020517533),(1469,14899970261),(1470,2150190453584585897409895756611588),(1471,609136019573621941037767655577),(1472,14093843957549575422003),(1473,1135024764445753439),(1474,9076798002144061571207),(1475,118757524684933),(1476,138001327235220),(1477,128655813984433),(1478,6896645719727638112269359454502980),(1479,128655814000823),(1480,9335079442970970595496),(1481,8117526758670581694612),(1482,138548666638360),(1483,138552693170293),(1484,36573843389496063554945046),(1485,138552693170260),(1486,139105000005820),(1487,9261373529272213880982),(1488,75564874335441879278280861),(1489,138551350992960),(1490,108203214782563847118823462),(1491,1040435979809603759),(1492,138553766912100),(1493,138553901129830),(1494,9076870068535266418886),(1495,138550679904310),(1496,1117021912418426921),(1497,1745053),(1498,574474002033395896488501248134),(1499,139103590383803),(1500,1040435979809628310),(1502,972895730904801415),(1503,131404593086639),(1504,124807187701924),(1505,626468389160148870803238396049),(1506,15973785776),(1507,1067447680156934276),(1508,14563876984),(1509,626466576767557143488575742120),(1510,9150242661430939549736),(1511,8781650092015765151889),(1512,1139539361538744494),(1513,959375034069352613),(1514,9334921796642577686697),(1515,106115624304689),(1516,102763306749625409194074141),(1517,103367622112502831582208031),(1518,107598235332395619655786537),(1519,9150454357554480742416),(1520,93696104730989123407626259),(1521,139100838273117),(1522,93696104825568014184669206),(1523,118759537975431),(1524,886400735277397602011667947561),(1525,299616552156315041901262053417),(1526,959376134184804486),(1527,981897982156210240),(1528,767558489734897463723628347399),(1529,869298094457880735),(1530,93696104843579114092019731),(1531,767558489956262898957153460249),(1532,3137817),(1533,106115489988671),(1534,16712007895),(1535,37480722203628425615786028),(1536,1139538264443338916),(1537,1639378441399271473),(1538,3099395315889445421062),(1539,103366375415956),(1540,108312969494662),(1541,1139542110049312935),(1542,9298127387684947132540),(1543,11437233557518913232918),(1544,972895729159970963),(1546,9334921795542864658580),(1547,693273021504043192437245681669),(1548,136353804632183),(1549,869298644079050780),(1550,1139516820879220884),(1551,20106967047813607907177487843408920596),(1552,20106967047813607907177487843408920584),(1553,1139516820879220900),(1554,107598678058756989990314020),(1555,76473192211793020410126481),(1556,139102986404019),(1557,9335043396581295685780),(1558,9335043399330074755220),(1559,7121258454154327588892),(1560,1139528917520629956),(1561,9335165015761937146024),(1562,732891937394475107831146151941),(1563,2454463748535957978315108068433945),(1564,999917878961578119),(1565,968378385771700374),(1566,76170185763930494244798588),(1567,127008291619031),(1568,7932955736241568268438),(1569,8634058129426028748932),(1570,76471568700152851159310493),(1571,9076843046387410460847),(1572,869298094457880751),(1573,972895731106373767),(1574,102762974726249779869425732),(1575,11437373169657520111647),(1576,959372835784401053),(1577,106115624304785),(1578,626472017450429907411179978940),(1579,9150661547879103561848),(1580,127008090284168),(1581,14094388897502533763123),(1582,76473708657583836319948920),(1583,16711983287),(1584,972894630789128325),(1585,9335178529859219923118),(1586,129659360333134167904780296),(1588,1837524728295251974),(1589,1044953874564186245),(1590,609136625549358428175966994566),(1591,127557845958789),(1592,262472003526792244406432153644),(1593,7969952822025031950483),(1594,999917878961954951),(1595,96217938927756),(1596,102763306749625409193877529),(1597,74961444515344891086233720),(1598,16711491737),(1599,8412679160296561352741),(1600,2040021),(1601,7527064310176384426126),(1602,14497210527),(1603,8707908164362121380014),(1604,96766755143695),(1605,1035950524204638342),(1606,138549740380200),(1607,118757524668551),(1608,65288672737233518396997672),(1609,8412530547011919970436),(1610,1044961022799421613),(1611,7383678546517717019819654160678953),(1612,1062977070912282788),(1613,124825944730198607066185750),(1614,6752265023136403062824),(1615,103366958029716727928627222),(1616,76473819410093227157823638),(1617,104465886789671),(1618,139104060407987),(1619,287230502265566441726428758036),(1620,85840706476247293465100300),(1621,85839452097665674579779604),(1622,125908847075538),(1623,11275272232),(1624,2393611563128552188202895053889556),(1625,8191210153272226791559),(1627,5801001907481576369783034735730710),(1628,8633945524590393647252),(1629,3088695),(1630,9224480049372071608498),(1631,93696104744499922289967126),(1632,16711983320),(1633,990910679573217413),(1634,103366241173541),(1635,693273020434118519865450110998),(1636,12885893187),(1637,9076870068535266394319),(1638,1040432131183288470),(1639,247607956756593339174915981316),(1640,103065206037019005284663316),(1641,14899970201),(1642,1906764406487444022121956890583060),(1643,11342651542),(1644,810740302977540228),(1645,14899970263),(1646,869294239589621781),(1647,1906764406487444022121956890615833),(1648,8744801651410700239046),(1649,139102651064525),(1650,762606126184779812882075762717),(1651,139104194724045),(1652,10268885140),(1653,124826203092717423957786674),(1654,262470492037476332790507159556),(1655,1139540462862344349),(1656,1031443076219551892),(1657,1139548159443738781),(1659,981901280825409620),(1660,1031427681311695017),(1661,1053948427489362077),(1662,1040435979809603750),(1663,8818588628805050089668),(1664,108203214782563847118413862),(1665,887308094182588581),(1666,71335183677961894706446504),(1667,9334917296341484306460),(1668,999917878961954963),(1669,981897982155882520),(1670,113643491687322916674248729),(1671,56830784658964547859598668365763633174),(1672,1022566885453503855081363529753),(1673,117108257226888),(1674,117109331009684),(1675,139103792046256),(1676,8560320671283124576280),(1677,4482704711318607666511923858554900),(1678,1031423832416788613),(1679,74356907868128918665355417),(1680,762606126775057607192803090452),(1681,1044931881915957381),(1682,711654505246302225),(1683,824258248953766021),(1684,1116991674909917241),(1685,14765711513),(1686,8560104494653659848837),(1687,1067474069576982676),(1688,139105000063189),(1689,116010624778388),(1690,103367511432038389324652566),(1691,130305081458861),(1692,19608019702233996569393809042360705044),(1693,864795044384989340),(1694,163423802254450953630540414980),(1695,93090424349583742737989661),(1696,120960574496901),(1697,990910679573119109),(1698,11437373172956055117849),(1699,12617969311018800898073),(1703,1925352),(1706,262474119257666047147430658054),(1707,135802303979653),(1709,15771959353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677558,get4 s2677558 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677558 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342c2a48d311375 0x1d5c2a089e314a6 0x29a44fa88930e06 0x24043e587c90f9e) (w 0x197c1758071020e 0x253c31280cf0cb2 0x12ac25789c50dc6 0x20e436386fb094a)) (q (w 0x100415582ca820f 0x1b8c18d8277066e 0x1f2454489f514d2 0x81c3e589f10bda) (w 0xda2165c6250bae 0x271232fc367154e 0x129425584af14a2 0x17b2083c10713be))) (q (q (w 0xc9c4e741c18382 0x2e92125c6f30496 0x2a2440b83510ea6 0x18c13687c913ea) (w 0x8cc3718625025e 0x224c2b388e29127 0xc5442f880d0a82 0xbac125897d1ab6)) (q (w 0x12bc25584a5052a 0x20e44a78601019e 0xc84483424b820e 0x158457989bb0e32) (w 0x183433f84690ec6 0x1ff45448bf5174a 0x223c44682090406 0x8cc49b8b2f112e)))) (q (q (q (w 0x175c4d3864f0702 0x150436386e30c4a 0xd1c36289e28acf 0x2d5a327c3271846) (w 0x89c362cd570eae 0x25f41938b7f0c9e 0xa5414882eb0ace 0x18942ef8601019e)) (q (w 0x41c371894f1072 0x159e2a0824b13be 0x1f44175836104dd 0x1b1c1cb8703112e) (w 0x253c41c86250dc6 0xdb4553836686c3 0x308c4f1464f864e 0xd840ff880d8eae))) (q (q (w 0x12ac25785671a16 0x92c4ef8541094a 0x187c3a9835086c3 0x25f4119872f025e) (w 0x22343fe8a8906c2 0x342c1cb8703112e 0x12ac25285410ace 0x1b8c4a78625095e)) (q (w 0x92c4ef86c7020e 0x50c40443619072 0x1640c082750bfa 0x1f446278b23123a) (w 0x224c44b88e30ffa 0x159e1198625126e 0x285c2fe8c8f1011 0x150c47189bb021e))))) (q (q (q (q (w 0xc5442f85670a8e 0x12bc25584a505d6 0xd844ef81071072 0x253c4be824b1762) (w 0x129614a86c486c3 0x193c25282271019 0xa4412589df06c2 0x177c30080cf052a)) (q (w 0x13d4602424b9072 0x2e64500852b0676 0x238c0a2891d0b72 0x8d41b2812316aa) (w 0x27cc133826f0456 0x225c44687d10ee6 0x2fac3818a030976 0x1b8c31280cf05d6))) (q (q (w 0x20e410386d5020e 0x92c4b3894f071a 0x1dc0868d128523 0x2f9c12a83651486) (w 0x151c2a188e31376 0x33c14a82910a82 0x277a067c1070c02 0x99a067c0cf167a)) (q (w 0x8cc1b981078596 0x1b5410380cf12fa 0x1894175824b12ce 0x60a067c94f1072) (w 0xc44067424b821a 0xa460978816819f 0x353c067863513ad 0xa563b58c68819f)))) (q (q (q (w 0xd861ab86ab1451 0x12962fc8d030bed 0x2642255c07101f5 0x1102257c0cf0eb6) (w 0x277a27ac0350192 0x2f9451445678eb6 0x27cc44b87fd025e 0x13e4618464f911a)) (q (w 0x15940a281808d8b 0xc9c1b3480980fe 0x24b42928350901b 0xa8c15585ec9073) (w 0x12bc2b189de90bf 0x12be25789df0e1a 0x8cc10386d5020d 0xc7c5be41078c4a))) (q (q (w 0x1ddc032470d863a 0x11a409c86a68eef 0x8cc41c872e8d4f 0x223454488970ffa) (w 0x1434091817a9073 0x12ba0bdc4ed1362 0x33c4c885670c8e 0x14e02b8052819f)) (q (w 0x12be2f681ff04f5 0x159e10386d5066d 0x33c32c865b0d25 0x196602c8280819f) (w 0x196e09380dd02e1 0x826104844b0be1 0x8d611a84691259 0x1daa449c5b50939)))))) (q (q (q (q (q (w 0xd82471c127025a 0xf6097803f007a 0x1f6a0c7c3a1031d 0x10c21b0c3fd07ee) (w 0x22c0e543a18822 0xcd4100889887ef 0x22662d28cee87fb 0x2c6a480c3b90e7d)) (q (w 0x4b40b841138226 0x114136490780b6 0x24b6235803f123b 0x59c3b5852d104e) (w 0x10c69e494f80b6 0x13b436f8b990a4e 0x10d444689f30a86 0x8c43b049678716))) (q (q (w 0x24b44a7882104da 0x3b406e8d3509a6 0x2354276812f1452 0x1dac234852c929f) (w 0x15b4626497d91c6 0x264640f849d089e 0x142a1d1c3a30ae9 0x221225fc449097e)) (q (w 0xa2632b82890fa6 0x136655e846709b1 0x173c53785c31559 0x15d606783ed0e2a) (w 0x20b20f8c1f100cd 0x143b1828909b2 0x136654489f309da 0x1f4e3ef88530b21)))) (q (q (q (w 0x238c2b888570b21 0x22344f9852d0a4e 0x143428784b9086e 0x269e4478a3509da) (w 0x11aa4ddc4990b21 0x209c42b85910932 0x5d409688e303de 0x1194247805902e2)) (q (w 0x14b402d891c939f 0xa2248ec8e30ed6 0x194c67642898caa 0x275e119861f17ea) (w 0x208412e86510fb1 0x275c14a846b17ea 0x15c425c844b007a 0x1b24286850f14fa))) (q (q (w 0x28d444b87950ffa 0x2354544888f13e2 0x150c2768a2909a6 0x22344f9812f1a6a) (w 0xa5246ac6df086a 0x275e06e80ed09a6 0x10441b282eb1335 0x26544908c1b17e6)) (q (w 0x181c3aa499b9302 0x170c5f7460784da 0x280a4efc5cf14de 0xfb43038c03198a) (w 0x2f2a303c31910fa 0x278e47888f31836 0xe5c4cd85df0c0e 0x177c1f68b908c0f))))) (q (q (q (q (w 0x2fca4f1c5df13c6 0x23144908c1b062a 0x18c4f18981132a 0x2214192839f0c0e) (w 0x16142b785890b0e 0x1f443ad83310a1a 0x49c0918a0b112e 0x1b7c2938b990256)) (q (w 0x175c25f888d13e6 0x10d44478a3513e2 0x1b242768543072e 0x278e1f08d068c0f) (w 0x15bc2f88afd1109 0x223c4f8888d0a12 0xe8c1924a4381b2 0x1c5c44243a38d4a))) (q (q (w 0x1b244f18a430746 0x223427686df0662 0xe8c4424a43886a 0x290c4cd85870e26) (w 0x136430380e902ce 0x82425f88e30ed2 0x13b436f86c90bae 0x22343ad83310a86)) (q (w 0x27c451a88970fa2 0x49c0918435111e 0xe5c5cc812b025a 0xe7e1cf83248747) (w 0xdbc30b8c0b18a9 0x263419386f70c6a 0x2e42303c0cf12da 0x1754303871387c2)))) (q (q (q (w 0x1d541fa839f110a 0x119450583310d92 0x13b436f85430a4e 0x1a1430d439f93e6) (w 0x1d045608635049a 0x11944b6898d019e 0x13b436f85430a4e 0xdb22eac88d13e6)) (q (w 0x1752303c6f70822 0x177c1cf870f14b6 0x14342c281230eb6 0x112c14a84d50ed2) (w 0x1b244478a350a1e 0xe8c5cc8127025a 0x13b436f85430a4e 0xe5c21a888d13e6))) (q (q (w 0x26543038920873f 0x1d5c2eac9db1302 0x48c3ad839f0c0f 0xe8c1cb8b990256) (w 0x9bc163823c873f 0x278c1a54a4384d6 0x3a406c875b14a7 0x1d843e08a4303fe)) (q (w 0xe7c0b3812701da 0x1f445cc812d0746 0x181c1cb8435112e 0x2e64091812b0746) (w 0x16421cfc3970eb6 0x2d1428643a38eae 0xe7c553c5af0c0f 0xe5c21a888f146a))))))) (q (q (q (q (q (q (w 0x2ab636484ed0a86 0x2ab406e85b109b1 0x175c11a8209097e 0x150c27686df0d92) (w 0x223c4f88a350662 0xe5c21a888d1512 0x134c3ea4aad873e 0x15c42c889a710a2)) (q (w 0x13b4286850f0972 0x5c24d3c88f146a 0x2c06471876b00b6 0x2084296800308d5) (w 0x12743ec88e31602 0x1b7c4c78b1b8b6a 0x22344f988970f2a 0x143428784b90ae2))) (q (q (w 0x28d427685430d92 0x2c8e1cb8435111e 0x19444bd81ff1845 0x1e5436f8b231636) (w 0x22344f989f1112e 0x112c28684b90ae2 0x223c51a84ed0a1e 0x1b242a18397086a)) (q (w 0x2c8e3ab89e08ca3 0x12e422586511636 0x1b24286850f0ae2 0x1e542a184ed0dbe) (w 0x27cc4478a35112e 0x19461cb8435111a 0x14b458dc04504d5 0x290a597c12d00b6)))) (q (q (q (w 0x1d8429687c102ce 0x1f442768b2f13ae 0x3b444689f3112e 0x294c5d14b3d81ba) (w 0x2cf40ff80e901b2 0xe7c556875b0ca2 0x1b7c2a18397086a 0x1aee35d8a9296ab)) (q (w 0x30744f188f10692 0x1f5442883a296ff 0x7fc3ab8c2e8747 0x19440748b3d01b2) (w 0x1b7c2a18397086a 0x1d6c1cf8aad16aa 0x7fc47a834a873f 0x143c2f880d901d2))) (q (q (w 0x28d421b843d1306 0x1d4c30f443d93e2 0x4bc69a8a891072 0x1b7c21a888d13e6) (w 0x12fc6384651872e 0xc8413682030592 0x16c59783510d52 0x19444eb82311652)) (q (w 0x225c3e887fd0d92 0x235444789f1146a 0x34d42a184ed1452 0x10d444689f3025e) (w 0xd42164c6df072e 0x253c11882eb17f6 0x23fc30f83df13ae 0x3a41648653131e))))) (q (q (q (q (w 0x4bc51488d51a6a 0x27cc544843d073e 0x223c44687fd0fa2 0x1b241cb8435112e) (w 0x1d6c2a184ed0dbe 0xe7e52d89528593 0x161422584d90b0e 0xcc4276850d0a1e)) (q (w 0x1abc09681271282 0xdb437b894b0bae 0x48c09589090822 0x1e7c603443d927a) (w 0x12fc21e80d901d2 0xdb437b894b0bae 0x48c09589090822 0x13b436f86c91732))) (q (q (w 0x28d43ad893f0a86 0x10d4446888f13e2 0x12fe164893d01f6 0x24242088c9d1965) (w 0x12743bd806703d2 0x196c2968c1f09a6 0x40401c84d9024e 0x1b7c1ef8b6b0222)) (q (w 0x225c3ca85df0662 0x24fc49e888d13e6 0x16142b885af0eb6 0x143c225850d0972) (w 0x10d44478a3509da 0x12fc4a686c90a86 0x175c16480fb1282 0xe4540852c8223)))) (q (q (q (w 0x16d4080843d0fb2 0x23b41ef811116d6 0x12e4389895306f2 0x143428785710b0a) (w 0x150c27686df0d92 0x28d44a689410bbe 0x10d444689f3111e 0x1d6c164893f01f6)) (q (w 0x32e40e34039897e 0x177c1ef834b144e 0x36407488ed019e 0xb243ad893f0072) (w 0x7a40c780c48073 0x19c092832303da 0x12743cd877b0ed6 0x15c425c844b007a))) (q (q (w 0x143428789fb14fa 0x13b451484d30d92 0x1b7c0978d350a86 0x4462d285ce807b) (w 0x3a44768c8d0b5e 0x1e544478a35007a 0x253444a88970ffa 0x27cc0978d351282)) (q (w 0x1b7c07d8435111a 0x22201cc2c90072 0x13c2044c83100d2 0x63e21c812d024e) (w 0xb2625c89f30a4e 0x262c21ec63d1a2d 0x74012826f05d6 0x49c44b87d109e2)))))) (q (q (q (q (q (w 0x10e428684b9025a 0x22344f986df0a4e 0x223c51a84ed0a1e 0x2e643648543086a) (w 0x9ba25fcba3072e 0x740128c170846 0x143428784bf0592 0x225c3e887950d92)) (q (w 0x1b7c2a1888f146a 0x2e6421a888d09da 0x161452644bf872e 0x7240c980888ca3) (w 0x12f405888b70b4a 0x194428584f1096a 0x8bc23382eb0132 0x88c1358a4304de))) (q (q (w 0x1f4452989e303fe 0x223c51a88970f0a 0x10e43b087c10efa 0x22344f985430a4e) (w 0x1b2436f84ed086a 0x2c64c588f3121e 0x84413682850479 0x2e8a11eca430f12)) (q (w 0x5940b3875b0162 0x12fc06c80e901da 0x4b4093812f0072 0x2c61cb8b990256) (w 0xbac25fc3e10865 0x74012865184de 0x49c44b87d109e2 0x149c21c8b99025a)))) (q (q (q (w 0x12e444689f30dbe 0x150c364850d0a1e 0x10d44478a3509da 0x1d5c4cd4653872e) (w 0x24823cdc41d0cb7 0x1e6a08fc981023e 0x9ac115811f06f2 0x194c164801d004a)) (q (w 0x1f44364850d0a1e 0x48c4478a35112e 0x150c5cc812b025e 0x10d444684ed0dbe) (w 0x22d42174653872e 0xca404c8a1f015e 0xa941a4829b050a 0xcc40ff87890422))) (q (q (w 0x24341f088970f0a 0x1df432880cf183a 0x1da43dd823d08ce 0x1f4421c87610f82) (w 0x150c2938331112e 0x22344f984ed0dbe 0x5940b3865b086a 0x194c06c80e901da)) (q (w 0x4b409580b1083a 0x2e64091812f024e 0x10d444b87d10072 0x10dc27840af872e) (w 0x16bc2e740b1824e 0x2a9a108c58502cb 0x28d427685430d92 0xe5c11ec435111e))))) (q (q (q (q (w 0x16d44c84651815e 0xa243b5888f146a 0x1b7c276888d000a 0x4b407680dd0d92) (w 0xe5c21a8331025e 0x27404542898a86 0x64c0ca88310532 0x294c0e4802f0576)) (q (w 0x23cc4ca83ed0396 0x276067896d121e 0xa24259858b0eb6 0x36405785af0b0a) (w 0x1944095812301d2 0x2c2144c039025e 0x16944ca40b1825a 0x1d5c3ad88f3013a))) (q (q (w 0x4ac09180d90b5e 0x142c05884b3025e 0x150c27686c90512 0x10d44478a350072) (w 0x3b407480af072e 0x287c5eb409d8ca2 0x24340ff822104de 0x266c60e8b7f12ee)) (q (w 0x1d5c067841d1836 0x27421a88970fa2 0x3a406c83970072 0x59c095812f0246) (w 0x3374664409d8ca2 0x2cba04ec651013a 0x1ef448e876b0f12 0x2fbc16c80888163)))) (q (q (q (w 0x65c04588310532 0x88c11083290656 0x294c1a281c90396 0x243c479899507da) (w 0x26542d280cf1316 0x16c424e84b30eae 0x3a406c88f3131e 0x2c4057852d09a6)) (q (w 0x3b406e809d0876 0x1f4444689f30ca2 0x1b7c1988039112e 0x1b242768397086a) (w 0x2bc2dc875b0a86 0x2ca457e8b2e8113 0x22344f988970fa2 0xd5c3a98d008163))) (q (q (w 0x2c414a823306a2 0x260408888f08163 0x2c460d8c070b5e 0x2a243fe87571836) (w 0x27cc21d852d09a6 0x10d436f8897111a 0x150c36484ed072e 0x3b406e80e901b2)) (q (w 0x9ac3c4826c8163 0x274058808881bb 0x1e9a044c0af0ca2 0x14b40b884d3003a) (w 0xa640ca81d6813b 0xfa408082d500a2 0x301c2088bf306ca 0x4bc095893d1212)))))))) (q (q (q (q (q (q (q (w 0x2be06783df0246 0x12e469a85710139 0x276276850d0a1e 0xdb457886af073d) (w 0x2424057841111da 0x48c097812b127a 0x16143ad893f013a 0x13b436f86c90a1a)) (q (w 0x25244a689410a86 0x28d444b87950072 0x10d444689f3111e 0x24fa058c08901f6) (w 0x252405781018eb6 0x2c407488ed0072 0x16942ba40398112 0x16e4484875712a6))) (q (q (w 0x22344f980391a6a 0x23b436f80fb086a 0xe604480b101d2 0xcd418e885f079d) (w 0x22143ad8957040e 0x12642b782950bae 0x1da440386df0b22 0x1ccc19a40898872)) (q (w 0x222057cc37040e 0x4b44f887730eae 0x1b24286850f0972 0x2c0442b888f146a) (w 0x13b436f85270872 0x2e64093888d13e6 0x150c21a88970f2a 0x4b409384f1035a)))) (q (q (q (w 0x1b7c29384391732 0x143c25c888d13e6 0x13b42a186c90a1a 0x2c621a888f146a) (w 0x1a941b483f50ea9 0x263457d86f70632 0x127455e820709aa 0x10e44c7895712da)) (q (w 0x16243ad84ed0a4e 0x282c4f887730112 0x143425c812f0246 0x10e45808857025a) (w 0x22344f986df0a4e 0x225c3ca8b99024e 0x223c51a84ed0a1e 0x2263648543086a))) (q (q (w 0x2241bc80af11dd 0x143444b87730dbe 0x28d427685430d92 0x13c40588435111e) (w 0x10e45cc812d024e 0x22344f986df0a4e 0x1b24286850f0972 0x223c51a84ed0a86)) (q (w 0xa2c4024089886a 0xc7414f80af879e 0x263c4ab8afb066a 0x59e0da83348163) (w 0x1dcc21189570162 0x28d4276850d112e 0x1b242a18435111e 0x9ac1378757058e))))) (q (q (q (q (w 0x22400e8025182e 0x150c27686c90a1e 0x28d444b87d10f2a 0x255a044c435111e) (w 0x22407780b18eb6 0x1bec0b180391a52 0xc941cc8b8a8113 0xa5421785d7110a)) (q (w 0x23bc24c856f07ce 0x13b436f86c90b22 0x255420884390ed2 0x21720ebc0cf12d6) (w 0x1cc03482898022 0xc5431a848f0d72 0x7b445985cf0b7a 0x33c4b1844702ea))) (q (q (w 0xa2e31a848e80e7 0x133c03982d980b2 0x162455e849d12c6 0x2594485896b03ae) (w 0x4ac09788970f2a 0x4b4471885708ca 0x149c21c8b99024e 0x161444689f30dbe)) (q (w 0x143c28684b9088e 0x10d44478a3509da 0x199a039c6c90a86 0x81c0ebc3350556) (w 0x225c3b98073186e 0x149c21c88e310fa 0x2e6444689f30dbe 0x1b24286850f0972)))) (q (q (q (w 0x223c51a84ed0a86 0x223436f82c9086a 0x1b24286850f1732 0x223c51a84ed0a86) (w 0x2e2a039c757086a 0xf9c21781c9032a 0x2554208896b0b4a 0x2bb43ab80cf1216)) (q (w 0x4bc03980d901de 0xa22039cb990256 0x173c271809b0b7a 0x26b445986751906) (w 0xf94477822503da 0x25ac208842f07ce 0x33c4aa890b12c2 0x208c24d85908513))) (q (q (w 0xf3c40088070ece 0xcd418e81b5053e 0x161420e828915f6 0x9bc163875705d6) (w 0x12e4225802504d6 0x305c286850f088e 0x1cc00a80ed00c2 0x2e64097812b0112)) (q (w 0x1e542a184ed0d92 0x28d444b87730fa2 0xe46948435111e 0x8f2039c6fb02c6) (w 0x1bec0b180391a52 0x16c4449408980e6 0x16bc0888b5c8513 0xe404480ef15da)))))) (q (q (q (q (q (w 0x82c19a407380e6 0x1cc08040898782 0xc646228b8a8203 0x175c1f38885085e) (w 0x161c14a88ed12a6 0x250424c856f0b12 0x27cc36f85270a1a 0x10440968127111a)) (q (w 0x2424097893d0202 0x143c2258b990256 0x13b4039893b01de 0x34a421a888f146a) (w 0x150c37d81630072 0x309a155c0cf0d92 0x1f6c1628bd10c6a 0x22c419a852f0416))) (q (q (w 0x253436481ed036a 0x5d2105c0cf01de 0x254c2c8820b05b2 0xaac55e894b0eae) (w 0x253444b87730f2a 0x119428684b9088e 0x22344f986df0a4e 0x1da4080812b1212)) (q (w 0x238c42b812d024e 0x24ec077850f0896 0x10d44478a3509da 0x34a45cc86c90a86) (w 0x250437d81630072 0x12e40c7420b80e6 0x2994559836e831f 0x33c3a0842f0d5e)))) (q (q (q (w 0xaac39889528557 0x2bec19a83190772 0x1044105818f004a 0x4ac49e89090202) (w 0x2e642938123025e 0x27cc44b87730dbe 0x14342878585111a 0x150c364893b01de)) (q (w 0x10d44478a3509da 0x1bec0b180391a52 0xfc0f8418f80e6 0x175c67589a683e3) (w 0x1dac23581ed063e 0x5c460f803f00ce 0x1dec47188150a5a 0x1b7c2da849d105a))) (q (q (w 0x22344f988970f2a 0x112c2b8850d0972 0x28d427680ef0a1e 0x1b242a18435111e) (w 0x24ec4a6894100cf 0x1bec0b180391a52 0xdba105c18f00e6 0x64c37b882900a2)) (q (w 0x6d411c88ed1296 0x2bec19a83190d52 0x5400e802501d6 0x3bc4a087c711c6) (w 0x4bc49e812d0246 0x77c449812b1212 0x24f4484841103b6 0x48c097812b0a4a))))) (q (q (q (q (w 0x15c4080820b013a 0x1e5436f818f0b5e 0x2a244f988970ee6 0x12e44a68941111a) (w 0x24ec077850d0a1e 0x13b42a186c900e6 0x34a421a888f146a 0xe637d81630072)) (q (w 0x40601c8929153d 0x10d44478a350a1a 0x63e364854309da 0x1f6a105c6350915) (w 0x2214101867f0642 0x2a242eb8a030c3e 0x233c38988e68593 0x1b441943258bbe))) (q (q (w 0x5f40c080fd06f3 0xe7e38985650bfa 0xc9601c87290649 0xfa608483df16d5) (w 0x16140c787570649 0x10d44478a350a1a 0x63e364854309da 0x233c2c281d51729)) (q (w 0x14343ad88d311ba 0x1b2421a888f146a 0xcfa0eac4ed0a86 0x8ac193836b0d5e) (w 0x108e2b28aae864b 0x1b244478a351265 0x7542768543086a 0x299a0c7c039031e)))) (q (q (q (w 0x12fc1a1842d0e3e 0x293a0eac3e114b6 0x221221dc467045e 0x1c40c74499873a) (w 0x126e0678b34831f 0xa622b7c24f0c39 0x33c1b4840b081e 0x16242c68cec8aeb)) (q (w 0x6461a465181e6 0x64010826e8ca7 0x8605a80648033 0x19632b86551109) (w 0x195636483e11719 0x260232bc4ed0a86 0x3643ab8c1b180e 0x10a232dc331031e))) (q (q (w 0x22741a583e91692 0xd343ab8c1b120a 0xbac32b8b950cb6 0x36401c89670032) (w 0x2e640c785090b0a 0x225c3e883310202 0x33c21a888f146a 0x150c28486548033)) (q (w 0x33a447343e989da 0x642c783e90cab 0x4044478123146a 0x36401c84351732) (w 0x660388331031e 0x70c0bf83250b4d 0xc9c1a381ff0aca 0x1b4418410192da))))))) (q (q (q (q (q (q (w 0x15940e1817f1a3a 0x1acc1ec81a70eda 0xc9c1ae8595068a 0x7343ad896d0202) (w 0x149c02181230276 0x6b41c586df13e6 0x15940bd4101819e 0x1b244478a3500b2)) (q (w 0x4ee2a1888d13e6 0x5ee01c8729153d 0xa5424e87170591 0x37413584490bd2) (w 0x1eec3b586c90a16 0x8cc14a417f8ed2 0x2fbc267817f0593 0x5ec2d085950276))) (q (q (w 0x364080875b131e 0x34f40608a9f0fa2 0x223c51a850b0046 0x149c021838b0032) (w 0x225c44684ed13e6 0xcc40c78b99086a 0x1b2436f85430072 0x4063ad8ba28033)) (q (w 0xbbc57940198032 0x3644f780188277 0x33a200cc331031e 0x2e545cc817b8246) (w 0x63c06c80390032 0xcd200cc0710662 0x2a7a0bfc2010782 0x6405842ef8072)))) (q (q (q (w 0x80414f83348163 0x164150826e864b 0x2634103887f192e 0x1594105844f091a) (w 0x225c3b987d10eb6 0x111c392846513e2 0x1b24286850f0972 0x21f440f888f146a)) (q (w 0x27cc29380430ed6 0x1b7c2a18435111a 0xf061c58b9909da 0xee43ad8a4d1315) (w 0xc7c19d8339040e 0x161444b87730782 0x13b42a186c90a1a 0xf0621a888f146a))) (q (q (w 0x4cc51d820709e1 0x149c02188970ee6 0x2e6436f888d13e6 0x1b24286850f0972) (w 0x223c51a84ed0a86 0xee452643e9886a 0x1d6c19a898b0b4f 0x16141e082050896)) (q (w 0x1dcc364850d0a1e 0x150c4478a35112e 0x23ca1e0c43509da 0xf043ad80f51556) (w 0x48c06c8ce88783 0xf0405845e99732 0x233a058c03905de 0x5ee5cc80d902f6))))) (q (q (q (q (w 0x1d5411984d50d01 0x1004190871906a6 0x5ec0c74287850e 0x159431e848a82f7) (w 0xe400c817a831f 0x81c0eb887e8033 0x207c43e844f02f7 0x225c3b9838b0ed6)) (q (w 0x27cc293804313e2 0x1c945cc86df111a 0x1b24286850f0972 0x223c51a84ed0a86) (w 0x30a415541d7886a 0xce446483b90822 0xaae091831f0262 0x112c19a85a711b9))) (q (q (w 0x234415581d7040a 0x143c5cc88970ee6 0x150c364850d0b0a 0x10d44478a3509da) (w 0x28ec10283e883af 0x1dcc1c581d70557 0x290a0ebc435112e 0x81c50188df05b2)) (q (w 0x237410385f3088e 0x16941f386c9149a 0x38c07b87610f82 0x231c44c86610716) (w 0x287c21642d981ea 0x34bc16c8bdb1192 0x231c44c83e70b4a 0xe40eb80d901ea)))) (q (q (q (w 0x223c4f888970fa2 0x27cc293804308ca 0x1b7c2a18435111a 0x75e0678b9909da) (w 0x225c3b9817b09e1 0x143428784b913e2 0x21f44478a350d92 0x27cc29380430ed6)) (q (w 0x1b7c2a18435111a 0xb661c58b9909da 0x29340678b8f12ed 0x81c1e0c3b905df) (w 0xb6418f833b0672 0x161439288970ee6 0x13b42a186c90a1a 0xfa621a888f146a))) (q (q (w 0x81422583c10669 0x143c44b877307d2 0x150c364850d0b0a 0x10d44478a3509da) (w 0x225c3b9838b0556 0x300c50143c1886a 0x5e402c8a4304de 0x225c3e885430892)) (q (w 0x221a0bcc87d086a 0x5e428588830842 0x150c27686c9040e 0x10d444789f1146a) (w 0xd8c4bb41798e4a 0x111c0c783e9819e 0x1abc2ba442188ca 0x23c4334833f194a)))))) (q (q (q (q (q (w 0xfa417783e707ca 0x1b24210850b0b0a 0x5e407a888f146a 0x38c07b87610f82) (w 0x149c02180d902ee 0x150c21a888d13e6 0x2e6409184ed0dbe 0x1dda0bcc38b0782)) (q (w 0xaa405ac26f016a 0x1d52177c38b053e 0xbbc1e784010e32 0x134414a84d509ae) (w 0xcdc1c587631006 0x1c94364820705a2 0xbbc19b44218636 0x100457980990402))) (q (q (w 0x12d414a8277080a 0x5dc40f844f092e 0x38c07b87630efe 0x13b418d80650716) (w 0xc6c10089f889a3 0x2214387874089ab 0xa7c13382330962 0x135419b83b9079e)) (q (w 0x13442858585050e 0xc6c0f980650842 0x1ec4401817917b6 0x5dc3b188271102) (w 0xf0407a80f701c6 0xe41c586c903ae 0x1e143b987d10ffa 0x2a244478a35112e)))) (q (q (q (w 0x27cc29380431416 0x1b7c2a18435111a 0x10743928b9909da 0x1352058c0190162) (w 0x1d5c16c4179840e 0x2604584892083af 0x4c419c83b90eae 0x16241e74287863e)) (q (w 0x2004521843b0eae 0xc9457987670f86 0x9ac137831d058e 0x81400e833b066a) (w 0x10c44b87730fa2 0x1b7c44689f30a4e 0x143428784b91732 0x28d427685430d92))) (q (q (w 0x75a16cc435111e 0x40420e82d9050e 0x1dcc5cc838b0d92 0x75e21a8b23112e) (w 0x48c3ab80d90ca9 0xaaa0ebcb9903ae 0xa1e21a88970ee6 0x75c14385e911cd)) (q (w 0xe41c580190162 0x113a00cc0710eae 0x12e42c888531032 0x75e39488dc8163) (w 0x23f209dc2f50275 0x18f42ff42878b4a 0x1ddc13542ab8cd2 0x1d8c579813b058e))))) (q (q (q (q (w 0x22844bb42c78716 0x82a16cc0cf12c2 0xc96469898d0aca 0x13c21e0c4971375) (w 0x1086286850f0972 0x125e07b82051475 0x109205ac38b0169 0x7d40de41af835e)) (q (w 0xfa61f4898a89ab 0x2c6a26bc5650ba1 0xec13545a7807e 0x169e2d3852d0082) (w 0x3d426b8111118d 0x260456f89048bd3 0x181c07a85e9132a 0x1d6c06785af09da))) (q (q (w 0x6401c85430d92 0xe3421a888f146a 0xbe0178cd88bd3 0x31232acb7d0c15) (w 0xef40d881790266 0x19424b87fd112a 0xce459486df111a 0x150c364850d0636)) (q (w 0x28ec4478a3509da 0xe3421a88970ee6 0x143428785710162 0x1dcc24b888f146a) (w 0x150c21a86c9112e 0xd5a058c38d09da 0x16dc29680c58592 0x38c18d84ed026e)))) (q (q (q (w 0x100438c83a68363 0xc6c100833313f2 0x9dc3a9860e8593 0x26417743338466) (w 0x22141ce83cf050a 0xcdc142c3330962 0x63424e84b50592 0x7cc26885b10b6a)) (q (w 0x19454489f30362 0x5dc07a84ed0636 0x1e643ae88010f5a 0x38c3b0877d000a) (w 0x1d4422641b18716 0xbbe1ab83550466 0xcdc17785250509 0x16e40f9818d0592))) (q (q (w 0x15b42c883c1096e 0x1ff43ad81b10a16 0x223c51a87850fa2 0x1b7c44680651512) (w 0x5dc42b80f50d92 0x1e643ae88010f5a 0x38c3b0877d000a 0x1dcc24b80190162)) (q (w 0x10d418d8b29112e 0x17a41c684ed0a86 0x312058c0390716 0xaac4c540c58a4a) (w 0x30942b6859081c7 0x142c2248288831b 0x13b418d8065031a 0x5dc42b80f5040e))))))))) (q (q (q (q (q (q (q (q (w 0x2c41038a3b0716 0x1b242f4831b1652 0xe42a184ed0dbe 0x225c3b9888d0032) (w 0x10d444789f1146a 0x135c46940b1871a 0x2c63ab80b082ef 0x8f20c6c2330c1d)) (q (w 0x1eea0d8c01900e2 0x10406e844f1036 0x4269852d0076 0x20ca01dc0010f4e) (w 0x1adc2fb40418292 0xa160708650847b 0x242c144c14519d1 0x364155c8cf12aa))) (q (q (w 0x234c144890e8593 0x36416489ef12da 0x2482164c5b90eb6 0xb2447389810512) (w 0x6401c80d90b72 0x22120d8c1b10162 0x334c46742898ea2 0x14342c285af0593)) (q (w 0x28d427685430d92 0xbbe1c08435111e 0x2f82199c62d0bed 0xa2619182890266) (w 0x296c39e86691315 0x11ac1a7852c873b 0x1dac012801d04d6 0x13b42828289110a)))) (q (q (q (w 0x9aa1d3c5b513e6 0x2fd43b58025003a 0xe9c387839c8783 0x127441083c10466) (w 0x13b401d87e10fb2 0xf3e2da89f30716 0x1944c7831903a9 0x1b7c177875b079e)) (q (w 0x223444b87d10ffa 0x143c25c85850ae2 0x13b42a186c90a1a 0xe0421a888f146a) (w 0x7d40db41d5819e 0x7c137829f05ea 0x1dac6388025003a 0xa2438c83a50eb6))) (q (q (w 0x8b41198505074e 0x1ebc41087990782 0x1f843ec87df093a 0x278401d85b50fa6) (w 0x15c425c85b903aa 0x1b7c364850d0a1e 0x1ff41c5854309da 0x28d444b87a30fa2)) (q (w 0x10d444689f3111e 0x8c14a403b8702 0x75601f80dc836f 0x75429642ef8462) (w 0x1edc3b081390462 0xcce2ed833283ab 0xe9e4b089631436 0x2a6214cc0cf0531))))) (q (q (q (q (w 0x33c50f43c1819e 0x113606787e4879f 0x2baa24bc0cf13d5 0x33c56844b7819e) (w 0x15b60678b2a89a3 0x2b9a1e9c0cf07a5 0x33c5894571819e 0x16de0678b708b23)) (q (w 0x299a2f4c0cf1141 0x33c5c7460f819e 0xf8e06783e28caf 0x2b0232dc0cf17a1) (w 0x33c1ae4667819e 0x1a060678b4086bb 0x2d62005c0cf0015 0x33c599470f819e))) (q (q (w 0x1d9e0678bc28e67 0xc223b6c0cf14c9 0x33c0074309819e 0x460678010801f) (w 0x31523bfc0cf184d 0x33c631479b819e 0xba606782e88f3f 0xd8a3d3c0cf1715)) (q (w 0x33c56f4363819e 0x1ec60678c428f5b 0x2d1a0d4c0cf0351 0x33c40747bb819e) (w 0x1f060678cfa8f7b 0x32823e1c0cf15dd 0x27bc4c740cf819e 0x4ec14e82f88f8f)))) (q (q (q (w 0x24b419087b9181e 0x6dc59485a705de 0x1ff427681d51042 0x22344f988970fa2) (w 0x207423541b78046 0xa2600182890a0a 0x13b41d387c7036e 0x225c3fe888d0716)) (q (w 0x14942da844701b2 0x150c1c084350076 0xb220dbc6c90dbe 0x2e241ce45058b0a) (w 0x14143e3865113c6 0x1b7c29680c10272 0x22344f985af0716 0x2c401d80d90eb6))) (q (q (w 0x161400c85b500e6 0x10d44478a350a16 0x96439281b10702 0xe762a186c909da) (w 0x3cc4f18a4d03ad 0x303c14e8af283af 0xbbc49683210f72 0xa544108b290b4e)) (q (w 0xe2c36f81d703aa 0x27cc44b87d10ffa 0x142c2c285b5111a 0xe0421a888f146a) (w 0x14942a186c909da 0x3643ad87c7073a 0x2c439281b10076 0xa2412c80730032)))))) (q (q (q (q (q (w 0x225c3fe888d0dbe 0x6c41c084350b6a 0xe7436484ed0e4a 0x161416482590032) (w 0x150c36484ed0a16 0x10d44478a350b5e 0x1cc05881b10702 0x75e12c80190e4a)) (q (w 0x1ddc13087e30275 0x1352130c38b0ec6 0xe94163813b053e 0x3741a788850e32) (w 0x1e643b1878904c2 0xe2c3ae87b5000a 0x2d40d982ae8277 0x8b412e80990fb6))) (q (q (w 0x221438c875106a6 0x1da43c287d10ffa 0x305407140b58716 0xc641a7826703fe) (w 0x6f405981f48367 0x27e411682a30132 0x1c641d2826f04da 0x4ec0d98885016a)) (q (w 0x127425a84bb097a 0x1ff41c086c90f8e 0x3643c287a30fa2 0x1e643b58509088e) (w 0xe2c01180c1000a 0x1df43d784b1074e 0x4e446081d50ed6 0x8c0db852d0182)))) (q (q (q (w 0x1b7c27681d7088e 0x225c3e8838b0a86 0xe0421a888d13e6 0x2c40d885b90076) (w 0x16c4392875b00e6 0x1612c80190b6a 0x3141a987530319 0x38c1f083490632)) (q (w 0x1f1c130826703fe 0x111c2da80d90eb6 0x1a9c3ae87b501ba 0x150c44689f31512) (w 0x1b7c3fe8bf50716 0xec01180050466 0x1f4403980190162 0x6c41c08435112e))) (q (q (w 0x233a011c2590e4a 0x2c42d7802309ae 0x8e12c801900e6 0x3e414287c712c9) (w 0x1a9c011850b0ca6 0x16d4002823317ea 0x13b401d875b01b2 0x642a186df0d92)) (q (w 0x1ff4039838b0162 0x223c51a88970fa2 0x10d44468a8913e6 0x96439281b10702) (w 0x8e1908498800b 0x2ce0a286f7092d 0x323c0be813d1065 0x25ac47385650bfa))))) (q (q (q (q (w 0x6429087571706 0x1412c80730162 0x2c42e400581b2 0x3160aa8364816b) (w 0x143ab803b0361 0x964058801900e6 0xee2d88d54800b 0xab4274802104dd)) (q (w 0x2641018a03134a 0x1c645d2822f0876 0x175c0f987e70e9e 0x1de43c087b3106a) (w 0x20b424e87d51aaa 0x14b426985b90b62 0x143407080c30182 0x28d44f889f31512))) (q (q (w 0x223c44687d10f0a 0xc0388435112e 0x150c36f86c909da 0x96400c80730716) (w 0x8600284490896 0x26045c181450ba9 0x26615589ef11ce 0x25b448780b31319)) (q (w 0x8d404c895711a6 0x16c42da882d0ec6 0x112c22480210b72 0xe2c05880190a42) (w 0x1d5c002825900e6 0x143406c888d1512 0x1c421a888f146a 0x142c27685430d92)))) (q (q (q (w 0x1c421a888f146a 0x862a186c909da 0x14b411984d30075 0x13b4001813317ea) (w 0xe041c585430dbe 0x80c2028c708007 0x8c42d3832106a2 0x20b43b181391652)) (q (w 0x112400185b10b6a 0x28d44f9850b0896 0x223c44687fd0fa2 0x841c08937112e) (w 0x150c36f86c909da 0x964039838b0032 0x15942fe4003800a 0xe7c09e81431066))) (q (q (w 0x177c29088e71706 0x1400185850eae 0x1c4c12c80730032 0xc2c280050bbe) (w 0x1cc05882c904b2 0x6400185850b5e 0x24a4001400584b2 0x1412c807311a6)) (q (w 0x2c00888548007 0xe3ad8002800b 0x216200cc0111065 0x860058011001e) (w 0x143406c875b0f8d 0x223c51a89290d92 0x25944f084ab086a 0x2c43ab800311c2))))))) (q (q (q (q (q (q (w 0x150c276825900e6 0xc01c88cc8007 0xee18883a08073 0xd2a039c3df1491) (w 0x26606c80e907ae 0x2c607781691a19 0x2ce364895711a6 0x30618d83771651)) (q (w 0x30e1888b4f07c5 0x37603f864b0929 0x2d6008800f0169 0x10a2071c11115d9) (w 0x1ef207cc3cf0f7a 0x44414413b87aa 0x102c3de41698016 0x2ce20c6c433085a))) (q (q (w 0x6341ea865b0f7a 0x6ce2eb85ec8363 0x6de4aa80ef11a1 0x17aa0dec03f0a59) (w 0x3c00c41d58c62 0x1fc4ce40198016 0x159406e41d78aca 0x7d62eb85f083e7)) (q (w 0x233a117c24104fd 0x8d657688c701ea 0xa62130c64b0d2d 0x272137c2fd060e) (w 0x1b7c364803d025e 0x4ac663403d8a86 0x4ac0f18c1e850b 0xa7610d8aba8513)))) (q (q (q (w 0xa7e20b84150531 0x63211cc5d70471 0x4ec1d042ab87ce 0x2c636480b08277) (w 0x18e42258abd1319 0x2e62157c4ed146e 0x2fba163c12f0706 0x192c24842c98b32)) (q (w 0xd3e16d866685df 0x19bc673873f0d2e 0x44007801286a7 0x192c34a40138016) (w 0x10602089808717 0x120b4c00f02d1 0x102c14c439d801e 0xe962158c49073f))) (q (q (w 0x196a1d3c44b19d9 0x33321ebc18d04d2 0x1afc4ad4415864e 0x242221dc639199a) (w 0x20a45cc813d0b72 0x5f42fe8c8f0246 0xe407d80d90aca 0x1432248c0031276)) (q (w 0x13b42a186c90cee 0x3ec21a888f146a 0x125e01c85650006 0x16bc5cc81231921) (w 0x12442b285fd092e 0xc49d803901f6 0x8ee166823a8923 0x25b44ca8aa511e5))))) (q (q (q (q (w 0x126633085ec892f 0x3e225ac24719f9 0xe0c01e40f9832a 0x12f607c81c8807b) (w 0x10a4264830f0115 0x3e41e784bd038e 0x3e40888b8281f3 0x27bc48240f98b5e)) (q (w 0xd2c109821901f2 0x27bc47340f99836 0x3e606c80f901d2 0x278c47986bb0689) (w 0x3e4469899501d2 0xebc47340f981b2 0x28d44f9803c838f 0x223444a87fd0f2a))) (q (q (w 0x12f621a8897111e 0x13561a68383014a 0xc443258cff0715 0x17a41d7898089d3) (w 0x1354282c4910eae 0x1d5c07c8003038e 0x20c226ac5210922 0xd940aa85d5829e)) (q (w 0x301c333823f082e 0xe0c25e45eb9352 0xbf452c44bd8006 0x105c1b280c70236) (w 0x312328c667047e 0x3240ed40c5848a 0xa7c0628831018e 0xc9c55d8b4b0426)))) (q (q (q (w 0x19dc1f686508cef 0x243c25e896d0bd6 0x13544c188d3132a 0x1244290850701f2) (w 0x3e63ab85b90b5e 0x63226ac0e3119d 0x12f44aa813b8276 0x233c4b5890b09aa)) (q (w 0x124407c895912ae 0x3e63ab85b90b5e 0x2a520e3c2c7038d 0x237225ec23f048e) (w 0x71c28243a7874e 0x71e07c84910eae 0x3640748757092d 0x31c06744d5858e))) (q (q (w 0xc9c5a587411062 0xd9452c85d48a0b 0x1414333823f05fa 0x16145b1829f018a) (w 0x17ac2a186c9194e 0x3241db82988bab 0x3141b28831047e 0x2d2c109829f019e)) (q (w 0x33e2f583271576 0xfac333829f14fd 0x175409180cf0bd7 0x8fc17e8658819f) (w 0x199c32585d582da 0x25b424b8c0703c6 0x9bc1404497932a 0x1c7c122806f0c96)))))) (q (q (q (q (q (w 0x14165b187410a0a 0xbf40b6805904f1 0x199c1a081e3047e 0x1e5424b850513c6) (w 0x27a4653884d0b0a 0x2654067890f0256 0xb1c4b684d50eae 0x1b7c36481c711a6)) (q (w 0x33e07c84910a86 0x8d43ab82ab12d5 0x233c163895512ae 0x2aa425e848e838f) (w 0x164223864b0716 0x28d4188816d0a1e 0x27a442688450f2a 0x7b409d890b0256))) (q (q (w 0x1eec15588b311de 0x25540e3875712d6 0x33c4ab88cf058e 0x1b7c36484ed01f2) (w 0x2e0a067c4910a86 0x3e629083af0186 0xa620e3c4910eae 0x335a24bc73f0e3e)) (q (w 0x3f408588310286 0x12440e3890f0b02 0xf3a0e3c5b9019e 0xc162168433060a) (w 0xf941ea87bd07c5 0x242c5ae8305860a 0x12442dc81c712ae 0xe7e207839e838f)))) (q (q (q (w 0x33a25ec44703e5 0x75a26ac4910b02 0x36425e8a2d08ca 0x71c067849109aa) (w 0x71e2b28be6819f 0x237446f89310471 0x33e3ad80ce8473 0x12464908363121d)) (q (w 0x1aa45ff83c70679 0x21043b98a790be6 0xcf6287883d10ce 0x1d5c4b683051301) (w 0x239a26ac90d0eb6 0x3642c045058276 0xe2440484908be7 0x143c51a888f086a))) (q (q (w 0x150c36484ed0be6 0x19463ab85b9019e 0x1966473813b11a5 0x2a0c68646779192) (w 0x141405946a78a1e 0x223c21a83890eae 0x2c428588c9146a 0x1b2427686510422)) (q (w 0x33c19885430dbe 0x16bc26b43898b72 0x23440db86a68a0b 0x13b41c48505036f) (w 0xcc42a186df0d92 0x16146694389819e 0x10d44478a350a16 0x13b41c480fb0072))))) (q (q (q (q (w 0x16bc00185430d92 0x1d5c3ad84908713 0x16e426a85b91012 0x940b380ea886b) (w 0x19c04e88e3003a 0x150c36f86c9071e 0x127428480cf0006 0x10dc2da85b10972)) (q (w 0x28d444b87730f2a 0x343444689f3111e 0x7606785430dbe 0x12e43e9875b0cee) (w 0x10dc2da85b10b72 0x19e3ab84350712 0x16e4464875b0cb1 0x150c06780670162))) (q (q (w 0x1d5c21a84ed0dbe 0x7425c83a280cf 0x10d403388d10162 0x33c2a186df09da) (w 0xe2421b85b50b62 0x104432d842c803b 0x24f40a2893f143a 0x24243ab89530eb6)) (q (w 0x16bc2dc801d0072 0x48c66b401d8006 0x19e41b89f31362 0x8d447382ab11a5) (w 0xcf2075c33101de 0x1d8c68c88dd041a 0x16342c4882d0c96 0x237c463813108ce)))) (q (q (q (w 0x10ec15583111192 0x10c47388d30cb2 0x223c4d88d0d0246 0x28d421c846513e6) (w 0x3ac2878a2d106e 0x1b7c36484ed0eb6 0x1d5c00e80cf0a86 0x13b449481b71252)) (q (w 0xcc42a186df0d92 0x19a411e4167819e 0x59a0dbc33f0c7e 0xb6c673420d897a) (w 0x2fbc11ec4d10d72 0x173c2de85c313be 0x23cc095864b121e 0x22da19ec99511a6))) (q (q (w 0x16403e817503da 0x234c157838f091e 0x149c2328437088e 0xabe27686df0a86) (w 0x4c43348467074d 0x192c464869711be 0x239c32c83110876 0x10c2328123086e)) (q (w 0xee01d89208713 0xabc1c4812b07ae 0x150c29380430246 0x231a021c4ed0dbe) (w 0x2372157c8e70556 0x237a0dbc8e7036e 0xe8e1158247125e 0xe9e691822904f5)))))))) (q (q (q (q (w 0x177c54e867b0746 0x21cc188864b0716 0x212447388d3036e 0x1b7c5cc89e9071e) (w 0x10a1ebc3310a86 0x225c446879513e6 0x234c19e8d0d0b12 0x33c00185430dbe)) (q (w 0xcf625c85090b0a 0x8e46918a7b0875 0x1f1442488730746 0xe243b4867b0a4e) (w 0x112c1c58131026a 0x192c46485890bbe 0x196415781b70622 0xc2a186df09da))) (q (q (w 0xcf409184b9086e 0x33c2c2844707ae 0x1d5c0b3820d0eb6 0x162402141b7803a) (w 0x27cc155813b11d2 0x225c446803b0f2a 0xcf40db8d0d0256 0x1b7c106875b07ae)) (q (w 0x7406780030a86 0x142422385850eae 0x12021c1670972 0x123c2de85c300de) (w 0xc4432585cf0d72 0x111c2c2875b12da 0x24343ab898102ce 0x11941c78b990256)))) (w 0x343444689f30a4e 0x33c021820d11a2 0x7427686df0a86 0xb))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,418460307195680044569240182838),(4,963870386419851397),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155915292),(12,1135026966690889852),(14,36573917221512752847822902),(16,1035947774888738918),(17,1022574140041488761575499587639),(19,66498889919007499012456581),(22,972885831676248197),(23,98967322140813),(28,6198790622437203173461),(29,9298028308494352875550),(30,321047155025504792638101754159215139189909801022988308),(32,76167972019532010070442038),(41,9076770979996205637767),(50,15237542093418975084594),(51,103067161810761320722260053),(56,466985),(57,106115020169373),(66,38365811920806453636391324482660539411576364630033),(68,93091014645394101443600404),(72,389300641935207681905832873525591345864708),(73,15503401095),(74,20771581045701230103588048549137530900),(76,475423685399129162254771232789),(78,2096708343687157076980366556645598685327418915267044098068),(82,1491011),(83,1032478869355459468289500438581),(84,7600914342913118437519),(87,307041168638452088749129302044),(88,2454463747326589378295916654927897),(89,261366768508411777458722016411404252889152),(90,981897982156111924),(96,933443362874238885030605004807),(97,106115020169375),(98,855784545857036423),(102,103669742742809814099181590),(103,4464589504578656575540),(105,9335097462319832506541),(106,8560316189677756973254),(110,118760410521753),(113,9335052399376060325909),(114,14942159953224739758086),(117,453137137102696590190748016661),(124,7121258456901495808087),(125,11274756136),(128,16913006713),(131,31133566349611409837785129),(136,16980361373),(137,8449599696438547423365),(142,14429708423),(143,76169447826614099730939934),(144,1044962121640173764),(146,93696104730989123407650835),(175,3449191),(178,1802335),(180,981897982156013608),(187,122058676109336),(188,3456759796463128548495021636956875970997960708),(189,495510283129988030049272807306374804742164),(191,93089686439286747905204244),(198,106115490046121),(199,125907370541209),(210,93091568025198314727579668),(212,125908511039623),(213,127008022667411),(215,6490532024114058090652241221607445),(216,139101174423721),(217,107598678076773038438522916),(222,846786653429897554813570326535),(224,19275996696640531701629421660118761508),(225,68916741526723104842367124),(226,2924853),(227,12282175623),(231,869289845570257032),(234,1040457421158686884),(235,13288939673),(248,653653801574235836525544808452),(249,13154721945),(250,107598678058758090038738980),(251,1130524467044843668),(252,1802453),(253,2072789),(254,8781695141208258961583),(260,881448370657337264749968433157),(261,127008090144964),(263,10773348923201055662084),(264,778333),(266,8560081978854747472005),(271,93393799624234754296659988),(279,8560077473055761301639),(282,810733705034899477),(285,10847144917140509089798),(286,1139538262832423069),(293,972894627769155717),(297,3547423),(301,120960776331471),(304,15839133865),(308,106115154436246),(311,12483698857),(314,118757524660360),(315,767558491468922935149192454185),(322,693273021577830175329086578713),(323,1139536064882180124),(324,164716274055689075976741786635465931300884),(325,127006882168968),(328,1022566885453503851782761398297),(330,30830486412040401280090116),(331,767553956484439344097144332313),(332,12483674284),(334,1031427681043259561),(335,105015642783903),(339,1639378441399271461),(341,1139516820879122589),(355,36573843389496063554936857),(356,76472712479359561232523328),(357,735371445984768881072695320617),(359,11437508280944943357974),(360,487333532955966191557898434356806246760452),(361,128452426897000134244352014),(364,1026926824623882292),(372,106115020087441),(374,14905446628855839596585),(375,972886384317898888),(380,32038895664264827462058000),(386,139101174309023),(388,106115355779217),(390,139103791587473),(402,7305793464275908952088),(409,129757876101316),(410,11363464596172608667668),(415,139105000005852),(423,1139542110049312945),(424,11437260579666835849238),(425,1139548160249143477),(428,6715326459403781218327),(429,2231322579063310946018978504687638),(430,9076662876011016405140),(432,1819512527936544812),(433,16980123831),(434,104465886920854),(438,1107989974220185750),(444,9297848144166145523836),(446,139101979811997),(453,15973351593),(457,1116991673835397161),(462,981897982156128310),(463,106115691372716),(464,106115154444447),(465,7261555775244954236806101858033688),(466,869298094457880748),(467,70126110063690805182537894),(471,139101174407337),(473,1031445275444158612),(474,215427259092119380839597580313),(480,14497145029),(486,1116998272918429737),(487,106115691282591),(489,106115557081245),(497,106114684649631),(500,1139536056761712694),(505,2393611563733162676467502080507924),(507,544755279439118144215819878532),(508,287228385649131817761157406740),(510,419247152002633912475250924964772682301446),(513,2040039),(522,1040432131384615062),(524,136352327770232),(528,462803294846874055095127070720216266752004),(529,84122707067025),(541,1040440377856041110),(542,16980418736),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,124804368744580),(550,1040435979809554582),(551,1459221259950268420),(561,1026937276964839556),(565,1468229558850871302),(573,8191327264457945718919),(575,1035945575865442438),(587,1139540460714705068),(588,107603142224867673034735652),(589,9335183005420965167254),(590,15053020595190753755202),(592,112709740839044),(594,71335183677961894102401192),(595,113809252466820),(597,1376313),(598,120406322233476),(599,59155351767262780600931854200850915426),(600,224307217989731),(602,1040435979809603753),(603,106114684543133),(607,139101174407344),(610,887303695062114436),(616,139100905914525),(619,1818777),(620,1391855794901880760644471231527439391342803314363532880884645738102788),(628,8486475169086804861097),(631,732891939128536606404528775175),(632,30225949706249592599789572),(633,1116992766971650089),(634,896324638145159302),(635,344407298485793898796376122307242885414932),(641,9224480046622621188243),(660,12617996333166656798742),(663,762606126184779814531544555545),(668,999917878962077846),(671,14430101654),(678,125908511531215),(683,16711868569),(685,16711852215),(691,93091014622876103306788905),(693,2535603289261842429467073706270749),(694,106115557138606),(695,74357498236005667501957255),(696,1135037963552194764),(697,968378385771675798),(698,9076667379610442629270),(701,1031443076219043987),(703,20273120547284908781218140492195577876),(704,11342651540),(712,106115154444445),(723,465555461777269711263840507267469782843399),(729,2474681780119004701627357191184404),(731,12953551007),(746,46527685824639053857624754786484273172),(748,125359158239381),(750,15436906723),(756,12953510069),(757,76471531784143406464491670),(759,9335097462319832539309),(761,11342651413),(762,11437512780696078508057),(766,118759403757701),(771,102766885544078147882467348),(775,105015844151461),(776,129757875667111),(778,131404995559591),(781,1071984270166769830),(783,13208364209366676987945),(793,9076770979996205965510),(800,2040037),(804,1121489226148790296),(806,16711876777),(807,7646760601025529179849719768604697),(809,89464347826474012186419205),(810,32702415028987521927355516847590045967915260461060),(811,12953551031),(813,139101174472878),(814,693273020434019437374643249160),(815,74357424264358147099312296),(819,139100905971886),(828,1135037413527748780),(832,106115624247441),(836,131407076245678),(840,130857454379173),(844,262463237744553761983627837444),(847,11363577188362450542617),(849,138552827387990),(854,1139548706582012052),(860,139103791849648),(866,139102651064516),(887,1818839),(898,136904768807128),(902,2150190453584401461496005454520324),(903,1139536063003795624),(906,139102919237789),(909,1139538264443027620),(913,138555311210682),(915,139103590326429),(916,1802393),(917,125908578640070),(919,299612623073582792313586130969),(921,106115490046097),(942,1751936540138848260),(943,11437233557518174904345),(944,1769950938648330244),(945,1787965337157812228),(946,9224480048822248685746),(947,76471679389621192861393041),(948,1823994134176776196),(949,1842008532686258180),(950,1139531664621707438),(951,36572293687334791498874900),(952,3514653),(953,3547445),(954,9076816018191838306482),(957,3350793),(959,9335097442526072922257),(961,118211795779732),(963,1769972931565568044),(965,1318510146938183532983522861252628),(968,127241508693904909555367944),(969,3514649),(970,3547417),(973,76473634933671682308096188),(974,33551491928950896100589612),(975,1139548157161939118),(976,7969952822021810364549),(977,3547421),(978,3383583),(979,12953534641),(980,3514655),(981,1116976274297233449),(982,12953510045),(984,981902929958592644),(987,3219749),(990,106115355779241),(991,3186983),(992,106114684666013),(993,1040433780048076967),(998,972894631594500229),(999,3481897),(1000,3547433),(1001,307041169708493860410606764060),(1003,1108005919353659590),(1005,1819512527466643500),(1006,1842030525603495980),(1008,14942340130748496445506),(1011,126035018231867610875183154),(1013,2531609),(1014,3121461),(1017,139101979844796),(1018,2924855),(1022,3547447),(1023,3252549),(1028,100616656642201),(1030,1107989974220185766),(1033,3547457),(1035,1022566885453503851782761398294),(1038,3318087),(1042,125908511531156),(1044,756685010740740136),(1045,1026900988382969956),(1046,14610298737421724516418),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1053,103065538357668497993728060),(1055,3514709),(1057,2150128559605231334346751075393563),(1059,103065279950113134065795094),(1061,3514711),(1063,963850593599782998),(1066,819735405523927094),(1068,1035908187637710950),(1069,684627416702812184),(1070,810728206269186100),(1073,972895730301067411),(1074,9150553435095270719608),(1075,3481957),(1076,107900909459610304393134148),(1078,106115624198311),(1080,75564874335441879278198931),(1081,3481959),(1082,2941239),(1087,7221300422609028972431230869250068),(1089,107598382910851808959569961),(1090,124826092412252981700476978),(1092,972894631594926228),(1093,3434472669205577010997255577311419462680887300),(1096,8560104498502420471974),(1100,139104060186781),(1101,125908578640008),(1103,1108012515215138985),(1106,972877037260972165),(1107,1117012568181407864),(1108,1031423832416747653),(1116,126034796825896133218549796),(1125,1802455),(1131,15369183365),(1137,15089828501747556081668),(1141,92919001432212),(1147,887309742174822532),(1152,139105000063037),(1155,693273021577830168731614085127),(1161,711649014467035166),(1169,1531272257522393141),(1170,125908376821907),(1171,15369674888),(1172,1253469),(1173,9150409303414520447096),(1175,13208413752811003355174),(1178,1040432131183337631),(1179,13872496534515737878569),(1180,127005338443912),(1185,8560329705973257527462),(1197,8560329705973257527465),(1207,1062977069301235887),(1208,12953452607),(1214,556758779173054506858215528194726961496068),(1218,76473007690308537493561500),(1228,11437526309087281061919),(1230,118760544739464),(1231,9076798003793396162710),(1232,125358553636981),(1233,70126147096801536703266948),(1239,1139529467276443844),(1240,12618117933655130808342),(1250,981902380337037398),(1253,1035953266741813289),(1255,14062130189804028540437413788047707933858803634155374208253956),(1267,127558718431408),(1268,103367511432038939215175702),(1270,1040440378728456328),(1271,139101174407316),(1272,3416421),(1273,3383639),(1274,3383607),(1275,217894373905014535678849130504),(1277,693272719272588296476533399572),(1278,19608019702233996569353263451172159508),(1279,84931392682915844300881942),(1280,12617996333166656643094),(1281,36573991003988746660413476),(1282,93696104730989123407880214),(1283,93694961032856553415680031),(1284,1116976830026424440),(1286,6936791010669057171596),(1287,1108016912255041711),(1288,120960776265887),(1289,972894631594459269),(1290,972894631594729605),(1291,972894629648466067),(1292,762606125262424593148619759641),(1296,108203214782563847118823494),(1297,14563606552),(1298,8117540287063797440665),(1300,103366404595866019574505497),(1301,19608465930100859682899665421626540052),(1302,36573474423088291454156820),(1303,2548021),(1304,972877583123660840),(1305,113643491678315717419524149),(1306,3416405),(1308,1139538264443338948),(1309,11363739315200122454036),(1310,1040450275608510614),(1311,19275672131039408277628379748389519372),(1312,118761551708365),(1314,14765711567),(1315,2810177),(1316,12953551017),(1317,138553766912117),(1318,139103590645948),(1320,2040023),(1322,103366241001619),(1323,117110606307475),(1325,1139548159443738805),(1326,990910679572783237),(1327,120960709206164),(1328,2352974934330993490893130210467860),(1329,2109620692288900960889202582781972),(1332,3416373),(1333,1116972980930379896),(1334,139102986543292),(1335,139101979771037),(1336,84931429423264009921380372),(1337,136354877857879),(1338,103065206019002957306298388),(1339,2924885),(1340,19275915559573569796066474858350149652),(1342,693282995252875096854754394120),(1343,855784546259771542),(1346,990910679572709523),(1347,118757524684935),(1348,3383655),(1349,139104194724069),(1350,7010478902823754031246),(1351,1032468592268291441402105470996),(1352,127005405552775),(1353,139104999612573),(1354,131407076188334),(1355,130857454641349),(1357,12953567401),(1358,139103791587497),(1359,105563317805080),(1360,1107986125795221654),(1361,968374537145335958),(1364,106114214838408),(1365,16979828889),(1368,118757524684945),(1369,106115489980583),(1370,130869466852455905547681800),(1371,2393611563128552188202895053864980),(1372,1044961022799683748),(1373,103366375415972),(1374,2096542207671053905721006649448592403062715895584928088068),(1375,1031427681043259565),(1377,16712007911),(1378,16712007863),(1379,93091568025198314727579684),(1380,11363577185613537116185),(1381,1031424932129874068),(1382,93696104730989123407880230),(1383,1396151622304178214),(1385,9298028306845488439452),(1386,9224412492627606724791),(1387,56496977043998783962672026143597174866),(1388,2810167),(1389,986407080079966358),(1390,1139511323186667653),(1392,103366625961301253502320695),(1393,106115624206397),(1394,15973810349),(1396,103669742715787666243502102),(1398,810733700538114069),(1401,1783483730447679532),(1402,1108007568553975958),(1403,139100369068205),(1404,99517749108884),(1405,93090424309049696622772249),(1407,9335097462319832473764),(1409,2793753),(1410,84931392655893696445202454),(1411,972894631259308180),(1412,106115490046111),(1413,19275672138467955724196192034754838548),(1414,19275672138467955724088101795205906440),(1415,84628017489329076144701465),(1416,36573474445607390108893204),(1418,9224227824150620070042),(1419,93696104703966975753502742),(1420,8560320698775009263749),(1422,9224480046622218576019),(1423,8523260544995784310824),(1424,1022571721747150195846537592854),(1426,103366240837765),(1427,950343643813716100),(1430,93998262389909286474366996),(1432,972895731307806868),(1435,8523251546600475107475),(1437,249),(1439,1026940575633997924),(1441,16712122597),(1442,1818717),(1445,103366241173637),(1446,1031430430090764457),(1447,12953493677),(1448,693273020434010430175254290440),(1449,106114684674215),(1451,869298644079460476),(1453,12214796342),(1454,138550545686580),(1455,1107994922022486151),(1456,74960337616136971368841336),(1457,139102986346669),(1458,16980312269),(1459,68916889132195395157598356),(1460,103065206253218178899132484),(1461,68916889132202542184505492),(1462,703177750965524787600768081940),(1463,7221164273386064983183097988948036),(1465,14497276063),(1466,14497276111),(1467,14497194141),(1468,120411020517533),(1469,14899970261),(1470,2150190453584585897409895756611588),(1472,14093843957549575422003),(1473,1135024764445753439),(1474,9076798002144061571207),(1475,118757524684933),(1478,6896645719727638112269359454502980),(1480,9335079442970970595496),(1481,8117526758670581694612),(1482,138548666638360),(1483,138552693170293),(1484,36573843389496063554945046),(1485,138552693170260),(1486,139105000005820),(1487,9261373529272213880982),(1488,75564874335441879278280861),(1489,138551350992960),(1491,1040435979809603759),(1492,138553766912100),(1493,138553901129830),(1494,9076870068535266418886),(1495,138550679904310),(1497,1745053),(1498,574474002033395896488501248134),(1499,139103590383803),(1500,1040435979809628310),(1502,972895730904801415),(1503,131404593086639),(1504,124807187701924),(1506,15973785776),(1507,1067447680156934276),(1508,14563876984),(1510,9150242661430939549736),(1511,8781650092015765151889),(1513,959375034069352613),(1514,9334921796642577686697),(1516,102763306749625409194074141),(1518,107598235332395619655786537),(1519,9150454357554480742416),(1521,139100838273117),(1524,886400735277397602011667947561),(1525,299616552156315041901262053417),(1526,959376134184804486),(1527,981897982156210240),(1528,767558489734897463723628347399),(1529,869298094457880735),(1530,93696104843579114092019731),(1531,767558489956262898957153460249),(1532,3137817),(1534,16712007895),(1536,1139538264443338916),(1537,1639378441399271473),(1538,3099395315889445421062),(1539,103366375415956),(1540,108312969494662),(1541,1139542110049312935),(1542,9298127387684947132540),(1544,972895729159970963),(1547,693273021504043192437245681669),(1548,136353804632183),(1549,869298644079050780),(1550,1139516820879220884),(1551,20106967047813607907177487843408920596),(1552,20106967047813607907177487843408920584),(1553,1139516820879220900),(1557,9335043396581295685780),(1558,9335043399330074755220),(1561,9335165015761937146024),(1564,999917878961578119),(1565,968378385771700374),(1566,76170185763930494244798588),(1567,127008291619031),(1568,7932955736241568268438),(1571,9076843046387410460847),(1573,972895731106373767),(1575,11437373169657520111647),(1576,959372835784401053),(1577,106115624304785),(1579,9150661547879103561848),(1580,127008090284168),(1581,14094388897502533763123),(1582,76473708657583836319948920),(1583,16711983287),(1584,972894630789128325),(1586,129659360333134167904780296),(1589,1044953874564186245),(1590,609136625549358428175966994566),(1591,127557845958789),(1592,262472003526792244406432153644),(1593,7969952822025031950483),(1594,999917878961954951),(1595,96217938927756),(1596,102763306749625409193877529),(1597,74961444515344891086233720),(1598,16711491737),(1599,8412679160296561352741),(1600,2040021),(1601,7527064310176384426126),(1602,14497210527),(1603,8707908164362121380014),(1604,96766755143695),(1605,1035950524204638342),(1607,118757524668551),(1609,8412530547011919970436),(1610,1044961022799421613),(1611,7383678546517717019819654160678953),(1612,1062977070912282788),(1613,124825944730198607066185750),(1615,103366958029716727928627222),(1617,104465886789671),(1618,139104060407987),(1619,287230502265566441726428758036),(1620,85840706476247293465100300),(1621,85839452097665674579779604),(1622,125908847075538),(1623,11275272232),(1624,2393611563128552188202895053889556),(1627,5801001907481576369783034735730710),(1629,3088695),(1630,9224480049372071608498),(1631,93696104744499922289967126),(1632,16711983320),(1633,990910679573217413),(1637,9076870068535266394319),(1639,247607956756593339174915981316),(1640,103065206037019005284663316),(1642,1906764406487444022121956890583060),(1643,11342651542),(1645,14899970263),(1647,1906764406487444022121956890615833),(1648,8744801651410700239046),(1649,139102651064525),(1650,762606126184779812882075762717),(1651,139104194724045),(1654,262470492037476332790507159556),(1656,1031443076219551892),(1657,1139548159443738781),(1659,981901280825409620),(1660,1031427681311695017),(1662,1040435979809603750),(1663,8818588628805050089668),(1666,71335183677961894706446504),(1668,999917878961954963),(1669,981897982155882520),(1670,113643491687322916674248729),(1671,56830784658964547859598668365763633174),(1672,1022566885453503855081363529753),(1674,117109331009684),(1675,139103792046256),(1676,8560320671283124576280),(1677,4482704711318607666511923858554900),(1678,1031423832416788613),(1679,74356907868128918665355417),(1680,762606126775057607192803090452),(1681,1044931881915957381),(1682,711654505246302225),(1683,824258248953766021),(1685,14765711513),(1686,8560104494653659848837),(1687,1067474069576982676),(1689,116010624778388),(1690,103367511432038389324652566),(1691,130305081458861),(1692,19608019702233996569393809042360705044),(1693,864795044384989340),(1695,93090424349583742737989661),(1696,120960574496901),(1697,990910679573119109),(1698,11437373172956055117849),(1699,12617969311018800898073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677558 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432021c01d00cd 0x1436480430be6 0x12ba021c4ed0a86 0x237433083a30bae) (w 0xe2c68c86970cf6 0x119421d88df0c96 0x27cc54488670a4e 0x2c4441b883d0246)) (q (w 0x2cc18880eb0a1a 0xcc436480430eb6 0x140588757003a 0x13b436f8543019e) (w 0x196c172838a800b 0x25b418884330862 0x1d5c00289810eb6 0x24fc1b18952800b))) (q (q (w 0x1449e875b0eae 0x44411a40058006 0x72c2658d0a803b 0x22641f385c30b7a) (w 0x8d4473801d0b4a 0x36447588c911a6 0x9c69783f6803b 0x108c44c85a516ca)) (q (w 0x13c2013c3e70aca 0xcec25c80250bca 0x9c4a940438a1e 0x7447681770072) (w 0x84428680d901ea 0x1d341aa8d450246 0xcc400186df0b5e 0x28d4276831b06ee)))) (q (q (q (w 0x225c3fe8999111e 0x33c36485431466 0x9e3ab875b000a 0xc9200ec3310039) (w 0x2bcc56682371492 0x1f9c01187630e8e 0x111c01283b90546 0x143c19d83390086)) (q (w 0x29418d84ed003a 0x10e2328a35069a 0x161402187290071 0x223c27680c10dbe) (w 0x225c3fe89990ee6 0x2b8416387570eb6 0x1b24519888d13e6 0x2e6409981230a86))) (q (q (w 0x140678377004e 0xe455589528087 0x143407a801d11da 0xb1c5cc81230086) (w 0x26643ad8757004e 0x225c44787fd146a 0x33c00283771466 0xc2a186c909da)) (q (w 0x263c1d789e0800b 0x144a6875b0eae 0xe00289650006 0xf4a00ec1090b01) (w 0x9e0c6859105f6 0xc6c51980651119 0x1d5c1b189e08073 0x163c1e5883a8087))))) (q (q (q (q (w 0x10c4c7406797b2 0xc01c897b0eb6 0x13b436486df0a86 0x53c5354003800a) (w 0x3a4472400582aa 0x158c32640399206 0x2c63ac89e48087 0xd72059c4550919)) (q (w 0x3061938af90aea 0x16342248087147d 0x1c0a4811a819f 0x31c1b240eb818e) (w 0x9ec13f82d7179a 0x2b2c12c86451a5a 0xa74333823f0436 0x772099c9e513a2))) (q (q (w 0x29aa09dc2df05ba 0x18620a1c13d0286 0x165c45341678d0a 0x143c58189fa82ef) (w 0x17f40a1418d89da 0x31720a1c8e51446 0x335a0dbc71d0b86 0x170c45341438286)) (q (w 0x2a4c0db85ce841b 0x173a0dbc9e507da 0x58c0a142118b86 0x8de34386928287) (w 0x8e6333873b05fa 0x240c01c81ef1615 0x302c14042af91ca 0xbf403f864b0716)))) (q (q (q (w 0x212c04e42c78cce 0x1fdc3fd8a350f26 0xc9657f829885bb 0x137419ec4a30b89) (w 0x7cc0eb85c908c6 0xe242d084628713 0x2f04192438983e6 0xa0c16a866719f2)) (q (w 0x86c03f864504fe 0xa645e6822e864b 0x2bfc1958035087e 0xd2c5e083430bf6) (w 0x191410d825919f2 0x1d40358832806b 0x15e02b825680eb 0x1b4c5b78a771719))) (q (q (w 0x1b4c43485f0845f 0x9fe115827e8747 0x5bc0b881f11451 0xdec09787931096) (w 0xf5e55a884c83e3 0x3a41bd81ef0319 0xfde3568a92831b 0xd2c19482130531)) (q (w 0x1fec0924423868a 0x10d61bd876b03e2 0x4213fc1ff04fd 0x142a21dc5970b46) (w 0x1a1c1c5449196d2 0x19bc1378299114e 0x1d043a1871f0e3a 0x6da257c64b153a)))))) (q (q (q (q (q (w 0x1fec1a841b78b4a 0xed40f88435008a 0x12743e9877b03de 0x13b4224844b0a12) (w 0x264a0f8c12f0a8a 0x10d600187590bd2 0x50c51185df0711 0x10d44f28d270266)) (q (w 0x1484283897f11ca 0x31f432444b98006 0xfb425744b98972 0x46c063849a897b) (w 0xc9c6038b4b0e82 0x4ac2f5891e89ab 0x22e43c744f18246 0x19844ec816d0bae))) (q (q (w 0x1a5c34281ff00b2 0x192c1c5827b0502 0x8fc27881330da6 0x13541ec866704de) (w 0x12f4481803903de 0x27940b1850716c6 0xaac26a41338006 0x264a155c3e117aa)) (q (w 0x58c28382ab0266 0x1262099c00313ca 0x276439f88670bae 0x143420a849b107a) (w 0x84c08d86d3018e 0x2aec5a589d103fe 0xc9c283829d180e 0x168445382390072)))) (q (q (q (w 0x4cc2c285a50b2a 0x13b44bf843513ca 0x12e402181630006 0x17f44958cd68267) (w 0x28c211cc97f11ca 0x151411c87090de6 0x96400181330a82 0x4dc423850a8267)) (q (w 0x111c232891f0b1e 0x7cc0eb81431206 0x1b3c37684ed003a 0x264c061891e803b) (w 0xe40978ab68473 0x1b3c376801d11ca 0x7603989030b1e 0xaae0f983c103ad))) (q (q (w 0x10562a0854511ca 0x1d644c98239003a 0x8ba00ec0030266 0x274416384af0bb2) (w 0x13b40f98325088e 0x1694257422f8006 0x7c211cc9e507da 0xabc0c685890e9a)) (q (w 0x29437684ed0da6 0xed4269812f069a 0x240c0f7837b19be 0x9bc34b41f191ca) (w 0xd433482c787b2 0x8bc11c81f113a2 0xc4f282590c96 0xe24004802c806b))))) (q (q (q (q (w 0x7cc19281430013 0xd42a0854511ca 0x27941a685210a0e 0xebc4c9402d8006) (w 0x4cc00e89e5005a 0x168c0bb401d8006 0x19ac22985fe805b 0x76021801c806b)) (q (w 0x25a2099c1ed1615 0x7600e80030086 0x5de2ca85a10169 0x191410e845b0bfd) (w 0x1e4c41f809c83e3 0x2763f487f113e6 0x1e3c0b8422f8d3e 0x96012801b151e))) (q (q (w 0x17ea117c12f045d 0x2d7c22043898d62 0x53c0aa8832876b 0xd5c13f8ac8829f) (w 0x274416e809d0c62 0xdd407789ab0dae 0x1ff46a241558636 0x10d6321870a84ff)) (q (w 0x126656485e50a1d 0xc4c980030161 0x12f620b836e8973 0x13564728a230555) (w 0x78c58545058006 0x12644e845098b1e 0x19ac3b98a350fce 0x34d4453884d108a)))) (q (q (q (w 0x13b42d785bd0b86 0x4bc18d80ef0dae 0x21043a6827e8933 0x173c2c2850d194e) (w 0xe844bf812f0932 0x1c44372831101de 0x1d5213fc4ed0dae 0x34d442588ab12e2)) (q (w 0x9fc48f812b0b72 0x19ec18886e50e22 0x192c188838b0d2e 0x141425c800313ca) (w 0x9fe0018415003a 0x8ba1d0ca691a7d 0x1a5a117c0ef0dae 0x16bc64f44158cda))) (q (q (w 0x9fe021827e8933 0x119e234846719d9 0x28aa1d0c3a10fed 0x27a225cc465088e) (w 0x6f40b840cd819a 0x6f6096878f108a 0x229a2b1c5b9123d 0x229a2c8c5950b42)) (q (w 0x2d942e68c850b2a 0xdc465f45e59446 0x288c5b245f38636 0x32142de88a68c87) (w 0x179651185e50c86 0x240c07a821f1a7d 0x87e36b85850b4a 0x29ba322c1b5196d))))))) (q (q (q (q (q (q (w 0x16f432588a7047a 0x8f62d282110b9e 0x34e2324c00304fe 0x247c326c6e50b72) (w 0xe1c07786490ca3 0x1926001801d0a0a 0xd843ee82f10849 0x29a440880890a5e)) (q (w 0x3bc36b878f0f26 0x2260f783c3070e 0x5bc0ba805d11c5 0x33c24e87e10112) (w 0xe1c07786d709da 0x16c42da81ef0786 0x1e8c65581d880bb 0x229c09188410142))) (q (q (w 0x16542d082af0a1a 0x17446185cf0b0a 0x26ac36b84ed0b5e 0xf0c1c380ef02c6) (w 0xdba02ec90303de 0x1a2414f86f7048e 0x34ec3258ce7153a 0x229c3378743194a)) (q (w 0x2262e782110b7a 0x192c0ed8a9d053d 0x170c3d181bb030a 0x168428688a71082) (w 0x13b404485850b2a 0x1744fe81231206 0x1b5c19886e50113 0xe1c20e80ef04fe)))) (q (q (q (w 0x240c0f7801d0786 0x194428280030c92 0x14141c380ef0006 0x59c14c40a1803a) (w 0xa7c1b786bf065a 0x2844bf40cf8dee 0x1ffc22740a18006 0xcd44168a8f004a)) (q (w 0x5bc04e858d0f1e 0x26ac36b84ed055e 0xf0c1c380ef02c6 0x2612012c90303de) (w 0x7664e8841d0662 0x74050864904fe 0x1d8c3cb42f18006 0x6fc0dd80170322))) (q (q (w 0x21043ca87a302ea 0x161410f850d063a 0x94093812d05e2 0x1b5c27685b50b62) (w 0x2841c380ef1356 0x240c0f7801d0786 0x1b940e685050c92 0x333a00bc00304fe)) (q (w 0xcd40df801b054a 0x1e543b987a302ea 0x7642c2850d1082 0x5c4fe8127025a) (w 0x1b5c12c84ed0dca 0xe1c07789ab04fe 0x7bc00e83c30142 0x141400186491206))))) (q (q (q (q (w 0x14141c380ef0ca2 0x1a7a00bc003003a 0x33420f884d0ee6 0xe1c0778cd51a6a) (w 0x6e097831b0dda 0x7bc69f87eb161d 0x592012c31b070e 0xc6c1c384ed043e)) (q (w 0x9fc00b801b8036 0x5e00e85050006 0x9fc00b81b11325 0xfd457140a18006) (w 0x230c6a2869f061e 0x21040f687fd0ee6 0x1694585850d1206 0x1b5c27681650b0a))) (q (q (w 0x6461ba812f01de 0x6d41cd82a3015d 0xd5c34f8ac9059a 0x33442687fd0ee6) (w 0x64466a8d3507e6 0x306418d812f06ea 0x1b5c29080a112fe 0x1414077827f0e4a)) (q (w 0xc00b8993003a 0xc4433883a4803b 0x2be43986088143 0xb220dac76b0961) (w 0xf3c21641cd8b56 0x9fe54482d083b3 0xcec53187e90896 0x1b5c10385d70596)))) (q (q (q (w 0x5e2152c3730636 0x2ba42954179840a 0x10b416b876c8593 0x1ff40118178859b) (w 0x8e1b98841106e 0x8a0bcca750a19 0xce419d8205036a 0xdcc18d88410ee6)) (q (w 0x21843e8827e8047 0x175c10385ed10d6 0x15a466041b58636 0x9fe2c2876c840b) (w 0x2b22178c0c706d5 0x1fdc16e8a69040e 0x1b5c0978d4506c3 0xf5c4f4439b81de))) (q (q (w 0x10b41f2844c874b 0x16e41d243d78822 0xb2220fc6e50256 0x4bc11983f30d3a) (w 0x78c4fe444f89da 0x12c6372812b0b72 0x332282c3e11865 0x197a297c5b9080e)) (q (w 0xd5a2b4c3671566 0x4bc36b831b06c2 0x27c4330887e86c3 0x213442287430ee6) (w 0x13b4653852b0b0a 0xff22dac6e50dae 0x1b5c1d2809d00b6 0x1dcc19a409d81de)))))) (q (q (q (q (q (w 0x16d44f483b9109a 0x2fba1fec2070dca 0x3bc1b045b58e3a 0x29e36b80a686c3) (w 0x1d022f6c6830c35 0x7360e68bef0e3a 0x143a304cba10531 0x1dcc51a8ac90bce)) (q (w 0x4bc4f4884d108a 0x192607786d709da 0x1a52328c3110d2d 0x28c14c46598d06) (w 0x14be09b852e8147 0x25a233bc36312fd 0xc6c29746a78e1e 0x19dc35dc6ed0d5b))) (q (q (w 0xc03885e5123e 0x25442ef870f12d2 0x19de59d8003003a 0xa62069c0d3073d) (w 0x10cc16b8af7176e 0x10ca379c3e1085a 0x7f2069c42d01a6 0xf9432d839f177e)) (q (w 0xfca0fec5db01a6 0x10b406c82d704fe 0x25a41f084bf13de 0x4dc29786ad0d3a) (w 0x247c2dc81fd12fe 0x1c437285e50c5e 0x25444ec867713a2 0x7f659d8003003a)))) (q (q (q (w 0x25fa13fc1b112fd 0x13541b184ab0d5a 0x12fe2f2891f0dca 0x1bcc38744d59676) (w 0x17ea379c3af0cef 0x25a2384c45b0446 0x135659d84d50de6 0x1ab2385ca4912a1)) (q (w 0x33f2389c6df06ee 0x23b238cc39f065e 0xa1e14386290b4a 0x24641e786710d2d) (w 0x1d3e3d386968e8f 0x3ea3a8c6210d29 0x1ab448c438d871a 0x24f21f4c1d907d2))) (q (q (w 0x7641b189090e26 0x1e9c5db83e90c52 0x10cc1c686df0616 0x1d421f4c1fd09aa) (w 0x196c356c7a70d0a 0xfa60fe83e907aa 0x348c34786690451 0x196c3e1868504f6)) (q (w 0xc4452483e507aa 0x1ef414047518662 0x18843a883e88eef 0x2edc3a743e983fa) (w 0xf543a747518cd2 0x252c4e586690ea2 0x6c44bc474f8c42 0x1d3c182891b0e26))))) (q (q (q (q (w 0x6c626a81fd07d2 0xc164b086291275 0x7f431087510e1e 0x1a3a1f4c1b109aa) (w 0x1de633487a70d0a 0xf541f083050cb6 0x13540fe862107d2 0x1dee52483e98362)) (q (w 0x1f0c467807f0eed 0x1dec1f283d507c2 0x6c40fe862107d2 0x18843a889ca87d3) (w 0x1dec1d7894a8ef7 0x7f41f4896307c2 0x11320d8c1b109aa 0x7520fec39f027e))) (q (q (w 0x1dda0eac45b043a 0x1d444e643e98f86 0x253222dc6210c52 0x2774001845b1492) (w 0xfa222dc1b11676 0x1de44e643e980fe 0x196c1f4894d0c52 0x238422d83e507aa)) (q (w 0x2774001862113aa 0x1a9a0d8cb3b0362 0x277400e83e9897e 0x824168445b8ea2) (w 0x1fe44f887cf10e6 0x81c2eb86d30fee 0x18f41f444d58636 0xfa64ee801d08b6)))) (q (q (q (w 0x1884312875113a1 0x6c41f4870b08b7 0x1d444a443e99676 0x1de63a889188d4f) (w 0xc3108a490d4d 0xfa400186270c46 0x179448f43e98362 0xf8425f89688f03)) (q (w 0x1dda25fcb3b07d2 0x34623c2c07f16a6 0x188446688dd0f7a 0x345c4a447898006) (w 0x18843d387850f2f 0x1e241ea865b0006 0x188c31383e907aa 0x6c60d884bf0006))) (q (q (w 0x2e742c286b715ad 0x21fa1f4c669149a 0x28d44f8850d17c6 0x107a25fc6d714d2) (w 0x1044461891f00c6 0xfd41cd897f0e66 0x26ac4ee86e5085a 0x58c198839301de)) (q (w 0x107e59d81b10737 0x19241d2805902a9 0x3bc09783750322 0x55637289dd003a) (w 0x25440d88b3b04fe 0x64659d89d9083e 0x16542d08c7b0179 0x16403188c30b9e)))))))) (q (q (q (q (q (q (q (w 0x1e16184808a883f 0x2acc16d846f0c35 0x169433a876d114e 0x19d631787151132) (w 0x240a3c4c0d913dd 0x247c25884330cea 0x176c2f7842d079e 0x2cec0d8870f0c5e)) (q (w 0x2fcc095891e8ceb 0x1b4c2c28af7194e 0x308c4e88b91044e 0x1e2425586748f33) (w 0x2cec0c8896913b2 0xebc4a8467584b2 0x2cec0c889690cea 0x25fc18c89348323))) (q (q (w 0x1e3c534869f0672 0x2f7c03181ed02ea 0x12c448f83cf0862 0xf541f283b913b2) (w 0xf9c4818aed0cb6 0xf841c989690dae 0x6c40b18b3b0322 0x25fc38c8bcc8ceb)) (q (w 0x1ef40aa87771a46 0x19d44a886390f86 0xf941ea83e112d2 0x2cec4ec81b10322) (w 0xdbc126860882ab 0xe6c4b441918dee 0xd821b7cb3b0362 0xbd413343618466)))) (q (q (q (w 0x1d9c0ff87db1186 0x3b401c83490ed2 0x26ac4ee816301b2 0x10bc2c282cc85eb) (w 0xfd420282f5089e 0x313c1a88469123e 0xc8c3fe88730c1a 0x1f2418c86a90642)) (q (w 0x205c164884d1092 0x1ba459d84ed193e 0xb2611981b1025e 0x182a088c1110071) (w 0x1ff454483510ea6 0x175c3038841106e 0x4bc37484ed0da6 0x1d42166c5af0466))) (q (q (w 0xc8e4e882f58c7a 0xb242d78111059a 0x2cec22d81b102c6 0xbd43cc411186de) (w 0x2cec0d8878904b2 0x247a164c3271696 0x25fc16485b91612 0x12ac1b78b3b0222)) (q (w 0x2f541cf411184b2 0x2cec088870a8593 0x9fe1ba827e8223 0xd82088c11102a9) (w 0xff404e42cd8dd2 0x2740918268813b 0xb14166897f0dd2 0x26ac1dc89690cb6))))) (q (q (q (q (w 0xe4c1f38aed13ba 0x10f204ec16307c2 0x9a631289d10f4e 0x1ce439d820709ed) (w 0x1e9c21e85cf13a2 0x25a436b83d509da 0x2742d783e10726 0xf9c576816304d2)) (q (w 0x4441ea81b107c2 0x247a04ecb3b02aa 0x2bb41f284b107c6 0xf841f389030362) (w 0x9fc1ea8b3b0f7a 0x25a40d8809d12a2 0x27659d811107c2 0x2bec491831f0841))) (q (q (w 0x16c1328773146a 0xe94426884500c2 0x1b2436f84ed1362 0x3bc0018629072e) (w 0x55617a89768223 0x540ba8b030841 0x93c47e882b03da 0xedc0cd80cf0322)) (q (w 0xc2c031871f065a 0x1dfc21788bf0f4e 0x1dec17a87790822 0x18a41cb86210d92) (w 0x10e421b8a2c8323 0x4ac0aa819104cb 0x48c097812d024e 0x18a427680ef0222)))) (q (q (q (w 0xbd418241118006 0x2d9c616426984b2 0x96414388fd04ff 0x13b41f482c58c52) (w 0x28d400186210d92 0x55409789b1108a 0x18a406c80e9183a 0xb36001811104d2)) (q (w 0x2fd40aa80d305b1 0x28d452d84210d6e 0x18402d82630ffa 0xe9442688450b0a) (w 0x1b7c27689b11622 0x18a41cb86210d92 0x994001811104d2 0x4bc0c8815481a7))) (q (q (w 0x4b4093812b0c52 0xc13280d30246 0xb12069c2cd09da 0x3a4077826905ea) (w 0xa1a088c00301b2 0x22fc134c5850266 0xbd43bc877f0b9e 0xe5c31086c909da)) (q (w 0x9642dc81110b5e 0xb16001862901a6 0x5540c883d71221 0x48c097812d024e) (w 0x13b42dc877b058a 0xc06981110c52 0x964356874e81a7 0xf5432d80030c4e)))))) (q (q (q (q (q (w 0x15f41db40d381a6 0xc643d381690e3e 0x123c57d842f08de 0x19bc22385e7073e) (w 0x1d0c2e7850f0ce2 0x161402c8773146a 0x2c441d2884d108a 0x188436484ed1362)) (q (w 0x188c4a580ef071e 0x1b7c0018649127a 0x27cc14a85268223 0x14340b48837099e) (w 0x64627685850b42 0x84414ac66f02d1 0x20a400a81910e86 0x66c0cf80cf049e))) (q (q (w 0xc2c38f832d076e 0x2424208842f0f4e 0x48c09681270256 0x19244a5893d0222) (w 0x1b2436f86a70c46 0x99406980030c42 0x316c1c5411181de 0x143c1fa85e715f6)) (q (w 0x1dcc51a88ab085e 0x26c442688451096 0x3bc1c786c909da 0x64636f80030622) (w 0x66e2178a9d079d 0x1a5a132c311121a 0x64409582650142 0xc32483110c42)))) (q (q (q (w 0x1d1c21741918dbe 0x1a5c05081550e26 0xc44001862105ea 0x332088c1110322) (w 0x22ac21783f51702 0xe0c09789b11096 0xe2c050867b12aa 0x44449d83110d2e)) (q (w 0x34c00186210dbe 0x23b4143827e8143 0xa52066c0d901d2 0x296c3a1846f0e3a) (w 0x1642c284470516 0x28d453e8b110a1e 0x26c442688450f2a 0x44636484ed025e))) (q (q (w 0x33408885e91279 0x1a9c17a86231296 0x34c05080030c42 0x16dc48440a19492) (w 0x1fdc2f087e68223 0x1d343a28d450ede 0x13b418d812f0dbe 0x5da0aac6c90006)) (q (w 0x258c1c585cf0d06 0x34c088831102aa 0x2842d780e30b72 0x31c2088c0030c46) (w 0x21c3a6874905a6 0x8ac04781bb0552 0x186c27381850372 0x11bc34183b70f46))))) (q (q (q (q (w 0x1c7c1968841107a 0x14340f681690732 0xa1c2ca82eb0f4e 0x22c421785850b42) (w 0x24243bf84110b9e 0x25344a0894b127a 0xc31086c909da 0x992043c5b90b5e)) (q (w 0x188c08880870cae 0x34c00186210bbe 0x2842d780e30b72 0x1de4188819a811f) (w 0x9a445840e38d4e 0x2424066877f0b9e 0x4bc52486210d92 0x16e42d784ed0706))) (q (q (w 0x21a088c0030bbe 0x10aa043c003019a 0x21c18882650592 0x177c311808f0222) (w 0x34c001862101c6 0x6c404e80a10b72 0x188c356894a810f 0x286342838a811f)) (q (w 0x1b7c32480cd92c6 0x25e2071c0030c46 0x8fc1d341118142 0x188c0718110830b) (w 0xc31085df030a 0x4440aa80cc81c7 0x61407180030c46 0x18842ef808f0f7a)))) (q (q (q (w 0x1e5a047caed0006 0x33600186210f4e 0x38e21e818512ed 0x2944e6822f12c1) (w 0x1b7c1c1843d069a 0x1ef4001862101c6 0xee432d808f019a 0xf841f383d507ca)) (q (w 0x20fc01e408f81a6 0x27d44f980650f26 0xc6c34f87e90fe2 0xf636486df09da) (w 0x2740d8808f010d 0xd34052803c80cb 0x1a0c5f7403d81de 0x1fcc5ce868f0e3a))) (q (q (w 0x12942fb82b90562 0x263433485db0bf2 0x96431486271316 0x159415540878c42) (w 0xc043893f011f 0x19459d899311a6 0x1b7c0aa8648813b 0x16d2066c0ef0006)) (q (w 0x17b2069c7410cde 0x16845f740e388de 0x34c3a141118b2a 0x33458f80e30222) (w 0x255c3108623131a 0x2cec4c98003010e 0x10f2066c09d00ca 0x3344c58bb704de))))))) (q (q (q (q (q (q (w 0x264c0018087127e 0xcd2066c0651676 0x21143b98a8f0bce 0x33c48740d3909a) (w 0x2fba0aac1230256 0x1cf41d5866f0b06 0x227c35b86bd0532 0x26c423285af12b6)) (q (w 0x2a7406981550a5a 0x2c7c37b80e30222 0xe3c077803d12da 0x13b4311898d013a) (w 0x24fc4ab86210dbe 0x2cec4c98003010e 0x55603280cd0772 0x243c585812303c1))) (q (q (w 0x12c40f684e109ca 0xcfc47985850222 0x1c7c1ed83a90756 0xc4c137868d116e) (w 0x1b242768669087a 0x1944c980030c42 0x2741c780ef1676 0x24fc4ab81551316)) (q (w 0x2cec4c98003010e 0x692043c0cd00ca 0x17644f6409d86ee 0x20c423b8a910eda) (w 0x24e4211810b01fa 0x33649f88d300fe 0x1a5412182710131 0x29bc5f7868301c6)))) (q (q (q (w 0x26607488f30e2a 0x9bc32c86b917dd 0x1d82088c71d0e3e 0x20840928463002a) (w 0x134c235874d0516 0x6f4588805908ca 0xe0c0978a7d1452 0x1e543fe86df0a0e)) (q (w 0x28d441b89f31082 0x5636484ed0a1a 0x73406380eb0959 0x38c1b58b4b17de) (w 0x2c7c1938c070dee 0x1d042c2801512da 0x260c28380cd0132 0x263408883530bbe))) (q (q (w 0x1884314893f0c46 0x2cec4c98003010e 0xbf41c5401580ca 0x21c00a86670d0a) (w 0x188c4c68629127e 0x19459d89930006 0x266342868c802b 0x3363348bb70532)) (q (w 0x17bc06680990ccd 0x1884313898d0bb6 0xb1c5ce40998cd2 0x24fc10d85f90d6e) (w 0x544c586690132 0x1944c980030c42 0x338200ac0871676 0x211434b852708ca))))) (q (q (q (q (w 0xf0c3c584bf05d6 0x16e40f383ff01ea 0x81c555891f1206 0x25a447285e5070a) (w 0x13b42838a230e0a 0x1e6a032c6e5002a 0x1c7439b88a708de 0x338434b40878d5e)) (q (w 0x1e2c29382eb08ca 0xffc07a83c301a6 0x247c48185b903ce 0x81c51185e51556) (w 0x100c4b488e5070a 0x5427685070dca 0x48c157406580ca 0x1d0422685850b4a))) (q (q (w 0x19c43378087053e 0x16842ca8c56810f 0x25fc04387430d1a 0x3bc326891f0036) (w 0x1b4c2768ac312d2 0x19400a839102c6 0x21e338829880cb 0x1adc38f8c470e86)) (q (w 0x100c4e840998e82 0x19631a8065019b 0x1b944e781650a4d 0x111c22584490b0a) (w 0x1e4c41f850f0a1a 0xcd43f487f113e6 0x180439284ed01de 0xe144d586d30c6a)))) (q (q (q (w 0x2f2069c207002a 0x196446180ad00f6 0x79c3c582eb05ee 0x240c69d83ff01ea) (w 0x17945558093123e 0xe141dc8635083a 0x81c06988e512d2 0xee400a840312d2)) (q (w 0x332a032c065019a 0x21f40bd40cd8d06 0xc7c3b9886712fa 0x14340bc8841107a) (w 0x175c53c84490896 0x3bc27686d7040e 0x135413b40d38c4a 0x44631281b281d7))) (q (q (w 0x702092c6870d19 0xc7c3b48b7d05da 0xcd40bf8afb0776 0x1984088886b0ee6) (w 0x1c9406985850e86 0x175c36b8a790896 0x1f2c10388450b4e 0x13b400a8385097e)) (q (w 0x1c5c2d940d38c4a 0x149c09884670b12 0x16e41e181e707fa 0x1794555891f1206) (w 0x112c22480d311ca 0x13b425f8a79108a 0xe1436b89ab13ba 0x175c3128207002a)))))) (q (q (q (q (q (w 0x2394555890281a7 0x34c0aac0ef01ea 0x99c14f8ca281a7 0x21f464b8c030536) (w 0x1894103812311c6 0x5e40b28c9e82f3 0x26ac392864d123e 0x11242258015070a)) (q (w 0x18942eb84ed14f2 0x25a436b82070222 0x59439488e482cb 0x219c41f850d0b0a) (w 0x1fbc3f889f30f9e 0x1b5c27683350fd2 0xee41038015070a 0x1944ec8a7301a6))) (q (q (w 0x55459d896913a2 0x2b3a069cb3b12d2 0x34c4bf823309aa 0x27444ec83850c4a) (w 0x540328b3b12d2 0x34e158869680cb 0x1abc3588d051739 0x1945a1863b0cd2)) (q (w 0x129406985f882ab 0x18f4334873f0d6e 0x129415885f881a7 0xfc41d4865e82cb) (w 0xcfc5ce85a50566 0x1ac435b86bf0bb6 0x10f434682db02ca 0x10740b2c63d0cd2)))) (q (q (q (w 0x229a0bcc065002a 0xcfc2d58599024a 0xfbc26884a50d6e 0x34e31e866901a6) (w 0xf0c2f283f9123d 0x34c481802501ea 0x19400a817912fe 0x32bc0aa89690dae)) (q (w 0x1963168c98804b 0xe92069c6250549 0x14aa02dc12d00b6 0x93425e415595b2) (w 0x5ee100833682f3 0x13120bcc6f702f1 0x153c61f40318062 0x6161938d1c82ff))) (q (q (w 0x38a01ac63d0069 0x18945ee40e38c6a 0x66e3768bf48323 0x2720d8c6e70be5) (w 0x1bdc623409d8d96 0x33631a80cc8367 0x29f20dcc6c717d5 0xdfc14b41bd8a8e)) (q (w 0x73637582768383 0x822083c373020d 0x151466a42098da6 0x9961b982ca845f) (w 0x19a134c6ed0c9d 0x10e423340678da2 0x9de2a284b084e3 0x135213fc6ed0a5d))))) (q (q (q (q (w 0x15144fe428786e6 0xa563698a788517 0x6d214bc6d30921 0x81c16841b58c4a) (w 0xa963748abc8537 0x2952011c6e70045 0xdcc0e642a987da 0x99636a8264839b)) (q (w 0xa1a13bc0e904ed 0x1b540da42878c4a 0xa6e1b9829a836b 0xa62152c4ed0549) (w 0x1c7c04342ab85b6 0x1a52043c7410e86 0x1f3c14d42af8d0e 0x101c50342b99512))) (q (q (w 0x2d940108c851236 0x34c19d87e913ea 0xb1618d86d3040e 0x21bc1a885230c19) (w 0x1832163c6e90fee 0x1744e842c984e2 0x140f7828b03aa 0x8f406789030246)) (q (w 0xe1c372864d123e 0x91c00b8621153a 0x277400a801b12fe 0x17659d88e50a8a) (w 0x25fc20e86d70111 0x7bc53989dd0036 0x247c11e89030786 0x5401283870c9a)))) (q (q (q (w 0x2cec4b488e50a8a 0x2edc1d581e08113 0x229c00284e509c2 0x16840f8868d04de) (w 0x2614334843d0b2a 0x8f414f808913a2 0xe1c20e864d123e 0x25fc00b8621153a)) (q (w 0x944ee80150036 0x2cec4b488e50a8a 0x23942a2802500ba 0x83200bcb3b12d2) (w 0x202400b401b8b7a 0x1ca400b405d804a 0x25a418d8371043e 0x1744bf801509da))) (q (q (w 0x12e40f9405d9676 0x1b5c044c4ed03ae 0x1b94012801712d2 0x2cec02e891f0b72) (w 0x17631e8a38802f 0xc5a0dbc725036d 0x11bc32c8ae5179e 0x16542e388a70d06)) (q (w 0x5e433380990b42 0x136204cc3270dee 0x210441b8795182e 0x107c3458bce82f3) (w 0x16842ca85c7114e 0x75603188c30906 0x75e5b2801b0ba1 0x31dc3308667092d))))))))) (q (q (q (q (q (q (q (q (w 0xc342238031052e 0x18c23288c3091e 0x27cc0ba852700b2 0x143442088370f2a) (w 0x6dc47286d309da 0x2ba0f0cb3b002e 0x9c424e88490cfa 0x143c225876b054a)) (q (w 0x2be2c6858902f2 0x27642eb862503c2 0x26ac4ee84ed0132 0x1b4c4bf8331083a) (w 0x49c091895100b6 0x6dc48186e50516 0x54255864d123e 0x5e659d801711ca))) (q (q (w 0x13343a180831951 0x7542e7801b0cde 0x21043ca87a302ea 0x2bc24388e50a1a) (w 0x188431a89d90bae 0x26ac4ee84ed02f2 0x254402d86d30662 0x240c372828b024e)) (q (w 0x12ac326891f036e 0x2cec00b88e5002a 0x12ac326891f03ae 0x16e59d88e5002a) (w 0x2d2c3cf88710235 0x13c424d8a7f180e 0x20e47283270246 0x12bc3ca85d50ccd)))) (q (q (q (w 0xfcc2958585109a 0x192c00b8b3b09da 0x20c14f891e815f 0x8e454e80af0256) (w 0x141c392805b0c96 0x1b4c4bf86e5002e 0x240a02dcb3b11ca 0x7ac0f7891f036e)) (q (w 0x9741d1408391ca 0x189426c860d0892 0x276460b81750bae 0x20dc04c87951512) (w 0x49c09685251082 0x13b4585850d0246 0xcc400a841d1356 0x2544369897f002e))) (q (q (w 0x17440ea84ab1676 0x21043ca81750b9e 0x25442558b450a1a 0x239436986e509da) (w 0x16e448f85b10b5e 0x5c00a808300b6 0x348c00240999676 0x199c2f5823f05fa)) (q (w 0x3241db879e800b 0x2d8408d849b14fe 0x3140028c071696 0x2643258a9d053e) (w 0x16c2dc891f036e 0xc9c00a85070106 0x1600b8b3b12fe 0x29ac232806d0925))))) (q (q (q (q (w 0x27cc07e810b0a4e 0x143409188370386 0x5c49484ed07e6 0xa9a02dcb3b0aca) (w 0x118c14b83a30966 0x1b443d848d088e 0x82453584650eba 0x219c07e810b0a4e)) (q (w 0x20dc41e81c313e6 0x14340918131026a 0x26ac276850707e6 0x175c49486d30bbe) (w 0x16c310863513b2 0x247c2dc808912a2 0x140b185650bca 0x1b9439285df0da6))) (q (q (w 0x5c59d897f064e 0xa6435b85ee800b 0xb6c3338bb7173a 0x10f4334863d0d1a) (w 0x2cec002805b93a2 0x88424d4005802e 0x2661938b9d0686 0xdec00b8083045d)) (q (w 0x2cec002801511ca 0x20c5a28b0a815f 0xdec097801709da 0x16bc002801511ca) (w 0x2be3698b3b015e 0x27d433382cf07d1 0x1e3c3c682db146a 0x20c33489fb0d1a)))) (q (q (q (w 0x5c276843d0c7a 0x23941bd812f07f6 0x2bc4e88005002a 0xbcc42140839676) (w 0x1d54116842509b6 0x313c0e881d30c8a 0x204c3fe82531156 0x1a94426884b0b1a)) (q (w 0x4dc13f852b07e6 0x179448f85b903ce 0x25441e68aab1206 0x10744d589dd09da) (w 0x141fd834d0dca 0x1b4c0418163002a 0x50c2b140af9676 0x5c05786e50112))) (q (q (w 0x22636980831676 0x199c3b6869d1a35 0xb6c2dc813704fe 0x10f42f2868d123e) (w 0x58c372863d0cd2 0x27441928951079a 0x2cec04180170112 0x5420e8005069a)) (q (w 0x4dc0978780800b 0x15dc27188a6802f 0x17442e980bd0c86 0xbac17b88c300f6) (w 0xffc4e882070f16 0x247c1e181e702ca 0x5c2f2890312fe 0x12ac4a888e51556)))))) (q (q (q (q (q (w 0x15142a08969083a 0x29aa041cb3b000a 0x70c07e810b038e 0x22619385410bbe) (w 0x10f404c834f0d19 0x2244e8863d0cd2 0x239400b897f0113 0x140918b3b0a8a)) (q (w 0x1ec64440178106 0xbdc3d288c303a6 0xcd43c587e905d6 0x25fc0b289d1040e) (w 0x25a436b83c307f2 0x79c20e84ab12a2 0x247c4728aab1206 0x2cec00285450bca))) (q (q (w 0x109452385308107 0xc9c45240af88ca 0x3144958088818b 0xffc04188e50a82) (w 0x15142f2891f0b72 0x22600b8b3b000a 0x38c32c82d504a1 0xee405740c98c6a)) (q (w 0x1c7439e874119c2 0x3242c885c90b8a 0x141c29080930c6a 0x1b94255854109da) (w 0x2394555890303ce 0x179448f85b907fe 0x5c59d80050a8a 0x61c34c40af8112)))) (q (q (q (w 0x744101803f0312 0x1ea4133826d0c1a 0x19fc10487cf10e6 0xd6c4f887f90ff6) (w 0x175c31282c7189e 0x277405789d90466 0x1b9425589511356 0x2aac48181e7002e)) (q (w 0x247c1ff85b911ca 0x25fc00285450bca 0xfe2ef8b3b0112 0x174c05e84e30b21) (w 0xbdc461807b0ba2 0xfc02d408985d6 0x16e41ff80830112 0x23942a085e5123e))) (q (q (w 0x2cec4a880050a8a 0x24c0644017802e 0xb141dc8322807f 0x25fc01f840714c2) (w 0x1ca42ca859106c6 0x239425589510a82 0x5c4c985e5123e 0x1b5c59d80050a8a)) (q (w 0x60c2ec848c80b7 0x16c33b89688107 0x23c59d80171326 0x2cec002854511ca) (w 0x2600481f2800b 0x16941f68b671855 0x4dc0aa8c4e802f 0x174a02dc6ed0b72))))) (q (q (q (q (w 0x240c01285410b4a 0x2cec002896901ea 0x1406c8016804b 0x2f2401c4017804a) (w 0x2be59d8005002e 0xd1c57c80c5044d 0xf1421240c5864e 0x21343b1881315e6)) (q (w 0xc842958231045a 0x25fc13f813700b6 0x16e40f383ff018a 0x13b42f28089123e) (w 0x26ac4ee84ab01b2 0x3a401c802512a2 0x5c48180e101e6 0x2cec3728015000a))) (q (q (w 0x3144bf40af815e 0x202c0d781d0818b 0x79c3fd89f50f52 0xfc2c887288193) (w 0x324627823313b2 0x16e44a884ab0112 0x2262038137069a 0x179448f80d9018a)) (q (w 0x2bc2a0870f1326 0x240c0748039004a 0x5e0028b3b002e 0xe4077872712d1) (w 0x5c59d800511ca 0x58c59d85e4815f 0x199c04c40c5815e 0x25fc346892b05b6)))) (q (q (q (w 0x22431e843d11ae 0x1c9c48186690aca 0x199c17a89928113 0x10f434682db0112) (w 0x5c00286690c7a 0x94062891f015e 0x9602180179676 0x199c137823f0501)) (q (w 0x5a044cc0707b2 0x3bc47280d90b02 0x944b48025000a 0x1406c83f68133) (w 0x22400440af8132 0xc940a18a2300fe 0x364310890301d2 0x277400e85210a0e))) (q (q (w 0x140578039002e 0x2392004c0250132 0x9400485450b02 0x1600280d9002e) (w 0x142a1875b0029 0x16542de85cc800b 0x237431188de8013 0x5e4ff816e802b)) (q (w 0x1a5200ec4031379 0xcc28f40258d0a 0x33da019c4611632 0x2ae2044c5950b42) (w 0x8a204cc5db0c5e 0x2be13d8d23057a 0x23e2062c2d70531 0x173a064c59d0b4a))))))) (q (q (q (q (q (q (w 0xf1c3ed40e18b7a 0xc7419c40f3877a 0x49e36a8d208237 0xeca098c3150d29) (w 0x127c19e41358ab2 0x55609783588287 0x596202822d1599 0x2fc205bc09b016d)) (q (w 0x167439441398272 0x37c078876882eb 0x5e60cb8cf681bf 0x72206fc0df01e5) (w 0x23e4108837d02f2 0x26e406c80df0192 0xc6c2b340c98772 0x1a5c338839e81bf))) (q (q (w 0x3c414d40f38856 0x29a43e78873024e 0xdcc18d87f70ff2 0x280434d833882f3) (w 0x1e3453489f30a56 0x2ba0cbc16f0f1e 0x27cc68740af8456 0x1c0c44b888d0ffa)) (q (w 0xe0431481af8dbe 0x84c1a141b78d8e 0xa34147841a8387 0x3ee1b980fa83ab) (w 0x65c0b786a114e1 0x1dcc3298126832f 0x6d4088886b0fa2 0xc6c36a8625040e)))) (q (q (q (w 0x17c3b141b58466 0xa842008af305f2 0x9ac0cd813902ca 0x18940bc81b5159a) (w 0x1bb41198265020e 0x81c1a680a50636 0x75e2d48cf280bf 0x187a0f0c71d067d)) (q (w 0x71419a41e790ea 0x16e420381ae838b 0x151c14441eb826e 0x16e40f1801683df) (w 0x21e32d8086802f 0x196a0f8c37703d5 0x462101c31112de 0x2cb46a24209818e))) (q (q (w 0x8463448692841b 0x28ec19b81390191 0x265c10381650636 0x2572064c6df000a) (w 0x32448a41658e1e 0x1ff4002894503d6 0x12ac38188970ee6 0x1d6c4c340c98dbe)) (q (w 0x7c41d7895c843f 0x1d2c59041f1800a 0x100c4db422d84d2 0x19a431f8650845f) (w 0xbac33086968463 0x251407d8107036a 0x1c1a07dc1fb000a 0xfc4db41078a0a))))) (q (q (q (q (w 0x23e4394805f0112 0x3242a388d91556 0xd3420e84ab1372 0x25144da86291342) (w 0x140b281fb000a 0x3ec4ae403f83f6 0x743238107136e 0x144da803f137a)) (q (w 0xd8c4b9401d83f6 0x760fd8005003a 0xbd421e83010cb5 0x7ec10f801d007f) (w 0x2cec4de401d800a 0x7600281fb003a 0x17e3ad86411379 0x223454480af125d))) (q (q (w 0xc4436f83311a1a 0x188c46c85470c96 0x7c44b940af936a 0xf8406180f3122a) (w 0x26d431180af12ba 0x19ec32586971342 0x23642a383110716 0x743ad8987011e)) (q (w 0x21a057c00503f6 0x26dc32c86850112 0xc44325838b015e 0x140fd875b130e) (w 0x10c4de4087803a 0x740fd8005010e 0x8c402f89868087 0x7ec002801d0086)))) (q (q (q (w 0xa341818c82803b 0x17e31a86588087 0x21e05d82bf1905 0x1f12021c09f0085) (w 0x1342454089903a 0xe0c0b740af892a 0x2232064c547025e 0x78c0b940f3845a)) (q (w 0x102c58a40fb8256 0x5961878428820f 0x2032018c2b50061 0x22a20f8c2470dee) (w 0x152c29b41fb822e 0x1a0c5d6421f89f2 0x127c3448690845b 0x249c4e94231851a))) (q (q (w 0x1fb439a4239937e 0x1b4407a858f0672 0x1b9c2fa423d8796 0xf8c1e887a684a7) (w 0x2f6212ecb4f0b6e 0x99e36780f519a2 0x2622134c5950b99 0xe840d8426d8eb6)) (q (w 0x6c64bf831b06e2 0x25b2137cd230955 0x5a138c3950706 0x14da00bc6e50256) (w 0x29444de428988da 0x16fc2a78288852f 0xa865ba85908513 0xa9612d8b65114d)))))) (q (q (q (q (q (w 0x31d46848c6f0885 0x1be42a7846d0512 0x153c5ba42a78b7e 0xb16031865c856b) (w 0x8421f87b10415 0x153c00780110016 0xb2e5b28168858f 0x251c4e386291381)) (q (w 0xb4637c8d1e859b 0xb4e4e2800519ed 0x2b32134c5bb04d1 0x244c05a8179080e) (w 0x17043878b3f0466 0xb1c00984ab02d2 0x2aac04784d7031e 0xe743d886e1087e))) (q (q (w 0x2c00888a7001e 0x155c1348b65056a 0x1bba009c3630aa6 0x94c48980b58b82) (w 0xd8c42a801310b6 0xb5e2e0815c84a7 0x153c37a8a3d0a6e 0x7041d7816885b3)) (q (w 0x9a42e08913080e 0xd8c42a801310b6 0x153c129885d0dde 0x4c1b182d910b2) (w 0x1c0c310848a82d3 0x1b240b489f5111a 0x1b9c42d85490706 0x9a44d78cf710aa)))) (q (q (q (w 0x5a61b180130a9e 0x1bc429b82d70a79 0x10fc2538169114e 0x9a43d8801306c6) (w 0x18f423141698a9e 0x94e61c848d0926 0x3c12d85bf0b3a 0x153c13487b102d2)) (q (w 0x3c2df825282d3 0x1ec40b484f90886 0x2e7a0b4c54f04d2 0x2d940b442538d5e) (w 0x152438141698a9e 0x44005816884b7 0x5ea0b4c54f04d2 0x45452f417b8792))) (q (q (w 0xb663ad883085af 0x1e9a175c0031311 0x197c21882ed865a 0xbd624f8c8685e7) (w 0x108a106c31b0419 0x744af42f78ada 0xc0e313870285f3 0x28120e6c4070399)) (q (w 0xae43f7430586ee 0x173215cc31b0fd2 0xc4e2dd830d8b26 0x20ca16bc59f05ad) (w 0x183c21943178eae 0x157c28b431d885a 0xc8e2df8b848643 0x2792192c5bb1709))))) (q (q (q (q (w 0x2c219bc0050d9e 0x2c219dc9bd000a 0xd3e4c9833d803a 0x213a1a8c01d13c9) (w 0x2da1a9c13f0292 0xf2c13340b780d2 0x8b623c822c84cf 0x268a1acc233162d)) (q (w 0xa621b0ccf108ae 0x18ca1b7c575065a 0x298a1b8c6f508f2 0x166c2e9437d8bae) (w 0xe1e2ed8942870b 0xe4607383cb0669 0x146a1c9c4fd18e5 0x81c1be439989fa))) (q (q (w 0xe6e2dd899e86fb 0x82a1cec31104f5 0x41428c43a188e6 0x1abc2c143a389fa) (w 0x1a943558066874b 0xebe3398696874f 0xece335863f0d2d 0xeee3d8846d0015)) (q (w 0x2b21dec45d160d 0x1c08c40ad85ce 0x2dd40bb85d285cf 0x79e0f381c082ef) (w 0x25a429082f916b9 0xc0434443c39676 0xf4c21743c58d1a 0xbb6176842a878f)))) (q (q (q (w 0xf4a1e2c3c50d2d 0xc041e943cd804a 0x8b21ebc4b70b6e 0x19ac199422d8dea) (w 0x2b627280ac87b7 0x21a199c66d0665 0x2c9a043c2ff013e 0x153c0bb43e380ee)) (q (w 0x18b4116417785f2 0xcbc0a9836a845b 0xc5434942f98df2 0x5de0bb8b5c87cb) (w 0x2fa1f4c10d0f41 0x3417343ef862a 0x145c27a858285cf 0xea415980c487e3))) (q (q (w 0xace18480bc818b 0x257c46d80e711f5 0xfce2de80188613 0x11dc2b743f79422) (w 0xb0455d43f98dee 0x176c1fdc2210bf2 0xea61d48c0687fb 0x32c1d480d11771)) (q (w 0xec459b8c068197 0x1bdc06586c3075a 0xa62065c3270bb6 0x32c2ed824d07f6) (w 0x34419382f081a3 0xb041a442f18dee 0xa621d4c2210bf2 0x186417883a9141e)))))))) (q (q (q (q (q (q (w 0x176c37b80cb01a2 0x4044f240cb864e 0xbc62ed83f881a3 0xbc44178005109d) (w 0x1d5c53542f18196 0x176c38482f08753 0x93c5af894285e3 0x93e19385db0dee)) (q (w 0xea64198ac50751 0x1c2417880cb049e 0x1564245424f8bb6 0xfe438484570882) (w 0x93e06585db049e 0xbc637b847d0add 0x10fc22f86830015 0x88c33483a8875b))) (q (q (w 0x1dd41d685fb0bee 0x185c12683fd0532 0x32c19386f70c3a 0x11cc2ed824f05e2) (w 0xd22065c62d049e 0x2afa126c22107d6 0x236a127c39f0ada 0x99a178c8d9000a)) (q (w 0x144e343a989da 0xbc26643ad937a 0x3fc08684a6805f 0xcce22b8332821b) (w 0x8ea1d8c4510929 0x2d42044c46b0112 0x8ec1ab43fb81ce 0x166c453423b86aa)))) (q (q (q (w 0xb7c12843fd8b26 0x186c27386f700a2 0x6540ee40518c2e 0xcde364833685bf) (w 0x32121a9c14d06a5 0xdcc0da43ff8aca 0x70e1ee81c2836b 0xc92200c5591481)) (q (w 0x18f44f3432589fe 0xe862a783a0880b 0xea127c40f049d 0x1bb409c403b86c6) (w 0xc0e36e83028273 0x5ea12dc6c904b5 0x114044417b8da2 0x22618d829a808b))) (q (q (w 0x8320c6c5450319 0x130c17a420d86ea 0xbd6312837c8537 0x7ba075c6eb01d5) (w 0x151416e41ef8dbe 0x276c31189d285bb 0x107637f800286fb 0x102c1cf87bd1121)) (q (w 0x1120f8c24703e2 0x1c44053404589a6 0x239c077896a883f 0x26c413180448843) (w 0x1e3c42281bd1452 0x4bc2a184ed0006 0x2d343e1839c808b 0x98e2ed8c950436))))) (q (q (q (q (w 0x98c211c0050201 0x2e52131c0030c42 0x2e52212c005011e 0x145ae4437800a) (w 0x1d3402282908873 0x2b243b787e914d2 0x1160778543025e 0x18040028439175e)) (q (w 0x113e1cf84b48523 0x6cc14c832d0202 0x176c31080050522 0x10740ff82170006) (w 0x2eba10bc42504c6 0xb7411d445b800a 0x1d5c10789e10002 0x4bc01e831b0546))) (q (q (w 0x1bec19b80050dbe 0x10e41488baf01de 0x1edc20e8005014a 0x18ac43b87bf10f2) (w 0x180400185df04b2 0x402000c42504c6 0x85c0008247073a 0x60018621000a)) (q (w 0x25ac07a87ad1209 0x19ac0178034841f 0xe7c1968366805f 0x111c2fb866d0532) (w 0x13b419b8a350a1e 0x85e002820f0c42 0x2e0c067830b0829 0x211429685270246)))) (q (q (q (w 0x11940808757042e 0x1b7c29086fb070e 0x32c2a184ed000a 0x1bdc00186210366) (w 0xeac0ee40cf8bb6 0x26c42d78b8303b2 0x1484422844d0246 0x2020ecc39f000a)) (q (w 0x63c24785ff0056 0x76451a850f088e 0xc2c18a87a70156 0x1a34308820f0c2a) (w 0x13b437d83370202 0x18841fc81b30a86 0x176c37b80cd0006 0x140658001019e))) (q (q (w 0x33e07089208103 0x1c841e98199020d 0xcd40ff85fa820f 0x1c8431083b70772) (w 0x13b4287844714d2 0x235c4734199946a 0x684490883304ee 0x41c4828199033e)) (q (w 0xcdc211820f073e 0xfe420e85430df6 0x19ac00c80cb12d6 0xcb437b80cd000a) (w 0x6cc040866d0532 0x66600186210bb6 0x67e46b81fd0959 0xa14067857915a9)))))) (q (q (q (w 0x41c482819f11ce 0x1c840cc878f0202 0x19ac33680190532 0x150c002896b0102) (w 0xfe40d980cb083a 0x1bdc06680030c42 0x172a040c7570bb6 0x24a4210410787ee)) (q (w 0x66a0ccc50f0a16 0x1dcc51d802304be 0xc6c42087fd0272 0xffc1f984d68047) (w 0x114c0cc80230842 0x1bec19b8003088e 0x24844f085df09da 0x25ac20e85430d76))) (q (q (w 0x10ec4194139800a 0x24c4828c850ba6 0x108407a856511ae 0x1bec19b80030046) (w 0x29430085df09da 0x24844f0800112a6 0x150c04089810d76 0x1d5c002896b083a)) (w 0x10ec01781068047 0x63c482883308de 0x3d42b288d70126 0x63e490896b0842))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523427179285334122581),(1,66527433515093),(2,16979255381),(4,139102919524511),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139102650900633),(10,8486529178192438960152),(11,217903744076321793278671527956),(12,1135026966690889852),(13,1117015316825890936),(14,2072663),(16,1035947774888738918),(17,103069449549332469791776853),(18,127558852411567),(19,106115154387101),(22,1117014217448464504),(23,8449599690390092808360),(24,108313774882957),(25,70126147164368727669645445),(26,15369609380),(28,9150287705672744869909),(29,869295344738861086),(30,299607786779855383458530787353),(31,16980418753),(32,76167972019532010070442038),(33,918830541922599057),(34,2454424128107139114216231260160025),(40,589329584920792356973398507688),(41,9076770979996205637767),(43,1035937327917416615),(45,26599578134316626766774303),(46,139103590695108),(47,15503843504),(50,129757876101284),(51,309521886043736398337828888605),(56,466985),(57,106115020169373),(58,9297920205609078169724),(64,8523427186981915517013),(65,8412710711889749024904),(66,38365811920806453636391324482660539411576364630033),(67,61662338094835087308980369),(68,886454532439467932373360123908),(71,1384601),(72,389300641935207681905832873525591345864708),(73,15503401095),(74,20771581045701230103588048549137530900),(76,127008962683044),(78,11363739317949035880468),(80,127005405601961),(81,837764099362381959),(82,1491011),(83,1032478869355378396349382189109),(84,7600914342913118437519),(86,131402243891334),(87,127557845942407),(88,138555109081153),(89,972890232742543493),(90,1761439),(91,87420906340487),(96,1107986125795016852),(97,106115020169375),(98,12819341489),(100,84629271876933286239608852),(101,127008962437301),(102,135255434215631),(103,1135028067074277406),(104,138555109671036),(105,31133566480215799031472148),(106,8560316189677756973254),(110,118760410521753),(111,93091014622876103441031209),(112,14765744287),(113,15503843494),(114,14942159953224739758086),(117,2109625644956379683443027552411689),(121,62641978927005187955184608290302795798),(124,7121258456901495808087),(125,693273021577830163234324422664),(128,16913006713),(131,9298149923828582834300),(134,959380530352267398),(136,107598678076772488547999780),(137,8449599696438547423365),(141,93091568025199964062130196),(142,14429708423),(143,76169447826614099730939934),(144,1044962121640173764),(146,129757943029935),(147,93091014604860055328464916),(152,130857454542993),(153,157906306158329493292615191637912755273745),(154,125908847075476),(156,311731383990116610446634418268509837910057),(157,999895335752163482),(161,122609909473438),(167,9297983259302731743356),(170,819741999438700567),(175,3449191),(178,869299194304995473),(179,9076843046387410395302),(180,1139528917050818753),(186,16980287641),(187,12080586804),(188,93997782959210404992327709),(189,93091900048575593386975273),(191,15503941847),(194,1031424932129742981),(198,287228386387037615004250775577),(199,41875367670879075531787676395499667477),(200,13134545706772720951337),(203,15620214017937585642841472216059789332),(210,93091568025198314727579668),(212,125908511039623),(213,127008022667411),(215,20106926453280817346578104861594148886),(216,614073270037942501373718536214),(217,1044962122311065775),(218,3984960646211910934569),(219,2454421654342791547861161648398358),(220,36573806527533662142373929),(222,84629271876933285769805832),(224,93695551328666361425813529),(225,869294245831614633),(226,13171245515396144726036),(227,12282175623),(230,11437445226701668032543),(231,869289845570257032),(234,105015575683230),(235,1139548158973976733),(240,139103590645979),(243,272377942209160293484603891737),(245,299616552193149982702964236319),(247,2454458795566247625189201516109844),(248,8560329687830309019817),(249,13154721945),(250,107598678058758090038738980),(251,1130524467044843668),(252,1802453),(253,1031441424804364421),(257,76473265998777012165517481),(258,16711983257),(260,6641530511650326749316),(261,127008090144964),(262,287228385538451353318900047892),(264,1062975969722499246),(266,8560081978854747472005),(271,1108007568553976006),(278,127008962699471),(279,136903425572948),(280,1044961571145883813),(282,810733705034899477),(283,129756265054383),(284,1134981881210372180),(286,309521886043722871594081992733),(293,972894627769155717),(294,9335083925129450070164),(295,1031430430359216309),(297,1130522268155822230),(301,113643491687322916472946713),(302,12953493663),(304,15839133865),(306,10957829906074121445417),(307,309511609325692409056575504413),(308,139102919524567),(310,117660630065238),(311,1044931881714360377),(312,864791192133902361),(314,118757524660360),(315,3210116305582194663449),(319,26599578147827425648984095),(322,693273021577830175329086578713),(323,93997782959226897801060393),(324,135254360342735),(325,2393557092255555536847344857432084),(330,2109620692289638961272484285153300),(331,118211728048212),(332,12483674284),(333,8560325190828690899118),(334,1031427681043259561),(335,105015642783903),(336,9335169515515153145976),(338,76473708666597634523979896),(339,127557778923703),(340,139100368904339),(341,131404123218092),(343,127557241798831),(345,869296992395837576),(346,1761487),(348,93393320049403090404974596),(354,693273020434064476669653205009),(355,981902930092851302),(356,3991994021428548795083833469492981830307168260),(357,9335034404776881487912),(358,9150611998933997396054),(359,11437508280944943357974),(360,7969961829224420925593),(361,9335034403677772824780),(363,118211795656861),(364,864771401797632121),(366,3467926510924654703377131268278102849885487124),(367,8191210155471250104462),(371,810733705035423879),(372,106115020087441),(373,7896071221203576725568),(374,869299194305110195),(375,972886384317898888),(376,1139528367697231896),(377,74357424277872794607665320),(378,255046175978743030759926603796),(379,869294245563146388),(380,118209782268051),(385,113643491678315167663718441),(386,93696215663658443332821014),(388,7896017197252722999317),(390,122060489294037),(393,120411020517589),(395,1134987379439861881),(398,106115490070693),(400,1121517267790217412),(401,9076770979996205965447),(402,1108005919353659527),(409,127008962683053),(410,11363464596172608667668),(411,136347294294101),(413,1117009263874203713),(414,136347495620673),(415,139105000005852),(423,136352327729239),(424,136347764326487),(425,824242854582845526),(428,767558491468895913001538101270),(429,2231322579063310946018978504687638),(430,9076662876011016405140),(432,574473397201542190603923783812),(433,16980123831),(434,104465886920854),(438,1107989974220185750),(439,9076667379610174193814),(440,1040450275608510671),(444,9297848144166145523836),(446,9298194966416557285481),(450,14497259725),(452,1112516666678870180),(453,15973351593),(454,92367097372725),(456,93091900048575592447320089),(457,972894630655205523),(460,972894630654935187),(461,1108005919353659542),(462,1044941227764793508),(463,106115691372716),(464,15503909060),(465,990910679572979859),(466,9113691492490772365466),(467,37782916756040582982688797),(468,309511609399492896150295822365),(470,1139547059529613432),(471,127557107581101),(472,1044953875101622408),(473,125907840139433),(474,9076694401208206639236),(477,119861197504711),(478,1031443076219510932),(480,14497145029),(481,12080308276),(482,1062977070844985537),(483,869299193499730077),(486,8560329687830711632029),(487,106115691282591),(491,12953313437),(493,127008962617540),(497,116008745582729),(498,130857722978449),(500,7969952822022145908869),(503,106112604012680),(504,41542878107970445643222130851709100166),(509,693273020434118518765669982216),(510,1117014217918627960),(511,13892837529),(512,14295908557),(513,2040039),(514,15369609392),(524,136352327770232),(526,66526292647993),(527,1032479776049743107321263218741),(528,9297969744653746610197),(538,1121531562515169449),(539,684613669652963352),(542,16980418736),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,124804368744580),(551,8523265057399156080809),(557,819721658474078262),(561,1026937276964839556),(573,8191327264457945718919),(575,1035945575865442438),(588,103371385288826814867349526),(589,9335183005420965167254),(592,112709740839044),(595,113809252466820),(597,1376313),(598,120406322233476),(619,1818777),(628,8486475169086804861097),(631,732891939128536606404528775175),(633,1116992766971650089),(641,9224480046622621188243),(644,170160459051470632724915397936035731259412),(660,12617996333166656798742),(668,999917878962077846),(671,14430101654),(678,125908511531215),(683,16711868569),(685,16711852215),(692,609136019684333936175377432744),(693,2535603289261842429467073706270749),(694,106115557138606),(696,1135037963552194764),(697,968378385771675798),(701,1031443076219043987),(703,20273120547284908781218140492195577876),(704,11342651540),(712,1139547059999326328),(750,15436906723),(756,12953510069),(766,118759403757701),(781,1071984270166769830),(783,13208364209366676987945),(810,32702415028987521927355516847590045967915260461060),(811,12953551031),(813,139101174472878),(819,139100905971886),(828,1135037413527748780),(832,106115624247441),(836,131407076245678),(847,11363577188362450542617),(849,138552827387990),(861,26599578147827425649008671),(866,139102651064516),(889,16980123829),(900,1044961022799421573),(902,2150190453584401461496005454520324),(909,1139538264443027620),(913,138555311210682),(916,1802393),(917,125908578640070),(919,299612623073582792313586130969),(921,106115490046097),(943,11437233557518174904345),(946,9224480048822248685746),(952,3514653),(953,3547445),(954,9076816018191838306482),(955,8560158547195238596744),(961,118211795779732),(962,61662338081325388810788996),(963,1769972931565568044),(968,127241508693904909555367944),(969,3514649),(970,3547417),(974,33551491928950896100589612),(975,1139548157161939118),(979,12953534641),(980,3514655),(981,1116976274297233449),(982,12953510045),(992,106114684666013),(998,972894631594500229),(1000,3547433),(1003,1108005919353659590),(1005,1819512527466643500),(1013,2531609),(1018,2924855),(1022,3547447),(1035,1022566885453503851782761398294),(1042,125908511531156),(1045,1026900988382969956),(1047,954843394345042004),(1049,1134987379439861884),(1055,3514709),(1061,3514711),(1063,963850593599782998),(1066,819735405523927094),(1068,1035908187637710950),(1073,972895730301067411),(1074,9150553435095270719608),(1075,3481957),(1078,106115624198311),(1081,3481959),(1089,107598382910851808959569961),(1090,124826092412252981700476978),(1092,972894631594926228),(1093,3434472669205577010997255577311419462680887300),(1100,139104060186781),(1101,125908578640008),(1106,972877037260972165),(1107,1117012568181407864),(1125,1802455),(1131,15369183365),(1147,887309742174822532),(1152,139105000063037),(1155,693273021577830168731614085127),(1170,125908376821907),(1171,15369674888),(1179,13872496534515737878569),(1180,127005338443912),(1230,118760544739464),(1231,9076798003793396162710),(1233,70126147096801536703266948),(1240,12618117933655130808342),(1250,981902380337037398),(1272,3416421),(1273,3383639),(1274,3383607),(1275,217894373905014535678849130504),(1281,36573991003988746660413476),(1283,93694961032856553415680031),(1284,1116976830026424440),(1286,6936791010669057171596),(1287,1108016912255041711),(1289,972894631594459269),(1290,972894631594729605),(1291,972894629648466067),(1292,762606125262424593148619759641),(1296,108203214782563847118823494),(1297,14563606552),(1298,8117540287063797440665),(1300,103366404595866019574505497),(1303,2548021),(1310,1040450275608510614),(1312,118761551708365),(1314,14765711567),(1316,12953551017),(1317,138553766912117),(1320,2040023),(1322,103366241001619),(1323,117110606307475),(1326,990910679572783237),(1328,2352974934330993490893130210467860),(1332,3416373),(1333,1116972980930379896),(1334,139102986543292),(1335,139101979771037),(1337,136354877857879),(1346,990910679572709523),(1347,118757524684935),(1348,3383655),(1349,139104194724069),(1350,7010478902823754031246),(1352,127005405552775),(1354,131407076188334),(1355,130857454641349),(1357,12953567401),(1359,105563317805080),(1360,1107986125795221654),(1361,968374537145335958),(1364,106114214838408),(1365,16979828889),(1368,118757524684945),(1373,103366375415972),(1379,93091568025198314727579684),(1385,9298028306845488439452),(1389,986407080079966358),(1390,1139511323186667653),(1402,1108007568553975958),(1403,139100369068205),(1404,99517749108884),(1405,93090424309049696622772249),(1409,2793753),(1410,84931392655893696445202454),(1414,19275672138467955724088101795205906440),(1416,36573474445607390108893204),(1422,9224480046622218576019),(1426,103366240837765),(1432,972895731307806868),(1437,249),(1445,103366241173637),(1451,869298644079460476),(1453,12214796342),(1458,16980312269),(1461,68916889132202542184505492),(1462,703177750965524787600768081940),(1465,14497276063),(1466,14497276111),(1467,14497194141),(1468,120411020517533),(1469,14899970261),(1473,1135024764445753439),(1474,9076798002144061571207),(1475,118757524684933),(1481,8117526758670581694612),(1482,138548666638360),(1483,138552693170293),(1485,138552693170260),(1488,75564874335441879278280861),(1489,138551350992960),(1491,1040435979809603759),(1492,138553766912100),(1493,138553901129830),(1495,138550679904310),(1497,1745053),(1498,574474002033395896488501248134),(1499,139103590383803),(1502,972895730904801415),(1506,15973785776),(1507,1067447680156934276),(1513,959375034069352613),(1524,886400735277397602011667947561),(1526,959376134184804486),(1529,869298094457880735),(1531,767558489956262898957153460249),(1532,3137817),(1534,16712007895),(1536,1139538264443338916),(1538,3099395315889445421062),(1539,103366375415956),(1540,108312969494662),(1542,9298127387684947132540),(1544,972895729159970963),(1548,136353804632183),(1549,869298644079050780),(1551,20106967047813607907177487843408920596),(1552,20106967047813607907177487843408920584),(1564,999917878961578119),(1565,968378385771700374),(1566,76170185763930494244798588),(1568,7932955736241568268438),(1573,972895731106373767),(1576,959372835784401053),(1577,106115624304785),(1580,127008090284168),(1583,16711983287),(1584,972894630789128325),(1586,129659360333134167904780296),(1589,1044953874564186245),(1590,609136625549358428175966994566),(1591,127557845958789),(1596,102763306749625409193877529),(1599,8412679160296561352741),(1600,2040021),(1601,7527064310176384426126),(1602,14497210527),(1605,1035950524204638342),(1607,118757524668551),(1609,8412530547011919970436),(1610,1044961022799421613),(1613,124825944730198607066185750),(1619,287230502265566441726428758036),(1622,125908847075538),(1624,2393611563128552188202895053889556),(1629,3088695),(1630,9224480049372071608498),(1632,16711983320),(1633,990910679573217413),(1643,11342651542),(1645,14899970263),(1648,8744801651410700239046),(1649,139102651064525),(1650,762606126184779812882075762717),(1656,1031443076219551892),(1663,8818588628805050089668),(1672,1022566885453503855081363529753),(1674,117109331009684),(1682,711654505246302225),(1685,14765711513),(1689,116010624778388),(1690,103367511432038389324652566),(1691,130305081458861),(1696,120960574496901),(1697,990910679573119109),(1698,11437373172956055117849),(1699,12617969311018800898073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677558 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11416e825f06ad 0xcdc00186df025e 0x41a0ccc31b0df6 0xbc0cc88e70aca) (w 0x8c0c7850d0b0a 0x25ac35d89210272 0x1d5c4a989e11302 0x13b437d8337000a)) (q (w 0x18042ef841d0a86 0x8e04080a50002 0x3f42b2813d02f9 0x1ca42bb85c4805f) (w 0x16c11580e309ae 0x24c419802f1242 0x150c27680050a42 0xc545e2402f883a))) (q (q (w 0x1d5446281078cf6 0x212c3c688ab058a 0x26544d886a51a22 0x1d6c2dc827f080e) (w 0x10742a180050dbe 0xf7c0214139825e 0xc5462984050ada 0x170c23780508087)) (q (w 0x114c1ed413d8d06 0x9440ce813a831f 0x186c247804b1066 0xc04055413b8b7a) (w 0xf3c0ee8bc50086 0x11dc22080d1033a 0x642de86fb0276 0x4e4490813d031e)))) (q (q (q (w 0x3254384802f11ce 0x8c00186210bb6 0x44a980811302 0x184c2814043800a) (w 0x6f2055c4770882 0x2414074850d1606 0xcdc00285850b2e 0x3462a184ed0df6)) (q (w 0x2ac2478059019e 0x1a1414c83290e42 0x4f40c780190086 0xbc47381391242) (w 0x18842ed8c950e12 0x2044c080230006 0x10e002800112a6 0x16424480d10b91))) (q (q (w 0x4ee00280ce8157 0x63446283ef1329 0x344482808d00c6 0xcdc055813b0b2e) (w 0x24842de88e70df6 0x640218447000a 0x239c09c8921027a 0x144a98981005e)) (q (w 0x1c2464a80810002 0x63c00186210bb6 0x99a000c7570046 0x15dc3944023874e) (w 0x165c070402f89ae 0x254c31389da8087 0xc21b808f0eae 0xe72040c001000a))))) (q (q (q (q (w 0x4044a9808d8436 0x1aec09c822b12d6 0x13b4002875700b6 0x107400186210a86) (w 0xd543a68ca68157 0x8d418d858505ba 0x10c06183c3019e 0x1bec19b86df0202)) (q (w 0x58c2ef841d0a86 0x2ac49089e1025e 0x44ed862712a6 0x116c3ab80050006) (w 0x335a040c0a50102 0x235c4a980dd11ee 0x276c47386270aca 0x1400080810eae))) (q (q (w 0x9dc48240d18006 0x144ca80270076 0x254c06ec75b0077 0x143ab89db0c4e) (w 0x204000841d0006 0x374473408181a2 0x189c4a9841d011e 0x14001800113b6)) (q (w 0x10142e1801881a3 0x248408083110b9e 0x111c0f988e70156 0xcdc286850f0b0a) (w 0x2042a184ed0df6 0x44ed862712a6 0x1406889810006 0x108403981008157)))) (q (q (q (w 0x14001862712a6 0xc3138953011e 0x180c1ab40dd800a 0x25ac0978a290636) (w 0x404047807311ce 0x210441b87fd13e6 0x13b436f80dd0156 0x189c4a9841d0a86)) (q (w 0x2604001800113b6 0x173a039c00501a2 0xe2c00c85ad09c2 0x141c0808311080a) (w 0x276c31389530102 0x1cc00280030002 0x1d5c1be40018eae 0x1ce0008003000a))) (q (q (w 0x2064e9862912a5 0x202055ca970ae1 0x145ca8757011e 0x34da068c0010006) (w 0xa3c02180270836 0x10bc1e785c4804f 0x19cc25183cd0b9e 0xf2021c697098e)) (q (w 0xf3c4b5842f0772 0x3a400b89210186 0x14843398043120a 0x274c314854309da) (w 0xc4402f86210d2e 0xec4c080730202 0x404080d10eb6 0x143ab841d0006)))))) (q (q (q (q (q (w 0x1d142f08884807b 0x2c44022831b106e 0x30c2c2896b0a1a 0x3a400b8921019e) (w 0x6433c8027120a 0x2604342812f007a 0xec34b838b00be 0x1d6c4e980810622)) (q (w 0x1436f87570202 0x150c27686fb066e 0x420e80030c42 0x606880730c02) (w 0x8b40bf8453058d 0x2152013c6010742 0xee220844305a2 0xc6c1ba86d10671))) (q (q (w 0x10e1cf8366807b 0x264c4c380011311 0x1b441e58a18808b 0x30e0818a8480e7) (w 0x5c2067c63b17f9 0xc32068c06101da 0x31943f840dd8b7a 0x122c26080d481c3)) (q (w 0x184439808881db 0x9941ab826b0ff2 0x1252030c625040e 0x167c52e40898782) (w 0x152450a89be8207 0x292c41289be8273 0x7ec4b5413b8d92 0x241423880e71066)))) (q (q (q (w 0x164c2cf86c10032 0x4d41de857b19e2 0x44df855901b2 0x4f64e48b3b13ca) (w 0x2fb450a82231a65 0x5fe22b83931066 0x63627d85931959 0x27940008927137d)) (q (w 0x1d3418241999676 0x27cc0bf852912d6 0x1340de878d13ea 0x1ba409e819900b2) (w 0x26fc2ac8547025e 0x272459d89e50002 0x3cc381404d88ca 0x11940268a4b06fa))) (q (q (w 0x151c09786e90c02 0x272459d89e50706 0x3ce2038920809b 0x151c2d785bd1a22) (w 0x172459d89e50706 0x44df85590b26 0x18041be8703111a 0xe0c3748a4b0a8e)) (q (w 0x174209ecb3b13ca 0x44df817f8ab2 0x620cccb3b13ca 0x122c22880ab09c2) (w 0x16bc39789530c96 0x15644e9813d0332 0x2cec4f28001137e 0x26fc2ac804d0e56))))) (q (q (q (q (w 0x272459d89e50002 0x4f603c8214809b 0x66659d800113c9 0x66e08580fd1065) (w 0x23120cec21d0505 0x112c15c419f85d2 0x76603b83788343 0x776077812b0515)) (q (w 0x26fa020c13f0081 0x326a0fec1991a2a 0x132405d420f8d36 0x85e31a847e842b) (w 0x8761f486c11149 0x20ca020c0411301 0x158450b85fd191e 0x7f60fe8199137e))) (q (q (w 0x664111c0271391 0x76424a4235937e 0x8ee22b8561124a 0xcb439084fb1979) (w 0x6cc06682990032 0x63c19985db0dee 0x156409080188367 0x26fc22b818f031a)) (q (w 0x276c04086210332 0x276c11189530c4e 0x2064a980810c4e 0x9aa090c1b30469) (w 0x16bc02c88170f92 0x1a0c028822b091e 0x63400c405181c6 0x151c09780510367)))) (q (q (q (w 0x8ec0c781ff11ce 0x6644df809908ae 0x26041c080271392 0x176c04089530242) (w 0x26fc0c781b280a3 0x11cc23789c90332 0x2d5c55d405180a2 0x52c0a088328243)) (q (w 0x5040fe89c88283 0x43c0be8183043a 0x304403a41b38aba 0x26fc0cc89c90306) (w 0x6644e485530366 0x6020fec1b3137e 0x3f40a080750aa6 0x6644e481fd0216))) (q (q (w 0x2a1a03ac1b3137e 0x2a8a0a0c14b0aaa 0x5044e441fd864e 0x8760d989bf0332) (w 0x154c0c18c1103b1 0x6cc4df81991392 0x20a0c1c21d0336 0x132c33c40838c7a)) (q (w 0x1e4635419b8586 0x76602c87908367 0x235c11881f30449 0x7ce31e803508a6) (w 0x2f1a0cec0790339 0x12c12b421d8586 0x2cec0bb89688447 0x31417180bc82ef))))))) (q (q (q (q (q (q (w 0x244e2422b8ada 0x261ff86a316ca 0x174c118c59d0d45 0x18d44e142358a82) (w 0xfc4e080d501d6 0x1bcc4ba8177080e 0x127c26e89c906c6 0xbc4a385c50eae)) (q (w 0x1c0437e84d7011e 0x8d400489171366 0x7e2004c26d0a82 0x236c2a489b30462) (w 0x2a6c25540098012 0x8c62b6817681d7 0x8d60e08cbb0605 0x80c4e2859503c1))) (q (q (w 0x1e9c334863f0766 0x5d44d941e187aa 0x23ec198830901ea 0x188c05089c28407) (w 0x1e9c32d81e11382 0xfc16640a187aa 0x29a444787030142 0xee41f38203013a)) (q (w 0x25d41bb86cb0df6 0x7dc0eb409d86c6 0x2bec39488da8143 0x220c22380a11366) (w 0x80c2d288990cc2 0x1dcc4f8812701b2 0x31fc49b8897111e 0x251c01f89c1059a)))) (q (q (q (w 0x25d418d83770df6 0xfe04e8a4906c6 0x272401f86f302ed 0x1b6c3ad87571312) (w 0xf840bb40098012 0xbdc52b8c3c807f 0x12041cc409d8ada 0x186c4198bed090a)) (q (w 0x24e4121868500f2 0xdf41888a91013a 0x7b446240a18c42 0x1ddc02c807d1842) (w 0x148402641d78c72 0x1d600e807511ce 0xc9c0e1839f1535 0x744ed80751302))) (q (q (w 0x1d4318808c80eb 0x924121809c811b 0xc9c0e1844e813b 0x3e41fa81ae83c3) (w 0x307c0f688c502ca 0xbdc06c8115120a 0x292c2a386df0ada 0x4bc04e808d0142)) (q (w 0x239c0f089810706 0x306a0b2c01d0306 0x6bc1fa842903ae 0xe0c09785470dbe) (w 0xbec07c818311ce 0x7844c081650526 0x2740468a4b0142 0x123203ac075003a))))) (q (q (q (q (w 0x93c216408d8ab2 0x2fcc490409d8ada 0x292c11381ef0562 0x2046288905013a) (w 0x60c4738953072e 0x2d2c60380d90242 0x47a04ec56d064e 0x2864c08921029e)) (q (w 0x5e00b869b03dd 0x5a04ec09d1301 0x7b40cf40178a8e 0x2840fd8a4b183e) (w 0x314448280171242 0x60c47385470dbe 0x301200bc981064e 0x27c427781f50976))) (q (q (w 0x1c0c44b888f0fa2 0x1b7c4e98a4b1406 0x8e207cc547072e 0x141c610811f80b2) (w 0x177c2a383970dbe 0x1e5408f80fa8243 0x48434d852b109a 0x7ec05085b903c6)) (q (w 0xd1c0ff80f90bbe 0x48c00b80d901b6 0x2414193850706ca 0xe5c36f898118a2) (w 0x21b40c188e70a8e 0x103c1938ba713b6 0x2744a980811302 0x2760828c3c802f)))) (q (q (q (w 0x260400b855b13c9 0xd1c01b8782802f 0xc9c0ad8c0d013a 0x152c02940a19392) (w 0x2841b580c1013a 0x5c4e484f90df2 0x1c0a00bc981064e 0x1e4c4fa8895059e)) (q (w 0xf3a029c6e10f1a 0x2314490809b039e 0x6f40f681e300b2 0x4bc2a380530192) (w 0x2482050c3f506fe 0x3060b781e3023a 0x14fc2008adb0031 0x2844e484f908ea))) (q (q (w 0x45404e89050ab2 0x3260c188e701b2 0x4e459884571925 0x13e40c188e70a82) (w 0x231402c822a81b7 0xdfc02982c502e6 0x306c0f1812907ea 0x272207cc18311ce)) (q (w 0x248407c854701b6 0x254c1a28af9079e 0x20400b818311ce 0x2365e9808c81f3) (w 0x1f5c2dd85930749 0xf440d182b50032 0x10040ea808d0686 0x1542ac8105069a)))))) (q (q (q (q (q (w 0x27240ab84f90092 0x36408a89050142 0x32404e818311ce 0x254c00b808101f2) (w 0xdfc02980c080ab 0x4a42e08920811b 0x3642ac8b85011a 0x3061fa818311ce)) (q (w 0x1c0a064c5c115e9 0x2fdc4fa888d0276 0x32207cc6e106fe 0x30407c892102ae) (w 0x3061fa818311ce 0x30606082d71209 0xf3c2b682210695 0x4865c181058826))) (q (q (w 0x36408a80a11209 0x1a6c525852b0242 0x27d4425888d0e06 0x272409783550ff6) (w 0x60c473837f0182 0x3a050c3f50dc2 0x272419283230802 0x239c05085410a8e)) (q (w 0x150409c40a18306 0x2722060c18311ce 0x48c09789210192 0x239c1bf835517ee) (w 0x14aa064c3f50306 0x4a407c80090242 0x1a6c52581051242 0x27d4425888d0e06)))) (q (q (q (w 0x20cc06080c90ff6 0x1b0419580a1013a 0xfd402a86b50632 0x60c473895306fe) (w 0x15600b86e10102 0xcac41985591429 0x119424640a18d82 0x24dc44689f31452)) (q (w 0x13e428989c90a8e 0x146a060c8e709d6 0xdc4e980c10ab2 0xd1c0c181fb0056) (w 0x14201bc09d0142 0x156450b40518c5e 0x32634088c48183 0x5c01b80c11065))) (q (q (w 0x2845c9403792a6 0x3a01bc037013a 0x1ad42c9809d8646 0x10042a080db0a32) (w 0x239c2a389c909f2 0xc9404e40a18306 0x5ac03180c8813b 0x276c0e087fb0f26)) (q (w 0x28406c809d0dea 0x100409481e3080e 0x47427c89051242 0x15042a389c905ae) (w 0x239c4a9801706fe 0x28601b80550306 0x16406c89271925 0x78c20389f7011a))))) (q (q (q (q (w 0xdfc08e89210252 0x1c040818311ce 0x8cc35a82d7120a 0x5c4a986f513b6) (w 0x232060c0370142 0x248406c8129080e 0x2e1404e85c11112 0x152c16b89050182)) (q (w 0x5c0c188e712a6 0x13e405080370102 0x2dc01880bc811b 0x12340f589210136) (w 0xdfc02c8063118a 0xaca018c18311ce 0x324c04d80690652 0x7b406c8921118a))) (q (q (w 0xc40b981bd01f6 0x292c49b88970f2a 0x276c028847713a6 0x254c1bf8559009a) (w 0x60c473812f0102 0x28404689c9035a 0xc600b8037000e 0x10a422e82bb0f09)) (q (w 0x167c28e81cb16d6 0xd1419486c10696 0xc460d8905022a 0xc602a8037000e) (w 0xde2ed862d1929 0xd2415d83cf1705 0x1ff468883550632 0x27240978897111a)))) (q (q (q (w 0x1461fa818311ce 0x14438181351495 0x167c0e586e106fe 0xb5c4e48547022a) (w 0x1e9a028c18311ce 0xc544624055832a 0x10bc02a8921058a 0xdfc029859f0392)) (q (w 0x27242a3812f022a 0x1440c188e705ae 0x5c0408c1b120a 0x154079405392a6) (w 0x7240288053085e 0x306c48281150b3e 0x14600b808112a6 0x5cc610820f0f19))) (q (q (w 0x6dc08f40538a8e 0xdfc2a385b900a6 0x14e20381290dc2 0x6202ac54b0625) (w 0x152c02a8a4116ea 0xdc400c406989f2 0x13e42a580551482 0x15402989c880ab)) (q (w 0x239c49081e30a0e 0x5c04080510306 0x1a4026405192a6 0x60c473805113b6) (w 0x32044f24017802e 0x4bc16e404d8062 0x1461ba86d71a8a 0x14e4e48199137d)))))))) (q (q (q (q (q (q (q (w 0xc6c09381a105e9 0x186119806080ab 0x1a60778545194d 0xe42040c1e902d5) (w 0x100c4e1408d840e 0x286203820c8137 0xc6c1ba86eb00c1 0x6cc09e867880c3)) (q (w 0xc443258697033a 0x2da060c4ab016f 0x2b4c1b740b786c6 0xe7c37c8c3b06ca) (w 0x36617685688193 0x31ba06dc4c70cf1 0x16b207cc63508e6 0x12a42df8a45043e))) (q (q (w 0x1a4c3448a95093e 0xe7c20784270582 0xbca082c6f906c6 0x1be408284310602) (w 0x3e437c80d90f5a 0x195a05bc54f016e 0x3e43d680b7020a 0x13e420040b78a9e)) (q (w 0x41603183fa81b3 0x14a08ac30b075d 0xd8c05b811f8eae 0x125410b80b28243) (w 0x127c003856500ee 0xd8c08f40b388aa 0x4d62cd81f8824f 0x18d424a41218242)))) (q (q (q (w 0x350c28f847f0052 0x1564003800b0b26 0x11bc105413988b2 0x4f63ab89208277) (w 0x1c0a7cc8b0ba1 0x156422c81390276 0x5cc69288ae8277 0x1e5409e812b01f6)) (q (w 0x1642a38703112e 0x292c00486db172a 0x18f403b8c8506c6 0x31bc630848d0c42) (w 0x116406081390276 0x1de1b185590206 0x3062e885770ba5 0x2dc0908077024d))) (q (q (w 0x23ec00088f880ef 0x3ee31e8696816f 0x62081c28502ed 0x4861b180198eae) (w 0x241209cc5e902ed 0x1d5c00b89210206 0x292c38188970f2a 0x122c27486210c7a)) (q (w 0x2ecc2ac83630416 0x5da081c5470dbe 0x254c4ed89d30372 0x192c31a8757002e) (w 0x40c22384570156 0x174464284e109ba 0x5e2a3855906c6 0x2ae025804906c9))))) (q (q (q (q (w 0x5e09380170241 0x1040e3810d02f9 0xd8c1a6875711ce 0x49c09080170ab2) (w 0x2409385590182 0x115c274401780ee 0xc9c0e181f10cf2 0xc44130864b06c6)) (q (w 0xe3c5ca40418ab2 0x23c1b1804102ee 0x5e00b81270956 0x54c431839b0775) (w 0x3a020c6f90a9e 0x153c0ad83250a7e 0x10418b408f8df2 0x1dc00b808f06c6))) (q (q (w 0x1b040ad8572802f 0x842047c54f1896 0xe7c20787a70ce6 0x127c04781038816) (w 0xda424f8102811f 0x23c250832f02a6 0x2eaa047c6f90c02 0x2eaa081c3630c6a)) (q (w 0x12c620410d86c6 0x316443186c1087e 0x4342398a3d0742 0x153c0818115073e) (w 0x56c0a984a08097 0x2f2025c08f0096 0x4d4093408f862a 0x5e03b80170096)))) (q (q (q (w 0xc2025c79f02ed 0xc64e4805300ea 0x2203ac18311cd 0xa42534077803a) (w 0x4362a281328207 0x110a090c2c10cf1 0xf2093c00f0016 0x78c1ba816f0fd6)) (q (w 0x14040a8853a807b 0x4ee1ef81768267 0x3a627680e90219 0xf7c194840d1741) (w 0x4f65a58176821b 0xb2a0a8c6d10349 0x1d5c4a9826916ea 0x251c2a78b3b12a2))) (q (q (w 0x25443ab8953003a 0x4240bb41579676 0x59619581768213 0x5da0b7c21302ed) (w 0xdb40bb4173868e 0x67e1a28176833b 0x5da0d0c3dd02ed 0xd2c0bb410f821e)) (q (w 0x69650681768347 0x5da08cc3310231 0x42c0bb40fd81fa 0x45e08b81768217) (w 0x5da0d6c21902ed 0xca40bb41af864e 0x6de1ec81768367 0x8920dcc21b02ed)))))) (q (q (q (q (q (w 0xcc411441bd8662 0x71e1a081768387 0x5da0e4c3ed02ed 0x28940bb41cb87d6) (w 0x75e55d8176839f 0x5da0f0cadd02ed 0x2bdc0bb41eb964a 0x7be333817683db)) (q (w 0x5da0f8c35d02ed 0x285c0bb41f59542 0x7ee50a817683ef 0x5da0ffc3311345) (w 0x17f40bb42039822 0x6160c281768417 0x5da106c49b02ed 0xa740bb420f94aa))) (q (q (w 0x84e15481768423 0x5da10bc70902ed 0xcc4104421984ba 0x86e1d181768413) (w 0x5da10fc39302ed 0x93c0bb422194ae 0x89e1268176844b 0x5da114c33105cd)) (q (w 0xcc40f940cb8196 0x7f60fe817683e7 0x5da0c1c18302ed 0xc40bb407580ea) (w 0x8ae19883608063 0x5da026c04d02ed 0x4340bb4037806e 0x5de00489c6821b)))) (q (q (q (w 0x3392117c22f1379 0x20c24942398636 0x80419a40838e52 0x15142768c788403) (w 0x3d41e58a608477 0xb42e9424d8d9e 0x8c2127c2b50a9e 0x1fd41aa4087810e)) (q (w 0x81c279831b0be2 0xc843ab899284af 0x13e4671899508a2 0x156c00b89e484bb) (w 0x29aa12fc75706c6 0x13e4625825f1986 0x10212fc55b0a9e 0x2c212fc25f01b2))) (q (q (w 0x114412e83210eb6 0x97c27c804119c6 0x97c3ad825c8083 0x114412e83210162) (w 0x97612f84f919c6 0x153c00585bb0b99 0x97427c86f90512 0x20cc21f86c484bb)) (q (w 0x2944535875704bf 0x153c27c8c4b04ba 0xfc400840418082 0x82408c853f0a72) (w 0x13e42a786af1986 0xeec29e420981b2 0x153c04e815d0736 0x14fc56d800e813b))))) (q (q (q (q (w 0x2dea12ec4750a9e 0x145c21f825d0a6a 0x13e42a7809d1986 0x267a020c0d90082) (w 0x14fc00885bb0412 0x153c006821b018e 0x17045bd400d81b2 0x972006c00d0082)) (q (w 0x3fc28b843f0296 0x36427c854f1a82 0x95c4ce88cc8083 0x232436585d7080e) (w 0x239400a88dd11a2 0x2ecc00640158c02 0x13e42a785190082 0x164c15a8010801b))) (q (q (w 0x2762020c00d0b36 0x40a04ec9db0eae 0x31e28a848d1872 0x2944006859d0139) (w 0x27627c854f06e2 0x254c030804d0201 0x1365d78ba90eae 0x247c4a8840703cd)) (q (w 0x136026897f13a2 0x239400a875700e9 0x12344ce8447009a 0x342ce815d0092) (w 0x48c2a68a510082 0x1b642a7846d0a7e 0x27427c82890df2 0x31c50984a6802b)))) (q (q (q (w 0x474024c46d09f2 0x104006854f002a 0x13c02440158b7e 0x3400a867b09ce) (w 0x153c2df853f0082 0x11ec024401588da 0x342a785bf002a 0x641fe40158082)) (q (w 0x164c2cd8a51002a 0xd5a006c00d0b3a 0x66200ac31b06ee 0xcb41b44019800a) (w 0x2dcc48740418532 0x1ff42a782330ebe 0x344c3825b112e 0x1c437588d30c4e))) (q (q (w 0x13605b89028093 0x174a030c7ad1205 0x27624f84a90b5a 0x2de5ba85910ba5) (w 0x114c335863d0bed 0x36659d89c6818f 0xc72081c29b08c5 0x2406c411d8366)) (q (w 0x5760b2819e8297 0x226a0ccc01d138d 0x79e2b0892507c6 0x1de03b801d01b1) (w 0x1254245806d0881 0x15840f387cd0c7a 0x1a52036c457124a 0x6f4008827309be))))))) (q (q (q (q (q (q (w 0x33c401582bd0232 0x1ac435983890bee 0x63431e806d08ae 0x11020f3c9270b36) (w 0x264066802b0022 0x166c0f3814f0bb6 0x343958927031a 0x8ac03789268057)) (q (w 0x1b401580070452 0xcc08c402b8c7a 0x145c28f86bd09fa 0x18f403684570056) (w 0x110c03784948057 0x145c08980c303fe 0x167c015863d08ae 0x1104245402b8056))) (q (q (w 0xac10f863d0067 0x1af40fd406d88ae 0x2bc0364099842e 0x18f4015809908ae) (w 0x13ec093402b8ab2 0x87405c406d89fa 0x2be09281ee8133 0x21c17f809f0429)) (q (w 0x168453640878462 0x2e60af8a20813f 0x5a2061c1d50855 0x1dc2a782b516ca) (w 0x33652888e480ef 0x44e45384030041 0x55a08cc1750759 0x44ba41258422)))) (q (q (q (w 0x1bec06c412792e6 0x1b5415c8ac6829f 0x5a6141815682bf 0x6360a585530415) (w 0x4c0c1c7570305 0x154c1018a5114d6 0x55a0c6c14b031a 0x5040c641b98372)) (q (w 0xc0421941418296 0x57607e815c831b 0x55a0eac14d03e9 0x4740cf41e7886a) (w 0x2742e2411d8346 0x14840b081f7033f 0x159409d803f0282 0x5f410c802f09ae))) (q (q (w 0x15942c08c8f023a 0xbc0cf403f8272 0x1dc0c1411d89ae 0x8642b2811c82c3) (w 0x5042908b3b075a 0x58401f810f0212 0xe3138002807f 0x34aa035c06b02ad)) (q (w 0x19b434941098b46 0x4765548156821f 0x50621f844105dd 0xd34375809b1831) (w 0x58600088d88137 0x22f446180011175 0x67e54f88e48307 0x5020fbc63d1515))))) (q (q (q (q (w 0x2ed20a0c07f0aaa 0x155442741fb8c6a 0x94c48041ff803a 0x198407b812302be) (w 0xa1c0da8055002a 0x1b840fd80210466 0x11140ff803b069a 0x129c220801d109e)) (q (w 0x20ac10384a1095a 0x20ba00ac38d02ae 0x7442780150d8a 0xfc16c4015887e) (w 0x565288a6b002a 0x29ac03b875b0091 0x8642c815714a2 0x18d437a847318d9))) (q (q (w 0x86222834d0042 0x213a01dc01d1065 0x5201dc03b04be 0x12b401d82d30282) (w 0x20cc02e84a70942 0xca00ac445087e 0xb4c010864b087e 0x129c25084ad0076)) (q (w 0xb4c2a780151066 0x128441984ad0076 0x192c0ab4015894e 0x21541b182d88043) (w 0xb4c5288a6b002a 0x128425388330076 0x1bb404d4015895a 0xee00e814e8067)))) (q (q (q (w 0x37a024c23b0031 0x6bc021405586e6 0x17636b82388087 0x62034c6d700d1) (w 0x4ec043409b849a 0x2be39d80ae810f 0x52028c0ef00a1 0xc1c0ab40158eae)) (q (w 0x3de0b7815681bf 0x55a0a0c30f02ad 0x18fc0ab415f8622 0x6d631b815682df) (w 0x55a0fdc2fd02ad 0x1fc0ab407d80fa 0x1be037815680ff 0x55a0d6c1ad02ad))) (q (q (w 0x9040ab41ff847e 0x82e12181568413 0x55a108c24902ad 0x1e40ab4215848e) (w 0x876122815680f3 0x55a10fc27b02ad 0xa040ab422984f2 0x55e13e81568457)) (q (w 0x95211cc25904a1 0x9640de423b84b2 0x8ae0af822a837b 0x10c211fcb3b14d5) (w 0x5411f424182be 0x3ae20880ea802b 0x90e59d803113c9 0x916481803916d9)))))) (q (q (q (q (q (w 0x91e03f80210925 0x11e05f80470175 0x5207fc0ff02f9 0x52613a81810292) (w 0x5207fc13f01fd 0x52055c1490156 0xb5411c406b80d6 0x52612581488473)) (q (w 0x42e08581ad0345 0x64c0ca80a3047d 0x46a051c1db03be 0x31410f411b877e) (w 0x1c3416440c586ce 0x161c396857f063e 0x20fc088850d0cca 0x1fbc3f88a8910ce))) (q (q (w 0xcd4224844b0fd2 0x175c3128207052a 0x6436784ed0dd2 0x11a458289068327) (w 0x10a096c6e9025a 0x10e0d0823103fe 0x1bc010821d0455 0x6d41058166832b)) (q (w 0x3c008801482cf 0x16842ca800b8016 0x4603b8986801f 0x76e00e88cb0011) (w 0x240ed82b5001d 0x6a400a4009803a 0x2408041a991ae 0x260411a89208203)))) (q (q (q (w 0x17420edc9db11ce 0x2408f41df8aba 0x82e0048b9a823f 0x276c4c081cd1241) (w 0x1761e5805c839b 0x2a115c0091729 0x245d7423596ea 0x1d5c07981da847f)) (q (w 0x3dc1cf40f3972e 0x57c021842b03ae 0x3742e1800a83b7 0x2de4084800a81bb) (w 0x131c005410996ea 0x153c15a80c10ba6 0x304270800a8493 0x47c2ac813502fe))) (q (q (w 0x57c34a86970492 0x274a125c1010042 0x1d5c0e689db050e 0x13041d083c50c7a) (w 0x92406085d30016 0x82c2a780b5056a 0x2400b823f023e 0x274a126c24b0202)) (q (w 0x24140e689db02f2 0x13842b886350eae 0xac06080dd0016 0x156409a817f1766) (w 0x5c11f824b049a 0x3ca0bcc1010012 0x82c2a4811f016a 0x2400b823f0706))))) (q (q (q (q (w 0x4040bc803f0456 0x3b42e940178496 0x18d401380ed88e6 0x5e08f854f002e) (w 0x15c406e84e10b89 0x3761c285d10182 0x5c00687570485 0x26004810102f2)) (q (w 0x5e15b82bd02d1 0x7c2079c0f703ad 0x7f207bc13f01fa 0x3ca080c21d02b6) (w 0xbac4c340f38396 0x50403e8168827f 0x159404480828283 0x1dd2041c02100fe))) (q (q (w 0x2e1c05541798366 0x5ee18d817a8157 0xec20d9c271153d 0x10203fc02100fe) (w 0x7140c84041853e 0x9a415241c5840e 0x48c0a681b08397 0x6c62a981ca8247)) (q (w 0x2f20e6c3c90401 0x161446540bd89c6 0x4262a9810883af 0x39c1ba80e102a1) (w 0x18c04040e18796 0x20609480e080c7 0x3860da821504dd 0x11c05d80ad07c9)))) (q (q (q (w 0x10441cf82bf0582 0x1252023c7330862 0x5403c81691812 0x45406440798042) (w 0x8412486968177 0xd62064c99302be 0x4a402e86eb145e 0xa9c12483c482a3)) (q (w 0x9c4ec815112fe 0x344de80b5123e 0x1dc4f280c90f56 0x6d631e88e51326) (w 0x54402c8c5913b1 0x19520a8c1e30102 0x175c371879d003e 0x2ea00fc1910c4a))) (q (q (w 0x18d407c80d510ca 0x198c00f89d908e6 0x75c38887350cca 0x3436889ab13ba) (w 0x279448183cb0a9e 0x5444bf89d100ee 0x6fc1228189030e 0x219c3b888a30376)) (q (w 0x1fbc3f887731512 0x274410383910fd2 0x240c1e581e3036a 0x1eac03b89e503ae) (w 0x2d448f854f0192 0x344de80ef1326 0x2da05dc24f11ca 0x2ec05880b78a9e))))))))) (q (q (q (q (q (q (q (q (w 0x154c15081b08177 0x3562c881b08193 0x62c0c48187003d 0x4440dd81bf055a) (w 0x112454488670ee2 0x7143f487ef0fe2 0x81c36b80f5066a 0x53455888c2803f)) (q (w 0x34c00f897f03ca 0x7cc03883cb13a2 0x247c453808313ca 0x2d4017801316ea) (w 0x15544ee89ab03ae 0x344de80f50176 0x352009c9d91206 0x240c05d81230a7e))) (q (q (w 0x264c058800d137a 0x3e453540138026 0x155400981ab0126 0x154c5de40138176) (w 0x2ec0848012803f 0x87c11181688027 0x4e52880128177 0x34e0098351138d)) (q (w 0x66201ec0e70079 0xc5402340d58026 0x3e61eb8902808f 0x376015855901b9) (w 0x1fa42e789f30931 0xee4157869f005a 0x57c097842f078e 0xc6c1ba83a91206)))) (q (q (q (w 0x8406e89bd0a8a 0x27944728013138e 0x107c3fb410980ee 0xfd40288d450bae) (w 0x3744de84ed0212 0x271c4ee89ab0042 0x4c60c897f11ca 0x240a028c07713ca)) (q (w 0x1fdc1eb8a6900e6 0x1dc4f2805106b2 0xc6c60c899313b2 0x23944bf812f06ea) (w 0x3e2028c013138e 0x3744de85450752 0x14400e863513ca 0x271c4bf831b06ea))) (q (q (w 0x1464c988e50026 0x7e42ac8c8507f9 0xc5408288c280e7 0x1e544e880fb01f3) (w 0xf2c42086610326 0x27744d580490046 0x13b4077807713ca 0x239400989c70a8a)) (q (w 0x904075806101f7 0x41603989bd0822 0x19843ca80f90d2d 0x279402480231082) (w 0x271c2a284ed00ee 0xf1a011c8e50026 0x8c0304025804a 0x26f408289d90c6a))))) (q (q (q (q (w 0x1044075824100e6 0xf2011c99300a2 0x19b41cf403d8796 0x9631680250d2e) (w 0x240c5d986bb1379 0x247c0958375007a 0x239400989c70046 0x1264c9807713ca)) (q (w 0x1d52028c4ed00cd 0x1641fa816d17f2 0x19e409080170856 0xac2ac8cff08a2) (w 0x1c442dc8051137a 0x29cc03b89e50256 0x1a5c3308013138e 0x57c01086950cf6))) (q (q (w 0x1eb448181e301ce 0x247c4c9804912fe 0x274200bc8e50046 0x1e3c0158a69011a) (w 0x271c07d8285137a 0x8c48f88e50026 0x27644c9807713ca 0x222a024c0170f56)) (q (w 0x1e743aa87310812 0x22ac06881cd0236 0x213442587950ee6 0x1a46a3858b0b0e) (w 0x1b4409587110b72 0x26f407784ed025a 0x1eac02489031766 0x26ac4ec8a73002e)))) (q (q (q (w 0x239400989c713ba 0x1dc4f28023123e 0xaf40e140179326 0x854070802b043e) (w 0x1444bf8197137a 0x39c0f1803d0796 0x279438888e50256 0x8c48f85b900ee)) (q (w 0x1a5c3308013138e 0x264c00b863502be 0xf43e08902807b 0x18d40af86950d0a) (w 0x65a01ec993002e 0x4ac07381e30796 0x1640cd80be8093 0xc540b88697004a))) (q (q (w 0x7a442688c30f2a 0x1aec0ee8d3512fe 0x240c5d989bd01de 0x16e401e87ab0092) (w 0x4ac00b86350dca 0x4c4e38023123e 0x264c03b89e511ca 0x55c02b8492802f)) (q (w 0x78c4bf808100b2 0x12a43918b1c804b 0x87c03c835f0d12 0xaf401281950856) (w 0x19e4090828d051e 0x247c67f85dd08a2 0x150403b89e50046 0x26f45d989030056)))))) (q (q (q (q (q (w 0x57c34a86970a8a 0x271c00b80211326 0x87a012c8e50026 0xaf4050897f042a) (w 0x2dec2e284a30cf2 0x1a5c012805f07fa 0x8c48f802102be 0xf2c073802b0da2)) (q (w 0x15144de8bb31206 0x239400989c7002e 0x964c9807713ca 0x5fc01ec4e307f9) (w 0x164461808f0ba6 0x1fc43c9816b00c6 0x943d582070722 0x274448180e703c6))) (q (q (w 0x15144de802b1766 0x1dc4f280170a82 0x264c011891f0256 0x5e4728013138e) (w 0x5e00b875901a5 0x522011c3cf0145 0x962b080ff1412 0x5a024c1750161)) (q (w 0xf464140518106 0x19ec18a85d3021e 0x2443aa89d11186 0x1ea4456805502f6) (w 0x1fec3fe80f114d2 0x101c5038a610fee 0x16bc00d891f026e 0x77c36887110796)))) (q (q (q (w 0x26ac03b838513ca 0x1c400989c713ba 0x240c00b855d00a2 0xf40248992807b) (w 0x11c20c4049802e 0x1562ce83ac808f 0x5f40548a8d0155 0x6f202bc1450822)) (q (w 0x274431e8035022a 0x1fc441f85110bc6 0x3d402e823d0afe 0x26f4059858509da) (w 0x135c01e801b0e52 0x1c418d87591326 0x1b444e386e500a2 0x279438889030796))) (q (q (w 0xd600980170232 0x135c2e180570831 0x4644f2803512fe 0xd600b85650026) (w 0x274012803d12fd 0x1d644c9802f0b8a 0xd426b80d513ca 0x271c37280170aca)) (q (w 0x135c00b40258026 0xd45bb801a806b 0xd600b80250aca 0x24c071823900bd) (w 0x14c43aa860513b2 0x1ff4053884b115a 0x281c27687f70ff6 0x25fc4de8137080e))))) (q (q (q (q (w 0xbc3d68bb30b8a 0x16e426b87591326 0x27943888035123e 0x1c400b80251556) (w 0x4c4e386e500a2 0xfbc264801a804b 0x1ec2b284d70ba6 0x9408c89e50832)) (q (w 0x26f2017c013002e 0x247c20380490136 0x144038897f005e 0x240c00989c70dca) (w 0x9408c89e5008e 0xb2017c013002e 0x135c3948315017a 0x279403d87591326))) (q (q (w 0xbc00b80250232 0x124a009cb3b0026 0x1adc60040178112 0x140084025867e) (w 0x272403b8988800b 0xb603b88e68023 0x1c6a009c0090025 0x74008402f82de)) (q (w 0xd60af86948023 0x9201ec01302f1 0x9600981b902de 0x11e00981b7176d) (w 0x264a024c00911c9 0x4c09c40518012 0x262202ec99300af 0x17e00988db007e)))) (q (q (q (w 0x4ec10781eb0029 0x57c0b4806f0026 0x186009816f0372 0x2362033c019029d) (w 0x26f2034c02b040a 0x1a601580690012 0x682039c01302e5 0x4c0d1407b8026)) (q (w 0x20e00981a48103 0x45a044c01301f9 0x4c0b2408d8026 0x24600981ae811f) (w 0x722049c013038d 0x4c0e7409b8026 0x28600981e0813b 0x7b2051c0130461))) (q (q (w 0x4c0f740a78026 0x2ae00981f48153 0x12a058c0130339 0x4c09e404b8026) (w 0x2f600982028167 0x83205fc0130309 0x4c10940d18026 0x356009821681a7)) (q (w 0x882070c0130435 0x4c11240e38026 0x3ae009822681cf 0x1d2065c0130195) (w 0x4c01840758026 0xde00980368063 0x4ea077c0130219 0x4c10c40f18026))))))) (q (q (q (q (q (q (w 0x21e009808681eb 0x6e2057c013015d 0x4c01f40f98026 0x3ee009815c807f) (w 0x75207ec0130359 0x4c09240ff8026 0x426009810a820b 0x3ca07bc01301ed)) (q (w 0x4c0ed40f38026 0x40600981008217 0xa62009c0130085 0xb6c047808901d6) (w 0x10f40fb81a9008e 0x1d403480190296 0x10e06780488033 0x1d4015801905e2))) (q (q (w 0xfc00484188033 0x1d6400c40498aae 0x22410280448113 0x64015803f0092) (w 0x2392021c0430033 0x451180011982 0x1a400c804311b6 0xbc057800e8003)) (q (w 0x660b780f9004a 0x33c00c800913c9 0x19ac01e81128033 0x1bd40b380650532) (w 0x27642ed8037045a 0x29c155402581f2 0x279402381f7087a 0xbe3ac80cf0012)))) (q (q (q (w 0xbc01ec02b023d 0x14c01d83ac8087 0xbc02187590056 0x2ec170821e805f) (w 0x10e0af803b806a 0x940af86010075 0x3e40b780091326 0x173a012c0cf005e)) (q (w 0x5a01dcc53010e 0xe40f1816b00b2 0x1fec3c9824f1206 0x247c11981290ebe) (w 0x18f42a780b513b2 0x26f41bf8163004e 0x2400080cf0056 0x3d448f4017804a))) (q (q (w 0xac59d8044804b 0x163c0f18b0c804f 0x10a024c91f00b2 0x5202cc0f902de) (w 0x20c01182df009e 0x354063808b0036 0x1e9c18580ef0d6e 0x18f4078842f18a6)) (q (w 0x151402d80248047 0x2cec4e389bd09da 0xdfc119802b007a 0x5c300802700b2) (w 0x112012c001005e 0x122013c98d0806 0x3d40b4804d0072 0xac07c815f00c2))))) (q (q (q (q (w 0x151427686cf02c6 0x41c4614049938e 0x1e3445582c50eaa 0x16e46a38d111096) (w 0x13e1bf812f080e 0x1342c280e90305 0x6c01185cf0076 0xdfc027891f079e)) (q (w 0x151401b818f0092 0x271c4ec812f09da 0x1c44019863d1676 0x9c03b80530d9e) (w 0x6e01e802b045e 0x1d54461867b0261 0x212c3c688ab058a 0x101c2dc8d471a22))) (q (q (w 0x6a011c12f06fe 0x40178017004a 0x1bc42a881e68003 0x33c004897e802f) (w 0x49c5ad401b8002 0x6000802b0036 0x276200dcb3b13c9 0x19c1d6402594a2)) (q (w 0xe4284402780a6 0x9c3678163009a 0xce4e384ed0a8a 0x2a435881ff0189) (w 0xac4df816f1802 0x408280f90122 0x640048026806f 0x663ac802b006e)))) (q (q (q (w 0x57c05181ff043d 0x4c00b8050804f 0x6400081050df2 0x2cec01380448027) (w 0x41407c802b02de 0x4e00980190002 0x3fc1da82530095 0x2fc1a980f70aa6)) (q (w 0x437c85210122 0xc4724017808e 0x4c00080cb11be 0x264c00b8ba28007) (w 0xb200bc02f007e 0x5c46988e50eae 0x4fa00bc14b005e 0x664c689930c4e))) (q (q (w 0xac2908003007e 0xbc00980010196 0x2f12001c01700d2 0x56c11d8a0f05aa) (w 0x39c37c80b106ce 0x2440048993138e 0xbc00980010196 0x4ac3d68032802f)) (q (w 0x11400489bd123e 0xac00b852100e2 0xc01780130002 0x32c01580188007) (w 0x148401780130002 0x3d40014013802e 0x60008c5f0026 0xe06980a10029)))))) (q (q (q (q (q (w 0x472009c0fd0101 0x4a00bc06f0412 0x4e0718015011a 0x6603782110239) (w 0x6400b8103091d 0x57c003806f08ea 0x262003c0010042 0x1c34b80fd015a)) (q (w 0x8403e81410d2a 0x1d6403a401782be 0x1b423880148033 0x3504123809d01c2) (w 0xd92013c56100fe 0x2652015c1ff082e 0xc44f2402d803a 0x2459d89d0805f))) (q (q (w 0x7c00a40318002 0x27c08480fb0016 0x1aa00fc55304d2 0x51c05e8181170e) (w 0x9a411a40338aa6 0xde2a9809b14de 0x2a4007873b046d 0x7c05481fb0396)) (q (w 0x322007c55314a2 0x3343ac80750aae 0xd200fc00901b2 0x1ec06140358042) (w 0xfc2ab89928077 0x17c00480cd007b 0x8543b2401f803e 0x14040a982f901a2)))) (q (q (q (w 0x40407980b3002a 0x5600080910df2 0x57c078818d0f81 0x6c52880b6808f) (w 0x12600480d90012 0x16bc4ec80b90109 0x336c259846508e6 0x230c06d867919c2)) (q (w 0x5c01d86970cf6 0x1c940af8021006a 0x27741a680a50dce 0x93c481858f0a9e) (w 0x247c203800d137a 0xf9201ac001016a 0x18c33d88c30492 0x1fec43987930c3e))) (q (q (w 0x93c01c81c10ff2 0x4a40b1800d137a 0x3b2025c0b5123e 0xd402580250c6a) (w 0xe448f8129080e 0x1d644c9824f016a 0x58c006854f137a 0xc400f80490002)) (q (w 0x172025ca510012 0x244bf804f8eb2 0x12e528804b0092 0x21202cc009049d) (w 0x130c2d7849503b2 0x163c46185c90966 0x5c06d86790072 0x342a78697137a))))) (q (q (q (q (w 0x26ac4ee872502c6 0x57c481891f03c6 0x18840af803b0002 0x1d644c984070252) (w 0x3b200bc91f12fe 0x1894012800d0a9e 0x13c0008621002e 0x5c07a8418802f)) (q (w 0x124004801f00b2 0x18845fe804b0062 0x67a00bc14b0096 0x1c40238075006e) (w 0xe0808002803f 0xe541bd801b12fe 0x265400181b2804b 0x7c0b180251326))) (q (q (w 0x1443ac8071008e 0x2392001c071008e 0x1c4004800f801e 0xf4472401f8032) (w 0x7e00f8009004b 0x3414b80390069 0x4a44c9807713ca 0x58c038897f06f6)) (q (w 0x8a2001c91f0006 0x219407e80730052 0x2a40fd81ff0156 0x1be4048801b002a) (w 0x42c0388419002b 0x2400180298df2 0x5c0388031003e 0x25fc3ac80148007)))) (q (q (q (w 0x24472899306f6 0x1c4001803301ea 0x362001c177002e 0xe00186fb14a2) (w 0x1c400780190049 0x10ac04980d6801f 0x10c14982e5034e 0x128c2398a950a66)) (q (w 0x36c33c8ce119b6 0x1e434b808f0a02 0x1a54006854f000e 0x4038815f0076) (w 0x25fc1bd899300ee 0x1c4014824f0c42 0x153c0998078800f 0x564015804101be))) (q (q (w 0xdec4bf86f90202 0x1c2e080f51326 0x5c0388009001e 0xe0a58a510006) (w 0x9a003c01d0031 0x264c290801900aa 0x264c19d88e5007e 0xc00488e5007e)) (q (w 0x44017802c801b 0x7400d400f8a42 0xc00487590023 0x19e40a18b7a802b) (w 0x4010869701b6 0xd3400bc03b0003 0x57c00887250a42 0x3d448f8277137a)))))))) (q (q (q (q (w 0x4a008c0471206 0x3d40ca800100f6 0x15c4bf400182be 0x2400a89930022) (w 0x264a006c003001a 0xc472803f000e 0x2419e40078012 0x18c04b40118006)) (q (w 0x1e1c3ed877d01ca 0x7440e984690312 0x21cc3c987a917d2 0xd6c3fc87fb0cfe) (w 0x175c11981c10ad6 0x2c2c289d9099e 0x3040fc86210c6a 0x148401880dd026a))) (q (q (w 0x4bc4d589dd0dca 0x16e403b89e50e22 0x78c4bf84070006 0x444c98bb31206) (w 0x15640038009001a 0x2762005c009123e 0x8c02d82330c6a 0x2c4de84ed0a8a)) (q (w 0x3400186e5123e 0x2794388897f000e 0x24008899300ee 0x24008899301ea) (w 0xc02b834e800f 0x1e59d80070012 0x2e07a815f002d 0x364c9803f11c9)))) (q (q (q (w 0x460068757001d 0x1c94004800b1325 0x540388521001e 0x49a005c003000e) (w 0xe404a40138706 0x4c4de891f0a8a 0x3d4366804d02aa 0x140228053008e)) (q (w 0xc400881630016 0x1c400186e50a42 0x264a005c015000e 0x3c39280090002) (w 0x1c03880030a42 0x32000c00b002a 0x1484022803f02c2 0xe42c78cb08017))) (q (w 0x244de891f0a8a 0x3d4366804d0016 0x114029803f008e 0x14840188001000a) (w 0x1c03880030dca 0xb3b002a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h36 h63 h64 h80 h81 h92 h100 h112 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,(R u63 Z1566 63),Z2594⟩,⟨⟨Z188,Z3825,Z188,Z188⟩,(R Z1040 u92 92),(R u100 Z1848 100),(R Z2829 u56 56)⟩,⟨⟨Z491,Z3956,Z491,Z491⟩,(R u120 Z1217 120),(R u121 Z2106 121),(R u64 Z3071 64)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4063,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1403,(R u101 Z2322 101),Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,(R u64 Z1621 64),Z2647⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,(R u21 Z1080 21),(R u101 Z1890 101),(R u57 Z2922 57)⟩,⟨⟨Z511,Z3979,Z511,Z511⟩,(R u57 Z1248 57),Z2170,(R u121 Z3150 121)⟩,⟨⟨Z663,Z4088,Z663,Z663⟩,(R u21 Z1461 21),(R u112 Z2369 112),Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u101 (R u65 Z1698 65) 101),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z408 1),Z3913,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z542,Z4020,Z542,Z542⟩,Z1331,Z2223,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1511,(R u112 Z2415 112),Z3500⟩⟩,⟨⟨⟨Z155,Z3775,Z155,Z155⟩,Z995,Z1758,Z2753⟩,⟨⟨Z466,Z3934,Z466,Z466⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z3003 57)⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1386,(R u100 Z2264 100),Z3319⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1539,Z2545,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R u63 Z1573 63),Z2615⟩,⟨⟨Z284,Z3841,Z284,Z284⟩,(R u21 Z1057 21),(R u100 Z1859 100),(R Z2858 u127 127)⟩,⟨⟨Z497,Z3963,Z497,Z497⟩,Z1222,Z2135,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z621,Z4069,Z621,Z621⟩,Z1407,Z2336,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),(R (R Z1653 u80 80) u92 92),Z2662⟩,⟨⟨(R Z348 u69 69),Z3883,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1084 21),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z518,Z3987,Z518,Z518⟩,(R u121 Z1268 121),Z2192,(R u64 Z3161 64)⟩,⟨⟨(R Z669 u69 69),Z4094,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),Z2374,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,Z1729,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z437 65),Z3919,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),(R u101 Z1940 101),(R u57 Z2949 57)⟩,⟨⟨Z546,Z4026,Z546,Z546⟩,(R Z1339 u122 122),Z2239,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z720 u80 80),Z4131,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1518,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3508⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3782,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1012,Z1785,(R u120 Z2790 120)⟩,⟨⟨Z472,Z3940,Z472,Z472⟩,Z1180,(R (R (R Z2032 u36 36) u48 48) u56 56),(R u57 Z3013 57)⟩,⟨⟨Z585,Z4047,Z585,Z585⟩,(R Z1390 u92 92),(R u100 Z2269 100),Z3325⟩,⟨Z782,Z1543,Z2560,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,Z1585,Z2627⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,(R u85 Z1064 85),(R u100 Z1868 100),(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨Z502,Z3967,Z502,Z502⟩,(R u120 Z1226 120),Z2142,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z644 u5 5),Z4074,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1411,(R Z2353 u48 48),Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2677⟩,⟨⟨Z375,Z3900,Z375,Z375⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z525,Z4001,Z525,Z525⟩,Z1288,Z2196,(R u64 Z3174 64)⟩,⟨⟨Z681,Z4100,Z681,Z681⟩,(R u85 Z1488 85),(R u63 Z2394 63),Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z983 u81 81),(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3924,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u57 Z2953 57)⟩,⟨⟨Z551,Z4031,Z551,Z551⟩,Z1362,(R u112 Z2255 112),(R u63 Z3227 63)⟩,⟨⟨Z747,Z4145,Z747,Z747⟩,Z1527,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3515⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,Z1016,(R u100 Z1798 100),(R u120 Z2794 120)⟩,⟨⟨Z476,Z3945,Z476,Z476⟩,Z1190,(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨⟨Z589,Z4052,Z589,Z589⟩,Z1395,(R u37 Z2287 37),Z3337⟩,⟨Z794,Z1547,Z2565,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R Z1603 u127 127),Z2642⟩,⟨⟨(R Z326 u5 5),Z3866,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1879 37),(R u57 Z2914 57)⟩,⟨⟨Z506,Z3973,Z506,Z506⟩,Z1235,(R Z2166 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z654,Z4082,Z654,Z654⟩,Z1447,Z2365,Z3446⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,Z957,(R u37 (R u1 Z1672 1) 37),(R u100 Z2683 100)⟩,⟨⟨(R Z402 u104 104),Z3905,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z532,Z4013,Z532,Z532⟩,Z1311,Z2218,Z3194⟩,⟨⟨Z693,Z4118,Z693,Z693⟩,Z1500,(R u63 Z2401 63),Z3491⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z989,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,(R u85 Z1158 85),(R u37 Z1972 37),Z2999⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,Z1366,(R u112 (R u100 Z2260 100) 112),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z772 u80 80),Z4151,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1533,Z2511,Z3522⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3794,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1036 u92 92),Z1808,Z2804⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4058,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1399,(R u101 Z2307 101),Z3353⟩,⟨(R u21 (R u1 Z842 1) 21),Z1559,(R Z2589 u122 122),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,Z896,(R u63 Z1569 63),Z2604⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,(R Z1041 u92 92),(R u100 Z1852 100),(R u120 Z2838 120)⟩,⟨⟨Z492,Z3958,Z492,Z492⟩,(R u120 Z1218 120),(R u121 Z2109 121),Z3076⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4065,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1404,Z2325,Z3393⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,(R u64 Z1626 64),Z2649⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,(R u57 Z1251 57),Z2179,(R Z3155 u127 127)⟩,⟨⟨(R Z665 u69 69),Z4089,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1464 21),(R u112 Z2370 112),Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u101 (R u65 Z1703 65) 101),Z2688⟩,⟨⟨(R u1 Z414 1),Z3915,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z543,Z4021,Z543,Z543⟩,(R (R Z1336 u92 92) u122 122),Z2226,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,Z1512,(R u112 Z2417 112),Z3501⟩⟩,⟨⟨⟨Z158,Z3776,Z158,Z158⟩,Z999,Z1763,Z2770⟩,⟨⟨Z469,Z3935,Z469,Z469⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1387,(R u112 (R u100 Z2266 100) 112),Z3321⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,Z1540,Z2547,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,Z1580,Z2616⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1865 100) u104 104),(R u120 Z2892 120)⟩,⟨⟨Z499,Z3964,Z499,Z499⟩,(R u120 Z1223 120),Z2138,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1408,Z2346,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R (R Z1654 u92 92) u128 128),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R Z349 u69 69),Z3885,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨Z519,Z3990,Z519,Z519⟩,(R u121 Z1271 121),Z2193,(R u64 Z3162 64)⟩,⟨⟨(R Z670 u69 69),Z4097,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),Z2375,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,Z979,Z1732,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z441 65),Z3920,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R u57 Z2950 57)⟩,⟨⟨Z547,Z4027,Z547,Z547⟩,(R (R Z1340 u92 92) u122 122),(R u112 Z2250 112),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z723 u80 80),Z4141,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1519,(R u112 (R (R Z2483 u80 80) u104 104) 112),Z3509⟩⟩,⟨⟨⟨Z175,Z3783,Z175,Z175⟩,Z1013,(R Z1788 u36 36),(R u120 Z2791 120)⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,Z1182,Z2064,(R u57 Z3014 57)⟩,⟨⟨Z586,Z4048,Z586,Z586⟩,(R Z1391 u92 92),Z2276,Z3327⟩,⟨Z783,Z1544,Z2562,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3619,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z920,Z1587,Z2637⟩,⟨⟨Z308,Z3862,Z308,Z308⟩,(R u85 Z1066 85),(R (R u100 Z1869 100) u104 104),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨Z503,Z3968,Z503,Z503⟩,(R u120 Z1227 120),Z2144,(R u57 Z3111 57)⟩,⟨⟨Z645,Z4076,Z645,Z645⟩,Z1412,(R u112 Z2356 112),Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2678 120)⟩,⟨⟨Z376,Z3901,Z376,Z376⟩,(R u85 Z1104 85),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1305,Z2214,Z3178⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,(R u85 Z1490 85),Z2395,Z3475⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z984 u81 81),(R u100 Z1750 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z449 65),Z3925,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1154,(R u37 Z1969 37),(R u57 Z2954 57)⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,Z1363,(R u112 Z2256 112),(R u63 Z3231 63)⟩,⟨⟨Z749,Z4146,Z749,Z749⟩,Z1529,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3517⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3789,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1027,(R u100 Z1799 100),(R u120 Z2795 120)⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,Z1193,(R u57 Z2076 57),(R u121 Z3029 121)⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1396,(R u37 Z2296 37),Z3339⟩,⟨(R Z800 u48 48),Z1551,Z2567,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R Z1605 u127 127),Z2643⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,Z1076,(R u37 Z1885 37),(R u57 Z2917 57)⟩,⟨⟨Z507,Z3974,Z507,Z507⟩,(R u57 Z1239 57),(R Z2167 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z656,Z4083,Z656,Z656⟩,(R u21 Z1449 21),(R u112 Z2366 112),Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3907,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨Z533,Z4017,Z533,Z533⟩,Z1312,Z2219,Z3204⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1501,(R u112 Z2409 112),Z3495⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,Z991,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R u85 Z1159 85),(R u37 Z1974 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,Z1367,(R u112 Z2261 112),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z773 u80 80),Z4152,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1536,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3810,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1037 u92 92),Z1809,Z2806⟩,⟨⟨Z486,Z3951,Z486,Z486⟩,Z1213,(R u121 Z2096 121),Z3052⟩,⟨⟨(R Z613 u80 80),Z4059,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1400,(R u101 Z2311 101),Z3359⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1560 63),(R Z2591 u122 122),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R u63 Z1571 63),Z2606⟩,⟨⟨Z261,Z3833,Z261,Z261⟩,(R u21 Z1044 21),(R u100 Z1853 100),(R u120 Z2839 120)⟩,⟨⟨Z495,Z3959,Z495,Z495⟩,Z1219,Z2112,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1405,Z2329,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z930 u81 81),Z1627,Z2651⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,(R u21 Z1082 21),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z515,Z3983,Z515,Z515⟩,Z1256,Z2188,Z3158⟩,⟨⟨(R Z666 u69 69),Z4090,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1467 21),(R u112 Z2371 112),Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u101 (R u65 Z1704 65) 101),(R u100 Z2689 100)⟩,⟨⟨Z429,Z3916,Z429,Z429⟩,Z1129,(R u101 Z1938 101),(R u57 Z2947 57)⟩,⟨⟨Z544,Z4023,Z544,Z544⟩,(R (R Z1337 u92 92) u122 122),Z2227,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z707,Z4128,Z707,Z707⟩,Z1514,(R Z2434 u127 127),Z3505⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3778,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1005,Z1765,Z2771⟩,⟨⟨Z470,Z3937,Z470,Z470⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z566,Z4044,Z566,Z566⟩,(R Z1388 u92 92),(R u112 (R u100 Z2267 100) 112),Z3322⟩,⟨⟨Z779,Z4165,Z779,Z779⟩,Z1541,Z2551,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1582,Z2618⟩,⟨⟨(R Z298 u69 69),Z3858,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R (R u100 Z1866 100) u104 104),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨Z500,Z3965,Z500,Z500⟩,(R u120 Z1224 120),Z2140,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4072,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1409,Z2347,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2674 120)⟩,⟨⟨(R Z352 u69 69),Z3886,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1086 21),(R u101 Z1898 101),(R u57 Z2929 57)⟩,⟨⟨Z521,Z3995,Z521,Z521⟩,(R u121 Z1274 121),Z2194,Z3166⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,(R u85 Z1482 85),Z2380,Z3469⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,(R Z1734 u36 36),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z443 65),Z3922,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1140 21),(R Z1957 u104 104),(R u57 Z2951 57)⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,Z1341,(R u100 Z2251 100),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,Z1520,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3510⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3784,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1014,(R u100 Z1796 100),(R u120 Z2792 120)⟩,⟨⟨Z474,Z3943,Z474,Z474⟩,Z1187,(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z587,Z4050,Z587,Z587⟩,(R Z1392 u92 92),(R u37 Z2278 37),Z3328⟩,⟨Z788,Z1545,Z2563,Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,Z921,Z1591,Z2639⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,(R u85 Z1068 85),(R (R u100 Z1870 100) u104 104),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,(R u120 Z1228 120),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4077,Z647,Z647⟩,Z1413,(R u112 Z2358 112),Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,Z946,Z1659,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z377,Z3902,Z377,Z377⟩,(R u85 Z1105 85),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z530,Z4006,Z530,Z530⟩,Z1309,Z2215,Z3183⟩,⟨⟨Z687,Z4116,Z687,Z687⟩,(R u85 Z1493 85),(R u63 Z2399 63),Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z985 u81 81),(R u100 Z1751 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3926,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u57 Z2955 57)⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,Z1364,(R u100 Z2258 100),(R u63 Z3237 63)⟩,⟨⟨Z763,Z4148,Z763,Z763⟩,Z1530,Z2488,Z3519⟩⟩,⟨⟨⟨Z181,Z3792,Z181,Z181⟩,Z1028,(R u100 Z1800 100),Z2796⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,Z1194,(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨⟨Z591,Z4055,Z591,Z591⟩,Z1397,Z2299,Z3341⟩,⟨(R Z802 u48 48),Z1553,Z2586,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,Z925,Z1606,Z2644⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2918 57)⟩,⟨⟨Z508,Z3976,Z508,Z508⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z657,Z4084,Z657,Z657⟩,(R u21 Z1456 21),(R u112 Z2367 112),Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3908,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z539,Z4018,Z539,Z539⟩,Z1313,Z2220,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,Z1506,(R u112 Z2412 112),Z3496⟩⟩,⟨⟨⟨Z152,Z3773,Z152,Z152⟩,Z992,Z1755,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z463,Z3932,Z463,Z463⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u57 Z3001 57)⟩,⟨⟨Z559,Z4039,Z559,Z559⟩,Z1384,(R u112 Z2262 112),Z3317⟩,⟨⟨(R Z774 u80 80),Z4156,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1537,(R Z2537 u81 81),Z3525⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3817,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1038,Z1811,(R u63 Z2823 63)⟩,⟨⟨Z488,Z3953,Z488,Z488⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u64 Z3069 64)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4060,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1401,(R u101 Z2317 101),Z3384⟩,⟨(R u21 (R u1 Z849 1) 21),(R u63 Z1562 63),(R Z2592 u122 122),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,Z898,(R u63 Z1572 63),Z2613⟩,⟨⟨Z262,Z3835,Z262,Z262⟩,(R u21 Z1050 21),(R u100 Z1858 100),(R u120 Z2842 120)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R u120 Z1221 120),Z2117,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z619,Z4068,Z619,Z619⟩,Z1406,Z2335,Z3408⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z932 u81 81),Z1634,Z2656⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨Z516,Z3985,Z516,Z516⟩,(R u121 Z1265 121),Z2191,(R u64 Z3160 64)⟩,⟨⟨(R Z668 u69 69),Z4092,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1470,Z2372,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,Z971,Z1712,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z434 65),Z3918,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R u57 Z2948 57)⟩,⟨⟨Z545,Z4024,Z545,Z545⟩,(R (R Z1338 u92 92) u122 122),Z2233,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨(R Z718 u80 80),Z4130,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1517,(R u112 Z2462 112),Z3506⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3780,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1011,Z1782,(R Z2777 u56 56)⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,(R u85 Z1171 85),(R Z2009 u104 104),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z567,Z4045,Z567,Z567⟩,(R Z1389 u92 92),(R u112 Z2268 112),Z3323⟩,⟨Z780,Z1542,Z2557,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,Z1584,Z2619⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,(R u85 Z1062 85),(R (R u100 Z1867 100) u104 104),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z501,Z3966,Z501,Z501⟩,Z1225,Z2141,Z3105⟩,⟨⟨(R Z642 u5 5),Z4073,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1410,Z2348,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R (R Z1656 u80 80) u128 128),(R u100 Z2676 100)⟩,⟨⟨Z374,Z3896,Z374,Z374⟩,Z1102,(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,(R u121 Z1277 121),Z2195,(R u64 Z3172 64)⟩,⟨⟨Z677,Z4099,Z677,Z677⟩,(R u85 Z1487 85),Z2382,Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,Z982,(R Z1735 u36 36),Z2700⟩,⟨⟨(R u65 Z446 65),Z3923,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1142 21),Z1958,(R u57 Z2952 57)⟩,⟨⟨Z550,Z4029,Z550,Z550⟩,Z1355,(R u112 (R u100 Z2254 100) 112),(R u63 Z3225 63)⟩,⟨⟨Z738,Z4143,Z738,Z738⟩,Z1524,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3512⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3786,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1015,(R u100 Z1797 100),(R u120 Z2793 120)⟩,⟨⟨Z475,Z3944,Z475,Z475⟩,Z1188,(R u57 Z2070 57),(R u121 Z3027 121)⟩,⟨⟨Z588,Z4051,Z588,Z588⟩,Z1393,(R u37 Z2284 37),Z3331⟩,⟨Z789,Z1546,Z2564,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,Z1596,Z2641⟩,⟨⟨(R Z323 u5 5),Z3864,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1073 85),(R u37 Z1873 37),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z505,Z3971,Z505,Z505⟩,Z1229,(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z648,Z4081,Z648,Z648⟩,Z1414,(R u112 Z2359 112),Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3903,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u85 Z1106 85),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,Z1310,Z2217,Z3192⟩,⟨⟨Z692,Z4117,Z692,Z692⟩,Z1496,Z2400,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z988 u81 81),(R u100 Z1752 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z455,Z3927,Z455,Z455⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R u57 Z2956 57)⟩,⟨⟨Z556,Z4035,Z556,Z556⟩,Z1365,Z2259,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z771 u80 80),Z4149,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1532,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3793,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1034,(R u100 Z1801 100),Z2797⟩,⟨⟨Z479,Z3948,Z479,Z479⟩,Z1199,(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨⟨Z593,Z4057,Z593,Z593⟩,Z1398,(R u101 Z2304 101),Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1557 63),(R Z2588 u122 122),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,Z1609,Z2645⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,(R u21 Z1078 21),(R u101 Z1889 101),(R u57 Z2921 57)⟩,⟨⟨Z510,Z3978,Z510,Z510⟩,(R u57 Z1245 57),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,(R u21 Z1458 21),(R u112 Z2368 112),Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3910,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨Z541,Z4019,Z541,Z541⟩,Z1314,Z2221,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z697,Z4122,Z697,Z697⟩,Z1507,(R u112 Z2413 112),Z3498⟩⟩,⟨⟨⟨Z153,Z3774,Z153,Z153⟩,Z993,Z1757,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z465,Z3933,Z465,Z465⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u57 Z3002 57)⟩,⟨⟨Z560,Z4040,Z560,Z560⟩,Z1385,(R u100 Z2263 100),Z3318⟩,⟨⟨(R Z775 u80 80),Z4157,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1538,Z2541,Z3534⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3823,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1039 u92 92),Z1817,(R u63 Z2824 63)⟩,⟨⟨Z489,Z3955,Z489,Z489⟩,Z1216,(R u121 Z2102 121),(R u64 Z3070 64)⟩,⟨⟨(R Z615 u92 92),Z4062,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1402,(R u101 Z2320 101),Z3385⟩,⟨Z883,(R u63 Z1563 63),(R Z2593 u122 122),Z3589⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
