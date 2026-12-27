import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2710599 : Store4 := (node (node (node (node (node (lf 155653) (lf 1548349) (lf 140202699612375) (lf 3375445)) (node (lf 945853788618653843) (lf 12027736546106338197510) (lf 128108608659625) (lf 131951059927056)) (node (lf 6509830161) (lf 62128917192721) (lf 13577312604388730732592) (lf 17047027838)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 1153060608667254972) (lf 15772418144))) (node (node (lf 11074117765) (lf 1564735) (lf 12986944727638820388896) (lf 3424613)) (node (lf 99516339626117) (lf 1044949476048404616) (lf 1941613) (lf 139648446742556)) (node (lf 1466531) (lf 16174948497) (lf 1007699) (lf 14228570196)) (node (lf 7449600047) (lf 68725718491165) (lf 141304359002337) (lf 16912449643))) (node (node (lf 1122439) (lf 4228358177) (lf 1876069) (lf 3375481)) (node (lf 87421711769747) (lf 5436448837) (lf 8855504637150434525356) (lf 1376291)) (node (lf 1368103) (lf 102762974726248130400632852) (lf 7852564565) (lf 15301640259)) (node (lf 132503030849705) (lf 139103053717661) (lf 3178773) (lf 132503030849705))) (node (node (lf 87420906365063) (lf 1613893) (lf 108203214755541699262988326) (lf 3359103)) (node (lf 122608365609119) (lf 5436465223) (lf 140203907735759) (lf 1925283)) (node (lf 1044931881915957412) (lf 14899929298) (lf 16980598971) (lf 126458065109076)) (node (lf 99517749035156) (lf 69825498701855) (lf 3375425) (lf 99517749035156)))) (node (node (node (lf 1597573) (lf 4094009373) (lf 122609976598687) (lf 3408215)) (node (lf 1243008891726479364) (lf 15503909063) (lf 16175145189) (lf 12080873500)) (node (lf 15100813471) (lf 14027448465) (lf 9445818464107210014928) (lf 14228553812)) (node (lf 7315365933) (lf 53332555816989) (lf 14093884496544902529086) (lf 15301697636))) (node (node (lf 1105927) (lf 8523341855) (lf 141302345474257) (lf 3424615)) (node (lf 47830836371475) (lf 12175328519692063703106) (lf 68727060930637) (lf 12215107614)) (node (lf 1315075282931302404) (lf 6107603027) (lf 2056419) (lf 15436529766)) (node (lf 16040468655) (lf 123709890977949) (lf 141304291786976) (lf 138554572243056))) (node (node (lf 11342520453) (lf 499761) (lf 107598678058756990325784612) (lf 3473785)) (node (lf 837756402579759250) (lf 7315497029) (lf 69826572574823) (lf 1490979)) (node (lf 127005338443943) (lf 120960574963908) (lf 8523800679) (lf 1925187)) (node (lf 132503030800529) (lf 9298167940976811344028) (lf 3522845) (lf 132503030800529))) (node (node (lf 927837191354310790) (lf 14295867589) (lf 1071984270166999238) (lf 3473791)) (node (lf 999903581619609742) (lf 7449731143) (lf 140203773452463) (lf 1474728)) (node (lf 1044931881915941000) (lf 53332287348821) (lf 2072701) (lf 138552693194836)) (node (lf 12752183474) (lf 52232641437727) (lf 3547567) (lf 12752183474)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 9371950412022486253726) (lf 3318163)) (node (lf 99516339626131) (lf 8486466157489704943750) (lf 893035) (lf 116558702215196)) (node (lf 15100813457) (lf 15101206733) (lf 9445818464106941382832) (lf 15436513382)) (node (lf 12684992677) (lf 53332555767885) (lf 141304358887647) (lf 139653278580836))) (node (node (lf 11208302727) (lf 140200551866527) (lf 1153045214564942032) (lf 3211631)) (node (lf 10738630792) (lf 1925325) (lf 139104396091621) (lf 123155906297886)) (node (lf 99517145063557) (lf 14698602707) (lf 1859763) (lf 16912924796)) (node (lf 12819226767) (lf 123709890928845) (lf 3195139) (lf 12819226767))) (node (node (lf 1187977) (lf 565315) (lf 1062977070778040484) (lf 3219847)) (node (lf 103914654638229) (lf 15906513101) (lf 69826572574767) (lf 1597603)) (node (lf 127005875364007) (lf 1761367) (lf 2056315) (lf 16107724912)) (node (lf 12550840499) (lf 1826911) (lf 3309863) (lf 12550840499))) (node (node (lf 7674638247921714299016) (lf 14295801989) (lf 1071983720075411622) (lf 10939924496)) (node (lf 2214846493) (lf 16040730831) (lf 9372022478413690945710) (lf 14228455508)) (node (lf 1925293) (lf 1794139) (lf 14020088513050138345532) (lf 126458199326806)) (node (lf 4228358203) (lf 140202833862875) (lf 3162443) (lf 4228358203)))) (node (node (node (lf 10000343173) (lf 139100905971869) (lf 12986944728738600517712) (lf 3473761)) (node (lf 14295474325) (lf 14027382921) (lf 1941739) (lf 126454307012636)) (node (lf 319523) (lf 123709085556881) (lf 1007735) (lf 16912908412)) (node (lf 15906218125) (lf 68725987057693) (lf 1153061709118423230) (lf 138553901154406))) (node (node (lf 891803995215036551) (lf 140200551768223) (lf 1153045214430625952) (lf 3457393)) (node (lf 10738630792) (lf 1794243) (lf 139104396091565) (lf 15771877406)) (node (lf 125906229436549) (lf 48933972254741) (lf 958565) (lf 14362001475)) (node (lf 62125695688721) (lf 123709890863261) (lf 3350935) (lf 62125695688721))) (node (node (lf 42333143965709) (lf 1614019) (lf 61029942616135) (lf 3441021)) (node (lf 1302559) (lf 15906611405) (lf 110620845065368920025317422) (lf 15302156388)) (node (lf 8486322024707295297670) (lf 103367511432038939215151126) (lf 8523833435) (lf 17047249022)) (node (lf 12550824083) (lf 53332690001999) (lf 3309867) (lf 12550824083))) (node (node (lf 3422740499) (lf 1630279) (lf 7584161895) (lf 13087408144)) (node (lf 6509830175) (lf 16040714383) (lf 62129856716849) (lf 1376363)) (node (lf 1532067) (lf 16846135515) (lf 1153060609606910172) (lf 138552827412566)) (node (lf 12685107355) (lf 123710025162911) (lf 3293515) (lf 12685107355))))) (node (node (node (node (lf 155655) (lf 4094124061) (lf 122610245099679) (lf 3391829)) (node (lf 1220629) (lf 14430101703) (lf 16175145191) (lf 86871887822876)) (node (lf 10805829789) (lf 12396716465226540220432) (lf 141303419347153) (lf 1491124)) (node (lf 7315267629) (lf 1810525) (lf 2089087) (lf 138553498501216))) (node (node (lf 11074183301) (lf 8523341883) (lf 123710025212065) (lf 3457381)) (node (lf 117110136348821) (lf 127556637982856) (lf 68727060930661) (lf 10940039198)) (node (lf 1859747) (lf 8855446076609906966672) (lf 1007667) (lf 14362787926)) (node (lf 11879702695) (lf 105181121531399715726917660) (lf 141304358904033) (lf 16913358972))) (node (node (lf 11342520455) (lf 516145) (lf 59930430971973) (lf 3408249)) (node (lf 102815008792731) (lf 6241787981) (lf 9298240007368015970476) (lf 1376419)) (node (lf 1324083581831888902) (lf 102762974708232082422267924) (lf 1040503) (lf 15302418532)) (node (lf 132503030849681) (lf 139103053652125) (lf 3211543) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3383707)) (node (lf 122608365592719) (lf 6376005711) (lf 140203907735727) (lf 16107462768)) (node (lf 8560081976655523119240) (lf 14430126278) (lf 17114816731) (lf 14227955796)) (node (lf 846776247694688404) (lf 69825364451415) (lf 3408193) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 8389107757) (lf 140202699579551) (lf 3424599)) (node (lf 10537312403) (lf 14430036103) (lf 132506789388457) (lf 12215091228)) (node (lf 10805813393) (lf 132506252353743) (lf 9445818464107210014896) (lf 14362771542)) (node (lf 11879686309) (lf 68725718605909) (lf 14093884496544902398014) (lf 15772450916))) (node (node (lf 2617434119) (lf 69823216705567) (lf 123709890896033) (lf 3457383)) (node (lf 1252017190627065862) (lf 1695949) (lf 68726792429613) (lf 10603749406)) (node (lf 99517413531813) (lf 14430150867) (lf 2056403) (lf 1491051)) (node (lf 12819226791) (lf 139103053766869) (lf 141304157569248) (lf 139654889193596))) (node (node (lf 1122437) (lf 499745) (lf 130307766132901) (lf 3506553)) (node (lf 1286173) (lf 7315628109) (lf 62129856897103) (lf 1491107)) (node (lf 100616656707719) (lf 120960574963860) (lf 8523800663) (lf 1597547)) (node (lf 1080961229026328720) (lf 9298167940976811278492) (lf 3522847) (lf 1080961229026328720))) (node (node (lf 97317584773263) (lf 15369609413) (lf 1071984270166999206) (lf 3539327)) (node (lf 999903581552459918) (lf 7449862223) (lf 9372026984762366017742) (lf 1491112)) (node (lf 10994736881380318609442) (lf 5973401685) (lf 14020088513050675347548) (lf 139652204838996)) (node (lf 12282380454) (lf 69825364418591) (lf 3178821) (lf 12282380454)))) (node (node (node (lf 1597587) (lf 139100906021021) (lf 1843297) (lf 3375457)) (node (lf 117110136283283) (lf 14027382981) (lf 909419) (lf 117658213859356)) (node (lf 1008894837821505680) (lf 16174948557) (lf 9445818463007429755056) (lf 1474667)) (node (lf 11611185293) (lf 68725987057749) (lf 141304358756543) (lf 15435915366))) (node (node (lf 13355786375) (lf 105015642808479) (lf 1013431976714698912) (lf 3285391)) (node (lf 1310868) (lf 1695939) (lf 132507057823949) (lf 125354929586206)) (node (lf 125906229469349) (lf 14430134419) (lf 1728691) (lf 17047142526)) (node (lf 16040583343) (lf 139103322218709) (lf 3227907) (lf 16040583343))) (node (node (lf 11342585993) (lf 581699) (lf 1044961022799544484) (lf 3375485)) (node (lf 121506840682645) (lf 14832738501) (lf 69826438291535) (lf 14228414548)) (node (lf 127005875298439) (lf 48934106488855) (lf 8523849851) (lf 16912449603)) (node (lf 12148170899) (lf 53332690034775) (lf 3326247) (lf 12148170899))) (node (node (lf 7674638256168252850316) (lf 15369543813) (lf 1908841) (lf 11275468816)) (node (lf 53328528793629) (lf 14966972615) (lf 1974385) (lf 14362673238)) (node (lf 1433763) (lf 6376104027) (lf 14020088509751603462204) (lf 14362173526)) (node (lf 4228341811) (lf 123710025195679) (lf 3195211) (lf 4228341811)))) (node (node (node (lf 11074084997) (lf 139100905906333) (lf 106389051217826615441096736) (lf 3490145)) (node (lf 12147925125) (lf 14027366537) (lf 1958123) (lf 15771861020)) (node (lf 417827) (lf 132505178579089) (lf 974931) (lf 17047126142)) (node (lf 1433647) (lf 68725718556749) (lf 1153061708313116862) (lf 139653412798566))) (node (node (lf 9731907719) (lf 860289795624386718) (lf 6913040483) (lf 3482023)) (node (lf 32437673631771) (lf 1925339) (lf 132507057627309) (lf 131951999451166)) (node (lf 6641602578041397330052) (lf 51132995510293) (lf 958549) (lf 14362894422)) (node (lf 3288702993) (lf 139103322218653) (lf 3416479) (lf 3288702993))) (node (node (lf 112710479126669) (lf 1630403) (lf 61029808365639) (lf 3473789)) (node (lf 86441664234464075638292494) (lf 15906480269) (lf 140203907735783) (lf 15436374118)) (node (lf 97318121824421) (lf 103367511432038939215052822) (lf 8523833403) (lf 117661971955796)) (node (lf 103915996881045) (lf 69825498701911) (lf 3326251) (lf 103915996881045))) (node (node (lf 10403094675) (lf 56630687948871) (lf 7584161893) (lf 123154966773776)) (node (lf 2214830097) (lf 1712209) (lf 13577312605488510992464) (lf 1925288)) (node (lf 1925307) (lf 14832853147) (lf 1153060609606910140) (lf 125359358771296)) (node (lf 12819325083) (lf 140202833862863) (lf 3342667) (lf 12819325083))))) (node (node (node (node (lf 9518817198302440767492) (lf 8389107771) (lf 140202699612319) (lf 3490133)) (node (lf 46731190509587) (lf 15503843527) (lf 132506789404841) (lf 10940022812)) (node (lf 88521357631633) (lf 15101206735) (lf 132507057660081) (lf 1474627)) (node (lf 4094009381) (lf 53332555817045) (lf 69827243663423) (lf 139653010145376))) (node (node (lf 13221666949) (lf 4228243487) (lf 123710025113761) (lf 3359079)) (node (lf 117110136283269) (lf 127557309087880) (lf 62129722662989) (lf 11275583518)) (node (lf 1351717) (lf 1728595) (lf 811091) (lf 15033876576)) (node (lf 12819243183) (lf 123709890978005) (lf 141304224686305) (lf 17046683755))) (node (node (lf 9731907717) (lf 516129) (lf 107598678076773038304280644) (lf 3424633)) (node (lf 120407194837147) (lf 7315529805) (lf 9298226494919463764140) (lf 1474595)) (node (lf 100617059377319) (lf 102762974726248130400518164) (lf 974951) (lf 15435874371)) (node (lf 97318390276241) (lf 9298167940976811344076) (lf 3326231) (lf 97318390276241))) (node (node (lf 927837190414786694) (lf 55531042021381) (lf 108203214782563297027211302) (lf 3408255)) (node (lf 999887088878043278) (lf 7449747535) (lf 132507191861423) (lf 16912769148)) (node (lf 1044928033423917192) (lf 14899929286) (lf 17114816699) (lf 15772319828)) (node (lf 103366241058964) (lf 52232909938719) (lf 3473729) (lf 103366241058964)))) (node (node (node (lf 1335431) (lf 8389107741) (lf 8265145767599913156766) (lf 3277149)) (node (lf 12147925139) (lf 15503777927) (lf 15638241449) (lf 10469531676)) (node (lf 15100813469) (lf 123709085573265) (lf 8892402629997261095088) (lf 15033860192)) (node (lf 12685025453) (lf 51133398294557) (lf 14093884496544365527102) (lf 131956697071716))) (node (node (lf 4764917767) (lf 105015911309471) (lf 141302345474209) (lf 3178861)) (node (lf 10805747849) (lf 1679555) (lf 110016824881924623630434348) (lf 13087522846)) (node (lf 95119098552453) (lf 14698586323) (lf 2056371) (lf 1925302)) (node (lf 11745419407) (lf 121510733455517) (lf 3162371) (lf 11745419407))) (node (node (lf 11342520453) (lf 1441185969645944864) (lf 130307497435301) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 14027432133) (lf 62129856897071) (lf 1597475)) (node (lf 127005875314855) (lf 117112082825364) (lf 7986798679) (lf 1925315)) (node (lf 1378133375235407890) (lf 9298154428528259072156) (lf 3227941) (lf 1378133375235407890))) (node (node (lf 114910844690577) (lf 13758931077) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 1318945) (lf 14027448519) (lf 8855513644349823500462) (lf 1376323)) (node (lf 1433773) (lf 6510288983) (lf 14020088513050675347516) (lf 123159664394326)) (node (lf 12752183462) (lf 105785658228184424664121374) (lf 3227973) (lf 12752183462)))) (node (node (node (lf 873787397950718084) (lf 103915996946589) (lf 53332690051153) (lf 3408225)) (node (lf 10537312389) (lf 15637995717) (lf 876643) (lf 123155772080156)) (node (lf 1335331) (lf 14027432081) (lf 1007733) (lf 1925300)) (node (lf 15906218149) (lf 53332555767837) (lf 1153061709118554334) (lf 15772467302))) (node (node (lf 11208351879) (lf 140200551833775) (lf 1153045214564941984) (lf 3375473)) (node (lf 1212552) (lf 1794255) (lf 132507057823917) (lf 126454441230366)) (node (lf 125905424130181) (lf 14698569875) (lf 137454121795762) (lf 14227767363)) (node (lf 16040452239) (lf 123709890928797) (lf 3252619) (lf 16040452239))) (node (node (lf 1384585) (lf 680003) (lf 1062977070777794724) (lf 3391869)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 69826438291503) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 103367511432038939215151174) (lf 8389615707) (lf 16913031292)) (node (lf 12550856883) (lf 69825498701915) (lf 3162411) (lf 12550856883))) (node (node (lf 7674638256168252833928) (lf 125908377182341) (lf 62129454243941) (lf 12080775184)) (node (lf 2214846481) (lf 16040714439) (lf 62129856946281) (lf 15033761888)) (node (lf 1532079) (lf 14967087323) (lf 141304224522429) (lf 15772336214)) (node (lf 12819341499) (lf 123710025162959) (lf 3244363) (lf 12819341499)))) (node (node (node (lf 13221568645) (lf 851282596235411612) (lf 12986944728738600517664) (lf 3514795)) (node (lf 14295408773) (lf 127557309087940) (lf 1925347) (lf 131951865233436)) (node (lf 1351843) (lf 16175079633) (lf 974899) (lf 1491011)) (node (lf 3154436111) (lf 51132995575837) (lf 1148555359906676926) (lf 16107044971))) (node (node (lf 9731907719) (lf 1144019321196232862) (lf 15504023779) (lf 3391859)) (node (lf 50029859676187) (lf 1053962173398220994) (lf 139104127590605) (lf 138549069316126)) (node (lf 8412490009117514285188) (lf 102762974726248130400632900) (lf 8389566565) (lf 15033172035)) (node (lf 7583703085) (lf 139103053717709) (lf 3449251) (lf 7583703085))) (node (node (lf 112710479093893) (lf 1728707) (lf 108203214782563847118798918) (lf 3506557)) (node (lf 86441664369572614550798358) (lf 8707854109071898083468) (lf 132507192058063) (lf 1925155)) (node (lf 92919941079177) (lf 122609976631495) (lf 17114833147) (lf 123159530176596)) (node (lf 103366241173668) (lf 53332690001951) (lf 3309875) (lf 103366241173668))) (node (node (lf 12013707411) (lf 56630687883271) (lf 132506789404901) (lf 125353990062096)) (node (lf 53328528777233) (lf 62128917192783) (lf 13577312605488510992432) (lf 16107503728)) (node (lf 1053944579064430754) (lf 14967070931) (lf 1153060609606779068) (lf 126458870415456)) (node (lf 16845889723) (lf 123710025097375) (lf 3211601) (lf 16845889723))))) (node (node (node (node (lf 1106053) (lf 68723570860061) (lf 140202699579599) (lf 3359063)) (node (lf 46731190509573) (lf 13893165191) (lf 15638257833) (lf 11275567132)) (node (lf 10805829777) (lf 16174948559) (lf 141303419117745) (lf 1597620)) (node (lf 7315234853) (lf 68725987057755) (lf 14093884496544902529118) (lf 126459138850916))) (node (node (lf 13221798021) (lf 8523341871) (lf 141302345490593) (lf 3408231)) (node (lf 7822230220957683957892) (lf 127557309071496) (lf 62129722662957) (lf 12080889886)) (node (lf 55528357404677) (lf 5839167571) (lf 111830139851395718072385586) (lf 15302312036)) (node (lf 11879702671) (lf 139103322218715) (lf 141304291885296) (lf 17047576702))) (node (node (lf 92918464454789) (lf 4228259873) (lf 107598678076773038304280612) (lf 3449251)) (node (lf 120409073901723) (lf 6241755205) (lf 1957999) (lf 1474723)) (node (lf 96218610196615) (lf 121510330671253) (lf 974935) (lf 15436636262)) (node (lf 132503030833321) (lf 8265136760400524181660) (lf 3277083) (lf 132503030833321))) (node (node (lf 927837191354318991) (lf 11953940561512599404548) (lf 131407143297191) (lf 3441023)) (node (lf 999903581619609754) (lf 6375989319) (lf 140203773452495) (lf 17046986878)) (node (lf 1044931881915957384) (lf 122060220809414) (lf 16846119099) (lf 131955623329876)) (node (lf 104465887019174) (lf 69825364418639) (lf 3522881) (lf 104465887019174)))) (node (node (node (lf 1597575) (lf 103916399665309) (lf 9371954918371161129118) (lf 3211615)) (node (lf 14295408787) (lf 127008023044231) (lf 16175145129) (lf 13087506460)) (node (lf 123705863938193) (lf 132505178595473) (lf 9445818464107209818288) (lf 15302295652)) (node (lf 15906250925) (lf 68725718605853) (lf 14093884494345342271550) (lf 138553766936676))) (node (node (lf 4765048839) (lf 140200551866551) (lf 141302345375905) (lf 3309933)) (node (lf 10738630792) (lf 1794253) (lf 110016824868412175078228012) (lf 116558836432926)) (node (lf 125905692598437) (lf 14295916691) (lf 1859795) (lf 16107618416)) (node (lf 16040452263) (lf 139103053766813) (lf 3187075) (lf 16040452263))) (node (node (lf 11342585993) (lf 1597507) (lf 1062977070778040516) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 14832771277) (lf 69826572574799) (lf 1335363)) (node (lf 127004935774343) (lf 120960574849172) (lf 1693418338862825560) (lf 16107044931)) (node (lf 12282405043) (lf 9298167940976408625308) (lf 3227943) (lf 12282405043))) (node (node (lf 7674566190327676371080) (lf 15369674949) (lf 1071984270166769830) (lf 86871082516496)) (node (lf 18144022470673) (lf 14966989007) (lf 9372026984762365821102) (lf 1597608)) (node (lf 1532077) (lf 6510288981) (lf 14020088513050675216444) (lf 125358687682646)) (node (lf 104465887019174) (lf 123710025195735) (lf 3227975) (lf 104465887019174)))) (node (node (node (lf 4630683653) (lf 139100905971885) (lf 53332689952801) (lf 3440993)) (node (lf 12147990677) (lf 13356277897) (lf 1007723) (lf 125354795368476)) (node (lf 303139) (lf 132506252353741) (lf 958547) (lf 16107602032)) (node (lf 15906349229) (lf 68725987057741) (lf 1153061709118554302) (lf 131956831289446))) (node (node (lf 13356032135) (lf 140200551833759) (lf 1153045214564843680) (lf 3408241)) (node (lf 1310856) (lf 1925327) (lf 139104396091597) (lf 10604077086)) (node (lf 125906229502117) (lf 1744981) (lf 1024117) (lf 14228676692)) (node (lf 1450033) (lf 139103322218701) (lf 3326211) (lf 1450033))) (node (node (lf 24740957921293) (lf 811075) (lf 1892455) (lf 3416479)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 69826438094895) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 103366625961301253300994070) (lf 8389615675) (lf 17046683715)) (node (lf 12282388627) (lf 53332690034719) (lf 3244331) (lf 12282388627))) (node (node (lf 1543675923) (lf 8412670172895966150788) (lf 7047274597) (lf 12214992912)) (node (lf 53328528793617) (lf 16040845519) (lf 62129856946257) (lf 15436415078)) (node (lf 1925295) (lf 14832853203) (lf 139104127525053) (lf 131955757547606)) (node (lf 12685107379) (lf 140202833862871) (lf 3260747) (lf 12685107379)))) (node (node (node (lf 10000375941) (lf 1135011022429847708) (lf 12986944728738332016672) (lf 3391845)) (node (lf 14295670933) (lf 114362498449544) (lf 2056427) (lf 138548935098396)) (node (lf 1368227) (lf 15101206673) (lf 1007715) (lf 1597622)) (node (lf 7449468967) (lf 68725718556701) (lf 141304359002353) (lf 16108052592))) (node (node (lf 11342520455) (lf 516157) (lf 8634112179769926238370) (lf 3252619)) (node (lf 10404369013426366930962) (lf 1679437) (lf 139104127590573) (lf 139648580960286)) (node (lf 8412526040113556504708) (lf 102762089264516544363790356) (lf 8389566549) (lf 15033983072)) (node (lf 7583703057) (lf 121510330736797) (lf 3383707) (lf 7583703057))) (node (node (lf 17043571204103) (lf 1859779) (lf 108203214782563847118798886) (lf 3539325)) (node (lf 86441664369572614550765582) (lf 1695823) (lf 132507192058031) (lf 1335403)) (node (lf 792726454291169416) (lf 122060220809414) (lf 16980599003) (lf 125358553464916)) (node (lf 103366241173652) (lf 69825498701903) (lf 3350935) (lf 103366241173652))) (node (node (lf 14161191059) (lf 12027664488512300269574) (lf 15638257893) (lf 15771762704)) (node (lf 6509830173) (lf 62128917192781) (lf 13577312605488242360368) (lf 16912810108)) (node (lf 1417261) (lf 14967070875) (lf 1139548160517701820) (lf 15033262176)) (node (lf 9224227824150620029082) (lf 140202833862815) (lf 3293521) (lf 9224227824150620029082))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb639484790e5d 0x1d6e3ad836d0eb9 0x1d6c1b7836b0ed9 0x1d760e781e88eb7) (w 0xd623b6c5530b15 0x14842c547af864e 0x195c30f47b18a36 0xd5a3dac6370f67)) (q (w 0x181a1abc35b0a36 0x195c32a435b8cc6 0x15ac3dcc6150f6f 0x14c423547bb883a) (w 0x1efe26485888f7b 0xaf23e0c52b0b29 0xd2a1f9c3fd07e6 0x15e23e1c5790a56))) (q (q (w 0x198c33047c58aba 0x162c3e4c6530f8f 0x154c2a583eb0ade 0xfd414183648f97) (w 0x294138834c8f9b 0x1f3e3db8636814b 0x2da3e8c4fb0ad6 0x10ec22e47d38212)) (q (w 0x198433186408fab 0x1f6604f834a8faf 0x181c3edc6630c01 0x1f7e32b85e28fbb) (w 0x184a3f0c55d0af9 0x1f9633087e38cc6 0xdac1aa87dd0685 0x107a3f3c3270a76)))) (q (q (q (w 0x85c2be47e986da 0x7b23f5c5a10aba 0x8dc0f447ed846e 0x1fc632b86028fdf) (w 0x1f8c30347f38c2a 0x11b23fac3550fc7 0xa2423647f7829a 0x186e30e861a8ff3)) (q (w 0xd823fdc28906c5 0x11cc15247fd87f2 0xd143f9841a8fff 0xd2220dc53b06de) (w 0x15742bd480184d2 0x201614583649007 0x1e2c0be48078816 0x202608e812b0266))) (q (q (w 0x20123f3c5470fcd 0x16843f0480b87ee 0x203e23b877a901b 0x1bf637e831d0549) (w 0x2aa408c6630ca5 0x27c34845c38b86 0x9a41a748138d12 0x205e18e8438902b)) (q (w 0x20661c184a10afd 0x206e378809f0dd1 0x1c8240ec6630c69 0x2d240fc703013e) (w 0x27c3b54821813e 0x1ed4280476b8e36 0x1c5c04f87668f6b 0x176430885f89047))))) (q (q (q (q (w 0x7aa412c16b0552 0x74c0ef48278296 0x20ae14580149053 0xd12416c12b03c9) (w 0x176a19fc33f0a2e 0x5921a2c16b0b72 0x52c0f645db806e 0x20c60a58038905f)) (q (w 0xd82419c2190af9 0x40c05848358816 0x25c04c8708906f 0xf041a548139026) (w 0x20ee0e781de9073 0x20f615182cd0549 0x5f22e2c5b90b89 0x12dc2c0483f8316))) (q (q (w 0x75c00a48418786 0x211610c81de9087 0x5f2423c14503d9 0x18743024849845e) (w 0x187612d882a8c0b 0x15f2415c53306c5 0x40c358484b884e 0x47c0b2484d821a)) (q (w 0x191c322484f823a 0x214e3f8864290a3 0x2c242ac3ef1009 0xfe41b24857821a) (w 0x198e331862490b3 0x7aa42dc5590b15 0x157c1c0485d8a66 0x17662ec816a90bf)))) (q (q (q (w 0xffe08483ff086d 0x20762c4881d0cc1 0x2186243814f02cd 0x1422431c2f509e1) (w 0x62c0e5486585aa 0xa3442181ea90cf 0xb4c15e4843829a 0x10dc21c82f306ea)) (q (w 0x59411a886690d3 0x153a433c1ed02ce 0x71c0b4486b90a6 0x12e40e3851290db) (w 0x1a8c356801490df 0x4840f586ca8d5b 0x73c4224871823e 0x21ce3238658908b))) (q (q (w 0x195243ac5190add 0x20c05a47df8fbe 0x21e604a80b890ef 0x14d243dc26f08a5) (w 0x191c305487d8ace 0x22062ae859490ff 0x142eb863f0b65 0x114c0ca84c29107)) (q (w 0x85c0be4885889e 0x22260ef88878422 0x15ba445c52d0b39 0x15ba446c5bb0caa) (w 0x18fc2fa47b98f72 0x22460e781e0911f 0x152c449c3db06a9 0x3141d78380912b)))))) (q (q (q (q (q (w 0x226625e844e912f 0x14d244dc2010499 0x5f244ec1d90ac2 0x162a109c2130436) (w 0x16e42db489f8fca 0xcf429284448b6f 0x16e62dd86030c3e 0x77c116819102f9)) (q (w 0x187e0e7875d03c2 0x2112414c0911051 0x7540be48a18122 0x28605088449147) (w 0x10742b782410ed9 0x16f430986530cce 0xd54303860b0b7e 0x14fc2a983270a96))) (q (q (w 0x154c2b542418726 0x16fe3fa841c8b7b 0x181e39384a30e5d 0x142c17684bb0579) (w 0x107225dc25b0a22 0x63c284460b8f72 0x1f8c20e47b98a22 0x14243dc84c48fc7)) (q (w 0x1ee62b2817c898b 0x123fac301083d 0x224a2d9c5b50b66 0xc9c2a583410fba) (w 0x9061ed82408b6b 0x7723eec2c90ad5 0x5240be4893839e 0x220e441816a914b)))) (q (q (q (w 0x5aa453c1371125 0x17d415445d78bae 0x854107817c8beb 0x1f7e3ef85729153) (w 0x195419e85210add 0x18e22ddc5bb0c06 0x186630c86038c76 0x158c20280c50701)) (q (w 0x18e6199889c880b 0x114232ac19103bd 0x148c2c5489d897e 0x16bc2d680049157) (w 0x16be1ca83408b5b 0x1ee2456c3950839 0x1f8c44a47b9893e 0x15742cb47e387b6))) (q (q (w 0x22c61ca868a915f 0x47c0aa81cf1111 0x9d613a845282ab 0x1c02444c2370b39) (w 0x1672459c6f307b6 0x8a42c548b58462 0x22e61958360916f 0x2e243fc87f06a9)) (q (w 0x159445a48bb80a2 0x22f602a80b8916b 0x1fba45fc1bf0499 0x87a445c2371116) (w 0xfe421948c18322 0x2316195834c9187 0x1a245bc3eb116d 0x207427e4069835a))))) (q (q (q (q (w 0x20762648586835b 0x2092463c39f0681 0x199a05ec0bb017a 0x5bc11e48c98c8e) (w 0x13a40be48cb82da 0xcc41f7835e919b 0x23461998362919f 0x772312c8110c49)) (q (w 0x20460b781d1027a 0x13ba469c03703d5 0x135441248d585ea 0x6ac0ab48d789a6) (w 0x14cc42e81e911b3 0x237601880b691b7 0x7ac0f488d311b1 0x147c22e48d986c6))) (q (q (w 0x1886323862091bf 0x1982464c8c90c51 0xfcc35346618fb6 0x18aa1f9c7070e2a) (w 0x21c446c462b8c76 0x236602588788fb7 0x11c2470c4a30ad9 0x188a471c4c704f2)) (q (w 0x6405946238c76 0x7d44604019816e 0x79231dc1e103be 0x21cc32248c1812e) (w 0x154c322c54f0ade 0xd6c32048738a6e 0x239e3eb854e91cb 0xc9c2a788e506b1)))) (q (q (q (w 0x30c0ff435986d6 0x150c473876c8187 0x153c429834083ff 0x14dc29d876890a7) (w 0x23ae258857a91d3 0x11b241fc1a5107d 0x151c1ac48ed8066 0x23be04f834c86b3)) (q (w 0x782478c53103b9 0xcac47748f38a62 0x16de2db800491eb 0x33406780570179) (w 0xfdc1b2405781de 0x3360a981ea817b 0x8f247bc54b116d 0x8a43e548f983ea))) (q (q (w 0x212611a88488f97 0x78247dc12503c1 0x6bc0f348fd8272 0x157411a859711ff) (w 0x1d740d581ea9203 0x10ec22f4903839e 0x1d7448188f8920b 0xdac43588c6920f)) (q (w 0xa92435c53b064e 0x19540f048c7851a 0x24261fb83608cab 0x7b2485c6430a9d) (w 0x243e0a0890d8442 0x132427e49118b1e 0x21ae2a3886a9227 0x8341cf853f0f95))))))) (q (q (q (q (q (q (w 0xe7c10687ca922b 0x246621680b8922f 0x9342f3c5e90bcd 0x21243ae491b8cd6) (w 0x247e21d8460923b 0x77c481861f120d 0x248e48e8921839e 0x154c2b749258caa)) (q (w 0x73c4808886924f 0xd34137813c9203 0x191c314492983c2 0xd6629d83588c53) (w 0x7fa323c3b30695 0x741a641ff8a6e 0x199c1f5887e9257 0x128c3ef824c90ff))) (q (q (w 0x154c48d88b68fbf 0x172a48dc54b0452 0x154c45b45cb8bd2 0x1cc4106868a916f) (w 0x166427187b8925b 0x83434c492f8b36 0x223c2f649318f32 0x12a42f6c2670552)) (q (w 0x73c3f7488f8946 0x5f411885989267 0x64c09e49358f72 0xd403441938042) (w 0x64e08e819280d3 0x13aa278c49b09e1 0x96c14844eb8936 0x13b624d84ec8523)))) (q (q (q (w 0x9da21fc25f087d 0x47c0ac427784b2 0x55e08f815682b3 0x1302277c49b09dd) (w 0x126426144c18932 0x4f608e813c8987 0x4fa09dc11d0275 0x126c431413f823a)) (q (w 0x20fe08e883e90c7 0x12ba46ac49b11a9 0x124425644af8922 0x46608c8142895b) (w 0x99a08dc11b0399 0x94c13f414384a2 0x99e1298280839b 0x136208bc1170251))) (q (q (w 0x10c43041298926 0xa062a487be84ff 0x22da26cc5430b15 0x150c43948618a96) (w 0x21a612c886890e7 0x12ea2dac3690b69 0x5e440844bb82e2 0x210e12d88429023)) (q (w 0x1f7a120c3690481 0x124444747df8a7a 0x22de24988d6911f 0x1230fc9030c3d) (w 0x17540b540058b62 0x46e2ee811a82d7 0xaa22d8c5f10551 0x17dc15445d58be6))))) (q (q (q (q (w 0x17c62fc82a88bbb 0x149a154c5fb0551 0x1722293c6570c7a 0x193c0b545c98bd2) (w 0x16c632785b082d7 0x1752002c6510009 0x18fc2e645d58ca2 0x173e31f85ce8b9b)) (q (w 0x17722f4c63f0bdd 0x18442ff45dd8c66 0x17c630885f08bdf 0x522e9c5df0ba5) (w 0xacc00a45df8e9a 0x97612e80148567 0x5212cc2590029 0x1d2c00a45f38d9a))) (q (q (w 0x93e12780148bef 0x5212dc25b0029 0xab400a425f84be 0xae615c8014855b) (w 0x522fcc6ef0029 0x1cdc00a45fb8e86 0x18463aa80148bff 0x52319c7590029)) (q (w 0x1cec00a463d8ea2 0x193e38f80148c7f 0x52328c7470029 0x1c1c00a46578e7e) (w 0x19e633c80148d9b 0xaf200ac68f0029 0x1b4415e40138026 0x2600482bc8d1f)))) (q (q (q (w 0x1a3a007c00f0579 0x1b842ef42bd8dc2 0x10fe091843e8bbf 0x17da2f9c1150be5) (w 0x1b3c12745f78dbe 0x97e091825e849f 0x17ea2fcc6c30bf1 0x1b4c2ff45fb8db2)) (q (w 0x184637286108bff 0x18f2319c6e70c65 0x1b5431f463d8dc6 0x193e365864e8c7f) (w 0x195a328c6db0ca1 0x1b1c36646578dae 0x19c633886788d1f 0x223a00ac6850029))) (q (q (w 0x2412e467984a2 0x1f0427086cd801e 0xfec36646d1865e 0xcb424c84b70da2) (w 0xecc1a587c3065e 0xcbc138825c8d9b 0x1b461d9834b069e 0xc74244826f054d)) (q (w 0x195400d813c8ddf 0x9cc153470783c2 0x238238fc489063a 0x71c10e47378a7a) (w 0x16042bc85130ac2 0x3a39dc48b0962 0x241239fc3f107f6 0x15f23a1c4c91222)))))) (q (q (q (q (q (w 0x1d2e2608747832e 0xd2c1a782d50a56 0x72a3a6c3b30f86 0x62c09f4751834a) (w 0x53c243827f02ca 0x4cc0e981e084ff 0x1d6642481e88eab 0x1f0618e848f0549)) (q (w 0x1f0e29d85390ebd 0x22042cc81b30475 0xf942f8488f8aba 0x132438843e587d2) (w 0x8a439948d78e2e 0x73c09881e091c3 0x1c5c23d870e9223 0x1c9c23d872e926f))) (q (q (w 0x1e3c23d87a89273 0x11dc23d87969277 0x24fe1068688927b 0x250642e814b04b9) (w 0x10c23a5c74b0af1 0x1c3a4a1c3fb0616 0xb543a549458a72 0x1f142ae89478692)) (q (w 0x8bc41f49498766 0x1ef40b3816503ce 0x8be0a684db090a 0x136c4a5c14d08d5) (w 0x253e245843d129b 0x20440e8802303b9 0x7940c980d69023 0x254609284488327)))) (q (q (q (w 0x77a4a9c55d0b31 0x216a408c1d11022 0xbfc154485b87aa 0x14b42bf42fd85fa) (w 0x255e295836292ab 0x206621088190a01 0x30a1ebc3d70839 0xcc444b40c383a2)) (q (w 0x20244bc55f0806 0x3044acc1d30666 0x18bc25740918122 0x1f9420e495b8be2) (w 0x257e1c2833c92bb 0xf561c283d50839 0xd021ebc38507ad 0x184c3f887c70f62))) (q (q (w 0x15f24b0c41d0c2a 0xb642be49638ac2 0x25961de880085b3 0x1e9c004800f0c65) (w 0x25a625084fa92cf 0x25ae21d84c908b9 0x162a17fc2ff0841 0x128c222422b8456)) (q (w 0x95c3a0875312db 0x154c39b496f84a2 0x25ce24b856a92e3 0x15ba4bac40906c9) (w 0xcf2103c2070aae 0x12b24bbc25504a2 0x25e624885b10c5a 0x22024bdc28906bd))))) (q (q (q (q (w 0x8dc4a9497d8b3e 0x26062cf895292ff 0x11824b9c49112e5 0x188c3244983805a) (w 0xb9c175845c930b 0xae0158982930f 0xd2a4c1c43b0889 0x124c2c349898656)) (q (w 0x156c26c498b892e 0xb2c222498d8446 0x263e14484688597 0x247a4c8c4db0906) (w 0xb942c3491f8a8a 0x9624c9c3df083e 0x3c2fd4995804e 0x24124cbc0090026))) (q (q (w 0x136c23749998a8a 0x2676110858a9337 0xd824cac11d1329 0xb142dc499f8a66) (w 0x156c2c442c18582 0x268631586488b73 0x268e10b84b91005 0x96a3f0c59f0fc1)) (q (w 0x82c44149a58026 0x137c0a8846a9107 0x26a62cf89a2934f 0x4c004800f0c7d) (w 0x152409449ab8eea 0x24a2094c58b0b1a 0x2940e980930caa 0x26b614583629253)))) (q (q (q (w 0x167c4d188490b31 0x156c09449af8aba 0x175441286310446 0x163c28c858c8253) (w 0x163e2b0857e8b1b 0x25ea318c8c90b19 0xa24152497b8656 0x1db24d9c4831363)) (q (w 0x6cc49a495d92ba 0x24d64d189531102 0x15ea4d1c4df08dd 0x26d60be88870972) (w 0xf844dbc5530c15 0x26ee00789949373 0x259a194c32912bd 0x224a4afc7a70026))) (q (q (w 0xe0c20e4967832a 0x26fe1cc841c937b 0x270624f85950f4d 0x270e090811d03b9) (w 0x1cc24e0c49b1381 0xa2c4d249c58726 0x9b415349a58506 0x27262aa856a938f)) (q (w 0xa8a4e5c28906c9 0xa924e6c83d04ee 0x10fa01ec03d0642 0x7414e443f893a) (w 0x1fcc1a049cf854a 0x13b24e8c41d0fe7 0x254c44089d38366 0xe54419868a93ab)))))))) (q (q (q (q (q (q (q (w 0xccc12e49d78706 0x10743f2858693b3 0x276e2a985868fcb 0x1f124eec4e10989) (w 0x1ca4efc4b7077a 0x77a031c1c300c6 0x15ea051c0a31152 0x25dc39a41c392ce)) (q (w 0x261e4c3841e92cf 0x11720e6c02f0399 0x261c4f0c2e505c2 0x278e200835e930f) (w 0x11a208bc187022d 0x25324f2c4db0906 0x1484322494d890a 0x21442a7451b8a36))) (q (q (w 0x182c30b85190c8b 0xabc1e449e7883a 0x186c32543c9879e 0x27a604b8844879f) (w 0x22b24f5c26f0699 0x27b607f88ad86de 0x27be1fe8305086d 0x1f4626485530fa1)) (q (w 0x39c07281b100c9 0x1cdc12484fc80cb 0xbcc14840e58946 0x128c2a981ac81cf) (w 0xdac1938852835b 0x23402085f890a7 0x2e24f8c0b3016e 0x27c44f9c04b0136)))) (q (q (q (w 0x11e437e49f18dd2 0x1bcc37b886b08e6 0x17e4469880b02a6 0x2b440d808d0136) (w 0x1d640f586550106 0x1ba40e786c30df6 0x136237bc10d0d0e 0x194c40287c707a2)) (q (w 0x245c2fc89270de6 0x206c046809b073e 0x1c0411485531242 0x1bec29b820d0dee) (w 0x1a9408686870d86 0x212a37bc6e90212 0x112c15346fd8846 0x15f42bf842f089a))) (q (q (w 0x10ac3ff8852885f 0xd94379842f0706 0x20440fe88d30dfa 0x8f4449853b0bf2) (w 0x2b440d808d0136 0x240c0f489070106 0x73c36186fb1242 0x160c37b86ff0dd2)) (q (w 0x15e2217c1090a86 0x1136258844b8b4a 0x1d642ae89010385 0x1bfc21787010b42) (w 0x1bac37481cf0dee 0x70e36186fb13e2 0x15e2217c1cf03d5 0x180c27d46f78962))))) (q (q (q (q (w 0x153c32e88748fff 0x20463f886430c0a 0x144a40dc03111d9 0xc40f5484b8966) (w 0x10405b4875816e 0x7ac01880b491db 0x27c602580b4922f 0x1bca4fac32b1359)) (q (w 0xd8437949f786c6 0x19924fcc3d107ba 0x153a446c553111a 0x11405c49fb879e) (w 0x27fe1ca896093fb 0x972500c85d06c5 0x26e43804a038082 0x1bfc48e82010726))) (q (q (w 0x73c422865503be 0x1a94375836f0a76 0x1bec08080b30206 0x1bc40e186f50d86) (w 0x22ea4dcc6e9012e 0x25c4dc86730216 0xccc37946738dd2 0x2da45dc3dd13f2)) (q (w 0x16324dcc03b020e 0x11405a4a058992 0x281e00c809b0226 0xccc30f809b0bf1) (w 0x1bec1e888b306c2 0x1bfa30fc9330d86 0x20c3e381550eda 0x187c45689610c26)))) (q (q (q (w 0x7a40f589030442 0x73c29d836f0df6 0x24cc3808543072a 0x25841b288b282ab) (w 0x245c05b808301c2 0x5541108031006e 0x24cc38081e903d6 0xe540e7853b06de)) (q (w 0x974469836482ab 0xf744fc88bb0de6 0x27da30fc6c307a2 0x20c1a08325064e) (w 0x44a379c91711a6 0x22ce05980b500a2 0x1fc437985f9011a 0x3fc30f88ad0c2a))) (q (q (w 0x1a940e7853b06de 0x1bd43438395140e 0x1bc437486eb02aa 0x1a1c0e186f501fe) (w 0x27ec45641558ce6 0x19ce02080b48c3f 0x1b0c05289290bf2 0x2963748155013e)) (q (w 0x19cc2fc801b0169 0x294299832f03c2 0x2963748155013e 0x50a339c2fb0541) (w 0x10620a1c5ad0bd6 0x151c1ee854f079e 0x12d409b84508bd7 0x3e41ee841e8d4b)))))) (q (q (q (q (q (w 0x1bc6320854e8d87 0x23fa379c43d08a1 0x15343d748bb8366 0x25860a081ec91ff) (w 0x25e244fc89f0839 0x27e622489f7830e 0x25b240ec5491039 0xd224b6c43b0a7a)) (q (w 0xcac1a44a0784c2 0x166445d87b89413 0xd22505c8490b36 0x8544534a0d84de) (w 0x10ec23a8446914f 0x26164c2854e941f 0x25be3a0847b12de 0x28461a480250695))) (q (q (w 0x25de1c9853f12ed 0xf6c1ca80ff0839 0x138c2cd4a1386d2 0x285e18e8430942b) (w 0x139c142c28508d1 0x286609981e489cf 0x1cd250dc4db0b29 0x166a50ec36b102a)) (q (w 0x93a50fc4e107f6 0x4ea510c0130012 0x15405a4a23832a 0x289e3fd8744944b) (w 0xd8a514c30d086d 0x1072515c36105e6 0x53c2364a2d81f2 0x28c62588450945f)))) (q (q (q (w 0x274e2ca89d30b31 0x1cd2519c09f0e09 0x15d40ef4a358fce 0x27c477834f0a66) (w 0x28de19589648aeb 0x20e619580991071 0x28be146843d145d 0x28d2402c3f91009)) (q (w 0x10ca51ac083013e 0x9ac14f4a398622 0xd0c39a4a3b8622 0x27c137834e947b) (w 0x25660468958947f 0x21563e68855001d 0x2882520c4770a9d 0x143a510c749001e))) (q (q (w 0x12c38f4a43834a 0x2916188829e8e3f 0x1041458a3b10a9 0x291e19789ea9477) (w 0x2152524c43d08a5 0x93c020828b148a 0x21563a4809b011a 0x29161f783f51441)) (q (w 0x292e1f885630701 0x293617782f10b35 0x11ba527c0550549 0x23c1274a518512) (w 0xcb4508834b14a7 0xccc3fd4a55874a 0x294e04e8a5294af 0x24d2383c0550e0d))))) (q (q (q (q (w 0x9bc14e49358b3e 0x296614183070912 0x93a52dc0410565 0x16fa52ec03f0092) (w 0x27c4c44a5f87ba 0x28261378a0894c3 0x28844688a5b0545 0x296e3a486cf134a)) (q (w 0xdfc12789590e09 0x296c1988361135a 0x4bc3ac840e86ff 0x7a405b87db01c2) (w 0xabc15587490d9e 0x75c199871d06c2 0xa2c1448455049e 0xa9c151831105a2))) (q (q (w 0x1f6a1bfc37f0e3a 0x93c0eb83330ff6 0x1c741bf80550082 0x1f6e198836086ff) (w 0x29161888a21148a 0x106c51083d10fb5 0x1cd422a839505a2 0x25404e80230d1a)) (q (w 0x2dc05a80ed0106 0xbec1768a450e7a 0xdfc02582a70546 0x27c51e437f84a2) (w 0x28f6297844e8837 0x5540a6842f0e09 0x15140aac7450e3a 0x1d560468754948b)))) (q (q (q (w 0x296e376870514ba 0x14bc2298a23089d 0x297618e82a69447 0xdb439e8305054d) (w 0x1d5c49986aa94c7 0x299638e83db07ba 0x1bb40998a3503c1 0x94c38281cf14ca)) (q (w 0xdfc39c871d04a2 0x28cc39a4a358e7a 0x94412a86010686 0x65c22a46018106) (w 0x73c09981dd123a 0x1d2436781c30e0a 0xd541f587570e3a 0x1f4c355860106b6))) (q (q (w 0x151c12a8253016a 0x70e51a837f0e72 0x94412a80830835 0x70e52d81c28837) (w 0x288a300c14d02c9 0x28fc197809d1282 0x1c743678a0d069e 0x10452382b29447)) (q (w 0xa9c510804b015a 0x288c21583a50762 0x23c1594a238d9e 0x298c02580410166) (w 0xdac39a8a230d9e 0x28d41bf87390386 0x28fe0478a469467 0x288404e83b11439))))))) (q (q (q (q (q (q (w 0x28fc4768a55049e 0xdac39a8a231466 0xdfc39c8a350386 0xd3c2bb8a3c8387) (w 0x73c04f81df11de 0x14ec3a987350e0a 0x70e38e81c30a6e 0x70e0e1848d0dd9)) (q (w 0x1c121bfc35b0de1 0x28763a9868d108a 0x28860b281330e09 0x1574258859f0af1) (w 0xe540418a1c9447 0x28764b3834312ee 0xd6c1aa8a650e09 0x28ce23d854f0c82))) (q (q (w 0x94c2a3853906da 0x28d60e1874104aa 0x1d5c35584db1115 0x1c741e883db07ba) (w 0x5f40ea81ea9117 0x1540b381c70382 0x153c23986ed029a 0x222c1aa835b0c82)) (q (w 0x1d2436782530e8a 0x151c3a7871d04aa 0x1aaa445c36d0a72 0x1d5c1ee81410fda) (w 0x198c44a8355123e 0x1c7412a825306b6 0x1bc423b836d0a8e 0x14e41b6888b08ee)))) (q (q (q (w 0x1d0451a86f18a8e 0x294c1a6488b8386 0x1cd451ac32b135a 0x28f6445873906de) (w 0x28d64458a350e71 0x153a513c477144d 0x28743f88643148a 0x1c741288255144e)) (q (w 0x1a3250ec7350a72 0x1d4c250857f0426 0x25dc2228383072a 0x1b3c3f887b312ce) (w 0x1cd412b82510e92 0x189c48f815492cf 0x55629c825312ce 0x11dc3a2814d0dd9))) (q (q (w 0x5040d581550e3a 0x14ac299885d03d2 0x153a0aac71d143a 0x259e48f81ab9342) (w 0x1ce451e8a3502a9 0x222e0e187411116 0xc744bbc055054d 0x1d0423d874f0dda)) (q (w 0x2876445873d0386 0x2872513c0550dd9 0xecc1a44a1d88e6 0x106c47d8448946b) (w 0x95c12887f10f66 0x73c0e187410a72 0x7aa12bc71d0e0a 0x15143a288fb829a))))) (q (q (q (q (w 0x28f638e8705039e 0x1d0429c82571215 0x70e3768a3d0386 0x289212bc09f03c1) (w 0x1cf41b5873910aa 0x93a42ac7051116 0xcbc12b8131122e 0x215439a809f11de)) (q (w 0x215638e8705039e 0x1bb20e1ca1d0385 0x24920e1c1c310aa 0x1d243678855813e) (w 0x2342445c71d039e 0x245c05a8995052e 0x52c465813c9217 0x265451d880b100a))) (q (q (w 0x1d24013890b011a 0x73c0f5875d0386 0x241c0ee413d8e3a 0x20160e7880b100a) (w 0x7600e80250169 0x234404682970169 0x4f4402801d049e 0x222c39a836b0e72)) (q (w 0x202e38281c30e3a 0x26b414b8a530169 0x1ce439a832b06c6 0x202c39e836d06de) (w 0x73c42a480b8386 0x1c743a486cf0e0a 0x1d1411786ec8d9f 0x4cc04681e090ab)))) (q (q (q (w 0x222e12781d70e0a 0x1c72483c055016d 0x1c12445c6ed1116 0x1c7401280271122) (w 0xfc51040278386 0x1bb4013888b0296 0x9e376848d0e3a 0xa240aa80bd0e79)) (q (w 0x151439c87570e8a 0x1b3c40585470a86 0x552376c0270e82 0x9c3a086cf1016) (w 0x1ce451986f082ab 0x202c12a825302aa 0x1d0436787350a76 0x2d20aac6ed004e))) (q (q (w 0xfac3ab42558e0e 0x1f9c1e884310b42 0x2012128c25104a6 0x1aac1288739027a) (w 0x23412780410fa6 0xb4c39a82550106 0x1cf400e8277059a 0x70c01386cf02aa)) (q (w 0x1d5a09ec71d039e 0x249c23b874f10aa 0xe7c106854f12de 0x1a3402086430cba) (w 0x25c12787f10c0a 0x1c743a4808d0836 0x1b3c39a853b1016 0x7437680270e82)))))) (q (q (q (q (q (w 0x9e09e87530386 0x1c140138a270169 0x4f60998890804f 0x168c155830b13b9) (w 0x2400985fe82ab 0x30a0e1c765001e 0x26c2ff40c38462 0xa3c4ec424f811a)) (q (w 0x13ba128c36506c2 0x7440ee42cd8352 0x7040b3441b8266 0xd1c13b46058292) (w 0x154c3dd465d804a 0x462346c53f0726 0x1aae22e8461033e 0x1112367c43d0fed))) (q (q (w 0x1bb629c84a3130a 0x1bc61c985530fc9 0x163e0be82130b1d 0x22ba383c3930b75) (w 0x7d40be47359092 0x1ce62be8579032e 0x278a39ec36d0839 0x26c32a47418662)) (q (w 0x4b40e281628e8b 0x12043674047808e 0x7161d8880082c7 0x6d60da82f909d9) (w 0x182a17cc01913b1 0x23f2305c399041a 0x268422f46cf8136 0x1d3e04d89108e93)))) (q (q (q (w 0x454448812b1245 0x26c2f941158dba 0x7ac0a58115011a 0x1d242a74115839e) (w 0x45608a86c08be7 0x27aa211c4230165 0x136c45746c18656 0x1d2621e898e8dbb)) (q (w 0x117a08ac1150d91 0xf6c2c346318c62 0x5244d146c98aa6 0x1f9e19789288ea7) (w 0x11b208ac1150d89 0x79a362c14f051a 0xe4417f480583aa 0x12dc18b851285ff))) (q (q (w 0x1976169865c9017 0x93a36ec59f0db9 0x168c4a1424f813e 0x222e23b891e90ab) (w 0x181247ec4771331 0x12143a94605890a 0x242e23a896a8ea7 0x5523f3c0110fcd)) (q (w 0x168c3664155856e 0x9fe003827e8d9b 0x16ea48bc5a11291 0x12444ad45bb8a7e) (w 0xb062a082c0923f 0x2042429c54710a5 0x145c28d48118a6e 0x1bb623d86ec8a37))))) (q (q (q (q (w 0x242a491c53713cd 0x152c364490b8a92 0x10e021827e8d93 0x214a13fc2c30581) (w 0x944e642c18a76 0x21c44a048538546 0x18c2468c8d106c6 0xe4415446318a92)) (q (w 0x4c4dd4925870a 0x50e08a81429253 0x265a440c5a11101 0x157429a49438f16) (w 0x12e410b85809293 0x1eac49986bc92b7 0x5924b5c7190e62 0x10824b7c03f0296))) (q (q (w 0x29a1e7c54f079e 0xfb2005c00b000e 0xcf2053c5d50c1e 0x1edc3f8839b0fba) (w 0x15bc00b88828737 0x1edc3f88341067a 0x170404443ed822a 0x27f2044c1150b5a)) (q (w 0x23405945ad8136 0x183e2a387228b83 0x247a3eec49b1199 0x60e27d84ff0306) (w 0xd92441c03706c9 0xa2446748cd8066 0x15641f18586923f 0x263e48380a4930b)))) (q (q (q (w 0x4541f183e71049 0x1d2c25f8578932b 0x107c161841c932f 0x15e08a80568587) (w 0x1245bc115116d 0x4542db4005822a 0x16ce08a85b28b6f 0xd122ecc1150bb1)) (q (w 0x4542eb4345822a 0x5ae08a816a8baf 0x2092094c1150251 0x9bc51a4115822a) (w 0x147445548258656 0x17f40dd83028a3b 0x59a2eac5d5022a 0x5a22fec03f0296))) (q (q (w 0x11dc39448ab80aa 0x20c51249998e4e 0x1d2623f87489343 0x268e20f82c30ba9) (w 0x11aa4ddc09d04b5 0x276621e814d0902 0x163c296814503d5 0x5140be49dd8afe)) (q (w 0x278e296856103d6 0x279e0ca818b0a19 0x10ec26484750c61 0x175c2e781188c63) (w 0x12dc18985088baf 0x26fe07f89be93d7 0x145e30b85170c89 0x15e2322c33306c1))))))))) (q (q (q (q (q (q (q (q (w 0x121c23549fd8a5a 0x65c06b4a1d8a62 0x47c45241998332 0x233646680b0914b) (w 0x133c2c382e309f5 0x192430186410f8e 0x1600285c29443 0x5d60b681750439)) (q (w 0xa3e0a7828f08d9 0x228a044c0770111 0x170e0f68759028a 0x28b2451c8490b39) (w 0x2741a74a278726 0x5342384a3384e2 0x126424f857a88e3 0x17d42f48266946b))) (q (q (w 0x28f618083ce84cf 0x6b23dfc5530f7d 0x27c45e41ad8992 0x127c1958534948b) (w 0x13f2523c1cf093a 0x26c2ef4a538946 0x23c12d4a55811a 0x298e04780b494b7)) (q (w 0xf742ce82370d71 0x299624d849f07a2 0x1ee012807b04b5 0x2c404a808b04b5) (w 0x73c12b4a678216 0x1e2c404845094d3 0x127424c817b02ee 0x127424d894a94d7)))) (q (q (q (w 0x29b604b869a9297 0x11c242ec85d06c1 0x1f4a238c49d0936 0x14e45354a6f80aa) (w 0x1cb2538c54f0e2a 0x111a539c715085e 0x6b20c2c1850312 0x4c40b241ad88ea)) (q (w 0x1441524a758092 0x82e105811494ef 0x1d92536c0ff14d9 0x29e629d8715148e) (w 0x93253dc03706c5 0x29ac38a4a7d8442 0x45237dc4770df6 0x29540f04a6b899a))) (q (q (w 0x1cb438a814b039e 0x29ce53980a502b6 0x22da53fc5530ad9 0xf6c20c4a81870e) (w 0x129c25281149507 0x112408b8444822b 0x5ae0b5862c822f 0x10ca252c2230b71)) (q (w 0x9e42384433863e 0x121c4a544718f2a 0x2a162a9881c8b73 0x165c4e082370819) (w 0xaec15b849b093e 0x16842ca42b78f4e 0x1e9a206c49b093e 0x17624e0c3db14ca))))) (q (q (q (q (w 0xa02532c2270446 0xc9c1cd48df91be 0x2a1e09f815e8737 0x2cc05b803f14a9) (w 0x42411e875c9513 0x160c0bd81771512 0x118a11ec0a50e5a 0x8f438a4a8b8282)) (q (w 0x108c206423d8f02 0x168424f84990af2 0x87c0ae81e4881b 0x52c52a840d016a) (w 0x5c454481eb021a 0x29439681cf02f6 0x1c5411e87a70f02 0x1fa4080867e82bb))) (q (q (w 0x14340ae82fb0642 0x87e04b88bc82e3 0x207411ec51f08bd 0x5043ca840d8992) (w 0xf6c2a381ed0b72 0x108e3e3866302ba 0x1ec450284711129 0xf6c1b684230442)) (q (w 0x108e3e3835b02ba 0x126424d848f02e1 0x108c3cf817194e6 0x186c320815d07b6) (w 0x1d7439644238c96 0x202412b44718442 0x153c10c83c70a72 0x2942118a350af2)))) (q (q (q (w 0x5dc24f81cf0b52 0x126415d82b102f6 0x1e8c27985470826 0xf6c1b6847103fe) (w 0x1cb438a815d0f4e 0x29c4245878a82ef 0x294211854f0a72 0x5743d3836d0a8e)) (q (w 0x5de39681770f3e 0x1a6c3b287c30c3d 0x2504450832f0eaa 0x1b8424f874f0a6a) (w 0x27041b68547093a 0x5c20bdc1cf02ba 0x14dc2a7864b0c36 0x3e40bd87a30b56))) (q (q (w 0xdb42a389330d72 0x160c1a882b71382 0x2940ae841302ee 0x12443c41718e2a) (w 0x5c60b8872c82ef 0xc402280910bbd 0x2bc35c869b0cfe 0x3e407f810114da)) (q (w 0x1e8a0bdc15d01da 0x22b41c9869b108a 0x153c325861b083a 0x23ec52a87950a8a) (w 0xdbc0bd80a5104e 0x291c0e7876503d6 0x5c43ba8a7902ba 0xac604e80b482f7)))))) (q (q (q (q (q (w 0x5ee396817b0e29 0x153c47d85450f29 0x1dd43968a79039e 0x27c51242b782e2) (w 0xadc1b787650577 0x25c51242b782ba 0xa7a1e3c715014a 0xcfc01f82610516)) (q (w 0x5c43ba808314aa 0xbec512815d06de 0x192c3f8861b0842 0xdbc05282b70c86) (w 0xf1c34d839501fe 0x1d920aec71502ba 0x5c43ba815d1172 0x1e520aec17b07a2))) (q (q (w 0x574239894b0df6 0x2220aec72d014a 0x16844a94171805a 0x98c165833c82f7) (w 0x177430683a284c7 0xb841c285f4856f 0x1fa41aa82c30e7a 0xb2e1b583270a8e)) (q (w 0x15b208dc1f30235 0x1fbc38d41f38aae 0x24cc35843a38d4e 0x7ac08f891c878f) (w 0xa72211c15d039e 0x64a238c483063a 0x1043084193842a 0x12c42448512842b)))) (q (q (q (w 0xf1e1e387248933 0x1cca0f9c20503e5 0x1aea102c6a113d2 0x2aa24dc72f1266) (w 0x24942f685c50002 0x61c282c7004e 0x1276206890f1409 0x127e2a8899d03d1)) (q (w 0x19ba2b6c42f0e61 0x8aa2dcc1090222 0x1564154422b8ab6 0x177e2c6858b05d2) (w 0x16342ac82e9056d 0xba42f8460d89b2 0x148c28e85870236 0x7c42c5411b9316))) (q (q (w 0x43440b41f18ab6 0x1c5c23887108a3b 0x1e72238c2610e1a 0x5c0b845239446) (w 0x1fc41ad833d06aa 0x153c1ac86430c82 0xdac19385470a76 0xeec28e4171804e)) (q (w 0x156e08486828a3b 0x19be3ce89af0f49 0x19fe38685a50e2d 0x224432a811d1239) (w 0x1c6439887ab039e 0x19bc395469b82ba 0x113a337c15d0dbe 0x42405946b98a52))))) (q (q (q (q (w 0x113e23e844e8dc3 0x113a37dc5510b29 0x5740be444f887a 0x1c560ae886882fb) (w 0x22a2109c15d0425 0x574442472d82ba 0x13160ae84c48ecb 0x21223bac15d107d)) (q (w 0x574443478182ba 0x1e560ae89208f17 0x24723cfc15d1201 0x5743ac47a382ba) (w 0x8be0ae822e8eb3 0x3a004c15d0011 0x574009400f82ba 0x1cfe0ae873e8027))) (q (q (w 0x24d23d3c15d135d 0x5744da480982ba 0x28e0ae80a2907f 0x282a422c15d1349) (w 0x57451d484982ba 0x1ce60ae873890d3 0x163a39ac15d0e69 0x574494458f82ba)) (q (w 0x22160ae89dc90f3 0x2292443c15d1145 0x5742e148a382ba 0x5760ae89e28b87) (w 0x17b2452c9730f41 0x1a3a2f6c017004e 0x24cc35048a98012 0x221a480c68b0d06)))) (q (q (q (w 0x25c0f0491d9176 0x1c343928695039e 0x27a408186a89243 0xb6c0cc84c09253) (w 0x35e06b87e10afe 0x193a0ccc1cf04a9 0x1e2a16dc0090026 0x19540ef88871176)) (q (w 0x1b5c3c281cf0aba 0x47c0f548878e4a 0x73c2d087eb1092 0x8642ae80d69093) (w 0x4c007865081af 0x123c52e48bb8012 0x3c454493580aa 0x12d422848a98026))) (q (q (w 0x7824a5c48b025e 0x11524b9c121023a 0x2676245812f096a 0x26963c582391429) (w 0x223a4d7c79f1075 0xac35549b583a2 0x270607688bc8057 0xb040418a250dd5)) (q (w 0x12062408a4893bb 0x20c4f1ca250149 0x26841604a0b8582 0x288e08688bc942b) (w 0x1f0251ac0830581 0x12c422a47c180aa 0x10ec2244a3b8916 0x2926108888e948f))))))) (q (q (q (q (q (q (w 0x247252ac1b501d1 0x8cc0f6491d8aba 0x25cc2d089ae94db 0x952443ca35110e) (w 0x1a5209ec1cf027a 0x160212ac84d0ab6 0x40c45e455b8426 0x35c50c80a4909b)) (q (w 0x1a7c04b884c81af 0x35a35ec6bd0dfe 0x35e10c80971252 0x21362cf89a50fc1) (w 0xe0c35e80d70d15 0x282c1ca839307ba 0x1af648e878a81af 0x1e04156814b03cd))) (q (q (w 0x270c09581330982 0x2843f088930afe 0x15740e782191142 0x24044f4896a8143) (w 0xf741c9839501ae 0x1ffc32440d79416 0x1bac10f868a8983 0x35c1e386a90212)) (q (w 0x1284260854e8fc3 0xb8c17585790936 0x29c2ae85a1109a 0x1f841cf839d0e62) (w 0x14ec1e386a90d96 0xe0c1e8836b0a8e 0x1c7406b8a0b06e6 0x7242478166878f)))) (q (q (q (w 0x4cc24681648937 0x1b2e06b87248983 0x1a2c38ec0971445 0x4cc24047e18dd6) (w 0x1b2c1cf87e08fff 0x292440647e19416 0xe0c1e887310b42 0x1b2c1e380d91416)) (q (w 0x4ac3d143c78fc2 0x85c35e46cb8dae 0x24841cf87831126 0xf4437a86d70d96) (w 0xf1c0e780d71416 0x64e453819281af 0x25c35ec10d0165 0x1cb441647e18d0e))) (q (q (w 0x52416c2350f02 0x2894046809b104e 0xe7c3f0871d039e 0x1f8606b83c71416) (w 0x1842426c8490dfd 0x1a6c046809b104e 0x1f84424884d039e 0xf44505838301ae)) (q (w 0x5340da40d7878e 0x19d408281ed01d2 0x1c5c26384ff037e 0x19242cf859d0c06) (w 0x1a244bf82370aba 0x105435387190a9e 0x14ec1ee8393072a 0x282c1e8836b0a8e))))) (q (q (q (q (w 0x3a606b87030dd2 0x1a2408688bd0dd1 0x282c074870d073e 0xfc05b410581ae) (w 0x43404580950d1e 0xe7c3448105036b 0x3a438686e91416 0x8d439c410581ae)) (q (w 0x16842ae8599078f 0x3a438681050e32 0xf4406b86c70e06 0x5f206bca0b0706) (w 0x224a074c1c1038e 0x8b40be41058266 0x1c7438d422d8466 0x1a841c987850e02))) (q (q (w 0x1f8606b8a0b073e 0x1eac1ca82050e35 0x212650580d70fc2 0xe418281b100cd) (w 0x13043c8484d853e 0x213413c86ab0876 0x18cc014814b105e 0x98402a8a25011a)) (q (w 0x19043f886630686 0x151c29d83270c86 0x23ec3cd878506d6 0x13063998701039e) (w 0x14ec4d088a18a9e 0x1c043a7836b0a8e 0xf942e881110e66 0x21243c281090d7e)))) (q (q (q (w 0x1f843d58205073a 0xf9606b87571416 0x173c3c284330981 0x29c4d0854f01b2) (w 0xdac2a3853b0bea 0x1d5c1b9838307a2 0x282c102839d1092 0x1c043f087ab0e9e)) (q (w 0x29e1f280d70e66 0x4140f682330f15 0x1f5423187910282 0xfa435f81ab0dce) (w 0x151c29d82e705d6 0x73c47d879b06d6 0x1eac05387330e02 0x35c38d80d70fc2))) (q (q (w 0x35e5378784814f 0xd0439e80ff02e1 0xb9e1b5853b064e 0x1072175c48f0541) (w 0x192c041861b1382 0x151c29d854f0582 0x1e042e1437386d6 0xfa626387d487cb)) (q (w 0x1e2c07484e30a1d 0x15e42bd82cf0422 0xb9a260c55d096e 0x192c30d86430fe2) (w 0x151c1b5853b0a9e 0x15ee416875c85cf 0x1cc434f8719012e 0x1ba22e1c6ff0dca)))))) (q (q (q (q (q (w 0x1afe375868713d2 0x1cbc3f483010ced 0x87c2cf80ed0216 0x2862ae80a11066) (w 0x1c5c2cf848f10dd 0x1fa433a82fb0602 0x1c3a10fc0ed0216 0xb2c2d984bf04ca)) (q (w 0x1a9c07c80a90afe 0xd0c347814b0fda 0x22f404180950116 0x1b1c1f2821b043e) (w 0x9c29d80a10e06 0x151c1b58355005a 0x224a050c55d064e 0x1a143d182170256))) (q (q (w 0x1afc050868b0d12 0xc8433a40a18b86 0x28210fc2a10202 0x192c30d86430fe2) (w 0x14ec2a7864106b6 0xe0c1ac854706d6 0x29c17383950726 0x5a40c885808143)) (q (w 0x167c24781c70972 0x73c32a87a28323 0xd0404189dd10e2 0x153c32187f1064e) (w 0x11c429d854706d6 0x50c15484a304f6 0x15cc2b782c90aaa 0x5c4043820d0b6e)))) (q (q (q (w 0x9c1a0833d00ee 0x9e432187b70fe2 0x19041ad8355005a 0x151c1b5853b0a9e) (w 0x1c920a1c359064e 0x1b5c34a80970af6 0x4340c941718dea 0x1bac34387a3012e)) (q (w 0xb26512819390e2 0x54165c1cf104d 0x25c046809b0d16 0xe7c1c181930592) (w 0x19f43aa86708327 0xb2601f804f0092 0x50c1cf819302e1 0x64e0eb868e82e3))) (q (q (w 0x1a2437481b51449 0xe7c0b8870d036b 0x85c0ee41438286 0x1b5c0e787a30d96) (w 0x5c637a87830e4a 0xedc046800f0bf1 0x19543a283fb07e2 0x73c3d188870fd6)) (q (w 0x285443886eb0dfe 0x29c050814302e2 0xb9c50a86e885cf 0xc74247851085cf) (w 0x15b40a5861088e3 0x23941aa45118e62 0x69c01c82790a9e 0x193c01f814702be))))) (q (q (q (q (w 0x20343cf81db0f16 0x23404d85110b42 0xc9c052887113c6 0xe0c1b585470a76) (w 0x2840a182e702e2 0x1540c84171814e 0xc1427685948323 0xa8c14f8487084a)) (q (w 0x20c05b834304c2 0xd5413c8055144a 0x190c32087f106b6 0x151c29d83270a9e) (w 0x1c0c1f2816d06d6 0xf940c886e90d8e 0x157436386e90e06 0x5c438687190b42))) (q (q (w 0x2840a182e70706 0x123c19140a1814e 0x23ea0a1c2a3053e 0x71c285417183ae) (w 0xb6a0c8c48509b6 0xe4c1b941a7801e 0x76e0e788fa83af 0x1c0439980830279)) (q (w 0xb6e160813d8142 0x75c1ca82050f55 0x174445042058e02 0xc9c1aa827b0be2) (w 0x1d5c1b585470a76 0x1ccc0ed879b027a 0x289404d811101ae 0x434350839d071a)))) (q (q (q (w 0x8143c28701120e 0xdfc16d80a1014e 0x29e1b585470a76 0x424686730d85) (w 0x23ec29887f681af 0x29c38d413d890e 0x128422340a18142 0x59c245813e814f)) (q (w 0x8b40f6420582be 0x954476801485b7 0x4ac11642e790d6 0xdce3c5882f1126) (w 0x1e0a1bfc233108d 0x341b9439d94de 0x142e537865686e7 0x142c417823306e5))) (q (q (w 0x8242574233873a 0x9e412689131216 0x76c42681bf0d6a 0x4442dc86bb0442) (w 0x24d4417814b01da 0x1ac4356805511da 0x29bc35443738466 0xadc1b9839d8e4a)) (q (w 0xb1c2f8862f05ce 0x26c160834304c2 0x278c0418097011a 0x1fc432685e7064e) (w 0x180c32086630c86 0xdac29d854f0c92 0xf8c1f583db0a8e 0x9c05280a107ce)))))))) (q (q (q (q (q (q (q (w 0x95612a8906856f 0x268c173c1850499 0x10ec2c684d5116e 0x161408c890487c7) (w 0x28141f143e7844e 0x1e421d852707ce 0xb1c3d980ab0002 0x9ec2d84001870a)) (q (w 0xdcc119862d0d6a 0xe341ce825303b6 0x19342f38255073e 0x192430186410cc6) (w 0xdac29d80a10a9e 0x12342fe40ab8a8e 0x1a02119c77b0cae 0x9e405b81110f82))) (q (q (w 0x8cc39242558592 0x9340db81bb04aa 0x99450288b70412 0xba407885b704ce) (w 0x15642c6860d0bbe 0x218447b82290152 0x263432685e70156 0xd5401682530f8e)) (q (w 0x153c320835b064e 0xd642a3836b0a76 0x2ae16382610142 0x1a742bf850305d5) (w 0x6c4502878b0e72 0x20c434c849f0442 0x15409e81cf105e 0x1a2c342869f002a)))) (q (q (q (w 0x9840558a1303ae 0x26c16083430706 0x278c0418097011a 0x186c3e386430fe2) (w 0xd5413c80a50c96 0x19041ad8327056e 0xdac29d80a10a9e 0x10ec13140ab8a8e)) (q (w 0xfb20d8c7b30fe2 0x46a03bc0770676 0x99c22d852700f2 0xba403b82c10716) (w 0x7fc4ed839b044e 0x1f1c4c686430aa6 0xc9c1aa802d04a6 0x14ec2a7864106b6))) (q (q (w 0x2841ac854706d6 0x58c46a89d880ef 0x1c3453786e880f3 0xfac35383db0237) (w 0x1ba20ddc0ab0142 0xd0c0ebc083144a 0x151c2a786430fe2 0x2ac1b5853b064e)) (q (w 0x261417d81828467 0x1c5c46b829f0e86 0x15438285470f82 0x2129c13d0e22) (w 0x1c5c054848f043e 0x190c13287430b6e 0x192c30d864d0bce 0x174c02a802d131a))))) (q (q (q (q (w 0x94c38689250b8a 0x180c1308077058e 0x9ec33187c70c92 0xd6413c813d0e22) (w 0xd540eb82c10e0a 0x153c320835b064e 0x1c0c2a3836b0a76 0x2ac0dd82330dd2)) (q (w 0x35c38740018142 0xb1c129870d0002 0x1c4413d81d70582 0x1f1c3318055027a) (w 0x1924301864b0c36 0x9841ac802d04f2 0xd6c193835500ee 0x14ec050854f0c82))) (q (q (w 0x1ba4381854706d6 0x60dd82330156 0x1bdc24584b10d71 0x286421813c80ef) (w 0x5040a6845f0f25 0x7ac054c4950926 0x14ec2a786410cc6 0x73c37c836b0a8e)) (q (w 0x600087130e56 0x13fa055c8d308d9 0x6cc46a40d78c32 0x4f447d8a1d03da) (w 0xe543f9413d829a 0x21820ddc3271426 0x4bc44e41d790fe 0x8ce3e78736843f)))) (q (q (q (w 0x11aa029c0530935 0x1ee4061425389be 0x139428740c382fa 0x9563c585770382) (w 0x1142131c2191181 0x5f2132c4b10916 0x22740be4267897e 0xade0df87de84f7)) (q (w 0x1543e0848f0bb5 0xbcc15784108583 0x1f0418e843104ee 0x9da163c5a5126a) (w 0xb1e49a82c7076e 0x168449a84c104ed 0x106c478827a8593 0x5940b481a30f16))) (q (q (w 0x4cc02a848d04f7 0x25c39681e485d3 0x4cc427827a85d7 0xcee0c084fc84f7) (w 0x7940e8812b02f9 0xd66396834383be 0xdce28082e509f9 0x1f5212ac30b04a9)) (q (w 0xfc12f438d8cc6 0x122c13d82650092 0x11521cdc1330eaa 0x22a21cec4b304d6) (w 0xa421f1c3a7076e 0xf9e15182a705da 0x123409a827308a9 0xc0e080830287db)))))) (q (q (q (q (q (w 0xf940e3812f1155 0x116e1ee8a2c8837 0x5da24dc8d304b5 0x68c0ac41778206) (w 0x1f0438a8934893f 0x6cc0f644af863a 0x1e60a689d900f2 0x15fc4428529043d)) (q (w 0x7543ee87bc89bf 0x28ba272c78103ce 0x121c3004503891a 0x13a411c88ae8a17) (w 0x113429482648473 0x14461148a048a1f 0x21e2293c2f50f81 0x1dc2af830b062e))) (q (q (w 0x1de226850f0e76 0x6fc06b81010fe9 0x99437140d78602 0x1f1c24e456d823a) (w 0x254a24ec54b0cc6 0x15de2ae859705ee 0x114a2bdc6610b19 0x59a09cc2730272)) (q (w 0x16560a6858580aa 0x11aa2d9c055109d 0x4d424044e989d2 0x16402b448184e6) (w 0xc7424c4057819e 0x1e3423c878680b3 0x7dc0fa81e6819f 0x51410241f781d2)))) (q (q (q (w 0x816109821b0382 0x13a20c8c4b90321 0x226224cc17d1146 0x87c0ae44e984d6) (w 0x4bc436415d8a52 0x160425c817c8b6f 0x15f42948561134e 0xa1626e82848973)) (q (w 0x84c10d84e30e69 0x205c4f783e28437 0x11f437944dd8212 0x170e27688ae8b73) (w 0x1f92133c56104cd 0x1d2a2e2c9d10a2a 0x99c2c042d185a2 0x170a133c2130afa))) (q (q (w 0x7d410e45778aee 0xb4616885788b87 0x99a2e8c0ff0d11 0x132c53542678776) (w 0x8dc52a88888777 0xc5402d82dc8997 0x12f625e826b0786 0xe722edc1cf0d9d)) (q (w 0x1694405439d8912 0x16f629b85bc8bbf 0x10ca28ec5a50a39 0x48c2b644338222) (w 0x1662d280588adb 0x2022142c4830509 0x11e448945f98816 0x6b62a481ac8c1b))))) (q (q (q (q (w 0x1230cc5490f7d 0x9c0444005804e 0x30e39680c28113 0xd62260c59f0981) (w 0x270c1a1435992e6 0x86e2cf821a8687 0x6ea317c53f0e0d 0x73c4da41bb86d2)) (q (w 0x19860b6891c8c9f 0xeea08ac4910229 0x25cc3ca43bb8926 0x10362a4840c8ce7) (w 0x20a212ac5a504a9 0x5cc330467d8432 0x13762d284dc82e7 0x20fa330c32713a1))) (q (q (w 0x15040dd42318462 0x15063be87870d32 0x17141a082450af5 0x15ee02a827a848b) (w 0x15e22e2c3eb0a21 0x14b40f7468185a6 0x1a1e02082a48d0b 0x157411c82310db9)) (q (w 0xb6440142318b3e 0xb6600e89348473 0x7416342c98592 0xba4164401d926a) (w 0x15dc0fa823a858f 0x9f4002423b82ea 0xf6c193889511fe 0x1f1c22c858c800b)))) (q (q (q (w 0x59a164c6130fc6 0x8443c580e9028a 0x1e2c1a1469d9076 0xb1e163801c8687) (w 0x1e02350c28d04b5 0x6462cf86dd0322 0x12ee07484bb0931 0x1c0c36381910e35)) (q (w 0x31e06383808323 0x1e6a0c8c1910149 0x1c4235cc79108ee 0x64435dc70f08ee) (w 0x203c3be41918002 0x12be08484ae8d7f 0x131c0f782210b19 0x9e4236846f0a62))) (q (q (w 0xf6c1ad87c7112a 0x1a240bb80a08d87 0x1c3436186131426 0x11cc1b583270d8e) (w 0x79a0bbc14d0002 0x3a406a81d503f6 0x4fc01180210426 0x180430281670316)) (q (w 0x1cf402a86890706 0x1b0c07c8613115a 0x1b1c38686a707b6 0x5340008473064e) (w 0x2940c8870302ee 0x35626e802186d6 0x29419b83510039 0x35401081910b06))))))) (q (q (q (q (q (q (w 0x1c0a00ec0010d76 0x4d4279856d0142 0x7425880a50b72 0x3562db83e48043) (w 0x11cc38d80550e06 0x13cc00e856d0002 0x11642da4177814a 0x81426f8383048a)) (q (w 0x151c19381bb0d12 0x13cc2b684730a76 0xfb402a870d07b6 0xdac00e81770962) (w 0x29400080210e22 0x184c1ad80048323 0x1a245098087010a 0x1072002c0d90206))) (q (q (w 0x1a22042c3db0592 0xe0c1ca857f040a 0x143538229010a 0x64404188bd01da) (w 0x11cc193805502ba 0xdac0bb84f30ada 0x8438883ed0e1a 0x29400e84b10002)) (q (w 0x149c1f140058e06 0x14240e0826700ee 0x142d2831d00b2 0x11cc00e84b10ada) (w 0x1627980a50002 0x1cd417b837d1175 0x167c36d87a70982 0xdf44a1401d9352)))) (q (q (q (w 0x1e9c260873505ee 0x26a400e84770db2 0x10fc35c89490b3e 0xd6200ec1cf03b6) (w 0x2742010c605012e 0x1c9435489d701f2 0xdac19382310a76 0x15742cf8a1b07a2)) (q (w 0x48c2354077800a 0x136c03b8085823e 0x1400e84730e66 0x1cca03bc001014a) (w 0x40528005003a 0xd0c02a8604810f 0x20c00280a502bb 0x1dc04384db010a))) (q (q (w 0x744cc800108e6 0x7600280a50002 0x1403bc1db0149 0x1a2c02a8020810b) (w 0x294392853b0376 0x86042801d000a 0x14052897302b9 0x1a5a010c0210106)) (q (w 0x6ec4f4854108ee 0x21600086bf0a76 0x20c4b980550d39 0x140528473010a) (w 0x26640008021003a 0x2941cd80010042 0x258c0be401d800a 0x11dc36d40218f16))))) (q (q (q (q (w 0x136c23540858db2 0x21e08f81230dce 0xb1a0bbc4730b65 0xd440bb85a5095e) (w 0x140528001066e 0x2412f4191803a 0x23ac12a800f0026 0x9941d383b70a52)) (q (w 0x644099856d0a1e 0x13cc002801d0b4a 0x24f40674005814a 0x40028936803b) (w 0x1400e80a503b6 0x1400089390002 0x14c40ea8498819f 0x6460a6878103ce))) (q (q (w 0x1b1c0c882cd0b09 0x1c5c23c87108377 0x87c17a81ba840b 0x10f40b189d9029a) (w 0x33c002800108e6 0x140008205014a 0x11cc2bd40058e06 0x29406780050002)) (q (w 0x15743a387c4800b 0x10f423f887a819f 0x6960d2817c8377 0x84e21e813504e9) (w 0x88426387bd03dd 0x1b0c29087b10b0e 0x1fda118c7c707b6 0x27f2122c25f04b6)))) (q (q (q (w 0x9562968533128e 0x80e10182090bb1 0x12dc4b2852b0895 0x152c0a682308413) (w 0xeac1de88a88463 0x1634471835484cb 0x18403742678f62 0x12e40fb859480c3)) (q (w 0x16941d98485029a 0x16941d9881680df 0x9d60ab81ec83ef 0xeac163c32d0691) (w 0xaf419685348593 0x1bda090c1210246 0xb541a742cd8abe 0xdf62ae87c50e96))) (q (q (w 0x296a1cdc3070549 0xa421dec6cd0e7e 0xef4399806f12de 0x28cc4378269027e) (w 0x123c50b87c1126a 0x1be1d98351063a 0x138c4af832d0fb1 0x70424784710bbe)) (q (w 0xef61d9895b0042 0xd2c04782c104b5 0x28cc208813f065a 0x1f02225c1090f82) (w 0x11ae1d98a1705e6 0x11c61d9809f06f9 0x8ec0a781cb02bd 0x9740888175027e)))))) (q (q (q (q (q (w 0x26404e808f015a 0xffc1be89170872 0x157416880cf101a 0x170c0f488710766) (w 0x11c412a837d0132 0x2b61d980cf101a 0x15da0e5c2bd04b9 0x33c06885c302ea)) (q (w 0x82067c3b3101a 0x27c0cc402192b6 0x107428b85be82eb 0xd3a0ccc36d0a8e) (w 0xe2439e423b8132 0x274347425587a6 0xe2604f869c869f 0xf4e02a88230169))) (q (q (w 0x9bc02a848d054d 0x2594519894087ff 0x6660cc88a90706 0x19d224cc2bb1289) (w 0x25e4418830100d6 0x4940c3827902be 0x174c22484450d56 0xa40a582a904c2)) (q (w 0x95421d89870692 0x204c38889410d1e 0x2d405080b7011e 0x1c0c38986c70e1e) (w 0x186c32187b3004e 0x151c1b6854f0c96 0x1544108a3300aa 0x192c30d841f0586)))) (q (q (q (w 0x15a433184990a9e 0x2941b68547000a 0x1ae24c854e8053 0xdb42a380290c82) (w 0x21440354029814a 0xa41c1873d0c2e 0xa6052836d0a8e 0x9e417681990e05)) (q (w 0xb24151827b0b66 0xffc1378a3f091a 0xa6052802900aa 0x29401480ed120d) (w 0x1a8c04f83428053 0x73c0b9406b8d4e 0x1ae35486a700d6 0x20ba0afc52f09d1))) (q (q (w 0x23c40f868f046e 0x15405a809f013a 0xf44052800500d6 0x2d2035c02907ba) (w 0xf6c03580550ed6 0xa605280050052 0x1ae099826f1475 0x19020b9c5390a9d)) (q (w 0x1a841514199893a 0x84c02a8a3f04de 0x4760dd811d04f7 0x11dc052806b0e4d) (w 0x572035c7030052 0x294394809f0b66 0x1ac381802908e6 0x24e413787fe80d7))))) (q (q (q (q (w 0x294381806b0f5a 0x57c4b2406b8052 0xa8c1768291001e 0x9bc02a83ff0592) (w 0x57e239801d02bb 0x286109856d0141 0x1541c486bb0051 0x2140358473014a)) (q (w 0xd440ae40858052 0x294042802908e6 0x6ee16d8112810b 0x28cc09688bd0782) (w 0x14c122850b013a 0x5c40bb804300aa 0x53401484730826 0x76c052806b010a))) (q (q (w 0x284052806b010a 0x11cc05284f3010a 0x57a035c06b0052 0x1ac01480a506a2) (w 0x29415d8936810b 0x21408e806b0052 0xa6052802908e6 0xcb434382870821)) (q (w 0x1f6408486d10d9a 0x285c40b831d013e 0x822035c5a50766 0x27c3a640858766) (w 0xb4406784388143 0x15742d0837d08e2 0xcb420240cf8766 0x57e3a88a86825b)))) (q (q (q (w 0xa439281750e19 0x5de0848a4482eb 0x1be2d2846b00dd 0x1bc2d2846b0779) (w 0x15744ef812080df 0x1694235806f0dce 0x285c07387c08243 0x34035844a81cf)) (q (w 0x1f04073886f050e 0xecc247831d142e 0xd44006c1f70b4a 0x2940908583014a) (w 0x1dac3ca406b82ea 0x33c39986e70e36 0x33e0358175000a 0x48635481770e05))) (q (q (w 0x1ab4351808f0da1 0x4844178a3314de 0x4861d982210452 0x14cc130895104ad) (w 0x1c0c05087d90aea 0x57a050c5390766 0x7b448388cb0222 0x154519882100aa)) (q (w 0x19940a087b30142 0xfac1e985c50c62 0x160c1d9800501b2 0x208435340a18876) (w 0x484050805514de 0x2d404f870e8143 0x1ac06780a100aa 0x39a035c175014a)))))))))) (q (q (q (w 0x21450b800d0e7e 0xecc035801d0b4a 0x36052835102ea 0x1ae18383130011) (w 0x153a042c48d02b9 0x212050c5470332 0x36052800d06a2 0x1c42042c5a10159)) (q (w 0x3405280551042 0x1c940ed870c815b 0xa60568029014a 0x160c042808700dd) (w 0x872037c029015a 0x157c225857d02f2 0x1f04179841110de 0x285c257851d063a))) (q (w 0x2161d985a503ee 0x21e29784870d89 0x1bc042813d0e05 0x2b41a880a5090e) (w 0x6f8052 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(2,16979255381),(4,119860593524869),(5,954862087519248519),(6,1139537163856961623),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1310853),(14,131956832239721),(16,77380587593326032837787810),(19,67),(20,139103255044183),(21,886453928529973984460240633879),(30,1085495066833854599),(33,1040456870329131143),(35,8560068465856640852101),(41,132502493905041),(43,3166850113202627106908418604445470220431294481),(44,1139543212245655728),(48,62870046294216368882516103),(49,72845455265533977341075596),(50,67102983767833649421090950),(52,113260906135695),(53,132505782591621),(55,1139536064345964631),(59,15503646901),(60,9372026980363983577257),(61,7342691439533838475398),(67,127007754363015),(68,126113435359428612),(72,968373436358566035),(80,3711995429301252375588068192354391),(81,7859128224801036189853),(82,168),(83,107603142224867673034735652),(84,108205613125040442998349928),(85,70126220951324678992216199),(86,139103657697367),(94,140202833797318),(97,77075699505508196780597405),(99,75566055071195379099197599),(102,127005875388551),(106,631422266376496396738885861512),(107,34156213156237184156237841),(114,940945655644529074519124279397),(116,1085469776657326242),(130,1031427681043259561),(138,279807395833728110513388732462),(139,881501563836135678651706933252),(140,161631296610310),(141,12080898144),(142,1044962122512638121),(148,519972560421519405021911862392804667146284),(150,9408830389920711565469),(156,1044961022799421573),(157,810742502202318980),(158,1144046262251085993),(159,1026919682631049348),(161,554659404806723919120503537800),(170,77078319244940828349309135),(171,1035923583082487942),(172,1035927981531652230),(177,1040457421293019305),(181,1643872141999194156),(184,127005875314835),(185,1693418338057494616),(189,1148557008301703358),(190,102266259734690),(193,500916249433740747871160036878566971506754),(194,107598678058756990325727277),(200,77077581330114941900103842),(201,824257699868885124),(210,860289795288826018),(211,119860593524918),(213,1616857145197527128),(214,38388006967746293205024816),(216,8458052038247732569181269674049613),(218,15100968988),(221,554652452302525380405027373200),(225,981901280825409620),(226,123709354033357),(229,65894242622850078675615876),(230,1468220762757849127),(235,314474553264177512983009214495),(237,127005875413161),(248,14093884494344268259387),(249,1711436585663037499),(255,4686036001856561020990),(257,1819512527667970077),(258,131956831846505),(259,14020088509750529450013),(261,2535563670948496279326199804018734),(266,1134987379641188476),(269,77078356138405333248000157),(271,9335097462319832473769),(277,14093884494344268242975),(278,860288145685758111),(279,9408924972107942928520),(280,8377209640308586653791743034196055),(281,13614260143428863828028),(284,9445881522749269713084),(285,120960574849181),(286,108203399286036679835312166),(288,4686035998007800537158),(290,574474000446768720772995268740),(295,99515802632276),(296,1040453574143000708),(297,8892375605650314879142),(298,12986944727088997072925),(300,887298196832829572),(301,896305396087570564),(302,950348591616016516),(303,124804368744580),(305,139100368961693),(306,1139532216055480500),(307,520008285837809994842003416201910221987902),(314,8486358058452586397830),(315,1026937276964839556),(317,8560329707623531487394),(319,126034354072504369630814285),(320,14093884496544566927422),(322,132506655146191),(327,8560329705974398263431),(328,1035945575865442438),(342,923326993851793540),(344,14295302277),(345,932334193106534532),(347,309519165702405850142901272593),(348,986377388634980484),(350,119860593524899),(352,1085491216597155975),(353,12986944728738331992096),(355,120960977641668),(356,139102919499972),(357,100617462030471),(358,9445872508951536042203),(360,77380587633869427754893521),(364,132506252025989),(371,59157136470735449790956971178919829536),(372,1139536611954204834),(373,815247201072857245),(380,968389929234333830),(382,123314603042287727034376258),(383,106389641527145573804253216),(385,101553901355195060925857825),(404,102762974748767778006278212),(413,111225344864161882049978405),(415,12544200349672429617172),(418,1842030525603495980),(423,959365686676832390),(427,12617996333166656798742),(428,815247201408360596),(429,3383639),(441,13577312604388730724400),(447,100617059377311),(454,124825944802264998271033414),(461,1085495067438268552),(462,132506520756388),(465,824257699801710622),(477,279808000370424893023302664236),(483,633902378470293655521213210786),(484,1135030266232471708),(487,292188911957478236201142583328),(490,106390158035981287140532256),(491,106389051204313617334009887),(497,1139534415615606964),(498,1148518521837527202),(499,8560325195776425787526),(500,108207678930658481849278534),(502,129757741392005),(505,1013432525396541470),(511,125908377272489),(518,945894393560867997995703713830),(525,77077913376037157805039778),(529,140200014946476),(535,12282405030),(537,123709958094993),(543,15436906723),(550,9335178533710396661980),(551,1085497268072390852),(557,12986944727638820446239),(576,127008962322565),(589,7342628397935618048132),(591,1035927981732978822),(594,1720444884563640379),(598,13429788193594314162220),(605,2854842513474000280329566383196065650500247714),(606,1139536613564719249),(609,1135039063399170220),(610,633901471333153050184327495884),(613,631424986754742959874925396127),(620,1720444884831944766),(626,77077581330114941900079266),(627,1148545463832297679),(628,1139538264443338957),(629,1144046262788341966),(630,1080995317645164718),(631,1144046262788145326),(632,1144045712428351662),(641,127008962322567),(648,14093884491596093440031),(653,4612154443372075573308),(654,139104395993245),(657,9408979014206442307691),(685,77380587570808034231074973),(706,127555161366694),(710,1720444884026638398),(711,76473265944715673285705885),(726,99516540919941),(727,841834289141892124979079913492),(728,14352044320389790793794),(732,1085497268072390820),(733,126035128795223068785541180),(734,1711437685778645084),(736,12148015251),(737,860291444757594268),(738,14093884491596093382687),(740,3547421),(741,3547423),(742,3252517),(743,3252519),(744,98966516277281),(746,18611342099260499994968268333337944110),(747,3910970977696532979718),(749,125906363785349),(750,14794766178158820032578),(751,9335137996365679403184),(755,3547457),(756,3252551),(757,287233524764600933984861028383),(758,32040223973969267557703701),(759,3318097),(760,14942340130748496445506),(761,292188912178870696331033903142),(762,14610298737421724516418),(763,80273342496875),(764,77078356138419626764943519),(765,1026900988382969956),(766,1044935730676441223),(767,954843394345042004),(769,3481969),(771,1080989267109322861),(773,309521886338924840862032855069),(774,13577375657532561612848),(775,14362787959),(776,1134987379439861884),(780,14093884498193834369086),(781,3514721),(782,968383332164452484),(783,2393611566755661719966959632908317),(784,3449189),(785,3481957),(786,3121511),(788,3449191),(789,3481959),(791,126035128817741066922393660),(792,38387564200851427920691238),(793,1143994578694602878),(796,1139534964968611987),(797,9298019300196190748820),(798,1080944183911415920),(799,963850593599782998),(802,14899929235),(803,1139534415078768788),(807,77380661434346622716108958),(808,1035908187637710950),(810,99517749108884),(811,1008886589873487968),(814,125359158239381),(816,2352999702804366491169161411297300),(817,3383655),(823,9335052399928568316011),(824,657604719426961424),(825,139650259132564),(828,37783101318059662709923844),(830,139100368904339),(831,1157564204535644256),(832,9445872513899808006341),(834,138001461469350),(838,314474552895283167754157989920),(839,98965845491844),(845,138548398243964),(850,8892375604550803300525),(854,711649014467035166),(860,1144040764491153513),(861,126459139489897),(862,15100780692),(864,125908511531156),(868,14093884498193632993367),(872,9335065928322052685958),(880,15100797076),(886,37783285803520846971207748),(887,1085493419378909320),(888,2576175540340953888138649257287712),(893,1153061708313116795),(894,9335178524913900683425),(910,123707206213789),(911,132506520920197),(918,851279847053607069),(923,14020088513050473963580),(924,77380587633858430155210914),(926,12986944728738600509472),(927,1148541615004549255),(928,140202431144134),(930,99517749108869),(932,130857387729111),(937,1085494517078286505),(938,125906229469331),(940,1148518522240204962),(941,123159665344601),(942,12752183477),(946,76171182117838041390874820),(950,14093884498194169839678),(954,105015844151461),(960,1148522920622260386),(965,1139514621721690274),(977,1148518522441531554),(979,77078356138423475190014114),(982,131956831862889),(983,103367511432038939215175702),(985,3416421),(986,13171484234767120597040),(987,3416445),(989,2535603292888878138225496202870816),(992,132506252263593),(993,15302557813),(995,3383679),(996,3137917),(997,38388006981251043833643039),(998,15101255887),(1000,2576175539736601708340871393149008),(1001,15100797064),(1002,108203214782563847118823494),(1003,3137913),(1004,120960574963893),(1005,14899962071),(1011,117110136438931),(1012,12986944728738264907808),(1015,140200014921887),(1016,3416405),(1020,1044962122311327910),(1021,15503909074),(1022,123709488251039),(1024,120960574963917),(1026,104466155495590),(1027,140202162249863),(1032,12581242465404114894908),(1033,9999908892),(1034,120960574922900),(1036,4103816276144165773997616754870209056508084256),(1037,1044962122310688903),(1038,14093884496544566927454),(1039,12215033940),(1042,1139536614907371733),(1043,100617260703879),(1045,14430027955),(1047,104465886945415),(1050,140202162667679),(1051,87421711712392),(1052,139102651064477),(1053,103366375415956),(1054,127557107761288),(1056,9445872508949925167261),(1058,8043748802220791185540),(1061,77380144830940816776732848),(1064,3449209),(1065,8560316187477793742984),(1066,1148550411231920335),(1067,123705595429000),(1068,123709488152735),(1069,14093884494344469831742),(1070,122060220588198),(1071,9335052421375286984858),(1072,1720444885033213983),(1073,1144045712428294318),(1074,77380144857964063808397509),(1075,631421964144834319801950273672),(1076,125909182636167),(1079,77380587593332631719485609),(1080,163),(1081,4686036001856426803260),(1082,100617260630151),(1083,1114133),(1086,1017933926403367090),(1088,1148557009174143198),(1089,122060220457095),(1093,1612345298226036774),(1094,14130777986341454708796),(1095,77380661434346623051677854),(1096,100617461989524),(1097,103366375415972),(1099,1139531116677685405),(1101,1441255788768526368),(1103,2576168112700238546999185020272672),(1105,1040433780048076967),(1106,1711506404651393116),(1108,119860593524916),(1110,12986944728738130296861),(1112,819740900598718549),(1113,123155906789524),(1114,1148548761762881695),(1115,314470321470415540720478142508),(1116,14899929301),(1119,11806425148020893155345),(1121,8302025743298779676831),(1122,118211795779732),(1123,1044962121102721159),(1124,3137895),(1126,999917325514866823),(1127,123709756727494),(1128,968382783818113156),(1129,109413689344135),(1131,1080990366486749295),(1132,10738704517),(1133,8486452634044358475910),(1134,11208491143),(1135,63477898215840277688793395428265082942),(1136,139650191056927),(1139,1724943536254419032),(1140,16913170549),(1141,9445872513900143747260),(1142,1310855),(1143,117112082825397),(1144,124807187701924),(1145,124806717800596),(1146,118211795779765),(1148,1144019321397559454),(1149,127005875388585),(1150,1612349146651205670),(1153,12282405039),(1155,1384608),(1156,140202833797330),(1157,13208440776058035019846),(1158,12282282047),(1159,12281438247),(1160,824258248953725061),(1162,4686035992510107738141),(1164,1157548814124613768),(1165,38388006850629059836379167),(1167,127008694296791),(1169,309516445471746788331390205984),(1171,14020097521899197399100),(1173,959382179284066437),(1174,138550680191037),(1175,77380661380303427791585442),(1176,1135033560404377661),(1177,140200014946463),(1178,132506252247209),(1179,131956697628777),(1180,131956697645161),(1181,1135039062794535017),(1183,98966516506685),(1184,7785350250756844961924),(1185,1026940575633997924),(1186,15302295669),(1189,1085493419445690537),(1190,9408924972110828724393),(1191,9408924972111030050985),(1193,1153061709319749822),(1194,1139540462862303411),(1195,16846086342),(1196,118209647952019),(1198,2576175540340474259280834415018016),(1200,12752183335),(1203,292188911957505262746709049382),(1204,13577871053491706593360),(1206,107599010140684363347304516),(1207,1044935730206638215),(1208,14020097521898996146236),(1209,12148039828),(1210,118211393142943),(1211,127557309071529),(1212,307042983687519092713074475052),(1213,127008492937429),(1214,1148557009375576286),(1216,1148557009375445182),(1217,107598678076773038438522948),(1219,59490092511740755843565005894603890720),(1220,120960709206164),(1221,1720444884563615838),(1222,210015244501051),(1223,160),(1224,1148550411634622679),(1225,7748752016770491319457928652120096),(1226,2576128491667288936085707345477676),(1227,77380587633869427217891501),(1228,126459139506281),(1229,9408924972660920205478),(1230,1085493417432424617),(1231,14899929267),(1237,981902380337037398),(1238,14430126215),(1240,1044962121573073032),(1241,1085494518219407496),(1243,2576175539736011349473519827648544),(1244,10671497351),(1245,7859209280796557983878),(1246,12987503176741796118560),(1247,12987070831177568550941),(1250,1135007168165814357),(1251,1044949476517675141),(1252,14020088509751603462235),(1253,15503966423),(1254,8560316187477793636484),(1255,127557309087877),(1256,2352999702804366491168061698342932),(1257,77380661420845722727334094),(1258,77380661434356521609445582),(1261,14093884498194169970782),(1264,108203214755541699263078479),(1265,148),(1266,1148550411634622662),(1267,8892402627796626940069),(1268,139100503318685),(1269,9445872508952140120269),(1270,1585320401457291293),(1272,1212549),(1273,12148015237),(1274,14430150791),(1275,307042983687519092713074475045),(1276,32519794234724528482963367466893020315057903927362),(1277,1589835547433304152),(1278,1153060608667254963),(1279,21103847432788343701251629107351101460),(1280,118210789040294),(1281,950348591616041092),(1282,14093884491596093440062),(1283,120960574963781),(1284,125908847091925),(1286,125908847075538),(1287,107598678099293235598630948),(1288,120960574963845),(1289,12987079838376353505309),(1291,1153054010859307228),(1293,9445881521099398504670),(1295,9445881516150522241214),(1296,933445177517486532621052477519),(1298,1384596),(1299,106390084249006641569767455),(1300,9445746397715132317841),(1301,14430126287),(1304,9335137996365948010660),(1305,14765695109),(1307,139102651064525),(1308,1013431976714674336),(1310,2393611569476003082029905316413457),(1311,15369674899),(1312,13872483031964199985240),(1313,77380144857966262831538351),(1315,107598678058758090038738980),(1317,9408852908469007302810),(1318,1153061706366836926),(1319,127557309087913),(1320,1071984270166909094),(1321,111225787599531549473415216),(1323,15503909011),(1324,1085493418707820751),(1326,1085495068646211720),(1327,2393564521407059343750802237030431),(1328,120960709206197),(1329,14295392392),(1330,1819524075560099884),(1331,7342533810797430243462),(1332,117110270763172),(1334,100617059352735),(1335,15100879007),(1338,1044934630695026821),(1339,127557309087889),(1341,118211594215559),(1342,1441256888145936416),(1343,14020097521899197530172),(1344,21104030009139818081447655068085469228),(1345,106390158035981836896362576),(1346,14093884498193834369118),(1349,108205022599515166275854406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710599,get4 s2710599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c04389730da1 0x2b403780a5013e 0x47405240298052 0xa601480ad08fe) (w 0x1be07f81010cd9 0x6bc23382f509d9 0x166c295868506ce 0x1dc38940858b32)) (q (w 0xa24243846c80ef 0x1e4c03b872a810f 0x33e02582b0815b 0x2894531809d0bed) (w 0xcac4d686f900aa 0x39e3b9836f0ec6 0x234c2fb87450e25 0x2f432286df0eb2))) (q (q (w 0x486484853307ee 0x1dcc073877f0e56 0x85c47840e78f4a 0x73c3d181370a6a) (w 0x1c4c3c4855d0656 0x14ec29c87a10ec6 0x17da0aec6df0a6e 0x1ce41db800f0012)) (q (w 0x157436f86450fb6 0xbd411a83f712a6 0xfdc44085a112a6 0xf1c0f6415f817a) (w 0x148c3c441758aba 0x50422f88fd08f2 0x125424986df02ea 0x198c30d89bd0a8a)))) (q (q (q (w 0x1e220bac6410c96 0x29423b871305d2 0x15140ae81750a9e 0x1adc07c83d10dbe) (w 0x5042f941758816 0x7b42a2815d08f2 0x5d42cf85930f3a 0x28020bac4950926)) (q (w 0x1be422e80a904f2 0x1254249879d08f2 0x2a632086630a8a 0x1b7c05487a70e25) (w 0x19bc38940a98e56 0x574054854f08f2 0x1cac3d281750a8a 0x2a40af877e8153))) (q (q (w 0x2292054c72b0f4a 0x5041c984650c4a 0xd9442e876304f2 0x1e8424a84931172) (w 0x2984389415f8a8a 0x1eec1c183930ec6 0x1adc24b849101f2 0x5740af83d10816)) (q (w 0x2a4090877f0f42 0x1cac3d280ad01ce 0x1d7438940a98ee6 0x234401282a2815b) (w 0x11cc37c8a2500aa 0x124c232845f04f2 0x73c38940e7892a 0x39e073814103d6))))) (q (q (q (q (w 0x18a407380770f25 0x2b411085890cce 0x1cac2a18493092e 0x2b624780a480ef) (w 0x1632073c9cf04b1 0x1dc05441218452 0x13c44f340778ee6 0x2a60b682ab0626)) (q (w 0xd520aec2890e21 0x57e4f082e30a4a 0xb420bac5a113a9 0xe9c2af831d141a) (w 0x8443854177865a 0xba40524179800a 0x265c0bc821d0333 0x1f6c36a857d05a2))) (q (q (w 0x10d42af82af021a 0xe9c218831d000a 0xb440cc870882f3 0xc740bb86d30abe) (w 0x5de0bc83a70862 0x5e638480050e15 0x66601480050bfd 0x260a0fbc28306bd)) (q (w 0xfd40fb42098f66 0x26ac00281c283ef 0x8761fa8a288427 0x1c2211ac3ef02ed) (w 0x14542b942578a76 0x133c2c642a98ae2 0xeb409642b187be 0xaee11681e8825b)))) (q (q (q (w 0x19d20bdc3f702f5 0x1439042db80a2 0x204c0ef42e98e46 0x9121a1c201041a) (w 0x5340b2896f0092 0x2640dd437d82e2 0x23b405a812f00da 0xf9c01b896f0bfa)) (q (w 0x9bc13d83ff0546 0xa9a0ddc055091a 0x1340b48507004a 0x47c091846c809b) (w 0x22a2091c6d50512 0x39a13dc4070802 0xa2452b829d14f6 0x1c2c014817881cf))) (q (q (w 0xece25885b88713 0x2921dec3f71101 0xdbc2d743c1890e 0x167c47543c78a76) (w 0xee451c43d38aba 0xf9e28d834087bf 0x73622f81cd08b9 0x13f21c3c3871391)) (q (w 0x11d426485530466 0x14ec1f342338946 0xec41d282bc87cf 0x10162058366857b) (w 0xd8a1c5c38b0add 0x21c4225c25d04b6 0x17d42f481cc88cb 0x11ec3b2894288cf)))))) (q (q (q (q (q (w 0x17fa235c4f308e6 0x664235800111de 0x26ac12e825904be 0xab415982b908ca) (w 0x11a20ccc68f10e2 0x14a42b185650976 0x168c50d84db090a 0x5de2d0817688d7)) (q (w 0x29439189110e15 0x23404d863e88e3 0x1c2c04d84708923 0x125604f81de88e3) (w 0x11c431f808d1449 0x294391870b0596 0x125e1b4845a88e3 0xd9224cc4030fb5))) (q (q (w 0x279a24ec2f505ee 0xf3a257c16d10c6 0xfbc3ed44b981fe 0xcbc049834a8977) (w 0x8c03e825a8127 0x13061ed89b680fb 0x22267c2ef0645 0x228a26ec8450506)) (q (w 0x87c043868f0c72 0x81421e8481051e 0x21e23989370dd2 0x22a20bcc4f302f2) (w 0xa3e1ba82ef059e 0xc3618c830d1151 0x7a435385330ff9 0x7ba18cc2210452)))) (q (q (q (w 0x11740a082791056 0x884318437588be 0xf44299814103d2 0x117e1b283631402) (w 0x119e17f898708cd 0x22a2187c30f1151 0xc32185c30b062e 0xc5e21a843907de)) (q (w 0xea410e83b91151 0x1c3a087c10f062e 0x604507421d87fe 0x60629c84a70c1a) (w 0xc5e1c9853f0cc1 0x9e4144890b0e21 0xee6189884a8753 0xa7221cc4b3089d))) (q (q (w 0x113e4bd8289051e 0x12ce14e828f06c9 0x4d41f6850502d1 0xa644548a3f0572) (w 0xa2c52c86c70626 0xffc1378a090966 0x282422782050dd2 0x1aea09ac47304de)) (q (w 0x4d619581350ff6 0xe2214cc27b06c1 0xbb4147844f86ca 0xe24147836085db) (w 0xbb416788a906ee 0x1c443fd870a85db 0x1ba2259c5450a8e 0x154117416382c6))))) (q (q (q (q (w 0x8be49b86bb0dd2 0x64412280470645 0x1ba44a7814d02e2 0x11cc3638163051a) (w 0x1ba2023c2cf045e 0x8bc02382050836 0x222023c4730d8e 0xd543d78017005a)) (q (w 0x1fc41ad8341067a 0xf6c20c86150c26 0xd84385402d864e 0xbec023871b005a) (w 0x1c6429b828f0706 0x32c386836f05da 0xad41bb87030966 0xbb41e482cf078a))) (q (q (w 0x10ac4c7402d8e12 0x247c454402d805a 0xc144544047860a 0xb4044c2cf074a) (w 0x9bc21e876482c7 0x26ea0c8c473126e 0x1541a68143011e 0x50e19682b50d8e)) (q (w 0x1c0c4a682310e35 0x19d407e84210c26 0xdb41c183ad0d12 0x20412c43238e1a) (w 0xcb43638271068e 0x10c191853106f6 0x58c0c88321023a 0x11cc01681350e16)))) (q (q (q (w 0x50c17d82cf05da 0xc84239811d0086 0x58c17682cf0322 0x1c0a021c0a5005a) (w 0x10c35d86e90376 0xb409a81630d8e 0xc1c0c882048087 0xb3c01680431152)) (q (w 0x4041e7402d85da 0xc24386867506da 0xe0c17d88a9060a 0xbb438c8537059e) (w 0x25ec3858547005a 0xdb425c4043851e 0xe941d6870d0d12 0x25ec38585470086))) (q (q (w 0x14dc147838305f6 0x10e1768719005a 0xa241e2837706bd 0x1c24000870b008e) (w 0xbb4167828f0086 0xa3c45c4043805a 0xdb41b7870b0e12 0x11c044870c808f)) (q (w 0x2261bb83608103 0x438583051152 0x11c38680810e12 0x11e01682cf051e) (w 0xa3c363808909b9 0x2061478365059e 0x132a005c00b1199 0xf2c07686a706f2))))))) (q (q (q (q (q (q (w 0xe0c20983cf0bd6 0x13cc38885450a6e 0x293445440898e32 0x15bc17886fa823b) (w 0xed41d2893f1152 0xb3c14783830852 0x20438580010e12 0xb42a786430f6e)) (q (w 0xbb438c8537008e 0x50e02187110a8a 0x1a9c1d682370239 0x1c342d585eb0112) (w 0xbec27987030286 0x14dc167828f0706 0x11c02182ed0e32 0x20438580010e12))) (q (q (w 0x4b41874089805a 0x3fc35386750d12 0xbec1e785eb0202 0x151429b82cf0706) (w 0x1c2402380430e22 0xb4040870b0002 0xbb438c80890e2e 0x4b61d2830a823b)) (q (w 0x1c5c096811d0e19 0x1c2c00087090112 0x2652044c02d0102 0x207425484ff0372) (w 0x1c5c46b82070cea 0xe940968689061a 0x624541870d076a 0x1f1c30d86030b7a)))) (q (q (q (w 0x190432586490f6e 0x154c439854f0c86 0x438480890e36 0x151402380810e16) (w 0x14dc01680430e22 0x1c4c38282ed0e32 0x19d2016c38305f6 0x2832021c70f056e)) (q (w 0x1c3c023c32d005a 0x1a22040c7090946 0x1bb407f82610476 0xbec29b802d079e) (w 0xdb414c870a8113 0x11c387843b0112 0x11e42a2832d055e 0x98411d893e808f))) (q (q (w 0x1ecc3db89830552 0x19d40df85010c6e 0x1c34506831f0e1e 0x14dc3e8871b008e) (w 0xcb401682fb08f2 0x1c3a023c0810e12 0xeea040c475141a 0x140427d81bd03e6)) (q (w 0x1ecc31186370cb6 0x14f425184751306 0xd2413782610e1e 0xbec382870d072e) (w 0x2261968371005a 0x128c4c181bf0f69 0xc7c38786750a7a 0x47601682fb141a))))) (q (q (q (q (w 0xb419682c704c2 0xcb401680890102 0xb4503811c8103 0x204023408988f2) (w 0x1f1c46f40478e12 0xd82040c4c90cc6 0x4761c4832d07de 0x157c2d48a0905a1)) (q (w 0xe24279802d023a 0xb241498740823b 0x11c38c8389023a 0xd9438540478e12) (w 0x1234021411d8002 0x7a446d81110442 0xc4413682a7016e 0x14cc198804b09ba))) (q (q (w 0x1c0c32283610332 0xe7c10686c701e2 0x438583f70516 0x42417c88348087) (w 0xa2c36380430d4e 0x202021c0010e16 0x249c32987030632 0x14dc13c80430e36)) (q (w 0x4385839f041a 0x2a12021c7110a8a 0x2f41e8871b111a 0x83429b804306ca) (w 0x1c44000870b073e 0x4b640883e68087 0xa0c2b7855113a5 0x1c6c321811d0f6e)))) (q (q (q (w 0x248c439854f07a2 0x1c342d580ff06de 0x13cc38885450086 0x438585370ad2) (w 0x248a021c20d073e 0x3fc1b7811d07a2 0x10c144839f041a 0x29208ec0010e16)) (q (w 0x1c3438180bd027a 0x13cc0218289023a 0x292021c0010e16 0x1fec388411d87fe) (w 0x27423241438a8a 0x1544d68a63144a 0x58e385832b014a 0x1c5a0c4c3d106c9))) (q (q (w 0x2da023c711008e 0x100c02383210226 0x9a414d88a907de 0xbbc1a583490132) (w 0xcdc01687fb06ca 0x13dc4fb40478656 0xd2413084450892 0x107416182e50706)) (q (w 0x4d434480f3083e 0x1c3c38288390656 0x3ce38c8389128a 0x25e425684d702d5) (w 0xac4268811482d7 0x1114224818702d6 0x5ae2478976822b 0xe0435380c50d11)))))) (q (q (q (q (q (w 0x10841e883e1072a 0x1a9a062c36f083e 0x61e07b83650806 0xe2419887fb0711) (w 0xa944e6806b0323 0x4d4043847300aa 0x1aec1c482890dd2 0xc1c16688a88373)) (q (w 0x11cc1dc8513005a 0xe2404381b90962 0x28940688112837b 0x2941b08403120e) (w 0x22a4198855f0afe 0xb418983070642 0x6e404380590962 0xf8409040d18712))) (q (q (w 0x6bc2c286e88243 0xad40c881f389e2 0x34428681bd0b3e 0xe2404381b90962) (w 0xccc4a0419188e6 0x12c41f686c706ce 0x1c0c0dc8389010e 0x137445482f70dd2)) (q (w 0x34428686c70322 0xe2404381b90962 0x10f40f9419188e6 0x14340c882ab09d2) (w 0x11cc0de859f01a2 0xe2404381b90962 0x100c20488a881a3 0x12c41f686e88323)))) (q (q (q (w 0x6f61c480870372 0x8d20f9c26b1151 0x81e1c4870d0cfe 0xedc36384dd0f81) (w 0x5e43868207089a 0x1ba40748561026a 0xe2404386c70372 0x56c0f5413581a2)) (q (w 0xe6c4544179873a 0x44a0dcc6c709ba 0x241c512868f0116 0x1c0c0ea82bb104e) (w 0x72407481350826 0x3440de86e9038e 0x21e1c486c7010e 0x1a3c04584bb0225))) (q (q (w 0x209c4838a250372 0x12240ea82bb02f2 0x1b1c07481c9038e 0x34c2c740d180aa) (w 0xfb4068870281a7 0x992068c4b10712 0x3a61c48a0914b2 0x1372068c0d10149)) (q (w 0xc8453b84bd112e 0x3fc33a86a70d12 0xe24363810101f2 0x34402c870d0912) (w 0xf4411089fe826b 0x34c32281e90d12 0x4bc38d808300fa 0x23444838a250d1e))))) (q (q (q (q (w 0xfb40b480d5028a 0x2942c280550bfa 0x12c41c486c70e06 0x1c241b782570912) (w 0x34402c870d01d2 0x1d2446b4059826a 0x17b41a0407d898e 0x99450440d1867a)) (q (w 0x105406840d38712 0xbfc23381830a4a 0x119c28f89930b0e 0x9ac14c40d187aa) (w 0x87c097852f08aa 0x29424683e5097e 0x3a61c486c70e06 0x1641c4807d0e36))) (q (q (w 0x4d63e6838880fb 0x10f423f81af08d9 0x5e627584ef0512 0x15415384bb03e5) (w 0x60e1c480a5091a 0x6be36384bb09b9 0xc440d788cf1151 0x4d61c481350306)) (q (w 0x13740cc8041053d 0xeac51f802d013a 0x28243608a3704de 0x4d4386836f0e12) (w 0x16438b83890d8e 0x29dc24686e8826b 0xe240c480d70cea 0x1f402c8717010e)))) (q (q (q (w 0x105c40e4183826a 0x34412384ff0a3e 0x20430d860308ba 0x19243f886630f8e) (w 0x153c32186410c96 0x34c388870904ae 0x1c1413c82830512 0x21c1c483510e26)) (q (w 0x1f402c87170882 0x15a4074871b0a86 0x25a42bc40d1826a 0x22a4324855f0c06) (w 0x95c18483150a9e 0xbec01680470cea 0xe240c4818301ae 0x150c03e8717010e))) (q (q (w 0x1642d481350e36 0x11e38680d101d2 0xfe41ba815d06c9 0x8a428f86a70e06) (w 0x3462c685870442 0x504381899f03dd 0x1c4404084630442 0xd9433182790512)) (q (w 0x198c3e380d107a2 0x209412b854f0c82 0x1c6c2a18135008e 0x16438b807d01d2) (w 0x113a023c0870712 0x6fc27e405987a2 0x10cc16e86750942 0x13743868311076e)))))))) (q (q (q (q (q (q (q (w 0xcc400f802506de 0x191451289410e12 0x1c0c05288b906c2 0x198c31a86410a9e) (w 0x1b1c1e880590752 0x251438780870712 0x1c3200fc543008e 0xd1427f810905fa)) (q (w 0x90c2ac86a7120e 0x263428880a5044e 0x19a40c0858d0b0e 0x198c31587b30c6a) (w 0xa241d487110c4e 0x21c1c487130e0a 0x7c2a180470e1e 0x4f422f8710803f))) (q (q (w 0x13cc023870f014a 0x7c02cc3890b06 0x164381401f8e06 0xe2400f88d70512) (w 0x1684087401f89e6 0x3d438686890cea 0x1661c480f901e2 0xe241958a370531)) (q (w 0xa7c16a868080fb 0xe3432040d186ba 0x1c440b9827901a7 0x21c3fd814306c6) (w 0xdbc1c480470e1e 0x7c38d807d0e12 0x3a601682d081af 0x342087c04b1405)))) (q (q (q (w 0x11c1c4859101d2 0x34c0b941358aba 0x9e414487110a8a 0x22a4087813506ca) (w 0x127406b83330662 0x1c3c04386c7098e 0xdbc1c484f3008e 0x7c38d807d0e12)) (q (w 0x6fc44d881881a7 0x21dc1e340d78602 0x35c33a8a670d12 0x179c3f8861b0c06) (w 0x1934321864b0c92 0x43c388854502e6 0xccc11082890516 0xd842ce8365064a))) (q (q (w 0x11c38780870d8e 0x1c241b783890aba 0x34c00f871b00fa 0x35e0f4870281a7) (w 0x157406881358b26 0x14cc00f871b04f6 0xe24199810f01a6 0x4d407440d18d8e)) (q (w 0x13cc023853301a2 0x7c38d80d30aba 0x19d416d8a6681a3 0x107c45683010d12) (w 0x5cc145864b0c36 0xf44068814306c6 0x21c363836f01a6 0x1f438480470e1e))))) (q (q (q (q (w 0x3461c4801f0e36 0x1f341f181b30e71 0x1c341de817b0b42 0x15741c486c701a2) (w 0x1742068c01f0e36 0x5d4058870d012a 0xa0c144810f0332 0x20d440383650666)) (q (w 0x3b402c86a70816 0x1b1c00f871b01a2 0xd9200fc4f30712 0x23c34740598322) (w 0xb72068ca331312 0x1c0a02ec26d00ba 0x17540c2824d121a 0x1c6c1c2898d0252))) (q (q (w 0xf44205841d083e 0x11840a0819f00ca 0x1f1c30d87d5130e 0x192c2f387b30cc6) (w 0x153c32686430c82 0x230c386836f0202 0x251404387130e0a 0x10ec2a2828304f2)) (q (w 0x11c38782890e22 0x28dc38482bf0cea 0xf0c02e868f0182 0x7c38b8313096e) (w 0xa2c363889709ba 0x27aa02ec1030712 0x1f6c0dc8023009a 0x15451286451282)))) (q (q (q (w 0x1c0c0528361091e 0x7c38b83890d8e 0xc741f184308047 0x7c38b870d0cfe) (w 0x131c1e88022809b 0x19603d885e8047 0xe241b780d10e11 0xd2403284dc80f7)) (q (w 0x1b1c384832b146e 0x1c22032c3890516 0xa0c1b7807b04ca 0x1f52060c3890516) (w 0x13406080230356 0x2514387808707a2 0x15141418279008e 0x8e1c482890e22))) (q (q (w 0x1c241c180651311 0x192c30d88ad083a 0x13407e80c10a9e 0xa0c0238945010e) (w 0xe2414487110a8a 0x3f4060861e80cb 0xfe451b870d0e12 0x1a2401180650322)) (q (w 0x11c4a2808700ba 0xe2414487110a8a 0x3cc38440238cea 0x10ec2b48689115a) (w 0x1761b8870f0e22 0xc02f80bf01b5 0x32c23081190056 0x17d42e385cf00ba)))))) (q (q (q (q (q (w 0x8ac16184d50bba 0x1f1c30d87d5130e 0x192c2e587b30cc6 0xdc432686430c82) (w 0x30407b840f0a9e 0x21c38987050826 0x15141418279128a 0x1c3c14487110876)) (q (w 0x8c3538675008e 0xe2c1838907a2 0x123c437851d0b85 0x16044fe80a501ae) (w 0xc741f184dd096e 0xc386867f040e 0xa0c00f87170d8e 0x21c30f40038712))) (q (q (w 0x1c442a28047128a 0x17606083890512 0x1a24420821b0e05 0x1c3438480f700ba) (w 0x167c1fb827b00fa 0x1b1c1e880030e36 0x19d400f87170712 0xb9a001c0230d4e)) (q (w 0x107c42d88b70baa 0xf84114822b0586 0x131c0cf897d0e36 0x186c3ea898708c2) (w 0x179c3d986630f8e 0x193432186410c96 0x21c38987050a9e 0x9e400f8717128a)))) (q (q (q (w 0xa24388843b0a8a 0x3dc06080470e1e 0xe241418003009a 0xe33a80230d4e) (w 0x1514029814112cd 0x81c2ef84dc8047 0x72401180c10e1a 0x1c3c04386c7091e)) (q (w 0x1c4413c8047128a 0x7c38b80030512 0x292001c0a50712 0x7c38b80030f82) (w 0x43c14f40238e1a 0xd7c454833305a6 0xe2400186c70e82 0x6cc3638739005a))) (q (q (w 0x167c2ae897d1302 0x13638d801f0e2e 0x22b41c1855b0d11 0x153c325861b083a) (w 0x6a426d87110a8a 0x21c363851313d6 0xc4c2cf8047128a 0xdbc00f8717096e)) (q (w 0x8c1c48a370e12 0x9ec35380f9015a 0x1c6c02683d10816 0x8c00f87170712) (w 0x14e0c489ec809b 0x176052848f149d 0xc00f87170626 0x1c0c46880a480bf))))) (q (q (q (q (w 0x1062032c3890006 0xe241c8827f0312 0x186c32180030e1e 0x21c011854f0c96) (w 0x1f62a18047128a 0x1c44130843b0229 0x26cc14f82290242 0x62402586a7131a)) (q (w 0x1c4c382807d00b2 0x7c38b870f0712 0x190c3d983710006 0x1ec2a786410f8e) (w 0x25140438023000e 0x1e2b48543008e 0x1940038a110e11 0x192003c3890662))) (q (q (w 0xe2419887091422 0xdbc4fd80c480b3 0xc8433a818700b2 0x2514043800705f6) (w 0xc00f8717008e 0xe2419880230a86 0x186c02940078abe 0x1a241b7854f0c96)) (q (w 0xe2413283af0e12 0xc0238945010e 0x22a4011804d0a86 0x17c454800700be) (w 0x28ac1c44007809a 0x27e44c1404d800e 0x1384203897c80a7 0x984194805280b3)))) (q (q (q (w 0x1ecc0d8810f053e 0x10ec2a786430fe2 0x1c24388836f0a8a 0x14bc199832b050a) (w 0xb7c183804d064a 0x1c5c0018023000e 0x11c3878945003e 0xe243638705010e)) (q (w 0xec03040038ad2 0x10dc0168434800f 0x8e04e892a803f 0x1a3c04782971189) (w 0xcac01183630066 0xb610486368047 0x27d4531834f0169 0xc38c40238046))) (q (q (w 0x11e04c88568077 0x82a026c3b11151 0x162c4ed81a103e2 0x8a435340538aa6) (w 0xfbc1fa88a880bf 0x2814487840c80c3 0x1ee29b8a7e80cb 0x13f2026c3a50099)) (q (w 0x2242016c475005a 0x1f6211808d026e 0x55442a86ef0799 0xa9414882ab056a) (w 0x23244854087863a 0xb840af40bf8a22 0x1d7c3e18a408183 0x7d40c681a4818b))))))) (q (q (q (q (q (q (w 0x3162a280c481a3 0xe1a069c0ff0c15 0x2a2c0f740d78a7a 0xd841b2853304f2) (w 0xd54292802a81b7 0xae331835b06ae 0x4dc228819703b9 0x3ce19a887c81d3)) (q (w 0x1fc3ae81f51075 0x14d40fe875c80ff 0x1fe0e7843d00fe 0x10f40a880e902f9) (w 0x10bc03f8011039e 0x10f40a980aa8023 0x914052407f839e 0x10f409c801100fe))) (q (q (w 0x66431e401190e2 0x73c2ed80cd00ff 0x19ca008c01108fa 0x2ae0e786550eb2) (w 0x1f4339808d0021 0x1e0440240118022 0x1c24000870a80fb 0x23c04e82b281d3)) (q (w 0x59c0ea8774822b 0xdf402a88fb03da 0x120c1514119890e 0x48612d825900fe) (w 0x4a61348313054d 0x3208cc14d0231 0xfc40bb400d88ae 0x4de24483b8826b)))) (q (q (q (w 0x39a09cc47b02e5 0x153406040e7823e 0x47e1b483168183 0x2aa040c5490101) (w 0x3bc02b40ab92e6 0x35624580d480af 0x293a029c98b00a5 0x423982f305de)) (q (w 0x4344c740ef814a 0x1c6448a81b4827b 0x4bc1f24143800a 0x9ac153412f845e) (w 0xfc411788a90622 0x11cc35381430e36 0x2940778a6f00aa 0x21c03f41518002))) (q (q (w 0x1543aa80110bb6 0xa42008c2cb0e3a 0x54e02a89cd0232 0x54c0048311138d) (w 0x1541f882cb0022 0x13c4262801c8023 0x5140a68427084a 0x2942398a7513e6)) (q (w 0x263c21282a682a7 0x154239815304ee 0x25bc15c4153814a 0x54c3aa85db0266) (w 0x5440088411055e 0x21c4077847314de 0xcdc0008005014a 0x29bc052401186a2))))) (q (q (q (q (w 0xd542dd860882a3 0x20f4153827904c2 0x1ccc1f881a70622 0xe7c0a886a90f96) (w 0x1c0c38e892d0d16 0x151c02a80110e62 0xdac193853b000a 0xf4400080a508e6)) (q (w 0x1204090401181de 0xb043d640ef8a06 0x5a40d180ef02b2 0x11cc3aa813302ca) (w 0x2662077c0a500aa 0x1ccc077893908d6 0x54434586a9122a 0x21c439887030e3a))) (q (q (w 0x400280a50022 0x1ad423b86b28023 0x1e6423b878e81df 0x1ae4165808682a7) (w 0x9e4077815303ae 0x1aec00e871d0f82 0xdac19385470232 0x29bc02a887108e6)) (q (w 0x400280a50022 0x25bc12d408786a2 0x3be2ed87550266 0x15410280d50e35) (w 0x25bc3e0807e82b3 0x176c3aa813301de 0x564097837c81df 0x3bc35381430e36)))) (q (q (q (w 0x11cc0088a6f010e 0x4600080a510e2 0x21e3d484790f31 0x24ba077c26b0871) (w 0x21c43c0412f8f02 0x56643284c48287 0x1fa0aec75306b1 0x143af415f8012)) (q (w 0x11fc139845282e7 0x10f423f87f882eb 0x14014876082ef 0x7544a5817c82f7) (w 0x3434f41838a62 0xf7c26e400d8d22 0x1bfc03c8730830f 0x1e6000893b010e))) (q (q (w 0x25c0e7849b02b9 0x284c34f871914ea 0x8c40a681710c26 0x423983690dca) (w 0x1eac05280110f06 0x4cc4b78610810f 0x1bfc38c85db0eaa 0x4239808702a6)) (q (w 0x184203cc0790e62 0x1c64165809b011a 0x160c34d40878e62 0x1e6052808700f2) (w 0x1f62025c04b0429 0x12a043c32d074a 0x27c05a8a250fce 0x26c046849a8097)))))) (q (q (q (q (q (w 0x23443984153839e 0x26c04686110516 0x12c3b480790ef2 0xccc484404b944a) (w 0x12e02580a482bb 0x45647681150171 0x1b1c2a781bb045d 0x151c00187190a6e)) (q (w 0x204c05a41718e16 0x15400187190732 0x33c0c9418d8dd2 0x1a9c11b882f0fde) (w 0x5c4325861b08b6 0x1c24374818d0e06 0x1c2c1b683510826 0x1ba20b8c7090046))) (q (q (w 0x61403d418d80aa 0x1ee3db87b30956 0xdbc1b681630e11 0xc0407b842082c7) (w 0x8142a2854e81ef 0x24d405241858e22 0x22a4008870904d2 0xfdc1f883fb0e16)) (q (w 0x63437741938e1a 0x474387418d8e12 0x45208ec2a90946 0x1b1c02680a500aa) (w 0x168c38b80430e12 0x1c5a08ac70d003e 0x93445481bf10aa 0x32411081c51496)))) (q (q (q (w 0x2504347816f105e 0x19d4078808f07ca 0x10cc51986a7016a 0x2943818a6f00aa) (w 0x32c363865f0bce 0x285a064c35101d2 0xa5443340cb8b46 0x19c0a580390692)) (q (w 0x23c0b689410d1e 0x28cc02a80b507ca 0x1b1c3818a6f0866 0x9841dd802c8073) (w 0x1cdc25183490aae 0x1c3c4a0871102fe 0x4641f283a1071e 0x4741ff81bf011e))) (q (q (w 0x1541828675016a 0x1c0c01c84331466 0x1c1436380c9014a 0x1a9a016c53709e6) (w 0xbd42624039944e 0x3e41f0889e80cf 0x14453340c98452 0x271a028c3650516)) (q (w 0xa2c26e868f0626 0xd943ed8333021e 0x1bc20b6c6c706c2 0x15341ed824108b2) (w 0xfe402f876c82df 0x1ba202fc54307a2 0x1c3208cc6c70232 0xf441fb840b0072))))) (q (q (q (q (w 0x29416c89408073 0x5fe1b086450d8e 0xfdc38d805f0075 0x2a449a813a80bf) (w 0x12241ce826b0e3e 0x9e41f481588153 0x1f04247816b084e 0x1c3c35d80a5131e)) (q (w 0x199c31480030152 0xfbc030830b00be 0x1c442a2817f07ee 0xf9438d405f8232) (w 0x148413080c9133a 0x289404189d1067e 0x21442a780a50d76 0x289c30a86170fe2))) (q (q (w 0x46438885450d8e 0xe4c07c81630a76 0x17c38680030e32 0xf44056816c80bf) (w 0x15406a405f80be 0x1ba407c816f0e36 0xdac03c86bb0e1a 0x1c2c1c480e90022)) (q (w 0x46438886c700be 0x14433a405f866e 0x3a4363839301ee 0x1c5c0218689066e) (w 0x614325861b040a 0x14602f853b0232 0x14cc24d810d0031 0x1860ae80bd06c2)))) (q (q (q (w 0xe4028870d0d8e 0x14ec0c2864b0c36 0x10c344833701d2 0x46402f82050e2e) (w 0x1c341fb80608073 0x10c344803906de 0x81407487170d8e 0xec19b811900be)) (q (w 0x281413c81888073 0x46438887c70102 0x10c34440518452 0x1c34001810d0e32) (w 0x614052836f120e 0xe438d80510c82 0x17c38b820501d2 0xe629d83370232))) (q (q (w 0x14ec0c2836f0235 0x88406d404389e6 0x132c38d88d70102 0x42442c852b04f2) (w 0x13cc2a287fd07f2 0x198c08c871108f2 0x15144b0846280a3 0x13cc46b871108f2)) (q (w 0xf44032405f8232 0x10c32087c70cc6 0x1a9c08c871108f2 0xd9407440618072) (w 0x464388833708f2 0x88402f406180c2 0x198c03082790102 0x1c4423c80430c82))))))))) (q (q (q (q (q (q (q (q (w 0x17e01c86a70232 0x102c04280030b55 0x14402f871b046e 0x11e407480430c82) (w 0xcdc08c871109e6 0x1c3a021c0390d4e 0x504116888b1296 0x9e4052885d03d2)) (q (w 0xd841b285330a5e 0x1c5c01c86a70d8e 0x198c19b80e90086 0x15140b1854f0c82) (w 0x1c3429d81190e22 0x12ec363818680a3 0x1a3a02fc10910b2 0x191402f800b0032))) (q (q (w 0xe435380510212 0xea005c33701d2 0x58c080841d0726 0xee0e480a48033) (w 0x1d4071804f04e9 0x18c003803b00e6 0x6433a831b00b6 0x186c4f686890206)) (q (w 0x1c340b1854f0c96 0x2c1e883f90322 0x464388854501d2 0xe4353853b066e) (w 0x241a003c0430e2e 0x3840b6400b820e 0x5bc385890703d2 0x19d408081830746)))) (q (q (q (w 0xdfc38681630016 0xc374871914de 0x1c5c00384730d76 0x46438886c70086) (w 0x7a001c0390d4e 0x13440040078212 0x169c00383fd07e6 0x160c38480230712)) (q (w 0x1f5c0c2400781b2 0x235c29b81630d92 0x394044821c8017 0x19a405287b70c06) (w 0x1c35385c50cca 0x81446b800b0e1a 0x154c38587110e2e 0x1c2401183890e32))) (q (q (w 0x25bc257813e800f 0x1f041ff808f0d1e 0x29451280cf091e 0xc7400187090232) (w 0x204c4f1400b8b06 0x1c2c0b183db01a6 0xe2438c85530a6e 0x6600187090046)) (q (w 0x1c00c800b0e19 0x5c2003c0030232 0x1c34003871b0006 0x13405681548017) (w 0x66384818d0196 0x1a3c01681c50e7d 0x11c409808f127e 0x28cc3748055144a))))) (q (q (q (q (w 0x1c2c00580070e36 0x1c2401183890e32 0x46410287170006 0x1c3c2638a52803f) (w 0x29411083ff0b36 0x179c30181bf049a 0x44432f865b0cea 0x45408e80ed085a)) (q (w 0xed41fd8689127e 0x22400f8383009a 0x4643888717040a 0x2c20980070e36) (w 0x1c2401183890e32 0x64c00c401f8006 0x1c240118389003e 0x104c003871b0006))) (q (q (w 0x12405a40078016 0x1b1c3748941013a 0xc3848007065e 0x1064162856a8007) (w 0xc3814007872e 0x10f423e86a48007 0x6601481728017 0x7e3bc80790ed1)) (q (w 0x1d9a011c3930681 0x1fa016c029000a 0xe646c80b10082 0x2052020c4010fb5) (w 0x1fa021c09f0762 0x11e4f985c111da 0x13634980110d21 0x1464d580110385)))) (q (q (q (w 0x48a02dc03103d9 0x443b0405f8906 0xf843b640618ee2 0x1960bd877080c7) (w 0x2a02039c0190edd 0x3cc0094075872e 0x1a440028692810b 0x276069868a8113)) (q (w 0x14fc19383690045 0x231a011c00500f2 0x77c00140a99036 0x32e00481ca8163) (w 0x33e009800f02bd 0x212065c00f0195 0xc44067408583b2 0x3663e4897081ab))) (q (q (w 0xc9c1b483930679 0xcc420180c681b7 0x38619581f6818f 0x25d2071c47512d9) (w 0x120c52840e58506 0x129c19d844681d3 0x138c521859681e7 0x25e04b800281ef)) (q (w 0xa08ac75d0005 0xa43b1411983a6 0x4ac001411b8f42 0x48e0ee8002823b) (w 0xa095c1e10005 0x78c001409f813e 0x4fe0f280028277 0xa046c08d0005)))))) (q (q (q (q (q (w 0x4c4001409b8136 0x5560e780028263 0xa0acc1d10005 0x844001415f841e) (w 0x4ce099800282c7 0xa0b5c2190005 0x1f64001416d842e 0x5ce449800282e3)) (q (w 0xa0bdc72d0005 0x23bc001417f9266 0x61647a80028307 0xa0c3c63b0005) (w 0x19cc00141898f16 0x6464818002831b 0xa0c9c8f10005 0x244001419791e6))) (q (q (w 0x66648880028123 0xa0cfc5f90005 0x256400140a38146 0x69612780028343) (w 0xa0d3ca610005 0x176c00141a98b5a 0x6be4f480028357 0xa0d8c4230005)) (q (w 0x193c00141b3885e 0x6e60ed8002836b 0xa061c0c30005 0xbac0014105820a) (w 0x6f613180028377 0xa0e1c67d0005 0xd0c00140218042 0x72e24a80028393)))) (q (q (q (w 0xa049c0930005 0x2ac00141cf8596 0x21e04380028157 0xa025c04b0005) (w 0x29a4001415382a6 0x11e023800283a3 0xa0e9c4910005 0x2c00140438086)) (q (w 0x2e21e81748007 0x20c0bac39f0259 0x150c47389da83af 0xa400286ae83b3) (w 0x77629980b083b7 0x4ea06ac30501a9 0x8f209dc15902be 0x102c1b2415f8a32))) (q (q (w 0x71619581c483bf 0xa2c3e688cf001d 0x23c438834904b2 0xd2c0e2832b1466) (w 0x384009408f8656 0x71604783b1074a 0xe9419581f7019d 0xa720f0c08f0762)) (q (w 0x2412d8259015a 0xc74070800f057a 0xe941d881c503c2 0xedc26e408f811e) (w 0x1403c40e1874e 0x1e60bc8748800b 0x18620d4c1110351 0x25c05840d981b2))))) (q (q (q (q (w 0x46405841c582d6 0x43c04f80b483c3 0x9bc0c18a3f10e2 0xcbc19680ca821f) (w 0x14e00380528197 0x10c20f1c5a3143d 0xbc2eb41e581aa 0x168409a81e4805f)) (q (w 0x27c055413587ee 0x25c43e4886083cb 0x1f1c0af828083d3 0x2920afc4c90cc6) (w 0x15541c54105820a 0x7c64e2872083df 0x10820f9c8b10e41 0x1c8a07ec30101fa))) (q (q (w 0x7f639287210022 0x2c20b4c1690149 0x4cc05242058a62 0x23408c812a8267) (w 0x48402f807e8233 0x48604681e080bf 0x27c20f0c61d06c5 0x7741b142078136)) (q (w 0x12019c0b50066 0xfc05240db81b6 0x3360aa80cc807f 0x29204cc0990d79) (w 0x295c02f416582ca 0x25c055405f86a2 0x13c07680b683bb 0x2de04d8198809f)))) (q (q (q (w 0x3d633880f50d59 0x3d40ccc08d0155 0x13c0e7817f016e 0x6cc46e8156809f) (w 0x13e02780ed0322 0x2de32b80ff0029 0x3d607f80f90d05 0x23400a80f10d59)) (q (w 0x6e405240158136 0x3b4059404f809e 0x55c43a801482af 0x23b200ac0ed02aa) (w 0x440e9415781da 0x26c04681a508ca 0x77400a81570dc2 0x19ec07d8694802b))) (q (q (w 0x6c0c881bb00de 0x3b404d80af008a 0x63200dc01510e2 0x26e405b4045809e) (w 0x19ec022808d015f 0x1ac40ee869501f6 0x1ba022c01b002a 0x25c04680f5015e)) (q (w 0x1140c6801b002a 0x25c0c6401b809e 0x6c07880f90d2a 0x8e200ac04f002a) (w 0xa4174401b8aba 0x21c412c40458e46 0x1194014863e809f 0x112c10940af8c22))))))) (q (q (q (q (q (q (w 0xacc15682b9015e 0x46a057c61110e2 0xc7406a40b7800a 0x31e2b380c681ab) (w 0x272a006c0050019 0x14fc0f740f5880e 0x47e08f80048237 0x7620abc87104a1)) (q (w 0x14e403d417f8a6e 0x5be1b4816e80f7 0xaa050c4790141 0x71c052402b8a9a) (w 0x47608e80a48373 0x2920e3c48b0149 0x121405241cf891a 0x56e0ad80a483a7))) (q (q (w 0x2920e0c1c10149 0x124052405580aa 0x4c609880a48093 0x2920a2c1450149) (w 0x5240524147828e 0x53e0a780a48293 0x2920a6c14d0149 0x584052414b8296)) (q (w 0x2960b380a482c3 0x114a0b3c3d1144d 0x15415141d98266 0x1fc02780ad03bb) (w 0x59c35641ef84b6 0x192c202835f0c36 0x14dc000854f0c7e 0x19442a2825d015e)))) (q (q (q (w 0x1fc12f825b13ca 0x7642fd40af86de 0x13c057847308ee 0x97c12d89e50ca2) (w 0x60c2ff40af80fe 0x13e12e804f015e 0x7ba057c1550395 0x96c234416790e2)) (q (w 0x97c03f84db10e2 0x1fe03f81d30c66 0x5920c1c0550149 0x52c0b341cb80aa) (w 0x6e40e0817c83b3 0x82e0a58a008413 0x7ac110853104cd 0x1f1c1ad814d03da))) (q (q (w 0x2a44e78166841f 0x11fc21e817905e2 0x11ba054c2890e92 0x7420bcc28d029e) (w 0xb5c03841d18262 0xec05282a700d2 0x1a618a82ab015a 0x26c046814b0cad)) (q (w 0x1c639289e30366 0x48c04d853303c1 0x82a0f0c121027e 0x4c409f420b8c3a) (w 0xccc30e42118136 0x5a424f81648427 0x7b40a2817c842b 0x7563ac878103aa))))) (q (q (q (q (w 0x6ca10bc1b902d1 0x74c05242198296 0xb3c07b421b829a 0x12dc00d85790312) (w 0xf4c21f401b8aba 0x2b426d817881ef 0x5f408e816882f3 0x94a018c1470062)) (q (w 0x59a0a3c1d30292 0x26004800f0026 0x2aa007c3b7074e 0x38405e401382a6) (w 0x144a070c871026a 0x4d60e384b50372 0x54e0e3813308a9 0x6e638f886902cd))) (q (q (w 0x297413680410799 0x2b402e80550c3a 0x876086815d063a 0x59a018c03102c1) (w 0x6540b4421f8092 0x4740b9418f831e 0x6440d8818902e7 0x6cc04d81d8832b)) (q (w 0x5ca055c1990156 0x4391416d82da 0x4740dd41738e42 0x14d40b180f68367) (w 0x100419881b5111e 0x167c0cf801b0012 0x21c42ae8059032a 0xc410f81688037)))) (q (q (q (w 0x25c0dd813b0382 0x3de0998119038e 0x434466821f0171 0x6c02540b9812e) (w 0x30e0d980c28037 0x22c04a820b009d 0xdbc038404f93c6 0x3e02c800e8117)) (q (w 0x3c18e821d086d 0x3e1fb85a3142e 0xe74104815b00f9 0x78c1f88051026e) (w 0x168c09a8143025e 0x68c0c44051863a 0x4cc0b481e102ca 0x59a02cc055039e))) (q (q (w 0x5ac0e182110066 0x80c53e4033812e 0x131c26684f90b3a 0x17c42fa85e9039a) (w 0x19dc08386a907ae 0x27b407e842107a2 0x261c019868b03e6 0xbfc02c87270876)) (q (w 0x9c023872501da 0x13cc0008077032a 0x1904331864d0bce 0x14ec2a7864b0c36) (w 0xce02588710aba 0x5d415480170cf1 0x24b4345862f0236 0xb8c18086770216)))))) (q (q (q (q (q (w 0x1c940f8841d0842 0x192c30d86430f6e 0x7ba00bc0ed0ad2 0x8644f1809b011a) (w 0x21c40458047002e 0x153c019801789e6 0x1e62019c08b0a76 0xcc3948195002e)) (q (w 0x21c4045853b0a9e 0x24c40eb8698802f 0x6543cc804f13c6 0x5c2a2877d0e52) (w 0x1cba00bc08b10e2 0x6c43887a9032a 0x24b40964017802e 0x15405a8083012e))) (q (q (w 0x1c940f8801b8ad2 0x47410b40338ad2 0x5c0558032809f 0x81c10940178116) (w 0x28f2019c1df106a 0x5c23840598202 0xe7c00d40178002 0x4c05e401b8d16)) (q (w 0x57405c801b0027 0x6e025887107ee 0x24b4345839f0551 0x57405c801300fb) (w 0x85204ac87107ee 0x73c055813310d2 0x21c400940fd80aa 0xdcc19c80568027)))) (q (q (q (w 0x1724310860301c6 0x197c32c865b044a 0xe7c0df8095056e 0x1a2c33b87270c0e) (w 0x4c39486a9125a 0x2e4076811101fa 0xfdc0ae80470066 0x12c01384f310e2)) (q (w 0x38400d800100ee 0x1cba00dc01709e6 0x6c438800f0026 0x4e0008471002e) (w 0x5e00980ab0f59 0x6e02a80970169 0xc8403484dd00b9 0xcc4c780410226))) (q (q (w 0x21c400b801b00aa 0x3c07e801c8037 0x3e00d88710026 0x266400dc87101ed) (w 0x6440d981b0803b 0x1060e081688067 0x4c00e88710065 0x3ac354401d802e)) (q (w 0x7e408f83d107ba 0x4ac091808303ea 0xec104806f02b2 0x5940b48215006a) (w 0x21c402a807108e2 0xce4cc84730266 0x11cc02a804f03a9 0x5c00e803310e2))))) (q (q (q (q (w 0x7f200bc00f0026 0x11dc3bb876f00a2 0x104c008806108f2 0x4c438800f002e) (w 0x3c0558720801f 0x4e07f8254801f 0x5e0b280370429 0x1540ee827300bd)) (q (w 0x5dc0a782890782 0x3d441e80ce803b 0xa241e080550e82 0x2940c584e48067) (w 0x5341e080550396 0xde14480bc806b 0x39c02f874100d5 0x3a40bc81d300aa))) (q (q (w 0x2644297828909b6 0xec019800e8077 0x5ec1024033801e 0x136c4cd84690292) (w 0x524052403b83a6 0x11c2028c1d30382 0x63a02bc033000a 0x114c16a84c300aa)) (q (w 0x15a421e813308a2 0x24e40b9405f8782 0x21c402b803500be 0x1fa02fc033001e) (w 0x51c273817d010a 0xc09980ef0016 0x5e40e98583087a 0x9e452f86a88007)))) (q (q (q (w 0xaa401d80c30496 0x8c221808300fa 0x15a43f887b701b6 0x1a2a005c3270726) (w 0x22d406183d1137e 0x8e1c984970d52 0x5f4011800b0c29 0x14ec02a804f00a2)) (q (w 0xc39381d309b6 0xd430781730e46 0xcc045800f10e2 0xe038805700be) (w 0x44238800f006e 0x21c401a40038006 0xe0018721001e 0x612005c1a902ad))) (q (q (w 0x154094400f84d2 0xe4c3b04023815a 0xeb400440338f32 0x12640044035877e) (w 0xee438817c806f 0x28a02bc8710311 0x21c4116405f90e2 0x1ae43881ba80d3)) (q (w 0x342010c8710041 0x21c430e406f90e2 0x1fe438820880fb 0x172018c8710061) (w 0xba041c3070506 0xc0c20c402f894a 0x1960328798810b 0x26c2022c0450e61)))))))) (q (q (q (q (q (q (w 0x2dc03b409581aa 0xf64060841e8147 0x2a419981f6814b 0xf0404a407980f2) (w 0xda04ac91f00aa 0x1bc02d403781ca 0x16e0a5816102ca 0x704018808d02cd)) (q (w 0x65c02b8163004a 0x12c451881530326 0x44a012c1c70266 0xf403f88dd018e) (w 0x5a40b282150012 0x7402a839d002e 0x6c0e381330106 0x59c02482148063))) (q (q (w 0x6c1e48030807b 0x11c40128413021e 0x20f403684ce804b 0x59400b8883054a) (w 0x154023803d02d2 0x4cc08c801d039e 0x5e23880250826 0x25c08180910071)) (q (w 0xfc0208056803b 0xecc518803d0326 0x960998119038e 0xdb41ed85530139) (w 0x12c47487330063 0x43c001801b004a 0x14390401b802e 0x5240b24025821e)))) (q (q (q (w 0x73c02a87ad00d6 0x9429b81730062 0x1ccc0998351021e 0x5c00d810f0006) (w 0x73c434803c802f 0x6e200dc1330232 0x1c9439781330232 0x5c08781fd002e)) (q (w 0xe60ac803a804b 0x22fa00dc0790035 0x13cc00d403d81f6 0x5c3928003004a) (w 0xbc0af401b821e 0x963e384c90102 0x5c087801b03f9 0x6ac08c8166802f))) (q (q (w 0x16a00dc0170266 0x414099801b039e 0x23840314017802e 0x3c01b401b8b06) (w 0xbe098812a801f 0x69c1958a2b0069 0x1c8404f800f1166 0x6940c6400f8e46)) (q (w 0x3e00785830432 0x5ac09280a712a9 0xe0c0f981bd038a 0x136420e804b0a3e) (w 0x3e447083e10036 0x190c3d987270b06 0x192c30d86410f8e 0x214a00dc0170a9e))))) (q (q (q (q (w 0x2d4046809b00fa 0xd600b80ad00aa 0xde007872f066e 0x7cc08380590ced) (w 0x13cc49c801d008e 0x24e400d86a9002e 0xcdc01b84f30e4a 0x3c29d808b0a86)) (q (w 0x47401d400f802e 0x2340d0813f03f6 0x3a00dc21102ce 0x59a007c4710156) (w 0x5c404980cb050e 0x760118a3300ba 0x17a004c0670011 0x74c028804f0072))) (q (q (w 0x260c09384ac8047 0xa841308117148e 0x173c316802b04f2 0x17d42d882fb0b9a) (w 0xb0c3f480ad00aa 0x198c30d80a50026 0x190432587b306b6 0x11dc062843b0c86)) (q (w 0x28c1b6800507b6 0x6429c8015005a 0xa402281af0112 0x7aa002c01706a2) (w 0x140328013829a 0x9c1a8804502aa 0x64402b40058096 0x140074019815e)))) (q (q (q (w 0xae0568182800b 0x17c016c1450382 0x5c393803782aa 0x17bc042873c8073) (w 0x186c0038a6500ea 0x124c26987b700f6 0x5fc321864b0446 0x11dc21d854f03fe)) (q (w 0xdb42a983db0a96 0x5bc00040078a6e 0xec01c875e8077 0x1e343938697002a) (w 0xf6c0698027000e 0x5c2a9836d0a6e 0x7440cc8166800f 0x1e1c3938039819a))) (q (q (w 0x154011403b802e 0x79a011c0370e52 0x1a640aa814d030e 0xe439740378d16) (w 0x27c01b80230f2e 0x14dc1ed80d30ad2 0x1aa2011c55306da 0x7c402a80c9106e)) (q (w 0xdb42a985690a96 0x8fc2604037812e 0xf6c2a5803312ba 0x4c29b836d0ad2) (w 0xc2019c155002a 0x8c29b8033006e 0x160078005000e 0x7b2003c14514d9)))))) (q (q (q (q (w 0x6402540238296 0x3c00cc351008a 0x5c039878e8063 0x28410780648067) (w 0x4e4320854b06a2 0xcc018836d0f86 0xf6c2a58351008a 0xc600b8005001e)) (q (w 0x1c9c1b685370141 0xde00b83db0076 0x186c4b880d700a5 0x192c51087b70f8e) (w 0x4e423d86430c82 0x9c2a983db0a96 0xdb4013c4a30a7a 0xc4002800f006e))) (q (q (w 0xe61a8875a806f 0x437884f50d19 0x152c3af8727002a 0xe4013801707b6) (w 0x140078031006e 0x23c01a400180e2 0x5c0558726800b 0x64447c801a801f)) (q (w 0x200dc219022a 0x1cba002c471000a 0x42c181510036 0x2ca002c0050eee) (w 0x692013c109013e 0x15c03480b10046 0x1c0aa801f02da 0x10c004805c800f)))) (q (q (q (w 0x5c056831d010e 0x15448c801c8013 0x15a4004831d013e 0x104c0fe80098032) (w 0x66002800106a2 0x2600080090009 0x8402b865d0161 0x7600b804b0b4a)) (q (w 0x86c0a0888b0ec1 0x199c0db86290056 0x4435788611236 0x9e400a8005001e) (w 0x1543e9831d00ba 0x7410680190002 0x1540268a5d005a 0x141a880ad027a))) (q (q (w 0x2400c81550002 0x1d9c0f2872e8013 0x2400280010022 0xd944ab86fc800b) (w 0x26090821100fa 0x943d986030301 0x66c2f085e30bca 0x241008057049a)) (q (w 0x4443948677037e 0x24e43938047012a 0x1aa4114800509e6 0x3c400b800102a2) (w 0x54403b868b0d52 0x4f42a180010096 0x98002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835135),(1,2089172),(2,1040496),(3,7896161327284675903572),(4,968373983966625878),(5,1040455223880638609),(6,702629718503645212),(8,15100207189),(9,15503646898),(10,1499169),(11,229),(13,139652406632606),(19,15101239455),(20,16980287575),(23,11946590341),(25,14362312804),(30,11806425148020893130769),(34,14362787964),(37,2064508),(48,1035951623716372582),(50,126458199507046),(76,15101239453),(79,1745045),(80,453124442053375533579043012695),(85,183),(91,8322375767),(95,38387564200851427920756767),(102,15503646855),(108,38388006967746293205024828),(121,7464808182514804135206361469042733),(158,1843357),(166,15503646887),(168,1843359),(170,1499315),(179,9798992004),(195,1135012121404473492),(204,1499283),(210,10000318548),(214,38388006967746293205024816),(215,16980041885),(228,97864924168253),(237,139098824826910),(242,1745079),(244,38388006967745192753856543),(254,117661972742240),(281,38388006967746293205008432),(568,1753174),(738,14093884491596093382687),(741,3547423),(747,3910970977696532979718),(755,3547457),(769,3481969),(792,38387564200851427920691238),(950,14093884498194169839678),(985,3416421),(995,3383679),(1039,12215033940),(1174,138550680191037),(1208,14020097521898996146236),(1265,148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1db433b83d10015 0x179c3e38729007a 0x8a432f865301b2 0x1a2c49686a912e2) (w 0x40a880050e4e 0x4f400480170ad2 0x6a004c5430002 0x42c1800902a2)) (q (w 0x92406c400988e2 0x8ca005c005035a 0x8fc002800b0486 0x2ec2eb400b8016) (w 0x37c06e80f3033a 0xd4c2e587b30c06 0x1994334863104fa 0x8a405080bf0cd6))) (q (q (w 0x1c0ed83eb0b8a 0x12c01481af001a 0x14e405b80010022 0x10ec00284c908f6) (w 0xd4402280150066 0xbc0b340078012 0x5540668199034a 0xd440038065008a)) (q (w 0x1e00480010022 0x264354892d03d1 0x104c0fe8727004e 0x15a40048351000a) (w 0x3600b8001000e 0x2400881e50ebd 0x3e00b800d0002 0x7a435a814d03cd)))) (q (q (w 0x9c04c81c9030e 0x240088005013e 0x340aa80010ad2 0x16003800f0016) (w 0x2c002801300c1 0xd440068155001e 0x1ccc00080070012 0xcdc40f89e28003)) (w 0x5580010006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h60 h64 h75 h76 h100 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710599 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1500,Z2420,Z3707⟩,⟨(R Z455 u75 75),(R Z1788 u36 36),Z2677,Z3914⟩,⟨(R u32 Z797 32),Z2031,(R Z2885 u64 64),(R Z4033 u20 20)⟩,⟨(R u21 Z1077 21),Z2325,(R Z3210 u122 122),Z4136⟩⟩,⟨⟨(R u65 Z67 65),Z1553,(R Z2461 u64 64),Z3778⟩,⟨Z502,(R u100 Z1867 100),Z2753,Z3960⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2056 100),(R u57 Z2924 57),(R Z4054 u27 27)⟩,⟨(R u21 Z1144 21),Z2349,Z3293,Z4158⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u32 Z1609 32),Z2541,Z3858⟩,⟨Z645,(R u37 Z1906 37),Z2802,(R Z3981 u20 20)⟩,⟨Z936,Z2140,(R u57 Z2954 57),Z4087⟩,⟨Z1215,Z2374,Z3412,Z1215⟩⟩,⟨⟨Z331,Z1712,Z2618,Z3880⟩,⟨Z760,(R u37 Z1959 37),Z2840,Z4008⟩,⟨(R Z1037 u92 92),(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z3138 121),Z4117⟩,⟨(R (R Z1338 u92 92) u122 122),Z2392,Z3614,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1514 32),Z2426,Z3718⟩,⟨(R (R Z480 u12 12) u26 26),(R u100 Z1799 100),(R u100 Z2685 100),(R Z3944 u26 26)⟩,⟨(R u76 Z810 76),(R u100 Z2044 100),Z2906,(R Z4039 u26 26)⟩,⟨(R u21 Z1085 21),Z2333,(R Z3233 u64 64),Z4142⟩⟩,⟨⟨Z88,(R u32 Z1563 32),Z2475,Z3787⟩,⟨Z525,(R u37 (R Z1888 u5 5) 37),Z2767,(R Z3965 u27 27)⟩,⟨(R (R Z904 u20 20) u26 26),(R u57 Z2070 57),(R u121 Z2939 121),(R Z4058 u27 27)⟩,⟨(R u85 Z1159 85),Z2359,(R (R Z3315 u96 96) u124 124),Z4163⟩⟩,⟨⟨(R u76 Z181 76),(R u32 (R u28 Z1617 28) 32),Z2565,Z3862⟩,⟨(R Z665 u69 69),(R u37 Z1911 37),Z2811,(R Z3985 u27 27)⟩,⟨Z969,(R (R Z2164 u108 108) u122 122),(R u57 Z3010 57),Z4092⟩,⟨Z1227,Z2378,Z3458,Z1227⟩⟩,⟨⟨(R Z352 u69 69),(R u100 Z1749 100),(R Z2641 u123 123),Z3884⟩,⟨(R Z775 u75 75),(R u37 Z1970 37),Z2850,(R (R Z4017 u20 20) u26 26)⟩,⟨(R Z1041 u92 92),Z2224,Z3158,Z4122⟩,⟨(R (R (R Z1390 u75 75) u92 92) u123 123),Z2400,Z3620,(R (R (R Z1390 u75 75) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1533,Z2434,Z3756⟩,⟨Z491,Z1817,(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨(R u76 Z821 76),(R u100 Z2048 100),Z2910,(R Z4043 u26 26)⟩,⟨(R u85 Z1107 85),Z2340,Z3245,Z4147⟩⟩,⟨⟨(R u65 Z117 65),Z1595,(R Z2482 u108 108),Z3820⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u101 Z1892 101),Z2790,Z3972⟩,⟨Z923,(R u121 Z2102 121),(R u121 Z2943 121),(R Z4063 u27 27)⟩,⟨(R u85 Z1169 85),Z2366,Z3319,(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3868⟩,⟨Z709,(R u101 Z1934 101),Z2815,Z3992⟩,⟨Z980,Z2170,Z3105,Z4096⟩,⟨(R u121 Z1268 121),Z2382,Z3505,(R u121 Z1268 121)⟩⟩,⟨⟨Z402,(R u100 Z1753 100),(R Z2646 u123 123),Z3899⟩,⟨(R u32 Z780 32),(R u101 Z1987 101),Z2858,(R Z4023 u20 20)⟩,⟨(R u85 Z1064 85),Z2276,(R Z3182 u64 64),Z4126⟩,⟨(R u21 Z1449 21),Z2411,Z3661,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1545,(R Z2456 u64 64),Z3761⟩,⟨(R u76 Z498 76),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,(R u57 Z2919 57),(R Z4048 u26 26)⟩,⟨(R u85 Z1112 85),Z2345,(R Z3260 u123 123),Z4152⟩⟩,⟨⟨(R Z139 u75 75),Z1599,(R Z2487 u108 108),Z3829⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 Z1898 101),Z2794,Z3976⟩,⟨Z929,Z2132,(R u60 (R u57 Z2948 57) 60),Z4083⟩,⟨Z1192,Z2370,Z3328,Z1192⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1692 65) 101),Z2600,Z3876⟩,⟨Z724,(R u101 Z1939 101),Z2829,Z4002⟩,⟨Z988,Z2193,(R u57 Z3117 57),Z4102⟩,⟨(R u121 Z1280 121),Z2387,Z3524,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z420 1),Z1765,(R u60 Z2652 60),Z3905⟩,⟨(R u32 Z787 32),(R u101 Z2000 101),Z2869,(R Z4028 u20 20)⟩,⟨(R u85 Z1069 85),(R u101 Z2310 101),(R Z3205 u122 122),Z4131⟩,⟨(R u85 Z1481 85),Z2415,Z3668,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1503 32),Z2421,Z3708⟩,⟨Z459,(R u100 Z1796 100),(R u100 Z2679 100),Z3940⟩,⟨(R u76 Z804 76),(R Z2034 u36 36),Z2899,(R (R Z4034 u26 26) u27 27)⟩,⟨(R u21 Z1080 21),Z2329,Z3211,Z4139⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1557 32),Z2465,Z3780⟩,⟨Z504,(R (R u100 Z1868 100) u108 108),Z2764,Z3962⟩,⟨(R u85 (R u65 Z875 65) 85),Z2061,(R u57 Z2925 57),(R Z4055 u27 27)⟩,⟨(R u85 Z1156 85),Z2353,Z3298,Z4159⟩⟩,⟨⟨(R u100 Z177 100),(R u32 (R u28 Z1611 28) 32),Z2553,Z3859⟩,⟨Z647,(R u37 Z1907 37),Z2803,(R Z3982 u20 20)⟩,⟨(R (R Z957 u20 20) u27 27),Z2141,(R u60 (R u57 Z3000 57) 60),Z4088⟩,⟨Z1218,Z2375,Z3424,Z1218⟩⟩,⟨⟨Z334,Z1729,Z2619,Z3881⟩,⟨Z770,(R u37 Z1960 37),Z2841,Z4010⟩,⟨Z1038,(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z3143 121),Z4118⟩,⟨(R Z1339 u122 122),Z2394,Z3615,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1515 32),Z2427,Z3719⟩,⟨(R u76 Z486 76),(R u100 Z1800 100),Z2686,(R Z3945 u27 27)⟩,⟨(R u76 Z814 76),Z2045,Z2907,(R Z4040 u26 26)⟩,⟨(R u85 Z1103 85),Z2335,(R Z3234 u64 64),Z4143⟩⟩,⟨⟨(R u1 Z102 1),Z1569,Z2476,Z3789⟩,⟨(R (R Z533 u12 12) u27 27),(R u101 Z1889 101),Z2771,Z3967⟩,⟨Z920,(R u121 Z2093 121),(R u121 Z2940 121),(R Z4059 u27 27)⟩,⟨(R u85 Z1166 85),Z2361,(R (R Z3316 u96 96) u124 124),Z4167⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u32 (R u28 Z1618 28) 32),Z2580,Z3863⟩,⟨Z671,(R u37 Z1913 37),Z2812,(R Z3986 u27 27)⟩,⟨Z970,(R (R Z2166 u108 108) u122 122),(R u57 Z3011 57),Z4093⟩,⟨(R Z1232 u96 96),Z2379,Z3467,(R Z1232 u96 96)⟩⟩,⟨⟨Z387,(R u100 Z1750 100),(R Z2642 u123 123),Z3886⟩,⟨(R Z776 u75 75),(R u37 Z1972 37),Z2853,(R (R Z4018 u20 20) u27 27)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u60 Z2226 60),(R Z3179 u64 64),Z4123⟩,⟨(R (R (R Z1391 u75 75) u92 92) u123 123),Z2401,Z3632,(R (R (R Z1391 u75 75) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1536,Z2435,Z3758⟩,⟨Z495,(R u100 Z1845 100),(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨(R Z827 u96 96),(R u100 Z2049 100),Z2911,(R Z4044 u26 26)⟩,⟨(R u85 Z1108 85),Z2341,Z3247,Z4148⟩⟩,⟨⟨(R u65 Z118 65),Z1596,(R Z2483 u108 108),Z3823⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u101 Z1894 101),Z2791,Z3973⟩,⟨Z924,(R u121 Z2106 121),(R u121 Z2944 121),(R Z4064 u27 27)⟩,⟨(R u85 Z1170 85),Z2367,Z3321,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3873⟩,⟨Z710,(R u101 Z1936 101),Z2823,Z3996⟩,⟨Z982,Z2179,(R u57 Z3106 57),Z4099⟩,⟨(R u121 Z1271 121),Z2383,Z3506,(R u121 Z1271 121)⟩⟩,⟨⟨Z403,(R u100 Z1754 100),Z2647,(R Z3900 u20 20)⟩,⟨Z781,(R u101 Z1995 101),Z2859,(R Z4024 u20 20)⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),(R Z3184 u64 64),Z4127⟩,⟨(R u21 Z1458 21),Z2412,Z3663,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1546,Z2457,Z3762⟩,⟨(R u76 Z499 76),(R u100 Z1857 100),(R u101 (R u85 Z2742 85) 101),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),Z2053,(R u57 Z2921 57),(R Z4049 u26 26)⟩,⟨Z1129,Z2346,(R Z3262 u123 123),Z4153⟩⟩,⟨⟨(R u76 Z172 76),(R Z1600 u96 96),(R u57 Z2490 57),Z3830⟩,⟨Z621,(R u101 Z1901 101),Z2795,Z3977⟩,⟨Z930,Z2135,(R u60 (R u57 Z2949 57) 60),Z4084⟩,⟨(R u32 Z1196 32),Z2371,Z3331,(R u32 Z1196 32)⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1698 65) 101),Z2606,Z3877⟩,⟨Z746,(R u101 Z1941 101),Z2837,Z4004⟩,⟨Z1016,Z2195,(R u57 Z3118 57),Z4114⟩,⟨Z1331,Z2388,Z3525,Z1331⟩⟩,⟨⟨(R u65 Z437 65),Z1782,(R u60 Z2658 60),Z3909⟩,⟨(R u32 Z791 32),Z2011,(R Z2880 u64 64),(R Z4029 u20 20)⟩,⟨(R u85 Z1073 85),(R u101 Z2311 101),(R Z3206 u122 122),Z4133⟩,⟨(R u85 Z1487 85),Z2416,Z3670,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1504 32),Z2424,Z3713⟩,⟨Z466,(R u100 Z1797 100),Z2680,Z3942⟩,⟨Z805,(R u100 Z2042 100),Z2901,(R Z4036 u26 26)⟩,⟨(R u21 Z1081 21),Z2330,Z3226,Z4140⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1561 32),Z2470,Z3784⟩,⟨Z505,(R (R u100 Z1869 100) u108 108),Z2765,(R Z3963 u20 20)⟩,⟨Z883,Z2064,(R u57 Z2926 57),(R Z4056 u27 27)⟩,⟨(R u85 Z1157 85),Z2356,Z3304,Z4160⟩⟩,⟨⟨(R u76 Z178 76),(R u32 (R u28 Z1612 28) 32),Z2562,Z3860⟩,⟨Z648,(R u37 Z1908 37),Z2804,(R Z3983 u26 26)⟩,⟨Z967,Z2143,(R u60 (R u57 Z3001 57) 60),Z4089⟩,⟨Z1220,Z2376,Z3430,Z1220⟩⟩,⟨⟨(R Z349 u69 69),Z1732,Z2620,Z3882⟩,⟨(R Z772 u75 75),(R u37 Z1961 37),Z2842,Z4014⟩,⟨(R Z1039 u92 92),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z3144 121),Z4119⟩,⟨(R (R Z1340 u92 92) u122 122),Z2395,Z3617,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1516 32),Z2430,Z3746⟩,⟨(R u76 Z488 76),(R u100 Z1801 100),(R u100 Z2689 100),Z3947⟩,⟨(R u76 Z816 76),Z2046,Z2908,(R Z4041 u26 26)⟩,⟨(R u85 Z1104 85),Z2336,(R Z3235 u64 64),Z4144⟩⟩,⟨⟨(R u1 Z103 1),Z1591,Z2477,Z3810⟩,⟨(R u76 Z602 76),(R u101 Z1890 101),Z2777,Z3968⟩,⟨Z921,(R u121 Z2096 121),(R u121 Z2941 121),(R Z4060 u27 27)⟩,⟨(R u85 Z1167 85),Z2362,Z3317,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R u32 Z1630 32) u64 64),Z2586,Z3864⟩,⟨Z694,(R u101 Z1932 101),Z2813,Z3990⟩,⟨Z971,(R (R Z2167 u108 108) u122 122),(R u57 Z3013 57),Z4094⟩,⟨(R (R Z1256 u26 26) u27 27),Z2380,Z3491,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨Z399,(R u100 Z1751 100),(R Z2644 u123 123),Z3896⟩,⟨Z777,(R u101 Z1985 101),Z2855,(R Z4020 u20 20)⟩,⟨(R u85 Z1060 85),(R u60 Z2229 60),(R Z3180 u64 64),Z4124⟩,⟨(R (R (R Z1392 u75 75) u92 92) u123 123),Z2406,Z3635,(R (R (R Z1392 u75 75) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1543,Z2437,Z3759⟩,⟨(R u76 Z496 76),(R u100 Z1847 100),(R u37 (R u21 Z2719 21) 37),Z3952⟩,⟨Z830,(R u100 Z2050 100),(R u57 Z2915 57),(R Z4045 u26 26)⟩,⟨(R u85 Z1109 85),Z2342,(R Z3258 u123 123),Z4149⟩⟩,⟨⟨(R u65 Z126 65),Z1597,(R Z2484 u108 108),Z3826⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u101 Z1895 101),Z2792,Z3974⟩,⟨Z925,(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4081⟩,⟨(R u85 Z1171 85),Z2368,Z3322,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3874⟩,⟨Z722,(R u101 Z1937 101),Z2824,Z3998⟩,⟨Z983,Z2191,(R u57 Z3111 57),Z4100⟩,⟨(R u121 Z1274 121),Z2385,Z3517,(R u121 Z1274 121)⟩⟩,⟨⟨Z405,Z1758,Z2648,(R Z3901 u26 26)⟩,⟨(R u32 Z785 32),(R u101 Z1996 101),Z2860,(R Z4025 u20 20)⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3200,Z4128⟩,⟨(R u85 Z1475 85),Z2413,Z3665,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1547 u96 96),(R Z2458 u64 64),Z3763⟩,⟨(R u76 Z500 76),(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3957⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2054 100),(R u57 Z2922 57),(R Z4051 u27 27)⟩,⟨(R u21 Z1141 21),Z2347,(R Z3263 u123 123),Z4154⟩⟩,⟨⟨(R u100 Z174 100),(R Z1603 u96 96),(R u121 Z2516 121),Z3835⟩,⟨Z622,(R u101 (R Z1904 u69 69) 101),Z2796,Z3979⟩,⟨Z932,Z2138,(R u57 Z2951 57),Z4085⟩,⟨(R u32 Z1197 32),Z2372,Z3333,(R u32 Z1197 32)⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1703 65) 101),Z2615,Z3878⟩,⟨Z747,Z1957,Z2838,Z4006⟩,⟨Z1018,Z2207,(R u121 Z3132 121),Z4115⟩,⟨(R (R Z1336 u92 92) u122 122),Z2389,Z3560,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z1785,Z2674,Z3910⟩,⟨Z792,Z2019,(R Z2881 u64 64),(R Z4030 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2313 101),(R Z3207 u122 122),Z4134⟩,⟨(R u85 Z1488 85),Z2417,Z3690,(R u85 Z1488 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1510,Z2425,Z3716⟩,⟨Z477,(R u100 Z1798 100),(R u100 Z2683 100),(R Z3943 u20 20)⟩,⟨(R u76 Z808 76),(R u100 Z2043 100),Z2905,(R Z4037 u26 26)⟩,⟨(R u21 Z1083 21),Z2332,(R Z3232 u64 64),Z4141⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1562 32),Z2471,Z3786⟩,⟨Z510,(R (R u100 Z1870 100) u108 108),Z2766,(R Z3964 u26 26)⟩,⟨Z902,(R u57 Z2067 57),(R u57 Z2929 57),(R Z4057 u27 27)⟩,⟨(R u85 Z1158 85),Z2358,(R (R Z3312 u96 96) u124 124),Z4161⟩⟩,⟨⟨Z179,(R u32 Z1614 32),Z2563,Z3861⟩,⟨Z660,(R u37 Z1910 37),Z2806,(R Z3984 u26 26)⟩,⟨Z968,Z2161,(R u60 (R u57 Z3002 57) 60),Z4090⟩,⟨Z1221,Z2377,Z3446,Z1221⟩⟩,⟨⟨(R Z350 u69 69),(R Z1735 u36 36),Z2639,Z3883⟩,⟨(R Z773 u75 75),(R u37 Z1969 37),Z2849,Z4016⟩,⟨(R Z1040 u92 92),(R (R Z2222 u75 75) u123 123),(R u121 Z3150 121),Z4120⟩,⟨(R (R Z1389 u92 92) u123 123),Z2399,Z3619,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1532,Z2432,Z3752⟩,⟨(R u76 Z489 76),Z1811,(R u100 Z2692 100),Z3948⟩,⟨Z818,Z2047,Z2909,(R Z4042 u26 26)⟩,⟨(R u85 Z1106 85),Z2339,(R Z3236 u64 64),Z4146⟩⟩,⟨⟨(R u1 Z104 1),Z1592,Z2481,Z3816⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u101 Z1891 101),Z2778,Z3970⟩,⟨Z922,(R u121 Z2100 121),(R u121 Z2942 121),(R Z4061 u27 27)⟩,⟨(R u85 Z1168 85),Z2365,Z3318,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1659,(R Z2588 u122 122),Z3866⟩,⟨Z697,(R u101 Z1933 101),Z2814,Z3991⟩,⟨Z972,(R (R Z2169 u108 108) u122 122),(R (R u60 Z3073 60) u64 64),Z4095⟩,⟨(R u121 Z1265 121),Z2381,Z3501,(R u121 Z1265 121)⟩⟩,⟨⟨Z401,(R u100 Z1752 100),(R Z2645 u123 123),Z3897⟩,⟨Z779,(R u101 Z1986 101),Z2856,(R Z4021 u20 20)⟩,⟨(R u85 Z1062 85),(R u60 Z2235 60),(R Z3181 u64 64),Z4125⟩,⟨(R (R Z1393 u75 75) u123 123),Z2409,Z3645,(R (R Z1393 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1544,Z2444,Z3760⟩,⟨(R u76 Z497 76),(R u100 Z1848 100),(R u37 (R u21 Z2720 21) 37),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),Z2051,(R u57 Z2917 57),(R Z4046 u26 26)⟩,⟨(R u85 Z1111 85),Z2343,(R Z3259 u123 123),Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1598,(R Z2486 u108 108),Z3827⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u101 Z1896 101),Z2793,Z3975⟩,⟨Z927,Z2117,(R u60 (R u57 Z2947 57) 60),Z4082⟩,⟨Z1182,Z2369,Z3327,Z1182⟩⟩,⟨⟨Z261,(R u37 (R u1 Z1678 1) 37),Z2594,Z3875⟩,⟨Z723,(R u101 Z1938 101),Z2826,Z4000⟩,⟨Z985,Z2192,(R u57 Z3112 57),Z4101⟩,⟨(R u121 Z1277 121),Z2386,Z3521,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1763,(R u60 Z2649 60),(R Z3902 u27 27)⟩,⟨Z786,(R u101 Z1998 101),Z2862,(R Z4027 u20 20)⟩,⟨(R u85 Z1068 85),(R u101 Z2307 101),Z3204,Z4129⟩,⟨(R u85 Z1478 85),Z2414,Z3666,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1550 u96 96),(R Z2460 u64 64),Z3776⟩,⟨(R u76 Z501 76),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3959⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2055 100),(R u57 Z2923 57),(R Z4052 u27 27)⟩,⟨(R u21 Z1142 21),Z2348,Z3292,Z4155⟩⟩,⟨⟨(R u76 Z175 76),(R u32 (R u28 Z1607 28) 32),Z2537,Z3854⟩,⟨(R Z643 u5 5),Z1905,Z2797,Z3980⟩,⟨Z934,Z2139,(R u57 Z2952 57),Z4086⟩,⟨(R u32 Z1202 32),Z2373,Z3341,(R u32 Z1202 32)⟩⟩,⟨⟨Z305,(R u101 (R u65 Z1704 65) 101),Z2616,Z3879⟩,⟨Z749,Z1958,Z2839,Z4007⟩,⟨(R Z1036 u92 92),(R (R Z2217 u108 108) u123 123),(R u121 Z3137 121),Z4116⟩,⟨(R (R Z1337 u92 92) u122 122),Z2390,Z3613,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1787 u36 36),(R u100 Z2676 100),Z3913⟩,⟨(R u32 Z793 32),Z2025,(R Z2884 u64 64),(R Z4032 u20 20)⟩,⟨Z1076,(R u101 Z2317 101),(R Z3209 u122 122),Z4135⟩,⟨Z1496,Z2418,Z3694,Z1496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
