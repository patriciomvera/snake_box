import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 155653) (lf 12349530278) (lf 139104127393965) (lf 876628)) (node (lf 101165808386184) (lf 1564735) (lf 1153060608667254972) (lf 101165808386184)) (node (lf 125906229469349) (lf 127557309071496) (lf 3187075) (lf 125906229469349)) (node (lf 4228243495) (lf 1843297) (lf 1925283) (lf 4228243495))) (node (node (lf 13221601413) (lf 12416639157) (lf 508967238281003056) (lf 139653278580836)) (node (lf 3468267126628559306766) (lf 140200686117051) (lf 141304358904001) (lf 3468267126628559306766)) (node (lf 100066833784994) (lf 15906480325) (lf 86871887822876) (lf 100066833784994)) (node (lf 35737416605737) (lf 127558718357668) (lf 15771959336) (lf 35737416605737))) (node (node (lf 1384585) (lf 33539064504349) (lf 549504033510670386) (lf 1384585)) (node (lf 15100813471) (lf 35738356260913) (lf 3350935) (lf 15100813471)) (node (lf 8560081976655523119240) (lf 16174948497) (lf 10940039198) (lf 8560081976655523119240)) (node (lf 132504104607913) (lf 7584161893) (lf 105565330604086) (lf 132504104607913))) (node (node (lf 46732801122309) (lf 103916399665309) (lf 7986798647) (lf 46732801122309)) (node (lf 417827) (lf 9445602264933595545760) (lf 3211569) (lf 417827)) (node (lf 7315267629) (lf 68725987057693) (lf 12080021539) (lf 7315267629)) (node (lf 4279914870218672078868) (lf 62129722662989) (lf 12885778496) (lf 4279914870218672078868)))) (node (node (node (lf 1089541) (lf 35737953558581) (lf 62129856897071) (lf 17046683732)) (node (lf 12483526811) (lf 35738356211743) (lf 572024230804963390) (lf 12483526811)) (node (lf 8412490009117514285188) (lf 1925325) (lf 10939924496) (lf 8412490009117514285188)) (node (lf 7449600047) (lf 140752589652128) (lf 16912769148) (lf 7449600047))) (node (node (lf 7231862348606289805445) (lf 12953526453) (lf 9445818464107210014928) (lf 16912449638)) (node (lf 104464276209806) (lf 140200686117023) (lf 141304224555201) (lf 104464276209806)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 98966515908636) (lf 26940786647049)) (node (lf 62125695639569) (lf 531485236149411938) (lf 100067638165556) (lf 62125695639569))) (node (node (lf 11678122127) (lf 35738221977629) (lf 958517) (lf 11678122127)) (node (lf 10805813393) (lf 292768064398032928) (lf 3293463) (lf 10805813393)) (node (lf 10994736881380318609442) (lf 522468140014665748) (lf 105563719991326) (lf 10994736881380318609442)) (node (lf 8855234388183685070992) (lf 132506789388457) (lf 125356540198966) (lf 8855234388183685070992))) (node (node (lf 12147925125) (lf 139101174472885) (lf 8523833435) (lf 12147925125)) (node (lf 1351717) (lf 565315) (lf 3293515) (lf 1351717)) (node (lf 15906250925) (lf 139103322218701) (lf 12885426211) (lf 15906250925)) (node (lf 103366442524820) (lf 68726792429645) (lf 139650862661696) (lf 103366442524820)))) (node (node (node (lf 4630683653) (lf 4362543159) (lf 69826438291503) (lf 15772418144)) (node (lf 121506572230805) (lf 34638576148511) (lf 140754603065534) (lf 121506572230805)) (node (lf 30239321546759) (lf 7315529805) (lf 9664225296) (lf 30239321546759)) (node (lf 12819226791) (lf 6913040483) (lf 100066832859176) (lf 12819226791))) (node (node (lf 1122313) (lf 4228358203) (lf 9445818463007429755056) (lf 16913358972)) (node (lf 53330676293663) (lf 105015642808479) (lf 3162371) (lf 53330676293663)) (node (lf 101716705222823) (lf 62128917192721) (lf 10469670940) (lf 101716705222823)) (node (lf 106114751783081) (lf 531485236082262054) (lf 123157382692916) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 33538661785629) (lf 7852564565) (lf 7674638247921714299016)) (node (lf 123708011454621) (lf 106115691323553) (lf 3309861) (lf 123708011454621)) (node (lf 1925293) (lf 8255168603) (lf 125354929586206) (lf 1925293)) (node (lf 3557187603) (lf 893035) (lf 131953610063926) (lf 3557187603))) (node (node (lf 1252017190627065862) (lf 103915996946589) (lf 563017031416119356) (lf 1252017190627065862)) (node (lf 55528894341157) (lf 15369609413) (lf 3318163) (lf 55528894341157)) (node (lf 15906349229) (lf 123160135041180) (lf 1335380) (lf 15906349229)) (node (lf 2287648496959042666518) (lf 110016824868412175078228012) (lf 835651) (lf 2287648496959042666518)))) (node (node (node (lf 11074084997) (lf 3825639465) (lf 139654017663150) (lf 15301656676)) (node (lf 1302559) (lf 69823216672815) (lf 141304359002353) (lf 1302559)) (node (lf 56628540137479) (lf 14027432133) (lf 9664512016) (lf 56628540137479)) (node (lf 16040583343) (lf 4280113054993776934948) (lf 123156577386536) (lf 16040583343))) (node (node (lf 1122437) (lf 12819325083) (lf 974899) (lf 139654083887216)) (node (lf 10805829789) (lf 7084410014100092207262) (lf 3252619) (lf 10805829789)) (node (lf 128104984289445) (lf 132506252353741) (lf 15771861020) (lf 128104984289445)) (node (lf 97318390276241) (lf 57731273498665) (lf 15772057652) (lf 97318390276241))) (node (node (lf 29139004465171) (lf 95509714816837451367415836) (lf 974951) (lf 29139004465171)) (node (lf 8265006124671624773776) (lf 141300197695665) (lf 3244331) (lf 8265006124671624773776)) (node (lf 1925307) (lf 51133398294557) (lf 138549069316126) (lf 1925307)) (node (lf 2213861519564692815892) (lf 1941739) (lf 12885590080) (lf 2213861519564692815892))) (node (node (lf 10738630792) (lf 9298023808194401697964) (lf 140754468831452) (lf 10738630792)) (node (lf 99517413531813) (lf 125358017388676) (lf 3211631) (lf 99517413531813)) (node (lf 3288719399) (lf 69825498701855) (lf 835619) (lf 3288719399)) (node (lf 4353710855362368028694) (lf 139104396091597) (lf 17046683715) (lf 4353710855362368028694))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465954168998) (lf 9298240007368015970476) (lf 1925204)) (node (lf 32437673631771) (lf 35738356244535) (lf 2089087) (lf 32437673631771)) (node (lf 125905424130181) (lf 647245) (lf 3219847) (lf 125905424130181)) (node (lf 3154436111) (lf 141302345474209) (lf 16107044899) (lf 3154436111))) (node (node (lf 11074183301) (lf 106115288719529) (lf 508967238012370992) (lf 876646)) (node (lf 87971601793166) (lf 106115691372719) (lf 141304358772929) (lf 87971601793166)) (node (lf 100067236438178) (lf 13758931085) (lf 10469269532) (lf 100067236438178)) (node (lf 62126769446957) (lf 129757741613220) (lf 131952670539816) (lf 62126769446957))) (node (node (lf 112710479126669) (lf 68723570860085) (lf 1024117) (lf 112710479126669)) (node (lf 106113677910161) (lf 292768064666533936) (lf 3178773) (lf 106113677910161)) (node (lf 8560118005452542083208) (lf 132506252353681) (lf 92369580261406) (lf 8560118005452542083208)) (node (lf 132503030800529) (lf 7047258153) (lf 12214362166) (lf 132503030800529))) (node (node (lf 10182981046450943836164) (lf 139100906021045) (lf 8523849851) (lf 10182981046450943836164)) (node (lf 811043) (lf 9445602264933595480224) (lf 3244337) (lf 811043)) (node (lf 7315234853) (lf 68725718556749) (lf 12080930868) (lf 7315234853)) (node (lf 4279914871868140847124) (lf 62129722662957) (lf 15772155968) (lf 4279914871868140847124)))) (node (node (node (lf 1409359877) (lf 31339772813353) (lf 69826572574799) (lf 125359358771296)) (node (lf 12483543195) (lf 69823350956087) (lf 572022031244836926) (lf 12483543195)) (node (lf 1368103) (lf 1917132) (lf 92368640737296) (lf 1368103)) (node (lf 4058562945784431820814) (lf 1153045214430625952) (lf 17046683683) (lf 4058562945784431820814))) (node (node (lf 1543577607) (lf 12416622761) (lf 9445818464107210014896) (lf 17046683750)) (node (lf 1318945) (lf 105015911309471) (lf 141303419248833) (lf 1318945)) (node (lf 3837174995301750325284) (lf 6376005711) (lf 100066027552796) (lf 3837174995301750325284)) (node (lf 62126769446929) (lf 4353927054535982596134) (lf 105565196386356) (lf 62126769446929))) (node (node (lf 11678236815) (lf 68723839311925) (lf 8389566565) (lf 11678236815)) (node (lf 12953329821) (lf 292766964886405152) (lf 3244315) (lf 12953329821)) (node (lf 1433773) (lf 794709) (lf 10603749406) (lf 1433773)) (node (lf 8855301943827497320592) (lf 15638241449) (lf 12214648886) (lf 8855301943827497320592))) (node (node (lf 98966516703364) (lf 106115557073053) (lf 8523833403) (lf 98966516703364)) (node (lf 29140078370853) (lf 811075) (lf 3342667) (lf 29140078370853)) (node (lf 12684992677) (lf 123709890863261) (lf 12886237248) (lf 12684992677)) (node (lf 101167217803412) (lf 68726792429613) (lf 688195) (lf 101167217803412)))) (node (node (node (lf 4630814725) (lf 3825655849) (lf 110620845065368920025317422) (lf 131956428636256)) (node (lf 103914386186381) (lf 69823216705591) (lf 17181958334) (lf 103914386186381)) (node (lf 56628540153895) (lf 6241755205) (lf 9664364560) (lf 56628540153895)) (node (lf 11745419407) (lf 1876069) (lf 105564391079976) (lf 11745419407))) (node (node (lf 9731907717) (lf 4501284810151336230938) (lf 1007733) (lf 17046683755)) (node (lf 35736342732817) (lf 140200551833775) (lf 3187075) (lf 35736342732817)) (node (lf 97318121824393) (lf 15101206733) (lf 123155772080156) (lf 97318121824393)) (node (lf 97318524493969) (lf 1908841) (lf 125356405981236) (lf 97318524493969))) (node (node (lf 7674638256168252850312) (lf 68723570810925) (lf 7852564533) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 141300197744801) (lf 3211559) (lf 15100813457)) (node (lf 1433763) (lf 549490837760466970) (lf 10604036126) (lf 1433763)) (node (lf 3959873587) (lf 909419) (lf 138550679928886) (lf 3959873587))) (node (node (lf 10805747849) (lf 139100905971885) (lf 563017031415988284) (lf 10805747849)) (node (lf 55528894275589) (lf 13758931077) (lf 3178861) (lf 55528894275589)) (node (lf 15906218125) (lf 138553297830044) (lf 15033172003) (lf 15906218125)) (node (lf 4353710855362368127014) (lf 139104396091621) (lf 1925187) (lf 4353710855362368127014)))) (node (node (node (lf 13221568645) (lf 4362543145) (lf 1974385) (lf 15772450916)) (node (lf 52229017165851) (lf 69823216672799) (lf 141304359002337) (lf 52229017165851)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 15771762704) (lf 88859811084653856798556166)) (node (lf 16040452239) (lf 129757943210180) (lf 125355600674856) (lf 16040452239))) (node (node (lf 11342520453) (lf 1548349) (lf 1007715) (lf 139654889193596)) (node (lf 123705863954589) (lf 9371810785588751548590) (lf 3260675) (lf 123705863954589)) (node (lf 128105521225897) (lf 123709085556881) (lf 131951865233436) (lf 128105521225897)) (node (lf 132503030833321) (lf 7584161895) (lf 131953475846196) (lf 132503030833321))) (node (node (lf 46732801122323) (lf 106115557187765) (lf 974903) (lf 46732801122323)) (node (lf 1335331) (lf 141300197630113) (lf 3260715) (lf 1335331)) (node (lf 1053944579064430754) (lf 68725718605853) (lf 139648580960286) (lf 1053944579064430754)) (node (lf 4279914871868140961828) (lf 1958123) (lf 123158187999296) (lf 4279914871868140961828))) (node (node (lf 12349341844) (lf 9298023808194401697948) (lf 140754468831420) (lf 12349341844)) (node (lf 95119098552453) (lf 1613961) (lf 3285391) (lf 95119098552453)) (node (lf 4228259887) (lf 69825364451359) (lf 1335398) (lf 4228259887)) (node (lf 105015777091751) (lf 139104396091565) (lf 15033172052) (lf 105015777091751))))) (node (node (node (node (lf 1335429) (lf 12752183462) (lf 1957999) (lf 16107044948)) (node (lf 50029859676187) (lf 69823350956091) (lf 572024230805094494) (lf 50029859676187)) (node (lf 125906229436549) (lf 745549) (lf 85771570872336) (lf 125906229436549)) (node (lf 7449468967) (lf 140752589652176) (lf 16107462768) (lf 7449468967))) (node (node (lf 13221666949) (lf 12953526455) (lf 508966138500743216) (lf 1925222)) (node (lf 104464343359642) (lf 140200686117047) (lf 141304224686305) (lf 104464343359642)) (node (lf 1384489) (lf 15906611405) (lf 10940022812) (lf 1384489)) (node (lf 35737416572945) (lf 61029942616103) (lf 138549740404776) (lf 35737416572945))) (node (node (lf 112710479093893) (lf 68723570860061) (lf 958565) (lf 112710479093893)) (node (lf 123705863954577) (lf 292768064666533920) (lf 3211543) (lf 123705863954577)) (node (lf 8560118009301034123400) (lf 6241820693) (lf 98966650126366) (lf 8560118009301034123400)) (node (lf 7084346957107568115856) (lf 7584161833) (lf 12214501430) (lf 7084346957107568115856))) (node (node (lf 10537312389) (lf 139100906021021) (lf 8389615707) (lf 10537312389)) (node (lf 1351843) (lf 9445602264933327044768) (lf 3277117) (lf 1351843)) (node (lf 7315365933) (lf 68725718556701) (lf 12214255651) (lf 7315365933)) (node (lf 846777897163456660) (lf 68727060930637) (lf 131954281152576) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 3825655861) (lf 69826572574767) (lf 15033221216)) (node (lf 1286173) (lf 69823350956079) (lf 4686022498755334094910) (lf 1286173)) (node (lf 30239724216359) (lf 1679437) (lf 98965710602256) (lf 30239724216359)) (node (lf 11879702695) (lf 140752589553824) (lf 17046986878) (lf 11879702695))) (node (node (lf 2617434119) (lf 12953526441) (lf 8892402629997261095088) (lf 16108052592)) (node (lf 35736342749213) (lf 140200551866551) (lf 1157564759124345024) (lf 35736342749213)) (node (lf 3837174991453258285064) (lf 7449862223) (lf 105563585773596) (lf 3837174991453258285064)) (node (lf 91880723694654925561987088) (lf 531481937547378726) (lf 12080144436) (lf 91880723694654925561987088))) (node (node (lf 6493974569610265067656) (lf 68723839311917) (lf 8389566549) (lf 6493974569610265067656)) (node (lf 15100813469) (lf 106115691421873) (lf 3178789) (lf 15100813469)) (node (lf 1417379) (lf 23086235732) (lf 10603888670) (lf 1417379)) (node (lf 3691421747) (lf 16175145129) (lf 12214689846) (lf 3691421747))) (node (node (lf 30238650327059) (lf 139101174472877) (lf 2072701) (lf 30238650327059)) (node (lf 29139809902597) (lf 1613893) (lf 3293529) (lf 29139809902597)) (node (lf 11611185293) (lf 139103322218653) (lf 1335363) (lf 11611185293)) (node (lf 103366241058964) (lf 110016382146554406048989228) (lf 15033172035) (lf 103366241058964)))) (node (node (node (lf 9463472261) (lf 35737953542185) (lf 140203907735727) (lf 138553498501216)) (node (lf 8117288054694580748428) (lf 69823216705567) (lf 140754603065534) (lf 8117288054694580748428)) (node (lf 56627600613383) (lf 7315497029) (lf 123154966773776) (lf 56627600613383)) (node (lf 16040452263) (lf 4280131071041755430980) (lf 11274838056) (lf 16040452263))) (node (node (lf 9731907717) (lf 12819341499) (lf 958515) (lf 17047576702)) (node (lf 53330676293661) (lf 140200551833759) (lf 3195139) (lf 53330676293661)) (node (lf 128104984289447) (lf 16174948557) (lf 125354795368476) (lf 128104984289447)) (node (lf 132503030849705) (lf 62129454243941) (lf 12080431156) (lf 132503030849705))) (node (node (lf 1543675923) (lf 68723570810909) (lf 7852433461) (lf 1543675923)) (node (lf 15101075617) (lf 106115557105825) (lf 3162411) (lf 15101075617)) (node (lf 1925295) (lf 1810525) (lf 15771877406) (lf 1925295)) (node (lf 3691405331) (lf 876643) (lf 139650191573046) (lf 3691405331))) (node (node (lf 12416458901) (lf 139100905971869) (lf 563017030879117372) (lf 12416458901)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 3309933) (lf 88255274378863047984037892)) (node (lf 8707709976289488437388) (lf 69825498701915) (lf 15033720928) (lf 8707709976289488437388)) (node (lf 4353710855362368126998) (lf 132507057823949) (lf 16107044931) (lf 4353710855362368126998)))) (node (node (node (lf 10000375941) (lf 106115288719541) (lf 62129856946225) (lf 131956697071716)) (node (lf 52229017165847) (lf 69823216607263) (lf 141304359002305) (lf 52229017165847)) (node (lf 100617059377319) (lf 15906513101) (lf 138548129792016) (lf 100617059377319)) (node (lf 1450033) (lf 129757943210148) (lf 11275124776) (lf 1450033))) (node (node (lf 11342585993) (lf 35738222026805) (lf 1007667) (lf 11342585993)) (node (lf 10805829777) (lf 9371810785588751483038) (lf 3293443) (lf 10805829777)) (node (lf 128104984289417) (lf 16175079633) (lf 138548935098396) (lf 128104984289417)) (node (lf 132504104607917) (lf 62129454243881) (lf 138550545711156) (lf 132504104607917))) (node (node (lf 29139004465157) (lf 106115557187741) (lf 8523800679) (lf 29139004465157)) (node (lf 303139) (lf 7121298999747529801888) (lf 3309867) (lf 303139)) (node (lf 3288703013) (lf 68725987057749) (lf 11274616867) (lf 3288703013)) (node (lf 4279914871868140961812) (lf 1941613) (lf 125357211287616) (lf 4279914871868140961812))) (node (node (lf 12349243528) (lf 9298023808194401632412) (lf 140754468700348) (lf 12349243528)) (node (lf 125905692598437) (lf 1712265) (lf 3342703) (lf 125905692598437)) (node (lf 3288719375) (lf 69825364353055) (lf 1925155) (lf 3288719375)) (node (lf 104465954168998) (lf 132507057627309) (lf 15301640276) (lf 104465954168998))))) (node (node (node (node (lf 1327236) (lf 1515577) (lf 69826572574823) (lf 16912449620)) (node (lf 10404369013426366930962) (lf 35738356211759) (lf 572024230805094462) (lf 10404369013426366930962)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 86871082516496) (lf 6641602578041397330052)) (node (lf 4228243471) (lf 123709823778976) (lf 16912449571) (lf 4228243471))) (node (node (lf 13221798021) (lf 12416639145) (lf 141303419314353) (lf 16107044966)) (node (lf 104464343359630) (lf 140200686117039) (lf 141304224686273) (lf 104464343359630)) (node (lf 26940786663461) (lf 15906480269) (lf 92369446043676) (lf 26940786663461)) (node (lf 62126769446953) (lf 61029808365607) (lf 139649252048936) (lf 62126769446953))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 958549) (lf 918828892453707908)) (node (lf 123708011454623) (lf 292768064666468384) (lf 3277079) (lf 123708011454623)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 100066161770526) (lf 8560118009301034107016)) (node (lf 8855301943827497320616) (lf 16175145189) (lf 123157516910646) (lf 8855301943827497320616))) (node (node (lf 12147990677) (lf 106115557138605) (lf 8389615675) (lf 12147990677)) (node (lf 1368227) (lf 9445602263833815416992) (lf 3195211) (lf 1368227)) (node (lf 11879686309) (lf 68725718491165) (lf 12215148598) (lf 11879686309)) (node (lf 103366442524836) (lf 68727060930605) (lf 138551351017536) (lf 103366442524836)))) (node (node (node (lf 2483200005) (lf 35737953558569) (lf 69826438291535) (lf 15033262176)) (node (lf 51129505521685) (lf 69823350956063) (lf 17181958382) (lf 51129505521685)) (node (lf 56628003282983) (lf 6241787981) (lf 100065222246416) (lf 56628003282983)) (node (lf 12819243183) (lf 1153045214430625952) (lf 98967321215016) (lf 12819243183))) (node (node (lf 171148881407574023) (lf 864792845495992488) (lf 9445818464107209818288) (lf 16912449643)) (node (lf 35736342749201) (lf 140200551866527) (lf 1157563658807279808) (lf 35736342749201)) (node (lf 3837174995301750325256) (lf 1712209) (lf 10469531676) (lf 3837174995301750325256)) (node (lf 91882494582086001678942224) (lf 531485236149411878) (lf 12080283700) (lf 91882494582086001678942224))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 8389566517) (lf 7674566190327676371080)) (node (lf 123705863938193) (lf 106115691389105) (lf 3227941) (lf 123705863938193)) (node (lf 1532077) (lf 6376104027) (lf 123155906297886) (lf 1532077)) (node (lf 3959857203) (lf 1925227) (lf 15772074038) (lf 3959857203))) (node (node (lf 30238650327047) (lf 139101174472861) (lf 563017031416119388) (lf 30238650327047)) (node (lf 55528894308389) (lf 55531042086981) (lf 3211615) (lf 55528894308389)) (node (lf 15906218149) (lf 139103053652125) (lf 688163) (lf 15906218149)) (node (lf 1499191) (lf 110016824881924623630434348) (lf 15301640259) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 4362543157) (lf 131957436268718) (lf 139653010145376)) (node (lf 8117414157133615890572) (lf 34638307647519) (lf 17114710206) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 7315628109) (lf 125353990062096) (lf 56628540203047)) (node (lf 12819226767) (lf 4280131071041755430948) (lf 11274977320) (lf 12819226767))) (node (node (lf 11342520453) (lf 12685107355) (lf 1007735) (lf 138554572243056)) (node (lf 53330676293649) (lf 140200551768223) (lf 3227907) (lf 53330676293649)) (node (lf 128105521160359) (lf 14027432081) (lf 10469818396) (lf 128105521160359)) (node (lf 106114751766697) (lf 7047274597) (lf 12080472116) (lf 106114751766697))) (node (node (lf 1220629) (lf 68723570745373) (lf 1040503) (lf 1220629)) (node (lf 123708011454609) (lf 106115288670369) (lf 3195179) (lf 123708011454609)) (node (lf 1532067) (lf 68725718605909) (lf 131951999451166) (lf 1532067)) (node (lf 1482805) (lf 1007723) (lf 12885450816) (lf 1482805))) (node (node (lf 101165808386184) (lf 139100905906333) (lf 563013732344234044) (lf 101165808386184)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 3342701) (lf 88255274414894044026257412)) (node (lf 1433647) (lf 69825498701903) (lf 15302156388) (lf 1433647)) (node (lf 4353683833214512447510) (lf 132507057823917) (lf 16912449603) (lf 4353683833214512447510)))) (node (node (node (lf 11074117765) (lf 101717107974313) (lf 508967238281003088) (lf 138553766936676)) (node (lf 52229017165839) (lf 106115691405495) (lf 141304358904033) (lf 52229017165839)) (node (lf 95668787273890) (lf 14832738501) (lf 139647641436176) (lf 95668787273890)) (node (lf 35737416622121) (lf 1062977070777794724) (lf 11275165736) (lf 35737416622121))) (node (node (lf 1187977) (lf 68723839311931) (lf 811059) (lf 1187977)) (node (lf 12953329823) (lf 1581121) (lf 3318163) (lf 12953329823)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 139648446742556) (lf 6789194545579406164104)) (node (lf 106114751733905) (lf 7047274537) (lf 139650057355316) (lf 106114751733905))) (node (node (lf 46732801187861) (lf 139101174472891) (lf 8523800631) (lf 46732801187861)) (node (lf 319523) (lf 9445602264933595545776) (lf 3326251) (lf 319523)) (node (lf 4094042157) (lf 53332555767837) (lf 11275624488) (lf 4094042157)) (node (lf 4279896855820162596884) (lf 68727060930661) (lf 12885737536) (lf 4279896855820162596884))) (node (node (lf 12349341832) (lf 9298023808193998979228) (lf 139104060407996) (lf 12349341832)) (node (lf 99517145063557) (lf 1908873) (lf 3252619) (lf 99517145063557)) (node (lf 7449485359) (lf 12913153249393756454942) (lf 1335403) (lf 7449485359)) (node (lf 12752191671) (lf 139104127590605) (lf 835668) (lf 12752191671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b431ec2890589 0x86c10885908c7f 0x172c1dd85d08c83 0x191623184888c87) (w 0x56a323c45f0536 0x1a150c2a1054e 0xde432346498072 0xa6408681f28c8f)) (q (w 0x133426c80f50292 0x12c425b84b30972 0x121a325c45f0006 0x8dc045464d880e) (w 0x7d2045c095012e 0x1a40034095839a 0x193e2318472846f 0x7ee0c881fb0245))) (q (q (w 0x181430383f30bf9 0x194e060807e8ca3 0x195611582290b25 0x139a32bc0bf00fd) (w 0x2fc2a744e78a06 0x8b403f865981aa 0x197619e83848cb7 0x108a32fc4a30711)) (q (w 0x196c2ed46618776 0x3042a4465b8b32 0x196e03f865b01aa 0x1772331c2b503fd) (w 0xe6a332c5930796 0x8340ef466787e6 0x19ae23184848cd3 0x56a336c463090d)))) (q (q (q (w 0x39407c81010c36 0x19be145848881f3 0x121a338c3b70c15 0x32c290467388ae) (w 0x131626280708ceb 0x19a233bc1b702b5 0x7ca334c449039a 0xe3a0c1c1870306)) (q (w 0x10d40ec4187867a 0xfcc24041d983c6 0x10d625f84c883c7 0x163a25fc10b03e5) (w 0x132632a85ab045a 0x198232ac4570911 0x13c42744679880e 0x19ee0a4830709ba))) (q (q (w 0x137a33ec28103fd 0xb82260c1490982 0x10fc1cc44df854a 0x1a0610b82c88cff) (w 0x1a0e2c782270b51 0x1a0c11582210b21 0x167c11385cc8d07 0x1a1e1fc84808d0b)) (q (w 0x9d40f4468986de 0xab6156815a8d17 0x16c4346c0d50b55 0x1a461c883988d1f) (w 0x1a4e06680cb0bb5 0x1a5606680b90a9d 0x1a5e07280e70285 0x11f234cc4690911))))) (q (q (q (q (w 0xda41c2469b86d2 0x137626e81488d3b 0x122a34fc0c10719 0x101c1d4448b880e) (w 0x1a351c3910d43 0x8042b346a58a82 0x7040a246a781ce 0x9bc17346a9879a)) (q (w 0x95423946ab8196 0x3bc0ec46ad86c2 0x1ac61ef84768d5f 0xb2a359c03f00f1) (w 0xa2c0f946b58156 0x15c03e46b788be 0x1aee03280808d73 0x13e235ec25503b5))) (q (q (w 0x104c27cc30709ce 0x1b0614782c88d7f 0xc26c84ff096d 0x98c139815a8d87) (w 0x1b1e0e681da8d8b 0x7ca364c23b058d 0x1b3610486cb839a 0x9dc0ad46cf88be)) (q (w 0x8e415d426584ca 0x56a368c0a70146 0x7ac0f482ab02d6 0xd418046d383fe) (w 0x1b56077812a806b 0x1b3a36bc46308dd 0xa7c17046cf8516 0x17241ef85d08db3)))) (q (q (q (w 0x1b761f384708db7 0x12de25c84b70005 0x11ba25cc44d08e5 0x1b0c0a44315862a) (w 0x136626c81488d87 0xe5236fc43f03e5 0x96c0ad46e18876 0x9c4130815a84b7)) (q (w 0x1b8e0b581e884c3 0xa372c43d0911 0x7c2258c4b30962 0x11ba0f8c1f90872) (w 0xad424b41f987be 0x1b9e21e84728967 0x117c33746e983ba 0x1bae05c807a8cdf))) (q (q (w 0x954376c05f03b9 0xa2436646ef889e 0xf9c12984708de3 0xc1c27384ee8de7) (w 0x1bd60c9804889cf 0xb1a37bc0410101 0x69416542c78356 0x1bee12a852c8df3)) (q (w 0x9f212dc26704b5 0x112c358426782d6 0x9ec0a7827e8d63 0x9fe05582c484f7) (w 0x95425cc3650971 0x77c21f83968dfb 0x64e0c9804a8dff 0x12361d4843b0919)))))) (q (q (q (q (q (w 0xaf2380c4070909 0x124a0a7c14b029e 0x18c412d4703854a 0x9ac0ad425b84d2) (w 0xe441d5425d84ba 0x118c1b2847284d7 0x19ea383c44d0e0b 0x47a384c40f0822)) (q (w 0x1c2e10081ff0322 0xeaa386c40704d5 0x640f5470f880e 0x972388c0690102) (w 0x1c4e17282e70546 0xe3a38ac43b0751 0x1aea38bc3690666 0x95438246bb8072))) (q (q (w 0x1c6e1ef84708e33 0x5e03f801700f5 0x7ac0f4823504cd 0xa8c0de815a84cf) (w 0x1c7617082e7053e 0x193a38fc4050751 0x1c8e1aa87218886 0x1c0a322c4570c89)) (q (w 0x7fc2e747038946 0xfcc23d47258426 0x122e22b848a8e4f 0x1fa394c2070401) (w 0xc741c7472b81aa 0x1cbe324872a8e5b 0x1cc611d828105c1 0xaf2399c2070e5d)))) (q (q (q (w 0xacc1564735846a 0x1cde08281ea855b 0xacc248819503f9 0x7fc0c882008567) (w 0x7fa39cc15b0323 0x1ce239dc27d046a 0x64439a426384c6 0x178c131473983fe)) (q (w 0x1cec0f481eb02d6 0x7a40f5816b019a 0x84c2e08207046e 0x7aa131c7330436) (w 0x192403f46e38dc6 0x98e10382630e67 0x125a39dc4070841 0x170239ec281080a))) (q (q (w 0x80a39fc21b0426 0xab40ff4741831a 0x1d161c883ac8e87 0x7a40c886d30e71) (w 0x1ce615281fe8da7 0x1a9a159c2b30d89 0x84c2b3474783de 0x98e13182070e8e)) (q (w 0x1d06151874105c9 0x97e136825f02b5 0x86410d868f0e65 0x1cce13182070702) (w 0x158a38cc44f0e31 0x98e13187330432 0x1484283824f0df1 0x93c29546f98ab2))))) (q (q (q (q (w 0x93c29b47338ba6 0xabc24947498c52 0x39c090474b82b6 0x10661ed84188243) (w 0x48a20bc3db082d 0x39c08f412381ce 0x100e1ec8402823f 0x41a084c0e50211)) (q (w 0x39c0fd410781ca 0xfc61e883f083f7 0xfb21f7c3d107dd 0x37c08d43ed87a2) (w 0x104e1e984128237 0x3da07ac0dd01e9 0x117432640f781ba 0x1c361da870c8e9b))) (q (q (w 0x12323a7c2150d5d 0xf4c384448d88ba 0x1be610d86f88e13 0xa325c0dd0c95) (w 0x12d400144bd897a 0xe25d8002896b 0x52225dc4d50291 0x136c0a444d589ae)) (q (w 0x135e27483068293 0x12ea183c4eb060d 0x140c25a44bb8a02 0x135628184d4896b) (w 0xa267c4ff099d 0x13ec0a4400389f6 0x136e27884ec8293 0x135a25ec4f10979)))) (q (q (q (w 0x160418544d789e2 0x13ae2c0800689d3 0x1a276c0db000d 0x157c00344f18ada) (w 0x13fe2bb800689f7 0x1a280c571000d 0x162400345038ad6 0x1d462c680068b03)) (q (w 0x1a3a9c585000d 0x15ec00345678ace 0x1d5e2ba80068eab 0x1a3acc563000d) (w 0x149400345098a12 0x1c3622e870c8eb7 0x76a37fc0ef0dfd 0x14f233fc0ef0cfe))) (q (q (w 0x1b0a3aec2490496 0x77407681d1039e 0x114c33f41d183b2 0xcf417a83008cff) (w 0x924165475f878e 0x1c6e225871a8ec3 0x8343b1c1cd03b9 0x1d9e14782c48ecb)) (q (w 0x85c3b04769842e 0x1dae12487688ec3 0x1db62dd84070b69 0x18fa3b7c1ab0591) (w 0xf0431347718422 0x93c2944773876e 0x93c31f47758496 0x3bc22981da8eef))))))) (q (q (q (q (q (q (w 0xa9e15382e48ef3 0xeaa172c02303cd 0x1dee1c884070226 0x9aa34cc3750d31) (w 0x69c165477d8226 0x135c27a83f08eff 0x1e0622c83a889eb 0x52612c814909c9)) (q (w 0x96624e82a90925 0xe44272c1130759 0x1dee22f877a8f07 0x7fa3c2c32508f9) (w 0xa54244421d843a 0xf5c238862e8913 0x119c239462f87a2 0x5ec0bf84868f0f))) (q (q (w 0x1e2e0b083ee8f13 0xe5a3c6c2b50925 0x1264249478f87aa 0x1e4e21f83ac8f23) (w 0x1e1a3cac17b03e5 0x5e41354787847e 0xe441cb479782fe 0xeb23cdc4450f33)) (q (w 0xa040f9479d805a 0x1e861c883948f3f 0x13da043c0870141 0x2861e8878b0982) (w 0x1e2e22c83910f39 0x1d123d1c2b50ab1 0xf443c7474588b2 0x1e9614282c48f1f)))) (q (q (q (w 0x1a3d3c6e108e1 0x5f40434027804e 0x5f6007812c810f 0x96a135c45904d5) (w 0x9a12dc2690b12 0x178c185402781ca 0x1eae23584868f53 0x9cc3d6c3fb08f5)) (q (w 0x13f627e841284e7 0x13723d2c23f0f49 0xb223d7c19f0342 0x116c3be47b1851a) (w 0x9cc15684928efb 0xa8424942738932 0xdd426b47b38942 0x117c243437586ee))) (q (q (w 0x1ed623084e489af 0x79a3dbc16f03cd 0xbcc18047b981ca 0x1ef614482c88f77) (w 0x1a9e0f786a70e15 0x105a172c2e503d1 0x1efe249848f0332 0x7ca3cbc7970591)) (q (w 0x1f062308287022e 0x11c23e1c11903ed 0xd2c2cb47c58496 0x1f261a585988f8f) (w 0x1223e5c06703d1 0x28e05280a3032e 0x65e00b806b00f5 0x1f36103801709f5))))) (q (q (q (q (w 0x1b8c3e7c06909f5 0x163c2af85a10e86 0x169c38285968fa3 0x164c221824f0fa2) (w 0x1f46066852701aa 0x157c2d087cf0da5 0x1f3e06a84830b1e 0x11ea3e9c4a508f1)) (q (w 0x126c3a182b30f6e 0x1f442d287cf0b4e 0x164c32082170b1e 0x157c2d087cd01aa) (w 0xfcc23c42b3840e 0x1e9e22587a68c83 0x1f223dbc3f50861 0x47a159c5970566))) (q (q (w 0x127424847cd832a 0x1cee1dd873a8f9f 0x1c023e8c35d0e41 0xcbc211470188ba) (w 0x1f5e19e84308fab 0x1f661c883b5072d 0xe32339c4630ce5 0x3840f947db867a)) (q (w 0x66c05347dd81be 0xd2c2f547df892a 0x11141e083948fc3 0xe1a3f1c2eb05d2) (w 0xf7c3f1433f867e 0x1f9612787708fc7 0x17b23f3c3c30731 0x11404547e98fc2)))) (q (q (q (w 0x1fae05786c08117 0x1e403d8041045d 0x1fbe12481dc8fdb 0x8440e687f180be) (w 0xe403c47f3888e 0x1fde1a585ec8feb 0xbac17480ef0fcd 0x1f9e2f782e98892)) (q (w 0x1f23fcc26f0901 0xbac27247fb8082 0x1ff61fc847889cb 0x19404b801500f1) (w 0x1ffe05e86b2802b 0x200605e803d00ed 0x19ba401c1a50591 0xd541c3480588c6))) (q (q (w 0x2c41644807865e 0x3341c448098512 0x113c10481dc9017 0x2cc164480d839a) (w 0x9243b2480f8356 0x1cb639684809023 0x15c408c4491021 0x205619983869027)) (q (w 0x190240bc4070ce5 0x13942ca4641894a 0x206622d83cd0be2 0x16542f8845b09c9) (w 0x50c0da812289cb 0x1041808027028e 0x170c40c84e50456 0xedc2f84027867a)))))) (q (q (q (q (q (w 0x175a013c5ef004e 0xb2a272c21101aa 0x17cc18548198166 0x63e0c7842e9037) (w 0x13c43afc0390ebd 0x5cc2014027804e 0x100e01c84f082e7 0x1bda40ec06909e1)) (q (w 0x81c10982b309ca 0x1444144876e89cb 0x354069854b0bae 0x1e22a5c0ab0182) (w 0x170c272854b0806 0x9e40e80270bea 0xb0a201c03100f1 0xf342ca44e58516))) (q (q (w 0x14bc3f985d68a97 0x14ba37bc0cd01aa 0xda41b585f70dde 0x73410685eb1036) (w 0x20861248770903f 0x206c19986f7070d 0x9c2d6881f0bd6 0x93436e40278b86)) (q (w 0xdac05d83868b87 0x1bde14581f48dbb 0x76a40fc1a70845 0xeb42f848238496) (w 0x209e074839e904b 0x1fa2414c0b50589 0x2c41624027804e 0x20b6199881a9057)))) (q (q (q (w 0x1fa2417c2810409 0x13c401c8301105a 0x20b619e83008fd3 0xb12418c0b50ec1) (w 0x15b438548338492 0x1c2e3f483cb004e 0xecc175810b1049 0x69c1e385f4904b)) (q (w 0x209410282810586 0x11642f84825804e 0x20961258825106b 0x17e441bc49b091d) (w 0x17c41d48405080e 0xecc17583c70bea 0x175c41285f7106a 0x165411085ad044a))) (q (q (w 0x1fdc1038027044e 0x1c2e38587e90bd6 0x1fa60d380ad0595 0x1a823fbc32f0715) (w 0x12940f142eb85d6 0xfcc24c847883c7 0xba617485948d43 0xba2412c2a50405)) (q (w 0x20e638585ef0082 0x17d43f085ed105a 0x20ee38585ef0fc6 0x1f8c0d2854b0be9) (w 0x175c288852f0ec2 0x2ac06a80d3019a 0x1f842f6883900fe 0x144641d870b0bde))))) (q (q (q (q (w 0x9c288822705d1 0x11e2174c70b0bde 0xab440d83690802 0x17cc2b6849b0926) (w 0xc741c24401804e 0x1a8c2f8451188f2 0x144425285f50782 0x17dc41a870b0bde)) (q (w 0x206c3f085ed05d2 0xba42fb84010bf2 0x206a200c7e10bda 0x17dc3f085ed06d2) (w 0x1fea174c40105d2 0xba42d68221103a 0x8843534401804e 0x100401382e90b5a))) (q (q (w 0x6c012807c85d3 0x100617484f10037 0x1f9a278c1a50ec1 0x1654174881b05e2) (w 0x100411085ad044e 0x2b43b542e9804e 0x1446020807e8803 0x812297c16d020d)) (q (w 0x180c185454b856a 0x175e03485008b5b 0x141a2f7c1b10ced 0x2222f8c0b70162) (w 0xab424842398472 0x5c411a815a8bef 0x1ab22fcc47d08f2 0x58c23b467788c6)))) (q (q (q (w 0x66e0cd84168d5b 0x1ab612986ad03b5 0x113c06e80e11045 0x1dae05682c48e17) (w 0x11641d647e1849e 0x1f8e07180df0af2 0x13b23f3c34b0add 0x93c162481b80d2)) (q (w 0x208e19e842c903b 0x13b20c8c2210321 0x206c03e44ed8072 0x1fea276c4ed0442) (w 0xa2c3a6481b9036 0x38c06f83ac906b 0x38c06f870e9073 0x200611588008e1f))) (q (q (w 0xefc2ae822b1035 0x37c2bc83ad0af2 0x13b42b2845b01c6 0x206e018807e89db) (w 0x13b42b082170e15 0x95402f81e08e17 0x158422780dd01c2 0x1b642f741e189da)) (q (w 0x148c1b6847c8bdf 0x77c0ed805f0476 0x158422a80dd01c2 0x105412f447d89da) (w 0x20ee02080788db3 0x1f3a41ec05700f5 0xedc3a242a5854a 0xeec22c870e8e8b)))))))) (q (q (q (q (q (q (q (w 0xeec22c88388e1f 0x11f42b748398af2 0x20e641c858288fb 0xfec41fc4190855) (w 0x36c151829f02b6 0x47412f43fb8afa 0x7041fd82df0406 0x15742b285690e72)) (q (w 0x81c10c820d042e 0x13b42b0857d01b6 0x21063f3857287f7 0xfee41c83fb08fa) (w 0xb042b480cb05c5 0xb8e140823b033a 0x11f61fc83390861 0x1cba396c3690e59))) (q (q (w 0x81c10b856901b6 0xe32397c4ed0ac2 0x15e241cc0d30686 0xeb42bc484388b2) (w 0xfec1d980e301be 0x1c2c071c5871086 0xb8e17187dc87f7 0x1af606886bd0a45)) (q (w 0x1af43f387db0ae5 0x37407087e70ae6 0x38c27685610892 0x210439783fb0ad2) (w 0x1c4c12e85ee8d7b 0x148c06585ef8e82 0x15942b4856f03c2 0x86410682170aba)))) (q (q (q (w 0x15842be80db040e 0x17ba0f0c0e309da 0x76a06dc57d01b6 0x159422d87dd0e62) (w 0x112406e80e101b6 0xb9a06dc4ed0ac2 0x4ac0ed819d0476 0x37407080df078a)) (q (w 0x160c27685610892 0x89426f457d8d7a 0x116c22b85650b16 0x15f406d855c89bf) (w 0xb8c09540db8196 0x8942ae8565078a 0x8ec26f80db045a 0x37406f80cb03b6))) (q (q (w 0x160c37785230892 0x38427685610d7a 0x38c1fd856903c2 0x1c2c2c340db8ade) (w 0x1c3c2bc40e38ad2 0x12ac42041e18b06 0x19a20f0c0db03c2 0x89c3fd42e380ae)) (q (w 0x38406f86b70aca 0x15840f08569042e 0x85c0ef805709da 0x37407081e10ad2) (w 0x37627685610892 0x15cc24d84a301c5 0x3742c580db0696 0xefc2bc40db8ade))))) (q (q (q (q (w 0x36e3f180db0aba 0x9aa06ec32702e5 0xedc3c540df876e 0x38e22e82ea81c3) (w 0x1a8a0b9c3bd0ef5 0xedc3cd41e1876a 0xbae227867684d7 0x1bfa1dac3d109e9)) (q (w 0x86c15943fb88a6 0x13b61dc877c89bf 0x1d920f0c45d03c1 0xf0c30c44f58892) (w 0x3bc3344523877e 0x3bc22983988abb 0x1b0a1ccc3b70722 0x5ec11880550f3a))) (q (q (w 0x7dc09581df03b6 0x44c23081cd0d96 0x57c0ed456181b6 0x44c0e685610256) (w 0x158400581de8ac3 0x4b40f78027039a 0x44c1dc84530ac3 0x13b41e980ef0722)) (q (w 0x3ce07981de89db 0xeaa2b2c11303ed 0x15a60bf817b0dbe 0x1f2a2b7c61b0615) (w 0xf841ca45738456 0x2a405c8088872b 0x116c2ea40a9814e 0x146c18543e188ae)))) (q (q (q (w 0x15f61b6847e8af3 0xe2e19c836b0715 0x160e0bc81850845 0x7d40f9802d00e1) (w 0x98c28882b28b0f 0x126c3c6458b840e 0x19de06d87088bdf 0x12c20e8c0db03a1)) (q (w 0x36c00144b181b6 0x12d606d84b48007 0x12f225bc0db096d 0x36c26e44bd81b6) (w 0x130606d84c089bb 0x12ea26cc0db09b1 0x36c26a44bb81b6 0x19ee06d867a89ab))) (q (q (w 0x522351c0db0f5d 0x36c050414981b6 0x36e21c86e48143 0x10e62e483b70b95) (w 0xa3c05882170589 0x1b0e25e84dc8d7b 0x1b960b781670859 0x134607a84bd09a1)) (q (w 0x12dc26e84cb010d 0x18441854087897a 0xfe419a84288997 0x1bfe07781de8ddf) (w 0x18aa36cc6d90f9d 0x7fa384c45708b2 0x3c268470b844a 0x107a268c1db03ba)))))) (q (q (q (q (q (w 0x1c3e20584850656 0x3c622480f103b5 0x104a10fc21f03cd 0x17c374441382fe) (w 0x88439b471386ca 0xc741c3472f80d2 0x11543f84325864a 0xf6c19e84288e63)) (q (w 0xf6423d473787b2 0x1d961a584ca8e83 0x4ba3bdc11303e5 0x7343bd477d8226) (w 0x1e2e10c84590ef7 0x13aa04ac20d0129 0xb3c168878d802e 0xb46231864c859f))) (q (q (w 0x132c326c34b0c05 0xf1c18487370f37 0x1cdc255879a8e6f 0xf1c1cd47378612) (w 0x44c0fe85ce8f37 0x206c09741fd8216 0x7f42d0862d077a 0x186c39b82cf033a)) (q (w 0x1c9416d82d90b42 0xb662d082cf05b2 0xde417080c30aa9 0x118c39084850476) (w 0x18d2061c459080e 0xd7406184858922 0x11e2061c60307b6 0x18c43a0826f06e2)))) (q (q (q (w 0xf6418483810186 0xdc61ed87ce8187 0x77421f81fd0755 0x17c1b88635080e) (w 0x9bc13485390b72 0x98c2238459077a 0x118c24243718476 0x111c1ed835508e6)) (q (w 0x18c4170823b0c06 0x1c961ed8490890b 0x18d420387f70845 0xb841b884850e4a) (w 0xef4061861101ae 0xcbc1c640c38c06 0x1c9431a84070846 0x1d942d0862d077a))) (q (q (w 0x67430180c305ae 0x5440e482cf0612 0x186c39b862d02aa 0x1df2061c2d90b42) (w 0x7f409740d78426 0xc439541c98772 0x193430882630392 0x30c2d082cf033a)) (q (w 0x16e408986d48393 0x81c11282290b9e 0x30c1dc819d0392 0x72611680c38b42) (w 0x30c39282db0a21 0x19820fec2cf0392 0xb3e25484cb0662 0xf6423d82d50a21))))) (q (q (q (q (w 0xb3c06186310392 0xc240df8579033a 0x18b40fe8635080e 0xb3e31880c30382) (w 0xe141c680d106e5 0x198419783310c22 0x18d423684070612 0x15e40e0862d03fa)) (q (w 0x6740618309037e 0x144406141bf859e 0x30e0df82db0392 0x18c40aa825b0e81) (w 0x72602b84f4837f 0xaca0fec06909d5 0x19c04442cf84c6 0x8ec382825a85ab))) (q (q (w 0x30e061862484b7 0x1fa16bc0ad0d81 0x2c42aa42d981a6 0xdc614082b50592) (w 0x1e4242c065000d 0x3e41ce45798192 0xf640ac81550c36 0xe76020865281f3)) (q (w 0x16e2078c24701e1 0x80a329c6310496 0x125c31a4203844e 0x1c961ed84968dab) (w 0x1b52395c21109c9 0x1b561ed82810516 0x173a39bc0c30bc6 0xb2411d821f0daa)))) (q (q (q (w 0x30c2f1819d0596 0x20b406981ca843f 0x180c17c834b0c22 0xc240aa815100fe) (w 0x8ac0a180ff0186 0xbe607c83930082 0xa0439b82030b9d 0x30c2f1819d0586)) (q (w 0x14e42be86308407 0xf6411d82490496 0x184410180c30bc6 0x16e410b86030696) (w 0x80e06185e305f2 0x173a17cc3db091d 0xc2610382110402 0x117408987930d6d))) (q (q (w 0x13a3b2c3bf0e6f 0x155402586c10156 0x30c2f1819d02aa 0xbec01280210ffe) (w 0x5440e381c50686 0x30c2f184df02aa 0xd0c275803509d6 0x5540a881c7038a)) (q (w 0x8606182030c22 0x2ac01ac82f0591 0x13e06185e3033a 0x178c0ce80b50069) (w 0x194275477d8186 0x1df429c86b30f27 0x137c39b85cf009e 0x178c31285a1077e))))))) (q (q (q (q (q (q (w 0x54410181c50042 0x1312010c1550186 0xdc2027c1d5096a 0xdc606185e3033a) (w 0xf6c1a1849f0851 0x19c35944b587b2 0x2ac05a85b90a72 0x67436a82c90d9a)) (q (w 0x189422c80c30bc6 0x173c1b88204898b 0x184426f84c506e3 0x71c0108635096a) (w 0x5540a88203038a 0xdc2262c0c30bc6 0x178c26f84c50226 0x12d430885a10c4a))) (q (q (w 0x7140e380210c6a 0x5540a880c30406 0x71612785388043 0x1fa101c0ab00fd) (w 0x3240e3813d0276 0x8417c84270396 0xdc60a881550186 0x1d84184821f0b71)) (q (w 0x4ec10183710a72 0x109c0e3813d0272 0x6740aa815105f2 0x4e601080c30bc6) (w 0x87e232835708dd 0xa2c0ce82030591 0x178c10881390c6a 0x4f6010813d0186)))) (q (q (q (w 0x189401083b30e6d 0x178c10881390c6a 0x4f609e80c30b42 0x4f409d87370b41) (w 0x189401083b30422 0x4e431a80c30bc6 0x88423d86528273 0x173c11d83d90402)) (q (w 0x5440e384270272 0x674161802102aa 0x173c41780c30bc6 0x4ec100413d8272) (w 0x4e42e78021027a 0x8609c85cf0e52 0x1d842dc870d01f1 0x1fc05580c90a72))) (q (q (w 0x30c2f1810b033a 0x4c409981350c4a 0x18b40e581c70042 0x3e6061815502a2) (w 0x4e60108155023d 0x1844416801b09d5 0x4cc09886030696 0x8407c8139026a)) (q (w 0x3e601f82d88037 0x1c9424f81fb0396 0x5441a5861105f2 0x18d401080c302aa) (w 0x11c200dc6030036 0xa2c168402188c6 0x4c601e851a8187 0x772061c45d0185))))) (q (q (q (q (w 0x38425e41338476 0x4e625d84f2826b 0x15f209dc2850f55 0x110209ec3d904ea) (w 0x69c16141c783aa 0x11941a7846e8397 0x80e24d82f883ab 0xe8a168c15f0cf5)) (q (w 0x135426942d987b2 0x11bc187841e8613 0xc2408d430f87ca 0xc260fe807a8237) (w 0x1d321b8c6f5014d 0xb121f2c4070e2a 0x30418444278166 0x5640aa81ff057a))) (q (q (w 0x6fa184c2210906 0x2920dfc6310952 0x18c409e80c10112 0x6fc0aa81590576) (w 0xf4115807e8883 0x69c28d85a101a6 0x129431644658ede 0xb2411d874108ca)) (q (w 0x11042aa80ad0c7e 0x120c18485cf0516 0x178c318813d0a72 0x2004024413d837e) (w 0x1b4405282d502aa 0x6fe0aa81590576 0x168415dc7370c49 0x173c24180c1037e)))) (q (q (q (w 0x178a0dfc5e30612 0xaee18485cf0576 0xaec2d0822b0f19 0x3340e287668577) (w 0x6fc2aa82bb0156 0x1e3209ec13d0bc6 0x4f609e80d50452 0xb6412486af0c35)) (q (w 0x19401180250a72 0xcf421741bf80ae 0x6ac36041c5894a 0x30406985550a36) (w 0x4c403c42bb8156 0x13d427280570356 0x13ac0df87f48263 0x4f42dc82270b42))) (q (q (w 0xaec3c685e30576 0x71431641bf8bc6 0xf641ed81bf038b 0x15f429c41bf8036) (w 0xf64098823b0492 0x4c615d813d0b72 0x4c42d0877b0c49 0x173c22b85e30516)) (q (w 0x71409e85b9037e 0x6c1ec83db0c62 0x5427541318c22 0x180c3898539019a) (w 0x5440ac846d04f2 0x1124125864f06aa 0x178c308813d0b72 0x1aac0cb41318262)))))) (q (q (q (q (q (w 0x35409e801b044a 0xdb43fc41518952 0x13d42dc41978952 0x8ec23d41bf827a) (w 0x65c29c805f037e 0x12a430181510b9e 0x54609e85b907b2 0x65e06a82250f19)) (q (w 0x15c1c382fd00f1 0x112423984f506aa 0xbec1cf41bf81aa 0x3a4077861b05fe) (w 0x44c31241c587b2 0x1e401881c5025a 0x71609e85b90f26 0x7142d0822d0f19))) (q (q (w 0x173c0df82550a72 0x5443188463032e 0x4f42dc813101aa 0xdc27541318c22) (w 0xb3c10381fd00fa 0x4f608583ae806f 0x85c2f180d50b15 0x184409880370b72)) (q (w 0x15543bb8538806f 0xb12098c0c1019a 0xd0c2174151813a 0x694316851b093e) (w 0x6c1ec83db034e 0x5744038424832f 0x1c6a0b1c1630d5a 0x58c26884d908ce)))) (q (q (q (w 0x11240ed85f3079e 0x7d40bc802d096e 0x4c42f982c30d96 0x11240e681db001e) (w 0x4c612584f5042e 0x1e340fe80cd04cd 0x128c39282030442 0x64275416385f2)) (q (w 0x14e4033807903da 0x65c161823b049e 0x3043c6822b0b42 0x5640aa81630572) (w 0x80c31887250502 0x55617c84a30bc6 0x56612581970585 0x2ac069876f0a35))) (q (q (w 0x5642d082270f1a 0x127c31681550b72 0x1c9414084a30bc6 0x65e101863105f2) (w 0x116c27a805b0261 0x92c0ac81970b9e 0x80c31881550b72 0x18b42f187250502)) (q (w 0xbe42518603093e 0x173c0b185b88263 0x178c0988211042e 0xdc31a82f90946) (w 0x208c31640378c22 0x6c1ec83db0776 0x189401b83b30c22 0xde21d83aa8037))))) (q (q (q (q (w 0x4c60c081890755 0x76a00dc64d0035 0x55616186cb024e 0x5662c38003098d) (w 0x15820b1c45b0129 0x200a0c4c0ef0722 0x42c3654197816e 0x7160748668837f)) (q (w 0x7f6196832b0845 0x11c2101c49b0925 0xdac3d4426787d6 0x3bc12481d884f3) (w 0x99e12682668577 0xb5603382210d15 0x209216cc2210401 0x89439c42f9844a))) (q (q (w 0xa8c073815a85f7 0x6c0ff8201053e 0x2e005817c85fb 0x141a0bec2210ba5) (w 0x76217fc0c101a6 0x1222184c0eb048e 0x3ac32543cf88d6 0x4aa1ecc0ef039a)) (q (w 0x3340c343db82be 0x30429043eb86da 0x129425385da884b 0xe8c00f852e8883) (w 0x127424d85da88cb 0x3ac12881d888cf 0x122608983ae88df 0x12d62d884a50b75)))) (q (q (q (w 0x13162e384a50ba1 0x56a150c01b0541 0x6c132415b8036 0x98600d826084cb) (w 0xab212ec01b04b9 0x6c38e42ad8036 0x97e00d825e89a7 0x1d2a272c01b0d89)) (q (w 0x6c36944eb8036 0x14be00d87428a37 0x9ca185c01b0615 0x6c3d942738036) (w 0x155600d85f88a73 0x1b622b0c01b0bed 0x674095401b8036 0xa1c26e457d81d2))) (q (q (w 0xb5405c85468b0f 0x128c250861285ab 0x1041e6882c8b17 0x16e605f86748b43) (w 0x13722e7c24b08ed 0x149a2f1c23d048e 0x3940f545f3849e 0x17e60cd80a68bef)) (q (w 0x1252301c2b70fbd 0x180c2754495880a 0x1a54212853289d7 0x180e0328756884b) (w 0x14b2308c4cd01e9 0x56a30dc0d5019a 0x15ca155c2b10556 0x127c31b42b184ea))))))))) (q (q (q (q (q (q (q (q (w 0x34c28245738936 0x1c5c1854625819a 0xa8c14f815a8c5b 0x18c62068486853f) (w 0x104e24384130585 0x18d625584a50bcd 0x1ea325c40d0841 0x374014464d8182)) (q (w 0xbf428d4653873e 0xd0c1c746758dc6 0x1a2e20387148687 0x7920fcc6e103f1) (w 0x192a130c06704c2 0x45c1d5464b8f12 0xbc41cf43ab8812 0xda418546ab87ea))) (q (q (w 0x66e0cd84968d5b 0x63409146af814e 0xd8c1ab867a8247 0x4e609c83ec86af) (w 0xb9a1f6c3350861 0x1b0a218c0cb04ba 0x6cc0ad46c38232 0x82437b41b38372)) (q (w 0xa0c2c341b9839a 0x123633b848c8b0f 0x82c0e684550dfd 0xf6607683d88d8b) (w 0x105a368c46f03a1 0x31c2a146d3832a 0x1a5e02086968dab 0x1b662ce83c50c4d)))) (q (q (q (w 0x18620e2c05f0389 0x1ea2370c61d0776 0x63421546f786d2 0x9dc20a8560831b) (w 0xee43cc427784ca 0x6360ca818c8773 0xe3a215c4bd0bc5 0x17e4259438f819a)) (q (w 0x3ac0ed4561856a 0x1aae1e386aa8bf3 0x11f237fc49f1071 0x110c36b447d894a) (w 0xfae25283ea8daf 0xcfa184c2150611 0x117c0dc470d81a6 0x2860b080a08373))) (q (q (w 0x35a079c45301e5 0x118424440d7877e 0x122622786f288a7 0x173a379c44f0f89) (w 0x11841d545cf889e 0x9de24c82768757 0x1cda389c44f0e25 0x17dc28d471d841e)) (q (w 0x15a608b85688a37 0x1dea392c2090ec5 0x82c1ec472988be 0x1cde12a871287b3) (w 0x1ca22b4c4610ad1 0x2ac1c4420b8416 0x1ce635686a08e53 0x18b23a0c2810f15))))) (q (q (q (q (w 0xf1c33347438182 0x11ee3c2847a8ccf 0x114a1dec3bd0255 0x17c29b474b880a) (w 0x166c1db859c8e9b 0xefc2d147638a46 0xedc31547778776 0xedc2da477b8c42)) (q (w 0x19c4306477d8b66 0x15dc1db857a8ce3 0x1b863b986e08f0b 0x1dce2dd83bb0b69) (w 0x7623c6c23d0141 0x67c3d841298252 0x1e661b485ac8f27 0x14c21cbc0a1072d))) (q (q (w 0x94426e47af86da 0x73c0ee42518482 0xb1414286a28f63 0x9dc34442858596) (w 0x12c4261806284ef 0x69c418406385d2 0x69c0d5850a8963 0x1a8e112807e8987)) (q (w 0x1ece2b388110eb5 0x12f227ec4c109f9 0x1f16128805900ba 0x15923e5c05d01e5) (w 0x1043544565839a 0xa8400d47dd845a 0xce41c2401b84da 0x1f7e20c842e84db)))) (q (q (q (w 0x3bc3c781130311 0xee409380de8313 0xe403e40df888a 0x1cec20380de8f1f) (w 0x1ee63dc856281bf 0x4ac267800d01ed 0x102408980d709b2 0x102619b830a81ef)) (q (w 0xe6a3eec0e70fb9 0x1fea18cc31d0632 0xedc2ee431d8456 0xeec2ef439b8bbe) (w 0x104424347e38bca 0x1b542c947e7851a 0x1fc606983868dab 0x1cea3b5c2490ed5))) (q (q (w 0xcd418547f58346 0x1fe6067833e8fef 0x1caa071c0e30be9 0xa3c3b545f5833a) (w 0x1fee14682c28ed7 0x18a13fc23b04fd 0x2b43de405580aa 0x2d405b850480c7)) (q (w 0x169c14585908f7b 0x201e1df83a89003 0x80408584590761 0x1e021d8c3d507a6) (w 0xf4c1d88685077e 0xec631185cd07aa 0xf562db86f30bc1 0x52c19a84190dc9)))))) (q (q (q (q (q (w 0x20e04182328b6f 0x13c2342c49b0f7d 0xdc24346e58166 0x18c614e86308f03) (w 0x204606a84a90c59 0x11da40dc05f09e9 0x1342219c4750866 0x17e223ac3e707be)) (q (w 0x1dc4352425384a6 0x20aa268c5670a06 0x13dc1f845f98512 0x92435e43f18982) (w 0x34412e82e089ef 0x1614203875481a3 0xb0a12ec0050fba 0x8843a342e18496))) (q (q (w 0x1f7611387468eab 0x13a2411c7470acd 0x844411482586d6 0xdfa411c005040e) (w 0xc6c27444e789ce 0x34c415c38d0712 0x14280482f8936 0x21061df871c9063)) (q (w 0x1d44044882f0145 0x55c26880c11082 0x1d6c2bd85670a06 0x1e443a844d1800a) (w 0x1dfc140828b0ea6 0x13442ba80b5058a 0x55c0a6875b04fa 0x142b385031046)))) (q (q (q (w 0xa0c161414d8476 0x170c0d3881f01ee 0x127c197858507be 0x11cc1aa8389070e) (w 0x3de1df857f08e2 0x3dc13ec43b0759 0x208c22c83bf0226 0x6840e9867a81ef)) (q (w 0xcb41a78363033e 0x193c39586b70ce6 0x3dc2c6828b100a 0x16241a58575019a) (w 0x13ec089814d04ea 0x7b40f5823b0456 0x15ec2bf856d01ca 0x20c422385031046))) (q (q (w 0x3de00285670ac6 0xd94127827d08e5 0x1b7a0d0c44708b2 0x150405283ad0502) (w 0x9f61a5857483d7 0x7ac04c82b90406 0x208c22c815702a6 0x20c42b381a10b12)) (q (w 0x22400285030af6 0x1d44002875b02ae 0x5343dc80751082 0x159c281857b0226) (w 0x2262b18067000a 0x15041a5839d0ae9 0x140c41885670ee2 0x8ac3dc823b000a))))) (q (q (q (q (w 0x19c3ad80890abe 0x1a5a044c0050ac6 0xecc1df855f0456 0x3dc2bd85630112) (w 0xeb2044c5630eaa 0x7740ec843f024e 0x69428486b300ae 0x92c16282c30156)) (q (w 0x814140882308b2 0x1f7427d83bf01ce 0x17c36840f7800a 0x5362bf856d0492) (w 0xbc40d0c3ff0745 0x1e320f5c4e901ca 0xb14135819f034e 0x9ae07780b10d02))) (q (q (w 0x1a141b4849b0ff9 0xad4352826b0aea 0xc342c48281000a 0x24c02180a284d7) (w 0xdbc05c847f0652 0xbb408a814d0a4a 0xe643a2833507f2 0x201c20384110ea6)) (q (w 0x54c135858d057a 0x13ec411845902ae 0x7ac27f83910fba 0x20c422380f70b12) (w 0x39c102857b0a06 0x1f42049c4e9000a 0x1d042b340f78496 0x1a840cd4115800a)))) (q (q (q (w 0x1d442a085770152 0x55c36786f10312 0xdbc08a8113000a 0x92c12485890a4a) (w 0x111c281882308b2 0x1404985671062 0x150208ac57b077e 0x17c29286f10dd6)) (q (w 0x44c22c84f500ae 0x15ec27d822f022a 0x159c0eb88310a06 0x205208ac0050126) (w 0x1ac13e814d86d6 0x6260eb80051076 0x73402d806102b1 0x4540c488308337))) (q (q (w 0x17c3d941898112 0xae40c480b90eb6 0x14281815702a6 0x62604480931062) (w 0xeec3c286ab0ea5 0x12320f5c0e5000a 0x15d414583750d32 0x1a2424c84a50b1a)) (q (w 0x9ae186857f0ada 0x1d4215cc28b07c9 0x105c15c82bd892e 0x14942f1826b0b0a) (w 0x92411e82470b12 0x54c27a823b0496 0x11640f587c10afe 0x142b381cd1046))))))) (q (q (q (q (q (q (w 0x105c36782bc8573 0x162425e826b0232 0x92c11e82470bc6 0x15b40a980050476) (w 0x3840fb426b8afe 0x133c25b80f50232 0x11642bf856d09b2 0xb2c055883a81c3)) (q (w 0x12c04c819a857b 0x10c366804d0232 0x142414180c9007a 0x6740ae81ab01c2) (w 0x454092856d02a6 0x1cc4292826b0d8e 0x1f0415c805b00c2 0x11640c481eb039a))) (q (q (w 0x111c28188230af6 0x22404985671062 0x4542c282bd000a 0x1cc4292826b00ae) (w 0x1f0415c805b00c2 0x7ac4118831039a 0x22404985670312 0x14281857b08b2)) (q (w 0x2bc27181ae8087 0xb1408c819b096e 0x57407082830d9a 0x1b1c08a81250ada) (w 0x184398852504d6 0x7343e082b900b6 0x15ec22c818903d6 0x20c422385031046)))) (q (q (q (w 0x1404480930ace 0x502025c0430836 0x1241e481c3007a 0x150407880a90aee) (w 0xb0c141828901c2 0x9ac36380430096 0x1cc402d80610a4a 0x6240f587c10572)) (q (w 0x39c0728115024a 0x15ec22c815702a6 0x20c422385031046 0x140498567039a) (w 0x1aa021c4e90112 0x1243ff870d0122 0x54c00280a7014a 0x12e3c584fa8093))) (q (q (w 0x10428882db027d 0x3943c5855f045a 0x1402026c04301ce 0x20442ba806b8696) (w 0x1aa044c043000a 0x1341c4406b800a 0x1242928281104a 0x8340eb88310e6e)) (q (w 0x16242a08043017e 0x12603585750112 0x14339825d0095 0x1624024829b0086) (w 0x128c41540498112 0x136021804b81aa 0x1d44026806b0ae9 0x1d1a024c0050092))))) (q (q (q (q (w 0x159c021804d844a 0x1d4a024c049000a 0x6740d482e70956 0x1d6c28480d704b6) (w 0x19c018803f09f6 0x35403d807f0a22 0x1d1c2b3844702a6 0x1402182290ae2)) (q (w 0x2262b1857104fa 0x1d44035804b0ae9 0x1402480430112 0x12e251838c8093) (w 0xe32035c2930f55 0xa6c1054089818e 0x24e18d83888123 0x1c024c0490af5))) (q (q (w 0x95c325867a814b 0x2a61b3835b048a 0x1c6a063c0d50cbd 0x118c36b870f0152) (w 0x4c43cb40a987be 0x1b9c3bc40e18722 0x69405782ca81cb 0x59c0b7883e81cf)) (q (w 0x69c1de40f18296 0x4c60d382e0822b 0x20620a5c43d0e35 0xd2c3044153849e) (w 0xa2c10482c482af 0x2bc4014167849e 0x6a61fe83ec8313 0x1e2045c36b0115)))) (q (q (q (w 0x34c1a141af80ca 0x61e356818683d7 0x1f6a105c3390615 0x1f62122c4ab01aa) (w 0x11141f1873b02ba 0x96e0f085b484af 0x97606582a70861 0x1eda135c34b0b61)) (q (w 0xd2c2d7427d866a 0xa9e3ba87208527 0xc2a15cc7750ee1 0xb1c28642bd8636) (w 0xb9e14584d6858f 0xbb6103877f0d05 0x7fc0698281058d 0x29401c82ed00fe))) (q (q (w 0x23405682b90b52 0x6cc0ba42c7849e 0x28c0ad801d0046 0xabc3f68325045e) (w 0xc2c00b82b70472 0x30400386af0ac2 0x106c2b182c70a8a 0xafc236808d04f6)) (q (w 0x7432785be803b 0x9ac1b2824f0886 0x5d63ce87c2803b 0x19020d9c2f10615) (w 0x1df42d8827b8d5a 0xabe2d7834b0ee6 0x9ec15bc2930b61 0xadc40885aa84f7)))))) (q (q (q (q (q (w 0x16fc41b82b6858f 0xbb613d84050eda 0x16bc1a586850b61 0x1c34286432584f6) (w 0x3041c343438d5a 0x1040d9830086b7 0x15143f582cf0796 0x1ab419285bf06b6)) (q (w 0x9ec2dd83430356 0xd0c0d587d5058e 0x9ec2dd82c7055e 0x16ca0d9c2b705da) (w 0x15520d9c1b304b6 0x80c24d86ad0332 0xa4c2d8825b906e 0x6ce0d985bf0ac6))) (q (q (w 0x11617980450651 0x12d419e86ad0709 0xa4c0d985bb0b62 0x9ee065807e8367) (w 0xabe1c682bd0711 0x6cc2de42c78946 0xc960af82c885db 0x123a010c4430041)) (q (w 0x66624985550332 0x11a1a1c0cf070d 0x11e02880530192 0x14e06680650115) (w 0x11dc21d817508e9 0xeec27a805908e6 0x8340e6845b0886 0x1194194408b84aa)))) (q (q (q (w 0xd6e09e82048653 0x41418582f70341 0x1b8c297851a8343 0x1454057854e85ef) (w 0xcb41a786be86cf 0x1954243817f083a 0x11b431784570586 0x193c23186f3062e)) (q (w 0x54a0bfc4430496 0xcd41804399834a 0x104c18b84f8877b 0x115c221872108e2) (w 0x118c239834f08c6 0x19cc322832d0886 0xa8602482a087c7 0x934161816108e1))) (q (q (w 0x105e3bb86d88827 0xcfa20ec0d50095 0xf1c13e40c5818a 0x1ae22f806a84fb) (w 0x1a8a10fc44d043d 0x129c3934431817e 0xaee10a82ba889b 0x94a1f8c3d107e1)) (q (w 0xf4c27e4253889e 0x11c62fb867488cb 0xf9223bc04909d5 0x17dc17b43e588ba) (w 0x39622580e485ef 0x5fa0bac46102e9 0xf04054417f842e 0x66e174819a8153))))) (q (q (q (q (w 0x154223ac44f08e9 0x155a246c553076e 0xf5225ac5530776 0xab424943d187a2) (w 0xdb413a8096855b 0xf563ca812a812f 0xe3225bc0b31005 0xdb419f40938126)) (q (w 0xdb440540cf819e 0x85c15885b4899f 0x18ac05786c1059e 0x129431381ab0936) (w 0x146426784a90bbe 0x2ec0a640cf819e 0x33e18580cf0aa6 0xac625987cd0a95))) (q (q (w 0x6ba259c0cd0eb9 0x53418541af8072 0x13461a58614899f 0x160226bc0690b01) (w 0x1f1433444d98072 0x138e10684490d8e 0x18a2274c34b0c0d 0xc72275c5a5077e)) (q (w 0x13a430a431d89ae 0x136426b807889f3 0x147406984d089af 0x2ac31d86c1034a) (w 0x1d2c31444d18ab2 0x14743b78573091e 0x137c26880ab01a6 0xc742d284d709d6)))) (q (q (q (w 0x179c2ac82890c0e 0x13461448188863b 0x13a430a80c10639 0x8dc17b431d89ae) (w 0x162418e85d302fa 0x5f406a84f882fb 0xedc3d0417d89ae 0xb3c162431d888a)) (q (w 0x124c17982810b42 0xe143ba800706e6 0x158c0d9833d0b7a 0x127c15780cd0156) (w 0x54e0d58152859f 0x15e201dc03b0f75 0xcd43dd403f807e 0x158c324830b0eb2))) (q (q (w 0x99e225826689af 0xd54390803f0ee9 0x62428680d3070e 0xa3c2b1858f09be) (w 0x14a43ba870489b3 0x89c0038017019a 0x16fc223856309b2 0x1366176820b059e)) (q (w 0x1d7c2db85a1020d 0x137e1e386ab05e2 0x133a26cc4d9056d 0xd2c2d884e9819a) (w 0x13642dd801d0a52 0xa041ad44d985da 0x16fc3b683e509d7 0x106c22c80c10ac2)))))))) (q (q (q (q (q (q (q (w 0x151413585b50776 0xf3426b426b89b2 0x13642a285bf0562 0x133a158c26b0b76) (w 0xd5415384d78182 0x82c25283870b7a 0x151415b80c1055e 0xac413585bb09b2)) (q (w 0x9142d5420b8b5e 0x9ae14985b10416 0x16c4153c0d5058d 0xac610585ab0526) (w 0x11643b684eb102d 0x16ac40885bd0b6a 0x9ac3b985bb0416 0x16fa105c2930b62))) (q (q (w 0x12ea105c20b0562 0xb3c15b426b850e 0x16a415c82ec850f 0x15142d585290416) (w 0xa4e15b80cd0182 0x16fc3ba87070b5d 0x61a143c529050e 0xae615b82b1894a)) (q (w 0x16f414381af0eb1 0xa1e2d582930572 0xafc34784ab055d 0xa1e15b8381050e) (w 0x2be14480af0edd 0xadc26780cd056d 0xb1c00e85aa8527 0xa1c2dd81b30b7a)))) (q (q (q (w 0x14a415b85bf0b5e 0x1a3415b42b98526 0x6cc00e85bc858f 0xa1c2dd82b9058e) (w 0x7614985290b5e 0x114c2c784c90739 0x19cc145829b0a8a 0x82c2d481b30b7a)) (q (w 0x743b685b5056e 0xf5200ec2870ee6 0x95427a41b3821a 0x9f2143c05f0417) (w 0x7213ec6ab0afa 0xc4c18a426984d2 0xade1af86068527 0xbda15cc4a50d39))) (q (q (w 0x1a2c38042c78442 0x45c2b4818a859f 0x45e14c81830822 0x1b0a0c1c34b0c09) (w 0x116c04a81f70302 0x2920c5c1cd041a 0xa1c30242ed835e 0xbdc0a6853a85ef)) (q (w 0x35440886370616 0x2920a6c1830c26 0x8a406a82f78e22 0xbda0a6c14d003a) (w 0x184a189c01d0452 0x5360a681838306 0x89400bc0170149 0x60c1afc0d5062b))))) (q (q (q (q (w 0x134a0a6c14d0ba2 0x60e00284ab01aa 0xa8c16681710fbd 0x60c19e84ab053e) (w 0x16002870303fe 0x120b8c2550041 0x6f40d44005844a 0x16002814c8307)) (q (w 0x1a0d4c3c70fad 0x19ea002c005009a 0x14c2166c295053a 0xa7a1b0c35d06c2) (w 0x97c0a684a70f5a 0x185a026c2a3009a 0x134385439d82ae 0x1e4c2f18284809b))) (q (q (w 0xdbe1b785ac850b 0x7e61ef844b03f1 0x7d40f9802d0335 0x83c0aa419b839a) (w 0x9e41c44155839a 0x1ea213cc52d0c36 0xccc18543d58666 0x112e2f985a48667)) (q (w 0xdac18544d38b26 0xd0e19d834289b3 0x77208dc23d0235 0x8240b3864f011e) (w 0x23e127844f039a 0x1e9c0ee83470865 0x52e1ef814b089e 0x9aa08ac1130229)))) (q (q (q (w 0xb9400e41678506 0x1f1c025859884d7 0x128c1c482bd0b4e 0x3542d387c70b32) (w 0x1f22025c7c70b32 0xb962cb82bd848a 0x105a1a3c0570415 0x134c382443385ca)) (q (w 0x164c269877089d7 0xce415c44fd8a4e 0x10540c784908573 0x105622786e8831f) (w 0x108a033c0670039 0x72211c40d0f12 0xccc02242298452 0x11626c80a50616))) (q (q (w 0x72138c2710039 0x7a400e41e783ce 0x7b60f6801c83d3 0x720f2c1e50039) (w 0x8ac00e406980d2 0x3fe07f801c8457 0x72110c2210039 0x41400e41018202)) (q (w 0x8be0eb822e820b 0x72083c1d7020d 0x139400e427584ea 0x87610e801c889f) (w 0x72139c2730039 0x64400e44918bae 0x1396397801c8323 0x7216cc2d90039)))))) (q (q (q (q (q (w 0xb5400e447188e2 0x986130801c85ab 0xf42280c1d70fd9 0x68400e43d183ae) (w 0xca60eb83288343 0x720ebc1d709bd 0x5f400e4097812e 0x8de11b801c82fb)) (q (w 0x7217bc2f70039 0x734376401d858e 0xdf41bd82cc858f 0xa4414b84dc859b) (w 0xc25e84c700e2 0xd5c14a84e68007 0x8c43c482d08523 0x84387842103aa))) (q (q (w 0x115c187866b0ce6 0x7e20eac4630886 0x87c1ab867b05de 0x10dc01b41f987be) (w 0xa406e83a2806f 0x7fa06ec2f5020a 0x10c003421f8442 0xb4612a8414852f)) (q (w 0x2221abc14d0bc9 0x193a044c33d0956 0x10fc3da443786aa 0x1c7c24744ab83e6) (w 0xb4c24b44c7893e 0x1c2c2e9448f891e 0xc421844df8bce 0x86402683c5025e)))) (q (q (q (w 0x153c2e38599043a 0x196416e421d9022 0x97c11182fd036e 0x87440885750b8e) (w 0x4dc01d421d89be 0xc2c10281ff023e 0x17042ed800707aa 0x5ec0c0821d0ad6)) (q (w 0x5dc146829d0532 0x115c318403b8502 0x44c23084aa826f 0xa0424a845282ef) (w 0x1bc0fb417b82ee 0xc6c06341118222 0xfd43cd40c7883a 0x1fdc180418185e2))) (q (q (w 0xd5439441f7878e 0x59e0b38610843b 0xf3a0e4c1c900f5 0x11243f7425f86f2) (w 0xb761998384853b 0xf562cb88110f91 0xfd622e83bb059d 0xb0a20ec23d0f61)) (q (w 0x68e0d1842102ca 0x304210c333070d 0x1f24322828f0a86 0x1f4c2cc44318b2e) (w 0x10c42d283f30f8e 0x164a218c3f50b46 0x168c21882bd857a 0x6621fac59707ea))))) (q (q (q (q (w 0x1efa0ccc55f0936 0x142a136c30b04da 0xacc29381530e1a 0x10820a9c5a50b26) (w 0x127c2d18153019a 0x169c0cc804b04da 0x6663e3859907ea 0x1672136c15d0d8d)) (q (w 0x13f42a141998332 0x10c61ad880087eb 0x11742118583006d 0xc941624423880e) (w 0xcf40668386864b 0xd94293835d0b32 0x135c2a144958b2e 0xa42255c19906fa))) (q (q (w 0xf9c25584e7026e 0x168c20381d5102e 0xd942cc8527092a 0x167c1ae8363069e) (w 0x16742cb81990b2a 0xd6c2c8413788c6 0xa46140845d0532 0x10c42cc86d50841)) (q (w 0xdf418342998502 0xdd414c830786f6 0x8c414884dd0982 0x167c203830f102e) (w 0x11cc0b284830b2a 0x165c22386d708c6 0x6743f5429188ba 0x10143fc842d0a16)))) (q (q (q (w 0xa3c2cc8673067a 0xb942c982b306f2 0x13bc1a5837e8533 0x13541818305860a) (w 0x164c3c3859f0272 0x165c22385a305ca 0x164c26982990fce 0xa442d183c705ca)) (q (w 0x11cc36b816507ba 0xe4c2368463026e 0x11742cb84470332 0x78c3e441378b3a) (w 0x4e609b85a50b2e 0xf7439d82c107c9 0x5962d1823b08fe 0x11740f1c715090d))) (q (q (w 0x1e240bc80368523 0x20442cc403788ba 0x135427081ad0662 0x57c01b82910462) (w 0x16942cf873b083e 0x1f220afc593080e 0x57c1ee84810952 0x4e42d181650b26)) (q (w 0x16942ce85970476 0xc141f84139826e 0x1c2c2c8415f89aa 0x1b541c3406b80d6) (w 0xcbc198859902cb 0x138439d841f035a 0x164c03584d502be 0x165c20382910502))))))) (q (q (q (q (q (q (w 0xa4414084310b3e 0x57e203845d0906 0x121c2c9828100d5 0x31421d83f10986) (w 0x7f42cc83a9083e 0x57c18183770656 0x1ae203854308ba 0x16641c386b502c9)) (q (w 0x584330832f0696 0x57e1598597080e 0x1fd419781650f91 0x101c2cb815f083e) (w 0xd4401d848682bf 0x1cec18883b50696 0x1ac21180370656 0x165c2ca840702be))) (q (q (w 0x129432e403788ba 0xdc2d187c900d7 0x16740cc83930272 0xde09b85a50b2e) (w 0x4e6203828f0521 0x168c09c88110b25 0xdc1bc859900d6 0x16740cc81370b4a)) (q (w 0x1d9c06684d2806f 0x1ac19e83870156 0x66415983790b32 0xdc2198593082e) (w 0x149c26984b8826f 0x16941c384630176 0x1f242cb806b067a 0x105c21981370a86)))) (q (q (q (w 0xc2a01bc597006e 0xe8400c83010632 0x1cf4164406b85ea 0x130c2cc80b70cc2) (w 0xcbc20483330a16 0x68205bc5a30566 0x14a05dc3ff0652 0x2ec25781530dba)) (q (w 0x168c17a830b0f7e 0x164c03583c7016e 0x167401b85a70096 0x25201bc55f000e) (w 0xda016c6cb005a 0x14e3e3859909b2 0x165c2238437006d 0xe403480dc80d7))) (q (q (w 0x1ac2d3849f09f6 0x166426985a5045e 0x1cdc110406b8f8e 0x149c159806b012b) (w 0x252035c5a50b2e 0x16942cb85270566 0xabc06083f4812b 0x164205bc7c70b32)) (q (w 0x1ae03580b7012a 0x2dc1c1881b05ed 0x134c03586a70b22 0x1f1c2cc80370b2e) (w 0x1ab401b406b8a4e 0xc4a01bc7c70b32 0x149c03580d50e6e 0x1f1c2cc85970566))))) (q (q (q (q (w 0xde02980370b4a 0x14e06681af09f5 0xfe4344818f04c9 0x1f1c2cc406b866a) (w 0x1a6c185405380a6 0x2ac15987670476 0x164c0c387430a86 0x13ac2d2409585ca)) (q (w 0xdc2cd8451012a 0xb9402985270b2e 0xe4422c84c6812b 0x2542d3859d0ec6) (w 0x165c3e480370b36 0x2de15e8596812b 0x169422587070b4d 0x149c2cb84a5093e))) (q (q (w 0x1f2405b809500a6 0x112c35840958b2e 0x14c01b859b0b4a 0xb7205bc0950b46) (w 0x7842ce40bb8936 0x2542d180370b36 0x16941b280b681bb 0x1a1402985270b2e)) (q (w 0x166404a80dd0b4e 0xcec3f840b78f8e 0x2a41ea85a481bb 0x167c2ca80370b36) (w 0x2dc2c9804b08ae 0x14c29380950b46 0x12e1b48686806f 0x5fa029c22d006d)))) (q (q (q (w 0xadc29e40958516 0x8a403e40b786c2 0x51c01b413780d2 0x29401c81368273) (w 0x4060808036826f 0x15320a3c34b0bfd 0xd2c2e241538696 0x58603480a482bf)) (q (w 0xda0b2c0690f1d 0x82c30a41438286 0x6663548036830f 0x171c10682c70bf5) (w 0x14cc13484490476 0xeec30641a184de 0x6be110852e835b 0xb9c0fec32d08c9))) (q (q (w 0x36e21e80db0453 0x1d6a02ac00f00a9 0x1a92116c757016a 0x8c6034875b015a) (w 0x8c4132c0ab00f5 0x1a414b42318442 0xafc11082310c9a 0x19c11082648463)) (q (w 0x17c41b342318462 0x1454059853284cb 0x640c882610f7a 0x2ac03480770066) (w 0x8c415f80430442 0x8b4033801c8033 0x6600c8231057e 0x110c1f482930639)))))) (q (q (q (q (q (w 0x10e252804a8067 0xda025c49f0709 0xf5c1e84077879a 0x8c61b58342845b) (w 0xb1a130c49f0559 0x854098426988aa 0x45610781148263 0xa720fbc2f503ed)) (q (w 0x116c016420f842e 0x7609b801c805b 0x2ba137c2110bf1 0x18407940af8422) (w 0x2a622b80a880c3 0xa12079c21109a1 0x11741674215842a 0x45e22e8116850b))) (q (q (w 0xda001c2e90005 0x6ec01b41b7836e 0x3ee07d80368377 0xda0d8c1b1006d) (w 0xf2401b41c18382 0xa661e580368527 0xda111c223006d 0x6d401b41c38386)) (q (w 0xf601e8036836b 0xda020c041006d 0x89c01b40ff81fe 0x47608e8036844f) (w 0xda07ec0fd006d 0x8ac01b41038206 0x4fe09f80368457 0xda0a2c145006d)))) (q (q (q (w 0x49409040378282 0x47e092811e8243 0x41a084c1250211 0x4941174107824a) (w 0x1cc03a8138824b 0x74c0c280da80e7 0xb9c13381f503e2 0x80203ac4630516)) (q (w 0xad41b840db844e 0x407a41418a96 0x10d425d8071099a 0x77c2f1823d048e) (w 0x66c0fa811903ba 0x734104846103e6 0x92c406400188aa 0x40c17a865280e3))) (q (q (w 0x46624c827681eb 0x7e193801f0745 0x61611280cb002d 0x101c22b829b03c5) (w 0xf601e807e83a7 0x18320efc04100fd 0x8ac07485c7022a 0x176c0f481ed0442)) (q (w 0x3243594115826e 0x45608a861283c7 0x72c14484770a9d 0x184c0d382cb0156) (w 0x18f434a41e98422 0x7a411582f70156 0x12bc0d785c70422 0x15d411d827504e2))))) (q (q (q (q (w 0x45608a81370bb6 0x1f40d7c0390149 0x47c0ca849683d3 0x7c60f4822703f6) (w 0x6142ed82170069 0x7ce05582ec806b 0x7a411381a70069 0x6142ed81f30c26)) (q (w 0x2bc28a403583e2 0xbb434a86930192 0x45401a85c70c26 0xbcc05240358c06) (w 0x1dc02083350602 0x7c601a830b022b 0x9f40f9c7450c15 0x18340898213077e))) (q (q (w 0x1a54201812e83f7 0x162c2ed80f3034a 0x7ec0898213077e 0x145430684850836) (w 0x992079c575007e 0x92c0d282cb0a96 0xb642ed82070c2a 0x171c0c281e90232)) (q (w 0xfc242851501e6 0xd40f884cb0aea 0x2ac0a0826481e7 0x185412581a50596) (w 0x4640c882070bb6 0x47c28a81e9030a 0x45401f84850242 0xd407984cb0aea)))) (q (q (q (w 0x4dc3f285da806b 0x182a079c2130e6e 0x11ea08ac2490e9e 0x73410984670266) (w 0x46407986148233 0x176c09b805f088e 0xaa40c086ae81e7 0x132c079854f0cb2)) (q (w 0x4dc02f855d0c16 0x41401440f38bb6 0x1fcc03481f3003e 0x132c324800705e6) (w 0x183407981130aea 0xb640c8811e803f 0x452079c5c70053 0x17c23c831f0cce))) (q (q (w 0x41626583f90a66 0x45610d877f0c25 0x92408a84990209 0x92438941058a66) (w 0xad43c88560822b 0x41405580ad0a9e 0x86c07981150c2a 0xb42079c5c70a66)) (q (w 0x654152861506ca 0xbe402f8219023e 0x171c07985db026e 0x17ec01a8533003e) (w 0x10fc3cf8496803f 0x118422987b5080a 0x204c2e340f38226 0x416331807d02ca)))))))))) (q (q (q (w 0x17c12484f50b8d 0x1c082822b044e 0xd429985750082 0x4162a785fb003e) (w 0x89c08cc7250b8d 0x64c19180508243 0x1dc0e181450602 0x19f41624051866e)) (q (w 0x4640a0c2170267 0x17ec02f8455015a 0x48401a8533020a 0x14cc00f845500be) (w 0x1d5a082c5fb006a 0x8ac0f4811980d2 0x1a082c01f020a 0x92411581e701fe))) (q (q (w 0x14cc2ba81050476 0x132a01ac01f006a 0x41625082a10306 0x41416f816b0a71) (w 0x15d402080770272 0x7c02984a10382 0x102082c0350bb6 0x1b4c09f4121803e)) (q (w 0x1efc011848f05b6 0x14c003807d00fe 0x48400f85750bb6 0x196a00fc035020a) (w 0x114c011c0530082 0x185c306840703a6 0x7c2ed8613035a 0x6b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,144296839413375069119512239838412535037982),(1,262462330939499567825362665476),(2,123708011634800),(5,3837174991453258162181),(10,990895282853224581),(11,1507488),(12,100609676443681),(13,9408979020801700765858),(14,12282134580),(15,17114595424),(16,69827377856572),(17,869247508935933982),(19,1491011),(20,12281348137),(22,279253966913970183),(25,563017030543646797),(26,1080987062314205239),(27,8560081975006121230376),(29,572025328839942191),(30,101165808361512),(31,10872922257),(32,1122344),(33,1139543211977056444),(34,15839535261),(35,515044718053547153251739172996),(36,163),(37,1148550411231920336),(38,139101174423664),(39,19949305395189564647194628),(40,72845344625600831278874664),(41,12953526312),(42,3099219652964123844614),(48,3726625139647538675717),(49,2398328961401165701149),(51,10537312308),(52,10000310324),(53,77380661434357069687046301),(56,562985691240636436),(57,8560081973906408382504),(58,21104030026473698899040575318445711382),(59,16175145000),(65,36874525164759746403885085),(67,79327204186965461012833467434564999974414723166814212),(68,132506252222623),(69,2535581006038571652189612952322077),(71,4686035980413466746909),(72,4685936895723972141087),(73,140752589529248),(74,38388006918186353922859061),(75,76472859846120726573711412),(80,37480832969660160073408558),(81,87971601793168),(82,132),(84,38388006967747942472499229),(87,508942495712010257),(91,138548934877277),(93,140204712927452),(97,4686036006804967137335),(98,123709823377553),(99,140202833715393),(103,139103321694310),(104,633893309312767021187264168093),(107,463901001410486280),(109,12282282024),(110,123709823754385),(111,4685981960860659916841),(112,292185285143143903719154114592),(113,1080933736537448515),(114,37782658519624205864443945),(115,2398346976348961234961),(120,9445877012551364354213),(121,9408307908581725233193),(122,623994323909329192188529123368),(123,4686035998007666155573),(124,15101001873),(125,95118829854760),(126,125905692565544),(127,90718635196456),(128,125905154768936),(129,125905155432488),(131,774709854475821097),(132,1026915284114505769),(136,35665377961693286171402247),(138,4612068860133600829469),(139,38387232159433359519793199),(140,123155302318132),(141,17614339910880350967769306588158156806),(142,100617059360808),(143,11678310441),(145,12215263399),(146,864792845494951977),(148,18135953568273414127517705),(152,4612194960923569856553),(153,6789226013595078688800),(154,122407539720160235898421252),(155,1581108),(156,8560118009300698333224),(157,572022031244599355),(158,752166016339738727),(160,6789226013595078664224),(161,8560118003803140194344),(162,8560118009300832550952),(163,835681),(164,307041168527758110209454997532),(165,309519165813126859626188832821),(166,16107708528),(167,1144019871287582878),(168,28714386571833191145136151),(169,10603995166),(170,292188910518474554870438731817),(171,17046683745),(172,19607451730382841997807938136958877700),(173,102266259734690),(175,12214607926),(176,1220660),(177,34088551882774),(179,2150183025642303247206571399487492),(184,572025879400980509),(185,4685981958111746252841),(186,31435871780643096209276935),(187,3837386672181824905257),(189,77380660763244848906428457),(190,16912449588),(191,38388006918186353922916405),(192,16175112397),(194,12953510045),(195,76170591209442464239951892),(196,2398355983548215975953),(197,17614360195764928077464281604348329988),(198,9445818463007429484711),(199,9445881516151260446895),(200,12282355764),(201,11208474767),(203,3578961118364050989073),(204,8892199939422297325608),(205,292179541232665052705399750677),(208,9335061413729121255520),(209,34156213156219589822447661),(212,9445818463007228567728),(214,123152886472800),(215,137),(216,106114751782952),(217,292185283408942786960655982628),(218,132503030849576),(219,106114751766568),(220,571992890495377430),(221,132503030833192),(223,6161743979463638966325),(224,132504104607784),(225,132503030603816),(226,743140671451734045),(227,4501537042519411843091),(228,828750296393375797),(229,4169256928723025199145),(232,157908631861047200754963323571792169304070),(233,4685981958661636284447),(234,314474553079809162984198832194),(235,9372031482863831064629),(236,270246767524872212),(239,12349341736),(240,69826572509285),(241,10537304209),(242,846777896022474804),(243,103366442385460),(244,1507476),(245,1153054010859290769),(246,103365100077108),(251,132506520191109),(252,170159960956102633712153737105174216163372),(254,33854018585813373099032620),(257,140204712927422),(261,562980193548083220),(263,292763116192899092),(266,122106193731489567057715232),(270,140752588611617),(271,12752183348),(272,12416639028),(273,106115288719400),(275,12416639016),(276,21103969164386584899639153138088656940),(277,12415565864),(278,105561505751093),(280,123708816728209),(283,10872856628),(284,12819071131),(290,16175079617),(296,14905446626656480772125),(297,4611938249146934599721),(299,572019281996062765),(300,140204712665247),(301,140204712927394),(302,77380661164109754017267869),(303,572022030372134943),(304,9408924968809408069794),(305,15099961385),(307,563017030409134125),(308,3136216739298283003933),(309,103366442131508),(310,35061062630344910472355885),(311,436884902009823263),(313,9408979020801029455924),(314,139100905775156),(316,1153045212550397980),(317,106115221397640),(319,851268844621643832),(322,572019282063188062),(323,562996686356914205),(328,572017632795746366),(329,132506789388328),(331,1572996),(332,15638241320),(335,869299743725289634),(336,140200686117036),(339,17114603713),(341,860288145685758111),(343,17181712544),(344,139104395993248),(348,139104395993293),(349,3726535066004918345748),(358,314468810017930061362114166815),(362,9334777667152326852638),(363,4685765759487552249885),(368,4611978786491785977904),(369,81917307691044),(371,572024230267854903),(372,67),(373,572025878662783005),(374,1310877),(381,17114341559),(382,106115221610668),(383,123705862897680),(387,123315119551120690450546719),(388,292763115857453076),(389,204),(391,37783433390990833404936269),(394,12953510048),(398,59380540940356),(402,292768064398008352),(409,1843409),(415,123709823385745),(419,671105067646361629),(427,16107044928),(431,15101075639),(439,139103053258836),(453,9445818456958303469725),(455,1153045214430625949),(458,35063018201414797586178116),(459,168799330070611756824142206481096799272996),(460,4611978783192244264977),(461,125357211328576),(462,17047486590),(469,4169432591651031146543),(472,876598),(476,4280131070491999150116),(478,1085495067304034440),(487,572022030170808351),(492,21103644531929143198848045331077283846),(493,31434322064983672003805220),(496,17047142519),(497,21104030011616605038728964089338888248),(498,572019282063188030),(501,139104395993245),(502,9445818463007429730480),(503,13429788193594314162220),(509,32644834507256671550906388),(512,571992890360979485),(521,37783433390964441904250925),(522,4612100382582213353492),(524,17047609518),(526,4279937391515746607124),(528,15101296800),(530,88517128732700),(531,2398355985748245848081),(533,2150098845719558045365482201071620),(540,125356540239926),(544,1157564208629153856),(550,1139543212245393596),(551,1139514621251829812),(553,495453140528062505),(567,2066274051777483743252),(568,1144015472703995956),(570,170159961016855766687563384671111456374790),(573,140754468577468),(574,9335137996365679403184),(578,10872922261),(580,563017031214342189),(581,572019281996005438),(582,125354929627166),(584,9999908916),(600,4169401045559898611741),(601,9298172411580820987957),(602,131951999393822),(603,2398355983548215959569),(605,1751958533056086060),(606,1823994134176776196),(607,6161743979463638966322),(608,1842030525603495980),(610,9482765964655509372982),(612,101709120962600),(613,15034056800),(615,15100805277),(621,3318105),(625,262463237633904823839481896966),(626,125906363392052),(628,1843357),(630,3800484173536549052457),(632,2398315442904628437009),(634,32989040254996),(635,4685909879623765975069),(636,16913268860),(639,15301902436),(640,864791194751893557),(657,15301681193),(663,1148519072331563170),(668,1148550409084043426),(688,1148549858657042591),(690,35667111960142564081082390),(695,15302492260),(707,14905446628856175190060),(726,1671252),(731,9372031484511756066981),(732,106113676853276),(743,563009333223759925),(753,14905446628856040955950),(759,1148557008301383839),(762,797206957395509303),(769,123155839623264),(781,123705863176220),(786,123705862881296),(790,140754468741280),(794,1157557610485874752),(799,2398346976349900759069),(800,1139543212245655772),(801,131953610006582),(802,69827377741886),(803,572025878662799391),(804,1327241),(807,572025879938170940),(808,1067421288924741716),(810,69827176415294),(811,106115221414024),(812,106113677393950),(813,6789014361455290810398),(814,140753663434972),(818,1049444273005002792),(819,139104396026052),(820,30240126828564),(822,572025880072536126),(823,572024229194113079),(824,125359358812256),(825,69827377872958),(827,314470321470415540720478142508),(828,572019281995890736),(829,262470492037476332793191841836),(830,12349530175),(831,31435797858561011640344617),(834,140204713050337),(840,4280113056093489889316),(841,88521222914112),(844,572022030372397118),(847,140752589553823),(853,132506520756388),(854,16980386013),(855,1148549859126804639),(857,10738630801),(859,4685765759488022167590),(860,12349145109),(861,101165808459909),(862,4685909879624235917343),(864,4685765759487552258079),(866,3726625139097782788116),(867,4279914871868275204132),(868,851216067862069280),(869,4353710855362368151590),(871,571992890495377446),(877,8855464076159572877366),(880,16107995241),(882,292763115588919313),(887,9445872508952140120269),(888,4353724365611360108575),(889,563017030878896181),(890,11208360079),(891,1139534415615492160),(892,623969538125739141482160586782),(893,7084252354570109820981),(894,563017029335293981),(895,140203907621009),(896,572024230469492830),(897,140202833617079),(900,2080887),(901,12953567415),(902,15101296785),(907,1153060607928934560),(908,572025877857476637),(910,4685941425712683999273),(912,69827377725500),(913,121504558719036),(914,4279937392065435312148),(917,571992890830938160),(918,9445872500153832145056),(921,9297978754048064987190),(922,9371810785588952809630),(923,562996686424023069),(924,1148557009375502561),(927,105565330546729),(930,6913040422),(932,1134992874849968189),(934,702617622667501589),(936,17046732926),(939,15033466976),(942,1134992872366907445),(943,132506520920197),(944,292763116058705949),(946,4685936901221731721257),(947,4685765761687112384543),(948,4685765761686911057951),(949,4685765759487887794205),(951,4169256928722756567057),(952,292766964819157021),(956,3726512549656854413353),(957,139653278580841),(959,4169256927623245013024),(960,38387748699819012279222310),(961,4353900032388327989289),(964,572024230804594735),(965,463904850171043881),(969,4685765759487485222944),(972,139103322218580),(977,9408974489713611079710),(978,4686035980413735206944),(980,13691781184),(981,572022031244574779),(983,1139534415614607388),(990,702640713217089569),(997,3726494533608875991045),(999,1148557009173881022),(1005,140753663434912),(1008,4611978786491785797661),(1009,131954281095232),(1012,34154552751089623146684445),(1017,382841706145816605),(1021,4685765761687112515631),(1023,10671521937),(1025,2398355983548215984145),(1026,572025878461554743),(1028,3578961115065449054239),(1031,4169256928722756542481),(1032,16980385985),(1035,572025879736934462),(1038,4611978786491785805853),(1039,4169459613797343305769),(1040,292764215905869853),(1043,1062977070777794597),(1044,3578961118364319547421),(1046,1085495068646211720),(1049,2398355983549021290525),(1050,4686022496006085025847),(1052,140753663434897),(1054,12349341717),(1055,77380624486822979772481710),(1056,572013781887410217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x416203813d0401 0xd42e382250c1a 0x176c22b8613035a 0x10ba01ac01f0c2e) (w 0x6f419a83fd05a6 0xa7c185807f0832 0x89438586490546 0x15d400f85db006a)) (q (w 0x4f632c80788243 0x4fe02b86c50bf5 0xc409f80910279 0x44c30580ef025a) (w 0x185c1d98077078e 0x171c1068035003e 0x18342ed81370242 0x70425f814482cb))) (q (q (w 0x734106878b00a6 0xefc0bb416b826e 0x185c22b816a8307 0x4842e38035003e) (w 0x5ae0b2860d0bb6 0x8340b581830081 0x176c09b81210b8e 0x16dc083416b8c1a)) (q (w 0xe418586ab020f 0x8c0b28035026e 0x7c30b816b0536 0x5962ed81210b8e) (w 0x14cc0c381a10899 0x59409e80570c06 0x5ac14d8035026e 0x4842e3801f0c2e)))) (q (q (q (w 0xc409e40358bb6 0x182c077813f025a 0x8c1df8113006a 0x834306816b0536) (w 0x7c30b81210b8e 0x1d12011c5db026e 0x182c30680db0216 0xa3c0c48514806b)) (q (w 0x48629984250192 0xaec096c6030a65 0x185a09ec02300ae 0x486011801f0242) (w 0xd34090805f0575 0x1e4055821509b6 0x85c3078035027a 0x7c30b80230c16))) (q (q (w 0x88408c807c806b 0x145201ac0350233 0x1dac2998189007e 0x185c2a7828f0aea) (w 0xa4011821b003e 0x185c3b5854e8053 0x4b40118217003e 0xa4113811900fa)) (q (w 0xfe12481408053 0x46403f80ab084a 0x46604c8023044e 0x184c0d683ad0c19) (w 0x10fc07484cb0d56 0x185c22b820f03b2 0x92402b821b003e 0xa04102810b0046))))) (q (q (q (q (w 0x1832090c0350232 0xecc09ec61307ca 0x1d5c01283a103ee 0x92409081d901d2) (w 0x86c01a801f0c2e 0x15c01180290232 0xefc3064121825a 0xbc41e383bc825b)) (q (w 0x2ac3b08424827f 0x414110812100f2 0x4fc30981a70c1a 0x185c01184570996) (w 0x4640968099003e 0x1092014c0350052 0x14ca01ac0ab1066 0x4fc2654119841e))) (q (q (w 0x6b4096c6130243 0x504090813c8283 0x185c01485c70516 0x4863388023003e) (w 0x1e403f812500d1 0x20413f81e4827b 0x50603480ff0456 0x46602b86030231)) (q (w 0xb140b2c06d0855 0x46403c80ab006a 0x7340dc802d022e 0x844145860f0bda) (w 0x185c01180290b8e 0x21040a04035803e 0xa2c004860d006a 0xa42e382110242)))) (q (q (q (w 0x1d5c00f86170046 0x1a407f81e48013 0xa612484268047 0x2600480390ead) (w 0xd609c81230285 0x4600980110cd1 0x4e14684110cd9 0xc076800b0cd1)) (q (w 0x44c3c582530007 0x1b4037820d039a 0x113c18d818e8017 0x1a61fc847b08f2) (w 0xfb2037c34b0bb1 0x8dc00e40ff80ee 0x10a40da84188233 0x176207fc07701fe))) (q (q (w 0x1ab405d41219022 0x12c19c87a88177 0x48e3af80a48097 0x1c41682f306e5) (w 0x50606680770082 0x15620a1c26302f5 0x18ec31485d30122 0x60e12a826882d7)) (q (w 0x5a60b4816f0271 0xc2a07dc0fb0149 0x4d40c5406980d2 0x4d6141858702ce) (w 0x172203fc22700fd 0x14da0a5c5d10296 0x1040404167819e 0x19e1158067019a)))))) (q (q (q (q (q (w 0x89c03f80ab0265 0xa242a64133842e 0x2ac060816f858a 0x171427a805700f2) (w 0x61e10b80410266 0x4ca0c5c2b90615 0x10c18541338082 0x127c06682ae831f)) (q (w 0x12412d85d28343 0x14bc07d8138835b 0x12400d818e836b 0x14c405b808a8037) (w 0x342045c6070bd6 0x9740db81b10542 0xc2a05bc0530946 0x292035c49900d6))) (q (q (w 0x89c0f480d180ca 0x12424285008363 0x7e1a5801e837b 0xa6414b806501e9) (w 0x3d6020852b0296 0x13d43ae80cd0379 0x14020a5c0bb03de 0x2ec0f7853d019a)) (q (w 0x4cc259807e83cb 0x1fcc02b81e483e3 0x1040f885d30296 0x1fc07a414b8176) (w 0x236020808d019a 0x3d610b81150a55 0x2361258217011a 0x1d3429d817508e9)))) (q (q (q (w 0x173c21d83dd008a 0x45402d834508e6 0x4cc04681cd09ea 0xba4224814b0496) (w 0xc02022c0bb042e 0x1b8400382f50666 0x12402080450766 0xcf40a0838c808b)) (q (w 0x11424f865d0d5a 0x1992022c01f0092 0xccc08583010e8a 0x7a41008007004a) (w 0x124103820d0b82 0x186c267405b8082 0x4ce39b808d8a5a 0x177c05d85e700b6))) (q (q (w 0x20a2022c01f008a 0x6c429882490cfa 0x5ba02dc217044e 0x15c28080ab0172) (w 0x176410b85c509ea 0x144c057854c8283 0x17640de80c90172 0x144a057c5c50c0a)) (q (w 0x15340d580570ffe 0x92431f8761041e 0x3260e68217016a 0x14c20a5c24b0c0d) (w 0x16c2e280c9015e 0x1142ec86050bf6 0x181c0358530815f 0x1764024824b0492))))) (q (q (q (q (w 0x1640ae813480d7 0x14c405a87611052 0x13d43638141001e 0x180402d85c500d6) (w 0x176410b84490bd6 0x1142ff85fb015e 0x2ec0a58186801f 0x3e02285d9001e)) (q (w 0x7a2022c04100fd 0xbbc1ca405b846e 0x2be024811880d7 0x3c024822b00b5) (w 0x14c020827a801f 0x3c153801e80b7 0x127423d830a816b 0x3ec0db80728193))) (q (q (w 0x12400b81e90a5e 0x209c36340738446 0xc2c11d82f107fe 0x16c04540c98192) (w 0x8342fd82990192 0x53405a85ff0b8a 0x3a064c449001e 0xa6403940fb80e6)) (q (w 0xa6407d80c880e7 0x2041a385308193 0x10402980d5016e 0xafc09086070092) (w 0x206064800f016a 0x2d404080730b89 0x16c0074073801e 0x7d414087ce8103)))) (q (q (q (w 0x12f41d4806d080a 0x1ae427a40b782ea 0x9642a680b704a2 0x17ac3e580530082) (w 0x7341c886010756 0x1164007814d0776 0x1cc2fe820d0bfe 0x204298808b016a)) (q (w 0x2d42fd85ff029a 0xbec2e24073801e 0xa9c05a800f00e6 0x1ce0078137001e) (w 0x4e407486b90cd1 0x1040da40818082 0x14c040408b8446 0x3c03981c100ee))) (q (q (w 0x12404580b50b8a 0x3c03980770382 0x46a007c00f026e 0x9bc0bc802d064a) (w 0x1bc405882891012 0x1a624f806880e7 0x47a040c0ad0ec1 0x22e24b8205032a)) (q (w 0x72c314824902cd 0x22c2ef82810262 0x20f403840b58e06 0x14dc06680cf0c52) (w 0x172c2ef81250fe6 0x189c10c80b5054e 0x1a14267875c816b 0x69c0e582c90156))))))) (q (q (q (q (q (q (w 0x2dc05d85e6816f 0x8640d6808b0502 0x1aec05240b7801e 0x22c09280f50193) (w 0x4c43bf82810156 0x1cdc04682190496 0x7c0078219016e 0x2d2046c01f054e)) (q (w 0x8641e2808d01e6 0x14ea046c01f001e 0x2ec31b873709d2 0x7c0078219011a) (w 0x58c0b28154811b 0x4443788289021a 0x2d622d81cd0432 0x72c05582810d5d))) (q (q (w 0x1a140be40b78efe 0x1ccc3f4852a81eb 0x3d423682ed01f7 0x98c05781370b82) (w 0x334046800f003e 0x170407a846d01f6 0x3c13180af026e 0x4f207ac08d003e)) (q (w 0x151c06080070072 0x4dc007804901ea 0x1e046801f015e 0x14da07ac26301e5) (w 0x3ee14487e101e6 0x3ec08dc0f30bbd 0x5f41768135878a 0x4dc00782630d0a)))) (q (q (q (w 0x506003801f011a 0x5f205dc0bb003d 0x50406680bb026a 0x23409b800f04c6) (w 0x154a05dc007003e 0x98c0798749016e 0x98c1e281370236 0x234007868505da)) (q (w 0x1e05d8007003e 0x12dc37c82810405 0xbfc06684250a92 0x1c05580d30182) (w 0xe0404681370176 0x1e007801f04c6 0x3d2046c08d015d 0x2342e88627077e))) (q (q (w 0x1e007801f000e 0x2ac05885610a99 0x2de140808a811b 0x69c10d808d0592) (w 0x171400780070c0a 0x1762046c0070bf6 0x1c2e2808d05f6 0x181c05b8130811b)) (q (w 0x2bc17d85d904b6 0x1c2e286050092 0x17fa046c08d001e 0x1c30283c501e6) (w 0x1e007808d0426 0x84c0e681b309c5 0x2c2b2408d88b6 0x1b4001400b88b6))))) (q (q (q (q (w 0x4443c585650226 0xe0e6845b0426 0x2de29887af071d 0x124a05dc1370b81) (w 0x46e00380f5893e 0xa0400380f5003d 0x174c00285e681eb 0x174a002c0070836)) (q (w 0x1bfc28e41318f46 0x63c0988189026b 0x46c13182c30476 0x3c00f80f5000e) (w 0x1ccc1c5830a8237 0xb2416180ab0032 0x3c1318007093e 0x98c08d82e108da))) (q (q (w 0x46e07a800f003e 0x63c24f81430c51 0x98c08d82c30476 0x7c00380f5001e) (w 0x93c0d085368263 0x1c24f81430262 0x7c131811b0586 0x12a07ac0f5001e)) (q (w 0x1400dc01b0d5a 0x31c13c4005800e 0x31e05780ba8097 0x12e24f804b0615) (w 0x3c1318737000e 0x7c07a80c7000a 0x18a40c1804a8237 0x6c13185df026e)))) (q (q (q (w 0x3c0a1800f000e 0x7c24f80f50236 0x48c29140f5800e 0x7c07a800f000e) (w 0x73c177839681eb 0x3bc3bc867f087e 0x4c609b85dc8237 0x1c0c581230c3d)) (q (w 0x68429e4141803e 0x46c11d8249031e 0x46e0cf82630836 0x6b408d827302f9) (w 0x3c00384470092 0x46e00f814101ea 0x1862002c005003d 0xefc1e186290e72))) (q (q (w 0x1c00780050236 0x62c09a4005803e 0x7c07a800f034a 0x127c0bd411b800e) (w 0x7c1318005000e 0x6c31483bf001e 0x7c003800f0236 0x6e1fb81a8800b)) (q (w 0x145a08dc6ff0a1d 0x46c130801b0dfe 0x7c24f819d0092 0x3d400781a5000e) (w 0x98c12580e4826b 0x19741aa8135000a 0x1c00f849f001e 0x694003811b015e)))))) (q (q (q (q (q (w 0x2be00f80f5001e 0x68415780fb05fd 0x6940028007093e 0x7c13180af01ea) (w 0x1bfc28c40af801e 0x7c00380af077e 0x2be07a800f034a 0x98c06387370095)) (q (w 0x1c0578005001e 0x127c0a14005803e 0x12c12285de8097 0x1c057800f000a) (w 0x6c29c4005803e 0x141df85230bbe 0x67400f849f015e 0x1c007804901ea))) (q (q (w 0x8f412580a0800b 0xee416482c501c2 0x17f42a680ef0162 0x60414082b5061a) (w 0x464045830b0892 0x86c003841b0092 0x142ff8459001e 0x6e00285fb0b8a)) (q (w 0x142ff821b01e5 0x20200dc01b001e 0x7ac05b8513034a 0x1a42a68799067a) (w 0x1400780490bde 0x7e003801b093e 0x144c06683990a61 0x6c24f88390fb6)))) (q (q (q (w 0x86c00f8607000e 0x3a00fc005001e 0x1c00d849f0286 0x17fc002801f0b8a) (w 0xefc2ff401b800a 0x6e002800f0036 0x5ea00fc219026d 0x3c1df801f0942)) (q (w 0x1c002801b0bb2 0x6c2ec82fb0b8a 0x1600285ff000a 0x1e10b820d0b81) (w 0x3e2ab88210a75 0x1bea00dc1030271 0x1943a8401f8496 0xf4c17383b08097))) (q (q (w 0x3f409c406987ae 0x12415581fe8103 0x286067860c8117 0xf2057c28b07c9) (w 0xdf433d403d81a6 0x126024815a816f 0xe7a063c45d0209 0x202067c16901fa)) (q (w 0x1740ac40818532 0x10b202ec1cd00b2 0x22c20c83fd0376 0x1dc11380db023a) (w 0x1aac01c810681b7 0xe3201cc3c7027e 0x10403c40e1895a 0x33e14c80ce81cb))))) (q (q (q (q (w 0xf3c14a809b0465 0x118c22b8243039e 0x3be09086068137 0x18aa079c0050ba9) (w 0x1431d40f5800a 0x3f6002855a81f7 0x185a081c0050bd1 0x112420e4107800a)) (q (w 0x5440cd4119842e 0x115c14581b90cde 0x9b4395411b842e 0x47612382170892) (w 0x1b1c016811b00a9 0xa2c0dc808f00e2 0x92c23182170892 0x18a40508536811f))) (q (q (w 0x73c12081dc8143 0x204430b411b8892 0x18e2090c0fb000a 0xec3c04135800a) (w 0xefc22c8411021e 0x43e09081028077 0x1822090c28b0521 0x1429f4141800a)) (q (w 0x38c16687008287 0xeec40b830f0912 0x118c224841b080e 0x52e02981de81c7) (w 0xba43b5805d041d 0x85c145802d039a 0x11f411d85f480bb 0x20442e041518086)))) (q (q (q (w 0xa405041558ba6 0xf428c867d02fe 0xa610b82e9044e 0x172c047805d0141) (w 0x1438480f50052 0x14c06a81de8053 0xa600480290bbe 0x153423a829b0059)) (q (w 0x954105817100b2 0x8340e682e90e32 0x85c039802880b3 0x1540ee407388b6) (w 0x55a02ac44903b6 0x2542ef4159800a 0x2204ac2e90b96 0x104c260415b8696))) (q (q (w 0xa3c3b383070136 0x85c23182e90892 0xc5c14786450496 0x1bcc224824b08e6) (w 0x194423f409b88c6 0xdc1b780e90d22 0x21c11d80770022 0x181c2988605033a)) (q (w 0x2c435e825f00da 0x1cc0e9880906f2 0x1a402082e90696 0x1a64016811d00ba) (w 0xa2c0dc86cf0216 0x4600287090892 0x8f42d6830d0ced 0x4841a582e900aa)))))))) (q (q (q (q (q (q (q (w 0x6e408e805d039a 0x1c241458699005a 0x2e40de4037800a 0x4401b85530a6e) (w 0x14384800700ba 0x46002815702be 0x55c07b808f0b89 0x4603780050022)) (q (w 0x181201bc4e90a79 0xc2a02ac53107d6 0x3c25280770dde 0x484202803709d2) (w 0x2bc004809900ba 0x4401480050e12 0xde01b8614801f 0xc7202ac0550bf5))) (q (q (w 0x19ec1778349062e 0x18425e81c708d2 0x13d408c80010bc6 0x103c1d3803700aa) (w 0x140409080af00ae 0x1b3c08e806905d2 0xb401481cd022e 0x109400384490516)) (q (w 0x1c2402e8011001e 0xf942e84001800a 0x1dac147852b07d6 0xcbc0d58678801f) (w 0x18b41c3850f098a 0x151c06086ad0e1a 0x174c2e38029001e 0x600880070002)))) (q (q (q (w 0xc04185832101fd 0x3e020833d00ee 0x176c0e985e50c6a 0x1082016c0050052) (w 0xb42a480c10d5a 0x42e085db0bce 0x12c28040018022 0x1fcc0a180cd000a)) (q (w 0x3cc00281030c12 0x60008011020e 0x4541aa84250841 0x17142e387210136) (w 0x1c24047824b0026 0x176a009c029000a 0x4400985d90266 0x1e0038001045a))) (q (q (w 0x50c02b80cd01c9 0x40c08387f300e2 0x4003860901e6 0x16b2000c0050022) (w 0x1042fe8605027e 0xd2c2ff83bb076e 0x4605c82ec800f 0x19c2003c0070001)) (q (w 0xa41dd8013825a 0x4fc185402d8082 0x13a429d85350097 0xeec1db8041005a) (w 0x100400380010052 0x1561b68420805b 0x4c02a82b10a75 0xa41dd8041006e))))) (q (q (q (q (w 0x1c92009c4250002 0x924224860700be 0x1563f985fa806f 0x1814030c0c10561) (w 0xdc02a87f30a9a 0xb400980290776 0x12a003c001000e 0x10e432180138082)) (q (w 0x1e0008007005b 0x4e1cd80130fc5 0x19b2003c001000e 0x1b3c04a828b074a) (w 0x1c00080050e12 0x40098001005a 0x1040258134800f 0x1c315877b0776))) (q (q (w 0x662000c0050002 0x74c36583570216 0x83402982bf0536 0x1e02080050e12) (w 0x54a009c5b90295 0x14c0208657000e 0x512016c001028e 0xeec1ab81c1037e)) (q (w 0x14c15f80050e12 0xa6c02083b3041a 0x6340a24037828e 0xfcc0e084a7107e) (w 0xdc2ac848d096a 0x14c00280410cae 0xb6000802d0766 0xb417586470025)))) (q (q (q (w 0x532016c1590002 0x2044122855900b2 0x1c32b80130a9e 0x1e01480530082) (w 0x91409c81c50bf5 0x7041d980530082 0xafc01483bb06ae 0xeec1ab82450a66)) (q (w 0x1c014805b057e 0x182439b8142800f 0xb4003810f00b6 0x415f8005041a) (w 0x1712009c15f000f 0x16c231852b0dfa 0x175400985c702aa 0x1400082bf000e))) (q (q (w 0x1e1a585308003 0x4e00384f700dd 0xb6185833501b5 0xde000800502a6) (w 0x89c2ff80c70c09 0x4c01b834b0002 0x1f403282968027 0x14ea01bc2270082)) (q (w 0x1d9c0d5823b0086 0x189418582170d82 0x2ac299852d0a7a 0xdc009804100fe) (w 0x1104007404b8002 0x31c2f2400f8bb6 0x12c20085e7001e 0x4c0148227000a)))))) (q (q (q (q (q (w 0x14b2007c001006e 0x7c3b485d90dfa 0x1fc055800f08c6 0x3e00080370082) (w 0x3c212803f0cb5 0x1fc05580370026 0x3e00082270082 0x2009c2930035)) (q (w 0xf428f401b806e 0xb1441480b3020e 0x50c12481ff0502 0x3c08182170036) (w 0x3e0008227000a 0x4e0098081008d 0x4fc0e183410326 0x36427b839b0fc6))) (q (q (w 0x1fc00d8099000e 0x3c11380410402 0x144009401f8002 0x36424681c30682) (w 0x6c002802d0326 0x89c020820100fe 0x33a009c001001e 0x1b84045830b05e2)) (q (w 0x10400f8013096a 0x7e0078001044e 0xeec20080130c25 0x7c01485db0a66) (w 0x13fa009c01b001e 0x1f418082f1004a 0x89c020830b0666 0xa41db80010766)))) (q (q (q (w 0x3c009801b8702 0x4c00d839c8027 0x3c2007c005001e 0x4e417e81ff05a6) (w 0x10403f81c100ee 0x31c2ff4013844e 0x89c009814d0696 0x2400780050002)) (q (w 0x406a80448037 0x6c1ce401f801e 0x20200dc005003e 0x4c37082fd036e) (w 0x411380050082 0x144a000c01b001e 0x864147834b0312 0x1a007c1530002))) (q (q (w 0x78c003c1530802 0x344003400f801e 0x13c42984007801e 0x1ef41a580010a26) (w 0x17f2007c7ff0022 0xaec30386050cce 0x429882eb0962 0x34405280250696)) (q (w 0x1bc003800f00ae 0x8640cf87fa800f 0x1c004400f8002 0x1c002839c800f) (w 0x112400781d0800f 0x4184821905d2 0x6e27480068027 0x49c04f809d005d))))) (q (q (q (q (w 0xa3c3b382c30caa 0x7bc1d8801303b2 0x86422481dd087a 0xce425640138002) (w 0x141c483870616 0x410c80e6803f 0x100404d853c804b 0x1532007c75d001e)) (q (w 0x3c29085590e6e 0x410c80690036 0x3b4171807a801f 0x14ac0c480b50c4a) (w 0x11241748401051e 0x151a014c0010432 0xa422b852100ba 0xa60008069024a))) (q (q (w 0x10c29d83e50a6d 0xb6200828f0616 0x8ec16181290025 0x14143598057005a) (w 0x100414781890c4a 0xa400780010432 0x2009c0070036 0x1ab406e40298dca)) (q (w 0x148401485070616 0x6c003800f0026 0x86439b8608801f 0x4e0a180050002) (w 0x129431c81a70ec1 0x2b4000830b0e2e 0x147c00280fd01a6 0x92400980fb004a)))) (q (q (q (w 0x1400780fd0286 0x187a007c01b000e 0x12b402f82bb03ae 0x193c049853d0c0e) (w 0x1d7400f835506e6 0x3c060801b000a 0x4e0008449000e 0x30400fc125002d)) (q (w 0x960008007001e 0x304014c1af00f1 0x29c37a8204805b 0xcfa017c0a30472) (w 0x4c012802f0d5a 0x1c00780c10036 0x4940e480f28027 0x105407d40258002))) (q (q (w 0xbc19f83550d5a 0x924012802d00ae 0x3c06080130286 0x1c00082190036) (w 0xe043498028801f 0x4e068800f000e 0xf6423582410105 0x4440fa808d00da)) (q (w 0x115c17481cd0536 0x176200dc0010432 0x14b400082190e6e 0x1772012c00f0026) (w 0x17941f7864107f6 0x13042798307050a 0xba42ef803b0976 0x864237811b0702))))))) (q (q (q (q (q (q (w 0x942f386ad0002 0x4c296830b061a 0x3c2f080050bd2 0x94077805f000e) (w 0x4c2968549000e 0x7c0004029801e 0x7e00380290182 0x179c01786f7067d)) (q (w 0xa4060801f004a 0x1e003800f0026 0x17f2007c1470c19 0xe431340138696) (w 0xf14002830b0a46 0x1c00fc001077e 0x171c048854e800f 0x9600081070c1a))) (q (q (w 0x43c5829b02a5 0x114c000402982be 0xf6c363402d880e 0x3cc001811301d6) (w 0x14014863301fa 0xe00082190892 0x6c29b80cb05d9 0x154c31585cb0c46)) (q (w 0x1400380250006 0x9600382450007 0x188c00d84cf0a6d 0x53406a802d0aa6) (w 0x6e0038003004a 0x17342a380e30b95 0x5ac012814d0036 0xc4088001000a)))) (q (q (q (w 0x2c079401b800e 0x6c31980fd0c56 0x410c800502d6 0xe00380031022) (w 0x2e1a582eb0a61 0x2c2fd87370a65 0x2e000821909f2 0x2c0268105001d)) (q (w 0xc0038225030a 0x1a005c0050e12 0x2c1ce401b86be 0xe001801b000a) (w 0xefc0a68245001d 0x1c0008003078a 0x401c830a8007 0x13b4009400b800a))) (q (q (w 0x2c0a380010432 0x13b4305401382be 0x2c00985c70c1a 0x3a005c0010432) (w 0x3e003814d005a 0x2c007815f0b8d 0x14da005c005073a 0x86431485ff0e6e)) (q (w 0xa1c0a1400f8002 0xafc016810f0282 0x1cdc2e24013800e 0x3c009852b02aa) (w 0x2044044814d099e 0x410c800b0702 0x1c00180bf057e 0xc05f801f062a))))) (q (q (q (q (w 0x8a44024001800e 0xe23187930f4a 0x8aa003c7330e45 0x10401a400b8002) (w 0x2c00081010532 0x18243b285fe801f 0xb5417640138696 0x4c0af401b8002)) (q (w 0x1415f800f0e7e 0x4c09b806e8027 0x40f640138002 0x960008274803f) (w 0x79a014c0010991 0x40a4402d8002 0xd6000826a805f 0x4da01bc00109c9))) (q (q (w 0x423840398002 0xfe0008096807b 0x582021c00102f9 0x424840458002) (w 0x12e0008220808f 0x6200ec0010039 0x40c840198002 0x8e0008022809b)) (q (w 0x4c2028c00100cd 0x405d40538002 0x6000821e80ab 0x48c02bc0130011) (w 0x14420863880b3 0x16400780390bca 0x8fc12681fc80b7 0x1761f186450ce6)))) (q (q (q (w 0x16602d80590c4d 0x4c2e381230ba1 0xb5c050405980b2 0x177a02dc1a71082) (w 0x4c14d805b02ee 0x3c02c83c504c6 0x16e02b80431022 0x1ab425b80c50a31)) (q (w 0xa2c42080a10aa6 0x10c00782630026 0x114a02dc05b00ae 0xf1402d85df080e) (w 0x10c408800f00b2 0x2141a9405b80ae 0x17e234837b06b2 0xb2405584cf0e91))) (q (q (w 0x11b402b82630396 0x3c41a81a70516 0x15e02c805b08c6 0xeba02dc0390bbd) (w 0xe42ef8113080e 0x3c02b83c508be 0x4f4052405780b2 0x50c031855b0182)) (q (w 0x3d406b803109d2 0xafc1318057000a 0x240078059034e 0x15c01c81030026) (w 0x68c01d802e8063 0xa3c16b88170396 0xbe20383c5034e 0x3041c386ad01c1)))))) (q (q (q (q (q (w 0x207c197802f0a8e 0xf142e584070276 0x106c00283e101e6 0x15415f85cd00b2) (w 0xc42e3800f04c6 0x4ec017400f8026 0x17341f085cb080e 0x1542ea85c704c6)) (q (w 0x3c01b80a48027 0xbe14a87aa801f 0x17f41e1871d0bfd 0x1f2018c00f0b8a) (w 0xde0058041008e 0x422018c5d90062 0x12c01b802d006a 0x40268049046a))) (q (q (w 0x120c000814f001e 0x144c05e8016805b 0xa0401b821b032e 0xc4016804b0002) (w 0x1f2004c5d90012 0x22016c041008a 0x89c016400982b6 0x8e01180a48063)) (q (w 0x12c026811f0401 0x2601c8008806b 0x210403b81510add 0x3c00488110bba) (w 0x3c30c800f0c3a 0x12c022803c806f 0x172401ec4830077 0xde007861f006e)))) (q (q (q (w 0x2104016c00b0059 0x11600780530083 0x1862023c0cd0191 0xc2022c00f008a) (w 0x34400e4049806a 0xa0400c881d0a6a 0xc200ec00f0002 0x14c004801d04c6)) (q (w 0x3c02285c9006e 0x2c06081de803b 0x8ec396830a8063 0x59c28c877101a6) (w 0x154a01bc189094a 0x129401b833d0d3e 0xa2c00487650c4e 0x63a01bc043005a))) (q (q (w 0xa3c05682c50476 0x241f5803d0a56 0x1140308546808b 0x1742022c009007a) (w 0xdc24180450076 0xcc33d40378086 0x1e24196837b00ba 0xa3c36086730c8a)) (q (w 0x118c22b82670f4a 0xac0274033803a 0x4bc09586b7001a 0x1d40cf810d013a) (w 0x2104402805d0006 0x118c13382e90516 0x741e18069006e 0x8c4185400388ae))))) (q (q (q (q (w 0x1f8400c852b0a1e 0x2414781890066 0xe1c0088006801b 0x24060846d067a) (w 0xd42e8800d0a8e 0x1a401b82e90006 0x1e0c2ef4003805a 0x7422b802d0786)) (q (w 0x1702003c0030072 0xc01c80070092 0x1e10380468007 0x3600482630059) (w 0x402687350045 0x3400140118072 0x3601c852c8007 0x42200ec0390bc1))) (q (q (w 0xfc00a801f02da 0x9400580d1019a 0x3c021800906da 0xe042418012802b) (w 0x22009c0030012 0x28200ac015008e 0x14d429583c1015e 0xc0048381002a)) (q (w 0x18c0094015801e 0x54001800b034e 0x34c3b785188027 0xa3c0018009002e) (w 0x1dbc069850e803f 0x2400f8041002e 0x4c056828f0006 0x2bc2a94013802a)))) (q (q (q (w 0xc2a885470782 0x28200ac00f0026 0x30400b800b1082 0x7e00a80090702) (w 0x10c00f801b0a55 0x203c28c40138026 0xc00486ad018a 0x30400b800b1082)) (q (w 0xa2c00980150086 0x7842e5400b8012 0x3c001800b0b92 0x4e02885368017) (w 0x69c16480ab055d 0xa2c00180c30026 0x106c23684ad0012 0x4e24182bf0006))) (q (q (w 0x24390821d0589 0x11b42568013049e 0x120c15f80030836 0x7e2009c00b0516) (w 0x1034205823f049a 0x17141e081d50042 0x106c1d885c90db6 0xba4009800f0006)) (q (w 0x8a005c0490016 0x6ac3648263040e 0x81c00b80d30a1e 0x8442a3828f0006) (w 0x2b400482630062 0xc4108852b0a8e 0x1c004800b04c6 0x42003c0090016))))))))) (q (q (q (q (w 0x81c24180070062 0x1e005800904c6 0x122c017806b016d 0x101c1c883ab04ae) (w 0x111422b80030782 0x3402f85df0536 0xc402885490bb2 0x7417480091022)) (q (w 0x2e00780530086 0x2e005803d00a9 0x3c30f88110bb9 0x2e003800a801b) (w 0xc005817300a9 0x2e0048007001a 0x2402188110bbd 0x2e01e800b000e))) (q (q (w 0x24014861b0191 0x17742f080a90a5a 0x2c0138003000e 0x14a004c039001e) (w 0x16a006c00f000e 0x341ef80df000e 0xf4001800b0012 0x1e0ad81410007)) (q (w 0xc31087830c55 0xf84079800f005a 0xb400186210786 0x3e428f4009801e) (w 0x12c00082811006 0x17a410d80090032 0x140168003000e 0x72)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h100 h107 h111 h123 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u67 := (R u107 (R u100 (R u99 Z1800 99) 100) 107)
  have u41 := (R u105 Z2064 105)
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1391 u75 75) u89 89) u123 123),Z2799,(R Z4118 u106 106)⟩,⟨(R (R u76 Z617 76) u108 108),Z1553,(R Z3210 u122 122),(R (R u76 Z617 76) u108 108)⟩,⟨Z924,(R (R u100 Z1870 100) u108 108),Z3866,Z924⟩,⟨(R u21 Z1140 21),Z2435,Z4008,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u76 Z1423 76),(R (R Z2881 u64 64) u184 184),Z4147⟩,⟨(R Z748 u143 143),Z1583,Z3299,(R Z748 u143 143)⟩,⟨(R (R Z986 u67 67) u115 115),(R u101 Z1937 101),Z3940,(R (R Z986 u67 67) u115 115)⟩,⟨Z1193,(R (R Z2591 u113 113) u122 122),Z4029,Z1193⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1506,(R (R u57 (R Z2929 u41 41) 57) u185 185),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u76 Z810 76),Z1608,Z3328,(R u76 Z810 76)⟩,⟨Z1038,(R u100 Z2056 100),Z3962,Z1038⟩,⟨Z1226,(R u60 Z2658 60),Z4050,Z1226⟩⟩,⟨⟨Z479,Z1532,(R u57 Z3014 57),Z479⟩,⟨(R u21 (R u1 Z847 1) 21),Z1655,Z3546,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1080 21),Z2345,Z3983,(R u21 Z1080 21)⟩,⟨(R Z1313 u154 154),Z2765,Z4073,(R Z1313 u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1395,Z2813,(R Z4123 u106 106)⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1559,(R (R Z3234 u64 64) u191 191),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,⟨Z932,(R u101 Z1892 101),Z3899,Z932⟩,⟨(R u21 Z1144 21),(R (R Z2484 u108 108) u111 111),Z4014,(R u21 Z1144 21)⟩⟩,⟨⟨Z87,(R u76 Z1432 76),Z2906,(R Z4152 u115 115)⟩,⟨(R (R Z776 u75 75) u111 111),Z1589,Z3306,(R (R Z776 u75 75) u111 111)⟩,⟨Z1001,Z1957,Z3944,Z1001⟩,⟨Z1201,(R (R Z2615 u35 35) u179 179),Z4034,Z1201⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1512,(R u60 (R u57 Z2950 57) 60),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R u76 Z814 76),(R (R Z1631 u64 64) u160 160),Z3428,(R u76 Z814 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2142 u41 41) u170 170),Z3966,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1231,Z2686,Z4057,Z1231⟩⟩,⟨⟨(R u76 Z499 76),Z1539,(R u57 Z3117 57),(R u76 Z499 76)⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),Z3668,Z883⟩,⟨(R u85 Z1106 85),Z2369,Z3987,(R u85 Z1106 85)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2770,Z4078,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z1401 60),Z2824,Z4136⟩,⟨Z704,Z1565,(R (R Z3259 u123 123) u125 125),Z704⟩,⟨Z944,(R u37 Z1908 37),Z3904,Z944⟩,⟨(R u85 Z1166 85),(R u57 Z2490 57),Z4018,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z2911,Z4159⟩,⟨Z787,Z1596,Z3317,Z787⟩,⟨Z1020,Z2031,(R Z3950 u106 106),Z1020⟩,⟨Z1213,(R (R Z2620 u35 35) u179 179),Z4041,Z1213⟩⟩,⟨⟨Z402,Z1517,(R u57 Z2954 57),Z402⟩,⟨Z819,Z1640,Z3495,Z819⟩,⟨(R u85 Z1064 85),(R u37 Z2290 37),Z3973,(R u85 Z1064 85)⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2710 21) 37),Z4061,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z1543,(R (R Z3180 u64 64) u190 190),(R (R Z534 u12 12) u43 43)⟩,⟨Z901,(R u100 Z1750 100),Z3756,Z901⟩,⟨(R u85 Z1111 85),(R (R Z2377 u106 106) u109 109),(R Z3996 u106 106),(R u85 Z1111 85)⟩,⟨(R Z1362 u155 155),Z2778,(R Z4089 u115 115),(R Z1362 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z1409 60),(R (R Z2858 u103 103) u115 115),(R Z4141 u115 115)⟩,⟨Z724,Z1571,Z3292,Z724⟩,⟨Z956,(R u101 Z1932 101),(R Z3911 u115 115),Z956⟩,⟨(R u85 Z1170 85),(R Z2565 u178 178),Z4025,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u85 Z1487 85),(R u57 Z2922 57),Z4164⟩,⟨(R u76 Z804 76),Z1600,Z3322,(R u76 Z804 76)⟩,⟨Z1028,Z2051,Z3956,Z1028⟩,⟨Z1220,Z2651,Z4045,Z1220⟩⟩,⟨⟨Z465,Z1525,(R u60 (R u57 Z3001 57) 60),Z465⟩,⟨Z827,Z1650,Z3521,Z827⟩,⟨(R u85 Z1073 85),Z2336,Z3979,(R u85 Z1073 85)⟩,⟨(R Z1309 u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4068 u106 106),(R Z1309 u154 154)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1548,(R (R Z3205 u122 122) u125 125),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z920,(R (R Z1763 u97 97) u106 106),Z3820,Z920⟩,⟨(R u21 Z1130 21),Z2392,(R Z4003 u115 115),(R u21 Z1130 21)⟩,⟨(R Z1366 u155 155),Z2793,Z4101,(R Z1366 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1392 u75 75) u123 123),Z2803,(R Z4119 u106 106)⟩,⟨Z621,Z1554,Z3211,Z621⟩,⟨Z925,(R u37 Z1873 37),Z3868,Z925⟩,⟨(R u21 Z1141 21),Z2477,Z4009,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1425,(R (R Z2884 u64 64) u184 184),(R Z4148 u115 115)⟩,⟨(R (R Z772 u75 75) u111 111),Z1584,Z3300,(R (R Z772 u75 75) u111 111)⟩,⟨(R (R Z988 u67 67) u115 115),(R u101 Z1938 101),Z3941,(R (R Z988 u67 67) u115 115)⟩,⟨Z1197,(R (R Z2592 u113 113) u122 122),Z4030,Z1197⟩⟩,⟨⟨Z288,Z1507,(R u60 (R u57 Z2947 57) 60),Z288⟩,⟨Z811,(R (R Z1628 u64 64) u160 160),Z3412,Z811⟩,⟨Z1039,Z2057,Z3963,Z1039⟩,⟨Z1227,(R u60 Z2662 60),Z4051,Z1227⟩⟩,⟨⟨(R Z481 u12 12),Z1533,(R u57 Z3106 57),(R Z481 u12 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1656,Z3547,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1083 21),Z2346,Z3984,(R u21 Z1083 21)⟩,⟨(R Z1314 u154 154),Z2766,Z4074,(R Z1314 u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1396,Z2814,Z4133⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1560,(R (R Z3236 u64 64) u191 191),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z936,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3900,Z936⟩,⟨(R Z1154 u151 151),(R Z2485 u111 111),Z4015,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z90 1),(R u76 Z1434 76),Z2907,(R Z4153 u115 115)⟩,⟨Z777,Z1591,Z3310,Z777⟩,⟨(R Z1011 u148 148),(R u37 Z1960 37),Z3945,(R Z1011 u148 148)⟩,⟨Z1202,(R Z2616 u179 179),Z4035,Z1202⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1513,(R u57 Z2951 57),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R u76 Z815 76),(R (R Z1632 u64 64) u160 160),Z3445,(R u76 Z815 76)⟩,⟨(R u85 Z1060 85),(R u60 (R u44 Z2235 44) 60),Z3967,(R u85 Z1060 85)⟩,⟨Z1232,(R u100 Z2689 100),(R Z4058 u115 115),Z1232⟩⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z1540,(R u57 Z3118 57),(R (R Z510 u73 73) u106 106)⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z3670,Z894⟩,⟨(R u85 Z1107 85),Z2370,Z3988,(R u85 Z1107 85)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2771,(R Z4081 u106 106),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 Z1403 60),Z2829,Z4137⟩,⟨Z705,Z1566,(R (R (R Z3260 u111 111) u123 123) u125 125),Z705⟩,⟨Z945,(R u37 Z1910 37),(R Z3907 u106 106),Z945⟩,⟨(R u85 Z1167 85),Z2541,Z4019,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1470 u157 157),(R u57 Z2915 57),Z4160⟩,⟨Z791,Z1597,Z3318,Z791⟩,⟨Z1021,(R u100 Z2048 100),Z3952,Z1021⟩,⟨Z1214,Z2647,Z4042,Z1214⟩⟩,⟨⟨Z404,Z1518,(R u57 Z2955 57),Z404⟩,⟨(R u76 Z821 76),Z1642,Z3500,(R u76 Z821 76)⟩,⟨(R u85 Z1065 85),(R (R Z2299 u41 41) u173 173),(R Z3974 u115 115),(R u85 Z1065 85)⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2716 21) 37),Z4063,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z602 76),Z1544,(R (R Z3181 u64 64) u190 190),(R u76 Z602 76)⟩,⟨Z903,(R u100 Z1751 100),Z3810,Z903⟩,⟨(R u85 Z1112 85),(R (R Z2380 u106 106) u109 109),Z3999,(R u85 Z1112 85)⟩,⟨(R Z1363 u155 155),Z2790,Z4092,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z1412 60),Z2859,Z4143⟩,⟨Z728,Z1572,Z3293,Z728⟩,⟨Z959,(R u101 Z1933 101),Z3913,Z959⟩,⟨(R u85 Z1171 85),(R (R Z2588 u113 113) u122 122),Z4026,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1500,(R u57 Z2923 57),Z4167⟩,⟨Z807,Z1601,Z3323,Z807⟩,⟨Z1033,Z2052,Z3957,Z1033⟩,⟨Z1221,(R u60 Z2652 60),Z4046,Z1221⟩⟩,⟨⟨Z469,Z1527,(R u60 (R u57 Z3003 57) 60),Z469⟩,⟨Z830,Z1652,Z3522,Z830⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2339,Z3980,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1310 u154 154),(R u101 (R u85 Z2742 85) 101),Z4070,(R Z1310 u154 154)⟩⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1549,(R (R Z3206 u122 122) u125 125),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,⟨Z921,(R u100 (R u99 Z1848 99) 100),Z3823,Z921⟩,⟨(R u21 Z1131 21),Z2398,(R Z4004 u115 115),(R u21 Z1131 21)⟩,⟨Z1372,Z2794,(R Z4115 u106 106),Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1393 u75 75) u89 89) u123 123),Z2806,(R Z4120 u106 106)⟩,⟨Z622,Z1557,(R (R Z3232 u64 64) u191 191),Z622⟩,⟨Z929,(R u37 Z1875 37),Z3896,Z929⟩,⟨(R u21 Z1142 21),(R (R Z2482 u108 108) u111 111),Z4010,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u76 Z1426 76),(R (R Z2885 u64 64) u184 184),(R Z4149 u115 115)⟩,⟨(R (R Z773 u75 75) u111 111),Z1586,Z3304,(R (R Z773 u75 75) u111 111)⟩,⟨Z989,(R u101 Z1939 101),Z3942,Z989⟩,⟨Z1199,Z2601,Z4032,Z1199⟩⟩,⟨⟨Z291,Z1510,(R u60 (R u57 Z2948 57) 60),Z291⟩,⟨Z812,(R (R Z1629 u64 64) u160 160),Z3424,Z812⟩,⟨Z1040,(R u44 Z2130 44),Z3964,Z1040⟩,⟨Z1229,(R u60 Z2665 60),(R Z4054 u106 106),Z1229⟩⟩,⟨⟨(R u76 Z496 76),Z1536,(R u57 Z3111 57),(R u76 Z496 76)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1657,Z3602,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1085 21),Z2348,Z3985,(R u21 Z1085 21)⟩,⟨(R Z1335 u89 89),Z2767,Z4075,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z1398 60),Z2815,(R Z4134 u115 115)⟩,⟨Z671,Z1562,(R Z3237 u191 191),Z671⟩,⟨Z941,Z1905,Z3901,Z941⟩,⟨(R u85 Z1156 85),(R (R Z2486 u108 108) u111 111),Z4016,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u76 Z1437 76),Z2908,Z4155⟩,⟨Z780,Z1592,(R Z3312 u124 124),Z780⟩,⟨(R Z1013 u148 148),(R u37 Z1972 37),Z3946,(R Z1013 u148 148)⟩,⟨Z1203,(R (R Z2618 u35 35) u179 179),Z4036,Z1203⟩⟩,⟨⟨Z400,Z1515,(R u57 Z2952 57),Z400⟩,⟨(R u76 Z816 76),Z1634,Z3488,(R u76 Z816 76)⟩,⟨(R u85 Z1061 85),(R u44 (R (R (R Z2245 u12 12) u36 36) u43 43) 44),(R Z3970 u106 106),(R u85 Z1061 85)⟩,⟨(R u57 Z1239 57),(R u100 Z2692 100),Z4059,(R u57 Z1239 57)⟩⟩,⟨⟨Z524,Z1541,Z3158,Z524⟩,⟨Z897,Z1712,Z3730,Z897⟩,⟨(R u85 Z1108 85),Z2371,Z3991,(R u85 Z1108 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2776,Z4085,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1405,Z2841,Z4139⟩,⟨Z719,Z1569,(R (R Z3262 u111 111) u123 123),Z719⟩,⟨Z946,(R u37 Z1911 37),Z3909,Z946⟩,⟨(R u85 Z1168 85),(R Z2562 u178 178),Z4020,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1475 85),(R u57 Z2918 57),Z4161⟩,⟨Z793,Z1598,Z3319,Z793⟩,⟨Z1022,(R u100 Z2049 100),Z3953,Z1022⟩,⟨Z1215,Z2648,(R Z4043 u115 115),Z1215⟩⟩,⟨⟨(R u1 Z408 1),Z1519,(R u57 Z2956 57),(R u1 Z408 1)⟩,⟨(R u76 Z822 76),Z1646,Z3517,(R u76 Z822 76)⟩,⟨(R u85 Z1068 85),Z2329,Z3976,(R u85 Z1068 85)⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2719 21) 37),Z4064,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z603 76),Z1545,(R (R Z3182 u64 64) u190 190),(R u76 Z603 76)⟩,⟨Z906,(R u100 Z1754 100),Z3816,Z906⟩,⟨Z1128,Z2385,Z4000,Z1128⟩,⟨(R Z1364 u155 155),Z2791,Z4095,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1421,Z2863,Z4144⟩,⟨Z731,Z1573,Z3294,Z731⟩,⟨Z967,(R u101 Z1934 101),Z3916,Z967⟩,⟨Z1182,(R (R Z2589 u113 113) u122 122),(R Z4027 u115 115),Z1182⟩⟩,⟨⟨(R u76 Z184 76),Z1501,(R u57 Z2925 57),(R u76 Z184 76)⟩,⟨(R u76 Z808 76),Z1603,Z3325,(R u76 Z808 76)⟩,⟨Z1034,(R u100 Z2054 100),Z3959,Z1034⟩,⟨Z1223,Z2654,Z4048,Z1223⟩⟩,⟨⟨Z476,Z1529,(R u57 Z3010 57),Z476⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,Z3524,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),Z2341,Z3981,(R u21 Z1077 21)⟩,⟨(R Z1311 u154 154),Z2753,Z4071,(R Z1311 u154 154)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1550,(R (R Z3207 u122 122) u125 125),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨Z922,(R u100 (R u99 Z1851 99) 100),Z3825,Z922⟩,⟨(R u21 Z1132 21),Z2402,Z4006,(R u21 Z1132 21)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2795,(R Z4116 u106 106),(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1394,Z2811,(R Z4122 u106 106)⟩,⟨(R Z643 u5 5),Z1558,(R (R Z3233 u64 64) u191 191),(R Z643 u5 5)⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),Z3897,Z930⟩,⟨(R u21 Z1143 21),(R (R Z2483 u108 108) u111 111),Z4013,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1428 76),Z2903,(R Z4150 u115 115)⟩,⟨(R (R Z775 u75 75) u111 111),Z1588,Z3305,(R (R Z775 u75 75) u111 111)⟩,⟨Z990,(R u101 Z1941 101),Z3943,Z990⟩,⟨Z1200,Z2607,Z4033,Z1200⟩⟩,⟨⟨(R Z298 u69 69),Z1511,(R u60 (R u57 Z2949 57) 60),(R Z298 u69 69)⟩,⟨Z813,(R (R Z1630 u64 64) u160 160),Z3427,Z813⟩,⟨Z1041,Z2135,Z3965,Z1041⟩,⟨Z1230,(R u100 Z2685 100),Z4056,Z1230⟩⟩,⟨⟨(R u76 Z497 76),Z1537,(R u57 Z3112 57),(R u76 Z497 76)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1658,Z3663,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1103 85),Z2349,Z3986,(R u85 Z1103 85)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2768,Z4077,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1399,Z2823,Z4135⟩,⟨Z684,Z1563,(R (R (R Z3258 u111 111) u123 123) u125 125),Z684⟩,⟨Z943,(R u37 Z1907 37),Z3902,Z943⟩,⟨(R u85 Z1157 85),(R Z2487 u108 108),Z4017,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z113 u35 35) u131 131),(R Z1442 u124 124),Z2909,Z4158⟩,⟨Z785,Z1595,(R Z3316 u124 124),Z785⟩,⟨(R Z1014 u148 148),Z2011,Z3947,(R Z1014 u148 148)⟩,⟨Z1205,(R (R Z2619 u35 35) u179 179),(R Z4039 u106 106),Z1205⟩⟩,⟨⟨Z401,Z1516,(R u57 Z2953 57),Z401⟩,⟨Z818,Z1637,Z3491,Z818⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3972,(R u85 Z1062 85)⟩,⟨(R u57 Z1242 57),Z2700,Z4060,(R u57 Z1242 57)⟩⟩,⟨⟨Z529,Z1542,(R (R Z3179 u64 64) u190 190),Z529⟩,⟨Z898,Z1729,Z3752,Z898⟩,⟨(R u85 Z1109 85),Z2375,(R Z3995 u106 106),(R u85 Z1109 85)⟩,⟨Z1341,Z2777,Z4087,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z1407 60),(R (R Z2855 u103 103) u115 115),Z4140⟩,⟨Z723,Z1570,(R (R (R Z3263 u111 111) u123 123) u125 125),Z723⟩,⟨Z954,(R u37 Z1913 37),Z3910,Z954⟩,⟨(R u85 Z1169 85),(R Z2563 u178 178),(R Z4023 u106 106),(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1481 85),(R u57 Z2919 57),Z4163⟩,⟨Z797,Z1599,Z3321,Z797⟩,⟨Z1024,(R u100 Z2050 100),(R Z3954 u115 115),Z1024⟩,⟨Z1219,(R u60 Z2649 60),Z4044,Z1219⟩⟩,⟨⟨Z459,Z1520,(R u60 (R u57 Z3000 57) 60),Z459⟩,⟨Z823,Z1649,Z3519,Z823⟩,⟨(R u85 Z1069 85),Z2335,Z3977,(R u85 Z1069 85)⟩,⟨Z1288,(R u37 (R u21 Z2720 21) 37),Z4065,Z1288⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z1546,(R (R Z3184 u64 64) u190 190),(R u76 (R Z612 u75 75) 76)⟩,⟨Z908,Z1757,Z3817,Z908⟩,⟨Z1129,Z2390,Z4002,Z1129⟩,⟨(R Z1365 u155 155),Z2792,Z4099,(R Z1365 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1422,(R (R Z2880 u64 64) u184 184),Z4146⟩,⟨Z733,Z1580,Z3298,Z733⟩,⟨(R (R Z985 u67 67) u115 115),(R u101 Z1936 101),Z3917,(R (R Z985 u67 67) u115 115)⟩,⟨Z1187,(R Z2590 u113 113),Z4028,Z1187⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1504,(R u57 Z2927 57),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u76 Z809 76),Z1606,Z3326,(R u76 Z809 76)⟩,⟨Z1036,(R u100 Z2055 100),Z3960,Z1036⟩,⟨Z1225,(R u60 Z2656 60),Z4049,Z1225⟩⟩,⟨⟨Z478,Z1530,(R u57 Z3012 57),Z478⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,Z3525,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),Z2342,Z3982,(R u21 Z1078 21)⟩,⟨(R Z1312 u154 154),Z2764,(R Z4072 u115 115),(R Z1312 u154 154)⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1552,(R (R Z3209 u122 122) u125 125),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,⟨Z923,(R u100 (R u99 Z1854 99) 100),Z3854,Z923⟩,⟨(R u21 Z1133 21),(R Z2404 u43 43),Z4007,(R u21 Z1133 21)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u123 123),Z2796,(R (R Z4117 u106 106) u115 115),(R (R (R Z1390 u75 75) u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
