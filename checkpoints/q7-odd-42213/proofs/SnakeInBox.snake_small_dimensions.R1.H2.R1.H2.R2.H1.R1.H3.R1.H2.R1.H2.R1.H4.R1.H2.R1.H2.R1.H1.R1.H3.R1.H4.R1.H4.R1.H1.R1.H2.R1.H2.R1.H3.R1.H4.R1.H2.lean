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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86871887822876) (lf 155653) (lf 155653)) (lf 128104447402149) (lf 106115691323553) (lf 132506789388457)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 1925325) (lf 141303419314353)) (node (node (lf 12349243528) (lf 16912449603) (lf 12349243528) (lf 12349243528)) (lf 4353710855362368127014) (lf 1744981) (lf 2072701)) (node (lf 1335331) (lf 139101174472891) (lf 1695903) (lf 3293463))) (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 368675) (lf 581699) (lf 62129722662957)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 13758931085) (lf 811059)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 3825655849) (lf 6241869907) (lf 139104127525053)) (node (lf 55528894275589) (lf 9298023808194401632412) (lf 59930162520101) (lf 3244337))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 15369543813) (lf 8855504637150434525356)) (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 16040714383) (lf 958549)) (node (node (lf 279240771163602958) (lf 16912449643) (lf 279240771163602958) (lf 279240771163602958)) (lf 1531963) (lf 68725718556701) (lf 17249067199)) (node (lf 1368103) (lf 69823216672815) (lf 61029942616103) (lf 3211601))) (node (node (node (lf 1188959098322862084) (lf 15033172003) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228259887) (lf 14027382981) (lf 140203907735759)) (node (node (lf 14295408773) (lf 138551351017536) (lf 14295408773) (lf 14295408773)) (lf 4279914871868140961828) (lf 123709085556881) (lf 974951)) (node (lf 88521357631633) (lf 68723570860085) (lf 139103053717661) (lf 1157564758318907584)) (node (lf 100617059360903) (lf 140200551833759) (lf 7047274597) (lf 9663963152)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (lf 128105521160359) (lf 141300197728417) (lf 1925227)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 10404369013426366930962) (lf 123159530176596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015777091751) (lf 121510330671253) (lf 68726792364093)) (node (lf 811043) (lf 106115557138605) (lf 6510321745) (lf 3227941))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1630403) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 8707854109071898083468) (lf 2007251)) (node (node (lf 121506572230805) (lf 15301697636) (lf 121506572230805) (lf 121506572230805)) (lf 4362543145) (lf 2056411) (lf 9445872513899808129212)) (node (lf 125905692598437) (lf 35738356244511) (lf 4280113054993776934948) (lf 3293509))) (node (node (node (lf 2617434119) (lf 12080021539) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 1630279) (lf 69826572574823)) (node (node (lf 10182836931262867980292) (lf 131953610063926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959873587) (lf 53331750395921) (lf 8389566517)) (node (node (lf 855771900802187406) (lf 138554572243056) (lf 855771900802187406) (lf 855771900802187406)) (lf 12685107379) (lf 123709890977949) (lf 141304359002337)) (node (lf 56628540153895) (lf 106115691405495) (lf 4353927054535982596134) (lf 3178861))) (node (node (node (lf 1122439) (lf 15435874339) (lf 1122439) (lf 1122439)) (lf 3154436111) (lf 15637995657) (lf 8855513644349823500462)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 4279914871868140847124) (lf 16174948497) (lf 7986798647)) (node (lf 15100813471) (lf 68723839311925) (lf 9298167940976811278492) (lf 3227907)) (node (lf 8486322024707362447522) (lf 1581121) (lf 7047274537) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 7121298999747529801888) (lf 1007723)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 7315529805) (lf 958563)) (node (node (lf 102814874558611) (lf 15772319828) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 1098999269653364884) (lf 563017030879117372)) (node (lf 1859747) (lf 139101174472877) (lf 17248821409) (lf 3162411))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 55531042086981) (lf 132507057823949)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 7449731143) (lf 2056371)) (node (node (lf 8117288054694580748428) (lf 139653278580836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288719529) (lf 53332555816989) (lf 69827243663423)) (node (lf 99517413499013) (lf 69823350956087) (lf 134705543946405) (lf 3293511))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 15503843527) (lf 69826572574767)) (node (node (lf 14295408787) (lf 13087801408) (lf 14295408787) (lf 14295408787)) (lf 12148170899) (lf 16174948559) (lf 16980549861)) (node (lf 35736342749201) (lf 12550824091) (lf 123709890928845) (lf 141304358772929)) (node (lf 88858040197222780681601030) (lf 106115691372703) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 11342520453) (lf 1335403) (lf 11342520453) (lf 11342520453)) (lf 4058562945784431820814) (lf 127556637982856) (lf 62129856946257)) (node (node (lf 1252017190627065862) (lf 15435874371) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 6936804533563976614036) (lf 6107603027) (lf 8389615675)) (node (lf 106113677893777) (lf 33538661785629) (lf 2089185) (lf 3318163)) (node (lf 1384489) (lf 292768064666533920) (lf 7584161833) (lf 116557896908816)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 9445602264933327044768) (lf 2056427)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 14832771277) (lf 974899)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 1728711) (lf 141304224653501)) (node (lf 29139809902597) (lf 139100905971869) (lf 6913040483) (lf 3309867))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 15369609413) (lf 132507057627309)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 1695943) (lf 1126034062429536434)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953526453) (lf 53332555767837) (lf 69827176546366)) (node (lf 8412526040113757855906) (lf 34638576148511) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 15503777927) (lf 110621361578709332567638062)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (lf 6863008549520194945170) (lf 15101206733) (lf 16443547829)) (node (lf 53328528777233) (lf 35738222026805) (lf 123709890863261) (lf 141303419248833)) (node (lf 127005338443943) (lf 105015911309471) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 11342585993) (lf 16912449571) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 12175328519692063703106) (lf 508966138500743216)) (node (node (lf 12416458889) (lf 1597547) (lf 12416458889) (lf 12416458889)) (lf 9002857884217955877012) (lf 14698586323) (lf 16980599003)) (node (lf 15100813457) (lf 95509714830349899919622172) (lf 17114603679) (lf 3211529)) (node (lf 3837174991453258285064) (lf 106115691421873) (lf 16175145191) (lf 15771762704))))) (node (node (node (node (node (lf 286725) (lf 10469269532) (lf 286725) (lf 286725)) (lf 101716705222823) (lf 141300197744801) (lf 15638241449)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 1695939) (lf 9445818464107210014928)) (node (node (lf 12349341832) (lf 16913031292) (lf 12349341832) (lf 12349341832)) (lf 4353710855362368126998) (lf 51132995510293) (lf 68727732019293)) (node (lf 303139) (lf 103916399665309) (lf 2089119) (lf 3326231))) (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 483373) (lf 680003) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 15906611405) (lf 4501537042519412064306)) (node (node (lf 33537319477269) (lf 138553498501216) (lf 33537319477269) (lf 33537319477269)) (lf 35737953542185) (lf 1810651) (lf 9445872513900345131228)) (node (lf 88255274378863047984037892) (lf 9298010295745849426076) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 139648580960286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 125908377247941) (lf 9298240007368015970476)) (node (node (lf 29139004465157) (lf 126456051843126) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 1712209) (lf 958517)) (node (node (lf 10805829775) (lf 16913358972) (lf 10805829775) (lf 10805829775)) (lf 4228358203) (lf 68725718491165) (lf 17114718399)) (node (lf 30239724216359) (lf 69823216672799) (lf 61029808365639) (lf 3277139))) (node (node (node (lf 9731907719) (lf 15033720928) (lf 9731907719) (lf 9731907719)) (lf 3288719375) (lf 15637995717) (lf 140203907735727)) (node (node (lf 14295670933) (lf 139650862661696) (lf 14295670933) (lf 14295670933)) (lf 4279914871868140961812) (lf 132505178579089) (lf 974903)) (node (lf 106113677910173) (lf 68723570860061) (lf 139103053652125) (lf 1157563658807279808)) (node (lf 127005875364007) (lf 7084410014100092207262) (lf 57731273498665) (lf 10939924496)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (lf 97318121808009) (lf 141300197695665) (lf 893035)) (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 1925339) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530086) (lf 134704470204565) (lf 563017031416119388)) (node (lf 1351843) (lf 106115557138589) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1728707) (lf 110016824881924623630434348)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 1695823) (lf 2007219)) (node (node (lf 103914386186381) (lf 15772450916) (lf 103914386186381) (lf 103914386186381)) (lf 106115288719541) (lf 1794203) (lf 9335178535360133824700)) (node (lf 99517145063557) (lf 69823350956091) (lf 4280131069392286416932) (lf 3342661))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 56630151012359) (lf 62129856897103)) (node (node (lf 10182981046450943836164) (lf 138550679928886) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3691405331) (lf 62128917192721) (lf 7852564565)) (node (node (lf 1318945) (lf 139654083887216) (lf 1318945) (lf 1318945)) (lf 12685107355) (lf 139103053766869) (lf 141304359002305)) (node (lf 56627600613383) (lf 106115691405471) (lf 4353900032388126785574) (lf 3195245))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 15637979273) (lf 9372026984762365821102)) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973740197) (lf 132506252353681) (lf 2056315)) (node (lf 10805813393) (lf 35738221912093) (lf 9298167940976408625308) (lf 3252619)) (node (lf 8486285992611741450374) (lf 35738356260913) (lf 7584161893) (lf 105562780467216)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 9445602264933595545776) (lf 1941739)) (node (node (lf 927837190414786694) (lf 11275165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446953) (lf 7315497029) (lf 958515)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (lf 104465887019174) (lf 1098995421161226388) (lf 563013732344234044)) (node (lf 1351717) (lf 139101174472861) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 55531042021381) (lf 132507057823917)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 14027448519) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 15435915366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526455) (lf 68725718605909) (lf 69827176611950)) (node (lf 125906229502117) (lf 35738356146207) (lf 9003074085041039229124) (lf 3342663))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 13893165191) (lf 69826438291535)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 14027448465) (lf 16980549845)) (node (lf 53328528793617) (lf 16845856923) (lf 139103322218709) (lf 141304224686305)) (node (lf 88859811084653856798556166) (lf 140200686117047) (lf 1071984270166999238) (lf 3285391))) (node (node (node (lf 1122437) (lf 1925283) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 127557309087880) (lf 62129722499121)) (node (node (lf 10805747849) (lf 15436636262) (lf 10805747849) (lf 10805747849)) (lf 9002857885867424759972) (lf 5704933395) (lf 8523833435)) (node (lf 123705863938193) (lf 68723570810925) (lf 1843359) (lf 3326211)) (node (lf 26940786663461) (lf 292768064666468384) (lf 132506789404901) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 10469859356) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 9445602263833815416992) (lf 1941613)) (node (node (lf 114909770817679) (lf 139649252048936) (lf 114909770817679) (lf 114909770817679)) (lf 91882494649641645491191824) (lf 15906513101) (lf 1007715)) (node (node (lf 981886983952629915) (lf 126458870415456) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825655861) (lf 1720518) (lf 141304224522429)) (node (lf 55528894308389) (lf 139100905906333) (lf 15504023779) (lf 3326251))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 13758931077) (lf 139104127590605)) (node (node (lf 945853788618653843) (lf 13087719478) (lf 945853788618653843) (lf 945853788618653843)) (lf 8855301943827497320616) (lf 16040714439) (lf 2007157)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 12416622761) (lf 53332555702301) (lf 69826908110910)) (node (lf 8412490009117514285188) (lf 69823216705591) (lf 9003074083391570215076) (lf 3260747))) (node (node (node (lf 891803995215036551) (lf 1597603) (lf 891803995215036551) (lf 891803995215036551)) (lf 8707709976289488437388) (lf 15503843527) (lf 140203907735783)) (node (node (lf 12147990677) (lf 12885778496) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 16174948557) (lf 16443416757)) (node (lf 53330676293661) (lf 35738222026781) (lf 139103322218653) (lf 1157564759124345056)) (node (lf 100616656707719) (lf 140200551866551) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 1384585) (lf 16912769148) (lf 1384585) (lf 1384585)) (lf 12819226791) (lf 1695949) (lf 132507192107217)) (node (node (lf 101165808386184) (lf 1925315) (lf 101165808386184) (lf 101165808386184)) (lf 9002857885867424645268) (lf 14295916691) (lf 16980598971)) (node (lf 15101075617) (lf 95509714816837451367415836) (lf 2089179) (lf 3178773)) (node (lf 3837174995301750325256) (lf 106115691421857) (lf 132506789404841) (lf 131951059927056))))) (node (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 106115557171377) (lf 16175145129)) (node (node (lf 112710479093893) (lf 105564391079976) (lf 112710479093893) (lf 112710479093893)) (lf 16040452239) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 101165808386184) (lf 17046683715) (lf 101165808386184) (lf 101165808386184)) (lf 4353683833214512447510) (lf 4280059003001081724948) (lf 68727732019261)) (node (lf 319523) (lf 139100906021045) (lf 1144037465285836958) (lf 3244315))) (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 811075) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 14832738445) (lf 2056437)) (node (node (lf 51131384602653) (lf 139653010145376) (lf 51131384602653) (lf 51131384602653)) (lf 4362543157) (lf 14832853147) (lf 9445872513900345131196)) (node (lf 99517413531813) (lf 1564735) (lf 4280131071041755430980) (lf 3211583))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 125908377182341) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 12214689846) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 62128917192783) (lf 8389566565)) (node (node (lf 12819112095) (lf 17046683755) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230938) (lf 123709890978005) (lf 1153061709118554302)) (node (lf 56628003282983) (lf 69823216607263) (lf 61029808365607) (lf 3293529))) (node (node (node (lf 9731907719) (lf 15301640227) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 13356277897) (lf 140203773452463)) (node (node (lf 99516339626117) (lf 14227767363) (lf 99516339626117) (lf 99516339626117)) (lf 4279896855820162596884) (lf 16175079633) (lf 8523800679)) (node (lf 10805829777) (lf 35738221977645) (lf 8265136760400524181660) (lf 3162371)) (node (lf 127005875298439) (lf 9371810785588751483038) (lf 7584161895) (lf 92368640737296)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 141300197695649) (lf 909419)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 104465954169010) (lf 1098999269653364932) (lf 563017031416119356)) (node (lf 1368227) (lf 139101174472885) (lf 17248821469) (lf 3211559))) (node (node (node (lf 4630814725) (lf 100066161770526) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1859779) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 12080472116) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 5436465223) (lf 2056419)) (node (node (lf 121506840682637) (lf 131956697071716) (lf 121506840682637) (lf 121506840682637)) (lf 101717107974313) (lf 1810525) (lf 9445872510601273245884)) (node (lf 125906229469349) (lf 35738356211759) (lf 4280131071041755185188) (lf 3162439))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1468216364241534982) (lf 62129856897071)) (node (node (lf 10537312403) (lf 139650191573046) (lf 10537312403) (lf 10537312403)) (lf 12282405043) (lf 12396644407632502292496) (lf 7852564533)) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (lf 12819325083) (lf 121510733455517) (lf 141304358904033)) (node (lf 56628540203047) (lf 140200686117051) (lf 4353927054535982366758) (lf 3342701))) (node (node (node (lf 9731907717) (lf 876579) (lf 9731907717) (lf 9731907717)) (lf 4228243471) (lf 127557309087940) (lf 9372022478413690945710)) (node (node (lf 30238650327059) (lf 15301640259) (lf 30238650327059) (lf 30238650327059)) (lf 103916265447573) (lf 8855446076609906966672) (lf 8523849851)) (node (lf 12953329821) (lf 68723839311917) (lf 1843419) (lf 3260675)) (node (lf 8486322021408760414342) (lf 2398355985748246003744) (lf 62129454227497) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 9445602264933595545760) (lf 1958123)) (node (node (lf 927837191354318991) (lf 15771959336) (lf 927837191354318991) (lf 927837191354318991)) (lf 62125695639569) (lf 7315628109) (lf 1007735)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 9003002017000365523092) (lf 139105067180253)) (node (lf 29140078370853) (lf 103915996946589) (lf 1153045214430625952) (lf 3244331))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 11953868503918561476612) (lf 139104396091597)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 1712335) (lf 1859763)) (node (node (lf 8117414157133615939724) (lf 15772467302) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12416639145) (lf 68725718605853) (lf 572024230805094462)) (node (lf 125906229436549) (lf 69823350956079) (lf 9003074085041039229092) (lf 3162443))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 1892551) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 12282388627) (lf 132506252353743) (lf 16980549813)) (node (lf 53330676293663) (lf 9224227824150620029082) (lf 123709890928797) (lf 141304224686273)) (node (lf 100617059377319) (lf 106115691307167) (lf 1071984270166999206) (lf 3342703))) (node (node (node (lf 11342585993) (lf 16107044899) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 127557309071496) (lf 508967238281003056)) (node (node (lf 12416458901) (lf 876611) (lf 12416458901) (lf 12416458901)) (lf 9002857885867424759956) (lf 12470404363979179180050) (lf 8523833403)) (node (lf 123708011454621) (lf 68723570810909) (lf 17114603727) (lf 3350935)) (node (lf 57727112241189) (lf 292768064398032928) (lf 15638257893) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 15771861020) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1597507) (lf 68727060930661)) (node (node (lf 114910844690577) (lf 100067638165556) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783081) (lf 14832738501) (lf 1007699)) (node (node (lf 981886983818403986) (lf 15033262176) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 794709) (lf 139104664527037)) (node (lf 55528088969221) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 3178801))) (node (node (node (lf 11074183301) (lf 15771877406) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 15369674949) (lf 139104127590573)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 1958095) (lf 1024117)) (node (node (lf 18144022454295) (lf 16107044971) (lf 18144022454295) (lf 18144022454295)) (lf 12953526441) (lf 68725987057693) (lf 572024230805094462)) (node (lf 8412526037914533249156) (lf 69823216705567) (lf 9003074085041038983332) (lf 3293515))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 127007486173319) (lf 132507192058063)) (node (node (lf 14295474325) (lf 15772155968) (lf 14295474325) (lf 14295474325)) (lf 33538661720085) (lf 14027432081) (lf 1135041811574325428)) (node (lf 53330676293649) (lf 68723839311931) (lf 139103053717709) (lf 1157564759124345024)) (node (lf 127005875314855) (lf 105015642808479) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 86321394720901) (lf 17046683683) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 1679555) (lf 132507192074417)) (node (node (lf 10738630792) (lf 16107044931) (lf 10738630792) (lf 10738630792)) (lf 1499191) (lf 1794259) (lf 17114816699)) (node (lf 123708011454609) (lf 106115557187765) (lf 1794207) (lf 3277077)) (node (lf 3837174995301750308872) (lf 141300197744829) (lf 15638257833) (lf 138548129792016))))) (node (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 106115557105825) (lf 1080992019110461608)) (node (node (lf 112711552966797) (lf 11274838056) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 4353710855362368028694) (lf 134705007206597) (lf 68727329366109)) (node (lf 417827) (lf 139100906021021) (lf 1843297) (lf 3178789))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 1614019) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 123157382692916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 15906480269) (lf 2007267)) (node (node (lf 121506840682651) (lf 126459138850916) (lf 121506840682651) (lf 121506840682651)) (lf 3825639465) (lf 1794259) (lf 9445872513900345000124)) (node (lf 95119098552453) (lf 35738356244535) (lf 4280131071041755430948) (lf 3260741))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 8412670172895966150788) (lf 1957999)) (node (node (lf 46732801122309) (lf 15772074038) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 53331750412305) (lf 8389566549)) (node (node (lf 12819095695) (lf 17047576702) (lf 12819095695) (lf 12819095695)) (lf 12819341499) (lf 139103322218715) (lf 141304359002353)) (node (lf 30239321546759) (lf 96111964126363120197550110) (lf 4353927054535982596166) (lf 3318163))) (node (node (node (lf 11342520455) (lf 15302156388) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 14027382921) (lf 9372026984762366017742)) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (lf 4279914870218672078868) (lf 15101206673) (lf 8523800631)) (node (lf 12953329823) (lf 35738221977629) (lf 9298167940976811344028) (lf 3187075)) (node (lf 6715398561535624495238) (lf 9371806279240076607646) (lf 62129454243881) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 141300197630113) (lf 876643)) (node (node (lf 96216999387271) (lf 125355600674856) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 1679437) (lf 1007733)) (node (node (lf 120407194837147) (lf 14227955796) (lf 120407194837147) (lf 120407194837147)) (lf 101167352135846) (lf 990909030104334484) (lf 563017031415988284)) (node (lf 1466531) (lf 106115557073053) (lf 15101304993) (lf 3227943))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 1613893) (lf 139104396091621)) (node (node (lf 5570207763) (lf 15772057652) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 7449747535) (lf 2056403)) (node (node (lf 121508719763613) (lf 138553766936676) (lf 121508719763613) (lf 121508719763613)) (lf 12416639157) (lf 68725987057755) (lf 2089087)) (node (lf 125905424130181) (lf 35738356211743) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 1695943) (lf 69826572574799)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 15101206735) (lf 7852433461)) (node (lf 53328528793629) (lf 16845889723) (lf 139103053766813) (lf 141304358904001)) (node (lf 56628540137479) (lf 106115691372719) (lf 131407277777063) (lf 3211631))) (node (node (node (lf 9731907717) (lf 1925155) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 114362498449544) (lf 1974385)) (node (node (lf 30238650327047) (lf 15302418532) (lf 30238650327047) (lf 30238650327047)) (lf 103915996881045) (lf 1728595) (lf 8389615707)) (node (lf 15100813469) (lf 68723839311901) (lf 1843407) (lf 3293443)) (node (lf 8486322024707295297670) (lf 292768064666533936) (lf 7047258153) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 9445602264933595480224) (lf 1925347)) (node (node (lf 927837191354310790) (lf 131952670539816) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446929) (lf 14027432133) (lf 974931)) (node (node (lf 120407194820755) (lf 139652204838996) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 1098999269653250196) (lf 139105067180221)) (node (lf 55528357437477) (lf 139100905971885) (lf 1859683) (lf 3260715))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 14295867589) (lf 139104396091565)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 16040730831) (lf 1728691)) (node (node (lf 8117414155484147122316) (lf 131956831289446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703145) (lf 68725987057749) (lf 69827176611902)) (node (lf 6641602578041397330052) (lf 69823350956063) (lf 8707908163813707907236) (lf 3195211))) (node (node (node (lf 13355835527) (lf 1597475) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1630343) (lf 110620845065368920025317422)) (node (node (lf 117110136283283) (lf 125357211287616) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 123709085573265) (lf 16443547861)) (node (lf 35736342732817) (lf 1548349) (lf 139103322218701) (lf 141304224555201)) (node (lf 96218610196615) (lf 140200686117039) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 1187977) (lf 16107462768) (lf 1187977) (lf 1187977)) (lf 11879702671) (lf 647235) (lf 508967238012370992)) (node (node (lf 12416360585) (lf 1925187) (lf 12416360585) (lf 12416360585)) (lf 9002839869819446395028) (lf 1745107) (lf 17114833147)) (node (lf 12953329809) (lf 68723570745373) (lf 15101190303) (lf 3178761)) (node (lf 3837174995301750325284) (lf 292766964886405152) (lf 128108608659625) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 565315) (lf 62129722662989)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 15906480325) (lf 1007667)) (node (node (lf 981886983952621714) (lf 15772418144) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543159) (lf 23086235732) (lf 139104664395965)) (node (lf 55528894341157) (lf 9298023808194401697964) (lf 1876069) (lf 3211569))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14295801989) (lf 139104127393965)) (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320592) (lf 1695887) (lf 958565)) (node (node (lf 34636831121431) (lf 16108052592) (lf 34636831121431) (lf 34636831121431)) (lf 864792845495992488) (lf 68725718556749) (lf 17249067247)) (node (lf 8412526040113556504708) (lf 34638307647519) (lf 1892455) (lf 3342667))) (node (node (node (lf 22541129293831) (lf 14228414548) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 15503777927) (lf 132507192058031)) (node (node (lf 12147925125) (lf 131954281152576) (lf 12147925125) (lf 12147925125)) (lf 2213861519564692815892) (lf 132506252353741) (lf 1040503)) (node (lf 10805829789) (lf 33539064504349) (lf 121510330736797) (lf 1157564759124213952)) (node (lf 127004935774343) (lf 140200551833775) (lf 62129454243941) (lf 86871082516496))) (node (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 1794253) (lf 132507057660081)) (node (node (lf 12349341844) (lf 16107724912) (lf 12349341844) (lf 12349341844)) (lf 2287648496959042666518) (lf 1728659) (lf 9372081034554964132026)) (node (lf 8265006124671624773776) (lf 106115557187741) (lf 2089167) (lf 3277079)) (node (lf 92919941079177) (lf 106115691389105) (lf 16175145189) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5344a7c3af07e1 0xca418f888292a3 0x230c2f288c892a7 0x255e35b831292ab) (w 0xbc617886ab05f5 0xbc24acc2cd0619 0x1cda4adc0e50356 0x257e1e1895d8dda)) (q (w 0xf5c11c49618dce 0x1a7439b43cd879a 0x1cc01046978d2e 0x1a94394469d80d2) (w 0xce417a47298e5a 0x16f24b1c38b0e5b 0xc022dbc5b70d4e 0x68c11283c10386))) (q (q (w 0x1d9c3b587870f2a 0x1b9c00687650ed2 0x259635a85d48b7b 0x28a4b3c6490e69) (w 0x246246808b0122 0x4c409c834b023d 0x25ae34f830292d3 0x143e28b86a90a1d)) (q (w 0x1b4c39186af0a21 0x25b616183028a2f 0x25be36986f70e45 0x25c606780df0041) (w 0x144a4b9c6ed0e1d 0x3a60748975887e 0x244c48a862f1215 0x25e60b4810292ef)))) (q (q (q (w 0x25ee19d83391109 0xf2e1e583d50471 0x171a1eac1670205 0x1d2c393497d8b32) (w 0x38c288497f8dee 0x5ec0b388369303 0x261619e81031307 0x261e1c686d512fd)) (q (w 0x235233bc5e50ced 0x20ba4c2c88d130a 0x40c4c2817b02d2 0x262622b805a930b) (w 0x16ca4c5c3e10619 0xcd445b498d8c5e 0xcf4441498f910a 0xb924c7c98f0666))) (q (q (w 0x7742eb49918636 0x11542eb499388aa 0x265e22a851a932b 0x14324ccc6ed0e65) (w 0x1bb439a499b886e 0x267e37b8724933b 0x8e24d0c6db1301 0x62c0d281ad1256)) (q (w 0x26961d887369347 0x14124d3c5e11231 0x1b7c39a49a98d82 0x26b60b688009357) (w 0x26be40480e31025 0x245a4d8c2a70471 0x26ce42f8911079a 0x264636182c31321))))) (q (q (q (q (w 0x9a613682690601 0x1652136c4370a1d 0xe941fa49b589ca 0xba434982de936f) (w 0x222c071888085bf 0x1a4e317872885d3 0x1c923b8c7710f01 0xc023c0c6ab0d62)) (q (w 0xcf444049b98382 0x245a4bdc97b113e 0x26f645a89bb81c6 0x244a4dfc6df0e6d) (w 0x22aa4e0c8b101c6 0x1f1c3de49c3932e 0x271611284790f32 0x824e3c1db061d))) (q (q (w 0x1b4c39349c988ae 0x1b541c687269397 0x8943ba879a939b 0x273e0b6889e8f37) (w 0x14424e8c6a90a35 0xb5418649d389ee 0x275e1e9841493ab 0x1c9a4ecc6a10b51)) (q (w 0x8e24edc3990daa 0xc941fa49dd8df6 0x27860af80fc93bf 0x26bc06d80dd1149) (w 0x15843698510935f 0x11c424b847293c7 0x1e0e3ba8782892f 0x23124f2c2490471)))) (q (q (q (w 0x1ca24f3c893066a 0x27ae2b189e98c6a 0x143a4f6c4570a35 0x27be21b855f01aa) (w 0x16124f8c3b107e9 0xe6417a49f38a56 0xf6e1ed823893eb 0x27de453817b113d)) (q (w 0x234a4e4c4291391 0x16a24fcc90902f6 0x5b446a49fb8b32 0x164439349fd82de) (w 0x5bc0af883693ff 0x62c0c6821a9403 0x281630d87289407 0x1a0a503c6f30e6d))) (q (q (w 0x1adc1874a098c5e 0x52605881489417 0x1c9a506c6b705e5 0x1e641124a0f8aae) (w 0x2846324873a8f33 0x19b24edc55b13b5 0x12742464a138976 0x28562ca84b90a46)) (q (w 0x171a50bc6ab0e45 0x286e2cc8a198c92 0x287615381a5043d 0x287e31b82a90d19) (w 0x5b4510c0db0209 0x209c41980209447 0x63c187884e9067 0x1b544fa4a25831a)))))) (q (q (q (q (q (w 0xacc10e49f5859a 0xe4c20d4a278c0a 0xdd43874a2982da 0xb7a516c53d1457) (w 0x157c1364a2f8336 0x28ce03b80fc9463 0x40a51ac1590b15 0xebc1f74a3780ee)) (q (w 0x28ee1d883009473 0x28f613d82730821 0x40251dc6e71475 0x3640824a3f817a) (w 0x290e21e85b89483 0xb82522c55f0a1d 0x64c0fb4a4786ea 0x292e1db83f49493))) (q (q (w 0x1f5c3b44a4d82aa 0x190a527c00d0f2a 0x29462d985b904a6 0x8e2529c6ff0d71) (w 0x1c3a52ac385072e 0xb0c1704a5786de 0x296e34d85a694b3 0xfca52ec63b0b65)) (q (w 0x1bec35c43f386ae 0xb0c1804a5f85ae 0x1b9c531c31714c3 0xe1c1cd823894cb) (w 0x1dce3ba8772870f 0x8e23bac2d10175 0xbdc17a83d9049e 0x11d2533c2cd12b2)))) (q (q (q (w 0x66c0fb4a6980de 0x1c2a536c5ed14d7 0xec45324a6f8dda 0x29c637c86b894cb) (w 0x2322539c3c90829 0x1a0a53ac8c10c3a 0x191453bc68b049a 0x1bf411c46458d06)) (q (w 0x1dac3b4800c8dfb 0x1dae363870e8ed3 0x29e613d82730825 0xbca53dc79b0fa9) (w 0xb344574a7d859a 0x2a060ec823894ff 0xb8a527ca4f0449 0x1e541124a838d3e))) (q (q (w 0x2a1635083008f2b 0x11e2543c69b0b49 0xdf411c47b98f72 0xe541c182389513) (w 0x297e27f8a5e9517 0xbd2546c29314d9 0x2dc16c4a8f849e 0x2a4616082f885b3)) (q (w 0x1cda549c63d0b69 0x1d940064a958d3e 0x186437e47658ece 0x1d9e37b87448dfb) (w 0xbfe183869905fd 0xc1e05e852d0a21 0x1b1454bc61d0e15 0x2a6e34f870e9533))))) (q (q (q (q (w 0xb041864a9d85c6 0x13ec16a86b8953f 0x2a8e08580ba9543 0x2a9627d82d501aa) (w 0x14424d2c6e71349 0x43c0994aa78ac2 0x2aae06282e29553 0x298a556c6c906ea)) (q (w 0xdcc3864aaf875e 0x9f40494ab18c46 0x2ace03d81048127 0x203255ac29107ed) (w 0xe245444ab786ea 0x2ae6217850e9513 0xfc255dc4f70a25 0x15043b54abd8296))) (q (q (w 0x1a842d3476b86ea 0x126c3424abf85ca 0x9f404b4ac18d16 0x171c34d873c84fb) (w 0x1ac412482f28e7b 0x1cca561c24d0e4a 0x8ac1f24ac58c92 0x13fc28d4ac7844e)) (q (w 0x1a242e7868c9593 0xe344a18a889597 0xdfc1c78238959b 0x2b3e2cc85c886ff) (w 0x2b4637685410e1d 0x6ec1794ad38d8e 0xc3a56ac22b059e 0x12ec3354ad780b2)))) (q (q (q (w 0x194c32a89c48977 0x2b6e02081ba95b3 0x40a56ec27b03d5 0x2b5c56e4adf80a2) (w 0x2b7628d830f061a 0x40c080816f01d5 0x7ac00b800f00a2 0x2b86187830d04f6)) (q (w 0x1722571c649159d 0xcc17b4ae58c92 0xdfa573c0df020a 0x2ba620c841b079e) (w 0xa8c11c837f14e5 0x171a575cae9055a 0x13642ca4aed8d36 0x186c3924aef8aae))) (q (q (w 0x2b765128adc95e3 0x2b42579c0731481 0x18743864af586ea 0x2be61d2895c95ef) (w 0x174628d85d1061d 0x2bee081803101fd 0x106257ec52d0a1d 0xab411c4aff84e6)) (q (w 0x105420d83c9079e 0x2c0e0f1830a9603 0x14b4582c6bd12e5 0x2c2622485ca960f) (w 0xd52585c3c90471 0x1b7c4ae410d821a 0xc401982f0961b 0x2c4656f81e6961f))))))) (q (q (q (q (q (q (w 0xc540f88a3d12b2 0x7845444a3d82f6 0x204440e8b1392e2 0x233258ac38b1016) (w 0xd5c2a08959160a 0x2c4c45e4b15962a 0x2c4e07188e71222 0x2b3446581e112e1)) (q (w 0xc845898b151206 0x2c4e3a8838d062a 0x2a241908959118d 0xc54589841904e6) (w 0x294a51eca3d02f6 0x294e215842d0912 0x3fa589c17b01fd 0x28f40bd8b15862a))) (q (q (w 0xb3402881e6947b 0x1c9258bc2f501f6 0x5ec5884b198c5e 0x250a588c1f104f6) (w 0x2b7c4b84b1b8e4a 0x8e458fc8fb163b 0x2c5c53e841b0492 0x2c7407f4b2182f6)) (q (w 0x5ec5908a8911f6 0x244c324890c9643 0x284636f8a109647 0x2c5c58f8a531639) (w 0xf24590875707fa 0x9ec58882cd07a6 0x5ec18a81f1147a 0x28f6569890c87fb)))) (q (q (q (w 0x2792529c321118d 0x14c2eb49e584ea 0xbec16789e49623 0xc3a17dc41b05ea) (w 0x2c7618a8b17859a 0x266258fc0e30a25 0x5ec0814b218c92 0x2c9e3568744964b)) (q (w 0x2ca635386b505e5 0x1ad417b4b2b8b6a 0x13dc58f46a78d4e 0x126c2ca4b2d8db6) (w 0x1dce3b9800c965f 0x2c4c34ec0cf0d39 0x1052598cb251176 0x2cc2599c357074a))) (q (q (w 0xc2a598c3150642 0x2c7257fc3cf15fe 0x24b21fecb3107fa 0x146a58ec5f10bde) (w 0xc3c02889710852 0x1aa407f82cd0206 0x2cc40bd831507fa 0x2cc60f2830e87fb)) (q (w 0x2cd64a582950ffd 0xf6a59bc34707c9 0xcc0dd43db87be 0xbd417881010db2) (w 0x1b640da82f69673 0x1d1413f830a9677 0xc3a59ec6f707be 0x2cfe166895904f6))))) (q (q (q (q (w 0xf941a7858f0e4d 0x2cda5a0c959167e 0x146a5a1c959167e 0x2d1659c897115ae) (w 0x2cfa5a3c051061d 0xca419088b7062a 0x2d2452a8b409693 0xc8445b88dd062a)) (q (w 0x11ca5a0c72f0652 0xe945864b4988b2 0x2d0447089591697 0x5a419088b7062a) (w 0x2d125a0c3fd0652 0x2cfc56383e5068e 0x1cbc5a086a912b2 0xb34468831503e2))) (q (q (w 0xff41948321116e 0x2a3c17b4b4182d2 0x2d042b888e2951f 0x40a5a0c3fd0652) (w 0x23445a080ff0d3a 0x1a761fe83150652 0x2d060e083a50621 0x2ce65a18ac71671)) (q (w 0x2ce25a2c6490ce9 0x256416680ff02d2 0x1442c881029673 0x1cbc1878b3912e2) (w 0x25c646882cd03e2 0x25c4471874112b1 0x1a741fe83150652 0xa4c14887fa8d3b)))) (q (q (q (w 0x2ce61b78ad292e3 0x2d361948321116d 0x15045a7c36f12e5 0xff434e8b4c96a3) (w 0x1a76139831087fb 0x4e25a9c3db12b1 0x16642e54b558072 0x2cfc5338b4296af)) (q (w 0x2562533c2cd05ea 0x2cf452a4b5987a6 0x1bf43a24b5b859a 0x144c21e81ba8dfb) (w 0xa544894b5d85ee 0x17e42394b5f8fe2 0x2d435c4b6189ca 0x2d9617e8a2496c7))) (q (q (w 0xc545b28321109d 0x154c28843fd87fa 0xf3c34e841896cf 0x2da6169830c8d3b) (w 0x2dae1c883810471 0x825b6c3d30619 0x1adc16a851b00a6 0x7ac2df89c296df)) (q (w 0x8405a83cf00a2 0x2dbc186830f00a2 0x2dbe07f810315f6 0x2dba5b8cb0d1165) (w 0xca444f89f71146 0xc540f88587064e 0x8c41d14b6f87fa 0x166c2e94b73844e)))))) (q (q (q (q (q (w 0x2bd63648af496eb 0x144a5bbc6470bb5 0xa5446f4b79806a 0xc8444e47eb8fd6) (w 0x2dbe1fe8b6f064e 0xff45b783271095 0x2dbe22c8b6087fb 0x2dee465836f1015)) (q (w 0x2df649c836f1031 0x18dc3178adb05ed 0x260428785170d6e 0x190256dc0e30aa6) (w 0x127c17b8a8f0b5e 0x260428785170d6e 0x145a4c0c0e30aa6 0x38c2a989810c26))) (q (q (w 0xb344c5451795b6 0x262e35685ba9303 0x184c3924adb8e46 0x105417a82fb0d62) (w 0x15413e42fb871a 0x15602a809284fb 0x7a2049c18d03d9 0x186437f41e9831a)) (q (w 0x19b630a866c83db 0x19a2333c6150ccd 0x10b42ce46698c2a 0x111e21384468b3b) (w 0x7ba0f3c18d03cd 0x6340f541ef831a 0x19ae30a866a83d7 0x190a320c6130c81)))) (q (q (q (w 0x62c0dd46438c26 0x6de0c581b68377 0x6fa0dec18b0379 0x62c0dc41bf8316) (w 0x1bfe30a8a128373 0x2d6216cc35105b1 0xcbc4c04a138656 0x27960c589e49303)) (q (w 0x258a25dc6150975 0x182c316496381b6 0x18ae305862a8c5b 0x742314c60b0c51) (w 0x6140e941d1830a 0x13d621184f483a7 0x1962226c4210899 0x107c21a46598c1a))) (q (q (w 0x195e3068656886b 0x288a0d1c1830345 0xcdc50e4a238672 0x290e36b8a42943b) (w 0x2c7a549c6d11525 0x1b944b34b1f8db6 0x2a361918a8c96b3 0x2b0a56dc6d115b5)) (q (w 0x109c50a4ac3872e 0x2b5611a8ad4942b 0x28ba571c5df15c5 0x1b9c39b4b7f8646) (w 0x1cf6372873c9703 0x2b7256cc60d15b1 0x6c0484add85fa 0x16f60c185bc8123))))) (q (q (q (q (w 0x323b7c76f0019 0x1e44112400d8eda 0x1e463c982248edb 0x11e2112c7970449) (w 0x1edc23c47938f6a 0x1ed63dd84788f2f 0x11e23dbc7bd08f1 0x1f0c27a44798f7e)) (q (w 0x1eb63ec87ac89eb 0x1e4a3b6c7d90ed9 0x1f6c3e547938fb2 0x1e463ed87908f77) (w 0x1e223cbc7db0f2d 0x1f5c3c747898fae 0x1e9e3e987a68f1f 0x892006c7d30019))) (q (q (w 0x1f4c3da42258fa6 0x1ea63e387a88f6b 0x1f123d8c7c70f61 0x1f1c3b747bd8f8e) (w 0x1ede3e387b68edf 0x823dfc8fb0041 0x10ac01044838906 0x109e21380208857)) (q (w 0x823e1c8570041 0x107401047c591f2 0x10a62148020883b 0x82216c42d0041) (w 0x1224010447d88fa 0x1f1e44480208913 0x823e5c8ef0041 0x234401047d391ce)))) (q (q (q (w 0x1f6648180208faf 0x823edc9070041 0x22ec010485791fe 0x22ee47980209113) (w 0x82468c8eb0041 0x1fbc01048a39146 0x8640880208fdf 0x123200fc01f0919)) (q (w 0x54246481190b6 0x6e00d848c802b 0x1efa246c8731021 0x6442ce47bf90e6) (w 0xb660c782d88b3b 0x1f123e1c1810f85 0x216420e47c590e2 0x10b60c8842c883b))) (q (q (w 0x1f2a3e3c8470f8d 0x217c3e947cb90ce 0x1f5e42987d68fa7 0x1f6a3ecc87b0fb1) (w 0x21dc42b47db90fe 0x213e42788889023 0x234242bc86b1175 0x212c451485b90c6)) (q (w 0x1f8e3f187ee9113 0x2b0a010c8050041 0x1b9457147ef8daa 0x24600780909147) (w 0x16b245dc19b157d 0x276417048d18336 0x1a45b748e78336 0xd9c1b4882091d7)))))))) (q (q (q (q (q (q (q (w 0xb1c1628a4e91df 0xb7c171819911e7 0x2a3c01981ba91f3 0x1b3447348fb85ee) (w 0x1394220847491cf 0xd9c1fb48ff8bfe 0x241e3648af69207 0x1c9a4ecc6c515ed)) (q (w 0x2b0e3208abf84ae 0xb8a571c275057d 0x2dbe18d8af78586 0xfc25c1c3db0619) (w 0x2e1e1928b85876e 0x1f1a481c3251205 0x11ca5c4c0d101c2 0x2e1a5c5c4e50c0a))) (q (q (w 0x1afc4854b8d86ce 0xc9444e4b8f8d82 0x19244554b91863e 0xebc4664b939162) (w 0xa5c1fa4b95876e 0x2e6618f8950972f 0x1b5416681ab05ed 0x22c42f588a89737)) (q (w 0x242c2f58912973b 0x17842f58936973f 0xda41b788089743 0x282c0ed842a9747) (w 0x2b0e5618722974b 0x2e9e35e86bf125d 0x2ea635f86c31151 0x2b0e286849f1585)))) (q (q (q (w 0xb825d5c36f12a1 0x10625d6c19b0d9a 0xaac5854baf87ae 0xaae20d84150542) (w 0xa845d8c3cf0831 0x2eb2150c2ab16d6 0xbca155c9070d3e 0x2b541678907807a)) (q (w 0x1fbc13a823915ab 0x2ece17d841b082a 0x1b142d3869b0e15 0x128c1298640976b) (w 0x1c9c12689dc976f 0x72c52749dd8e52 0x1b545d94bb9838a 0x2b5417a4bb3871a))) (q (q (w 0x7242e44ad5859e 0x146a5ddc5990c92 0x7245674bbd8d5e 0x2f0624e8446977f) (w 0x1cdc29686eb0e4d 0x2f1614983f69787 0x2f1e0c2818303ed 0x2f2616884ff0175)) (q (w 0x176a069c0d30216 0xf441864bcb88aa 0x29f25e6c2cd0656 0x1740fe4bcf8656) (w 0x2f4e37d872697a3 0xdee1bd82250f45 0x16645eac1c90b95 0x2f661e1873a97af))))) (q (q (q (q (w 0x2eea5edc45308dd 0x39c2884bbb8dce 0x2f76251872681cf 0x1f5a5efc55d1335) (w 0x2f8600a801b003e 0x1f6a5f1c69f0601 0x2f964a380150036 0x1cda5f3c32b0619)) (q (w 0x169c43243bd877a 0x20625f4c1830312 0x1afc2d64beb88aa 0x240430e85a497db) (w 0x2fbe20f842511da 0x182c308870d1281 0x2fce37689d897e3 0x1c3a5fac0bd0a21))) (q (q (w 0x2fe61b18bf78de2 0x1cd2074c6db01d1 0x267a5fdc26104ca 0x1f243154bfd8e96) (w 0x182c12084910f26 0x97c5f18bfa8f27 0x1db43ce4bff84c2 0x904315429b8536)) (q (w 0x10d43b987aa9803 0xbd23d5c41f0056 0x169a601c2cd0656 0x1a842e54c058c1e) (w 0x30261308300980f 0x302e0c2818303f1 0x238a5fbc35d17ed 0x172a606c82f0b06)))) (q (q (q (w 0x97c567404b8096 0x16642d34c0f84ca 0x12a609c6bf1823 0x160c420404b8092) (w 0x16642d24c15929a 0x4260848140982f 0x50636a838d133d 0xcac36a838d14f9)) (q (w 0x30043cd87cc9833 0x18343994c1b8c16 0x1bd44df4c1d8c22 0x1b6c48a4c1f8756) (w 0x308e22a85d29843 0x12a612c65b0bf2 0x20b2613c6e10b32 0x1b845ab4c298b06))) (q (q (w 0x30ae1ab83f096af 0x1c32602c60b1809 0x1a8a616c627047e 0x1c322d0c7030b42) (w 0x30a44664703950e 0x2f9e1668be69853 0xfc2617c041084d 0x422618c35d0752)) (q (w 0x296c616410984c6 0xa40fc42638c4e 0x7c00d87ca985b 0x13dc4cb4c33802a) (w 0x30de3708ace986b 0x7ea610c6d51841 0x2b3261cc3130382 0x1cda566c38d10f6)))))) (q (q (q (q (q (w 0x62c6174c3b874a 0x2f8646e8be0985f 0x1cd261ec1c916ad 0x12742b44c3f8dea) (w 0x18dc4cf4c418a26 0x8e2621c6d5072e 0x7c2144c4595aa 0x118e2318512988f)) (q (w 0x3126144828b0f31 0x1752625c3b507e9 0x2efa626c65f03c6 0xf3c2094c4f8dc6) (w 0x2a3c5ae4c518656 0x3a436d82d101ae 0x311652a8c4496bb 0x1ce639d86950e71))) (q (q (w 0xab415183cd0df9 0x12c42e546fd8e9e 0x1ba42cc85e3177e 0x196c560473b8392) (w 0x1d3c32d86fd0bf2 0x2efe22a84729583 0x1bec3924c538bf2 0x295431b872498ab)) (q (w 0x6c6174c578472 0x295e29e8a5698b3 0x2f964a3801f17c9 0x20d262dc6e70e69) (w 0x317e48b8c5d8b06 0x2f82630c6470e71 0x2f52631c57d0b02 0x178c61e4c658dd2)))) (q (q (q (w 0x319e1298a7c987b 0x31a615682a30471 0x31ae0c7818b05e5 0x146a636c6b105ed) (w 0x115c6234c6f88be 0x6c4084c47889e 0x3a2638c93f003e 0x10ec23a4c7389ee)) (q (w 0x111c2384c7589ba 0x29c42464c77892e 0x29c62168429031e 0x31e6274806f08e5) (w 0x175c2e9827f03cd 0x31d60378c7498f7 0x31f603284e908e5 0x31fe239849709d9))) (q (q (w 0x11b22cec6170b39 0x11b2640c473006a 0xebc1fa4c83888e 0x321e06b8512990b) (w 0x7da483c90705e9 0x12643954c898392 0x13742374c8b8936 0x11ba037c06f0876)) (q (w 0x130c2c54c8d888e 0x32460418138991f 0x25ba649c6630e89 0x2c0a64ac6350aba) (w 0x12dc3354b0387ba 0x73453d8658992f 0x3266026844c94f7 0x1ba41d681cd0601))))) (q (q (q (q (w 0x32760e783049937 0x12b625784ad0b8d 0x1ba422581cf0b95 0x327e32385c88897) (w 0x159a650c3690e19 0x6ea2b3c56b08fe 0x1474445456b887a 0x329628e888c9947)) (q (w 0xbd2653c3b107e1 0x1b945904ca981b6 0x15bc00f80ea9957 0x154c2a38afb01fe) (w 0x106c12687290ab6 0xf3c1e48b6b0472 0x2ecc440831b1106 0x2bbc18a8847112a))) (q (q (w 0x32be03487c6995b 0x32c607f8103019e 0x220416686d515ce 0x32ce18a832512a6) (w 0x8e4317834f0e49 0x106c13a87ef057a 0x1b444238895071a 0x16d42fa8ae0996b)) (q (w 0x1c942a986ad0d62 0x106c31e824913ba 0xf3c1e48b6b0472 0x32d4440831b1106) (w 0x1d5c6568a370da2 0x211c44a8cb3110a 0x33465749dd862a 0x2b8657980ff0206)))) (q (q (q (w 0x222a579c4551591 0x40c0348b8915ea 0x226c570880701fe 0xc94441888507a6) (w 0x412570c3150636 0x32be0398cad81be 0x2b84659c8811962 0x277618a89dd1132)) (q (w 0x32ca17dc6d505f5 0x27543e34ae1862a 0x220c57d810300d2 0x277418a8ae10636) (w 0x1aa44cb8adc93bb 0x2b441744ae1859a 0xdbc2b8889b14ce 0x221442388950d7a))) (q (q (w 0x2b840b7880702f6 0x163c4ff42e99102 0x2d0c1f2834f0b1f 0x2b841668b3f061a) (w 0x1cbc17488991102 0x1c8a4ffc17b02d2 0x319c3924cb38ea6 0x1d245c186f716b6)) (q (w 0xba444c89ff1136 0xc9444082cd15c2 0x27740bd888512a6 0xba618a8847112a) (w 0x2e224a9c62f0e45 0x3fc081851b00a6 0x31a45d849dd89ee 0xe06580838116d6))))))) (q (q (q (q (q (q (w 0x1c0a2e8c5d115b9 0x1b1438149ff8c3a 0x2b861a5811c8e07 0x1a32588c0511621) (w 0x2ddc39c4bb18c62 0x319e18a89dc96ef 0x32d618780510201 0x27fe366836913fd)) (q (w 0x27b428d8b8908c5 0x1aac2e8446389ee 0x225a231c4630d52 0x1f1a65bc88f0bd6) (w 0x2e2416a8513087e 0xc4265cc9ed061a 0x1aac1864cbb83c2 0x32f627b8cb99972))) (q (q (w 0x132c44b86370d19 0x2f0c2c54cbf8986 0x257444c86d3197e 0xf4c11c889b0dbe) (w 0xfec20083cf0792 0x211c44a8cbd074a 0x5dc3f2831508c6 0xc94442831b1106)) (q (w 0xba44468c670296 0x118c2018cb888c7 0xc6c442888309ee 0x118e18a8c67064a) (w 0xba644582e91949 0x1d2c3b3446388c6 0x319e3aa83809787 0x146a65cc06d0209)))) (q (q (q (w 0x132c33c4cbd9416 0x3306034842a997f 0x330e03181650205 0x2832662c3b71421) (w 0x1a40804a0d8d52 0x211c0748b5d0f8e 0x2204174831501c6 0x10fc2b5446388c6)) (q (w 0xba427b84628ad7 0x331e54781ba88c7 0x1cda664c5e51689 0x1b6c17a4ccb8dea) (w 0x18cc0d985b4999b 0x334629b8b04999f 0x146a669c59b0b69 0x1b945624cd589ee))) (q (q (w 0x335e21e850c958b 0x1a3266cc5530e51 0x5f41504cdb89ca 0x16642ef85a68543) (w 0x26ae37689aa99bb 0x337e0c281870601 0x2c2e2098c511615 0x314616186e30605)) (q (w 0x1a8a670c3690555 0xb446174ce38dda 0x1072672c2f105ea 0xb0c3514ce78162) (w 0x339a674c4250846 0x14744724ce781c2 0x2dba676c6d319d7 0x17ac2d24cef86ea))))) (q (q (q (q (w 0x33c6212841f0d7e 0x1f603e80d90271 0x2e62679c61d19e1 0x2d444074cf586de) (w 0x11442e94b5182de 0x33de2f785a888a3 0x64c0da888711da 0xd4417a82f90676)) (q (w 0x109420f841d023a 0xcec0d682f086a3 0x10fc522801499f3 0x291647b841d0232) (w 0x240467dc3691731 0x157c2ae88a1101e 0x7c21b850f165a 0x160c2bf8831148a))) (q (q (w 0x1912522cce711ee 0x3f447e84b508d6 0x7c0938cf3097a 0x10f420e856911da) (w 0x228458f80e9093a 0x1af4376875f19d2 0x13dc37188f70e02 0x233c522890519ce)) (q (w 0x1916623851a824f 0x1b4c2ae8513087e 0x23dc42c81271202 0x1912093cce709ee) (w 0x49c287843f086e 0x147447284f719ce 0x22e447b885911d2 0x15c448241278a56)))) (q (q (q (w 0x2c7e35186ed148b 0x1aec36982c31202 0x339c4d085111142 0x1b8c212842309ee) (w 0x54042896899fb 0x33fe47b841d0232 0x34060b781690231 0x15cc08c80d919fd)) (q (w 0x292a67fc56f083a 0xa444188d0382a2 0x1dc44387ed0ae6 0x15c407e890500f6) (w 0x33fe18f8cff0162 0x18d44768cf111f9 0x163c39486d10c36 0x7c5a889010b22))) (q (q (w 0xd4c2b8856f120a 0x5a4680811b0696 0x23943608cff02de 0xcfa5a8c8f719fa) (w 0x33f607e80ff00f6 0x14ac4678b51024d 0x5420e4b519172 0x341626a8cff803e)) (q (w 0x2d3a1a8cae106a1 0x1554480880f0d7a 0x15c4482852d0aa6 0x2b86467812716a2) (w 0x314683c36705c5 0x342e18f82c31a13 0x2ce44804d0d8d82 0x343445083510daa)))))) (q (q (q (q (q (w 0x23c21a8c6c1101e 0x1cc3b68b610caa 0x3241b6877b089e 0x26a45fb870f0e6a) (w 0x240400a86ed19d2 0xd44090855b0ab2 0x215421188f7083a 0x107c005800511ea)) (q (w 0x24141d886e30a5a 0x203a002c6c10ae2 0x155c2ac8901169e 0x14b447b856f003e) (w 0x2394002800b8d82 0x2d442b8890515c2 0x14ac45c88cf024e 0x2e0058a44800b))) (q (q (w 0x3404064c07301f9 0x2e0058351883a 0x6bc0da833f0209 0x190c35985bb0066) (w 0x474222822b0a26 0x1b5c295841d1a02 0x2b8621e8512948b 0x23b436b8a450172)) (q (w 0x15442aa890119e6 0x2d4400588e50aa6 0x23f429588cf024e 0x34344504005800a) (w 0x107440788e501be 0x14058812919ce 0x1645c88cf16a2 0x107c21180bd1351)))) (q (q (q (w 0x49e1a8800b8a5a 0x31400f8559101d 0x108c47b89a90ade 0x4a6472852d083e) (w 0x4a4450833901fd 0x23940bd800b024e 0xd2c1c5811c8017 0x49e28e88e8823b)) (q (w 0x33da005c8e50016 0x6ac47688870d7e 0x4741788193036a 0x339c212841f083a) (w 0x59c07f411d8672 0xd2c1a8c11b0253 0x47405b82f512c6 0x2de67386db0672))) (q (q (w 0x17a4476819b13f5 0x11a425188f10b6e 0x146c00f845508ca 0x1b0c20f88f70afe) (w 0x24042ae8644823b 0x47448283c312ba 0x40403d8887036e 0xd4411581151062)) (q (w 0x2e400888f710b2 0x3fa05cc6e31142 0x46205cc0b902da 0x107457d816d02ce) (w 0x2c05b8ce70172 0x2e645c852b000a 0x109420f819b19ed 0x166c63d41158d86))))) (q (q (q (q (w 0x17bc47888ed08aa 0x47644385dd0bd2 0x339c1a8c6d715c1 0x23b2322c00b09ee) (w 0x22843228963822a 0x221c295800b016e 0x2e00280b9067a 0x4a205cc3930e51)) (q (w 0x1ec0804645867a 0x221c570c33d148b 0x228421e88ed022a 0x2ce6673850f016e) (w 0x2d3e472817b024d 0x2d46212842117a9 0x10aa5b0c571024d 0x1b4435c84ff00e6))) (q (q (w 0x2d8448286ed1202 0x4745a888f10b36 0x1a8c47686eb01fa 0xb6444382c3022a) (w 0x3fc19c833d1142 0x1b8c212842310b2 0x2c59c8b4f11ca 0xb6600288b90a56)) (q (w 0x23a45a7c5730231 0x2c420e851d01b2 0x14ac59c88e505b2 0x3412005c00b000a) (w 0x2dc45040b189be 0x2c36086c311ca 0x11c2002c52b000a 0x1584395400b88aa)))) (q (q (q (w 0x320464140b78da6 0x1bdc1c8872485b3 0xb8a59cc63d0da2 0x1b4c5b34b6186ea) (w 0x320e31d872a97ab 0x11c42598c8b0029 0x1b9c4824c8b88ea 0x108c37586f70d46)) (q (w 0xbc07e4ce7884a 0x146a674c0d90272 0x5945194cf78972 0x59403a80fa9a0b) (w 0x144424e85129a1f 0x310662085109a23 0x2c2689c29107e9 0x1bb44d240b191ee))) (q (q (w 0x15c468bc9051a2b 0x346e24f86409a33 0x34761d7815507e9 0x6a68fc62f0b69) (w 0x165429584b509be 0x1b2418b82e29a43 0xcf410e4d238586 0x1b4c5ef4d2580ce)) (q (w 0x25aa693c4f717bf 0x374553496b8dc6 0x34ae27b8d298da6 0x103607e840d0201) (w 0x3352696c457092d 0x14744728d2f88ae 0x20c4b44d31800a 0x34d622c84709a67))))))))) (q (q (q (q (q (q (q (q (w 0x254a69bc36716dd 0x1a407e49538da2 0x34ee35787269a73 0x23b25a7c52b169d) (w 0x3482678c63b19e2 0x2cbc3944d218ea6 0x33c630d8cf0965f 0x1cac69ec6a913d9)) (q (w 0xd4c69088fd19e2 0x47c00d855b0696 0x15cc2b78b4f1a02 0xd4e00b88f70a56) (w 0x34da50cca191209 0xd4c0024b4f8d86 0x24021a9cd3111d2 0x34c447483531a32))) (q (q (w 0x33bc4074cf19172 0x38c06e88a119df 0x3f435e8d01817a 0x2c7a68cc06902f6) (w 0x108c51188a10586 0x1a435e86e3084a 0x3f419c80ea963f 0x346458f8d218206)) (q (w 0x3c00b817b00d2 0x346621c846e963f 0x19244d54d3789b2 0x33c458f88ce9a7f) (w 0x34c447483531202 0x203a002c8b9000a 0x5a4418816f1756 0x22e40bd88cf063e)))) (q (q (q (w 0x336c13c868286a7 0x1d4c349862f14aa 0x216427283531202 0x13dc66b435391ee) (w 0x233c68b8900963f 0x16543ac87530e9a 0x2c600d80b09757 0x165437c84df09aa)) (q (w 0x23dc3a9862f0e46 0x13542b680b099b7 0x2c647b859509be 0x233a678c4f71341) (w 0x2c43ac874d1a2e 0x22e41a98cdb1202 0x115c23940b18db2 0x2c21a9c41d00d2))) (q (q (w 0x2d4444340b18bfe 0x17e43028cdb91e2 0x1b8c5a84d178dc6 0x9d459385d49a63) (w 0x29dc34582b904e6 0x292c482874d0cb6 0x20c446787ed0522 0x52c0b4817b02f2)) (q (w 0x34c44788bab110e 0x314a53bc8870642 0x38c0804b2789ca 0x2f260678bc89757) (w 0x87c10d829f03dd 0x2c9c22b8bc9185e 0xcec03d847508e6 0x22e468b8a771a83))))) (q (q (q (q (w 0x2c9a53bc4e5000a 0x17bc478888700f6 0x2c44768a770bc2 0x15bc2b6801a8163) (w 0xc7c0bd88ce94ef 0x33fe00d8cfe964f 0x350e4788d31110d 0x31526a2c15707ed)) (q (w 0x23dc67f4c558c5e 0x32bc5e4847c99ff 0x351e42c833911d6 0x148c6a4c56f19fd) (w 0x2d465a888f09a97 0x1b8c0028d4b1a8e 0x5ec2f788b90162 0x353613a86889a8f))) (q (q (w 0x353e40785491a91 0xdbc5cc85731061 0x155c2ac8901101e 0x221c6a388cf1a96) (w 0x351e47680b11172 0xcec23a8caf1781 0xcec0824bc180f6 0x2f046a5c07b01c6)) (q (w 0x35025e0c4e50c0a 0x2c45e08593000a 0x23fa058cd470c0a 0x2f241a9859380e6) (w 0x1405884e50bfe 0xd4e26c846e8163 0x1a422b8d3714ed 0x17d43018d4291ff)))) (q (q (q (w 0x23dc47f4bc18bba 0x17d43018cda9a6f 0x2f0423a4cdb8bba 0x15b467f4bc1899e) (w 0x11d25e0c8b91782 0x1b8c5e084d919b6 0x2f2420e4bc19172 0x145e0844119b7)) (q (w 0x13ec1a84bc19a6e 0x336e0398cda9a83 0x2f060028d371782 0x240269bc59b0b71) (w 0x23f427b8b6719e6 0x2f0407186db11da 0x33c20e4d438162 0x29da6a3c03f13da))) (q (q (w 0x1074034845706a6 0xd4e47b80df019e 0xbb40814a779a8e 0x1274391872b0b22) (w 0x29dc22386af093e 0x107403486d506a6 0x2f046a180cf01be 0x23b42f586bf17de)) (q (w 0xbb605888fd1782 0xc841748b271565 0xebc5cb42e9862a 0x5e441888cf0fda) (w 0x29de0a5816902f6 0x1407e806919b5 0x23f445c82e914ee 0x2c61768d430162)))))) (q (q (q (q (q (w 0x2c62174c05d01f9 0x15b46a442ed8da2 0x2c661d883ee94ef 0x338a593c605110d) (w 0x24125e0c4250846 0x240467f8bc10aea 0x1b8c2a985450aa2 0x233a5f7c6c30586)) (q (w 0x5bc0bd880f1a1a 0x2404556880e99b7 0x353a671c5570ab2 0x23946718901155a) (w 0x350e161831b17de 0x338c6a185471a91 0xc6c1618bef11ca 0x338e1b38b9897df))) (q (q (w 0x2dbc1ab8ce70e55 0x2f424f86c30586 0x24043698b670a1a 0x20c44828cff12c2) (w 0x13dc2b985710ada 0x2c42b788a117de 0x3746774d439172 0x1cc2374cef817a)) (q (w 0x352622a85d89a8f 0x23f432488f10bfa 0x40c3ab8753067e 0x7043238cdb0b2a) (w 0xc6c3718a610e72 0x20c44b089010786 0x13642b889050ae6 0x2fbc6a188e514ee)))) (q (q (q (w 0x2c645c80b11142 0x47427f899716a1 0x1a40398887083a 0x22e437180b100f6) (w 0x4761d883028163 0xb825a8c0d10839 0x3845a84bef86d2 0x336e04180a896a3)) (q (w 0xbb26a1c3990d25 0x1a2a6a7c6f70732 0x12dc342468b89a2 0x10f42364d518d1a) (w 0x354e22784d10bfe 0x345a6aac1930b6d 0x56c1f84d178bba 0x356603d8baa9aaf))) (q (q (w 0x356e03484b508dd 0x33da241c0690905 0x157467f8d5d89ee 0x2e8c1fb4d5f8a96) (w 0xcec0a58287119e 0x40407e8219067a 0x221c67f807b0a9a 0x34c40c98cf70382)) (q (w 0x17842d48d1716ae 0x33cc47e899711e2 0x10841a88d1111da 0x1af445c8425083e) (w 0x2e8e27b8d5f1202 0x240435e8d011171 0x115c20e4d019abe 0x345e002851b0176))))) (q (q (q (q (w 0x2d5c2e3819f14f5 0x2f0435185a90de2 0x108c23b84210bc2 0x109420f88f510aa) (w 0xb0c3718cf30d7a 0x17e400544239172 0x345c039842311e2 0x141c67988a111fa)) (q (w 0x2e8c47686ab0db6 0x240427b8d0106a2 0x1c420e44239abe 0x145e4447780ce) (w 0x1423b8100800b 0xc6c44388a101c6 0x22e421183150642 0x1605888e919d6))) (q (q (w 0x2392211c0b1024d 0x108e002842319e2 0x144421f86ab1a2d 0x11de27b80050a1e) (w 0x147447286bd19dd 0x240445c84231142 0x239423b80b111d2 0x108e05888e90a3a)) (q (w 0x109420f85e10b49 0x15ec51d890488ef 0x87c0e0833d119e 0x19ec33f8cff0bb2) (w 0x1ec22a8c5309a2 0x17742f588fd0c6a 0x169444388f10326 0x107c08a84770b56)))) (q (q (q (w 0xb0c35f8423084a 0x107e30d88b90636 0x274a23bc15507e1 0x147447285078da6) (w 0x23a41ab8b6f017a 0x22e400284230162 0x16ac676872a8b57 0x2c44748ce7000a)) (q (w 0x107c45c84230586 0x38c4e9441f8d7e 0x228436a8ceb0b57 0x2c447488ed083e) (w 0x239220fc423000a 0x2c4474851d163e 0x108c20f86d1000a 0x2b242418470800b))) (q (q (w 0x23dc42c8c4719fe 0x2ec0688cea8163 0x29dc20e88e905aa 0x2c427e89ed0a56) (w 0x2e0c2c240b1800a 0x40c56e81450352 0x11ec47b8859061a 0xc4a20fc00508fe)) (q (w 0x2e5c0f58423874a 0x233c0db815d044e 0xc54199832f066a 0x107416a84ff083e) (w 0x23f43f688e90b6e 0x136424d845708aa 0x11d423884db09ba 0x30e2058c0b1000a))))))) (q (q (q (q (q (q (w 0xa440ae83f5074a 0x20c46818904883f 0x107c47485730ae2 0xc5419988cf0522) (w 0x265c4788add0bd2 0x1fb420e82d509fe 0x1ec03b8069110e 0x2c600280b100ba)) (q (w 0x1fb220fc4d914ed 0x292c47e829109d2 0x2414418864902aa 0x17a42e3857b0afa) (w 0x120e21286e10842 0x23f433dc15d172d 0x22e663a84db0fda 0x1ac43558c8b1201))) (q (q (w 0xfdc189835706d2 0x1fb44b883a502ba 0x33fc63a84db1172 0x17a42e581c10906) (w 0xcd446788a1110e 0x108418a8333065e 0x23c4370842511ee 0x12cc20f88e908aa)) (q (w 0x14039847508e2 0x4040708cea8907 0x11d420f88e90906 0xc3a058c0b100e6) (w 0x139423a441f85aa 0x12ce0ad89028907 0x350245cc36707e1 0x1a408148f581a2)))) (q (q (q (w 0x10842b88a1893a7 0x49c47886e1084a 0x17d42ff88fd0bba 0x27b4070841c824f) (w 0x239427b88f50a26 0x2392212c0b1024e 0x2c421286d7024e 0x49e1d283ee8163)) (q (w 0x221a212c7530d25 0xcd44508693822a 0x2b7250cc005065e 0x144c08086ab00f6) (w 0x13dc4f6899716a2 0x2864002851d11ca 0xc4253dc0b111da 0x1ec3494ba387a6))) (q (q (w 0x120c5e0c0b111da 0x33cc47e8a7b11d2 0x40a61cc0b111da 0x2c9c47e4c759782) (w 0x203c4818cf30522 0x5e40b788cf0fda 0x2f04081814b02f6 0x2c44768a7b11d2)) (q (w 0xcd434947ed9872 0x2c447680050fda 0x2bfc5b58b2e8d27 0x21640bd83330eae) (w 0x2e123f6c00511ee 0x233c4078aff86ce 0x23a40a5817b02de 0x221c19a8c7514f6))))) (q (q (q (q (w 0x241405888ed022a 0x23a42b988310ae2 0x2bba08ac00514f6 0xc94467817b0eae) (w 0x23a453b86931202 0x143208ac11514f6 0xc3a349c5530da6 0x1b6c17b4b2783ba)) (q (w 0xd4c5224bc181c6 0x22841978a7b11d2 0x265a61cc005022a 0x4040f588fb0d52) (w 0xd4c65a830f167e 0xb3453d88e90162 0x1408a88a1065e 0x119456440b19872))) (q (q (w 0x45665a8101185e 0x274c0dd817b158d 0x23fc2b8857303b6 0x10408a80cf185e) (w 0xc3c4ac80b111ee 0xbca08ac005059a 0x274c354817b1686 0xb344f685710ae6)) (q (w 0xd401f810086a7 0x23ee2328100806b 0xd420e8ac9019e 0x2c4002811506a6) (w 0x107447d8ac8822b 0x1ca21a9c0b1006a 0x40c1f28591068e 0x2bd448084650fda)))) (q (q (q (w 0x2d4406688e5101e 0x29dc24e849f06a6 0x15c42b9827b120a 0xb54564830d061e) (w 0xd408a88a1083a 0x24121a9c0b1000a 0xc941b38571170a 0x5bc41888cf101e)) (q (w 0x40c4bc814b02f6 0x14c65e441d9142 0xd4c20e87ed80a2 0x240a08ac115000a) (w 0x10e44b143538522 0xcd444380b114ee 0x1408a832f1142 0x2d4450c8100822b))) (q (q (w 0x146c4f688ed08ca 0x147447284f7087a 0x2c6058811511d2 0xfba08ac47f0b09) (w 0x5345c6441d850e 0xb3436c82f6901f 0x23b603d81029063 0x2ea4b1c16f01f5)) (q (w 0xda41f84a198226 0x5400f87d294ef 0x1f4a53dc9110036 0x1f4a5a1c0cf01be) (w 0xbca5a8c0cd01b2 0x26c25c6c1ad059e 0x142422349b1853a 0x1040db4c39807e)))))) (q (q (q (q (q (w 0x87c139821a98eb 0x742177ca5505de 0x322e2e385cb04d6 0x32d60ae81550fbd) (w 0x339e26784d90035 0x8e2675c3db0ecd 0x546384ced868e 0xccc1884c71927e)) (q (w 0x31c202ac05519df 0xb8a679c55f0a9a 0x1b5c58f48f391e6 0x33fe06782fa963f) (w 0x2a3a516c6ed1459 0x15444cd4d0181be 0x345e12287129337 0x34c614284c10cd1))) (q (q (w 0x345e1b98d1705c1 0x1b240c1818717dd 0x358630e8be89abf 0x8042e84d6390ca) (w 0xb341878bc109ee 0x358c43a45d1865e 0x359e57288689acb 0x6142ff85f510ea)) (q (w 0x2b726b4c5dd0312 0x187443a86050bf2 0xb346b4886517d2 0x177435184ef065e) (w 0x1af436f81890dda 0xf6c1854d69830e 0x60417b8a8f0402 0x35ae19682cd10de)))) (q (q (q (w 0xdbc6b6c14d07e1 0x10bc224846e9adf 0x21a42d486e10b96 0x17fc2fc84e910ca) (w 0xa4402e88750fc2 0x6145e381f90526 0xca42ee81890306 0x21d41498bc69ae3)) (q (w 0x35c635e8d709ae7 0x211430186051ac9 0x359635e85dd1ae2 0x21f46b28a1310a1) (w 0x17f46b34d659ad2 0x1b7c2ee8189030a 0x26de4db830c9ad3 0x17462e8851d10b9))) (q (q (w 0x37c6b8c9c70f85 0x1b541668d6b019e 0x35ae1968d6510f2 0x18431587bb0ef1) (w 0x21945f485a90926 0x310c1768c448ef3 0x6043a38b5b167a 0x1bdc36a82cd10de)) (q (w 0x2cf614a8bc68f77 0x6040d2820d1615 0x1d5c1c6832b10de 0x21e460c85d110c2) (w 0x5ec6334b0b9aca 0xa843f08b3d10ea 0xff443781810eae 0x17741958b0b108a))))) (q (q (q (q (w 0x17444308d6510f2 0x21a464f86888543 0x1c00187789617 0x88611081890306) (w 0x88431785f31615 0x13ac28b885d0d82 0x7e414382910fc2 0x1eec43e86df178e)) (q (w 0x6040c2866f0ea6 0x1b542ee81890306 0x17444308d6510f2 0x35cc0f882a110a2) (w 0xcbc15088510bba 0x6240c28d668443 0x21f443a86df0bba 0x145e11088451ad6))) (q (q (w 0x1de619680df1735 0xb343ddc0cf1ae1 0x8844228779065a 0x2e12585cd6510f2) (w 0x145c5818825029a 0x200c1ab8a550c0a 0x21f458589f505ea 0x884422832d1ad6)) (q (w 0x1b54166886f0302 0xa844288d6510f2 0x83e10781008443 0xc5436a82cd05ee) (w 0x174443083fd108a 0x1eec1108d6510f2 0xc541fe88450ef2 0x21e42e888610442)))) (q (q (q (w 0x33b2110c2cd1aca 0x1c4178821f0496 0xa8643781810356 0xe84125807b043d) (w 0x1b545448a8b068e 0x21bc0c082f705e2 0xb344ac8b3f0442 0x1aa405d4517865a)) (q (w 0x8e41e4834d14ce 0x1f0c28b81a516a6 0x88443781810542 0xc3c0ed8959167e) (w 0x1f0a150c32d059a 0xa8428bc0cf01be 0xcb4166830f03b6 0x174630e8bb48543))) (q (q (w 0x2cfa3bcc4e50d0d 0x13dc1a847bb865e 0x2c2e2cd8c249607 0x112422a8b5710d1) (w 0x2bcc0f54b3d830a 0x1a418787c31737 0xa84166832f00e6 0x2b5c63b42a18f76)) (q (w 0x40428b80e301be 0xa8411082cd065e 0x217428e88608443 0x2f1e28b80e311fe) (w 0x884437832f0202 0x1fb408142218542 0xd3c17682bc8543 0x8e4033806315aa)))))))) (q (q (q (q (q (q (q (w 0x37c3f782751a42 0x105428b80e301b6 0x5ec17d841b19fe 0x60419c838d0eae) (w 0x28ea13ac6d510de 0xbee0c38185063e 0x9d4428857110fa 0x16aa13ac221109a)) (q (w 0xbda1a7c6d50aa6 0x1ec17745178d6e 0x18bc2da86a71652 0x6b436a886f0302) (w 0x6c00f87c285df 0x85a60cc0150d4f 0x2e3411c89b103b2 0x21144348337035a))) (q (q (w 0x18f443a85f10bca 0x1b5443781810c5e 0xf2a621c5dd071a 0x59c20d84150fde) (w 0xf2e1c6886f0302 0x1fbe1e1896b1701 0x20924b5c65b0ecd 0x2e061d7887d0b06)) (q (w 0xce44288cdf1476 0x1b8c0c38185062a 0x2192622c221109a 0x1a9a177c5e105de) (w 0x349c639854b0afe 0x21bc28e885d0b56 0x16ae13a88610daa 0x327e28e8c3510b9)))) (q (q (q (w 0x211428e8d5910b9 0x33b6110884d0642 0xf0c42883cb1049 0x3114110884d05f6) (w 0xf2c2d5887c8797 0x88442686e319be 0x9d467688608797 0x1caa1e5c3cb188a)) (q (w 0x2caa622c61b06ae 0x1f0a595c1ad0c06 0x166c6114ced89fe 0xcdc6218b2a99ff) (w 0x17c42f5884510ca 0x1b541c6875510ea 0xbbc4344b2b8796 0xf2c2d58c9f0ec2))) (q (q (w 0x218419d8b2b0bba 0x17a443442ef84ea 0x21841778845193e 0x1afc2d442ef84ea) (w 0x2cb4217843d10ca 0x6240c1851d10ba 0x9d6177827510c2 0xbbe0c4818515c9)) (q (w 0x1b8c17d8b8119bd 0xbee110884d063e 0x21f21e5cc9f10c1 0x15cc412857112c2) (w 0x9d443c8221109a 0x12f400d43cb8796 0x21942f58d608b57 0x1740814ae58d7a))))) (q (q (q (q (w 0x5ec0718ab29657 0x2d7627d8b5c9703 0x2e32572cae510e9 0x310e19b86d906fa) (w 0x217428e8b1310c1 0x2f1c17d88511606 0xbec428833910de 0x1bbc27886a285f7)) (q (w 0x217422687af0f2e 0x21540038187165a 0x10bc5f4862510da 0x21e435e81830b52) (w 0x172c2e484b104ea 0x88442686e30312 0x21a417d88650bc2 0x200a110c1850796))) (q (q (w 0x2f406e82e706ea 0x21243648183030e 0x189421a42758442 0x60c00185a90b4e) (w 0x88442486c90312 0xf2e19e8ab285f7 0x1e9c17d85ef108a 0x2c5417280cb0efa)) (q (w 0xdd4428880302da 0x24001818706d2 0x88442486c90306 0x2912001c85d04ea) (w 0x1b24170831504ea 0x61c0c182211092 0x2419388448013 0xd44432800305c2)))) (q (q (q (w 0x21243648183030e 0x2642e82750442 0xc3c03882d50f85 0x13c61748c0a85f7) (w 0x88442486c91ac5 0x1b5c21e85148efb 0x166c2af8a508f4f 0x219436b843d0f4e)) (q (w 0x21d42f285eb10d2 0x357a42ac5dd10de 0x21b61108849064a 0x87a345c6610d15) (w 0x1f0c11c8071034e 0xb4c0ed81d51362 0x604186831105aa 0xb9a528c3d310de))) (q (q (w 0x60c0c38375018a 0xb9e11088490d92 0x2812539ca731361 0xc941724a0586ae) (w 0x129c12c86409627 0x60c0c38b1284b3 0xb9258ac2211092 0x1c9a5e3c183030e)) (q (w 0x2f455c4c9f8ab6 0x34863318b6a9573 0x2d9a6acc07b01f9 0x2d9e36985531a76) (w 0x5ec69dc4b50b29 0xd9c24f88510036 0x1be43e188030d26 0x38406e80d10d5e)))))) (q (q (q (q (q (w 0xd5c5b38cd90e4e 0x1b4c110884910de 0x3443e14b678aa6 0xbba6afc0e119b3) (w 0x4326b0c8690bca 0xf4c5e1410d85a6 0xbbc323887d1ac7 0x35960c481850b92)) (q (w 0x77410e8d2505f5 0x200a17dc2b30bf6 0x2b722fdc0bd154e 0x146a553c6a90d56) (w 0x265c43448fb91f6 0x33a43534d258bc2 0x21bc2ad816f0ada 0x146c6928b3c8d4f))) (q (q (w 0x349636888650d52 0x2d5a60cc86f1831 0x77465e4b578bc2 0x359459e88691acf) (w 0x264e2cd89929ad7 0x21944c98d6510d1 0x294443e86df1ad6 0xc9c422832510a2)) (q (w 0x212418d884d062a 0x264c4344d6b8442 0x35ac2f585e510ca 0xc9c18d8845109a) (w 0x11c24c9c2211092 0x16aa6b5c44100e6 0x2c444cb849709fa 0x174c6b58af30f86)))) (q (q (q (w 0x16ae437859b08aa 0x6c2bd82ef10f9 0x1a42398497096a 0x1794370886f08ae) (w 0xbba6b8c5ab10d2 0x146a177c5e50dc2 0x172c2248d6b19da 0x17943708189030a)) (q (w 0x33b62d588691ae2 0x17403d8c0b1089 0x15fc60c84971ad7 0x21942f58b3d0af6) (w 0x264c177887d19da 0x13f425a8c18967b 0x35ac2398497132e 0x17ac59e886908aa))) (q (q (w 0x264e4c98ced10ca 0x5bc2b78b2f0d4d 0x217406288030ab6 0xb841ab82e516ce) (w 0x88442486c30306 0xf3c33546a7830e 0xc3c188845b12ca 0x21d24b2c1dd197a)) (q (w 0x12dc33649939326 0x18dc59ec6850d1a 0x6041e783c90472 0x7545b54b6790de) (w 0xbec5b384130622 0x21344288a510566 0xc9c18d8325108a 0x21244378181062a))))) (q (q (q (q (w 0x23ec28942fb8442 0x2f4062885d09ee 0x23ee19982211092 0x16ae2f785ab10c9) (w 0x5b440188fb05c9 0x6040c383330702 0x2124361818310de 0x264c17d8d250442)) (q (w 0x20940b384f08703 0x25ac43e84f18786 0x23ee3718cdf074a 0x16ac47d80bd05c9) (w 0x21243618183030e 0x21344c982fb0442 0x12e400f48fb8702 0x34442a587c30a36))) (q (q (w 0x19c03884f70a22 0x2f4062810110ba 0xacc51488031322 0x21bc47d8845067a) (w 0x349411088490306 0x1f0e1c0884d1326 0xcf447dc0bd1489 0x88442481831322)) (q (w 0x2f1a528c381109a 0x2d9e11088490d86 0x2dac60c863517f9 0x1d9c33186610af6) (w 0x13c2330c86f0302 0x198443e44f18bd2 0x2d9c05e83a509e2 0x21a4528884514c2)))) (q (q (q (w 0xe0442686e30f86 0x34941108849030a 0x21721c0c99305f6 0x2184401851d1a56) (w 0x61c17086a706ce 0x88442486c30306 0x264c17d838110a2 0x21440b6841685f7)) (q (w 0xe941ab828707d6 0x21243618be88703 0x17f442243eb8442 0x13c61108849064e) (w 0x265c1f586af15e1 0xb8469283570bea 0x21243618183030e 0xbec27885dd0442))) (q (q (w 0x19862b0850689e3 0x128c2bd857f1831 0xb841ab8727133e 0x21243618183030e) (w 0xbbc43e86f70442 0x349443a84f110d2 0x1f0e2ab8b2e8d4f 0xc944268d6510a1)) (q (w 0x21a437086a70636 0x884424887509e2 0x2f52278c2fb0bba 0x17e443446a789ee) (w 0x264e27882fb0dc2 0x1f2425887ad0899 0x124c60085cb0b92 0xfac43481f70b52))))))) (q (q (q (q (q (q (w 0x17fc2fc884510ca 0x60c00381850c0a 0x88442486c30312 0x13c433782fb0bba) (w 0x2112003c8791326 0x212400383270c0a 0x21e427882fb0442 0x337a0c4c86d000f)) (q (w 0x291c40142fb8702 0x221f5c1750703 0x2192004c85d09ee 0xb8413a800306a2) (w 0x21243618183030e 0xe42e84f70442 0x306213ac0070a3a 0x3062278c5510a8a))) (q (q (w 0x15bc2ca856d09be 0x30642ac83808f5b 0x61c2b787ad0ada 0x88442486c30306) (w 0xfac13a8861000e 0x60c0c3827510c2 0x1c11088490d86 0x217213ac18910a2)) (q (w 0x21f4278880315ea 0x15c42b787ad15d2 0x1c437818102f6 0xacc18d884d062a) (w 0x212413a8327108a 0xe060c488510442 0x87c080803d19b1 0x13dc302807b13da)))) (q (q (q (w 0xe04430851d10ba 0xc5419388450566 0x21240c4885104ea 0x357c08042758442) (w 0x211418a807b13da 0x88442484f7064e 0x2ba41bf8a728703 0x200c0b683eb8d3a)) (q (w 0x21441c0885d05ce 0xc6c1928845109a 0x21bc0c08315064e 0xe0600382211092) (w 0xfae437818107d5 0x1b8c66f8b3305c1 0x60c0c383eb109a 0xfae11088490d86))) (q (q (w 0xb8414383570835 0x61c0c285f103ee 0x88442486c30306 0x275a278c27510ea) (w 0x1b7c426887d0666 0xfac42247ad8dc6 0x7da1f5c16d09e2 0x211442685f105f6)) (q (w 0x1eb41f5833d0666 0x6140b682e106ae 0x2ab440186c30306 0x884424827510ea) (w 0x6244288381030e 0x1c1c08003000e 0x214443688788007 0x6261778868800f))))) (q (q (q (q (w 0xc3aa887512ca 0x358213ac3310e5e 0x1b7c397887512ca 0x147400442ef8662) (w 0x21e4177875910c2 0x21d2004c00304ea 0x9d600187551ad2 0xc2c386050eb5)) (q (w 0x2b92177c2750e5e 0x62217dc0030eb2 0x9d443c82fb0bee 0xbbc430875910ea) (w 0x17ea004c0090006 0x60c4c841898da6 0x8844248009109a 0xf0c322882484eb))) (q (q (w 0x213418d86df19be 0x2f411088490012 0xcd4522400984ea 0x61c0c28a3b109a) (w 0x21240048851064a 0xc9417280bd0442 0x60c0c3800910a2 0x2611088490d86)) (q (w 0x21843a48751000d 0x21443a58878800f 0x200c42e8b1505ce 0x40405e80d901c2) (w 0xb540ed847d00e2 0x15fc18683111832 0x60419a87410af6 0xc11088490d86)))) (q (q (q (w 0x1a0c0c00910fa 0x2443e80030a3a 0xb941b38188800f 0x1b0c0c1818705c2) (w 0x21240c0884d0636 0x1c42e84f70442 0x21f4001874b10a2 0x21543be41898012)) (q (w 0x1c42e84f706a2 0xdd440182e5017a 0x604426831b05c2 0x21240c386c30306) (w 0x21443a788750442 0xc0c4887910da 0x21a2003c00910fa 0x21142ee85e90b56))) (q (q (w 0x5ac3f04009800e 0x21441b382911006 0x6140fb840d01fa 0x2f4605805d05c2) (w 0x2114193800305ca 0x21240c386c3000e 0xe00481830442 0x2ce2003c49d1871)) (q (w 0x1d1c4b540098e96 0x60e0718b428303 0x309a0c2c5e1186d 0x1b5c66b41878bc2) (w 0x8863688c548313 0x2e3213ac7471a9d 0x1b9c5ec42e78db2 0xbee2f38bba85df)))))) (q (q (q (q (q (w 0x23421c0c5df1435 0x178460943eb8d9a 0x13c600e8b5c881b 0x28b22d5c6730f25) (w 0x1b9c5ff45df8d92 0x191618f8c508bf7 0x315a339c6cd1175 0x178c4fd475b8daa)) (q (w 0x98e11e82628efb 0x118a2d0c7070b41 0x178c62747078652 0xe0637283808f27) (w 0x2b023d6c6c316dd 0x1b1413147e18902 0x11c401f8c7684c7 0x17a42f789269007))) (q (q (w 0x21160cd8990904b 0x2b2428d8a251749 0x66c36685a89093 0x156c6a1484d8b32) (w 0x215600f8c5890a3 0x4e2426c5e11099 0x2176394825984b2 0xd0c056804b149d)) (q (w 0x7dc17282e104c2 0x1ba41618a61060a 0xb82430c0030392 0xb0c43081f7047e) (w 0x9417248618392 0xbf400282c310c2 0x178c366886183f2 0x18340cd85990392)))) (q (q (q (w 0x188432c48658f26 0xc3e8860d0f2a 0x21a60d082e48fa3 0x1ca2436c1c90609) (w 0x2a142e4486f893e 0x30ca132c26504c2 0xe5c39448759256 0x1a8458948798c6e)) (q (w 0xcec65446918d22 0x146c25c89f290fb 0x23462f7889a9177 0x259600b800f01d5) (w 0x3fa4b5c0df1971 0x331c5e04993819e 0x4124ebc0e30db6 0x1c408049f382f6))) (q (q (w 0x2c1250dc33901c6 0x15a428a4a258a7a 0x145623e8489084e 0x28b636f86e31199) (w 0x852523c61d19b9 0x296c4ec4a4f83ae 0x296e07180fe94a3 0x412539c0670201)) (q (w 0x872105c4070416 0x38c19c820b00f6 0x26c452782388417 0x310428a848b00ce) (w 0xe2c0c786b705a2 0xbdc1c4838d06fa 0xce407186db05e2 0x7fc08043899436))))) (q (q (q (q (w 0x7fe1c4833901c6 0xb442898a73084d 0x38c36d82f50d6e 0xe240c58a1b0672) (w 0x1454107820a8a2b 0xce4071838903fe 0x1f7c0ac880083ff 0x53c0a987dc82b3)) (q (w 0x7c3f1415382b2 0x5663fc801b002a 0x3c2105c55b0e55 0x83e18183010092) (w 0x169c24986211389 0x32321c4c0030b52 0x118a032c00f00ca 0x145618a83fd11da))) (q (q (w 0x23e250dc00315b1 0xc5dc48f98006 0x1d960018764949f 0x1dca006c0030019) (w 0xc3b447738006 0x1dbe001876e8ed3 0x1e6a3ccc0030f31 0xc3ca479b8006)) (q (w 0x1db6001876c8f2b 0x8923c8c0030f21 0xc4e242258006 0x29ce0018c48938b) (w 0xdea14dc0030535 0xc3d5437b8006 0x2a160018c1a8f57 0x2a52001c00311e5)))) (w 0x34ac40c46998d32 0x11e7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,157908631861047200754963323571790759903236),(2,1491011),(3,125359158239381),(4,1148557008569901229),(5,127558852575368),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,13221953669),(37,4353900032388126400519),(42,7600927857562304512143),(50,68916594074382001775976583),(55,112713230590085),(62,8117414157133615865989),(72,38884340957047103400135936313234882695),(73,1035927981128999046),(88,67),(91,9335178530960543547549),(92,9445872506202152771741),(100,10738630789),(105,99516473909395),(115,9003002017000365400221),(116,117112082702469),(132,46857112421804709273961526338311651346),(134,75564874335441879613825181),(138,1144037464480522398),(142,38387748497130637547159574),(147,860223266982658096),(148,106115221414036),(160,9445881522748330090677),(164,7010483411371183726734),(169,711654512695975969),(172,981897982155816976),(192,1148557009375518910),(193,99515802632276),(194,60480052568102),(195,56631627014151),(196,125908847075538),(209,10773348923201055662084),(219,810742502202318980),(220,1026919682631073957),(221,1026915284316102788),(222,1026919682362613892),(223,1026919682631049348),(232,10846928735012546469894),(233,10847144907794660253702),(243,819750800968704134),(244,1035927981531660455),(245,1035923583082487942),(246,1144052860663316666),(247,1035927981531652230),(255,1008923427472842921),(261,76473782561670216627486877),(263,688330327441998561363609501714),(272,9445872508951535780027),(274,1806001728584532012),(300,594282856124500891624589729940),(305,563007134804353069),(306,292185285142941236237894541350),(308,4353683833214512521231),(310,120960574922900),(314,9408979020804116619421),(318,113260906135695),(333,277330607695589446404865884176),(336,101167351988359),(341,37783101282014371540017193),(364,8560316187478465282246),(367,270246767524872212),(371,8449455565305607004329),(372,10738630665),(374,9445872513900143747260),(375,69826370789407),(376,846777897163456660),(381,4685981958111746252841),(383,279253966913847318),(387,1098995421160382485),(423,139103322153141),(424,125908377288852),(425,2398315442904628437009),(445,307041168527758110209454997532),(447,8633945525139679756445),(448,572019281996062790),(451,9335106447525364908189),(452,1293597046759004971236982133828322460260745252),(478,572024230804676639),(485,106114214789268),(486,9408893426020367302818),(490,106115221414024),(493,9408893424920318804130),(501,3984965149812410720297),(505,851216067862069280),(510,15099961385),(518,59380540940324),(526,797172872333721656),(527,101167352037523),(529,100617260679231),(530,9335137994716412084412),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(538,1459212463857246212),(547,1026937276964839556),(549,3837386691974577709063),(550,179225630400518),(552,1071984270166999247),(561,11274756136),(571,3578961118364319547423),(572,15053020595190753755202),(574,923326993851793540),(577,1085495068646211720),(580,986377388634980484),(582,119860593524899),(587,127557107761288),(598,4353900032388126875727),(601,436884901540003869),(605,1144046262788087982),(632,959367887847751827),(634,1801489334609272850),(643,139102986608788),(647,120960574849172),(650,15100805177),(651,9002961468658854166676),(691,1135030266232471708),(693,959375034069352613),(711,9335178535359395365025),(713,132506520920197),(718,15436906723),(720,309520677154868823049275588645),(725,37480722203630075017445425),(731,1062977070777794724),(734,11601851321933478112127283614826985679610540244996),(744,4612194982366664163364),(751,572025878662783005),(765,571987942693019695),(788,13429734148748914294828),(789,13429788193594314162220),(790,13429788191944442740780),(800,1080994217999302828),(801,1135039063399170220),(802,292768064330965014),(811,13503521126143398363182),(812,13503584177088541343790),(816,139102516387988),(819,1144046262788341966),(820,1080995317645164718),(821,1144046262788145326),(822,1144045712428351662),(825,32644834507256671550906388),(827,508967237945262128),(829,4169401045560502714385),(837,9445881516150992003248),(840,445892100794646548),(841,1139534415078768836),(843,8523505726),(844,8523333683),(846,9445602261634725044384),(851,139103322153108),(894,77077913403061505019486370),(895,1144045712428294318),(897,4612172464368527114300),(899,11274821689),(916,1153060608667254972),(918,9002880406064584867988),(924,8523726910),(925,463926292258414633),(926,4685968447862754295870),(941,5192923331761462141452026243301538),(946,1751936540138848260),(947,1153061709319880894),(948,1787965337157812228),(949,563017029335293981),(950,1751958533056086060),(951,1823994134176776196),(952,3318039),(953,1842008532686258180),(954,945855437886095507),(956,8892402629997261234352),(958,4280108551392136077348),(960,1153060608666992819),(961,3350807),(964,3252517),(967,3252519),(968,1769972931565568044),(969,495452590638030889),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,1842030525603495980),(979,1031445275242807444),(980,3318085),(981,3099395315889445421062),(982,32989040254996),(984,3318087),(986,14794766178158820032578),(987,14942340130748496445506),(988,14610298737421724516418),(989,12282405039),(990,3318105),(991,129202415255684),(993,9445872500153832145056),(994,80273342496875),(995,756685010740740136),(997,1026900988382969956),(1000,980486596373007170792585642030),(1001,954843394345042004),(1003,864771401797632064),(1004,1134987379439861884),(1005,1143994578694602878),(1008,9408924972109419520162),(1009,657604719426961424),(1013,8855301925678172479529),(1014,101167351799943),(1015,571987942692872214),(1025,8560316187477793742984),(1031,571992890360979485),(1032,1080944183911415920),(1042,126459138875433),(1048,8449437548707872800916),(1049,711649014467035166),(1058,454893802491289620),(1060,7305739416137075032118),(1062,463926291520200745),(1063,819735405523927094),(1064,77380587593330983592960157),(1066,8634058124478226407589),(1067,1035908187637710950),(1069,1008886589873487968),(1070,5192923328738667914020240177209492),(1072,157908632631885241230937169340822083387428),(1074,3800484173536549052457),(1076,35062575263357854942396421),(1078,35667111960142563879755798),(1079,9445872497405053149372),(1082,1026940575633997924),(1084,9445872508950931742893),(1086,9002857884217955917981),(1092,810728206269186100),(1105,572019281996062758),(1116,2398355983549021290525),(1117,1144037464748572827),(1128,1144006672785416293),(1139,31435797858561011640344617),(1141,132506655137927),(1142,12349415584),(1143,1134992872366907445),(1145,1139537163856953372),(1146,15369674899),(1148,157908631861047200754963323571792169304070),(1149,12349415445),(1151,128658230222983),(1153,292763116058705949),(1155,9002857885867424759941),(1191,2398346976349900767263),(1192,2398346976349900759069),(1193,9445872513900143747292),(1194,1080990366620786742),(1195,116011228913830),(1196,104465954169013),(1197,6936804533563372576901),(1198,69827377938494),(1199,572025880072085535),(1200,69827377422367),(1201,1013411081765421192),(1202,954862087519248519),(1203,4686022498755535495230),(1204,544759509646406076895413289100),(1205,828761847977091205),(1206,4353710855362368151574),(1207,9445881522748330311893),(1208,1080943079768596521),(1209,572025879938170940),(1210,1098995421160833157),(1211,8744711522236567945300),(1212,123707407458440),(1213,101709120962600),(1214,4353927054535982620742),(1215,9408979022452780179644),(1216,140200014946463),(1217,106113677393950),(1218,6789014361455290810398),(1219,1148557007965921461),(1220,91268995678343),(1221,9261364533069014925476),(1222,76473561187228334476247236),(1223,101709120978984),(1224,30240126828564),(1225,101167217770643),(1226,127558852821158),(1227,1892562),(1228,69827377938542),(1229,1099002018432434381),(1230,572025880072536126),(1231,9445881522748867313852),(1232,120960574963893),(1233,6863004042621361627236),(1234,69827176177719),(1235,1026943867390058592),(1236,414377900465750036),(1237,69827377872958),(1238,869283249371987996),(1239,81919253839900),(1240,8633945523490613698722),(1241,7822288786995836600404),(1242,1153054010859290784),(1243,55617340012280391290716192),(1244,6161743979463638966322),(1245,1144013821154672724),(1246,1143996227424780340),(1247,8523825214),(1248,1080945831702069300),(1249,115460801347636),(1250,262470492037476332793191841836),(1251,828762948696875143),(1252,109412279795844),(1253,9445872513898734330044),(1254,9445872513898734166197),(1255,810736454149341236),(1256,2007238),(1257,12349341831),(1258,104465954168979),(1259,68916630859771112412479620),(1260,563017031214735420),(1261,9445872513899069612189),(1262,959367886975270952),(1263,292768064196706336),(1264,87421711712392),(1265,1139527817807241364),(1266,1053947328648847525),(1267,101712006660136),(1268,9445872508950931939516),(1269,9445872508949925167261),(1270,1720455),(1271,117111746961555),(1272,4685765759488022151200),(1273,1013416031379685512),(1274,9334881264245931221140),(1275,810736450055700532),(1276,954851638131720256),(1277,4280113056093489889316),(1278,88521222914112),(1279,37783101295547711215902773),(1280,88521222914078),(1281,1044936279962443912),(1282,1153060607592603709),(1283,69826907955262),(1284,77380587593335931865440464),(1285,116010826260646),(1286,950362887817699492),(1287,77380587633871626576699580),(1288,69826572509246),(1289,140200686051509),(1290,77379886544987041975279776),(1291,9445872513899808129203),(1292,8080619758073603588243),(1293,314470321470415540720478142508),(1294,8560158544446727987336),(1295,77380587593332631719485609),(1296,828761847977189512),(1297,106115020071048),(1298,572025878662840349),(1299,8892199939422498898056),(1300,9445872482560236716189),(1301,4612235521359775965213),(1302,17047142519),(1303,3726512549656854339604),(1304,117111746961556),(1305,10738630801),(1306,436899746758762513),(1307,12349341841),(1308,2398346976349900898335),(1309,4685765759488022167590),(1310,69521056619354309393874973),(1311,12349145109),(1312,828750302903599237),(1313,1044961022799683748),(1314,12349415572),(1315,4612208498113482891300),(1316,6087893949474945703974),(1317,4685765759487552258079),(1318,4685909879623967440927),(1319,2150190453584585897409895756611588),(1320,309520072839564499570345345060),(1321,129204830543913),(1322,9335106447525834768546),(1323,4612235521360111607837),(1324,4279914871868275204132),(1325,117110337872032),(1326,76473561146694288360972484),(1327,1139544861311459475),(1328,4353710855362368151590),(1329,4353724369459785146406),(1330,571992890495377446),(1331,5152336224795940379199812685545620),(1332,1044949475913769093),(1333,31435797804513967284232230),(1334,34155880898646882927321126),(1335,572025879938302044),(1336,5132053807939250390002940544860292),(1337,14905446628855839596585),(1338,8855464076159572877366),(1339,4611978786491785977888),(1340,9445602263833815408807),(1341,981901280825409620),(1342,9002857885867559002276),(1343,129204898652212),(1344,70730683680981960566825122),(1345,4538421492678432038932),(1346,307042983687456031321362907180),(1347,4538421519069932724292),(1348,8633945525140149616802),(1349,8633927506343123763357),(1350,4169419059958408093734),(1351,9002839869819446468756),(1352,9002857884217016221747),(1353,9335097462319832473764),(1355,4612235521361185644636),(1356,563017031214735452),(1357,563013731270230067),(1358,37783211921946417150992404),(1359,104465954168883),(1360,9224471039422963835027),(1361,7748434239113395339411),(1362,959367336615452819),(1363,1103508364892496040),(1364,66499000599473590939918484),(1365,35061984985563544215240733),(1367,4353724365611360108575),(1368,4612235521361185251373),(1369,101166412464276),(1370,2398346976348961243153),(1371,7084252354570109820981),(1372,120960573808661),(1373,134154714382484),(1374,725115278295793720),(1375,77380587633871627382128813),(1377,42540427933790804778730348264128422098),(1378,69827176570983),(1379,1144019871287582878),(1380,1622163),(1381,77380144848956314797605031),(1382,869298644079460476),(1383,4353927054535982620710),(1384,4686036008453026578461),(1385,572025877857533981),(1386,73752887558569537844977832),(1387,896317493198864519),(1389,77380587570812985120686244),(1390,8486448130995493683368),(1391,101166278246535),(1392,12953395348),(1393,8855301951524280041616),(1395,9002839869819446362245),(1397,5192893616363044901254203937390749),(1398,4538430527368699109446),(1399,1153060607928934560),(1401,1892499),(1402,572025877857476637),(1403,4279914871868275204116),(1404,105011884302454),(1405,12349341829),(1406,117111142907997),(1407,38385793101724776877252637),(1408,5192893616363044919269153611989152),(1409,15369674900),(1410,69827377725500),(1411,121504558719036),(1412,7342335623273948921894),(1413,140203907670245),(1414,8523849790),(1415,846777897163235461),(1416,1044962122310688903),(1419,101167352160422),(1420,4685765761687112572976),(1421,77380476926381189179605116),(1422,131956697014313),(1423,15369732309),(1424,572025880072560743),(1425,8855473099851636269140),(1426,123708011643016),(1427,1040432681274720425),(1428,1022420481855627428),(1429,12349341705),(1430,14295793845),(1432,1040432681274720391),(1434,9372026932528314458153),(1435,9371810785588952809630),(1437,8449437547608159715461),(1438,633902075796053850299794063534),(1439,101167352160431),(1440,101167351193639),(1442,4685981960860727042096),(1443,828762948696612999),(1444,1044962121102721159),(1445,12818833533),(1446,105565330546729),(1447,292764215905853460),(1448,954849442665644116),(1449,77077654905422054855901346),(1450,66497856797758229383905413),(1451,56631627399206),(1452,572024230469492798),(1453,5192928284428055190603983178080418),(1455,8855391997672062066729),(1456,37783211759812981872107540),(1457,9224471039420614746259),(1458,12349530275),(1460,104466155503799),(1461,9335106449725394895010),(1462,1148524020201087154),(1464,1135006070667198516),(1465,1135011022027219100),(1466,1071984270167023814),(1467,8523413684432390840382),(1468,9002970490149545255045),(1469,9297978754048064987190),(1470,9298194926832661831741),(1471,3726535069854014447636),(1472,8301994206005149737129),(1473,77077654905422054654574754),(1474,4685765761687112384543),(1475,4685765761686911057951),(1476,959359089606967336),(1477,1085491218543353992),(1479,15302557813),(1480,100067638255673),(1481,8855473082259450224692),(1482,1144014365272825887),(1483,4169256928722756567057),(1484,292766964819157021),(1485,783718705347584134),(1486,1080989266974941236),(1487,1080989269122424916),(1488,131956831232101),(1489,1148524020201087142),(1491,16913301621),(1492,15302295669),(1493,117110337872008),(1494,3726512549656854413353),(1495,77380661164109754017374368),(1496,77380144830940816776732848),(1497,42540427894171886084087061399695802528),(1498,4612172464368527310884),(1499,1080994217999442085),(1502,2056390),(1503,127558852673672),(1504,959367887847833764),(1505,1148557009173881022),(1506,4169256927623245013024),(1508,12147966099),(1509,130857387704486),(1510,106115154485407),(1511,9002880406064719110308),(1512,5054876281347210813476),(1513,9445872510600199241915),(1515,35667149065325183895003177),(1517,936862535100989575),(1518,77380587633871627382005948),(1519,139102516822221),(1520,981897982156210240),(1521,4538430500977198424102),(1522,1144034165945630846),(1523,106115624263861),(1525,109411876782108),(1526,486445941139210276),(1527,37783211800347027987382308),(1528,138546250604604),(1529,572025879736918076),(1530,1098999269653364757),(1531,563013731270271035),(1532,563013731270221853),(1533,572024230804594735),(1534,9408979022453853921468),(1537,9002880406064719110292),(1538,522476387627212836),(1539,4353900032386247581734),(1540,35665377961693286708404262),(1542,105561572507678),(1543,4353900032388327940143),(1544,4280131071041889673252),(1546,138546921832478),(1547,4280131071041889673284),(1550,8523792491),(1551,8523358267),(1552,134702322122836),(1553,130857454854370),(1554,140203907670242),(1556,100064014286878),(1557,851216067862134816),(1558,31434137529985090864611333),(1559,108312969494662),(1560,4611978784842518364191),(1562,1892565),(1565,105011884277878),(1566,463926291654434857),(1567,572022031244574779),(1568,623995532539951397781544075412),(1569,1031430430090764457),(1570,9335178535359059173437),(1571,8634058123378378948740),(1573,4685765759487552380960),(1574,8892375605650314944687),(1577,132506654998664),(1581,572024230267830327),(1582,140201960308766),(1583,116556688949278),(1584,16040058942),(1585,112163072237632),(1586,3837386691973973729321),(1587,626470506292979722898237571232),(1588,8892384591956164354210),(1589,1098981675520925859),(1590,9261364504478491115668),(1591,15503868039),(1592,1080983771162443888),(1593,14295670917),(1594,887308094182588581),(1595,8560316187477793636484),(1596,1085495066833854597),(1597,70126220951332925597876358),(1598,1085495066833854599),(1599,72544109475047531231707272),(1600,127557309087877),(1601,76473782561666368001384636),(1602,2398328961401165709343),(1603,9002970490152766840979),(1604,31435871591491361634066468),(1605,5963320608758734235036160794886150),(1607,114905475416096),(1608,66498484090639526938181777),(1609,9445881521099398168751),(1610,9445881522748665798861),(1611,1144046262788169902),(1612,179225630400551),(1613,3800322043949963690031),(1614,35667111960142563879600135),(1615,77380587633871626576560285),(1616,4612235521360849805365),(1617,116559507628072),(1618,123156577296424),(1619,4685765761687112572960),(1621,69827377897575),(1622,828761847977017477),(1623,101167217770629),(1624,6789217063027384287272),(1625,76473782561672966145056988),(1626,711647912471830561),(1627,1080989266169634856),(1629,855785096552505479),(1630,108864000680102),(1631,4169450606599229276177),(1632,950348591616041092),(1633,101165741252743),(1634,572019281995767839),(1636,572019282331623472),(1637,69826907717691),(1638,7859159753297432559764),(1639,73753367372096930460377261),(1640,572025878663045180),(1641,9003074085041173471396),(1642,1745094),(1645,62871706577752443885592712),(1646,4280153591239049781284),(1648,37783101282017120319086633),(1649,292764215905869853),(1650,73751743860435318383739014),(1651,1053966022494265479),(1652,990895282853224581),(1653,633902378470239620021729198242),(1655,106115624263846),(1656,14765695157),(1657,8855432568010047725680),(1658,562985691240456221),(1659,1720527),(1660,1031427680908943508),(1661,4611978782643293773853),(1662,864791196094169236),(1663,130857454854373),(1664,9002839869819446468741),(1665,4685765759487552249873),(1666,10671521937),(1667,35061247097784547854753812),(1668,35061985008081542352093213),(1669,4280027466806761791517),(1670,382841706145816605),(1671,828755250840240273),(1672,1098995421161300116),(1673,2398355983548215984145),(1674,69827377504311),(1675,37783211921944217926385709),(1676,1031438677636071560),(1677,1080994217999245484),(1678,3578961115065449054239),(1679,76473561187228334476247204),(1680,631425893486041697988612956322),(1681,4611978785392207241236),(1683,16980287693),(1684,139102516822173),(1685,16980287645),(1686,127557107253383),(1687,1745031),(1688,131957436235919),(1689,4462669916623847844076646281920657),(1690,1044962120297414791),(1691,9003056070092773687460),(1692,10738630791),(1693,1153045214430617760),(1694,2007175),(1695,572025879736934462),(1696,125908376780947),(1698,2398346976349430980625),(1699,114362498449541),(1700,130857454854310),(1701,117110136447136),(1702,77380144857966262831538351),(1704,9445818463007429746864),(1705,132506520821967),(1706,1062977070777794597),(1707,3578961118364319547421),(1708,11342708884),(1709,113812742635655),(1710,1745103),(1713,1148557009173881015),(1715,1040440377923264681),(1718,2398355985748245864477),(1719,4611978786491785797661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a563278653126d 0x230a556c43f08e1 0xfc2560c8c10bc2 0xedc0aa8ad9864a) (w 0x2ba6291858495cb 0x33fa578c51b0972 0x1dbc3cc4b138bea 0xe408f8136962b)) (q (w 0x1a1a01cc011007a 0x1dda09bc2530492 0x1dbc3c547778eca 0x1e14084478b8346) (w 0x4263b787690f32 0x7463ca878f03a1 0x7c00a801b10b5 0x136c3414785923e))) (q (q (w 0xe9c539478f8c6a 0x21ba597c3f107ee 0x66c172486f893a 0x2ce66908bc29667) (w 0x24ea50bc6b1142d 0x16525a1c6df0dc2 0x17f42ea4b5d82f6 0x6345404b678d6a)) (q (w 0x2dbe199830c9503 0xa43c54b8d8d6e 0x32ba3c5c2e105c6 0x193c3994ba58672) (w 0x1b0c0cf82e09773 0x2f1e1968a7c9777 0x2f560ef845f0bad 0x2f662a080c51539)))) (q (q (q (w 0x2cee06f832f1675 0x143a5f4c6cf1a11 0xd525ffc43f01c2 0xaf21aac6ad0d6a) (w 0x308c2fc85fd146e 0x185c1198615045a 0x308a600c40107fe 0x302e30b86150bea)) (q (w 0x184c30a84e50d05 0x186436887249827 0x14743c24c198c26 0x309e1ba881c9837) (w 0x32b2619c19b03f9 0x1b543924c37961e 0xc0261cc6130c32 0x7240fd4c498392))) (q (q (w 0x264c4e987be989f 0xfe420083ff186e 0x31261618c48986f 0x231a628c3270dc2) (w 0x31561d28c510542 0x40a4b6c31b12d9 0xffc62a889500ce 0x22bc60089350802)) (q (w 0xffc4764c55986e 0x282c56e4c578802 0x31244634c5985aa 0x22540f5832718b2) (w 0x1b8462a87bf18ae 0x24d41ff83a50466 0x2bec61b88af1802 0x259a1ffc3ff0802))))) (q (q (q (q (w 0x1b5c2d949678dda 0x300630b8613087a 0x122c24084871835 0x14744884c379222) (w 0x304c600878518ab 0x315e240848b090e 0x250c457838d0e49 0x184c30c86bd0d86)) (q (w 0x315e2ff8c5698b3 0x31d428e8a5b1221 0x103c3c285b30b6a 0x8b462b87590d02) (w 0x122c24386170c26 0x304c61b4c578902 0x17fc2d94c378bfe 0x10f430b8613191b))) (q (q (w 0x30de62b840b186e 0x12042ff8c131835 0x231a62bc48b090e 0xc2e0e081c90616) (w 0x244462b87591835 0x121c2408c370dae 0x2cac0fd4c1b8916 0x2cae44a893f0bce)) (q (w 0x72461bc311118d 0xffc1438b2b0382 0x102c44a892b1836 0x25644574b2b881e) (w 0x102c5958a53064e 0x251a205c89507fe 0x185430c8cab0e8a 0xe4c2b287229657)))) (q (q (q (w 0x2cac4a18c190da2 0x122c24086190b0e 0x18545e14c578c26 0x1a8418585c89953) (w 0x251c32482e30582 0x207445780c51952 0x1b842f38393071a 0x32a61ab83fd0d82)) (q (w 0x32b630a86190e89 0x250c6568b21128d 0x247c0be84151952 0x5f648886e118ae) (w 0x30644a18b2b127d 0xaf41ff817d080a 0x306c49f8233045a 0x5f620588951256))) (q (q (w 0x185c309843d0b75 0x1a7c39944058dae 0xd5c457832705c2 0x1b8444a8c19071a) (w 0x19240c986d718b2 0x2c8465589429643 0x5f42028cad128e 0x24ac60d893f07fe)) (q (w 0x11245ab417d8816 0x18541ff8744880b 0x1124239440b8c32 0x7240fd85cb00ba) (w 0x22bc50988c714a6 0x337433c819b0986 0x1afc37085e30b32 0x18742cf85bf0c0e)))))) (q (q (q (q (q (w 0x1d3c49f874b1286 0xa1c44a817d0816 0x121c0b385848817 0x3fa590c5870916) (w 0x1cc03487bf01a2 0x14744888b210206 0x2cae1908c4e9643 0xc2a205c40b1641)) (q (w 0x2cac463430b859a 0x7ec0cd88af0616 0x2c92185c5e303fa 0x247c1fe830b00ba) (w 0x22541ff82870816 0x724535430b82fa 0xce446388af0817 0xa1c18583150666))) (q (q (w 0x5f644a817d0bc6 0x5f2185c0e113e5 0x187465f4b21867a 0x32b420788ec964b) (w 0x103e1ff8b2102fa 0x1d5c3c284cb0ced 0x105438f85949837 0x130c265891f02f6)) (q (w 0x101c4764c4f8cee 0x18641438c4f0e4a 0xac40ac83ff0c26 0x2c84240848b090e) (w 0xacc49f89430c92 0x306c207894702fa 0x121c1588159050e 0x251c32484810916)))) (q (q (q (w 0x5f4159893f081e 0x13dc35c41599286 0xac616686170c32 0x2e040ff43ff8db6) (w 0x103c65589469643 0x5640be82b3127e 0x17f42fc82bc82b3 0x250c05b881c82fb)) (q (w 0x8cc5668c38816f 0x31d42d942bd9286 0x184c116840f8b6a 0x258441e4b818c2e) (w 0x2f43d64c1b8ae6 0x315e4ea87be989f 0x316606780df0f7d 0x244263ac3fd08c5))) (q (q (w 0x115449a4ca981c2 0x32e666a8cad82b2 0x2b361ab8ad11599 0xfc663c33301fd) (w 0x11bc032844703ce 0x5f40bd84e700ee 0x81c28e8c0b123e 0x32e448885db0ba6)) (q (w 0x8b40ac8935195a 0x185c24082330c2a 0x17e42fe82ba82b3 0x8cc30a822d1846) (w 0x292a0bec1590c2e 0x3440804c0b829a 0xfd40aa883c995b 0x10a21f0c3a507c2))))) (q (q (q (q (w 0x5ac07e80d9019a 0xb3419789d69973 0x1864369872293af 0x268c2da4cd78c26) (w 0x184c11b82331256 0x1a6418049a38c2e 0x337e105881c99b3 0x22bc1b483671286)) (q (w 0x1a4e27b869299db 0x1c924bcc07b12f1 0xd5c4a1872b0b1a 0x184c30c83ef12ba) (w 0x16360ac88dd050e 0x2c6a5ddc3651775 0xad449f876112ce 0x186448f815d0ff2))) (q (q (w 0x1b840ac88dd0c26 0x33fe397817d126a 0x2da684c3350621 0x18641ab836706d2) (w 0x1e423a40b78c26 0x1ca43a982bf09ce 0x184c119822d0ab6 0x160c4a3407982b2)) (q (w 0x349618f8b189a43 0x268e49586d91345 0xebc1d88d211079 0x90c12385a69a43) (w 0x288619d8a209a87 0x353e0ac8d2111b9 0x357e03389930f7d 0xd5c5e38d21118d)))) (q (q (q (w 0x237414383f707ea 0x5e415f4bc782b2 0x111c28e891f0906 0x8b40818bab1222) (w 0x6ac0ac84810466 0x167c03d833b0436 0x2ab43df4d619346 0x353c68488c6955b)) (q (w 0x237414383ef074a 0x30044954d0982b2 0x34226b2c5e11a9f 0x35844578325016e) (w 0x25a26b4c15911ba 0x111c008803b007e 0x82c2ad86d10ae6 0x20744a1816f00f2))) (q (q (w 0x18641ab836706d2 0x2374309848b0902 0x147448f8d0902b2 0x22bc1928d691222) (w 0x1e60ac88dd1ac2 0x231c684cb17115d 0xc546b0c31f064a 0xd641b2879a9ad3)) (q (w 0x102e2f1840a9ad7 0x293a6b8c07708e5 0x20f2527c2c5058e 0x35ce2b98b0d076e) (w 0x1b940e48c071475 0x35d61db89be980f 0x1dce22687730f65 0x11c01382cb0962))))))) (q (q (q (q (q (q (w 0x301c0fb82ff0e6a 0x7241d88b2b1476 0x9e37285e90dda 0x31e45648c7d084d) (w 0xf94189404788da 0x8cc16a857318f3 0x52c0504d77846e 0x8cc41e80971496)) (q (w 0x56446e8287090e 0x119401f803b1a0a 0x8b415d82b909d6 0x56446e87070466) (w 0x1efc53484570f7e 0x21cc02384571aee 0x250c01388c70e5e 0xae427586830ea6))) (q (q (w 0x8b415d86150c26 0x2254383891f0466 0x23740be893500f2 0x9e47b828702b2) (w 0xe944818a7f0625 0x5841fa881d14d3 0x56446e82870296 0x56c53483f482c3)) (q (w 0x29a60ac88dd050e 0x36402384570f7d 0x29a440e8a33019a 0x21cc60388c702c2) (w 0x24d444a85e90e0e 0x13a401388dd02fa 0x8b403c82bb0572 0x2442023c23302b2)))) (q (q (q (w 0x29a636086bf1a9e 0x11c53fc4491ae1 0xa1c2748a4d107a 0x8cc11682bb0572) (w 0x56446e80790e0e 0x66c4954027804e 0xcbc35588af1702 0x11e44a83110626)) (q (w 0x56446e828707c1 0x13ac3a6868287c3 0x28ca5c0c6130c2a 0x56c457881d01b6) (w 0x34841fa8a630296 0x353e0ac88dd050e 0x353a030c77700c1 0x1dde0be89350dc2))) (q (q (w 0x1ddc46383e1008d 0x22542f4828703ee 0x247c383817d126a 0xaec01389471702) (w 0x8cc11680790572 0x22ba6a7c15911ba 0xc4c19782c117de 0x231c1f080470622)) (q (w 0x1d1c4a18d4f0392 0x1c1c2748a690d06 0x24d446e86130c2a 0x2e0448f889502fa) (w 0xae415d8027128e 0x8cc116815900f2 0x231c0e48776804f 0xae4383874507c2))))) (q (q (q (q (w 0x185430c822d03e2 0x24d40ac88dd0466 0x160c1f1404782fa 0x564119823707c2) (w 0x358430a86190e8a 0x9c02388950422 0x343a023c15911ba 0x52c0814079819a)) (q (w 0x84c108810287c3 0x1a0415f816b0576 0x8cc0ac8027008e 0x1b545e343e3845a) (w 0x1d8c4818d69115e 0x8441f083e3103a 0x1a0415d8213041a 0x8cc1168587008e))) (q (q (w 0x9c0ac88dd050e 0x1bbc299870a808f 0xf8e2b8891e841b 0xec461b4047808e) (w 0xf841fa4777874a 0x11c4a383b1050e 0x84c0ac88dd063e 0x72466c4213804e)) (q (w 0x84c534c89507c3 0xec40be89350dca 0x237418f8047128e 0x844534421382b2) (w 0x9c1d8831f0426 0x23740be89350dca 0x84e023894702b2 0x27b428d84691971)))) (q (q (q (w 0x25744a187250d52 0x15cc48f815b103a 0x1b9430988730c32 0x1a0415c817d126a) (w 0x9c119822d0576 0xa1c1f7835707ea 0x11c4a3815911ba 0xc4c355858c90e7)) (q (w 0x20f41f28a4d123e 0x1b94143823710e6 0x251c46e817d126a 0x56410988c7008e) (w 0xda458d458d8466 0x21ce309861906ae 0x21cc17180bd1465 0x1aac16688af0d86))) (q (q (w 0x20f40b083130582 0x1a042c683a5076e 0x8cc11682b90576 0x251c0ac88dd004e) (w 0x58610988c7008e 0x1aac1668ced19fd 0x56446e86130c32 0xc3c1ab8047128e)) (q (w 0x8443bb83f507de 0x2374013828702c2 0x231c023894702b2 0xac448840278426) (w 0x1aec36186c1115e 0xc541928d08808f 0x237410988c7004e 0x228c4d1402782b2)))))) (q (q (q (q (q (w 0x5ac40e8903115e 0x70414381030296 0x5f449a815911ba 0x9c1018205040e) (w 0x8b449f82bf0576 0xfda0b0c1590466 0x33540324213816e 0x12042748c7d0bfe)) (q (w 0x56411682b902c2 0x5f411981eb00b2 0xc941094065804e 0x40c0a58bab115e) (w 0x5660ac88dd050e 0x147448f85911825 0x80c08181591222 0x5840328207040a))) (q (q (w 0x14741f14065804e 0x7aa032c065128e 0x33520acc051040a 0x146a0b0c1eb00b2) (w 0x2b24556420380b2 0x30044958203080a 0x24d427b8161040e 0x5f401381590382)) (q (w 0x9e03289110466 0x1efa032c6ed0e19 0xec44b3415980d2 0x8160c982de82fb) (w 0x2712103c0750ff1 0x37407f42138dde 0x188430f89c48563 0xafe2178afc8573)))) (q (q (q (w 0xb8a0bec6e502f9 0xb1417043e386ae 0x16360c3876e8903 0x16a230fc76d0f91) (w 0x30fa340c19d0866 0xe6410547778756 0x21ce30986190daa 0x22ba351c2cb0d45)) (q (w 0x1da24b3c81d10e6 0x1caa4d1c795038e 0xa4c1f74a698da2 0x84e3788212955b) (w 0x1bc637883610e19 0x1c361b2836b12cd 0xfba4b3c55319ad 0x1b442dd4afd851e))) (q (q (w 0x1e3258dc6170c26 0xe941f84b818f22 0x74e5c081d2978f 0x2f43d34b818ca2) (w 0xeac3cc47a78a5a 0x316407f4c01876a 0xfc2609c32f13a6 0x2b7c3df4c3782ae)) (q (w 0x13fc1f2816915ce 0x186435c830f12b2 0x1cbc30b82370466 0x2b9e166832f0daa) (w 0xaf64a187570579 0x5e403a833b0205 0x2e5c14987f9112a 0x30fc3a9893e987f))))) (q (q (q (q (w 0x25441fa83571872 0xec42b9883d029a 0x21cc40e8ae7118e 0xaf615e88dd1286) (w 0x2564439c57307c9 0x1cbc11b8233065e 0x2b9c68a88c695cf 0x357a573c2bd11ba)) (q (w 0x304a61cc10315f6 0x306c4634c1382f6 0xaf45738c131837 0x3f43688b62857b) (w 0x7ec546805d1256 0x185c30c83130382 0x24aa573c2d50526 0x207458d8367145e))) (q (q (w 0x2f406c803d007e 0x1d4c2728688945f 0x1fe414b8a4a96c7 0x52c0b48179107a) (w 0xa5c10380fc9827 0x81e3d68b19017a 0x23746bb830915cd 0x322573c335112a)) (q (w 0x32644a87bf145e 0x28be1db85731079 0x1aac2b9820318f1 0x337c11b82330d52) (w 0x28bc1f7835706ce 0x22541498ae70192 0x1cbc3098619066a 0x237460982bd115e)))) (q (q (q (w 0x1fb44398c568193 0x304c064810315f6 0x237439782370466 0x21ce5b1893e8193) (w 0x9c30986150192 0xe045c087388193 0x1b4428d892b0892 0xd6440e820b0d52)) (q (w 0x81c1ab870d06ce 0x184c304861903e2 0xb0c1d883030092 0xaf445786df14ca) (w 0x2f2c49a42079826 0x81c44a8c490e1b 0x29940e086170c2a 0x231c36f88dd0762))) (q (q (w 0x32615e88af0192 0x21ca103c357189d 0x184c30a89430192 0x2442064c91f004e) (w 0x334068881d17b2 0x35cc48f48738d86 0x2d72064c0c911ba 0x2b2435c871f08ce)) (q (w 0x3fc07584ff05aa 0x28a420d810315f6 0x9c30b86190666 0x1d5c4b3817b057a) (w 0x1d5c2ad80b888cf 0xaf43d688ae8173 0x105c2b983e68c33 0x2074062861906ae)))))))) (q (q (q (q (q (q (q (w 0x244423388c70172 0x8dc119875712ce 0x22bc39780270c26 0x309a05cc17b057a) (w 0x1fb43df8873019a 0xccc0818afb01fe 0x22bc05c894302f6 0x11942db42bd857a)) (q (w 0xaf460d441788d2 0x247c06480b91286 0x1c41f28c568173 0x30e4080816900ce) (w 0x271c62c82370466 0x237418f88c7059a 0x32663a83150e5e 0xc54064817b1871))) (q (q (w 0x5ec28a40c998ea 0x324457832511ba 0x251a05cc91f0172 0x2e648f80b90ae2) (w 0x18542f28779127d 0x177448f80270c26 0x308c49a40278172 0x2e42ee80270193)) (q (w 0x1722013c6170c2a 0x192456280b98d36 0xaf603b80a6846f 0x119e133826f0b91) (w 0xffe01383ff18a9 0x25d228ac0e10201 0xb5417187bf017a 0x582309c2c10d56)))) (q (q (q (w 0x184c1868313066a 0x244461a84f713da 0x9c11983a50a3a 0x22bc1928613808e) (w 0x28ca30cc8dd07fe 0x56c3fc881d01ba 0xfbc1f882910296 0x9c44a851d1222)) (q (w 0x23741ff88af064a 0xb044e3471f8c32 0x2f406c82e30f7e 0x20743fc8d0f00f2) (w 0x5540ad815d107a 0xc94023802707e2 0x3843df4047866a 0x13dc0808cad13da))) (q (q (w 0x1e628e891100f6 0x22bc30c80470e3d 0x1fe2023c8dd07fe 0xfc4148814b1466) (w 0x147448880e307de 0x231c18f8d21004e 0xb8230cc8dd008e 0x1c7e1f78a6103e6)) (q (w 0x186445786c30586 0x231c18f8d210dc6 0x1dfa30cc8dd008e 0xa4107c20f001a) (w 0x29841708049015a 0x1b0c16187ad0c8a 0x1fe403a8a21115e 0x5540ad815d103a))))) (q (q (q (q (w 0x9c47b83f10296 0x225418f8d210dc6 0x237402388c70c32 0x80c22a81ea808f) (w 0x2e3419983110a36 0x56230cc0470466 0x24446398bab09e2 0x56601383390a3a)) (q (w 0x24ac28e8b031221 0x1eb405e82e10336 0x56445786c30586 0xe940138619118e) (w 0x22ba322c895008e 0x19141938a5317ce 0x19161d28047112a 0x161c3bcc1ff18a9))) (q (q (w 0x1efe0238645004e 0x22ba3fcca3f05c5 0x1eb2309c7bf0c26 0xcf430988c711f6) (w 0x1efc45780470c8a 0x147465481008c27 0xc440ed8c5700e2 0x22bc309831b118e)) (q (w 0xe94322833d0f7e 0x562309c047004e 0x11c01385870ef2 0x1de60718c548c8b) (w 0x1c323dfc51d004d 0x1b8c5308c490382 0x20f619386170c2a 0x3fc1fd84031831)))) (q (q (q (w 0xb8405e819b1256 0x2c344a1869905c6 0xccc30c83d3128e 0x184c023883d118e) (w 0x22bc44a83270d86 0x1e401346138c8a 0x11c3098079867a 0x184e371896c808f)) (q (w 0x1c3230cc779004d 0x185c30a81c10392 0xc042b58a908c8b 0x24443228b2d0db6) (w 0x2254013822d0a3a 0x231c69086190dc6 0x22bc023835707fe 0x186452243ff8e0e))) (q (q (w 0x22bc1ff856b8676 0x11c05b8c5487ff 0x2de46e83ff004e 0x2da1ffc4c71389) (w 0x16120acc56b02b2 0xccc18883d307a2 0x9c2c3848b090e 0x66c2cc8860804f)) (q (w 0x122e1a8892b090f 0x24ac4a1843d1635 0x6dc40e819b06ea 0x2f407080dd1322) (w 0x122c44a88af045a 0x58401388c70c8a 0x18241198997126a 0xc9c36180b7008e)))))) (q (q (q (q (q (w 0x244427b8159115e 0xac2013c8950f7e 0x1e4013404782da 0xb545514027816e) (w 0x2de0ae8d1280f3 0x26420acc0c70ed1 0x3594064422d8326 0x9c2ee87bf1222)) (q (w 0x1e62013c6150c2e 0xfba064c7b7032e 0x327a091c3f50246 0x2f82119c7530732) (w 0x2142158c5490ab2 0xd9c16f448b8ea6 0x30044df44c78336 0xde411287a28ad7))) (q (q (w 0xd940cf82de844b 0x18264c0883686f3 0xb34187818d16a5 0x11b230ac027065e) (w 0x216a30bc5f909ca 0x340454781e5019e 0xcbc1668615061e 0x1f6230ac91b124a)) (q (w 0x17fc346461980d2 0xcbc4fa46458c5e 0x31842ec470d81b6 0x182630488be8ef3) (w 0x2e8a3d1c32f061d 0xccc5b647b78666 0x1bac61d830c8f7f 0xf3c0c68238903b)))) (q (q (q (w 0x9c186830f0792 0x21460128c2c907b 0x1e8a430c32f1195 0x5e43ef47a3859a) (w 0xd9416f487382d2 0x1bd41de4895832a 0x12c43798478877b 0x1ce2258c7390e6e)) (q (w 0xeec66548af8ca2 0xb0c0ca85bc8777 0x23402d45bd8336 0x1bd41a18736811b) (w 0x231e11f81f68687 0x16da46ec16f1369 0x22fa47bc62f0bfe 0xd8424048fb8666))) (q (q (w 0xea41d987948903 0x4fc09e83449223 0x21042ad8800827b 0x31c0cc8990827f) (w 0x24ae19c82f0923f 0x24d63a487471241 0x1d4c1ab820515b5 0x2372102c62f084a)) (q (w 0x5a440048dd8ab6 0x1d4c3aa88d4927f 0x1d2c3a488d49287 0x6541b882de928f) (w 0x25d60e485cc92cf 0x260645387531161 0x20c4547818b16a5 0x253443086d9059a))))) (q (q (q (q (w 0x9c459892f1196 0x22fc3a988c89063 0x2c6409283f4938f 0x27d62f985b2824b) (w 0x19e2510c63d036d 0x29242dd4a2f8526 0x27d62cd89f49493 0x8e21e6c0270799)) (q (w 0x9c0484239804e 0x28560138a148123 0x2a2a1c3c027070d 0x9c5444a53804e) (w 0xdfe013837e9513 0xf6a4f2c02713c9 0x9c58043db804e 0x2a460138b6a9517))) (q (q (w 0x299a52ac02714a9 0x9c5ad4a67804e 0x2b6e0138b529547 0x52573c0271705) (w 0x9c5d94015804e 0x6e013801a9603 0x1bf200fc027003d 0x9c3ad46fd804e)) (q (w 0x2c660138c688eb7 0x2baa58dc02718cd 0x9c6234aeb804e 0x23fe01388fe96a7) (w 0x26c25adc02719d5 0x9c67349b1804e 0x2156013885496c7 0x2ce2540c0271501)))) (q (q (q (w 0xa1c0fb4027804e 0x5ec40a4b398326 0x18244924b6b82da 0x544444609914e) (w 0x2e061d6879896db 0x2e0e13582671355 0xe3436a8c6b1601 0x5400f884e9603)) (q (w 0x2eae00f87d89747 0x5400f801b10ad 0x1d443a789209767 0x7c00d8b6c9797) (w 0x5400f87c696db 0x26b60b389ac9803 0xb82609c3690e25 0x5743ff4c198d3e))) (q (q (w 0x309e2fb8d369837 0x2eae00a801b1755 0xb843c5823d07dd 0xd641b28798985b) (w 0x30ee1b788069873 0x2e2a60ccc190e1d 0x133433c4b8b80f6 0x63c0c582f6899b)) (q (w 0x2040418640987f 0x2052040c1390e56 0x216a320ca01127e 0x8e249fc0cd01b2) (w 0x20ba623c29f0552 0x68a62ac9ad02be 0x5bc4064c578f0e 0xf6411c4c5982f6))))))) (q (q (q (q (q (q (w 0x129c04443d987ba 0x69411980810e56 0x33e409c82f10d62 0xe6406d895b10fa) (w 0x2952040c6d50676 0x1e3c392868d04f2 0x8ce36a863509b6 0x5400f801b0041)) (q (w 0x11bc30284ec90fb 0x5e43ee495b88e2 0x6c6004c6182de 0x2e8a633caef1803) (w 0xf2411c4ba38036 0x180c4d8821e98d3 0x31a2621c1ad1886 0x2e144144c69879e))) (q (q (w 0x8f41fb4c798296 0x32a63288734993f 0x2baa122c24505c1 0x1d4c4704aeb8eb2) (w 0x2fec1f74ccb8eb2 0x337e328867499af 0x1752673c16901fd 0xa0c25d4ceb8976)) (q (w 0x359c5938b670622 0x10ec23744bb83ba 0x20f45334b2789b2 0x2a4a5b3c2cd151e) (w 0x13ac2ca4ced8352 0x254a67fc75319f3 0x19245764d018ea6 0x2ca4549823895db)))) (q (q (q (w 0x87c1398a5505ce 0x2a1c54b42e78436 0x342603387da952f 0x294e06d8a5305e1) (w 0xb9e0d68a0305cd 0x172266fcbfb19bd 0x7a326c64d039a 0xe22687c5490ab2)) (q (w 0x10e42db4d218d36 0x148c2b24d378c62 0x151c2ab8b6c9a9f 0x335e1da8cd69abf) (w 0x10a26b0c4491005 0x9cc0f74d6595ae 0x35a610f821b1acf 0x14ce29f85331389))) (q (q (w 0x165229fc61f0c51 0x136c346461f89be 0x4c608781308c53 0x35ce0b6837f0835) (w 0x47258ac1cf1629 0x32fa08ec2c3062e 0xe9c5c04cbf852e 0x35de12182249703)) (q (w 0x2cca6bcca1b0e79 0x35ee18c82c30d9e 0x169a2dec1990b79 0xf326bec5990336) (w 0x19f437e40098012 0x1bdc25e87448cfb 0x35fe2a38c008dfb 0x19ca6c0c96711f1))))) (q (q (q (q (w 0xf32502c2df140a 0x28a44cf8415049a 0x19a26c1c39302da 0x193c6904d8584fe) (w 0xef439c87370ca2 0x16cc51085b89a43 0x1ec50e4a218da2 0x11040da85b8943b)) (q (w 0x10e46a88854836b 0x16d42d986f91632 0x354619384628b67 0x32da68fc6d11a3d) (w 0x26c410e4b1d963a 0x1ab42d949b19406 0x18bc36882ed0442 0x234646889308b67))) (q (q (w 0x2462501c6651785 0x220265bc9210bd6 0x22026c3c8a90bde 0x309a6c4c8b10be2) (w 0x26c26c5c441035e 0x26c619e807b1502 0x1a726c6c2790cd1 0x33ac2eb4d8f82ce)) (q (w 0xe441e68a0299d7 0x17fc2d94a039522 0x191627286448b67 0x364649685e5124d) (w 0x29726c9c2211631 0x19742284a5d8872 0x436086823888a3 0xe1c1cd866316b5)))) (q (q (q (w 0x2d6e2f18c108737 0x16d620782490b69 0x304637c854f0e55 0x334a6bfcaef1afd) (w 0x19a43b34cd38be6 0x365e3b78c389b2b 0x1cac31e83d90219 0x18ec2b18722821b)) (q (w 0x365637e8d949b33 0x12a21cec3470739 0x10e42b184dd0106 0x6541704d9b8c76) (w 0x2d4606e8b509b3b 0x315259dc2cd1675 0x17fc69b4c558242 0x2c8619c8b209a6f))) (q (q (w 0x29ba4ccc6df1331 0x1d4c46e4a6f8d7a 0x2256191889491bb 0x6d208ec6e70239) (w 0x1d4c32241b58db2 0x11462fc84508c8b 0x2a126ccc6d11b31 0x1b344344a858482)) (q (w 0x2cae2f48b2a90d3 0x25d2030c0b100c1 0x1b2c34049758dd2 0x2ac63648ab08d03) (w 0x2baa19bc3371885 0x5bc0404aeb82ea 0x310e3648ca08103 0x1932609c6c91825)))))) (q (q (q (q (q (w 0x17f44d8464d8dd2 0xe6e3a3839a9363 0x2192650c6c91a2d 0xbf44244d178632) (w 0x2f663648bd89093 0x3362603c31d180d 0x1d2c6c14d9f8dce 0xae630582b89b07)) (q (w 0x299a11bc6e5046d 0x1af43874a67987e 0x9960e682649b43 0x2072597c31d165d) (w 0x178c6be481d8d62 0x368e18b8af69afb 0x12c26d2c31d13e1 0x1b4408644218842))) (q (q (w 0x12c63738c48821b 0xe222dec3190b79 0xc8c6704389980a 0x2062ad80809893) (w 0x992670c37517b1 0x1b346be42658dd2 0x108660e84209afb 0x12c2086c3870219)) (q (w 0x15dc63344b18632 0x1274391457782d2 0x26362ff898c98cf 0x19d26d3c06908e5) (w 0x133c00a4da9848e 0x2f744cf4dab89b2 0x2f762f381f6933f 0x11ba58dc3331635)))) (q (q (q (w 0x40a6d6c105000e 0x1ab454985bb08d6 0x31a44f2863d0e4a 0xccc20d84150792) (w 0xec223446b8da2 0x2b5201dc0a90942 0x353a31ec6d5070a 0x9d44a985ff0466)) (q (w 0x3f2119c7470dee 0x1784448427580da 0x24ea4a9c825111e 0x1a0a549c89b0bd2) (w 0xbb42728a550cc6 0x18bc37b87470466 0x36be35a830c8467 0x36c649885e11275))) (q (q (w 0x36ce45485e11155 0x365a4d3c9a71235 0x2f4c11c4db5818e 0x21aa5e9c6d514aa) (w 0x36426dbc8670bc2 0x17944554ba19742 0xd643c54d919162 0xd6454242238446)) (q (w 0x28160cd8a049b73 0xde416f81a10005 0x157460040038d9a 0x13ec4f143798a96) (w 0xf4c37e49e381aa 0x36f6501897e9b77 0x25ba6dfc03d0a1d 0x2afe36986f7157e))))) (q (q (q (q (w 0xb8c54fc3a5153d 0xa246254dc187e2 0x1d4c3a389249897 0x371654285a69b87) (w 0x1e626e3c49f0a19 0x1e626e4c35b06d6 0xb8a6e5c35f06e2 0x327c16f4dcd858a)) (q (w 0x1b345994c9f86ca 0x6c00f84269667 0x110e2228443091a 0x29ca222c19b03f1) (w 0x373e1fb83f10756 0x2db21cdc39b13d5 0x32a6e8c54b0aba 0x32e05887650ef6))) (q (q (w 0x1d961e081c314c1 0x10d2259c2930965 0x12ea3bdc4930f52 0xa5c3f244bb866a) (w 0x2e5c3f947e58526 0x375605f876e9ba7 0x11742ed84c100b5 0x375e199810288bb)) (q (w 0x376606880e110b5 0x82571cac715c5 0x239a5a7c84f169e 0xb7a6edc42f06ae) (w 0x2ae60cd88e71572 0x372c05f80c30edd 0x377e3688cd29bbb 0x32ea6f0c2c31759)))) (q (q (q (w 0x21a265dca9107f6 0xb1c3d54de38186 0x13e428647ab85be 0x20426f2c6d30a96) (w 0xb0c4364de781a2 0xcf403d8a2690db 0xe441e680269bd3 0x18dc1258688804f)) (q (w 0x22dc1b3880a8497 0x37b621783ea9bd7 0x1cb26f7c4bd0d11 0x1344239472d81c6) (w 0x152c2ae87849be3 0x29b60e08a6c9be7 0x1a226fac1c91235 0x12342154df78cda))) (q (q (w 0x21e643c8bd29bf3 0x3014243c1c9090d 0x37245974bd38336 0xeb414483f4965f) (w 0x13ec6604b2f965e 0x37265ff851101fa 0x1afc5ad81f30309 0x2a8655087c69bf7)) (q (w 0x1a226fec0730201 0xa9411c4dff850e 0xec418988be854b 0xccc6c74e01874a) (w 0x380e03b84749b1f 0x212a702c1c9046d 0x70411b4c6b98d6 0x2eb43d588e69c0f))))))))) (q (q (q (q (q (q (q (q (w 0x30744a247ab8336 0x1ccc13786569c13 0x382e06e850e8caf 0x38364428755112d) (w 0x240c64f828911f1 0x38460c68de89c1f 0x1f6a6f3c0e11bcd 0x180c23a4e1381a2)) (q (w 0x1eb270ac43d00f6 0xae433c4e17817e 0x386607087da8cf3 0xb9a6e0c0bd1b81) (w 0x11242e642e78c06 0x386e3018a428b9b 0x235a70ec33b1489 0x236270fc8d90bc2))) (q (q (w 0x235a710c8df0bca 0x2cca711c8df0bd6 0x124c3d54e25817a 0x66c426836716b6) (w 0x11d4029846c9c4f 0x35b61b38d6c9c53 0x342608180d11a11 0x136c00a4e2b95f6)) (q (w 0xb141114e2d89a2 0xd941228cc88447 0xedc6b64245851e 0x35b61da83ee9993) (w 0x32a55ec3571579 0x53464240ad815a 0x27c614989f08197 0x32160ad815d0fb9)))) (q (q (q (w 0x220a690ca071a41 0x3012717c89b0762 0x175a494c9290336 0x2472718c4550bfa) (w 0x243c28e8e338ae2 0x2514499899709ee 0x145603985149c6b 0x279c71bc5e90b8d)) (q (w 0x279e370860f0c1a 0x1b84307860d1c6d 0x1f12307c51b0892 0x1ec5228cad01c2) (w 0x11244f3860f1126 0x243c27b89ed0a36 0x25147198e350a3a 0x1f1629b8da08c1f))) (q (q (w 0x30720aec15d1569 0x19745ba49e78dbe 0x183e4f3860e96eb 0x11ec26d866d026d) (w 0x70c4d14137844e 0x41e08383449347 0x79a1a2c6c915ed 0x279e2ea85d300b2)) (q (w 0x1ae257bc15706a5 0x1ca260ec18f0322 0x2e439a4da18722 0x109c5a986168e6b) (w 0x7c00a8c711766 0x1a745484e338036 0x5ec3ab833308d6 0x3aa235c33316ca))))) (q (q (q (q (w 0x15bc6638afb003e 0x11ac580833302f6 0x1d5c57783330ada 0x23b42ad855302f6) (w 0x146a235c33302f6 0x5434ec4290856 0x11ac69d848d003e 0x15b43ab89d315de)) (q (w 0x176a235c33302f6 0x2d4c28d4b018d66 0x6c00f848d0856 0x15b45778e35802a) (w 0x38de3ab817b0ade 0x27465de89d10e45 0x1a3e388868f0e25 0x1c4628d85270b09))) (q (q (w 0x38e6564852316a5 0x188e311861d0f15 0x38ee27482af0151 0x51c04ac4bf0129) (w 0x1cac37b8760828f 0x1dc3f34e3d8e52 0x36761b98d9c9c7f 0x3442720c6eb137d)) (q (w 0x2ea721c6ab0d6e 0x20ca722c4ff05aa 0x391e42787d71732 0xfdc51982910fc5) (w 0x1f5c1ab802102b6 0x392e2c187da9c93 0x1af43ec852d12e6 0xd5c72483990fb2)))) (q (q (q (w 0x11de1d784769c93 0x52c0b28ab50fc5 0x2ad63eb83571c92 0x2ad4678851d0fa5) (w 0x1f1c1ab84771066 0x18b255ac84f0fae 0xbd2316c79b0f9a 0xb6c1ab836f135e)) (q (w 0x39361b38ae49c93 0x2c62727c36915c9 0xc3420c8e5185a6 0x5d41bf84148833) (w 0x6340c885d682eb 0x15ec5b6437f88aa 0x152424644158afe 0x2d6c12081f69ca7))) (q (q (w 0x192442b4241832e 0x8a470889b110ee 0x8d400c8013003a 0x6440c685da9363) (w 0x395e1b483ee9cab 0x2d926efc62f1bbd 0xcd45b24e59865e 0x13dc3698c1c9cb7)) (q (w 0x397e5b2884e9cbb 0x397a729c5591ca5 0x4c00e8315063e 0x1b6c17c4e5f8032) (w 0xda41b7884b135e 0x1f4c0c5818f06ae 0x398600c801d0026 0x213a72ec6f71cb9)))))) (q (q (q (q (q (w 0x741d283b10626 0x63400c8013031e 0x39962c188269cc7 0x1f6c4278e67875e) (w 0x63c1d28e630626 0x6400e8013031a 0x39a62b888629cc7 0x4c3eb83f502aa)) (q (w 0xc4a735c019003a 0x39ac7324e6d8e86 0x743eb8e631cbe 0x19aa731c0190026) (w 0x21dc1498e63097a 0xdfc71885f90f8e 0x1f5c1178191031a 0x21ac00c8013003a))) (q (q (w 0x395622a8e5486ff 0x398e287852d0d1d 0xdfe435837f1ca9 0x62c0c7833b1781) (w 0x10bc2d18e629cab 0x3422587b48b47 0x168429080af09ea 0x2be2cc887110b2)) (q (w 0x160c1438a391065 0x25cc30287db0432 0x1ec31280af1022 0x168c423870313fe) (w 0xb0c52c84870342 0x1f4c438818d0316 0x1b0c37085e11cc2 0x6400e80131cbe)))) (q (q (q (w 0x2d5c0158a4e815f 0x11244268bad04c6 0xe9428d87c707de 0x2bc42783131cb6) (w 0x21c442c818d031e 0x178473087d309ee 0x6400e80131cbe 0x66c72d8846815f)) (q (w 0x743d682df109e 0x2ba0d0c0190026 0x397c73081a1017a 0x742278a70815f) (w 0x146c225c0190026 0x2bc43d8d270da6 0x1f4c27b87d706fe 0x2be00c801d0026))) (q (q (w 0x6440c585dd1485 0x1c545fa8b4e89eb 0x1bac621887b1a56 0x13dc00c8013003a) (w 0x1b5c27b8c1d0c36 0x56c653452190ce 0xc4c1b381268b43 0x21dc29080210526)) (q (w 0x17fc3e385bb16a2 0x386c521843d1606 0x63c05788670dae 0x397c0c8818d0316) (w 0x4c00e87d70fa6 0x15541d040af8032 0xcbc55a88630aa6 0x1b6c6788e5505f2))))) (q (q (q (q (w 0x2bc42581831782 0x62c0c782290fa6 0x743eb8e5f046a 0x391a057c0190026) (w 0x7400c80210ae6 0xec472541278026 0x56c5cc83f1104e 0x397c010812710c6)) (q (w 0x64009884f0fae 0x21fa093c357003a 0x147443185711a2a 0xbe4093839910f6) (w 0x2bc3eb818b031e 0x64009884f1096 0x39943ed4127803a 0xdbc5cc89730453))) (q (q (w 0x147443143a18a82 0x1c5605785710a43 0x1ed60e483b11b3d 0xdfc3da87150fb5) (w 0x4c42787d71cbe 0x218a38ac01d0032 0x2e64413851d12f2 0x743eb80af109e)) (q (w 0x31ac1ab80190026 0x8438a88470676 0x7400c884b01b6 0xe8443d47158026) (w 0x36c38a80210daa 0x212c05786c10fae 0x7400c8013109e 0x41403b87e28743)))) (q (q (q (w 0xebc1f8814b02a2 0x34543ed85831066 0xd5c00c8013003a 0x397c43d818b05e2) (w 0x64009801d0fae 0x25e6224851a8e2b 0x1f1c0e489ff96ae 0x1b643e587150676)) (q (w 0xe8409386a90daa 0x64009801d109e 0x212c72c837f1096 0x17fc53f85ca824f) (w 0xb7c350886703e6 0x13a405e82e30342 0xa4c3f188111466 0xfc41f7814b0522))) (q (q (w 0xe9472f86e106d2 0x17a40c7818d0626 0x640098e5b0f8e 0x18ec2dd41a1803a) (w 0x1b440c8818b0872 0x112c27e848c8323 0x7ce0c886d1089e 0xe862bf858107c9)) (q (w 0x7cc28d84fd091a 0x64611a822f0322 0x7ce11a822f0741 0x1ce45038bbb1435) (w 0x216443f8699183e 0x64009801d0fae 0x36e21d0c3a50dc2 0xfc420682890526))))))) (q (q (q (q (q (q (w 0x3994431815513be 0xe9472f83a10ae2 0x21ec0c887cb0336 0xdfc05786c10342) (w 0x63c0c683130fae 0x640098e5b0f8e 0xf920c8c48f003a 0x644246857b0afa)) (q (w 0xc4c11a822f03e6 0x33420c6c18f031a 0x2abc114419186d2 0x7400981a194ca) (w 0x1f5c37081c90032 0x64009818d109e 0x4c3e3837f003a 0x83a0f9c01d0032))) (q (q (w 0x8a616180c1018e 0x21ec408874713d5 0xebc1ab83690cf6 0x5ac41987e30f5a) (w 0x4c4278b4f02be 0x397c734801d0032 0x36dc69b88108743 0x64009801d0bca)) (q (w 0x35e2206c5bf0316 0x21fc1d88421140e 0x123c42c89eb0e8e 0x112e1d88a108843) (w 0x4d433d80830fc5 0x160c419811f075e 0x1f6c1d0857110c6 0x1e6c21088770896)))) (q (q (q (w 0xd9443d88050ac6 0xd5c1b4836706b2 0x11fc43882350f5a 0x397c370840d1936) (w 0x64009884f0586 0x73c0d04135803a 0x4c00e8c390ede 0x68643888590032)) (q (w 0x68c0e781870609 0x21643ca87890ed2 0x35620c3c6e110e2 0x8a211ac3f70296) (w 0x27c0e780970276 0x5ac03a808314c6 0xa5c0c387e3074e 0x21641178287047a))) (q (q (w 0x29640f981f108f6 0x31c5f488050342 0xb0c64d81350182 0x1f5c72f837f0dc2) (w 0x63442780af0d82 0x7400c8013024e 0x2f40f98877046a 0x4d406080c70342)) (q (w 0x397c05782c31936 0x1b84093818d109e 0x4c00e87d706fe 0x1bd409e409f8032) (w 0x73c11e8229030e 0x4745328d2507e2 0x7cc0f888590762 0x30406381a114b2))))) (q (q (q (q (w 0x1b841618c9b026a 0x1b043eb8e5f06fe 0x49c0c6884f015e 0x4f600e80190026) (w 0x8d60a887a10531 0xfc40e782290ed2 0x8f40c383a714c6 0x29640f981f110b2)) (q (w 0x4d406080c70342 0xdfc37082c31936 0x2bc36087d71cbe 0x4c093818d109e) (w 0x27c337801d0032 0x27c73383ee813f 0x31c0d0813d0fb6 0x1b8464d81350182))) (q (q (w 0x2bc3eb8e5f06fe 0x4c0c6884f0586 0x27e093801d0032 0x49e2b7856d0919) (w 0x148209ac0c102b1 0x27e057809f024e 0x2be2df84f51b6d 0x49e2be85810919)) (q (w 0x61a09ecb610041 0x29646508bf9017e 0x378c1ba853d0f5a 0x2d4409e41598586) (w 0x64009801d017a 0x61e62887c6827b 0x193443181590041 0x2acc43b89f302da)))) (q (q (q (w 0x211c19e8e1100f6 0x2c0c3e5859917a6 0x27c00c8013003a 0x4f4057831b0d86) (w 0x211c4d882ee815f 0x27c1e18d9f0392 0x4f40938826827b 0x1f4c6938e5d10fe)) (q (w 0x7471b88630a3a 0xc6c04f80190026 0x147405787d2824f 0xb0c00c8013003a) (w 0x49c43d831b0d86 0x218c2b98826815f 0x26c40c3413d815e 0x64009801d1356))) (q (q (w 0x21ec09e83c3013e 0x2bc4314127824e 0x7409387db0ae2 0x2d92057c0190026) (w 0x213c04f81278666 0x2bc00c801d0026 0x106c3ac8810815f 0x2cac5668287052a)) (q (w 0x1dc3e380210fc6 0x40c47680db00ba 0x1b04117817b01fe 0x2f0442f8b65109e) (w 0x63c0c5809f0672 0x148400c801d0026 0x63c0c58bc110be 0x4f6425809f0672)))))) (q (q (q (q (q (w 0xce45e0851d10bd 0x62c057884b013e 0x4f43ed8e69031e 0x6400e8013015e) (w 0xe3436a8c6a815f 0xdd4155413d9096 0x1f4c61a886a82b3 0x4c00e851d015e)) (q (w 0x32642e341878032 0xce409e418d8b92 0x3544155413d9096 0x7ce1e184b08343) (w 0x7400980af10ad 0xce45e0422f8032 0x20ca0c7c18b031e 0xa5459542ab92c2))) (q (q (w 0x15442a2848c86ff 0x10360c38e688743 0x49c42785730555 0x61c4318e3710f6) (w 0x74009840d10fe 0x1a740c3c09f0032 0x106e1db8b0c881b 0x175c2e9827f0cd5)) (q (w 0x12c63768a988843 0x143227ac5e71c09 0x337c4e245218db6 0x150c29a836306ee) (w 0xdde070851286c7 0x29bc5dc836313b1 0x33321b1c61d0dda 0x36c4b1453581c6)))) (q (q (q (w 0x1c560678a448a87 0x16642338c0f07d9 0x119e54d8bac87db 0x1e86148815107ed) (w 0x1f2e26b84e117c9 0x2cf23ebc45b16e9 0x1f8e113824904a6 0x2f72402c0411b7d)) (q (w 0x1b245f748118526 0x216634f89d8904f 0x8e2433c57d17c9 0x1f6a41ec83d05a6) (w 0x13dc47a886b93da 0x21c648b8b03007a 0x208c2ae83751299 0x27b43ed80d51c72))) (q (q (w 0x2f427b887f05be 0x157c2a6801481ab 0x15442a2801490ef 0x10bc3be4963900a) (w 0x265c4fd893a8efb 0x64c0de8b2d085e 0x234449886bf09ee 0x5824d8c91710e2)) (q (w 0x3124189894b1596 0x59c471833f0ebe 0x2f942c28499028a 0x146c4a685230972) (w 0x201428986ab0da6 0x226c27b80fd0202 0x22d401e80410066 0x6e4113824904a6))))) (q (q (q (q (w 0x161c4d88041165a 0x58648b88711262 0x2f920dcc56f12c5 0x14842a885450ade) (w 0x6e627b81b9037a 0x6e402089bb0379 0x245c4388161124a 0x15142b788548973)) (q (w 0x1b6c25c85111a22 0x24940dc8041037a 0x21c448b84f702c2 0x24ec6d889fa82c3) (w 0x1afc27b8193132e 0x245c438842f1262 0x6f661a8db08373 0x1d7a25cc6db190d))) (q (q (w 0x9243f1821d067a 0x7043ed84b9037e 0x30646e58822837f 0x22d4296854d0f52) (w 0x8c0d58805086a 0x25f4249826b037e 0x25342d485a70b96 0x2d0c5f285991bca)) (q (w 0x115422b84db1276 0x11d42418449089e 0x2514302807b08e2 0x24c435f84f70326) (w 0x21c40b081b9037a 0x17444a641bf922e 0x926289852d0da6 0x13dc0c9803d100a)))) (q (q (q (w 0x2b243ed44b99296 0x11542fe847100d6 0x252c124850e80d7 0x1afc523894c8493) (w 0x3544de48559296 0x92442a86d30a1a 0x6fc25c806b1276 0x6f449884f70326)) (q (w 0x245c43881610372 0x3562a8861e80d7 0x6f618d8b2d1169 0x258c0bd8d09198d) (w 0x9267158cc6837f 0x201428789ed1c25 0x9240b385850a46 0x33dc19288e3037e))) (q (q (w 0xc5427b8b2d116a 0x6e403581bd119a 0x268a035c91702c2 0xdbc6a2416186c2) (w 0x119c15f88e68373 0x6f644d893111a2 0x185a0dfc3330541 0x10fc1bb424988aa)) (q (w 0x2a9c16a87db0543 0x13dc4f6899715ba 0x29146568e18857f 0x13dc4f682bf00f6) (w 0x5fc2688866857f 0x115c06e8da7092e 0x18143ed88ed148a 0x35a21bbc07b195a)))))))) (q (q (q (q (q (q (q (w 0xddc007843f0016 0x1ec10f82b3056a 0x6f2005c2bf0c0a 0x4b44a6882306ea) (w 0x41445a8ba90da6 0x1cc28983510086 0x10fc0708bff01d2 0x13dc656886a825b)) (q (w 0x111449841bd922e 0x1f6c27888f5116a 0x7240de805d00d2 0x4b44cb893b1526) (w 0x2334005889b0642 0x245c03584f7057e 0x2f92005c51d0b0e 0x143469b8d530a46))) (q (q (w 0x1ac2ff8a430d66 0x147448b86d7087a 0x6f62a68510825b 0x24ea15fc42f1099) (w 0x147448b8c351a2e 0x25321bbc12d1262 0xda4222c8231a52 0x124c0e587ab1c4e)) (q (w 0x11244268b5b16ae 0x238c49d851b11a2 0xddc4668333186a 0x2c18a81f10336) (w 0x1b3428e891709ee 0x1dea1bbc12d1262 0x16a42d38c390056 0x124e3668a591322)))) (q (q (q (w 0x11161b483670889 0x10fc5f28b531be1 0x1b4c28385130a96 0x12e627b887f1a4e) (w 0xa1c15a8c1b07ed 0x11242e386470d0a 0x168c381861b19aa 0x2f425c894d0ebe)) (q (w 0x326c24984450f5a 0x17842cc86e90586 0x1ec471893b119a 0x251419e8c35066a) (w 0x13dc00583150b0e 0x4b4498851d122e 0x2e1bb889b0c0a 0x10dc2918cf717c9))) (q (q (w 0x2c45a8b2d19e2 0x2e28e891709ee 0xf601e80b30851 0x18a2059c1511a25) (w 0x1a4444412d8c72 0x13b2018c03101a2 0x113c00a4377896a 0x297c540449396a6)) (q (w 0x2f546768e311112 0x3644368859b1b16 0x12e62ee8b9d1b12 0x148c25a849916d9) (w 0x185e06c80fc89db 0x33e23afc285012d 0x1574286477b82f2 0x32f40e088a28f57))))) (q (q (q (q (w 0x1be03787e6900b 0x349c2be84930a35 0x187c5b6485589ee 0x219e2b6856f1abe) (w 0x21ae34182a30cd9 0x104a438c45f19a9 0x268a43fc7451b1a 0x394420942c98592)) (q (w 0x5b45d78d7291a3 0x21ae435868c92c7 0x229a4d8c571114d 0x136c5d849bb8a3a) (w 0xa8c5488d9293bf 0x28e60dc880893e7 0x27d216bc2d70175 0x13b42364a438c62))) (q (q (w 0x1222527c455148f 0x136c5b688f501c2 0x291c22b8d531096 0x385421e8b03163e) (w 0x22ac6c885e91102 0x177421e8b1f149e 0x291c4cb8db2948f 0x25844154a4789ee)) (q (w 0x1306260875e949f 0x22923afc51d1149 0xec462d4a5f9376 0x270e37089c294c7) (w 0x327251ac4cb1469 0x2e2c4dd4a718096 0x11546c38a47114a 0x26ea53fcdb30972)))) (q (q (q (w 0x29fc25c8a818c8a 0x22aa549ca47114a 0x22042da85e90b36 0x15b44534a9b8bba) (w 0x212c2498b8a9567 0x229c5598d010aae 0x18bc54d8c470df6 0x12e44258a7f0da2)) (q (w 0x291c452851d1526 0x34042b78d5e8973 0x2c7c2768e1494ff 0x1bec53f88a70ebe) (w 0x2022549c84b188e 0x1f9c71f815b1972 0xc4c1d280b707ea 0x172c0e081c9113a))) (q (q (w 0x29fc2248457114e 0x270c25c884b0a36 0x27ca3f3c8810e0e 0x354c6e849c38eaa) (w 0x1f9c45549f3963e 0x1ad435985970b36 0x1b4454985b50d5a 0x227c14385ff0c5e)) (q (w 0x2294540884b1386 0x133c4dd459793e6 0x13b458f88a516da 0x1ab600486fc8b6b) (w 0x227a37ece37114d 0xc423747e79c6e 0x26ec4528b03087a 0x12142da844f0fce)))))) (q (q (q (q (q (w 0x1d2c356403188f6 0x1d7c6e88b1e8b6b 0xc63f388a70062 0x1d7c58f857f1ba1) (w 0x175a356c571114e 0x11542cd85f504fe 0x20aa333c6670cd6 0x22c40188573198a)) (q (w 0x199c58988ab116a 0xc62b785970d5a 0x10342cbc06908dd 0x13b407084930cd7) (w 0x349c21e854b11ea 0x14744528b1f1606 0xc64258031114e 0x1c1c25d88051155))) (q (q (w 0x19bc01888a9062a 0x215452f44ed8e5e 0x20ac356c84b0ae6 0x322402c739076e) (w 0x22942d288810862 0x30d41c482b90bfa 0x70434d86f30bb2 0x22846cf8c1f134a)) (q (w 0x194432388a9115a 0x20145c984550c9e 0x12e45c8889d0762 0xc60188ba90cde) (w 0x20ac5b68d0300dd 0x10344dd85730ade 0x22042ed829303ca 0x265c25d86b309fa)))) (q (q (q (w 0x191c61a88a515e6 0x2e4c22a803109da 0xc6337872f100a 0x319a037cd270829) (w 0x1aa428c846f093e 0xe260398cc08193 0x12e618a830d1721 0xc445a806f0ebd)) (q (w 0xc601888b51362 0x1bf425dc4f70ebd 0x1f9a276c031113e 0x13b428d40318062) (w 0x141c068888889db 0x115c6e885a597fe 0x147445284ed089e 0x452018c031114e))) (q (q (w 0x1694452411588f6 0x374445244ed8a3a 0x115c227851d09da 0x287c46e839c8b4b) (w 0x2e1463a84b90c0a 0x1ca450b889f06ae 0x124c0a586351c6e 0x2acc2728d5f0b2a)) (q (w 0x212c2d288a71302 0x20ac22780311162 0x1bc52f44b98d5a 0x1be25c88b50ae2) (w 0x20ac5c28b8b18e9 0x1ca444f857306ae 0x1bc31a8e370aae 0x22c44c088670296))))) (q (q (q (q (w 0x2db2018c8a70062 0x229c55980310ade 0xc42b888b48063 0xec46154031914e) (w 0x37444f684ec80df 0xc428e88a509ee 0xc601884bb19ee 0x1cda25cc5f30fad)) (q (w 0x5b408144bb8cae 0x2ec295849289db 0x143c21b884b0a36 0x169627b85110d56) (w 0x2de22ecc03116e1 0x25e42e5465781c2 0x23d40e488a90b32 0x265c44088891156))) (q (q (w 0x13dc697807b00e6 0x1ab644e86e3148e 0x157c44f82911471 0x2b7424983150666) (w 0x1ab416a8ac90a46 0x22cc44080d10b4a 0x1ec03989971112 0x212c6978e3f0062)) (q (w 0x84c54c45a589ee 0x168c2878d430a5a 0x34bc2064213885e 0x3372356c0e101a2) (w 0x22cc30e8c170426 0x192c3568d110da6 0x123c52388ad1142 0x84e2cc84f7082a)))) (q (q (q (w 0x2fe45fb89cf1011 0x1c3c38582470f22 0x1f3c3cb86ef0a5e 0x14be45688a10cb2) (w 0x12bc2c5852d04d9 0x123c07e814b0a5e 0x3446978888895f 0x22cc257852f81c2)) (q (w 0x2d5c13582130062 0x291c2d286e112fa 0x15c4453872f082a 0x84e27b851b0892) (w 0x146c10984551155 0x14bc289421389ee 0x84c45486d70886 0x84e27b857b19ee))) (q (q (w 0x2ea445984430f55 0x15ec10986bb0d7a 0x84e27b841519ee 0x176220ac0311165) (w 0x227410988b50786 0x144e4bd83d4895f 0x227c0b3852f01f9 0x20ac01888b31a2a)) (q (w 0x22d444e85a5095e 0x26bc4f044af8426 0x34bc214452f9012 0xccc656810101c2) (w 0x146c2d2884b113e 0x106c45a45d989ee 0x14bc1b78a248d77 0x169428086bb1056))))))) (q (q (q (q (q (w 0x12bc01888b30bb2 0x2572297c213116a 0x15cc41585a5876e 0x176429788a70d77) (w 0x1b7c25780311166 0x16b2109c213116a 0x7045ab44af8486 0x4c62a681308a5f)) (q (w 0x8da2d6c23f07e9 0x1922ecca111682 0x1d1c64a40658d7a 0x1c2e1d880b68dfb) (w 0x28c053816b0115 0x11542fe8c768117 0x29c431140a780f6 0x2fc38787130d36))) (q (q (w 0x1b8c35e85e50f5a 0x1c4e1ba831b0586 0x275a3afc4690a35 0xebc41888cb0b3e) (w 0x1eae07182db076e 0x1f5e1d983a90ed9 0x1f9e469836f1025 0xbe2402c6d9199d)) (q (w 0x202636c81b3072e 0x2f3a415c55d0e55 0x1b646348a890366 0xb341978b309063) (w 0x212c59d840c9097 0x256459f88309097 0x299a433c32b030e 0x22061668a8f15ce)))) (q (q (q (w 0x219c0c386d9065e 0x219c067884a90cf 0x1fae4b887ea9097 0x20da433ce6d0bb5) (w 0x2792450c7f302a2 0xa440dc48a985a6 0x22c626d8474915b 0x18fc6d04979886e)) (q (w 0x269634f8a3a9303 0x51a1e6c1870799 0x1d2c6dd41478502 0x26c62a98df28503) (w 0x1f201ec18b0079 0x1b4452e407d82d6 0x1cb636d872c8317 0xeea378c6c90de1))) (q (q (w 0x17fc4ef43bb8dce 0x20ae369882a9377 0x832418c3cf1061 0x59c6eb420d8d8e) (w 0x16ce3aa85b2939f 0x131a3b2c3190ec9 0x182c31644c78646 0x277e3648d9c8c5b)) (q (w 0x8ca4f0cc3f16cd 0x6465d42338bfe 0x12362468e3293cb 0x682120c5e30481) (w 0xc646f041a183e2 0x287e3648c1893e7 0x2202385c31d0e15 0xc745974881987e))))) (q (q (q (q (w 0x119e3628466944b 0x2f4a51cc6e914e1 0x178c2434a478bc6 0xd8e2f58362890f) (w 0x8a2064c6af0191 0x1b2431142298162 0x188e6028d208bc7 0x2a40508277012d)) (q (w 0x20ec2f08838812f 0x24e42f0892e84ef 0x22642f8894894bb 0x20ec2f2883e94bf) (w 0x290e21c8a4294cf 0x1a1c2ea827313cd 0xf3404f83da93cf 0x24bc2f7889894e3))) (q (q (w 0x2a0600a840c94ff 0x12e42b684390919 0x92633785bf0492 0x123648685e91115) (w 0x135626f84d510e9 0x2a3e2ad83990271 0x16e2549cc0903ed 0x265254cc5f50882)) (q (w 0x24aa4cac59b0bea 0x66c52c4a9b81be 0x6b423089e69567 0x27d4669859b0ba6) (w 0x344a230c6d90be6 0x13845d945d382ae 0xa3c26649e789ae 0x1e5c4e282b90f82)))) (q (w 0x1ce43798651152a 0x24cc4788c1f137e 0xedc49b80990b0e 0x249c5d0893b1076) (w 0x123c3ab88d91b36 0x16542b785731766 0x33fc2b8856d13ce 0x4cc1730ab6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614319630947836578788715796292075526),(2,1491011),(3,125359158239381),(4,9408979014204631015586),(5,139654150996065),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,9408979020801700765858),(24,16980017204),(26,13221953669),(28,544759510679549850211432243333),(29,564564738657305821257787383944),(30,896314743211597958),(35,117110941876381),(37,4353900032388126400519),(42,7600927857562304512143),(48,81073589989720068),(50,69827377856572),(53,139649050722388),(55,6973441252752773013536),(60,7748456757111532191891),(62,990895282651799685),(64,1139534412930949277),(69,515044718053547153251739172996),(70,7305658338148032249991),(72,4422080338314117699579800034803847),(73,1035927981128999046),(74,95668115996815),(75,515045321926098099812703469702),(76,9335088452916923736166),(79,1573027),(83,1040456872476614788),(86,3099179117818564100100),(87,1335399),(88,67),(89,2398355983548215975953),(91,3578961118364050989073),(92,4538430527368699109414),(100,9445872492457452216456),(101,2398328961401165701149),(105,99516473909395),(106,9445818456958840709280),(115,9003002017000365400221),(116,117112082702469),(131,36874525164759746403885085),(132,9683451970696013271736957011425143912694143827972),(134,5132068668962635871980456785469597),(138,139653010792606),(142,571992890495377430),(145,2398355983548685721621),(146,314464879902148613501845110813),(147,12953510051),(148,106115221414036),(150,9445818460806594298029),(152,66196547657539709675143308),(154,14647097636781151133702),(155,76775681921134051743604901),(158,139101174259764),(159,8302030215556687446044),(160,9445881522748330090677),(163,12818972815),(164,7010483411371183726734),(169,711654512695975969),(172,37783101282012172315336733),(174,3578961117264539361297),(176,170158797070203461017491916287379673071620),(186,633893309312767021187264168093),(190,4686036006804967137335),(192,1148557009375518910),(193,99515802632276),(194,60480052568102),(195,163),(196,125908847075538),(197,1139538264443338957),(198,98531808225646813721149518),(199,117110941851811),(200,4686035998007666155573),(208,4612194980714644938793),(209,10773348923201055662084),(218,1044961022799421573),(219,810742502202318980),(220,4611978783192714027025),(221,1026915284316102788),(222,9002997513400737833108),(223,106115154313351),(232,262460819745340580137078677510),(233,262474118076930293647676858374),(243,819750800968704134),(244,1035927981531660455),(245,1035923583082487942),(246,1144052860663316666),(247,1035927981531652230),(249,4685936895723972141087),(255,1008923427472842921),(257,14094229639),(258,5132046386042113369221519422955540),(259,103913848496181),(261,76473782561670216627486877),(262,68726725238869),(263,19607451730382841997807938136958877700),(265,14295662644),(272,9445872508951535780027),(273,19275834343269377731354562526569447430),(274,307041168638452088749129302044),(276,2393534801777992111762634757545990),(278,90713400713236),(279,1884323),(281,77078356138427325426868386),(282,8032111521261713969911411337601055),(283,572019282063188006),(284,102266259734690),(288,35062649252997781944344614),(290,2576153255908831078222301525065773),(292,132506655170785),(293,77380587593335930254500013),(300,594282856124500891624589729940),(305,563007134804353069),(306,3837386668883222863919),(308,4353683833214512521231),(310,120960574922900),(314,87970863521925),(315,1035953269224841246),(318,113260906135695),(320,1148557007093506231),(333,277330607695589446404865884176),(336,134154714497157),(338,8892168410377017901201),(341,47757956927602301948895287),(344,8302030241949530955840),(350,936845490254913678),(351,887265758219247657),(356,2150098842696874520912291057254404),(363,945858736420978835),(364,8560316187478465282246),(367,270246767524872212),(371,9335083926778918805640),(372,10738630665),(374,9445872513900143747260),(375,69826370789407),(376,846777897163456660),(381,4685981958111746252841),(383,279253966913847318),(387,1098995421160382485),(389,8301994206005149368453),(411,8449478080004202184840),(417,69826907709499),(418,4611956265195047133204),(423,139103322153141),(424,125908377288852),(425,2398315442904628437009),(426,1022421581635739802),(433,314474553264290113420328976413),(443,1080987069898653840),(444,9335047913926496157736),(445,307041168527758110209454997532),(447,4169428061659299192840),(448,572019281996062790),(451,1139514621251829917),(452,116009349562505),(461,633902378470253114877692625053),(462,7084410015749225414812),(464,1013431426489106595),(477,8523309111),(478,69826907693087),(485,106114214789268),(486,140200686117036),(490,106115221414024),(492,860288145685758111),(493,1148522920622260386),(496,38387748668270721989271593),(497,6973391708208868245524),(501,3984965149812410720297),(502,2393581855892634859269510134095904),(505,851216067862069280),(510,15099961385),(511,17614238560735380151424580822902341649),(514,109408320004134),(517,31133566349611409837785129),(518,9798992004),(519,604186074354943536044875022504),(522,12080611380),(523,1062975419496824969),(524,633898145016045479704566972576),(525,69827377504287),(526,797172872333721656),(527,101167352037523),(528,76775645027646455489872070),(529,100617260679231),(530,9335137994716412084412),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(538,1459212463857246212),(545,1031444175731146949),(546,76774648804329548205760565),(547,1026937276964839556),(549,572019281995767863),(550,179225630400518),(552,132506655146191),(558,8523413689380193239175),(560,72846562344937014544482485),(561,11274756136),(563,37782658519624205864443945),(565,139103321989303),(571,3578961117264539475999),(572,15053020595190753755202),(574,923326993851793540),(576,4612208468423514431524),(577,1085495068646211720),(579,287234129448912184986275586089),(580,986377388634980484),(581,9335137994716411764893),(582,1035944473802907732),(585,119860459266210),(587,127557107761288),(598,4353900032388126875727),(599,35062833733974058477264941),(600,572025879736918108),(601,4169401045559898611741),(604,132506655170767),(605,110621398517237324953993294),(608,131402243891334),(611,3726535066004918345748),(618,8892357587952733921380),(630,106115221397640),(632,959367887847751827),(634,572019281995685929),(643,139102986608788),(647,120960574849172),(649,7121159359563724914728),(650,14295695493),(651,9002961468658854166676),(656,990909030104334517),(663,91816133959750),(665,2535563671855448907461402672087084),(666,959370087072440498),(671,277331515939669825596911108140),(673,1013411083376107656),(691,1135030266232471708),(693,14905541235787317125164),(699,77380587521267338415693864),(710,122407539720160235898421252),(711,9335178535359395365025),(713,132506520920197),(715,114362498449543),(718,15436906723),(720,38386973733881740836397085),(721,64380760693730304969900069),(722,572025880072167455),(725,37480722203630075017445425),(726,2398355986298001793056),(729,9335137994714264338594),(730,9408979014205570556066),(731,1062977070777794724),(734,21103644531929143198848045331077283846),(742,7342335626572550955046),(744,4612194982366664163364),(745,2398355983548215959569),(748,6789226047683496312935),(751,572025878662783005),(753,170159961016855766687563384671111456374790),(765,571987942693019695),(772,8264708851355110244382),(775,876598),(777,34088551882774),(778,73752739962095647603867744),(779,87971467427973),(780,1134987379641188476),(783,9445818456959310471328),(785,21103888044655015485447967090380406815),(788,9445818463007429730480),(789,13429788193594314162220),(790,37480722248663321169739820),(798,9335079424828760301736),(800,88517128732700),(801,1135039063399170220),(802,1139543212245655728),(806,4169432591651031146543),(811,1098995421160743045),(812,13503584177088541343790),(816,139102516387988),(819,1144046262788333774),(820,1080995317645164718),(821,936857587298746500),(822,1144045712428351662),(825,32644834507256671550906388),(827,508967237945262128),(828,18777455061151808196908878778887176238),(829,4169401045560502714385),(830,9408924973208125710498),(832,3837377684775725506565),(837,9445881516150992003248),(839,68726725247036),(840,445892100794646548),(841,139103322153156),(843,8523505726),(844,8523333683),(846,89070240841860),(849,36876591452319023630835731),(851,139103322153108),(854,1745045),(861,68008718753215306587971636),(888,68726724976693),(894,1148557009375371469),(895,1144045712428294318),(897,4612172464368527114300),(899,11274821689),(901,4685909879623900274705),(902,139100503318685),(904,1144037464480465054),(905,2535581006038571652189612952322077),(906,101167217844371),(911,19608465858292478390265315173784240169),(916,1153060608667254972),(918,959372836119945394),(922,38387748699819012279222310),(924,8523726910),(925,463926292258414633),(926,4685968447862754295870),(941,633901773896662832675353378978),(943,15638085769),(946,4686004449718382747689),(947,1153061709319880894),(948,1787965337157812228),(949,563017029335293981),(950,1751958533056086060),(951,1823994134176776196),(952,3318039),(953,2878011867357325082628),(954,945855437886095507),(955,572022031244599355),(956,8560329690577946796094),(957,1153054010859290769),(958,7268539639229965475876),(960,1153060608666992819),(961,3350807),(962,1008926177124515936),(964,3252517),(965,157907634940050362068058663730895401402374),(967,9445872508952140120269),(968,1769972931565568044),(969,495452590638030889),(970,1783483730447679532),(972,1819512527466643500),(973,1842030525603495980),(976,2398346976348961234961),(977,12282405030),(979,1031441426749825045),(980,3318085),(981,5111694637287048556945875812212767),(982,32989040254996),(984,3318087),(986,4685936901221731721257),(987,140200686051494),(988,14610298737421724516418),(989,12282405039),(990,3318105),(991,140200686051506),(993,9445872500153832145056),(994,563017030140862524),(995,756685010740740136),(997,9371959419221404950654),(1000,980486596373007170792585642030),(1001,954843394345042004),(1003,14352044306644888551455),(1004,1134987379439861884),(1005,1143994578694602878),(1008,9408924972109419520162),(1009,77380624486820780614983845),(1010,756683909819277361),(1011,7822284264151601283133),(1013,1080969473349263401),(1014,101167351799943),(1015,571987942692872214),(1020,55615605739111536916865074),(1025,8560316187477793742984),(1026,8892375604550803300525),(1028,9335083925129450070164),(1031,571992890360979485),(1032,34155954726157223209517092),(1038,1130504673821712502),(1042,126459138875433),(1043,4611978783193049743396),(1045,9335178530960543686844),(1048,8449478085502700003490),(1049,711649014467035166),(1054,7121271975400315388066),(1058,454893802491289620),(1060,891813893571420292),(1061,127008962437301),(1062,463926291520200745),(1063,819735405523927094),(1064,3837174991453258162181),(1066,139102516428959),(1067,1035908187637710950),(1068,563012082606768179),(1069,1008886589873487968),(1070,5192923328738667914020240177209492),(1072,1135008823070654518),(1074,3800484173536549052457),(1075,77077544414117043419627686),(1076,3726494533608875917317),(1077,5192925804921273141655915116216513),(1078,35667111960142564081082390),(1079,1153060606586691772),(1080,15503892615),(1081,123705862897680),(1082,1026940575633997924),(1083,995412629462950021),(1084,77380587593326032837787810),(1086,981897982155915292),(1087,42540468498608802787177069223349813432),(1088,9002875900266068484244),(1092,810728206269186100),(1098,292763115857453076),(1104,8264852992934283845665),(1105,572019281996062758),(1108,860288146155643045),(1110,4611978783192244264977),(1111,69826572173359),(1112,1085495067304034440),(1116,2398355983549021290525),(1117,1144037464748572827),(1123,31434322064983672003805220),(1128,5192893603971444587754762314080418),(1134,139104395993245),(1139,31435797858561011640344617),(1141,132506655137927),(1142,12349415584),(1143,1134992872366907445),(1145,1139537163856953372),(1146,15369674899),(1147,1139543212245418148),(1148,157908631861047200754963323571792169304070),(1149,1008912431818997814),(1151,15369773191),(1153,292763116058705949),(1155,9002857885867424759941),(1160,14610298723676822274079),(1167,382836208453361669),(1172,8412237773999182356521),(1173,869298094323564692),(1178,1157565308946219104),(1183,1008892638194090080),(1185,1157564208629153856),(1187,1157565308946088000),(1191,2398346976349900767263),(1192,2398346976349900759069),(1193,126459139391593),(1194,1080990366620786742),(1195,116011228913830),(1196,104465954169013),(1197,554659404806723919120503537800),(1198,69827377938494),(1199,572025880072085535),(1200,69827377422367),(1201,77380661164109754017267869),(1202,954862087519248519),(1203,2066274051777483743252),(1204,544759509646406076895413289100),(1205,828761847977091205),(1206,531458844581601302),(1207,9445881522748330311893),(1208,1080943079768596521),(1209,572025879938170940),(1210,4058752127206894788649),(1211,8744711522236567945300),(1212,1085495067840979080),(1213,101709120962600),(1214,4353927054535982620742),(1215,9408979022452780179644),(1216,9445872497405053116589),(1217,106113677393950),(1218,6789014361455290810398),(1219,1148557007965921461),(1220,91268995678343),(1221,9261364533069014925476),(1222,9335151512112632447172),(1223,101709120978984),(1224,30240126828564),(1225,101167217770643),(1226,15504023718),(1227,1892562),(1228,8523849838),(1229,1099002018432434381),(1230,572025880072536126),(1231,77380661434362020106969276),(1232,120960574963893),(1233,2150098843603716459575852614696964),(1234,4686026973214279131174),(1235,1035953273654026336),(1236,414377900465750036),(1237,69827377872958),(1238,106113676853276),(1239,81919253839900),(1240,1139532216055480416),(1241,7822288786995836600404),(1242,1153054010859290784),(1243,55617340012280391290716192),(1244,6161743979463638966322),(1245,1153054011127603376),(1246,1143996227424780340),(1247,8523825214),(1248,1080945831702069300),(1249,9335137994714264248482),(1250,262470492037476332793191841836),(1251,9482765964655509372982),(1252,109412279795844),(1253,9445872513898734330044),(1254,9445872513898734166197),(1255,106115154305160),(1256,1153060608667254982),(1257,12349341831),(1258,104465954168979),(1259,8412674664949647474820),(1260,563017031214735420),(1261,9445872513899069612189),(1262,959367886975270952),(1263,4611938249146934599721),(1264,9372044968920882782356),(1265,139102516387987),(1266,76471679385119244112109703),(1268,9445872508950931939516),(1269,9445872508949925167261),(1270,1720455),(1271,117111746961555),(1272,38387564029689900451569696),(1273,454896551404675113),(1275,810736450055700532),(1276,954851638131720256),(1277,4280113056093489889316),(1278,88521222914112),(1279,115455633956902),(1280,88521222914078),(1281,9408979015304142626978),(1282,5192923322689463487415883728756756),(1283,69826907955262),(1284,77380587593335931865440464),(1285,116010826260646),(1286,950362887817699492),(1287,77380587633871626576699580),(1288,69826572509246),(1289,140200686051509),(1290,9445746390018014355616),(1291,1153060608667254963),(1292,8080619758073603588243),(1293,314470321470415540720478142508),(1294,1044941228570157225),(1295,4612100382582213353508),(1296,626467786025566774630070681732),(1297,106115020071048),(1298,122105418783585388170838045),(1299,8892199939422498898056),(1300,9445872482560236716189),(1301,4612235521359775965213),(1302,17047142519),(1303,4169450606598088564777),(1304,117111746961556),(1305,10738630801),(1306,508960090381066257),(1307,12349341841),(1308,31435871780643096209276935),(1309,4685765759488022167590),(1310,69521056619354309393874973),(1311,12349145109),(1312,828750302903599237),(1313,1099010815733571789),(1314,12349415572),(1315,35062649252997782615531561),(1316,40546241087151245450890641386961707046),(1317,4685765759487552258079),(1318,4685909879623967440927),(1319,6641539505103940542516),(1320,309520072839564499570345345060),(1321,6789217066326187851933),(1322,1139514621721690274),(1323,4612235521360111607837),(1324,4279914871868275204132),(1325,117110337872032),(1326,1135033565236396137),(1327,1135039058768003177),(1328,4353710855362368151590),(1329,572024230267854903),(1330,571992890495377446),(1331,1080990365010173982),(1332,9335178530961617551548),(1333,31435797804513967284232230),(1334,50476822387965778649808937),(1335,69827377856604),(1336,140200551833772),(1337,14905446628855839596585),(1338,8855464076159572877366),(1339,4611978786491785977888),(1340,9445602263833815408807),(1341,981901280825409620),(1342,9002857885867559002276),(1343,1135032461698236521),(1344,981897982155833478),(1345,4538421492678432038932),(1346,37480832969660160073408558),(1347,4538421519069932724292),(1348,869298644079460514),(1349,633898145016036472505312231584),(1350,4169419059958408093734),(1351,76472859940697968619978892),(1352,1139516821281816738),(1353,2393581841686059310781693809704996),(1355,309520072839564499570345607236),(1356,9003051565393433100421),(1357,869298094323564677),(1358,37783211921946417150992404),(1359,101167351193651),(1360,5071206583964256817014012013215784),(1361,633902378470018916152197423266),(1362,959367336615452819),(1363,1103508364892496040),(1364,66499000599473590939918484),(1365,35061984985563544215240733),(1366,4169256928723025199145),(1367,4353724365611360108575),(1368,563017031214342189),(1369,35062575281373903055134761),(1371,7084252354570109820981),(1372,544757996422839463842226282537),(1373,134154714382484),(1374,851268844621643832),(1375,9445881522747256512685),(1376,1035953270835454006),(1377,42540427933790804778730348264128422098),(1378,69827176570983),(1379,1144019871287582878),(1380,1622163),(1383,4353927054535982620710),(1384,4686036008453026578461),(1385,572025877857533981),(1386,73752887558569537844977832),(1387,896317493198864519),(1388,292768064666509344),(1389,9408668240540769550498),(1390,8486448130995493683368),(1391,101166278246535),(1392,12953395348),(1393,76775644847480476873769104),(1394,4685909879624235917343),(1395,9408668240540568223906),(1396,1144037465487163550),(1397,72846082535910472508784797),(1398,38387933203293494263472198),(1399,1153060607928934560),(1400,1144037465487196318),(1401,1892499),(1402,572025877857476637),(1403,292763115588919313),(1404,105011884302454),(1405,12349341829),(1406,4169256928723025199149),(1407,38385793101724776877252637),(1408,1071983719068778662),(1409,15369674900),(1410,69827377725500),(1411,121504558719036),(1412,7342335623273948921894),(1413,140203907670245),(1414,8523849790),(1415,846777897163235461),(1416,1044962122310688903),(1417,15973802213),(1418,17614360195764928077432756408097587204),(1419,101167352160422),(1420,1085473625552068770),(1421,9335137974922383736992),(1422,131956697530473),(1423,15369732309),(1424,117110941851817),(1425,8855473099851636269140),(1426,37783101295547713161920529),(1427,1013422629388877957),(1428,1022420481855627428),(1429,463901001410486280),(1430,14295793845),(1432,1040432681274720391),(1433,3726494533608876089364),(1434,9372026932528314458153),(1435,9371810785588952809630),(1436,6530890553210060480550),(1437,125906363785349),(1439,101167352160431),(1441,17047535735),(1442,4685981960860727042096),(1443,828762948696612999),(1444,1044962121102721159),(1445,12818833533),(1446,105565330546729),(1450,66497856797758229383905413),(1451,56631627399206),(1452,572024230469492798),(1454,1153045214430625985),(1455,8855391997672062066729),(1457,123709689569415),(1458,12349530275),(1460,104466155503799),(1461,106113677393948),(1463,106115624263858),(1465,1135011022027219100),(1467,8523413684432390840382),(1469,9297978754048064987190),(1470,9298194926832661831741),(1471,3726535069854014447636),(1472,14905446628856175190060),(1473,69827377356839),(1474,4685765761687112384543),(1475,4685765761686911057951),(1476,959359089606967336),(1478,116011430297783),(1479,15302557813),(1482,1144014365272825887),(1483,4169256928722756567057),(1484,292766964819157021),(1485,783718705347584134),(1487,1080989269122424916),(1488,131956832239721),(1489,981897982156128310),(1490,106115020095621),(1491,16913301621),(1493,1135026966690889852),(1497,1035947774888738918),(1498,4612172464368527310884),(1499,1080994217999442085),(1500,572024230805119055),(1501,3726535067654991265837),(1502,2056390),(1503,127558852673672),(1505,1148557009173881022),(1506,4169256927623245013024),(1507,860223266982658080),(1508,12147966099),(1509,1157565304919687264),(1510,106115154485407),(1512,5054876281347210813476),(1515,35667149065325183895003177),(1516,4612068857384821760029),(1517,936862535100989575),(1519,139102516822221),(1520,981897982156210240),(1521,4538430500977198424102),(1522,1144034165945630846),(1523,106115624263861),(1524,3136239257296285614109),(1525,109411876782108),(1526,486445941139210276),(1528,138546250604604),(1529,572025879736918076),(1532,563013731270221853),(1533,572024230804594735),(1534,9408979022453853921468),(1535,14765695109),(1536,981897982156013608),(1537,9002880406064719110292),(1539,38387232159441056772317225),(1541,4685765759487552249885),(1542,105561572507678),(1544,9335151509363181977757),(1545,563009333223759925),(1546,138546921832478),(1547,4280131071041889673284),(1551,8523358267),(1552,134702322122836),(1553,130857454854370),(1554,140203907670242),(1555,9003051565391419875492),(1556,100064014286878),(1558,1293579345428993992966951144645970544585490438),(1559,108312969494662),(1560,4611978784842518364191),(1561,31435797804513967284232200),(1562,1892565),(1563,2398355985748245848081),(1564,14905446628856040955950),(1565,6198808639032118452264),(1566,463926291654434857),(1568,623995532539951397781544075412),(1569,563017030878896181),(1570,9335178535359059173437),(1573,4685765759487485222944),(1574,8892375605650314944687),(1575,81917643251765),(1576,463904850171043881),(1577,132506654998664),(1578,88521222651934),(1579,14315123785353289572356),(1580,123705863176220),(1581,572024230267830327),(1582,140201960308766),(1583,116556688949278),(1584,123705862881296),(1585,112163072237632),(1586,3837386691973973729321),(1588,869299743725289634),(1590,9261364504478491115668),(1591,15503868039),(1592,1080983771162443888),(1593,14295670917),(1594,15100870713),(1595,8560316187477793636484),(1596,415996518293870381373436919848),(1597,70126220951332925597876358),(1598,1085495066833854599),(1599,72544109475047531231707272),(1600,127557309087877),(1601,76473782561666368001384636),(1602,702640713217089569),(1604,31435871591491361634066468),(1605,5963320608758734235036160794886150),(1606,9003096605238199337156),(1607,114905475416096),(1608,66498484090639526938181777),(1609,9445881521099398168751),(1611,1144046262788169902),(1613,3800322043949963690031),(1615,2398328960301452754964),(1616,4612100380382988746797),(1617,116559507628072),(1618,123156577296424),(1620,4686022498755535159343),(1621,69827377897575),(1622,117110337593480),(1623,101167217770629),(1624,6789217063027384287272),(1625,76473782561672966145056988),(1626,711647912471830561),(1627,1080989269927731296),(1628,7342533810797430243462),(1630,108864000680102),(1631,4169450606599229415441),(1633,101165741252743),(1634,572019281995767839),(1635,106115154313364),(1636,4685765759487887794205),(1637,1157557610485874752),(1642,1745094),(1643,38387896309778955612127279),(1644,4686004453566874837030),(1645,62871706577752443885592712),(1647,38387896309805347112812591),(1648,562996686424023069),(1649,292764215905869853),(1650,73751743860435318383739014),(1651,123707407458452),(1652,990895282853224581),(1653,76775645027646455489609894),(1655,106115624263846),(1656,14765695157),(1657,8855432568010047725680),(1658,562985691240456221),(1659,1720527),(1661,4611978782643293773853),(1662,864791196094169236),(1663,9335137992517052792977),(1664,9335178533710396661980),(1665,4685765759487552249873),(1666,10671521937),(1667,35061247097784547854753812),(1669,4280027466806761791517),(1670,382841706145816605),(1671,1013431426018943123),(1672,1098995421161300116),(1673,2398355983548215984145),(1674,69827377504311),(1675,463926290647785513),(1676,1031438677636071560),(1677,1080994217999245484),(1678,3578961115065449054239),(1679,9335137996365948010660),(1681,4611978785392207241236),(1682,571992890830938160),(1683,16980287693),(1684,139102516822173),(1685,16980287645),(1686,127557107253383),(1687,1745031),(1688,131957436235919),(1689,4462669916623847844076646281920657),(1690,1044962120297414791),(1691,132506520756388),(1692,10738630791),(1693,1153045214430617760),(1694,2007175),(1695,572025879736934462),(1696,125908376780947),(1699,114362498449541),(1700,130857454854310),(1701,117110136447136),(1702,77380144857966262831538351),(1703,1008927826794610844),(1704,11274756149),(1706,1062977070777794597),(1707,3578961118364319547421),(1708,11342708884),(1709,113812742635655),(1710,1745103),(1712,8560316187474505302087),(1713,1148557009173881015),(1714,60150848751903525773131908),(1715,1035927981732978822),(1717,15089914069593136472110),(1718,4685765761687112515631),(1719,4611978786491785797661),(1720,127557309087889),(1722,69827176177695),(1723,307041168638452088749129244700),(1725,3726625139097782788116),(1726,486445391383273513),(1727,633901772974235567991572135976),(1728,157908631861047200754963323570142096556038),(1729,77078356151918331220476061),(1730,1080995317645164711),(1735,1153027619761283231),(1738,77380661434356521609183406),(1739,2150098845719558045365482201071620),(1740,9445872513899338244253),(1741,1139536613564719249),(1743,571991241295061030),(1745,4279937392065435312148),(1746,4685765758937796517920),(1748,4169459613796068098093),(1749,123709689569413),(1750,68916926115772029073621128),(1751,124807321944247),(1752,1144040764491153513),(1754,17613995112394178188941906138840055814),(1758,77078356151939224357576866),(1760,3732416498163052525223909576319008),(1761,1157564208629399648),(1762,168799330070611756824142206481096799272996),(1763,9003078582042522960077),(1764,9003002016997144002708),(1765,14905446626656480772125),(1766,4279914873517609754644),(1767,1000293939048362537186100584480),(1769,554640663098753031765972418592),(1770,122406174444905658178387972),(1772,1008923424519667808),(1773,59546569953710239407054889),(1774,262463237855265752723526688774),(1775,1139543212379906212),(1777,3726494533608875991045),(1778,139102919499972),(1779,1080981018557595760),(1780,132504104542374),(1781,7084369465202650300469),(1782,7268503610982702424105),(1783,9445818463005819134128),(1784,1085495067438268552),(1786,8486511133003174191143),(1787,5192925804921273132636621099106478),(1788,65894242622850078675615876),(1789,4058770141607484596265),(1790,12349243525),(1791,9445818464107209818161),(1792,67706413686976837958770751),(1793,127557309071505),(1794,4685981958661636284457),(1795,752170964343390311),(1796,17046618219),(1797,120960574849181),(1798,9482765956958927716392),(1799,1293587512205800090537105071940895644122775558),(1803,270246217769000979),(1806,12148088980),(1807,1035953271506542656),(1808,1080990367291875392),(1809,1080989267780247616),(1810,5497584628317693558825),(1812,127557309071495),(1814,132505782591621),(1815,9371765736939972976680),(1818,14631420108),(1819,16980385985),(1821,8892109854234201129096),(1822,626471413208899039531325980860),(1824,16845365310),(1825,117111747141780),(1826,100615649919123),(1828,604170356437490911234453151805),(1830,4685909879623765975069),(1831,4686035998006323879967),(1833,1013431426018992285),(1835,4611978786491785977904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1215cc16f0f85 0x22ac266c32502a2 0xd5c1c9839911b2 0x24ec2b9883b0572) (w 0x1e5e04c87f70dee 0xd5c1c984cd11b1 0x15c441d893b0572 0x22ac04c87f70ae6)) (q (w 0x34ea15cc79713b6 0x15b415c8bb302de 0x20445542b98ab6 0x5445258c75064a) (w 0x1d2449d85731076 0x23643a98937052e 0x2643fb82b90eae 0x115c50c84288103))) (q (q (w 0x1cc30b40998926 0x120e50a84828573 0x2452266c5e71689 0x185e3608ba71606) (w 0x1d2627c85450311 0x1f623cbc51d1245 0x29e23e0c0df019e 0xa5403047c396e6)) (q (w 0x1862030c1f903ee 0x37744c8461980e6 0x22ae18d86c314b2 0x2452478c4551ae1) (w 0x248c61a89db8a3a 0x29fc2f489390492 0x28ca4f3c89914be 0xebc2e987fd02f2)))) (q (q (q (w 0x238443083151132 0x38c68249f58672 0x20841d885d2942b 0x37242bc8555129a) (w 0x28543fe816910f6 0xce44708861062a 0x1b6c071833b1132 0x13e42a289a08af3)) (q (w 0x1544071826c90f7 0xcec07189f4942b 0x155441085791082 0x339a2bcc92319e2) (w 0x27d62bc892301c6 0x21ec50a85751755 0x15e452d45759246 0x21ee1db80b28af3))) (q (q (w 0x5ec0bc88e10ffa 0x31d42ba894d0af2 0x27d442089231132 0x31022bac0e31c3a) (w 0x13ec3ba81170216 0x38c07e86190db6 0x1ff2085c5750b0e 0x21041d780b71466)) (q (w 0x218419c88e10216 0x352c44c8a5b062a 0x1dba085c57501c6 0x289407680ef033a) (w 0x5ac41082ff13f6 0x232c0e480b70ffa 0x275c49c88990f56 0x30d470e842f125e))))) (q (q (q (q (w 0x250459686171606 0x52c2ba80e31202 0x29142788618822f 0x45a0cec0e30202) (w 0x238418a8c7313ce 0x42c0ce833b0672 0xcc28b41179082 0x67636d80e30cae)) (q (w 0x57c27b857d1881 0x1b6c071810b022e 0x3592085c5750b0e 0x45e16680df019e) (w 0x2e5a27dc10b13b5 0x1ff447083b7063e 0x15c40bc817b129a 0x14740a189231082))) (q (q (w 0x181410089491312 0x52c03d81ad1006 0x115c42488cb11da 0x245419d80cf0fb2) (w 0x146a0a1c0df0216 0x1f6422b8143141a 0x387419d80df019e 0x15d627d89228287)) (q (w 0x248c0bd8b9911c1 0x23b406d882109f6 0x1f6422b88491196 0xd5c06f833b019e) (w 0x5a43cb41438286 0xcec47681431082 0x50e70e810b122a 0x145a2bcc6a518d9)))) (q (q (q (w 0x2c044cb45178d52 0x72432389390c2f 0x115c6cf87390382 0x218419c88e10762) (w 0x50c44c89d3062a 0x11545804657929a 0x7243238939132e 0xc846cf87390382)) (q (w 0x25341d881431132 0x4144c986188eeb 0x238419c86570f82 0x218407f46198eea) (w 0x186632b87c10c32 0x15d232bc7971229 0x1e5a30cc6190ae2 0x292c14887fd02f2))) (q (q (w 0x15c4420814b129a 0x50c44c86190e0e 0x42e470810b122a 0x42a0a1c3af0165) (w 0x186427d892302d2 0x42c0bd85748217 0x178460b410b8c32 0x17fc6d644fb8d7e)) (q (w 0x147410988a48aeb 0x6e614b81b88427 0x229a30cc177146d 0xabc15247078426) (w 0x115c03b8cb8854b 0x1aee36f86ba855f 0x222416a8af90619 0x27dc19981bf15f6)))))) (q (q (q (q (q (w 0x1aec45a86df113e 0x22d445380311166 0x1acc4cb40318426 0x15c43834213984a) (w 0x286a018c0310d77 0x36413a47758de6 0x1e5e355872a84eb 0x1db235dc6bb1169)) (q (w 0x18fc71e47ab875a 0x22742b98a4e8f83 0x5445cb40318062 0xc438347d9875e) (w 0x2c62018c4150d76 0xe3436a89c315aa 0x1d4c50444158566 0x1c1e0e18a928d77))) (q (q (w 0x314424c3750f59 0x34dc59c89ba90c3 0x227654480309113 0x316a44fc38d0061) (w 0x22961d881c9134a 0x229e2b6856f0035 0x20162cd85f31009 0x220229cc5391229)) (q (w 0xcfa459c6a9065e 0x22d607e80ff00ea 0x2aa2480c51d1231 0x240448549d78a9a) (w 0x276e637840c9203 0xfaa4f3caed1589 0xb2c16449f58c3a 0x73413282708593)))) (q (q (q (w 0x27de1e082690caa 0x19540e685fb04e1 0x24b2134c3c104d2 0x356458188971566) (w 0x59c627831b0d86 0x28264b0883e84e3 0x1bb43e2891304e2 0x14b423342719292)) (q (w 0x225c29e84668f8b 0x2c0c6ac881f125a 0x115c2498de71462 0x25240c3851b0af6) (w 0x2b8444b4a0d89ee 0x2c0c4968467142b 0x13dc28d84571bce 0x28340b6881f0a7a))) (q (q (w 0x147448989490636 0x143a138c2711296 0x119e29687091bda 0x12ec4eb84ab18e1) (w 0x4ca25dc961107e 0x15fc6798c710a56 0x2ed438284bb1296 0x1e6c24387d508ce)) (q (w 0x167c58e819b0e0e 0xc6c36186e3127a 0xdcc1b083570586 0x3741e588971462) (w 0x9c41ba881f02da 0xe2407e43619292 0xf2e0c383511a82 0x3741e583611259))))) (q (q (q (q (w 0x9c41ba881f02da 0x147448942719292 0x19aa138c27106c3 0x2c521e5caf308aa) (w 0x1b8c4b6830504ce 0x103225dc2c30636 0x19ae15c80fd00d2 0x24b4217884d1429)) (q (w 0x30d449b8b031576 0x13ec62287ac8e0b 0x10bc21e8509125a 0x142605e89370da6) (w 0x379423784b518e1 0x1a422b8bbd0a12 0x349c61a87051bce 0x9c428e89130da6))) (q (q (w 0x14262b8892084e3 0x2822382c0cd0819 0x2524284894b0ae6 0x252a284c9211c6e) (w 0x15cc41f894912c2 0x14223eace370ae2 0x1544136427184e2 0x264c4e9840c8a13)) (q (w 0x114c2364a09995e 0xce40b38a0888a7 0x28561388a0d8062 0x2aea50cc3391411) (w 0xc251bc6db19ca 0x293e1388a199432 0xc44908b2106c1 0x270252dc7d504e2)))) (q (q (q (w 0x2c0c1b049c18a3a 0x27044904a5f9382 0x297e52f89209383 0x2ff44c38bb705e1) (w 0x15ec620438d871a 0x1adc28e891314ff 0x24da549c92105ea 0x1d1423c86650e76)) (q (w 0x189437586ef0f36 0x1a3c387825d0c4e 0xd5c2048a8907f6 0x252429e8bf91526) (w 0x23f449e8187071a 0x5b440f83391242 0xd821c6c92d0d7e 0xc44e0838d0db6))) (q (q (w 0x30d449b438d9242 0xc0428e81c91226 0xe344a583c30d32 0x296c44b832114be) (w 0x248450a883f149e 0x9c637182710faa 0x2b744f682d50819 0xe3627b8c350a2a)) (q (w 0x9c4464833306c2 0x147449044799242 0x14544f6840c8f37 0x1e6c48984f7195a) (w 0x232423c833100f6 0x13fc56e447984e2 0x2bec20682d515e6 0xccc3cdc9d311da))))))) (q (q (q (q (q (q (w 0x164028846e8fab 0x23f61958b1691db 0x11e43eac17b0fa9 0x20f2138c2711192) (w 0x31a45f383110f86 0xe8c1a4830c8f87 0x2346468830c927b 0x1d640098aeb0f85)) (q (w 0xb3449e49c188d6 0x320249ec46b061a 0x19b250ac5f908aa 0x5ec5454a4f8ade) (w 0x1a2252dc0130eb2 0xf3c1fc8257149e 0xfe6272875918d2 0x293a20cc4070831))) (q (q (w 0x1394344893d044e 0x95c4e0493d8eb2 0xfe420c893c84af 0x234412b8aeb0eb2) (w 0x139450a85710026 0xfe452d42578eb2 0x2854009857104ae 0xdd4032401389ca)) (q (w 0x4e199801284af 0x16521fcc2ad0259 0x4c13844198a46 0x24f602883108027) (w 0x2706564856d0925 0x4c09388a70d3a 0x2c6431c8df68027 0x11ec1e48c69079e)))) (q (q (q (w 0x1a242b8866c949f 0xab409686390bf2 0x11ac57587c3044e 0xccc23d84e50eb2) (w 0x9c400982ad824e 0x1bc637889c48027 0x2e6a3adc75b0061 0x1f0e0c1869d148a)) (q (w 0x1f0c4768115088d 0xb3418787bb16ca 0x6c60d88a9a94b7 0x296c22b84d10e21) (w 0xc3c3dd8b650f86 0x1cb40d8851d059a 0x2f9c41e8a891062 0xcac5e68b650f76))) (q (q (w 0x9c4018872f059a 0x14f440947c38026 0x181450e45378a6e 0x296e5cd869c943b) (w 0x454268844711d9 0x287452d84570e22 0x20c454481b10e5a 0x2f9c47e87bb107a)) (q (w 0x218c166832b179a 0x4c138872f0f86 0x284c49241b18062 0x284c13880130016) (w 0x293a0d8c0310362 0xf4c26d812d0bf2 0x16142688dee825b 0xf4439286f90657))))) (q (q (q (q (w 0x31a431b83c91632 0x28a46a746f98eaa 0x4b400987550666 0x1d541e48b1918d2) (w 0x4c37c86d304e2 0x1d5463486370e52 0xf3c0938a9104e2 0xf260058924825b)) (q (w 0x1d54096833311a1 0x1ad4189463784e2 0x1be62fc8c4d03c6 0x124c24480730ff1) (w 0x1c7435c82c105aa 0xd5c36186350e2e 0x122628d859d1aa2 0xcac1868523142d))) (q (q (w 0x2c6c5c689e50912 0xa8c3aa83331b1e 0x4b40098a910df2 0xa8e0d882710c6e) (w 0x18bc20786b516dd 0xb6c15185ff0da2 0x18dc1c8812d0362 0x7546f4412d84e2)) (q (w 0x9c431b8a91025a 0x1e941e3412d824e 0x30e46e742a38f22 0x1a7c621432b9896) (w 0x19cc05e8466878f 0x1652207c19b176a 0x2cc4206446789c2 0x122616680df019e)))) (q (q (q (w 0x2ae21e3c3c705c5 0x79450546378f8a 0x294237cc9db081a 0x5238bc61d0d8a) (w 0x120a38ec5590a92 0x158c53d448389ca 0x35c17c47258a9e 0x18c21540d785a2)) (q (w 0x2a5a396c0fd04ea 0x1bc2362c61d0d8a 0x12411446f19562 0x47453282e50453) (w 0x1b3c16183b10dce 0x8a418047a5862e 0x36d2114c2c30606 0x47417082e501de))) (q (q (w 0xb0c17e80050f4a 0xbfa3d2c3170d9e 0xbf400283030592 0xb0c18e871e8593) (w 0x1f0e51b80308e3f 0xbf4002837302c1 0x5b406d80fe82c3 0x30406381608f8b)) (q (w 0x6f627c81bc82c3 0x187438185a30e2d 0x168e5888b4889f3 0x1c5e38e8d0f0851) (w 0x11c238ecdab1901 0x37e222cc4591622 0x30ec44c47f9802a 0x2a02468c8851063)))))) (q (q (q (q (q (w 0x156468785490036 0x5ce0b9846691db 0x38d2233c01b0ff1 0x74a2a7c54f0ac6) (w 0x157471a47f986b2 0x15fc6de88fd8a96 0x97467549db830e 0x27962df81c103a6)) (q (w 0x20e250bc4d91c69 0x140c3474a1d8ae6 0x2164364870305c6 0x72440845038c3a) (w 0x1eae1d387aa8e07 0x30020b9c55902e5 0x15bc2ca84d90ada 0x20461bc89ca89b3))) (q (q (w 0x14321c5c38b0061 0x110c68d48598886 0x2afc28680270af6 0x15fc1bc881112de) (w 0x1d2c37b86d309ee 0x115c2cb4811908e 0x31042868b890932 0x1f422cbc43709ee)) (q (w 0x162c3b481cd095a 0x2fe43478b5712fa 0x1eb405f80c31472 0x115444889530b32) (w 0x1af437188870892 0xdd4161853d08c6 0x12645ff41cd911e 0x1b5c0e68cd4895b)))) (q (q (q (w 0x10dc59680310b2e 0x15ec4148c01029e 0x226409085870b06 0x33dc44d88111136) (w 0x28c20e6cca309ee 0x1474445859781ba 0x336a408cc010fa3 0x2ffa0b8c171056e)) (q (w 0x15ec40842b790ee 0x73440388118afe 0x263c02341cd9136 0x2e24721404787d2) (w 0x13dc3db87bf0406 0x15fc60048779946 0x21de44188770af6 0x21da483c9070061))) (q (q (w 0x22320e6c89b039a 0x73644d81cd0ae2 0x226243bc5711135 0xf0c2ca8d7f161a) (w 0x1d6427285731052 0x19bc0098883039a 0x32944bec56f02f6 0x141c10380309397)) (q (w 0x1b4c4e688830e4e 0x22643758e0d025a 0x1cbc1f4895d0e6e 0x222c0e6866f0dbe) (w 0x272c6ae888a840f 0x28a62c088288e4f 0x27b440e8aa71541 0x81c1e18883131e))))) (q (q (q (q (w 0xfa45ff8c350b3a 0x2c7c27b81cd0dbe 0x1c9c3978ae91116 0x81e0e6897d0276) (w 0x81a40ec5f91a91 0x81e4be888d0a3a 0xc44bd8ba51961 0x1f1a4bdc16707d2)) (q (w 0x1aac034810f0176 0x372407e8c010d52 0x2ffc70580dd086e 0xe3c04440bb908e) (w 0x11fc0b189d70262 0x349c2be8c008113 0x201a087c88b1132 0x59c0e680bb0bbe))) (q (q (w 0x81c414810f12f6 0x222c4be888d0e4e 0x177c0e641319396 0x81c414810f12f6) (w 0x272c4be888d0e4e 0x1f442a68c00821f 0x222c098810f100e 0x25f444687271396)) (q (w 0x11c4b08828821f 0x734600854d0176 0x11e06e8a3102da 0xe3205dc9610399) (w 0xfa405d8883131e 0x2242023c0471452 0x221c4bd8c350e26 0x201c29e810f112e)))) (q (q (q (w 0x263c4ee4047808e 0x11e1f48167008e 0x220a05dc3330719 0x11c41480bb12be) (w 0x2772023c1cd0dbe 0xbf41f4898f02f6 0x2242098c047111a 0x30d444b81cd1a7e)) (q (w 0x7342b988290786 0x220c023888d021e 0x2f442440478262 0x22645c485068263) (w 0x58e27b89ed008e 0xf0c61a8a111121 0x2ec2c088831052 0xde40e6810f112e))) (q (q (w 0x11e023889902c6 0x199a05dc44f1ab5 0x1c720b1cb13097a 0x234456842078ada) (w 0x30042ab861e871b 0x35343a2438f8ade 0x92c1ce447f8cc6 0x2a72125c6f70e8a)) (q (w 0x36c018439d8d92 0x187e2c08c0081b7 0x262a168c2d10061 0xce401846a58d4a) (w 0xe561ca80308673 0xc20d2c1a50061 0xbdc01842f385e6 0x1c9e4ac803085ef)))))))) (q (q (q (q (q (q (q (w 0xc217ac2f50061 0x38c018437d86fa 0xbe617c803081c7 0xc2178c2f10061) (w 0xb6c07540e581ca 0x33e067803081d7 0xc206fc0df0061 0xb6c36e46d58daa)) (q (w 0x1b6e36d80308dbb 0xc236cc6d90061 0x6ac018433b8676 0xcb619680308357) (w 0xc2197c32f0061 0xb6c1d142cd859a 0xbae17580308747 0xc2167c2cf0061))) (q (q (w 0xe1401843838706 0x6b60d68030870b 0xcfa0d9c1b30061 0xb6c0db433f85b6) (w 0xe7e16d839e836f 0xc21ccc3990061 0x26840184397872e 0x256651180309107)) (q (w 0xc24afca7d0061 0x2c3c018497b9426 0x262e596803092fb 0xc24c7ca550061) (w 0x2b6c01849a19546 0x277659f803093af 0x2dca509cb290061 0x34c0184a2385b6)))) (q (q (q (w 0x28a6610803081a7 0xc2518cbe70061 0x13c40184a379806 0x3a6074803089e3) (w 0xc24c3c9870061 0x27340184a4f99ca 0x29465e48030939b 0xc21a7c34f0061)) (q (w 0x31cc01841838306 0x297e678803094ab 0xc2245c48b0061 0x264c01841ff83fe) (w 0x25ae4b580309327 0xc24b2c2db12c9 0x1eec0184a7d9642 0x2a0659d80308f77))) (q (q (w 0xc2386c70d0061 0x1e8c01846158c2a 0x27864f080308f47 0xc219bc3370061) (w 0xb6c5104a5394a6 0x18f631e80309443 0xc20dac1b50061 0xb9c01842338466)) (q (w 0x21e643c803085cf 0xc2544ce490061 0x24ac018418f831e 0x2a2e16d8cfc9257) (w 0xc22a1c5430061 0x148401845358a6a 0x220644080308a43 0xc2404c8090061))))) (q (q (q (q (w 0x1184018484b9096 0x2a3e547803088c3 0xc2549cb170061 0x15e4018410b8216) (w 0x145e28b80308af3 0xc208bc1170061 0x1224018419d833a 0x282650480308913)) (q (w 0x22d2459c8b30061 0x35c01848b585b6 0x105620a803081af 0xc20a0c1410061) (w 0x201401847158e2a 0x1f163e28030900b 0x92a018c0e70061 0xb0c55540e785b6))) (q (q (w 0x26d42ba84728497 0xb6e0bd84e50eb2 0x17d4510859b1531 0x1bc22bacc270b36) (w 0x18745dc820d19be 0xefc3cc46f18dda 0x1dbc3bf80f10772 0x133c50b400d801a)) (q (w 0x271421886c48773 0x83630e820d0a66 0xb3e167838305f1 0x21621c1c5250235) (w 0x2e21dfc4f70dae 0x351c1e540b98d2a 0x126c39443cb88aa 0xcbc39344cf8932)))) (q (q (q (w 0xf1e36483c68a4b 0x18741898e07124d 0x2e845868257074a 0x148458f8013055a) (w 0x13dc4cd86ab086e 0x4a156cac908aa 0xab449789390702 0x11542248d27163e)) (q (w 0x14bc18742ad9592 0xdd40d0889b0662 0x2534498893b0026 0x14846938b1f055a) (w 0x266c2b886ab086e 0x2b2422a844909ee 0x208c6558012855b 0x115415688211032))) (q (q (w 0x15c469389ef1592 0x27b45ff840c8027 0x4c4e042ad89ee 0x1422009c2ad003a) (w 0x7600e89c101a2 0x2ffc156c09f0d39 0x7400984f713da 0x14864b0883a8027)) (q (w 0x24e400988c30ae6 0x15c449d40139a4e 0x15b471a40138026 0x4c299c56f0a5f) (w 0x2bc2144013986a 0x11f2214cbff01a2 0x34bc5ff80d1015e 0x3352284c0130a12)))))) (q (q (q (q (q (w 0x4c28488a70852 0x4c05784268d2b 0x1a54453850f087e 0x15b400f40138a12) (w 0x4e284856f0026 0x319200fc3750739 0x9c446f40af889a 0x1c3c1ba898a8a13)) (q (w 0x1af42b88be50dda 0x545d5887d084e 0x742b7801b0742 0x154c2a285510aaa) (w 0x3692009c0130a5a 0x14b44b940158522 0xc043508c64803b 0x37c19d82f08743))) (q (q (w 0x242c5c789fa8a8b 0x29c0d585448aa7 0xeec5038678814f 0x2d7c39c864f0ca2) (w 0x242c5cf80a71116 0x1fc426586e711ca 0x12f421040a79226 0x29c2fa859b1626)) (q (w 0x5dc44f872f08aa 0xfa450c89f90786 0x2432053ca0d106a 0x20d41e180a71422) (w 0x1fc2053c913141a 0x27e40bb8537146a 0x204c1f489131432 0x31da265c07b12b2)))) (q (q (q (w 0x87c0d587d308ae 0x1c5426582b30c0a 0xf32265c33900f6 0x1d1400d86890c72) (w 0x1d3c2bd857f0cfa 0x162c32389170986 0x20d429b879312c2 0x2ef463b814b13f2)) (q (w 0x115c4e983d512b2 0xfa442f800f00d2 0x132c445890b0672 0x151633781b1117a) (w 0x19e648584ff13fd 0x60c33c8dfd0fa5 0x132c44581c90a8a 0x19bc0d888bd0672))) (q (q (w 0xdd41938a1e8363 0x242c52381b08a8b 0x243424681c91112 0x7c442f86bd0fc2) (w 0x2a1233cc74f0642 0x31446be82610682 0x504485840b0472 0x18d4176890d0cc6)) (q (w 0x1bdc0c080270ece 0x244c3a7885f122a 0x15fc53d8679091e 0x244c19089b30af6) (w 0x4c45e4141922e 0x248c2b988408303 0x7ec02e89ce85db 0x28c4193812d0be2))))) (q (q (q (q (w 0x38dc41b88bf111a 0x260c20843418e5e 0x2a44198883d054e 0x20b2205c863117e) (w 0x102c23584118ae6 0x2352176c2ed0682 0x99c176882f0ae6 0xed41e283c104c2)) (q (w 0x2c4a130c3a504ba 0x5e44b542ed8cce 0x124c6f88be08683 0x1ba41d043c590a6) (w 0x3bc18243a18392 0x18c46464305838e 0x33423e440b8872 0x724532447d81b2))) (q (q (w 0x17fc71684748cc7 0x19f63d58c568cf3 0x1b8c135826f14c1 0xb4417a426b8636) (w 0xd4606e835084df 0xda447785551245 0x202c1ba88ca8aab 0x15a624c85688d2b)) (q (w 0xe72321c49b0c85 0x38d238ac3750a7a 0x1d242a88b6317b6 0x10340348189087a) (w 0x1b5c27b82a111ea 0x1d262fa8d348e53 0x11bc47e85230ad1 0x1ca403484570176)))) (q (q (q (w 0x1b5c15088f5081a 0x10f427b83510312 0x6c26884528313 0xd4426d8e2886a3) (w 0x8b611688be86a3 0xa6221ec74f1925 0x1874312858b07fe 0x1f5c3c4879d0346)) (q (w 0x355c1fb83b31222 0x14f444384631126 0x30c009888d02b6 0x118c38a8a1f1942) (w 0x4c446853d06d2 0x1a7c37785831052 0x14f46098bf90e1e 0x226c35e8013111a))) (q (q (w 0xffe0e6888506d2 0x201c00988111119 0x187a1ffc89b07fe 0x393c229c8290afa) (w 0x201c3e88047110a 0x4c44683ff0bbe 0x6f467b8c0087ff 0x1b6c27b80e31a22)) (q (w 0x148c62041bd87fe 0x297c38081bd0c3f 0x4c1ff86db01c6 0x1b0c68341bd89ee) (w 0x22642c0837887ff 0x16ac2c54625837a 0x10bc27d8a4b140e 0xedc61a898b1122))))))) (q (q (q (q (q (q (w 0x223c31288291c9a 0x56c44d86df0312 0xde440384ab0afe 0x221c231852d0ac2) (w 0x6f444c8013111a 0x297a1bcc047110a 0x2214009888d1c9a 0x124a023c379008e)) (q (w 0x2f7c4238cd50af6 0xde627b81bd1132 0x22640238d2b100d 0x114c1bc889b037a) (w 0x13dc0de889917be 0x222c71b8ca4808f 0x91416641bd808e 0xec4026831303a2))) (q (q (w 0x99c34f83a51c5e 0x2b1439c89e70382 0x1b042f28237183e 0x11c44584631126) (w 0x8de32486e50e5e 0x3732026c04d03a1 0x91c1f741d186b2 0x2212122c28f0cea)) (q (w 0x32ac44c81bd046e 0xedc2b9882884cf 0x11c4458ca5161a 0x114e0238ca286f3) (w 0xd5c1c7857318f1 0x22343a984250ada 0x118c1bc889908a6 0x22121bcc267112e)))) (q (q (q (w 0x225c1bc84259396 0x21dc023888b04ce 0x22ba133c453111a 0x8f452c4379876a) (w 0x15b438e87c6876b 0x147444688ff15e6 0x11542fa80471116 0x1a8a133c2671122)) (q (w 0x16b41f844ab89e6 0x2984024896c8b57 0x15642a48c008093 0x16b6229888d04ce) (w 0x222c360801d04cd 0x114c4468877008e 0x300200ec8d11132 0x155c2a386258ade))) (q (q (w 0x99e229888d04ce 0x740bd8ce11431 0x11c4458463100e 0x99c44c8453111a) (w 0x742b785ac803b 0x189200ec453111a 0x2262133c5590a92 0x43c3a988850b4a)) (q (w 0x15cc4148381112e 0x7444784d90892 0x226c56488910dca 0xae43e38af30ae2) (w 0x22621c0c26702de 0x43c3a988850836 0xd5c1bc80028a93 0x1aa43ab872b110a))))) (q (q (q (q (w 0x181c37889971132 0x127c36f8549112e 0x2d8c2ee848f08de 0x20a405e80db1136) (w 0x15b463b8bbd114e 0x1a42b98d390ae2 0xe04007804508ae 0x224c0b7826709b2)) (q (w 0x11c445888708c6 0xe1a001c01d111e 0x136c31a89eb08fe 0xc229888c84cf) (w 0x1f3c32c818c8007 0x91c25743818f5e 0xe3e2b6838e848f 0x15bc7208a0f1801))) (q (q (w 0x2bfc1ab86d50ada 0xc4038463170a 0x15dc41483b70296 0x43c442838f0ada) (w 0xe3c1c68898871f 0x222c00e888f0d96 0x43c0018807008e 0x11c4458ca510ee)) (q (w 0x11c212888a821f 0x20c4569889a871b 0x222c3a9874d1132 0x43c0018807008e) (w 0x11c4458ca5071a 0x43c11b8896821f 0x5e403b803a846f 0x20a460582870fca)))) (q (q (q (w 0x15b41dc85730796 0xc403801d08c6 0x114c446810f112e 0x8dc448403b808e) (w 0x114c44688770076 0xd8c0de88988077 0x224c443801d111e 0xec44281cd0dbe)) (q (w 0xc403810f112e 0x762ab89e88007 0x38d201dc33d0005 0x1b0c61640478c76) (w 0xc7c17e80050586 0x6f60bb82bc821f 0x26a20e6c3691789 0xf741894237885e))) (q (q (w 0x2e45ac42bd83c2 0xda4281433d8c92 0xc1e183870e871b 0x20821c7c347073d) (w 0x28aa1cfc5370a72 0x12142b243dd8a5a 0x34bc213442588f6 0xce453e84f101d2)) (q (w 0x3a627b898b031e 0xe2c1be838314a1 0x1b6c0c78a4f084e 0xce4094898b14be) (w 0x14c66a418f81c6 0xe2e07183390202 0x109e06f83390201 0x109a10fc21f0005)))))) (q (q (q (q (q (w 0x264c206442780e6 0xbd2229c33902f6 0x216a231c6d5113e 0x109c22983391326) (w 0xdf4295811a895f 0x13fc39788ba89b3 0x216c52884af02ce 0x6ea278c42708a6)) (q (w 0x140e4958339148a 0x140c115857b0235 0xbd436c84f1124a 0x12bc4fe816709b2) (w 0x33c1688a5107d2 0xce4213845310b6 0x1be44b088be884f 0x5c19c8cab1236))) (q (q (w 0x111a229c983001e 0x12be05d84730bfe 0x3c38884b500d2 0x114c39781151242) (w 0x2732229c45702ce 0x13665de81151a9e 0x1c44278c4470175 0x246c3238b130a07)) (q (w 0x4540078a110e72 0x256a29cc72f08ae 0x3c17384470176 0x14e2173c06908ae) (w 0x248451888bf0786 0x115c26c87550806 0x27f439784530216 0x114e4c1816707d2)))) (q (q (q (w 0x227c4c384a317f9 0x127c24d846e8a93 0x1d246fa81f68937 0xc8414a85d11232) (w 0xcdc2e889188aef 0x136c49085770006 0x125c2ee801908de 0x24240c9823700d2)) (q (w 0x1aa42a4810b09de 0x1a419c8101017a 0x15ec00b857f08ce 0xa1402d42378a36) (w 0x10241fd874504fe 0x1a411b82f3113a 0x5dc3f980190672 0x42c2a086b7177a))) (q (q (w 0x5c2bf84670a92 0x249428d86a90af6 0x16e5b5890908a6 0x16a11bc6d50a91) (w 0x24944bd88bf08ae 0x16e074842708a6 0x274a074c6b308b9 0x6b400142858672)) (q (w 0x109c02d8284835b 0x202c4b0882280b7 0x5ec4e942859002 0x16e213805b0672) (w 0x109e19c819d031d 0x114e35486b705e9 0x2432233c3390f89 0xfec64945498a3a))))) (q (q (q (q (w 0x64c4958579113a 0x8bc2a481c903f2 0xc8419c874f0426 0x2d7a1fdca190006) (w 0x286407983fb0a3a 0x109c03b800300ba 0xa543ef43fb80d2 0x2cd4506847912c2)) (q (w 0x258400542958b0e 0x15e628e88348aef 0x60a14ac2950aee 0xfec14a81290a3a) (w 0xce40348077084e 0x1f6a094c05b0006 0x148449d42958556 0x294214ac29515e6))) (q (q (w 0x265c1be88570236 0x3cc2bd85171256 0x283414a84671432 0x2cac19c807300d2) (w 0xc19081fd0326 0x31ea094c12900ba 0xa565798455085a 0xaae06782d105ed)) (q (w 0xa544a988570db2 0x177419c807300d2 0x123217bc0030bd2 0x1a421382950a3a) (w 0x4a417b80330bba 0x22f2094c05b05fa 0x1cc0c782958a3a 0xf3c52d418f80d2)))) (q (q (q (w 0x63c0938a931462 0xce4094807300d2 0x2c94485412980b6 0x1c420c7c7f116be) (w 0x28d4284821308a2 0x1acc28e89af0fe2 0x38c2c38455132e 0x17fc647847285ef)) (q (w 0x60c48684570362 0x14dc1ea861902a6 0x256419c810101c6 0x6c451a84788363) (w 0xbdc28e89af0fe2 0x186408080e30a6e 0xce41f4895907aa 0x4a6094805b0b0e))) (q (q (w 0x45c518840309b1 0xce436a889f146e 0x147402d41b1827a 0x33c168846285ef) (w 0xe2c3e1437d8672 0x24321c5c33901c6 0x29e414181c9103a 0x104c31e83e71b3e)) (q (w 0x29c3aa84150b66 0x20d445e83c30642 0x161c19c81670362 0xe2c48b813d0006) (w 0x28640b68a19113e 0xbdc094810b00b6 0x8dc6c18d4e814f 0xe2c05381b1930e))))))))) (q (q (q (q (q (q (q (q (w 0x42c36a889f027a 0x16c2c383390252 0xce436a81b0814f 0x132a094c18703fe) (w 0x161c0ff83370a3a 0x4f6085807b030e 0x16c05385870252 0x6c619c8a448253)) (q (w 0x37c206811505cd 0x1ec28981b102ee 0x7c419c83e91432 0x4f42c3837d03fe) (w 0x16e02d80a70252 0x146a053c0cf04dd 0x45427841299392 0x114c28d413d8e22))) (q (q (w 0x24220d8c10100a6 0x19c00141ff8312 0x8de1668b3080cf 0x9be2ac84df16b9) (w 0xd12141cac30e45 0x2302173c6c9060e 0x14f434742f78312 0x272466a430786ea)) (q (w 0x32b41178128866f 0x213c093869c845f 0x49c637822e824f 0x32b419b4127995a) (w 0x102439540198032 0x86c001422f8e46 0xce642489228437 0x1e144d88dc712dd)))) (q (q (q (w 0xd162bd857f128e 0x10321beca270005 0x10321c5ccad0032 0x1f843c243cf95e6) (w 0xf9e431857b0afe 0xfee1b4831f07e1 0x22fc6f489750005 0x197c48d827f0c8e)) (q (w 0x102622488631522 0x10244d3824b03fd 0x1b0c1ab88bf0636 0x197c1c98815113e) (w 0x246a0ffc8631522 0x24842f28cb7132a 0x102624b87848497 0x1acc293838908a2))) (q (q (w 0x275a20ac5f910c6 0x1cec0574427865e 0x15f43c240af8b32 0x984654442d8b02) (w 0x118e248862c88a7 0x82056c0290159 0x2002233c85b02b6 0x3fa23cc15b02aa)) (q (w 0x534419448d81b6 0x8606f80cf0042 0x2a4a248c14b01fd 0x52c248802115be) (w 0x52c4e94021865e 0x33c15644cb865e 0x842658ce701be 0x2d1a010c3e9065e))))) (q (q (q (q (w 0xcbc24844cb859a 0x2282010c02101b6 0x55c40a4491996a 0x1eec5298c850fe6) (w 0x37c07d806d0066 0xfa404f832f0296 0x1e442d40338042 0x36c07d88b30996)) (q (w 0x1dc07d406d865e 0x20540ab87f3065e 0xfa40a5803300da 0x330c233409f8042) (w 0x1fcc04f80cf01f7 0x20dc036881502ae 0x841f4832f0296 0x3ec642406d8066))) (q (q (w 0xcbc06d80cf08f2 0x52c07f80330042 0x2052019c06d065e 0xcc0a68155091a) (w 0x860a5832f0042 0xce27285ff0d75 0x267a00ec7530039 0x15fc71a406d8dee)) (q (w 0x1a94395409f8af6 0x119e2b0872481f7 0xa265c6d11319 0x1b6c06b44d98c0a) (w 0x8de197823681af 0x16ca216c5730859 0x1b9c3b244df830e 0x9d60b5827489e3)))) (q (q (q (w 0x1202289c05b1165 0x1b6c01844818d92 0x145e72987168063 0x10f20b8c4e302e1) (w 0x62411943d787ae 0x45e19781168467 0x20f221ec32f0911 0xc74381448996ca)) (q (w 0x149e220867889c7 0x1221ffc32507fd 0x182c29f40498dc6 0x158636885748a7f) (w 0x11da2bac3691511 0xc7c3ec4477863e 0x169606388688aef 0x121a1e3c369078d))) (q (q (w 0x1b7c1b143198632 0x50e18f814286c7 0x1cb2243c6ed19ad 0xc8c19545ad82d6) (w 0x16ce37289e68657 0x2f12302c6d313b5 0x17ac2e843238646 0xa0e36982828ba3)) (q (w 0x27da305c329016d 0x1ba413446258dca 0x18b618e89f084d3 0x32073c74701cd) (w 0x103c31b400d8162 0xa9e1538002881f 0xa154c2a90005 0x69400141a7834e)))))) (q (q (q (q (q (w 0xa7614e8002834b 0xa159c2b30005 0x17dc00146018c02 0x180e30180028bef) (w 0xa2fec5fd0005 0xad400143318662 0xa7e14f8002856b 0xa108c2110005)) (q (w 0x1ec001407580ea 0x1c6038800280f7 0xa0d5c1ab0005 0xcb40014335866a) (w 0x8261048002865b 0xa0eac1d50005 0x76400141d783ae 0x77e0ef800283b3))) (q (q (w 0xa0eec1dd0005 0x6bc00141a98352 0x8061008002835f 0xa0edc1db0005) (w 0x85c001433b8676 0x85610a8002842f 0xa10ec21d0005 0x7c404940038432)) (q (w 0x7a60f881e88127 0x7aa0f3c1f103cd 0x7c40dd41eb83e2 0x6de0f881b68377) (w 0x181a10cc1f10575 0x7c419f42bb83e2 0xcfe159821c83e3 0x234a303c07b08e1)))) (q (q (q (w 0x87a31ec8d70312 0x14d232cc0f301ea 0x169a33ac2cd065e 0xb9416f86a10e12) (w 0x14b41ce45a78d92 0x1c420f840c8cf3 0xcc419f468f866a 0x1a7615a817e867f)) (q (w 0xc3a321c67f0c85 0x76c206467f866a 0xaa414f82388d47 0x1e1c00081a28d4b) (w 0xd943b8876d01e2 0xb8c1728c3906b2 0xc041148303039e 0x1b3c16183170dd2))) (q (q (w 0x68e0ed8cbc8003 0x348a262c4c50b15 0x136423946bb86d2 0x1d1c1cd46bd80f6) (w 0x1b262b988348737 0x13e054804f0149 0x1032054c0710615 0x1c12185c103127a)) (q (w 0x5b46638afb037e 0x3844fc46e58666 0x1bbe0388afb0202 0x1bc645f89611245) (w 0x2842207c61d081d 0x19c00c47038786 0x1c5e0ed83108e13 0x40a38ec36515f9))))) (q (q (q (q (w 0x1fb4382472580ea 0x1032396c10301fe 0x12dc640474d81a2 0x77c1e784550cce) (w 0x32dc125891b1626 0x19bc2ee85f10bca 0x168c640840c8497 0x17d42cd8667096e)) (q (w 0x216a25bc4551626 0x2bcc25b8455027a 0xd447d88d4827b 0x1cdc1e583b70786) (w 0x16a434d813d096a 0xf2c2fe842f0336 0x12f435984b51846 0x246461a89970e22))) (q (q (w 0x1cbc49084b70496 0x115436186df0276 0x10544cb45a395e6 0x168e22a8af30b46) (w 0x216c1c484d1095d 0x2b2466a851b0e22 0x4ec257c11510c6 0xe246f847558e5e)) (q (w 0x17fc564851b0e22 0x1d5e431813b0e5e 0x14ac35c850b1c89 0x167416a84930a52) (w 0x10dc61a885b19aa 0x13dc4f68863087e 0xda44fe81328a17 0x1ec081452986ae)))) (q (q (q (w 0xc9c1b486368ecb 0xc9c20747718bde 0x52c699440f8bde 0xebc2bb83f50fe6) (w 0x160c2bd88370f0a 0x138c48d8af30afe 0xcec0c988bf0526 0xbd417c8315065e)) (q (w 0x374a3bfc05b11aa 0xbac07f814b02d6 0xb3445f831f1242 0x28ca175c05b11aa) (w 0x1e263f9878782d6 0xbac178833b0286 0x160c45f8837075e 0x24843bf82eb859a))) (q (q (w 0x23523bfc05b11aa 0x248a175c05b05d6 0x15fc48c854f0ba2 0x7dc48d81c1132a) (w 0x22fc2f8829309c6 0xc54197833b0326 0x14b417582f505f2 0x16c46a89210efe)) (q (w 0xbd62c1883685d7 0xc7c4908aad075e 0x52c4a78a0089c7 0xc7c271833b1412) (w 0xd5c1ca8427117e 0xe5602d88d510c6 0x235449085770f11 0x7ac0d244e380b6))))))) (q (q (q (q (q (q (w 0x109c4ee8a9305e2 0x22fc4f68997065e 0x1aa42c1883709c6 0xbae431839505d6) (w 0x107c18683df03d5 0x1a42068af305aa 0xe56080807300f6 0x153c3c2863b01f5)) (q (w 0x2ac42d857f0882 0x17c491876f0da2 0x1fcc1ab83691872 0x3f40a5816b07ee) (w 0x24640c9819900ba 0x2a340fb81fb04ba 0x247447481c103d6 0x17c419282930af6))) (q (q (w 0x23544908395066a 0x153c49140ab8dca 0x10c1ab83690072 0x3e421d808507ee) (w 0x19ac42d87850296 0xc4c16a857f0b06 0xc942bd823107be 0x24841ca83350526)) (q (w 0xe605586e511aa 0x8e43c2854f0f81 0xc4c35582d30afe 0xd5c1b483a51246) (w 0x15ec43183f707ea 0x10e37288d5064a 0x28cc27f80790921 0x219a042c14b0cd6)))) (q (q (q (w 0x265c22a86b70d66 0x3ec01c804281f7 0x24841ca83350526 0xe637288d5010a) (w 0x1d8c24c83871c79 0x10ec24d87450796 0x16b463f87850b9e 0x216c35786a90712)) (q (w 0x265c22a857f03c6 0xe418480ab15e6 0xe542bd86e510c6 0xd5c2a78e3c8073) (w 0x19a43a283f70ec6 0x23540f081e50612 0xc4c0a389888087 0x15fc3c2849b0086))) (q (q (w 0x1abc35486b70b5a 0x5c4f6845700d2 0xcd414980850072 0x15ec46a8325072a) (w 0xe649088630dca 0x27f40b585770fe5 0xfa454540439402 0x1fcc1bf891a810b)) (q (w 0x28cc01d805d15e6 0x248407f80fd0cd6 0x2484021808511aa 0xe61758039117e) (w 0x15fc042c57b0811 0x179403d891b08aa 0x22fa055c5dd0be2 0x8240ed8adf0086))))) (q (q (q (q (w 0x89c0db85ba83c7 0x7de15d81e90872 0x17d4104cb331231 0xc9c17e82c303ee) (w 0xa4c21c8a4883ef 0x1b940f288d50576 0x78c19381f7117e 0x1aa449080ab0382)) (q (w 0x125c24d851b0d66 0x1a42bd857f0036 0x137468c40ab88ae 0x255c07d81470576) (w 0x89c04a41e3892e 0x11bc2dd84dd036e 0xb0c104849b0872 0x160c19381e3117e))) (q (q (w 0x6c28d86b30d52 0x262422b857b0afe 0x20c02741e380d2 0x23542bb87f309ba) (w 0x10c4e9803b0422 0x2ac0f1867f117e 0x1adc2bf801b092e 0x160c2bd851b106e)) (q (w 0x36406d845700d2 0x248401c80bd127e 0x10e08882d68073 0x1a94343873f0d19) (w 0x127c20684ff0086 0x115c23a847d0876 0x1ec431849709b6 0x124c56440ab89b2)))) (q (q (q (w 0x446431840d0af6 0x15ec2498e2d0d79 0xe405588630222 0x1af426887848223) (w 0x2ac08884570af6 0x15fc3c241118072 0x7965ab891883c7 0x72419085e91112)) (q (w 0x7de22a891b0892 0xa4450082e903f5 0x17a45e588d50286 0x19bc0fb81c90642) (w 0x115448d845708fa 0x7de43182af0fe6 0xa441fb85830921 0x235418a892306d2))) (q (q (w 0xe541cd87a30413 0x1fcc0fb88bf0dca 0x218c22b82af08fa 0x51c0b58e3a83ef) (w 0x36a0a3c31314e2 0x5c42d689d303e2 0x23520b8c38902d6 0x254108c3d70286)) (q (w 0x51c45f81710fe6 0x10ec250840d1312 0x20dc35b838908de 0x160c564851b177a) (w 0x15ec0f184db03ee 0x25601c88630222 0x44645f821103d1 0xfdc1b480db0a25)))))) (q (q (q (q (q (w 0x248c19484910522 0x444372839b11aa 0x44641b88630fe6 0x1284088816b0141) (w 0x9f41c4841508de 0x160c564851b177a 0x2ac26d847b10c6 0xe6c10487ba8223)) (q (w 0x7ac3f983950dca 0x1154157847d0126 0x218c055811108ae 0x2ae26886bc8127) (w 0x24c088c57b03c5 0xd1201cc039012a 0x26c2049c4f70dae 0x1b4c4bf80958afe))) (q (q (w 0xdd41b3892311aa 0x1b5c53f414786ae 0x181449181a11232 0x51c46a83e71242) (w 0x13dc6378dd9102a 0x1b5c3b8891882e3 0x3764491857b1882 0x5c60b884f718de)) (q (w 0x15ec0b88d270f09 0x1df423641718afe 0x22fa0fbc91b1232 0x112472187bf187a) (w 0x136c1a881f71bb2 0x103c3b8892111aa 0x1e1469384371246 0x5c448d857f0af6)))) (q (q (q (w 0x62448c819b0d9a 0x145409341718072 0x27cc45f83330ebe 0x7de27b877111aa) (w 0x33dc22186790a19 0x1b5c2bd8c41017a 0xc9c0b881f71232 0xe440a814709ee)) (q (w 0x34bc6ec41719246 0x1b4c2bf89b10a22 0x29fa0b8c4f702e2 0x25604a86db09ee) (w 0x297a0fbcb99117d 0xe40b880e3012a 0x265c3548614812b 0x33d446a41718b7e))) (q (q (w 0x8261908ce100b6 0x2354490814d0645 0x1acc1ba87bf184a 0x22fc4cb81710d6e) (w 0x2462108c72f0412 0x17d4118c36716fe 0x3143df849711aa 0x265c0b886b70712)) (q (w 0x1e14579872f10c6 0x5c622a857b0afe 0xfd403682931269 0x2e641ab83670daa) (w 0x9761d7814d0642 0x280c43784cf0795 0x22fc12e88d5128e 0x20dc108892302e2))))) (q (q (q (q (w 0x15ec2bf87850b06 0x242401c881510c6 0xf8c0364171812a 0xb0c19089470da2) (w 0x84410489228423 0x31442289190d82 0x44417a88d500b6 0x248c12e81e28413)) (q (w 0x160c41b83af1ade 0x78e2bd83210412 0x1aa449189a100d9 0xe941018d6f0e82) (w 0x18243dd872703d6 0x1cbc431832f0f46 0x80e19488bf0222 0x82635984cb0461))) (q (q (w 0xc4c108c2c117d1 0x8244f681eb0e86 0x1b439180e7093a 0x11fc40a80c507d2) (w 0x1bdc08884db0c6a 0xd9c19483f081cf 0x7ac1894209902a 0x18d4073847f0d56)) (q (w 0x1bdc088874709b6 0xca45e289208463 0x39c69e823084bb 0xca410483a50e8e) (w 0x39e40a836704ba 0x2f62104c5410739 0x53417a423186ce 0x80c118892301ce)))) (q (q (q (w 0x39e45f88150652 0x358c4918541003d 0xe544b281eb04fe 0xccc3db80c5064e) (w 0x22fc07388d500b6 0x242401c881503c6 0x22fa00fc171012a 0x2a0c07140958f5a)) (q (w 0x39e27c89d9017a 0x8520b8c07b0201 0x38419b41e3850e 0x80e4318cad0202) (w 0xcec19a814703ed 0x7de40a807b0406 0x40407f807502fd 0xbd400f81f680eb))) (q (q (w 0x368c45f41f78072 0x28a118c3350407 0x87423a827d0942 0x137423d84d9056a) (w 0xe94108830c8147 0x534101832507e2 0xbd448480c50d9e 0x8c40fb8039102a)) (q (w 0x205400f86cf018a 0x7de0fb89090072 0x37c06781db10b5 0x2e6445f83951526) (w 0xe440a81f70676 0x4a20fbc2f5003e 0xbc417980df0d6e 0x6b40034129814e)))))))) (q (q (q (q (q (q (w 0x126c26e872b08de 0x6ac4e480750222 0x1ec504817f0252 0xcec37b86d5014e) (w 0xd5c1b783671246 0xe440a886303ee 0xbd409d83e9003e 0x7de0ed87b680eb)) (q (w 0x80e3d680bd09f1 0x1d3c1e683f90221 0x125c22b81ee8423 0x15ec1a48785061a) (w 0x9c1278a230746 0x87410f82110826 0x218c03d84d90d16 0x1d3c15983e700b6))) (q (q (w 0x235400f80390076 0x7c03d402780ea 0x17f422a808483df 0x2160f7801f0afe) (w 0x22fc49185410e25 0x23a408187bf045e 0x1aa4357803b00b6 0x251c06442118d6e)) (q (w 0x126c10885670932 0x242448d89210f0a 0x235428c84fd102a 0x84423d81108423) (w 0x87c30181e48223 0x112401e8489054e 0x146c3df81c103aa 0x22fc1ca81f70f6e)))) (q (q (q (w 0xec49183750f5a 0x16c40a8909018a 0xd5c677809483cb 0x36545e1887f04fe) (w 0x2054062803b079a 0x251c37b857f00b6 0x246c484811103ca 0x235401381ef010a)) (q (w 0x25603a8039003e 0x129412d83d30459 0x26041c8863f1b2a 0x1e1404a8227054e) (w 0x15fc0f289470af6 0x205448480c50222 0x7bc02d801f0072 0x235401380851236))) (q (q (w 0x26c4141409580ea 0x1bdc4a3857f0126 0x1bbc093409389ee 0x13dc28088d50076) (w 0x1eb43d389188223 0x248c08887130406 0x2540a384f70126 0x7bc042891b0bca)) (q (w 0x235402d80271242 0x2054474801f00ea 0x32ac491401f8072 0xe630e8256804f) (w 0x108407e8e250bf9 0x24644cb86b30712 0x20dc4c184b70b02 0x218c2d18af308aa))))) (q (q (q (q (w 0x249402d831b0586 0x261203ac8d5003e 0x3814042c03b00f6 0x249403a891b0e06) (w 0x7c46a89210496 0x168c2ec891a80eb 0x22fc199879b1306 0x16c490824b00ea)) (q (w 0x1d600f892511aa 0x62428584290a1d 0x24e22a891b08ae 0x2ba4049876b1211) (w 0x248c49286ed02ce 0x1b9440a866f025a 0x235403a844f00b6 0xc9c1044093803e))) (q (q (w 0x2f46ec807b1212 0x115c0498cc70206 0x4b449183750666 0x205403a866f003e) (w 0x24e46a805b0dca 0x24c66a8af51211 0x249402d812d1246 0x205403a866f003e)) (q (w 0x62049c8d50dca 0x66199800f0fda 0x256007803b0e11 0x21469c80bd1089) (w 0x249448c87551306 0x1d446a805b003e 0x115c0078093117e 0x20dc24b842c8223)))) (q (q (q (w 0x7c49287570bfe 0x115c0348075028f 0x15f471641118222 0x17e441b840d1902) (w 0x24942d18af308aa 0x1d446a805b003e 0x260c07e41e58222 0xec159821e83df)) (q (w 0x30bc0f783c318a2 0x440398471007e 0x235402d801f124a 0x44404988bf00ea) (w 0x216a0fbc1e51236 0x7de08881f71592 0x2f46ec8d7b1211 0x8240f981ee8413))) (q (q (w 0x24640cd81f900ba 0x177426c85ff0392 0xc6c03a801f124a 0x235402d8093117e) (w 0x8460f2891b0222 0xec15989b90439 0x16c161831b18a2 0x8be2f483a0845b)) (q (w 0x7c49286df0459 0x235404988bf00ea 0x8b610881e51236 0xc6c116822f00f5) (w 0x235402d8093117e 0x7dc22481e51236 0x4dc0db422d8422 0x15f42498d37026f)))))) (q (q (q (q (q (w 0x1d402d886300e6 0x21410881f703ca 0x249411683c3106e 0x235404988bf003e) (w 0x270c0ff8684845f 0xce44a184df0c5e 0x7bc05e893f102a 0x1d402d8863045e)) (q (w 0xf0c10881f70222 0x22fc00f8925045a 0x7ba03ac8d50126 0x66c10481f900ba) (w 0x17a40e480751232 0x246c11683c3010a 0x22fc18d811103ca 0x16c00f89250126))) (q (q (w 0x774505407591aa 0x269c042c335132e 0x1a92049c9190bde 0xcd433f821d05a6) (w 0x2d5c6ec8d608223 0x136408881c103b6 0x21448d85d91242 0x24c43183350202)) (q (w 0x79600f89251232 0x5ac1db80b30fe5 0x131c0f7c8150c82 0x24940808103017a) (w 0x15aa0fbc075003e 0x242402284330ede 0x20542d480dd127e 0x131c348869f058e)))) (q (q (q (w 0x23a405e88951666 0x1d435f8325123a 0x7fe0cd801f124a 0x1d400f81ef1249) (w 0x7bc06284c683df 0x52c19587bd0a3e 0x24740f281ff01fa 0x1d448c83250126)) (q (w 0xffa049c01f124a 0x76c33f41e58582 0xb3406f80cf10b6 0xaea0ffc32f0202) (w 0x1c9c63b8145095e 0x33c42d823715ae 0x40408180e301be 0x24c19782cd03fe))) (q (q (w 0x12bc4904093803e 0x246c08b85e90bb2 0xcbc540884b0202 0x24c00f892510c6) (w 0x1d5c29c8920828b 0x1fcc07e82af127e 0x332440a80b303de 0x249441b83b710c6)) (q (w 0x82603a8329003e 0x144466480dd1029 0x13dc36b8cf715d2 0x249419481450412) (w 0x20dc0498075003e 0x24946648836828b 0x82603a8325003e 0x364108c9c90345))))) (q (q (q (q (w 0x82440a80cd127e 0x51419a81ff0202 0x180c2dc414590c6 0x146c075803d006a) (w 0x376435586b705aa 0xe9438b830d1b5e 0x57c320836715b2 0x7fc08081030296)) (q (w 0x4ec0498075066a 0x2f40f2807483ff 0x1e1469b825c8413 0x24c16f81930b02) (w 0x1d41b380bd0652 0x92c584891a845b 0x137449083cb08de 0x16043c284391a6e))) (q (q (w 0xffc16f86a10326 0xca400f89250dbe 0x1fcc03a8367017a 0xc4c0e0822d02ae) (w 0x1d42be83a50412 0xffa104c09303fe 0x7c49282090d32 0x82605e8075028a)) (q (w 0x1264490810d004d 0x11bc48d82bd0816 0x1abc35486b70d66 0x10e44f684570e92) (w 0x205449f85810f0a 0x7c49288630412 0x9e0a2857d0126 0x12e462984db0f09)))) (q (q (q (w 0x17c42f489211236 0x10e42ff88b0821b 0x52c48186408413 0x1764197802701fa) (w 0x199c1498b131236 0x16043c282091242 0x4ec00f892500ea 0x5142be81ff021a)) (q (w 0x15544b940278126 0x34a428889230a5a 0x1b0c664881501ba 0x13dc00f892500ea) (w 0x26c2049c8370dae 0x7bc6b7892319ee 0xcec52f84f700ea 0x24c071810101fa))) (q (w 0x22fc1d8831f106e 0x1d400f8925004e 0x59400a87f28127 0x40407e833b0296) (w 0x7c492807501c6 0x560498027117e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,144296839413375069119512239838412535037982),(1,8560081975006121230376),(2,1491011),(3,125359158239381),(4,9408979014204631015586),(5,139654150996065),(6,262462330939499567825362665476),(9,1843413),(10,8449617709182621581364),(12,117110941868167),(13,119860593524871),(14,1139543211977056444),(15,17114595424),(16,100609676443681),(19,123157584347232),(24,990909030104014900),(25,1139543212849668321),(26,13221953669),(28,4686036006804832821277),(29,12953526312),(30,896314743211597958),(33,945858736622305427),(35,1139541013222342862),(36,279253966913970183),(37,4353900032388126400519),(38,262464748901864310168371920935),(39,7674638256168252833927),(42,7600927857562304512143),(45,1581108),(48,2292169793667284395778649299664900),(50,69827377856572),(51,9195020328),(53,139649050722388),(54,9445881522748867059900),(55,6973441252752773013536),(56,9195003944),(58,15033172032),(60,7748456757111532191891),(61,1122344),(62,990895282651799685),(64,1139537164662710374),(66,15503646760),(68,542282119628050410523604418692),(69,515044718053547153251739172996),(70,7305658338148032249991),(72,4422080338314117699579800034803847),(73,8449617709184098304096),(74,117110941474856),(75,515045321926098099812703469702),(76,519996479059265932686594834564),(79,2089164),(81,72845344625600831278874664),(83,1098981675520647220),(84,8301994206005149343784),(85,132505044303912),(86,3099219652964123844614),(87,98531291685285899972976646),(88,67),(89,2398355983548215975953),(91,3578961118364050989073),(92,554003234286264358),(93,13893140615),(100,9445872492457452216456),(101,2398328961401165701149),(103,10000425012),(105,87421711704116),(106,9445818456958840709280),(107,959370085729984564),(109,10537312308),(111,10000310324),(113,14295408692),(114,86321663090740),(115,527400239947588543308628459576),(116,8523346135385782681735),(117,7822122130718134927413),(125,140203236188326),(131,36874525164759746403885085),(132,9683451970696013271736957011425143912694143827972),(133,16912449588),(134,69219268296142034735726633),(135,2028401911310838202873178616905734),(136,72846340745281611154653224),(138,139653010792606),(139,896316942033526836),(142,571992890495377430),(145,2398355983548685721621),(146,314464879902148613501845110813),(147,64383048396285853844930614),(148,9002857885866283778100),(150,1144053406526529648),(152,671105067646361629),(154,14647097636781151133702),(155,5152328796552643804226143910273065),(158,628946084029554742328418140256),(159,8302030215556687446044),(160,524944913674045118902331433001),(161,292764215100563473),(163,8892362091001262702688),(164,7010483411371183726734),(169,711654512695975969),(172,37783101282012172315336733),(174,3578961117264539361297),(176,2535563669436711720926666868187157),(177,139654084747493),(184,12349243432),(185,1153045213423575185),(186,633893309312767021187264168093),(190,4686036006804967137335),(192,123707272626230),(193,81922609545268),(194,60480052568102),(195,163),(196,1876181),(197,1139538264443338957),(198,98531808225646813721149518),(199,39881464787867211366673217355617304617),(200,4686035998007666155573),(206,959367884894674996),(208,4612194980714644938793),(209,891813893571141672),(210,95118829191208),(211,95118829854760),(212,125905692565544),(213,90718635196456),(214,125905154768936),(215,125905155432488),(216,846777894948626484),(217,125905692565556),(218,1044961022799028276),(219,774709854475821097),(220,4612194960923167006737),(221,1026915284114505769),(222,936854837177491598),(223,106115154313351),(230,37783101119882585729998880),(232,4279937391515746607124),(233,262474118076930293647676858374),(234,100617059360808),(235,96218475716648),(236,127005338427432),(237,100616522227752),(238,127005875298344),(239,127004801294376),(241,6789149506832339181608),(242,806180070984228884),(243,819750800901324841),(244,1035927981531652137),(245,1035923583015108649),(246,1144052860663316666),(247,8264866477342202339356),(248,864792845494951977),(249,4685936895723972141087),(251,554652753205521940488523259945),(256,128104313167912),(257,527400239836867544817705869365),(258,5132046386042113369221519422955540),(259,127558449938565),(260,132506520756360),(261,76473782561670216627486877),(262,170159960956102633712153737105174216163372),(263,19607451730382841997807938136958877700),(264,55617339940267332776001576),(265,17114734823),(266,6789194543930004275240),(267,8560118009300832780328),(268,8855301943827497320489),(269,8560118003803140194344),(270,8560118009300832550952),(271,8560118009300698333224),(272,9445872508951535780027),(273,19275834343269377731354562526569447430),(274,307041168638452088749129302044),(276,292179541232665052705399750677),(281,9408979020804116463668),(282,8032111521261713969911411337601055),(284,102266259734690),(288,35062649252997781944344614),(290,34156213156219589822447661),(291,4280113054991763611693),(292,132506655170785),(293,1144037458238578784),(299,572025879400980509),(300,594282856124500891624589729940),(304,572025328839942191),(305,563007134804353069),(306,3837386668883222863919),(307,633902378470293667067024654493),(308,4685936896273862246447),(309,61026586763311),(310,120960574922900),(311,9445818456958303740061),(312,16107708528),(314,10537279621),(315,1035953269224841246),(318,113260906135695),(320,1148557007093506231),(321,633901773896658352168087757010),(322,9371765731448522252316),(330,116560447152182),(333,277330607695589446404865884176),(334,106114751782952),(335,132503030849576),(336,134154714497157),(337,262462633466165444101101944862),(338,1085469776657268881),(339,106114751766568),(340,132503030833192),(341,1098979475155214388),(342,105562915258500),(343,109412279885969),(344,8302030241949530955840),(345,132504104607784),(346,132503030603816),(347,117111814070405),(348,10738704517),(349,1080992019110461481),(350,824256600089026695),(351,887265758219247657),(356,2393586795259642097729233456644100),(358,12282388532),(359,9002853371271070253108),(360,12013690932),(364,8560316187478465282246),(365,8892344062308766908552),(367,270246767524872212),(371,4949435369220960920698839047266357),(374,1144046262251462862),(375,69826370789407),(376,846777896022474804),(379,117110202990646),(380,9002857882567748780084),(381,4685981958111746252841),(383,279253966913847318),(386,35665377961693286171402247),(387,563009333559205917),(389,7010591510957118341252),(396,35062759942494163139207209),(406,101717106917416),(407,12416639028),(408,106115288719400),(410,12416639016),(413,12415565864),(414,4685981958661636341798),(415,72846340790326953545629736),(416,1013411080959991860),(417,69826907709499),(423,139103322153012),(425,2398315442904628437009),(426,1022421581635739802),(432,131955623329889),(433,38388006967747942472499229),(443,1080987069898653840),(444,69826572197935),(445,307041168527758110209454997532),(446,8892199939422297325608),(448,7951016561188798939751661349486638),(449,995397782834741403),(450,139100906020916),(451,1139514621251829917),(452,116009349562505),(453,117110337503364),(454,309519165813126859626524377141),(455,9298023809294114586677),(458,140200082071700),(459,139100905906228),(460,139100905775156),(461,77078356138414129341022365),(462,4612100382582213353492),(463,1135023664799686749),(464,31435871654545605244936233),(474,35061062630344910472355885),(476,15101280465),(477,8523309111),(478,69826907693087),(479,1031445275578376398),(482,72846340902928490846814272),(483,4612172442925030350868),(484,139654151798910),(485,15503851716),(486,140200686117036),(487,15503245444),(490,106115221414024),(491,1148555360107765935),(492,860288145685758111),(493,1148522920622260386),(494,8154023897611037483037),(496,38387748668270721989271593),(501,3984965149812410720297),(502,2393581855892634859269510134095904),(505,851216067862069280),(509,4611978786491718869024),(510,15099961385),(511,292763116192899092),(514,109408320004134),(518,9798992004),(519,7858875987482875699241),(520,123707272380446),(523,1062975419496824969),(524,1153045214363517088),(525,69827377504287),(526,797172872333721656),(527,101167352037523),(529,100617260679231),(530,1008927826794635420),(531,1148518521837469748),(533,950348591616016516),(534,13691510880),(538,1459212463857246212),(542,127005875150900),(546,76774648804329548205760565),(547,1026937276964839556),(549,572019281995767863),(550,179225630400518),(552,132506655146191),(553,38387970114798789575049263),(556,1044962122311172231),(558,8523413689380193239175),(560,72846562344937014544482356),(561,37480722248666069948809260),(563,1139532215585316948),(565,139103321989303),(571,436884902009823263),(572,711654509541597217),(574,923326994590113926),(575,77380661420846272885686447),(576,562982392772861988),(577,77380144830938617149128840),(579,38388006990243397869436975),(580,869295895434608812),(581,9335137994716411568180),(582,101165808459828),(584,1008893187613794337),(585,119860459266210),(587,127557107761288),(589,130305886830728),(597,36876591452319023832162323),(598,117112015790213),(600,572025879736918108),(601,4169401045559898611741),(604,132506655170767),(605,17614360195764928077464281604348329988),(608,131402243891334),(610,508960090381475872),(611,3726535066004918345748),(613,1139543212245663940),(614,4685981960860659482665),(618,8892357587952733921380),(620,16175145000),(623,1139543212245393596),(630,106115221397640),(632,571987392802971689),(634,572019281995685929),(636,64380760693736904388812860),(637,59380540940356),(641,5152296607693106657837628699762820),(643,139102986608788),(644,16107044928),(650,14295695493),(651,8302030241950000717958),(656,8486213912474896089143),(658,12752183348),(659,1085493418908516485),(660,544741073306250971324034293813),(663,15101182156),(665,1843404),(666,959370087072415796),(667,954848891298914397),(671,33853944789819433645621292),(673,1013411081765322804),(674,4612100378732915884061),(676,126458065109089),(679,139103053660317),(681,68916593605952107541200932),(688,9335092958718191763509),(692,9298167940976811319452),(698,73751264200020963558432829),(699,508942495712010257),(700,116558836539422),(710,122407539720160235898421252),(711,9335178535359395365025),(713,132506520920197),(715,14295867549),(718,15436906723),(720,38386973733881740836397085),(722,3726625139647538675717),(723,309516445619316217527880941588),(725,292768064398008352),(729,572019282063188038),(730,9408979014205570556066),(731,1062977070777794724),(734,21103644531929143198848045331077283846),(742,7342335626572550955046),(745,2398355983548215959569),(748,6789226047683496312935),(751,572025878662783005),(753,170159961016855766687563384671111456374790),(763,128108608659496),(765,571987942693019695),(766,15638257704),(768,132506789388328),(769,15638241320),(771,127556637982760),(773,436884902143926289),(775,876598),(777,34088551882774),(779,130857387475110),(780,12953518225),(783,623995532539964908580426186900),(785,21103888044655015485447967090380406815),(786,38387232159433359519793199),(788,9445818463007429730480),(789,13429788193594314162220),(790,4685981937217938202656),(795,527400239504812618151795007529),(798,105559827841088),(800,88517128732700),(801,1135037412252459180),(802,1139543212245655728),(806,4169432591651031146543),(811,138553499222140),(812,8560081973906408382504),(816,139102516387988),(817,4685936901221664596009),(821,87971467526290),(822,1144045712428351662),(825,32644834507256671550906388),(826,117110606323764),(827,508967237945262128),(829,4169401045560502714385),(830,2150183025642303247206571399487492),(831,100617260679208),(832,3837377684775725506565),(839,824250000468918312),(841,139103322153156),(842,9297978754047796494389),(843,8523505726),(844,8523333683),(846,596754805865798661694964334632),(849,824250550828695592),(851,139103322153108),(854,1745045),(861,562985691240636436),(862,132505111412776),(866,4612194982366664163396),(868,123709285892126),(874,16980549684),(876,16443547700),(877,16443416628),(878,1135041811574325301),(882,12953510045),(888,9298167919530226745375),(892,1040432681274458244),(894,1148557009375371469),(895,1144045712428294318),(897,572019281995685919),(898,86321663099012),(899,292185283408942786960655982628),(901,4685909879623900274705),(902,139100503121972),(904,1144037464480465054),(905,2535581006038571652189612952322077),(906,4612122898381125427220),(910,4169256928722756739117),(911,292188910518474554870438731817),(914,101165808361512),(915,104465954168884),(916,15369773269),(918,828762947488817284),(922,38387748699819012279222310),(924,8523726910),(925,463926292258414633),(926,4685968447862754295870),(934,117107988676740),(938,72846045664911732165574687),(939,72846230249482343456440351),(941,633901773896662832674883518516),(946,12349341736),(947,1153061709319880894),(948,1787965337157812228),(949,563017029335293981),(950,1751958533056086060),(951,1823994134176776196),(952,7858875980883390013481),(953,2878011867357325082628),(954,314473948543080836582510903340),(955,572022031244599355),(956,8560329690577946796094),(957,1153054010859290769),(960,1153060608666992819),(961,3350807),(962,1008926177124515936),(963,10537304209),(965,157907634940050362068058663730895401402374),(967,9445872508952140120269),(968,1769972931565568044),(970,1783483730447679532),(971,9335178530961013309619),(972,1819512527466643500),(973,12349530272),(976,2398346976348961234961),(977,12282282036),(978,2576128488644162635727151382691858),(980,3318085),(982,32989040254996),(984,3318087),(986,4685936901221731721257),(987,140200686051494),(988,14610298737421724516418),(989,12282355764),(991,140200686051506),(993,7859159753295217606708),(997,9371959419221404950654),(1002,15101075639),(1005,1143994578694602878),(1008,9408924972109419520162),(1009,77380624486820780614983845),(1011,7822284264151601283133),(1013,1080969473349263401),(1015,571987942692872214),(1020,17614339910880350967769306588158156806),(1025,8560316187477793742984),(1026,1085494519158644788),(1028,9335083923479846879284),(1031,571992890360979485),(1042,126459138875433),(1043,4611978783193049743396),(1045,9335178530960543686844),(1058,454893802491289620),(1060,562980193548083220),(1061,127008962437172),(1062,463926291520200745),(1064,3837174991453258162181),(1066,139102516428959),(1069,1008886589873487968),(1070,5192923328738667914020240177209492),(1072,562996686356914205),(1074,3800484173536549052457),(1077,5192925804921273141655915116216513),(1078,35667111960142564081082390),(1080,15503892615),(1081,123705862897680),(1082,1026940575633997924),(1084,77380587593326032367927348),(1085,4685765759487082487825),(1086,981897982155915292),(1088,9002875900266068213812),(1089,120960574963764),(1098,292763115857453076),(1105,572019281996062758),(1106,38387453520367191903887401),(1107,15101165703),(1108,860288146155643045),(1109,262463237633904823839481896966),(1110,4611978783192244264977),(1114,7084369467407512772661),(1116,2398355983549021290525),(1123,31434322064983672003805220),(1134,139104395993245),(1139,31435797858561011640344617),(1141,132506655137927),(1142,123709890871453),(1143,1134992872366907445),(1144,127558852673681),(1145,1139537163856953372),(1147,1139543212245418148),(1148,157908631861047200754963323571792169304070),(1150,139103053717710),(1151,15369773191),(1152,125359359688804),(1153,292763116058705949),(1155,9002857885867223064628),(1167,382836208453361669),(1172,8412237773999182356521),(1183,1008892638194090080),(1185,1157564208629153856),(1191,2398346976349900767263),(1192,2398346976349900759069),(1194,1080990366620786742),(1198,69827377938494),(1199,9002857885867558862900),(1200,69827377422367),(1201,77380661164109754017267869),(1202,954848892909838389),(1203,2066274051777483743252),(1204,544759509646406076895413289100),(1207,9445881522748330311893),(1208,1080943079768596521),(1211,8744711522236567945300),(1212,1085495067840979080),(1214,846777894210412596),(1218,6789014361455290810398),(1220,91268995678343),(1221,14295793716),(1223,1139514621251829812),(1224,30240126828564),(1225,101165808377908),(1226,15504023718),(1227,1892562),(1228,8523849838),(1230,572025880072536126),(1233,2150098843603716459575852614696964),(1234,4686026973214279131174),(1235,1035953273654026336),(1236,414377900465750036),(1237,69827377872958),(1238,106113676853276),(1239,81919253839900),(1240,1139532216055480416),(1242,1153054010859290784),(1243,55617340012280391290716192),(1245,1153054011127603376),(1246,1143996227424780340),(1247,8523825214),(1250,262470492037476332793191841836),(1251,9482765964655509372982),(1252,109412279795844),(1256,1153060608667254982),(1258,104465954168979),(1263,4611938249146934599721),(1264,9372044968920882511924),(1265,139102516387987),(1266,345766766337638051008532878608395730739206),(1270,1720455),(1273,454896551404675113),(1274,37783101295547711215804457),(1277,4280113056093489889316),(1278,88521222914112),(1281,9408979015304142626978),(1282,5192923322689463487415883728756756),(1283,69826907955262),(1284,12349341748),(1288,69826572509246),(1289,1022420481855488052),(1290,132506654998661),(1293,314470321470415540720478142508),(1294,125359425880094),(1298,122105418783585388170838045),(1300,134698496589876),(1302,17047142519),(1303,4169450606598088564777),(1305,10738630801),(1306,508960090381066257),(1308,31435871780643096209276935),(1309,4685765759488022167590),(1310,69521056619354309393874973),(1311,12349145109),(1312,828750302903599237),(1313,1099010815733571789),(1317,4685765759487552258079),(1318,4685909879623967440927),(1320,10335969332),(1321,6789185535631103860788),(1322,14295277620),(1323,4612235521360111607837),(1324,4279914871868275204132),(1326,1135033565236396137),(1327,14765695028),(1328,4353710855362368151590),(1329,572024230267854903),(1330,571992890495377446),(1331,1080990365010173982),(1332,9335178530961617551548),(1333,31435797804513967284232230),(1334,50476822387965778649808937),(1335,69827377856604),(1337,14905446628855839596585),(1338,8855464076159572877366),(1339,4611978786491785977888),(1341,981901280825409620),(1344,125906363392052),(1346,37480832969660160073408558),(1347,4538421519069932724292),(1349,864791194751893557),(1350,4169419059958408093734),(1351,76472859846120726573711412),(1353,101167352037428),(1359,101167351193651),(1362,959367336615452819),(1366,4169256928723025199145),(1367,4353724365611360108575),(1371,7084252354570109820981),(1372,544757996422839463842226282537),(1373,134154714382484),(1374,851268844621643832),(1376,1035953270835454006),(1378,69827176570983),(1379,1144019871287582878),(1380,1622163),(1383,4353927054535982620710),(1384,4686036008453026578461),(1385,572025877857533981),(1391,101166278246535),(1393,76775644847480476873769104),(1394,4685909879624235917343),(1395,9408668240540568223906),(1396,1144037465487163550),(1399,1153060607928934560),(1400,1144037465487196318),(1401,1892499),(1402,572025877857476637),(1403,292763115588919313),(1405,12349341829),(1410,69827377725500),(1411,121504558719036),(1413,140203907670245),(1414,8523849790),(1417,15973802213),(1425,8855473099851636269140),(1427,1013422629388877957),(1429,463901001410486280),(1433,3726494533608876089364),(1434,9372026932528314458153),(1435,9371810785588952809630),(1441,17047535735),(1445,12818833533),(1446,105565330546729),(1450,66497856797758229383905413),(1451,56631627399206),(1455,8855391997672062066729),(1460,104466155503799),(1467,8523413684432390840382),(1469,9297978754048064987190),(1470,9298194926832661831741),(1472,14905446628856175190060),(1473,69827377356839),(1474,4685765761687112384543),(1475,4685765761686911057951),(1478,116011430297783),(1482,1144014365272825887),(1483,4169256928722756567057),(1484,292766964819157021),(1487,1080989269122424916),(1488,131956832239721),(1489,981897982156128310),(1491,16913301621),(1497,1035947774888738918),(1501,3726535067654991265837),(1502,2056390),(1503,127558852673672),(1505,1148557009173881022),(1506,4169256927623245013024),(1507,860223266982658080),(1512,5054876281347210813476),(1515,35667149065325183895003177),(1519,139102516822221),(1521,4538430500977198424102),(1525,109411876782108),(1526,486445941139210276),(1528,138546250604604),(1529,572025879736918076),(1533,572024230804594735),(1535,14765695109),(1539,38387232159441056772317225),(1541,4685765759487552249885),(1542,105561572507678),(1544,9335151509363181977757),(1545,563009333223759925),(1546,138546921832478),(1551,8523358267),(1553,130857454854370),(1556,100064014286878),(1560,4611978784842518364191),(1561,31435797804513967284232200),(1562,1892565),(1563,2398355985748245848081),(1564,14905446628856040955950),(1573,4685765759487485222944),(1576,463904850171043881),(1577,132506654998664),(1578,88521222651934),(1580,123705863176220),(1582,140201960308766),(1583,116556688949278),(1584,123705862881296),(1585,112163072237632),(1591,15503868039),(1595,8560316187477793636484),(1598,1085495066833854599),(1599,72544109475047531231707272),(1601,76473782561666368001384636),(1602,702640713217089569),(1604,31435871591491361634066468),(1605,5963320608758734235036160794886150),(1608,66498484090639526938181777),(1611,1144046262788169902),(1613,3800322043949963690031),(1615,2398328960301452754964),(1620,4686022498755535159343),(1621,69827377897575),(1622,117110337593480),(1625,76473782561672966145056988),(1627,1080989269927731296),(1630,108864000680102),(1631,4169450606599229415441),(1634,572019281995767839),(1635,106115154313364),(1636,4685765759487887794205),(1637,1157557610485874752),(1642,1745094),(1644,4686004453566874837030),(1648,562996686424023069),(1649,292764215905869853),(1652,990895282853224581),(1655,106115624263846),(1659,1720527),(1661,4611978782643293773853),(1663,9335137992517052792977),(1664,9335178533710396661980),(1665,4685765759487552249873),(1666,10671521937),(1669,4280027466806761791517),(1670,382841706145816605),(1672,1098995421161300116),(1673,2398355983548215984145),(1674,69827377504311),(1675,463926290647785513),(1678,3578961115065449054239),(1679,9335137996365948010660),(1682,571992890830938160),(1683,16980287693),(1684,139102516822173),(1685,16980287645),(1686,127557107253383),(1687,1745031),(1688,131957436235919),(1691,132506520756388),(1692,10738630791),(1695,572025879736934462),(1706,1062977070777794597),(1707,3578961118364319547421),(1713,1148557009173881015),(1714,60150848751903525773131908),(1715,1035927981732978822),(1717,15089914069593136472110),(1718,4685765761687112515631),(1719,4611978786491785797661),(1720,127557309087889),(1722,69827176177695),(1723,307041168638452088749129244700),(1728,157908631861047200754963323570142096556038),(1730,1080995317645164711),(1739,2150098845719558045365482201071620),(1740,9445872513899338244253),(1741,1139536613564719249),(1743,571991241295061030),(1748,4169459613796068098093),(1752,1144040764491153513),(1758,77078356151939224357576866),(1760,3732416498163052525223909576319008),(1761,1157564208629399648),(1762,168799330070611756824142206481096799272996),(1765,14905446626656480772125),(1770,122406174444905658178387972),(1773,59546569953710239407054889),(1774,262463237855265752723526688774),(1775,1139543212379906212),(1777,3726494533608875991045),(1778,139102919499972),(1781,7084369465202650300469),(1782,7268503610982702424105),(1784,1085495067438268552),(1789,4058770141607484596265),(1791,9445818464107209818161),(1792,67706413686976837958770751),(1793,127557309071505),(1794,4685981958661636284457),(1796,17046618219),(1797,120960574849181),(1799,1293587512205800090537105071940895644122775558),(1803,270246217769000979),(1807,1035953271506542656),(1808,1080990367291875392),(1809,1080989267780247616),(1810,5497584628317693558825),(1818,14631420108),(1819,16980385985),(1822,626471413208899039531325980860),(1824,16845365310),(1826,100615649919123),(1830,4685909879623765975069),(1831,4686035998006323879967),(1835,4611978786491785977904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5160a588b90c81 0x3740ffc3ff1029 0xb0c0a280fd017a 0x22fc1d8831f002a) (w 0x1d400f8925004e 0x10b200ac0930276 0x7c12589210412 0x87c53b833a8127)) (q (w 0x23dc31986431246 0x12442f481af0b6e 0x11d44cb84e91236 0xc7c293844109fa) (w 0x249401388bf0762 0x92c49085dd00ea 0x2942116c093003e 0x23dc491852b14ee))) (q (q (w 0x304440a422f80ea 0xd9c368862f0463 0x209c170892306ae 0x8bc0c981ad0586) (w 0x11d44e484e90922 0xec418f886308e2 0x1d44928027117e 0x92c49085dd0d82)) (q (w 0x17a41168093003e 0x242427e89971236 0xd9c118422f802a 0x209c170892306ae) (w 0x124415788148463 0xb0c1184237829a 0x64c0d685af0b62 0x8da118c075063e)))) (q (q (q (w 0xfc211bc83710c6 0x347c29189230a52 0x24fc08980990d6a 0x272422b84fd00ea) (w 0x342c40a409990c6 0xc7c3ab82370132 0x1d400f89250762 0x24243608231106e)) (q (w 0x87c06d869c8133 0x26419d81010206 0x246c2f4822f0462 0x1d41f484fd132e) (w 0x17743608027117e 0x7c12589210412 0x8b404980151212 0x124c08680aa8127))) (q (q (w 0x248410480930f0a 0x24e00f88630496 0x218c3c284931be1 0x26419d821e8157) (w 0x11241d084410462 0x13f44cb891b0762 0xa1c2ff82090156 0xc7c0a382371496)) (q (w 0x7c4928027117e 0x5448486c1106e 0x1bc204cc09300ea 0x7c492802711ee) (w 0x1e9204cc099106e 0x64c0d689910182 0x8dc52582650132 0x11241d0891d106e))))) (q (q (q (q (w 0x265c48d83b1028e 0x17fc10480ab09fa 0x249400a89090126 0x22fc03a831f003e) (w 0x824055857d004e 0x58c48d40158bfe 0xec400a89211422 0x7c4928027117e)) (q (w 0x13f44cb401580ea 0x269c62984db0156 0x24e00a85dd196e 0x265c27e84b50f09) (w 0x26622a849708e6 0x3f408181f101bd 0xa4c1fa814b021b 0x2642fe85f91242))) (q (q (w 0x22fc18f83b107d2 0x7c4928075004e 0x41455e82f08133 0x44e06f81ab0676) (w 0x51e05e893f03fd 0x5141f880ed1b2d 0x18940a380fd0296 0x23a4161811d0092)) (q (w 0x22fc18f83b1123a 0x7c4928075004e 0x44c0e48d9e83ff 0x8c04c891b03fe) (w 0xc7c04983b1001e 0x249403a8027117e 0xe0c3954099803e 0xbe40dd822b04a6)))) (q (q (q (w 0x1fcc49181650daa 0x4842e9836f06ae 0x3f40a581ef07e2 0x390452880cf05a2) (w 0x22fc18f83b10132 0x249403a8015004e 0x1174388422d803e 0x117c51d86b30382)) (q (w 0x2bc48d869918de 0x174c3d887f302ca 0x24740a581ef144a 0x22fc18f80930762) (w 0x1d400a8919004e 0x2be022801f124a 0x23448d85f90279 0x31dc6cf81c10392))) (q (q (w 0x20542e987f31392 0x2bc07e80db01c6 0xec4431822d10b6 0x5401388bf063e) (w 0x26400f892500ea 0x2340f881f6811b 0x9c45f831f07d2 0x23603a80151232)) (q (w 0x31bc22f80e90e21 0x24843aa8836815f 0x704057891b1422 0x22fc1d8809914ca) (w 0x7c4928075004e 0x13643b040af88ae 0x272463b849b13a2 0x34ac2be87850ac6)))))) (q (q (q (q (q (w 0x1aec1ff8923102a 0x16040a280fd017a 0x218c00b80af0276 0x5418f83b107d2) (w 0x26400f892500ea 0x9c45f82c3011a 0x7fc2d28908815f 0x248c40a81d31a56)) (q (w 0xfec66483590bf6 0x52c0a283f107ea 0x2eec057814701fa 0x24741618a650092) (w 0x22fc18f80930762 0x1d400a8919004e 0x24e046801f124a 0x17f44908a111235))) (q (q (w 0x33c4e48c7709b2 0x24c19d810101c6 0xec44318099011a 0x7c4928027117e) (w 0x87200ac01500ea 0xbc2013c1c1050e 0x246a046c0df0356 0x216c1488af31656)) (q (w 0x1ec03b80730fe6 0x24e00a805d00ea 0x278204cc1dd0d1d 0x30da057c6db065e) (w 0x1a400a40e986ce 0x1dd2049c093027b 0x1cf44df832f06ca 0x704700841f07de)))) (q (q (q (w 0x10b40fd8c1f091e 0xca42f48d03106e 0x1fcc148805d11d2 0x246c03a807b00ee) (w 0xb5400f892515e6 0x24c45f8ac90892 0x4f400a807310b6 0xc3413d81ea802b)) (q (w 0x86a03ac2d5083e 0x872049c21f1ace 0x4f6188830f1152 0xb4c18881d50471) (w 0x29aa0a2cae707b6 0xb543df41478bde 0xb401589908357 0x7be09e821a805b))) (q (q (w 0xa6a0fbc189134d 0x268c53581f900be 0xdc41af88ab017e 0x27cc0cd8b330e0e) (w 0x264202fc2c31bc6 0x666006819910a2 0xb0c0e48c5113be 0x7ee07680ef0636)) (q (w 0x1c8c4c7849908fd 0x1b5437b863500da 0x87628e88d283ff 0x19c26c81db067d) (w 0x8e40d2821e845b 0x232a117c1d700a2 0x250402d80190632 0x196c0f542318d7e))))) (q (q (q (q (w 0x1efc35883d70e8a 0x297211bc3d319de 0xa841c5424b8312 0x93e27b803b00f6) (w 0x18a2006c1950019 0x11c4b7425b89b2 0x11e2da88fd0af6 0x9762ab85471c69)) (q (w 0x19b2132c2911655 0x136412d8683053e 0x9ee71b88d284b7 0x9fe2c988ff0819) (w 0x210210bc22f042d 0x253449c88cb03e6 0x35606a8e34845f 0x35214dc56f1c69))) (q (q (w 0x38d206ac56f0ada 0x9be2b7856d04de 0x10642ca84a31c69 0x1c420642c78ade) (w 0x87a174c06705af 0x1a8a126c24d04a6 0x257a09ec13d034e 0x33c44041a7834a)) (q (w 0x1e8c06f86a284a7 0xbae19d82531102 0x76e19681db1525 0x1b541968397034d) (w 0xbce076878a834f 0x87a175c6d905d5 0xb3c14f821705ae 0xaac30080db14a6)))) (q (q (q (w 0x85e0d6833b0db2 0x12ea03cc4ff00f1 0xe9c5c0867d0b1a 0xebc0e7810e859f) (w 0x40a087c6e1155e 0x20440c41cf866a 0xfc41d7883485af 0x51409e821e85eb)) (q (w 0x204c1cf87128613 0x2902191c91511ca 0xf340ba432b82da 0x1d444b182a7053a) (w 0x99c71a41758076 0x1bdc3a3857f0af6 0x364108840c84cf 0x84619a8395019a))) (q (q (w 0x38d42a7849b1c79 0xd5c28d857f0d52 0x3643d6857b1392 0xa760c380bd019a) (w 0xe6c19bc57b1c69 0x147400f43398afe 0xd160b78a8a867f 0x355a19fc571067d)) (q (w 0x2f41b383ff153e 0xcd410883951026 0xbd21a4c325030e 0x2f4545814b02be) (w 0x234c19288bd0f5a 0xa7614e8a8a85eb 0x57c3f885771069 0x244c469829d02d6))))))) (q (q (q (q (q (q (w 0x34143f8429d917a 0xffc41a8297017a 0x56c1b389511206 0x24521a8c2c3064a) (w 0x204c17a829d06d2 0x1ec1a488bd06a2 0xcfc46989131212 0x24541338812853b)) (q (w 0x234c0c3836906ce 0x2fc11e82ce84cf 0x204c0ad89031aae 0x1eb452c82f50052) (w 0x243c1a488bd04ce 0x234c19286c311ca 0xcfc4868909053a 0x1ec0e740298ae2))) (q (q (w 0xae0158434847b 0xffc6f18dd51701 0x263a14ec3671aae 0x87c094821b04e6) (w 0x1ec36a8603035a 0x69c57342cf8676 0xcda0d3c2cd065a 0xbd62bf874703fe)) (q (w 0xbac1ca81171005 0x24a175c32d00f6 0xcec529821b03ae 0xa7c10f41d780f6) (w 0x180c0d681d6853f 0x75e19f885f0052 0x23405381b10819 0xe6436a833b01b6)))) (q (q (q (w 0x5ac504432d8052 0x187465f87f10676 0x75c485832d122a 0x244c2f288d30052) (w 0x84419f8909121a 0xb3a0ebc33f10be 0x26c237421190be 0x154c100842f1312)) (q (w 0x10344e4819318ee 0x44c1ab80a70252 0x5fc41a83af1732 0x1ec19d8a090b06) (w 0x75c40982110daa 0x217c0d388bd063e 0x244c2f288d30052 0xe5204dc33f121a))) (q (q (w 0x2e6445e81db0306 0x1f9c19d8583106a 0x75c409809b122a 0x15c419f88d30052) (w 0xcec06d81008137 0x22f2089c02900f6 0x160c17588351732 0x234c08988130fce)) (q (w 0x26c17a891509b2 0xa619f802910be 0x26e03d833b0a85 0x16610d80590125) (w 0x44e01d807b09d9 0x1b442bd806d1c69 0x4a60c3874b0b6a 0x51409e82a70cb1))))) (q (q (q (q (w 0x1ec0d5879b072a 0x296209ec331030e 0xd5c21c863b1aaa 0x16d4094857b1c6a) (w 0x44c1914129830e 0xc6c48486030252 0x9c419f890d117a 0xa2094c6c30052)) (q (w 0x180c09e4145827a 0x180c0a28128827b 0x41409888128253 0x1ec01d817b02ea) (w 0xfa413d8915030e 0x4a60948029067e 0xcfc094813d1179 0x44c01441298052))) (q (q (w 0xd7c70b87688263 0x78a09ec9c50f72 0x192c56786770382 0x14ec2988589027a) (w 0x22ac0cf81931bc6 0xb0c2cc8a390c9a 0x4f618d86e10bca 0x191c18183a51785)) (q (w 0x1ec43b7818d01da 0x28fc3d641459472 0x4f426281451b96 0x1ec2c18835029e) (w 0x19344728de30076 0x17941618599121e 0x2434370802904e2 0xcfc094890b0636)))) (q (q (q (w 0x9c409888130646 0xa419f8909121a 0x4f630e83068263 0x33bc28d81c10809) (w 0x4c445e83d3171a 0x4a4485890d0052 0xa402d8571067e 0x64c51f89908253)) (q (w 0xc22098c07b043e 0x516198807b0356 0xacc26c803b0261 0xcfc45e80290252) (w 0x5ec24182da8263 0x5d626c807b0076 0xacc0c381450261 0x16c014812909b2))) (q (q (w 0x117c26040298052 0x4a613e85d50bae 0x97c02485ab0ff1 0x5541d78d1d08ee) (w 0x11041e74131955e 0x77c22a85fd0c0e 0x125c71a4145932a 0x17f403d857b0afe)) (q (w 0xee42ca418d88aa 0x15ec2a78564834f 0x280c3688dbd00da 0x6ae3a5857f030e) (w 0x1eda014c18d0051 0x240a0ebcd631b0a 0x5ac64841df829a 0x166c2fa818a83c7)))))) (q (q (q (q (q (w 0xcbc01089b68317 0x34e404b4201859a 0x3945aa82f88423 0x35c46cd82ba81cb) (w 0x1fc426182af013e 0x17c40c38cbf145e 0x97e014833f1226 0x242a157c15518b9)) (q (w 0x1b4418981c114d6 0x15fc233872b0d56 0xe94409825f0c36 0xfdc1fa890306ae) (w 0xa4c19485f1055e 0x1bdc014833f1226 0x62c546890a84bf 0x97c07d81c1013e))) (q (q (w 0x3ee014833f1226 0xe5c04f874100d9 0x28a419784270e4e 0x22f40c3891501f6) (w 0x73207dc33f1212 0x20d40aa82010652 0xca414980fb0b06 0x242445e89130052)) (q (w 0x265c0eb40fb867e 0x62e1e98281171a 0xe541ba80bd0739 0xccc4098537064e) (w 0x62c48a86e500b6 0xa448480fb11a6 0x3ee2b8833f117a 0xc843978d1d18bd)))) (q (q (q (w 0x244c149890901f6 0x242a0c5c33f0052 0x119c6cc885d1c4a 0x73602d839302da) (w 0x296407680250019 0x31444368b2b0f5a 0x6ac036890d06ae 0xc143a5890f0da2)) (q (w 0x20d437183210d86 0x16c16180290b06 0x3ec19f818b11a6 0x1c1c455400d813e) (w 0x9637183210586 0x2d7c69884990379 0x343b38723050e 0x1b440d580090c76))) (q (q (w 0x204c012819b1216 0xc142bf809f039a 0x243c0c3805b0586 0x1b8c48985f111ca) (w 0x1bdc01480fb0642 0x234c2c188350e96 0x21b2004c33f0316 0x662006c6e303f6)) (q (w 0x314443681c901da 0xb0c3718321060a 0x116433281e680db 0x2c4c4ca85f50b36) (w 0x10bc1e541998872 0x63c30e84dd07d6 0x1b448681991216 0x242417e890f013e))))) (q (q (q (q (w 0x234c02d82c313be 0x17c400489150316 0xa4190833f1226 0xcfc3978c5f01f6) (w 0x2bec18540098ae2 0x3ee02d88b6813f 0x62e46583d311c1 0xd5c0b084df1271)) (q (w 0x29840fa8a591322 0x209437186c10642 0x235a0b0c5e91266 0x13a4478418f80b6) (w 0x191c5428dfa8333 0x26ec34483a91216 0xd9c143828907e2 0x7fc31a881303be))) (q (q (w 0x61c48a87470672 0xa4194833f0cde 0x6ae00484db091e 0x66c473802b05bd) (w 0x1dc3d482091216 0x5741fb87f114e6 0xca4247890f06d2 0x1d0431c8dfe8057)) (q (w 0x149421382010e86 0x136c0d58c310056 0x317c2bf81551c6a 0x61c39788bd0af6) (w 0x242401483290012 0xfc2015c33f121a 0xfa419f800904ce 0x8420d5c0290652)))) (q (q (q (w 0x26bc03b816b0106 0xfc46b787f10fce 0x6ac17a89150c16 0xebc0aa8e3509b6) (w 0x317c2c1857f0af6 0x240c3872f0056 0x2424014832907d2 0x15c40048213067e)) (q (w 0x2434585890a8057 0xa401585e90bde 0x317a015c33f0012 0x17a4487805b00da) (w 0xa439781410476 0x19bc19f802b11a6 0x2e344f641418012 0x6ae3a783d3046e))) (q (q (w 0x234c0d581411179 0xcfc01480090056 0x15fc3f083368053 0x234c0c38029121a) (w 0x26004833f0056 0x38c38d81b10f85 0xc6c45b402994be 0x338c40f402b864a)) (q (w 0xd5c4154141907e 0x143405e849f0f5a 0x6c6369855d1a22 0x232c192836901cd) (w 0x39e46488b705ee 0x145428d8cad1391 0x6f627b833500f6 0xf1a0d7c1af043d)))))))) (q (q (q (q (q (q (q (w 0x23bc5cc41cd817a 0x232c47088411042 0xda423c894e83af 0x20344058801064a) (w 0x205c3b8880c83bf 0x1d2c023828283cf 0x13dc37b86fd0aba 0x3842064047830e)) (q (w 0x7d64ea840c81c3 0x1b6c27b80e31a21 0x2384695880c83f7 0x235a0ffc155029e) (w 0x6f40eb42018c6e 0x160c00485971a4e 0x61c2bf857b1c6a 0x15ec2cb8e3483af))) (q (q (w 0x22108c0090afe 0x9b400442138d5a 0x8de2bf857b1c6a 0x6f40ef8cfb01cd) (w 0x1c0436185830012 0x1c4c45b40e7830e 0x6340de853d11b2 0x2407388df101a)) (q (w 0x2c40eb8211030e 0x6340c48ba081cf 0x39e073818d8012 0x30a441c88ef0405) (w 0x6242cb818d03ae 0x303441f8d27037a 0x160c004872f01ce 0x61c2bf857b1c6a)))) (q (q (q (w 0x136403d897881cf 0x15ec71a800901ce 0x145420640e78afe 0x25401d807b195a) (w 0x3712073c0e70012 0xfdc1d983a90526 0x265c49c859907e2 0x24bc47785ef0336)) (q (w 0x349c0c488e1182a 0x123c27b872f0b2e 0x1b0c2bf857b1c6a 0xfda0c6c009064e) (w 0x8dc2b48e030fd6 0xc9c2b882bb0426 0x62421b818d0e02 0x15fc2bd8e350b2e))) (q (q (w 0x12b420641d78012 0x13dc6378af30796 0x68446f41df886e 0x63428081d70c7a) (w 0x15fc2bd8e3503be 0xda455b41d78012 0xa2c29f8c128407 0xfc41fb83b30752)) (q (w 0x14f43b883271072 0x624247858303ce 0x165c10181d70cde 0x242bf857b1c6a) (w 0x14f42a241d7831a 0x75c31e880d0336 0x15ec71a85970a02 0x39c0c680090afe))))) (q (q (q (q (w 0xccc28a81f4831b 0x8c418c88cb0316 0x39c36181df1272 0x624497894107d2) (w 0x15ec71a818d008e 0x1fd20c5c0090afe 0x8dc2b48e03146a 0x68440b853d0426)) (q (w 0xaec2cb84370ae2 0x15fc2bd8e3503be 0x205a0d0c0090312 0x165c0d08375081e) (w 0x38d402382710312 0x686004857f0af6 0x20e4493800d1181 0xc9c361863717e2))) (q (q (w 0x205c68b881883af 0x6ac0eb83750d2a 0x6840c485970fc2 0x11c07385830316) (w 0x15fc2bd8e35031a 0x2092023c1870012 0x17c413881890fc2 0x15ec71a8009008e)) (q (w 0x61c0c680e70afe 0x20340a7882e808f 0x1fc3a640e788f2 0x11bc22b809701fa) (w 0x165c0a9807709ba 0x38d42c18009086e 0x11c0a5857f0af6 0x15ec71a800903f6)))) (q (q (q (w 0x7e2b8801f0afe 0x11e06680d90fb5 0x1fe27f80cd0085 0x53e4c88d770f59) (w 0x18443068a630c1d 0xf04135873882a7 0x6360d4821e8317 0x68616084230d31)) (q (w 0x8e20d5c6b10f2d 0x75e0c383d916d2 0x246a0efc27303d1 0x138471a40818102) (w 0x5e439241e789ae 0x15b42b783be83eb 0x254054874c8423 0x84e3ac826e8153))) (q (q (w 0x8c62af854d1c69 0x27b42c082b70819 0x38d211bc4f7154a 0x61c11c423b8afa) (w 0x97e0c383868473 0x10aa133c187131d 0x61c3ad426b830e 0x9be0c3849284db)) (q (w 0xe22139c18710f1 0x61c6b24281830e 0xa960c382a48517 0x215208bc187022d) (w 0x61c23e42af830e 0xb3e0c389c88583 0x44210bc187042d 0x61c1194111830e)))))) (q (q (q (q (q (w 0x61e0c381bc8467 0xf2a0dec455040d 0x1be43888035096a 0x16da103caf308aa) (w 0x6320d4c24d0352 0xf410a418d8c06 0xba4571845f0202 0x2fc061820e842b)) (q (w 0xaa434340c38586 0x7540eb866d0c72 0x136403d83350222 0x1cc09b420f8b02) (w 0x4de2ff82091a6e 0x265c38886b308a1 0x334174424d88aa 0x1af2154c10301fe))) (q (q (w 0x1da216dc4d1089e 0x38d2175c0ef01da 0x8462b782110aa2 0x18b217ac3670b41) (w 0x287448c430782aa 0xc2e727882c8613 0x38218bc31705e9 0x180c0d440e181a2)) (q (w 0x5d63ac81748353 0x331c02a8149013d 0xb9202ac33307a2 0x24ba04fc2e11bba) (w 0x62449341498312 0xc662698e3485cb 0x74a190c48711f1 0x8fc6d443238092)))) (q (q (q (w 0x298c71b88da865b 0x183430789451282 0x9ec48a43318c22 0x171c02685c884f7) (w 0xcde353827a809b 0xb9a151c2a31619 0x2332173c4f70dae 0x7c49d4339803e)) (q (w 0xd2600f894c867f 0x1921a8c6c31251 0x210a1b8c3730c4e 0x7c4714373803e) (w 0xe1e00f892486ff 0x26421c4c01f1289 0x742121c7ad0486 0x34920e8c3250d86))) (q (q (w 0xd9419286c3076a 0x2fec5c1814686cb 0x51e37683270dbe 0xe2e48c846b125d) (w 0x20649c80811031 0x1b0c162835f05c5 0x208c3308916858b 0x7c71b89248723)) (q (w 0xc8c53243938692 0xee45df43238762 0xe5e00f8930872b 0x1de21cdc01f1295) (w 0xe761d88a650382 0x143218cc4dd0631 0xcc448e42bf857e 0x71413087348663))))) (q (q (q (q (w 0x9862f486e10caa 0x1ce21c9c39306fd 0x194c226439f8762 0x1e643d8804d1916) (w 0x2422026c7910f1a 0x4c48b41f783ee 0x1cca1d0c01f124a 0x71632a81c50172)) (q (w 0x245a1d1c01f1045 0x120415143a98012 0x51e0cd814706e2 0x1b7c36183690641) (w 0xc8617587948547 0xdc6283858111f9 0xda430e81cd09f1 0xbb62b782ec839b))) (q (q (w 0xffa1dac03b0551 0xb0c0588cc90186 0x30e19283b10092 0x15cc1dfc961105d) (w 0x232c71b88b68783 0x1ec2fe8394878f 0x2640e743958ada 0x15cc41d4099837e)) (q (w 0x2021e6c3b7037f 0x1fdc1e68b0d01d2 0x3a6192833503ea 0x230c68a80c30101) (w 0x7c5a1833f01d2 0x3541ba8a3c81d3 0x5ec3ac89391032 0x3a446c8e370426)))) (q (q (q (w 0x3561ca833f126e 0xcd415443cd802a 0x32f410a831087a3 0x15cc20f81f50cfe) (w 0x77600f833503ba 0x26210ac39501d1 0x206204cc1dd02f6 0xec0bd80390552)) (q (w 0x249c46c8e371272 0xe61e68215072a 0xec0bd80a901fd 0xe41ca833e8153) (w 0xf0c0244039802a 0x95c05f88350bc6 0x2c457a83751092 0xe205fc31b0586))) (q (q (w 0x1e6c46141dd828a 0x243210ac17b0076 0x85418d886105ce 0xed4376881906ea) (w 0x236471b817b1272 0x3a601c81dd01d2 0x184c4f280ed0445 0x2e54557871d0092)) (q (w 0x2c436185731086 0xc6c00f8a2d0712 0x77633780990672 0x33840bd83b50745) (w 0xc6c0ee839306fe 0x166c3948339122e 0x3a419f85f70132 0x167c06a866f003e))))))) (q (q (q (q (q (q (w 0x1eb201cc0150072 0x26605e80dd11de 0x2f406e88491019 0x1fa40b288b481ab) (w 0x7760af8a8a81d3 0x4c401c421581ba 0xb8a098c6e3064a 0x2b636182e1015a)) (q (w 0x24111c51d122d 0x16fc01c8c3504af 0x14741ce88d28553 0xe42fe84550552) (w 0xd52154cc350b7e 0x8e461184850232 0xa9c2038c9718fe 0x87c0ec84010566))) (q (q (w 0x10419581770436 0xb643038c77020a 0x11541ea84971006 0x51403d85fd15e6) (w 0xe42c382a90076 0x10661a80090b7e 0x8ea08cc16d07a1 0x21414a41778b02)) (q (w 0x16fc01c8c350082 0x76662a8a8a8083 0xb0c5dd80b10539 0x345446c423b8636) (w 0x147400a429d9186 0xd2411d83908553 0xe5c2cc81cd1472 0x1404005839b0312)))) (q (q (q (w 0x1eb405e82c3128a 0xe8427b801f088a 0xac49d833906fe 0x7362808041003e) (w 0x26442081dd1041 0x10400f8b430186 0x2f40744099839a 0x3a60158c9f051a)) (q (w 0x13607080450099 0x177c4b081d91019 0x20ba06ac8b701aa 0x76627b8bdf18c6) (w 0x7641de83210fdd 0x20346f188ab033e 0x28e406a88e11a56 0x18f416182690b32))) (q (q (w 0x2c446c88db116e 0x10400f8b430056 0x20b20cfc1cd0a02 0x177c727880b042a) (w 0x7760e6819f1a2a 0x20042c0857d10f9 0x13dc04c8d2b0362 0xec472080c303ba)) (q (w 0x7c5a181cd033e 0x18bc40b40998082 0x1b4c695872b0282 0x14b424a84fb0292) (w 0x1e7c14c84c90b16 0x42450d8791005a 0x347417780ed04d2 0x4ec0ff81310e06))))) (q (q (q (q (w 0x39041ab83590132 0x4740248a07015a 0xb0c1d880c306ca 0x67c0a985010162) (w 0x10400f8b430056 0xdc204cc1dd039a 0x20b41d580e9009a 0x39346ab83ed07ee)) (q (w 0x16644058deb02b6 0x230c46582f71a56 0x67c0a981dd0132 0x10400f8b430056) (w 0x4c00a404d839a 0x25dc534404d809a 0x119c0c989fb1216 0x136416d802d0006))) (q (q (w 0x244c143810906ae 0xef407689151026 0x1c0c68e815515ca 0x1ec058851d0262) (w 0x1241b280c302a6 0x390453281c1140e 0x2d0c36183b1023a 0x286a001c041003e)) (q (w 0xd642c08a7b091e 0x2c405688350afa 0x30c161839f0a3a 0x281c024811d06ca) (w 0x10400f8b430762 0x7440c58322805b 0xc016890d0452 0x54c02683b106ca)))) (q (q (q (w 0x10400f8b430056 0x7c111804d052a 0x345445e4003809a 0x7c00182230322) (w 0xe026821d009a 0xae435e80cd059d 0x25240b784e51516 0x2374489402d9042)) (q (w 0x169449640999026 0x103461c88ff0ede 0xae405e80cd0f5a 0x2c40b788dd1516) (w 0x21f2056c2c30056 0x1d4c26c856d0f1e 0xb404c80ad0282 0x1342b7839f0c8e))) (q (q (w 0xb0c31280c302a6 0x3b409d83b10092 0xac2258015023a 0xe4020801f1686) (w 0xb449140ad8006 0x26604c8908805b 0x10c4282849509f5 0x13cc25586f3138a)) (q (w 0x461c85a50ede 0xb404c87ad03a2 0x112c05e86530b8a 0x1340588a8b073e) (w 0x1894532836502a6 0xec402480390586 0x2b4320802b0d86 0x7c5a180c30006)))))) (q (q (q (q (q (w 0x331446440998082 0x1044664880b11ba 0x26446588bf0072 0x96a04cc0030056) (w 0xb6c23a83c5093e 0x2b603d84e509b2 0x1c0c46f8ccb0ada 0x10400f803911aa)) (q (w 0x3a62b9882e8187 0x26445b88d50186 0x16943b740998006 0x1eb447f8c39072e) (w 0x2c454580bd008e 0xdfc00f89450056 0x11e0b783390586 0x11a061cdc31369))) (q (q (w 0xebc181804901da 0xe8c01c82c31936 0xdfc02689171a1a 0x10400f8b430056) (w 0x26400183870672 0x4262b98372808f 0xc04c8387008e 0x22fc20d8410808f)) (q (w 0xf0446a40999a2a 0x11c0018099116e 0x98c17582348133 0xc0c1fd8e57071a) (w 0xda405883af021e 0x31c06082c31936 0x10400f8b430d76 0xce41bf83870212)))) (q (q (q (w 0xe40238099122e 0xac00f804d0006 0x62469488168007 0x11e02084f70496) (w 0x82416d8c1114f5 0x242c4bb89130da2 0x1ec02389151026 0x2432026c5e50bc2)) (q (w 0x1474026893911e6 0x1360208ae506ae 0x15f42c0820914f5 0x26641a890b1226) (w 0x26413481530001 0x17842f2807b008e 0xc5c02683b10586 0x33416784968003))) (q (q (w 0x160415c8a8b1766 0x20640af857d00f6 0xc5c02680011076 0xc2ee802b0082) (w 0xe42f2802c8003 0xd5c179402d8006 0x30441b2811d0092 0x1b4431782090156)) (q (w 0x1b0c4d388151242 0xb0c2ee80410162 0xe42f285e10762 0x1c14545404780f6) (w 0x23745d088ff0572 0x136001804102de 0x8242b6826f0d79 0x13440f881709ca))))) (q (q (q (q (w 0xac03d802d008e 0xc01c85e50bc2 0x2aa015c80f0002 0x248441b82090afa) (w 0x20fa023c5dd134e 0x26646e804d8ae6 0x11c04c85731001 0x1794020807b005a)) (q (w 0x7da016c0030072 0x1b22023c0411a1a 0xb40238d0d0026 0x600180010056) (w 0x2b04015c1890529 0x22fa016c0410006 0x2e8c01680478ada 0x255403d820905b6))) (q (q (w 0xc02080011582 0x178428e863c8003 0x2352016c04111b2 0x38d401680998ada) (w 0x388403d82db0412 0xc02080011c3e 0xec42e0899c8003 0x7c5a18a65053a)) (q (w 0x600080030082 0x22f45d1851d008d 0x1ec0c4820905b6 0x1040008ac112aa) (w 0x147404c40018006 0x1ec31e8209078a 0x236470f8e210bc2 0xc2ee80410002)))) (q (q (q (w 0x14742b683868003 0x245c10482db1c6a 0x17940c4807b0736 0xc000893b1b62) (w 0xdf2000c01f0082 0x1c0c53085090382 0xc6c01d83e90786 0x1ec020801f1686)) (q (w 0x26b41da88008007 0xb601d807b07aa 0x15e4023c6d3049d 0x1ec1ea80031082) (w 0x11c2a440998076 0x402080991272 0x177c4b0802c8133 0xe6a04cc0010132))) (q (q (w 0xe5c1a484d9027a 0x624023806b0126 0xe8c12b8501012a 0x401d807b0226) (w 0x11e020801f0132 0x9c2005c00b0735 0x4c0ba8841017e 0xf5401688371c6e)) (q (w 0xe401d807b0006 0x245c67083a28007 0xe4c1c380a90226 0x7c18d80470006) (w 0x49a001c00107d2 0x22f427b86d30542 0x401d807b0a3a 0x177c405402d8006))))))))) (q (q (q (q (q (q (q (q (w 0x7c46680010226 0xb6001802d1196 0xb445f80a90001 0x1dac45e403b8006) (w 0x44c376880b0076 0x233401688bf078e 0x7c00083e90006 0xe28e88128003)) (q (w 0x61c0018e4d0439 0x136c107402d8002 0x7c2bc803b82ee 0x11e00081870082) (w 0x10448685d91225 0x14740008187066a 0x68a016c02d008e 0x33406c82ad059e))) (q (q (w 0x11e19a807b0202 0xa5c1ab801d103d 0x14cc1928a4b170a 0x2054406882118c2) (w 0xb403d81cf0296 0x2b2035c001008e 0x237a04ac8d51286 0x23542b680950bb2)) (q (w 0x104035880f11c2 0xb401c8335003e 0x2032035c001008e 0x80c5c388d30ed6) (w 0x52c0c3806b0dda 0x4023807b039e 0xe940f2830c80d7 0x2614192836707e2)))) (q (q (q (w 0x11c016806b0c82 0x73c080814b017a 0xb6000833500f6 0x3702035c601035d) (w 0x1b0c0e781010296 0x2561928001066a 0x252023c0470001 0xd9c00082d505d2)) (q (w 0xe1c0fa87fe812b 0xe941f88d5702ae 0xe8c1b38095061a 0xb41bf8325008e) (w 0xb60008335003e 0x1ae035818d0115 0xb6c15a84e904fa 0x393470f8e210412))) (q (q (w 0x10409d800302fe 0x7bc0e78187008e 0xb42ee833500f6 0x28c035408b8002) (w 0x5fc13b82b509d2 0x10416d803b04fa 0x7bc0e78047003e 0xb42ee833500f6)) (q (w 0x10e40d4403b8002 0x299c5d081d702ee 0x7bc0ea808b0076 0x419a804100f6) (w 0x2482035c02d0bba 0x20542f2880f0076 0xb4035803911aa 0x16443414039808e))))) (q (q (q (q (w 0x1bfc21c849f1742 0x7bc24b847503aa 0x1ec29983b9039e 0x177419a801f0082) (w 0xe401dc0010ada 0xf241cd4039805a 0x24ec2f2803b008f 0x10400f802d0072)) (q (w 0xc3420187e2805b 0x1c440ea803d0912 0x136416d8111043e 0x4040e783d50566) (w 0x243201cc33500f6 0xe4138851d0bb2 0xcd403d810112ca 0x7c0008119030e))) (q (q (w 0xe201dc02d0082 0xec00a4039845a 0x40bd823c8077 0x61c111403d805a) (w 0xf401d89250002 0x1b7435c403b803e 0xa9c0c6406b8b3a 0x7bc5d081d50912)) (q (w 0x7c020807b0072 0x17740168001066a 0x2062000c03d0076 0x4405880d0cc6) (w 0x37ac02f863c805b 0x419380b106ce 0xb7c0cd82f68073 0xd4401680390f5a)))) (q (q (q (w 0xc9c280818901ba 0x1fc201cc0bd0002 0xee45e88d30e16 0x40c0b5803d8a3a) (w 0x234a020c00103e2 0x419388bd05ea 0x17e020802d0a3a 0x7c516866f0072)) (q (w 0x22e00081f10202 0x1c54003828311c1 0xb42388bbd0966 0x32b401c82bb059e) (w 0x13dc0c4851501ba 0x2f4193801f145a 0x17c00081f10202 0x1e00f808b0ec2))) (q (q (w 0xffc1b9815f0745 0xdfc161824300da 0x1c49d89450672 0x40405e8103003e) (w 0x102003c00103e2 0xc6401e4039986a 0xe4075803508de 0x30d400081f10202)) (q (w 0x265c27e845515e6 0xd246ef8162806b 0x264435d83970326 0xd419c837f108a) (w 0x7c408080bd000e 0x2ba2003c001003e 0x10fc5ff846f096a 0x198c185403588aa)))))) (q (q (q (q (q (w 0x278c117829d01aa 0x2bcc00f800102be 0x1fa201cc0d11516 0xc9c17a836702ba) (w 0x76447040418002 0x5fc2ef813b0082 0x3445458039005a 0x1dc000803d15e6)) (q (w 0x1c0398069081a 0xdfc13287fe805b 0x2bcc016893b0672 0x1dc0398069081a) (w 0x400f800700ba 0x1e5409a8844800f 0x30d41ac89191212 0x71c48d871f132a))) (q (q (w 0x13c433183b10382 0x235448e836514ca 0x2c400388bf070e 0x4361801f145a) (w 0x2ffc72282ce800f 0xb62c28ae90a56 0x5743fa87710ff9 0xabc11b8d0511de)) (q (w 0x6244f680e1005a 0x335400f8001064e 0xe600384f719ee 0x8dc0d0809f1019) (w 0x71401681c10396 0x2364070819b16ae 0x2c461a89ed0c7a 0x1b7c17e860f003e)))) (q (q (q (w 0x140400083270d86 0x335422484f719ee 0xd8201cc039000e 0x2cc3f8403d8526) (w 0x419383b70a3a 0x203c00140418af2 0x1043c380038af2 0xf452640418072)) (q (w 0x15e401ec001064e 0x2ec23984470bfe 0x1c440348115096a 0x33406c82cf081a) (w 0xe40208003003e 0x34e403c840c8007 0x204a020c15f0572 0x147400087f106a6))) (q (q (w 0x17e6828041190a 0x245412f84670e55 0x1aa435b82bd0a3a 0x27b45de849b0546) (w 0xb04167804500d2 0xc9c05880cd01b2 0x5dc2c082fd0c1e 0x1e600080bd112a)) (q (w 0x131c48981371215 0x448688130b66 0x7c28d84490a3a 0x244c265890a8117) (w 0x177c25984c7122a 0xfc28e80011026 0x1acc05a826b007f 0x2f403c89650116))))) (q (q (q (q (w 0x1c001817700be 0x29b42ed40038072 0x20fc25e88390526 0x9343888163007a) (w 0x115400f8001064e 0x3aa01ec9970d66 0x17c05e8079007e 0x2bcc4cb86b3007a)) (q (w 0x87401c80070006 0xa246b640038072 0x5201cc001064e 0x33dc01640038006) (w 0x88c00f84f719aa 0x88a016c01f124a 0x7c492803d81ba 0xecc6c0403f805a))) (q (q (w 0x1b0c070804507e2 0x183c00083270162 0x88c1b380bd05fa 0x554016803f0746) (w 0xb600f892506e6 0x1c001837f0082 0xe5c0ac800a807f 0x344436986d70692)) (q (w 0xc9c27b8cf71c6a 0xe8c111801f0002 0x15f400f8925007e 0x1c001837f005a) (w 0xb600f803c8017 0x1b0c07080451c1d 0x183c00083270162 0x88c1b380bd05fa)))) (q (q (q (w 0x2c01683a302b6 0x7c001837f124a 0x7841f24003800e 0x1cac187830d0df6) (w 0xe447c40078356 0x225419380b10d86 0xd14001400b8002 0x287443d87f4805b)) (q (w 0x35ac3e6862b0ce6 0x7142d981b70b6e 0x4e40408087094e 0x4842c3835706d2) (w 0xc9c36f889502de 0xe62ac848f0002 0xedc0e085cb1075 0xb8c35086990342))) (q (q (w 0x112423284690072 0xae41568ac915e6 0x183c299878700d2 0x5bc01680fd05fa) (w 0xc9c36186df0006 0x78c71a40398002 0x23743fe403d8ade 0xb740fe829112e2)) (q (w 0xfe000832706d2 0x1d740f6813700d5 0x5443fd405f8002 0x25c42d983f7107e) (w 0xfc02f88dd05ae 0xb5427f80430892 0xab42ca8ac915e6 0x1a415c83b90ab2))))))) (q (q (q (q (q (q (w 0x48400f85330f0e 0x5bc07e805d0ada 0xb40098001064e 0x35d201cc0390006) (w 0xc9c36182e30d3e 0x10401c403f8002 0x30cc1cb4039805a 0x129c56481b7082e)) (q (w 0xc9c299866b010e 0x5bc07e805d0002 0x33a409c803d166a 0xda41a4855b0186) (w 0x161c00f800106ae 0x1ffa01ec16f0ada 0x419387870f42 0xe401e8373003e))) (q (q (w 0xb601680410006 0x24bc1db86991665 0x27b4354820b1082 0x23fc4538bbd0936) (w 0x41938069059e 0xa8c0058357081a 0xc9c058889502a6 0xc02280bd0002)) (q (w 0xb406680d9081a 0x50c03187fe8017 0x40f883390206 0x1034001816f003e) (w 0xdcc01680cd01b2 0xc9c3d040398016 0xb4c211403d8002 0x9f414382a51cae)))) (q (q (q (w 0x5cc050804f0eba 0xf43ff87cb0106 0x4193834906d2 0x3dc0058373003e) (w 0x15b400d816f0e5a 0x1034001856f0072 0x10601680cd01b2 0x2ef424d86a90415)) (q (w 0x1ae20682cf13da 0x15b400d803d06ae 0x82a03cc40d0ade 0x97c10c86a90c7e) (w 0x15c0478bbd0a36 0x1f2c04180a1009e 0x10406180790ffe 0x15b407b801b0ab2))) (q (q (w 0x2c1b980390e5a 0x5bc2c3801f0002 0x36420680030ade 0xc2b9802d019a) (w 0x203c20d88208017 0x2ae43948308805b 0x338458288350a5a 0x23bc01688011082)) (q (w 0xc9c00580030b0e 0x284440c402d8002 0x7401b881f079e 0x15bc2998965012e) (w 0x28cc2b681e70026 0xedc0598c610fba 0xde0008327101e 0x1dc01b8357007d))))) (q (q (q (q (w 0x31843ee8a33017a 0xc9c40783b70166 0xc005802d0002 0xe657b8000806f) (w 0x34dc41d8ac5107d 0x64c29984390ac2 0xffc16f88390d3e 0x1f7c51980bd098e)) (q (w 0x20041b3803910e6 0x4193802d006e 0xe5a016c00b0006 0x338448b82110c6e) (w 0xe8c00f8001064e 0xde1d183670ada 0x1d4c4a582931205 0x534000853315de))) (q (q (w 0x1ffc00f837302f2 0xd9c01b8349007a 0x7c01683730746 0xc2b9800b0006) (w 0x26441a185bc8017 0x3b407f80bd0f5a 0xb0c1e183050606 0x236c05881f1116e)) (q (w 0x7c00588e30dbe 0xc4a016c001064e 0x4cc35b811f069a 0x14c02882b10a36) (w 0x3f42b680170ade 0x165201bc58713fa 0xee4579851700be 0x13fc021856f0a66)))) (q (q (q (w 0x7c2068ac905aa 0xdc03980398ada 0xb400980fd06ae 0xc2c389fd105e) (w 0xe3c189403d8016 0x25a428d82550d6e 0x5c0298051006e 0x20bc01680fd0ada)) (q (w 0x14b4001858713fa 0x2384376803d0e1e 0x1b0c00f800b11c6 0x440178968802f) (w 0x14b400b80390023 0x2384376803d0e1e 0x15b4361801f11c6 0x20bc016801301fa))) (q (q (w 0xc005858713fa 0xbe2d988d8802f 0xe6579844911be 0xdc2068ac911ba) (w 0x156c008801f11c6 0xb42b680fd002e 0xc2c389fd105e 0x27f469c40378016)) (q (w 0xf600580030b0e 0x2bbc23287190951 0x15bc0958e350772 0xf42068ac91c8a) (w 0x5c2ad8011006e 0x20bc016856d01fa 0xc005858713fa 0x66c2d389a88023)))))) (q (q (q (q (q (w 0x11bc46b84ef085e 0xee422b88ff13da 0x15b400083270016 0x37446980bd0006) (w 0x20bc016872d01ee 0xc005858713fa 0x4406c80cd081a 0x11bc6ed88d6802f)) (q (w 0xee422b88ff00d6 0x1cb407b8001064e 0xb42b6856f0036 0xc2c389fd105e) (w 0x4406c80cd081a 0x15cc005801711c2 0xd7c08340118006 0x9407685bd0dea))) (q (q (w 0xb0c1e183050606 0x419386df0162 0x234c1088200802f 0x4193820319c2) (w 0x15b40058011101a 0x112401740258006 0x250c01c8ac8805b 0x1cc2998aef081a)) (q (w 0xc00f88e30b0e 0xbe005802511c2 0x32201bc0fd1a72 0xe61dc89ed0b22) (w 0x15b42b7801b00d2 0xc005802511c2 0x81433988d68037 0x1f242d988df0c56)))) (q (q (q (w 0x115446c82610eda 0x161c21d8b270892 0x41938967058a 0x94470856f04ba) (w 0x444068533091e 0x2c46d801f11c6 0x340446b403d8006 0x16cc50286fb11be)) (q (w 0x236422485910236 0x10341e78ac91c8a 0xc9c2b7825d007a 0x6c062856d0002) (w 0x944708337006e 0x20bc00b88b70006 0x7c4718011101a 0x1d201fc00b11b6))) (q (q (w 0x4039840d15e6 0x6c01f80f90083 0x20bc00b88b7006e 0x7c4718011101a) (w 0x236200dc00b11b6 0x21c421788d7109a 0x44b286930422 0x9447080030ada)) (q (w 0xde00d800b0022 0xf3c46f802d1591 0x2bbc01e894301d6 0x238400185870a66) (w 0x7c4718011004a 0xdc07080bd0016 0xf3c03a40258036 0x22dc000803d01d6))))) (q (q (q (q (w 0x44406882f002e 0x2c46d801f11c6 0x3d401b80e1017a 0xba005c01b004a) (w 0x6c01b800b01e6 0x1522001c0030ae6 0x1c42005c91b05ca 0x115c008c473096a)) (q (w 0x6e03485dd003e 0x242a012c5491235 0x1104480402d8a3a 0x2bcc005402f88e2) (w 0x17a42f78073081a 0x1cc1e740378002 0xfe0de83ce807b 0x42f485ef0015))) (q (q (w 0x2c22a80108017 0x177400f801b006e 0x17740348d2c8017 0x209409b89368037) (w 0x14cc00d803f006f 0x17a42f885dd003e 0x17c401b40438002 0x125a01bc0010bd2)) (q (w 0x6c01b803d08aa 0x7c021800b02ee 0xe001800b8bba 0x4200dc01f0499) (w 0x115c00f80690bfe 0x22fc0f988368023 0xde00083871236 0x9c400084f50529)))) (q (q (q (w 0x247c03040438006 0x72403680ed032a 0xdcc19c891710da 0xc9c70480450086) (w 0x9c400f8a2d0002 0x2f469c40438006 0x258440c814f02da 0x230c00b83bd09e2)) (q (w 0x44021883b1276 0xdc00183e90312 0x7c51680011c12 0x3c69785028023) (w 0x4400f8457022a 0x31441e185788023 0xae0c4802b0002 0x314443283c31071))) (q (q (w 0x8c2021c001064e 0x13dc705804599ee 0x38455d404f852a 0x147411788bd0da6) (w 0x10bc027880b0bbe 0xac02188c1109a 0x2015c001003e 0x231c52c40439c0a)) (q (w 0xce403681c9032a 0x7c015894506e6 0xae00083270d86 0x89407e823f17a1) (w 0x16f42068a59019a 0x124076816d0572 0xf0c27887ef1032 0x24cc1de8961002e)))))))) (q (q (q (q (q (w 0xac41d893b1186 0xfa405880370022 0x1b0c00f8a2d0006 0x111a008c001064e) (w 0x45425e80bb1626 0x11540078c350e22 0x191c0e08616801f 0xc9c1e182ef14c2)) (q (w 0x5e2bc84550002 0x20dc0cd83c30c45 0x9c40b180171232 0x1b0c00180b10036) (w 0x2bcc20680350002 0x5e00f800f007a 0x5c00dc295117d 0x2bcc2068035145a))) (q (q (w 0x7c008800f007a 0x245c28e8924802f 0x103401a80170057 0x44579800f007a) (w 0xf741424011803e 0x7c1098759136a 0xc008817b0d86 0x9c40218520802f)) (q (w 0x7c11786ed002e 0xc0088e370002 0xdc65588c2806f 0x8bc376801704e2) (w 0x4471b8001003e 0x3419c40378006 0xdc4a283731276 0x4193801f045e)))) (q (q (q (w 0x3600180111c6e 0x2bcc4758a150819 0x2dda01bc56d0772 0x29840e089970d66) (w 0x12622a8001064e 0xf0c41c89f51081 0x58c1e5842f0092 0x7c516803704e2)) (q (w 0xee40018e370002 0x126008800d0ada 0xf2c4608a751bd9 0xf1c376801702c6) (w 0x7c00183e90092 0x342b683b90002 0x10bc4fa40178022 0x9c40b183cb072e))) (q (q (w 0xee400b8393006e 0x442c3800d0ada 0xc1f4801f0002 0x14742ef8812801b) (w 0x242467088148023 0x419386570022 0x145402081268023 0xccc17e84f70032)) (q (w 0x176401240178006 0xccc3728011025a 0x7c00680170006 0x663ea80028023) (w 0x5c00f80110055 0x64103800d0032 0xc00f800d0666 0xf0c0b0890c801b))))) (w 0x230c41d893b05ca 0x9c42f485ef003e 0xc000800d0be2 0x23))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,1572917),(2,1491011),(3,345768926576532494330823942288645943443591),(4,2089172),(5,860213),(6,10604052533),(7,1144041313978794119),(8,126456052301877),(9,1843413),(10,1835104),(11,14295687221),(13,123159530881078),(14,1139543211977056444),(15,255),(16,100609676443681),(18,126458871316582),(19,8560117987302747471911),(20,1157564206750826548),(22,125358553464929),(23,70125962633865495793672292),(24,990909030104014900),(25,1139543212849668321),(26,76775312950214431530352773),(27,16175128801),(28,76472860107355894112649351),(29,524944611811606169759731318825),(30,15503270022),(31,127558852812934),(33,4685981958661636284469),(34,121510330777757),(35,139653010145392),(37,4353900032388126400519),(38,131956495745054),(42,7600927853712470433936),(44,574473698805677192465142054952),(45,1581108),(50,69827377856572),(51,9195020328),(55,6973441252752773013536),(56,9195003944),(61,1122344),(62,990895282651799685),(63,12550643859),(64,1035896090862026780),(66,15503646760),(68,542282119628050410523604418692),(70,846777893941313576),(72,4422080338314117699579800034803847),(73,574473698252265853157117050920),(77,123705594642472),(83,1098981675520647220),(87,1144031415622598708),(88,67),(89,2398355983548215975953),(91,3578961118364050989073),(92,554003234286264358),(101,2398328961401165701149),(103,10000425012),(105,87421711704116),(107,959370085729984564),(109,10537312308),(111,10000310324),(112,14295408774),(113,14295408692),(114,604181237028121879175312220212),(115,864778000343506977),(116,123707943551006),(125,100059853537332),(133,16912449588),(134,7084369467406707367977),(139,109413689106484),(145,2398355983548685721621),(146,314464879902148613501845110813),(148,8560329705973794193551),(155,76775681912126302732066857),(159,8302030215556687446044),(161,292764215100563473),(162,15504023592),(163,21104029996759812008032290857963298846),(177,139654084747493),(184,12349243432),(187,1671327),(190,4686036006804967137335),(192,123707272626230),(193,81922609545268),(194,60480052568102),(196,1876181),(199,125351036977204),(204,132506722295953),(206,959367884894674996),(210,95118829191208),(211,1153045214430707872),(213,1139540462862303411),(214,125905154768936),(217,125905692565556),(218,1044961022799028276),(220,4612194960923167006737),(221,1026915284114505769),(223,126458937524254),(233,262474118076930293647676858374),(235,828762948428464287),(237,100614374064168),(239,1035927981732978729),(241,8117490733720443977873),(244,1035927981531652137),(245,1035923583015108649),(253,14295867444),(261,76473782561670216627486877),(262,170159960956102633712153737105174216163372),(267,1085493414814187560),(269,8560118003803140194344),(270,116561118240832),(271,8560118009300698333224),(272,9445872508951535780027),(273,139652204839009),(280,121510330744989),(281,1148557009375502388),(284,12483674284),(288,35062649252997781944344614),(290,34156213156219589822447661),(291,4280113054991763611693),(292,132506655170785),(294,1144046812007235742),(297,9002875900266068205620),(299,14228111457),(300,594282856124500891624589729940),(302,139103322218702),(304,4686031497707311718441),(307,139100905914420),(310,77380587633869974691758132),(312,16107708528),(313,9445872508950931685428),(314,10537279621),(317,1013426472713093184),(319,132506520920210),(320,14161166473),(325,7342632904285098229892),(330,116560447152182),(333,15101280460),(335,72846340749790158718566440),(338,132503634845841),(340,1835093),(341,1098979475155214388),(343,16980287647),(347,117111814070405),(351,604181237950603166709025513513),(355,1153051811835936928),(356,2393586795259642097729233456644100),(358,12282388532),(359,13355860100),(360,12013690932),(365,16174932008),(373,14647012062339440762884),(374,1144046262251462881),(375,69826370789407),(376,846777896022474804),(379,117110202990646),(380,9002857882567748780084),(381,4685981958111746252841),(383,279253966913847318),(387,38387564173810036329750559),(406,508967238012215341),(407,12416639028),(408,139646299103328),(410,12416639016),(412,12214845494),(413,12415565864),(414,4685981958661636341798),(415,15436071014),(416,1013411080959991860),(420,16912466044),(423,139103322153012),(424,1026879545892315177),(433,38388006967747942472499229),(440,139102516404372),(441,10604232734),(443,1080987069898653840),(444,69826572197935),(445,307041168527758110209454997532),(447,12885934144),(448,7951016561188798939751661349486638),(449,995397782834741403),(450,139100906020916),(451,15033417824),(453,8412584592953274302560),(458,15503990824),(459,15301853284),(460,139100905775156),(461,16107159664),(464,8456503380),(465,10470015004),(468,14228111444),(476,15101280465),(477,8523309111),(478,69826907693087),(479,7084261362872969855031),(483,1013409980038512694),(485,15503851716),(496,38387748668270721989271593),(505,851216067862069280),(510,15099961385),(518,9798992004),(520,123707272380446),(525,69827377504287),(526,797172872333721656),(530,1008927826794635420),(542,127005875150900),(549,572019281995767863),(550,179225630400518),(553,38387970114798789575049263),(560,72846562344937014544482356),(561,37480722248666069948809260),(565,139103321989303),(581,9335137994716411568180),(582,101165808459828),(587,127557107761288),(600,572025879736918108),(604,132506655170767),(614,4685981960860659482665),(618,8892357587952733921380),(620,16175145000),(637,59380540940356),(656,8486213912474896089143),(658,12752183348),(663,15101182156),(665,1843404),(666,959370087072415796),(676,126458065109089),(698,73751264200020963558432829),(699,508942495712010257),(711,9335178535359395365025),(715,14295867549),(742,7342335626572550955046),(751,572025878662783005),(765,571987942693019695),(768,132506789388328),(769,15638241320),(775,876598),(780,12953518225),(783,623995532539964908580426186900),(790,4685981937217938202656),(798,105559827841088),(800,88517128732700),(802,1139543212245655728),(821,87971467526290),(826,117110606323764),(827,508967237945262128),(829,4169401045560502714385),(832,3837377684775725506565),(843,8523505726),(854,1745045),(866,4612194982366664163396),(874,16980549684),(876,16443547700),(877,16443416628),(892,1040432681274458244),(902,139100503121972),(904,1144037464480465054),(925,463926292258414633),(946,12349341736),(953,2878011867357325082628),(955,572022031244599355),(957,1153054010859290769),(960,1153060608666992819),(961,3350807),(963,10537304209),(968,1769972931565568044),(970,1783483730447679532),(973,12349530272),(986,4685936901221731721257),(989,12282355764),(993,7859159753295217606708),(1011,7822284264151601283133),(1015,571987942692872214),(1025,8560316187477793742984),(1026,1085494519158644788),(1028,9335083923479846879284),(1058,454893802491289620),(1061,127008962437172),(1062,463926291520200745),(1074,3800484173536549052457),(1077,5192925804921273141655915116216513),(1081,123705862897680),(1082,1026940575633997924),(1085,4685765759487082487825),(1088,9002875900266068213812),(1089,120960574963764),(1105,572019281996062758),(1106,38387453520367191903887401),(1107,15101165703),(1110,4611978783192244264977),(1134,139104395993245),(1141,132506655137927),(1142,123709890871453),(1150,139103053717710),(1151,15369773191),(1152,125359359688804),(1155,9002857885867223064628),(1192,2398346976349900759069),(1198,69827377938494),(1199,9002857885867558862900),(1200,69827377422367),(1211,8744711522236567945300),(1214,846777894210412596),(1220,91268995678343),(1221,14295793716),(1225,101165808377908),(1227,1892562),(1228,8523849838),(1233,2150098843603716459575852614696964),(1234,4686026973214279131174),(1236,414377900465750036),(1237,69827377872958),(1239,81919253839900),(1240,1139532216055480416),(1246,1143996227424780340),(1247,8523825214),(1251,9482765964655509372982),(1264,9372044968920882511924),(1284,12349341748),(1288,69826572509246),(1289,1022420481855488052),(1300,134698496589876),(1302,17047142519),(1305,10738630801),(1309,4685765759488022167590),(1313,1099010815733571789),(1317,4685765759487552258079),(1318,4685909879623967440927),(1320,10335969332),(1322,14295277620),(1323,4612235521360111607837),(1327,14765695028),(1335,69827377856604),(1338,8855464076159572877366),(1344,125906363392052),(1347,4538421519069932724292),(1351,76472859846120726573711412),(1353,101167352037428),(1366,4169256928723025199145),(1379,1144019871287582878),(1380,1622163),(1384,4686036008453026578461),(1385,572025877857533981),(1391,101166278246535),(1400,1144037465487196318),(1401,1892499),(1411,121504558719036),(1414,8523849790),(1425,8855473099851636269140),(1427,1013422629388877957),(1429,463901001410486280),(1435,9371810785588952809630),(1441,17047535735),(1445,12818833533),(1446,105565330546729),(1469,9297978754048064987190),(1470,9298194926832661831741),(1474,4685765761687112384543),(1482,1144014365272825887),(1483,4169256928722756567057),(1484,292766964819157021),(1487,1080989269122424916),(1491,16913301621),(1502,2056390),(1506,4169256927623245013024),(1507,860223266982658080),(1515,35667149065325183895003177),(1521,4538430500977198424102),(1525,109411876782108),(1526,486445941139210276),(1529,572025879736918076),(1539,38387232159441056772317225),(1541,4685765759487552249885),(1551,8523358267),(1562,1892565),(1573,4685765759487485222944),(1580,123705863176220),(1584,123705862881296),(1591,15503868039),(1598,1085495066833854599),(1601,76473782561666368001384636),(1604,31435871591491361634066468),(1620,4686022498755535159343),(1621,69827377897575),(1625,76473782561672966145056988),(1634,572019281995767839),(1637,1157557610485874752),(1644,4686004453566874837030),(1663,9335137992517052792977),(1665,4685765759487552249873),(1666,10671521937),(1673,2398355983548215984145),(1674,69827377504311),(1678,3578961115065449054239),(1679,9335137996365948010660),(1683,16980287693),(1684,139102516822173),(1685,16980287645),(1687,1745031),(1691,132506520756388),(1692,10738630791),(1695,572025879736934462),(1719,4611978786491785797661),(1761,1157564208629399648),(1775,1139543212379906212),(1778,139102919499972),(1807,1035953271506542656),(1809,1080989267780247616),(1818,14631420108),(1819,16980385985),(1824,16845365310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x103401e8035005d 0x445798455001e 0x342f785dd003e 0x23ac01f40118002) (w 0x13942b782c710d6 0x9200cc17b0eb2 0x640088017049a 0x17742f885e904e2)) (q (w 0xc00f8001001a 0x38d46828088801b 0x462cb82b701ba 0xc9c49c8865125d) (w 0x34bc07083710002 0x205a00bc189001a 0x5c2ef881910ca 0x419381890022))) (q (q (w 0x4600685810006 0x7c000813702ed 0x21940164017801a 0x5c2a48001064e) (w 0x349c71a40198022 0x160428e88bd1bca 0x51c4654025801a 0x230c426842f004a)) (q (w 0xc1f480191182 0x5c1a8800d0276 0x246200cc001064e 0x6445f891b10ca) (w 0x5e0008327002e 0x10c48d80110a91 0xafa008c00304e2 0x13dc17b88fd0da6)))) (q (q (q (w 0xa5400685810002 0x230c45f8cab1196 0xc00b82710022 0xe5c0c482228023) (w 0x249449d833910ca 0x7c00083270022 0x442289008023 0x59c07e80bd186a)) (q (w 0xa0424b85f50006 0x5dc22a8af3132e 0x4461a801b001a 0x152000c00d0ae6) (w 0x2c00083330c32 0xc00681670b02 0xe031840c8003 0x1032005c3b107c1))) (q (q (w 0x36637845b1592 0x4600083850441 0xce44418b7b160d 0x5e000870101f6) (w 0x6600080e3015d 0x13dc01885810461 0x419d401b8002 0x2b7c2be817e804b)) (q (w 0x86c0498e3518fa 0x51403d8d3700b2 0x85c30081ad05b6 0x24a015c5870002) (w 0xaa016c40d00e2 0xdda015c02507d2 0x1642398497013a 0x180c03d8a09043e))))) (q (q (q (q (w 0x161c00081ad028a 0x1032015c02b004a 0x2bcc0da8177001e 0x17fc36c859b1486) (w 0x17a4644400f8002 0x245c005890c805f 0x62401ac51d0063 0x19aa007c587001e)) (q (w 0x3c14a403d81a6 0x1eca007ca2d0312 0x12c22680f10f06 0xbfc32985c30596) (w 0x7244528c071476 0x2d34007403f8762 0x62400483e90056 0x240b18034801f))) (q (q (w 0x57c01e40358312 0xd201ec00101b6 0x24516802b169a 0xa541f4800f0312) (w 0x16c10e400f8312 0x1cc4180402b8312 0xaa01ac69f0172 0x99a007c001001e)) (q (w 0xb45098067053e 0xaac3008ddf1a3e 0xae00081ad0db2 0x42a020c0010919) (w 0x234c1d4848b1a2a 0x10e000818900b6 0x19c3f3841d043d 0xac155802d0216)))) (q (q (q (w 0x1b640d686010676 0xea41d8831f0b7e 0x2424021805b11a6 0x10e0008189001e) (w 0x191c68a80330215 0xea418f8043114a 0x16c469800f1212 0xca021c0010312)) (q (w 0x1d4c00882390cbe 0x2c3400088050216 0xea402183b1121a 0x244c484805b11a6) (w 0x10e000800f0312 0xae000833b0055 0xbc2024c00105f1 0x4067404b8002))) (q (q (w 0x14600080de809f 0x1b52029c00105a1 0x436d40558002 0x16600086d880af) (w 0xe1202fc0010599 0x40d940618002 0x1ae000839880c7 0x257a036c001135d)) (q (w 0x44be40718002 0x1d6000898a80e7 0x34a03cc00104cd 0x451440878002) (w 0x22e000826c8113 0x241a047c00106f5 0x452840938002 0x25e0008a54812b)))))) (q (q (q (q (q (w 0x264a04cc00114bd 0x4540409d8002 0x16e000805a813f 0x2782050c0010e19) (w 0x44de40a38002 0x2ae00082728153 0x2202056c0010a69 0x440440af8002)) (q (w 0x2e6000884a816b 0x2a3a05dc00108c1 0x454940bd8002 0x306000810a817f) (w 0x672061c001022d 0x421e40c58002 0x32600087c2818f 0x35a066c0011411))) (q (q (w 0x41a740cf8002 0x34e000818281a3 0x36a06ac001065d 0x41a040d78002) (w 0x36e00081ac81b3 0x82053c001014d 0x40d240218002 0x37e00087ba81bb)) (q (w 0x85a070c0010555 0x433a40e38002 0x236000808c81d7 0x94a04dc0010135) (w 0x40ed40f18002 0x3de000823281eb 0x3ea07cc001031d 0x407240fb8002)))) (q (q (q (w 0xa6000802881cb 0x149207fc00103f5 0x23fc01640018002 0x16401280e10c06) (w 0xec4092402d81b6 0xb44904107863e 0x3042df800f0056 0x13c05a82388213)) (q (w 0x4405ac27900a6 0x42e322803304fe 0x42402d8b4d0f69 0xcc05a827e821f) (w 0x332c08540338c8a 0x3c02d810f11aa 0x1ed446f40b58182 0x2d44908e3707fa))) (q (q (w 0x2d6060800f0212 0x4407b80331249 0x2d4060800f1b86 0x52019c0b50736) (w 0x16fc016c00f005a 0x4260078014816b 0x1e1c1b981430ffd 0x28ca087c04f010e)) (q (w 0x22b45cc87ff10e6 0x1ed4087882306de 0xefa088c3fd009e 0x44e02d837f010e) (w 0x1a1c23986470b99 0xbc0fc828700ba 0x186c1ab80490326 0x20342a08a6f0e1e))))) (q (q (q (q (w 0x4441bf86ed0226 0x72436386e90bd2 0x14c27283fd00b6 0x15c42ff827f009e) (w 0x9d4001402f80b2 0x422001c0d701fa 0x10c01980b5005e 0x243da894a805f)) (q (w 0xff402d88df0312 0x3c0178921016a 0x3043a9810a805f 0x94070827e8067) (w 0x1fda029c05901b6 0x21c3c3883b0166 0x2df45684087809e 0x92413f80871032))) (q (q (w 0xec418f86c70e02 0x294041852e810f 0x14a041c4eb02de 0xbc0848033010e) (w 0x1fc00140438086 0x1ffc6308083054a 0xebc6b781430746 0x12e42b983730252)) (q (w 0x10c19f859b0be6 0xbc019831f00a6 0xe08481890012 0x191c05d86310a5d) (w 0x15cc41783c31356 0xc1bf88d90972 0x42402d802f0066 0x35c0f1852e8007)))) (q (q (q (w 0x2cc3fd80338ade 0x156c0358573107e 0x320a021c05b11be 0x15b44df8e350dd6) (w 0xb22029c25d00b2 0x24176407f85d6 0xbc0848003126e 0xd439b40038312)) (q (w 0x38dc417402f8392 0x2dec56940359082 0xac07180c11016 0xc4648189117a) (w 0x20b443d87e88057 0x9fc02785730f0e 0x22fc464802b07fa 0x42a015c003001e))) (q (q (w 0xc45f88c9138e 0x2dec5684083801e 0xac40580830182 0xc0c488bd0d82) (w 0x2332015c00301f6 0x624001802b0012 0xae176802c8007 0x1cbc016c0030cde)) (q (w 0x302c04040838212 0x2362043c2930f6a 0x3c1e18087005e 0xc2f883fd0dce) (w 0x4240608e370106 0xff43da81be810f 0x20e04381090106 0x20c052c5730069))))))) (q (q (q (q (q (q (w 0x32a2041c109010e 0xec437381c3134a 0x268c5f18452810f 0xb2403f80ed0f2a) (w 0x20a05ac3c30dce 0x19bc084872f05da 0x2ee68a80838006 0xf0c69f805b11b1)) (q (w 0x20e04180030176 0x38e2cf805b0c79 0x2ec041805b01d1 0x42439782ed0212) (w 0xaa041c0030cde 0xc33781890012 0xae041800f070e 0x19aa05dc3571731))) (q (q (w 0x42606b816f021e 0x43407e804f0819 0xe8c065884302d2 0xcfc595805d0212) (w 0x19bc00482ed11fe 0xfa41fe81890106 0xae01580030526 0x5202ec56f11d9)) (q (w 0x16c1bf800f0056 0x5a4066402b8106 0x22fc004802c8107 0xb60c4802b001e) (w 0x2ab41228261011d 0xa4c1db8c0b1a7e 0x1ddc20886490be2 0xce417688c30c92)))) (q (q (q (w 0xc3378009145a 0xff407d88c50312 0x3c01588bf005a 0xd5c02e80328007) (w 0x340c40587e9155a 0xa4c45f83fd1816 0x3e07d88cd076e 0x16404f80e10819)) (q (w 0x3d4001833501b6 0x1094388402b8006 0x1c403181d7000e 0x37c206828b00f2) (w 0x27c06a80a101e2 0xc1f4805f00b2 0x22a003c0f70312 0x3c406f828b177a))) (q (q (w 0x17c02c809f01aa 0x463a980110006 0x167c4bb83e9000e 0x1e0c489151226) (w 0x19dc266832d08c5 0x167c5e28c4b0eee 0x2d0c2f382930042 0x62400480030172)) (q (w 0xea4324802b0652 0x2e40c4890d000e 0x15d45e340078006 0x17c02c80d50002) (w 0xac00383290042 0x302003c2a90006 0x14a016c3e90022 0x37c1d280790ade))))) (q (q (q (q (w 0xb44a480030002 0x441a4402d800e 0xb400383e90736 0xfd41d28000800f) (w 0xa4c00180210652 0x2003c0070056 0xce001802d9696 0x35c1f8836f0745)) (q (w 0x35400080af074a 0xca401083e900b2 0x1c01580030066 0x2352015c0e3000f) (w 0xac003805b0a3a 0x4401988e08057 0xac003805b11be 0x23641d28a108023))) (q (q (w 0x1c05c805b0002 0xdfa001c0110006 0xe001800700b6 0x7a40ef82270121) (w 0x34e4034898902fe 0xd2c0dd80ce800f 0x26404a83830456 0x12fc00340118006)) (q (w 0x25c2688011081a 0x23f4003c0ff0d5a 0x23f2008c0990a96 0x46008809905b6) (w 0xae3978b951619 0xae0158d151059 0x20bc70f83c3005d 0xac00186df01f6)))) (q (q (q (w 0xac29088c28057 0x26427b80448057 0x1c04b800c805f 0x23f42a5802509ee) (w 0x264017861f0132 0x1e27b80570d5a 0x8c2017c12f0209 0xaa019c09905b6)) (q (w 0x15c30f402b969a 0x11604c86ad09ee 0x3406480c5005d 0x8c4019802b18de) (w 0x11404c86ad09ee 0xa940bf402b8182 0x1c8408284b50d12 0xa406480c500c2))) (q (q (w 0x44637800d0cba 0x2640158d2911fa 0x1e00384f70d5a 0xd5c3c080250159) (w 0x2e1430d80c10016 0x30d449b84fb161a 0xc7c03a8155085e 0x237c3b0883f0762)) (q (w 0x1b7c003892d1192 0x2572003c0030e5e 0x8c00640118762 0x2474005807f1236) (w 0x1e5416d831f0762 0x32c1b5835b0bf6 0x34ac4d8881512a2 0x13dc04c80110182)))))) (q (q (q (q (q (w 0x248441b891d063e 0x1400388bf11aa 0x17e40cc40078dbe 0xc7c0a180310fe2) (w 0x292c0138cd8801b 0x1ec26c83b1063e 0x20d40aa800d004a 0x234c4848913117a)) (q (w 0x1e36f872f000e 0x13dc4cb801b1031 0x4607f8176801b 0x11542fc8077092d) (w 0xfc486803b02ee 0x244c485813b0bde 0x8e00188bd063e 0x404401845701a5))) (q (q (w 0xc012807b09b2 0x444898023004f 0x1ab40b840238dbe 0x8c00888d28053) (w 0x62003c015000e 0x24c0dd40238e5e 0x2c34013808900e2 0x35441a83b700be)) (q (w 0x406f8239068e 0x1cbc0008ac70006 0x332015c0231226 0xca405b87f102ca) (w 0x35400083a5004e 0x1c01580231226 0x644694027802a 0x1e3978007004e)))) (q (q (q (w 0x1cbc04c84f715e1 0x295c0be800c8033 0xabc0608ba70dda 0x5c060400d8006) (w 0x13dc006801b055e 0x74a006c0070032 0x33641bc828f01de 0x29343f783bd198a)) (q (w 0x5e18f83b1060e 0x1b4012815b0c59 0x1fc40b28d05019a 0x20d418f83b10cf6) (w 0x3448788bd002e 0x3600a80070dbe 0x1cdc2c58671150d 0x20bc07382ef0786))) (q (q (w 0x34ac008800311ae 0x14b446b86c50182 0xc03a842f0132 0x388c46a88b70dbe) (w 0xc46b86bf0cde 0x36003800d11a6 0xa4c04240118046 0x2e7c19e83f5121a)) (q (w 0x41d280210cde 0x17c06a830f0382 0x2c8c0c240158006 0x541948085121a) (w 0x19bc06a830f0382 0x234c001890b00be 0x1e00680070022 0x13c02882cf1005))))) (q (q (q (q (w 0xc26c807b0202 0x1e1548006801b 0x40402780510819 0x4607a833500f6) (w 0x12c1a680dd0471 0x234206804f012a 0x1e02d8006802b 0x165400e814b00dd)) (q (w 0x13542b7825d10ea 0x235c18f87530ada 0x24b400180071c6e 0x229c20640178006) (w 0x28c03c8051003a 0x1cbc06a80f101be 0x97200cc00700aa 0x1d4c06f80ab0ade))) (q (q (w 0xe2c00c401b800e 0x5c46080070b0e 0x5e001892d125e 0x3601280130019) (w 0xc07c8d15002d 0x8e0b780408033 0x64460802d002d 0x4c00340178006)) (q (w 0x15b400e829a8033 0x1f7412e8cfe804f 0xfc40a581510ade 0x26c013835712a2) (w 0x39042c781028057 0x234053840d00ce 0xac40f8b9906ae 0x26c01283b100aa)))) (q (q (q (w 0x34003402f800e 0x940b487648063 0xbc018883e8067 0xbe06080070066) (w 0x1dec00e80bb0fb9 0x2cc2b7825d1c6a 0x7646e87530ada 0x7600e8037037d)) (q (w 0x1b7c340869b0e6d 0x1fc3ca40318bde 0x302c1b5835b0512 0x13436f83b11732) (w 0x10c40f89130062 0xec4003800b003a 0xbc19886df002e 0x30400c80b10e5e))) (q (q (w 0x9a005c0070b0e 0xedc0a683f106ae 0x1c46e801b1016 0x5e003801b0822) (w 0x163c00ccadf0819 0x2fc5de807900a2 0x37c05180f10186 0x5c46480d5003b)) (q (w 0x1541f480070e5e 0x3454005c0c10016 0x9e2b98006802f 0x5c016841b105a) (w 0x1bac659400b8016 0x97471a87370c6a 0xf1c41783c30ade 0x15400d85730ada)))))))) (q (q (q (q (q (q (w 0x1c02d86df0182 0x16c46f8961002f 0x16c00380e90016 0xb445b401b8016) (w 0x16c46f80170036 0xc54011400b8016 0x1c1fe800c802f 0x37c59b8014801b)) (q (w 0x5602d80f50002 0x2322006c00d0015 0xcc00a88df063e 0xff418a872f00b6) (w 0x2e00680070016 0x236a006c05b1019 0x9440dd401b80b6 0x9640d580e50092))) (q (q (w 0x9406b816f017a 0x1ac02a800b0cde 0xc06080070ab6 0x161c397800e805f) (w 0x1a007c00b000e 0x23a011c02f0046 0x2ab42178247183e 0x139c1ca846f010e)) (q (w 0x1f740408beb00ee 0x17ac35f85770896 0x8c40b880b1036 0xedc00580070b0e) (w 0x18845f640238006 0x32c007402f832e 0x2c012800f8526 0x112c005403b8046)))) (q (q (q (w 0x5e45cb87f6807f 0x2c00380cd072a 0x5e43f44041876e 0x10401f80cd172e) (w 0x5341db800b000e 0x2c011803b001e 0x964720820a801f 0x2004320806b01ae)) (q (w 0x2c3378587027e 0xc1d8800700aa 0x10bc34b89a88047 0xee408381230796) (w 0x1c1ca856d0526 0x20ec011800b0762 0x20b406888350896 0x3c060800b000e))) (q (q (w 0x8e68a800f804e 0x193c1ae836d0419 0x17ac4cc80650ca2 0x183c4608a750302) (w 0xc005866f000e 0x3e00780b10046 0x15b4063803903d5 0x28c07980bf0a66)) (q (w 0x1cbc3cd80df0022 0x3c06a8055000e 0x1c397801c8047 0x30200ec0d500aa) (w 0x3e0078023005a 0x2341678bbd0b1d 0x1541fe8315014e 0x5e43f4829707e6))))) (q (q (q (q (w 0xedc0058315019a 0xff4019831f105a 0x202c416814d000e 0x3c1fe8033063e) (w 0x3c00b80070182 0x2dec5f94023800e 0xc380800b1182 0x3c00b8023063e)) (q (w 0xcc00a4023800e 0xff418a872f0046 0x2a007c00f000e 0x236200ac3c31422) (w 0xcc4178015072a 0x8e06080071c6e 0x3ec00ec46b0039 0x8e00380c10046))) (q (q (w 0xc4978e3711ad 0x8e0078022804f 0x3ea016c8a30015 0x9c005802305f6) (w 0x2d201cc007001e 0xf2c217802f0776 0x17b42c3856d0772 0xf0c01880070016)) (q (w 0x1c068827b004e 0x30471b88d9014a 0x8c1988007000a 0x1cbc0038587001e) (w 0x8e00780fb0072 0x76003801d0181 0x1be40398b270535 0x1c2b684551592)))) (q (q (q (w 0x7600e8022805f 0x8e001800f01f1 0x1d742b68c59034d 0x2c33780070e5e) (w 0x3c00e870100b6 0x14007801b06c6 0x7401184b10a5a 0x35401740058016)) (q (w 0xd5c324805b11b2 0x8c30e80651332 0x14005801d001e 0xcc00a8034800b) (w 0x3c00283fd116e 0xb40e080bf000e 0x1c0138005062a 0xff41ca4015801e))) (q (q (w 0x5446c8007000a 0x3200ac05b001e 0x1c002801706c6 0x236c46788d7002a) (w 0x16c001800b001e 0x1e0128028800b 0x3041cd802b0551 0xea419c83af063e)) (q (w 0xaa2005c005000e 0x15dc3ff80cd02f2 0xce400480250016 0x2e00280070752) (w 0x2c42180330551 0x1400383a90012 0x3600283808017 0x1e002800704ad)))))) (q (q (q (q (w 0xdbc5cc808306e5 0x14012809b0746 0x2c19c8007070e 0x1e440064007800a) (w 0x1e00880068017 0x1c006c05b11c5 0x11a003c01f000a 0xea2007c01f000a)) (q (w 0xe9c0054011800a 0x4c007400b875a 0x14006400f8022 0x3040dc87fe801b) (w 0xf41578d051046 0x3c18e80a9000a 0x347400380051086 0x1c18e800f0526))) (q (q (w 0x7c0028925119a 0xfdc1ab80ea8023 0xca4010800f0526 0x141d48011000e) (w 0x3c2c383a0801f 0x7c006400f800a 0x3e280800d801e 0x1dca008c2a90019)) (q (w 0xbfc42180ed01de 0x1a04120800b0ae6 0x166439d81c917ae 0x251433780371276) (w 0x1449886cb120a 0x2e001800d000e 0x17469c807d0819 0xe8c1ab80d7021e)))) (q (q (w 0x32c55687ff18c2 0x15cc4218b950aee 0xce4005894b0526 0x24c42f78329145a) (w 0xe0018007000a 0x5e406c809d0031 0x2fc1d28d130ffe 0xc01080d50002)) (q (w 0x1400888e30652 0x16c0078009000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3940,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z1640,Z2686⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,(R u85 Z1169 85),(R u101 Z1892 101),Z2903⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4099,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R Z1363 u155 155),Z2117,Z3158⟩,⟨Z830,Z1530,(R u111 (R u107 Z2426 107) 111),Z3428⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1045 21),(R u37 (R u1 Z1672 1) 37),Z2766⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,Z1216,(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,(R u60 Z1403 60),(R u37 Z2281 37),Z3204⟩,⟨Z903,Z1550,Z2548,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u100 Z1754 100),Z2802⟩,⟨⟨Z469,Z4057,Z469,Z469⟩,Z1235,(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R (R Z748 u47 47) u143 143),Z4158,(R (R Z748 u47 47) u143 143),(R (R Z748 u47 47) u143 143)⟩,Z1447,Z2348,(R u111 Z3247 111)⟩,⟨Z936,Z1571,Z2601,Z3690⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3999,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1131 21),(R u100 Z1845 100),Z2840⟩,⟨⟨(R u76 Z500 76),Z4077,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1310 u154 154),Z2052,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z805,Z1507,Z2374,(R Z3315 u124 124)⟩,⟨Z979,Z1598,(R u60 Z2649 60),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1024,Z1648,Z2700⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R u101 Z1898 101),Z2909⟩,⟨⟨(R Z643 u5 5),Z4115,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1372,Z2161,Z3178⟩,⟨(R u21 (R u1 Z849 1) 21),Z1537,(R u44 Z2446 44),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u101 (R u65 Z1698 65) 101),Z2776⟩,⟨⟨Z405,Z4042,Z405,Z405⟩,Z1221,Z1957,(R u121 Z2933 121)⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,(R u60 Z1412 60),(R u111 (R u101 Z2316 101) 111),Z3208⟩,⟨Z922,Z1556,(R Z2565 u178 178),Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z1765,Z2811⟩,⟨⟨(R Z480 u12 12),Z4061,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1248 57),Z2026,(R u57 Z2953 57)⟩,⟨⟨(R Z771 u75 75),Z4163,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u85 Z1478 85),Z2359,Z3293⟩,⟨Z945,Z1580,(R Z2616 u179 179),Z3810⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4003,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1141 21),(R u100 Z1854 100),Z2855⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,(R Z1314 u154 154),(R u100 Z2056 100),(R u57 Z3014 57)⟩,⟨(R u76 Z810 76),Z1513,Z2379,Z3321⟩,⟨Z984,Z1606,(R u60 Z2656 60),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1033,Z1653,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,Z1199,(R u37 Z1908 37),(R u57 Z2916 57)⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,(R (R Z1392 u75 75) u123 123),(R Z2166 u108 108),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1541,(R u111 Z2471 111),Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),Z1729,Z2791⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,Z1425,Z2333,Z3226⟩,⟨Z926,Z1560,Z2587,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u100 Z1797 100),Z2815⟩,⟨⟨(R u76 Z489 76),Z4066,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u121 Z1271 121),(R u100 Z2043 100),(R u121 Z2977 121)⟩,⟨Z785,(R u85 Z1490 85),Z2366,Z3300⟩,⟨Z957,Z1585,Z2630,Z3821⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4007,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1154 u151 151),(R (R u100 Z1868 100) u108 108),Z2862⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4089,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,Z1335,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨Z817,Z1517,(R u111 (R u107 Z2414 107) 111),Z3326⟩,⟨Z989,(R (R Z1629 u64 64) u160 160),(R u60 Z2665 60),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z1657,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1205,(R u101 Z1933 101),(R u57 Z2922 57)⟩,⟨⟨(R Z666 u69 69),Z4133,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1396,(R u111 (R u107 Z2207 107) 111),Z3199⟩,⟨Z897,Z1545,(R u57 Z2490 57),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1750 100),Z2795⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,(R u111 (R u101 Z1995 101) 111),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,(R u76 Z1432 76),Z2342,(R (R (R Z3235 u47 47) u64 64) u191 191)⟩,⟨Z931,Z1565,Z2591,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u100 Z1801 100),Z2830⟩,⟨⟨(R u76 Z496 76),Z4072,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1282,(R u100 Z2048 100),(R u121 Z2981 121)⟩,⟨Z792,Z1501,Z2370,Z3310⟩,⟨Z969,Z1591,(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4013,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1159 85),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u76 Z608 76),Z4093,(R u76 Z608 76),(R u76 Z608 76)⟩,Z1339,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R u76 Z821 76),Z1524,(R u111 Z2418 111),Z3352⟩,⟨(R Z1013 u148 148),Z1634,(R u100 Z2679 100),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,Z1642,(R u100 Z2689 100)⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,(R u85 Z1170 85),(R u101 Z1894 101),Z2906⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z4100,(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,(R Z1364 u155 155),Z2135,Z3166⟩,⟨(R u21 (R u1 Z836 1) 21),Z1532,(R u111 (R u107 Z2427 107) 111),Z3430⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u21 Z1046 21),(R u37 (R u1 Z1677 1) 37),Z2768⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,Z1217,(R u101 Z1939 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z683,Z4139,Z683,Z683⟩,Z1405,(R u111 (R u101 Z2304 101) 111),Z3205⟩,⟨Z906,Z1551,Z2560,Z3602⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,(R u21 Z1081 21),Z1755,Z2803⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,(R u57 Z1239 57),Z2011,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u111 Z759 111),Z4159,(R u111 Z759 111),(R u111 Z759 111)⟩,(R u21 Z1449 21),Z2349,(R u111 Z3257 111)⟩,⟨Z941,Z1572,Z2606,Z3703⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4000,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1132 21),(R u100 Z1847 100),Z2841⟩,⟨⟨(R u76 Z501 76),Z4078,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1311 u154 154),Z2053,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z806,Z1510,Z2375,(R Z3316 u124 124)⟩,⟨Z980,Z1600,Z2651,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3945,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1027,Z1650,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u101 Z1901 101),Z2910⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,(R Z1389 u123 123),Z2163,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1538,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 (R u65 Z1703 65) 101),Z2777⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1222,Z1958,(R u121 Z2934 121)⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1421,(R u111 (R u101 Z2317 101) 111),Z3209⟩,⟨Z923,Z1557,(R Z2566 u178 178),Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z1784,Z2812⟩,⟨⟨(R Z481 u12 12),Z4063,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1251 57),Z2031,(R u57 Z2954 57)⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,(R u85 Z1481 85),Z2361,Z3294⟩,⟨Z946,Z1582,(R Z2618 u179 179),Z3811⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1142 21),(R u100 Z1860 100),Z2856⟩,⟨⟨Z510,Z4086,Z510,Z510⟩,Z1316,Z2057,Z3105⟩,⟨(R u76 Z814 76),Z1514,Z2381,Z3322⟩,⟨Z985,Z1608,(R u60 Z2658 60),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1654,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4028,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1200,(R u37 Z1911 37),(R u57 Z2918 57)⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,(R (R Z1393 u75 75) u123 123),(R Z2167 u108 108),(R (R Z3184 u64 64) u190 190)⟩,⟨Z883,Z1542,Z2476,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z1732,Z2792⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1226,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z720,Z4148,Z720,Z720⟩,(R u76 Z1426 76),Z2335,(R (R (R Z3232 u47 47) u64 64) u191 191)⟩,⟨Z927,Z1561,Z2588,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u100 Z1798 100),Z2823⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,(R u121 Z1274 121),(R u100 Z2044 100),(R u121 Z2978 121)⟩,⟨Z786,(R u85 Z1493 85),Z2367,Z3304⟩,⟨Z959,Z1586,(R Z2641 u123 123),Z3823⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4008,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1156 85),(R (R u100 Z1869 100) u108 108),Z2875⟩,⟨⟨(R u76 Z602 76),Z4090,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1336,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨Z818,Z1518,(R u111 (R u107 Z2415 107) 111),Z3327⟩,⟨Z990,(R (R Z1630 u64 64) u160 160),Z2674,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z1658,Z2753⟩,⟨⟨Z388,Z4033,Z388,Z388⟩,Z1206,(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨(R Z668 u69 69),Z4134,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u60 Z1398 60),(R (R (R u107 (R Z2220 u75 75) 107) u108 108) u123 123),Z3200⟩,⟨Z898,Z1546,(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u100 Z1751 100),Z2796⟩,⟨⟨(R Z455 u75 75),Z4052,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1230,(R u101 Z1996 101),Z2946⟩,⟨⟨Z724,Z4153,Z724,Z724⟩,(R u76 Z1434 76),Z2344,(R (R (R Z3236 u47 47) u64 64) u191 191)⟩,⟨Z932,Z1566,Z2592,Z3666⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3992,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1128,(R u107 Z1808 107),Z2837⟩,⟨⟨(R u76 Z497 76),Z4073,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1288,(R u100 Z2049 100),(R u121 Z2982 121)⟩,⟨Z793,Z1503,Z2371,(R Z3311 u124 124)⟩,⟨Z970,Z1592,(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4014,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1166 85),(R u101 Z1889 101),Z2888⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4094,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,Z1340,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R u76 Z822 76),Z1525,(R u111 (R u107 Z2420 107) 111),Z3412⟩,⟨(R Z1014 u148 148),Z1635,Z2680,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3942,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,Z1643,(R u100 Z2692 100)⟩,⟨⟨Z291,Z4019,Z291,Z291⟩,(R u85 Z1171 85),(R u101 Z1895 101),Z2907⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4101,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R Z1365 u155 155),(R Z2142 u170 170),Z3167⟩,⟨(R u21 (R u1 Z842 1) 21),Z1533,(R u111 Z2432 111),Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R u1 Z1678 1) 37),Z2770⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,Z1218,(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨⟨Z687,Z4140,Z687,Z687⟩,(R u60 Z1407 60),(R u101 Z2311 101),Z3206⟩,⟨Z920,Z1553,(R Z2562 u178 178),Z3608⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u21 Z1083 21),Z1758,Z2804⟩,⟨⟨Z478,Z4059,Z478,Z478⟩,(R u57 Z1242 57),Z2019,(R u57 Z2951 57)⟩,⟨⟨(R u111 Z760 111),Z4160,(R u111 Z760 111),(R u111 Z760 111)⟩,(R Z1470 u157 157),Z2356,(R Z3259 u123 123)⟩,⟨Z943,Z1573,Z2607,Z3730⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4001,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),(R u100 Z1848 100),Z2850⟩,⟨⟨Z502,Z4081,Z502,Z502⟩,(R Z1312 u154 154),(R u100 Z2054 100),(R u57 Z3010 57)⟩,⟨(R u76 Z808 76),Z1511,Z2377,Z3317⟩,⟨Z982,Z1603,(R u60 Z2652 60),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,Z1651,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,Z1196,(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨Z647,Z4117,Z647,Z647⟩,(R (R Z1390 u75 75) u123 123),(R Z2164 u108 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1539,(R u111 Z2464 111),Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 (R u65 Z1704 65) 101),Z2778⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,Z1422,Z2329,Z3210⟩,⟨Z924,Z1558,(R Z2567 u178 178),Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R (R Z1787 u36 36) u43 43),Z2813⟩,⟨⟨(R u76 Z486 76),Z4064,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u121 Z1265 121),(R Z2033 u36 36),(R u57 Z2955 57)⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,(R u85 Z1487 85),Z2362,Z3298⟩,⟨Z954,Z1583,(R Z2619 u179 179),Z3817⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4005,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1143 21),(R (R u100 Z1865 100) u108 108),Z2858⟩,⟨⟨Z524,Z4087,Z524,Z524⟩,Z1326,Z2061,(R u57 Z3106 57)⟩,⟨(R u76 Z815 76),Z1515,(R u111 (R u107 Z2409 107) 111),Z3323⟩,⟨Z986,(R Z1627 u160 160),Z2660,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z1655,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z350 u69 69),Z4029,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1201,(R u37 Z1913 37),(R u57 Z2919 57)⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1394,Z2168,Z3192⟩,⟨Z894,Z1543,(R Z2487 u108 108),Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R Z1734 u36 36),Z2793⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R u111 (R u101 Z1986 101) 111),(R u121 Z2943 121)⟩,⟨⟨Z721,Z4149,Z721,Z721⟩,(R u76 Z1428 76),Z2339,(R (R Z3233 u64 64) u191 191)⟩,⟨Z929,Z1562,Z2589,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u107 (R u100 Z1799 100) 107),Z2824⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,(R u121 Z1277 121),Z2045,(R u121 Z2979 121)⟩,⟨Z787,Z1496,Z2368,Z3305⟩,⟨Z967,Z1587,(R Z2642 u123 123),Z3825⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4009,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1157 85),(R (R u100 Z1870 100) u108 108),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u76 Z603 76),Z4091,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1337,(R Z2086 u43 43),(R u57 Z3118 57)⟩,⟨Z819,Z1519,(R u111 Z2416 111),Z3328⟩,⟨Z993,(R (R Z1631 u64 64) u160 160),(R u100 Z2676 100),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,Z1659,Z2764⟩,⟨⟨Z399,Z4034,Z399,Z399⟩,Z1213,(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨(R Z669 u69 69),Z4135,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1399,(R u60 (R u44 Z2235 44) 60),Z3202⟩,⟨Z899,Z1547,Z2537,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u100 Z1752 100),Z2797⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,Z1231,(R u111 (R u101 Z1998 101) 111),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z725,Z4154,Z725,Z725⟩,(R u76 Z1437 76),Z2345,(R (R Z3237 u47 47) u191 191)⟩,⟨Z933,Z1569,Z2593,Z3668⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z1129,Z1810,Z2838⟩,⟨⟨(R u76 Z498 76),Z4074,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1305,(R u100 Z2050 100),(R Z2998 u124 124)⟩,⟨Z797,Z1504,Z2372,(R Z3312 u124 124)⟩,⟨Z971,Z1596,Z2647,Z3896⟩⟩,⟨⟨⟨Z284,Z4015,Z284,Z284⟩,(R u85 Z1167 85),(R u101 Z1890 101),Z2892⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4095,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,Z1341,(R u121 (R u107 Z2102 107) 121),(R u121 Z3144 121)⟩,⟨Z823,Z1527,(R u111 (R u107 Z2421 107) 111),Z3417⟩,⟨(R Z1015 u148 148),Z1636,(R u100 Z2683 100),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,Z1646,(R Z2695 u124 124)⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,Z1182,(R u101 Z1896 101),Z2908⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,(R Z1366 u155 155),Z2160,Z3175⟩,⟨(R u21 (R u1 Z847 1) 21),Z1536,Z2435,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3962,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u101 (R u65 Z1692 65) 101),Z2771⟩,⟨⟨Z404,Z4041,Z404,Z404⟩,Z1219,(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨Z701,Z4141,Z701,Z701⟩,(R u60 Z1409 60),(R u111 (R u101 Z2313 101) 111),Z3207⟩,⟨Z921,Z1554,(R Z2563 u178 178),Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z1763,Z2806⟩,⟨⟨Z479,Z4060,Z479,Z479⟩,(R u57 Z1245 57),Z2020,(R u57 Z2952 57)⟩,⟨⟨(R u111 Z770 111),Z4161,(R u111 Z770 111),(R u111 Z770 111)⟩,(R u85 Z1475 85),Z2358,Z3292⟩,⟨Z944,Z1574,(R Z2615 u179 179),Z3756⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4002,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R u100 Z1851 100),Z2853⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,(R Z1313 u154 154),(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨(R u76 Z809 76),Z1512,Z2378,Z3318⟩,⟨Z983,Z1605,Z2654,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,Z1652,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,Z1197,Z1905,(R u57 Z2915 57)⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,(R (R Z1391 u75 75) u123 123),(R Z2165 u108 108),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1540,(R u111 Z2465 111),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),Z1712,Z2790⟩,⟨⟨(R u1 Z415 1),Z4045,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1224,(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,(R u76 Z1423 76),Z2332,Z3211⟩,⟨Z925,Z1559,Z2586,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u107 (R u100 Z1796 100) 107),Z2814⟩,⟨⟨(R u76 Z488 76),Z4065,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 Z1268 121),(R u100 Z2042 100),(R u57 Z2956 57)⟩,⟨Z781,(R u85 Z1488 85),Z2365,Z3299⟩,⟨Z956,Z1584,Z2627,Z3820⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4006,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1144 21),(R (R u100 Z1866 100) u108 108),Z2859⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,Z1331,Z2064,(R u57 Z3111 57)⟩,⟨(R u76 Z816 76),Z1516,(R u111 (R u107 Z2413 107) 111),Z3325⟩,⟨Z988,(R (R Z1628 u64 64) u160 160),(R u60 Z2662 60),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1656,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4030,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1202,(R u101 Z1932 101),(R u57 Z2921 57)⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,Z1395,(R Z2169 u108 108),Z3193⟩,⟨Z896,Z1544,Z2488,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u100 Z1749 100),Z2794⟩,⟨⟨(R u65 Z449 65),Z4050,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z722,Z4150,Z722,Z722⟩,Z1431,Z2341,(R (R (R Z3234 u47 47) u64 64) u191 191)⟩,⟨Z930,Z1563,Z2590,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u107 (R u100 Z1800 100) 107),Z2829⟩,⟨⟨Z495,Z4071,Z495,Z495⟩,(R u121 Z1280 121),Z2046,(R u121 Z2980 121)⟩,⟨Z791,Z1500,Z2369,Z3306⟩,⟨Z968,Z1588,(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4010,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1158 85),(R u37 Z1878 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u76 Z605 76),Z4092,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1338,(R u121 (R u107 Z2093 107) 121),(R u121 Z3132 121)⟩,⟨(R u76 Z820 76),Z1520,(R u111 Z2417 111),Z3351⟩,⟨(R Z1011 u148 148),(R (R Z1632 u64 64) u160 160),Z2677,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u37 (R u1 Z1666 1) 37),Z2765⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,Z1215,(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R Z670 u69 69),Z4136,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u60 Z1401 60),(R u44 (R (R (R Z2245 u12 12) u36 36) u43 43) 44),Z3203⟩,⟨Z901,Z1548,Z2541,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u100 Z1753 100),Z2799⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,Z1232,(R u111 (R u101 Z1999 101) 111),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z730,Z4155,Z730,Z730⟩,(R Z1442 u124 124),Z2346,(R u111 Z3245 111)⟩,⟨Z934,Z1570,Z2594,Z3670⟩⟩,⟨⟨⟨Z147,Z3996,Z147,Z147⟩,(R u21 Z1130 21),(R u107 Z1811 107),Z2839⟩,⟨⟨(R u76 Z499 76),Z4075,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1309 u154 154),Z2051,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u76 Z804 76),Z1506,Z2373,(R Z3313 u124 124)⟩,⟨Z972,Z1597,Z2648,Z3897⟩⟩,⟨⟨⟨Z286,Z4016,Z286,Z286⟩,(R u85 Z1168 85),(R u101 Z1891 101),Z2901⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z4096,(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,(R Z1362 u155 155),(R u121 (R u107 Z2106 107) 121),Z3155⟩,⟨Z827,Z1529,(R u111 (R u107 Z2425 107) 111),Z3427⟩,⟨Z1018,Z1637,(R u100 Z2685 100),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
