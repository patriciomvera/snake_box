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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 53331750395921) (lf 3326211)) (node (lf 113809185431687) (lf 846777897163456660) (lf 123709890863261) (lf 123154966773776)) (node (lf 1286173) (lf 9298010295745849426076) (lf 62129454243881) (lf 16912449571)) (node (lf 55528894341157) (lf 1630279) (lf 9445818464107210014896) (lf 1925315))) (node (node (lf 1597587) (lf 7449600047) (lf 132506252353681) (lf 3195179)) (node (lf 1220629) (lf 35737953542185) (lf 69825364353055) (lf 125354795368476)) (node (lf 122606352326799) (lf 69823216607263) (lf 1958123) (lf 138549740404776)) (node (lf 56628540153895) (lf 114362498449544) (lf 958517) (lf 15033221216))) (node (node (lf 1105927) (lf 62126769446953) (lf 1794139) (lf 3342663)) (node (lf 14295474325) (lf 35738222026781) (lf 1153045214564942032) (lf 125354929586206)) (node (lf 10805829789) (lf 141300197744825) (lf 139104127590605) (lf 548918)) (node (lf 3837174995301750308872) (lf 1925339) (lf 563017031416119356) (lf 1032294))) (node (node (lf 9731907719) (lf 8855301943827497320616) (lf 68725987057741) (lf 3211631)) (node (lf 101165808386184) (lf 95509714816837451367415836) (lf 129757943210148) (lf 1335363)) (node (lf 15101075617) (lf 680003) (lf 1974385) (lf 12885737536)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 572024230268092478) (lf 10994736881380318609442)))) (node (node (node (lf 286727) (lf 11611185293) (lf 16174948559) (lf 3277077)) (node (lf 927837191354310790) (lf 103366241058964) (lf 139103053717661) (lf 9664708624)) (node (lf 121506572230805) (lf 35738356211759) (lf 7584161833) (lf 98967321215016)) (node (lf 99517145063557) (lf 13893165191) (lf 9445818463007429755056) (lf 16913031292))) (node (node (lf 2483101701) (lf 16040468655) (lf 12470404363979179180050) (lf 3326251)) (node (lf 46732801187861) (lf 106115288703145) (lf 15101321423) (lf 138548935098396)) (node (lf 999903581552459918) (lf 105565935583406) (lf 62129722662957) (lf 12080144436)) (node (lf 88858040197222780681601030) (lf 647245) (lf 7852564565) (lf 138553498501216))) (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 4501428942933745877018) (lf 3260747)) (node (lf 99516339626117) (lf 68723570860061) (lf 1153045214564843680) (lf 138549069316126)) (node (lf 12953329823) (lf 106115288670369) (lf 9298226494919463764140) (lf 15301640246)) (node (lf 97318121824393) (lf 6241787981) (lf 141304224653501) (lf 16913358972))) (node (node (lf 11342520453) (lf 3959857203) (lf 68725718491165) (lf 3187075)) (node (lf 87421711769747) (lf 139100906021045) (lf 61029942616103) (lf 15033172003)) (node (lf 303139) (lf 1613893) (lf 508967238281003088) (lf 138551351017536)) (node (lf 1925293) (lf 14027448519) (lf 141303419248833) (lf 1925293)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 15101206733) (lf 3326231)) (node (lf 7674638247921714299016) (lf 279253966913847318) (lf 9298167940976811278492) (lf 92369446043676)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 16175145129) (lf 13087604776)) (node (lf 125906229436549) (lf 13356277897) (lf 1007715) (lf 125358553464916))) (node (node (lf 10000343173) (lf 1450033) (lf 121510330671253) (lf 3277117)) (node (lf 10537312403) (lf 105565532881064) (lf 14966972575) (lf 92369580261406)) (node (lf 53328528793629) (lf 2398355985748246003744) (lf 68726792429613) (lf 125356405981236)) (node (lf 95668787273890) (lf 1695949) (lf 8389615707) (lf 15772450916))) (node (node (lf 11208351879) (lf 132504104607919) (lf 122060556427418) (lf 3277139)) (node (lf 30238650327059) (lf 35738221912093) (lf 59930162520101) (lf 12080021539)) (node (lf 123708011454623) (lf 7121298999747529801888) (lf 69826572574799) (lf 16107044918)) (node (lf 128105521225897) (lf 14027432133) (lf 140754468700348) (lf 16107159664))) (node (node (lf 1384585) (lf 1482805) (lf 123709890977949) (lf 9663963152)) (node (lf 120407194820755) (lf 106115557073053) (lf 495453140528414758) (lf 835619)) (node (lf 1351843) (lf 14295867589) (lf 132507192107241) (lf 15033172035)) (node (lf 1532067) (lf 16040714439) (lf 3162371) (lf 1532067)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 123709085556881) (lf 3309861)) (node (lf 1543675923) (lf 3825655861) (lf 69825498701915) (lf 10469531676)) (node (lf 52229017165851) (lf 69823216705567) (lf 909419) (lf 11275124776)) (node (lf 1368103) (lf 15638077637) (lf 549502932790951986) (lf 131955623329876))) (node (node (lf 11074117765) (lf 35737416605737) (lf 120960574849172) (lf 3293509)) (node (lf 117108525670547) (lf 12685107355) (lf 123710025212065) (lf 10603749406)) (node (lf 35736342732817) (lf 292768064398032928) (lf 139104396091621) (lf 131953475846196)) (node (lf 57727112241189) (lf 1695939) (lf 2072701) (lf 876646))) (node (node (lf 1122313) (lf 106114751733905) (lf 51133398294557) (lf 3342687)) (node (lf 10738630792) (lf 68723570810925) (lf 4280113054993776934948) (lf 12885426211)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 110620845065368920025317422) (lf 13087801408)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 69827176546398) (lf 8560081976655523119240))) (node (node (lf 112710479093893) (lf 4279896855820162596884) (lf 123709890928845) (lf 9664118800)) (node (lf 981871590655615122) (lf 139100905971885) (lf 62129454243941) (lf 1335403)) (node (lf 55528357437477) (lf 15369543813) (lf 141303419314385) (lf 835651)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 3252619) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 62128917192721) (lf 3350935)) (node (lf 113810124972175) (lf 103366442524836) (lf 139103322218653) (lf 9664512016)) (node (lf 51129505521685) (lf 1564735) (lf 7047274537) (lf 16912769148)) (node (lf 55528894275589) (lf 56630151012359) (lf 8892402629997261095088) (lf 16107044931))) (node (node (lf 873787397950718084) (lf 4058562945784431820814) (lf 8855446076609906966672) (lf 3244331)) (node (lf 29139004465171) (lf 4362543157) (lf 12913153249393756454942) (lf 10469818396)) (node (lf 999887088878043278) (lf 96111964126363120197550110) (lf 1941613) (lf 11275321384)) (node (lf 56627600613383) (lf 127556637982856) (lf 8389566565) (lf 15033262176))) (node (node (lf 1543577607) (lf 62125695639569) (lf 6376104027) (lf 3162443)) (node (lf 12147925125) (lf 68723839311931) (lf 1013431976714698912) (lf 10604036126)) (node (lf 106113677910173) (lf 106115691323553) (lf 139104127590573) (lf 1597494)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 563017031415988284) (lf 16107044971))) (node (node (lf 9731907719) (lf 8855234388183685070992) (lf 68725987057693) (lf 3285391)) (node (lf 32437673631771) (lf 106115557187765) (lf 1062977070777794724) (lf 1597603)) (node (lf 123708011454609) (lf 811075) (lf 62129856946257) (lf 12885778496)) (node (lf 1433773) (lf 6375989319) (lf 141304224686305) (lf 1433773)))) (node (node (node (lf 286739) (lf 15906218149) (lf 132506252353743) (lf 3211543)) (node (lf 1187857) (lf 279253966913945638) (lf 139103053652125) (lf 86871887822876)) (node (lf 121506572181645) (lf 35738356211743) (lf 16175145189) (lf 11274731560)) (node (lf 125906229469349) (lf 1630343) (lf 1007733) (lf 1032259))) (node (node (lf 2483200005) (lf 12819226791) (lf 1744981) (lf 3178801)) (node (lf 46732801122309) (lf 12953526453) (lf 15101321375) (lf 10470015004)) (node (lf 1318945) (lf 1581121) (lf 68727060930637) (lf 13087703092)) (node (lf 88859811084653856798556166) (lf 630851) (lf 7852564533) (lf 15033417824))) (node (node (lf 4765048839) (lf 91882494649641645491191824) (lf 14967087323) (lf 3293515)) (node (lf 117110136348821) (lf 35738221977645) (lf 1153045214430625952) (lf 10604232734)) (node (lf 15100813471) (lf 141300197695665) (lf 1957999) (lf 835638)) (node (lf 128104984289447) (lf 7315529805) (lf 139104127525053) (lf 1032299))) (node (node (lf 1122437) (lf 3557187603) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 120407194837147) (lf 106115557138605) (lf 61029808365639) (lf 15033720928)) (node (lf 319523) (lf 55531042086981) (lf 508967238281003056) (lf 12885934144)) (node (lf 1433763) (lf 14966989007) (lf 141304157569216) (lf 1433763)))) (node (node (node (lf 1204357) (lf 4228259887) (lf 16174948557) (lf 3244315)) (node (lf 7674638256168252850312) (lf 1515577) (lf 9298154428528259072156) (lf 98966515908636)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 131957033566376) (lf 116559507521576)) (node (lf 6641602578041397330052) (lf 15638077639) (lf 1007667) (lf 14227914836))) (node (node (lf 11074084997) (lf 35737416622121) (lf 14765695172) (lf 3211583)) (node (lf 12147925139) (lf 1531963) (lf 1008928926708908190) (lf 98966650126366)) (node (lf 35736342749201) (lf 292768064666533936) (lf 110016382146554406048989228) (lf 12080431156)) (node (lf 95668720124038) (lf 1679555) (lf 8389615675) (lf 131956697071716))) (node (node (lf 13355835527) (lf 106114751766697) (lf 1810525) (lf 3178845)) (node (lf 30238650327047) (lf 68723839311917) (lf 59930162274341) (lf 12080930868)) (node (lf 10805813393) (lf 9445602264933595545760) (lf 69826572574767) (lf 16912449590)) (node (lf 128104984289417) (lf 14832771277) (lf 139104060407996) (lf 16912466044))) (node (node (lf 86321394720901) (lf 2213861519564692815892) (lf 139103053766869) (lf 10939924496)) (node (lf 120409073901723) (lf 139101174472877) (lf 468430992672604198) (lf 1335398)) (node (lf 1368227) (lf 15369609413) (lf 132507057856721) (lf 15033983072)) (node (lf 1925307) (lf 13893165199) (lf 3187075) (lf 1925307)))) (node (node (node (lf 1335431) (lf 3154436111) (lf 16175079633) (lf 3211559)) (node (lf 5570207763) (lf 35737953558569) (lf 69825498701903) (lf 13087506460)) (node (lf 34636831121431) (lf 34638307647519) (lf 876643) (lf 11275165736)) (node (lf 30239724216359) (lf 14027366537) (lf 1024117) (lf 138552693194836))) (node (node (lf 11074183301) (lf 35737416605713) (lf 1827015) (lf 3211591)) (node (lf 117110136283283) (lf 12819325083) (lf 141302345490593) (lf 13087522846)) (node (lf 53328528777233) (lf 292766964886405152) (lf 132507057823949) (lf 138550545711156)) (node (lf 3837174995301750325284) (lf 1794255) (lf 68727732019293) (lf 1925222))) (node (node (lf 22541129293831) (lf 132504104607913) (lf 68725718605853) (lf 3178861)) (node (lf 12349341844) (lf 68723570810909) (lf 128108474179749) (lf 12886237248)) (node (lf 123708011454621) (lf 1597507) (lf 110621361578709332567638062) (lf 116561118134336)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 69827176546366) (lf 8560118005452542083208))) (node (node (lf 918828891648401540) (lf 4279914870218672078868) (lf 139103322218709) (lf 9664225296)) (node (lf 981886983952629915) (lf 139100905971869) (lf 7047274597) (lf 1925283)) (node (lf 29139809902597) (lf 125908377247941) (lf 141303419314353) (lf 1597542)) (node (lf 7315267629) (lf 1712209) (lf 3260675) (lf 7315267629))))) (node (node (node (node (lf 286725) (lf 15906250925) (lf 12396644407632502292496) (lf 3178761)) (node (lf 927837190414786694) (lf 103366442524820) (lf 139103053717709) (lf 15771762704)) (node (lf 88521223397525) (lf 35738356244535) (lf 7584161893) (lf 1032227)) (node (lf 88255274378863047984037892) (lf 1468216364241534982) (lf 9445818464107209818288) (lf 16107724912))) (node (node (lf 1089541) (lf 11879702695) (lf 6107603027) (lf 3260715)) (node (lf 46732801122323) (lf 3825639465) (lf 15101321435) (lf 15771861020)) (node (lf 999903581619609754) (lf 106115691405471) (lf 68727060930661) (lf 12080037940)) (node (lf 56628540203047) (lf 127557309087880) (lf 8389566549) (lf 15772418144))) (node (node (lf 4764803079) (lf 62126769446929) (lf 6241869907) (lf 3195211)) (node (lf 14295408773) (lf 33539064504349) (lf 1153045214564941984) (lf 15771877406)) (node (lf 123705863954589) (lf 106115557171377) (lf 8855504637150434525356) (lf 14227767350)) (node (lf 128104447402149) (lf 1679437) (lf 563017030879117372) (lf 16108052592))) (node (node (lf 11342520455) (lf 8855301943827497320592) (lf 68725718556749) (lf 3342703)) (node (lf 50029859676187) (lf 139101174472891) (lf 127558718357668) (lf 14227767331)) (node (lf 8265006124671624773776) (lf 1614019) (lf 62129856946225) (lf 15772155968)) (node (lf 1417379) (lf 7449731143) (lf 141304224686273) (lf 1417379)))) (node (node (node (lf 548883) (lf 15906349229) (lf 123709085573265) (lf 3277079)) (node (lf 88520417992841) (lf 279253966913945622) (lf 8265136760400524181660) (lf 10469269532)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 132506789388457) (lf 105564391079976)) (node (lf 125905424130181) (lf 13893165191) (lf 958563) (lf 1597566))) (node (node (lf 4630683653) (lf 16040452263) (lf 51132995510293) (lf 3211569)) (node (lf 10182836931262867980292) (lf 12416622761) (lf 123710025097375) (lf 10603487262)) (node (lf 18144022470673) (lf 35738356260913) (lf 68727060930605) (lf 116560312827956)) (node (lf 88859811120685952352403462) (lf 745549) (lf 7852433461) (lf 15301656676))) (node (node (lf 11208302727) (lf 106114751783081) (lf 14832853147) (lf 3342667)) (node (lf 117110136283269) (lf 35738221977629) (lf 6913040483) (lf 11274616867)) (node (lf 106113677910161) (lf 141300197695649) (lf 69826572574823) (lf 876598)) (node (lf 97318121808009) (lf 7315497029) (lf 140754468831452) (lf 1925246))) (node (node (lf 11342585993) (lf 3959873587) (lf 123709890978005) (lf 85771570872336)) (node (lf 120407060603027) (lf 106115557138589) (lf 61029808365607) (lf 15301640227)) (node (lf 417827) (lf 55531042021381) (lf 508967238012370992) (lf 14227767363)) (node (lf 1532079) (lf 16040730831) (lf 141304157438144) (lf 1532079)))) (node (node (node (lf 1335429) (lf 3288719375) (lf 14027432081) (lf 3178789)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 9298167940976408625308) (lf 10469425180)) (node (lf 1302559) (lf 34638576148511) (lf 1925227) (lf 123156577386536)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 811059) (lf 14227955796))) (node (node (lf 13221568645) (lf 35737416622097) (lf 14765695124) (lf 3178821)) (node (lf 14295408787) (lf 4228358203) (lf 1843297) (lf 10603642910)) (node (lf 53328528793617) (lf 292768064666533920) (lf 110016824881924623630434348) (lf 12080472116)) (node (lf 1384489) (lf 1794253) (lf 8523833435) (lf 138553766936676))) (node (node (lf 13356032135) (lf 132503030833321) (lf 68725987057755) (lf 3211615)) (node (lf 1252017190627065862) (lf 68723839311901) (lf 4280131071041755430980) (lf 442403)) (node (lf 12953329821) (lf 9445602264933595480224) (lf 69826438291535) (lf 1032246)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 1153060608667254972) (lf 6789194545579406164104))) (node (node (lf 112709673787525) (lf 4279914871868140961828) (lf 121510733455517) (lf 92368640737296)) (node (lf 120409073868947) (lf 139101174472861) (lf 495453140528185382) (lf 876579)) (node (lf 1351717) (lf 15369674949) (lf 141303419347153) (lf 15301640259)) (node (lf 1053944579064430754) (lf 16040845519) (lf 3195139) (lf 1053944579064430754)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 15101206673) (lf 3227943)) (node (lf 10403094675) (lf 4362543159) (lf 69825498701855) (lf 116558702215196)) (node (lf 52229017165847) (lf 69823216672815) (lf 1007723) (lf 15771959336)) (node (lf 56628003282983) (lf 15637979273) (lf 958565) (lf 14228111444))) (node (node (lf 13221666949) (lf 62126769446957) (lf 1818822) (lf 3227975)) (node (lf 10537312389) (lf 1548349) (lf 141302345474257) (lf 116558836432926)) (node (lf 53330676293661) (lf 106115691421873) (lf 132507057823917) (lf 12080627764)) (node (lf 3837174991453258285064) (lf 1925327) (lf 68727329366109) (lf 16107044966))) (node (node (lf 22541129293829) (lf 132503030800529) (lf 68725987057749) (lf 3309933)) (node (lf 12349243528) (lf 68723570745373) (lf 130307497435301) (lf 548899)) (node (lf 12953329809) (lf 565315) (lf 132507191861423) (lf 123158187999296)) (node (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 69827176415294) (lf 8560118009301034123400))) (node (node (lf 918828892453707908) (lf 4279914871868140847124) (lf 123709890928797) (lf 13087408144)) (node (lf 981886983818403986) (lf 7084401006900703232156) (lf 57731273498665) (lf 16107044899)) (node (lf 55528894308389) (lf 125908377182341) (lf 132506789224625) (lf 876611)) (node (lf 4094009381) (lf 62128917192783) (lf 3293443) (lf 4094009381))))) (node (node (node (node (lf 548869) (lf 12684992677) (lf 15101206735) (lf 3178773)) (node (lf 927837191354318991) (lf 101167217803412) (lf 121510330736797) (lf 138548129792016)) (node (lf 121506840682651) (lf 69823350956091) (lf 7047258153) (lf 1335422)) (node (lf 99517413531813) (lf 1695943) (lf 9445818464106941382832) (lf 16912449603))) (node (node (lf 1409359877) (lf 12819243183) (lf 5704933395) (lf 3309867)) (node (lf 29139004465157) (lf 4362543145) (lf 123710025195679) (lf 131951865233436)) (node (lf 999903581619609742) (lf 106115691307167) (lf 62129722662989) (lf 105565196386356)) (node (lf 56628540137479) (lf 127557309071496) (lf 8389566517) (lf 131956428636256))) (node (node (lf 2617434119) (lf 91880723694654925561987088) (lf 8255168603) (lf 3244363)) (node (lf 14295670933) (lf 68723570860085) (lf 9445746397716005126304) (lf 131951999451166)) (node (lf 10805829777) (lf 106115557105825) (lf 9298240007368015970476) (lf 15033172022)) (node (lf 101716705222823) (lf 5436448837) (lf 563013732344234044) (lf 16912449643))) (node (node (lf 1122439) (lf 3691421747) (lf 68725718556701) (lf 3252619)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 129757741613220) (lf 14228414548)) (node (lf 1335331) (lf 1630403) (lf 62129722499121) (lf 131954281152576)) (node (lf 1532077) (lf 7449862223) (lf 141304224555201) (lf 1532077)))) (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 132505178595473) (lf 3293463)) (node (lf 114910844690577) (lf 252231819058266134) (lf 9298167940976811344028) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 35738356146207) (lf 15638241449) (lf 11274838056)) (node (lf 125906229502117) (lf 14027382981) (lf 958515) (lf 123159530176596))) (node (node (lf 4630814725) (lf 12819226767) (lf 4280059003001081724948) (lf 3244337)) (node (lf 10182981046450943836164) (lf 12953526441) (lf 14967070879) (lf 10940039198)) (node (lf 35736342749213) (lf 35738356260897) (lf 68726792429645) (lf 123157382692916)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 8523849851) (lf 15301697636))) (node (node (lf 13355786375) (lf 132503030849705) (lf 14967070875) (lf 3211601)) (node (lf 7822230220957683957892) (lf 68723839311925) (lf 1876069) (lf 11275624488)) (node (lf 123705863954577) (lf 141300197630113) (lf 62129856897071) (lf 1925174)) (node (lf 128104447385737) (lf 7315628109) (lf 140754468831420) (lf 138554572243056))) (node (node (lf 1187977) (lf 3691405331) (lf 139103322218715) (lf 86871082516496)) (node (lf 120409073885339) (lf 139101174472885) (lf 495453140528414790) (lf 15302156388)) (node (lf 811043) (lf 11953868503918561476612) (lf 508966138500743216) (lf 14228676692)) (node (lf 1925295) (lf 14966972615) (lf 141303352131776) (lf 1925295)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 132506252353741) (lf 3227941)) (node (lf 1204243) (lf 31339772813353) (lf 1826911) (lf 105563585773596)) (node (lf 18144022454295) (lf 69823216705591) (lf 893035) (lf 125355600674856)) (node (lf 8412526040113556504708) (lf 15637995657) (lf 679987) (lf 15772319828))) (node (node (lf 10000375941) (lf 62126769446959) (lf 14295793812) (lf 3260741)) (node (lf 99516339626131) (lf 4501284810151336230938) (lf 436900847076114464) (lf 105563719991326)) (node (lf 53330676293663) (lf 292768064666468384) (lf 110016824868412175078228012) (lf 15772057652)) (node (lf 26940786663461) (lf 1925325) (lf 8523833403) (lf 15301853284))) (node (node (lf 891803995215036551) (lf 132504104607917) (lf 68725718605909) (lf 3318163)) (node (lf 101165808386184) (lf 33538661785629) (lf 4280131071041755430948) (lf 1335350)) (node (lf 15100813469) (lf 9445602264933327044768) (lf 69826438291503) (lf 12885450816)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 69827243663423) (lf 8560118009301034123428))) (node (node (lf 112710479126669) (lf 4279914871868140961812) (lf 139103053766813) (lf 98965710602256)) (node (lf 837756402579759250) (lf 103915996946589) (lf 1908841) (lf 1925155)) (node (lf 29140078370853) (lf 14295801989) (lf 132507057660081) (lf 15302418532)) (node (lf 3288703013) (lf 14966972559) (lf 3227907) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 4228243471) (lf 16174948497) (lf 3162411)) (node (lf 10335977619) (lf 3825655849) (lf 69825364451359) (lf 123155772080156)) (node (lf 3468267126628559306766) (lf 69823216672799) (lf 1941739) (lf 131952670539816)) (node (lf 30239321546759) (lf 127557309087940) (lf 958549) (lf 125359358771296))) (node (node (lf 13221798021) (lf 35737416572945) (lf 794709) (lf 3293511)) (node (lf 12147990677) (lf 35738222026805) (lf 123709890896033) (lf 123155906297886)) (node (lf 53330676293649) (lf 106115691389105) (lf 139104396091597) (lf 12885426230)) (node (lf 3837174995301750325256) (lf 1794243) (lf 563017031416119388) (lf 16912449638))) (node (node (lf 1188959098322862084) (lf 7084346957107568115856) (lf 53332555767837) (lf 3342701)) (node (lf 12349341832) (lf 95509714830349899919622172) (lf 129757943210180) (lf 1597475)) (node (lf 15100813457) (lf 581699) (lf 131407344681134) (lf 125357211287616)) (node (lf 8560118009301034107016) (lf 1695823) (lf 69826371108926) (lf 8560118009301034107016))) (node (node (lf 87420906365063) (lf 103916265447589) (lf 139103322218701) (lf 116557896908816)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 7584161895) (lf 16107462768)) (node (lf 55528088969221) (lf 8412670172895966150788) (lf 9445818464107210014928) (lf 1925187)) (node (lf 7315234853) (lf 62128917192781) (lf 3318163) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4bc3eac30b0669 0xa9c14e870a8faf 0x1d2c27f87508fb3 0x1f762d785dc8fb7) (w 0x1ac01147df863e 0xaac14247e180ce 0x12743ef47e385da 0xc740cd828a8fcb)) (q (w 0x1854311818503c2 0x17c42fb85f30bf2 0x15342ed47e7801e 0x1f404080908fd3) (w 0x27407b407d8786 0xae407f4081820a 0xa32048c10d0226 0xa32082c5dd0b26))) (q (q (w 0x16bc2e147eb84ce 0x12a41c3843c8fdb 0x3341bb84368fdf 0x1cec29c8730819b) (w 0x14e43c847f18e72 0x37a3f9c7990f36 0xaac38647f58296 0xc9c0fa47f7855a)) (q (w 0x52406f4325864a 0x1fee26684ee8ff3 0x19123fec0c70869 0x52435f47ff8cd6) (w 0xabc06f880182c2 0x201620d84c09007 0x1d72403c4ff0ad9 0x1ada401c7151006)))) (q (q (q (w 0x37c40181610296 0x20261c580569007 0x1c2a405c53909bd 0x9e2406c73f055e) (w 0x16bc2ec480f8532 0x204e1b884329023 0x7d240ac5af0bb5 0x5c40c3818b0f62)) (q (w 0x20661c5843c902f 0x1e7a40dc30d0bb9 0x167c217481d89f6 0x20860aa868a903f) (w 0x208e34980c70d39 0x7d2305c60b01a9 0x99c407482584a6 0x86c145480f8b42))) (q (q (w 0xdc421c421b843e 0x209e12d8358843f 0x9ca414c41b0995 0x1c22139c27d0b1e) (w 0x175213ec713018e 0x17fc307458f8a72 0x183e0cc828a8bff 0x1fdc39382af0e11)) (q (w 0x1cf4063879c8fef 0x20b62a688069057 0xebc31386570c95 0xe2c011482f83c2) (w 0x20ce17785d09063 0x18a60f086030c51 0x36241ac2fb0ba1 0x30439648378282))))) (q (q (q (q (w 0x10d2411c823017e 0x50435848398912 0xe8c1e883a49077 0x1846301861087a3) (w 0x175241ec20303e9 0x2106245883f8a7e 0x1c9a421c30d0671 0x20c2422c72f02c2)) (q (w 0x5843ad483186ce 0x96c0ef48478f1e 0x212e26684d89093 0x21360ab81550eb9) (w 0x1afa427c4bb0ba1 0x76a428c1570282 0x2062429c17102e6 0x55c06c4855894a))) (q (q (w 0x2166255843c90af 0x15fa42dc5b50bb9 0x11fc2e8485d8a72 0x189e31381e090bf) (w 0x20d2430c54d0bbd 0xf5c1e148358906 0x132426583ef0896 0x218e076845087df)) (q (w 0x1334432c54d09dd 0x21a605f80e090cf 0x1aec011486b82aa 0x96c0ee46bb8d5e) (w 0xbd41ac486d8a22 0xb6c2e1486f82aa 0x87a439c46310e3 0x1bc06c4875890e)))) (q (q (q (w 0x21e6095833a90ef 0x37a43dc13b096d 0xc34145487d80de 0x22061ba84e490ff) (w 0x1982441c2db04e9 0x1564442c3af0ffe 0x22261898338910f 0x199c2fb488b826e)) (q (w 0x151a446c00f0c46 0x223e26f84e50416 0x224617482f903e9 0x9d2449c2d50b85) (w 0x164426b489584ce 0x3ac23b8450912f 0xcde15e83369133 0xa5444dc2670515))) (q (q (w 0x48c15d8328913b 0x180c30042bb824e 0x180e0be81ba8c03 0x227244fc5af0b7d) (w 0xc7c2ee48a1861a 0x229615e83549147 0x229e3a485250ea1 0x15242c382050afd)) (q (w 0x15942e045498afe 0x17e42fb800e8b0f 0x17e62d285c28bef 0x782446c88d03c1) (w 0x165414546238c46 0x22ae2c884d49153 0x7d2323c647075d 0xb9c0fa48ad85c6)))))) (q (q (q (q (q (w 0x81c14242f785ee 0x22be2c985dc840f 0x17c62f985f1001d 0x10d22f9c267051d) (w 0x16fa458c0a108a6 0x22d62d188b38a4a 0x22de13b85930b85 0x24a1edc3db0865)) (q (w 0x3ac08748b980da 0x22f605482769177 0x227245fc5a705b6 0x114c2df48c18616) (w 0x14b416c85c09187 0xebc3ff8654918b 0x231e03880e08fff 0x22b2464c23f0675))) (q (q (w 0x97445c42eb85d6 0x22e625584c2915b 0x17e2465c12b0669 0x233616d85f988ce) (w 0x233e13c859509ad 0x178627785910bc1 0x1762102c2050b9d 0x106c28948d18a9a)) (q (w 0xbaa469c3a10746 0x13c2175c2ef0f92 0x119c2e148d5899a 0x23662d288d78b5e) (w 0x236e0f381950505 0x23762aa8557105d 0x235246fc04d01bd 0x164427748e18a9a)))) (q (q (q (w 0x11fc20884ca91c7 0xd6412b832491cb 0x12ac26448e786a6 0x102c25484c891d3) (w 0x129423884c491d7 0x23be16d88d691db 0x36a478c5250b81 0xd5a479c0df0062)) (q (w 0x166c3f648f5844a 0xa0247cc45311ef 0x36a47dc0310066 0xa4c06d48fd82c2) (w 0x240629c85ce91ff 0x20f2481c29f0e9d 0x31c21b483d844e 0x241e24b87dc920b))) (q (q (w 0x37a484c54d1021 0xf54265490b82c2 0x1806300800e921b 0x1f82487c4a50879) (w 0x242c3a188fd0166 0xaf418183528fc3 0xa4c14f87e09223 0x142428387b28fc3)) (q (w 0x1f4412186889227 0x81e1038286922b 0x37a48bc54d0ad5 0xb5446c44bb8976) (w 0xa9c14f873e9233 0x247616a87ec9237 0x1f8448d491f88ce 0xe601c81128fc3))))) (q (q (q (q (w 0x652490c4cd09e5 0x248e143843706ea 0x1f863f0829f0dad 0x1312492c47b0869) (w 0xb940fa4927892e 0x1f7439d492985e6 0x78c0f683009257 0x23be2d388ee8603)) (q (w 0x1c92496c035086d 0x1f84497c2a5053e 0x1d4c16a86948fc3 0x1efc16a86a29263) (w 0x24d617782849267 0x157a0d8c1730361 0xd941bf455f8a42 0x6ce0b981b286ff))) (q (q (w 0x151a2a2c51f0a89 0x5c40ca45478a3e 0x64e0b88192832b 0x20f20cbc171032d) (w 0x2fc3f1483d82e2 0x14de28b85368fc7 0x14ca29ac5170a69 0x5ac0d445338a2e)) (q (w 0x6b60b581ac8353 0x10a20d5c16b0355 0xd7c1c2442986c2 0x156e28c855a870b) (w 0x15621b7c35d06dd 0x5a40c245598a32 0x21ae155886a830b 0xfba102c2f90409)))) (q (q (q (w 0x7c446d43ef86ca 0x238627c88e091b7 0x1f246ec51911b9 0x5a43f3407d803a) (w 0x17f62fe800e8fcf 0x3a2fac5f5001d 0x187c0f0400f8bf6 0x187e31081e08bf7)) (q (w 0xeba0f0c62503c1 0x19141d746218c86 0x190e32483ae8c4b 0xeba322c64b075d) (w 0x194421443af8c9a 0x17ee33485fa8853 0x17d2310c6690c41 0x19ac30f45f58cd6))) (q (q (w 0x189633586248c3f 0x187230bc6670c2d 0x199c31e461d8cce 0x18de33186368c7b) (w 0x782007c663001d 0x198c32141e18cc6 0x18e632b86388c87 0x17f231fc6570c7d)) (q (w 0x195c32245fd8cae 0x19263c080228c8b 0x8a1dcc3b90045 0x1b7c011436586ca) (w 0xd6e1ad80228c97 0x8a1b3c3670045 0xefc01143b38766 0x19363888022877f))))))) (q (q (q (q (q (q (w 0x8a328c7770045 0x1d6401146578ede 0x199e3c480228cc7 0x8a334c78d0045) (w 0x1d0c011466b8f0a 0x1c463bd80228dbf 0x8a3a1c7730045 0x19f4011472b8e56)) (q (w 0x8e34d80228cfb 0xf0a010c0210785 0x5c1e1469b8dc6 0x7600e83c2802f) (w 0x19221e1c6fb0d35 0x59c32546498df6 0xd6e370835a8c97 0x1942326c6cf0c99))) (q (q (w 0x1b9c32b46518dde 0x198e36d86628caf 0x19a2333c7030ccd 0x1bfc33546698e0e) (w 0x1a6e36b86de8cd7 0x1d0a36bc6f30e21 0x1b4c39546df8dd6 0x19ce339867c8dc7)) (q (w 0x1f2011c68f0045 0x5f4467407d8022 0xb3416786a88cfb 0x9ac134888c8df7) (w 0x1c46139827702f6 0x106c2858375074d 0x81c01981948e57 0xde41d34033850e)))) (q (q (q (w 0xcea3a1c50b0836 0x168c4784759859a 0x151410685d08edf 0x1dce1338276841b) (w 0xc4c19a47778532 0x1d623c0c2a30ef7 0x31432647598546 0x14441d24785816a)) (q (w 0xb343c047898836 0xa7415187248f03 0x1ce42a687328f1b 0xc4c1858754919f) (w 0x24de122833891e3 0x1ef249cc29d0fad 0x1a4a49dc4fb0a0a 0x173249ec2cf05aa))) (q (q (w 0x16743da420d841a 0x102c260493f8b36 0x16742d087309283 0x10cc1ec820c9287) (w 0x5f42d58274928b 0x236c01d8282928f 0x81411381f511b7 0x252649a835906a6)) (q (w 0x136231ac63506dd 0x68c446494b82ea 0xbbc4a4494d833a 0x236e46d82849293) (w 0x13342a681a109e1 0x254624c885a929f 0x22624a9c1a111a9 0x3a404f4899895e))))) (q (q (q (q (w 0x14da05bc0b712ab 0x70232ec6450cba 0x784318495780b2 0x68427942e185c2) (w 0x177a4adc4cd12b3 0xe824aec31f093a 0x32c21a495f8712 0x258624288128197)) (q (w 0x5c00e80210cc5 0x25962c9828a92c7 0x1f3400b801d0cd1 0x25a618c85dc92cf) (w 0x5a40b784d70dd9 0x1e1c29284d492d7 0x25b61ae83630eea 0x145c28e85c10f8d))) (q (q (w 0x25c62d7876e92df 0x170a4b9c4b10879 0x25d616485b38b66 0x25de10982170bb5) (w 0xf2c310865b0a69 0x25da4bcc51703f6 0x2596109821112ca 0x92e12585fb0c55)) (q (w 0x135a29ac1fb0a69 0x1654279451b8a36 0x25ee109828a8c57 0x25f60b581690379) (w 0x13ca2d9c2c30b65 0x84446a40498092 0x133426b497f842e 0x12602380489303)))) (q (q (q (w 0x47a4c1c4cd09a9 0x17943a840e781ce 0x197a08fc7530e7e 0x14d628b85350c52) (w 0x261628e85190bb1 0x261e18385b70bb9 0x146a4c4c4cd0091 0x7e42e0451b8a2e)) (q (w 0xcd24c6c5311317 0x13442cc498f860e 0x22ac2e044d18b76 0x264601f83648b77) (w 0x2632073c21501cd 0x6f210ac531112e 0x74328498d8056 0x1f724c9c0170042))) (q (q (w 0x1c0c1754995893a 0x5c44c842eb85de 0x265e24b843c9323 0x265a4b1c76512c5) (w 0xc3c19c49998702 0x266e2db85da861f 0x267621b83d70921 0x15624cfc02106cd)) (q (w 0xb0c4c746658cca 0x8cc11c8626931f 0x268e18883389343 0x33405d82071245) (w 0x254c1f284f29247 0x26960d084cd09fa 0x224a4d3c3810879 0x1264322489388c6)))))) (q (q (q (q (q (w 0x126432346458936 0x844b346478936 0x12c44b149678f9a 0x13f44ad49a9895e) (w 0x95c12881f49357 0x26b60b8828284af 0x267a4d7c6470bb1 0x19aa4cfc3870716)) (q (w 0x26c63e28021003a 0x26ce1e8837f0745 0x18e031841f0749 0xe7a4dac3eb0749) (w 0xe7a01ac3a5006a 0xc2c19c49b786fe 0x26ee0d081ba9373 0xa224dec3fb096d))) (q (q (w 0x8d418749bf8862 0xc3e4bf8338846b 0x12c1c249c18612 0xc240d2828a9387) (w 0x271e0d3828e938b 0xe0e1c181a709e5 0x123a4e4c2cf0b81 0x652247c495076a)) (q (w 0x10fc389449586ea 0x273621f87149397 0xa124e7c30d0669 0x101c26449d1817e) (w 0x212256c4ad13a7 0x8be0928123045e 0x1c2a4eac3bb094e 0x19c32649d78532)))) (q (q (q (w 0x276606d80df0166 0x3824edc90104c5 0x277e03589dd8186 0xa4c4eb870913b2) (w 0x12e625c884e93c3 0x1c32427c5e30b99 0x27864f081610fb2 0x16ea4f1c5390b99)) (q (w 0xae407e45bb8b46 0x1c5c282871e93cb 0x1c4c4f089cc93cf 0xc4c24e886093c3) (w 0x27ae24b881893d3 0x248c326806701b9 0xa4c06386cf019a 0x275e4eb870913c2))) (q (q (w 0x65224ac3770929 0x13fc48b4207840e 0x27be22e88f693db 0x27c605880bd0c99) (w 0x15b24f9c3750865 0x106c2c449f587f6 0x133427c84d693ef 0x27ee20d84c893f3)) (q (w 0x27f60b5816d0515 0x1e1a413c2a9104d 0x13142f3878b0b5e 0x2806186878a93ff) (w 0x10d2501c5af0b31 0x1ae2502c433007a 0xd6a503c69901d6 0x161c2ed4a09813a))))) (q (q (q (q (w 0x282e13385988b0f 0x2822506c36306c2 0x283e21a8a09818a 0x1db2508c43f0eda) (w 0x11345084a13887e 0xd6c04e80da9423 0x1ca250ac2ab13be 0xd8c1b08a151416)) (q (w 0x27fc2f387870b36 0x28443b88161098a 0x27fe3a0844d089e 0xcd2505c2db0eed) (w 0xaf414e8a019402 0x285622685e30ba2 0xd742ce850509a9 0x30c1444a1786c6))) (q (q (w 0xd6c166818d0e52 0x3be07780f50d32 0x1ca404e818b0511 0x3d608082cd01ee) (w 0x1ce03980bd0225 0x1134076815906b6 0x286620e84c281ef 0x3dc34c80f5029e)) (q (w 0x19ec120870f01de 0xc3419a89370672 0xa74226844f0f16 0x28443b88a150f06) (w 0x53c35c40ef8f0e 0x1314122830b0cf6 0xaf42e4833b066a 0x1dd4226844f01de)))) (q (q (q (w 0x28543c18523142e 0xa743c38a110ee2 0x174c15e8a0081df 0x1e1c14e844d01de) (w 0x3d62268a0e81df 0x3de0998139140d 0x19ec226844f1431 0x1dc4077812b01ee)) (q (w 0x27fc3ab87411422 0x3de2928a1681df 0xd8c1b08a030f15 0x1a62500c2670b93) (w 0x17aa48fc157123e 0x247c26284c30836 0x113c07a876d0f16 0x166c2dc8757089a))) (q (q (w 0x1dc2077c9ff01de 0x1362077c0ef1422 0x1c3c3ba80f58a0e 0xa2415681750322) (w 0xd8c1ae835b050a 0xfac1ce854893ff 0x10f41fa80d90f06 0x1dd4010810701ee)) (q (w 0xdd41ad8491133e 0x1ca448280cd07ae 0x166c2d785ed141a 0x28243bf86e10b72) (w 0x7e429a41078f16 0xce44e084d510ce 0xd7c27d8987066a 0xeac1b1835d0dba)))))))) (q (q (q (q (q (q (q (w 0x1de42ce830d053a 0x1dd44cf843d092e 0x1a641ba8377027a 0x1e1c2448485086e) (w 0x28243bf86e1020e 0x10d43ab87710f16 0x1dc421f876d1412 0x242083c0ef0e82)) (q (w 0xd6c07c801700f2 0x52c07c40798efe 0x24dc3c1409182ae 0x130c2088016873b) (w 0x130a1d5c4ab0fde 0x1e22a4c4a9080e 0xd6c1d580f9017a 0x222203cc5490efe))) (q (q (w 0x8fc35c89c18266 0x130c387867b0956 0x10443c5807100de 0x1e404e802101b2) (w 0x1e614e877f0a92 0x12e426085e30739 0x8448f84110f0e 0xae418587ef0f16)) (q (w 0x24407d867b0d72 0x4ac0ab815f0296 0x283c3b6859f00f2 0x280a03cc29d0efe) (w 0xac21cec78b04ce 0x247e06c80db00e2 0x3bc3ab8079020d 0x5c1ad40798e82)))) (q (q (q (w 0x281e2058a038042 0x24724f2c9e513fd 0x11f43c386990b36 0x1e43c5845308f6) (w 0x9da4ffc757020e 0x28460548a0f859a 0x167c50ac29d04ce 0x286c4f287289437)) (q (w 0x1de24f2c59f0d32 0xb4c30385fb0aae 0x16cc2e185db015a 0x1e1c2d78a0d103e) (w 0xd844f281010906 0x34003877d0dba 0x1e2c186845306ba 0x247434c40078b3e))) (q (q (w 0x8423f84810f0e 0x167c229877f0fde 0x1e2c4ff876d000e 0x1d043ab810700f2) (w 0x1ac06c400781de 0x10da006c35b0122 0x286c39440ad86ea 0xd6c34c876d0186)) (q (w 0x1c04e81091412 0x1e3a0875700f2 0xd741b080a1103d 0x36006807988a6) (w 0x2a401084810d31 0xd843bf881f0fde 0x41e3b6845306ba 0x41c39482ab01b5))))) (q (q (q (q (w 0x1db40b08079001a 0x1e621f8770801b 0x36a006c76d001a 0xae407d81078292) (w 0x282415582850fc6 0x141c42587788efb 0x10dc1ba877502fa 0xd7406e80710e1e)) (q (w 0x3e23f1c7290b42 0x1f8a40fc1550292 0x1c006877d1412 0x5f407a47e381de) (w 0x3d62d0836306ba 0x279638785030ef1 0x27fe0068a090159 0x1ca44ff80f50ee9))) (q (q (w 0x1c3c077800d0efa 0x3600387e3055e 0x41a3f1c2f50ba9 0x1c406e49ff855e) (w 0x1c3c50ec2af141b 0x1ca41ba877501ea 0x3d650484390efa 0x1df63b6816100f1)) (q (w 0x28261b1835f12b1 0xabc38789e50ef2 0x3407a877d01b6 0x2796003874101de) (w 0x2f43b883ab01f1 0x279404e835b087e 0x1dfc07a876d0efa 0x1e006800701de)))) (q (q (q (w 0x174a006c417140d 0xd44db40ef8912 0xeae16d827681eb 0x21da3bec40d0991) (w 0x1b406b49b7828e 0xf5c21b49e5828e 0x267421a4a07886a 0x287e12e8094933b)) (q (w 0x32510c23f0671 0x16bc40d400d8efe 0x289624b878b1447 0xce21c6c38d0879) (w 0x1382513c30b026e 0x55c2624a298a72 0xfac20b801c9457 0x28b626284cb089e))) (q (q (w 0x99c2d3829504ed 0x28c6258801c945f 0x3e2519c0c11071 0x258421e844f1462) (w 0x372518c0190716 0x207a1a6c0d9069a 0x31c3fe80db089a 0x28cc518481f8556)) (q (w 0x1ca42cd839c9463 0x1db4518881f0f0e 0xd8c1b0877f087e 0x28943c3481f8032) (w 0x1dfc1c58a31087a 0x1c509881f0eae 0x113421a481f8e82 0x91409c83389463)))))) (q (q (q (q (q (w 0x28de1668776946b 0x3e251cc06701b1 0x1dd207cc44f0956 0x28b250bc541142e) (w 0x24342ea4a2d8bc6 0x174c2918a16921b 0x120c15c8a2d0f06 0x3e404880ff003a)) (q (w 0x1dfc22784ab0952 0x58426240918032 0x168451b40f98bce 0x1c048881881ff) (w 0x2062048c81f0ee2 0x289421e4a178956 0x1c04887870716 0x282c34c4a258e82))) (q (q (w 0x28406380c10e52 0x58406c859b1417 0xe743944a2d80ce 0x166c1b1836110d6) (w 0xaac067436180ce 0xd841cec0df01b2 0x640b08067145a 0x104426143618022)) (q (w 0x10441b983a0945b 0x28f62a688149477 0x1e1c51283610ead 0x1c40f87710122) (w 0x7400640078e82 0x2462f189e2801b 0xd6c033838b0749 0x1de4504870e86c3)))) (q (q (q (w 0x372512c511103f 0x2cc04f4a3f818e 0x76c12781b29483 0xe2c520899103be) (w 0xab403883a7074a 0x1c3a08a25103e 0x13ec3bc4a438836 0x72521c7751486)) (q (w 0x1d5a42ac7ef10aa 0x280a522c29d02c2 0x4e419d4a03803a 0x102c3bf800c948f) (w 0x1dfc501400d87a6 0x1a6423887ef1407 0x31c15680e09493 0x12a41c64a4b80e2))) (q (q (w 0x1d0e0358742949b 0x106c2858a4106c2 0xe821b0c0071486 0x28ec42a4a438822) (w 0x207a51dc0670716 0x28ea40fc4f70a1e 0x207c3a04a4f8efe 0xd6c0c884e4903f)) (q (w 0x207c52780071482 0x207e520835a8323 0x293c003819106f2 0x207e035881e8323) (w 0x1e0c49280f70f0d 0x12942284a4f8eea 0x6440638a4e94a3 0x12ec2e64a4f86c2))))) (q (q (q (q (w 0x19c4d98513055a 0xf641b0838b087a 0x293c01e837f07ae 0x2cc1ad44bb8322) (w 0x215225dc03d0976 0xd6c033838b1486 0x12ec3bf80c30166 0x1dd4282859d12da)) (q (w 0x6461b087830322 0xa7c4f08a45118d 0xc2c49b44bb8526 0x57c35c87570cf6) (w 0x19ee095814b02c2 0x1c06c8067103d 0x1e0c3a084bb0cf6 0x6460c88a4f06c2))) (q (q (w 0x280a1b0c05901b1 0xcca25dc4a50952 0x284056467b861a 0x1a6416d85a10eee) (w 0x1e1c07b877508fa 0x17243c3481f88f6 0x17262d0826708f6 0x58434c8a1b0ead)) (q (w 0x22fc34c485582ae 0x25b623f84810f0e 0x25b43c388bf1491 0x99c14c85c90eda) (w 0x1d5c2f384c893c3 0x1a645018a1b0952 0x25b44f0848308de 0x99c2e4876d10aa)))) (q (q (q (w 0x101c50145c98532 0x280a4b6c3d308de 0x22fc34c840708e2 0x25b64b6878707a6) (w 0x11b4006881f0f05 0x99c2e4896d0eda 0xb3449c400d8532 0x1a643ab86b90b93)) (q (w 0x1ca40ab81610296 0x1ca400684070986 0xaf42e946998952 0xf642d08777103f) (w 0x24944b6c4330142 0x280c3ef878713c3 0x12ac25286b90f16 0x1a64394800d092e))) (q (q (w 0x280a521c7410322 0x16845004a4588a2 0x1d040c88a018e52 0x291400689e09493) (w 0x1a645218a490f0e 0x644394800d000e 0x1c22846998e82 0x1d040c88729001a)) (q (w 0x280c42a854893c3 0x644394800d13c2 0x12ec34c876d0e82 0x1e0c2a687788977) (w 0x177c42a84cb0bc6 0x1ae43ef8787063e 0x10443c584970956 0x3434c876d0976))))))) (q (q (q (q (q (q (w 0x1ae63a081910e52 0x104435c88550985 0x3434c876d0976 0x363a081910e52) (w 0x15b20c8c30d0519 0xb3c13a44bb8482 0x1ae618181248d33 0x163a019c0710065)) (q (w 0xdd41cf485585f6 0x27861c384090a16 0xcd2512c4f71449 0x1c451f4a43827a) (w 0x1e0c4338778948b 0xd7c0568775144a 0xe82524c4f70e82 0x293e21e806707d6))) (q (q (w 0x31405a84310772 0x19c1dc4a53870e 0x10f41f583a5013e 0x29241bb8a55870e) (w 0x280c3c58a53086e 0x1c3708473090a 0x1d5c49e833a9493 0xabc156812b0462)) (q (w 0x11d406e80d903b2 0x6643878a0300e2 0x2484504817514aa 0x1de427d84d9144a) (w 0x1dd41bb80f70f06 0xd7c0568437140e 0x1c1b1835d0dc2 0x29243c3859b0e82)))) (q (q (q (w 0x166c505874081ef 0x3de07b8a490f0e 0xd6e032806906b5 0x372003c0071481) (w 0x1ca4063800706b6 0xa4c14f82990e1e 0x1dc4509874101ee 0x3403c4007801a)) (q (w 0x1e43fe876c80f3 0x1e1c3a08a01000e 0xd7427d84d480f3 0x148c2ce877906c6) (w 0xd6e09b833481ef 0x28421f84350ed9 0x343b882bd0eee 0x1c2e98741000e))) (q (q (w 0x1e62ce80f700f2 0x1e439487fd1425 0x1c00687710eea 0x10fc4f9876c80f3) (w 0x1e4003800d0ee2 0x3609f8936800f 0x1d6203cc41b074d 0xb3419a40f7827a)) (q (w 0x1d0605a80ac86bb 0x131a3abc06701bd 0x21923bac49707f6 0x163a1b1c36306be) (w 0x11ec219458f8bc6 0x2806063828690cb 0xcca501c3b50965 0x125c2614a098462))))) (q (q (q (q (w 0x1e0609787809417 0x372509c07101bd 0x55c06b40338066 0x6b630e81ac944b) (w 0xcd2524c0ed013d 0x8432b4a53859e 0x29563cb801d002e 0x295e05980c30cad)) (q (w 0x296605880bd0cad 0x209252dc18b0505 0x10c41bf4825849a 0x110c1d74a5d807a) (w 0xc744174a5f879e 0xfc0c94a61862e 0x13cc10e81a8807f 0x4dc3374a6389de))) (q (q (w 0x17942ea4a65827e 0x2ac3004a6785ea 0x11bc5284a69814a 0x101c208801c94a3) (w 0x1f1400b89b094d7 0xac3008a5e9363 0x9d42e182770b82 0x29be059893494db)) (q (w 0x204a439c5af10e5 0x7fc2e3481388f2 0x1a62538c2d904ea 0x29ce2d3816902da) (w 0xb5453ac12f0669 0x29e6097877a94ef 0x192a0e7c1cf01b9 0x160a53dc0b30186)))) (q (q (q (w 0x57c0494a7d8836 0x10fc3744a7f8842 0x29ec0638a3b0dca 0x1844ed88da9503) (w 0x89c1ce81f500ca 0x31c05f80c3040a 0xd64537835314f6 0xbbc2f38161126a)) (q (w 0x89e37b81670556 0x24d60b6816b10fd 0x5b40b5829d10fd 0x1b64537c70513b7) (w 0x1b52113c6d5044e 0x21fc3824935926a 0x2a0e23d87fc94f7 0x173a537ca6f0da9))) (q (q (w 0x28a2542c47f0a8a 0x843254a878316 0x1bc2325c017003a 0x2a2629c86fd09fe) (w 0xd641a982050649 0xbbc37b81670292 0x41618f810482cf 0xa4c1558a7b0db1)) (q (w 0x29ee36a816d02d6 0x2a1e27d8a870dd9 0x1b3421f8a450dc9 0x1ab2522c6d5053e) (w 0x276c18f86d902ce 0x27f43828a7b0daa 0x291437441678daa 0x59e0b38a7b044e)))))) (q (q (q (q (q (w 0x138240fc523103d 0x1fa24edc18b0a1e 0x2a244ed4a45861a 0x142428286cd0dda) (w 0x276e0b385e50dfa 0x59c2f78a870de1 0x59e11389db09ee 0x276e36685030de1)) (q (w 0x167426c416782ce 0x24141b483750dda 0x5bc0b4843f0dca 0x59e0b382270dd2) (w 0x2792113c49711a1 0x16406f49e5855a 0xaa41718a5a94f7 0x10fc47e86e8950f))) (q (q (w 0x29bc36c80ad0dca 0x1b6415586f71502 0x10942cc48fd94de 0xe1431d86250b62) (w 0x240b689050dca 0x25ac29786f50dba 0x166c0b484d906d2 0x13c41f281670e02)) (q (w 0x1bb427d816f09e6 0x260b586f111fa 0x30413d82db0d19 0x169c0b4816d0142) (w 0xdba0b3c0090da2 0x1426c84d70a5e 0x1b442d3816f02d2 0xabc463416f8012)))) (q (q (q (w 0x5bc28386cd04f7 0x9e405786090c6e 0x1b64346815511fe 0x140b682cf05b6) (w 0x1b442d381690016 0x1637281670012 0x29ca005c36112f9 0x5be00486d10546)) (q (w 0xd860b4816d04f1 0xaf434684830ba1 0x5b413c82750152 0x2436885ad02d2) (w 0x18de03880d88c13 0x174236ec3eb0995 0x192a37ac47b057a 0x13ec490464b8dee))) (q (q (w 0x23f614c86d48def 0x1b9247fc0090da2 0x5a413a86f50c12 0x5b400486d10b42) (w 0x16241f6855e8c13 0x52400543ed8b02 0x2832005c31f0d5a 0x203c15786f58142)) (q (w 0x1b5400486d102d2 0x1b442d083609243 0x140c00543618012 0x226c1b080a10e0a) (w 0x1b5437889210d9a 0x23fc00486d102d6 0x10fc51986e48017 0x182416686e90d1a))))) (q (q (q (q (w 0x16840b4816d04ea 0x2c36c80090da2 0x5541aa400b91fe 0xaf4118832d0db2) (w 0x105c2c443618606 0x11fc48646098a7e 0x2e00587008de3 0xd844fe416f82de)) (q (w 0x1c06441868c86c3 0x2b4376488382b6 0x5b413a8167000a 0x2436885a102d2) (w 0x2c21f80058dca 0x129420b864a82cf 0x1b9647584c50996 0x129432584810e01))) (q (q (w 0x5b447586e513f6 0x2436885a102d2 0x220c0b386e90016 0x5a40b681670dd2) (w 0x2c00486d10b42 0x1b4447e816f0db2 0x244413a41678012 0x5a40b686d513fa)) (q (w 0x55400486d10b42 0x14241b081ba8c97 0x192c15786cd0daa 0x16840b4816b04ea) (w 0x59c37e88bf0d1a 0x23fc0b680090da2 0x14005816f0db2 0x203a002c00b11fe)))) (q (q (q (w 0x5a4407400b8142 0x59e00486d10daa 0x27f418f89ff0d59 0x2436886d50532) (w 0x24d20b3c1670142 0x1b440b386d90546 0x276c0b3c7050012 0x1a340a9867082df)) (q (w 0x36436c82cd047e 0x9d40b581bb069a 0x9e4050897d00b2 0x59c36682a5000a) (w 0x24368816d0b42 0x2972002c16f02d2 0x31c52b400987ae 0x5a627d88d482cf))) (q (q (w 0x297a0b5c4fb1311 0x14044a7416d8a2e 0xd8627c886682df 0x25e21ebc01f1245) (w 0x4cc11a45678ace 0x192e2d38872846b 0x1faa32ec5170cb9 0x16ac33e4671853a)) (q (w 0x1a3627e89528cfb 0x852356c4fd1095 0x16f4268421583ee 0x16f62d0877689a3) (w 0x26ca10ac5a30429 0x1eb2366c3a3007a 0x203a368c5030a0e 0x16ac26c46d582fa))))))))) (q (q (q (q (q (q (q (q (w 0x215236cc4cd02fa 0x13ec36c46e58906 0x264024888c8db3 0x9e413a8213056a) (w 0x99c44d828f0376 0x9d2374c0050342 0x99c37481bb03f2 0x9c13c46e98342)) (q (w 0x6f400382670dd2 0x68427e85ab0dd3 0x1a3428c817d099a 0x1bf60c182788ddb) (w 0x13c2380c1a1051d 0x84e10b82131152 0x2742382c7b11325 0xf542a24777855a))) (q (q (w 0x6400880ce8a8b 0x219e29384d490ab 0x49c094814101f9 0x21ce05980da8253) (w 0x81e06382071401 0x1dba441c16101c1 0x31c06d488d912e 0xd1c0e680e0912f)) (q (w 0x73403881dc839b 0x28020e6c0c70556 0x70c06e48a98556 0x70e45482ab018e) (w 0xa1245fc31f0bbd 0x23f615588d5818e 0x70c47e81cf0399 0x70e15580c71152)))) (q (q (q (w 0x4ee337813b0d15 0x4ec09881350cd9 0x5c0108672826b 0x131209dc685003a) (w 0x120c2e941cd8dba 0x84410e856c839f 0x23f616985c28dbb 0xa34145804701a9)) (q (w 0x243602a843c91ff 0x20ba488c04f0879 0x136426b83cd0a52 0x284c4eb4921800a) (w 0x1732491c2930fc2 0x237249ac20d0a86 0x1438848dd800a 0x2536002894c8e23))) (q (q (w 0x3a2f8c0050be1 0x142fa400f800a 0x180600286008beb 0x17f22fbc0050bed) (w 0x1431345fd800a 0x18a600286288c4f 0x17ea311c0050c45 0x1430f45fb800a)) (q (w 0x78600281e08c3f 0x2682417c005105d 0x14125494f800a 0xb8600282e08497) (w 0x298229ac0050a69 0x145364953800a 0x160028a6892d7 0x1ef24bcca330d45))))) (q (q (q (q (w 0x1d2a4bec5510aaa 0xcd24c4c74909f6 0x264e18981370546 0x160a4d0c44b0965) (w 0x18124e8c20b0406 0x17f430c46058be2 0x184c0734619830a 0x39e2fe85f70c4e)) (q (w 0x6a6311861d0351 0x8400b801d0dbd 0x104c2bf46138f4a 0xc144a7461d8a7e) (w 0x226a4a7c3350676 0x9e24edc1a5063a 0x58426549fd82fa 0x295e48880d893ff))) (q (q (w 0x297648689111011 0x11ae310865308d5 0x9d413b802b0c31 0x194e15589de8c33) (w 0x15442ec83e10ad1 0x16840c0827494bf 0x156610b855894c3 0x29a623380a9116d)) (q (w 0x1c72508c5ad1421 0x15fa536c7c504b6 0x29be28f85210836 0x184a539c51f0b9d) (w 0x23ec4ee4a81887e 0x27760d0828a91f7 0x1922544c1a1037d 0xcfc47d88730eae)))) (q (q (q (w 0x277219ec33d0686 0x277615288fb84ce 0xa643f54a8b8e9e 0x2a3603280de8fd7) (w 0xd0e1a1833f1425 0xc0c1a18a8b0e39 0xcf619e87370f76 0xd0e27f850314d9)) (q (w 0x29b628f837509bd 0x176c3ee849f11b9 0x2a3e21f87969517 0xef45378a6d0c26) (w 0x173a537c3b70782 0x16843e4873705de 0x29ba548c51f0b36 0x225c3cb4a6f8a16))) (q (q (w 0x137c270803f087e 0x17a42bd834f0c26 0xef428f81e914de 0x137a2bdc3b70782) (w 0x1f7c3a74a938a16 0x15ec1a58a6e952b 0x140453d81be8af7 0x1d3a537c71d0f8a)) (q (w 0x15ec1188a6f0342 0xd3c1a5871d0f62 0x1b121a5c71d1206 0xaf424e8353029a) (w 0x15342d788f70bb2 0x5363cb845d0f9a 0x29cc17a848d0b99 0xedc25a814d0f92)))))) (q (q (q (q (q (w 0x1d3a0a6c51f0782 0x1a9439b80a90b7a 0x29be15e82f505de 0x114c2e185af0f99) (w 0xd4c15e87970b3e 0x1dd42ec4a7b8f92 0x1f342a685af0ada 0xd4c53787c914f6)) (q (w 0x14040a687a502c6 0x125c264414d8f2e 0x1dd62b685d907f6 0x14043e6854d0b5e) (w 0x1d3a537c71d0f8a 0x14b41fe849912a6 0x245c2b685d90a56 0x14542a685af147a))) (q (q (w 0x2a021fec5010efe 0xd1453987c914de 0x8c43cb814d0692 0xcf41e083bd076e) (w 0x1f140f781e904c6 0xd2c38e87b10af6 0x147c1ba84e6829b 0xffc2fb89ae867b)) (q (w 0x15b40d180a30b26 0x184c0dd827304ea 0x64c23d82a5004a 0x173415e86a50e6e) (w 0x7a453982f505de 0x14541e083bd076e 0x1c74280877f0a3e 0x68e2a681751522)))) (q (q (q (w 0x16bc3e281630ee9 0xff430941638f92 0x15340d187c902c6 0x8c40a6833d0f9a) (w 0x98c1e083bd076e 0x1f1428081ef03d2 0xd2c38e87b10af6 0x58e296882e829b)) (q (w 0x2a520d1c0b50c91 0x29cc36287c9093a 0x1f341a783470292 0x192405a80da84c7) (w 0x98c06f806b00ce 0x2a22131c43f0f2e 0x13f43a78345853e 0xd2402c890a8693))) (q (q (w 0x1c7411882630f4a 0x6843014263829a 0xa4c155874f0e6e 0x53427e823104c6) (w 0x334103414d8e3a 0x98e0628882840f 0x201a1a4c2af0299 0xd2e2f386130806)) (q (w 0x147c2e783471425 0xd2c0a687c90692 0xef412c813b0462 0x1f342a683b70782) (w 0x1f240a6825b0f8a 0x13240ad84928697 0x1e942878a6d0982 0x14941fd84030f62))))) (q (q (q (q (w 0x234448b8807092e 0x16e42a683c1076e 0x1f143e683430b5e 0xef412c813b04b6) (w 0x8c40a683b70782 0x284c0a6415b8696 0x5360ad834f0692 0x3be3e480ef0d49)) (q (w 0x1f240f782eb14e5 0x138401f84de82b7 0x12ac3ef86c4807f 0x2842de4259892e) (w 0x6402981288687 0xd263f089d68253 0xd2e05f80b301f9 0xbaa094c1290d89))) (q (q (w 0x1eea175c2bd11ae 0x4bc444414d829a 0xffe05a80dc87fb 0xd9a249c0530575) (w 0xd9a24cc03d013a 0x54c06c80bd0162 0x1dd628f85cc8af7 0x7bc3d8881709c1)) (q (w 0xa2a40bc51f03e6 0x3140d1490b915e 0x245e03887f48347 0x3ba4a9c2cb14c1) (w 0x147c15e82cd059e 0x26be14e867a81df 0x29860fe820109ad 0x1f32434c2ad10d1)))) (q (q (q (w 0x5343b282310cf6 0x194439864894df 0x2a0618687cc94f7 0x1e9403c815f04c9) (w 0x28fc3cb837f087e 0xedc0f781e901be 0xab40ed8189029a 0xede40b84cf00e2)) (q (w 0x1ec2537ca6f0e9d 0x29ba536c4fb14da 0xedc39b82a301de 0x1f22544c14d0eca) (w 0xb3416786a5039e 0x5343b2851f057a 0x1e5c21f87a514de 0xedc39b82a31512))) (q (q (w 0xe921dbc14d0eca 0x9ac4a64a6f80de 0x18ac43f426b84d2 0x1804320462b8342) (w 0x18ac3a74601870a 0x1eec38e85030fb2 0x2a260a683b70eca 0x107c544838114dd)) (q (w 0x7bc0f4826104be 0x182a12fc14d076e 0x17a1dbc26f0bea 0x97c3e6405f8c0a) (w 0x17d616a86a484bf 0x16fa302c12b01bd 0xce2305c5b108ae 0x1f3418682310c0a))))))) (q (q (q (q (q (q (w 0x74c0a68765053a 0x5d414141d384be 0x23ec0dd82bd0e6e 0x97c27b8231135e) (w 0x1d9414e87cd061a 0x74c38e81a1029a 0x266448541d38f76 0x1c740d0862b0c0b)) (q (w 0xc3414e81d303a2 0x1d943dd825f09ee 0x7463a787cd029a 0x1d6439b88e1102d) (w 0x37c09581530d4a 0x5343b281990462 0x71c0e481cb0f76 0x1f14132826103a2))) (q (q (w 0x72e0a681ef03d2 0x6c20e9c0ef0675 0x74a12fc1d103de 0x4ac51f87370546) (w 0x5343b2823101be 0x1e241c581b2829b 0x5343cb843f0f4a 0x72c12f81c9038e)) (q (w 0x5363e681d103de 0x17020e3c17504e9 0x19c32441c98b5e 0x74618685de8397) (w 0x23720e9c30d1479 0x18406f425f88aa 0x986036868480c3 0x20ba132c0c101b5)))) (q (q (q (w 0x77a22ac5290a4e 0x9a413a45279296 0x126c2aa85d88eb3 0x196e2fd865a8937) (w 0x136240bc94d09e5 0x266a1b6c17f06da 0xbec0e748e1860e 0x158c40a494b8a3e)) (q (w 0x166613785988ac7 0x2536311819f0bed 0x16fa544c2410665 0x1dd22d8c5b10886) (w 0x7e4417477588f6 0x2a5611e83329523 0x15a254bc61f0c35 0xf2629585bf0792))) (q (q (w 0x1fa254cca970355 0x56a471c54d11c6 0x2120adc7c90bce 0x3f424980b310ee) (w 0x12ac15d8125087a 0x252c1e083bd0296 0x7bc0f983290f92 0xab406f40fd82b6)) (q (w 0x1a1438e815f00da 0x1f12249c9370482 0xaf453984930bc6 0x1b1409787d70672) (w 0x1a943a7830d01fa 0x56c3b287c91296 0x35c032808481fb 0xab41de81ef13ca))))) (q (q (q (q (w 0xf0415d81250696 0x35e0f781f30652 0x56e1c0862b0f75 0x52c06b843d0e3a) (w 0x1d943a78a23092e 0x56c21e40d781fa 0x1d3c3b28a23092e 0x23cc53d415b81fa)) (q (w 0x1c7415682bb81be 0x17d43bd415b82b6 0x1b140ad812b02ae 0x35e07e876501ae) (w 0x37c47989110c91 0x1d3c439825902b7 0x3f406b81610556 0x178c20d858481af))) (q (q (w 0x1a14122888881fb 0x4ac0a5815f0d8a 0x91413080d88653 0x9862de867b0142) (w 0x1a9207ec0fd0f89 0x98415e82cd039e 0xca406b87370a3e 0x1c7447d87ba839f)) (q (w 0x1d3c3b2830d039e 0xd0a0e7c0d70e6e 0x73c07e4261857a 0x53428f85210f92) (w 0x1423540fd8f4a 0x110c0b680470206 0xa342ed833507ce 0xc344508a230b7a)))) (q (q (q (w 0x1fb41e7874f04ce 0x3f42d782cf0b82 0x16843bf85150eca 0x163d280d70e6e) (w 0x3f62f384830fc5 0x5b606b85bd0e6d 0x5b40e7c2bd0b9d 0x1d3c07e86a50152)) (q (w 0x147c2f387750f2e 0x3620b6c0d70e6e 0x114c05084c3072a 0x5842d085c30b7a) (w 0xc7c0944329887a 0x19243dd88fb0606 0xf040f980bd0162 0xe442714129887a))) (q (q (w 0x5d40be87b1072e 0x1eea0f9c43d0a3e 0x7cc0de834b8342 0x1cdc09480d900b2) (w 0x2c40ad412981ae 0x4a438e82af01b6 0x96419482db0d4a 0x5b43e485af0e9e)) (q (w 0x35c39b800502c2 0xa743a740058f4a 0x58415d40d78eca 0x35e1a4829301ae) (w 0xa8c3b281611245 0x1e9400280d70e6e 0x35e08e8334800b 0x1f12002c0050f99)))))) (q (q (q (q (q (w 0x147c29084ff14fa 0x1427b87a5029a 0x164427840058f76 0x5362a688d10253) (w 0x56e10c822109e1 0x1a120b6c0c501b9 0xcd411f812b10ee 0x10fc3cb80c70666)) (q (w 0x1d3c14e8a81000a 0x6dc13a41f38eca 0x99c12cc3331136 0x2a040f987370b42) (w 0x7ce3b2874f053a 0xaee47f800f0c19 0x9d402380990056 0x99c2de86711136))) (q (q (w 0x1b443487370b42 0x4f409f86a50d0a 0x1dfc19a812b026e 0x1c7414e8a81000a) (w 0x7ce3b2874f03e6 0x33451f83d70395 0x14155843f0f2e 0x10fc05687968397)) (q (w 0x28413a817d0f62 0x1cdc2d082670b7a 0x7cc002874f0396 0x72e38e89030e3a) (w 0x72c00281c3151d 0x1bd42de432983e6 0x7cc0e582af0e9e 0x2a3a0e5c3290e6e)))) (q (q (q (w 0x10fc00241f3818e 0x7ce0f980048653 0x1e5c48284950511 0x7cc00281e9087e) (w 0x1cdc249c1cb057a 0xab40f98a0c892b 0x125639b849503e7 0x140e580ef151d)) (q (w 0x124a077c765092a 0x133437441cb83e6 0x2b43d881f382fa 0x5f419e87b08927) (w 0x284062880f0326 0x124c38e873703d2 0x14543dd874f0696 0x72c39b82a50b42))) (q (q (w 0x72e38e83290f2e 0x57404384b314b9 0x283450987f90346 0xf041de81ef00e2) (w 0x161578005096a 0x1e5a0d1c15504c9 0x3bc0e58329000a 0x3be09f8a20800b)) (q (w 0x17da0e5c1991135 0x5d440741e98156 0x99614c85f283df 0xca43cb8a6d0f75) (w 0x1702002c00509ee 0x12044b143298a62 0x178c372433d88e2 0x5f416682728697))))) (q (q (q (q (w 0xb7c0f08630877b 0xb7e169832883c3 0x26c2194c5e31051 0x19c33343c18822) (w 0x14e428585888927 0xbbc2f38358892b 0x6b60d686228a2b 0x19ba013c0271319)) (q (w 0x145228fc14b02be 0x9ca290c2ab02c2 0x25a22f9c1770596 0x16d41d745f58b6e) (w 0xf962ef85dd07ca 0x18c620d850b073d 0x1f9a324c5530bbd 0x19c60be826702ee))) (q (q (w 0x20a233dc1f90375 0x142c271468582ae 0xb1c3ac46a58a72 0x1b9653f86768d8b) (w 0x45e08d8117056d 0x46e055817b101d 0x1a2a342c4830d09 0x17943ae46e98296)) (q (w 0xb5c13946f58bc6 0x68427a471d82ee 0x1cbc2f187388e6f 0x1d1c2f187508e9f) (w 0x150e2a181928eb3 0x7d23b2c2410add 0x1403e41f5800a 0xfbe00283ee80fb)))) (q (q (q (w 0xbda192c0050649 0x1444742f7800a 0x1dfe00288e68eeb 0x24a23cbc0051079) (w 0x1444847a5800a 0x5e00280168f63 0x723ddc0051291 0x14010401d800a)) (q (w 0x95e00282568043 0x28ea3e2c005133d 0x1441247c9800a 0x160028a6a8f9b) (w 0x1f8e0aa81610d3d 0x189a3f3c0170dc5 0x86440a48258612 0x26b43dd4219843a))) (q (q (w 0x50435a47bb85de 0x5c010869a907b 0x223e010866690d3 0x5c010801d0dad) (w 0x1c428880789123 0x8400e87e691cf 0x5c010864c8fcf 0x20860a4882091ff)) (q (w 0x1f342e88a871509 0xbbc28a8827040a 0x145609f8688840b 0x209e00b801d111d) (w 0x9d430c81f70665 0xafc1658626911f 0x244616a86909207 0x15ba3c4c0710f11)))))))) (q (q (q (q (q (q (q (w 0x108450f4405880a 0x1ba434f456f82be 0xaf40e346e990a2 0x20ee41d8690838f) (w 0x214605880bd0dbd 0x248e41081410d6d 0x24a60b081570d2d 0xe8a3bbc2fb0eed)) (q (w 0x7401149498a22 0x3624a5c0170042 0x143c2a2496980da 0x151603883a30742) (w 0xe8c1d085110845 0x55c0af866c931b 0x23fe00e88fe933f 0x7443449e591ca))) (q (q (w 0x8162f3820490d3 0x77a50fc303024d 0x62c543850f0f9a 0x8164d682048f9b) (w 0x28ee0d7806503a9 0x176a51fc1f70675 0x15641994a6b8aa6 0x178c3b445598bb6)) (q (w 0x154c2b54a6d8bd2 0x29ee0a580da94e7 0x29f62f184210995 0x296a2aec55d0b09) (w 0x76c0ef82250f62 0x22ae45588b294b7 0xbde05f82f70501 0x214e0c5885314b5)))) (q (q (q (w 0x13c2459c97714e5 0x58a2a7c54f034a 0x120401041638a56 0x1644490452b88e2) (w 0x14ec1b984e29243 0x1236225848c94b7 0x29fe237847f0fcd 0x139211bc23714e5)) (q (w 0x8940d94a7386f2 0x2a060ef81db0367 0x115e2328457105d 0x239a299c65b0a65) (w 0x196e20d878907de 0x1622473c4170995 0x3ac0864a858826 0x99c14a8190821b))) (q (q (w 0x209618288248323 0x1732543c31310c1 0x7f40f04a8f8a82 0x178254ec2b51537) (w 0x16b44fe45e191ba 0x19c254fc29704ce 0x5f426b467182f6 0x60454b4aa1899a)) (q (w 0x11bc47f41ab8356 0x2a8e38e8710952f 0x2482552c1510d61 0x177c2ee85530aa2) (w 0x150c27249218bea 0xa944eb454389be 0x244e48989e6954f 0x279e38c85090f79))))) (q (q (q (q (w 0x1252554c0a903dd 0x13fc3d644958836 0x8942c04aab8f66 0x260627e8980955b) (w 0x1382556c22d1559 0x174a01fc03f0406 0x239454b420388ee 0x2abe2fe8902952f)) (q (w 0x832558c3cb0cb9 0xf72106c5cd07aa 0xdcc245841500ee 0x5dc13a40778a82) (w 0x36401d84e487bb 0x296201dc06b06f2 0x40449144158182 0x29662858a5a9247))) (q (q (w 0x227a304c5e30c11 0x178c342489f8b36 0x17ce15085f28d0b 0x15ba52dc15f1431) (w 0x178c24a456f80da 0x14d60fd8534892b 0xd1237ec5ab0df9 0x1c02f43458a06)) (q (w 0xdb62d4836c80bf 0x1f32462c5a71189 0xaa410247cd8552 0xaa62d389c8840b) (w 0x1bb24e4c5a714e1 0x169c5344a71852e 0x18ae14d862a94d3 0x58a2a2c7890a89)))) (q (q (q (w 0x145c22a41638a2e 0x2ace2cd85c288ab 0x253a109c1a50425 0x13f4550494f8536) (w 0x2ad614a87729543 0xf9255bc29b1085 0xa5c338435f86be 0x19c62d3896a87cb)) (q (w 0x29a2102c2ef0409 0x16ac550496b85b6 0xd7e4c2835e9543 0x2792493c12b124d) (w 0x202a256c14b095a 0x19c1d2480b8a16 0x2ae6075812493cb 0x2aee07080090741))) (q (q (w 0x1eee0b082ab0f75 0x1b4438b84fb0e31 0x13fc281871e957b 0x1c8c28187c0957f) (w 0x3ce07984509583 0x2b0e3db84fb0f81 0x2b1639884fb0e65 0x2aba40ec81d0f41)) (q (w 0x13ec3794ac78156 0x8435d4ac98dde 0x24ee49d8aaa9597 0x1ce4555c4ff0e65) (w 0x11cc24288fe959b 0x2e605c8838959f 0x1eaa4d1c2331345 0xdec2734ad18bc6)))))) (q (q (q (q (q (w 0xb4431345418a82 0xb5c31342c18582 0x9a413b42d1858a 0xb2c51f827295a7) (w 0x27f62d589fc947f 0xf0c00e802106c9 0x6f21bdc37d06f6 0x218c010437d82fa)) (q (w 0x11cc24287e690c7 0x17c430380ae95ab 0x66c44d40af800e 0x90407b45f1863a) (w 0xf3431c836e81ef 0x181e05185fc86df 0x18e605a80c50dbd 0x3fe34d80ff0045))) (q (q (w 0x17f2332c6290cc9 0xb4616880a3014e 0x1bf24a3c267128d 0x11cc2194ad7814e) (w 0x2b6e05a866a95b3 0x21b2380c2670e01 0x139a56ec2af00e2 0xb3434a49bf937e)) (q (w 0x95c2ae4adf8e7e 0x1742172c2e50f4a 0x10241d24ae18f4a 0x11cc242861295c7) (w 0x2b9e20384c095cb 0x1e920f9c1a103e5 0x58432d4ae984a2 0x5f428d81f28cb7)))) (q (q (q (w 0x253e160894e95d7 0x253c18482330671 0x26040db8168929f 0x5a64f6854d0b3a) (w 0x5320dbc06f0741 0x26b43694aed8342 0x2bbe0cc814c935b 0x10d24c2c9850f95)) (q (w 0x179438f4af18182 0x5cc56e4af38e1a 0x2b6e0628ada95eb 0xdd4038850f074d) (w 0x214e287885295ef 0x283227ac38109e9 0x13ec3af4af9855a 0x13fc3b04afb8ec2))) (q (q (w 0x155c2ed4afd8ece 0x2a943864aff8622 0x2c0605089fc954b 0x2c0e1d3804f073d) (w 0x27b253ac2cd14e9 0x56450c4b05847a 0xd8e1b18782960f 0x29d23c1c231135d)) (q (w 0xc441994a758626 0x232e15e88ca9613 0x26e204cc099015d 0x90442140af825e) (w 0x216e42d89209087 0x2486391830d0e15 0x1ebe3d7817d0a35 0x2aca0b6c06b02d9))))) (q (q (q (q (w 0xaa43b149b988ba 0x4fc4644ab38e6a 0x104c2af89d0827f 0x25324e8c1e30762) (w 0x38c15b494d8336 0x1dce2d3877281c7 0x2c2e253846d0985 0x1ea43cd872b0f69)) (q (w 0x2c362d782a88e57 0x1312115c22b11e9 0x37247ac46f0296 0x139404082fd04fe) (w 0x174410689350572 0x10f41c78393072a 0x106c47a83b514a2 0x11bc26281570982))) (q (q (w 0x1d52040c46f01f2 0x3e63b586cb0faa 0x2b9a106c4a50101 0x4a42ed427f8952) (w 0xd1e1a385d485fb 0x444087803700f5 0x1f561908a6a806f 0x182247ac4a913a5)) (q (w 0x2a3c3d9853f068e 0x141c448847f11ca 0x13dc2f385090a06 0x1ab60be86ac868f) (w 0x1df249ac31f1135 0x9340ea477d8952 0xd1444849d380e2 0x1bc09d824314a3)))) (q (q (q (w 0x274c47f80df00b2 0x83447288690456 0x4ee2f3816111ea 0x23fc06f805914a1) (w 0x1e941ac823110d2 0x83447a88e50786 0x3f2115c1610bce 0x81412980cf0a8a)) (q (w 0x1e941ac822b118e 0xf0c1b288650f8a 0x239400b801d0042 0x179c0b088f5041a) (w 0x93443780ce81fb 0x5842f388c7040a 0xbbc3cb8352840b 0x4ec10281930a42))) (q (q (w 0x219407e81e303da 0x7401083c306ca 0x23d410689b1002e 0x3f60b085e711ca) (w 0x1b5c09dc99715d9 0x3f415788ff068e 0x1f144b388691362 0x5c00e80210786)) (q (w 0x58447a820d11ca 0x24d43f340fd8bce 0x12ac3dd81a10d76 0x18c4448834911fe) (w 0x259c07e865b13f6 0x7443487c506ca 0x23d41e180170042 0x179c0b0820d11ca))))))) (q (q (q (q (q (q (w 0x167c2d0872c81fb 0x17142c585c683db 0x14b42928618840b 0x21e1fb80868457) (w 0xf72129c2f30649 0x24e435d42f385b2 0x19ca1a3c69b0cc6 0x4f419d8877047e)) (q (w 0xf7633182bd0046 0x114c290c7ed0cd1 0xbec333859b0cce 0xd6a1eec2bd07ba) (w 0x2324339435b8616 0xaf41ee812b028e 0x10fc32b43dd8cc6 0xd6c35d83dd0ffa))) (q (q (w 0x1a6c331864d057a 0x18a432f853687bb 0xb5441182848a6f 0x264a2a2c271057a) (w 0xb3c4c945c5859a 0x196e23883c28c63 0x197e1c2863d0c45 0x5e44c081fb0375)) (q (w 0x1bfc2a686d682f3 0x6c00a801f15ea 0x1eee16783328f2f 0x1a6a32dc4810cb5) (w 0x6c00a801f053a 0x21be49e87ec90cb 0xb5436988230511 0x23260b882bd059e)))) (q (q (q (w 0x10f23ffc7ff0945 0x114c10243f587ea 0xab450049358872 0x134c49a49d382e2) (w 0xe0c32144d386d2 0x111404d8429001e 0x133437c86e109a2 0x134c2dd852f0a42)) (q (w 0x195c13388950306 0x21942d084fb1192 0x1a6c00d801f002a 0x26e00d801f002a) (w 0x5400f85bd0d35 0x28404d41838036 0x1aba04dc8c90306 0xe1c38385c512e6))) (q (q (w 0x249423986eb0786 0x28cc0118961086a 0xe0e00a801f0036 0xb341c180a10305) (w 0x26c3818a330046 0x5432b86630de6 0x220204dc01b003e 0x223a0c1c17109ee)) (q (w 0x8c07f82cd0146 0x1a6c13385a10dc2 0x3fe00f801b002a 0x3fc5198b0d0e05) (w 0x21fc18680470342 0x219429187070322 0x6c00a869b04ce 0x4f44e740ff803e))))) (q (q (q (q (w 0xdd407f84e68707 0x1bcc0b8809b0dde 0x5400f86630cae 0x11f417f409b8036) (w 0xa241ee86eb08f6 0x1b4c0b387fd13a6 0x5c40f286570136 0x7c331886503e2)) (q (w 0x18aa04dc01b002a 0xe0433480ff8a06 0x198c1a384ab087a 0x6c01186f30d36) (w 0x19a20f2c015003e 0x4f419a81f1861a 0x219401181e50dd6 0x6c00a869b0cc6))) (q (q (w 0x20ba0f2c2bd003e 0x1194119823904da 0x21fc40a83e70886 0xc3451187ed135e) (w 0x79417d87030e0e 0xaf4156864d0342 0x1b840b88289050e 0x198c43286f30df2)) (q (w 0x1a6c369809b0b3e 0x79600f801b002a 0x3fa11cc43f0dd5 0x68418682ff8c0a) (w 0x21943798669068f 0x6c00a869b0cc6 0x245c37543dd803e 0x1a6c49c86af087e)))) (q (q (q (w 0x5400f86630136 0xab44d682bd0036 0x2fc01183dd0d9e 0x5400f801b0da6) (w 0xb3c4f741e583ca 0x10a62aa87fe87bb 0x54222c8a10cd1 0x198c0d0801b003e)) (q (w 0x7c00d80150d36 0x6c00a864d0de6 0x120451644d1803e 0x29405582ba8a43) (w 0x2964335460584ce 0x5400f84ff1592 0x1782321c1710036 0xc34322835f12a2))) (q (q (w 0x21042f187070dd6 0xd7e1e286f90dc2 0x16d427783e3105d 0x1fa42a688610b22) (w 0x19a437c86e1061a 0x240c314835f0dfe 0xafc16587030d1e 0x16f415e82cf059a)) (q (w 0x190c4e283c50df2 0x5434d826710ca 0x11121afc01f0036 0x7c48185fd034e) (w 0x1be4370801b002a 0x69c0b5828e888b 0x188c30b85f7030a 0x45a0b5c6f90dc2)))))) (q (q (q (q (q (w 0x7dc302816b0b6e 0x22844d78335034e 0x6d4370830d0322 0x2ac222889509a2) (w 0x99c4e2835f014a 0x167c33188650de6 0x540f2869b0136 0x92208bc01f0036)) (q (w 0x19a21afc1330c5e 0x7c00d8015022e 0x5400f81f0822f 0x69c30244458036) (w 0x219437085bd113a 0x79434d84450136 0x5400f86630de6 0x143c15844458036))) (q (q (w 0xe84085837f01c2 0x2241f9854914de 0x107403780950126 0x2260f5801b002a) (w 0x2844ee89690d9d 0x4ac09986730b7a 0x1bcc222830b066a 0x5434d866310ca)) (q (w 0x24e0f2801f0036 0x8c412280890ce5 0x1c1c37f854d100e 0x83426185e307f6) (w 0x1bcc1e18899094a 0x7c00d80150cc6 0x55c2a481570906 0x226138842b0906)))) (q (q (q (w 0x8e204ac0a503d1 0xb34381868f0112 0x79408b8093059e 0x5400f86630136) (w 0x42406740898036 0xfcc04289b714b6 0x12ac0938125087a 0x7ac00d8015003e)) (q (w 0x8bc1f98122810b 0x60c5644093887a 0x12bc25883c28137 0x10f41cb88808213) (w 0xb6c38185410212 0x37c01180a104ee 0x5400f81a301b6 0x2240a481710036))) (q (q (w 0x45e28588808217 0x1cdc2a6866b02e2 0x6c00a801f0702 0xdec1ed84e68247) (w 0x10f425784b10212 0x42c157864d0246 0x26c383826702e2 0x6c00f80150112)) (q (w 0x48e1d580228217 0x27244ba80a302d5 0xb6c23185bd112a 0x48a093c26715ae) (w 0x5400f80a1082a 0x277432641238036 0x1bac093802282d7 0x1bfc44181550a9e))))) (q (q (q (q (w 0xabc57a8071118e 0x19442668aeb0d9e 0x6c00a801f015a 0x26c14c85a10112) (w 0x284c1a781d4824f 0x277436782af00e2 0x5ce044817302e2 0x2572091c123024d)) (q (w 0x242c0d086cf0f2e 0x49e044831f093a 0x2bac3fd87970d9d 0x42c21e86510702) (w 0x1c1c09386af0212 0x10fc32b809b12c2 0x5400f80fd0dd6 0xa642d080890036))) (q (q (w 0x42609186568137 0x6c00a801f087e 0x1c0c14c85a104ce 0x7c084410b8136) (w 0x1684133801b002a 0x5cc26241098532 0x21434783030cb6 0x1fbc084842b12d6)) (q (w 0x2240a4829904e2 0x26c38186af0956 0x5aa042c10b0dd6 0x5400f88150f2e) (w 0x21418f80890036 0x7c334809b0e06 0x1a6a042c01b002a 0x21400d801f002a)))) (q (q (q (w 0xd642f4866a810b 0xd1417582310486 0x1bc32680230ce6 0x37c50980bf00b2) (w 0x167c0f5816101b6 0xaac50086e70d36 0x7c00a81710112 0x280437382390036)) (q (w 0x1b4c04482ab02e2 0x7c00a80850cd2 0xbbc4d640158036 0xc5c4cd401f8da6) (w 0x21600a86f28047 0x22627889c309dd 0x7e36982ab003d 0x277204dc15111d1))) (q (q (w 0x5c44544109863e 0x48e24b87de8217 0x161c4d741278d76 0x5462cd85af061a) (w 0x5ae23c846d0785 0x125c25587df0d75 0x5ce20e88b882e3 0x2140c1c3670879)) (q (w 0x7960f8869a83ab 0x1b5a0f4c3130fb9 0x754334849710c2 0xabc50941d583ca) (w 0x1aec0a48aed0c9a 0x1a6c36b831f09fe 0xefc1dc81d512c6 0x10f424b80850766)))))))))) (q (q (q (q (w 0x22d20eac08506ce 0x18f404441e58b5e 0x7c62808aec83d7 0xd9c36b899710c1) (w 0x75633481d5010a 0xb2416e88b3105d 0x10da117c46908b6 0x8bc3b74239818a)) (q (w 0x14942d7889f14be 0xb2605f8a24845f 0xcc216ec0b31419 0xbae266815b12fe) (w 0x56e266815b061d 0x1dba187c5a70d31 0x12bc4b343178b26 0xd3e40787548663))) (q (q (w 0x2b405081751056 0x2841a7437b8f3a 0xeae1f883f4869f 0xf6e2438475002d) (w 0x19a21f8c46d0869 0x113421e838b013e 0x2b0c42543f38896 0x1edc2ce81750f82)) (q (w 0x20aa1bdc37b06d2 0xdec0ba8437069e 0x11e4473434f8f3a 0xfd6163894c86f7) (w 0x8e220ac2d5148d 0x1024198423986ee 0x3044f283d102ca 0x284c506838b121a)))) (q (q (w 0x1c41ff85110cd2 0xcc40088a808663 0x76c0ef825b04ba 0x259a198c51100e2) (w 0xe8422584090826 0x27f43db441d8866 0x99c21e841d06ea 0x19a4050882b0716)) (q (w 0x1e743aa83ff01ba 0x1cf41be87b6883b 0x19c33483d70e82 0x2b040d0841d00b2) (w 0x1c8c14f82390f82 0x1e741a787550662 0x198c43f096a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123709689569415),(3,67),(4,125359158239381),(5,81917307691044),(6,4169401045560502714385),(7,1805979735667294212),(10,1335399),(11,119860593524869),(14,119860593524871),(15,139101174259764),(16,119860593524883),(17,69826370822199),(19,3837174991453258162181),(25,125356675080340),(26,127557309087877),(27,544755279439118145865691381904),(28,66497856797758229383905413),(29,127558718062725),(31,8707908163810620743848),(36,468430992672219143),(47,81073589989720068),(48,101165808361607),(49,1085495066833854599),(57,8117414157133615865989),(59,1139536613564719249),(60,1085495068646211720),(62,4422080338314117699579800034803847),(64,1153060607929073883),(66,163),(67,1004398385019617423),(68,12027772589199156068430),(72,1139543212245655772),(73,8191075032088930549894),(74,14647097636781151133702),(76,3099179117818564100100),(77,1153045213625196703),(86,15369674900),(87,2398328961401165701149),(91,99516473909395),(92,139102516387987),(101,120960574726301),(102,14295670917),(107,28714386571833191145136151),(113,36874525164759746403885085),(115,79327204186965461012833467434564999974414723166814212),(119,3578961118364050989073),(121,999920078253678751),(122,8560316187478465282246),(123,4169401045559898611741),(124,7084261362318851899424),(126,16980385985),(127,4685936903971114770473),(130,4685896363877215756310),(131,106115221414036),(132,4685936895723972141087),(133,117110941851811),(134,66499000473372251483439244),(139,132506520821924),(141,382836208453361669),(143,1157493281471856694),(145,1004372544281042975),(147,552169015478207204906958299191),(148,554003234286264358),(154,711654512695975969),(157,59846514052882805784240169),(159,3578961117264539361297),(166,4685981958661636603942),(168,4686036006802416959543),(173,31435871794158842960797728),(177,309519165997544756919495245870),(179,99515802632276),(180,4685981960860659916841),(181,1013431426489106595),(182,14295695493),(183,4685981958111746252841),(184,557140420679917463730643771447),(185,1013430873176137873),(188,287233524986002377671017046054),(193,999888187517091972),(194,10773348923201055662084),(200,571992890495377430),(201,810742502202318980),(202,1026915284316102788),(203,1026919682631049348),(209,117110941876381),(212,262460819745340580137078677510),(213,17614340000011127101951973209923690502),(214,262474118076966323544475885574),(216,11678318759),(217,11879637126),(219,114362498449553),(225,117110941851817),(227,6973612417576159584306),(228,572025879938302012),(229,752135226389880885),(230,1153045214430617760),(231,140754468831293),(232,572017632124346423),(233,4686036006804967137335),(234,80273342496881),(240,307041168638452088749129302044),(242,572025879736918108),(244,572025878461554719),(245,14647210247665912397902),(246,14228553845),(247,90713400713236),(248,4685981958111276490793),(249,2353021988747794063950054854926377),(250,102266259734690),(257,1139540462795194525),(258,68726725247036),(259,1026937825378345128),(262,140754468741339),(265,3837386668883222863919),(266,563007134804353069),(268,69827377356839),(269,252231819058339855),(271,120960574922900),(275,1004372544080191591),(277,1393954484703971648327985273939326161924538374),(279,314474553079791146386330239005),(282,292764765259030545),(283,4685981960860726730799),(284,1745029),(293,277330607695589446404865884176),(297,9334921801041160978591),(299,1085473625552068770),(300,2352920464969264934161034649157673),(303,21104030009139818081447655068085469228),(304,103913848496181),(305,8301994206005149368453),(306,30240126844950),(309,2150190453584401461496005454520324),(313,270246767524872212),(317,106114214789268),(318,756686656652083240),(319,140752589652175),(340,563017030878896181),(349,1338792555332872476783997823795204),(352,14905446628856040898589),(356,1013411083376107656),(360,262463237855265752723526688774),(366,101167217844371),(367,4612235521360380043309),(368,307041168527758110209454997532),(370,5192923329041194462796328870584482),(373,257522661737749243734482346016),(377,37783211759812981872238633),(379,6789217066326187851933),(382,4685968447862754230310),(383,314467902216697650074781818918),(384,1135011022027219100),(391,4611978783193049743396),(395,563012082606768179),(402,869299742987010207),(404,1139543211977179296),(408,132503500210273),(411,851216067862069280),(414,8302030241949530955840),(417,81917643251765),(418,463901001410486280),(419,4685936901221731721257),(420,15100870713),(421,9335137994716411764893),(422,141300197392520),(423,11073994836),(429,3578961117264539475999),(430,2398355983549021290525),(431,8032111521261713969911411337601055),(432,572019281996062790),(433,1080933736537448515),(434,887298196832829572),(435,896305396087570564),(438,3837377684775725506565),(439,1824017778106474500),(445,9445818456958840709280),(447,1026937276964839556),(449,38386973733881740836397085),(450,179225630400518),(454,14899863687),(462,64080189603449510231605380),(469,1958095),(471,15053020595190753755202),(473,923326993851793540),(475,19949305395189564647194628),(476,932334193106534532),(478,30527775274229687845625876),(479,986377388634980484),(480,8855450585157538005104),(481,119860593524899),(484,37783433390990833404936269),(488,127557107761288),(491,959367887847751827),(493,995412629462950021),(494,4686035998007666155573),(498,21103644531929143198848045331077283846),(502,9445818463007429492910),(503,9445746390018014355616),(504,123709756711060),(505,995415924105314430),(506,170158797070203461017491916287379673071620),(510,4685765759487552249885),(511,117110337593480),(514,6815169433920674243139173219696656),(522,4611978783192714027025),(532,21103746043025966528323443806664409118),(554,279807395833728110513388732462),(555,2535563671855448907461402672087084),(565,2150173130585465956269840052797468),(582,8265145769249046364316),(583,1135030266232471708),(585,1134987379641188476),(586,1139543212245655728),(588,7342691439533838475398),(589,572024229798355023),(598,77380587521267338415693864),(604,1139534415749677217),(605,4169459613797343305769),(617,64380760693730304969900069),(634,896276805966422054),(650,648587622083993633),(653,522476387627212836),(655,123705862897680),(656,1013431975707672733),(659,38551344276935608183937848676646142020),(661,1013431426018943123),(665,277331515939669825596911108140),(666,37480832969660160073408558),(667,307042076882518952194490089516),(673,76473118411307575420452996),(674,6789217039382783467581),(675,1135039063399170220),(676,123709823770784),(679,4169432591651031146543),(684,60814756975270788219562118546989744184),(685,13503584177088541343790),(686,77380144848943670346776751),(687,16040706222),(689,4686036006805369921598),(691,37480722203630075017445425),(695,1085491216597000332),(701,7342533810797430243462),(711,9335137994716412084412),(716,4501528025423478710291),(728,563013732344258651),(729,563013731270271035),(733,4612172464368527114300),(734,32989040254996),(738,4685909879623765975069),(740,292764215905869853),(760,4685725226541485776937),(761,292763115857453076),(762,69825297080351),(763,1787965337157812228),(764,563017029335351325),(765,1751958533056086060),(766,1823994134176776196),(767,3318039),(768,2878011867357325082628),(769,31435797804513967284232230),(770,1724168243135994143321929298386950),(771,122406174444905658178387972),(772,9335137996365679403184),(773,563013732344225877),(775,752135226389880882),(776,3350807),(777,1008926177124515936),(780,157907634940050362068058663730895401402374),(782,9445872508952140120269),(783,1769972931565568044),(784,14352044320389790793794),(785,1783483730447679532),(786,14499618272979467206722),(787,1819512527466643500),(788,1842030525603495980),(789,38387232159441056772317225),(792,4686035998006323879967),(794,1747442840008957956),(795,11342708884),(796,1008923424519667808),(798,3252551),(799,3318087),(802,122408425186410819356295234),(803,119688342092277903713206338),(804,572019281391763503),(805,572025878662783005),(806,756685010740740136),(808,1026900988382969956),(809,106115020095621),(811,954843394345042004),(813,1013431426018992285),(814,307042076661112988414421516332),(815,32039412231650634287644678),(817,864771401797632064),(818,277332120402588641210264829996),(819,1134987379439861884),(820,80273342496894),(821,1080944183911415920),(824,1393962650317419330517230361919151664936402950),(825,657604719426961424),(829,31434322064983672003805220),(830,32644834507256671550906388),(834,139104395993245),(838,495452590638030889),(845,80273342496822),(850,1139543212245418148),(854,4280108551392136175657),(860,999887088878043199),(866,4612208468423514431524),(870,8560316187477793742984),(872,15301681193),(874,454893802491289620),(875,80273342496870),(876,463926291520200745),(878,508963937866604583),(879,1008886589873487968),(881,810728206269186100),(882,596755107654527193536763691024),(884,88517128732700),(886,3800484173536549052457),(888,9445872500153832145056),(890,1157564208629153856),(891,56631627399206),(893,1134992872366907445),(894,3726494533608875917317),(896,3800281511003427250198),(898,1026940575633997924),(904,157908631861047200754963323571792169304070),(910,2066274051777483743252),(917,76171218578922891765350484),(923,4058752127206894788649),(928,15369674899),(929,132506520920197),(935,9482765963555997745204),(939,12349341831),(940,1157564199972110390),(946,4169450606598088564777),(953,4611956265195047133204),(954,9298240004618901356740),(955,139100369002653),(957,4685765761687112384543),(958,1153045213557817489),(959,633898145016036472503902929055),(960,571992890360979485),(961,797206957395509303),(962,959359089606967336),(964,132506252263593),(966,12080128057),(978,1139516821281816738),(983,8412237773999182356521),(984,1139514621721690274),(989,4611978786491785977904),(994,981896882308792452),(996,15369773191),(998,8449478080004202184840),(1002,572024230469034015),(1003,2398346976349900759069),(1004,11274821689),(1005,16106987574),(1006,69827377741886),(1007,572025878461472799),(1008,15099961385),(1009,106113677393948),(1010,572025878662799391),(1011,981897982156111924),(1013,34088551882774),(1014,572025879938170940),(1015,1843407),(1016,8744567407048492089396),(1017,8744711522236567945300),(1018,123707407458440),(1019,101709120962600),(1020,106115221414024),(1021,495453140528439366),(1022,14765695157),(1023,262472306053458110236139733022),(1024,106113677393950),(1025,6789014361455290810398),(1026,1153054010859307228),(1027,508967237945262128),(1028,91268995678343),(1029,139104396026052),(1030,101709120978984),(1031,30240126828564),(1032,69827377872990),(1033,15101239501),(1034,69827377872958),(1035,144297005627753958997277645950011090026500),(1036,1818759),(1037,572024229194113079),(1038,125359358812256),(1039,139102985756733),(1040,106113676853276),(1041,81919253839900),(1042,14905446628856175190060),(1043,1135026966690889852),(1044,1153054010859290784),(1045,81922072674356),(1046,572019281995890736),(1047,262470492037476332793191841836),(1048,109412279795844),(1049,1153060607593291957),(1050,1153060607928737949),(1051,87421711712392),(1052,139102516387988),(1053,756693250768879644),(1054,88521222570014),(1055,9445872508950931939516),(1057,38387564029689900451569696),(1058,810736450055700532),(1059,954851638131720256),(1060,72846340790327503502999688),(1061,4280113056093489889316),(1062,88521222914112),(1063,1139543212715417820),(1064,1008892638194090080),(1065,9335083926778918805640),(1066,954862087519248519),(1067,123705595429000),(1068,15101116575),(1069,172882718493950380656316639959931215446047),(1070,77380587593335931865440464),(1071,1153060607928934588),(1072,572019281996005438),(1073,8191345273908451582099),(1075,35063018201414797586178116),(1076,119860593524790),(1077,106115020071048),(1078,8892199939422498898056),(1079,54407417838835190180053057),(1080,4612235521359775965213),(1081,101167217770643),(1082,117111746961556),(1083,10738630801),(1084,725115278161543216),(1085,3579091739247529664529),(1086,12349341841),(1087,4685765759488022167590),(1090,13540387581146570522690),(1091,2271904730338006202848682145497134),(1092,4685765759487552258079),(1093,4685909879623967440927),(1094,309520072839564499570345345060),(1095,1293579345428993992966951144645970544585490438),(1096,119860593524838),(1097,4612235521360111607837),(1098,4279914871868275204132),(1099,117110337872032),(1100,139102919057565),(1101,279253966913970214),(1103,69827377856604),(1104,571992890495377446),(1105,572024229194031135),(1106,9445602264932790042685),(1107,1080989263283986486),(1109,309520072839564499570345607236),(1110,8892267485169968095374),(1111,69825297104947),(1112,14294949909),(1115,37783211921946417150992404),(1116,1013430876397371551),(1117,66499000599473590939918484),(1118,35061984985563544215240733),(1119,572017632124264479),(1120,292764215905927199),(1121,995364245313847404),(1122,563017031214342189),(1125,851268844621643832),(1126,563017029335293981),(1127,1080962875139153972),(1128,572024230469492830),(1129,8412728716392519762056),(1130,117110606332085),(1131,4686036008453026578461),(1132,572025877857533981),(1133,8412562077158187901096),(1134,314470321470415540720478142508),(1135,101166278246535),(1136,69826370871355),(1137,4685981958661636407358),(1138,1153060607928934560),(1139,9445818456959310471328),(1140,1153045213624926367),(1141,1153054010859184288),(1142,1153045214363123869),(1143,572025877857476637),(1144,4362592287),(1145,12349341829),(1146,140752589545632),(1147,69827377725500),(1148,121504558719036),(1149,3800308533151081603113),(1150,4612235521359776063533),(1151,981897982156013608),(1152,1153060609002873020),(1153,14905446628856040955950),(1154,14295793845),(1155,122604070346814),(1156,572025879736934494),(1157,4685896367175817945126),(1158,14899536007),(1159,15101288646),(1160,6198808639032118452264),(1161,131956697530473),(1162,1080943083862237225),(1163,123707407540383),(1164,572025877857574941),(1165,12885368873),(1166,4686036008453496381469),(1167,105565197172884),(1168,92363339325480),(1169,88521222651934),(1171,1153045214429700129),(1172,123705863176220),(1173,9297969730907837808692),(1174,117107921592453),(1175,12080062505),(1176,1134992872366907446),(1177,1134992874849968189),(1179,4169256928722756567057),(1180,292766964819157021),(1181,16107995241),(1182,810733703222796349),(1183,16913301621),(1184,9445818456959444811983),(1185,15302295669),(1186,77380587588831782213746901),(1187,3726512549656988655657),(1188,1085476375002161288),(1189,981897982155915292),(1190,2150098843603716459575852614696964),(1191,1000287590675136011192318033949),(1192,69825498669118),(1193,3726535067654991265837),(1194,87421711712403),(1195,5054876281347210813476),(1196,3837386691973973729321),(1197,3837386693623241170985),(1198,572017632325591071),(1199,936862535100989575),(1200,16980287693),(1201,981897982156210240),(1202,571987942693019695),(1203,119860593524862),(1205,562996686424023069),(1206,76472675617397158074310709),(1207,138546250604604),(1208,572025879736918076),(1209,13893157023),(1211,69827176046639),(1212,139102515937308),(1213,2066283061726054572070),(1214,131949919068239),(1216,4280131070491999150116),(1217,4280131071041889673284),(1218,876638),(1219,69825297129531),(1220,15301681206),(1221,4612235521360849674285),(1222,554659404806723919120503537800),(1223,4686035980413735206944),(1224,108312969494662),(1225,4685909879624235917343),(1226,572025878662856735),(1227,1622111),(1228,778311),(1229,69826370846779),(1230,9298167939327207899284),(1231,123705862881296),(1232,1008928926910234782),(1233,4685765759487485222944),(1234,463926292258414633),(1235,1818695),(1236,1004414879975858240),(1237,463926291654434857),(1239,571992890830938160),(1240,1080983771162443888),(1241,8560316187477793636484),(1242,1044957722989609096),(1243,10671521937),(1244,563017030140862524),(1245,31435871591491361634066468),(1246,941305654743367712),(1247,71335072961461508537491620),(1248,4685765759487552249873),(1249,179225630400551),(1250,3800322043949963690031),(1251,3800281511003225767943),(1253,116559507628072),(1254,123156577296424),(1256,1085495067303846053),(1258,68010157747890537750462598),(1259,11274756136),(1260,6789217063027384287272),(1261,4685936896273862271023),(1262,463904850171043881),(1263,101167217770629),(1264,132506520821967),(1265,1153060609002873052),(1266,127557309087879),(1267,131952670482534),(1268,4685981958111477899295),(1269,1106015),(1270,572019282331623472),(1272,756691059061342248),(1273,15369732309),(1274,941314451910230064),(1275,9445818463007429894320),(1276,4280153591239049781284),(1277,1153054010859307168),(1278,3726494533608876089364),(1279,1153045214430625985),(1281,1008928925903593630),(1282,14765695109),(1283,14295867540),(1284,797172872333721656),(1285,1013430876397371487),(1286,12349415572),(1287,35061247097784547854753812),(1288,3136239257296285614109),(1289,12349415584),(1290,4280027466806761791517),(1291,15100797063),(1292,1013431976714305681),(1293,382841706145816605),(1294,12953395348),(1295,999887088877944895),(1296,2398355983548215984145),(1297,572025878461554743),(1299,3578961115065449054239),(1300,1139543212447015076),(1301,1153045214564941981),(1303,4611978785392207241236),(1304,120410818699412),(1305,16980287645),(1306,4169256928722756542481),(1307,4279937389316521828372),(1308,10738630791),(1309,6789194548878142374023),(1310,572025879736934462),(1311,2398328960301452754964),(1312,12147966099),(1313,3578961118364319547421),(1314,4686022496006085025847),(1316,120407060545683),(1317,117110136447136),(1318,15101190279),(1319,113812742635655),(1321,4611978786491785977888),(1322,981901280825409620),(1323,122056529313927),(1324,132506520756388),(1325,123709958094993),(1326,14899331207),(1327,4686022496006420889679),(1328,4280113054993776877613),(1329,727940178971584252433408524294),(1330,711647912471830561),(1331,9335137998564367016093),(1332,4612068857384821760029),(1334,1157557610485874752),(1336,463926290647785513),(1337,127558718095493),(1338,4685765759487887794205),(1339,4611978786491785797661),(1340,4685765761687112376349),(1341,123707407458452),(1342,9335137992517052792977),(1343,9335065932723052249140),(1345,139103322153141),(1346,9445818463007429730480),(1347,4685981958111276572703),(1348,4169256928723025199145),(1349,21104030036374498170841165133007650847),(1350,101166412464263),(1352,2150158270771006118243477641109550),(1353,132506990715076),(1354,4169256928723025199149),(1355,633901772974235567991572135976),(1356,262474118076930293647676858374),(1357,307041168638452088749129244700),(1358,307041168638461097597651427356),(1359,3726625139097782788116),(1360,486445391383273513),(1361,157908631861047200754963323570142096556038),(1362,8301791526421677801502),(1363,11274756149),(1364,743140671451734045),(1365,98963630661684),(1366,9445818463007429484711),(1367,2150098845719558045365482201071620),(1368,307042076661112990063823175724),(1369,7084360440965059412075),(1370,4279937392065435312148),(1371,4685765758937796517920),(1372,8191340761509778415773),(1373,68916926115772029073621128),(1374,15302197353),(1375,131952670482535),(1377,15301853289),(1378,125356406022196),(1379,17613995112394178188941906138840055814),(1381,65894058146376852752597022),(1382,131953475788852),(1383,9335047913926496157736),(1384,1157564208629399648),(1385,4279914873517609754644),(1386,9335047913926496256052),(1387,3726494533608875991045),(1388,139102919499972),(1389,1080981018557595760),(1390,132504104542374),(1391,864776894456184885),(1392,9445872497404247654562),(1393,1085495067438268552),(1394,9335061429123894853728),(1396,9335137974922786513058),(1398,38387564205356127059632169),(1399,6161784539901053427806),(1400,14765695133),(1401,9482765956958927716392),(1403,125908377272489),(1404,12148088980),(1405,125357211328576),(1406,131954281095232),(1407,572024229798092847),(1408,5497584628317693558825),(1409,127557309071495),(1410,4685981960860659621933),(1411,1013431976714281105),(1412,4685765761687112515631),(1413,8302021238599640678559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc3ce834f022d 0xdf61b486d8822f 0x45c3db8a710f81 0x1aac51987d2883b) (w 0x107620e8754888b 0x135c481802d06dd 0x16ac44a880f09b2 0xb3c166844486df)) (q (w 0x259c3e28ae2888b 0x10d421b847306ee 0x10d2268c70712c2 0xddc204896707e6) (w 0x13661d183a507a2 0x8c412e85150675 0xe04277854b0b02 0x134c2dd852309b2))) (q (q (w 0x28426887d30bda 0x27141b784450b7a 0x1d5427d84cd04ce 0xabc038876b0f82) (w 0xcc414984b50f96 0x45c3db843f0f3a 0x45e20e87230a22 0x1b2c15e813701f1)) (q (w 0x1f1421e84b10512 0xaac3b583f312ce 0x24143fe83710862 0x1c1c08b873d019a) (w 0xd3c3ce83310526 0xa5419a40cd887e 0x288207cc2d5061a 0x19c37141178266)))) (q (q (q (w 0x108a018c031016a 0xe1c00b433187d6 0xf4c3f3434f8f8a 0x10d21b7c44b07d6) (w 0x10ac22984631046 0x107623687e687e7 0x2342211c0bd01b1 0x18f431286470b6a)) (q (w 0x7ac31144d18c76 0x29fc47387e683d7 0x1f9a26cc20d11d6 0x1294273c40b082e) (w 0x131a280c4c50996 0xe0442c451591f2 0x1c2428185418e6e 0x1ccc46787250d66))) (q (q (w 0x20bc4c589ec8b0f 0xc6424f84a102c6 0xf2448485870642 0x1ca42d7859b102a) (w 0x1ccc38485030e6a 0x1cea2c3c739119e 0x10722c3c58701fa 0xdee28088eb06f6)) (q (w 0x157a20ec5e902c2 0x106c4fb857f04a2 0x23ac22985bf0a46 0xcac2d788450a02) (w 0x10740f685e9096a 0xb9448041ed8b0e 0x1fc44f18a7f0816 0x15842f481ed0e76))))) (q (q (q (q (w 0x7b636984cf0b0e 0x404235831908ad 0x83c18083e30ffe 0x110440a88110ff6) (w 0x102c273854b0abe 0x14bc29885890b02 0xaf42e185c10a46 0x16bc25a87350e52)) (q (w 0x27ea180c7330e76 0xd5418187dd092e 0x1cc418085e902c2 0x250c07e873b0bd2) (w 0x1ccc384850303da 0x155c022865e8603 0x26941a281790dee 0xacc39281a10d1a))) (q (q (w 0x1b4c180823104ae 0x1c2428183490e6a 0x7b44a187310e66 0x1ce40b78724808b) (w 0x1c240f68731008a 0x7dc4fc40458e66 0x7b62ce852913da 0xace1c083610e65)) (q (w 0x1cba180c4d10111 0x1e944804355887e 0x21141bd425184a2 0xdbc21e437b8e5e) (w 0xefa235c39f083b 0x1f9c3a084d1818a 0xe2c4f086d30826 0xdd405689f308d6)))) (q (q (q (w 0x2b34281870915ee 0x11ae56284f70e66 0x2b32273c7df0d65 0xfa420e45018836) (w 0x14a621f872c883b 0x107453f872f15aa 0x14041aa872c883b 0xd3c21e450188d6)) (q (w 0x161e1e9836f0da6 0x13422c4c93d1271 0xe2c1c78437016a 0x1cb421e85870da6) (w 0x2052268c36f087e 0x1cf42c3c31f119e 0x16fe39288590d66 0x1cf43ba822f0e61))) (q (q (w 0x1a4c2df838f0726 0x101c39c87e708e2 0x1cbc25e84bf13f6 0xdbc39a872909a2) (w 0x140420e873b07a6 0x107618685da86df 0x118c2cd87ed0e79 0x100c43d44bd85aa)) (q (w 0x13464308738897f 0x133429345018e66 0x242a293c7310e66 0x149a2dfc92f0342) (w 0x149e06f816504b6 0xaf42e885750ba5 0x1fdc3ee877b0e76 0x16fc38485270526)))))) (q (q (q (q (q (w 0x4c418f8501083e 0x1294257872f0d66 0xe6423589430fce 0x208c1b483710736) (w 0x10cc39e87250182 0x1ccc24b83eb086a 0x10ac1b789f3087a 0xe9428884d08733)) (q (w 0xe6e39980710732 0x1362268c31f0876 0x1244e345018296 0x15d624a83548a4f) (w 0x11ac3968ac5159a 0x12bc25887e68bc3 0x185e27b803e8bdb 0x18be397874f0419))) (q (q (w 0x11fc369834f0f11 0x2aac397862f0122 0x2b3456285390c2e 0x11ac396843f0bc2) (w 0x2443f78a7e8bc3 0x27cc1b78af68123 0x246048872f0a52 0x2b52128c5e504a1)) (q (w 0xfa30bc9f313c2 0xfe28585390122 0x15d2048c54b0111 0xfe30b872d007e) (w 0x1cb43f3840706a9 0x1c9a2bac36f13e6 0xc41d0461781fa 0xd5439680ad06ea)))) (q (q (q (w 0xeec2ba83870c2e 0x4ec39240318762 0x14a456a89f28277 0xc630b872f0062) (w 0xd5601f88cf0e79 0x1aca1ddc38109dd 0x296c24b84ab150e 0x1cf439c80310cee)) (q (w 0x14a601f873314fe 0x27022bac14b1171 0x1cf42ba86b30f1a 0x1ce4294824514fe) (w 0x9144fa8031007e 0xc42f087ef0a52 0xc61aa803f0e72 0xd3c0ea80670741))) (q (q (w 0x11cc3a0836f018a 0x27cc056896106ea 0xc4397843f0e5a 0xc601f87390da6) (w 0xc439882b3132d 0xc41598730807f 0xfc0e887248567 0xfe39e8561119e)) (q (w 0x17b421e41d18c2e 0x1344346870886ab 0x1ccc467843d0e4a 0x12742b080310e62) (w 0x1cbc21f872d0e7a 0x2d4371452983a2 0x185e50284350aeb 0x14a41c3838b15aa))))) (q (q (q (q (w 0x744397843f0e5a 0xace159873c83a3 0x4ec38487f71425 0x1cf42f081490e66) (w 0x744359803f0e4e 0xec4501403f8566 0x106c53f84c08277 0xfc39c872f0e9e)) (q (w 0x10fc30b872c83a3 0xacc56a872c8567 0x7441c58387087e 0xd2221dc3870876) (w 0xaf4359877b0f12 0x7442ea87270956 0xec429f80fd08fe 0x1d3c26c812b0876))) (q (q (w 0x746397803f0e72 0x8c431f80910b09 0x2463bd83fd0582 0xfc3a785010e71) (w 0x23446942c18e5e 0x19dc4c183f906d2 0x24408b85230ae2 0x268c16086b30626)) (q (w 0x1ccc0b084cd0e4e 0x1a4c28887090692 0x9fc23d848301ea 0x7443f383df0952) (w 0x250c39885e10e6a 0x106c317843b0062 0x1ce43a784d90256 0x23639e872f007e)))) (q (q (q (w 0x2462df839b0e11 0x1c94384831f0b7d 0x1acc4f287330a22 0xd544cb83990566) (w 0x10fc396896115aa 0x1cf421d803f0e72 0x10ec21e408d811a 0x14441cd80f483a3)) (q (w 0x10ec39985bf0e12 0xfc39c84090762 0xc4392831f092e 0x74425886b30e7a) (w 0xabc46f4031811a 0x1a4c0aa88de807f 0x134439e408d855e 0x33c0288a5d092e))) (q (q (w 0xfc0a486b301ba 0x4415780650e4a 0xfe04681010032 0x2a32028c15501bd) (w 0xdbc262408d855e 0x22fc39240cf8992 0x1acc24e87330a9a 0xcac422873d0292)) (q (w 0x21b439c408d811a 0xfc03282af011a 0x1acc18f8090807f 0x125c1b8873d0bda) (w 0xe64399843d0742 0x2361c5872500ce 0x24601889070e75 0xe8207ac0311255))))))) (q (q (q (q (q (q (w 0xddc1b7846d069e 0xd3a0e8c6d3140a 0x1b8c05a843d07e2 0x1cbc40986d303a2) (w 0xc7c04880f5093a 0xe5c022872e83a3 0xd1c21e849d0e4e 0x1c4384892f0b7e)) (q (w 0xc7c048873303a2 0x246062892c808b 0x13cc1c08a0706a9 0x2d40d08731099a) (w 0x1c2437187330e82 0x1acc046807100d6 0x1cf20e8c72508d6 0x1c940e8808d008a))) (q (q (w 0x7462c48692808b 0x31405a808d0dc5 0xace018873a811b 0x10cc160c3751285) (w 0xd562cd873b15aa 0x89c1b7c3bb0879 0x89e3998739119e 0x68426f850d0e11)) (q (w 0x163423584f30582 0x166c39d85390e66 0x89c21e83811286 0x1cf42c5858d0e4a) (w 0x228c359422788d6 0x1c9411384970962 0x89e39e858b06aa 0x1c9439e831f01e9)))) (q (q (q (w 0x31401f86e281eb 0xffc06e87090e4e 0x114149892f0f1a 0xb063fb87f8807f) (w 0x23406c43558e4e 0x1cec51187270292 0x125c07a86b30062 0x23639e8725008a)) (q (w 0x1b8c1458053143d 0x13cc06280b50b2a 0xd540a481a101b2 0x1b921b8c3810e4e) (w 0xcd419981390462 0xdde44982d50e5e 0xe5e3498823106d 0x1242029c05306ee))) (q (q (w 0x10d451880e90296 0x2d404f80d9140e 0x114c0a0886e86ef 0x1b8c0628a0501b2) (w 0x16e42d7805306ee 0xdc4159830d0856 0x89c01f8725008a 0x1ccc21e846b0e7a)) (q (w 0x17a41bd403f811a 0x215a029c72f0e4e 0x11ec2e8408d8182 0x24e439d82bd0e9e) (w 0x14c046869303a2 0x1acc07a849d0e5e 0x1cf40228725007e 0x7a4359403f8ac2))))) (q (q (q (q (w 0x2340e8872480a7 0x2654397408d808a 0x23639e8313011a 0x1cbc255814b019d) (w 0x2343598397097a 0x114215832b0bd6 0x1cda046c5b9007e 0x233c07acaed1332)) (q (w 0x1ce402283550e66 0x1cf40468725007e 0x161c359404588d6 0xfc39e8725008a) (w 0x1264228403f8566 0x11d408640458866 0x4360fc8338811b 0x3ba0e4c59b0391))) (q (q (w 0x153417e41d1861a 0x1644293822a844f 0x16f405185c30b8e 0xa64133859b09fe) (w 0x1cac3e7435585b6 0xdde185875286e3 0xdee3ad82d50d39 0xa220eac1d50cd5)) (q (w 0x1afa0c7c18f05f2 0x221a17cc6810266 0x85c2b283e70886 0x25bc19985dd0bb6) (w 0x16bc15483cf0b72 0x85e2cd82cf0fda 0xe9a1cbc23f0829 0x164c43f43998826)))) (q (q (q (w 0x15641e788848737 0x16bc2cd88f70b82 0x166c2d785c30886 0xec640a87dd07ce) (w 0xb4c19981fb0b81 0xfc655f89e68777 0x1ca1fcc47b15c9 0x53c0b9407382a6)) (q (w 0x5ce2d2860a829f 0x2b8221dc5e51201 0xa5c2f8446b8bca 0xa8615083bc8933) (w 0xbca1dec5170a6d 0x146433242f38b4e 0xb962f282e4897b 0x251a0bcc4fd02f1))) (q (q (w 0xa6c0e84297852e 0x130614d894e83a3 0x7ca10bc2a3042d 0x141411741f389fa) (w 0x13460038604845f 0x216a115c5a70455 0x13ec36044f38a36 0x13ec3da44fd8d86)) (q (w 0x13fc36345018f7e 0x5844fd451b8d86 0x145c55945298bd2 0x14de22681248a2f) (w 0x3a42acc01703a9 0x7fc44a456581d6 0x7fe2cd82d90392 0x44e24182fb0225)))))) (q (q (q (q (q (w 0x22522b8c97b0375 0x4e4510458582fa 0x106620c88908b0f 0x56424184a51431) (w 0x103620684188b17 0x1154327823d0809 0x154c4be8625105e 0x261c2ee85df0b6a)) (q (w 0x22c25a87b90ef2 0x1f0436183130f7a 0x1d8403b87ad1276 0x12ac44883c50bce) (w 0x130c26584970952 0x120c53e858b081a 0x55c378407782b2 0xa8c099877a8117))) (q (q (w 0x22c15e82f50ec2 0x1a0c25586c30f82 0x28ac41a873300ee 0x55c0e6408b8906) (w 0x120c106808b1122 0x1d2c14e88888117 0x1f042f187bd048a 0x1a0c2f387610266)) (q (w 0x21620acc08b00ee 0x2264261889107d2 0x120c0ac86c3028a 0x12a42528890839b) (w 0x1ddc39941cd839a 0x4cc44483490546 0x9143e084ab0d86 0x179c3b085e30f7a)))) (q (q (q (w 0x1de03b86830116 0x56436181450a41 0x7fa03bc1cd00ee 0x29241b3408b8532) (w 0x2ae20acc34f0716 0x1ac21141cd8282 0xfa61f7807883ff 0x167c49f80ad0f35)) (q (w 0x1016290834e87df 0x3ae075847108a1 0x1ea2206c46d13e5 0x2cc3334419887e) (w 0x90c02f44238186 0x124a02fc1bd0376 0xb44407445580d6 0xb4614c85a1112a))) (q (q (w 0x1efa249c43f0f35 0x21da2c5c7210a06 0xc2c2c3868702be 0x1da43a982930e42) (w 0x31c4db458d8556 0x1aa418685868b83 0x1a1c21a847d0fa6 0x1da43a982930b82)) (q (w 0x31c15687210556 0xab4063858c8b83 0x11f435485c10d92 0x18aa2c6c7a90ffa) (w 0x31c53d45c1934e 0x225a2e3c58d0f52 0xc4c08b458d8b1a 0x57c3b486870bc3))))) (q (q (q (q (w 0xd243e9858d02c2 0x171c36487a90e42 0x26721a4c0c715f2 0x115404f80f101d2) (w 0xd2425a80c701b2 0x3bc43b86868b1b 0x1da42c686c90616 0x225c14987530556)) (q (w 0xd240638a4b0e42 0x34c0bf85fc8b1b 0xa4442584c101a2 0x3bc34381530d52) (w 0x1c841bb87530342 0x2be41b487b50f7e 0x1f1c48283ef015a 0x4ac1a480c70f0e))) (q (q (w 0x28341eb845481df 0x3ba0bfc0c701ba 0xaac3b482930b16 0x1b242c6817f055a) (w 0x1c842c5862a81df 0xe043df817f055a 0x1f4c225843d0ea6 0x5243b487fd133a)) (q (w 0x31c2c680ef0282 0x124c077c349096a 0xc4c14e893682ff 0x5843e986870ed2) (w 0x4843d486c902be 0x7143e78809087e 0x1c40c586cd0a22 0x1d4c21e8a130256)))) (q (q (q (w 0xab405986670716 0xa0c06180ef0f36 0x1ea2090caf9055a 0x24e43b441c582fe) (w 0x1aa40bf87a902c2 0xab43a98a13017e 0x1062090c121057a 0x284c09086c90296)) (q (w 0x2be4077879b055a 0xa0e31587be8243 0xd2648581a10f7d 0xc341c5843d092e) (w 0xa4c3a982ab0ed2 0x1f4c09087210eae 0x10f41c0828286ef 0xa7c2c58349092e))) (q (q (w 0x1f4c18681210e42 0x38443984548507 0x1da415583770846 0x1062141c7530506) (w 0x222411f868702be 0xd26364812b0fa6 0xd221bbc30b022d 0x1f640bf87a90296)) (q (w 0x1c84077879b0ed2 0x712077c1210506 0x3be14180ef02c2 0x260a090c8e103d5) (w 0x1f7a0bfc59d09f6 0x142c55d41c59416 0xfe01f872c83d7 0xa0e2988a610391)))))))) (q (q (q (q (q (q (q (w 0x105201fc43f007d 0x57443e4349848a 0xfe01f872e87af 0x15ea1f7c6210c69) (w 0x10f420ac38b00de 0xb7e2d182de8833 0x14e24b84ab00a5 0x2182211c0b10dc5)) (q (w 0xaca22ac8e31332 0x1c9c34987250b12 0xfc0ab814b0d66 0xc343c683348983) (w 0x15ee49e873d0e4a 0x1f9c03a857501b1 0x20c03f803f1616 0x1d446c872c80eb))) (q (q (w 0x10842b7806d115a 0x4bc09c86b30cee 0x1cf401f893d0af6 0x178c26c40758d26) (w 0x7fc211407f807e 0x1e24038838b01b2 0x1fc39d8075007e 0x1cca03ac7270982)) (q (w 0x14c21e838101fe 0xc439d803f0e4a 0x1c9c03a87090e7a 0x1d628185c080a7) (w 0x1c94041c4ab09cd 0x1cec2f480cf092e 0xcac422873d00fe 0x14e01f84b500a6)))) (q (q (q (w 0x1fe1858133126d 0x1c9421e84970105 0x20e159873d007e 0x1cdc38487f7122d) (w 0x2054186831f0d66 0xfc39280310e76 0x233c39980830702 0xc60298acd0e7a)) (q (w 0xbbc12888db04ad 0x178c42e403f84b6 0x20e0cd857080a7 0x16f2067c2e50b9d) (w 0x4e605480ff85b6 0xc212bc3e309dd 0xe6c2ed42b385de 0x1e6a172c30d0342))) (q (q (w 0x1b4158439b88be 0x22ea036c0d901b6 0xfc1ac442388ea 0x12941e0403f85de) (w 0xbbe47a84c50996 0xc94193853d07d9 0x129c0754325867e 0x694109822281d7)) (q (w 0xc9e18e821b0aae 0x155c0d289650445 0x1eca0d2c31d0436 0x18dc056871f0b0a) (w 0xd0c10dc2990b42 0x1f9436342238292 0x16bc4dc87990446 0x287438f42238f9e))))) (q (q (q (q (w 0x88e11187d0867f 0x16843e181f30f79 0x30413d871f0532 0x88c16d86a702aa) (w 0x30405687b30f9e 0x1f3c11182db0d4e 0x88e21f879883e7 0x19c0ea41f383e6)) (q (w 0xcfa13dc1ff01b2 0x10dc3d983690db2 0x16f219fc7bd015a 0x10c43d9817f103e) (w 0x2843de836906ea 0xe841f589b086b3 0xe2c21e835915b2 0x258419f8adb00ce))) (q (q (w 0x7ce0f9843f0f32 0x12043cc88ef0d4d 0x1a9a19fc2ef08f2 0x11b423887990272) (w 0xbbc19f89b106b3 0x752177c7cf070e 0xd340ff833f8162 0x1e6456d84388783)) (q (w 0xe3c1e086a70272 0x12941ac84c3072a 0x3f43e7838b02c2 0x1e6456d821a86b3) (w 0x1b1a10dc2db0272 0x148424b84ab0fbe 0xd641a7821b0d4e 0xe2c3e787d105de)))) (q (q (q (w 0x1e9c0b0808501fa 0x1f44091843c8437 0x3f442c86c70f9e 0x7ce0f987a70436) (w 0x75210dc479043d 0x87e4ef88730eae 0xbbe01882ab02c2 0xbba1acc389073d)) (q (w 0x52410f42ef83e6 0x7cc1c4c0310556 0xf06155821e871f 0x70c11144318062) (w 0xbbc0f980310f4e 0xa2c0d087bc83e7 0x1f4418f849d115e 0x1b1c0f9871f053e))) (q (q (w 0x1d4417787a7071e 0x88e16d81c883e7 0xbbe18c8321105d 0xc8622e84630d39) (w 0x97a1c7c0cd0f55 0x18cc191425f88c2 0x164c15444398c3e 0x129e169862888bf)) (q (w 0x223222fc45f04ed 0x5a260c5250b46 0xfa226cc48108e2 0x168c3c843e98836) (w 0x122c52a44e78b4a 0x2ec144447788ee 0x14942d188aa8177 0x134602384d08adf)))))) (q (q (q (q (q (w 0xc340c888a104f2 0x15c614a85ad04ce 0x99c14684d10515 0x9e40698ac689a3) (w 0x1c2b8819104ea 0x15d614a85ad04ce 0x966133829b04b1 0xc22bdc5a7059e)) (q (w 0xb641fa4285850a 0xfd605280ab000e 0x14942dd84d30981 0x134e186857a8983) (w 0x136626c852b06cd 0x1c342bdc9110e41 0x156600e85588b0b 0x1626240852b08e2))) (q (q (w 0x58a2acc0210ab1 0xafc54c41638aa2 0x11cc24285588b17 0x114404e83648b1b) (w 0x1562228c433140a 0x40c13b45a38822 0x99c14a80f90fda 0x81207cc2d50b4e)) (q (w 0x169c2dd8277085a 0xc02081c525062e 0x133424d81e508c2 0x7962a685af09f2) (w 0x131420884a511fd 0x10d2102c8f50996 0x3ca022c473008a 0xbb401840f3895e)))) (q (q (q (w 0xc06060887485db 0x281218bc43f0e26 0x1f7439043db87b6 0x13242658a97092e) (w 0x106c04d86b1063e 0x58438587230bd2 0x10440b088ea8823 0x27844e544118bd2)) (q (w 0x10b62088715157a 0xc2230c4111399 0x1c2c2e8843504c2 0x1f743908af31066) (w 0x1c4c39185610656 0x132e18f870a84c3 0x127422984f984c2 0x16ee39184110e2a))) (q (q (w 0x135401783c707dd 0x4c429184b709ae 0x2bcc2448691019e 0x254413087210b22) (w 0x1c6c38787dd0bba 0xf7c2b0832b0d9e 0x167424e87130812 0x1c8c2088715085a)) (q (w 0x278438b85bb0996 0x33e23087130e46 0x1ac4130c38712e5 0x13e2067c0cf078f) (w 0x1c8c2088715093a 0x10b63f2870a87df 0x33c1f78acf0e42 0x1c4c39184110e2a))))) (q (q (q (q (w 0xfbe2088715087e 0xd4e1ab8ae906a5 0xc43fb865313b1 0x1ea1abc1490656) (w 0x50c211808d05e2 0x2064228407b876a 0x10d447f84af011b 0x1b3c3908acf12c2)) (q (w 0x192c34841438e26 0x50c1ab872315e2 0x1c5406783ef0d62 0xbc623087130822) (w 0x50c1ab864b0e45 0x1c5406783ef0d62 0x23fa1dac4610822 0xed4348831708ea))) (q (q (w 0x33c230871305e2 0x2bc2067c4110e2a 0x30443a88ff08ea 0xf1c216872285e3) (w 0xd5438c42f185e2 0x33c38f870f06ae 0xbc6178869108c6 0x20343ab878501b5)) (q (w 0xbc6195814905e2 0x1c8c178842d0d61 0x1c8c51e871885e3 0x285c358831f0e3e) (w 0xbc438a80cf0e46 0x3b447f43178e16 0x28142a4810f0c9a 0x88c22982bd0d22)))) (q (q (q (w 0x1c5c292889f0392 0xf0410d80ad0062 0x1c8c18b81610f0a 0xbc438a80cf0e3e) (w 0x9fc10688fe81db 0x1c844b0847b0bce 0x1e1421a410f81da 0x154c0d5827c8437)) (q (w 0x257448584f310c2 0x86c020870b063e 0x50c358849d0bea 0x43c38a871b0e1e) (w 0x27cc38b859d086a 0x1c7c4eb842b01da 0x26d20a1c723019e 0xe1c033838d0a26))) (q (q (w 0x10d40a18785019e 0x218438c414393e6 0x1c2c358849d063e 0x1c8c067871f04c2) (w 0x50c567810f0e2a 0x293a076c0ed0e42 0xfc4076410f870e 0x33c1f840ed819e)) (q (w 0x6ae2c288d68287 0x23ac47f847f11cd 0x9f62d388b68437 0x23fa05fc0bf0061) (w 0x25dc2b6427f8962 0xaac01842f18aa6 0x5c01081828557 0x61c0184183803a))))))) (q (q (q (q (q (q (w 0xa1e1438030830f 0xc2171c2e30061 0xa2401840c7818e 0xa0614080308513) (w 0xc2064c0c90061 0x30c01840b38166 0xab615680308187 0xc20c4c1890061)) (q (w 0xba401842e785ce 0x62e0c5803085d3 0x64a158c2710561 0x9c40cb419384e2) (w 0xbee17d8030832f 0xc218bc7fd0061 0x2414018435790d6 0xf063d88030876b))) (q (q (w 0xc205bc0b70061 0x290401843c79066 0x1046541803087df 0xc20b3c1670061) (w 0xd2c01840338066 0x70e0e180308697 0x2152211c8730061 0x1f34018442d84e2)) (q (w 0xbde17b803088a3 0xc226ac2710a85 0x81c01844d7937e 0x13ce4298030840f) (w 0xc227cc5450061 0x9c448f410b8216 0xb2616480308a87 0x16fa2a2c8d50061)))) (q (q (q (w 0x9c428b45bb84e2 0x63e0c780308a2f 0xc2089c1130061 0xfc01840ef81de) (w 0x87e10f8030807f 0xc2036c27100d9 0xb7401840bb8176 0xc6065803084e3)) (q (w 0xe92065c2671179 0x106c2f4882903d6 0x127c17741eb82c2 0xc6c31342dd8942) (w 0x17f430680d5062a 0xc643ff400f801e 0x5dc13942ef88ae 0xad44bb8a90862b))) (q (q (w 0x72452f856b0b62 0x166c1e48811102a 0x5c565431b8b5e 0x101c2d145b1803a) (w 0x20bc1b5856e880f 0x5ce292817308ae 0x3ea173c2e70511 0xb0c25340fb889a)) (q (w 0x117e2d3845e889b 0x1294379808d0869 0x23640987ef1122 0xe2c3f7890f0039) (w 0x542198365094f 0x204c0468a05016a 0x16bc5454015886a 0x11b43f78020811b))))) (q (q (q (q (w 0x1d9a2b7c01508f2 0xb6c1da45a383e6 0x166c4b385af0b86 0x5c413894b06ca) (w 0x15bc3f7801d02d6 0x11ec236847908fa 0xd3a00ac01508a6 0x2ada0b5c46f08fe)) (q (w 0x17a404d446d847e 0x116c214409b8836 0x10a647b88150fba 0x23da22dc4530fd9) (w 0x10a616a842908d2 0x11a6145859512b1 0x10c442381e50f39 0xcac3b687950f32))) (q (q (w 0xe2c4d941e58f22 0x14440ef81890cae 0x1c413881e504b6 0x1f7c3ce41e58556) (w 0x1fe421e86bd092e 0x1d1415580670716 0x11ec0b3803288f7 0x543a2447b8556)) (q (w 0x16fe07e87468adf 0x23d447280810ab1 0x1cfc2df87528103 0x258a2dfc311063a) (w 0x170636d834f15c6 0xa3a234c1a108d1 0x2a4a0cfc19f01a6 0xeca147c3730a76)))) (q (q (q (w 0x6b229dc0bd0162 0x27f4407826904d6 0x70402e805b0c06 0x228202ec17d0a0e) (w 0x94c3bf41ad8342 0x249a0e0c5e506a6 0xd0c06d425388a6 0x874110889a84d7)) (q (w 0x34400742218532 0xd4e06080ac8687 0xb3c37d847d0f51 0x171e1e9849088fb) (w 0x9f22a3c3d50a8d 0x156213ec2db08c6 0x103423c800512be 0x75403389f306ea))) (q (q (w 0x171a002c2390e82 0x10f41d0858d0896 0x14033838b021e 0x27cc11c874103aa) (w 0xd9a002c37506a6 0x10361d3839f00ce 0x142c033838b0745 0x1352225c375000a)) (q (w 0xefc1d1849100e2 0xf4c20d844b06ce 0x8e4002850b081a 0x1d041da835313e6) (w 0xd62002c375010a 0x2c0a1a9c01d0812 0x2af21a9c3530826 0x12bc13f4359800a)))))) (q (q (q (q (q (w 0xdd624e85f484ff 0x1c34318883b0a85 0x192c34880c101da 0xf4e00a87150e46) (w 0x1ac452b80b71321 0xa2440d87e5092e 0x1c8c2d787ed057a 0x1c8c3f2883a881b)) (q (w 0x166c080870b081a 0x5438a83f3076a 0x103638683d3018e 0x10342c287ed0e45) (w 0xf4c1f9859b0b72 0xf4e07680150e2a 0x2b3a1f9c5a1141d 0x10361e9872104c2))) (q (q (w 0x22244a88567096d 0xed438c836902fe 0x1ac42e28313093a 0x1c8c0028717081a) (w 0x2b3c34883df027a 0x1c3c4eb84530912 0xf4c39080150e2a 0xc5a206c0ed0e1a)) (q (w 0x1c3400a87150b8a 0x1a42076c40d01da 0xf4c39080ed1466 0x20643c240ed8e46) (w 0x10d407686b104fe 0xf4c3908961081a 0x1c4c07e89cc81db 0x24842ef427f81da)))) (q (q (q (w 0x12c0d443d38a9a 0x6a615f8ad28097 0x8f42b582010665 0x9fc1e9870c8667) (w 0x1f72206c9090e42 0x3b44e5444b9242 0x118c427871488c7 0x1c7c22587210a72)) (q (w 0x1184386444b881a 0x103438f844b08f3 0x103639180ed0e26 0x1c82225c3110c91) (w 0x2252248c5af01fa 0x216435841f783ee 0x1036206871889ab 0x4a22acc4270b31))) (q (q (w 0xbc62a682f10dba 0x130a086c10d0669 0x1c5424b841b02ae 0x1c4c233869108ba) (w 0x15944ea456781da 0x285c0a2852111fe 0x2c1c1ef84a10d62 0xbba1efc40d092e)) (q (w 0x14b41ef87ff0faa 0x1c7c2a6831b147a 0x119c38a86910ace 0x1c6c22e84650886) (w 0x3b4389840d0e1e 0x1c2a177c5af0e32 0x73434843df863a 0x8c41a887f706aa))))) (q (q (q (q (w 0x22e41fd84070ada 0x1c3c3868aa50646 0x18cc1818561092e 0x1ac438a871b0c3e) (w 0x12841d741cd9242 0x19140e68323893e 0xad41ef86270c52 0x1c6c2a683c9147a)) (q (w 0x170c10082bd0e1e 0x1c4c2cf889f0b5e 0x8c44e041cd81da 0x152c58385830cea) (w 0xc4c38a88150836 0x1c3424b89d7093a 0x10fc2514351819e 0xea41aac3ad0caa))) (q (q (w 0x16cc38d85330c3e 0x167c38f80cf0e1a 0xd4457f80ed0e26 0x142c067870d0b0a) (w 0x80429181cd0e3e 0x16bc17785c3113e 0x167c20684cf0b72 0x73638c80ed0e26)) (q (w 0x3b4389858f1399 0x4a2100c1cd0e42 0x176c471863b1386 0x2c1419683e10c3e) (w 0x148c4f68569046e 0xaf438d88e10ba6 0x222177c71f0a9a 0x176c30f85910c76)))) (q (q (q (w 0x844094432d9336 0x3f438a435192ee 0x187c31682470806 0xf841a8832d056a) (w 0x1c6c4f6856903f2 0xad6386854d0e42 0x148c2ea85e71399 0x1c7c177870d056a)) (q (w 0x1c4c20682bd0402 0x734390871901da 0x187c1aa83bc8403 0x8e011870a856b) (w 0x1c54177caa51171 0x15a412383fb0806 0x187c15a862d13da 0x1c4c2a686b10046))) (q (q (w 0xcb4490871b01da 0xef2123c54d0e36 0xea41f085690046 0x1ac2011c54d048e) (w 0x22e443c824785de 0x201c1fd843f0e2a 0x1c4c2a686b103f6 0x27320fdc9d701da)) (q (w 0x15a458283fb048e 0x1534076871303f6 0x111c2df85da83f7 0x27b41e5865d087e) (w 0x8c178835107c2 0x1c4c387854d03f6 0x178c402402381da 0x8c38f89cd03f7))))))))) (q (q (q (q (q (q (q (q (w 0x103424b84cf0402 0x1c8407687130e32 0x2ac411b4023839a 0xc4c199832d05e2) (w 0x132c2ed42018a9a 0x1534100870d0922 0x128438a81fb0e3e 0x1c84011849d093e)) (q (w 0x1c3c4eb871b039a 0x1c642068497099e 0x1dec0ab85848047 0x7ec20d84c30256) (w 0x125c4eb849d0e2a 0x50c38683f1081a 0x16142fc41cd8046 0x22e42d781450d22))) (q (q (w 0x1c4c0fd841b0e42 0x73435889cd01da 0x1c4c01183f10286 0x1c8c206849701da) (w 0x226c02387ea8047 0x120423888fe808f 0x50e23187150046 0x1c4c2cf845b0045)) (q (w 0x1614390872301da 0x8063f788fe839b 0x1c54011847f08de 0x25ac218402388c6) (w 0x1a440e6846102c2 0x1c54076871313ae 0x8e011872108c6 0x1c5401187ef0285)))) (q (q (q (w 0x11c4100402388c6 0xa0c04641438902 0x178c38687210626 0xd842fa871f019e) (w 0x1ac447f83c5157a 0x130c45c8497094a 0x16a43878381072a 0x8142a480ed0e26)) (q (w 0x1c640118717099a 0x2184194871e839b 0x1c2c18f87dd0e42 0x216421e86b1092e) (w 0x36438c8723039a 0x7360a1815713e2 0x178c38681e90e41 0x1c8c24b8513019e))) (q (q (w 0x285c4d9843d0d62 0x734008838b00ce 0x3b40ab8143040a 0x118c38a41438046) (w 0x156c04441438286 0x244a044c63b0cc2 0x83410d41cd8046 0x10bc2cb8a1083d3)) (q (w 0x1fbc42f88fe8403 0x275c3bd82bd041a 0x83425686b10256 0x7a6067870d03d2) (w 0x16a40f481ab0e41 0x3b438980230e2e 0x1c8c06781430d22 0x33e0768713139a))))) (q (q (q (q (w 0x6ae07684790e25 0x1c842bd88d90e45 0x1a4407687130bc6 0x27340d580cf0286) (w 0x482067c0ed0e26 0x56c1b0854d07c6 0x1c6c26683d303da 0x1c7c011871713ae)) (q (w 0x1352076c0cf039a 0xd840768381025e 0x1a4401187170e32 0x1c54067871f0286) (w 0x1c82076c72308c6 0x8c38b822f04fe 0x1c34391871b0e1e 0x1a44067871f01da))) (q (q (w 0x11fc41f40238286 0x3b61578022819f 0x1c13385a1111d 0xb3c0814121853a) (w 0x50e45885c28207 0x21220adc30d042d 0xe6c35441ab855e 0x114c43841cd8642)) (q (w 0x8162d5889483d3 0x81a100c0a90401 0x81e15581c3000a 0xbb417180fb07dd) (w 0xc5c085828506ca 0x31c1558107076a 0x30c15580dc8217 0x77e0ef8022842f)))) (q (q (q (w 0x1a6a10bc06b042d 0x19a44fd809b024e 0x108c07781d50bd2 0x49e155816101fa) (w 0x1b7a10dc2b30509 0x85c09382ab0846 0xaf43f687aa846f 0x8dc3f18467050a)) (q (w 0x86c077878f0b3e 0x81c09386df0166 0x1d1a093c2ab042e 0x200421e84970fbe) (w 0x12341e342178716 0x1e8211bc43d0276 0xe2c21e849710c2 0xdfc087898c848f))) (q (q (w 0x19c1c5801109e6 0x1d1c18f824684ff 0xe2c11b85e50f4e 0xcac426821701de) (w 0xe8210bc8010292 0x1eaa11bc3d907aa 0x81e1038127042e 0x8a10bc2ab0ead)) (q (w 0x81c10b418b8316 0x1f7c3554207824e 0x1d5a10bc68b0d2a 0x49c10382ab02c2) (w 0x81e048810a824f 0x19ba123c43f0f25 0xe240f987e50486 0x1f940664243922a)))))) (q (q (q (q (q (w 0xabe21f86bc8507 0x59a121c2430506 0x81c1218107087e 0x8c155806700de) (w 0x108c36b4107824e 0x1b0a103c2ab0292 0x81c3e082438fca 0x8c1a2806b00ce)) (q (w 0x41e093810700b2 0x1d12103c0b3050d 0x1ac0858283887e 0x41e093810700ce) (w 0x142c24b89bd0749 0x59c1c5847b087a 0xc843fc83d7026a 0xd5c15580dd018e))) (q (q (w 0x42c25f81f28217 0x125c21f88230cfe 0xc840428831087a 0x37406180c70166) (w 0x49c155835707ae 0x10fc0934107820e 0xfe2f2803e8217 0x86e15580b30435)) (q (w 0x1e4a143c2ab0a89 0xc7c14f890b0342 0x52435e8745093a 0xacc143879d0046) (w 0xaac01f8430850f 0x49c143801f803e 0xfe085810701de 0x114421f81e50f25)))) (q (q (q (w 0x41e03880850386 0x11440c488311365 0x1c428880850356 0xfc0e182ab04e2) (w 0x7961558a0c8217 0x20c413f813b0879 0x7940ae80c303aa 0xcac00f80710582)) (q (w 0x2140e181b50556 0x3ba00fc4b50436 0xfc085801f020e 0x2cc142401f824e) (w 0x1860ae8060807f 0x1a02083c24d1475 0x4d435f869f025a 0x49e002878e8217))) (q (q (w 0x27fa032c0650045 0x1732096c481082e 0x50c3b94135928a 0x143a441438b4e) (w 0x174468853482bb 0x27f438e83cd0b26 0x8c55386d90cfa 0x78c1078197020e)) (q (w 0xd4a02ec01f000e 0x11ac28884730012 0x6c40a681f30387 0x17404388090332) (w 0x1d3432585f50ea6 0x1a543a580dd0142 0x144c4815d0346 0x7c24e8831087a))))) (q (q (q (q (w 0x1fe435a80610cf2 0x1a6c06f81610e8e 0x41a0a6c3ff010a 0x41e00f81e3032e) (w 0x8a0a6c14d0ea9 0x3fc3d4419783b6 0x8c083808683b7 0x3440cc83e500ae)) (q (w 0x1c18f81051216 0x15e24b8041003e 0x70c4048aef0b45 0x29c402e8023010e) (w 0x15c361866f0d82 0x16f4162880f130a 0x28403087f90656 0x125c00f8299000a))) (q (q (w 0x6c1ff8831087a 0xd0a02ec5b901ba 0xb5c44d826515ae 0x21c40485bd0332) (w 0x99c3fc8007020e 0x37405080610082 0xffc418843d000a 0x21e00f82990036)) (q (w 0x1edc04389fd0045 0x1fe402e87cb0d96 0xa6400280a104ce 0x8a02ec0dd003e) (w 0x664353808790da 0xc7c48588610b76 0xa6435586a31042 0x15c4074107803e)))) (q (q (q (w 0xb1436487c70fa6 0x41c02e85bd05b6 0x28403081a30ff2 0x125c00f8299000a) (w 0x6c1ff8831087a 0x6aa00dc0df01ba 0x13dc1ac893b03de 0x374050801f0036)) (q (w 0x10da00dc14d000a 0x8c14c82671602 0xd941b383a30a22 0x6c32881d5010a) (w 0x15e00f800507fe 0x7541b283671291 0xb3c14e833480bb 0x2b7439b802280c3))) (q (q (w 0x1e84116854b0e8e 0x41e1c086eb0f4a 0x41c40e80cb024d 0x168415e87470532) (w 0x32e17a869f0566 0x184a083c4ff0f41 0xd3a093c4b1095e 0x1161c58961008a)) (q (w 0x10740d1c3e70979 0x70e2c988af0357 0x1a2a015c02b0131 0x36a04cc13d026e) (w 0x299417c41e5817e 0xcbc2b1889e83df 0xfec263851508a6 0x142c029420f8256))))))) (q (q (q (q (q (q (w 0x178c06740538836 0x86e2448476819f 0x81202ec07100b9 0x22445508523039e) (w 0xecc1df83b90d36 0x2a9c011865102fa 0x1bc1bb8672840b 0xd9442c88d30b62)) (q (w 0xefc1dc8367053e 0x7c33180230766 0x107c0db422d840a 0x93621f86de836f) (w 0x8141da8657045a 0x74436f420586ca 0x17942f186630cd2 0x6dc3398023040a))) (q (q (w 0x6de0ea836706ca 0x1a6a102c08506c9 0x202c042805d036e 0x1760ea82050cce) (w 0x101a0dbc5110045 0x12c41c6422d8836 0x49e255812684cb 0x1b12138c51d0a2d)) (q (w 0x196c26c427f8b4e 0xa1e15183f2850b 0x13e2040c9fb0101 0xa741ad42ab859e) (w 0x1fe14e807e8567 0x1bf20c1c3c30305 0x154c0b142b58156 0xb06167845e82c7)))) (q (q (q (w 0x210a171c29d06ed 0x1c00742ed8536 0x1760b8805c801f 0x8a0b8c2550045) (w 0x96c0114187830e 0x96e286802284ab 0x8a177c50f0045 0x93c011425d84ba)) (q (w 0x1c60388022849f 0x8a034c0690045 0x6bc01141898312 0x6360c68022835f) (w 0x8a156c2ad0045 0x77401141d783ae 0x8e0ec802283bb 0x6520d8c1b50361))) (q (q (w 0x6d40c94195836a 0x7660da85128327 0x64a0dac1b50561 0xac627284df0416) (w 0xbc60db80710745 0xbe63af80050eb5 0x754042836705e1 0x1bb436b41d5840a)) (q (w 0x75415280050ca2 0x75610283b50d36 0x1a6c21e805d0cd1 0x195c126808506ce) (w 0x8740e1405d83aa 0xb7c146829104da 0x70e2d7830d083a 0x151a0eac25d02c9))))) (q (q (q (q (w 0x93c0fa42058aee 0xc0c2417182e2 0x17fc2fd80d50c2a 0x9e448182bf0596) (w 0x134414681a704ee 0x16b413382950516 0x6161678a2e8007 0x87603881b70749)) (q (w 0x98a126c4ab0d79 0x1f7c3d4425d80d2 0x125c2c8836e84c7 0x153418f88610bb6) (w 0xc86032801a84db 0x172197c2cb1529 0x3b400d4343816a 0x28cc34f8a750eba))) (q (q (w 0x1ea42dd82f106fe 0xa6424b87a10fbe 0x45409d8747063e 0x71c2e9401b80ce) (w 0x268413185391452 0x874204843d092e 0x99c28585a1022a 0xa6418f88fb0532)) (q (w 0x37a0e3c7470f42 0x54c43b426380e2 0xd46204821c85e3 0x1afa1a9c2cd14d1) (w 0xd5624b81270fbe 0xd5e07680711005 0x1e842a6826d01ea 0x1d743d381070f56)))) (q (q (q (w 0x3b419043598e8e 0x28436a43218022 0x6c40083571472 0x1d7400f87ab0f3e) (w 0x10f4008874706b2 0xf44093435b8716 0x1eac0e3850b0d7e 0x19c1ac875d003e)) (q (w 0xd6e1ad838b087a 0x77a1b2c80101b1 0xc7c4ee80ed04aa 0xe8c01e899106ca) (w 0x7c3d5801300d6 0xd6c3a383590eba 0x15c4d940138f42 0x71c2dd80ed00e2))) (q (q (w 0x1d1c1ac87ab063e 0x125c3d0875d003e 0x1ab2009c013087a 0xa3c1cf879f06d2) (w 0x1afc1ab81270826 0xd642d0843d0026 0x4e3d0875d003e 0x28431c8a9f0f1d)) (q (w 0xf40848364807b 0x1e7c0be81bd00b2 0x13dc0db850b0342 0x1d1c14c83590f56) (w 0x1e841ad875d003e 0x95430781dc851f 0x99c14c89dd01da 0x140c2344367803e)))))) (q (q (q (q (q (w 0x1d1c1b3835886df 0xd9e14787a10eba 0xa641b3836f00e1 0x1e843ae801f0e8e) (w 0xd9e14780130702 0xc7c1ab82b1003d 0x1d1c3ae87ab06ce 0x1ac14780130722)) (q (w 0x64e4e8819286df 0x14e412880cb0b01 0x1a7c0ed86f50876 0xdbc1b280a110a2) (w 0xd6c1ac801f0dd6 0xd9c18f828f0026 0x4e3ae87470f56 0xf40de805906c9))) (q (q (w 0x684009879f02fa 0xd9c18f83570a06 0x1d1c14c835b0f42 0x4e3ae801f0f56) (w 0x54c18981170d01 0xa8401ec69f0dd2 0x1eac06e80df0142 0xf43d540cb8026)) (q (w 0x140c3d0403d8026 0xdcc285839883b7 0x114c23e87ec84a3 0x30451984350f52) (w 0x4c2d08a750d3e 0x135a147c6bf0f56 0xeac207858309b6 0x1ea43d383f90a72)))) (q (q (q (w 0x29dc15e82310482 0xf419a83390d02 0xc5c1da8013022e 0x37406c82ad0256) (w 0xa7435f828f018e 0x4c3d58747061a 0x51c2368680851f 0x37406c82ad0256)) (q (w 0x1d1c3d58013018e 0xd7437442a1851e 0xa1c34f43578256 0x36405080c106b3) (w 0xa74150826706ae 0x4c3d58747061a 0x1a7a147c28f022a 0x27c0508851146e))) (q (q (w 0x1bac41880f107de 0x10f42cf87470026 0x49c13081831032 0x1e3c08387a704a2) (w 0x634539409f851e 0x13dc3d08503013e 0x77c52982ac813f 0x1a9429e82050f52)) (q (w 0x7bc281818d09c6 0xde41d3841f0f42 0x1eac3a3830d053a 0x41c3d384f70026) (w 0x80c34f4127813e 0xaf416685390307 0x99c18782750f52 0xa7427281750316))))) (q (q (q (q (w 0x13dc2cf80130e8e 0x1e8428181070f4e 0x60a0c6c28f0f1e 0x9d43d482bd059a) (w 0x105434f4183861e 0x60a0f7c12f03de 0x5d40c584dd04ce 0x7ba0c1c013053a)) (q (w 0x5620f7c6bf0dd6 0x566375838b10a2 0x71c0ac8a150d3d 0x167c35f80130f56) (w 0x2fc0ea41598f1e 0xab406e80df03be 0x140c0c6818302b2 0x1d1c009832b0f42))) (q (q (w 0x1e9c12884f70b3e 0x27c147878f020e 0x76c1a8409f824e 0x94404f8613069e) (w 0x27e37581070f4e 0x1bac309834f15c5 0x6840c18a28820f 0x125c1aa890b0f52)) (q (w 0xa74186843d0746 0x1eac009859f0e8e 0x142c12881070f42 0x77a093c28f0f1e) (w 0xde40c18159055a 0x1e84186838108d2 0x8c42858251020e 0xa7409381ef1112)))) (q (q (q (w 0x167c35f87ab0e8e 0x27c009828f0f1e 0x56428584e482b3 0x203c052857482b3) (w 0x84c0ac81750316 0x1e8c35f81ef1112 0xc34093838108d2 0xa3c3c7809f0f42)) (q (w 0x1d1c009829d0f56 0x5d42b8818a82b3 0x3c415483ee8307 0x1ea429188310b5e) (w 0x139451484e106f2 0x11a40ac81150306 0x41c3d081270702 0xc34375850b04a2))) (q (q (w 0x1e3c3a3829d013e 0x49e3d58013051e 0x5663d384550f41 0x1d1c186809f024e) (w 0x207404fc0130f56 0x37c0da80c2824f 0x232c140418381b2 0x30c0c482ad01c2)) (q (w 0x284428835881c3 0x71e0688aae831b 0x3640958357066a 0x6440238327031a) (w 0xc343d1877104ce 0x1eac0098747053a 0x3840d082fe83ab 0x4401287a103aa)))))))) (q (q (q (q (q (q (q (w 0x1d1c14e8127061a 0x174a012c7ab0026 0x6540f3820b01f6 0x1a043d481470512) (w 0x4042c382d5057a 0x364095803d066a 0xc3401283ef0166 0x4c04f8747053a)) (q (w 0x6843d0403d8f56 0x20c421e84971216 0xa7418686eb007a 0x943d580130e8e) (w 0xf40da80ca807b 0x1e7c3a3829d0656 0x10f201ec013013e 0x11543d386bf0036))) (q (q (w 0x94093809f0f42 0x1eac0098747061a 0x6dc2f7401b8716 0x20c44d982370b9a) (w 0x28cc44c86130916 0x61414387a90d3e 0x9941ab80d90142 0x1bac00c801b022a)) (q (w 0x27c14e830d0656 0xf401287ab0026 0x1e3a00dc74704ce 0x2a6451981d5056a) (w 0xafc4b287a90d3e 0xcd419c806114ea 0x63406c812b06ae 0x228402389530036)))) (q (q (q (w 0x49c18687a304ce 0x27c3cf8747053a 0x6e01e87ab0026 0x20c44d981b702b1) (w 0xab406e80c70166 0x49c012803d0036 0x1eac3a3830d0dd6 0x77200dc09f0026)) (q (w 0xa02012c1990462 0x1e8201ec0c30312 0x1bc340823f068a 0x6c02c801300e2) (w 0x6cc0cb40138e8e 0x141c301401b83be 0xbc016880e813f 0xbe1638ad2805b))) (q (q (w 0x32e18885571029 0x92a070c0051039 0x253430181bd00b6 0xb5c16282d10146) (w 0xa5c0be89fd0106 0x203a02dc26715ae 0x3e007817b004e 0x99c0d089dd05e6)) (q (w 0x9e06880d30532 0x77a093c43f0eb5 0x6bc02681f5030e 0x5660028500809b) (w 0x3b4038823900ad 0x61e0db8a8480af 0x5c00e802100b9 0x7623f846f002f))))) (q (q (q (q (w 0x2502010c23f0689 0x93c2af41898952 0x61e0db81870afe 0x63618f89a708d1) (w 0x6be3a187c900b9 0x1b22026c04d03ad 0x1f4c3df87530212 0x75647580168367)) (q (w 0x23ac476812d002d 0x1a402e412d82c2 0x18620edc06503af 0x75c0ef41ef81a2) (w 0xbdc173824f009a 0xab4103825b017e 0x69c090404d8316 0x1a8a090c8c10616))) (q (q (w 0x55c2a141a780ee 0x81611688b883af 0xa1c56b86071049 0x219a105c2cd1486) (w 0xab4164421386d6 0x15400d423780e2 0x1c40284055832e 0xfa40f5405181da)) (q (w 0x6dc03880ed02c2 0x11c086858a83d7 0xc2c51382b30422 0x962086c8c1026e) (w 0xc2c0cd87eb038e 0x99c152819f1182 0x32401c8288838f 0x99c04182d08073)))) (q (q (q (w 0x9c3804083853e 0x684068800e804f 0xa7c0cf89dd0e02 0x7c39f400f84ce) (w 0xfd421d87be8193 0x6e444a880f057a 0x1b442cf829f1136 0x1d7a0dcc5030f72)) (q (w 0xa6439f4211803e 0x1724353423f8546 0x25b4503424b8d8e 0x11cc00b4259890a) (w 0xa3e05082c08503 0x281a062c0c500b9 0x28cc34b4297818e 0xa7e09b81310ed2))) (q (q (w 0x26434b81310d6d 0x2c405e86688133 0x203c54d85bc8263 0x146420e874c8543) (w 0x3a40ed42b38a3a 0xc7411085de8583 0xb0616081248443 0x9e613b8a9d04f1)) (q (w 0xb2651c81ff00b9 0x1e82112c2250361 0xc3422a407780ee 0xb9e20d88b885af) (w 0x1eda179c2d90629 0x20ba17bc7550daa 0x9741a142ff8942 0x17a4096425d8642)))))) (q (q (q (q (q (w 0xc3e0758204825b 0xc462438475002d 0xc5616382d90c45 0xf020fac08503e9) (w 0x2141df431d810a 0xd0e04283b88643 0x10121a7c085069d 0x2141924351810a)) (q (w 0x70604281c0864b 0x14ea0b5c08502d5 0x21420c4355810a 0xd66042883086af) (w 0x132022c0850089 0x2140b8404d810a 0x28c05382ba810b 0x1ac0c940a784ce))) (q (q (w 0x5c6285825114b2 0x37c06d80b103b5 0x10241c3821c8327 0x34c06885f683b7) (w 0xd6e2f588e88577 0xe0a132c2650685 0xf344174343859a 0xd9609b82ec86bb)) (q (w 0xd9e3aa888b0d69 0x1efa1b7c6310d69 0xd0a1b9c74b09a6 0x2d40624295852a) (w 0xb0616080d8818b 0x8062d384670401 0x1ed20f5c5e903d5 0x143d64377800a)))) (q (q (q (w 0xe0e0238a9886f3 0x1684133827913b9 0x46415b4279854a 0xb1c13485f50632) (w 0x12c27841198b5e 0x68c40a426989de 0x1eba15bc4390fba 0x14c40e443878b42)) (q (w 0x7f440742d985b2 0x16840d441fd8b7a 0x35c26841a98546 0xa8c18681911036) (w 0x16840fb89ae81af 0xaa0fbc2cb0546 0x61444a804701ae 0x1684186819101f2))) (q (q (w 0x35e16785af0546 0xa944bb8219013d 0x1214140409f8b5e 0x1efc03b86a281f3) (w 0x1aac41c879c80ef 0x1f4c07e87aa8433 0x1eb405687928503 0xc341c188a0815b)) (q (w 0xe0e2f180808597 0x10ca1c4c0150f31 0x16fc17e437d86fa 0xbf62818557033a) (w 0x95a140c2810ed5 0x107419685df0b22 0xe1212bc30d0566 0x18fc1348a630aaa))))) (q (q (q (q (w 0x9a630f861b0c4e 0x1e72070c0e10f1d 0xe563d5832d802a 0x155c0ce81290bb1) (w 0x3ae0758350833b 0x23141b182dd11a1 0x153427f8a3d0792 0xb762d785a10ac2)) (q (w 0x1b644c0895106b9 0x9fc15b84390936 0x16840be809f05b2 0xaec311409f8b5e) (w 0x3e41a7897284ff 0x24a15bc43508e6 0x7dc12b40e981d2 0x149414784c085b3))) (q (q (w 0x3b40c9428f859e 0xa1614288628327 0x1c53a80a7050d 0xa8c186804704ce) (w 0x182415e8782814f 0x3f439f4351819e 0x29c03b435d8ea6 0xd8e3e0874b01ae)) (q (w 0x3b40b0825d01b5 0x8ac18f804684bb 0x3fc11180a30d7a 0x99c00388ef05b6) (w 0x50c3c940a38532 0xb6c3a582990272 0x1efc0c985af0d46 0xd8c3b080fd02c2)))) (q (q (q (w 0x16f20a1c0130f82 0x88e05080c10df6 0x28406080ff0d2d 0x19e40a3806c81ff) (w 0x8ae0a0854280db 0x4340a142db8182 0xac13b410d8546 0x1e72015c5a104ea)) (q (w 0x1f9435b4275887e 0xd8e491854284ef 0x99c4a980070415 0x56c3b0420b8532) (w 0x4a0adc0070e96 0xeec3144399887e 0xc4c3bd83230232 0xa8c2d780070b42))) (q (q (w 0x82c10c4119859e 0x133414785270fa6 0x3343e880050f6e 0x28413387cb0856) (w 0x1dac1ca84450b7a 0x10ac11f87c10eaa 0x26a4022843c8417 0x1b2411586a8808b)) (q (w 0x86610580a70446 0x28fc11d80a100d9 0x104134406d847e 0x4643ee4223818a) (w 0xd8c34b41198626 0x1cfc07f864b0fca 0x258402286b681ff 0xdd413f8104808b))))))) (q (w 0xb440c08045093a 0x1da4519869715ae 0x694266852701fe 0x1d8c39f82f904ce) (w 0x10ac11f80070ec2 0xb6c35a41818416 0x35c32586310d2a 0x115c20b0302)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144296839413375069119512239838412535037982),(2,1876181),(3,67),(4,125359158239381),(5,81917307691044),(6,4169401045560502714385),(7,262474724200087604940840968223),(9,1835104),(10,1843413),(11,14631420108),(13,8560118002701749501992),(14,139103322218702),(15,1581108),(16,3800322043399268081672),(17,8560081975006121230376),(18,8560117987302747471911),(19,2535563675180658895103046994698271),(21,207992062553512160146063810566),(22,37936842579973),(23,4612208468423514431508),(24,120960574529588),(25,125356674809908),(26,127557309087877),(27,544755279439118145865691381904),(28,8117414157133615767604),(29,127558718062725),(30,846777893941313576),(31,103366442246196),(34,1139527816598519838),(35,279253966913970183),(36,468430992672219143),(37,262464748901864310168371920935),(38,1085493414814187560),(40,12953296936),(41,1139543212849668321),(42,8560185567693155401768),(43,117110940819496),(45,152464114761145264384254629593660095012893),(46,9798992004),(47,2292169793667284395778649299664900),(48,4611978786491718869024),(49,1085495066833854599),(50,9195020328),(52,9195003944),(54,475417032285235660173424828448),(56,1122344),(57,990895282651799685),(58,8190926382508928327721),(59,68176566812700),(60,1085495068646211720),(61,542282119628050410523604418692),(62,4422080338314117699579800034803847),(63,508942495712010257),(64,1153060607929073824),(65,2150192929464553828238399742648326),(66,132503634845736),(67,8892199939422297325608),(68,970583076095595099843528867886),(69,572025875844210733),(70,2576175535806227546357594954498079),(72,14295310469),(73,8191075032088930549894),(74,14647097636781151133702),(76,864778000343506977),(77,132506252222623),(79,11602063195353064777476226395062872270182480683038),(81,4300262063414575277763587100442653),(83,571992890495377437),(86,81370706378836),(87,2398328961401165701149),(89,10000425012),(91,87421711704116),(92,139102516387987),(93,959370085729984564),(95,10537312308),(97,10000310324),(98,14295408774),(99,14295408692),(100,4295409716),(101,572025879065534511),(102,16174268513),(103,1139543211977056444),(107,572025876515315765),(112,123152349528148),(113,36874525164759746403885085),(115,79327204186965461012833467434564999974414723166814212),(116,67101286662874168533581958),(117,8302034741698720161949),(118,12953526312),(119,16912449588),(121,120960977428639),(122,38387564232378275183648809),(123,4169401045559898611741),(124,139103053717710),(125,995397782834741403),(126,16980385985),(127,64382384016229186683797557),(129,309519165813126859626524377141),(130,4685896363877215756310),(131,72846340929957785997738080),(132,4685936895723972141087),(133,1008893188419747873),(134,32040297648342925784186911),(135,13893140615),(137,76472859846120726573711412),(139,2398355983548215975953),(140,314474552821401599921877270559),(141,382836208453361669),(143,1157493281471856694),(144,2089335796831237555475235190595602),(145,1004372544281042975),(147,116561118240832),(148,554003234286264358),(150,132506252222621),(152,86321663099006),(154,9445872508401713119445),(156,562996686356914205),(157,123160269267102),(159,3578961117264539361297),(161,56081535901736),(166,7859182271292549136438),(167,123709823377553),(168,4686036006802416959543),(172,138552760303721),(173,864760955832942645),(174,14295007286),(177,314474553079813667132507963450),(179,81922609545268),(180,4685981960860659916841),(181,139103322218695),(182,14295695493),(183,4685981958111746252841),(184,1085493418035421225),(185,170159960956102633712153737105174216163372),(188,35062649252997781944344614),(191,59380540940356),(192,7859177723709838852149),(193,864779098513252393),(194,562985691240636436),(195,77380144848943670279905320),(196,1153054010859290831),(197,125905154768936),(198,549683764674868275414730874911),(199,1139536611417161780),(200,571992890495377430),(201,106113610784808),(202,1026915284114505769),(203,8560118003803140194344),(206,4685941425714630090793),(207,2066283061725517570055),(209,33854018585813373099032620),(210,4685936896273862246447),(211,139103321243676),(212,35738087759892),(213,21103969164386584899639153138088656940),(214,4685936901221664596009),(215,132506520920210),(216,11678310441),(217,1134993975837892649),(218,105565531840553),(219,16175145000),(220,596745433480548793894941663273),(224,9335137974922450829471),(225,2576175538527270028809979585552406),(226,557139516273066108740144914463),(227,2353021977261596617894242703106052),(228,69827377856572),(229,752135226389880885),(230,1135023664799686749),(231,140754468831293),(232,4685909879623900274705),(233,4686036006804967137335),(234,9445818456959176245408),(235,1013415479811932213),(236,131957033566249),(237,16174932008),(238,8560118009300832550952),(239,8560118009300698333224),(240,307041168638452088749129302044),(242,101165808459828),(244,8154023897611037483037),(245,132506252222504),(246,572019281996062765),(247,10597001997753487901181060275411277278388133486598),(248,4685981958111276490793),(249,16107708528),(250,12483674284),(251,571992890495377453),(253,1139543211977195740),(254,30240126902292),(255,10738704517),(256,37782068115730204880969757),(257,1139540462795194525),(258,1013430877068460191),(259,101166076813364),(261,959372282202751029),(262,140754468741339),(263,5192853998652575074272923622055969),(264,125351036977204),(265,35063018201414797586243661),(266,563007134804353069),(267,711654511420882972),(268,5111694640609971121274393771548702),(269,1139532215585316948),(270,132505111412776),(271,131953744674868),(272,572008833413980207),(273,2375232193037840869923966353753206120455176232),(274,11879637033),(275,4685981958661636341798),(277,7859177735255180976181),(278,15101280465),(279,38388006967747942472499229),(282,292764765259030545),(283,123705594642472),(284,1745029),(287,12885368885),(289,5829743153171216998455),(291,14227914849),(293,72541379050628161584160821),(294,1013432525932625950),(295,132503030849576),(296,132506520756360),(297,1153045206041075745),(298,132504104607784),(299,314470019275912665957707137068),(300,1139527817470861365),(301,132506789388328),(302,123709353893928),(303,2576175538225075449395465035399212),(304,1695903),(305,12349341736),(306,113810124980356),(309,828750296393375797),(310,4685981958661636284447),(312,105561505751093),(313,270246767524872212),(314,14228111457),(315,58034269084655371267080247),(316,20605184125119176042356682718816993300),(317,1080951882036445330),(318,4612122898381125427220),(320,69277554835520),(321,14227873846),(322,557140120662387137728065200262),(323,292763116192899092),(324,103365100077108),(330,4685909879623900373021),(331,14295867444),(335,7859177734704954875935),(336,2515281253486088817061474527838228),(340,563017030878896181),(341,828731056550584381),(342,12415565864),(343,116558836539422),(344,8560320682276898119721),(345,8523702337),(346,3726625139647538675717),(347,1139527817404604564),(349,14647012062339440762884),(352,67102393472023290916798504),(356,87971467526290),(357,172881056735747618883778426172741637210152),(363,4685981958661636366391),(364,314470019275912665957707194414),(366,38388006967747942606610463),(367,563017030409134125),(368,307041168527758110209454997532),(369,292764215100563473),(370,38387453520367191903887401),(371,1085491220019675295),(372,139100906020916),(373,257522661737749243734482346016),(374,4685981937217938202656),(375,15638241320),(376,10537304209),(377,4611938249146599022612),(379,1026889987830128660),(380,105559827841088),(381,139100905775156),(382,4686031497707311718441),(383,21103644603739337658778825546034151455),(384,14295867549),(391,1013430873176137885),(392,121510330744989),(394,14610384314609596538926),(395,14765695028),(397,314474553079809162984198832194),(398,139100905914420),(400,120406322233476),(402,633898146455067162787718832287),(403,38387232159433359519793199),(404,1139543211977179296),(406,15100526676),(407,4169256928722756739117),(408,8855446084306689687696),(409,34156213156219589822447661),(411,851216067862069280),(414,8302030241949530955840),(415,1080950232232018052),(417,38386973733879541746016285),(418,463901001410486280),(419,4685936901221731721257),(420,4612194960923167006737),(421,9335137994716411568180),(422,141300197392520),(423,14631403719),(424,626470506219336873332588421175),(425,4612068860133600829469),(426,112710479159430),(427,14899454097),(428,13355860100),(429,76171182086301296845127839),(430,123703380148278),(431,8032111521261713969911411337601055),(432,572019281996062790),(434,38387564173810036329750559),(435,5829608012193959690288),(438,3837377684775725506565),(439,47757255910775858724782133),(440,76167344708617620161298516),(441,9297731026381745594409),(442,69825498406943),(443,138552760303716),(444,14295023716),(445,7822284264151601283133),(446,8117526715784459886633),(447,1026937276964839556),(449,1139543211977195680),(450,179225630400518),(451,1026879545892315177),(452,131956495745108),(454,14899863687),(455,16175071358),(458,8456503380),(459,4611978783192244264977),(460,1835093),(462,64080189603449510231605380),(472,21104030011616605038728964089338888248),(475,19949305395189564647194628),(488,127557107761288),(493,117111814070405),(494,4686035998007666155573),(498,21103644531929143198848045331077283846),(502,9445818463007429492910),(503,10335969332),(508,1139532216055480416),(510,4685765759487552249885),(511,117110337593480),(520,139103322153012),(529,101165808377908),(532,21104029996760417651578760934153502749),(534,954848892909838389),(541,1139543212245393596),(549,572019281391788079),(550,15089999660526313381934),(555,2535563671855448907461402672087084),(564,31435871654545605244936233),(582,8265145769249046364316),(583,1135030266232471708),(585,138552693194849),(586,1139543212245655728),(588,571987392802971689),(595,15101165703),(604,1139534415749677217),(605,4169459613797343305769),(616,25691961315307829206433813),(627,125358553669749),(634,896276805966422054),(638,125354929627166),(653,131951999393822),(655,123705862897680),(656,1013431975707672733),(660,132506252460225),(661,1013431426018943123),(667,8191349784653965033631),(672,68007943913391471242698793),(673,105563854897205),(674,117110606331956),(679,4169432591651031146543),(684,4501528025423680036883),(686,77380144848943670346776751),(695,15100182582),(707,2398355983548215959569),(708,1080987620459790493),(710,1139542661952872654),(721,16107044928),(729,563013731270271035),(734,32989040254996),(736,72846340902928490846814272),(738,4685909879623765975069),(752,4685765759487082487825),(761,292763115857453076),(766,1823994134176776196),(768,2878011867357325082628),(776,3350807),(782,9445872508952140120269),(783,1769972931565568044),(789,38387232159441056772317225),(805,572025878662783005),(824,1393962650317419330517230361919151664936402950),(829,31434322064983672003805220),(834,139104395993245),(860,999887088878043199),(870,8560316187477793742984),(872,15301681193),(876,463926291520200745),(884,88517128732700),(886,3800484173536549052457),(888,9445872500153832145056),(890,1157564208629153856),(896,3800281511003427250198),(898,1026940575633997924),(904,157908631861047200754963323571792169304070),(939,12349341831),(940,1157564199972110390),(946,4169450606598088564777),(957,4685765761687112384543),(958,1153045213557817489),(960,571992890360979485),(989,4611978786491785977904),(996,15369773191),(1003,2398346976349900759069),(1005,16106987574),(1006,69827377741886),(1007,572025878461472799),(1008,15099961385),(1010,572025878662799391),(1014,572025879938170940),(1015,1843407),(1017,8744711522236567945300),(1018,123707407458440),(1019,101709120962600),(1020,106115221414024),(1028,91268995678343),(1031,30240126828564),(1032,69827377872990),(1034,69827377872958),(1035,144297005627753958997277645950011090026500),(1036,1818759),(1038,125359358812256),(1040,106113676853276),(1041,81919253839900),(1044,1153054010859290784),(1045,81922072674356),(1046,572019281995890736),(1047,262470492037476332793191841836),(1054,88521222570014),(1061,4280113056093489889316),(1062,88521222914112),(1063,1139543212715417820),(1068,15101116575),(1072,572019281996005438),(1076,119860593524790),(1083,10738630801),(1087,4685765759488022167590),(1092,4685765759487552258079),(1093,4685909879623967440927),(1096,119860593524838),(1097,4612235521360111607837),(1098,4279914871868275204132),(1100,139102919057565),(1101,279253966913970214),(1103,69827377856604),(1104,571992890495377446),(1106,9445602264932790042685),(1107,1080989263283986486),(1116,1013430876397371551),(1121,995364245313847404),(1126,563017029335293981),(1131,4686036008453026578461),(1132,572025877857533981),(1134,314470321470415540720478142508),(1135,101166278246535),(1136,69826370871355),(1137,4685981958661636407358),(1140,1153045213624926367),(1141,1153054010859184288),(1144,4362592287),(1145,12349341829),(1146,140752589545632),(1147,69827377725500),(1148,121504558719036),(1150,4612235521359776063533),(1152,1153060609002873020),(1153,14905446628856040955950),(1156,572025879736934494),(1157,4685896367175817945126),(1158,14899536007),(1164,572025877857574941),(1165,12885368873),(1166,4686036008453496381469),(1172,123705863176220),(1176,1134992872366907446),(1177,1134992874849968189),(1179,4169256928722756567057),(1180,292766964819157021),(1181,16107995241),(1183,16913301621),(1189,981897982155915292),(1192,69825498669118),(1194,87421711712403),(1195,5054876281347210813476),(1197,3837386693623241170985),(1198,572017632325591071),(1200,16980287693),(1205,562996686424023069),(1208,572025879736918076),(1209,13893157023),(1212,139102515937308),(1216,4280131070491999150116),(1218,876638),(1220,15301681206),(1223,4686035980413735206944),(1225,4685909879624235917343),(1226,572025878662856735),(1228,778311),(1229,69826370846779),(1231,123705862881296),(1232,1008928926910234782),(1233,4685765759487485222944),(1234,463926292258414633),(1236,1004414879975858240),(1237,463926291654434857),(1241,8560316187477793636484),(1243,10671521937),(1245,31435871591491361634066468),(1250,3800322043949963690031),(1261,4685936896273862271023),(1262,463904850171043881),(1265,1153060609002873052),(1268,4685981958111477899295),(1269,1106015),(1278,3726494533608876089364),(1284,797172872333721656),(1290,4280027466806761791517),(1291,15100797063),(1293,382841706145816605),(1297,572025878461554743),(1299,3578961115065449054239),(1300,1139543212447015076),(1305,16980287645),(1306,4169256928722756542481),(1308,10738630791),(1310,572025879736934462),(1313,3578961118364319547421),(1314,4686022496006085025847),(1318,15101190279),(1322,981901280825409620),(1324,132506520756388),(1325,123709958094993),(1331,9335137998564367016093),(1334,1157557610485874752),(1338,4685765759487887794205),(1339,4611978786491785797661),(1340,4685765761687112376349),(1342,9335137992517052792977),(1347,4685981958111276572703),(1348,4169256928723025199145),(1356,262474118076930293647676858374),(1357,307041168638452088749129244700),(1361,157908631861047200754963323570142096556038),(1364,743140671451734045),(1366,9445818463007429484711),(1370,4279937392065435312148),(1377,15301853289),(1384,1157564208629399648),(1388,139102919499972),(1391,864776894456184885),(1400,14765695133),(1405,125357211328576),(1406,131954281095232),(1411,1013431976714281105),(1412,4685765761687112515631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x252c06284af1031 0x9643458261056e 0x29c11582191466 0x1a8210cc20b0302) (w 0x28cc2e9824b0a72 0x114c1e7817f06ee 0x18b41248401096e 0x39c46e861f005a)) (q (w 0x12744ae80d1034a 0xa7c086826d144e 0xaf415f8219022a 0x64402389510056) (w 0x99c18680a703ee 0x604159842b000e 0x866115820b047e 0xc1c0368223056d))) (q (q (w 0x290c175833b0d6a 0x1a5456f813d0b8a 0x5745198961099a 0x8ac10c874b0ea6) (w 0x82c11f81810566 0x170c1e7811880db 0x16bc15485a1059e 0x1b400a80128233)) (q (w 0x212c3f985d280db 0xb4011821b02ea 0x39c15e81b703b6 0x1e6c34e87990462) (w 0x4dc4c9837501a2 0x4341368a27093a 0xacc0388007087e 0x254402381f7014e)))) (q (q (q (w 0xc340c888a10332 0xf1446e40238b42 0x226415f826114aa 0x1c34e802b0d7a) (w 0x99c0d282d9087e 0x11c0c881f7014e 0x882015c30d12a2 0x2244165835513d6)) (q (w 0x98444c81a90a86 0x1b0c35184d10282 0x8c249802b0f26 0x1b418680a703ee) (w 0x1b4141823f0566 0x1d12011c06d04ea 0x8c13a83dd01ae 0x8e036812700da))) (q (q (w 0x7fc10e80b106b1 0x1f3c0ab841b0a86 0x1a143cc402b8d52 0xad43d9402d8d3a) (w 0x17448187c90bfa 0x7fc05080b10b7a 0x1c0ab86850a86 0x252a073c267047e)) (q (w 0x178c0db820d0c3a 0xac01680e70496 0x1b43f782570a96 0xc9c0fb80a70566) (w 0x454186804704ce 0xb5c009819101a2 0x39e0118143047e 0x1e3a015c02b0f51))))) (q (q (q (q (w 0xf3c0bf402d805a 0x16d4417836b085e 0xad42fe84270ab2 0x16f40d480031206) (w 0x1554276802b005a 0x150c12b82d70142 0x7dc159806d000e 0x50c13383271142)) (q (w 0x8fc2d0830d008e 0x29c01180e70dd2 0x2c1c11a8678805b 0xcbc47084970096) (w 0x153454388e3044e 0x1a5424186850ea2 0x12e1598a750626 0x1d641fd82451059))) (q (q (w 0x296c04084c30cf2 0x21640a584ab02d6 0x1d1c0a1804b0d6a 0x8c11f802d0ea6) (w 0x17041ec8186805b 0x106c0db81db074e 0x1d9c536820d00e2 0x50c3ae876904da)) (q (w 0xec1b0875e8097 0x27419083930ece 0x24c10288b90652 0x285c0b5854314b6) (w 0x21641c084ab0296 0x1d743b4804b0d6e 0x8c0a1802d0e7e 0x1edc15a85fc805b)))) (q (q (q (w 0x4c42de87c91206 0x8fc00385430142 0x1d54133876b0f96 0xa3402380d102ae) (w 0x50c13389c50616 0x1b43ce8a1b0d56 0x1eac3aa823f0ed6 0x1b2a025c02d0046)) (q (w 0x120c0ab804b061e 0x1f4c3d58a1b0d56 0xb43ce87550ed6 0x1a52016c02300da) (w 0x114c35a86e9061e 0x1d1c47b811906a6 0x35c16780cb0e8a 0x96c270404b8286))) (q (q (w 0x203c291875f02ea 0xaec04a889f056a 0x19c4163831508ae 0x11c250876701a2) (w 0xc7c3ef82dd051a 0x22c1338271000e 0x3aa040c5af13b6 0x1adc42c808b8956)) (q (w 0x25ac34b89290102 0x12c3ad873f0eba 0x9c4011814300da 0xd7a025c23f005a) (w 0x1eec08182150576 0xc2c090828d00c2 0x99c4e282cf000e 0x1860c280ab014a)))))) (q (q (q (q (q (w 0x134425583030581 0x2840ab80610d96 0x1eac50d81850d56 0x12c3ce87550ed6) (w 0x1b40118143005a 0x28cc3504023847e 0x2952016c159000a 0x1e6412881db0406)) (q (w 0x1e6c34e87910fe6 0x13fc27d8071005a 0x1efc4bc87928097 0x264c15e843f0096) (w 0x9841288a548097 0x1a743c887991132 0xa030c6bd0f36 0xb403081a50566))) (q (q (w 0x99c27d84ff00e2 0xe14a804b061a 0x2244058835907a1 0x1c413081ff0a86) (w 0x1b0c35181411132 0xa5402580030f7e 0xe01184f7047e 0x8c0a184ff0055)) (q (w 0x11c15e81ee8057 0x41c10181f70322 0x1a7c3d3853904a2 0x13dc00385a1103a) (w 0x13fc27d830d04ce 0x150a016c0710286 0x24ec3e481ff067e 0x12e01181570d0a)))) (q (q (q (w 0x944106834f0439 0x1a9c35085e30836 0x1c4015802d0096 0x50c27f84fb047e) (w 0xb63c080030046 0x1afc1288899020d 0x13dc40e869f0f4e 0x1a1418786c68097)) (q (w 0x5ac17340618906 0x18434586a710b2 0x13fc038802b0096 0xae37480230286) (w 0x16841b880a91569 0xb340a184ff09f6 0x286c070404b80e2 0x1b60a5838280c3))) (q (q (w 0x5435e8389049a 0x13fc02580611436 0xc016802b0286 0x1414140038046) (w 0xb601189890057 0xb43a387590419 0x1c412881db10d2 0x1d4c4c487db09fe)) (q (w 0xe01180030e96 0x1d8427d843f05f1 0x1d7437a820c805b 0x76c1288017005a) (w 0x1da457d8afd00e2 0x2052001c0230006 0x22840ad830d09d2 0x1a52016c0030046))))) (q (q (q (q (w 0x8741b48201050a 0x1f2420d8079094a 0x21a421f8747035e 0x1412881db0e8a) (w 0xb44c487db00e2 0xc01184f7047e 0x129419e84c2805b 0x10fc3ae884d0836)) (q (w 0x94409c85c10d2e 0x13ec03881db05f2 0x1d8439f8afb15fa 0x8c27b8003005a) (w 0x1f4c00e81fa8007 0xda414286ab0402 0x106c03c84a5043a 0x10fc3d581af0f92))) (q (q (w 0x1e7412881db002e 0x13fc00280710fa2 0xc3e0876b1586 0xe11f802309ee) (w 0x226c2d18199010d 0x3b4195831f04da 0x1a2a011c0710532 0x1c43fc88210326)) (q (w 0x15c157402d81da 0x3b403887f90046 0x18602b82468097 0x772025c0030096) (w 0x13fc2d182550396 0x13dc14c80ed0656 0x186030831f00e2 0x17941f68aad03b9)))) (q (q (q (w 0x13f428d853904aa 0x1c43fc80610d92 0xc02584f701da 0x192c3f2802c8097) (w 0x9d2025c0030096 0x12e025800300ae 0x7ac36480a303e5 0xb435f80fd002a)) (q (w 0x3b403880230ff2 0x2aa407040238286 0x3b403881eb03be 0x13fc2d1825509ee) (w 0x7ac34f832b0286 0x14419584ff0b46 0x1aaa011c0230286 0x974028879d12d6))) (q (q (w 0x12c01182810f56 0x8e001832b0532 0x10fc3a282390299 0x8c00180ed00e2) (w 0x1d1c12e8002805b 0x1d12025c023005a 0x16bc34a804b119a 0xb43a3835d00a2)) (q (w 0xc19580230eaa 0x8e1c787d08007 0x1a5434b81ad0d45 0x16c17c402d8006) (w 0xa9400382cd15be 0x5f40ae404b8006 0xb402585bd04e6 0x10ac00280c1070e))))))) (q (q (q (q (q (q (w 0x12e0508003054a 0x1d143ad81d10cfd 0x37c0a98051887e 0x1d6a02bc003036a) (w 0xc15287450686 0x15e02b802d087e 0x6d406e85610096 0x4d43b4405b8006)) (q (w 0xe8c07b827d0012 0x12c0ec8359005a 0x140b680c107fe 0x6d406e80a1054a) (w 0x16c2f780570006 0x1b2c0a086aa8013 0x99c0fe800f050e 0x1f043e587550ed6))) (q (q (w 0x37405080df0012 0xdba004c003036a 0x6cc0ad80ff035a 0x150c00181410172) (w 0x4fc33c404b816a 0xc1528343059a 0x15c022876880af 0xb40b2864b022a)) (q (w 0x14405a85430096 0x19c02e806f0006 0x1a22022c00900d6 0x1f043aa876b0042) (w 0x2402c806f008a 0x6b43d040098006 0x243a387ab0eba 0x8cc58440098006)))) (q (q (q (w 0x16843888003054a 0xc2f982a5000e 0x1160eb80088043 0x55c00181b50ead) (w 0x2c405e800900ba 0x2c06d4045808a 0x45c0e3899f02f6 0x1c3c083130d2a)) (q (w 0x2e00182a50b42 0x2c34580a70d69 0x2400182b3036a 0x24e43aa400b808a) (w 0x2c36586ab059a 0x165440b400b808a 0xa1c3a580970002 0x17401081a90be6))) (q (q (w 0x13c05082cd014e 0x1fd406d88f3005a 0x52c0228007036a 0x2400588590702) (w 0x1d52000c0030566 0xb3400181b504d6 0x2c0a580010d56 0x1d82000c009008a)) (q (w 0x1dac39f831f13ba 0x435b80030002 0x16dc16280e28017 0xa3404180d107ca) (w 0x1c133831f033e 0x1ae2010c003054a 0x13c02e89dd013a 0x1fd406d88f30ec2))))) (q (q (q (q (w 0xc00081b50e7e 0x2c255814b10b2 0xde412340018012 0xc28185070f42) (w 0x140c1b987c08013 0x10fc3c8400b8006 0x2c50a81a6805b 0x168400a874b0f26)) (q (w 0x400480030a06 0xc00085030ec2 0x148c10484e08003 0xaf444f8111006e) (w 0xbc179871104be 0xa9400385a11022 0xbd421d40098006 0x28e405080090366))) (q (q (w 0x2614020800102aa 0xc0ce850b00c6 0x261c5843d092e 0xd3425b89e30399) (w 0x2a6a005c42d0216 0x16f424c880f0fca 0x24361874b06ea 0x55451c80a1019a)) (q (w 0x4195800b0202 0xc24b89850276 0x26841fd8063000a 0xe941f584b3089e) (w 0xe2c21e80670a16 0x1d1c08486be8013 0x2e00187ab0f42 0x10f424b81f10505)))) (q (q (q (w 0x40f980030716 0x5dc08d805e805f 0x1c040d0800f01a2 0xbc36587550f3a) (w 0x10f424b89850082 0x7cc00182a50716 0x28451c402f8002 0x1f9435182a102aa)) (q (w 0x1d2c01083750932 0x2401786c30f82 0x2c000832b000a 0xe2c21e8497130a) (w 0x229438840098006 0x6cc3ee82f30606 0x15f42b989a114ce 0xdfc1d0810f0af2))) (q (q (w 0x28e405080c11366 0x44000800702aa 0x261409d80670082 0x16841c5843d092e) (w 0xbe0048003054a 0x1d2436080210d41 0xc21b83690db2 0x1f940108278806f)) (q (w 0x47c0e740458006 0x192c55185230366 0x1d2434a817d1302 0xc15280070b42) (w 0x1b02025c0010656 0x28402586ed008a 0x2c000832b006e 0x67400489850082)))))) (q (q (q (q (q (w 0x10f424b8003054a 0x17340e640378716 0x4ac1fd8573096e 0xe7424683a1069a) (w 0xdc4d9837f085a 0x2c000819d005e 0x19c00880190006 0xe2c21e813b092e)) (q (w 0x1d5200cc5610012 0xa9400c87b70dda 0x1a8a00cc0090006 0x1d2c0108499005e) (w 0x261400c86c30f82 0xc1c5843d092e 0x1b640f887488033 0x84351402f8006))) (q (q (w 0xbdc01786c30e96 0x268457884350142 0xe8c4d983eb06d2 0x640f981d9074a) (w 0x10f424b89850012 0x400880670716 0xc7c15740098006 0x14015800313ba)) (q (w 0x1bb418f86c08023 0x6600182a513ba 0xda414180c5086d 0x4400c87490db2) (w 0x3d400140118006 0x19ec44a40198a9a 0x1d5400781a102ee 0x168400887cb0d96)))) (q (q (q (w 0x255a007c003054a 0x2c40f080d903f2 0x7fc1f2805d112a 0x1a8c02380d102aa) (w 0x8418f8499020a 0x1ee424e83750fca 0x3c36187c10e96 0xcac003800b0012)) (q (w 0xc15285a10002 0x20a40f482168013 0x4b429485e9092e 0x400481610b42) (w 0x129c14283588017 0x148421e81ff0fde 0x843ef86a3092e 0x58400c86c30f72))) (q (q (w 0x6cc2d7800b03e6 0x400480fd0006 0x1ad416e874a801f 0x2c0f9800f0e9a) (w 0x3f400181b30b5e 0x1d52005c0010012 0x1f2c36587c1004e 0xc15281b30016)) (q (w 0x26000800901fa 0xde418f81b90f25 0x141c3a586c30f82 0x2428481f30a06) (w 0x1ea004c0010006 0xf6c0608017136e 0x9641bb400b8602 0x12bc050801713fa))))) (q (q (q (q (w 0xc15288191472 0x2413080010292 0x1bb43da400f84ce 0x4600182a50f7e) (w 0x44010c961056d 0x14004800f018a 0x1a8c37686a0801f 0x14005800f0c96)) (q (w 0x9840008003054a 0x3c402e400b8012 0x12bc01d8819024a 0x5c42858303002e) (w 0xc3df801113ba 0x2413080010292 0x17342578536801f 0x142c29c8325002e))) (q (q (w 0x704130800302e2 0x42f280090292 0xa94376802c8023 0x4412380278006) (w 0x1fe41a083248023 0xac40788391024a 0xec40c843d00ba 0x5c42858017095e)) (q (w 0x98400081490006 0x27f43c8402b8012 0x99c00182a5087e 0x7fc4aa805c805b) (w 0x2400081491472 0xbc01386a2805f 0x3c325802d0142 0x3e015800b0022)))) (q (q (q (w 0x1d1456c8961002d 0x460048261087e 0xda4008809f0ea5 0x3c3a4874b0db2) (w 0x454000832b000e 0xac1c385610012 0x1e7a007c003054a 0x3c3a387a10dda)) (q (w 0x3e00182a50056 0x643d0800b048d 0xdf2005c00103e6 0x984001815d0b1a) (w 0x463a982830012 0x20641ab80e900b9 0x242434a849703fe 0x1d2c3a380110c96))) (q (q (w 0x52400781f30016 0x9d2005c0010012 0x1d5437687b7000a 0xa9400587ab0f82) (w 0x25ac351400b8006 0xc15287bf0f26 0xe5409c86aa801f 0x419580190502)) (q (w 0xd744b5856e8023 0x22c00780110d2a 0x216400a809b03e6 0xa9400584b501fa) (w 0x240a4832b0006 0xac36840098002 0x4001850903e6 0x1436040018012)))))))) (q (q (q (q (q (q (q (w 0x2624b80748007 0x25cc001849d1215 0xc340d0862b0702 0x31c215815d015a) (w 0x246c077831701f2 0x2402001c001003e 0x1df2005c00105d2 0x7c2f5868902be)) (q (w 0x6ac511400f8002 0x462d789a3131e 0xc5c00cc93111f1 0x42dc80c90eaa) (w 0x2dc1328310804f 0xab2015c0010062 0x62c514402d8002 0x592017c00104b6))) (q (q (w 0x18c04288df01e6 0x77c0cb801b002e 0x76c0388a5900aa 0x4026825b0316) (w 0x1a400d4031896a 0x123c018401b80ba 0x12d41958005009a 0xc6016802f0002)) (q (w 0xe941e8808f0661 0x77c0cb8055121a 0xbbc038821f0036 0x12d4000818b040e) (w 0x1f72018c031005a 0x26ea004c30d0012 0xd1c3c940378a06 0x1421f803b8f3a)))) (q (q (q (w 0x20f405b82c88083 0xa0a022c001017e 0x1902020c0050082 0x1241c280d50c22) (w 0xa442aa84eb04de 0x684172862b10fe 0x246c0204047861a 0x9ea018c32b0062)) (q (w 0x405f8141016e 0x1400f81268083 0x4a42eb828a8093 0xc4024404b8b26) (w 0x40f240318002 0x13400480ee8093 0x7c3ad879d0696 0x77a027c001000a))) (q (q (w 0x3bc032837b1412 0xab401782070036 0xc3414e818b04b6 0x13c00f875b0f3a) (w 0x400280310f1e 0xa7453b842880a3 0x14c0774055861a 0x144172854b00aa)) (q (w 0x1e7414e804f0d3a 0xc43c78795000e 0x4002801f0eb6 0x13e00287990f26) (w 0x2ca028c0010511 0x406140558002 0x16e00082fa80af 0x1fda02fc0011045))))) (q (q (q (q (w 0x418e40618002 0x1a600080b680c7 0xfba035c00105c1 0x4019406f8002) (w 0x1d600083168067 0x7a03cc0010845 0x4415401f8002 0x206000854480f7)) (q (w 0x44a041c001031d 0x407740858002 0x22e000821e810f 0x1042047c0010175) (w 0x40b340938002 0x25e00080be812b 0x62a04dc001018d 0x401f409d8002))) (q (q (w 0x27e0008206807f 0xf2026c0010099 0x411b403d8002 0x28e00082108143) (w 0xe2052c0010191 0x414b40398002 0xbbc3e4801a8003 0x6e04e802d013e)) (q (w 0x21c018802f0f4e 0x15404181f4814f 0x6bc00580838452 0xd1a054c49500a6) (w 0x29c055c01f1236 0x14c04181ae815b 0x29b40544053892a 0xc400f80ad0eba)))) (q (q (q (w 0xd1c3b34083810e 0x20c3d380fd0fc2 0x20e0438031014e 0x2b4400580530f55) (w 0x1f4404180870062 0x6c009400b8106 0xc4009401b8062 0x1b2c171868880a7)) (q (w 0x20e02a806905e2 0x24e4344851f10ed 0x20c35582d5072e 0x29e3f08055068e) (w 0x1a429581c50d6d 0x2b600f876b02ae 0x160c1d2854b09e9 0xdc0de823100b2))) (q (q (w 0x148c15e805102ea 0x1a5c233889f0b86 0x29c3b585af015a 0x7c0d085a50a06) (w 0x1fbc02a841b0fc2 0x63201bc50b035e 0x14a053c5030246 0x13c005801b006e)) (q (w 0x1d9c1a387d08017 0x17201bc7e1003e 0x1e63ab88f300f2 0x2c3d380370035) (w 0x178c054400b8062 0x27c0d74037810e 0x68a04ec09d005a 0x1f7440a82c305a6)))))) (q (q (q (q (q (w 0x45c341409f8762 0x15403482f10d86 0x1a8c49988d6815b 0x16942dc81af015a) (w 0xdc04e830d053a 0x1f04027800b00a6 0x7c00587610016 0xd2005c00b0f7a)) (q (w 0x148402e8471069e 0x142c20d8a1705ce 0xd60a280690956 0x12c2ee899908d1) (w 0x3f435b40378342 0x24c446c404b8d92 0xbc02680870d2a 0x2c3a880050e8a))) (q (q (w 0x1ad42f08678805f 0x6bc02a803505e2 0x1d1c3a8802f0fc2 0x2a2017c00b0062) (w 0x2c3a387510eb2 0x24c446b40358062 0xbc34a8035010e 0x2c00287450b3e)) (q (w 0x2c3aa800b014a 0x2e27f82d6800b 0x9041a383fd00ed 0xd601b8760805f) (w 0x1f84018831f005e 0x3f400d80050a12 0x1a0a017c053010e 0x21640b58587029e)))) (q (q (q (w 0xc341a380770d86 0x21c00d87e10062 0x1502026c02f00a6 0x1d84025804f8a9a) (w 0x14284802f009a 0x14c04380fd0036 0x10940728448805f 0x12e2da849f08b2)) (q (w 0x24cc47a85211121 0x142b0832b0bd6 0x1d940b18441092e 0xce4161812b041e) (w 0x17ac3ee84971512 0x15840038509102a 0xcac2dc80530fc2 0x6c5228241061a))) (q (q (w 0x136002802f0b5e 0x127c26281631185 0x16bc40a8a23092e 0x7c3b0409d861a) (w 0x13418f8a3d0153 0x1ada017c02f000a 0xbc00f8761009e 0x14c00d804d0a12)) (q (w 0x20c13d402f800a 0x172026c09702ae 0x52c0c180d900aa 0x13435580af0d96) (w 0x1f243e0834500b2 0xcac3f0802f0ac2 0x13600d80050482 0x3e2c48483001d))))) (q (q (q (q (w 0x1dac018804d0025 0x1e2017c02f003e 0xbf4035404d8296 0xff451e8a890666) (w 0x153428482410626 0x22e40b5835a809f 0x13c35a88590296 0x153447084bb07f6)) (q (w 0x15843aa85090e96 0x294195874d000a 0xbc3a3801b0fc2 0x238402740058062) (w 0x1f843a6874b0a9a 0x6e05287550e8e 0x266a017c01f0ed5 0x78c03e40318632))) (q (q (w 0x20240b281b1044a 0x23a027ca3900ce 0x3ec0f382b9032a 0x14e002807500de) (w 0x1741c683f7009d 0x26c11c840900a6 0x11cc07c804f8002 0x76c07c405380ea)) (q (w 0x2652029c05300ea 0x2435a405991e2 0xc7c01b405980b2 0x1405286b715f6) (w 0x90c3a5403780b2 0x1660438037806e 0x1d401682930912 0x11cc027802c80cf)))) (q (q (q (w 0x292027c07501f2 0x13c02c406b84ee 0x13e149802d00ce 0x16603a81db0621) (w 0x1dea01bc91b006d 0x167448e40678556 0x114c03386c10d16 0x1fb2033c00500ea)) (q (w 0x1414e893f1262 0x1d4229809900ce 0x16601b805880cf 0x21c02c806700d5) (w 0x164519805280b3 0xb4040404f809e 0x1ef43bd8347057a 0x1d9c363829d026e))) (q (q (w 0x1e82027c04f0ea2 0x16cc47e852f011a 0xc342ce85af113e 0x143cf807508a6) (w 0xa741a387a080a7 0x14c04383f903b6 0x1d743d386bf00ea 0x13e003804f0e8e)) (q (w 0x242a01dc29d0075 0xc3414e8889004a 0xec0168071036e 0x1d1435e8137093a) (w 0x13c3ad878f0f32 0x8e401586a2804b 0x224c01680090077 0x14043893f0b5e))))))) (q (q (q (q (q (q (w 0x8604d8020809f 0x26c019404f809e 0x13e0278033800a 0x504015809101b1) (w 0x26c0108087004e 0x1e4a015c04f004f 0x1e4408a8507008e 0x11e0028745053a)) (q (w 0x374366838b0129 0x140168071036e 0xae0158799008e 0xb41c089ab0ec1) (w 0x401989a9087a 0xac3af80a50eb6 0x60098025000a 0x2222012c02d0065))) (q (q (w 0x5bc51986c30132 0x246c01b8003010e 0x246c1b382410a12 0xe00080250482) (w 0x16bc44981d30075 0x140108087127e 0xe0008003004e 0x112c11e80d31531)) (q (w 0x4141ba89e91216 0xc3424e83651116 0x4f41764027853a 0x26dc045805f005a) (w 0x3433f81470ac2 0x9c35e829d061a 0x400187950e8a 0x5bc3b040038026)))) (q (q (q (w 0x143af8033005a 0x4001875b0e7e 0x1a404b82c88003 0x15c1ac86cc8007) (w 0x6dc03880dd00aa 0xe64000400d800a 0xe0a080028003 0x1c12000c01f0001)) (q (w 0xd1c0ed81b706a2 0x83407e875f053a 0x1ecc00280010bc6 0x1d2400287ad000a) (w 0x32009c0050f6a 0x24006c02d002a 0x28c00087b30026 0x55c0244013800a))) (q (q (w 0x1400987ac804f 0x2009c0050e92 0x293402e402b802a 0x33c01e803f002e) (w 0xce2f1820d005a 0x23ac336801d14f9 0x1f5c19a812b0266 0x2842f18033057a)) (q (w 0x37c25c8818806f 0xf401f805d00ca 0xdc3538939057a 0x4050802d061a) (w 0x11e00680008077 0x13e016814b04c5 0x13c01d80470d8d 0x8340ea403b8002))))) (q (q (q (q (w 0xec04340538bc6 0xaf437880528077 0x69c341893902be 0x23a202ac1170bc6) (w 0x15420d86c30296 0x41a387bd0bc6 0xee043803b061a 0x1a5435a82bd14f1)) (q (w 0x402780a10066 0x33c02940558ea2 0xcd433c82bd02be 0x1a541898117025e) (w 0x1b2029c0010d0a 0x14c35a80578956 0xec02a87510002 0x284353403b810e))) (q (q (w 0x11c00087991232 0xeda015c03b0056 0x6ec43f80290086 0x8cc0cd811d037e) (w 0x288c04f80110386 0xb7c003830d0012 0x141c159803b0b5e 0x2343a540098026)) (q (w 0x114c44f85b30a5e 0x125c33c84210986 0x45c53b87dd133e 0x16bc2ce82df0626) (w 0x62008c0010026 0x16e420d88b90006 0x4435a80010296 0xec00380090ea2)))) (q (q (q (w 0x102c2ae40038056 0x18c2f1801d0b96 0x5c29f884e8013 0x18c12780090312) (w 0x26000820d0066 0xc7c00485070069 0x29b402b835d0d6e 0x26000801f010e)) (q (w 0x11c00480a70ec1 0x4c001801f0ece 0xe044ad87608013 0x141c00486b710b2) (w 0x1d9c0008013008e 0x7c39f8003003e 0xa4c01340038006 0x43f0800c8013))) (q (q (w 0xa743a8400d8006 0x34001801f0ece 0x3600f86968007 0x652008c01f0ec5) (w 0x21401c80510412 0x16c016809702ae 0x1404380010906 0x425a801a8027)) (q (w 0x9c00040178006 0xb5c03b40138026 0x4c35086950a0a 0x140018001096a) (w 0x90405780168027 0x5e0098003005a 0x1a0a005c00b0005 0x4045815f126e)))))) (q (q (q (q (q (w 0x6618980030ac2 0x22c49b815f0cf1 0x158400080190016 0x5c09783130006) (w 0xb5c361400b8026 0xc36086b50a0a 0x1da009c0050016 0x52c03c802d0156)) (q (w 0x5e0098001096a 0x2c00b80450d29 0x28d4341400b8026 0x442c816b029e) (w 0x1e401680ab0006 0x2c00980870296 0x1d2a005c001061a 0x1d2442c838106c2))) (q (q (w 0xc00080130016 0x284351400b800a 0x8b422084a28027 0xce409584c9013a) (w 0x113432c80130482 0x154424b81510586 0x20543ee85190aa6 0xc3400184b503a6)) (q (w 0x14000801509ce 0xc2b085b90bd6 0x94c19a40138656 0xb5400087dd11ee) (w 0x15842dc85eb0026 0x1c186832b0006 0xb4c0b940138016 0x7242a985510586)))) (q (q (q (w 0x229c2b785050636 0x1584000874d0e92 0x1c00980050006 0x12e421e400b8016) (w 0xa4c01f803d06b2 0x19e412283370fc2 0x1584149808b02be 0xa7435a83130006)) (q (w 0x4bc00087e1009e 0x13c14e86950d6a 0x4043800b0fc2 0x4e000800b0012) (w 0xc3a4893112e1 0x4c14e80050b72 0x26000800b0012 0x2184018821305fd))) (q (q (w 0x1534266854f03da 0xc7c2ce80030a0a 0x1d6c006804b0ec2 0x13c04980a10d6e) (w 0x44003800101fa 0x29400280a3010e 0x1ed407e875e8017 0x24005400d800a)) (q (w 0x2c0b780a48017 0x4004800d0006 0x21c07e87608017 0x2e00580090002) (w 0x403089290091 0x1d7c3b1822f0d2e 0x2c00380030012 0x28a000c01f000a))))) (q (q (q (q (w 0x2a2003c0050012 0x1c29281690012 0x6001800b0002 0x21c3e880370731) (w 0x1e743aa830b053a 0xe62001c001004a 0x1fc344808b02be 0x1d5401680030ac2)) (q (w 0xe00080250f3a 0xc365804f0731 0xe00080250f3a 0x9d2003c0010111) (w 0x1b2a004c001004a 0x1aac16a8939009a 0x1eac000802d0142 0x400187550012))) (q (q (w 0x1e30f80068007 0xe0008003005d 0x1e72004c0010045 0xc14003400b8002) (w 0x5400440078612 0x401740098016 0x21c1a486888017 0x10401089b70d56)) (q (w 0xa6c03d80010ac2 0xc00086cb0012 0xa6c0048241144e 0x43d587550006) (w 0x419680010f3a 0x2e1cc80098016 0x1b2c06880d30c01 0xe0400388590522)))) (q (q (q (w 0x6844ad836d02f2 0x15843e084cd134a 0x1edc2d4878b0f96 0x1400480030002) (w 0xe044ad87c0800f 0x400187b710b2 0x1cc02e4009800a 0x25c041800f1472)) (q (w 0x1a244cf86ab057a 0x23c403f80af1512 0x1f4412080090d96 0x141c1538755000e) (w 0x1400180010f6e 0x7c000800b0ed6 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  intro h44 h60 h64 h75 h76 h100 h107 h123 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),Z2026,Z3327⟩,⟨Z333,(R Z1335 u89 89),Z2370,Z3909⟩,⟨Z671,Z1551,Z2654,Z4013⟩,⟨Z901,Z1765,Z2907,Z4094⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1144 21),Z2057,Z3519⟩,⟨Z459,Z1405,Z2402,Z3953⟩,⟨Z759,Z1573,(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨Z945,(R (R u100 Z1866 100) u108 108),(R u60 (R u57 Z2950 57) 60),(R Z4134 u115 115)⟩⟩,⟨⟨Z88,Z1200,Z2276,Z3651⟩,⟨(R u76 Z498 76),Z1503,(R Z2482 u108 108),Z3973⟩,⟨(R u76 Z804 76),Z1639,Z2796,(R Z4051 u91 91)⟩,⟨(R Z1015 u148 148),(R u101 Z1901 101),(R (R Z3180 u64 64) u190 190),(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z172 76),Z1230,Z2343,Z3820⟩,⟨(R (R u76 Z617 76) u108 108),Z1525,(R (R Z2589 u113 113) u122 122),Z3991⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1677 1) 37),Z2859,(R Z4072 u115 115)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R (R Z3237 u59 59) u191 191),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1108 85),(R u100 Z2043 100),Z3417⟩,⟨(R Z352 u69 69),(R (R Z1339 u89 89) u122 122),Z2374,(R Z3917 u127 127)⟩,⟨Z704,Z1558,(R u60 Z2665 60),Z4017⟩,⟨Z923,(R u100 Z1798 100),Z2911,Z4100⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1159 85),(R Z2086 u43 43),Z3525⟩,⟨Z478,Z1431,(R u107 Z2413 107),Z3959⟩,⟨(R Z776 u75 75),(R (R Z1601 u91 91) u127 127),Z2766,Z4036⟩,⟨Z957,(R u37 Z1873 37),(R u57 Z2954 57),Z4139⟩⟩,⟨⟨(R u1 Z103 1),Z1205,(R Z2299 u173 173),Z3666⟩,⟨Z502,Z1510,(R Z2486 u108 108),Z3979⟩,⟨(R u76 Z809 76),Z1649,Z2804,(R Z4057 u91 91)⟩,⟨Z1021,(R u37 Z1907 37),Z3199,Z4159⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1242 57),Z2349,Z3866⟩,⟨Z645,Z1533,Z2601,Z3999⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R (R Z2880 u64 64) u184 184),Z4077⟩,⟨(R u85 Z1064 85),(R u101 Z1985 101),Z3310,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),(R u100 Z2048 100),Z3430⟩,⟨Z402,(R (R Z1366 u59 59) u155 155),Z2379,Z3943⟩,⟨Z721,Z1562,(R u100 Z2692 100),Z4021⟩,⟨Z929,(R u100 Z1848 100),(R u57 Z2923 57),Z4116⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2161,Z3602⟩,⟨(R u76 Z486 76),(R (R Z1442 u91 91) u124 124),(R u107 Z2426 107),Z3963⟩,⟨Z781,(R Z1627 u160 160),Z2771,Z4042⟩,⟨(R (R Z984 u91 91) u115 115),(R u101 Z1889 101),(R u57 Z3111 57),Z4143⟩⟩,⟨⟨(R u65 Z126 65),Z1217,(R (R Z2325 u105 105) u125 125),Z3703⟩,⟨Z524,Z1514,Z2548,Z3983⟩,⟨Z813,Z1653,Z2814,(R Z4061 u91 91)⟩,⟨Z1033,(R u101 Z1932 101),(R (R Z3207 u122 122) u125 125),(R Z4164 u127 127)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1288,Z2359,Z3898⟩,⟨Z657,Z1540,(R (R Z2616 u59 59) u179 179),(R Z4003 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),Z2886,Z4085⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),Z3317,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1140 21),Z2052,Z3495⟩,⟨(R u1 Z408 1),(R u60 Z1398 60),Z2385,Z3947⟩,⟨Z728,Z1569,(R u37 (R u21 Z2716 21) 37),(R Z4027 u115 115)⟩,⟨Z936,(R u100 Z1856 100),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4120⟩⟩,⟨⟨(R u65 Z67 65),Z1193,(R (R Z2169 u108 108) u122 122),Z3639⟩,⟨Z492,(R u85 Z1481 85),Z2465,Z3967⟩,⟨Z791,(R (R Z1631 u64 64) u160 160),Z2790,Z4046⟩,⟨Z993,(R u101 Z1894 101),Z3158,(R Z4148 u115 115)⟩⟩,⟨⟨Z141,Z1225,Z2336,Z3757⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1518,(R Z2565 u178 178),Z3987⟩,⟨Z818,Z1658,Z2829,Z4066⟩,⟨Z1038,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨Z291,(R Z1312 u154 154),Z2366,(R Z3902 u91 91)⟩,⟨(R Z666 u69 69),Z1544,Z2648,Z4007⟩,⟨Z896,(R u100 Z1754 100),Z2902,(R Z4089 u115 115)⟩,⟨(R u21 Z1078 21),Z2009,Z3322,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),Z2031,Z3328⟩,⟨Z335,(R (R Z1336 u89 89) u122 122),Z2371,(R Z3911 u115 115)⟩,⟨Z684,Z1553,(R u60 Z2656 60),Z4014⟩,⟨Z903,Z1784,Z2908,Z4095⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R Z1154 u151 151),Z2061,Z3521⟩,⟨Z465,(R u60 Z1407 60),(R Z2404 u43 43),(R Z3954 u115 115)⟩,⟨(R Z772 u75 75),Z1574,Z2753,(R Z4033 u127 127)⟩,⟨Z946,(R (R u100 Z1868 100) u108 108),(R u57 Z2951 57),Z4135⟩⟩,⟨⟨(R u1 Z90 1),Z1201,(R u37 Z2278 37),Z3661⟩,⟨(R u76 Z499 76),Z1504,(R Z2483 u108 108),(R Z3974 u115 115)⟩,⟨Z806,Z1640,Z2797,(R Z4052 u91 91)⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),(R (R Z3181 u64 64) u190 190),Z4154⟩⟩,⟨⟨(R u100 Z174 100),Z1231,Z2345,Z3823⟩,⟨Z621,Z1527,(R Z2590 u113 113),Z3992⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2862,Z4073⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z3304,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),Z2045,Z3424⟩,⟨Z353,(R (R Z1363 u59 59) u155 155),Z2375,Z3940⟩,⟨Z715,Z1559,(R u100 Z2685 100),(R Z4018 u91 91)⟩,⟨Z924,(R u107 (R u100 Z1800 100) 107),(R u57 Z2915 57),(R Z4101 u127 127)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2117,Z3545⟩,⟨Z479,(R u76 Z1432 76),(R u107 Z2415 107),(R Z3960 u127 127)⟩,⟨Z777,Z1606,Z2767,Z4037⟩,⟨Z959,(R u37 Z1874 37),(R u57 Z2955 57),(R Z4140 u127 127)⟩⟩,⟨⟨(R u1 Z104 1),Z1206,(R u101 Z2304 101),Z3668⟩,⟨Z504,Z1511,(R Z2487 u108 108),(R Z3980 u127 127)⟩,⟨(R u76 Z810 76),Z1650,Z2806,(R (R Z4058 u91 91) u115 115)⟩,⟨Z1022,(R u37 Z1908 37),Z3204,(R Z4160 u127 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u57 Z1245 57),Z2351,Z3868⟩,⟨Z648,Z1537,Z2606,Z4000⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R (R Z2881 u64 64) u184 184),(R Z4078 u127 127)⟩,⟨(R u85 Z1065 85),(R u101 Z1986 101),(R (R Z3312 u124 124) u127 127),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R u100 Z2049 100),Z3445⟩,⟨Z404,Z1394,Z2380,Z3944⟩,⟨Z723,Z1563,(R (R Z2695 u115 115) u124 124),Z4023⟩,⟨Z930,(R u100 Z1850 100),(R u57 Z2925 57),(R Z4117 u115 115)⟩⟩,⟨⟨(R u65 Z64 65),Z1187,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3608⟩,⟨(R u76 Z488 76),Z1447,(R Z2432 u127 127),Z3964⟩,⟨Z785,(R (R Z1628 u64 64) u160 160),Z2776,(R Z4043 u115 115)⟩,⟨(R (R Z988 u91 91) u115 115),(R u101 Z1890 101),(R u57 Z3112 57),Z4144⟩⟩,⟨⟨(R u65 Z127 65),Z1219,Z2329,Z3742⟩,⟨Z529,Z1515,Z2560,Z3984⟩,⟨(R u76 Z814 76),Z1655,Z2815,(R Z4063 u91 91)⟩,⟨Z1034,(R u101 Z1933 101),(R (R Z3209 u122 122) u125 125),(R Z4167 u127 127)⟩⟩,⟨⟨Z284,(R Z1309 u154 154),Z2361,Z3899⟩,⟨Z660,Z1541,(R (R Z2618 u59 59) u179 179),(R Z4004 u115 115)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),Z2897,Z4086⟩,⟨(R u85 Z1073 85),(R u101 Z1997 101),Z3318,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1141 21),(R u100 Z2054 100),Z3500⟩,⟨(R u1 Z415 1),Z1399,Z2390,Z3948⟩,⟨Z730,Z1570,(R u37 (R u21 Z2719 21) 37),Z4028⟩,⟨Z941,(R u100 Z1857 100),(R u60 (R u57 Z2947 57) 60),Z4122⟩⟩,⟨⟨(R u65 Z69 65),Z1196,(R u123 (R u107 Z2213 107) 123),Z3644⟩,⟨Z495,(R u85 Z1487 85),Z2471,Z3968⟩,⟨Z792,(R (R Z1632 u64 64) u160 160),Z2791,Z4048⟩,⟨(R Z1011 u148 148),(R u101 Z1895 101),Z3166,(R Z4149 u115 115)⟩⟩,⟨⟨Z147,Z1226,Z2339,Z3810⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1519,Z2583,Z3988⟩,⟨Z819,Z1659,Z2830,Z4068⟩,⟨Z1039,(R u101 Z1939 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1039⟩⟩,⟨⟨(R Z296 u69 69),(R Z1313 u154 154),Z2367,Z3904⟩,⟨(R Z668 u69 69),Z1545,(R u60 Z2649 60),Z4008⟩,⟨Z897,Z1755,Z2903,(R Z4090 u115 115)⟩,⟨(R u21 Z1080 21),Z2011,Z3323,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1106 85),(R Z2033 u36 36),Z3351⟩,⟨(R Z349 u69 69),(R (R Z1337 u89 89) u122 122),Z2372,Z3913⟩,⟨Z698,Z1554,(R u60 Z2658 60),(R Z4015 u127 127)⟩,⟨Z906,(R (R Z1787 u36 36) u43 43),Z2909,Z4096⟩⟩,⟨⟨Z35,(R u85 Z1156 85),(R u57 Z2070 57),Z3522⟩,⟨Z469,(R u60 Z1409 60),(R u107 Z2409 107),Z3956⟩,⟨(R Z773 u75 75),Z1582,Z2764,(R Z4034 u91 91)⟩,⟨Z954,(R (R u100 Z1869 100) u108 108),(R u57 Z2952 57),Z4136⟩⟩,⟨⟨(R u1 Z92 1),Z1202,(R u37 Z2281 37),Z3663⟩,⟨(R u76 Z500 76),Z1506,(R Z2484 u108 108),Z3976⟩,⟨Z807,Z1643,Z2802,(R Z4054 u91 91)⟩,⟨Z1019,Z1905,(R (R Z3182 u64 64) u190 190),Z4155⟩⟩,⟨⟨(R u76 Z175 76),Z1232,Z2346,Z3825⟩,⟨Z622,Z1530,(R (R Z2591 u113 113) u122 122),Z3995⟩,⟨Z827,(R u101 (R u65 Z1692 65) 101),Z2863,Z4074⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),Z3305,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1111 85),Z2046,Z3427⟩,⟨Z384,(R (R Z1364 u59 59) u155 155),Z2377,Z3941⟩,⟨Z719,Z1560,Z2686,Z4019⟩,⟨Z925,(R u107 Z1809 107),(R u57 Z2916 57),(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1168 85),Z2135,Z3546⟩,⟨(R Z480 u12 12),(R u76 Z1434 76),Z2417,Z3961⟩,⟨Z779,Z1608,Z2768,Z4039⟩,⟨Z962,(R u37 Z1875 37),(R u57 Z2956 57),(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1213,(R u101 Z2311 101),Z3670⟩,⟨Z505,Z1512,(R u57 Z2490 57),Z3981⟩,⟨Z811,Z1651,Z2811,(R Z4059 u91 91)⟩,⟨Z1027,(R u37 Z1911 37),(R (R Z3205 u122 122) u125 125),(R Z4161 u127 127)⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1248 57),Z2356,Z3896⟩,⟨Z651,Z1538,Z2607,Z4001⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R (R Z2884 u64 64) u184 184),Z4081⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R (R Z3313 u124 124) u127 127),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1132 21),(R u100 Z2050 100),Z3488⟩,⟨Z405,Z1395,Z2381,(R Z3945 u91 91)⟩,⟨Z724,Z1565,Z2700,Z4025⟩,⟨Z932,(R u100 Z1851 100),(R u57 Z2927 57),Z4118⟩⟩,⟨⟨(R u65 Z65 65),Z1190,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3632⟩,⟨(R u76 Z489 76),(R u21 Z1449 21),Z2435,(R Z3965 u91 91)⟩,⟨Z786,(R (R Z1629 u64 64) u160 160),Z2777,Z4044⟩,⟨Z989,(R u101 Z1891 101),(R u57 Z3117 57),Z4146⟩⟩,⟨⟨(R u65 Z130 65),Z1221,Z2332,Z3752⟩,⟨(R (R Z534 u12 12) u43 43),Z1516,(R Z2562 u178 178),(R Z3985 u91 91)⟩,⟨(R u76 Z815 76),Z1656,Z2823,(R (R Z4064 u91 91) u127 127)⟩,⟨Z1036,(R u101 Z1934 101),(R Z3210 u122 122),Z1036⟩⟩,⟨⟨Z286,(R Z1310 u154 154),Z2362,Z3900⟩,⟨Z663,Z1542,(R (R Z2619 u59 59) u179 179),Z4005⟩,⟨Z883,(R u100 Z1752 100),Z2899,Z4087⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z3319,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1142 21),(R u100 Z2055 100),Z3501⟩,⟨(R u65 Z437 65),(R u60 Z1401 60),Z2392,Z3950⟩,⟨Z731,Z1571,(R u37 (R u21 Z2720 21) 37),Z4029⟩,⟨Z943,(R u100 Z1860 100),(R u60 (R u57 Z2948 57) 60),(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),Z1197,(R (R u107 (R (R Z2218 u75 75) u105 105) 107) u108 108),Z3645⟩,⟨(R u76 Z496 76),Z1500,Z2475,Z3970⟩,⟨Z793,Z1634,Z2792,(R Z4049 u127 127)⟩,⟨(R Z1013 u148 148),(R u101 Z1896 101),Z3175,(R Z4150 u115 115)⟩⟩,⟨⟨Z153,Z1227,Z2341,Z3816⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1520,Z2586,Z3989⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1666 1) 37),Z2842,Z4070⟩,⟨Z1040,Z1957,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R Z298 u69 69),(R Z1314 u154 154),Z2368,Z3905⟩,⟨(R Z669 u69 69),Z1547,Z2651,Z4009⟩,⟨Z898,Z1758,Z2904,Z4091⟩,⟨(R u21 Z1081 21),Z2019,Z3325,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1107 85),(R u100 Z2042 100),Z3412⟩,⟨(R Z350 u69 69),(R (R Z1338 u89 89) u122 122),Z2373,Z3916⟩,⟨Z701,Z1557,(R u60 Z2662 60),(R Z4016 u127 127)⟩,⟨Z920,(R u107 (R u100 Z1796 100) 107),Z2910,Z4099⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1157 85),(R u57 Z2074 57),Z3524⟩,⟨Z476,(R u60 Z1412 60),Z2412,Z3957⟩,⟨(R Z775 u75 75),Z1587,Z2765,Z4035⟩,⟨Z956,(R (R u100 Z1870 100) u108 108),(R u57 Z2953 57),Z4137⟩⟩,⟨⟨(R u1 Z102 1),Z1203,(R u37 Z2290 37),Z3665⟩,⟨(R u76 Z501 76),Z1507,Z2485,Z3977⟩,⟨(R u76 Z808 76),Z1646,Z2803,(R Z4056 u91 91)⟩,⟨Z1020,(R u37 Z1906 37),(R (R Z3184 u64 64) u190 190),Z4158⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z1239 57),Z2348,Z3854⟩,⟨(R Z643 u5 5),Z1532,(R (R Z2592 u113 113) u122 122),Z3996⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2875,Z4075⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),Z3306,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,Z2047,Z3428⟩,⟨Z399,(R (R Z1365 u59 59) u155 155),Z2378,Z3942⟩,⟨Z720,Z1561,(R u100 Z2689 100),Z4020⟩,⟨Z927,(R u100 Z1845 100),(R u57 Z2918 57),Z4115⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1169 85),(R Z2142 u170 170),Z3547⟩,⟨(R Z481 u12 12),(R u76 Z1437 76),(R u107 Z2421 107),Z3962⟩,⟨Z780,Z1609,Z2770,Z4041⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R u57 Z3106 57),Z4142⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R u101 Z2317 101),Z3690⟩,⟨Z510,Z1513,Z2541,Z3982⟩,⟨Z812,Z1652,Z2813,(R Z4060 u91 91)⟩,⟨Z1031,(R u37 Z1913 37),(R (R Z3206 u122 122) u125 125),Z4163⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u57 Z1251 57),Z2358,Z3897⟩,⟨Z654,Z1539,(R (R Z2615 u59 59) u179 179),Z4002⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1734 u36 36),(R (R Z2885 u64 64) u184 184),Z4082⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R (R Z3315 u124 124) u127 127),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1133 21),Z2051,Z3491⟩,⟨Z406,Z1396,Z2382,Z3946⟩,⟨Z725,Z1566,(R u37 (R u21 Z2710 21) 37),Z4026⟩,⟨Z934,(R u100 Z1854 100),(R u57 Z2928 57),Z4119⟩⟩,⟨⟨(R u65 Z66 65),Z1191,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3637⟩,⟨Z491,(R Z1470 u157 157),(R (R Z2459 u64 64) u176 176),Z3966⟩,⟨Z787,(R (R Z1630 u64 64) u160 160),Z2778,Z4045⟩,⟨Z990,(R u101 Z1892 101),(R u57 Z3118 57),(R Z4147 u127 127)⟩⟩,⟨⟨(R Z139 u75 75),Z1223,Z2335,Z3756⟩,⟨(R u76 (R Z612 u75 75) 76),Z1517,(R Z2563 u178 178),(R Z3986 u91 91)⟩,⟨(R u76 Z816 76),Z1657,Z2824,Z4065⟩,⟨Z1037,(R u101 Z1936 101),Z3226,Z1037⟩⟩,⟨⟨Z288,(R Z1311 u154 154),Z2365,Z3901⟩,⟨(R Z665 u69 69),Z1543,Z2647,Z4006⟩,⟨Z894,(R u100 Z1753 100),Z2901,Z4088⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z3321,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1143 21),(R u100 Z2056 100),Z3517⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u60 Z1403 60),Z2398,Z3952⟩,⟨(R Z748 u143 143),Z1572,(R u101 (R u85 Z2736 85) 101),Z4030⟩,⟨Z944,(R (R u100 Z1865 100) u108 108),(R u60 (R u57 Z2949 57) 60),Z4133⟩⟩,⟨⟨(R u65 Z71 65),Z1199,(R u60 (R u44 Z2235 44) 60),Z3649⟩,⟨(R u76 Z497 76),Z1501,Z2476,Z3972⟩,⟨Z797,Z1637,Z2793,(R Z4050 u91 91)⟩,⟨(R Z1014 u148 148),(R u101 Z1898 101),(R (R Z3179 u64 64) u190 190),(R Z4152 u115 115)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1229,Z2342,Z3817⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1524,(R (R Z2588 u113 113) u122 122),Z3990⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2858 u115 115) u127 127),Z4071⟩,⟨Z1041,Z1958,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1041⟩⟩,⟨⟨Z331,Z1325,Z2369,Z3907⟩,⟨(R Z670 u69 69),Z1550,(R u60 Z2652 60),Z4010⟩,⟨Z899,Z1763,Z2906,Z4092⟩,⟨(R u21 Z1083 21),Z2025,Z3326,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
