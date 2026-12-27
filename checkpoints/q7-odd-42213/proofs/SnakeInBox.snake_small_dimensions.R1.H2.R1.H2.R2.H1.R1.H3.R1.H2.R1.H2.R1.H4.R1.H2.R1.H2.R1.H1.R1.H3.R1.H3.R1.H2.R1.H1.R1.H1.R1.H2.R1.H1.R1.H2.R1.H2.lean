import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2613472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 127008023044231) (lf 62129856946225)) (node (node (lf 112710479126669) (lf 1753123) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 132506252353743) (lf 8389615707)) (node (node (lf 2214780937) (lf 126456722931776) (lf 2214780937) (lf 2214780937)) (lf 864792845495992488) (lf 123710025195679) (lf 141303956119745)) (node (node (lf 88521357631633) (lf 16644964464) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405495) (lf 132506789404873) (lf 3375425))) (node (node (node (lf 872488965) (lf 139647641436176) (lf 872488965) (lf 872488965)) (lf 1532067) (lf 12175328519692063703106) (lf 9445818463007429755056)) (node (node (lf 927837191354310790) (lf 17046986878) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550840499) (lf 14698602707) (lf 14020088513050138345532)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 123710025212065) (lf 3293453)) (node (lf 1466531) (lf 9371810785588751483038) (lf 893035) (lf 3260747))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 14832771277) (lf 2056437)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 14832853203) (lf 14093884496544902529118)) (node (node (lf 6936696433977169445004) (lf 2031816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 15906709701) (lf 3359007)) (node (lf 12148056197) (lf 9445602264933595545776) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 110512261111943) (lf 138549069316126) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446959) (lf 6375989263) (lf 16712114357)) (node (node (lf 98966516703364) (lf 13087719478) (lf 98966516703364) (lf 98966516703364)) (lf 105015642742935) (lf 12839492372788972978204) (lf 141304359002337)) (node (node (lf 105014032031895) (lf 16913268860) (lf 105014032031895) (lf 105014032031895)) (lf 9298010295745849426076) (lf 108203214782563297027211302) (lf 3309867)) (node (lf 127005875364007) (lf 13758963909) (lf 132507192058063) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 110514274869385) (lf 13577312605488510795824)) (node (node (lf 918828892453707908) (lf 15435874339) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 132505178579145) (lf 17114833147)) (node (node (lf 270345) (lf 16644571200) (lf 270345) (lf 270345)) (lf 1116998273120764072) (lf 140202833862863) (lf 3162371)) (node (node (lf 123708011454623) (lf 17047683198) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117047) (lf 128108608430249) (lf 3522881))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 1695939) (lf 958547)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 761877) (lf 139105067180221)) (node (node (lf 981886983952621714) (lf 2031683) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 141302345474257) (lf 3375385)) (node (lf 29139809902597) (lf 1441187619047702576) (lf 1958123) (lf 3391829))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 15906480325) (lf 2056419)) (node (node (lf 29139004465171) (lf 13423247412) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 16846151899) (lf 14093884494345342271550)) (node (node (lf 8117414157133615890572) (lf 15436791910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 1099005867595432100) (lf 3227941)) (node (lf 56628003282983) (lf 9445602263833815416992) (lf 15906480301) (lf 3342701))) (node (node (node (lf 756683911430455428) (lf 12080021539) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416572945) (lf 14966972615) (lf 8523800679)) (node (node (lf 3691241495) (lf 126456051843126) (lf 3691241495) (lf 3691241495)) (lf 855785096552431766) (lf 139103322218701) (lf 141304358969537)) (node (node (lf 8191210140627843104918) (lf 131956831289446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244511) (lf 1071984270166999238) (lf 3424565)) (node (lf 8486285992611741450374) (lf 918844288368394372) (lf 132507191861423) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 1044949476249747652) (lf 132507192107217)) (node (node (lf 9961593105863934074886) (lf 1925283) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8855301943827363070096) (lf 132506252353737) (lf 17114816699)) (node (node (lf 32437673631771) (lf 1638595) (lf 32437673631771) (lf 32437673631771)) (lf 16845873339) (lf 122610245099679) (lf 3293443)) (node (lf 864779649745649808) (lf 140200551866551) (lf 16712016073) (lf 3293509))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 1679437) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 15033761832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950764785684) (lf 122060220809366) (lf 9445872513900345131228)) (node (node (lf 103914654638235) (lf 17046683715) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810925) (lf 1013431976714698912) (lf 3490073)) (node (lf 95119098552453) (lf 106115691421857) (lf 68727060930637) (lf 3391835))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 15906480269) (lf 1859763)) (node (node (lf 172037) (lf 12080472116) (lf 172037) (lf 172037)) (lf 11437512780695877238806) (lf 9224371956933029675162) (lf 140204578824383)) (node (node (lf 52231030431771) (lf 2031830) (lf 52231030431771) (lf 52231030431771)) (lf 103915996946589) (lf 61029942616103) (lf 3408169)) (node (lf 56628540137479) (lf 680003) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 900812294115631236) (lf 12885426211) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751783081) (lf 16040714383) (lf 141303956185273)) (node (node (lf 118209782145171) (lf 16644489270) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 1008927827197264028) (lf 141304224751857)) (node (node (lf 1318945) (lf 16107044971) (lf 1318945) (lf 1318945)) (lf 69823350956087) (lf 1071983720075411622) (lf 3359031)) (node (lf 10920688686960707141640) (lf 127007486189767) (lf 140203773255855) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 1044949476249747592) (lf 9445818464107210014928)) (node (node (lf 113810124972175) (lf 2031779) (lf 113810124972175) (lf 113810124972175)) (lf 3557187603) (lf 8855378520966094717072) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 1835203) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3514795)) (node (lf 417827) (lf 140200551833759) (lf 136905372803241) (lf 3342663))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 7315497029) (lf 811091)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 1794139) (lf 9335178535360133824700)) (node (node (lf 103914654638229) (lf 15436677222) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 1153045214430625952) (lf 3391773)) (node (lf 11342749829) (lf 106115557171361) (lf 16980517101) (lf 3514795))) (node (node (node (lf 2751537157) (lf 126454441230366) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 6376005711) (lf 8389566517)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 68725718605853) (lf 1153061708313116862)) (node (node (lf 88521357615255) (lf 1835115) (lf 88521357615255) (lf 88521357615255)) (lf 7084401006900703232156) (lf 108203214782563847118798918) (lf 3162411)) (node (lf 100616656707719) (lf 1728707) (lf 69826572574767) (lf 3359091))) (node (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 62127843418129) (lf 136905574121656)) (node (node (lf 118209782145159) (lf 13087801408) (lf 118209782145159) (lf 118209782145159)) (lf 106115288703145) (lf 69825364353055) (lf 141304224686273)) (node (node (lf 2214846481) (lf 16912449643) (lf 2214846481) (lf 2214846481)) (lf 69823216672815) (lf 16712016103) (lf 3506487)) (node (lf 10920940892388331913224) (lf 127007083520135) (lf 9372026984762365821102) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 86871082516496) (lf 548869) (lf 548869)) (lf 101716705222821) (lf 7896134315035445444742) (lf 62129722499121)) (node (node (lf 112710479093893) (lf 1753251) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607917) (lf 123709085573265) (lf 8389615675)) (node (node (lf 270359) (lf 12885778496) (lf 270359) (lf 270359)) (lf 1116998273120780468) (lf 123710025162959) (lf 141303419248833)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 2483101701) (lf 86871887822876) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 1695949) (lf 974965)) (node (node (lf 82209907429036952849072136) (lf 98967321215016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170899) (lf 14430134419) (lf 114852565098911132447113276)) (node (node (lf 981871590655615122) (lf 1597547) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 141302345490641) (lf 3211535)) (node (lf 1859747) (lf 9371810785588483047582) (lf 909419) (lf 3293515))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 15906513101) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002839869819446395028) (lf 16846135515) (lf 14093884496544902529086)) (node (node (lf 8117288054694580748428) (lf 16913072252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 1099008067021586628) (lf 3490079)) (node (lf 6641602578041397330052) (lf 9445602264933595545760) (lf 132507057627309) (lf 3539303))) (node (node (node (lf 110510650499205) (lf 139648580960286) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 14027448519) (lf 2072821)) (node (node (lf 1237015) (lf 13423263798) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 17047486590) (lf 105014032031887) (lf 105014032031887)) (lf 9298023808193998979228) (lf 131407277777095) (lf 3326251)) (node (lf 127005338427527) (lf 112713432342661) (lf 132507192058031) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 128107132035271) (lf 13577312605488242360368)) (node (node (lf 17043571204103) (lf 15436374118) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320616) (lf 114912724066449) (lf 16980599003)) (node (node (lf 1261025489326342152) (lf 138551351017536) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 4228341787) (lf 123710025097375) (lf 3187075)) (node (node (lf 123705863938193) (lf 139654889193596) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 16712081641) (lf 3547567))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 1794255) (lf 958515)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 12544308438262308438036) (lf 141304224653501)) (node (node (lf 1286173) (lf 2031811) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 141302345474209) (lf 3408153)) (node (lf 10773096719422698307588) (lf 1441187619047702560) (lf 1925347) (lf 3424597))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 13758931085) (lf 2056403)) (node (node (lf 3556941843) (lf 14362771508) (lf 3556941843) (lf 3556941843)) (lf 11437260579116744491030) (lf 14967070875) (lf 141304358985967)) (node (node (lf 1302559) (lf 1753195) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 1099008066618687652) (lf 3309861)) (node (lf 56628540153895) (lf 1597507) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 12080930868) (lf 900799099506311300) (lf 900799099506311300)) (lf 62126769446953) (lf 16040714439) (lf 8523800631)) (node (node (lf 3691175943) (lf 12214689846) (lf 3691175943) (lf 3691175943)) (lf 855784546461073558) (lf 123709890863261) (lf 141304358904033)) (node (node (lf 8191210140627843104910) (lf 16644882534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823350956091) (lf 1071984270166999206) (lf 3473717)) (node (lf 8486322024707295297670) (lf 1630279) (lf 140203773452495) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 13422952464) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 141303419363537)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 123709085524113) (lf 16846119099)) (node (node (lf 50029859676187) (lf 1753155) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 140202699612319) (lf 3326211)) (node (lf 1335331) (lf 140200551866527) (lf 16712016041) (lf 3342661))) (node (node (node (lf 10000375941) (lf 13423050780) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 6241787981) (lf 1007715)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 11363716796102272647188) (lf 118211594469526) (lf 9445872513900345131196)) (node (node (lf 121506840682651) (lf 17047249022) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810909) (lf 1153045214564941984) (lf 3522841)) (node (lf 11611218085) (lf 141300197744829) (lf 68727060930605) (lf 3277149))) (node (node (node (lf 1122313) (lf 13423067166) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 434197) (lf 15772057652) (lf 434197) (lf 434197)) (lf 11437512784544503480342) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 86440483642843358226989070) (lf 16913186940) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100905971885) (lf 61029808365607) (lf 3424553)) (node (lf 88859811084653856798556166) (lf 811075) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (lf 97318524493969) (lf 8781650092566125265038) (lf 140754200461544)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 106115288719529) (lf 1135028616763637916) (lf 141304224751841)) (node (node (lf 2214846493) (lf 16108052592) (lf 2214846493) (lf 2214846493)) (lf 69823350956079) (lf 1908841) (lf 3408183)) (node (lf 10920940892388331929636) (lf 113812943986823) (lf 9372026984762366017742) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 1044949476249731208) (lf 8892402629997261095088)) (node (node (lf 113811198713999) (lf 16912449571) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 1728595) (lf 14020088513050675347548)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 140202699514015) (lf 3547567)) (node (lf 811043) (lf 140200551768223) (lf 132506789159081) (lf 3162443))) (node (node (node (lf 13221666949) (lf 10469859356) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 5167947789) (lf 811059)) (node (node (lf 10403111059) (lf 16644374568) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 6376104027) (lf 9445872510601273245884)) (node (node (lf 103914654638221) (lf 1638507) (lf 103914654638221) (lf 103914654638221)) (lf 106115557187741) (lf 1859683) (lf 3440925)) (node (lf 99517413499013) (lf 106115557105825) (lf 16175177933) (lf 3359079))) (node (node (node (lf 2751602697) (lf 10604077086) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 7449747535) (lf 958517)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091735) (lf 8389369933) (lf 1148555359906676926)) (node (node (lf 88521357582479) (lf 1925344) (lf 88521357582479) (lf 88521357582479)) (lf 9298023808194401697964) (lf 108203214782563847118798886) (lf 3195179)) (node (lf 127005875314855) (lf 1859779) (lf 69826438291535) (lf 3391859))) (node (node (node (lf 9887797121270329483268) (lf 1597603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 123709085573321) (lf 140754200363192)) (node (node (lf 819742003734659206) (lf 13423345728) (lf 819742003734659206) (lf 819742003734659206)) (lf 136902151184565) (lf 1576312102422429726) (lf 141304224555201)) (node (node (lf 4362346527) (lf 16913358972) (lf 4362346527) (lf 4362346527)) (lf 69823216672799) (lf 15638257865) (lf 3522871)) (node (lf 101716168335525) (lf 127008023109831) (lf 9372022478413690945710) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 10939924496) (lf 548871) (lf 548871)) (lf 101716168319113) (lf 8486430125394151096454) (lf 13577312605488510992464)) (node (node (lf 112711552966797) (lf 1835043) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 132505178595473) (lf 8523833435)) (node (node (lf 188425) (lf 15772155968) (lf 188425) (lf 188425)) (lf 1116994424628740264) (lf 140202833862871) (lf 9482770506747171700928)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 136904835915977) (lf 3440961))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 1679555) (lf 1007733)) (node (node (lf 82209907429036952849055752) (lf 100066832859176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550856883) (lf 14698569875) (lf 14020088509751603462204)) (node (node (lf 981886983952629915) (lf 16107044931) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 123710025113761) (lf 3457297)) (node (lf 1351717) (lf 1581121) (lf 1007723) (lf 3342667))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 14027432077) (lf 2007251)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 14832853147) (lf 14093884496544902398014)) (node (node (lf 8117414157133615939732) (lf 17047289982) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 1099008067021586596) (lf 3522847)) (node (lf 1368103) (lf 9445602264933595480224) (lf 16980484301) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 11274616867) (lf 110512261111941) (lf 110512261111941)) (lf 62125695672361) (lf 14966989007) (lf 16980549813)) (node (node (lf 2080563219) (lf 14362787894) (lf 2080563219) (lf 2080563219)) (lf 855785096552530070) (lf 123709890977949) (lf 141304358969585)) (node (node (lf 105014031999119) (lf 15435915366) (lf 105014031999119) (lf 105014031999119)) (lf 1564735) (lf 128108608413863) (lf 3375413)) (node (lf 127005875298439) (lf 13490495621) (lf 140203907735759) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 114912455614601) (lf 13577312604388730732592)) (node (node (lf 25840603766799) (lf 1925155) (lf 25840603766799) (lf 25840603766799)) (lf 8855234388183685070992) (lf 132506252353741) (lf 16980598971)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 140202833862815) (lf 3227907)) (node (lf 123708011454621) (lf 140200686117023) (lf 16175145161) (lf 3178821))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 1794243) (lf 1007735)) (node (node (lf 7674638256168252850316) (lf 13423149096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 118211661586583) (lf 141304224522429)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 141302345375905) (lf 3424537)) (node (lf 10773132750418740527108) (lf 1441187619047604256) (lf 2056427) (lf 3490133))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 15906611405) (lf 2056371)) (node (node (lf 3557007381) (lf 15033860148) (lf 3557007381) (lf 3557007381)) (lf 11437512784544503578662) (lf 14698569883) (lf 141304358985951)) (node (node (lf 34636696870935) (lf 1925334) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472877) (lf 1099008067021340836) (lf 3227943)) (node (lf 56627600613383) (lf 565315) (lf 9298240007368015970476) (lf 3375473))) (node (node (node (lf 900812293645844612) (lf 12214255651) (lf 900812293645844612) (lf 900812293645844612)) (lf 62125695639569) (lf 13893165199) (lf 7986798647)) (node (node (lf 100615985488019) (lf 15772074038) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719541) (lf 139103322218653) (lf 141304358904001)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356211759) (lf 1044962122311188646) (lf 3506485)) (node (lf 1384489) (lf 1468216364241534982) (lf 140203773452463) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 14362476560) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 8560226109437932765320) (lf 141303419347153)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 132505178546321) (lf 9372081034554964132026)) (node (node (lf 10404369013426366930962) (lf 1753283) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824091) (lf 140202699579599) (lf 3350935)) (node (lf 303139) (lf 105015642808479) (lf 15638012073) (lf 3227975))) (node (node (node (lf 11074117765) (lf 14362574876) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 7315529805) (lf 1007699)) (node (node (lf 82814444134824463330082835) (lf 11275165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363716799950764670996) (lf 122060220711062) (lf 9445872513900345000124)) (node (node (lf 103914386186381) (lf 1753288) (lf 103914386186381) (lf 103914386186381)) (lf 68723570745373) (lf 9445746397716005126304) (lf 3277083)) (node (lf 99517145063557) (lf 106115691389089) (lf 13429734148749316948012) (lf 3211615))) (node (node (node (lf 2751537159) (lf 14362591262) (lf 2751537159) (lf 2751537159)) (lf 16040583343) (lf 1695823) (lf 1126034062429536434)) (node (node (lf 3557007381) (lf 131953475846196) (lf 3557007381) (lf 3557007381)) (lf 101717107957927) (lf 8389369947) (lf 1153061709118554302)) (node (node (lf 86441664369572614550798358) (lf 17047404670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 65428391780391) (lf 3457321)) (node (lf 100617059377319) (lf 1614019) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 15944059559941) (lf 548899) (lf 15944059559941) (lf 15944059559941)) (lf 132503030849705) (lf 1712209) (lf 1153058410180968632)) (node (node (lf 118208171532423) (lf 139650191573046) (lf 118208171532423) (lf 118208171532423)) (lf 136902151184567) (lf 1826911) (lf 141304224751809)) (node (node (lf 18144022470673) (lf 2031723) (lf 18144022470673) (lf 18144022470673)) (lf 69823350956063) (lf 62129454243881) (lf 3424567)) (node (lf 10920940888539839889416) (lf 127008023060679) (lf 9372026984762366017710) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 16644177936) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 647235) (lf 9445818464107209818288)) (node (node (lf 113811198828687) (lf 16912769148) (lf 113811198828687) (lf 113811198828687)) (lf 3691405331) (lf 745555) (lf 14020088513050675347516)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 9371954918371161129118) (lf 3383707)) (node (lf 1351843) (lf 7084410014100092207262) (lf 136904835670185) (lf 3195211))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 7315628109) (lf 679987)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 6936804533563976614036) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 103914386137229) (lf 1925320) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472891) (lf 1892579) (lf 3490077)) (node (lf 12148121765) (lf 141300197695649) (lf 16175177901) (lf 3408231))) (node (node (node (lf 9740061023700435124228) (lf 131951999451166) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416622121) (lf 6375989319) (lf 16980582645)) (node (node (lf 85771907383428) (lf 105565330604086) (lf 85771907383428) (lf 85771907383428)) (lf 101717107859607) (lf 6241755165) (lf 141304359002361)) (node (node (lf 105014166282391) (lf 16107962480) (lf 105014166282391) (lf 105014166282391)) (lf 9298023808194401697948) (lf 108203214755541699262988326) (lf 3244331)) (node (lf 127004935774343) (lf 1613893) (lf 69826438291503) (lf 3539315))) (node (node (node (lf 86321394720901) (lf 1638435) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 132505178595529) (lf 2056315)) (node (node (lf 963857191810515078) (lf 14362869824) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280873) (lf 123710025195735) (lf 141303956250849)) (node (node (lf 4362346525) (lf 17046683755) (lf 4362346525) (lf 4362346525)) (lf 69823216607263) (lf 15638257833) (lf 3277117)) (node (lf 92919941079177) (lf 118211393151111) (lf 1974385) (lf 3473791))))) (node (node (node (node (node (lf 548883) (lf 92368640737296) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 114912455614661) (lf 13577312605488510992432)) (node (node (lf 918828892453732493) (lf 1835171) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607913) (lf 123709085556937) (lf 8523833403)) (node (node (lf 270357) (lf 131954281152576) (lf 270357) (lf 270357)) (lf 1116998273120780456) (lf 123710025162911) (lf 9482770506746634698944)) (node (node (lf 123705863954577) (lf 16913465468) (lf 123705863954577) (lf 123705863954577)) (lf 106115691372703) (lf 136904835915945) (lf 3473729))) (node (node (node (lf 4630618117) (lf 92369446043676) (lf 4630618117) (lf 4630618117)) (lf 7315267629) (lf 1794253) (lf 958563)) (node (node (lf 6493974569610265067656) (lf 105564391079976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 981902380672499858) (lf 139105067180253)) (node (node (lf 981886983818403986) (lf 16107724912) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 141302345490593) (lf 3358995)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 1941739) (lf 3375445))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 14832738501) (lf 2007219)) (node (node (lf 172051) (lf 13087703092) (lf 172051) (lf 172051)) (lf 9002857885867424645268) (lf 14967070931) (lf 14093884496544365527102)) (node (node (lf 8117414157133615939724) (lf 1835222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138589) (lf 1062977070576468132) (lf 3178789)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 16980484269) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 11275624488) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 16040730831) (lf 2007221)) (node (node (lf 3691175955) (lf 15033876534) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 139103053766813) (lf 141304358969569)) (node (node (lf 122608365592719) (lf 15772467302) (lf 122608365592719) (lf 122608365592719)) (lf 35738356244535) (lf 131407143297191) (lf 3391797)) (node (lf 6715398561535624495238) (lf 13758931077) (lf 140203907735727) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 9664225296) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 128106595147913) (lf 141303419363565)) (node (node (lf 43432789811215) (lf 1335403) (lf 43432789811215) (lf 43432789811215)) (lf 8855301943827497287824) (lf 123709085556881) (lf 17114816731)) (node (node (lf 17044376608787) (lf 1638467) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 140202699612375) (lf 3252619)) (node (lf 123708011454609) (lf 105015911309471) (lf 16175145129) (lf 3227973))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 1053962173398220994) (lf 974931)) (node (node (lf 7674638256168252850312) (lf 14362673192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764785700) (lf 122060220809414) (lf 139104127525053)) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 1153045214564942032) (lf 3473689)) (node (lf 99517413531813) (lf 1441187618913386528) (lf 1941613) (lf 3539285))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 14832738445) (lf 1859795)) (node (node (lf 237589) (lf 126455917625396) (lf 237589) (lf 237589)) (lf 11437512784544503578646) (lf 16846119067) (lf 141304358887647)) (node (node (lf 52228882915351) (lf 16107880560) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 1892455) (lf 3375401)) (node (lf 56628540203047) (lf 581699) (lf 1957999) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 12215148598) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 16040845519) (lf 141303956283577)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974313) (lf 139103053652125) (lf 141304358772929)) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356211743) (lf 1071984270166769830) (lf 3522869)) (node (lf 26940786663461) (lf 118211393167559) (lf 131407143362735) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 15033565200) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 1044945627757707400) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 2031651) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 132506252353681) (lf 2072701)) (node (node (lf 87421711769747) (lf 1835075) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 122609976598687) (lf 3416479)) (node (lf 319523) (lf 140200551833775) (lf 136905372803273) (lf 3293511))) (node (node (node (lf 13221601413) (lf 15033663516) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 5436448781) (lf 1007667)) (node (node (lf 10134659219) (lf 15771959336) (lf 10134659219) (lf 10134659219)) (lf 101716973740197) (lf 999917328870719638) (lf 9445872513899808129212)) (node (node (lf 121508719730843) (lf 1835208) (lf 121508719730843) (lf 121508719730843)) (lf 95509714816837451367415836) (lf 1153045214564843680) (lf 3293467)) (node (lf 12148088997) (lf 141300197744817) (lf 13429788191944845393964) (lf 3318163))) (node (node (node (lf 1140924421) (lf 15033679902) (lf 1140924421) (lf 1140924421)) (lf 16040452239) (lf 5436465223) (lf 1024117)) (node (node (lf 3556941829) (lf 16644472884) (lf 3556941829) (lf 3556941829)) (lf 101717107957911) (lf 6241869853) (lf 1153061709118423230)) (node (node (lf 86441664369572614550765582) (lf 15436873830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905906333) (lf 61029808136231) (lf 3522857)) (node (lf 127005338443943) (lf 1630403) (lf 69826572574799) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 62127843434513) (lf 140754200461496)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 69825364451359) (lf 141304224686305)) (node (node (lf 35736342749213) (lf 2031851) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705591) (lf 16175145191) (lf 3473719)) (node (lf 10920940892388331929608) (lf 118210990497927) (lf 8855513644349823500462) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 745539) (lf 9445818464106941382832)) (node (node (lf 927837190414786694) (lf 17046683683) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 679955) (lf 14020088513050675216444)) (node (node (lf 120409073901723) (lf 876611) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 141302345490653) (lf 3293449)) (node (lf 1368227) (lf 9371810785588751548574) (lf 9150666052579047833768) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 16644276252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 14027432133) (lf 111830139851395718072385586)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759972) (lf 14967087323) (lf 69826438225983)) (node (node (lf 121506572181645) (lf 16107765872) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665309) (lf 15906660549) (lf 3522845)) (node (lf 11611185285) (lf 7121298999747529801888) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 110510650499207) (lf 16644292638) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 7449862223) (lf 2040053)) (node (node (lf 98966516703378) (lf 12214362166) (lf 98966516703378) (lf 98966516703378)) (lf 105015642841239) (lf 8389369885) (lf 141304359002353)) (node (node (lf 87421577519247) (lf 2031840) (lf 87421577519247) (lf 87421577519247)) (lf 9298023808194401632412) (lf 108203214782563847118569510) (lf 3260715)) (node (lf 100617059360903) (lf 1459208065340948484) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 1638563) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 114912858284177) (lf 8523849851)) (node (node (lf 188437) (lf 15033958464) (lf 188437) (lf 188437)) (lf 136902151184553) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 4362346513) (lf 17047576702) (lf 4362346513) (lf 4362346513)) (lf 96111964126363120197550110) (lf 136905372803303) (lf 3211583)) (node (lf 97318121824393) (lf 127007486173319) (lf 62129856946281) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26360bb836f0755 0xaf615e8647058d 0xb1e06d81bb06a2 0xaf24c7c29f05c9) (w 0x1b120dac0db036a 0x19ac1bd89918cfe 0xe0c1c582229327 0x1aec32086b68707)) (q (w 0x1ade06982b08717 0x12ba35dc2950cb6 0x1fdc3b849958a2a 0x265e3f587e88ee3) (w 0x151e2a386430a99 0x1b4a2a6c5d10d85 0xc3c09449998c96 0xb3a4cdc1430292))) (q (q (w 0x1404217499d8c6e 0xa54167499f8a16 0x268e34486b09343 0x1f9c4d2c7f70fe9) (w 0x26a634f86c5134f 0x26ae28183ef0969 0xc9c4d6c0cd0561 0x18a631e8629135f)) (q (w 0x268e32e86dd1345 0x23fa4d8c2fd0cf1 0x242a4d9c6f50de6 0x26ce4d989610e02) (w 0x242239cc7eb0e71 0x26d64af885f0312 0x26de3b487e10e75 0x1e724dcc7eb0f05)))) (q (q (q (w 0x1a2435a479d8fca 0x1c743ec863e9377 0x26f632e86728fb3 0x1da24dfc6dd0ce5) (w 0x1dc43b247698fc2 0x270e2ce867a9383 0x1ea24e2c39905c9 0xfd42b647a98fd6)) (q (w 0x27264dc8766938f 0x273615689cb874e 0x1eaa4e7c65d0ced 0x141c25847ab8fc2) (w 0x274e34486b293a3 0x14644eac3f70969 0x27661b886c493af 0x1e024edc50513a9))) (q (q (w 0x1b844dd49dd8fee 0x27863b8878093bf 0xad24f1c3ad059a 0xe9c31587850ed2) (w 0x165c33d49cd939a 0x279e13e822293cb 0xab24f4c2950565 0x1f32156c2b50c56)) (q (w 0x27ae3dd82b58fee 0x1cf24f6c5b90715 0x1edc3d147198e32 0x1cf610984210ec2) (w 0xb024f7c1d905cd 0xfdc00e49f18546 0x27d60d782bc93e7 0x1d8e10987150ec5))))) (q (q (q (q (w 0xb924fbc6450965 0x10fc20c49f9854e 0x8b411149fb882e 0x27fe3f5876693fb) (w 0x24ae44c892b0039 0xe2a500c6690ac1 0x28162778a038b7e 0x281e3d687b90ed9)) (q (w 0x88a504c1d505d1 0x27743fa4a0b8722 0x1eb2506c3ad13bb 0xbf433a47ad8f72) (w 0x27ce1eb89f2941f 0x1ad2508c6530965 0x1fdc3dd45278a4e 0x28562dc86189427))) (q (q (w 0x134250bc65305cd 0x13a42974a198d16 0x1d863b082129437 0x187a15ac2b50fe9) (w 0x111c21747f58e06 0x14dc29c8469097e 0x287e32386b0943b 0x1c7638e87bb0ab1)) (q (w 0x1eee33489dd0a99 0x72510c6410dad 0x24d2428c84510a2 0xeaa511c3fb07e2) (w 0x1da43f64a2593c2 0xab4513c69f0ed3 0x28ae26186549453 0xeba516c9c90561)))) (q (q (q (w 0x106a517c25b02e2 0x1b3434a4a3180a6 0x1b3610f821d0992 0x10fc519c4430a85) (w 0x28de1b882cc946b 0x19e251cc7810755 0x28941664a3b8cbe 0x1fa2512c66b06e2)) (q (w 0x28f61d589b99372 0x28fe3b387eb0ea1 0x29063a987e10f09 0xeb2521c6930ca9) (w 0x1a243694a4586ea 0x1dd63f08774948f 0x1b141668a498ff6 0x1d743ef870c9497))) (q (q (w 0x8e42e64a4d8012 0x88a527c5430a92 0x1f843a94a5186a6 0x29461a08a508ea7) (w 0x278a529c29f0585 0x13424f1c66b06e2 0x28da52ac11b09ce 0x17142a14a578cd6)) (q (w 0x296e14a82cc94b3 0x296a52ec1bd057d 0xd5c1114a5f8cd6 0x1c5438943578686) (w 0x1c5615180c28e27 0xb041c782350445 0x298614f898f0586 0x106a531c2a50ca9)))))) (q (q (q (q (q (w 0x1e341ef4a6580c6 0x10843cd878d8e16 0x27c606c89f094cf 0x195252fc37114bd) (w 0x19fc34f4a698d16 0x15240d282b294d7 0x29be3f3869e94db 0x1a7a538c65f0ce5)) (q (w 0x27241d54a73947a 0x88a53bc2b114eb 0x26e434e46918d22 0xca432c83af14f3) (w 0x29f62d9869c94f7 0x1cca53fc6010d39 0x33c41447338e36 0x283e3308a0e9503))) (q (q (w 0x1c36387870d0011 0xf02387c65f0a85 0x5a2541c24d048e 0x12845214a858232) (w 0x2a1e2d7861a9487 0x1e6c38587c50b69 0xa7c15f470b8842 0x1d5e38d87568f37)) (q (w 0xb343bdc71b0ef5 0xefc1b286c29513 0x27a2545c25b0c02 0x1c6c3b749e981a6) (w 0x1dbe52682128e37 0x294a526c1bd0f35 0x1d741094a5385e2 0x2a3631d82cc8ebb)))) (q (q (q (w 0x88a3cfc79f0841 0xcfc11143398672 0x26e43524a8f86a2 0x1f4e3ea87d29523) (w 0xb02549c0390581 0x34c1594a95846a 0x34c5404a978cb6 0x2fe05f82a89503)) (q (w 0x263a154c2f10f35 0x171c2a24a9985e2 0x19ac07482d29537 0x2a7e31b86c4953b) (w 0xdec54e4a37946e 0x1d563ea8754953b 0x1e343844aa18e5e 0xe2436a47098012))) (q (q (w 0x1a462d686908f1b 0x2a8e0ca8199152d 0x1cb2552c11b085d 0xa9418c472d8fc2) (w 0x2aa634486d4954f 0xb2e16986310595 0x29ca169c29505a1 0x19fc51283710c56)) (q (w 0x1c5c3f4869a944b 0x2aae32f854494e7 0x1a7a556c1170289 0x1fa4557c2b10c6e) (w 0x2b238bc7170ece 0x1db45574767850a 0xaba3f4c6590fe2 0xc5432a47f194ea))))) (q (q (q (q (w 0xcc434e4a75862e 0x1e743da4ab18b66 0x93c04f479d8842 0x1ed613483ae813f) (w 0xb0a19cc3450671 0x8641b14ab38382 0xad4303435d86ba 0x278416543638d82)) (q (w 0x15945384ab5875a 0x198417886748acb 0x5a42368aa4956f 0x267e1eb899f02da) (w 0x1512552c5070a61 0x2aee2a48ab98892 0x255255ec4630a61 0x106a55fc94507ea))) (q (q (w 0x5f41d74ac1805e 0xfd44a34ac3865a 0x159455f86e7126e 0x2afe2c8867a8acb) (w 0xafa562c6610ced 0x8cc359864d045a 0x2b2604e816a958f 0x1cf2565c5d10d81)) (q (w 0x182a566c1110226 0x1fea360c6c1056a 0x14f42b64acf8fc2 0x2c07e4ad18af2) (w 0x1c0433b40fd801a 0x12ba56ac66115a7 0x2a4c1544ad78a06 0x13f42574a93853e)))) (q (q (q (w 0x128c2594ad98942 0x3c44954adb81e2 0xe2428286d695bb 0x1a7c33f898895bf) (w 0x16c4094ae18dde 0x1c042bc867495c7 0xcec1a5822295cb 0xd2e28686d68677)) (q (w 0x238a573c5910831 0x1441734ae98b22 0x13cc2974aeb809e 0x2dc01c892a95db) (w 0x2bbe14f82c10f36 0x1cf2578c46b0bf1 0x1562579c5db0bba 0x15aa57ac60713d6))) (q (q (w 0x1f843e84af78a7a 0x7a23e8c7bf0c0e 0x194c50b82e5049a 0x1f463e8855a95f3) (w 0xf1c1e483850675 0x2bf6319855895f7 0x14e257fc4df0d3d 0x2512580c4e9090e)) (q (w 0x2b3c3df4b038b22 0x1b0633f86c0959f 0x14da3e0c7d50f81 0x140c29b4b058a0e) (w 0x13ac29c4b078902 0x13f427285329613 0x2c360468acc9617 0x43c045808d0edd))))))) (q (q (q (q (q (q (w 0x5d40aa81570222 0x23650384aa8117 0x187a503c5791475 0x88a587c4910b1a) (w 0x46418c4b118702 0x2c561c482e29627 0x2c5e016802f0579 0x106256fc6ef15bd)) (q (w 0x1340f34b1980d2 0x1aca58dc24d05c2 0x9244fe4b1d8b72 0x2c7e023856c93fb) (w 0xafa590c0310a91 0x14e2591c6430ca2 0x1c4c0044b258886 0x4bc03b8acc8e27))) (q (q (w 0x12d203bc175025a 0x19043c64acd8a0a 0x2ace3338ab28f1b 0x5b2593c58b0cf5) (w 0xc341d04b29812e 0x2cae2c686208743 0xb8a505c3971415 0x9341734b2d84a2)) (q (w 0xe84597c29f131e 0xfe420c43a1931e 0x2a5654a82c29663 0x181a599c5050961) (w 0x9a440d4b358ba2 0xc4432a4b3784d6 0x1e263c587889673 0xa2a59dca0b131d)))) (q (q (q (w 0x29841d04b3d845a 0xe8614f82c1165e 0x1b52239c09908e5 0x1240534b3f8d22) (w 0x9b44094b41808a 0x2c06e4813927e 0x1341714b438026 0x1efe3f087be968b)) (q (w 0x1f862dd83e10a85 0x88a5a3c24b0d21 0xd825a4c34d067a 0x15a21b0c215043a) (w 0x9b44834b4b8a7a 0x1e2c3a2480d901a 0x2d3633f86c28e8b 0x1b6436b85e70d21))) (q (q (w 0xb3c1b286d6969f 0x299a5a8c6370cfa 0x1e241d64a678b62 0x2d56324854a96a7) (w 0xe4c36b4b578d62 0x27a5acc6910446 0x67c58d409f8092 0x16b62d686949637)) (q (w 0x17ca2fdc5a90bf5 0x16a42fb45f38b52 0x17d62d485f48bef 0x100a202c3d70809) (w 0xf64253440387ae 0xfa61ea83e8894f 0x7aa0f3c19f03cd 0x67c0f441eb833e))))) (q (q (q (q (w 0x17e62d485f883d3 0x70a2e6c5a70b99 0x198415441c3833a 0x1a563308a528553) (w 0x27f205fc315017d 0x16a45784315833a 0x279637e89e493fb 0x16d22dbc5a10b6d)) (q (w 0x65c0e945b58b42 0xf7e1e683de83a7 0x6aa1f6c3cf07d9 0x6540d641ab832a) (w 0x275e07a89d6835b 0x2a6a4f4c65b13d1 0xbc45494a538cc6 0x2a6e334854c9527))) (q (q (w 0x2d5a4ecc66b13b1 0xd4c5634af18cc6 0x28761ea8a1c86a7 0x292a4cfc185133d) (w 0x1c045704a4b8cd6 0x299e2d08a66958f 0x2d42570c5a315e5 0x2cbc5304af38c5a)) (q (w 0x26388800894c3 0x84a05ac7270169 0x1d6c10947118eb2 0x84e3af82128e4f) (w 0x10823acc7a10841 0x1e94210475b8f46 0x12f63d884bc8843 0x18fa3afc7db0c7d)))) (q (q (q (w 0x1fdc3a0463f8fba 0x2d63fb80b48e83 0x1d7a25ec7eb0979 0x1f54392475f8fd6) (w 0x1cc63dc87308e4b 0x1cfa3a1c7b90e85 0x1f8c388473f8f16 0x1c9e3f287268e23)) (q (w 0x1d323a4c7df0e91 0x1f7c3c7474d8fbe 0x1e3e3ef87948f17 0x1d62109c7cb0425) (w 0x1edc38f47598f96 0x1c863db87208e3f 0x1e4239bc7b70e6d 0x1edc3cb47918f6e))) (q (q (w 0x263db80088f2b 0x723adc7b70eb5 0xf6400e44298852 0xf561ea801c87b3) (w 0x723cbc8770039 0xf2c00e47a19246 0xf5e1eb801c8797 0x721edc3db0039)) (q (w 0x10b400e4425884a 0x1e8e455801c885b 0x723d2c9110039 0x24bc00e47b191f2) (w 0x1ee6499801c8f6f 0x723e5c9270039 0x238400e47d5922a 0x1f7648e801c8fb7)))))) (q (q (q (q (q (w 0x723efc9190039 0x204400e47e3918e 0x76418801c8fcb 0x10ba00dc01b085d) (w 0x4421747eb90f6 0x5e00b842e8023 0x2fa217c8910fd5 0x64c3cb40bf8342)) (q (w 0x1e5e44787a08327 0xf6a1e5c8790795 0x198454943db8346 0x1e8e43387a28f43) (w 0x1ec23d2c87f0f49 0x22743db47b190e6 0x1ee645087b88f6f 0x1f523e5c8950f95))) (q (q (w 0x21bc3ed47eb9106 0x1f7644587dc8fb7 0x1f8a3efc8870fbd 0x20143f247e390d6) (w 0x76412801c8fcb 0x299a1a9c66506a5 0xca442047f7879a 0xa5c3b74805864e)) (q (w 0xab415881a90532 0x5c00d892a9023 0x106a412c9770022 0x1634248883187ca) (w 0xebc38b878290e7 0x35432d832709be 0x23542e888ce90ef 0xca4196882890f3)))) (q (q (q (w 0x21fe240852e90f7 0x43c05a488b8a12 0x2c340ab40b58532 0x23e0ab808f02aa) (w 0x1b5c36c822f168d 0x14641c683c70786 0x22ae074885e9123 0xf0c13b82811621)) (q (w 0xe141e348c78792 0x231c5a4827711c3 0x23e607184b2918f 0x1dba488c257014d) (w 0x1b5a3b7c1c9039a 0x9dc11149158d12 0x39c38642818502 0x246632584b28e1b))) (q (q (w 0xeba48ec2a11625 0x168c303492384d6 0x6540f949278b42 0x128452a492f832e) (w 0x30a499c68b0a22 0x45c15184a301de 0x1f1c2db4a5581b2 0xa7416747c78eb6)) (q (w 0xe1c17240e781ce 0x217c14f82ed01ee 0xbb43cd429d91e2 0x2a4e287882494cf) (w 0xcde19b82130ef9 0x1ad23bec1cb0ab9 0xfbc4ca4b0d889a 0x145c28888249623))))) (q (q (q (q (w 0x5c00d87b09627 0x5c3dc47b18022 0x2c25a3c97f0022 0xb925a8c07d00c6) (w 0x3ac3864b5785da 0x2d6e07482ce8e1b 0x1a7a4eac0f513a9 0x3d44954b5d8d06)) (q (w 0x3e456e4b5f81de 0xb1414f830695bb 0x3dc2594b61857a 0x2d961fa84ae96c7) (w 0x2d9e14f82ed0581 0x24525b4c6df148d 0xc7c5ae4b6b8732 0x19941a48b6696bb))) (q (q (w 0x2db628c86d696cf 0x187a166c3650599 0xd243cd4b6f8bbe 0x1ad25b8c2ed0cca) (w 0x19941a482c50c9a 0x2dd624a861a96e7 0x2d5a5bbc3f50ad1 0xf41ea4b57853e)) (q (w 0xc7c1b483aa96f3 0x2de60ce8b7886d3 0x12d25bdc0f705d5 0x24143d84b7d89ea) (w 0x2dfe32984b08f63 0x1b0a5bec3eb16f9 0x3a416846878d0e 0x26424280ac9703)))) (q (q (q (w 0x2e0e00d83d6890b 0x97612e82630ec1 0x98e2f181e10ad5 0x6c00880170fd5) (w 0x29040fb494d929a 0x192436d4a41875a 0x2e1e56e84b0970b 0x2e261fb80f90965)) (q (w 0x1b1e364862d0d8d 0x217a364c3ad13ba 0x2b3c3634b8b81ee 0xb3c31b89d8971b) (w 0x2d3a5c7c771134a 0x2cfa5c8c6ed0706 0x1bb414182790706 0x2cfe4d286c48ddb))) (q (q (w 0x2ae058815b0155 0x56e07183eb0969 0x2e4e2c083f50831 0xdc451eca3d14d5) (w 0x2e5e34686b2972b 0xeaa5ccc39b169d 0x6c5a34a7994f2 0x19ac3614b4792fe)) (q (w 0x1dc44d28a369737 0x1cc40854a378cd6 0x27125cfc779173b 0x1b744e94ba181ee) (w 0x2e9636e89149747 0x5960b2815d0151 0x2e9e14182790445 0x2e0a5d4c64d0585)))))))) (q (q (q (q (q (q (q (w 0x1df25c1c3ef07ee 0x9ec0564bab8cda 0x6c00b87ca975b 0x1dc41674baf92e6) (w 0x19ac5c74bb18f02 0x122c1f1841a971f 0x16cc54883ae9767 0x17c20c4a918656)) (q (w 0x11fc20c4bb587ee 0x2e3e1b88b8e976f 0x15b42b4825103cd 0x2ece0318bb29773) (w 0x10425ddc4650831 0xeb25dec4190062 0x2efe1b88b8f0f02 0x29025e0c1cb1569))) (q (q (w 0x9542fb4a418396 0x2f1648a8a471787 0xeb2586cb0d1745 0x16b23ddc67f0f76) (w 0x3e425a44c38986 0x128c1ec4bc787ee 0x2e8614f8ba09793 0x2f2e13d80970159)) (q (w 0x1e125e6c3750d91 0x1b943394bcf8f7e 0x2f4e23385f897a3 0x2f563ae874d03a5) (w 0x2f5e074836f059d 0x55e074836f02ad 0x2438681d105a1 0x15625ecc7610eba)))) (q (q (q (w 0x2b25edc45b08ae 0xb8a5eec0af0056 0x143c2574bdf83aa 0x3a41b782ca97c3) (w 0x2f663368bd897c7 0x2f962b485650ad5 0xca434e4be78d7a 0x2fae235840497d3)) (q (w 0x11ec29b45638ac6 0x1fe25f7c50b17db 0x19fc1b14bf18ebe 0x273a1b1c6690ba2) (w 0x8741d149cf8de6 0x1b9c33b439f873e 0x113c09f80888747 0x2a405782310066))) (q (q (w 0x4fe29085268113 0x1bb2118c6f70d61 0x11c202444f8bbe 0x1bb62d785468a4f) (w 0x188258fc045163d 0x1ba433b4bf38b76 0x2fde2e386b297eb 0x7a25fcc5c70715)) (q (w 0x2fee02882510ace 0x2ff632e86f50ced 0x10125ffc5911475 0x128c25984b108d2) (w 0x300e2e886c69803 0x30162de81bd0a89 0x1c3a603c53d0a89 0x29a604c5790a7a))))) (q (q (q (q (w 0x2cb2605c097048e 0x3643d14b2d84aa 0x303e0f28ad0981b 0x2d1614f8b451531) (w 0x7a2608cacf0ab5 0x19a45654c13809a 0x13c621184f09597 0x174456582b50c09)) (q (w 0x1b5c5968690856b 0x2aca60aca0b0db2 0xd1452e4c1781b6 0x3066248862094bb) (w 0x19fc26f83331351 0x63c46349a98cb6 0x29361a88a4c918f 0x14da606c0db1819))) (q (q (w 0x1cdc08a4c1b8922 0x14f432a47378ec2 0x307e2028c1d8cbe 0xb3c610c3711261) (w 0x14cc33687710dce 0x1aec48b891b0eca 0x237c14a84c507ea 0x132c25880e3095e)) (q (w 0x20bc1938c1f099a 0x10ac07d81590236 0x12bc15580bf099e 0x2ec26684cb0962) (w 0x2fe26584cd0962 0x132c26680bb0961 0x309638085329847 0x3ec0ac88f7122e)))) (q (q (q (w 0x133405f8c230962 0x101205fc4c50996 0x309e21583e50a7a 0x151c355823b06bd) (w 0x7042c882c50ce6 0x27ac306435f8cc2 0x24942ba826b0aba 0x151c23a86150b5e)) (q (w 0x72c2c8841b0ce6 0x246c15d802d0cda 0x309c60f83f506be 0x10ac1e983cf0caa) (w 0x22a417d88f70cc2 0x15cc2a4435f85fa 0xb443bb87c10aba 0xf4c1e7866d0396))) (q (q (w 0x243c1fa891b07ca 0xd7c1498651056e 0x38c07d811b023e 0x133c46f84b1095e) (w 0xf2c33084cb099a 0x231417e88a91846 0x5f45ca40bf817e 0x24c432b832d09be)) (q (w 0x3094373892d11ee 0x20bc48b89cf0a66 0x237c07d81590236 0x132c25880bb017e) (w 0x23da05fc4cd098a 0x14cc61286e71842 0xade1b783ac823f 0x19741afc5910ce5)))))) (q (q (q (q (q (w 0xea453f86c28d57 0x1f643c187f90fce 0xf4414a83290ebe 0x27ae1b8867f07a6) (w 0x1b6205fc0bf1225 0x12442974a7f8bce 0x308633186b4983f 0x213a05fc0bf1251)) (q (w 0x1b5c579838d01d2 0x14d2611c67f1262 0x1f6451c4c27892e 0x1bac498867f06e2) (w 0xf44298852f02e2 0x28e6194829507a6 0x17ac614c3f10ad1 0x30b62ef86d29857))) (q (q (w 0xa5419487d914dd 0x2af23ecc3d307a2 0x20c4cd4a6f8a06 0x140c23d8530957b) (w 0x16e433186b0985f 0x179428486d89863 0x6c00883ca9867 0x104a61bc481186b)) (q (w 0xf3c3be4c3987ca 0x123461b477d87a6 0x2142e4823e986f 0x30f628686d89877) (w 0x1b6261fc3f5082d 0x1aca620c5e50a36 0x171c3318689069a 0x142c22180109887)))) (q (q (q (w 0x141c2994c458a72 0x49c0c284ed1226 0x311e379830f0252 0x4a40c28c450a65) (w 0x13b41c586b50d1a 0x311c379865d1242 0x2fbe5f7890e988b 0x56448989ab121d)) (q (w 0x1ad4274801117de 0x31140938123062e 0x248448b86f3188e 0xf2c494865d017e) (w 0xc5e3388544824f 0x19ea5f7c4830a6d 0x11a42594c458b26 0x165c5e844698962))) (q (q (w 0x31262858bee988f 0x26de15889b70259 0x6c27485c50715 0x1bcc48984b10a06) (w 0x245c05d80c11242 0x31364e889169897 0x2d6a627c1251226 0x164c4544c51852a)) (q (w 0x31562c2867298a7 0x196c06a808d0561 0x492046c3cd07a2 0x1d0c3b64c4d989a) (w 0x3a40bd86bb02aa 0xd5442788c506de 0x12c427a8c4d022e 0xc6c05d80c1021a))))) (q (q (q (q (w 0x313a626c913061e 0xc3c62688f7069e 0x49c06080bb1896 0x49e49480bf11be) (w 0x196419980cd136d 0x2ec41d549b7852a 0xfd42c289fa9763 0x30de4908c369897)) (q (w 0x28e2626c67f13b1 0x1f6449284d3186e 0x19fc335865913d6 0x28e628289128fb3) (w 0x19ac33f8bf11899 0xf4427a8a391262 0x2fc632c829507a6 0x2a6c567cacf0ab1))) (q (q (w 0x313e1e983cf0ba2 0x19fc6278a071235 0x2b3c5654c57925a 0x19fc1e983cf0ba2) (w 0xa5432c875e98b3 0x313447b82fb118a 0xf443de87c10ffa 0x316e33f866b07a6)) (q (w 0xbfc4628bf111ed 0x316c3be88a905fa 0x162c33d84f50cd6 0x15fc5384c5b8dfa) (w 0x1bf462d891b18bb 0x26dc56288c498b7 0x5c409984d3105e 0x1bf408685370a5e)))) (q (q (q (w 0x31862bf867298bf 0xcb451281cb1236 0xbf417d88a911ee 0x20bc4db88c50cc2) (w 0x14bc0b8813309a6 0x4ce37e810d0a6e 0x26de61b8c5b18be 0x23dc62bc37118ad)) (q (w 0x19ac32f86770e02 0x317e2bc867298b7 0x1d7c3de877d1236 0x22a446282950cb2) (w 0xf4417f870105f6 0x24b433f865f07a6 0xf944874c638cd6 0x45c1e581c10a92))) (q (q (w 0xcb40bd882f109e 0xdc43c483a9075a 0x243c1fa89128797 0x19c4632c53d1772) (w 0x231448d82fd18be 0x23dc1b887d9189e 0x249432f8c5b18c6 0x19fc05f8917136e)) (q (w 0x24a4093866b125a 0x141c4894c5b91be 0x9ac1d6817b109e 0x1ffc17e87891152) (w 0xdc45f88c4d118a 0x13d44968c6311ee 0x315e3358c5698c7 0x318c62b8ae511ed))))))) (q (q (q (q (q (q (w 0x316c27a8c591236 0x2fc4db89250cbe 0x237c33589171252 0x19ea4dbc127125a) (w 0x198433c4ae58ae6 0x1c0447b8bf1118a 0xf2a572c57315ca 0x9ac2ba891b0a7a)) (q (w 0x1ffc33082fd1152 0x15cc5f88c4d118a 0x29c21e5cae509ea 0x315e47b8ae58e02) (w 0x31421e5c5730796 0x141c4278c5b86f6 0x196431f877b1226 0x19ac1e983d1052a))) (q (q (w 0xbec33d463f8cfe 0x2314330867298c7 0xf2c49286fd0c7e 0x30dc09943cb8ae6) (w 0x15d4632891a98cf 0xbf463388a9124a 0x24b44db83cb0ae6 0x237c48b80bf024e)) (q (w 0x15cc33086791252 0x315a632c929136e 0xf2c63288c50fb2 0x2fc46f89b70ae6) (w 0x245c093892d1252 0x1b5c0b080fa817f 0x244c59985050176 0x1b9c33986410c8a)))) (q (q (q (w 0x24a448b80bf1262 0xf2e2bc891a82c3 0x1dec3af867d1845 0xc043be87c30f7a) (w 0x197c2c983a31152 0x15cc1e983d10cda 0x24b432c89130a0a 0x237c37388c5052a)) (q (w 0x5842bc891b0ebf 0x245c05f8931024e 0x1b9c33941279252 0x1f662c8890e82c3) (w 0x49c33089b78ce6 0x245c05f89310dce 0x61c29b40bf9252 0x12bc02784b0824f))) (q (q (w 0x123424080169847 0x12d2099c9210266 0x245a62bc0f507fa 0x1aea632c9bd0de6) (w 0x27ac4984c678652 0x1c04373892511ee 0x31a632b89170dfa 0x245a635c575189d)) (q (w 0xdc463589250266 0x4ce61184a10cfe 0x4cc49886e7122d 0xbf417d88a911ee) (w 0x19e43398c69118a 0x31944968c230c8a 0x31b63a187788267 0x2f8c0bd836f02aa))))) (q (q (q (q (w 0x141c48b4c6f81d2 0x72c27a8c6f109e 0x2fc65f8891698df 0x2fc446286611361) (w 0x4cc0868c6f1152 0x198463488c497e3 0x3162634c67b0cf2 0x1ba449289310aea)) (q (w 0x22a432f86730dfe 0x2fc447b8c6905fe 0x24b2099c13309ea 0x2fc46f813318ca) (w 0x11bc2fc41338fb2 0x2fc62b6856903c6 0x12d423284a1002d 0x13420c89fb0966))) (q (q (w 0x1bf43394c59808a 0x12d43228bf118cb 0x15b40268acd0966 0x16e42a24bf18802) (w 0x31be1f4854898d3 0x14f42b68c59121d 0x1f64099891b0802 0x12d2099c0bf1242)) (q (w 0x15b42b4804d0d9e 0x1f6620086730a7a 0x19142b6804d0965 0x15e420087d90c86) (w 0x19b4335891b1262 0x2fe05f88df0266 0x129a099c65f18bd 0x19644f544cd899a)))) (q (q (q (w 0x27ae5e984188fb3 0x2b4458f856903c6 0x78e2c283f90a7a 0x1b5a638c1850a65) (w 0x2b12639c6d31786 0x1dec52b4c7585f6 0x158431b87c318ef 0xf4c1e785d118d6)) (q (w 0x244a2b0c3710396 0x196415840bf817e 0x192c6114c79852a 0x2fe05f892898f7) (w 0x31b60aa8c6d059d 0xeaa592cb250715 0x141c4ea4c7d82fa 0x3206243853098ff))) (q (q (w 0xeaa641c3e10825 0x321e1b78c8582f6 0x14ba61bc017186d 0x5c61a4c898a0a) (w 0x2e5e2dc8b96986b 0x30de2408921186d 0x187261ac9211869 0x8f42e64c8b8492)) (q (w 0x323e29e8548991b 0x2862648c50b0a61 0x198c58e4a1989fa 0x13f42818c34963b) (w 0x32564ff82b09927 0x325e23284670db1 0x23641783330119 0x134c27484eb125a)))))) (q (q (q (q (q (w 0x1f6633587d89933 0x24c4496892511ee 0x1b9c37986fd0e02 0x32762c986729937) (w 0xe9433b83011936 0x237c4948c9b0556 0x314402d8b9e993f 0x24c417f866b1152)) (q (w 0x3a464d85050cee 0xee44ef4c519226 0x31441bd89310746 0x203c427882f019a) (w 0x23dc0c78189031a 0x14bc29c8171193e 0x24a464d865d09d2 0x28e44984c5191be))) (q (q (w 0x24b446f863f1473 0x326c6288c990a5e 0x18fe46f8929052a 0x15fc492826b177d) (w 0x1ddc3e0877d1236 0x15cc0748bd71152 0x19dc339884f05fa 0x198433589130a0e)) (q (w 0x23dc51c8bbf89ea 0x23da51cc17118ea 0x24c417d8173177e 0x141c2828677109e) (w 0x14e4275882f1226 0x249251cc6611472 0x16142cb891b189e 0x24c41b7890f0ae6)))) (q (q (q (w 0x141c2828673109e 0x18dc63a88f71226 0x28e63308a390c62 0xcb419582430e6d) (w 0xda45f1815702aa 0x213c074817b190e 0x1dec3a289130a0e 0xdc462687ff0f12)) (q (w 0x1c04498892d11ee 0x13d451c86e70de6 0x107c003891f10ea 0x62c040814682ab) (w 0x9bc417880f09d6 0x321c1d6831b065a 0x2494379892d017e 0x1b9c49883710dfa))) (q (q (w 0x1c0447b817b11be 0x9ac5ea41579252 0x1448f887504ce 0xcb426f8a3c8487) (w 0x1cd40488153022a 0x107439382130e46 0x1c002891f10ea 0x29f2003c17b083e)) (q (w 0x6b40fc40918656 0x42c254869b0bfe 0x1d243a681d300b6 0x90c048875d000e) (w 0x1b0c315829b048a 0x1cb45eb8be31536 0x1dc44d289970ea6 0x1e043c187850e82))))) (q (q (q (q (w 0x21d4074817b02ae 0x24940028003123e 0x19fc1b8866b0dfa 0x1b9c49886f3125a) (w 0x237c494870111ee 0x13ac0c285308007 0x71426f8a24800b 0x173c29e85790ad6)) (q (w 0x269454d86c31236 0xcb40be83ab0f02 0xc4278005105e 0x23dc33583710cfe) (w 0x1c04498892d124a 0x55437386f30dfa 0x237c494863f118a 0x1e2cb890e8007))) (q (q (w 0xcb400389231249 0xbf417d88a911ee 0x1ebc3c486770ce6 0x20bc32b80cf0956) (w 0x13a42758171125a 0xc297853709a6 0x18fc462866102aa 0x24a446f83cd07a2)) (q (w 0x1e336877c8007 0xf2a08ac18d0601 0x284c49488df000e 0x1e4948c530ae6) (w 0x54e14a8371059d 0x23626984e50119 0x1e494800714e1 0x23da0aaca711251)))) (q (q (q (w 0xbf417d88a90ac2 0x14340934157918a 0x2f8c407884f024f 0x1f0c0fb877b00b6) (w 0x23dc0e5877d04d6 0x19b417e82fb1152 0x1a241a5884e83a7 0x296c1b2875f1702)) (q (w 0x72c3be87c30ef6 0x74c46282950cda 0x5542b9865f0746 0x237c49480070e9e) (w 0x24a40aa893118a6 0x5542c98928800f 0x624582891283a7 0x23dc52d837b109e))) (q (q (w 0x74c45485610396 0x17442ac87c30ef6 0xf3c0aa8573000e 0x55c1e988df0cda) (w 0x1c46f866d1252 0xf2c494865f0cee 0x244a003c92902aa 0x162c63241559926)) (q (w 0x2e7a0e9c66102af 0x33402d8b8101d2 0x624417880f109e 0xc0408a81cb031e) (w 0xa540b8866d1152 0x24b208ac8df118a 0x3194158865d0652 0x34c25587af0e36))))))))) (q (q (q (q (q (q (q (q (w 0x45417f88f70cb6 0x134c49483cd07a2 0x162c46f88c5052a 0x554297853703a6) (w 0x1c4928c5d1236 0x249459389290006 0x1732001c929000e 0x26c445440078476)) (q (w 0x24946278c6b0ae6 0x456330892d0cfe 0x2fc45dc83f5121d 0x198433c82fd0a7a) (w 0xdc408a891b0af2 0x1bf464d88c50cd6 0x1bcc38088f71226 0x24a400186e71262))) (q (q (w 0x1284611400391be 0x244c2508b6483a7 0x2ee2109c66d1236 0x246c52781e3080e) (w 0x1c0449888f70ac2 0x84c2c886730dce 0x24844878491124a 0x7b4001892911be)) (q (w 0x11ec48741e38d2e 0xc0f18213986a 0x134429489b683c7 0x2fc0f186490c9e) (w 0x78e49480030426 0x2314121c2950119 0x1904322866109a2 0x2fc46f821303c6)))) (q (q (q (w 0x84a0f1c0031252 0x1284489424589c6 0x914109868b09a2 0x78c4968003017e) (w 0x90c49641e382aa 0x191432e88c509a2 0x16643398a0f0c82 0x24a405f88df0dfa)) (q (w 0x1344046892c8427 0x327432086450cba 0x2fc17e88c5052a 0x22a446f892902aa) (w 0x22a44948c4503c6 0x161c33c408d83c6 0x198417e891b017f 0x47c462866b022a))) (q (q (w 0x14a42968c9b1262 0x23408ac6e70de6 0x24a446f81550426 0x2360f188a90006) (w 0x119408a859314e1 0x237c0468c35186e 0x78c45480031252 0x234243890e811b)) (q (w 0x9ac30540038006 0x2b4462c8bb8811b 0x14f408ac58507ea 0xe0018916823f) (w 0x187a0aac0810161 0x101425741e388fa 0x90e25084b08427 0x1ac2122c4910835))))) (q (q (q (q (w 0x198c34485b90dbe 0xf2e32982e486d3 0xb0a1e7c1db05cd 0xbaa1e8c29f0cce) (w 0xe4c48e43d38732 0x12c42008bc8883b 0x92c2fc441f896a 0x158613889e68a5b)) (q (w 0x18ae21e84bb0841 0x8d431fc03d0385 0x1ac432485450e1e 0x1c8e37885b913da) (w 0x2242239c47f08e5 0x1c4a39ac6ef0312 0x2862065c0cb01ae 0x5a06bc4e30942))) (q (q (w 0x88a389c47b090e 0x1ad4358823b061a 0x25cc0088bae8e6f 0xd401582068e8b) (w 0x1d362508be08057 0x17da3afc3310d3d 0x22223bec25708e2 0x164443e47af8ba2)) (q (w 0xbc43308679101f 0x21d61788ac4905f 0x225a448c0f913dd 0x78457b482f905e) (w 0x23de37b8a1491bf 0x224a489c7c10ab5 0x225a48ec87d0b2e 0x1994339491f8de6)))) (q (q (q (w 0x225a48fc897123e 0x247e43e891f0b22 0x294a4d8c5930ce9 0x14f45bb49b7837a) (w 0x2a6c2e88c1093cf 0x156a4f6c19b032e 0x247c44249ef971a 0x198417e80be923f)) (q (w 0x227c3738884817f 0x20bc436866b141f 0x21b4336888918be 0x21f250ac661105e) (w 0xbf4417888d023e 0xdc42ba89ec9433 0x1bf444f88930cfe 0x226c417886d0dce))) (q (q (w 0xbf44328a15123e 0x2b324f6c2fb10e2 0x1574071889f07d6 0x1dc450982d114ae) (w 0x66e0cd8199032e 0x1d3c497826b1239 0x27b433985730336 0x20bc4368a191112)) (q (w 0xbf44328a150cc2 0x1b0a0cdc2fb10e2 0x295c1b8891d9492 0x21b40cc81970cfe) (w 0x66648f889b105e 0x19e20cdc19b1109 0x11241f4482f8b26 0x1b6c32584b69137)))))) (q (q (q (q (q (w 0x27b632584b0923f 0x66c33083a31109 0x15e43d788929433 0x221433b86790dfa) (w 0x198450c889f0332 0x2b2a0ccc19b142a 0x2b4c44247af89ea 0x19840cd819910e2)) (q (w 0xb420ccc8971102 0x17940f1419b91f2 0x227e221841a83c7 0x19e247cc5df17cd) (w 0x1b7c58e4a1585ee 0x26c617b89b09433 0x28e60cc8aa310d1 0x14e253ec4ed0d69))) (q (q (w 0x15fc47c446588ca 0x3064517853891f3 0x2a8e2c58672945f 0x1bf44424ac58cbe) (w 0xf940c94ac5958a 0x47c6078adb082e 0x14c43e888907ea 0x24bc0f885730aea)) (q (w 0x22340cb81ed04d6 0x2b144498881032a 0x283a0c9c76b0eaa 0x19cc50a886d14be) (w 0x197c0cc8869032e 0x64c43287650ee2 0x64e0c988650b26 0x22120cac5931475)))) (q (q (q (w 0x19cc0c988710e02 0x225c51c880f0cbe 0x65e2748b248327 0x6660c5849316a1) (w 0x2d12407c4511919 0x1b8c621486585e2 0x21a6375888a8dc7 0x2e5a436c6671499)) (q (w 0x168431548718cc6 0x2d606480b48c57 0x2c32064c0131801 0x16843e3487d8d12) (w 0x22061b88a368f8f 0x1c8a442c6fb118d 0x99c54847238cbe 0x1bc00580709113))) (q (q (w 0xa3c10a829080df 0x37c00680e080e3 0x38636e887c81bf 0x2072147c58b0e45) (w 0x24aa148c8bb00ce 0x2dc2391c8bb00c2 0x19a44f7487d835e 0x1c260c987089117)) (q (w 0x309a446c6e1148d 0xbdc33a48938dd6 0x231e1428620912f 0x82244bc599112d) (w 0x2a342ad492f8b26 0x283e344865493df 0x1952112c2250359 0x11942994a378d96))))) (q (q (q (q (w 0x1234275853488cb 0x29361c6834a9473 0x2b22546c32b0d3d 0x14425a4a918736) (w 0x11c25a4ac5809a 0x3bc20f4ac98086 0x2bde00c800d0a0e 0xea2586c3f515b1)) (q (w 0x1ada592c7f30f12 0x120c00846b7852e 0x1b845b54b45891e 0x26f637889bc96d7) (w 0x1da045c1930115 0x64c57040778326 0x20460c9881095c3 0x223b7c1930edd))) (q (q (w 0x64c3b040098326 0x23e0c9808e8ec3 0x1d723b1c1930ec5 0x64c388475d8326) (w 0x1c9e0c987268e23 0x97239ec1930e79 0x64c19b425d8326 0x1c360c9870c866f)) (q (w 0x32a5c0c19317b1 0xdd464240cb8326 0x2e3607b89d08327 0x285254fc631153d) (w 0x1e2c1ef4a158b26 0x279e2bd89e68f17 0x29da5cbc5911379 0x243a54baf81a6)))) (q (q (q (w 0x5c3ef474b8356 0x2efe4ad801b0022 0xb445e4c63b0ab5 0x2f663bd8bd59426) (w 0x17741bc891d14b5 0x3c4258491d839e 0x193450f4be18946 0xac4014874a943f)) (q (w 0x6fc2a34029855e 0x85410e83588e97 0x1e6e177879a9803 0x7760ee84010ad9) (w 0x27fc26f80d5155d 0x282c36d4aaf932e 0x11342218530981f 0x21e11e80869823))) (q (q (w 0xdbc16789e11319 0x263632d89ae847b 0x1b0c0f987530ff5 0x19ac2e885750396) (w 0x1442b449af8cfe 0x309e2d585a90ad6 0xb2a61ac1cb14b5 0x153261bc1cb01d2)) (q (w 0x13dc570454d8cfe 0x1cf2570c6c31322 0x72c0fb4c438b66 0xb8c60982e4989f) (w 0x314602d81f69827 0x18fe2a2863f0a85 0x86e2d585a70436 0x26fa50bca170961))))))) (q (q (q (q (q (q (w 0x27241d449bf8cba 0x176c065862a98a7 0xac434e8a6b03a2 0x265c52d86c313b2) (w 0x1e0c3b889a513fe 0xdc414a83a90f02 0xca433f865b0cd2 0x18ae3a4875c8197)) (q (w 0x1d2634084d50d35 0x1e0462781090759 0xb2c3bb87710eaa 0x1140ff81e893b3) (w 0x313e028840483ff 0x2aaa62cc5d50e79 0x86a2d3c5ab0b4e 0x309c0f34aab8cbe))) (q (q (w 0x16ac10f85a90ad6 0xbec17f8aaa843f 0x1bcc4ad4aab9476 0x2cc0144c2794e2) (w 0xa5461a82b1059e 0xca452f809103a2 0x1c6c3bd867f0cb2 0x15343fc89970ffe)) (q (w 0x1b9c4ad402986e2 0xa44b340b394e2 0x9ac4d74c5d8cd6 0x87c45b837112ce) (w 0x241417882fd11da 0x28ec613897b1556 0x1bf44b980b312fe 0x169c0d28a7112b6)))) (q (q (q (w 0x23b42b58c5c843f 0x234c10d82f703f6 0x1bf44b985a7043e 0x19bc059897f12b6) (w 0x2414613897b1476 0x16ac2d48a711556 0x164449e40b39242 0xdc452040b38166)) (q (w 0xa633480288437 0x19a42a689dd0751 0x12e0258404843f 0x1f122d3c70d0eb9) (w 0x2412e45a98e22 0x16ae1b5868684bb 0x25da3e2c4930a61 0x9ac1d440b38166))) (q (q (w 0x1a0c191869c916f 0x23b6177898e91a7 0xf1a482c67f1595 0x10cc30643c785e6) (w 0xf1e1c383c69243 0x12c249ecafd1535 0x7142af495b8c8a 0x156a4b9c2e912cf)) (q (w 0x174456589778c66 0x117c22c860a92f7 0x26be2868b6a92ff 0x7a251dc6e11229) (w 0xe640b68049049e 0x208a520c18507a6 0x2aae415884307a6 0x1382520c50d1481))))) (q (q (q (q (w 0x522270c7590f66 0xe406e475989d6 0x7e201ccb6716e2 0x1a0c34e47b380b6) (w 0x7d411281f68d07 0x1604248841083eb 0x2cae2dc8b2a844b 0x88a5b3c1e50ad9)) (q (w 0xb9c1c08385033e 0xab25b5c0b305ca 0x1e7a613c1a7064a 0x20ca62ec4db09aa) (w 0x151a62fc93709da 0x7a2635c5b90b1a 0x10f44904c758092 0x24864bf84bb09c2))) (q (q (w 0xa5c642c76f0ab5 0x324e31d8c8d8532 0x32660d0819f05c5 0xcbe0d3832f0559) (w 0x150a64dc1cb0abd 0x2cc1c14c9d8c92 0x88e05982228707 0x298250ec0b31439)) (q (w 0x2cc1ab4a618166 0x2a3e0598a8e86af 0xce2527c0b3149d 0x2cc19d43398166) (w 0x267e059899e8677 0xc5257dc0b315f5 0x2cc50543158166 0x2d260598b489417)))) (q (q (q (w 0x2d62528c0b314a1 0x2cc1d04b598166 0x2cee0598b3a8743 0xa02008c0b30021) (w 0x2cc00b42818166 0x6e059801a802f 0x2e9a5c8c0b31721 0x2cc2274ba78166)) (q (w 0x2e0e0598b82889f 0x221260ac0b31829 0x2cc39b48858166 0x45605981148e6f) (w 0x47a2b0c0b30ac1 0x2cc389411f8166 0x2d160598b448e27 0x6b2059c0b3181d))) (q (q (w 0x96c1df4c0f8456 0x327e00887e2877f 0x1eda650c36d0ec1 0x1c4c0088ca38036) (w 0x1f72652c48708f6 0x329e008801b002e 0x327e00d8017193d 0x163c0d985bd0a89)) (q (w 0x32ae19e85609953 0x32b6008801b0f45 0xf241e183810ac1 0x2d242b088e08787) (w 0x29fa19ec3c3067a 0xe6c11143c98736 0x29fe22186b091c3 0x2302657c5c713a5)))))) (q (q (q (q (q (w 0x1f401f4cb181a6 0x32d619486a49967 0x328a647c57d191d 0x1d82651c011002e) (w 0x209a65bc31d064a 0x5fc4004cb9865a 0x6840ce82c29003 0x32f606988d49977)) (q (w 0x27d265fc1b70f35 0x27d61cb8a0b151e 0x330613a827f0445 0x330e0c2818d1099) (w 0x88a65fc667197d 0xf1a662c395071e 0x11ac36943c79956 0x105622184149957))) (q (q (w 0x32b225ec6810979 0xe041114cad802e 0x6745b8889c998f 0xf1e1e383c29993) (w 0xf1a665c3190445 0x331a1e3c6fb0312 0x3cc3ef4cc7870a 0x17643614ccd81da)) (q (w 0x33145428222999f 0x25ce1b28972950b 0xcea0d5c2290355 0xf0e1e18afb04e2) (w 0x67443586951131 0x3cc076892a8d2b 0x33464fe856a95f7 0xfa669c0cf107d)))) (q (q (q (w 0x20da66ac547101e 0x2dac1d04cd7819e 0x5aa1d0c29f152a 0x1b744dd4cd98efa) (w 0x29f63798a7c9377 0x15aa529c1b314a5 0x139441245e38bc6 0x120c247882499b7)) (q (w 0x88c348841c99bb 0x337e2858824883b 0xfa257ec5d115f9 0x226c2a24ce1888e) (w 0x14ec2ae4ce38a92 0x339e3c487d699cb 0x15242a2803b1135 0x310e2d88c429137))) (q (q (w 0x33a627284eb0035 0x116e306845b0c0d 0x293a675c5f10db5 0x13b46384ced87d2) (w 0x2e665cc8b5899df 0x30621e1c18d0785 0x17ac4464cc19982 0x336e2758cda99e3)) (q (w 0x33ce2dd83e10a8d 0x1df60b6877d0db5 0x209267ac1171255 0x91c0f54cf7890e) (w 0x33ee11985cc99f3 0x33f623a825b0c15 0x33fe26d84d50e79 0x16d2680c2f717fd))))) (q (q (q (q (w 0x122431045a98b52 0xf0e17983c28b6b 0x325c412868f1499 0x62429985370882) (w 0x31c21c6c38d0a1a 0x2640574a4d8a1a 0x138c274882498e3 0x32861b38ca0992f)) (q (w 0x277e276835713bd 0x1ac2681c3751805 0x198c2e283e1193a 0xe0e3718382993b) (w 0x2452371c59102c1 0x341634486d508de 0xe6c5288caf16b1 0x9442fb4915922a))) (q (q (w 0x32be11a81c296b3 0x341e1f281c10a91 0x2e9a684c04d0ad9 0x198c6344ba790e2) (w 0xf940dc8c8e98d3 0x284c4d2897a991f 0x4bc03c80769a17 0x343612588de80ef)) (q (w 0x274a668ccd10ad9 0xbcc1e34d0f8b8a 0x2cae2488b2a878f 0x6c00880170f49) (w 0x27a40d586ba9a23 0x29661f08a588357 0x88a689c5c10445 0x17846144d158726)))) (q (q (q (w 0x17a62f486189853 0x20da68bc9dd153d 0x8b42a24d1982fa 0xe4c470422d8c7e) (w 0x1a3413182228727 0x15dc60348e18c92 0x204638d8810980f 0x1822554c5f71551)) (q (w 0x13bc3584d1b8b5e 0x34145544d1d8b8a 0xd6618683589553 0x237a68fc2951319) (w 0x174c62c4d218bda 0x348e040845298b3 0x17141f084ef0916 0x349e07182ea9a4b))) (q (q (w 0xab2157c1a7055d 0x345c53b4d2998a6 0x34ae26581289a2f 0xac2060c0c10999) (w 0x1e0c4d289ff153e 0xc62266c3a90f02 0x34b61528a630182 0xa541b88c530561)) (q (w 0x7fe12381fe98a7 0x382043c451010d 0x163467940e18cba 0x2a4628d8a9099e7) (w 0xd7a53ec65d14f9 0x19ac0a9435f8cbe 0x34be37e8c1a82a7 0x2caa683c6671a0d)))))))) (q (q (q (q (q (q (q (w 0x16046144b2b8dee 0x34763318d1c9853 0x1c223afc6590ebd 0x196c35b43cd879a) (w 0x1536334854c8d6f 0x326a384c66d1869 0x19645584c358cda 0x1076547841c9563)) (q (w 0x32d25f4c65917d1 0xbcc19e4c9b8cb2 0x298665d8a60867b 0x2472557c659155d) (w 0xbbc4fa491d8cd6 0x310e2d08c4293eb 0x342a1c6c6ef0719 0x168c62c4cb58cd2))) (q (q (w 0x2ebe32d8bae98b3 0x23a4bdc66912f5 0x249c490408f82ea 0x24861998aae82eb) (w 0x249e32e86f318a9 0x2a2248ac50d1229 0x300c44587ff0c76 0x1a34689488b8ba2)) (q (w 0x2a261ab86b50716 0x1c22557c6dd0d55 0xbd44e74d0b9382 0x34c63c083a69a27) (w 0x19ca699c6f306bd 0x19341754d358de6 0x337e2808cde9a6f 0x2a166628b291509)))) (q (q (q (w 0x2ca6243847b0021 0xeaa69cc57503e5 0x164420b4d179a2e 0xe6c6754d3b87ca) (w 0x173c3e8439b8a36 0x33c4134ceb8b5e 0x2aa4186839c819f 0x1bc4630439d9802)) (q (w 0x34fe2e580109a7b 0x350613382610ec5 0x350e203843f07d1 0x32426a2c5010a65) (w 0x38c0a94c9188f6 0x352631b8cce9a8f 0x1d826a5c4830a61 0x67c17347218e42))) (q (q (w 0x2d1405441a18342 0x5b20afc11b02be 0x331a6a6c50b0132 0x9241114d4f8b8e) (w 0x354e243841a9aa3 0x57e03e818502bd 0xac26aac3751a2d 0x124c20d4d57852e)) (q (w 0x356e37a81329ab3 0x2f5a6aeccc31059 0xc40544d5f852a 0x71c52d4d61806e) (w 0x9bc4034d6386f2 0x24c0544d6584d6 0x10fc23380169acf 0x7e451f82ac9ad3))))) (q (q (q (q (w 0x2f462c58bd0947f 0x18721c1c3831a09 0x31122e0c5c1045e 0x192458e4c4585fe) (w 0x30b627f8c2c963b 0x10621e4c51b0791 0x11ec297447d88fa 0x35ae17a86769a0b)) (q (w 0x34c63b8831b1a61 0x35b649f85751271 0x14246784d6f915a 0x31041e48d1499e3) (w 0x9ee13d82228793 0x3282620c1cb1969 0x34561d783ab04ce 0x31c26b8c75b196e))) (q (q (w 0x441ec447f88fe 0x35ce01a81c298e3 0x35d620d80470821 0x194c5a483b117bd) (w 0x1f160c587c497bf 0x2a9a3d9c26d0f65 0x112435c4aa78702 0x22fc1b888a49aef)) (q (w 0x159c23585f69af3 0x192c69b84b704a2 0x12ba25bc6d70db2 0x2b7c32585678a0a) (w 0x35f61948a789af7 0x25626bfc2f517e9 0xb6c1d14d81959a 0x1b9c32586450dae)))) (q (q (q (w 0x25d437381329b07 0x36164be896512b2 0x1014135859712e1 0x19042358a7b02c2) (w 0x1b5c36c817b12f2 0x3dc16d885b174a 0x168459984af1846 0x22d437385050b4a)) (q (w 0x240c17888d105ee 0x165c49d4ba585ea 0x5846c0846b18e6 0x192c3228d831332) (w 0x2e946c0c6e70a0a 0x17da5d2c54f12ea 0xe5c23585630b2e 0x12bc61186d70da6))) (q (q (w 0xe8c6c0867b0c82 0x2e944ba85050dce 0x25f4475894b12b2 0x17da5d2cd850a9e) (w 0xe5c235856313ca 0x1b5c36984af1846 0xe8c33d86410c8a 0x1e5a6c0c5050dce)) (q (w 0x360e00b80110036 0x1e5a1e5c3cb0961 0x2f1c1f78be1177a 0x2d2e2f08b4a9b0b) (w 0x361623d85911b09 0x15a26c3c645095d 0x361449d4d898af2 0x3616475894b12ea)))))) (q (q (q (q (q (w 0x2342612c18d1849 0x362e18d87a10652 0x362c1ba817b14f1 0x36364bc85a50b42) (w 0x240c6c7c7011ad5 0x269c5f44d8d9b1a 0x234448183650d86 0xbc417a82eb0cd2)) (q (w 0x107c50b865312ca 0x1e5c07c8ac51846 0x168c2d2888f0b42 0x19c4297488f97c2) (w 0x152c2a4844d0886 0x234406982ad034a 0x313a4d3c65f05e2 0x12d45ff8a17140e))) (q (q (w 0x1fcc38d89a6958b 0x23444818be90652 0xf9c56282f105ea 0x2744121864f1b06) (w 0x223c6c6885b01ee 0x16942d086570cbe 0x252c5d2897512f2 0x360a447cd8511d6)) (q (w 0x360a4d3c4e309d2 0x29fe32584a114fe 0x29fc257840b1275 0x1bcc32e852f0ce6) (w 0x361444789a712ea 0xa3c4b8488f9296 0x5ec1ba86c904d6 0xbdc1788903116a)))) (q (q (q (w 0x168c4e7865d1ad6 0xa3e4d389750de6 0x269e0bd83751af9 0x240c53fc65f1ad5) (w 0x195c43a88d1134e 0xa3c4bc85a50b42 0x27c4448879690eb 0x234441d829f0cc2)) (q (w 0x2fa418d832d1b16 0x1e244cb82f70326 0x9ac3ff87f9116a 0x5ec1ba86c90d8e) (w 0x1bf438089711206 0x21d42d185a50b42 0x216c4ba828f12f2 0x223c27a85070a06))) (q (q (w 0xa3e475894b174a 0x2bd22d1c0f705c9 0x25622d2c26b0aea 0x16bc5f44875851e) (w 0x258437e8982911f 0x1b0c3008be891d7 0x1d9438d89a50fe6 0x196414a82b118a6)) (q (w 0x352a481c66b0cfe 0x3164642450b8a16 0x69429d85449297 0x1d543e081f30ab6) (w 0x285632f8a1483e7 0x15ac2b4805103cd 0xac43b486a2958b 0xccc32c80d509be))))) (q (q (q (q (w 0x316e3358c5a974b 0x482642c6e11789 0x56405d830f0262 0x35e06b82431842) (w 0x48627185330d16 0x1012098cce70c11 0xb742b541599846 0x48609089349843)) (q (w 0x25426a5c9c10d75 0x1a2c090835f01ae 0x1ea06bc4e30a66 0x5ec401407b8e42) (w 0x144175412182fe 0x1c8627e80d680a3 0x344c4a848038df6 0xf02401c8031afb))) (q (q (w 0x2a0c1714d838ac2 0x331c1e08ba7051a 0xa7c1a486fb037a 0x3324176888516e2) (w 0xfbc257428d8d2e 0x17141dc838a910b 0x2bc41a68d7296e3 0xf842e284530716)) (q (w 0x34121a6c6fb090e 0x3c45b54cc98a06 0xbcc14f887d0072 0x30c1c0812490fb) (w 0xa9c25180f105ca 0xf5c69f838a824b 0x26ac25884b30a42 0x313c28184b08703)))) (q (q (q (w 0xcf440183810966 0x19145fb43818df6 0xb9c1d883810c96 0x22441e782e516d6) (w 0xf0c1e38125067a 0xe0640182f30df6 0xbcc1d88a091691 0xf3c09f84b0879f)) (q (w 0xe0432686470ca6 0x360a09fc6fb067a 0xb7e17982a505be 0x353c1e083190ac1) (w 0xf0c09182f30d66 0x1bec16f8803078e 0x6c4015823e85bf 0x148435384af07ae))) (q (q (w 0x331c1708bf90c96 0xb7c34685610782 0x3e437d833d05e6 0xf0c17981250cc6) (w 0x4fc40183c70df6 0x11b423582588057 0x148425783d70022 0x110c00841b189d2)) (q (w 0xb7e257852f08c6 0xb7c28185c50021 0x10a4212882485bf 0x287c0d889cf05be) (w 0x2f7c0ea82e30362 0xac1d883bb1692 0x37c092813f01f2 0xf0c1e3833d10fa))))))) (q (q (q (q (q (q (w 0x226417988030df6 0xae6be82f3139e 0x4962a282370c7d 0x7da09fc5031109) (w 0x2604190826d0ede 0x25ac1208c6b00ee 0xc642e3857b0446 0x1ce444c89290d66)) (q (w 0x1da0d8c9ff065e 0x1de18d8b490482 0x1dc3598d4f0361 0x12ac1ee8413005e) (w 0x1ce43d480b50eaa 0x42c39587290e5e 0x235c40e865b00b6 0x63c4da801f177a))) (q (q (w 0xf6401c812302e2 0x192c32286530936 0x2f8429b80e301ee 0x26ac1f7813f178e) (w 0x334c22a850308f6 0x134c2768c97107e 0xa3c40186fb074a 0x250444c89290592)) (q (w 0x35f4689802b1176 0x2094155834c8073 0x1bec40180391992 0x35f4689802b1282) (w 0xe414688d68073 0x2092015cd130056 0x1bec4a08c9d1992 0x2ef41ec40398ae6)))) (q (q (q (w 0xfbc09f8bc717c2 0x250405ac50308f6 0x15cc4018039192e 0x35f4689802b1132) (w 0xe62818bec8057 0x329c1ea8b830449 0x5c00d80110e8a 0x12bc32785708247)) (q (w 0x8de32784ae8363 0xbc146c6630a92 0x118c00b8404851f 0xc862818bee85bf) (w 0x12bc259850701f5 0x1bec3908b830056 0x316c3ba873a867b 0x20fc40e88d700ee))) (q (q (w 0x23c44ba885f19a6 0x134c01583490006 0x1de359898909da 0x1c8419e813f002d) (w 0x62407d433d8df6 0x5421780391356 0x15042c88076869b 0x63c56484130832)) (q (w 0x332401c850302e2 0x31fc389801708aa 0xcf4325864507b2 0x1c84015834d1706) (w 0x10c64140778df6 0x1ac219ec3f7090e 0x17141a6c91913ee 0x1bec27483f7067a))))) (q (q (q (q (w 0x1aec114808e867b 0x1de44ff8743152e 0x1f8c14a8c5b0ee6 0x674074837b16e6) (w 0x1ee442887e5003a 0xcf421287db0f2e 0x63c0c684f501ba 0x2c04243852f0312)) (q (w 0x1bec03b843109d2 0x4400ec02b0006 0x2c07d40778036 0x1a8431286a4811f) (w 0x3e407883d48453 0xe062828a3a867b 0xaba1d8c53d1b11 0x3c406142af8662))) (q (q (w 0x12ba1ddc4a3054e 0xf6425743c18ca6 0x1bf409943c387ae 0x1d8c3e485b6878f) (w 0x158659f8780879f 0x15222dbc3ab0c4a 0xca41d445c78af2 0x1a96135821e8d43)) (q (w 0x151a353c17f0f69 0xac40d28637111e 0x15b2397c329055a 0x318239dc19f0346) (w 0x1e7427d47438dfa 0x1dd6282888c89f7 0x32023cbc6891431 0x11c448f479d89d6)))) (q (q (q (w 0x10123dac16d08da 0x67455d47c988c6 0x15142e688038346 0x68e0d1819d042e) (w 0x68a10bc3770d0d 0x270a0d1c5910cbe 0x2c12343c70105fe 0x5844fe487d8312)) (q (w 0x197c2bc8ad10ad6 0x22362208532910b 0x642fe81a30f49 0x42a0d1c015001e) (w 0x1aac3d2488f81c6 0x1bcc00a8019001e 0xf4a0d1c1a3110e 0x5fc1d743d381ee))) (q (q (w 0x68c49546ab84de 0x68e00c800f002a 0x224607b838705d5 0x1f7248fc4931549) (w 0x270e0e285718ae2 0xf0a4fbc5050785 0x5ec4284a098346 0x10b45df8a090a0e)) (q (w 0x28260d184250852 0x27da50cc4d50d3d 0x26c407d49f78346 0x19c20b49b18966) (w 0xa541948bb0943f 0x10a44fb8bbe9477 0x27de0d18425085a 0x1a6a55dc5190785)))))) (q (q (q (q (q (w 0x173c1d84b3f8b62 0x17442b84b738fba 0x1e8c13586c90b9e 0x273c37989b105ba) (w 0xdd450483db0cba 0x12cc4fb87b910a2 0xf5c1ec84af09ea 0x2dcc36445718346)) (q (w 0x68c1eb826b0f76 0x26c450a87a29363 0x12bc27a85710f6e 0x10b44288375177e) (w 0xf64212842907ae 0x27dc3dc8a090346 0x68c1ec83d716c6 0x300c2e789c28ae3))) (q (q (w 0xf5c1ed86c91102 0xeb43c089a50346 0x13d41e149b186e2 0x68c13589b11387) (w 0x1f6c4fb87b91412 0x68c4e14b738ae2 0x34442ce8a1e9387 0x270c4d8826f0fca)) (q (w 0x15c43ed8b730f46 0x10a41eb83d5085a 0x1ee450481a3084a 0x222b8c92b13ee) (w 0x1a6a063c0c701a2 0x15ec3d240d19886 0x15a412885f88f4b 0x17f43d289b18ada)))) (q (q (q (w 0x68c21483d707b6 0xbec56947a58d7a 0x15c43d886671256 0x68c212842d0852) (w 0x10b42128429177e 0x197c49549c38346 0x287e2ba8c409413 0x31142c986f5149d)) (q (w 0x1ec41ea83db0bfa 0x10a44128a090ae2 0x2dce0d18425085a 0x1dec3e087ff12f5) (w 0xa540cd497b8eee 0xf0c27a897a8337 0x1e8c2ba81cb0336 0xf641eb87db16e6))) (q (q (w 0x1f8c3d287dd0cd2 0x14720cdc1a31386 0xf641eb83c316c6 0x15c43d882f515a6) (w 0x68c21684250852 0x2824412819b0d7a 0x68c21684250852 0xf3602a83cc8337)) (q (w 0x66e0cd89f70f71 0x253228ec5851771 0x10b421284290336 0x140c611442d8346) (w 0x1ec627e8c228f4b 0x293a06bc6e101ad 0x1f6e20887b99466 0x190c32484471aed))))) (q (q (q (q (w 0x1f763738a4c888f 0x1d163a280110859 0x270e24387130036 0x248a4fbc05f1acd) (w 0x26e44914a09979e 0xcb40be8a338452 0x120c2478b46949b 0x2d2e1fd8b4a95a7)) (q (w 0x2a8a169c1cb05a5 0x9ac69c4aa38dfe 0x2dce288824296c7 0x1fc632c83290fe1) (w 0x88a350c26b0d41 0x12d25b5cb6b054a 0x2ee2237c46b08de 0xfec56b4bcf9a12))) (q (q (w 0x2dc05d814095af 0x1316262812897bf 0x8a619a85b30451 0x90a19ac6fd164d) (w 0x1bf42974b2789fa 0x14f42e34bed8902 0xfd411245c78cbe 0x2f9629e8be4844b)) (q (w 0xa540be80cd14ed 0x2fbe196865906e2 0x16d25b7c6eb16dd 0xfbc00845b58b86) (w 0xdc410f4b839706 0x15d45e48a5697f3 0x2f262e886690396 0x2af621384eb1579)))) (q (q (q (w 0x28f2050c2570141 0x954111425786ea 0x31160ae85369883 0x7141f58a1105d5) (w 0x2332508c55b0ab2 0x320646488d91a66 0x19a41b881cb1115 0xbfc5fe4c838aea)) (q (w 0x3d407783c2993b 0x1efc4f74d05883e 0x3dc18049ef8ef6 0x293626f8a4c9a13) (w 0x190e630864311f1 0x19041f783f518e5 0x1b9c28281611b0e 0x75c10089ea98c3))) (q (q (w 0x17f45ff8ad113ce 0x27ae46483f50b0a 0x47c29e80b51361 0x21ac4f583f50b0a) (w 0x2d4a4f5c8c90bfa 0x21243ff817b06ea 0x320427a8507120a 0x29160bd8a4496a7)) (q (w 0xf0c57c81bf062d 0x327c32783fd198a 0xc5e25884b5133e 0x3dc0028537164e) (w 0x20a45228849030a 0x2f8432f87891586 0x23042d787ff08ea 0x320c1b189050d82)))))))))) (q (q (q (q (q (w 0x17f443c8c8110d6 0x9ac46785750cd2 0x12e418b43fd9146 0x3dc00285370cbe) (w 0x16c423a84fb17c2 0x182c4bf88c10b5e 0x1efc3e98bc90c0e 0x231443587fb0ffa)) (q (w 0x17f443c8c8111a2 0x228c13588cf0aea 0xc5e424818507fa 0x11b4175879d189d) (w 0x12d40b68653133e 0xdc446080f70962 0xc5a435c18506ca 0x21ac2a687ff0ef6))) (q (q (w 0xc5e42488cf1902 0x16c427d84d914d5 0x2844303897f0c4e 0x284c4cb87d301ee) (w 0x1e0c3c388c106ca 0x2b0c5fc821f0f02 0x212418b882910f6 0x21e464088d1118a)) (q (w 0x233c2ba86690bfa 0xc5e1fe88a304d6 0xc5c0bd83750f75 0x228c4678c8104d6) (w 0xff61af88c8862f 0x158c2b344d98e02 0x31022b1c64b18f6 0xc34310861f0476)))) (q (q (q (w 0x186413c85fa8c4f 0x1fcc5ec87e68c33 0x21ae32f8bd09053 0x1882462c26d18a1) (w 0x27bc3fd46198c32 0x234633586c30ffe 0xf2e1c380f70795 0x4ca4bfc70106bd)) (q (w 0x136446649ef8e02 0x27f456244d991ae 0x16342448bf29423 0x9e45a48ba695f3) (w 0x1d340e9840484f3 0x28623880a083a7 0x60e07b818302d1 0x26525a4ccd90db5))) (q (q (w 0x119c23189959332 0x2e6e1b88b9a974f 0x174450989a51279 0x1ae430786b4927b) (w 0x1f8e07787e28d73 0x12d213cc6f904f1 0xfac2ac46f99706 0x126e24d8639095e)) (q (w 0x14f42bd82510ad9 0x18e62f985f907ea 0x49a4cec99d1735 0x141464241278926) (w 0xf8c04184529793 0x179428a8b6897a3 0x2d2e2bb8b4a96d3 0x2f6615380f105cd))))) (q (q (q (q (w 0x327a3f1c0f50fc5 0x31ca5fcc4fd0a06 0x9545234c418d1e 0x291e34486d70e6e) (w 0x1f42628c18b0a61 0xdc42e888d10c66 0x9542fc47d18cda 0x327e1b883ac990b)) (q (w 0xde01b844b07d1 0x8142b684090b8d 0x336629e85910402 0x15ac105860f19f5) (w 0xc341178d5099f7 0x2b3425180fa9a23 0x149a689c505095e 0x103e23484b3081e))) (q (q (w 0x20d2245c48b13ed 0x259c5bd4527819a 0x12c425a865307d6 0xfe45b3496781ee) (w 0x28ae2528a2a93ef 0x151411d82a9130d 0x15ec333853d037a 0x282c642856a9a73)) (q (w 0xa7c69682c105b2 0xb0416e87149a7f 0x34e46714715853e 0x338e333853d037a) (w 0x78446f825505d5 0x100c3f08d3e9a73 0xbac235830d0036 0x199c14f853d0ada)))) (q (q (q (w 0x192c10c80190026 0x129405e80b90946 0xc3416c82c09a7f 0x30a400d42d9853e) (w 0x11241f4830d8b9a 0xd0415c85490a8a 0x199c29e8d2d131e 0x128c3258219001a)) (q (w 0x15aa614c4a5017a 0x2e461482d91a7e 0x100a16cc6670a7a 0x27f4078801b0fc2) (w 0x15b42b582eb08d6 0x1a4418986930026 0x14f414f82d90caa 0x86410e80190cce))) (q (q (w 0x1514224830c843b 0x263c15d889b0a92 0xc4c10e8715016e 0x29d434683110d26) (w 0x14f410c82d90caa 0x260210ec667053e 0x20fc48488bb149a 0x299c15480d919c6)) (q (w 0x16bc11d85bd058a 0x88c0de89b70a8a 0xa7c29e81db03c2 0x87400c800d0cce) (w 0x5b3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,8302034746649542385821),(3,1135039063399170237),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,628950012817067022547109953668),(20,314474553079777614694311190581),(21,139103321989303),(27,13423386765),(28,9445746393866841956512),(37,1035941177416278159),(40,7342659925882862485639),(55,109962438246537),(56,1080969475564830864),(59,5152358504997523792227912499404993),(61,262466260059102798556430442500),(67,130302598054029),(68,66800826099900788803485832),(69,389300641935207681905832873525591345864708),(70,111225344864159681416273961),(71,819742003734659205),(72,114852565098911132782436397),(79,113260906021007),(80,131402243891334),(85,62870636590030026458628232),(89,77078245444448234050519202),(90,70125999540869394259697826),(95,136904701288617),(96,14363025563),(99,222655533981702),(100,1035946125218201747),(101,314474552710676099483480530992),(103,92369446043669),(104,517249969382001811665010535616634404945966),(107,1148557008301703387),(111,12080873621),(112,1148557009912176828),(115,1396180759832092691),(126,117658348609669),(138,75264155684704446714396840),(143,9187518998432269648040),(144,86871082803233),(145,4564081967666118052877509807964262),(146,73753182904654541010305165),(147,9445881507352818213009),(152,11843318662559812943920),(153,17181909223),(159,1013428127752904905),(169,11437553318590417379350),(170,62871706577752443885592712),(171,136905574195425),(172,69521425950599287018160327),(173,122060219670551),(175,557121078272726585324201902213),(176,1148554810553598177),(178,62871189992352237745176712),(186,7464233777429549245094465548714012),(193,549710364326812125370424467610),(201,1441221704109490207),(202,16711614633),(203,9445872500153832145056),(204,8301940153461960220805),(205,968354193227153521),(208,101167352012950),(209,1335409),(213,11364509430736402841604),(214,1315079681447600132),(216,8781690632659889864870),(218,6936804533563372576901),(225,810742502202318980),(233,77077507502626044510847176),(238,8560329705974398263431),(241,77380661380308926490812592),(243,819750800968704134),(244,1035923583082487942),(245,1035927981531652230),(249,578520570006689934129253466007215079235622),(250,732948758678933967724783665156),(255,126455716831369),(265,69521425950599287018160262),(267,14093884494345341984823),(269,2576123542324171682469133957726216),(270,8560329684531774136467),(271,314474553079777614144354091056),(273,102266259734690),(274,8892371098751414640836),(276,14020088508101261893661),(278,73753182904654541010378920),(280,76473782561672966145056988),(283,124809469681862),(286,292173496529775496914805170198),(289,122060489285782),(290,8892375602350102446216),(299,314474553190408538990575878175),(302,2150098845719447346883892655210500),(305,8892375605650314944687),(316,1139543209829343394),(317,8892168410377017901201),(320,869296994543485073),(326,76473118379792824597512356),(327,626467785767262819102820999301),(328,1117003217700716560),(334,9150553440594841485342),(340,1121499673590669476),(342,1387141674136010772),(343,93091900318791571029205033),(346,314473646385435442613838397520),(347,11806208971389683367967),(350,846777897163456660),(355,828761848849604741),(357,1396149973036613654),(358,11437841578103627202598),(361,93696104915636158239940630),(364,8560329682332616548499),(367,8486484173537817460935),(394,105015844151461),(395,338959457322225397126340036512628498505780),(400,9445746393866841620625),(407,11363433064927097757716),(410,136905372737720),(411,307041168527758110209454997532),(412,869298644079460514),(413,869298643609600157),(414,7932987261437885997188),(421,9445881521098324426911),(422,77380587570808036982833302),(425,9445872477612233072813),(427,1139514621251829917),(428,7084410015749225414812),(430,1135012671898681500),(431,17181909193),(432,1135011022027219100),(433,314474553079800153585719427120),(436,140204713058524),(448,1148557008301646014),(449,9445881522746383933602),(453,1153060608667254972),(454,1148554259522396319),(457,1148522919883980959),(461,1148555357825917087),(462,348491518001450541242993035496662464970908),(463,1144019871287656606),(464,628947291221195749402011156628),(465,1148554810553540792),(472,136905171460294),(477,968374535534575763),(479,7121298999747529670705),(480,122060220711091),(481,8191322731717166416004),(483,136905372786913),(484,77380661380295180246335647),(485,8191322748762147184799),(486,2804215870119336812548),(487,37480722275684918933962796),(488,828762948898160788),(489,9408807852129016660127),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(495,178125984538628),(500,112163609419908),(502,179225630400518),(510,140754199937076),(513,963883583378350214),(514,1035941177416278150),(519,8597218684474540343433),(522,71637415024765417651994760),(526,77075699505508196780597405),(527,8523395679379461947524),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,80273342496881),(535,119860593524899),(547,1139535514053419196),(551,9408924972108614082722),(557,13577312604388730724400),(562,1153045214430617760),(564,118211594543254),(567,131406069620886),(569,71939277553794800009076881),(574,8892375592454497812616),(575,62569327548896197049720968),(578,72845418376549429549342860),(581,61964864567030737729060999),(589,886432171443952325678225743955),(595,119861130453138),(603,633902377990552206066352316566),(606,126035128804232467466305562),(609,1144052860663341242),(610,995397782834733202),(614,2576153250165031468994611160416276),(620,12953485364),(624,307041169708493860410606764060),(632,1008927827197288604),(637,32040039506528530462162974),(645,8302025738897511932049),(654,616563963369035775440288284806),(659,117658213589013),(662,1144046262788145329),(675,129757942939812),(678,14093884498193834369086),(688,11843381719552337100862),(689,631425288949317887835567218888),(690,1121523314164293758),(691,1148541614467727558),(696,7932757550916841644097),(721,7932955736791659724959),(722,2393604140929220606014768808468521),(723,262463237744594295481530769412),(724,33853944816841031409844268),(725,14093884494345342033979),(726,1144052860663316666),(730,77380144830927622167199917),(731,314472437607126708736328433696),(736,77380587593335930254500013),(739,136904701411492),(742,1135039063399170220),(753,8892375605650314879142),(756,77380144848956864553672879),(761,1144046262788341966),(762,1144046262788341934),(763,1080995317645164718),(764,1144046262788145326),(765,1144045712428351662),(780,5192925804921273141655915116216513),(787,633898146454972586095898132642),(788,1387154319325175837),(789,1319612968828518444),(796,9372026984761090752713),(799,73753182904654541010337960),(801,1153061709051470055),(833,14020088509751603200059),(835,1121520015763841193),(840,1148555905367113890),(842,100616253898804),(848,96718677764131257546350633),(850,314474553079777614144354091049),(851,1441187618913329169),(853,1441214007528095761),(859,169328817692725),(860,76473782561672966346342588),(861,169328817659957),(864,2576175540341064627155384631164976),(867,1720444884026638398),(868,38387453479834795660148768),(870,1157563659545469103),(881,1148554810553540809),(886,127556503502957),(892,67103426737414140121596054),(900,11437445230550093045801),(901,277331515939624790701357154348),(902,1787965339640979460),(903,1121526065158439108),(904,1751958533056086060),(905,1013429776953188487),(907,126035128903311657187844116),(908,3514653),(909,3547445),(910,124825944802264998271008838),(911,3318025),(912,1153060607929049303),(913,9150490364358582894632),(914,3481873),(915,1769972931565568044),(918,3449113),(919,7708078290576763779688409084633108),(920,3514649),(921,3547417),(922,77077323003645814291841183),(923,633901773896676362166604251298),(924,3416349),(925,127558852591779),(926,262470492037476332793191841836),(927,3547421),(928,3383583),(929,1121530463808970977),(930,8855419053362740609158),(932,1711436585663037531),(933,1062977068563013765),(934,140202431144134),(937,3449129),(938,3481897),(939,3547433),(940,68009641365157813406564492),(941,14942340130748496445506),(942,1783483730447679532),(943,14020088513049064284205),(944,1819512527466643500),(945,1842030525603495980),(947,72845455256526777146785932),(948,3121461),(951,2150190453584585897409895756611588),(952,3383607),(954,1148557009174143191),(957,3547447),(958,5172633491494854327299237135769750),(964,3547457),(965,218258158952452),(966,9445881518350417797303),(967,3252551),(968,3318085),(970,3318087),(971,140204713058492),(973,9002857885317668872356),(974,8302034745000006516893),(975,14610298737421724516418),(976,1121499673590669445),(977,756685010740740136),(978,1013428127752904839),(980,3416405),(981,3449173),(982,3514709),(983,14094316844858177626215),(984,1013430327111729287),(985,10920981455571303825425),(986,631416523351564853400065794198),(987,1134987379439861884),(988,76171329727821077353734340),(989,314474553079777614144353992736),(991,3449191),(992,3481959),(994,8302034753246343700625),(995,37480722203628425615786028),(996,1035942826683719814),(997,1080944183911415920),(1000,2576145826757475156052246857646118),(1001,3481969),(1002,963859390498128004),(1004,38388006967726499579748405),(1005,623995533130310265681254858948),(1006,9408960997608909955229),(1007,123155101302916),(1009,7932910687049342812212),(1010,657604719426961424),(1012,15790975927630359339028),(1013,117657543164036),(1016,37781330218939061262123040),(1018,72846562326919316090921136),(1019,37783101318059662709923844),(1024,702640711069343772),(1025,134155989524643),(1026,1134992872366907445),(1030,8855301925678172479529),(1031,138554573168781),(1032,589388335463103144206827516689917627498502),(1033,1080973871395774505),(1042,136354073264332),(1044,943345977305890528239674507286),(1047,136905573728425),(1048,1044949476249239685),(1064,711649014467035166),(1074,1121500773102297223),(1076,1148550411231920335),(1077,17114800369),(1078,828762948898234525),(1080,1153060609002537147),(1081,1085491218744410245),(1082,876598),(1083,4611978781543446609949),(1084,8855473082259450224692),(1085,810733703222796349),(1086,9445746393866908999839),(1087,9445818456959444811983),(1088,15237582613718174720038),(1090,75264487748621820547678374),(1092,37783212016539602115731488),(1093,2576158207669025284389225705693222),(1094,9445746397715266904224),(1095,1261090910939283464),(1096,7932969247040450379935),(1097,77077913344508114605703313),(1099,9445854496203099005097),(1101,9003056067342048198805),(1103,8744801638765309755528),(1109,136350045495319),(1115,11806425149670295044137),(1122,10920981455571303841809),(1123,77380144848956864553394321),(1128,314473646274736963220564008998),(1129,14020088509751603191861),(1135,1071984270166646959),(1136,626473528865958842727098843298),(1141,1157563659410440304),(1142,855784546662424726),(1147,9335137999664684212432),(1148,1148554810352263394),(1153,2576175538828136249009048058765332),(1154,14093884498193834369118),(1160,72239811764105944402854024),(1161,128452722261108885795127334),(1162,633902378470266636671556796575),(1164,138003139313814),(1166,4686022490505305563183),(1167,68010194889099754821902481),(1168,229256563433501),(1169,11806425149670160670752),(1171,1139547610426384585),(1173,136349240836228),(1175,9187307307807158878372),(1177,1139531116677685405),(1182,1022576860198437436877838008382),(1189,2194621922925911223719463556997246591612496477750804234244),(1190,119861130412236),(1197,134705074331798),(1203,59487456038678643604649163526769541223),(1209,59486685227873450670415155984895361087),(1211,108203399286036679835312166),(1213,93998668456996079970009126),(1215,136904298799297),(1222,1387144422915194909),(1223,855785096552554646),(1224,14093884498194169839678),(1225,14093884498192558907423),(1226,77380661366792630587482310),(1227,3416445),(1228,1153061708313116883),(1229,544759509646406076895413289100),(1230,7748648029807043737515856499236886),(1231,68009604521225754697244822),(1232,11437512784544503603222),(1233,1148557009912430812),(1234,3383679),(1235,314474553411877577905983103007),(1236,38388006990259340922232861),(1237,1013428127551529110),(1238,11363716799950764785693),(1239,1148557008301383839),(1240,76775645027646455489872070),(1241,141303955292224),(1242,136350246895646),(1243,1139538264241643693),(1244,3121473),(1245,9408979025203170083004),(1246,139104932995304),(1247,140204713124072),(1248,2548021),(1249,8855450585157538005193),(1250,9408668240540568117398),(1251,8560329705974398525606),(1252,2629941),(1253,11400380605617169367072),(1254,160950945671151468505186172948),(1255,139104932864184),(1256,1013428127752511638),(1257,9445881522748867313852),(1258,999917328266420359),(1259,1148536115969646727),(1260,2109625634075198725154377962930198),(1261,9408852905719019782279),(1262,3137857),(1263,77078356151935922735431837),(1264,2629943),(1265,38385793097219529056239648),(1266,1121528813467541688),(1267,130857387614409),(1268,169328482099236),(1269,628948804112653380494432280628),(1270,138003609215126),(1271,136904701649089),(1272,9002857885867424587923),(1273,7933005284632488460420),(1274,631407152995754114171500994708),(1275,8560329705973458854023),(1276,855785096552300691),(1277,1044947826982305928),(1278,1144046262788087982),(1279,3416373),(1280,108203546823956623799140390),(1281,9445872508950931939516),(1282,9445872508949925167261),(1283,16711999672),(1284,13245271187419505696800),(1285,1148522920622260386),(1286,1724914395571945504),(1287,9408979022453182972082),(1288,5152326320672602221548028760015016),(1289,3383655),(1290,16711606441),(1291,8191322743814277611670),(1292,14020088513050675208252),(1293,9445872500154973159629),(1294,9445746390018014355616),(1295,124826276857168573564903465),(1296,1153061708782878910),(1297,15503843527),(1298,314474552304843223513463832608),(1299,11400650854583918886972),(1300,309521886338902304169849552916),(1301,9003029042996780089491),(1302,11843332145867213127700),(1303,435603969843311442845647254387574379651132),(1304,1044949476249731081),(1305,309519165960660268824102510624),(1306,1099005867595538637),(1307,77682892848727232232439986),(1308,77380144799411770892746909),(1309,309520675531379683284700364822),(1310,314474553190408538990710325280),(1311,257509664014224383754369138696),(1312,5172583969358076896419974768468118),(1313,9003029041897000100018),(1314,1441221704109391903),(1315,77380661434358720095813794),(1316,3137847),(1317,38387896201690914952200230),(1318,4612194984563271082013),(1319,76171329727821077353693380),(1320,1139514621721690274),(1321,1139538264241578153),(1322,968373436358566035),(1323,11437553318590417354790),(1324,9335151507164628623561),(1325,11437512784544503603238),(1326,9002880403865561612461),(1327,11437553318590417379366),(1328,73751264222569753054724244),(1329,9224471039422762541239),(1330,8560226109437798129797),(1331,9002880406064719110308),(1332,9335151503865624019122),(1333,14020097521899197399100),(1334,6247586342789922104889015215210516),(1335,8302025743298712887456),(1336,17181909224),(1337,15385147574505182167132),(1339,287221736446443471758726266900),(1340,309521886338974364513270726688),(1341,37783433354935644281241632),(1342,9335178538108174434461),(1343,140754200043703),(1344,12080873493),(1345,9445602263833815408807),(1346,4503148070054836992469201363058833),(1347,8892402627796626964589),(1348,633901773675301922482066571421),(1349,519983528094140899050160071228239733694513),(1350,114852565098911131373150253),(1351,851279847053607069),(1352,9408771818932743168154),(1353,9408956492909435797708),(1354,9002839869819446468756),(1355,169328347856932),(1356,1121500773102297238),(1357,14093884496544566927422),(1358,1396185707164516383),(1359,1720444882952634419),(1360,2433305),(1361,136905574195393),(1362,8302025743298779676831),(1363,9224241334949502181530),(1364,77380661434356521609183406),(1365,440756830163169145189180882972),(1366,66497856775239681491239059),(1367,140204713124041),(1368,14020088513050473570349),(1369,828761849185075333),(1370,19647332212727234408218646),(1371,1153058409375260853),(1372,9003056067342384013476),(1373,77076953830054865602134148),(1374,557134981030346132099586736261),(1375,140754200109240),(1376,8560226109437798293637),(1377,1441220604597764125),(1378,71939646596776408078729384),(1379,940912111642703345472452132924),(1380,122060220211335),(1381,14093884496544566927454),(1382,1148541614467629206),(1383,115759001155155279460712518),(1384,136904701427878),(1385,9371959419221404950654),(1386,1121520015226896565),(1387,1040455223410835663),(1388,123709756727494),(1389,118210789040275),(1390,1117010917370028164),(1391,9408965501208202059959),(1392,4259615217133407037068699517697311712884391967),(1393,109960826789897),(1394,136904768757953),(1395,1121510669915046024),(1396,136904835514422),(1397,896317493198864519),(1398,633901470742785174533660311708),(1399,614092010897349643393312153734),(1400,9445872506202152796324),(1401,93701196901639459355156502),(1402,2393604140929220610521119093997616),(1403,1040455223410417811),(1404,1153054009516957872),(1405,1116993323573371012),(1406,886403456061535570322036416582),(1407,14020088513050674954269),(1408,9445872500153832251552),(1409,139654688743550),(1410,9445746393866908729503),(1411,9445818456958974943392),(1412,9445746390018416705693),(1413,9445746396066401747101),(1414,1040455223679312073),(1415,9445818464106471563440),(1416,1148536116574019785),(1417,1117015317564457119),(1418,9408708773487305965734),(1419,846777897163235461),(1420,574467049787519330996378976388),(1421,105014636109975),(1422,1153060609002856636),(1423,1044962122310688903),(1424,9003056067339632058501),(1425,1022420481855627428),(1426,1715907196317302832),(1427,123709756727446),(1428,1013429776953188485),(1429,1139543211977023664),(1430,1076461478293684399),(1431,828762948898250902),(1432,8560329696077853819015),(1433,1148541614467727510),(1434,111225861386506744800010288),(1435,1080943079768596521),(1436,9003029036947452944562),(1437,77075810226509984157679766),(1438,8855301943827497287845),(1439,114852565098911132782657613),(1440,6494006103054195196039),(1441,10470203527),(1442,1013429776952729733),(1443,1144034165945630846),(1444,5172633491494854327299237135769754),(1445,132506655056079),(1446,14093884498194169970750),(1447,77380661380303427791585442),(1448,62871559003799854209179781),(1449,338958626514145870606009611250477375586352),(1450,1130537662727880868),(1451,869299193969549462),(1452,1080995317645164711),(1453,11437512784544503578655),(1454,14020088509750529499195),(1455,1117010915759415428),(1456,614092011044941609281114112148),(1457,89464680079549715785760804),(1458,1040453574143393993),(1459,8560329705973257527431),(1460,1148557009375387855),(1461,58337460022479383659036822),(1462,9445881521097653338271),(1463,77077913376038260135559344),(1464,77380587498742195131195553),(1465,120410952949910),(1466,72846562344937562421198993),(1467,8781695141208057897161),(1468,108312969494662),(1469,7932955736241568268447),(1470,118207567093831),(1471,122060220555414),(1472,421967749342159459622661963987299036446724),(1473,8043748802220925706402),(1474,1148548762098712766),(1475,9150584977888808198276),(1476,968389382095954055),(1477,1117010917370028062),(1478,1013428127752708255),(1479,15237582613718174720022),(1480,9408924967160811716770),(1481,8892371093253386739848),(1482,314474553190408538990576066592),(1483,139104932995273),(1484,77380661380303426583543967),(1485,14093884496544365289527),(1486,1932061833804546056),(1487,1400637077774827528),(1488,9408807852679108141215),(1489,9408979025203170214076),(1490,4612235516959112183837),(1491,9445881505704490705103),(1492,9261364504478491115668),(1493,108202698242201285109932073),(1494,72845455265533976401526924),(1495,2398355985748044693536),(1496,292173496603584993957834391574),(1497,1044947826981871749),(1498,8560257638483815964807),(1499,8560221605838304977032),(1500,70126220951332925597876358),(1501,8560293666731079549064),(1502,1044949476249747589),(1503,123159933731020),(1504,255035295425001063863829135382),(1505,1080995317645164735),(1506,77380661434356521609445582),(1507,999917328266616967),(1508,77078356133924276428005582),(1509,72845455265533977341075596),(1510,38387453479834794720493599),(1511,70126220951332925597876375),(1512,71334740861516989435453573),(1513,1144046262788169902),(1514,8377402724799867251619418779992086),(1515,11437512786193771020319),(1516,968375087236694163),(1517,108203214755541699263078479),(1518,7674638256168252850309),(1519,6936696433976968110220),(1520,122060220588179),(1521,1396151622304055327),(1522,1121527164670107774),(1523,9408961004756541432034),(1524,14020088513050138124341),(1525,1076486768202145926),(1526,9187564039927511089359),(1527,4686035980413466746909),(1528,75264192600716641195188359),(1529,9445818460806795862192),(1530,1148554810553278648),(1531,9445872513900344737965),(1532,8302039254097393516596),(1533,131404995559591),(1534,139104932602040),(1535,16711753912),(1536,864795044384989340),(1537,14093884491596093440062),(1538,9003096603038974386349),(1539,1099010816069132452),(1540,136905037242564),(1541,52896666541324006669254792),(1542,6678478045741919027240),(1543,1315111018065862660),(1544,1067476821644779680),(1545,69520245219352135872135336),(1546,633902377326298265033976938658),(1547,828761849185149061),(1548,77380144848956865694474416),(1549,9445818456959444656288),(1550,1126036811544150194),(1551,9445818456959444811977),(1552,71939646596776408280129687),(1553,122060220809351),(1554,9187491980684071280797),(1555,11363487112520941248532),(1557,9408884439714182586569),(1558,77380661420846272550281435),(1559,8302025743298712903840),(1560,1153060609606951132),(1561,9445881516150522241214),(1562,108202919607636518030991401),(1563,11437445230550092947487),(1564,936859236700323973),(1565,7564011843719496237213),(1566,9445881514501254660255),(1567,8560329699926145007752),(1568,77380661375804228358594766),(1569,309519165997544756919495245870),(1570,77379554490082915784056983),(1571,1148554810553671881),(1572,9445746389465640984721),(1573,9187518998432538239112),(1574,14093884498192558989367),(1575,1035941177416278183),(1576,8302034753246813462673),(1577,314471831225602389870454898708),(1578,1153058410180960457),(1579,999917328669073543),(1580,279808000370424893023302664236),(1581,1396185707164639263),(1582,14610384314611744227394),(1583,139103053611036),(1584,77078208559972786263220425),(1585,1153058409375342773),(1586,1121530463808979169),(1587,1387177409069375541),(1588,1139543212446990500),(1589,1139543210366369956),(1590,2393557084698662332589892580884502),(1591,73753035303668260283908228),(1592,65894242622850079749456006),(1593,77380661420845722727334094),(1594,1035923583082487951),(1595,15975452360722967052326),(1596,11363757332347545362452),(1597,138003609215111),(1598,1441187619047702557),(1599,1013428127148531847),(1600,136901278269492),(1601,38387564200847577683779625),(1602,1144046262788145343),(1603,1441187618913443871),(1604,9445881507354093740240),(1605,77380144857966262831538351),(1606,32702415028987521927355516847590023453765615820804),(1607,1099005316161675397),(1608,8302025738900263403679),(1609,3991994022093203360272889059534160422334963716),(1610,15385107008019447037972),(1611,1139547060267884750),(1612,104465954168995),(1613,14020088505352482988085),(1614,139104932602025),(1615,11806488200064608370720),(1616,14905446628856175190060),(1617,1135026966690889852),(1618,9298172442926567202940),(1619,1035947774888738918),(1620,1099010815397568681),(1621,9445881521098123239623),(1622,981897982156013608),(1623,851279296895164548),(1624,100067638165525),(1625,59243416400319521383055493),(1626,124826276857169123925016614),(1627,14905446628856040955950),(1628,6198808639032118452264),(1629,1098979476296196244),(1630,131953475846165),(1631,103366375415977),(1632,5192893616968946841756749807296674),(1633,1013398437381013534),(1634,860288145685758111),(1635,869299743725289634),(1636,9445746396616157946057),(1637,619027450555899340452879679642),(1638,1008906932516479108),(1639,115457101795695841719599151),(1640,76775645027646455489609894),(1641,16644276245),(1642,623994323909180582197724250245),(1643,15033663509),(1644,9187518990734614405257),(1645,1117016417478754461),(1646,1117016417277452433),(1647,1117016417612955807),(1648,121509458256004),(1650,108207236208800712819785766),(1651,3023169),(1652,1013431426018943123),(1653,4848082714518851612796906927161382),(1654,623995533130310265681456201860),(1655,9445872500154972758173),(1656,1148557008704381135),(1657,132504910110884),(1658,9150301219222755262596),(1659,9150598490336890831049),(1660,1035927981732978822),(1661,349852148684097515357824803178703714812040),(1662,13577744987886713684072),(1663,309517049787010571166598676524),(1664,136902688039081),(1665,115457101755155197461012511),(1666,8523395679379462021252),(1667,1044959371854258309),(1668,64986847187275520993910935),(1669,11400551742402673942569),(1670,1044962119425335471),(1671,9445881522748867059900),(1672,105016045478050),(1673,77077323003648562936660102),(1674,1000352269977598010409483690016),(1675,2576153250165031468994611160285204),(1676,123155771826209),(1677,13577871053491706396720),(1678,1153060609606656157),(1679,1387144423049437213),(1680,1148545463831945391),(1681,71334740861516989099909265),(1682,1139523419156750481),(1683,855784546461073431),(1684,19647332235247981995261972),(1685,1004404982089474194),(1687,9187564039927510933664),(1688,11474726029915203174432),(1689,139104932864201),(1690,1139547611298857185),(1691,1130507972356915350),(1692,8560329682332415287446),(1693,1121506821422514309),(1694,1139547611298930919),(1696,15089945617330784911409),(1697,114912321380484),(1698,9445746396616425996447),(1699,11437661439067005837365),(1700,115457101777678691008405551),(1701,170978085101621),(1702,68009715161141307633746065),(1705,8560302672830822645896),(1706,2576153250165031459983562205552660),(1707,11363716799951167463444),(1708,8560302670631463428232),(1709,139104932913345),(1710,8301899612812734611484),(1711,11437512786193771044895),(1712,7674732831760427630725),(1713,93696437024583479422476329),(1714,756683909819277361),(1715,62870046294216368882516103),(1716,1076480171736342663),(1717,1153058410180649143),(1718,1080990367828746281),(1719,1080990367829262441),(1720,3568273057008844520987282489614878585668354080),(1722,1044949476249731207),(1724,9371765736939972976680),(1725,9408852905718818807991),(1727,1148554810553278647),(1728,77078208514932941027475639),(1731,134705074331846),(1735,1121530462734917815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613472,get4 s2613472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b442a285bd1909 0xb9c32a82230576 0x2dc05c8d3905d6 0x87400c8667053e) (w 0xb642b5856d08d6 0x8ec162430d8a7a 0x8ee33381bd0a8a 0x1a2e52c868b0035)) (q (w 0x293c6a1852f12bd 0x16b426184270992 0x100c32a868b0e0a 0xbb417880f1017a) (w 0x34842f18b2d1a72 0x11ac186823b0446 0x87416c856d0ad6 0x14f400680130032))) (q (q (w 0x2aca05ec667053e 0x199c0e08d071136 0x88c2538b38843b 0x226c2de842b058a) (w 0x70468385450806 0x150a16cc6670016 0x16e447086b919c2 0xffc69c85f914a2)) (q (w 0x7942b6856b009e 0x26dc333829f13ee 0xc3605e87eb0a7a 0x237c2f784030ad9) (w 0x226c1628a5103c2 0xc3400581c11a0e 0xc36333829f0a7a 0xb142e683410445)))) (q (q (q (w 0x151444d83e70476 0x70468382d90a92 0x237c0cf81e507ae 0xa7c29e856b0ad2) (w 0x332a0cfc0bd0cce 0x17b450580c114a2 0x26dc1868a0f0d12 0x67c333829f0a7a)) (q (w 0x2de44fb83e88183 0x173452785450382 0x1a4432a84a7084e 0x2f4333829f0a7a) (w 0xb660cf85df0182 0xec44d89f707a9 0x14f40de823b0a92 0x8ee05e8667053e))) (q (q (w 0x150c30786110a5d 0x131c260842707d2 0x257c1898655094e 0x13c4fe82f105d6) (w 0x27dc0f2856d15d6 0x2f4333829f0a7a 0x88c05e87eb033e 0x14ba16cc23b05b2)) (q (w 0x195400884c70982 0xc442f0860f0c22 0xf9c162895f0b9a 0x15242a2889b05e2) (w 0xb640e08d07043a 0x199c14f853d0446 0x30611d80c1033e 0x13c1eb8d070805))))) (q (q (q (q (w 0x7842f78d390ada 0x2f414f853d0182 0x3012060c883033e 0x10b43e5419f8cce) (w 0xb662008b66843b 0x441a085e10b99 0x2de41f382c50a8a 0x199c29e83d50076)) (q (w 0x183c55b892a8077 0x150c0e0819b0f96 0x88c521803b0a92 0x15a439d81e10476) (w 0x2f4333829f0ada 0xee29e80c105b2 0x7842f186a90b99 0x290c25082230caa))) (q (q (w 0x226c1f382c50022 0xf5c0e085490a8a 0x2f4333829f0476 0xfec1fa853d05b2) (w 0x31ba05ec0c10076 0x2f4007819d1006 0x14f4060803b07ea 0x68c44a403b8cce)) (q (w 0x3062508a68817b 0xec2bc857b1281 0x7041f3854a8077 0x10ac2fc419b8cce) (w 0x6f453341a38b5a 0x7863338cc70672 0x248a11dc17b1045 0x36c10e430d8636)))) (q (q (q (w 0x2cdc406431181b2 0xffe57181f70627 0x1006228844b1811 0x112e24e84d50979) (w 0xc82244c4890835 0x15e45f2449d831e 0xb04151842c897b 0xaf615e86670382)) (q (w 0x291a260c18b1125 0x13b4261c6630dc2 0xea4113869c898f 0x26e453542278656) (w 0x177e1b8832d0752 0x254208cc11902d5 0x197469e45e18cba 0x183e37286428bdf))) (q (q (w 0x35a308c2fb15a9 0x198c52c40d789fe 0x1a2e0c38d4c8c87 0x1ec2354c65911a5) (w 0x61c48f46b98942 0x1c5632f8aa28da3 0x2e9a10bc66b042d 0xe140f0473b8a2a)) (q (w 0xe1632b874883c3 0x1ed2014c7d90051 0x16841e7451b8a36 0xabe32c82ae879f) (w 0x189a3a4c00d1579 0xe1c0c146279a22 0x1ec628a89948307 0x2a121d0ccbb0741)))))) (q (q (q (q (q (w 0x14f444247b58302 0x48e21781228f97 0x24f23ecc66d1051 0x199448a47e18cd2) (w 0x126e317849a9007 0x269a317c66d1115 0xe741ae480d8cb2 0x1d6c667876086bb)) (q (w 0x20a62de8c18873b 0x1a4c19d811d154d 0x1bac3478c2c823b 0x1a4e5058b4e8677) (w 0x1d12227c44f16dd 0x48a442c11b022e 0x8945a58b0d07c2 0x318a091c5fd0a9e))) (q (q (w 0xd540a442258dfe 0x331c17146ff89da 0xccc4d6488b85da 0xf942a448938cb2) (w 0x14f42bd89c6912b 0x122e040848a9137 0x234e28286e10a65 0x2c1246fc2fb140d)) (q (w 0x2eb2446c507111a 0x123c65348e1892e 0x247e379896a922b 0x24f60c589491616) (w 0x14e248ac4831229 0x13b449e8915123e 0xb7c25749158316 0x329c2818cc90a5e)))) (q (q (q (w 0x29f41c5864b0b8a 0x1c842768139123f 0x133209cc6f31292 0x233c13783750cb6) (w 0xd3c1aa89691202 0x65c24688590636 0x329c27a850712de 0x14e4232853311a6)) (q (w 0x206427680c50272 0x25243798721122a 0x50c05d80c8818b 0x32628385251336) (w 0x192c0648c7b0425 0x110c22284870d62 0x1bcc390865d09da 0x35544b740c98846))) (q (q (w 0x13d428280d310b2 0x14e42978171030a 0xc6c4a486f309da 0x233c32d834f1202) (w 0x332449c413986aa 0x13b409c80c9194e 0x3144a486f30e42 0x13b43798721123e)) (q (w 0x121c20240c59292 0x108c2978c7b095e 0x3144b540c98c96 0x254c2838860818b) (w 0xc64660413998b6 0x91432086470892 0x27942cb83010ce6 0x25b4681898311d6))))) (q (q (q (q (w 0x42c02989431896 0x43435d80d30636 0x31b44ff87310ffe 0x1de43bd817b01d2) (w 0x21841cf8ca30ee6 0x141c27e85030272 0xb241d2889d09ea 0xaac1b8866b0d7a)) (q (w 0x165c6324139852a 0x10642728b828427 0x62c03384310a62 0x13dc40f8d710926) (w 0x1b1c137826109f2 0x1dec3c087ff148a 0x25e40bd8bd70ee2 0x19ac14a889d125a))) (q (q (w 0xcc2b8431986e2 0x13940778145028e 0x1e744428ca316e6 0xce4c1818513aa) (w 0x8de5bb83f5046d 0xc642e785d112da 0xb241d286790602 0x4e410989830556)) (q (w 0x9ac2ce88bc8633 0x1dc43c08a450632 0x4e4019886117ae 0x201418d82950cd6) (w 0xc02019c2131306 0xd3e0b083a30b3a 0x207c42084e50da1 0x5ec0bf817d10c2)))) (q (q (q (w 0xe7e12180e31762 0x19c40f817f175d 0x10a21d1c3e10836 0x2ef420c84a300c2) (w 0xe8c6518b83027e 0xa5444e839f194a 0xb2415583a50602 0x128c4ea8428873f)) (q (w 0x4fc23d8861177a 0x2014019831907de 0x22742c88679073e 0x197c09c83710cd6) (w 0x27fc40286ba8067 0xb3c07d877319d2 0x1244336815d0a5e 0x2f0c071896d1a5e))) (q (q (w 0x308c09f83f506ca 0x361c36986d71666 0x14141a786410c8a 0xe94019898b0dce) (w 0xce14a82ab0592 0x250a09ccb9d0ed9 0x1cec29b431986be 0xe7e373835e869f)) (q (w 0x13ca18cc6e70631 0x110429b43a3964e 0x5646c344298a66 0xbdc01988f282b3) (w 0xce45e86871216 0x2182222c7811489 0x1ff44ce446593a2 0xdc43e187c10ef6))))))) (q (q (q (q (q (q (w 0x1a1e3f087808a4b 0x29da363c33d0965 0x20bc45e4805852a 0xcc4a148198cbe) (w 0x22f440c82fd11b2 0x5fc1378c9e8067 0xce01989529033 0x9ac3e885af03e5)) (q (w 0x15d42e881cb0cd6 0x11923e8c77703e7 0x262a232c0e301d2 0x1114430481f873e) (w 0x119427a8507171e 0x4541fa864f095e 0x456164803303da 0x18dc2c887d114ad))) (q (q (w 0x72c2e8857511a2 0x4544a9444586e2 0xcc135844512da 0x84c4c14115903e) (w 0x4564a1865f022a 0x454222c9b306bd 0x10e41e741159286 0x100e20189b08873)) (q (w 0xd7a232ca1d0489 0x49a3e8c94311d6 0x15d459a41278dce 0x14ec2d785a4903f) (w 0x15242a385a587d6 0x329465183e10822 0x250c2c887d10066 0xdd43438a44905f)))) (q (q (q (w 0x1edc1f08ac08d0f 0x2f846528ca3105e 0x218407b8507164e 0x9ac1f583f70d0e) (w 0x174401985750cd2 0x197c3e883191316 0x23cc44e8591016a 0x1042019c943022a)) (q (w 0x2b646528ca307c2 0x22742c880b50066 0x254c4a1811511e6 0x2ef436384108067) (w 0x2d44d88ca50c9e 0x22742c283f5161a 0x17f44a1811511e6 0x111208ac3190fa2))) (q (q (w 0x4544b689430066 0x1e745c1403392a6 0x46c27284d0822b 0xd861b08a828633) (w 0x2ee4211800b19d9 0x2d22343c53d1362 0x1b5a363c68f0236 0x19e23dbc68f0a26)) (q (w 0x10542a147d185e2 0x19045d4441587c2 0x210614f82e6905f 0x1062430c5071a09) (w 0x2c9434143f387e6 0x156a1b5c31f06d6 0x2ec22adc5d50392 0x582341c31f0536))))) (q (q (q (q (w 0x227628686e71442 0x9ea068ccff01a1 0x614584427b850a 0x55e32f815691a7) (w 0xc5a0acc64502b1 0x236c46588cf16a6 0x228c13583fd0dce 0x55c46a84d91186)) (q (w 0x195c26f85de862f 0x31e06387608bbf 0x2e52451ccff0d35 0x340418b48cf89be) (w 0x232c0ab88d513d6 0x236646483fd0dce 0x21ec0c58ce90a61 0x12c43f18849190e))) (q (q (w 0xf842b88bf90946 0x106c1fb83ef07ca 0x202424980670832 0x2e6c3ff87891032) (w 0xc5c2ce88d91182 0x19fc46489eb10f2 0x23541fe86e711b6 0x230c64088cb02ae)) (q (w 0x110c2a3431789b2 0xf844fd8411040a 0xc5e18b88cc87fb 0x1d9a26cc5bd118d) (w 0xc5c46b476780fe 0x1f8e69b86da862f 0x2026111869114c5 0x15742e781c50fc5)))) (q (q (q (w 0xdb438847e38ab2 0x212602281ea86db 0x12a43cc42b1881 0x10bc5c1404b88da) (w 0x12e236804b10f7 0xc5a13cc2791655 0x160422743398672 0x272c158444f8922)) (q (w 0xc5a236c295064e 0x14244a643498692 0x1e9400b450989fe 0x15dc0cf45818d72) (w 0x4d45e545778a7a 0x4d604b818102d6 0x1c2a0b5c6f71435 0x1b0c22f873d199e))) (q (q (w 0x180438547a59322 0x1b0c1d48be908be 0x26943c187f31322 0xea63b289ff0e36) (w 0xc5a300c5151525 0x2bf456548c18076 0x1c0417a8abe9187 0x23264bf893e918f)) (q (w 0x2572465c50f10f1 0x1d7a464c7151192 0x42a157c2af0ed2 0x3a409c417982f2) (w 0x214c57180cd1126 0x6340c4818f1066 0xd7a3afc29502e2 0x8721decbff077a)))))) (q (q (q (q (q (w 0x140418c48cd98fe 0x235646489808633 0x235e62d8a491325 0x23665c1846f0f61) (w 0xc5a46dc50f0485 0x3c410e42ed85da 0x141434948eb81f2 0xba41b08b6a8d27)) (q (w 0x3322174ccc716ae 0xd86211842b09e6 0x14e22dac2830b69 0x2c62485c537097e) (w 0x104248ac1e517f6 0x3e4078833d07ae 0x6c1ea8410923f 0x247c5938b83002e))) (q (q (w 0x2c9c5c143d5816a 0x307a48fc0f115b6 0x1aa439e492d89fa 0x24f611582ac8d53) (w 0xdfa020c04107d9 0x238a1bfc7270efe 0x202c0c380b10926 0x8043f987890d56)) (q (w 0x20343e58be91096 0x4cc47a87070cfe 0x32a440788ef042a 0x6cc2a282330b5e) (w 0x294c47983290cbe 0xbf418b85790a7a 0x2c650382ff11ba 0x2c40d9c16111cd)))) (q (q (q (w 0x6ca058c5790cbe 0x12ba0d9c5790cbe 0xfd431c84a31776 0x281c1f4842d19b2) (w 0x7762bc853d03ba 0x1734100c6f311cd 0x197c2e385450892 0x2c409985790a7a)) (q (w 0x80610081328163 0x64c425886111c9 0xca415689ff0f06 0x6e410088f30e0e) (w 0x23d465880b1034a 0xc5c099886f0366 0x281c17f88dd05fa 0x2c437e88e68163))) (q (q (w 0xae40a440b18266 0x113422485c70576 0x238a0d9c80f0b9a 0x2c605888e5023e) (w 0x1ada098c131075d 0x13242d64201863a 0x1c9e2e6863e8d6f 0x11ba3bfcd211011)) (q (w 0x128c60e486185ba 0x14f416c8b79054e 0x2c201486f8af2 0x293c11c81c30846) (w 0x14f432f8c090b8e 0xbd450344038af2 0xab43b4869c92f3 0x251419480d30cfe))))) (q (q (q (q (w 0xc5c4a1865911f6 0x8e40e1802f187e 0x30242d785c7034a 0x264e4bc803b0af2) (w 0x24dc4cac6f30e41 0xbc61f85c50022 0xec60482390386 0x26761fd85790b8e)) (q (w 0x159432984ad05d5 0x1af469088091416 0x14f432f899d1326 0x171c11c80bd0af2) (w 0xb7425a45659812 0x15b40998a070d9e 0x1b3e29e85790ad2 0x1b3c4d88861140d))) (q (q (w 0x14f42b2856d0ad2 0x85439345658af2 0x4451b80c113fa 0xb7456883fb095a) (w 0x197c0998a0705ae 0x23ac01d85790a7a 0x23ac1f38a071842 0xb5e2b285790a7a)) (q (w 0x3060608b270e0d 0x24da256c3e70021 0x8642d686cf8de6 0x128c22486550c7e) (w 0x304256821d07d2 0xb640998a0705aa 0x159401d89790cbe 0x2f9c2b58b7705ae)))) (q (q (q (w 0x14f42bc856907f6 0x246436589fc8183 0x151431f886f042a 0xec2bc853d0cbe) (w 0x5ec5e644ad8266 0x2dcc4b184f510ae 0x9ac5df88db0486 0x90e458895d11fe)) (q (w 0x1c9c4d8821513f9 0x112412186f302c2 0x173c099846f095a 0x197c2b282d70182) (w 0x25e401d85790a7a 0x293441a40c18162 0x90e47e894f115e 0x29ec3c186371929))) (q (q (w 0x2b40c5824285af 0x129c0068ced122a 0xb5421584710caa 0x1f2c2fc8bd30346) (w 0x1c9c10a82190466 0x197c3798033101e 0xec2bc8a070a7a 0x68e22485af0266)) (q (w 0x22bc41a826b10ed 0x5c40c588fd129e 0x11c46768915015a 0x1f2c2fc8bd30846) (w 0x18fc092803d042a 0xcc0d1822d0a8a 0x14f432f89470de6 0xc5c4bc85790266)))))))) (q (q (q (q (q (q (q (w 0x18dc5f441258076 0x49437389468347 0x1dfc20141258266 0x109c22184a70836) (w 0x15e429e865f149e 0x70c017800d017a 0x171c01d8c090472 0x90e3798946845b)) (q (w 0xdd42a281a51a51 0x61453d88550b5e 0x30c29880df02e2 0x28ac60e84cf0992) (w 0x25341eb80d3094a 0xf841f283f1080e 0x22bc194826b126a 0x14f432f88fd129e))) (q (q (w 0xec18b8579017a 0x251c019867f045a 0x12f40f282dd05aa 0x8b4092856b0ad2) (w 0x14f40998a070486 0x2582061c9790af2 0x4467641258066 0x2c406080c283cb)) (q (w 0x30e33f880c8183 0x21bc19e86b7083d 0x16f43878545007a 0x23e42bc865f0432) (w 0x290c5df422d8a7a 0x18fc11185bb054a 0x98c01d8b4b045a 0x221c2f7853d0af2)))) (q (q (q (w 0x1d0c4a3865f0e86 0x285405880c10cbe 0x9bc098403b8162 0x30624785388163) (w 0x2b5c25a864f179d 0xac2098c3fb0a06 0x141c67741a38346 0x98e2628140845b)) (q (w 0x34c35389c90559 0x13ac2728010854b 0xfc6248846485ab 0x2fa426985af145d) (w 0x1c6c3c187f314d6 0xca433f849113fe 0x101e0bd8d548807 0x2f4a20fc6610fa1))) (q (q (w 0x114213c4190c26 0xb24568851d04a2 0x34d2224c53d0076 0x75c21344658cba) (w 0x2ffc08f889b19b2 0x16141fa84bd06be 0xec1648955128a 0x11c6218875a884f)) (q (w 0x1a0a252c32918f1 0x35a420c44a786ce 0x1aa2256c4170ade 0xdbc5d844bd9562) (w 0x133e1b889028993 0x79627284eb03c9 0x70415d875919d9 0x197c6048545006e))))) (q (q (q (q (w 0x284201bc5790a7a 0x1a1c01b81b3042a 0x14f432f803b0592 0x27f422440378af2) (w 0x14f401d82c9158a 0xc020d9c1330af2 0xb243a1867b0cc2 0xaee37e857f0076)) (q (w 0x5c00d85711299 0x47a28ec4e90022 0x171a2b2c03b0592 0x2c7c59845699572) (w 0x16b636e8a468ae3 0x251c2b2c0bf0ac9 0x17e63308c550de6 0x10965d9848b0849))) (q (q (w 0xec62c284490761 0x21540b8831b1559 0x9ac5228c9f116e 0x45c0b7444986e2) (w 0x2a74165885501c6 0x15ac0e2824f049a 0x264436184f50b9e 0x11243c08771134a)) (q (w 0x6cc68383d719d2 0x288c1fc83110a7a 0xdc42ef88350762 0x109c135866b0cfe) (w 0x22bc3a18161129e 0xec441894711fa 0x19e417d8c55017e 0x17e44a986610b0a)))) (q (q (q (w 0x6ce5948bbc82df 0xc5c2b2816f062d 0x11ec3898c7082df 0x2c7c20b43b1890e) (w 0x32e445e43d787f2 0x10c02684ac87f3 0xfe61fc88a68893 0x214a245c0170e89)) (q (w 0x13d42838a9f17ae 0x122a256c3710cd6 0x15962758ce909ca 0x302245c01b0915) (w 0xc8424540c18316 0xc860c580c11616 0x24d22fcc48f18a1 0x5c401b463f82de))) (q (q (w 0x9ac45b83ad0636 0xde01d842706e2 0x38c42985f9133d 0x9341658be307fe) (w 0x173c2b58ac5038a 0x26943a984ad0d86 0xdc3c087850ee2 0xdc42ef883303ca)) (q (w 0x109c343866b0cfe 0x19e449b81610262 0x24fc13589430cc2 0x2fc47d853d115a) (w 0x228a098c03b0592 0x2442eb85ff06d6 0x26944cb86c3199e 0x20cc01b87810f06)))))) (q (q (q (q (q (w 0x19ac33f83710bbe 0xb2400184270e0e 0x24fc135893b0076 0x250c32b88ad11f6) (w 0xdc3738936806f 0x19cc33c80bf0262 0x1f424c40378cc2 0x4c600588850286)) (q (w 0xc5c2bc816f006d 0x1b3c33940378c7e 0xdc18b816f0cc2 0xde18b88df0af2) (w 0x15fc11282bb126d 0xdc18b816f017e 0x15e429e8568806f 0xb3c5248b9a817f))) (q (q (w 0xdc4335863d0c6a 0x5be2eb8c428287 0x38435a84bf0915 0x79634486dd0cba) (w 0x89627384ef0915 0x19cc33b85870601 0xdc155803b0592 0xc7453b42bb8cba)) (q (w 0xffe0c4888c86d7 0xaee6ad86cf0575 0x279c20a81dd082d 0xfd429e8cd9191e) (w 0x1bd4121895d0602 0x31544938679137e 0x19742f782bb0b0a 0xdc155803b0592)))) (q (q (q (w 0x2f4c3a6848a83bb 0x75c20c861308ce 0x279c44d83fd19b2 0xec16483f5023e) (w 0x47e0998a070b0a 0x1bf42014243928e 0x161401d894f0d76 0xcc01b83290cb2)) (q (w 0x253a15dc1dd0486 0xaee15d84270c1e 0xd941b8889d084d 0x240c21343fd8076) (w 0x215440a83fd024e 0x27fc3c18c870d56 0xca415d80d30d76 0x161401d803711fa))) (q (q (w 0x47c0ee82430066 0x24da08fc24313de 0x133a093c11f13de 0x47c49b42438652) (w 0x1e0c3f982268577 0x13544ff871b0752 0xb2400186bb09b6 0x19fc33583290cb2)) (q (w 0x244409043a986e2 0x1fc43e5856b02e2 0x69410181fb040a 0x87405f840115ee) (w 0x77401b829519da 0x14f45f883c7023e 0x109c01d8371140e 0x7ee32f857902c2))))) (q (q (q (q (w 0x1a740e28c770fe5 0x151401885af19f6 0x7ec0dc85c7017e 0x77401d82950652) (w 0x4cc29e80370cb2 0x15e40b084270cfe 0x47c47d40bf8cbe 0xaec5038301017e)) (q (w 0xec1648125024e 0xde0ee80370556 0xde01b811f1269 0x1b6201dc36f1475) (w 0x141437386d70ac6 0x1cec622846e817f 0x47e2828bc90eea 0x19046c38cab02b1))) (q (q (w 0x108c2338aec824f 0x4ce43c8c730da6 0x31620eec2fd062d 0x7ee303860d0866) (w 0x13ea101c67f14f5 0x27742a6420588ba 0x12c215dc3750326 0x12c217ec4a301de)) (q (w 0x289c44943c79a8e 0xff632d84df0666 0xdec3bd87ff0a99 0x1bcc677440198b6) (w 0x10561b88a3a8807 0x29da213c17d1001 0xfca24cc29506e2 0x2d8a1f9c48b0e26)))) (q (q (q (w 0x58445f44ad8396 0xd9c1b644bf9162 0x211c0bd88a686cf 0x133e119874a86db) (w 0x22f4273c6f31161 0x158e13d8bdc89df 0x19ca1a3c347062d 0xbec18b456992b6)) (q (w 0x15e64bf88ac85f7 0x13fe01b84ff10f1 0x1904588850518e5 0x1ba41af457f8c8a) (w 0x15e62bc88b08b0b 0x22ea2c3c5bd1721 0x74406345c78af2 0x2f7403640c7839e))) (q (q (w 0x173c54345ef815e 0x209c1fc88ce8bf3 0x5dc2ffc697114e 0x5de32b88a7104e) (w 0x3594389805f15cd 0xfdc45c8ad90f76 0x22b445888af0426 0x22ec01b86611166)) (q (w 0x5ec20a8317181a 0x5dc1bd866b01d2 0x22b20bbc5c7114e 0x140c5f6441586be) (w 0x184e246816a8c1f 0x18fe2f38c8b0da9 0x1c5a341c5191731 0x17fc45246878cb2))))))) (q (q (q (q (q (q (w 0x195c07a80f7181a 0x17fe54c831681eb 0x74e215850f03a5 0xc5a151c2a3062d) (w 0x19045aa46a98f42 0x2e405b8b328d6f 0x122c1d88bd0816f 0x2ccc46d8565043a)) (q (w 0x2e605e89ab13b6 0xc5a1a8c351062d 0x6bc18b41bb8376 0xafe15f8316835f) (w 0xc5a161c2c3062d 0x263c18b42c7858e 0xb0616083168763 0xc5a178c2f1062d))) (q (q (w 0xb1418b4345868a 0x6d60da8316858b 0xc5a333c667062d 0x36418b40db81b6) (w 0x1986330831681b3 0xc5a332c665062d 0xbbc18b42f985f2 0xa7e14f831685df)) (q (w 0xc5a150c2a1062d 0xd0418b433f867e 0x6de0db83168683 0xc5a0dec1bd062d) (w 0xaac18441c18382 0xc1615583048613 0xc0a180c2ab0601 0xaac0e143038556)))) (q (q (q (w 0xd6e155835a8387 0xc5a15cc2b9062d 0xaa418b435586aa 0x1b3e53083168553) (w 0xc5a36aca8f062d 0xd4c18b46f5962e 0x1c4e54a831686a7 0xc5a38bca51062d)) (q (w 0x2cec18b472795de 0x1d1659783168e87 0xc5a3a5cab3062d 0xa7418b47599646) (w 0x1d6e52a8316853b 0xc5a3bfcb57062d 0x219418b47a196c2 0x1f465d083168f97))) (q (q (w 0xc5a3f8c86d062d 0xf4418b4801982e 0x37e15580de87a3 0x30023cdc79b062d) (w 0x23b418b48098556 0xe861d08316901b 0xc5a430c2ab1501 0xaac65e441d883a)) (q (w 0x21b665f831690cb 0xc5a437c9f5062d 0x200c18b488393e2 0x223668383169007) (w 0xd621aec2ab06b9 0xaac68443598556 0xaae1558cae9127 0xc5a308c611062d))))) (q (q (q (q (w 0x66c18b41e183c2 0x67e0cf83168337 0xc5a188c311062d 0x222c18b42bd857a) (w 0x1bfe37f83169117 0xc5a420c841062d 0x107c18b482f905e 0x15de2bb8316883f)) (q (w 0xc5a44eca5d062d 0xa544d640f581ea 0x264422f84fa862f 0x114a22fc67f0d86) (w 0xab246fc08107c2 0x3b43f548ed834e 0x358c2d348f981e6 0x24d22d3c29505a2))) (q (q (w 0x25fc4a3490386be 0xddc2d34911926a 0x169e0d481a714b6 0x24560e7826113c5) (w 0xe0c4e9835d0e2d 0x2b241f984130a82 0x47c39085051a26 0x2f24235847b0846)) (q (w 0x2f4370857f13be 0x47e1c0877504aa 0x9560c880631871 0xd7649186870f05) (w 0x872211c47b1385 0xb8c0da80bb009a 0x21bc14f82ef101a 0x2cb42fb404d817a)))) (q (q (q (w 0x9bc16b86aa88d7 0xb1216bc32902fe 0x233219fc2a1067e 0x27845f145418eb6) (w 0x17de0c6883e8aff 0x306c2118b0d10f1 0x14e2466c5050a6e 0xe466d8b0b19ee)) (q (w 0x249e31689769233 0x16240d88b1b0db5 0x192c25a8c2b0bd6 0x6c61fa84af0c9e) (w 0x18ae2d9862b181d 0x1a7a4a6c1cb1449 0x68a4adc32d0cae 0x68e32c89ff132e))) (q (q (w 0x25de4c4840710bd 0x3ec593887b0965 0x13422c0c13f0b02 0x19fc57040bb8176) (w 0x235646a890690f7 0xbc6798b270021 0x13a45c1497990e6 0x1c0c43e497f89c6)) (q (w 0x61451c498f8922 0x1a3c28786d29327 0x194c15185808da7 0x267631c89e68b03) (w 0x267e32b833315fd 0x5221a7c505069d 0x125c2f7426384c6 0x2c1c64b8538934f)))))) (q (q (q (q (q (w 0x16ec2c68542935b 0x19744dd49b187c2 0x23443e08926936f 0x297c2e889bb8eee) (w 0xdc446849c386e2 0x2ffc49a49c78396 0x72c4dd87089393 0x274e48889509397)) (q (w 0x105a221c4430b99 0x1424eec3f71592 0x17a438b404f809e 0xca41ae40518d5a) (w 0x18363e3860c8bd3 0xb12356c6eb1865 0x6f416247c78376 0xaec37388be93bf))) (q (q (w 0x1f1424983f90a5e 0x15e445380371166 0x108c29749eb917a 0x201c36888ae93df) (w 0x1e2415d86ab108e 0x241445888ad0ffe 0x27d65ff88ac93e3 0x132c656845501a1)) (q (w 0x73c04088ad0f8a 0x35e440c862f100e 0x112c4fa82f1114a 0x22d40a48145021a) (w 0x1ffc3c486bd1152 0x19fc3fc89970122 0xc6c1fc8329063e 0x22ec34b88b113e2)))) (q (q (q (w 0x34632b8905114e 0x17c3e2850107e5 0x5dc4038847084a 0x5de2fe88671032) (w 0x16440bb841f1149 0x3642fe83111162 0x1e2406888ad02ef 0x27c41fc83290ffe)) (q (w 0x241445388bb0d2e 0x211c6b28a4481a3 0x22ba212c1850316 0x2042658cad0a06) (w 0x229440c88070f8a 0x5240a289f505e2 0x10940688d6f02ee 0x22c418d83f90652))) (q (q (w 0x153c45388bb13e2 0x1ffc3c486970bfa 0x1052068c5c7120a 0x34445e88bb0de6) (w 0x55c45840d19162 0x34445c88bb02ef 0x31cc0648cac81a3 0x55c465852f0e76)) (q (w 0x137c4ad44158a0a 0x153c20a88ba8897 0x105437388ba882b 0x22bc06888bf1162) (w 0x1f406d814881a3 0x115601b88ba882b 0x1e8c5dc83e1123d 0x108c0d985710822))))) (q (q (q (q (w 0x14f44338b0d0246 0x22ca265c3f50af6 0x1012068c0d108aa 0xb7a317cad90d72) (w 0x192c257852f0192 0x139e273835e8193 0x15141f282ab0571 0xbc15548a98a86)) (q (w 0x1524243841b0572 0x22a6454800707c2 0x1ccc0858425019d 0x1fcc0b880530f12) (w 0x1a742438c110836 0x22e42d780070a7e 0x22f433f86570636 0x134421140cf81c6))) (q (q (w 0xd6c017830f0836 0x151c15c82ab046a 0x32b405d83da846b 0x33c11a83e107ca) (w 0x193c09f84b11846 0x139c38388a90c92 0x197c35e80d109ea 0x229c5ff859102ee)) (q (w 0x22ec456835f0af2 0x27ac6b287ba8177 0x35e4423817b019f 0x1af41ed88eb01de) (w 0x12c445c8579114e 0x8d634b864f1846 0xca444982bb108d 0xc3e2bc88a717fe)))) (q (q (q (w 0x1b4407a8311084d 0x1aa40e080fb058a 0x1c1c11a800d061e 0x12c461184ef0d2e) (w 0x34427a86510c9e 0x197c35e84551166 0x5dc45c8579114e 0x2ec45d88ad06be)) (q (w 0x211c1b680ce8177 0x107c2168d7901de 0x1a5c1878707111a 0x13d42588c2309de) (w 0x1af422a88b301a2 0x22e42bc88a70b22 0x22ec456835f02ee 0xfcc45840cf8176))) (q (q (w 0x13d44ee8ac907c2 0x34ec14787da81eb 0x8d61f285910cbe 0x15245c1802f113d) (w 0xf641f2870f046a 0x33c25184a101ea 0x197c0bb85910176 0x13d443388ad1176)) (q (w 0x164425f40bb81a2 0x22b405d88bb0cbe 0x10ac31740bb915e 0x70416240cf806e) (w 0x18d43d7849a81a3 0x84c45d40f58ba2 0xf620bbc8b1115a 0x6cc20c84a300be))))))))) (q (q (q (q (q (q (q (q (w 0x13942b28115027e 0x2064535880707f2 0x1ffc3fc8789132e 0x147c294852b1736) (w 0xbc4453835f114a 0x174445d85790b22 0x195c33f81771172 0x2ec26988670d2e)) (q (w 0x22c445784cb1166 0x22ea0bbc667115a 0x22c40bb88bd1a66 0x1b8c45d4177915a) (w 0x22c44568177117e 0x139465641778cce 0x84e45880bb09d6 0x22b40bb8bff1175))) (q (q (w 0x2ffc05a830082ef 0x84c2e388bb0b22 0x22bc45888ad10ce 0x2ecc3d1421382ee) (w 0x2f1c5f08d650746 0x147c0be8877061e 0x22e425f8301117a 0x2ffc699835f114e)) (q (w 0x15e432f81570b22 0x5dc10988271176 0x22bc26588b30176 0x1ec205dc8ad1162) (w 0x16b20bbcb830bca 0x232c32e8bc509e2 0x267a109c0370dba 0x18f431a898d0ed2)))) (q (q (q (w 0x8d63f487ad0956 0x141437080d713dd 0xc3e271851c851f 0x122a1adc4e91405) (w 0x1dd408f84e90bd6 0x228413c436d851e 0xe45808b4684f3 0x441e143a38e42)) (q (w 0x5ac00d842f002e 0x124413c850516d2 0x26220b5c6fb0e42 0x5ac1b683a3077a) (w 0x5ae37d82c90e42 0x1b8c4a8427992aa 0x5ae0b582790bc2 0xe2c3258521095d))) (q (q (w 0x1c8403b42798d66 0x3404740778df6 0x23e251813e801b 0x26ac43e800d003a) (w 0xb242e2807708f6 0x760b586bd0df6 0x1aec1bd89c116b5 0xdb614a866b136a)) (q (w 0xc6c1a483b9139e 0x140c01c8d8704f2 0x5ac37d83a507de 0x2ff41b64279803a) (w 0xe2c18d83490772 0x9e403b84e91602 0x1af437d83a5003a 0x1bec1af401d82d6))))) (q (q (q (q (w 0x157a00ec01d12a2 0x169c4f4407782b6 0x1d3c4ff877102b7 0x24ec40981f70ea2) (w 0x2b8c1c181cb128a 0x127405e8d6f0176 0xb24001815705fe 0x19b42a7801d0df6)) (q (w 0x9e600e894082d7 0x273c4a0416b82d6 0x5ae00e89d302d6 0x250400e80371271) (w 0x329a0b5c01d02d6 0x20921a4c825006e 0x55c13c436d89fa 0x1bec5b889ce8707))) (q (q (w 0xe2e00e894109d2 0xe2c24580cf1281 0xe2e1c1816b003a 0x2c00684050699) (w 0x14e421f8af10556 0x122c27481970b8a 0x9e401b8995193a 0x5ac00e86fb0592)) (q (w 0x122a0cbc38b0706 0x250437d899507fe 0xe0c0b5801d032e 0x18444a0416b93a6) (w 0x23200ec01d02d6 0x202435a416b99ce 0xbaa0cbc6891552 0x77e07c81df072a)))) (q (q (q (w 0x284c4d289271535 0x45425a42798ba2 0xd3643680ba8557 0x12c21c1c6811431) (w 0x360428282db1332 0x2f0a1c5c6e7006e 0x36041c582db08de 0xfd42b342db806e)) (q (w 0xe8e13c874e8717 0x240a1dcc1b70175 0x24ba1dec9470de6 0x35411a41b7836e) (w 0x8d61de895081ab 0x2ea108c2110175 0x19fc4cf4195832a 0xf0e2c980ba877b))) (q (q (w 0x2efa106c20d0175 0x33d21edc5170a22 0x5a60b681690126 0x1b521f7c0371291) (w 0xa7c64c82e303aa 0x269422f43f385de 0x1fc5ef826287f3 0x31d210cc21906a2)) (q (w 0xe640b6880d012e 0x109c4118aab0a1a 0x1af40b8829f0592 0x217a131c17d02f6) (w 0x7a41cb83ff8bfe 0x217a202c29f1482 0x290420282e705e2 0x10160bd829f04c6)))))) (q (q (q (q (q (w 0xfa4154859f0a8d 0x17c18a8233050a 0x120c04a8089015a 0x13ac26280170282) (w 0xd44005801309ca 0x1b9c42f400b80fe 0x34ac09484c110f2 0xd4403f800b028e)) (q (w 0x29044228a0b0722 0x10141ff8013053e 0x5c414f8a410242 0x2142005c26302f6) (w 0x21bc0ec82c701b2 0x27140d082e70e86 0x98c00582ef101a 0x257a005c17b053e))) (q (q (w 0x2c42b83990bfe 0x1b543e3400b82f6 0x3dc4a34013883a 0x19043cd408990ae) (w 0x107437581af0696 0xb8c0da81d5043a 0xa7c17783f31932 0x1edc00840958732)) (q (w 0x143437586ad1326 0x4a62148010815b 0x190409485f10025 0x3c286834b187a) (w 0x36c068401381b6 0x1c409b850a81a3 0x1b5404e82591522 0x3c32086cb01a2)))) (q (q (q (w 0x6ec33387a080e3 0x1c41cd841d0daa 0x4c1d280db001e 0x5c428680ad0d8e) (w 0x10fc037803e8027 0x20c06d8005091e 0xfc031881480df 0x52415c806f07c6)) (q (w 0x4c00882d50106 0x25414f82f105ba 0x1fac05686c701b6 0x143407b80f301da) (w 0x5fc0bd800b0112 0x1fac400839902e2 0xa7c07b80f301da 0x74c4cd40138016))) (q (q (w 0x1f406d85050f8a 0xbc320854a80df 0x35840548b850166 0x282c282809b0be2) (w 0xa2c5ee4071908a 0x50436d804d0142 0x173403886d50d22 0x139416a8b450d5a)) (q (w 0x1d2437f8a0b00de 0x214406d807d0432 0x215428280f101f2 0x2240098121108a) (w 0xe940b8817b0016 0x208c07b88348027 0x5ec0be800b0026 0x4e0be823a8017))))) (q (q (q (q (w 0x3dc026c17b10ad 0x2e460800a80df 0x3312038c6610741 0x57c0a040838fe2) (w 0x359a044c07d0dea 0x20c1d84095808a 0xaa418a8b408137 0x36436a807f0fbe)) (q (w 0x1d14662838f01b6 0x257c2ff807105ce 0x2c0b8829f110e 0x2760bf8817009a) (w 0x1b540178c0b05c5 0xb04161807d198a 0x333433080db0e26 0x205c04e888712be))) (q (q (w 0x5c414f804d02fe 0x124c2b28130813b 0x2f744708483091e 0x28604b80db00fa) (w 0x2bec10e89e5134d 0x3cc0ea82470142 0xe54171809701da 0x36c04440a1853e)) (q (w 0x3cc07b86d50faa 0x1b40b2408981da 0xaa409e88971826 0x279437e80370cc2) (w 0x2f444c8695092e 0x284044800f033a 0x2112036c29f01e6 0x5ec42f408982f6)))) (q (q (q (w 0x214407c88548143 0x5ec33086a91106 0x5c404e806d0142 0x2bc02185ee815b) (w 0x1a9442e849713ca 0x94c12481b70176 0x218c0b88365049a 0x2ce01b88590016)) (q (w 0x2f642880f110a9 0x3f424980cf1689 0x91c12780bd17ba 0xcc05987cb05c6) (w 0x2b418d86d506aa 0x284044829f02f6 0x1b60b8809d00da 0x3cc07688010fc9))) (q (q (w 0xa7c036817f0242 0x17fc0d0808280db 0x1b40bf8121103a 0x124c66288528107) (w 0x2cf405380af00fe 0x874022804903b2 0x36406d8171074a 0x1d1419a86d50552)) (q (w 0x17fc03881a105ce 0x1b404e800b053e 0x26a024c17b0106 0x5ec024885f1132) (w 0x5f441f404980da 0x1b45a1807080db 0x12400980f30016 0xb9c3a281e880e3))))))) (q (q (q (q (q (q (w 0x20d407b8a15053e 0x1c4036803702fa 0x1b2024c0490026 0x14c2038c04905e2) (w 0x141c499881d19ba 0x13b40bf82f102e2 0xbc44a8804900e2 0xd4420a40838092)) (q (w 0x24aa044c1690f6a 0x2f2c36a8415012a 0x336c0448cdf0102 0x125c14f82eb0d16) (w 0x58c66d81468113 0x1fc1428767090a 0x125c1ca8cc50daa 0x105457d808880ff))) (q (q (w 0x20466f408980fe 0x1b5409a809711c2 0x4642b14095892e 0x337c345809915f6) (w 0x26624b84eb19b6 0x22408b80d90289 0x207403f80950132 0x124178807102fe)) (q (w 0x124178889902e2 0x3514060848a80ff 0x1c40b88c490aca 0x20c03f800b0e0a) (w 0x207402482f1074a 0x2e0bf804905e2 0x2e0c1ed8473177d 0x1c649988871a4a)))) (q (q (q (w 0x124178800b12bd 0x2e02482f10142 0x126248858d11ed 0x122a03fc6f706b5) (w 0x24aa041c50f0a2a 0x3222044c21d02ae 0x2243ef40958dd6 0x2662cd80ba8113)) (q (w 0x22204dc4910845 0x1414284409d8032 0x2b637384fe814f 0x23e2057c51718ad) (w 0x141c1ed40b381ee 0x3060bf8816817b 0x472068c0371b01 0x6448f40ed8442))) (q (q (w 0x3ce333889c8033 0x16b207ec5150361 0x195c1c141178cba 0x47601b8c728233) (w 0x156a094c29f1115 0x1bac34941318aea 0x4de32d8316826b 0xada09ec5a10b51)) (q (w 0x1b84401414182f6 0x51e3358524828b 0x5ba0a4c5a10e15 0xca40d1415f8bb2) (w 0x5962d0862a82c7 0x230a0b4c5130d8d 0x1abc028416f8cd2 0x35619980d480a3))))) (q (q (q (q (w 0x2ea0cec6590e5d 0x9f405d41a18b32 0x6be13f80ba8347 0x2ea0d8c2710175) (w 0x167405d41b5850e 0x6ee2c780ba836f 0x2ea10cc57d0175 0x160c05d42218b2a)) (q (w 0x9262c480ba8477 0x2ea129c2f70175 0xbcc05d425985fe 0x9c617c80ba84c7) (w 0x2ea13ac2750175 0x19c05d427384e6 0x18603080ba80cf 0x2ea13ec2ef0175))) (q (q (w 0x75c05d41d583aa 0x76e0ed80ba83af 0x2ea0dcc1b90175 0x7f405d406580ca) (w 0x7660ec80ba83fb 0x2ea0eec1dd0175 0x81c05d42098412 0x83e10780ba840f)) (q (w 0x79a05dc20b0175 0x7b40f441e783da 0x70e0f681c283d3 0xc1a105c1ed0511) (w 0x7b4034427f83da 0xa160f6830880d3 0xc02143c1ed0609 0x19a443d41ed83da)))) (q (q (q (w 0xa2e2d087a48513 0x70a154c09b0821 0x1c3c2a482b78472 0xadc2a142b98cbe) (w 0x6d410742b78a92 0xb060ed856c841f 0x83a15cc58b0571 0x185c221420f84c6)) (q (w 0x12d41fa89408587 0xe6c20e42d5806e 0xb1e06d82c7105e 0x151c1f08b130961) (w 0xbbe2a383e516be 0x2592179c1bb0c35 0x88a17bc975006e 0xf7a13ac1af04ea))) (q (q (w 0x1fcc3c88c9b0b62 0x222453b871b1942 0x19641948295094a 0xbfe5168d1485f3) (w 0xc060dc83e519a9 0xb3a182c50306d9 0x1d72183c3710cd6 0x1882184cc270f16)) (q (w 0x16ec0da87030376 0x24c0f44315891a 0x114401a854a8127 0xc5e0dc8208806b) (w 0x18dc0a6814f0d89 0x2220a6c2b1025a 0x18e42338571177a 0xfd44f3857b0a7a)))))) (q (q (q (q (q (w 0xcd61b78804829f 0x2eda1a5c86b12b9 0xd940b48bbf1706 0x2aec3b88bb31342) (w 0x275c07780670eca 0x41c02680c118f2 0xca4071888702e2 0x258412c88ff03ba)) (q (w 0x239c33681b7137e 0xdc4ab8bff04a6 0x74402e416992be 0x1e0c168810b0d56) (w 0x27fc38f87710e62 0x319c17f87650eda 0x3bc55d801f01a6 0x2ec41b7885713ae))) (q (q (w 0x221c372895d02d2 0xca432c80e312b2 0x26fc4b0825911fe 0xdc4ab866d036e) (w 0x77412988e7052a 0x2db202ec95f17fe 0x357c4d0885706ca 0x190463387650ee2)) (q (w 0x239c336805d0ce6 0x96412981dd11fe 0x6dc4df896117fe 0x38c4af803712ae) (w 0xb240f68bfe80bb 0x15d40e589d882d3 0x2574135803712ae 0xe940b48661188e)))) (q (q (q (w 0xbfe02e895f01c6 0x151c29d8ceb1709 0x16441f281c1111a 0x275c28c80ef1576) (w 0xbfc1b2836f10ae 0x311c4ae857504d6 0x221c1d281690cc2 0xdc4ab81cb0cda)) (q (w 0x23fa17fc05d12be 0x257c17f835b8b0a 0x2c545888b5885ff 0x17f432286470f1a) (w 0x23246bf86e905ea 0x34c0ce436d806e 0x1e0c1f289ff132e 0xbc433883291246))) (q (q (w 0x1b944b0895d17fe 0x23fc037835f0dba 0x3c407c808906da 0x257c02e82ff11ce) (w 0x1340748bc080bb 0xd7c4af406f90ae 0x154c2ab87e285ff 0xd9428c81f70aaa)) (q (w 0x181c08486a1009a 0x1d443de87cf1246 0x9ac2ba81630f06 0xf942a1436d8652) (w 0x12c45f0864f0112 0x32321c1c9d70a32 0x18ec14b84d518b2 0xab415881a90c62))))) (q (q (q (q (w 0x1e043c18a1313fe 0xe0c026892306ba 0xdb42d785b10b66 0x258432c832901a6) (w 0xbfc36e866f0ce2 0x255c4ac89170aea 0x16140f688ff006e 0xd2c4af805d17fe)) (q (w 0xd545d142ff92be 0x27b43be434b8cc2 0x5c41b2851906db 0x2f8c49188b710ae) (w 0x1d3c3aa87710f0e 0x257401b89570396 0x1d1c1b38bc08707 0x8c0d681050212))) (q (q (w 0x15d40e584ad03ee 0x66c5c1402384d6 0x12c425a80890c9e 0x215c4eb85190eb6) (w 0x8c3a7877117c6 0x16bc1a589610b66 0x23fc46d8959110e 0x1984623895d0b0a)) (q (w 0xbfc17888e70396 0xdc4ab805d17fe 0xe1423841ad92be 0x14643b084b51706) (w 0x181c22d88570baa 0x1f5c18f832b17c6 0x1d5c1c189970ee2 0x221c48b87510e9e)))) (q (q (q (w 0x15d40e588db12b2 0x2574135803712ae 0x14640c0836c863f 0x2f041b2836f10ae) (w 0x16c0828109102e 0x239c0e5831f03ee 0xdc4ab857505e2 0x1984623895d04d6)) (q (w 0x2ffc2c288ff05fe 0x4260d6895f00ba 0x26dc07088d90449 0x42409283550dba) (w 0x221c17f8661188e 0x38602e88db12be 0x2e0c5df85150969 0x222084c8db110e))) (q (q (w 0x128c0c0c06500c2 0x1aaa0d6c4b313f6 0x2ecc4ff88170f06 0xca4251808918ce) (w 0x134074803a844b 0x12c401dc51910ae 0x19b44df8961044a 0x4244af803712ae)) (q (w 0x1d943b88d5e844b 0x1b9401d856885ff 0x6b41fb822512ba 0x239c4b0866d0212) (w 0x6dc12981dd137e 0x2ffc2c288ff01c2 0x257c01b895700ba 0x1b6a01dc947126e)))))))) (q (q (q (q (q (q (w 0x2eac2e7863b059a 0x19b43b88a13186a 0x96c05d405d8396 0x3a45cf8be281c3) (w 0x265c0ce41098396 0x8965578960835b 0x19e2166c2fb17e9 0x2f8a18fc1b703ba)) (q (w 0x215c0f2836f1a62 0x221c10985190a2a 0x8a0f2c83702fa 0x248c44487850ea6) (w 0x258432b84df065a 0x239c13581cb03ca 0x5f45ff82f103ba 0xb3462388ff12ba))) (q (q (w 0xec41b89590cc2 0xdc4ab8937128e 0x21dc112402392be 0x7964ae883704d6) (w 0x1c6417c8027025d 0x137c1938d1f0eda 0x19e412988e68427 0x258426f80d50426)) (q (w 0x25740f281b7137e 0x24dc41b8959188e 0x20dc0be865f0cb6 0x24dc011835b19ae) (w 0x30d2011c03b12be 0x245c5098a1f040a 0xee2ba85d112b2 0x169c302845912f5)))) (q (q (q (w 0x1aec54b8cff0d32 0x1f9c3b287cd1562 0x245c26d84d50076 0xa540e5866912b2) (w 0xddc33f891d0802 0xee2ba85d11396 0x15143bb853b1225 0x2a5c2d781a50b4e)) (q (w 0x19a43f387650d36 0xa540e5867f0cb6 0x3ac22e83ec83cb 0x287c1688c3501d7) (w 0x1e3c0f287711426 0xddc01d82af0eba 0x72c14a89cb123a 0xbd44d988e70cfe))) (q (q (w 0x16445ff835f0cbe 0x24dc4ac89170aea 0x19a447f88c90ba2 0x258c4af803712ae) (w 0x9645ff403b8046 0x23fc49b803b03cb 0xbec5ff403b92be 0x23fc4af89370076)) (q (w 0x12d407787de8077 0x1634244420593aa 0x2e0c23e421387c2 0x1f82112c887177e) (w 0xabe4d28c0316fa 0x7da166c32d119d 0xcb44a642d18e9e 0x8c4b188371a32))))) (q (q (q (q (w 0xbc45ff42f98076 0xcae1358bc085f7 0x1d6c24a883113e5 0x2dd21a5c04d0182) (w 0x9a434d88170b5e 0x129c5e08cff04b6 0x177427a84af0696 0x2d3462685cf0bb6)) (q (w 0x265c3c087ff044e 0x12843b987710ef6 0x72c11282cb0cae 0x164438381dd0426) (w 0x258433f835f17fe 0xe944ac8887122e 0xdc401b89570cd2 0x258c49b82fb11ce))) (q (q (w 0x89e4a3803b0046 0x72c0f987770595 0x19845ff859103ba 0x89c5cb895d06e2) (w 0xbec473803712ae 0xec0118963126e 0x89e0db867883e7 0x892165c661063d)) (q (w 0x15d410d42258426 0x1644112895d04d6 0x40c074885716e6 0x258c0f980e3020a) (w 0xdc4ab803b0046 0x251c16582fb11ce 0x137c17c41f3926e 0xbe641b803712ae)))) (q (q (q (w 0x9ac2ba81050435 0x25845cb895d0656 0xb2c0f98d1905f2 0x255c17d88e706e2) (w 0xec0118963006e 0x2eba0f9c95f126e 0x8c4b1821b86e2 0xc7e0f982950076)) (q (w 0x7141a5c1a50175 0x1dec38d8a5f152e 0x1b240db87ff04b6 0xa541b88c831806) (w 0x6dc1a543558ba2 0x1c2454b825b038a 0x1dec38d8c9f14be 0xd2e14a83710f12))) (q (q (w 0x81425884a313e5 0x2e0442b80e3003e 0x245c6af815301ce 0xdc43358959110e) (w 0xa5401d802312c6 0x54e01b895703e6 0x11740d5800107d9 0x7b405d81c51402)) (q (w 0x174416483a50cf2 0x614a8a97034a 0x96c000826b036d 0x1dc44ff8781193e) (w 0x2a6c31981530ee6 0x13d41a587c30ffe 0x1c443ca874706aa 0x2e5c4ae8915196e)))))) (q (q (q (q (q (w 0xc9418e89610cba 0xdc44ac831f0652 0xa5401d802312c6 0x257c01b895703e6) (w 0x7ac12880708003 0x17d403841538592 0x6940a980bb04e6 0x189427a82b313aa)) (q (w 0x2e5c4ae8a9b1806 0x27fc3ff84a512c2 0x26840db87730ef6 0x1340608d1902d2) (w 0x255c0008103020e 0x19ac1d2895f006e 0xec011896306e2 0xd7a000c1f3052a))) (q (q (w 0xe9401181038e0e 0x215a0a9c03b020f 0x2f845b984f5080e 0x221c1f287df067a) (w 0x7cc01d802312c6 0x447384a11712 0x151c0d282a48357 0x106c24a8615102e)) (q (w 0x2ffc11282530356 0x34c0a9859706be 0x2584194865912be 0x447381f30076) (w 0x7ce5cb895e8357 0x1b0a102c253044d 0x2dcc37c4225941a 0xf841f288eb017a)))) (q (q (q (w 0x215c27a8966844f 0x1f84522816f06ca 0x1f343c48a13134a 0xfac23a808d0fae) (w 0x447384170836 0x19a42ba803b04d6 0x5be01189630ba2 0xdd452282af0f01)) (q (w 0xf9411388eb10ae 0x255c135857502de 0x221c01b8591040a 0x239c01d802312c6) (w 0x198c0f9895d0002 0x24dc4a3895f0356 0x126407f8bb08003 0x257207fc29506e2))) (q (q (w 0xca42e88961172e 0x196c1b28d170d92 0x258c17d82eb01a6 0x2b2427a80450046) (w 0x194c060803712ae 0x11c021895f0966 0x18402f881704d2 0x10e01d8001126e)) (q (w 0x72c64f88810f01 0x304134804311ce 0x18402f8957102e 0x258c4af8937006e) (w 0x2b2427a803b0046 0x9340f440438002 0xa9c0788bd905ca 0x257429d82b8808f))))) (q (q (q (q (w 0x1d3c5098cb50aba 0x19a4000805303ee 0x8c4b1803712ae 0x2584061885682df) (w 0x33cc63585af017a 0x258c2ba895d0a8e 0xdc4ab89370046 0x33920d5c03b12be)) (q (w 0x16bc0b186550f7a 0x186c4b086cd0cde 0x9ac4ae8b970c3e 0x9440e181ab02de) (w 0x7140ff81e9042a 0x255c33489370002 0x8c4b1895f006e 0x1f7c25180d30076))) (q (q (w 0x1d9a0b7c4f50086 0x215c0b88cc502ce 0x26a42038d17106e 0x221c5cb89610652) (w 0xdc4ab86690076 0x196c069802312c6 0x13d44af893705f6 0x1c468c416786ca)) (q (w 0x9ac2e886c9009a 0x59c4ae81530be6 0x11c0b782eb06ca 0x13d41f58409081a) (w 0x2b6c153840f08d2 0x1a425180f117c2 0x401189630fbe 0xec01b89570086)))) (w 0x11e4af893705f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835144),(1,1491011),(2,8302034746649542385821),(3,1135039063399170237),(4,1823994134176776196),(5,100609676443681),(6,100066162565253),(8,119860593524869),(9,86871888109601),(11,119860593524871),(12,8302003219252859297939),(13,119860593524883),(14,139103321989175),(17,2089184),(20,38388006967746290789048373),(21,139103321989303),(25,138555177050236),(26,9003029034199143260293),(27,2040039),(28,9445746393866841956512),(29,1835072),(32,179225630400521),(33,15034146951),(35,1008924526312980521),(36,1139543212849635529),(37,8486484176836352336015),(38,123155906043937),(39,896320791733747847),(40,5132046386948660105942762339450932),(46,8377266591294229977744454587965481),(48,110510113611816),(50,110510113595432),(51,110510650499112),(54,136349911359521),(55,554644893970047188255707103273),(59,7261652348468857451956025294110743),(61,262466260059102798556430442500),(63,1139543211977056444),(65,1148549861341847756),(67,130302598054029),(68,9798992004),(69,389300641935207681905832873525591345864708),(70,111225344864159681416273961),(71,1013428127551529107),(72,114852565098911132782436397),(73,69519654846967387146805289),(74,9408924968811891450064),(76,132506789158952),(77,123709689569481),(78,10939842692),(79,113260906021007),(80,136350045577249),(83,140202833862860),(85,62870636590030026458628232),(86,1148554810285105371),(87,118211392823431),(88,279807698323392388059113979921),(89,100615985488004),(90,70125999540869394259697826),(91,1148541614467227795),(92,5172608731484958301119222604021906),(93,8560081975006121230376),(94,122609976574111),(95,77078208528443739909718206),(96,123154966519841),(97,4686036004053637832735),(98,1139537164662710374),(99,262474420603587151727434194965),(100,5192918373956085552022920720212168),(101,314474552710676099483480530992),(103,1121520016971981000),(104,9408960997608574615735),(106,37783211921950815801483293),(107,140204712927451),(108,86321663205428),(109,86321663090740),(111,10470203445),(112,8560036937908456136744),(115,1396180759832092691),(117,1468225710090280983),(118,8080543201829485658269),(121,869295895099056180),(122,945894396807558010311237492819),(126,1148544913002586313),(127,314472437570102613450466697248),(129,76776087826070365852475584),(131,9298280541413258633281),(132,255035295166683587640348016648),(138,4564091872093458728512109260570781),(139,9408979025201693687970),(140,208915598630972),(142,77380661420850671200747726),(143,631425893449107672498221686966),(144,86871082803233),(145,1085494518890553545),(146,16913473660),(147,77380661398322226495414472),(148,7121267465752837111860),(152,108203214796074095909134377),(153,5192928284126414261219557172297884),(154,77077913344504263832076450),(155,1387141674270367773),(156,1391629878520086536),(158,4132561606655657492524),(159,1013428127752904905),(160,1441187618577842207),(161,4685968436315331944470),(162,9408979012003527122996),(163,13245334262553636167702),(164,33853944744784538091667500),(166,285874473309124637477335163233158465984683044296122388),(167,9372026980363044200594),(169,1135044011402985673),(170,62871706577752443885592712),(171,16712081633),(172,9039940546092196282568),(173,51513832133295851990685332166249095206),(175,314474553079813667132507963450),(176,1148554810553598177),(177,15385147566805177770004),(178,309519165997400627436425879556),(180,9187383877789265862697),(181,97020466483687788613476393),(186,7464233777429549245094465548714012),(187,5192928280800687553055973053112482),(188,10330316304961767612424),(192,110510717607976),(193,67103315957858958371430554),(201,1441221704109490207),(202,16711614504),(203,348491518001460447787023959742123198349365),(204,8301940153461960220805),(205,1062973770631782452),(206,940927525705171359821822599188),(207,1085495068713132084),(208,136905372803112),(209,106114751766568),(214,1032535088612289500164357791764),(215,132503030833192),(216,106114751782952),(217,8560302679977648242821),(218,132504104607784),(219,136904835670056),(220,11074052136),(221,16175145000),(222,11611185204),(224,11074052148),(225,774709854475821097),(233,1148544363515273416),(234,100617059360808),(235,127005338427432),(236,100616522227752),(237,127005875298344),(238,136901613223976),(239,7932924208295196221575),(240,869299743725207604),(241,77380661380308926490812592),(242,136902688120872),(243,819750800901324841),(244,1035923583015108649),(245,1035927981531652230),(246,864792845494951977),(250,732948758678933967724783665156),(253,500914421643819640010615308132436888911916),(254,91820295004200),(256,169329153237045),(257,38388006945207401125904416),(258,1121530461124223016),(259,6789194543930004275240),(260,8560118009300832780328),(261,7084346957107567919145),(262,8560118003803140194344),(263,72846340790326953545629736),(264,8560118009300698333224),(265,132504910110856),(267,1720444884026351671),(268,15638257704),(269,38385793119740276307804192),(270,131951194325124),(271,314474553079777614144354091056),(272,15638011944),(273,102266259734690),(274,314473646569911869106960072736),(275,72543482182161284868620447),(276,14020088508101261893661),(278,9445872500154502996125),(280,76473782561672966145056988),(282,2072790),(283,8781695141207789461705),(285,132506789404712),(286,292173496529775496914805170198),(289,38388006967725399397015572),(290,8892375602350102446216),(292,128108608430120),(297,136901614297128),(298,515043812170929262312792752261),(299,314474553190408538990575878175),(300,136902151184424),(302,2150098845719447346883892655210500),(305,106115288719400),(312,106115287646248),(314,1085469776657268776),(316,124826276857169123924754470),(317,1085469776657268881),(318,101717106917416),(319,1116998273120780329),(320,869296994543485073),(322,1116998273119723561),(323,1116994424627699753),(324,63473212974265539158703144723340951583),(325,4259615217133407037070513422980605916079407148),(326,76473118379792824597512356),(327,77078356133921527313391817),(328,1117003217700716560),(334,9150553440586318643230),(335,12282388532),(336,12550823988),(337,12013690932),(340,8560302679977648242884),(341,4564091872093458728491768161214614),(342,1387141674136010772),(346,314473646385435442613838397520),(347,73753035303663857673084969),(349,38388006967746290789089311),(350,6936804515419081547828),(351,9002857885867223318580),(352,8560329705973257527336),(353,1135037412252459180),(354,9002857882567748780084),(355,5172527011724079069540037430386740),(357,136902686965800),(358,38388006981236198278955037),(360,15200585517488947904520),(361,93696104915636158239940630),(362,127008492937366),(363,309520072839564478126647050257),(364,8560329705974398378119),(365,77078208559968937301237943),(367,8486484173537817460935),(372,5192920838652087482667328964100246),(374,106115288719412),(375,614089594669163519054601027743),(376,136901614297140),(377,8892402629995650220072),(379,876646),(380,9187487440794183721001),(381,136902688038964),(382,122060220391571),(383,11400619298046351941663),(384,623994323909203091398962749480),(385,1116998273120780341),(386,1117016417613045964),(387,11437553318590417354774),(388,419245489859174322372326456263760494624772),(390,11806767449630455439392),(391,9335065932723051700289),(392,1080950232232017972),(393,1080969473349263401),(394,1085491219013312552),(395,8560118009300832526376),(396,9224385467181551575197),(400,77380107905922524633079953),(405,279805581116707001826910928918),(407,11363433064927097757716),(410,287221736372633977464543240212),(411,307041168527758110209454997532),(412,869298643609600052),(413,1148550411634614491),(415,9002853371271070253108),(416,139100906020916),(418,106115557072948),(419,106115556941876),(420,119860593524838),(422,103366374359080),(423,9445881507353758130336),(424,103915459944500),(425,9445872477611964604468),(427,1139514621251829917),(428,7084410015748688412725),(430,2535581002713029497046704324870164),(431,17181909193),(432,77380550627777544346738844),(433,314474553079800153585719427120),(436,140204713058524),(437,287221736446438968159098896404),(447,262462633466165444101101944862),(448,1148557008301646014),(453,9408879932815282159817),(454,1148554259522396319),(457,1148522919883980959),(462,34894767854672817329213016283139944084915897188396),(463,140204444491977),(465,89767428088344877858275366),(468,38388006936215595839316021),(476,11073388584),(477,968374535534575763),(478,1711437685778194461),(479,7121298999747529670705),(480,122060220711091),(481,16712015912),(483,767589927672970159796859101237),(484,77380661380295180246335647),(485,8191322748762147184799),(486,2804215870119336812548),(487,4575283464424686731308),(488,828762947757178932),(489,9408807852129016660127),(490,4706076166052303528145285402607748),(491,8560329705973458960519),(492,950348591616016516),(495,178125984538628),(502,179225630400518),(503,16711860326),(504,633898146455049152787792527496),(508,68623971457936622744941690452080836638),(510,563017027187785757),(512,38388006967746290117943327),(513,9335174021314205966493),(515,314471832295536066892524675092),(519,8597218684474540343433),(528,15053020595190753755202),(532,1153045214564819104),(540,4575283460576396034092),(546,136902687555648),(547,1139535514053419196),(548,70126220915305778919956615),(549,1711436586065338397),(551,77077913371531360362569890),(562,139104932921569),(565,72544367756486159990448306),(566,2352920464969080453205648971374612),(575,62569327548896197049720968),(588,314471831225602389870454767636),(594,11363757335096324431892),(595,37783285587324972227100694),(603,633902377990552206066352316566),(606,4237311749177297981555786200275051154778791982),(609,9408979012007554154658),(611,9408979012007553679517),(612,292173496529775496914872295446),(614,2576153250165031468994611160416276),(615,1044942877569163397),(620,9445818460806795600017),(624,307041169708493860410606764060),(637,32040039506528530462162974),(653,77076954032733892203765910),(659,117658213589013),(662,1144046262788145329),(672,594279228867341117484577095732),(675,129757942939812),(678,14093884498193834369086),(688,11843381719552337100862),(690,1080987620459790493),(691,1148541614467727558),(699,132506654711860),(703,1445691218205130783),(704,557138004968402315688916795444),(707,9408924975409095254178),(721,7932955736791659724959),(722,4807493160991694919516737598136361),(725,14093884494345342033979),(730,77380144830927622167339181),(731,314472437607126708736328433696),(736,77380587593335930254500013),(742,1135039063399170220),(751,4686035980413466705949),(753,8892375605650314879142),(756,309519165370242854677112946708),(763,1117016415599337500),(764,8892375593002575192173),(765,1144045712428351662),(767,1121500773102043188),(768,1148554259388358860),(774,500916249433725888358710319855722331242540),(775,9187564039927376830671),(776,136904298733620),(777,1139543211977195725),(780,5192925804921273141655915116216513),(787,77380144830929270763659426),(788,1387154319325175837),(796,9372026984761090752713),(799,77380661420846272885686447),(801,1139538264241840329),(818,16980549684),(819,2007092),(833,77380661380299578292846751),(835,15385147558008749203476),(837,8301967182756440096913),(848,96718677764131257546350633),(850,314474553079777614144354091049),(851,1441187618913329169),(853,1441214007528095761),(854,1148550411231813822),(859,138004548583588),(860,123709756727431),(861,169328817659957),(864,2576175540341064627155384631164976),(868,38387453479834795660148768),(871,73751264222557657822822452),(872,8302025743298309906577),(873,1153061708313092311),(886,127556503502957),(902,1787965339640979460),(903,1121526065158439108),(904,1751958533056086060),(906,16712081601),(907,1139514621251829812),(908,3514653),(909,3547445),(910,124825944802264998271008838),(912,1153060607929049303),(913,9150490364358582894632),(914,3481873),(915,614092010897349643391298748468),(918,3449113),(920,3514649),(921,3547417),(922,77077323003645814291841183),(923,633901773896676362166604251298),(924,3416349),(925,1153061706769506511),(926,262470492037476332793191841836),(927,3547421),(928,3383583),(930,828762948495392820),(933,828760197904244788),(934,140202431144134),(937,3449129),(938,3481897),(939,3547433),(940,1022420481855488052),(941,968361341596360756),(942,1783483730447679532),(943,557133471090570215878402940969),(944,1819512527466643500),(945,1842030525603495980),(948,3121461),(951,2150190453584585897409895756611588),(952,3383607),(954,1148557009174143191),(957,3547447),(958,5172633491494854327299237135769750),(959,869299193969295412),(964,3547457),(967,3252551),(971,140204713058492),(974,8302034745000006516893),(975,14610298737421724516418),(980,3416405),(981,3449173),(982,3514709),(983,14094316844858177626215),(985,10920981455571303825425),(987,1153061707037786271),(988,76171329727821077353734340),(989,314474553079777614144353992736),(991,3449191),(992,3481959),(994,8302034753246343700625),(996,1035942826683719814),(1000,9408807852679107960884),(1001,3481969),(1004,115154243070420634778779670),(1006,9408960997608909955229),(1007,123155101302916),(1008,124826276857169123924820030),(1012,15790975927630359339028),(1016,828762948361232436),(1018,72846562326919316090921136),(1019,37783101318059662709923844),(1024,828760198508224564),(1028,864795044049289269),(1031,138554573168781),(1032,589388335463103144206827516689917627498502),(1036,11806488226453558583313),(1039,111225861386506744732450857),(1042,136354073264332),(1044,77380144830938617283477677),(1047,1130504672546816052),(1056,828762947891413044),(1060,1035927981531652233),(1072,10469416981),(1074,131948911960085),(1076,1148550411231920335),(1080,1153060609002537147),(1081,1085491218744410245),(1082,876598),(1083,4611978781543446609949),(1086,9445746393866908999839),(1087,9445818456959444811983),(1089,9002857885865813893172),(1090,72543150154257864512987270),(1092,37783212016539602115731488),(1094,1044959371853865012),(1095,1261090910939283464),(1096,7932969247040450379935),(1098,9003056067342115307653),(1101,127008023060646),(1105,517249969382001810154369715882618668826668),(1109,136350045495319),(1115,11806425149670295044137),(1120,15503646772),(1122,10920981455571303841809),(1123,1121520015763841207),(1126,9445881507353758081184),(1128,314473646274736963220564008998),(1129,9445746390018416697501),(1130,16107044928),(1131,4686035996356385349663),(1133,140202431144086),(1135,71334740861516989435453585),(1141,1080982120351064196),(1142,11363464594522804396052),(1147,9335137999664684212432),(1153,17181909206),(1154,14093884498193834369118),(1157,1153045214363517088),(1160,16711860417),(1162,314470925933212746498435309600),(1164,77380403053824954267336861),(1166,4686022490505305563183),(1168,229256563433501),(1169,11806425149670160670752),(1171,13208422760010325221414),(1174,77380144799410672321093833),(1177,1139531116677685405),(1182,11363685274753373151252),(1189,2194621922925911223719463556997246591612496477750804234244),(1190,2576175535806817837663254319800352),(1203,59487456038678643604649163526769541223),(1209,59486685227873450670415155984895361087),(1211,5152346105343859779076007936827412),(1212,72846082635001760146702469),(1213,93998668456996079970009126),(1215,76472860120872193237770402),(1222,1387144422915194909),(1223,8892344071655152689311),(1224,14093884498194169839678),(1226,1139547610023682263),(1227,3416445),(1230,9372026980363044241609),(1233,1148557009912430812),(1234,3383679),(1237,1013428127551529110),(1238,633901773822875877823273894048),(1239,1148557008301383839),(1240,1099010815397830857),(1243,1148557009912299708),(1244,3121473),(1245,770037091889031422669910106150),(1246,139104932995304),(1248,2548021),(1249,314470925970277376929588224038),(1251,314473646274736963220765335593),(1252,16711860408),(1253,314470019275912664308439752745),(1254,160950945671151468505186172948),(1255,139104932864184),(1256,1013428127752511638),(1258,999917328266420359),(1259,1148536115969646727),(1261,9408852905719019782279),(1263,9002857882568352759860),(1264,2629943),(1265,38385793097219529056239648),(1267,130857387614409),(1273,7933005284632488460420),(1276,855785096552300691),(1279,3416373),(1282,9445872508949925167261),(1284,13245271187419505696800),(1285,1148522920622260386),(1289,3383655),(1291,8191322743814277611670),(1299,11400650854583918886972),(1300,309521886338902304169849552916),(1304,1044949476249731081),(1305,309519165960660268824102510624),(1306,1099005867595538637),(1310,314474553190408538990710325280),(1311,257509664014224383754369138696),(1313,9003029041897000100018),(1314,1441221704109391903),(1315,77380661434358720095813794),(1317,38387896201690914952200230),(1318,4612194984563271082013),(1319,76171329727821077353693380),(1330,8560226109437798129797),(1333,14020097521899197399100),(1334,6247586342789922104889015215210516),(1335,8302025743298712887456),(1336,17181909224),(1337,15385147574505182167132),(1339,287221736446443471758726266900),(1340,309521886338974364513270726688),(1343,140754200043703),(1348,633901773675301922482066571421),(1349,519983528094140899050160071228239733694513),(1350,114852565098911131373150253),(1355,169328347856932),(1357,14093884496544566927422),(1358,1396185707164516383),(1360,2433305),(1362,8302025743298779676831),(1370,19647332212727234408218646),(1377,1441220604597764125),(1379,940912111642703345472452132924),(1381,14093884496544566927454),(1382,1148541614467629206),(1383,115759001155155279460712518),(1385,9371959419221404950654),(1388,123709756727494),(1389,118210789040275),(1390,1117010917370028164),(1391,9408965501208202059959),(1394,136904768757953),(1396,136904835514422),(1401,93701196901639459355156502),(1402,2393604140929220610521119093997616),(1404,1153054009516957872),(1408,9445872500153832251552),(1409,139654688743550),(1413,9445746396066401747101),(1414,1040455223679312073),(1415,9445818464106471563440),(1422,1153060609002856636),(1424,9003056067339632058501),(1427,123709756727446),(1429,1139543211977023664),(1430,1076461478293684399),(1433,1148541614467727510),(1435,1080943079768596521),(1439,114852565098911132782657613),(1441,10470203527),(1445,132506655056079),(1446,14093884498194169970750),(1448,62871559003799854209179781),(1454,14020088509750529499195),(1455,1117010915759415428),(1458,1040453574143393993),(1460,1148557009375387855),(1467,8781695141208057897161),(1468,108312969494662),(1469,7932955736241568268447),(1471,122060220555414),(1473,8043748802220925706402),(1474,1148548762098712766),(1475,9150584977888808198276),(1477,1117010917370028062),(1478,1013428127752708255),(1479,15237582613718174720022),(1480,9408924967160811716770),(1481,8892371093253386739848),(1482,314474553190408538990576066592),(1483,139104932995273),(1490,4612235516959112183837),(1495,2398355985748044693536),(1496,292173496603584993957834391574),(1498,8560257638483815964807),(1502,1044949476249747589),(1504,255035295425001063863829135382),(1507,999917328266616967),(1508,77078356133924276428005582),(1514,8377402724799867251619418779992086),(1515,11437512786193771020319),(1516,968375087236694163),(1517,108203214755541699263078479),(1520,122060220588179),(1521,1396151622304055327),(1525,1076486768202145926),(1526,9187564039927511089359),(1527,4686035980413466746909),(1529,9445818460806795862192),(1531,9445872513900344737965),(1534,139104932602040),(1535,16711753912),(1537,14093884491596093440062),(1539,1099010816069132452),(1546,633902377326298265033976938658),(1548,77380144848956865694474416),(1549,9445818456959444656288),(1551,9445818456959444811977),(1554,9187491980684071280797),(1555,11363487112520941248532),(1559,8302025743298712903840),(1560,1153060609606951132),(1562,108202919607636518030991401),(1563,11437445230550092947487),(1565,7564011843719496237213),(1574,14093884498192558989367),(1575,1035941177416278183),(1577,314471831225602389870454898708),(1580,279808000370424893023302664236),(1581,1396185707164639263),(1582,14610384314611744227394),(1583,139103053611036),(1584,77078208559972786263220425),(1587,1387177409069375541),(1588,1139543212446990500),(1596,11363757332347545362452),(1597,138003609215111),(1598,1441187619047702557),(1599,1013428127148531847),(1608,8302025738900263403679),(1609,3991994022093203360272889059534160422334963716),(1615,11806488200064608370720),(1625,59243416400319521383055493),(1626,124826276857169123925016614),(1633,1013398437381013534),(1634,860288145685758111),(1635,869299743725289634),(1639,115457101795695841719599151),(1640,76775645027646455489609894),(1641,16644276245),(1645,1117016417478754461),(1656,1148557008704381135),(1657,132504910110884),(1660,1035927981732978822),(1662,13577744987886713684072),(1665,115457101755155197461012511),(1669,11400551742402673942569),(1670,1044962119425335471),(1671,9445881522748867059900),(1672,105016045478050),(1675,2576153250165031468994611160285204),(1677,13577871053491706396720),(1678,1153060609606656157),(1679,1387144423049437213),(1681,71334740861516989099909265),(1683,855784546461073431),(1689,139104932864201),(1691,1130507972356915350),(1696,15089945617330784911409),(1700,115457101777678691008405551),(1701,170978085101621),(1705,8560302672830822645896),(1707,11363716799951167463444),(1708,8560302670631463428232),(1710,8301899612812734611484),(1711,11437512786193771044895),(1717,1153058410180649143),(1718,1080990367828746281),(1722,1044949476249731207),(1725,9408852905718818807991),(1731,134705074331846),(1735,1121530462734917815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42034c6510c85 0x1a2038c575196a 0x7141758653081e 0x3dc05e815300e2) (w 0x1b241b2837510ae 0x8c4b1895d0ba2 0x257c01b895700a6 0x18c40b82690182)) (q (w 0xec0008937008e 0x1bb4101406989ea 0x258c5cb859712c2 0xbc4af82fb0046) (w 0x205c13480c10062 0x449b804700c6 0x41c49b40bd8076 0xa32083c03b12be))) (q (q (w 0x16442a485470b4a 0x1a42e881070cba 0xbc01880bd12ba 0x19a449b8001008e) (w 0x258c4af803712ae 0x7da018c03b0046 0x11e13585750746 0x265c3ae8c5d1519)) (q (w 0x1c3414d85dd0bb6 0x2ad44f182250f06 0x7c03180c1193e 0x1bc065875b0112) (w 0x19a40218959122e 0x258432b82f90cfe 0x72c023895d172e 0x255c01888e706e2)))) (q (q (q (w 0xec0008053006e 0x257c49b802312c6 0x1a6c2fc8b4c80d3 0x1dec25489970ffe) (w 0x13461b81090ee6 0x25742cb866910ae 0x255c1b881cb008e 0xec0008053006e)) (q (w 0x258c33f895f126e 0x292a026c6570046 0x1d6c258829509ea 0x1f7c251804d01de) (w 0x9a440b8063092a 0x19fc17c806904b6 0x11c4ae8b9712c2 0xc447383710396))) (q (q (w 0x14c01d802312c6 0x255c49b80430002 0x345a018c95f006e 0xa9c27a82e506ca) (w 0x239c12980f117c2 0xdc4ab866901fe 0x1943ef802312c6 0x403380c10086)) (q (w 0xb2c32d80d30076 0x1364af89370062 0x1b243b884f5078d 0x174440c83710f02) (w 0x8144ae88e704de 0xca44b0865d172e 0x205c06084a3009a 0x19403382cb0fbe))))) (q (q (q (q (w 0x24dc01b89570062 0x8c4b1804312be 0x251c000c0010076 0x84467c820c8063) (w 0x1361e186748087 0x174450989730fc1 0x1be1dc83d080d3 0x28fa05ec3231aad)) (q (w 0x270a060c0590352 0x4a2065c5750396 0x3fe1a2833903aa 0x1ac438b84410c7d) (w 0x199434485bf1a1e 0x3c00a809c820f 0x5c2878586801f 0x2640ec820e802b))) (q (q (w 0x1924634409d80c2 0x8ec0eb85e28213 0x5c00d80888253 0x13a427180118022) (w 0x6e5b48369002f 0x18720a9c50310fd 0x59e2fd85c10416 0x70a0b7cb1d18d1)) (q (w 0x6bc310403d807a 0x1ada0d5c1bb0b7a 0x6be2e481bf07ce 0x1ab436b868f0021) (w 0x18720e1c505037f 0x4da0f9c48d0b86 0x25c04941ff8666 0x14e422680108127)))) (q (q (q (w 0x11aa01cc0391216 0x2b7c36c83f50c9a 0x14141c48d7b04c6 0x7ac1da8208812f) (w 0x16d411c80150386 0x3c22785051722 0x187c2f381e31832 0x5604c8491036a)) (q (w 0x8420e1c58d1051 0x1df20f1c2330472 0x21020f5c5190732 0x80e13e81d901f2) (w 0x14641cc80f7096d 0x8366a084208417 0x192c63d8beb095d 0x29a107c6d70db2))) (q (q (w 0x1a2437084c71a3a 0x13b423385348467 0x14143708bc90eea 0x8ee2df80108473) (w 0x8fa126c7b70021 0x128418c4085810a 0x5c523423f8d1e 0xa36007873484e7)) (q (w 0x32ca14dc09b1549 0x88418042a587ca 0x10642728114854f 0x124c03387c50316) (w 0x1a640fd42af801e 0x71407041fb89aa 0x13940bb801081c3 0x1bac60f800f09d6)))))) (q (q (q (q (q (w 0x14c10841778a0a 0x344410342b384b6 0x54466420785c2 0x128c22483d8802b) (w 0xfd41c58acd0366 0x123400842b9961a 0xae612482b88597 0x1b7c08386d30021)) (q (w 0x1b84139410796d2 0x2f8404442738a0a 0xb86031805f05a3 0x5b469b8093013d) (w 0x27e07b81eb0a36 0x12d432583eb00b9 0xe6404f41eb8962 0xbac12881e8813f))) (q (q (w 0x7aa175c04f0db6 0x93c0f441eb81c6 0x7be0f78a96849f 0xbe6333835113bd) (w 0xbee214834f0021 0xaae28288db0555 0x290a15ec3110579 0x192c17543018542)) (q (w 0x159a175cb33159a 0x18c152431d87d6 0xd1c15e42a58382 0x26c0538536857b) (w 0x29e37080d71602 0x26c276897f04a9 0x26bc06b80a7051e 0x14145f08bc7043a)))) (q (q (q (w 0xf5c2f681e6814f 0x279c44d857b0a7a 0x9ac0a040d787c2 0x1a8400583ac83cf) (w 0x141437581be84ab 0x41c2f38716837f 0x6e410841078f2e 0x22218fc0650442)) (q (w 0x2fca192c8eb13f2 0xefc30543398376 0x151a19ec3650d7e 0xa5c1b543458372) (w 0xd2e0d089bc852f 0xcd407486230479 0x8f60668327052a 0x268c08b850f0475))) (q (q (w 0xd6211dc00f16d2 0x1b7404181970b96 0xdc4d18117136e 0x20e11d800f0cba) (w 0x1320cbc0e90991 0x94c5ff404d8cbe 0xd4628880108477 0x27fc3e98c270c19)) (q (w 0xd5613587830f0e 0xd543e985d30119 0x1c3a1aac5750f0e 0x30c43248c69007a) (w 0xf6378858b0b72 0x1192062c0c512ad 0x24b406743598786 0xb2e165835b8dfa))))) (q (q (q (q (w 0x4721b3c40710b9 0x14bc04d873b0192 0xda637380ad0a0a 0x2a2410a803d0695) (w 0xf6007865d0de2 0x214a10acd33127d 0xd2e36483751a66 0xc321b5c5d10242)) (q (w 0x3243eb86b50f12 0x5c423a809b011a 0xdaa064c5330a5e 0xdc2e880c909ea) (w 0x11942b989950cba 0x1bcc1908b37045a 0x1414581422d842a 0x45c581430d88ca))) (q (q (w 0x8b40078465061a 0x423283c3022f 0xdc26980c5007a 0x3161fc8764807b) (w 0x28d2116c5610755 0x313c16f8a170ce2 0x12d4327809b14de 0xdc07b89d1164e)) (q (w 0x197c28385310a66 0x120c247801085bf 0x238c0698c52861b 0x2ffc067830d166e) (w 0x196c1d282df03da 0xc3628385310652 0xb7c0f68bff1289 0xe943ee8185061a)))) (q (q (q (w 0x34c2038852861b 0x101a190c3290cb6 0xdae32d885901a6 0x1ffc2d981cd1021) (w 0x24141b1807106e6 0x213c2ba826b0d4a 0x196c069840706ce 0x26c51840718652)) (q (w 0xc84038859107c2 0xdac069840710b6 0x13d428184fd0022 0x1c6194865b006e) (w 0xc8649f82bb10a5 0x27fc4cb83e50339 0x2f845e387830112 0x2cdc09081ed075e))) (q (q (w 0xc843e2859117fe 0x1c419483a501a6 0x26941454071861a 0xa5c3c085b30c62) (w 0x2914061812194ee 0x34c135817b06ea 0x1c448d896910b2 0xc34194865b006e)) (q (w 0x18c464940718cfe 0x80461382b118b2 0x1e043c18a1313fe 0x15d413583af0182) (w 0x2614498897d02f6 0x676069865b10c6 0x674145c03706d1 0x25ba0cec30d0652))))))) (q (q (q (q (q (q (w 0x55c038819d0516 0x136c26a803709a6 0x1c6000803d024a 0x8b41b883751095) (w 0xca433f836b0cd2 0x19b46a58d5e833b 0x6744b7886311ea 0x234c29c84f502e2)) (q (w 0x94c24680950a5e 0x1bf41ad867b0022 0xca401b81a10c1e 0x26c5378c4e833b) (w 0x3dc50b8b27096a 0x141c298803704a6 0xdc406286ba8343 0xc194897111de))) (q (q (w 0xf0c0dc8894818b 0xc64116c6490cbe 0x31fc04d80890942 0x19a4062802911c6) (w 0x14c417e814b033a 0x3160c281a10a0e 0x23a4190c0d30485 0x6140d080c512d2)) (q (w 0xa22062c19d006e 0x1e0c4d289ff127a 0x30c0c982970f02 0x219442e817b06ea) (w 0xa26194865b124a 0x65412982bb1095 0xa2619482890052 0xdd406181210325)))) (q (q (q (w 0x25a442c80d302f6 0x19fc06282891236 0x674194865b006e 0x2b4c24980ce818b) (w 0x27fc3c186ab1042 0x68429888f50d76 0x1f742838185130a 0x652067c19d0652)) (q (w 0xcd447a812184a6 0xa2c43180d302f6 0x196c0ce80c5019e 0x136c00080710652) (w 0x134c01e812509aa 0x17ec13d81f2807b 0x20240b3868d0446 0x16fc246807f0462))) (q (q (w 0x197401b860f0022 0x3c4ca86f30106 0x13c0ef873680e3 0x26c32586530f92) (w 0x3dc29784b1096a 0x1bcc32e80370a0e 0x852027c00f132a 0x1c626983a500e2)) (q (w 0x174406484f50695 0x1bcc32e803709a6 0x9ac2328573132a 0x18dc4d2839c80ff) (w 0x1e0427c81a70c62 0x13344e6829714ee 0x291426b84dd064e 0x246c42c883906ea))))) (q (q (q (q (w 0x9ac32d803700fe 0xb2443a886100e2 0x273c0f6804f0026 0x119458184d3074a) (w 0xe9426981250106 0x5c4504404f8002 0xd9416f850712ce 0xaec35285d11046)) (q (w 0x20ac0ab883d0aea 0xca426986690752 0x137c41d80371072 0x14bc5f682ca80e3) (w 0x1fe37385050516 0x13c26f80711085 0x13e269800100fe 0x4038c3590249))) (q (q (w 0x4844154083809e 0x210c0ab883d0052 0x13c04184df1072 0xdc269800100fe) (w 0xdc46854001807a 0xf844a0403d9a3e 0x12344d6813b08a6 0x54c4128a050b7e)) (q (w 0xce2027c6f70e42 0x2814246834304ea 0x1bdc3908153104a 0x26c4a04083801e) (w 0x141c0c289330a62 0x15d40ba8d02818b 0x2b6c0a740c984d6 0x23c4064896b07ea)))) (q (q (q (w 0x26943e98c5b1282 0x29143c087870ee2 0x4ac49480c510be 0x260413586970d7a) (w 0x4269895f009e 0x6e459080ba8193 0xb6466880891a1a 0x76c33182190a7a)) (q (w 0x33e00089408177 0xa4440e818b02a9 0x1b2404d825b04de 0x4ee27a84fd060a) (w 0x1384219843d0c11 0x1e1c25d84f90fa6 0x20741378a450d92 0x257c269813b0f8a))) (q (q (w 0xdd4095892912ea 0x75c1ab84468257 0x15bc1548b77060a 0xfd45868249046e) (w 0x4ac2e785d112d6 0x31442f80a1019e 0x257c02789810d2e 0x3c064800109a6)) (q (w 0x33e2488aa48193 0x257c26981851282 0x8ac0a4412b8002 0x13e43c189ff055a) (w 0x217c4bb80c30326 0x196c49485fd0256 0x135419486bd01a6 0x4064898709b6)))))) (q (q (q (q (q (w 0x61448c89408257 0x324095870512be 0x55635e83a50002 0x57c31889a51699) (w 0x64c14b8baf0f02 0x217c05083750186 0x1354095898102aa 0x24a406489870652)) (q (w 0x30e00080d30cb6 0xb4c0fb81011245 0x27fc3b887550f06 0x319c19487650ed6) (w 0x23c44c3866d0396 0x25ac04f82390aea 0x260413581850a0a 0x3260078232813f))) (q (q (w 0x614095c29b1281 0x30c4c484d3047e 0x25020aac00112be 0x16c447416782ee) (w 0x2f8440e80b902eb 0x1cb42d789410f8a 0x1e0c3c288f102c6 0x261c1948923066a)) (q (w 0x1414069865b0192 0x8cc4c440b99302 0x3c000895f0186 0x8841f2834482c7) (w 0x207404482d70b5e 0x25043e28bc717c2 0x261c194833511e2 0x59c4c080b902c6)))) (q (q (q (w 0x14140aa885f0142 0x196c06980c31312 0x2e6000895f09a6 0xdd420386230b6d) (w 0x141c4c4885f0187 0x1b419384f50a0a 0x20fa0aac83f019a 0x405c816389be)) (q (w 0x1c840a98010833b 0x261a0a9c6f70c26 0x20fc0a981a189be 0x44af80b902aa) (w 0xd544b5415389a6 0xa6c25c8b0d09ba 0x24a429884751282 0x134c4af8155019a))) (q (q (w 0x54c4c0806d1246 0x405c883f064e 0x1a447841a78d2e 0x25ac33485750196) (w 0x38c25a82d507d6 0x1cb43c0805b0216 0x69a034c9230f0a 0xa14034881d030e)) (q (w 0x5540a98981074a 0xc9c03680cd12be 0x1a600080b9107e 0x80439e86311a91) (w 0x12ec27c84dd131a 0x1a442f83750186 0x1e044d2892912ea 0x248c3c189ff065e))))) (q (q (q (q (w 0xc9c0a9898100da 0x405c883f019a 0x30e0ce898680d3 0x130a034c00100d2) (w 0x6764c481a1001e 0x2e40aa883f00d2 0x1a600084d312be 0xf8c0328035007d)) (q (w 0x6944a089f31706 0x1aac3c189ff055a 0x193c0958187103a 0x12d42588b270c8a) (w 0x126447880f717c2 0x1b419380df0cb6 0x3c0aa883f019a 0x2a6c05d896a806b))) (q (q (w 0x26945f08baf0c6e 0x64c11e878111e2 0xc9c01a885f06ea 0x2e40aa883f00da) (w 0x1af403484d312be 0x30c00081531302 0x134c0aa819d0002 0x405c883f12be)) (q (w 0x4419d81d28003 0x2544348491091a 0x2f4198873c806b 0x23b2034c65918f2) (w 0x6dc33d40958662 0x13612c804c8173 0x346a01dc0010075 0xac47840bb8fa6)))) (q (q (q (w 0x58c4c340c3803a 0xec00089090186 0x2d7c1f28a4e8257 0xc6459386410c92) (w 0x8843ce829b0942 0x134c42f894102a7 0x4484818d0186 0x1ffc667806882c7)) (q (w 0x13e43b9877b13fe 0x19ac46b8c5b06f6 0x68c16140698cfe 0x6e41f2831f0a8e) (w 0x2f1c2988be10112 0x23c413189410442 0x25d4269816300d2 0x34c0c689811252))) (q (q (w 0x261c4c484db09aa 0x4ac00089090186 0x14b418b41638076 0x2f642b583fb0112) (w 0x14f40ed82c105b2 0xedc0fe8c3a833b 0xc945ec8cc70766 0x35d420d80650e46)) (q (w 0x2464110809b07c2 0xc1427e818d1282 0x217c03488f104c6 0x34c26a84db0a0e) (w 0x30c4c389811312 0x448489751252 0xec0958163001e 0x67610c819c82c7)))))))) (q (q (q (q (q (q (q (w 0x1bbc095818d0a65 0x134c0b181a18a0a 0x58e01d80011212 0x7241bf84f90e79) (w 0x25405e854d0396 0x1d5c38d89a503ee 0x1b0430587d70f9a 0x136c23a805b04da)) (q (w 0x14c440e80d309aa 0x17442ba89410f8a 0x25d4269896b0cd2 0x26040b186591252) (w 0x4ac0c680c3130e 0x68e01d80011212 0x1cf425e87690179 0x196412f82650c06))) (q (q (w 0x18e411b41a78cfe 0x68c4a08c2f0af6 0x2624095818d09a6 0x68e01d80011212) (w 0x9b42d78d231039 0x19a433f86c1056a 0x157a0ebc5750ba2 0x2f6c22b863b03de)) (q (w 0x174433480d3034e 0x30464941a78aea 0x75c0d381fb0562 0x1efc3e98095017a) (w 0x1ffc3fd87fd0e36 0x19a42e885751596 0xf8431c89e712d6 0x34c26a8941090e)))) (q (q (q (w 0x13d428183050862 0x24a44ba84d30346 0x260433f81630cb2 0x448480c3130e) (w 0x3064c4812b0076 0x1bbc146820b050d 0x134c0d080c08257 0x30601d80011212)) (q (w 0x124429c84df0bed 0x1c0c061898709a6 0x448480c11282 0x118c0ac40c18076) (w 0x191401b84af0a5e 0x58e26f882282b3 0xec06087010099 0x20b426f8070809b))) (q (q (w 0xec03880c08343 0x128411684d080e3 0xa6c17e811b0112 0x1004661884d18fe) (w 0x243432f820511ba 0x68e01b890100fe 0x69e269890711f6 0x2134200812111b9)) (q (w 0x68403881a70a0e 0x1344868901120e 0x30403f80370002 0x1192026c4d30076) (w 0xae015801d15d2 0x210c41d80691055 0x137c26a84db107a 0x562038c00301a6))))) (q (q (q (q (w 0x35ac33d8d870816 0x6240b1807105ea 0x1c0403f85330a5e 0x304269802b0066) (w 0x29fc03841598076 0x1fc0ac850702c6 0x134c01580330e02 0x238a038c03b0182)) (q (w 0x29fc429894511ae 0x2c2c27a85070136 0x1c40c68c250a72 0x1fc380802b0066) (w 0xae01d84d30182 0x494038cd3311f5 0x58e26f882c82b3 0x102c32081ed0cf1))) (q (q (w 0x2b6425084d101ee 0xa6c552811b164e 0x14ec57a411b830a 0xbc2a385490b5e) (w 0xf945de841b07d6 0x1f341f5871c805f 0x1ee43058ad90a76 0xf9401784750136)) (q (w 0x22404dc65f0b22 0x100446e8be1178e 0x1f14189811b109a 0x24042e886690aea) (w 0x1fc4868697006e 0x29b208dc90702b2 0xfac2ac863b0a76 0x1efc32f85910552)))) (q (q (q (w 0x1ffc3fd83e10e36 0x140c27e89050022 0x34c47d811b09ea 0x17440ac865902c6) (w 0x240448385750cd2 0x4026802b121a 0xec060807f006e 0xec060815709a6)) (q (w 0x2240ec82e68003 0x289c63c402b95ba 0xcc43ae403b8cb2 0x19645ca404d8646) (w 0x18042c340c18652 0x3c2c68af90c42 0x33409c8c788237 0x2c9c41241398666))) (q (q (w 0x14a420d41599356 0x2464110815307ca 0x1e740ac8b5f00ca 0xa541fe883f0a0e) (w 0x54e4c3867f12be 0x1dcc0348997167d 0x217c46b8c5b09ee 0xff441f818d02a6)) (q (w 0x24a44ba8001052a 0x19fc06989810cb2 0x1a64af80c3130e 0xaa0a9c5070795) (w 0x42c1dd8053007e 0x5341ee810d00e6 0x1c6c255812d025e 0x18f438c87ad034a)))))) (q (q (q (q (q (w 0x1fe43f982930c62 0x5cc3f48a290e56 0xccc49083bd07fa 0x1964000883f01be) (w 0x42015c67f01a6 0x1732039c9ab164e 0x88418f8547099e 0x1e745e3832502c7)) (q (w 0x24142a684f506ca 0xac431e84ab07ba 0x1fe40d287f30e36 0x1a1c514869f0f5a) (w 0x68633f86590fd2 0x2241f281b902c5 0x69e3ce8bc717c2 0x331c2d781fd0109))) (q (q (w 0xc9434d8bd9076e 0x1fe403289970e46 0x2b2c1f0841b1aea 0x69c27a83050a46) (w 0x6744b581a10636 0xac0c689190442 0x23c4131815310be 0x44c4867f00d2)) (q (w 0x242406189870cb2 0x257c4a080d31302 0xec478402b801e 0xd84199867d012e) (w 0x23340c6883f0266 0x428286ef0572 0x257c06980c3130e 0x1941534069801e)))) (q (q (q (w 0x2424034802a810b 0x3c111402b9282 0x25e0078a0a80d3 0xa020a9c00f0e2d) (w 0x3c1ec419d801e 0x69e0078b828343 0x33120ecc00f1829 0x3c0a241db801e)) (q (w 0x2d600780b4828b 0x7820efc00f0c4d 0x3c1c941e1801e 0x7ce0078b9083df) (w 0xf5208ac00f0229 0x3c17441fb801e 0x4d6007813483fb 0x142105c00f0d05))) (q (q (w 0x3c4f94051801e 0x86600783c8842b 0x81a111c00f044d 0x3c13a4207801e) (w 0x8ae00782c6844f 0xae207fc00f01fd 0x3c139422d801e 0x8ce00782aa8463)) (q (w 0x41a053c00f014d 0x22ac579400f801e 0x262456385050256 0x1dcc38d867f0fe6) (w 0xccc490813707fa 0x30c4c386590002 0x7da083c29512be 0x2a2c61a84590082))))) (q (q (q (q (w 0x1f4c3ff833d0f1e 0x13434d87550f82 0x1f643bb877b12f6 0x72c169891d1396) (w 0x19fc32c85d10aea 0x25aa020c31b0cd6 0x38c0778041029e 0x261c4ba800102b2)) (q (w 0x1bbc4c489810186 0x53a020c18d1232 0x10044b58b650946 0xa1c3ce804110be) (w 0x1bbc4c4867f0076 0x41c41f818d1232 0x261c4c080d311e2 0x106000895f0186))) (q (q (w 0x13d428388d710bd 0x246437789890082 0x23c4083883f031a 0x1064af80c3130e) (w 0x224416a824f02d9 0x6241c380f713aa 0xf34085404d8a0e 0x5cc097814d0876)) (q (w 0x1c6c255804d10be 0x18c431e82990352 0xff451487f30526 0x1cac32c867f077a) (w 0x1eb438c89210ff2 0x261c06983330fd2 0x136000895f0186 0x63c25b81751039)))) (q (q (q (w 0x1bbc466838902e2 0x1cac02689890a0a 0x34c06189871242 0x2212026c04112be) (w 0x3dc4ea879d1356 0x3be0c685070306 0x12ac27b84f90fed 0x284c4d280f51596)) (q (w 0x19fc39587290f52 0x4ae02d8178820f 0x2a420980ed0095 0xb840ce827700fa) (w 0x6343ce849316a2 0x1cac0838a728097 0x15d4025881d0256 0x38c00f83e512d6))) (q (q (w 0x2f840398089029e 0x19fc32c879d178e 0x63448c86ef1312 0x30c4c3898101a6) (w 0x20fc077885f0002 0x12e4af8041009a 0x7dc07281a90edd 0x207402d812b0f66)) (q (w 0x16bc30184530102 0x265c05e80950d36 0x1fe439987570e36 0x15d40eb89050ffe) (w 0x18e41f089e712d6 0x140c182851f0a46 0x3bc42f804b09ea 0x246437789890cfe))))))) (q (q (q (q (q (q (w 0x104026883f031a 0x196449489750002 0x34c4c080c3130e 0x3a409c404192be) (w 0x2504020802a8097 0x19fc5d2402b9212 0x23c400a82951312 0x20fc2d780c3130e)) (q (w 0x26460c8039031a 0x25042488703036a 0x564af89090056 0x1941088b790489) (w 0x7f2020c0990112 0x10400c80f10b6a 0x63400a8263013a 0x124404c8c190072))) (q (q (w 0x1c0c06181b51282 0x564af89090056 0x5241be84f90115 0x44c03a8079027a) (w 0x4bc04a80bd0d46 0x27fc4cb8741025a 0x42c39587290e72 0x19fc19980cd0cb2)) (q (w 0x19b44e082d28033 0x62020c0e903fe 0x1cc40e80e300b6 0x186401c85bb031e) (w 0x24a44ba80010d7a 0x5cc24887030bfa 0x25ac02088f1016a 0x544c7885f0246)))) (q (q (q (w 0x257c48480c3130e 0x664a0802b0b1a 0x262409a82830235 0x25ac02088f10032) (w 0x1c0c06189870246 0x263c42f8491002a 0xac484895f1282 0x14c5c9896a802b)) (q (w 0x660b9804b0082 0x246200ac015107d 0x250400a8039831a 0x257c484802b0e06) (w 0xc9c036821a802b 0xae14a8015107e 0x106c2a38493010d 0x1941f281b9007e))) (q (q (w 0x193c5c3403f8442 0x2b7403981550c86 0x1064af8941002a 0xac4c4822d023d) (w 0x12e4af894111e2 0x37c110803f0081 0x12c020c95f1282 0x23c41b8846c8097)) (q (w 0x196c595804104b6 0x54036883f01a6 0x2504025801b1312 0x10ec03d404192be) (w 0x4b4097830b004e 0x9843c187190756 0x35449087e904de 0x25d44c0888910ee))))) (q (q (q (q (w 0x9e4c383270cb6 0x23c40d28cf303f5 0x433f80c11452 0x1244069865b002a) (w 0xbfa025c95f1282 0x23c442f84a50cda 0x1bac0d581350416 0xfc4b5804b1312)) (q (w 0x261c19380df0246 0x10401380990922 0x257c069883f00da 0xfe4a08001002a) (w 0x42c52281a50565 0x27fc3988781152e 0x3a43b987790ee2 0xc0c14a866b1abe))) (q (q (w 0x10606983a511e2 0x151c3c384750175 0xf940dc83ad0836 0x2074044826f00ca) (w 0x4ec3e28bc717c2 0x18e44f3896b0ba2 0x2841108041016a 0x2604062885f06ea)) (q (w 0xfc276828f1312 0x10600a894112be 0x1c142828221055d 0x1aac40e818b1232) (w 0x261c19486870f06 0xe9400089810082 0x257c4a080d3002a 0x13b40414041807e)))) (q (q (q (w 0x12e020803f12be 0x336c42f8185019d 0x23c43c480b50326 0x19fc535803b0fe6) (w 0x262402589870652 0xfc020809902ee 0x34c32d80150002 0x25aa01fc95f1282)) (q (w 0x10ec0a783090262 0x12ac318863b0776 0x804156810d004a 0x4b40978629131a) (w 0x284c39c89ff0f52 0x248c47887810f06 0x196c4ba86bd0056 0x260419380df007e))) (q (q (w 0x2504069883f00da 0x47a012c001002a 0x2624053823119e2 0x9c1d28663004a) (w 0x2504069883f00da 0x96000801512be 0xf42fd80b511e1 0x48c47b896b0496)) (q (w 0xfc00a8b2b0b1a 0x6c4c48491107e 0x6e4af8941004a 0xd9442f82930b45) (w 0x28f412b83fd11e2 0x196c000867f17de 0x1b41d2803f050a 0x261c00a883f064e)))))) (q (q (q (q (q (w 0x38c4bc40278036 0x275c17e82d30112 0x643b2885f0ee2 0x34c00a84a50cda) (w 0x261c248883f007e 0x6c37583610a0a 0x48c4b580271312 0x66012894112be)) (q (w 0x70c04483e5099d 0x23c409a8bc717c2 0x14144a0858d0032 0x9401389890dd6) (w 0x10e4255401992be 0x9e407a881f0392 0x15cc2bd896b0037 0x964d28a1304d6))) (q (q (w 0x279c4b585750035 0x23c401280b50c72 0x1ea43e98c5b184e 0x1dc450989a513fe) (w 0xa5c3c087830f0e 0x217c0508375148a 0x13b40648989018a 0x34c32d80010d2e)) (q (w 0x9ac00c895f1282 0x6e01f80151302 0x1f1404f80fd19b5 0x2464283881d0e0a) (w 0xd740b880a102fe 0xe9400089870652 0x257c4a080d3002a 0x6c4c08019007e)))) (q (q (q (w 0x6c276804e8037 0x562012c95f0032 0x217c283800501ee 0x1fcc47887890326) (w 0xca433f8a6b0076 0x5dc4c48025130e 0x34c00c801b0922 0x257c00a89410cb6)) (q (w 0x1bbc46640158002 0x29ac4dc86a08033 0x56a00dc32906ea 0x1c6c3bd86690396) (w 0x9e1e18a70804b 0xc2015c25917f9 0xf61e1865f02c2 0x238a013c6e7004d))) (q (q (w 0x96412988fb0052 0x250c0ca80371272 0x9c49f894506b2 0x216201fc015126e) (w 0x1964480896f0036 0x21f467e83c48083 0x1a7c42983650636 0x19fc3af84011396)) (q (w 0x944a187d70fe6 0x1c0453f88e3003a 0x174449d890f1ada 0x196c01b8939127e) (w 0x18ec09883ce804b 0x309c0468607086e 0x1f4c2d5812f131a 0x284c4d2873913fe))))) (q (q (q (q (w 0x248c3c087830f0e 0x19a42e8832702fa 0x45a025c26b01a6 0x1a5c025883318be) (w 0x24fc01b89391ada 0x24dc4a2802511f6 0x12e0008015007e 0x1ef41b2850712cd)) (q (w 0x6c343821f10a6 0x238c02589430652 0x9447d80cb04d6 0x1744334865b01a6) (w 0x24dc49c893f128a 0xdc01f8d6d0002 0xed417d4025802a 0x83c33b82db03da))) (q (q (w 0x74c28286e7024e 0xfc0128031006e 0xac47f4025802a 0xef43b481fe8057) (w 0xac0f28102807f 0x96438080b88057 0x8740d381b28097 0x1e740d182fd09ca)) (q (w 0x3574416850718fe 0x2404200803f109a 0x6dc2328125006e 0x8ec46e403f8096) (w 0xac025890d007e 0xfe0338d588057 0x1aac255882107ba 0xec3d687830c6a)))) (q (q (q (w 0x1aec069876d13fe 0x12e19486590642 0xf7401f823b1015 0x34c158863d0956) (w 0x1fcc38d87890d56 0x196453587ed0f56 0x6dc23281250652 0x13411d88f4809b)) (q (w 0xc423281250096 0x540db80010056 0x12e4ae802b804a 0x81442e86451719) (w 0xec3c188ef0326 0xca433f88650d0e 0x23540258465024a 0x6dc000802b130a))) (q (q (w 0x8a015c025002a 0x9401581b718c2 0xbf40444023802a 0xd7c38081ec8057) (w 0xb24018803b97fe 0x12e0128023002a 0x255c48088c711d1 0xec473404d806e)) (q (w 0xc4c2498a648077 0x16442ba83e50136 0x13d45678904809f 0x19a425984b107d6) (w 0xadc29d864f0ba2 0x13c475807307c2 0x164432f82f511fe 0x19a42ba869717fe))))))))) (q (q (q (q (q (q (q (q (w 0x13401d88d50ba2 0x243446388f48077 0x12c222803b12c6 0xee0118025002a) (w 0x259a025c3a502d1 0x19a450989a50f5e 0x1bcc018404d8ba2 0x1594186407586be)) (q (w 0xe9401b80411072 0x208c3ce81fa8083 0x13402784f508ea 0x19a42e88905011a) (w 0xd940b880410aea 0x1f4c45b89231586 0x1f9c3f78789134a 0x6c05a8a6b0fe6))) (q (q (w 0x1c1c32c83290cfe 0x16440f68075024a 0x9ac1d28bff06be 0x5401280230002) (w 0x128c0d0401b8076 0x124c170841a8083 0x217440d85070446 0x1a1c3c181930d4e)) (q (w 0x164469981250652 0x6c477886512ba 0x8c01d804b0002 0x1b4200dc015004a) (w 0x208442188630aca 0xd740bf817d02f6 0x34cc05a898b0652 0x23d406989850b22)))) (q (q (q (w 0xec025801b12c6 0x8c01280150002 0x41cf80308003 0x842000c015004a) (w 0xc200dc2091092 0x6000801502ae 0x5616e809302d9 0x237a011c00112a1)) (q (w 0x354c0b140258b76 0xee11083e50372 0x23ba025c5cf1699 0x13e4b48985129a) (w 0x8a03ac0011269 0x34cc092407b8242 0x1f603a80310046 0x8c000891111f9))) (q (q (w 0x239412189548103 0x8c01e80010a4e 0x44a7808100fa 0x5f443b403d80f6) (w 0xf4040807d04d6 0x20d201ec001129e 0x239201ec03d0002 0xf94376407b8242)) (q (w 0xf8438d81ac8107 0x40138954810f 0x1ea013c0310046 0x44a480270052) (w 0x1f40408023006e 0x11d40b586aa804f 0xa63e28531102a 0x443ff80870ff1))))) (q (q (q (q (w 0xa427a8501120a 0x6142e885751922 0xa619482bb10aa 0x5fc059868b1029) (w 0x159429485e9005e 0x2154339802909a6 0x34c32f859106ca 0x174410f86690576)) (q (w 0x44a488e50aea 0x9c1358329007a 0x1f4190803100ea 0x9e01180370102) (w 0x4013839f12a9 0x9e018802300ea 0x9e0138001129d 0x44a386fd1205))) (q (q (w 0x1062000c0270046 0x424618402387e2 0xa637e835e804f 0x5ba017c4fd0021) (w 0x24cc14d403d8376 0x6d43fa4075830a 0x84c281802e80f7 0xbe04c8067055e)) (q (w 0x17ea033c0f700e5 0x53a03ec0b50496 0xc02040c99d011e 0x6c403440878002) (w 0x40ee81948117 0x1bdc0dd8026811b 0x21c2013c0010772 0x1512047c0010682)))) (q (q (q (w 0x17444e340938eb2 0x2661358ac2812b 0x106204ec77117a9 0x15d404a409f842a) (w 0xfd43a68348812b 0x2864b580fd01ae 0x199c11781e30125 0x22c00083b90422)) (q (w 0xafc03082a10422 0xee43338347057a 0x18600082710442 0x1952045c64f05dd) (w 0x4333888d0082 0x275405783508083 0x199c4d8888d0112 0x86412640938002))) (q (q (w 0x199c4d8819f03de 0x31ec08e40a78002 0x278a054c519015e 0x72c13580950c6e) (w 0x2ce00082a4815f 0x17e02f80630111 0xb12031c00105d9 0x415140b98002)) (q (w 0x2f600086668177 0x6f2060c001053d 0x40e040c58002 0x32e00085fe8193) (w 0xd4a066c0010d9d 0x40a940cf8002 0x356000872681a7 0x1d2a06bc0010e89)))))) (q (q (q (q (q (w 0x43ac40df8002 0x3b6000829c81cb 0x1dfa077c0010eb5 0x419b40f18002) (w 0x3f600087d081eb 0x2002081c0010fe1 0x40fa41078002 0x43600088828213)) (q (w 0x2232089c0010289 0x430841178002 0x47600081e08237 0x2302093c0010335) (w 0x442041318002 0x4e6000882e826f 0x36209dc0010aed 0x407940d98002))) (q (q (w 0x4f600082f081e7 0xc420a2c001068d 0x406d41498002 0x536000858081b7) (w 0x5920a7c001067d 0x402841538002 0x556000854080a3 0xee20acc00103b9)) (q (w 0x4138415b8002 0x2e000800a82c7 0xd320b2c00104f9 0x403741698002) (w 0x5ae000822a80df 0x3fa0b6c0010405 0x400740ff8002 0x600082f8801f)))) (q (q (q (w 0x194405d80930299 0x64c4f08c368127 0x120402840bb86e2 0x1bdc013803d002e) (w 0x261c013c1bb02b6 0x27a01ec03102ae 0x14606d80d90e46 0x16bc4d2804b05e5)) (q (w 0xc6c1d58a790f02 0x1440a780b9044e 0xbc049881d02fe 0x56c05e849119e6) (w 0x55c32b867f0376 0xf433683711282 0xb32017c03102ae 0xbc025c83f00da))) (q (q (w 0xf401881570cae 0xf60ab8166805f 0x77c07d80b70171 0x6fc049815d0d72) (w 0x33cc60d807309e6 0x2f44a080350922 0x9c0dd815b02ae 0x262401e85050dd6)) (q (w 0x9e0188157005e 0x1a42dd80870691 0x4ec5a58129180e 0x56c05e896b0a7a) (w 0xc40ab8027005f 0x33c1258068804f 0x1bdc04780491656 0x55c13f89871282))))) (q (q (q (q (w 0x6640444035874a 0x9a4086881d176a 0x2ec5e0831b04b6 0xf61b880e902f6) (w 0x3bc0448093020d 0x217c2838c7f000a 0x55c13f80bd007a 0x16248858d074a)) (q (w 0x250201ec6570095 0x9c01a803d000a 0x2502002c03102ae 0x55c002896b0246) (w 0x16f404540058062 0x163410580a7018a 0x43c02a825c8097 0x42c1d380210222))) (q (q (w 0x1cc43c0812f025a 0x1dcc3bc87710e72 0x217c074836f186e 0x1b4269832d0096) (w 0x307c4b5883f19a6 0x55c4ba812302ee 0x26244a085050dd6 0x55c0138035000a)) (q (w 0x254a002c0310006 0x144a84021846a 0x1449a80310052 0x6c1288208800b) (w 0x6e0b181b500f6 0x1ac1e0802d01bd 0x11424884970f92 0x82410883050036)))) (q (q (q (w 0x58c0da83150a9e 0x56c0dd8909005e 0x6e0188157000a 0x2074029818f0045) (w 0x334c0b9812b0216 0x1de43988039107e 0x217c0e580e9153a 0x1634248898f12d6)) (q (w 0x250438181570246 0x55c00289090036 0x70c4a0401b8062 0x262428281f30506) (w 0x55c48487030036 0x254200dc0050062 0x1400d88fd0e2a 0x6e2768074800b))) (q (q (w 0x128c3e2813f0ac9 0x2ed4626808909ea 0x1ffc0c5849316a2 0x2f043bd825b166e) (w 0xdc4074817b17c6 0x1c05c40238396 0xf9408b85470ca2 0x5543ce81490192)) (q (w 0x1e2838c7f030a 0x260c05e802310ba 0xcb40be804e8047 0x260c011883d09be) (w 0x2ffc699859102b2 0x1af400280311302 0x8e002893f0a9e 0xdc013c0811281))))))) (q (q (q (q (q (q (w 0xc401189690053 0x1446a86bd000a 0x26041cf893e8047 0x140188023130a) (w 0x23c2002c005129e 0x1447388ef02ae 0xc6c0728544800b 0x11fc18740238b5e)) (q (w 0x207412d86d1030e 0x1b440c8c9f0522 0xbe00e89090036 0x13741ee8cd30955) (w 0x83401f82af01ea 0x20640a0881d04ce 0x1dcc3b887a90f02 0x13e45eb8197122a))) (q (q (w 0x18dc312868509ea 0x19ac10b8a9b1806 0x50c0bd837112ea 0x7448485d101d2) (w 0xa440704035930e 0x1dec40c814117c6 0x242401a87ff0f12 0x28a01ac987003a)) (q (w 0x292022c47708c2 0x11427d807908f2 0x1b4440e826f020a 0xc1c07189ab002e) (w 0x2a6c60186370d0a 0x1e1c3b889a50e4a 0xbc41f806d0f02 0xdc401a885f0036)))) (q (q (q (w 0x25d44c3801d1212 0x62c40c881c802f 0xf43ff89190f12 0xe941b88a9b0e0a) (w 0x19fc34b86bd0bfa 0x10c17e81808037 0xdec27a885f18fe 0x24240b1854d120a)) (q (w 0x56c11080170036 0x234002896b0006 0x8c34d402f8062 0xbc3fc89970d3e) (w 0x58c030883f09be 0x19fc32b801b1212 0x2f4110896b002e 0x56c00285fd0006))) (q (q (w 0x2344a08031011a 0x142fe808d004e 0x51a00bc0310d7a 0x25402389270202) (w 0x72c2e88575015e 0x34cc49c401b86e2 0x1400d896b12da 0x261a00dc031002e)) (q (w 0x26ec61b4023824a 0x2422013c1cb06f6 0x6c011801d00e2 0xc435e80290062) (w 0x228a00dc0050bfa 0x175c27b809102be 0x8940e38b8f132e 0x2ad43c08783094e))))) (q (q (q (q (w 0x19ac07481e702f6 0x195c13583710cfe 0x740038858803b 0x25ac49c88390b22) (w 0x1a5c2fe8003017a 0x19fc04a85df05ee 0x5c002826b0036 0x142fe80290062)) (q (w 0x452003c0310d7a 0x193432983c10632 0x5540a480c90172 0x141c0c480bd028a) (w 0x46c4b5401d98fe 0x3ac2af402f9202 0x19ac5098cb5013a 0x127c25540358ba2))) (q (q (w 0x15402c83df0012 0x42400f802a807b 0xd43a787a7007a 0x16c43c987990e8e) (w 0x1a6c3b187610e22 0xddc32b80030452 0x19fc0e588d106f2 0x334c63f850712ea)) (q (w 0x217c00e883f09be 0x5c2ba85d1004e 0x142fe89091282 0x7601880070036) (w 0x1f9c3ec8a1300ed 0x19ac42f8507003a 0x15d42e880270396 0x7600b8031000a)))) (q (q (q (w 0x124c02f80ab13a1 0x96c189864f101e 0xf9404d81170a8e 0x31fc17e80890192) (w 0x23ec42685910a0e 0x15d4013801d0236 0x5c33585fd0ba2 0x1c002801b0d2e)) (q (w 0xa401740178062 0x1af400285fd002e 0x2544003c0070062 0x254200dc08d002f) (w 0x8433f809507de 0x6e00280070036 0x5c2c88ae511f9 0x24d400d80070062))) (q (q (w 0x36c0424007800e 0x61442f401782aa 0x6e07180e90466 0x31c00480570215) (w 0x39c31b80910ec2 0x1dc44cb872d059e 0x1e0c3c281cf03a2 0x195c1d68ab50f02)) (q (w 0x19b40bf84a704de 0xdbc00b885e8013 0xabc40e801b0012 0x141411089750006) (w 0x17f408f802312d6 0x1c4c4822d000a 0x192c32780408007 0x8844ed8b3316fe)))))) (q (q (q (q (q (w 0x265c22540098a0a 0x31f45d887830c6e 0x173c0584017865a 0x2e1440e84750b5e) (w 0x45c01f841b0a8e 0xbf45af818107ca 0x5c1b2836f10be 0xc41f806d065a)) (q (w 0x8c282822102b6 0x19b400285fd023e 0x24071822d12d6 0x222001c0071312) (w 0x3409c8c7b016e 0x58c030838d0266 0x2400189090dde 0x26241168505023e))) (q (q (w 0x56c00285fd1282 0x2344a8800712be 0x262bf81e68007 0x20744628aa10255) (w 0x6401c818f19a6 0x24484400d8dde 0x364c480e9001a 0x8fc0b5879d0021)) (q (w 0x141417e8089030a 0xc7402e401198fe 0x1e042a586b70c9e 0x20fc52680990b5e) (w 0x22406483e50022 0x31fc17e827f1212 0x8c006885f071a 0x153c0e58575023e)))) (q (q (q (w 0x26244a085050142 0x1c4af8003017a 0x364a880050bfa 0xeb419581eb0f01) (w 0x6bc044401184d6 0xbf40f7813309e6 0x2200bc1130152 0x2601b896f0396)) (q (w 0x151c32880010b99 0x52406483e5022e 0x31fc2c881550f3a 0x25140c285070806) (w 0x243400488630bfa 0x14001800d0236 0x20a00cc031000e 0x4940448a4d0192))) (q (q (w 0xbf46998c7f0b22 0x243400488630a0e 0x14001800d0236 0x1c00c88430062) (w 0x24e2004c007128a 0xd3c0b880118022 0x17f437380370aca 0x4200cc50500fe)) (q (w 0x640098505006e 0x5842b980bf06ca 0xc4004839f017a 0x5c0028003001a) (w 0x1b9c01b80030032 0x1fc00285fd015a 0x2fc1b285730a0a 0xc41cf80bd02c2))))) (q (q (q (q (w 0xe7c47d8009001a 0x34018811b0012 0xc00389548007 0xc3738902800f) (w 0xe0068031000e 0x1e001808d11e1 0x1eec4798d3311e1 0x9ac00188e706ea)) (q (w 0x260bd8007000a 0x239c47a839f11e1 0x26c015400d8006 0x141c63f88f11a66) (w 0x15d413580091096 0x23a42e88669000e 0x17f447386bd0102 0x16002800d0006))) (q (q (w 0x1446e811b11e1 0xc471800311ce 0x21ca001c00311ca 0x124467981fb00ca) (w 0x250401889810b1a 0x160ad80030242 0x1e001812112a1 0x30408380d90111)) (q (w 0x26001816500de 0x2422002c005000d 0xb41034007811a 0x75406b82e315ba) (w 0x56c060898701a6 0xc0b2806f02d2 0xdd45c582e4801b 0x1f9c4d2854d06ca)))) (q (q (q (w 0xea008c0c114d6 0x250405b80dd0302 0x142fe816500de 0x234001816d0012) (w 0x20fc26f80111312 0x3434b865712d6 0x5b40048031011a 0x5940b4831b0262)) (q (w 0x4844a88003000a 0x3fc00340058006 0x16002800302d2 0x2622003c1870029) (w 0x264c08987001e 0x141c63f897905a1 0x163403e400d81ee 0xc09880491656))) (q (q (w 0x49c10a400f9282 0x12d45f085c50c9e 0xc07b80670962 0x3c4c340118a0e) (w 0x2401886bd1302 0x1e7c3c783ec8013 0x73440f860b086a 0x13e413c87e10fa6)) (q (w 0x1b243c087870d0a 0x9ac1ba8a45044a 0x3e2e885750cd2 0x3c42f80111281) (w 0x24a44b5898712be 0xb2443a800b0262 0x2600280090006 0xe5c04b80d317ed)))))))) (q (q (q (q (w 0x1a244af86e10702 0x2f400489871312 0x9418240098006 0x137c41f80118f8a) (w 0x42009c49109a6 0x28f4196883f19b6 0x2432b800b0026 0xc2c680b50922)) (q (w 0x16bc254869a8023 0xf9407185470216 0x2f1c679808900e6 0x4e27a81a517c2) (w 0x1d4c396899103f2 0x1e0c3c289a5132e 0x16c13483ad0f02 0x195c0058011103a))) (q (q (w 0x25ac33480090cfe 0x163400280030262 0x3442f40159282 0x2d400a800d86ea) (w 0x5600189410b1a 0x140018131000d 0x260400a8030800f 0x264400981f0802b)) (q (w 0x26944cb87530e5a 0x1e043c187850aa2 0x16c13483ad044a 0x195c0058011103a) (w 0x260433480090cfe 0x25ac00a89410ae6 0xc400280030262 0x260401880b5001a)))) (q (q (q (w 0xc00a89410ae6 0x2314026874e801b 0xc42838007103a 0x3dc5bd82e5038a) (w 0x15d43dd885f06ca 0x19fc006826b001e 0x21d400580050182 0x25ac49480090592)) (q (w 0x642006c0030262 0x163424888cd09b2 0xc09a86eb02ee 0xc44a086eb0096) (w 0x344c483a51302 0x4ac0e28d26801f 0x440e8097118a 0x12a441f81490f8a))) (q (q (w 0x17f406084d309be 0x14098896b0aea 0x14145e3872d0ea6 0x28ca008c0031282) (w 0xc6c12087b302a6 0x2cc05c8069103a 0x2f40a4814f0002 0x15d42fe800b0182)) (w 0x14001813112d6 0xc0c9003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,402935532579413557142939271863564182757434),(1,182),(2,40),(3,68010268563477263352586385),(4,136353871265857),(5,12281454625),(6,136353871290433),(7,136353871167553),(8,8539525867519091611704816420233247),(24,224),(25,138555177050236),(49,12953526455),(68,9798992004),(76,11806479219254303727645),(92,1098981675118133396),(94,245),(96,1499315),(97,139104865755329),(100,1351813),(101,136901949841558),(102,9002839870917682839700),(104,9408960997608574615735),(106,74962403673992876390539398),(107,101167352111254),(109,10537312389),(118,1117010918040322078),(120,106115624263830),(121,106115221569709),(126,1148536114828992671),(129,101167352094877),(131,101167016419461),(140,208915598630972),(142,12953575607),(152,1892535),(155,101167352037526),(158,16711622839),(171,16712081633),(236,77380661294714143680905388),(237,105015642783903),(244,1035923583015108649),(298,792336938111085706143752126505),(373,42373807876993154327371829779601997865),(489,9408807852129016660127),(549,1711436586065338397),(678,14093884498193834369086),(924,3416349),(927,3547421),(937,3449129),(989,314474553079777614144353992736),(1082,876598),(1092,37783212016539602115731488),(1122,10920981455571303841809),(1169,11806425149670160670752),(1189,2194621922925911223719463556997246591612496477750804234244),(1227,3416445),(1234,3383679),(1252,16711860408),(1255,139104932864184),(1289,3383655),(1318,4612194984563271082013),(1390,1117010917370028164),(1415,9445818464106471563440),(1430,1076461478293684399),(1441,10470203527),(1454,14020088509750529499195),(1507,999917328266616967),(1520,122060220588179),(1535,16711753912),(1626,124826276857169123925016614),(1641,16644276245),(1735,1121530462734917815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x18b4319810f1295 0x112c09681190b62 0x334c41f832d149a 0x444448b5d0002) (w 0x2f1c5f08089003e 0xb2443a800b1282 0x15d400489290cae 0x14098896b001e)) (q (w 0x262400180310a0a 0x1ce43c08a13001a 0x1e143a98783132e 0xc00482550003) (w 0x46002800f04d6 0x71400388c51039 0x217c07e839907a6 0x9543c287530022))) (q (q (w 0x15d4004826b0182 0x14098896b001e 0x262400180310a0a 0x36c05c4007801a) (w 0x22418d883f0192 0x2f1c5f089230132 0x30405e89410002 0x14004800f0016)) (q (w 0x262400180310a0a 0x3dc1754001801a 0x1c1b2800110be 0x344c480310a0a) (w 0xc00281310182 0x7a40818b428003 0x32c09b80d703b6 0x4c405e80f7019a)))) (q (q (q (w 0x1e001813d000a 0x4f40ab8bff127d 0x2600080310006 0x2ffc1ba87bb1271) (w 0x4f401889cf0066 0x24002826b0002 0x251400181310016 0x4f401880d117fe)) (q (w 0x1c42980010006 0xc000813d17fe 0x2722003c9510003 0xc003813d0002) (w 0x1c0c58789408003 0x1532003c0011212 0x269465a812d02a2 0x1a7c3f987e70e7e))) (q (q (w 0x137c00389810aea 0x91c669883f02e6 0x7a4083831b165a 0x71432b867f01aa) (w 0xb8c4c380f915ba 0x47403180c301e2 0x24244b5895110be 0x4c406080bd0062)) (q (w 0x1600080050006 0xc4377850503b1 0x242403180f31312 0x400180c112a2) (w 0x3b44a84005800a 0x400182c91212 0x23ea002c0050296 0x4002813d17fe))))) (q (w 0x363c01840018006 0xc0008005017a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h42 h44 h64 h76 h106 h114 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u42 (R u12 Z2227 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2236 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2238 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2239 12) 42) 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3896,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,Z1811,Z2863⟩,⟨⟨Z288,(R Z3997 u43 43),Z288,Z288⟩,Z1222,Z2045,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z570 12),Z4072,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1441 u76 76),Z2412,Z3309⟩,⟨⟨Z805,(R Z4162 u60 60),Z805,Z805⟩,Z1580,Z2679,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3917,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),Z2911⟩,⟨⟨(R Z352 u69 69),Z4016,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R Z3182 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1506,Z2465,Z3378⟩,⟨(R u85 (R u65 Z873 65) 85),Z1603,(R u37 (R u21 Z2710 21) 37),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u101 Z1933 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,(R u101 Z2307 101),(R Z3232 u64 64)⟩,⟨⟨Z718,(R (R Z4111 u36 36) u60 60),Z718,Z718⟩,Z1533,(R u114 Z2579 114),Z3460⟩,⟨(R u114 Z929 114),Z1654,Z2794,Z3789⟩⟩,⟨⟨⟨Z177,Z3979,Z177,Z177⟩,Z1191,(R u37 Z1973 37),(R u121 Z2976 121)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4052,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1384,(R Z2353 u48 48),Z3293⟩,⟨⟨Z762,(R Z4139 u48 48),Z762,Z762⟩,Z1551,Z2620,Z3524⟩,⟨Z980,(R u114 Z1750 114),Z2838,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,Z1848,(R Z2883 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4003,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,Z2049,(R u121 Z3132 121)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z4076 u60 60),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1446 u76 76),Z2416,Z3317⟩,⟨⟨Z813,(R Z4166 u60 60),Z813,Z813⟩,Z1586,Z2683,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3944,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R u57 Z2917 57)⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,Z1282,(R u44 (R u42 Z2130 42) 44),Z3193⟩,⟨⟨(R Z670 u69 69),(R Z4097 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,Z2475,Z3432⟩,⟨Z897,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z465,(R Z4038 u36 36),Z465,Z465⟩,Z1341,(R u101 Z2316 101),(R Z3236 u64 64)⟩,⟨⟨Z723,(R Z4126 u43 43),Z723,Z723⟩,Z1539,(R u114 Z2591 114),Z3491⟩,⟨Z943,Z1658,(R u114 Z2798 114),Z3817⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3983,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1199,(R u101 Z1995 101),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z518 12),Z4058,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1392 u123 123),Z2369,Z3297⟩,⟨⟨Z773,Z4150,Z773,Z773⟩,Z1556,(R Z2641 u123 123),Z3566⟩,⟨Z985,(R Z1760 u106 106),Z2842,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,(R Z1865 u108 108),Z2888⟩,⟨⟨(R Z323 u5 5),Z4008,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1234,Z2054,(R u121 Z3144 121)⟩,⟨⟨Z621,(R Z4080 u36 36),Z621,Z621⟩,(R u85 Z1482 85),Z2421,Z3325⟩,⟨(R Z824 u76 76),Z1592,(R u114 Z2687 114),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),Z1905,(R u57 Z2922 57)⟩,⟨⟨Z405,(R Z4025 u48 48),Z405,Z405⟩,(R Z1311 u28 28),(R (R Z2219 u108 108) u123 123),Z3205⟩,⟨⟨Z700,Z4101,Z700,Z700⟩,Z1518,(R Z2483 u108 108),Z3437⟩,⟨Z921,Z1635,Z2767,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3968,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4044,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R Z1365 u28 28),Z2325,Z3252⟩,⟨⟨Z740,(R (R Z4130 u43 43) u60 60),Z740,Z740⟩,Z1543,Z2601,Z3509⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),Z2811,Z3828⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3987,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1213,(R u101 Z2000 101),Z3096⟩,⟨⟨Z554,(R Z4062 u60 60),Z554,Z554⟩,Z1424,(R Z2377 u106 106),Z3301⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1560,(R Z2646 u123 123),Z3572⟩,⟨(R Z1010 u28 28),Z1797,Z2852,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R Z1869 u108 108),Z2906⟩,⟨⟨Z335,(R Z4012 u60 60),Z335,Z335⟩,(R u57 Z1245 57),Z2060,Z3178⟩,⟨⟨Z647,(R Z4086 u48 48),Z647,Z647⟩,Z1496,Z2427,Z3337⟩,⟨(R u21 (R u1 Z847 1) 21),Z1598,Z2691,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1325,Z2276,Z3209⟩,⟨⟨Z709,(R Z4107 u36 36),Z709,Z709⟩,Z1527,(R Z2487 u108 108),Z3452⟩,⟨(R u114 Z925 114),Z1644,(R u114 Z2790 114),Z3763⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3974,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1180,(R u37 Z1960 37),(R u57 Z2953 57)⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,Z1372,Z2339,(R Z3262 u123 123)⟩,⟨⟨Z751,(R Z4135 u48 48),Z751,Z751⟩,Z1547,Z2615,Z3517⟩,⟨Z970,(R u101 (R u65 Z1703 65) 101),Z2815,Z3833⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,Z1217,Z2027,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z558,Z4066,Z558,Z558⟩,Z1431,Z2402,Z3305⟩,⟨⟨(R u12 Z782 12),Z4158,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1571,(R u114 Z2675 114),Z3578⟩,⟨(R Z1015 u28 28),Z1801,Z2856,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3897,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1026,Z1813,Z2875⟩,⟨⟨Z291,(R Z3998 u43 43),Z291,Z291⟩,Z1223,Z2046,(R u57 Z3112 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4073,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1443 u76 76),Z2413,Z3310⟩,⟨⟨Z806,Z4163,Z806,Z806⟩,Z1583,Z2680,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u57 Z2914 57)⟩,⟨⟨Z378,Z4017,Z378,Z378⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z3183⟩,⟨⟨(R Z666 u69 69),Z4093,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z2469,Z3384⟩,⟨(R u85 (R u65 Z875 65) 85),Z1604,(R u37 (R u21 Z2716 21) 37),Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1934 101),(R u121 Z2932 121)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1338,(R u101 Z2310 101),(R Z3233 u64 64)⟩,⟨⟨Z719,(R Z4112 u36 36),Z719,Z719⟩,Z1536,(R u114 Z2588 114),Z3465⟩,⟨Z930,Z1655,Z2795,Z3792⟩⟩,⟨⟨⟨Z180,Z3980,Z180,Z180⟩,Z1193,(R u101 Z1985 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z512,(R Z4053 u36 36),Z512,Z512⟩,(R Z1389 u123 123),Z2358,Z3294⟩,⟨⟨Z764,(R Z4140 u48 48),Z764,Z764⟩,Z1552,Z2626,Z3525⟩,⟨Z981,Z1751,Z2839,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,Z1850,(R Z2884 u64 64)⟩,⟨⟨Z305,Z4004,Z305,Z305⟩,Z1230,Z2050,(R u121 Z3137 121)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4077,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u21 Z1461 21),Z2417,Z3318⟩,⟨⟨Z818,Z4167,Z818,Z818⟩,Z1588,(R u114 Z2684 114),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z2918 57)⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,Z1288,(R u42 Z2142 42),Z3199⟩,⟨⟨Z671,(R Z4098 u60 60),Z671,Z671⟩,Z1515,Z2477,Z3433⟩,⟨(R Z906 u50 50),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R u42 Z469 42),(R Z4040 u43 43),(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1362 u28 28),(R u101 Z2317 101),Z3239⟩,⟨⟨Z724,(R Z4127 u43 43),Z724,Z724⟩,Z1540,(R u114 Z2592 114),Z3495⟩,⟨Z945,Z1659,Z2799,Z3823⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3984,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1200,(R u101 Z1996 101),(R u57 Z3012 57)⟩,⟨⟨(R u12 Z520 12),Z4059,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1393 u123 123),Z2370,Z3298⟩,⟨⟨Z774,(R Z4151 u60 60),Z774,Z774⟩,Z1557,(R Z2642 u123 123),Z3568⟩,⟨Z988,Z1765,Z2849,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3906 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1866 u108 108),Z2893⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,Z1235,Z2055,(R u121 Z3150 121)⟩,⟨⟨Z622,(R Z4083 u43 43),Z622,Z622⟩,(R u85 Z1488 85),Z2424,Z3327⟩,⟨Z830,Z1595,(R u114 Z2688 114),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3949 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1312 u28 28),(R (R Z2220 u108 108) u123 123),Z3206⟩,⟨⟨Z701,Z4102,Z701,Z701⟩,Z1519,(R Z2484 u108 108),Z3439⟩,⟨(R u114 Z922 114),Z1636,Z2768,Z3746⟩⟩,⟨⟨⟨Z141,(R Z3969 u36 36),Z141,Z141⟩,(R u85 Z1169 85),Z1957,(R u121 Z2944 121)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4045,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R Z1366 u28 28),Z2329,(R Z3258 u123 123)⟩,⟨⟨Z745,(R Z4131 u43 43),Z745,Z745⟩,Z1544,Z2607,Z3510⟩,⟨Z959,(R u37 (R u1 Z1678 1) 37),Z2812,Z3829⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,Z1214,Z2009,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1425,(R Z2380 u106 106),Z3302⟩,⟨⟨(R u12 Z778 12),Z4155,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1562,Z2647,Z3574⟩,⟨(R Z1011 u28 28),Z1798,Z2853,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R Z1870 u108 108),Z2908⟩,⟨⟨Z336,Z4013,Z336,Z336⟩,(R u57 Z1248 57),Z2064,(R Z3179 u64 64)⟩,⟨⟨Z648,Z4089,Z648,Z648⟩,Z1500,Z2428,Z3339⟩,⟨(R u21 (R u1 Z849 1) 21),Z1599,Z2692,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),(R Z4031 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1328,(R u37 Z2278 37),Z3210⟩,⟨⟨Z711,(R Z4108 u36 36),Z711,Z711⟩,Z1529,Z2488,Z3454⟩,⟨Z926,Z1646,(R u114 Z2791 114),Z3784⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3975,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1182,(R u37 Z1961 37),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z502,Z4049,Z502,Z502⟩,Z1373,(R u42 Z2346 42),(R Z3263 u123 123)⟩,⟨⟨Z755,(R Z4136 u48 48),Z755,Z755⟩,Z1548,Z2616,Z3519⟩,⟨Z971,(R u101 (R u65 Z1704 65) 101),Z2823,Z3835⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,Z2042,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z559 u76 76),(R Z4067 u36 36),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1433,(R (R Z2404 u43 43) u48 48),Z3306⟩,⟨⟨(R u12 Z783 12),Z4159,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1572,(R u114 Z2676 114),Z3579⟩,⟨Z1017,Z1808,Z2858,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3899,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1029,Z1814,(R Z2880 u64 64)⟩,⟨⟨Z293,(R Z3999 u48 48),Z293,Z293⟩,Z1224,Z2047,(R u57 Z3117 57)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4074,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1444 u76 76),Z2414,Z3312⟩,⟨⟨Z807,Z4164,Z807,Z807⟩,Z1584,Z2681,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3942,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u57 Z2915 57)⟩,⟨⟨Z379,Z4018,Z379,Z379⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R Z3184 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4095,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2470,Z3395⟩,⟨Z883,Z1606,(R u37 (R u21 Z2720 21) 37),Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1935 101),(R u121 Z2933 121)⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,Z1339,(R u101 Z2311 101),(R Z3234 u64 64)⟩,⟨⟨Z720,(R Z4113 u36 36),Z720,Z720⟩,Z1537,(R u114 Z2589 114),Z3467⟩,⟨Z936,Z1656,(R u114 Z2796 114),Z3810⟩⟩,⟨⟨⟨Z183,Z3981,Z183,Z183⟩,Z1195,(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z513 12),(R Z4055 u43 43),(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1390 u123 123),Z2359,Z3295⟩,⟨⟨Z767,Z4148,Z767,Z767⟩,Z1553,Z2630,Z3563⟩,⟨Z982,(R u114 Z1754 114),Z2840,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,Z1851,(R Z2885 u64 64)⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,Z1231,Z2051,(R u121 Z3138 121)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,(R u85 Z1475 85),Z2418,Z3321⟩,⟨Z819,Z1589,(R u114 Z2685 114),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨⟨Z403,(R Z4022 u36 36),Z403,Z403⟩,(R Z1309 u28 28),Z2211,Z3200⟩,⟨⟨Z694,Z4099,Z694,Z694⟩,Z1516,Z2481,Z3434⟩,⟨(R Z908 u50 50),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3966,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z471 12),(R Z4041 u48 48),(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1363 u28 28),(R u101 Z2320 101),Z3240⟩,⟨⟨Z736,(R Z4128 u43 43),Z736,Z736⟩,Z1541,(R u114 Z2593 114),Z3501⟩,⟨Z946,(R u37 (R u1 Z1666 1) 37),Z2803,Z3826⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3985,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1201,(R u101 Z1997 101),(R u57 Z3014 57)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,Z1421,Z2371,Z3299⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,Z1558,(R Z2644 u123 123),Z3569⟩,⟨Z989,(R (R Z1787 u36 36) u43 43),Z2850,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3908 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z1867,Z2899⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,(R u57 Z1239 57),Z2056,Z3155⟩,⟨⟨(R Z643 u5 5),(R Z4084 u43 43),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1490 85),Z2425,Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),Z1596,(R u114 Z2689 114),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3951 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z429,Z4028,Z429,Z429⟩,(R Z1314 u28 28),(R (R Z2221 u108 108) u123 123),Z3207⟩,⟨⟨Z705,(R (R Z4104 u36 36) u43 43),Z705,Z705⟩,Z1520,Z2485,Z3446⟩,⟨Z923,Z1638,(R Z2776 u50 50),Z3752⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z3971 u43 43),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1170 85),Z1958,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u42 Z478 42),Z4046,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1369,(R u42 Z2335 42),(R Z3259 u123 123)⟩,⟨⟨Z747,(R Z4132 u43 43),Z747,Z747⟩,Z1545,Z2612,Z3512⟩,⟨Z967,(R u101 (R u65 Z1692 65) 101),Z2813,Z3830⟩⟩,⟨⟨⟨Z258,Z3989,Z258,Z258⟩,Z1215,Z2011,(R Z3100 u123 123)⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,Z1427,Z2382,Z3303⟩,⟨⟨Z779,(R Z4156 u60 60),Z779,Z779⟩,Z1563,Z2654,Z3575⟩,⟨(R Z1013 u28 28),Z1799,Z2854,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3915 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1878 37),Z2909⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,(R u57 Z1251 57),(R u57 (R u42 Z2070 42) 57),(R Z3180 u64 64)⟩,⟨⟨Z654,Z4090,Z654,Z654⟩,Z1501,Z2432,Z3341⟩,⟨(R u85 (R u65 Z862 65) 85),Z1600,Z2693,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1335,Z2299,Z3211⟩,⟨⟨Z714,(R Z4109 u36 36),Z714,Z714⟩,Z1530,(R u121 (R u114 Z2516 114) 121),Z3456⟩,⟨(R u114 Z927 114),Z1651,(R u114 Z2792 114),Z3786⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3977,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1187,(R u37 Z1969 37),(R u121 Z2973 121)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4050,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1375,(R u42 Z2347 42),Z3291⟩,⟨⟨Z756,(R Z4137 u48 48),Z756,Z756⟩,Z1549,Z2618,Z3521⟩,⟨Z972,Z1712,Z2824,Z3841⟩⟩,⟨⟨⟨Z284,(R Z3993 u36 36),Z284,Z284⟩,Z1219,Z2043,Z3105⟩,⟨⟨(R Z560 u76 76),(R Z4069 u43 43),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1435,Z2409,Z3307⟩,⟨⟨(R u12 Z789 12),Z4160,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1573,(R u114 Z2677 114),Z3602⟩,⟨Z1018,Z1809,Z2859,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3900,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1036,Z1845,(R Z2881 u64 64)⟩,⟨⟨(R Z297 u69 69),(R Z4000 u48 48),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1226,Z2048,(R u57 Z3118 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4075,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1445 u76 76),Z2415,Z3314⟩,⟨⟨Z812,(R Z4165 u60 60),Z812,Z812⟩,Z1585,Z2682,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3943,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u57 Z2916 57)⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,(R u121 Z1277 121),(R Z2112 u106 106),Z3192⟩,⟨⟨(R Z669 u69 69),Z4096,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2471,Z3401⟩,⟨Z894,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4037,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,Z1340,(R u101 Z2313 101),(R Z3235 u64 64)⟩,⟨⟨Z721,(R (R Z4124 u43 43) u48 48),Z721,Z721⟩,Z1538,(R u114 Z2590 114),Z3488⟩,⟨Z941,Z1657,(R u114 Z2797 114),Z3816⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z1197,(R u101 Z1987 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u12 Z515 12),(R Z4056 u48 48),(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1391 u123 123),Z2365,Z3296⟩,⟨⟨Z770,Z4149,Z770,Z770⟩,Z1554,Z2639,Z3564⟩,⟨Z983,(R u114 Z1757 114),Z2841,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3904,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1040,Z1854,Z2887⟩,⟨⟨Z309,Z4007,Z309,Z309⟩,Z1233,Z2052,(R u121 Z3143 121)⟩,⟨⟨Z619,(R Z4079 u36 36),Z619,Z619⟩,(R u85 Z1481 85),Z2420,Z3322⟩,⟨Z823,Z1591,(R u114 Z2686 114),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨Z404,(R Z4024 u43 43),Z404,Z404⟩,(R Z1310 u28 28),(R (R Z2217 u108 108) u123 123),Z3204⟩,⟨⟨Z697,Z4100,Z697,Z697⟩,Z1517,(R Z2482 u108 108),Z3436⟩,⟨Z920,(R (R Z1632 u28 28) u64 64),Z2753,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3967,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4043,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,(R Z1364 u28 28),(R u101 Z2322 101),Z3245⟩,⟨⟨Z737,(R Z4129 u43 43),Z737,Z737⟩,Z1542,Z2594,Z3508⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),Z2806,Z3827⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3986,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1202,(R u101 Z1998 101),Z3091⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,Z1422,Z2375,Z3300⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,Z1559,(R Z2645 u123 123),Z3570⟩,⟨Z990,Z1796,Z2851,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3909 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R Z1868 u108 108),Z2901⟩,⟨⟨Z334,(R Z4011 u60 60),Z334,Z334⟩,(R u57 Z1242 57),Z2057,Z3158⟩,⟨⟨Z645,(R Z4085 u48 48),Z645,Z645⟩,(R u85 Z1493 85),Z2426,Z3331⟩,⟨(R u21 (R u1 Z842 1) 21),Z1597,Z2690,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3952 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1316,(R Z2222 u123 123),Z3208⟩,⟨⟨Z707,(R (R Z4105 u36 36) u48 48),Z707,Z707⟩,Z1525,(R Z2486 u108 108),Z3447⟩,⟨(R u114 Z924 114),Z1641,(R Z2778 u50 50),Z3756⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3972 u48 48),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u42 Z479 42),(R Z4047 u60 60),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1370,(R u42 Z2336 42),(R Z3260 u123 123)⟩,⟨⟨Z749,(R Z4134 u48 48),Z749,Z749⟩,Z1546,Z2613,Z3515⟩,⟨Z969,(R u101 (R u65 Z1698 65) 101),Z2814,Z3832⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z1216,Z2021,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1429,Z2398,Z3304⟩,⟨⟨Z780,(R Z4157 u60 60),Z780,Z780⟩,Z1566,(R u114 Z2674 114),Z3577⟩,⟨(R Z1014 u28 28),Z1800,Z2855,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1882 37),Z2910⟩,⟨⟨(R Z349 u69 69),Z4015,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),(R u57 (R u42 Z2074 42) 57),(R Z3181 u64 64)⟩,⟨⟨Z660,Z4091,Z660,Z660⟩,Z1504,Z2464,Z3357⟩,⟨(R u85 (R u65 Z868 65) 85),Z1602,Z2698,Z3665⟩⟩,⟨⟨⟨Z87,(R Z3958 u60 60),Z87,Z87⟩,Z1128,(R u101 Z1932 101),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z449 65),Z4033,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1336,(R u101 Z2304 101),Z3231⟩,⟨⟨Z715,(R Z4110 u36 36),Z715,Z715⟩,Z1532,(R u114 Z2573 114),Z3458⟩,⟨(R u114 Z928 114),Z1653,Z2793,Z3787⟩⟩,⟨⟨⟨Z174,(R Z3978 u60 60),Z174,Z174⟩,Z1189,(R u37 Z1972 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4051,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1379,(R u42 Z2348 42),Z3292⟩,⟨⟨Z761,(R (R Z4138 u48 48) u60 60),Z761,Z761⟩,Z1550,Z2619,Z3522⟩,⟨Z979,(R (R Z1735 u36 36) u50 50),Z2837,Z3854⟩⟩,⟨⟨⟨Z287,(R Z3994 u36 36),Z287,Z287⟩,Z1221,Z2044,(R u57 Z3106 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4070 u48 48),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1438,Z2411,Z3308⟩,⟨⟨(R u12 Z794 12),Z4161,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1574,Z2678,Z3608⟩,⟨Z1021,Z1810,Z2860,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
