import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2607066 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560262142083443753096) (lf 1859763) (lf 9518817198302440767492)) (node (lf 85837127663781805736280084) (lf 103366625961301253300994070) (lf 141304291786976) (lf 85837127663781805736280084)) (node (lf 12819243183) (lf 53332690001999) (lf 3457383) (lf 12819243183)) (node (lf 69823350956091) (lf 909419) (lf 11274813480) (lf 69823350956091))) (node (node (lf 4764917767) (lf 6376005711) (lf 8523800679) (lf 4764917767)) (node (lf 53330676293657) (lf 66526963769431) (lf 3227927) (lf 53330676293657)) (node (lf 1080961229026328720) (lf 123710025097375) (lf 3219847) (lf 1080961229026328720)) (node (lf 1630403) (lf 9298240007368015970476) (lf 15033172032) (lf 1630403))) (node (node (lf 7674566190327676371080) (lf 123709085556937) (lf 2072701) (lf 7674566190327676371080)) (node (lf 1368103) (lf 123159866687700) (lf 3375433) (lf 1368103)) (node (lf 12752142502) (lf 1099008067021586628) (lf 286744) (lf 12752142502)) (node (lf 47834058006599) (lf 62129722695729) (lf 126457259802696) (lf 47834058006599))) (node (node (lf 117110136348821) (lf 102762974726248130400632900) (lf 14093884496544902529118) (lf 117110136348821)) (node (lf 1044931881915941000) (lf 139103322218715) (lf 3473751) (lf 1044931881915941000)) (node (lf 16845873339) (lf 66528037642343) (lf 17046683672) (lf 16845873339)) (node (lf 99135754527523827993837576) (lf 1007735) (lf 15435915366) (lf 99135754527523827993837576)))) (node (node (node (lf 106662426886276) (lf 1695939) (lf 8121131093) (lf 106662426886276)) (node (lf 86441664369572614550798358) (lf 122610110881991) (lf 3195139) (lf 86441664369572614550798358)) (node (lf 16040452263) (lf 53332689936415) (lf 3482023) (lf 16040452263)) (node (lf 12819325087) (lf 1958123) (lf 131952670539816) (lf 12819325087))) (node (node (lf 891803995215036551) (lf 14966972615) (lf 2056315) (lf 891803995215036551)) (node (lf 319523) (lf 66526963769429) (lf 3522847) (lf 319523)) (node (lf 12550840499) (lf 140202699579551) (lf 3441021) (lf 12550840499)) (node (lf 46734412161093) (lf 62129856897071) (lf 16107044928) (lf 46734412161093))) (node (node (lf 10403094675) (lf 132505178546321) (lf 14020088509751603462204) (lf 10403094675)) (node (lf 127005338443943) (lf 1810525) (lf 3244363) (lf 127005338443943)) (node (lf 12752142502) (lf 1099008067021340836) (lf 548888) (lf 12752142502)) (node (lf 56630687948871) (lf 132507192107217) (lf 126458065109076) (lf 56630687948871))) (node (node (lf 47830433718291) (lf 102762974726248130400518164) (lf 14093884494345342271550) (lf 47830433718291)) (node (lf 1433773) (lf 139103053766813) (lf 3318163) (lf 1433773)) (node (lf 68723839311931) (lf 66528037642313) (lf 13087506460) (lf 68723839311931)) (node (lf 110514274869385) (lf 1007699) (lf 983147) (lf 110514274869385)))) (node (node (node (lf 10000343173) (lf 6241787981) (lf 16980549845) (lf 10000343173)) (node (lf 53328528793625) (lf 122060287959238) (lf 3293443) (lf 53328528793625)) (node (lf 62126769446959) (lf 69825364418591) (lf 3375481) (lf 62126769446959)) (node (lf 17114325151) (lf 68727060930605) (lf 126455917625396) (lf 17114325151))) (node (node (lf 110512261111943) (lf 1712209) (lf 8523833435) (lf 110512261111943)) (node (lf 11611218085) (lf 66526426865689) (lf 3326251) (lf 11611218085)) (node (lf 1482805) (lf 12986944728738332016672) (lf 3383707) (lf 1482805)) (node (lf 14295834821) (lf 132507192058063) (lf 14228676692) (lf 14295834821))) (node (node (lf 46730922074117) (lf 14430150867) (lf 139104127525053) (lf 46730922074117)) (node (lf 15503515783) (lf 53332555767837) (lf 3375445) (lf 15503515783)) (node (lf 8120606761) (lf 108203214755541699262988326) (lf 14362001432) (lf 8120606761)) (node (lf 113812943986823) (lf 9445818464107210014928) (lf 123159664394326) (lf 113812943986823))) (node (node (lf 47830836371475) (lf 9003002018649834406084) (lf 1153061709118423230) (lf 47830836371475)) (node (lf 12685025453) (lf 139103053717709) (lf 3473761) (lf 12685025453)) (node (lf 68723570745373) (lf 15638257865) (lf 126454307012636) (lf 68723570745373)) (node (lf 114912455598217) (lf 2056437) (lf 16912449656) (lf 114912455598217)))) (node (node (node (lf 13221666949) (lf 14832771277) (lf 16443416757) (lf 13221666949)) (node (lf 53328528777241) (lf 48934106603593) (lf 3547567) (lf 53328528777241)) (node (lf 132503030849705) (lf 123710025195679) (lf 3473785) (lf 132503030849705)) (node (lf 581699) (lf 139104396091597) (lf 1597504) (lf 581699))) (node (node (lf 900799099506311300) (lf 101553901283135817486237712) (lf 16980598971) (lf 900799099506311300)) (node (lf 99517413499013) (lf 66526426767385) (lf 3408193) (lf 99517413499013)) (node (lf 1098981675319574676) (lf 1859683) (lf 9664200720) (lf 1098981675319574676)) (node (lf 13758931077) (lf 132507191861423) (lf 1597560) (lf 13758931077))) (node (node (lf 99516339626131) (lf 14430134419) (lf 9445872513899808129212) (lf 99516339626131)) (node (lf 1044931881915957412) (lf 68725718556749) (lf 3539285) (lf 1044931881915957412)) (node (lf 8120705049) (lf 1044962122311188646) (lf 1925144) (lf 8120705049)) (node (lf 127008023109831) (lf 9445818463007429755056) (lf 14362280022) (lf 127008023109831))) (node (node (lf 17044376608787) (lf 9003002017000365523092) (lf 141304359002337) (lf 17044376608787)) (node (lf 3288719399) (lf 8265136760400524181660) (lf 3342691) (lf 3288719399)) (node (lf 139100905971885) (lf 16175145161) (lf 10604183582) (lf 139100905971885)) (node (lf 7969930299079227113608) (lf 2056419) (lf 7969930299079227113608) (lf 7969930299079227113608))))) (node (node (node (node (lf 1597573) (lf 12175328519692063703106) (lf 1728691) (lf 1597573)) (node (lf 85837127663781805736230924) (lf 103367511432038939215151126) (lf 141304157569248) (lf 85837127663781805736230924)) (node (lf 11879702671) (lf 69825498701911) (lf 3285391) (lf 11879702671)) (node (lf 69823350956079) (lf 876643) (lf 13087604776) (lf 69823350956079))) (node (node (lf 11208302727) (lf 7449731143) (lf 8523800663) (lf 11208302727)) (node (lf 53330676293649) (lf 53332287348761) (lf 3408153) (lf 53330676293649)) (node (lf 1466419) (lf 140202833862815) (lf 3375485) (lf 1466419)) (node (lf 1728707) (lf 1957999) (lf 15435874368) (lf 1728707))) (node (node (lf 7674638256168252833928) (lf 132505178579145) (lf 14020088513050675347548) (lf 7674638256168252833928)) (node (lf 10846892702916925472774) (lf 6376087579) (lf 3408201) (lf 10846892702916925472774)) (node (lf 1556658) (lf 1099008067021586596) (lf 11274616856) (lf 1556658)) (node (lf 56630151028807) (lf 13577312605488510992464) (lf 131954818023496) (lf 56630151028807))) (node (node (lf 117110136283269) (lf 102762089264516544363790356) (lf 14093884496544902529086) (lf 117110136283269)) (node (lf 876591) (lf 123709890977949) (lf 3490135) (lf 876591)) (node (lf 16845889723) (lf 62129454243913) (lf 86871887822876) (lf 16845889723)) (node (lf 99135754527527676485861384) (lf 974931) (lf 131956831289446) (lf 99135754527527676485861384)))) (node (node (node (lf 872488965) (lf 1794255) (lf 8121131061) (lf 872488965)) (node (lf 86441664369572614550765582) (lf 999917878962176198) (lf 3227907) (lf 86441664369572614550765582)) (node (lf 16040583343) (lf 69825498701855) (lf 3359091) (lf 16040583343)) (node (lf 17114325179) (lf 2056427) (lf 11275272232) (lf 17114325179))) (node (node (lf 1122313) (lf 16040714439) (lf 8523849851) (lf 1122313)) (node (lf 417827) (lf 53332287332377) (lf 3227943) (lf 417827)) (node (lf 12148170899) (lf 1843297) (lf 3506557) (lf 12148170899)) (node (lf 46734143692805) (lf 69826438291535) (lf 983104) (lf 46734143692805))) (node (node (lf 14161191059) (lf 132506252353681) (lf 139105067180221) (lf 14161191059)) (node (lf 11342766215) (lf 68725718605909) (lf 3293515) (lf 11342766215)) (node (lf 4362510377) (lf 61029808365639) (lf 1597464) (lf 4362510377)) (node (lf 56630687883271) (lf 141303419347177) (lf 15772319828) (lf 56630687883271))) (node (node (lf 17044108140551) (lf 117112149942421) (lf 140204578824383) (lf 17044108140551)) (node (lf 1532077) (lf 139103322218709) (lf 3375457) (lf 1532077)) (node (lf 35738221912093) (lf 66528037642281) (lf 116558702215196) (lf 35738221912093)) (node (lf 119311039013063) (lf 1007667) (lf 1925240) (lf 119311039013063)))) (node (node (node (lf 13221568645) (lf 5436448781) (lf 16980549813) (lf 13221568645)) (node (lf 53328528793617) (lf 122060220809414) (lf 3326211) (lf 53328528793617)) (node (lf 35737416605713) (lf 105785658223678075989245982) (lf 3408249) (lf 35737416605713)) (node (lf 1144019321196232862) (lf 16980517101) (lf 131953475846196) (lf 1144019321196232862))) (node (node (lf 92918464454789) (lf 62127843434569) (lf 8523833403) (lf 92918464454789)) (node (lf 99517145063557) (lf 66526963769417) (lf 3277107) (lf 99517145063557)) (node (lf 103915996881045) (lf 12986944727638820388896) (lf 3441023) (lf 103915996881045)) (node (lf 117111478853765) (lf 132507192058031) (lf 14362894422) (lf 117111478853765))) (node (node (lf 46731190509573) (lf 14698586323) (lf 9445872513900345131228) (lf 46731190509573)) (node (lf 1384489) (lf 68725987057741) (lf 3391829) (lf 1384489)) (node (lf 8120606745) (lf 131407143297191) (lf 15033171992) (lf 8120606745)) (node (lf 127008023060679) (lf 9445818464107210014896) (lf 126458199326806) (lf 127008023060679))) (node (node (lf 10256524826167014998022) (lf 8117540287063797563540) (lf 1153061708313116862) (lf 10256524826167014998022)) (node (lf 15906250925) (lf 121510330736797) (lf 3490145) (lf 15906250925)) (node (lf 103916399665309) (lf 15638257833) (lf 131951865233436) (lf 103916399665309)) (node (lf 119310502109321) (lf 2007267) (lf 17046683768) (lf 119310502109321)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 8523817079) (lf 13221798021)) (node (lf 53328528777233) (lf 66526426882133) (lf 3383707) (lf 53328528777233)) (node (lf 97318390276241) (lf 123710025162959) (lf 3506553) (lf 97318390276241)) (node (lf 680003) (lf 139104396091565) (lf 13422362688) (lf 680003))) (node (node (lf 42333143932933) (lf 123709085573321) (lf 17114816731) (lf 42333143932933)) (node (lf 12148121765) (lf 119311441764553) (lf 3522881) (lf 12148121765)) (node (lf 1098977826827436180) (lf 13060772241828601151522) (lf 9664659472) (lf 1098977826827436180)) (node (lf 14295801989) (lf 8855513644349823500462) (lf 16913031292) (lf 14295801989))) (node (node (lf 117110136283283) (lf 14698569875) (lf 9335178535360133824700) (lf 117110136283283)) (node (lf 8560081976655523119240) (lf 51132995575837) (lf 3359063) (lf 8560081976655523119240)) (node (lf 8120508441) (lf 1071984270166769830) (lf 16107044888) (lf 8120508441)) (node (lf 127008023044231) (lf 974965) (lf 15772418144) (lf 127008023044231))) (node (node (lf 32437673631771) (lf 9003002018649834291348) (lf 141304358904033) (lf 32437673631771)) (node (lf 7449468967) (lf 9298167940976811278492) (lf 3359079) (lf 7449468967)) (node (lf 139100905971869) (lf 16175145129) (lf 138549069316126) (lf 139100905971869)) (node (lf 8560226109437932765320) (lf 2056403) (lf 8560226109437932765320) (lf 8560226109437932765320))))) (node (node (node (node (lf 1597575) (lf 1695949) (lf 1126034062429536434) (lf 1597575)) (node (lf 52228882915351) (lf 103367511405016791359471638) (lf 3162371) (lf 52228882915351)) (node (lf 16040468655) (lf 53332690001951) (lf 3441009) (lf 16040468655)) (node (lf 69823350956063) (lf 1007723) (lf 117659019165736) (lf 69823350956063))) (node (node (lf 13355786375) (lf 7449862223) (lf 7986798679) (lf 13355786375)) (node (lf 88521290514576) (lf 66526426882121) (lf 3522841) (lf 88521290514576)) (node (lf 11289668610479358230546) (lf 140202699612375) (lf 3391869) (lf 11289668610479358230546)) (node (lf 1859779) (lf 69826572574823) (lf 876608) (lf 1859779))) (node (node (lf 1543675923) (lf 132506252353741) (lf 14020088513050675216444) (lf 1543675923)) (node (lf 11745435815) (lf 14967087323) (lf 3162443) (lf 11745435815)) (node (lf 1458342) (lf 1062977070576468132) (lf 12080021528) (lf 1458342)) (node (lf 56630687899719) (lf 13577312605488510992432) (lf 13422755912) (lf 56630687899719))) (node (node (lf 954848892909928580) (lf 102762974726248130400632852) (lf 14093884496544902398014) (lf 954848892909928580)) (node (lf 876603) (lf 139103053766869) (lf 3539287) (lf 876603)) (node (lf 9224227824150620029082) (lf 66527500755017) (lf 92369446043676) (lf 9224227824150620029082)) (node (lf 114912455614661) (lf 974899) (lf 15436021862) (lf 114912455614661)))) (node (node (node (lf 4630585349) (lf 1794243) (lf 8389566549) (lf 4630585349)) (node (lf 53328528793629) (lf 122060287959250) (lf 3252619) (lf 53328528793629)) (node (lf 1450033) (lf 52232909938719) (lf 3391859) (lf 1450033)) (node (lf 12819226783) (lf 1941613) (lf 139649252048936) (lf 12819226783))) (node (node (lf 40133852209159) (lf 16040845519) (lf 8389615707) (lf 40133852209159)) (node (lf 811043) (lf 66526426865737) (lf 3244331) (lf 811043)) (node (lf 1532083) (lf 53332690051153) (lf 3539325) (lf 1532083)) (node (lf 117111747322053) (lf 69826438291503) (lf 16912449600) (lf 117111747322053))) (node (node (lf 1220629) (lf 5839167571) (lf 141304224653501) (lf 1220629)) (node (lf 15503532199) (lf 51133398294557) (lf 3342667) (lf 15503532199)) (node (lf 4362510361) (lf 108203214782563847118798918) (lf 13422362648) (lf 4362510361)) (node (lf 98531217785703672605851654) (lf 141303419347153) (lf 14228062292) (lf 98531217785703672605851654))) (node (node (lf 47830836387863) (lf 121510599237781) (lf 1153061709118554334) (lf 47830836387863)) (node (lf 128655344124076) (lf 139103322218701) (lf 3408225) (lf 128655344124076)) (node (lf 68723839311917) (lf 66527500509225) (lf 117658213859356) (lf 68723839311917)) (node (lf 128106595147913) (lf 811091) (lf 16107110512) (lf 128106595147913)))) (node (node (node (lf 10000375941) (lf 7315497029) (lf 2007253) (lf 10000375941)) (node (lf 53330676293663) (lf 1777753) (lf 3350935) (lf 53330676293663)) (node (lf 62126769446957) (lf 123710025195735) (lf 3424633) (lf 62126769446957)) (node (lf 11806208975238779502624) (lf 16175177933) (lf 12080578612) (lf 11806208975238779502624))) (node (node (lf 110512261111941) (lf 62128917192777) (lf 17114833147) (lf 110512261111941)) (node (lf 12148088997) (lf 53332287234073) (lf 3309875) (lf 12148088997)) (node (lf 846776247694688404) (lf 9445746397716005191888) (lf 3506559) (lf 846776247694688404)) (node (lf 13490495621) (lf 140203907735759) (lf 15033983072) (lf 13490495621))) (node (node (lf 46732801187861) (lf 14295916691) (lf 9445872513900345131196) (lf 46732801187861)) (node (lf 97318121824421) (lf 53332555702301) (lf 3424597) (lf 97318121824421)) (node (lf 4362412057) (lf 1071984270166999238) (lf 15435874328) (lf 4362412057)) (node (lf 118210990497927) (lf 9445818464107209818288) (lf 15772336214) (lf 118210990497927))) (node (node (lf 18143619768341) (lf 9003002018649834406036) (lf 1148555359906676926) (lf 18143619768341)) (node (lf 12684992677) (lf 139103053717661) (lf 3514795) (lf 12684992677)) (node (lf 139100906021045) (lf 132506789404841) (lf 10469965852) (lf 139100906021045)) (node (lf 119311039013001) (lf 2007251) (lf 119311039013001) (lf 119311039013001)))) (node (node (node (lf 1006706695) (lf 14832738501) (lf 8121147495) (lf 1006706695)) (node (lf 53330676293661) (lf 48934106603545) (lf 3178773) (lf 53330676293661)) (node (lf 132503030833321) (lf 140202833862871) (lf 3539321) (lf 132503030833321)) (node (lf 811075) (lf 16980484301) (lf 14227767360) (lf 811075))) (node (node (lf 927837191354310790) (lf 132505178595529) (lf 17114816699) (lf 927837191354310790)) (node (lf 11611185285) (lf 123709622509769) (lf 3547567) (lf 11611185285)) (node (lf 9002857884217955877012) (lf 1892579) (lf 10469212184) (lf 9002857884217955877012)) (node (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 116561655005256) (lf 7822338331541218279556))) (node (node (lf 99516339626117) (lf 1744981) (lf 9445872510601273245884) (lf 99516339626117)) (node (lf 1044928033423917192) (lf 68725718556701) (lf 3408215) (lf 1044928033423917192)) (node (lf 4228341811) (lf 1071983720075411622) (lf 983064) (lf 4228341811)) (node (lf 7896134315035445444742) (lf 1007733) (lf 15033368672) (lf 7896134315035445444742))) (node (node (lf 50029859676187) (lf 1761367) (lf 141304224686305) (lf 50029859676187)) (node (lf 7449600047) (lf 1826911) (lf 3408231) (lf 7449600047)) (node (lf 851282596235411612) (lf 15638012073) (lf 524323) (lf 851282596235411612)) (node (lf 8560262138234951729288) (lf 2056371) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1597587) (lf 1679555) (lf 8389599349) (lf 1597587)) (node (lf 52231030431771) (lf 103367511432038939215052822) (lf 3187075) (lf 52231030431771)) (node (lf 12819226791) (lf 69825498701903) (lf 3457393) (lf 12819226791)) (node (lf 11732417495893935505438) (lf 1941739) (lf 11275165736) (lf 11732417495893935505438))) (node (node (lf 13356032135) (lf 7449731087) (lf 13872496543863466164312) (lf 13356032135)) (node (lf 123156108132508) (lf 66526426882073) (lf 3522845) (lf 123156108132508)) (node (lf 1482931) (lf 140202699579599) (lf 3416479) (lf 1482931)) (node (lf 1613893) (lf 62129856897103) (lf 1925184) (lf 1613893))) (node (node (lf 3422740499) (lf 132506252353737) (lf 14020088513050138345532) (lf 3422740499)) (node (lf 96218610196615) (lf 9224371956933029675162) (lf 3195211) (lf 96218610196615)) (node (lf 1556646) (lf 1099005867595432100) (lf 524312) (lf 1556646)) (node (lf 47833655336967) (lf 13577312605488242360368) (lf 123159530176596) (lf 47833655336967))) (node (node (lf 17044108140563) (lf 102762974708232082422267924) (lf 14093884496544365527102) (lf 17044108140563)) (node (lf 10994736881380318609442) (lf 121510733455517) (lf 3211615) (lf 10994736881380318609442)) (node (lf 1548349) (lf 66527500754985) (lf 10469507100) (lf 1548349)) (node (lf 119310502125765) (lf 1007715) (lf 138553901154406) (lf 119310502125765)))) (node (node (node (lf 4630683653) (lf 1053962173398220994) (lf 2072821) (lf 4630683653)) (node (lf 35736342749209) (lf 118761685926086) (lf 3260675) (lf 35736342749209)) (node (lf 35737416622097) (lf 69825364418639) (lf 3252619) (lf 35737416622097)) (node (lf 17114325167) (lf 68727060930637) (lf 12080119860) (lf 17114325167))) (node (node (lf 40133852209157) (lf 14966972559) (lf 8389615675) (lf 40133852209157)) (node (lf 99517413531813) (lf 48933972287513) (lf 3309867) (lf 99517413531813)) (node (lf 1466515) (lf 12986944728738600517664) (lf 3359103) (lf 1466515)) (node (lf 13758963909) (lf 140203907735783) (lf 17046683712) (lf 13758963909))) (node (node (lf 46731190542357) (lf 6107619411) (lf 141304224522429) (lf 46731190542357)) (node (lf 15503581351) (lf 68725987057749) (lf 3178833) (lf 15503581351)) (node (lf 8120705077) (lf 108203214782563847118798886) (lf 14227767320) (lf 8120705077)) (node (lf 118211393167559) (lf 132507057660081) (lf 138552693194836) (lf 118211393167559))) (node (node (lf 47830433718279) (lf 119311307415701) (lf 1153061709118554302) (lf 47830433718279)) (node (lf 1417261) (lf 123709890863261) (lf 3440993) (lf 1417261)) (node (lf 68723839311901) (lf 16175145191) (lf 123155772080156) (lf 68723839311901)) (node (lf 119311039013061) (lf 111830139851395718072385586) (lf 138554572243056) (lf 119311039013061)))) (node (node (node (lf 11074183301) (lf 7315496973) (lf 2007221) (lf 11074183301)) (node (lf 35736342732825) (lf 53332287348821) (lf 3416479) (lf 35736342732825)) (node (lf 62126769446929) (lf 140202833862875) (lf 3449251) (lf 62126769446929)) (node (lf 565315) (lf 16175177901) (lf 548928) (lf 565315))) (node (node (lf 110512261177481) (lf 62128917192721) (lf 16980599003) (lf 110512261177481)) (node (lf 11342749829) (lf 66526963769369) (lf 3309887) (lf 11342749829)) (node (lf 1098981675319574692) (lf 9445746397715736690848) (lf 9663873040) (lf 1098981675319574692)) (node (lf 14295867589) (lf 140203907735727) (lf 983107) (lf 14295867589))) (node (node (lf 83417800140907063963435012) (lf 14698602707) (lf 9445872513900345000124) (lf 83417800140907063963435012)) (node (lf 97318121808009) (lf 68725987057693) (lf 3490133) (lf 97318121808009)) (node (lf 8120705065) (lf 1071984270166999206) (lf 876568) (lf 8120705065)) (node (lf 127007083520135) (lf 9445818464106941382832) (lf 131955757547606) (lf 127007083520135))) (node (node (lf 84628054144109948558278664) (lf 9002984002601856041108) (lf 141304359002353) (lf 84628054144109948558278664)) (node (lf 15906349229) (lf 139103053652125) (lf 3309923) (lf 15906349229)) (node (lf 103915996946589) (lf 128108608430249) (lf 10603724830) (lf 103915996946589)) (node (lf 8560262142083443769540) (lf 2007219) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 2617434119) (lf 15906480325) (lf 8121147479) (lf 2617434119)) (node (lf 53328528744465) (lf 53332287348809) (lf 3211543) (lf 53328528744465)) (node (lf 132503030800529) (lf 140202833862863) (lf 3187075) (lf 132503030800529)) (node (lf 1614019) (lf 16980484269) (lf 14362001472) (lf 1614019))) (node (node (lf 44531361882121) (lf 132506252353743) (lf 16846119099) (lf 44531361882121)) (node (lf 12148056197) (lf 123709622493385) (lf 3227975) (lf 12148056197)) (node (lf 1098981675319459988) (lf 15906414757) (lf 10603446296) (lf 1098981675319459988)) (node (lf 1630279) (lf 1974385) (lf 123158724870216) (lf 1630279))) (node (node (lf 117108525670533) (lf 51132995510293) (lf 2089087) (lf 117108525670533)) (node (lf 1044931881915957384) (lf 123709890978005) (lf 3424599) (lf 1044931881915957384)) (node (lf 12819341499) (lf 1908841) (lf 16912449560) (lf 12819341499)) (node (lf 1646665) (lf 958547) (lf 138553498501216) (lf 1646665))) (node (node (lf 120407060603027) (lf 103367511432038939215151174) (lf 141304291885280) (lf 120407060603027)) (node (lf 11879702695) (lf 69825498701915) (lf 3424615) (lf 11879702695)) (node (lf 1564735) (lf 132506789159081) (lf 983075) (lf 1564735)) (node (lf 8560262142083443769480) (lf 1859795) (lf 8560262142083443769480) (lf 8560262142083443769480))))))
set_option maxRecDepth 65536 in
private def p2607066 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d615982a90b79 0xa7e0e2829f04fd 0xc060e4830104fd 0x4d609a83f7027d) (w 0x2e602e80b902ee 0x4d209fc1270285 0x11921fbc05d0166 0x93414145f78856)) (q (w 0xf8c1f484648bf3 0xa1c1f182808bf7 0x11741f884588503 0x1166193828a850f) (w 0x130422ec53109b5 0x17f629385248983 0x4240a445ff89da 0x180e0c7846f0c03))) (q (q (w 0xd161a283f30691 0x118a1a4c40106ad 0xfec2364463874a 0x9ec1fa82728c0b) (w 0x104421a845284e7 0x93414c826484f7 0x1826298852e8c0f 0xc4422284650a46)) (q (w 0x9da305c42b0846 0x17c2306c0630366 0x14c4288460f8826 0x14c426846118a5e) (w 0x1484263461389b6 0x185621a8456898f 0x14bc30bc53109d5 0x126c28583ee8a5f)))) (q (q (q (w 0x10d40bc84568937 0x6440a3450b88f2 0x186e0c881428c33 0x13b430ec52709a5) (w 0x16041be859a8c3f 0x14fc30d85608c43 0x136e30b84da8c47 0x3341ac461784fe)) (q (w 0x13ce27a84f28c4b 0x1352313c61b0b5d 0xfa423044d58a2e 0x18ae29584448c53) (w 0x1152316c1ad04e1 0x754148462f886a 0x1ca319c31d0c63 0x6b4139449f893e))) (q (q (w 0xa1e1c982868c6b 0x80c25784e90995 0xedc07644af81ce 0x18e606581448c6f) (w 0x4d231dc1d50011 0x5fc0a1463d815e 0x98c1ef82688c7f 0x39c24a84b084c7)) (q (w 0x12c6065814684d3 0x115a014c0cb0051 0x1282320c17b0826 0x49c09c44a18a1e) (w 0x16e62dc80088c87 0xd6a322c12f0011 0x5ec09c4647819a 0x192e06281468c93))))) (q (q (q (q (w 0x135a0c5c18b01d9 0x68431d44d789ea 0x193628b85148c77 0x13ea327c61d0a25) (w 0x10c423244fb8a62 0x75c32281448a63 0x1fc1634645819a 0x193c213407f84b6)) (q (w 0x194608e83d884b7 0x192609384130c91 0x18d2329c5170a51 0x6c413b463585e6) (w 0x195e1f084448cab 0x101232cc1b1068d 0x145c26f443f887e 0x196e13f84df8a66))) (q (q (w 0x122a32ec43508d9 0x4256865f8a1e 0x5d40bc80ec8cc3 0x432f84c88cc7) (w 0x17fc222465f8406 0xc0c13f46658666 0x14bc23246678846 0x124e24a84928a5f)) (q (w 0x4e40c480f501d9 0x1256093813f0276 0x3b2271c4f509c5 0x10ac22244f5825a) (w 0x19ae2ff83328cd3 0xcca30bc617065d 0x934132466d846a 0x19c626d832e8cdf)))) (q (q (q (w 0x1292339c43d01d9 0x8dc19844998932 0x19d626a8528894b 0x19de22283e904c9) (w 0x122e246848b0001 0x110a21fc257087d 0x49c09b4215842a 0x123606480ec8887)) (q (w 0x110a330c66101cd 0x5542c746798176 0x39e25680e68cf7 0x3b2256c4c90405) (w 0x159c0b9c17702e6 0xfa422244c98b4e 0x134c29282610cfb 0x14242834497892e))) (q (q (w 0x4e2283c4f109a7 0x44070452581ea 0xe7e1cf83428cff 0x1a0605080990acd) (w 0x128a341c3eb08c9 0x121400046858c3a 0xb441974485890e 0x1a1e0bf813e890f)) (q (w 0x9921c5c38b0ce5 0x64409f46738d0a 0xc0c33886668d0b 0x19c621a846e8ccf) (w 0x11d2344c1bb068d 0x6c4138468b8322 0x1a3e06685808d1b 0xc4c10184c709cd)))))) (q (q (q (q (q (w 0x131e05f813a8627 0x139e188818508c9 0x51233ac6750889 0x19d41324691824e) (w 0x1a56215869385ba 0xe942304697881a 0x1a6e16e82648d33 0x1a7612b83150515)) (q (w 0x16aa34fc259051d 0x184c13246a182b6 0xc8c23846a38bf2 0x19ce33980768647) (w 0x189e03686270aed 0xef2352c0270289 0xeb425743bd8456 0x13040f046a78756))) (q (q (w 0x130619e835683c3 0x13fc1e285170a09 0x184c14243c5869e 0x10940e282990c0e) (w 0x1f40404505849a 0x140628485008c0f 0x502284c0c10289 0x194c28a4613819e)) (q (w 0x144228ac427088a 0xde41eb465388ba 0x184421346a9848e 0x109c32982828c23) (w 0x17da329c29b049a 0x151a308c41b0c22 0x193c13246a18d42 0x10242e7464f884e)))) (q (q (q (w 0xe4c22a45cf880e 0x1ab601283588d57 0x96e14d825b0d35 0x1024329c41f0ca5) (w 0x194e18886528d5f 0x1ac61f98401026d 0xfce1f984010275 0x131a249c4930001)) (q (w 0x108c27344c7882e 0x64e0af81928d67 0x62a305c1850c15 0x10d4301418b831e) (w 0x4fc08381448c07 0x10e40768107824e 0x1ade01181448d6b 0x64e09f81070325))) (q (q (w 0x96e204824d04b5 0xa32292c5250275 0x5fc0a346b9863a 0x107c12d46bb8182) (w 0xb74206860a84b7 0x12f425d460b82de 0x1af60c5813e8977 0x64a35fc4df0505)) (q (w 0x49c09c8107092a 0x12560ad85468327 0x180e09386030cc5 0x13c14e824d0d2d) (w 0x13fe28b84fe8d83 0x55c28bc1550ab9 0x93434d46c38d42 0x50a362c4070536))))) (q (q (q (q (w 0x101c30846c7825a 0x1a8e12686a28c23 0x16aa364c1c504fd 0x12f425446cb8296) (w 0x19ee33d85448953 0x19ee33d81510d95 0xe2a273c42b09cd 0x1b2e2398471076e)) (q (w 0x7721ddc3890775 0x67c0de41dd8342 0xe1e1c383a0837b 0x30a1d0c3890779) (w 0x2ac09240a98152 0x30e0cc81cc8157 0x142a092c3830675 0xaf431941cd8826))) (q (q (w 0xef620a86588677 0x1a221cfc40f073d 0x109414f450b882a 0xc062128300853f) (w 0x1a6a319c41b08c9 0x108c2734659881a 0x194e204865289cf 0x1a9a322c1a10c89)) (q (w 0x124400046898702 0x122624480008923 0x2aa000c48f0001 0x12d4055448f8966) (w 0x12ce26282028157 0x80a25ac4cb0405 0x13e40924203899a 0x49627b8124898b)))) (q (q (q (w 0xfbe293850d07dd 0x12ca253c4bd094d 0x148424444b38a3e 0x12ae28784aa8913) (w 0x225ec50f097d 0x13a424840018a06 0x12d627484b48923 0x22104c2090011)) (q (w 0x67c00441a38346 0x6860d08008833f 0x220d2c1a50011 0x8340044207840e) (w 0x12fe2c18008841b 0x22265c5b10011 0x16ec00444cd8b32 0x13de2d9800889d3))) (q (q (w 0x2227cc54b0011 0x15a400445038b6a 0x1e003820e8013 0x83a001c003041d) (w 0x2b42624005800a 0x2b60568124841f 0xc00280070b71 0x6d410041258bd6)) (q (w 0x50a262c379048e 0x2cc09d450d8316 0x147e15a866c8a1f 0x11c200bc017026d) (w 0xbfc2984521886a 0x115e21c845685ff 0x18b2293c1cf08b1 0x1c266453185e2))))))) (q (q (q (q (q (q (w 0xf0a2a5c003000a 0xb3c19943c3871a 0x160e21784448ad3 0x9822ccc4190c19) (w 0x133a0cdc19b032e 0x197211cc2390966 0x42433144b388ee 0x5a42c143898712)) (q (w 0x15dc19485ae82d3 0x160e0108350899f 0x160a112c2250699 0xe04230401f803e) (w 0x10cc3194583870a 0x11dc2d441818302 0x67a219c5ad0b5e 0x5fc23245b18036))) (q (q (w 0x152e2d3854a88cb 0x16ce20984770c29 0x19822dac0070341 0x33c1ab416d82da) (w 0x1427b45bb8766 0x13de2ea80070006 0x19a22eac3f908e9 0x944147460d8bfa)) (q (w 0x119a316c1d50c2b 0x1152233c46907c2 0xb3c19744698872 0x19b61fe813a8cc3) (w 0x2603080630011 0x16d60e781d50b69 0x166234dc05b0341 0x16c00446a784a2)))) (q (q (q (w 0x7fc00981f68013 0x7fe02d82768027 0x9de197861f04c9 0xeea00bc0170271) (w 0x9640d1461f8216 0x1b3e21584608d9b 0x9ee1cc82f104f5 0x1962309c18d0c25)) (q (w 0xad42e246d1809e 0x63c0a042b5856e 0x1b4e0628140856f 0x1a8a36ac3250515) (w 0xfa428a46d78812 0x193421343e387c6 0x1936279851a8a2b 0x193a243c2a9090d))) (q (q (w 0x109a327c29b049a 0x14ac32b46d986ca 0x187428984d7084e 0x1ab601186ac8caf) (w 0xa0a36dc39507b1 0xcc226dc32f09b6 0x109a36ec4270c9a 0xda421346df8c9a)) (q (w 0xda411a86dc8dc3 0xe9c0e1834c8dbb 0x1b8e1d284668387 0x9e2335c66b0891) (w 0x2ec1a146e584a6 0xcfc13c46e7872e 0x4e41fe840308b6 0x49c2098138867f))))) (q (q (q (q (w 0x17de21185f68dd3 0x1802330c2ab0cc1 0x18c26346018216 0x1bb621285f88dd7) (w 0x1bbe2a181590b15 0x1a62297c52f065d 0x94413846998842 0x1bbe37785808de3)) (q (w 0x11cc23886010715 0xafc346438b8316 0x194e03686528d1b 0x19e2379c24707b1) (w 0x17fc22446f582ee 0xb4e169838f0a3e 0x17fe15e8247066d 0xcd237bc0990665))) (q (q (w 0x9ca19ac247057a 0x11b202fc05f0366 0x103c22941b3875e 0xc7c23942738726) (w 0x25419746f9876a 0x1bf61c983428df7 0x187e236861f08e1 0x14c232ac4150ca9)) (q (w 0x14c612882bb0822 0x11a237fc1d703f9 0x4041ea44698726 0x1c0e19e83468e03) (w 0xe1a355c40f0d55 0x95c146470581ee 0x10d40bd86aa8e0f 0x1c2e1dc83d28e13)))) (q (q (q (w 0x114a378c1b10de1 0x103c21a839308ee 0x1c3e06681448e1b 0x1c4609384170275) (w 0x9bc1a34713816a 0xc00384ca84df 0x4da265c5cb000a 0x159a2e5c0b50252)) (q (w 0x3ec054471582f6 0x1892054c34d06a2 0xd8c0e14717867a 0x125e16784968387) (w 0xc002800709f1 0xda42f147198ab2 0xa8419745e386ca 0x1bc620a86f08e37))) (q (q (w 0x1c5a36ac2570da9 0x18c287471d86e6 0xaec353450f8832 0x15fc0ac85408d4f) (w 0x4406e45418afa 0x40406c457d8166 0x130606784c08aff 0x18a4141471f8c02)) (q (w 0x1c8605d839e8c53 0x1c8e12882bb0ca9 0x19ba10fc21f0379 0x105413c466f859e) (w 0x4b40a047258362 0x1ca623e82728e4f 0xfba395c4770d55 0x6c0de44318862)))))) (q (q (q (q (q (w 0xe6412283d88037 0x2b60ce80ac837b 0x1bc20cec19d041d 0x105c37a420f8576) (w 0x1a3620a868c848b 0x1c22234c40f08d1 0x105c2e546f188ee 0x193e20f864e8b97)) (q (w 0xf8a32bc4070cad 0x107c36b43e387be 0x1b7615986dc8daf 0x1bba314c4230c51) (w 0x102432746f582ae 0x1b5e14d86d68c9f 0x1c262c580370a75 0x1cb620f84250bc9))) (q (q (w 0x15ea1a6c1c50699 0x1934199472f8d0a 0x72432f464d884e 0x1504376827f00d2) (w 0x1a6e031869a8cbf 0x187416c821504c1 0x3c0b642158bfa 0x18741328261088a)) (q (w 0x15a0b6c5410bfa 0x15e2a08485093a 0xf1a242c31d0525 0xa4207cc0f901f6) (w 0x74c34e40fb804a 0xcc4108832e8523 0x12762a086888423 0x1222000c5410001)))) (q (q (q (w 0x150424944898a82 0x122e2a0848a8927 0x9a2248c5410921 0x150407342698a82) (w 0x12be2a084ae81cf 0x12ba1f2c3e50d05 0xd5a089c2390226 0x150619e80cd06e6)) (q (w 0x1c00180050a05 0x90c1e845db8bb6 0x124c10146838732 0x13bc1ef85148d13) (w 0x145612c828c89df 0xb24167845b0abd 0x1bb6152827e8d3b 0x173233dc67b0ddd))) (q (q (w 0x17e2398c2b9055e 0x2f41a245f9853a 0xc3c0e086ec817b 0x122424f430f8836) (w 0x15e02280568837 0x13d217fc42305fd 0x12260a3850d018a 0xa0a23ac18b08e9)) (q (w 0x127e211831100da 0x30a27ac02503b9 0x118a061c4ad097a 0x1b0c37744638856) (w 0x6402481a0897b 0xc8e0c883228ddb 0x12ba2d3c1590b4d 0xa5c19743a98752))))) (q (q (q (q (w 0x196c34c4733859e 0x13fc1a647358842 0x1a6439a853307da 0xd360e283a50842) (w 0xc1e18383ab08c1 0xeae2ac85a70bd5 0x1d635780750c9d 0x1be034806f0925)) (q (w 0x1c4a249c42b0d31 0x93410a44ff809a 0x7b40f48344842b 0x14ce1f3834e83db) (w 0x15a2acc3a50d32 0x123c24d40578042 0x892072c38501ca 0x394256865f0392))) (q (q (w 0x117412680010916 0xf0c2d4400189f6 0x16bc21a85b308b6 0x57405540e58826) (w 0x8960ad86ee8393 0x1af2055c4910155 0x70434443c38756 0xf2c0fb41c18356)) (q (w 0x1a743208481079a 0x5ec209832b0592 0xb3c2af82d10a7a 0x16b438a80e48797) (w 0x156435d86e281cb 0x123e1d586b48903 0x151a248c0d106b1 0x50a2acc6f5044a)))) (q (q (q (w 0x1a22232c42908ca 0x169e02982cd05b6 0x106a2d9c6870c21 0x15242438053011a) (w 0x88c25a4053808a 0xfac1f284610392 0xeac0c5408d8b06 0xb6416584ac8317)) (q (w 0xe4c1bc83448393 0x9fc007805687cb 0x144430e845d04c2 0x102421386af0a26) (w 0x152414d824d083e 0x9fc010805280af 0x144428d845d09e6 0x107c20484270d5e))) (q (q (w 0x14e02b829b049a 0x70202bc0950835 0x18da0d4c1a9038e 0x3d4365865d02be) (w 0xeac21a86ab07ca 0x71e23e85a08383 0xfae21a868b0aed 0xd0220dc3f90681)) (q (w 0x3b2243c33d06de 0xeac0b940ed8756 0x17ae1d5866282e7 0x180a0c9c3ab0325) (w 0xeac28646038756 0xe1d580028a1b 0x1a002c3ab0009 0xeac2da40078756)))))))) (q (q (q (q (q (q (q (w 0xe2e1d5838a8b6b 0x123223ac3ab08e9 0xeac244448d8756 0x122604d83328757) (w 0x11c231bc2cf0c9d 0x11e421a81cd0316 0x154c2b0855f0c83 0x1c274465d8a8a)) (q (w 0x197e0a9854689d3 0xedc35446638b1e 0x1a2e1bd80d88d0f 0xdec05883970689) (w 0x1b0c27f85808d33 0x1bcc2cd44ff8cc6 0x13fe27f864e8d3b 0x12f200fc01f0151))) (q (q (w 0x1aa602680a98e26 0xdcc38146b58c9e 0xc00284e88d77 0x1c4405d850c89d3) (w 0x193c02686c30b1a 0x193c0268713024e 0x13fc0a785448b1b 0x13fe27f81590b1a)) (q (w 0xd122c6c1590a89 0x70235ec37b0726 0xe8c1f541c188ee 0x2d422140e581ca) (w 0x1bce209817b07d7 0x39437981590a79 0xb2417e85590e5e 0xcb416882cf060a)))) (q (q (q (w 0x13fc213851909a6 0x39620f829b0812 0xcb620b80b50d75 0x14662a981590b41) (w 0x2bc1e146bb81ca 0x159412283c28e07 0x5642b345658d86 0x62c1d547358a7a)) (q (w 0x1c0e38181348757 0x1324369c18b0da5 0x62a39bc12702ee 0x1ce60658141048a) (w 0xfdc3818059099a 0x5ca1fbc1270e6e 0x49c38181770da6 0xb741fb856482ef))) (q (q (w 0x18e427c43f789fe 0x16402e83f702b2 0x13fc16e856502ee 0x13fc16e8735024e) (w 0x62c0b9863c87ef 0x5642d6418f831e 0xfdc32e86410acb 0xb2417e80e50d76)) (q (w 0x5642c740e589fe 0x39607283f78a8a 0x3b227fc1530aa5 0x36c31ec119023a) (w 0x54c072464186fe 0x1aee0a785468cbb 0x1aea072c0e50cba 0x105c1f5465d82a6))))) (q (q (q (q (w 0x6340c480ec87d7 0x1c0e0ac85608313 0x1cca072c0e50b5e 0xa6c20f84090dbe) (w 0x1cce03686ae8dbf 0x18dc36f807500a5 0x18de31386d680a7 0x1b5e38a86e9009a)) (q (w 0x1b5c36fc7330e5d 0x13c31b46d7824e 0x151c33181270dae 0x1d402b405380a6) (w 0x9fc38d800f0042 0x117427982610336 0x144428d80450c3a 0x109c357864f0a26))) (q (q (w 0x107c204824d00a6 0x1bcc2b3400f8536 0xb4416785590dbe 0x14e00785470b1e) (w 0x15142af86f30a79 0xb4402981590ab2 0x3e072800f059e 0x3e007814f0cbe)) (q (w 0x17aa029c2e90a95 0x1a0c22a83d9020a 0x15e20983990486 0x104c0bc80af0885) (w 0x39435740758786 0x163c09386268337 0x154a0cdc19b0a8e 0x1b42af42e982b2)))) (q (q (q (w 0x1b42b144558af6 0x186c09f818f0a7a 0x63e3578559024e 0x14f402c805d09f1) (w 0x1b412285628af7 0x186c0a280cb0af6 0x15640c781270756 0x11520c7c2dd0d5e)) (q (w 0x49c1d5861b039a 0xba42ac86af031e 0x3c07286b50592 0x3e0cd858d0336) (w 0x3a072c1270c71 0x3e007814f0cbe 0x16ba0c7c04f0d89 0x3c381419b801e))) (q (q (w 0x49c387400f8336 0x7361bb87168337 0xba62d686490acd 0x16402e86390999) (w 0x96c2b381270e26 0x5021bbc4bd0d52 0xddc2c743ab8802 0x3140c6814686ef)) (q (w 0x104c32184558bd6 0x189e22a83ea8ac7 0x3c18886378aee 0x17ac0c4864a8cbf) (w 0x12f432f85ac8d07 0x2b21bbc58f06ee 0x11840ae849b0696 0x30a056c42b0c12)))))) (q (q (q (q (q (w 0x2340d4849b0696 0x84204818700e2 0x65c25a84b701fa 0x9fc30484610446) (w 0x93420f829b08ba 0x65c11184b5015a 0x1824133827f08c2 0xb64165861d08ba)) (q (w 0x193c35785130a22 0x9342158611084e 0x3c14d841f0812 0x13c2d982e880e3) (w 0x3b2056c29b009a 0x194c2bb40fd82ca 0x2b403885ad0c4e 0xddc25e800f0a8e))) (q (q (w 0x149434140718b1e 0x49c2af84130c86 0x179c3248570815b 0x2b429f415d8336) (w 0x564072857a815b 0x14fa0b2c04d04b6 0x157c18881878c4e 0x2a40b28159001e)) (q (w 0x5b2054c4bd00e2 0x1cc0c184a10392 0x144c273842b0c22 0x840cc86090302) (w 0x144422e824d04fe 0x107c14d8409084e 0x1ba039c00f0d5e 0x1cc165820300a2)))) (q (q (q (w 0x9fc0cc842b042a 0x114130851108ba 0x144c30e824d04ce 0x102414d841f084e) (w 0x572028c00f0d5e 0x144c30e8267009a 0x1ce14d8409049a 0x1ca0aec19b0aa9)) (q (w 0x98402285a700a2 0x18740e2802104ce 0x9fc0cc86af0a26 0x144422e824d061e) (w 0x107c14d8409084e 0x6742184051801e 0x6ac0d4806f0156 0x7140ae805100d2))) (q (q (w 0x18240c084bd0a26 0x93413f80210332 0x1024213851108ba 0x2a4357841f0536) (w 0x99a028c00f00e2 0x144c30e824d0d52 0x102414d841f084e 0x11412f816c80d3)) (q (w 0xfbc023808c808b 0x193c16580c30696 0x8540c18223008a 0x144c21586110d9e) (w 0x840cc86090302 0x144422e824d04fe 0x107c14d8409084e 0x8600780710d5e))))) (q (q (q (q (w 0x12f40ac81870abd 0x1c405480510042 0x1ca42ad404580d2 0x157c0ae84290dc6) (w 0x56435981850aa6 0x144425e8609008a 0x107c14d8409084e 0xb2405480510042)) (q (w 0x3c03886a90c9e 0x11941e5402180d2 0x182422f854d024e 0x1174126827f037e) (w 0xa6c20484270a22 0x9f419582c1083e 0x193c010815904ba 0x14403481a70d52))) (q (q (w 0x3e00780710152 0x8638e83a10a81 0x3e007858d00e1 0x9fa022c6c701d9) (w 0x1c5a023c1c503c2 0x103c20d405186ea 0x1a6139837b0726 0x3a037c6450399)) (q (w 0x5642d2400f8cba 0x3341a785e080e3 0x1ce1c183810182 0xfbc03981230289) (w 0xe0c12683850a26 0x1024213851109f6 0x3c36185870536 0x1c4c2ca400f883e)))) (q (q (q (w 0x15d4027855c80e7 0x3c0268072811b 0x2a60bb85f280e7 0x16e2055c507078d) (w 0x1c4c02c805d01ca 0x5bc34940c3801e 0x192c07e41238856 0x2bc0248189091e)) (q (w 0x115400b844300ca 0x17c4307812704ba 0x3c12685750246 0x89c00e8688802f) (w 0x99c233800d00f2 0x14d403b80890116 0x138c24c84a90c3a 0xb6c16684e509ba))) (q (q (w 0x61403686a30bf2 0x25c00b85790622 0x30c2ba87130aba 0x16dc039824d0846) (w 0x1ce42dc400d801e 0x49c054805900ba 0x5e007800d0be6 0x85c00581cb0001)) (q (w 0x20c142844900f2 0x129c22e852b0102 0x136426884d7061a 0xb7432c86730d46) (w 0xf9c3154001849a 0xb7432c800109ae 0x9340b385eb0be2 0xfac036800f0b6e))))))) (q (q (q (q (q (q (w 0x41c39685e50af2 0x157404b819b0c36 0x342f980170aea 0x60938073001e) (w 0x4005c00f0b55 0x3627a80de8003 0x600780010b29 0x414e800f0ab9)) (q (w 0xc4432d86b28003 0x11542f28579038a 0x5e2d583eb0336 0xdf406c8101028d) (w 0x17ca00ec0c5016a 0x742e28017056e 0x17c41f585eb018a 0xf6c007824d024e))) (q (q (w 0x17aa00bc40d07ba 0x17c42e283eb003a 0x3c00b8299003b 0x2c41cf4017881a) (w 0x400b85948093 0xecc1ab4001801e 0x46406380de802f 0x4641dc83d480e7)) (q (w 0xd0a044c5eb08a2 0x3b2045c39306f6 0x17ac2e586b1073e 0x2d406e80e101fe) (w 0xd0c00c821e8153 0x2bc07640c3868e 0x31e09c81350252 0x37e182809109b5)))) (q (q (q (w 0x22207ec1070bd5 0xdcc0614089847e 0x7142f2833d0247 0x6bc1a241658b8a) (w 0xc7c092416d872a 0xb1417c4177862e 0x8ac31e800c8307 0x1c3c028812d0692)) (q (w 0x5342ae400d819a 0x1572000c00f0002 0xc1437d4051853a 0x61e35281a0825b) (w 0x1202000c0010015 0x138427185010a6a 0x1202005c1c504fe 0x16aa0cbc4fb0c12))) (q (q (w 0xbb40924199829a 0xfe4045419d85c2 0x1292045c40f0e52 0x8dc08b80ab0146) (w 0x2e211800a8147 0x65a029c2f700a5 0xb442ba40ab8846 0x3fe07f835a822f)) (q (w 0x65e0da80bf068d 0x13020d4c40f0df9 0xe7431741c9820a 0x73616882768397) (w 0xf420f0c6630b55 0x3b42a583b3047a 0xe4c3558469086e 0xf4c0f280fe842b))))) (q (q (q (q (w 0x8542f583b307a2 0xcf43908341035e 0xdb41b3859b0b46 0x3fe1c9841306be) (w 0xf641c481f10c81 0xd9408c859b07a6 0x1aac2d185eb02ea 0x1af41a183f9067a)) (q (w 0xe4c07f8581016a 0x104c2d5800f06be 0x72406c40ff83c2 0x2d41f585eb0192) (w 0xdac1b085810b46 0xd7c0f080ff0b52 0x732064c5ab001e 0x5ec38a804d0d02))) (q (q (w 0x2d42a384430e26 0x104c2d58409049a 0xc0c350858103c2 0x3241df8433038e) (w 0x11341f540ff8882 0x168c05a833d0686 0x160407f85a906c2 0x3240f084130d42)) (q (w 0x3262d5800f06be 0x1b2207fc3b907a1 0x57c0be41c7884a 0x1160c4804482fb) (w 0xa420e4c3a70751 0x49c28741cd857a 0x5b61bc816c83c3 0x65a0dec47d0379)))) (q (q (q (w 0x101c3704197882e 0x856210846283e3 0x125a10bc421060d 0xe040e4421f881a) (w 0x88e1b1834c8393 0x32005c3630015 0x11f4044400d86ea 0x37e15180de8113)) (q (w 0x4d420982f5067d 0x37a113c17b00c2 0x93413b40df80da 0xa740a680c8847f) (w 0x52212dc5950aba 0xfe422d425f87fa 0x99e28b80c884c3 0x199a13bc1df0039))) (q (q (w 0xfac0b2817b022e 0x93412e80b50e26 0x157405085f30826 0x162c13b825b0192) (w 0x96c22085dd04ce 0x22c044819c8143 0x96c25e80b507d6 0x7425e40898142)) (q (w 0x7612d844103be 0x12f405a81230e25 0x97400585e5067a 0x22e2e285f3049a) (w 0xd8c2f586130bc9 0x15e425e800107d6 0x104c2f4808b0622 0x17b412d81270be6)))))) (q (q (q (q (q (w 0x600e85c50112 0x104c1e181790cf1 0x6028800104b6 0x11ca00ec5170b15) (w 0xf4c17c8101058a 0x9cc1c9837900ae 0x1aac2f583b70de2 0x9a2028c477086a)) (q (w 0x31a02bc1150222 0xd9c2aa40898bd6 0xedc1e8408b8a86 0x14435582470bd6) (w 0x1461c9843508ee 0x414d86f50191 0xa6c0a780c88143 0x1bc00640c78002))) (q (q (w 0x324063858c801b 0x222000c0010536 0x3f41f5406f8826 0x3b2000c0010142) (w 0x22620985eb08ae 0x1400380030349 0x8608580208143 0x1642063c14f0b19)) (q (w 0x502064c59306c2 0x114404480c50afe 0x49c05a8345089a 0x1552044c3eb02f2) (w 0x170207ec55b06c2 0xef208ac5c306c2 0x49208bc33d06e2 0x3b2091c2e505e2)))) (q (q (q (w 0x5342ca41018202 0x90410041258b56 0x31c0a9858e829b 0xcf405b850a82cb) (w 0x4960b2812482f7 0x5960d281a10c49 0x1c9a010c0210a81 0x31c2a3419d8316)) (q (w 0xd72133c12504b7 0x6fc1d1817f0756 0xa0c14086290bf6 0x1572134c45d0c12) (w 0x67a092c12504ce 0x6ec0db8005000e 0x6660a98198836f 0x9c20ddc0210281))) (q (q (w 0x99e20882e504a6 0xf5213bc1310cf5 0x6da13fc39b01e2 0x1a61398069086e) (w 0x12431e870b01d9 0xdec1c983f90872 0xa9c152854c8507 0xa4625884cc850b)) (q (w 0xa0c03442998312 0x452034c2eb04e6 0x13bc30b41158bc6 0xa0e150841f065e) (w 0x26e29e809b0a6d 0x2e11183e90015 0x7141f6801f0501 0x85c256401f838e))))) (q (q (q (q (w 0x7c1f4824f0956 0x160c27d845d053e 0xdf4054401f8c12 0x5e436985ea842f) (w 0x1d42ac4223824e 0x7c16a8282849f 0x7e150841f038a 0x1bc0e2c05b09f1)) (q (w 0x7840a3864b0196 0x12740b5819480df 0x13cc19882110226 0x109c28e851b0976) (w 0x119c1ee8301075a 0x5fc31982ff0bf6 0x18240c0801f00de 0x34c150841f08ba))) (q (q (w 0x14f42a385570a92 0x93c2b08559044e 0x153200fc6bb0a8a 0x69c0d8802b008e) (w 0x2d41bd86bd0152 0x7c288842707be 0x1aec2a282a1083e 0x18ca00fc55b0ab2)) (q (w 0x109c1ee83df0d7e 0x156400f815c8057 0x85a00fc6bb0a8a 0x28c29b8047806e) (w 0xa8400583a50a9a 0x155406681ba80df 0x158400f83bf00de 0x1aec2a28127049e)))) (q (q (q (w 0x71200fc5470ab2 0x96c0f080ad0962 0xc142b0853f0322 0x1564220801f0606) (w 0x14f4113825a803f 0x7e2a3801f013a 0x7c0ac858f02a6 0x18da04ec24f00df)) (q (w 0x2d4345406d80da 0x5d42f5863d018a 0x16a42ac806f07d6 0x166c02385388147) (w 0xa841988235046e 0x11e03785590146 0x11c27580ab0b5d 0x7c0ac809d0146))) (q (q (w 0x64402d8290808f 0x16bc2bb81e10ac6 0x28e1be83bc813b 0xc0c18281590139) (w 0x15640378047013b 0x6242584047803e 0x9a4288802a8153 0x3340a085af02fe)) (q (w 0x107c03a806d0b46 0x1564023801f0542 0x7c0ac806f024e 0x1bc00f8559013a) (w 0x1bc11386808057 0x32200fc01f0056 0xd942cd402b82a6 0x22433140478b46))))))))) (q (q (q (q (q (q (q (q (w 0xd7c2ac80470362 0x5ec006406d803e 0xd7c2ac827d00da 0xc0d1400d803e) (w 0x36063800c80db 0x18f4037c0c501b1 0x2d41f581750bd6 0x7c1af8559001a)) (q (w 0x16a41b085a2801b 0x6c4044802a813b 0xd7c2ac811501fa 0x82015c00d003e) (w 0x2d409240218316 0x8425840ab822e 0x8ac02480ab03ba 0xac2a0871d067a))) (q (q (w 0x156400f835f001a 0x7e2d0800d84fa 0x86100802503ed 0xa012c06309f1) (w 0x1a2015c23d0486 0x342a9406988fa 0x1a341ff80a2801b 0xc44054853e8147)) (q (w 0x88c27c85610016 0x7841f5805b02f2 0x28c142854d0e26 0x1a42ad8545016a) (w 0x12f435d800d05d6 0x7e0ac801e801b 0x54c2c780750b5d 0x15da03ac4bd001a)))) (q (q (q (w 0xc4402d81790532 0x2c38981e107d6 0x1a415385a90b1e 0x28a005c153003e) (w 0x2c2c7859b016a 0x7c175815300ea 0x340ac84bd001a 0x168a006c5550017)) (q (w 0x2e005800d02b2 0x1ab41a4810501b5 0x4a40cf848d01da 0x1c4c092400d8256) (w 0x112c202401f897a 0x2d4196800d0686 0xfac19e83730092 0xcb40bd801f04d6))) (q (q (w 0x12f409283730822 0x8ac1dd400b8016 0x97c149810906a6 0x36238847307f6) (w 0x7e2ab80710bd1 0x12615882ad0a99 0xa2a013c0270291 0x1cc42e24069839e)) (q (w 0x1a2038c25d0562 0x68a034c31b057a 0x1a431885150026 0xc6c15e823b039e) (w 0x111c1ee84488027 0x16a420e86dc80d3 0x1d62cd85a10b46 0x142a051c1890285))))) (q (q (q (q (w 0x8e2054c0bf07e6 0x167a055c10f0222 0x10d439540ad801e 0x34e1f182648193) (w 0x34a06dc1590b71 0xb2c22240d38812 0x81c06d8718820b 0x8242a5820d0412)) (q (w 0x9c206dc20d040e 0x2413c41098832 0x2620c82c905ae 0x43e000840d0be1) (w 0x154208bc4190dc9 0xe541a0412582b2 0xbcc17380028253 0x95420c81fe8257))) (q (q (w 0x5c41c8806882bb 0x5c618a870682d7 0x15a20bcc2e704e9 0x73c001417b8556) (w 0x42c07641818b6a 0x57c1ec83d701ee 0xb3c206823e8217 0xde412186da8377)) (q (w 0x73e1e780e0838b 0xb6017802d0915 0x16520f0c60508b1 0x195c06941ff87ee) (w 0xed419384b281a7 0x9c437682c68423 0x88e21d861e842f 0x402113c47704f5)))) (q (q (q (w 0x153a080c15f01e2 0x1ac245422b8e62 0x75c248406780ce 0xd0c07b813680d7) (w 0x57c32141378176 0x8fe20b804b027e 0x8fc2028163027d 0x8fe20b8127067a)) (q (w 0xcf4067813701d9 0x1a4411f8417024e 0xd0c07b813c826f 0x131a11fc4170176) (w 0x105c05f81970186 0x12fc0ab85b8849f 0x1ac0cf4255899a 0x8fc1a380190186))) (q (q (w 0x105c093833d0176 0x1a941ac425b826e 0x976093833d01a2 0x9740b2c1650979) (w 0x49c19e824f026e 0x97620b86e6849f 0x94c0db81290009 0x7740a48163080a)) (q (w 0x3b420b812706a6 0x93c19e85bb04ba 0x142c0cf41298762 0x1c7412a4163868e) (w 0xd640688163017e 0xcf420b81370252 0x2fc0b14129849e 0xd5c1aa80d10342)))))) (q (q (q (q (q (w 0x93c09b8417067a 0x58c05f80da83bb 0xd1a12ec41702c7 0x101405d823f04d6) (w 0x5241d0846b0316 0x97406883590e3e 0x4dc20b8127067a 0x592068c1dd049e)) (q (w 0x344094806b032e 0x1ae09b833d03ba 0x58a068c0bf04a9 0x4a620b833d026e) (w 0xe1a0b1c1db0921 0xd0c00181750762 0x642d881b9027a 0x59620b833d033e))) (q (q (w 0x10fc0b280d1068d 0xd54067825b01da 0x105c09383590e3a 0x1ac0b18129026e) (w 0x112c1c340d1867a 0x3b420280cf002e 0x4f4001843f04ae 0xd1c1a180c30372)) (q (w 0x49c12d81a1017e 0x58c0948137082e 0x3440ec81d3067a 0xdcc37a401780d6) (w 0x56c2c0406b802e 0x33e0aa85aa817f 0xdbc2c481570b51 0x64a068c01706e6)))) (q (q (q (w 0x4a609385250a1a 0x17602c805d01b5 0x1ac00b8373017d 0x16aa035c06b0a8e) (w 0x1ac05fc58b0a2e 0xd0200bc01706e6 0x92035c415036e 0x90c100402580b6)) (q (w 0x43e204810e826f 0x42a054c0630151 0xc9c0f0410b8202 0x1461bc8050827b) (w 0x2aa0aac2970375 0xf2055c11301c6 0xf602180410206 0x15342bd80310051))) (q (q (w 0x14fc1b2860b0e26 0x191c2aa80c70ac2 0x56425e800f06be 0x8bc1148321045a) (w 0x564000855f063e 0x5cc01880728053 0x1c4c1f580418af6 0x182c29e819b01fa)) (q (w 0x42af800f06be 0x2d40b680fc8087 0xc5c039c719002e 0x12f400780430ac2) (w 0x10e063802902b2 0x10c29f831900e5 0xa40ac84bd001e 0x3442aa4029818e))))) (q (q (q (q (w 0x10e2a6836506d2 0x56400780c70052 0x56402180c68053 0xe2c1cb86508087) (w 0x14f2039c4bd08f6 0x1cc2b086950082 0x13407e8167048e 0xd7c389801707d6)) (q (w 0x31c0938159097a 0x56401480430abe 0xa6c126810f0002 0x1062a38029801e) (w 0x43c16e8675031d 0x132408c806e8087 0xfac04e81670086 0x42d6842b002e))) (q (q (w 0x12f405a800f06be 0xfaa020c0410052 0xe5c34e404381e2 0x2742d1847b06ca) (w 0x2bc02180d90d1e 0xd7c2d7813f0316 0x3c02084bd0d86 0xa601486630052)) (q (w 0x36a020c18b0d95 0xa42cf40038006 0x1a32021c5ab0b3a 0x17c2037c25305be) (w 0x16b2039c55f0aca 0x8c0a340c78dea 0x38e173872481a3 0xcca078c3f10cd9)))) (q (q (q (w 0x14ba049c2370126 0x2560c280950616 0x1bda081c0f70685 0xab436c410f85ae) (w 0x78a089c409083a 0x82c111402f805e 0x1ac4137813482c7 0x5c0ff41658832)) (q (w 0x5d61928162802f 0x5520c2c2cf04c9 0x1fc31d41558606 0x7da03fc43b064a) (w 0xc74020418f83a2 0x107c20e85d28327 0x15b4014856a8337 0x13dc01484ca8373))) (q (q (w 0x1c0cf81f68377 0x4c0b88181000a 0xa42e44171857a 0xa5c0c2419f8ba6) (w 0x4039840d049a 0x5e6129817883a3 0x87a04ac42b0129 0x8c1ad41d382ce)) (q (w 0x76e0b786c083b3 0xe00380050005 0xa036c00500d9 0x3cc05e41dd8482) (w 0x104410b8274817b 0x83a079c43705ca 0x240ff41e185e6 0x18603081fe8013))))))) (q (q (q (q (q (q (w 0x78e1db870108dd 0x10d4237827f02f9 0x4fe09f81fe8403 0x19da04ac4210129) (w 0x82e20684d90a5a 0x20a025c04b0d71 0x20e16e820b094e 0x7fa057c0af03fd)) (q (w 0x2e40ff413b8276 0x4e609c81fe8173 0x7fa09ac13503fd 0x1640ff420f882e) (w 0x16e02d81fe80b3 0x7fa031c06303fd 0x10640ff42178826 0x2ce05981fe843f))) (q (q (w 0x7fa093c12703fd 0x2ec0ff40b5816a 0x4ce09981fe8177 0x7fa111c44303fd) (w 0x5cc0ff42298992 0x8b634281fe82e7 0x7fa117c52503fd 0x180c0ff423f8bd6)) (q (w 0x93e1e181fe8483 0x7fa083c10703fd 0x16640ff425587e6 0x91612281fe84af) (w 0x7fa12dc57d03fd 0x1c4c0ff425d8d4e 0x99638881fe84bf 0x7fa134c69b03fd)))) (q (q (q (w 0x15ec0ff426b8d22 0x9c61f581fe84df 0x7fa0cbc19703fd 0x1440ff40898112) (w 0x5f6098817c80a3 0x7fa054c0a903fd 0x3940ff41098212 0x5760ae81fe81cb)) (q (w 0x7fa08bc11703fd 0x940ff41298252 0x17602e81fe804b 0x7fa13ac6eb03fd) (w 0x5940ff40f181e2 0x4c6098820082cb 0xa0ffc2dd01a5 0x772100c2e705e6))) (q (q (w 0x93436841dd8476 0x7340b1423b853a 0xc7419b85ff03ba 0x73612a834682c7) (w 0x11120eec3e10a65 0x149a12ac16f081a 0x157213cc2510576 0xc94236427b8332)) (q (w 0x4039427f8876 0x1ce0dc85748003 0xf4a0dcc17f027d 0x1612140c6710202) (w 0xbea141c55102b6 0xdc437f42858432 0x2841c9806a8523 0x197413d406b85f6))))) (q (q (q (q (w 0x1411e818e8143 0x63c0cb8208831f 0x19540bc83ff00da 0xde420a80610c6a) (w 0x1b60d880a102ba 0x7dc084824700d5 0x68410382090346 0x6c4050815d06f2)) (q (w 0x90c010406b80da 0xffc12b4179831e 0x5e4035418f832e 0xde4050818f0362) (w 0x5e6203864c80d7 0x157c045809b0542 0x61a0d0c5510aa6 0x5741bc818f0802))) (q (q (w 0x6820fbc1b10142 0x7f20d0c2250336 0x83420081f70d6e 0x2840ae818f00d6) (w 0x7f20fbc1b106f2 0xa4207dc1d501f6 0x2fc0d081d703b2 0xd0405a83c901f6)) (q (w 0x8c412481f7077a 0x42416482c50042 0x1bc1298267041a 0x574036818f00d6) (w 0xde40d884150142 0x157c04581788043 0x1ae0cd86ef02b6 0x26c129806101c5)))) (q (q (q (w 0x1ac13b82250e32 0x22035c2bb052a 0x1400384e90346 0x1611e82430056) (w 0x31a003c2250a79 0x45c030800705ae 0x1ac1648277000a 0x92411880210362)) (q (w 0xa0a002c23d0486 0x8415d80050016 0x121c1e48354800b 0x6c420a8005067a) (w 0x1601081eb06f2 0x1e002865d0169 0xde400381cf0689 0x840d8800503ea))) (q (q (w 0x1601082bf0a32 0x1e0fd80230291 0x261cb80bb0689 0x9b4005c25f0ab1) (w 0x1a011c65d0042 0x19740054007804e 0xd0409982608017 0x6c420a839307ca)) (q (w 0x2c32e802306f2 0x197405a85588047 0x42c1388558804f 0x694003818b08fe) (w 0x18c0118027077a 0x24093800b00b6 0xde40d880050cba 0x592002c021057e)))))) (q (q (q (q (q (w 0x1c0c5847f0216 0x6c42208009057e 0xde41de84010042 0x100402d813a800f) (w 0x2c05485b88017 0xef40028415000e 0x134132400786f2 0x6e42fb400b80ee)) (q (w 0xc0c19884eb0c12 0x8e2ae809f052a 0x17ca013c18b08dd 0xf3429d80270046) (w 0x1c11882490792 0x17741de834507f2 0xaec00285d9057e 0x6c41bc80090042))) (q (q (w 0x1c05a801c800f 0x1e00285ab000a 0x1054392813308b5 0x113c07f823e803b) (w 0x9b4091823d0272 0xfe420083ff003a 0x17c41c983e50682 0xde40d88415000e)) (q (w 0x50a003c021000a 0x1413d401d82be 0x16c06d4005800e 0x86391825d000f) (w 0x952011c47b0df1 0x3e40ee402785ba 0x6041da813c8057 0x18e156822a80b7)))) (q (q (q (w 0x12603180490b79 0x18e083823f04e1 0x1ae0f681f30d3d 0x1534024836501a5) (w 0x3b434c839700d6 0xdec0af810101c2 0x5bc16e8271016a 0x134012826f0a9e)) (q (w 0x18e438785550252 0x157c08381270286 0x151c2ac814f00c6 0x158430684fc80d7) (w 0x154c0df831d06a2 0xa54154828f0a2a 0x9bc0b782dd01a6 0x9ac060841d009a))) (q (q (w 0x1b612c8407029e 0x151c0a7820f00d5 0xdec080867e80d7 0x13e4059827104be) (w 0x156431c814300d6 0x1ae2a3814f024e 0x14ac09686690c45 0x19bc30e84d709da)) (q (w 0xa414d8553059e 0x53c09384090002 0x364080814680df 0x1bc2a780250196) (w 0x2d41bd8167009a 0x15440a7827104be 0x1ae2a3855900d6 0x1584053831d08e9))))) (q (q (q (q (w 0x86c1d183a5007a 0x48405183c5040a 0xe3438280f7021a 0x30406283f90672) (w 0xd1c1a2808901c2 0x6400a801104b6 0x9c4107805d0ab6 0x49c3878555016a)) (q (w 0x3b419c8102802b 0x41c2af815f00da 0x5403280630286 0x2d4138820f00ba) (w 0x3c0928555083a 0x49c2ac870f01fa 0x151c2a7806b029e 0x7fc031855e802b))) (q (q (w 0x3f400a837d0092 0x1564138870f02ce 0x1342a7806b024e 0x97c2a3814f04de) (w 0x53c09385590c72 0x53c12f40158a8e 0x9201ec5590a8e 0x53c00a803d01ca)) (q (w 0x1bba00ac5470ab2 0xf60b3802584e2 0x1222024c42d0209 0x2d43774063846e) (w 0x1be07086ee80db 0x602044c0dd0ddd 0x754128853101e6 0x13e02781fe8117)))) (q (q (q (w 0x26e1b183690bc9 0x62204fc16f0d2d 0x56400a40a3848a 0x28e051813e814f) (w 0x15e2054c0a70ab9 0x29c054808f0146 0x15d404b855c811f 0xa047c08f014e)) (q (w 0x1bba04bc325064e 0x8ec00040a386fe 0x2d60aa80008153 0x12205dc2bd02c5) (w 0x140284049881a 0x2fe206818480a3 0x2063c47b0325 0x83c0e6400183b6))) (q (q (w 0x38623b828081bb 0x1bba071c4770261 0x47437740e58236 0x2be05786ee81e7) (w 0x1bba07bc37b0ddd 0x47c37740f986fa 0x35606a86ee81f7 0x1bba07fc1190ddd)) (q (w 0xdc37740d781ae 0xce01986ee806f 0x1bba018c0310ddd 0x31437740b38166) (w 0x33606686ee818b 0x1bba058c0b10ddd 0xd437740b7816e 0x32e06586ee806b)))))))) (q (q (q (q (q (q (q (w 0x34a06cc0d90ddd 0x36a069c04d02ce 0x79c14641038196 0x23430341058526) (w 0x3fc076408d8aea 0x32c0a040ff81e6 0x45e36a85da821b 0x46612e815d0a05)) (q (w 0x174202fc12b00bd 0xae42df82a703c2 0x1fa08dc2b10b8e 0x9e402f86d505ce) (w 0x17c08d85da80bf 0x171c2e885bf04f2 0xa5415882a70572 0x1ba02fc5dd0aa6))) (q (q (w 0xa140fc407f81f6 0x176c29881ad0212 0x3ee13c82510daa 0x8607d81d50041) (w 0x9e40d681e9022d 0x45e316811881f7 0x154c2df82b90bb9 0x47627f85dc8237)) (q (w 0x8401880fb0231 0x46c02f8295023a 0x8407d81168233 0x168408d81190296) (w 0x1772010c05f052a 0x154c01085d1054e 0x171c15885dc8043 0x4da010c5530042)))) (q (q (q (w 0x177202fc1af06f2 0x3ee2d0855302b2 0x40a08bc0f300dd 0x40e30d8619025e) (w 0x9aa08cc06d04c9 0x32c13540cd819a 0x50408080d88237 0xce019807e823b)) (q (w 0x78a03fc28903f5 0x72c229823f0432 0x47e10b84350732 0x8fc2a583b704fd) (w 0xd3a08fc211023e 0x98c26884fb0a12 0xd142008339034e 0x48620e80f70686))) (q (q (w 0xaa402a80f502a2 0xe8c2ce817d0b46 0x9fc17285210366 0x103c1c98435064a) (w 0x1c3402985670592 0x3d6064811f0422 0x35606a819d01fd 0x3dc09083d90162)) (q (w 0x1542d183a302a2 0x167424380e30552 0x152c113821d0432 0xb24207839301ea) (w 0x84438680530ace 0x17a02ac0c9023e 0x7140b680d700fe 0x140c1821d0432))))) (q (q (q (q (w 0x7bc36a854a800b 0x70408581af03ca 0xd942cd80050a42 0x3841d785a306ce) (w 0x844029805506be 0x1606483930e1a 0x14e17682e10005 0xd040d481bd0035)) (q (w 0x9cc0b083f901fe 0x3dc2078393050e 0xe5c07983d88037 0xfd4242405581ee) (w 0x8a405c8223030e 0x17e07481270ace 0x8a402f80590269 0x1b41a240598ace))) (q (q (w 0x3a402c405f81ee 0x6dc1ca805e80b3 0x46008803880ff 0x88a01cc5f50041) (w 0x41c127823f015e 0x24432640b1842e 0x35e32e80b08193 0x2b42ce40e18906)) (q (w 0x38e1208024815b 0x3619481910019 0x32202bc0570405 0x15dc167841d046a) (w 0x168c2cd85a90a8e 0x45405385ad0b3a 0x32611680e30b9e 0x59c02e804f0add)))) (q (q (q (w 0x154c2ef80250232 0xe408d80c90b8e 0x38432e80e3022a 0x4d40d381d28193) (w 0x37607b806d01ba 0x2b406484770009 0x29c2cd85a306ca 0x9406980dc800b)) (q (w 0x16b432e80d3859e 0xd940898513000a 0x29c2ce85a30b36 0x1628c80c90072) (w 0xe608d805d0231 0x159a064c47901c5 0x3242d6804f0072 0xf415681150a8e))) (q (q (w 0xe632e8005014e 0xe601c80a70b35 0xe4064c0a70b39 0x844029801a8073) (w 0x13a00dc04308f6 0x54c0578059007a 0x31c2cd8365055a 0x151c00d85ad0b46)) (q (w 0xe4053859d0086 0xaa40104005800a 0xe602a80c68037 0x6ec0e280d502d9) (w 0x62c0208023062e 0x8e123847b00aa 0x45a01ec16f009d 0x18840374041815e)))))) (q (q (q (q (q (w 0xbf41c580af01ca 0x24c29c80370cc2 0x2c42d68483059e 0x49c00d81df077e) (w 0x168411685770122 0x14406985ac806f 0x13cc2a380370b52 0x107421385130a36)) (q (w 0x1405385a30b42 0xde00d84090cba 0x1752029c1250159 0x3e40cb80130776) (w 0x49c0a080c5063a 0x4c080806e8027 0x2cc01a80f9004a 0xc7408d851501b6))) (q (q (w 0x18040b94013857a 0x2e4078813508ea 0xf202cc12700ba 0xefc009403d8562) (w 0x4e00280370cba 0x156c123847b0071 0x2cc02c4039800a 0x15cc08d851501b6)) (q (w 0xc742d485ef007a 0x16c001403d857a 0xcd415e82ef05c6 0x36a02cc31d08f6) (w 0x145405280af0066 0xc7408d822d018e 0xce23d80bb00b2 0x35c01c803d0146)))) (q (q (q (w 0x197400282bd0026 0x3140b94013806e 0x3e40368025023a 0x4c0294037824e) (w 0x29c04e400f801e 0x3a009c00f077e 0x27201cc06b01fa 0x56401c403d82b2)) (q (w 0x17f433e80be80a7 0x2a02cc2cf0c3a 0x2141098239007e 0x13b4330817b0612) (w 0x129c040807d00b2 0x134041820b0932 0x15dc2b3868102ce 0x8b401b80250232))) (q (q (w 0x16842d682cf00da 0x14402985970b4a 0x6c0098039007a 0x102432e800503be) (w 0xcc04e4013801e 0x1400982bd014e 0x6e007835f0cba 0x67c1b080230bad)) (q (w 0x3c00d80130052 0x197400b80c9000a 0x36241800c800b 0x1424a81570009) (w 0x3e0ad8014800b 0x14c404b808b0515 0x7e2009c2bb04a2 0xa1431d80db0062))))) (q (q (q (q (w 0x974084815d0402 0xc0d682bb04a2 0x184117838a8037 0x159c0cc8127043e) (w 0x244279851f05ae 0x340f885770a36 0x151c06b84830b5a 0x166c2d1841d000a)) (q (w 0x3605385a10b52 0x101c20580b10b59 0x133c2a3809100ea 0x29c2d0800d05fa) (w 0x197400d400d88be 0x9e4009848302ea 0x1ba006c005001a 0x4e01a80f9016e))) (q (q (w 0x94409482690525 0x1432e811b043e 0x3200dc01502b6 0x1974006c31d019a) (w 0xc03f82b30036 0x197400d8327064a 0x3400d4023800a 0xc74011802100fe)) (q (w 0xc9c19280030cba 0x3600780050036 0x6b40ae863b0c29 0x1534007c2bb04ba) (w 0xc9400180050cba 0x86006801b064e 0x3401081590b35 0xc002865d001e)))) (q (q (q (w 0xe00d8327064a 0x12ba006c1ab005d 0x134c0e181c90056 0x10b4217839109f6) (w 0x13ac27883e107ce 0x147c16986650cd6 0x17a42e282b5046a 0x2f41c3400f8b6e)) (q (w 0x4e07c8013068a 0xc4424f84df0925 0x3a00dc29d049a 0x17141b182d70132) (w 0x2dc0a68012801f 0x36a009c0f9036a 0x15a010c0350062 0xc2cf40238466))) (q (q (w 0x9d400340038b5e 0x284093811b0232 0x1a014c15b000f 0x28400b4007819e) (w 0x22408080d0802f 0x52015c0cb01b2 0x1c2ae80298052 0x4141a340078052)) (q (w 0x1b410784010806 0x1012014c0a101f2 0x28410781970d9a 0xc6050820e805f) (w 0x5ca019c0a1024d 0x28411f40378142 0xf605081068073 0x17201fc0a10489))))))) (q (q (q (q (q (q (w 0x28400540518142 0x2605080088017 0x23a029c0a100d9 0x28412740578142) (w 0x96050802480b7 0x10202ec0a10231 0x28402f40418142 0x186050811a80bf)) (q (w 0x15407f868701d9 0xba035c24708f6 0x1ae401483fb07fe 0xc7407c82bd0676) (w 0xe00185aa8053 0x157c01c80c50289 0x472017c0250066 0x1b607b8039018a))) (q (q (w 0x14c01985ed0be2 0xbe0178159004a 0x131200ac0150ab9 0xd60b68171006a) (w 0x5642e64075848e 0x1d203ec015000e 0x171407d85ed06f2 0x14c14a82af0556)) (q (w 0x1d6053807d002a 0x11fc2bc80550089 0x314220845f012a 0x9402980f7023a) (w 0x177400b85e50066 0x2c01680aa808b 0x21403d8079032a 0x12b40228313010e)))) (q (q (q (w 0x8c411082130586 0x129c08786610102 0x82c25c84a309da 0x15d416780590106) (w 0x1340b385b70bba 0x103400a805700ba 0x7c053802f00fa 0x31401b807504fa)) (q (w 0xcc02980f7023a 0x2e05385ed004a 0x69c004801d01d9 0x19a429484d504c6) (w 0x103402e804d02ce 0x31401b857505ba 0xcc02980f7023a 0x92c0084009804a))) (q (q (w 0x3ac02a804100d6 0x242f9847b018e 0x1d400585ed01ee 0x1f4017805d00c2) (w 0xaac07d4009814e 0x641c6805e8017 0x15e4295810300d2 0x74406f85f309ae)) (q (w 0x177412680b5059e 0x59c00b85d90e5a 0x15c02e804d004a 0x1f400480a7005e) (w 0x4605385ed002a 0x17200cc29d0bb1 0x10f4238401d80a2 0x5b4035810b02ee))))) (q (q (q (q (w 0x3dc0128053048e 0xc8c2bc404188f6 0x14140e383f9010a 0x20402085c50186) (w 0x17cc253845d08f6 0x2a404f84d909a2 0xac00e807305ba 0x17b42f2824d01ee)) (q (w 0x5c00380310bb2 0x134012816700a6 0xbc206805700ba 0x29c00480190022) (w 0x1672004c01500fa 0x16b2008c009000e 0x14c01985a900da 0x50a00cc009004a))) (q (q (w 0x11fc33282310216 0x16ac00180050856 0x11040b38033000e 0x16a407b827d081a) (w 0x2c00c856705ba 0x742d086810022 0x2403080250a8e 0x91c15e80348007)) (q (w 0x16ac158804f008e 0x151c2b380f70006 0x5c030801d0b52 0x24012816700a6) (w 0x16ba001c0190022 0x16ac3408005016a 0x17402680070a8e 0x167c015801d0022)))) (q (q (q (w 0x9407b85a10006 0x242d4800900a6 0x240038042800b 0xe2001c0050006) (w 0x9405385f1007a 0x1bc0808142800b 0x13b407c80630e12 0x15d41688059001e)) (q (w 0x2c0ac85e50bba 0xcc002840d002a 0x940b38053002e 0x74001805d009a) (w 0x9a004c07d00c2 0x18742fe865907d2 0x182431f82148017 0x3e01986690a46))) (q (q (w 0x12c03280210025 0x174003829500e2 0x18400e8003077e 0x3401d80228023) (w 0x39c016807700ce 0x5fc07781950222 0x15c019814300b6 0x1e401485c50136)) (q (w 0x129c040808d00f6 0x82c25c84a30986 0x15e400880830016 0xb7400785f30c36) (w 0x5642db85e50aea 0x14220840d002a 0x7c00e800900fa 0x59c00b803300c2)))))) (q (q (q (w 0xc02e804d004a 0x634086400d80ae 0x1cc2bc803700a2 0xcc00380010036) (w 0x1f4001802500ba 0x5c2f28009000a 0x29c2ae800d0bb2 0x1440c5810c8003)) (q (w 0x17cc02e8033007e 0x772000c0a70002 0x5fc06081950782 0xe3c0e48143028a) (w 0x5a4222806902d6 0x12e427e852b0092 0x2a416e800b09ae 0x157414e800100e6))) (q (q (w 0x29c2db85e50bb2 0x5c01980070012 0x174026802502ce 0x1034001800d00ae) (w 0x13a000c07d000a 0x16b42d5809d0562 0x16742b3803d0072 0x1c030801d0a8e)) (w 0xefc0128167002e 0x36180010006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2607066 : (runProg 5 (evenMask 217) (s2607066,get4 s2607066 0) p2607066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h64 h75 h76 h81 h91 h96 h114 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2607066 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1870,(R u121 Z2943 121),(R (R u1 Z18 1) u5 5)⟩,⟨Z694,Z2192,(R (R Z3315 u96 96) u124 124),Z694⟩,⟨(R u85 Z1157 85),Z2387,Z3789,(R u85 Z1157 85)⟩,⟨Z1557,(R u37 (R u21 Z2716 21) 37),(R Z4019 u96 96),Z1557⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1960 37),(R u57 Z3010 57),(R u1 Z103 1)⟩,⟨Z796,Z2229,Z3425,Z796⟩,⟨(R Z1232 u96 96),Z2417,Z3868,(R Z1232 u96 96)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2803,(R Z4070 u96 96),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z401,Z2048,Z3158,Z401⟩,⟨Z936,(R (R Z2272 u76 76) u124 124),Z3652,Z936⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R u114 Z2588 114),(R Z3920 u76 76),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1770,Z2872,Z4107,Z1770⟩⟩,⟨⟨Z504,Z2138,(R Z3232 u64 64),Z504⟩,⟨(R Z1041 u92 92),Z2358,Z3721,(R Z1041 u92 92)⟩,⟨(R u85 Z1482 85),Z2652,(R Z3939 u76 76),(R u85 Z1482 85)⟩,⟨Z1842,(R u57 Z2919 57),Z4148,Z1842⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 Z1894 101),(R u57 Z2949 57),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z747,Z2201,Z3319,Z747⟩,⟨(R u85 Z1168 85),Z2391,Z3830,(R u85 Z1168 85)⟩,⟨(R u91 Z1591 91),(R u101 (R u85 Z2742 85) 101),Z4030,(R u91 Z1591 91)⟩⟩,⟨⟨(R Z139 u75 75),(R u101 Z1995 101),Z3105,(R Z139 u75 75)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2235,Z3467,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1268 121),Z2427,Z3876,(R u121 Z1268 121)⟩,⟨Z1723,Z2813,(R Z4075 u96 96),Z1723⟩⟩,⟨⟨(R u65 Z437 65),Z2056,(R Z3184 u64 64),(R u65 Z437 65)⟩,⟨Z969,Z2329,Z3665,Z969⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u114 Z2593 114),(R Z3926 u76 76),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z1782,Z2888,Z4117,Z1782⟩⟩,⟨⟨Z516,Z2143,(R Z3236 u64 64),Z516⟩,⟨(R u85 Z1060 85),Z2365,Z3756,(R u85 Z1060 85)⟩,⟨Z1504,Z2664,Z3948,Z1504⟩,⟨Z1848,(R u57 Z2924 57),(R Z4156 u124 124),Z1848⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1907 37),(R u121 Z2978 121),(R u65 Z63 65)⟩,⟨Z784,(R (R Z2221 u75 75) u123 123),Z3325,Z784⟩,⟨Z1191,Z2401,Z3858,Z1191⟩,⟨(R u91 Z1598 91),Z2768,Z4043,(R u91 Z1598 91)⟩⟩,⟨⟨Z177,Z2011,(R u57 Z3117 57),Z177⟩,⟨(R u114 Z922 114),Z2239,Z3525,(R u114 Z922 114)⟩,⟨Z1288,(R Z2460 u64 64),Z3881,Z1288⟩,⟨(R u114 Z1752 114),Z2838,Z4082,(R u114 Z1752 114)⟩⟩,⟨⟨Z474,(R u121 Z2093 121),Z3204,Z474⟩,⟨(R u91 Z982 91),Z2342,Z3707,(R u91 Z982 91)⟩,⟨(R u28 Z1409 28),Z2618,(R Z3930 u76 76),(R u28 Z1409 28)⟩,⟨Z1798,Z2906,Z4124,Z1798⟩⟩,⟨⟨Z525,Z2164,(R Z3260 u123 123),Z525⟩,⟨(R u85 Z1104 85),Z2372,Z3761,(R u85 Z1104 85)⟩,⟨Z1520,(R u114 Z2676 114),Z3954,Z1520⟩,⟨Z1857,(R u121 Z2931 121),(R Z4165 u124 124),Z1857⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1933 101),(R u121 Z2982 121),(R u65 Z70 65)⟩,⟨Z790,Z2225,Z3339,Z790⟩,⟨Z1215,Z2412,Z3862,Z1215⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2793,(R Z4066 u96 96),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R Z189 u76 76),Z2034,(R u121 Z3138 121),(R Z189 u76 76)⟩,⟨Z926,Z2243,Z3615,Z926⟩,⟨(R Z1337 u92 92),Z2488,(R Z3903 u96 96),(R Z1337 u92 92)⟩,⟨(R u114 Z1757 114),Z2842,(R Z4098 u124 124),(R u114 Z1757 114)⟩⟩,⟨⟨Z491,(R u121 Z2106 121),Z3208,Z491⟩,⟨(R Z1037 u92 92),Z2346,Z3715,(R Z1037 u92 92)⟩,⟨(R u28 Z1413 28),(R Z2644 u123 123),(R Z3935 u76 76),(R u28 Z1413 28)⟩,⟨Z1808,Z2911,(R Z4130 u124 124),Z1808⟩⟩,⟨⟨Z619,Z2168,Z3293,Z619⟩,⟨(R u21 Z1130 21),Z2377,Z3774,(R u21 Z1130 21)⟩,⟨Z1544,(R u114 Z2685 114),(R Z3978 u124 124),Z1544⟩,⟨Z1866,(R u121 Z2939 121),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),(R u65 Z23 65)⟩,⟨Z697,Z2193,(R (R Z3316 u96 96) u124 124),Z697⟩,⟨(R u85 Z1158 85),Z2388,Z3823,(R u85 Z1158 85)⟩,⟨Z1562,(R u37 (R u21 Z2719 21) 37),Z4021,Z1562⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1970 37),(R u57 Z3011 57),(R u65 Z117 65)⟩,⟨Z797,Z2230,Z3433,Z797⟩,⟨Z1235,Z2418,Z3873,Z1235⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2806,(R Z4072 u96 96),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z405,Z2049,(R Z3179 u64 64),Z405⟩,⟨(R Z957 u27 27),(R u37 Z2291 37),Z3653,(R Z957 u27 27)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u114 Z2589 114),(R Z3922 u76 76),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,⟨Z1771,(R Z2880 u64 64),Z4110,Z1771⟩⟩,⟨⟨Z505,Z2139,(R Z3233 u64 64),Z505⟩,⟨(R u21 Z1052 21),Z2359,Z3722,(R u21 Z1052 21)⟩,⟨(R u85 Z1488 85),Z2653,Z3940,(R u85 Z1488 85)⟩,⟨Z1844,(R u57 Z2921 57),Z4150,Z1844⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1895 101),(R u57 Z2950 57),(R u1 Z36 1)⟩,⟨Z749,(R Z2217 u123 123),Z3321,Z749⟩,⟨(R u85 Z1170 85),Z2392,Z3833,(R u85 Z1170 85)⟩,⟨(R u91 Z1592 91),(R u101 (R u85 Z2746 85) 101),(R Z4031 u124 124),(R u91 Z1592 91)⟩⟩,⟨⟨Z141,(R u101 Z1996 101),(R u57 Z3106 57),Z141⟩,⟨(R u21 (R u1 Z847 1) 21),Z2236,Z3501,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 Z1271 121),Z2435,Z3878,(R u121 Z1271 121)⟩,⟨Z1727,Z2823,(R (R Z4076 u96 96) u124 124),Z1727⟩⟩,⟨⟨(R u65 Z441 65),Z2057,Z3193,(R u65 Z441 65)⟩,⟨(R u91 Z970 91),Z2335,Z3668,(R u91 Z970 91)⟩,⟨(R u28 Z1405 28),Z2606,(R Z3927 u76 76),(R u28 Z1405 28)⟩,⟨Z1785,Z2896,Z4119,Z1785⟩⟩,⟨⟨Z517,Z2152,Z3252,Z517⟩,⟨(R u85 Z1062 85),Z2367,Z3758,(R u85 Z1062 85)⟩,⟨Z1514,Z2665,Z3950,Z1514⟩,⟨Z1849,(R u57 Z2925 57),(R Z4157 u124 124),Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1909 37),(R u121 Z2979 121),(R u65 Z65 65)⟩,⟨Z786,(R (R Z2222 u75 75) u123 123),Z3327,Z786⟩,⟨Z1196,Z2408,Z3859,Z1196⟩,⟨(R Z1603 u96 96),(R u114 Z2790 114),Z4046,(R Z1603 u96 96)⟩⟩,⟨⟨Z179,Z2017,(R u57 Z3118 57),Z179⟩,⟨Z923,Z2240,Z3559,Z923⟩,⟨Z1331,(R Z2461 u64 64),Z3883,Z1331⟩,⟨Z1753,Z2839,Z4084,Z1753⟩⟩,⟨⟨Z477,(R u121 Z2096 121),Z3205,Z477⟩,⟨Z989,Z2343,Z3708,Z989⟩,⟨(R u28 Z1410 28),Z2639,(R Z3931 u76 76),(R u28 Z1410 28)⟩,⟨Z1799,Z2907,Z4126,Z1799⟩⟩,⟨⟨(R Z533 u27 27),Z2165,(R Z3262 u123 123),(R Z533 u27 27)⟩,⟨(R u85 Z1106 85),Z2373,Z3762,(R u85 Z1106 85)⟩,⟨Z1532,(R u114 Z2677 114),Z3957,Z1532⟩,⟨Z1859,(R u121 Z2932 121),(R Z4166 u124 124),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),(R u57 Z3000 57),(R u65 Z71 65)⟩,⟨Z792,Z2226,Z3341,Z792⟩,⟨Z1220,Z2413,Z3863,Z1220⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2794,(R Z4067 u96 96),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z265,Z2042,(R u121 Z3143 121),Z265⟩,⟨(R u114 Z927 114),Z2251,Z3619,(R u114 Z927 114)⟩,⟨(R Z1338 u92 92),(R Z2511 u50 50),(R Z3915 u124 124),(R Z1338 u92 92)⟩,⟨(R u114 Z1758 114),Z2855,Z4100,(R u114 Z1758 114)⟩⟩,⟨⟨Z495,(R u121 Z2109 121),Z3209,Z495⟩,⟨Z1038,Z2347,Z3716,Z1038⟩,⟨(R u28 Z1414 28),(R Z2645 u123 123),(R Z3936 u76 76),(R u28 Z1414 28)⟩,⟨Z1811,(R u57 Z2914 57),Z4136,Z1811⟩⟩,⟨⟨Z621,Z2169,Z3298,Z621⟩,⟨(R u21 Z1142 21),Z2379,Z3784,(R u21 Z1142 21)⟩,⟨Z1545,(R u114 Z2686 114),Z3979,Z1545⟩,⟨Z1867,(R u121 Z2940 121),Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u101 Z1889 101),(R (R u121 Z2945 121) u123 123),(R u65 Z27 65)⟩,⟨Z737,Z2194,Z3317,Z737⟩,⟨(R u85 Z1159 85),Z2389,Z3828,(R u85 Z1159 85)⟩,⟨Z1563,(R u37 (R u21 Z2720 21) 37),Z4024,Z1563⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1972 37),(R u57 Z3013 57),(R u65 Z118 65)⟩,⟨(R (R Z824 u76 76) u96 96),Z2231,Z3439,(R (R Z824 u76 76) u96 96)⟩,⟨(R Z1256 u27 27),Z2420,Z3874,(R Z1256 u27 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2811,(R Z4073 u96 96),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u1 Z408 1),Z2051,(R Z3181 u64 64),(R u1 Z408 1)⟩,⟨(R u91 Z967 91),(R u101 Z2304 101),Z3661,(R u91 Z967 91)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u114 Z2590 114),(R Z3923 u76 76),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,⟨Z1773,(R Z2881 u64 64),(R Z4111 u124 124),Z1773⟩⟩,⟨⟨(R Z507 u76 76),Z2140,(R Z3234 u64 64),(R Z507 u76 76)⟩,⟨(R u21 Z1057 21),Z2361,Z3724,(R u21 Z1057 21)⟩,⟨Z1496,Z2655,Z3943,Z1496⟩,⟨Z1845,(R u57 Z2922 57),(R Z4151 u124 124),Z1845⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1898 101),(R u57 Z2952 57),(R u1 Z39 1)⟩,⟨Z781,(R (R Z2219 u75 75) u123 123),Z3322,Z781⟩,⟨Z1182,Z2395,Z3835,Z1182⟩,⟨(R u91 Z1596 91),Z2753,Z4033,(R u91 Z1596 91)⟩⟩,⟨⟨Z150,(R u101 Z1998 101),(R u57 Z3111 57),Z150⟩,⟨(R u21 (R u1 Z849 1) 21),Z2237,Z3521,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2437,Z3879,(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1749,Z2824,(R Z4077 u96 96),Z1749⟩⟩,⟨⟨Z459,(R u57 Z2067 57),Z3199,Z459⟩,⟨(R u91 Z971 91),Z2336,Z3670,(R u91 Z971 91)⟩,⟨(R u28 Z1406 28),Z2615,(R Z3928 u76 76),(R u28 Z1406 28)⟩,⟨Z1788,Z2899,(R Z4121 u124 124),Z1788⟩⟩,⟨⟨Z519,Z2156,(R Z3258 u123 123),Z519⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2369,Z3759,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1515,Z2667,Z3951,Z1515⟩,⟨Z1854,(R u57 Z2926 57),(R Z4162 u124 124),Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u37 Z1911 37),(R u121 (R u114 Z2980 114) 121),(R u65 Z66 65)⟩,⟨Z787,Z2223,Z3328,Z787⟩,⟨Z1197,Z2409,Z3860,Z1197⟩,⟨(R Z1630 u64 64),(R u114 Z2791 114),(R Z4047 u124 124),(R Z1630 u64 64)⟩⟩,⟨⟨Z183,Z2028,(R u121 Z3132 121),Z183⟩,⟨(R u114 Z924 114),Z2241,Z3560,(R u114 Z924 114)⟩,⟨(R Z1335 u92 92),Z2482,Z3885,(R Z1335 u92 92)⟩,⟨(R u114 Z1754 114),Z2840,Z4086,(R u114 Z1754 114)⟩⟩,⟨⟨Z478,(R u121 Z2100 121),Z3206,Z478⟩,⟨Z1016,Z2344,Z3710,Z1016⟩,⟨(R u28 Z1411 28),(R Z2641 u123 123),(R Z3933 u76 76),(R u28 Z1411 28)⟩,⟨Z1800,Z2909,Z4128,Z1800⟩⟩,⟨⟨Z566,Z2166,(R Z3263 u123 123),Z566⟩,⟨(R u85 Z1107 85),Z2374,Z3763,(R u85 Z1107 85)⟩,⟨Z1533,Z2680,(R Z3958 u124 124),Z1533⟩,⟨Z1862,(R u121 Z2933 121),Z1862,Z1862⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u101 Z1936 101),(R u57 Z3001 57),(R u1 Z89 1)⟩,⟨Z793,Z2227,Z3412,Z793⟩,⟨Z1221,Z2414,Z3864,Z1221⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u114 Z2796 114),(R Z4068 u96 96),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R Z352 u69 69),Z2043,(R u121 Z3144 121),(R Z352 u69 69)⟩,⟨(R u114 Z928 114),Z2254,Z3620,(R u114 Z928 114)⟩,⟨Z1339,(R u121 (R u114 Z2516 114) 121),(R Z3918 u76 76),Z1339⟩,⟨Z1760,Z2856,Z4103,Z1760⟩⟩,⟨⟨Z502,Z2117,Z3210,Z502⟩,⟨(R Z1039 u92 92),Z2348,Z3718,(R Z1039 u92 92)⟩,⟨(R u21 Z1458 21),(R Z2646 u123 123),(R (R Z3937 u76 76) u124 124),(R u21 Z1458 21)⟩,⟨Z1813,(R u57 Z2915 57),(R Z4138 u124 124),Z1813⟩⟩,⟨⟨Z622,Z2170,Z3304,Z622⟩,⟨(R u21 Z1144 21),Z2382,Z3786,(R u21 Z1144 21)⟩,⟨(R Z1547 u96 96),(R u114 Z2689 114),(R Z3987 u96 96),(R Z1547 u96 96)⟩,⟨Z1868,(R u121 Z2941 121),Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u101 Z1890 101),(R u57 Z2947 57),(R u65 Z32 65)⟩,⟨Z740,Z2195,Z3318,Z740⟩,⟨(R u85 Z1166 85),Z2390,Z3829,(R u85 Z1166 85)⟩,⟨(R Z1574 u27 27),(R u101 (R u85 Z2736 85) 101),Z4028,(R Z1574 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1974 37),(R Z3073 u64 64),(R u65 Z130 65)⟩,⟨(R (R Z826 u76 76) u96 96),Z2233,Z3458,(R (R Z826 u76 76) u96 96)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2425,Z3875,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1712,Z2812,(R Z4074 u96 96),Z1712⟩⟩,⟨⟨(R u1 Z420 1),Z2054,(R Z3182 u64 64),(R u1 Z420 1)⟩,⟨Z968,Z2325,Z3663,Z968⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u114 Z2591 114),(R (R Z3925 u76 76) u96 96),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩,⟨Z1774,(R Z2884 u64 64),Z4115,Z1774⟩⟩,⟨⟨Z513,Z2141,(R Z3235 u64 64),Z513⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2362,Z3752,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,Z2656,(R Z3946 u96 96),Z1500⟩,⟨Z1846,(R u57 Z2923 57),Z4152,Z1846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2977 114) 121),(R u1 Z44 1)⟩,⟨Z783,(R (R Z2220 u75 75) u123 123),Z3323,Z783⟩,⟨Z1190,Z2399,Z3854,Z1190⟩,⟨(R u91 Z1597 91),Z2767,(R Z4035 u96 96),(R u91 Z1597 91)⟩⟩,⟨⟨Z156,(R u101 Z1999 101),(R u57 Z3112 57),Z156⟩,⟨Z920,Z2238,Z3524,Z920⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2458 u64 64),Z3880,(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u114 Z1750 114),Z2837,(R Z4078 u96 96),(R u114 Z1750 114)⟩⟩,⟨⟨Z472,(R u57 Z2076 57),Z3200,Z472⟩,⟨(R u91 Z980 91),Z2341,Z3689,(R u91 Z980 91)⟩,⟨(R u28 Z1407 28),Z2616,(R Z3929 u76 76),(R u28 Z1407 28)⟩,⟨Z1796,Z2901,Z4122,Z1796⟩⟩,⟨⟨Z521,Z2158,(R Z3259 u123 123),Z521⟩,⟨Z1076,Z2370,Z3760,Z1076⟩,⟨Z1516,(R u114 Z2674 114),Z3952,Z1516⟩,⟨Z1855,(R u57 Z2929 57),Z4163,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1915 37),(R u121 (R u114 Z2981 114) 121),(R u65 Z69 65)⟩,⟨Z789,Z2224,Z3331,Z789⟩,⟨Z1202,Z2411,Z3861,Z1202⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u114 Z2792 114),(R Z4065 u96 96),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z186,Z2031,(R u121 Z3137 121),Z186⟩,⟨(R u114 Z925 114),Z2242,Z3611,(R u114 Z925 114)⟩,⟨(R Z1336 u92 92),Z2486,(R Z3895 u76 76),(R Z1336 u92 92)⟩,⟨(R u114 Z1755 114),Z2841,(R Z4097 u124 124),(R u114 Z1755 114)⟩⟩,⟨⟨Z480,(R u121 Z2102 121),Z3207,Z480⟩,⟨Z1027,Z2345,Z3713,Z1027⟩,⟨(R u28 Z1412 28),(R Z2642 u123 123),(R Z3934 u76 76),(R u28 Z1412 28)⟩,⟨Z1801,Z2910,Z4129,Z1801⟩⟩,⟨⟨Z587,Z2167,Z3292,Z587⟩,⟨(R u85 Z1111 85),Z2375,Z3773,(R u85 Z1111 85)⟩,⟨Z1543,Z2683,(R Z3966 u96 96),Z1543⟩,⟨Z1865,(R u121 Z2934 121),Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1937 101),(R u57 Z3002 57),(R u1 Z102 1)⟩,⟨Z795,Z2228,Z3424,Z795⟩,⟨Z1227,Z2416,Z3866,Z1227⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),(R Z4069 u96 96),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z366,Z2045,(R u121 Z3150 121),Z366⟩,⟨(R u114 Z929 114),Z2260,Z3645,(R u114 Z929 114)⟩,⟨(R Z1340 u92 92),(R u114 Z2586 114),(R Z3919 u76 76),(R Z1340 u92 92)⟩,⟨Z1765,Z2859,Z4105,Z1765⟩⟩,⟨⟨Z503,Z2135,Z3211,Z503⟩,⟨(R Z1040 u92 92),Z2356,Z3719,(R Z1040 u92 92)⟩,⟨(R u85 Z1475 85),Z2647,(R Z3938 u76 76),(R u85 Z1475 85)⟩,⟨Z1818,(R u57 Z2917 57),Z4139,Z1818⟩⟩,⟨⟨Z651,Z2191,(R (R Z3313 u96 96) u124 124),Z651⟩,⟨(R u85 Z1156 85),Z2385,Z3787,(R u85 Z1156 85)⟩,⟨Z1553,Z2692,(R Z4011 u124 124),Z1553⟩,⟨Z1869,(R u121 Z2942 121),Z1869,Z1869⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2607066 ok2607066)
