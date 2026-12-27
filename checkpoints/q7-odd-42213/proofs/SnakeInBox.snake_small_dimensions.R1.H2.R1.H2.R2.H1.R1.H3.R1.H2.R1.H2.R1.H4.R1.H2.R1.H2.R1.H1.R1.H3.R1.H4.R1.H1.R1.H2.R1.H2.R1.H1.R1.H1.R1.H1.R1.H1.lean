import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3416479) (lf 141838207991812) (lf 141838207991812)) (lf 7315365933) (lf 121510330671253) (lf 1648378493358686254)) (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 12752142502) (lf 1794139) (lf 8523800663)) (node (lf 47830433718279) (lf 125908377182341) (lf 69825364418591) (lf 141304359002337)) (node (lf 53328528744465) (lf 14027432133) (lf 108203214782563847118798918) (lf 3342667))) (node (node (node (lf 13221601413) (lf 86871619387416) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 122060287959250) (lf 17248936113)) (node (node (lf 114910844690577) (lf 138552827412566) (lf 114910844690577) (lf 114910844690577)) (lf 9224227824150620029082) (lf 51133398294557) (lf 17114833147)) (node (lf 118757994471560) (lf 113812943986823) (lf 122609976598687) (lf 3326211)) (node (lf 55528894341157) (lf 100949364644900102929432590) (lf 57731273498665) (lf 3391835))) (node (node (node (lf 891803995215036551) (lf 1277980) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879686289) (lf 66526963769429) (lf 958547)) (node (lf 1220629) (lf 1135011022429913244) (lf 121510733455517) (lf 141304224653501)) (node (lf 33537319477269) (lf 99135754527527676485877768) (lf 106390194929469984315408416) (lf 3522845)) (node (lf 1324083581899038726) (lf 12396644407632502292496) (lf 136904835915977) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 4094074917) (lf 119311441666201) (lf 1728691)) (node (lf 117110136283283) (lf 55530505183301) (lf 9298154428528259072156) (lf 141304358756543)) (node (lf 52228882915351) (lf 8560262142083443769480) (lf 107598678076773038304280644) (lf 3309887)) (node (lf 97318121808009) (lf 6107619411) (lf 68726792429613) (lf 3482023)))) (node (node (node (node (lf 9798992004) (lf 3359103) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 990909030104334484) (lf 16040911023)) (node (node (lf 112711552966797) (lf 136352864600136) (lf 112711552966797) (lf 112711552966797)) (lf 8120508441) (lf 104576584825608357357961242) (lf 113643749955258445950943320)) (node (lf 1253401) (lf 1026937276964839556) (lf 140202833862875) (lf 17249050873)) (node (lf 88521357598865) (lf 15906480325) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 1777753) (lf 17248919761)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810925) (lf 53332555767837) (lf 17114816699)) (node (lf 50029859676187) (lf 127008023109831) (lf 8265145767599913156766) (lf 3547567)) (node (lf 125905692598437) (lf 14027448463) (lf 66527500738633) (lf 3211615))) (node (node (node (lf 40133852209159) (lf 125354795368476) (lf 40133852209159) (lf 40133852209159)) (lf 3959840787) (lf 66526426865689) (lf 974899)) (node (lf 46731190542357) (lf 69823216705567) (lf 123709890928797) (lf 1153060609606910140)) (node (lf 88521223397525) (lf 119311039013063) (lf 9445746397716005191840) (lf 3227943)) (node (lf 11342766215) (lf 123709085556937) (lf 15638241481) (lf 3408231))) (node (node (node (lf 110512261111941) (lf 138550545711156) (lf 110512261111941) (lf 110512261111941)) (lf 93091568025196665124454420) (lf 123709622493337) (lf 8121131093)) (node (lf 99516071190661) (lf 55531042086981) (lf 69825498701915) (lf 1153061709118554302)) (node (lf 122608365609119) (lf 1695949) (lf 130307497435301) (lf 3162439)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 15906676941) (lf 3506547)))) (node (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (lf 12684992653) (lf 103366625961301253300994070) (lf 140203773452495)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 4094124083) (lf 14967070931) (lf 16712007896)) (node (lf 84628054144109948558278664) (lf 56630687899719) (lf 123710025162911) (lf 1157564759124410592)) (node (lf 123705863938201) (lf 5436465223) (lf 1071984270166999238) (lf 3539285))) (node (node (node (lf 2617368583) (lf 125354526933016) (lf 2617368583) (lf 2617368583)) (lf 16040452239) (lf 48934106603545) (lf 1153052362330144944)) (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 103916399665309) (lf 51132995575837) (lf 70926889492573)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 53332690051153) (lf 3490067)) (node (lf 99517413499013) (lf 16040845519) (lf 13282128667113555558440) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 1294366) (lf 40134926082057) (lf 40134926082057)) (lf 12148170899) (lf 123709622509781) (lf 811091)) (node (lf 46732801187861) (lf 140200551866527) (lf 139103053717709) (lf 2089087)) (node (lf 8117288054694580748428) (lf 114912455598217) (lf 1859683) (lf 3162411)) (node (lf 15503515783) (lf 14027432081) (lf 128108474212521) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 1753174) (lf 110512261243017) (lf 110512261243017)) (lf 103366241173652) (lf 136904298930377) (lf 8389566517)) (node (lf 117108525670533) (lf 125907840344261) (lf 53332690001951) (lf 2105473)) (node (lf 999903581619609742) (lf 1679437) (lf 1062975421309026468) (lf 3424585)) (node (lf 483375) (lf 51132995510293) (lf 15906480301) (lf 3424633)))) (node (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 122610110882003) (lf 16040960233)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 16845873339) (lf 53332555817045) (lf 8389615707)) (node (lf 87971199090824) (lf 56630687883271) (lf 140202699612375) (lf 3227907)) (node (lf 1351717) (lf 7449731143) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 66526426882121) (lf 1153051262549885104)) (node (lf 10403094675) (lf 139100905971885) (lf 123709890978005) (lf 114852675792889672658288700)) (node (lf 837756402579759250) (lf 44535120453701) (lf 106390194929471084095537232) (lf 3375385)) (node (lf 1026915284316102788) (lf 53331750412361) (lf 128108608659625) (lf 3228003))) (node (node (node (lf 92919001325703) (lf 126454441230366) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 123709622509769) (lf 2056403)) (node (lf 99516071190675) (lf 140200551768223) (lf 9298167940976811344076) (lf 115457138711704186634747966)) (node (lf 34636831121435) (lf 8560262142083443769540) (lf 15436906723) (lf 3506485)) (node (lf 89464347790445215167578120) (lf 1728595) (lf 136904835670185) (lf 3211631))) (node (node (node (lf 15944059559941) (lf 2031736) (lf 15944059559941) (lf 15944059559941)) (lf 12752142502) (lf 9150593986187843240136) (lf 8523817079)) (node (lf 7822122132367603810436) (lf 125907571875973) (lf 69825364451415) (lf 70926889590881)) (node (lf 53328528793625) (lf 5436448781) (lf 61029942616103) (lf 3195211)) (node (lf 1532079) (lf 102762974708232082422267924) (lf 1135037413527748780) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 990910679573217476) (lf 1648386740299874350)) (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 3557105689) (lf 6376104027) (lf 7986798679)) (node (lf 47830836371475) (lf 954875284611965060) (lf 105784551419033653416149022) (lf 17249067257)) (node (lf 88521357631641) (lf 14832771277) (lf 108203214782563847118798886) (lf 3359055))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 118761685926086) (lf 17248919785)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1548349) (lf 68725718605853) (lf 16980599003)) (node (lf 972865490711117960) (lf 127008023060679) (lf 140202699579551) (lf 3350935)) (node (lf 10773132750418941878276) (lf 14027448519) (lf 66527500755017) (lf 3440987))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 53332287332377) (lf 1007735)) (node (lf 46730922074131) (lf 1135011022429847708) (lf 139103053766813) (lf 141304224522429)) (node (lf 85837127537679366701088780) (lf 99135754527527676485861384) (lf 141302345490593) (lf 3522847)) (node (lf 11745435815) (lf 123709085573321) (lf 136904835915945) (lf 3457381))) (node (node (node (lf 110510650499205) (lf 1474612) (lf 110510650499205) (lf 110510650499205)) (lf 4094074901) (lf 136903762043033) (lf 137454121795762)) (node (lf 86321931657349) (lf 55531042054213) (lf 9298167940976408625308) (lf 140204578693311)) (node (lf 86441664369572614550798358) (lf 8560262142083443753096) (lf 107598678058756990325784612) (lf 3350935)) (node (lf 128104447385737) (lf 5839151123) (lf 1639370194458083372) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 990910679573102740) (lf 17114718415)) (node (node (lf 774704907479523460) (lf 138551887888456) (lf 774704907479523460) (lf 774704907479523460)) (lf 171527303921688) (lf 14967087323) (lf 140754200363224)) (node (lf 18143619768341) (lf 1630279) (lf 123710025195679) (lf 141304224751841)) (node (lf 123705863954585) (lf 13758931085) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 53332287348821) (lf 17248919729)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570810909) (lf 68725987057741) (lf 1144052860663316666)) (node (lf 50029725442067) (lf 118211393151111) (lf 9371954918371161129118) (lf 3383707)) (node (lf 99517145063557) (lf 14966972615) (lf 66527500738601) (lf 3293535))) (node (node (node (lf 40133852209157) (lf 136349911810076) (lf 40133852209157) (lf 40133852209157)) (lf 1378133375302656018) (lf 66526963769417) (lf 1007715)) (node (lf 46730922074117) (lf 1432179320012783646) (lf 139103322218701) (lf 1153060609606779068)) (node (lf 88521223348365) (lf 114912455614601) (lf 9445746397716005126304) (lf 3309863)) (node (lf 15503532199) (lf 14027432137) (lf 15638241449) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 139650057355316) (lf 92919001391241) (lf 92919001391241)) (lf 103915996995749) (lf 136903762026697) (lf 8121131061)) (node (lf 117108257235077) (lf 55531042021381) (lf 53332690034719) (lf 1153061709118423230)) (node (lf 855771900802187406) (lf 1794253) (lf 1062977070778040516) (lf 3227975)) (node (lf 1044928033423917192) (lf 14698602707) (lf 15906676909) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 3309953) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 103367511432038939215151126) (lf 140203773452463)) (node (node (lf 96217938927759) (lf 136353669906516) (lf 96217938927759) (lf 96217938927759)) (lf 4228341811) (lf 14967070875) (lf 140754200363224)) (node (lf 88520954912905) (lf 47833655336967) (lf 140202833862863) (lf 3162371)) (node (lf 123705863905425) (lf 6376005711) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 53332287348809) (lf 1071986469257216176)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 139100906021045) (lf 68725718556701) (lf 70926889492541)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 53332690051105) (lf 3178773)) (node (lf 125906229502117) (lf 16040714383) (lf 15638257893) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 116558836432926) (lf 84122371432583) (lf 84122371432583)) (lf 1532083) (lf 119311441764553) (lf 811059)) (node (lf 46732801122309) (lf 12819226783) (lf 121510330736797) (lf 70927023726687)) (node (lf 8117414157133615939732) (lf 128107668906181) (lf 6913040483) (lf 3309867)) (node (lf 1035923583082487942) (lf 15101206729) (lf 16712016073) (lf 3178861))) (node (node (node (lf 6198790635083801870468) (lf 1835104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517749035156) (lf 123709622395033) (lf 7852564565)) (node (lf 117110136348821) (lf 112713432342661) (lf 69825498701903) (lf 70927023841401)) (node (lf 1318945) (lf 5436448837) (lf 1062977070777794724) (lf 3457353)) (node (lf 163831125229612) (lf 102762974726248130400632900) (lf 139104127590605) (lf 3449251)))) (node (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 119311441748167) (lf 17248936173)) (node (node (lf 927837191354310790) (lf 125358687682646) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819325083) (lf 68725987057755) (lf 8389615675)) (node (lf 972865490711117960) (lf 12027736546106405347334) (lf 122610245099679) (lf 3252619)) (node (lf 55528357437477) (lf 5302181903) (lf 1908841) (lf 3490135))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 48934106505241) (lf 974965)) (node (lf 12013707411) (lf 139100905971869) (lf 139103322218715) (lf 114852675792889672121417788)) (node (lf 981886983818403986) (lf 57729796874311) (lf 106389051217826615441096736) (lf 3408153)) (node (lf 1026919682631049348) (lf 53331750395977) (lf 16712016103) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 1376296) (lf 110511187370119) (lf 110511187370119)) (lf 3557187621) (lf 136904298930391) (lf 2056371)) (node (lf 117108257235091) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 115457138711704186634616894)) (node (lf 34636831121431) (lf 7969930299079227113608) (lf 1876069) (lf 3522869)) (node (lf 97318121824421) (lf 5839167571) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 2064508) (lf 24740957921293) (lf 24740957921293)) (lf 1556658) (lf 8265118743802991411352) (lf 8121147495)) (node (lf 7822230220957683957892) (lf 125908377247941) (lf 69825364451359) (lf 1729453183866994784)) (node (lf 53328528793617) (lf 6241755205) (lf 57731273252903) (lf 3244363)) (node (lf 12483674284) (lf 102762974726248130400518164) (lf 1957999) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 990910679573217428) (lf 17114718439)) (node (node (lf 112710479126669) (lf 125357748158536) (lf 112710479126669) (lf 112710479126669)) (lf 8120606761) (lf 6376087635) (lf 2039929)) (node (lf 47830836371463) (lf 1026932878649892996) (lf 105785658228184424664121374) (lf 141304358969569)) (node (lf 88521357631633) (lf 15906513101) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 122060287959238) (lf 15906709713)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 53332555767885) (lf 16980598971)) (node (lf 17044376608787) (lf 118210990497927) (lf 140202699514015) (lf 3416479)) (node (lf 99517413531813) (lf 14966989007) (lf 66527500754985) (lf 3195229))) (node (node (node (lf 13745036271623) (lf 116558702215196) (lf 13745036271623) (lf 13745036271623)) (lf 797232803100295312) (lf 66526426865737) (lf 974947)) (node (lf 46732801122323) (lf 1135011022027194524) (lf 123709890928845) (lf 139104127525053)) (node (lf 85837127663781805736280084) (lf 114912455614661) (lf 123709890961617) (lf 3227941)) (node (lf 96218610196615) (lf 14027448521) (lf 128108608430249) (lf 3506533))) (node (node (node (lf 92919001325701) (lf 116560312827956) (lf 92919001325701) (lf 92919001325701)) (lf 3557072917) (lf 123709622493385) (lf 8389599349)) (node (lf 99516339658901) (lf 46734143692805) (lf 1826911) (lf 140203773386943)) (node (lf 86441664369572614550765582) (lf 745551) (lf 107598678076773038304034852) (lf 3547567)) (node (lf 792726454291169416) (lf 14430150867) (lf 1639378441399271468) (lf 3391859)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 1761367) (lf 17114718383)) (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 1531963) (lf 16846135515) (lf 17181909224)) (node (lf 1677910037) (lf 47834058006599) (lf 123710025162959) (lf 17249050849)) (node (lf 123705863954577) (lf 8707854109071898083468) (lf 127008828350631) (lf 3473749))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 12819226767) (lf 48934106603593) (lf 15906513073)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 68723570745373) (lf 68725987057693) (lf 2072701)) (node (lf 87421711769747) (lf 127008023044231) (lf 9371950412022486253726) (lf 3178765)) (node (lf 125906229469349) (lf 16040714439) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 1482931) (lf 53332287234073) (lf 1007699)) (node (lf 46732801155093) (lf 12819325087) (lf 123709890863261) (lf 1139548160517701820)) (node (lf 103914654638229) (lf 119310502125705) (lf 9445746397715736690848) (lf 3326247)) (node (lf 127004935774343) (lf 114912724066449) (lf 136904835899593) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 1638472) (lf 110511187435657) (lf 110511187435657)) (lf 103915996881045) (lf 119311307448473) (lf 8389566565)) (node (lf 117110136316053) (lf 11953940561512800755716) (lf 53332690001999) (lf 1153061708313116862)) (node (lf 999887088878043278) (lf 1794255) (lf 1062977070778040484) (lf 3375433)) (node (lf 1044931881915957384) (lf 14430134419) (lf 16980484301) (lf 3375481)))) (node (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 103367511405016791359471638) (lf 131407143362735)) (node (node (lf 113810124972175) (lf 138552693194836) (lf 113810124972175) (lf 113810124972175)) (lf 12819341499) (lf 9224371956933029675162) (lf 2056315)) (node (lf 119307817394325) (lf 56629748359175) (lf 123710025097375) (lf 3187075)) (node (lf 725166411895472272) (lf 7449747535) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 66526963769431) (lf 1153052362329948336)) (node (node (lf 3422740499) (lf 139654620758136) (lf 3422740499) (lf 3422740499)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 114852675792889672658419804)) (node (lf 102815008776339) (lf 1035945575865442438) (lf 53332689952801) (lf 3211543)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 1466515) (lf 136903762043093) (lf 111830139851395718072385586)) (node (lf 83417800140907063963435012) (lf 17114325167) (lf 139103053717661) (lf 70927023726655)) (node (lf 8117414157133615890572) (lf 119310502109321) (lf 194620404039779) (lf 3326251)) (node (lf 1384489) (lf 14027399313) (lf 16712016041) (lf 3309933))) (node (node (node (lf 7379454313395251101828) (lf 1867876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 846776247694688404) (lf 136904298930329) (lf 7852564533)) (node (lf 117110136283269) (lf 125908377215173) (lf 53332689936415) (lf 70927023841377)) (node (lf 18144022470681) (lf 6241787981) (lf 1892455) (lf 3490121)) (node (lf 1433773) (lf 102762089264516544363790356) (lf 139104127590573) (lf 3506553)))) (node (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 122610110881991) (lf 16040960209)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 16845889723) (lf 53332555816989) (lf 8523833435)) (node (lf 118757994471572) (lf 118211393167559) (lf 140202699612319) (lf 3260675)) (node (lf 55528894308389) (lf 7449862223) (lf 66527500755045) (lf 3539287))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 66526426882073) (lf 1007733)) (node (lf 14161191059) (lf 139100905906333) (lf 123709890977949) (lf 114852565098911132447113276)) (node (lf 1286173) (lf 99135754527527676485877828) (lf 106390194929471084095537184) (lf 3522841)) (node (lf 1368103) (lf 53331750363153) (lf 15638257865) (lf 3342691))) (node (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (lf 33538661834773) (lf 123709622509721) (lf 1859795)) (node (lf 99516339626131) (lf 1613893) (lf 9298167940976811344028) (lf 115457138711704186097745982)) (node (lf 52229017165847) (lf 8560226109437932765320) (lf 59930162520133) (lf 3211577)) (node (lf 92919941079177) (lf 6107603027) (lf 1941613) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 2080894) (lf 42333143965709) (lf 42333143965709)) (lf 1458342) (lf 9150593986187843240088) (lf 8121147479)) (node (lf 47830433718291) (lf 117111747289221) (lf 69825364418639) (lf 141304359002361)) (node (lf 53328528777241) (lf 7315497029) (lf 61029808365639) (lf 3260747)) (node (lf 1417261) (lf 121510330785941) (lf 69826438291535) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 972894631594852500) (lf 16040911055)) (node (node (lf 112711552835717) (lf 126457259802696) (lf 112711552835717) (lf 112711552835717)) (lf 8120606745) (lf 8255168603) (lf 8658034793)) (node (lf 10256524826167014998022) (lf 1026937276696404100) (lf 123710025195735) (lf 17249067233)) (node (lf 123705863954589) (lf 14832738501) (lf 108203214782563847118569510) (lf 3375445))) (node (node (node (lf 13221798021) (lf 1245208) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 122060220809414) (lf 15906709681)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860061) (lf 68725987057749) (lf 17114816731)) (node (lf 32437673631771) (lf 127007083520135) (lf 9371954918371161194702) (lf 3449251)) (node (lf 95119098552453) (lf 16040730831) (lf 57731273269289) (lf 3277149))) (node (node (node (lf 40133315338247) (lf 123155772080156) (lf 40133315338247) (lf 40133315338247)) (lf 1466419) (lf 48933972287513) (lf 974931)) (node (lf 15944596496389) (lf 1564735) (lf 139103322218709) (lf 1153060609606910172)) (node (lf 85837127663781805736230924) (lf 110514274869385) (lf 9445746397716005191888) (lf 3211559)) (node (lf 127005338443943) (lf 15101206735) (lf 16712016101) (lf 3359079))) (node (node (node (lf 110511187370117) (lf 136351522422836) (lf 110511187370117) (lf 110511187370117)) (lf 33538661720085) (lf 136904298930389) (lf 8121131109)) (node (lf 117108525703317) (lf 55530236715013) (lf 53332690034775) (lf 1153061709118554334)) (node (lf 105014166282383) (lf 181425459019852) (lf 128108474179749) (lf 3293509)) (node (lf 1044931881915957412) (lf 14698586323) (lf 16980484325) (lf 3424627)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 103367511432038939215151174) (lf 16040714415)) (node (node (lf 87420906365063) (lf 125358553464916) (lf 87420906365063) (lf 87420906365063)) (lf 4228358203) (lf 14832853147) (lf 17181909208)) (node (lf 2214797333) (lf 56630151028807) (lf 140202833862871) (lf 17249018081)) (node (lf 88521223381137) (lf 1695823) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 66526426882133) (lf 1153052362330144976)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 11658617006051033448476) (lf 68725718556749) (lf 68727732019293)) (node (lf 102815008792731) (lf 963883583378350214) (lf 1843297) (lf 3326221)) (node (lf 125905424130181) (lf 13893165199) (lf 66527500509225) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 139648446742556) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 66526963769369) (lf 1007667)) (node (lf 46731190509573) (lf 17114325179) (lf 139103322218653) (lf 1153060608667254972)) (node (lf 6936696433977169445004) (lf 119311039013061) (lf 9445746396616225063072) (lf 3375401)) (node (lf 15503581351) (lf 15101206733) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 1736788) (lf 110512261177481) (lf 110512261177481)) (lf 103366241173668) (lf 136903762026649) (lf 8389566549)) (node (lf 99516339626117) (lf 117111747322053) (lf 69825498701911) (lf 1148555359906676926)) (node (lf 999903581619609754) (lf 14631420108) (lf 1044961022799544484) (lf 3408201)) (node (lf 1044931881915941000) (lf 1744981) (lf 16980484269) (lf 3408249)))) (node (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 103367511432038939215052822) (lf 1144045712428351662)) (node (node (lf 113811198828687) (lf 139652204838996) (lf 113811198828687) (lf 113811198828687)) (lf 12685107379) (lf 1810525) (lf 8523849851)) (node (lf 119307817394313) (lf 56630687948871) (lf 140202833862815) (lf 3195139)) (node (lf 1008894837821505680) (lf 6375989319) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 53332287348761) (lf 1153052362061512880)) (node (lf 82814444134824463330082835) (lf 103915996946589) (lf 105181121517887267174711324) (lf 114852675792889672658419772)) (node (lf 120407194820755) (lf 1646665) (lf 53332555735073) (lf 3277079)) (node (lf 810742502202318980) (lf 1712209) (lf 128108608659657) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 125354929586206) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 119311441764505) (lf 2056419)) (node (lf 86321931657363) (lf 17114325151) (lf 139103053652125) (lf 115457138711704186634747998)) (node (lf 1302559) (lf 119311039013001) (lf 15504023779) (lf 3309875)) (node (lf 22542605918217) (lf 15101206673) (lf 15638012073) (lf 3342701))) (node (node (node (lf 7379454317793297612932) (lf 1884262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103366241058964) (lf 136903761928345) (lf 7852433461)) (node (lf 6641530511650192507012) (lf 117111478853765) (lf 69825498701855) (lf 70927023808609)) (node (lf 53328528793629) (lf 7315529805) (lf 61029942616135) (lf 3162443)) (node (lf 1532077) (lf 102762974726248130400632852) (lf 139104127393965) (lf 3539321)))) (node (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 999917878962176198) (lf 16040927441)) (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (lf 16845856923) (lf 68725718605909) (lf 8523833403)) (node (lf 118757524668552) (lf 127007486189767) (lf 140202699579599) (lf 3293443)) (node (lf 55528088969221) (lf 7449731087) (lf 57731273498697) (lf 3359067))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 11879686313) (lf 53332287332425) (lf 958563)) (node (lf 945853788618653843) (lf 851282596235411612) (lf 139103053766869) (lf 114852675792886373586534460)) (node (lf 33537319477275) (lf 99135754527523827993837576) (lf 106390194929471083827036192) (lf 3440925)) (node (lf 56628003266567) (lf 12396576851988690042896) (lf 15638257833) (lf 3375461))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 29140480991253) (lf 136903762043081) (lf 1859763)) (node (lf 117108525670547) (lf 46734412161093) (lf 9298167940976811278492) (lf 115457138711701987074490430)) (node (lf 34636696870935) (lf 8560262138234951729288) (lf 59930430971973) (lf 3178813)) (node (lf 128104984289447) (lf 5704933395) (lf 68726792429645) (lf 3342703))) (node (node (node (lf 9887797121270329483268) (lf 116561655005256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1556646) (lf 9150593986187708924056) (lf 8523800679)) (node (lf 47830836387863) (lf 125907840311429) (lf 52232641437727) (lf 17249067261)) (node (lf 53328528777233) (lf 7315496973) (lf 61029808136231) (lf 3293515)) (node (lf 7315234853) (lf 121510599237781) (lf 69826438291503) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de225844110fd 0x22e61888433081d 0x21c445dc43510e5 0x14c02f8008917b) (w 0x6c415b827680a7 0x93413d41b181de 0x3bc0d58276917f 0x230e34b86da9183)) (q (w 0xfca462c3db0825 0x1b6a463c6b50c9a 0x22464c6470c9a 0x1f02465c05b00ce) (w 0x191c20848cd9002 0x13c421b8411882e 0x233e28f841e882f 0x1db4468c80b0f25))) (q (q (w 0x235640087fe91a7 0x14f435a88d78f62 0x236e2ef84ab11b3 0x1ba446ec22b0501) (w 0x8c404c48df85aa 0x238e32f859291c3 0xdbc04680910149 0x239632c86e68123)) (q (w 0x10142f380250609 0xf9c35186c70806 0x52405c813891cf 0x1ce646887388293) (w 0x23a636386590809 0xfda475c6a10d8d 0x22476c3db085a 0x2022477c0d901d2)))) (q (q (q (w 0x1b6c3fe88f19016 0x1a5c34085010d72 0x143418e842491e7 0x3d417b840691eb) (w 0x105e07f841691ef 0x160247cc18b0241 0x11ac43748fb8aa6 0x21fa47ec87910da)) (q (w 0x224a47fc46f08ee 0x23fe47f888908da 0x20d4414846b1055 0x11d444148ff91fe) (w 0x11cc444490188ee 0x20ba480c901114a 0x240441a882908e2 0x202440587ec9203))) (q (q (w 0x241607684049207 0x1e4c483c80b0f0d 0x21f437e887a9213 0x21d42f388ea9217) (w 0x1de2486c87b10fa 0x1a84365490f8ff6 0x244e40587ae9223 0x245e29f89159012)) (q (w 0x10bc207890907f1 0x195248cc3db0cd2 0x1b2a3f1c72b0fc6 0x246e38086a10572) (w 0x226644184611131 0x226422e84731101 0x21cc0c588509103 0x1f843cc48998242))))) (q (q (q (q (w 0xb5c13f491d8f9a 0x24863288562923f 0x1e22491c2d704f5 0x249e3d889259002) (w 0x216c43685d110e9 0x21b4236886e9253 0x24b62e8856a9257 0x103c489c9130f25)) (q (w 0x24c60e58594925f 0x21f23dac7b70f69 0x1fcc3c549339246 0x24de32686d6926b) (w 0x249c29d4939881e 0x24ee334844107f6 0x21ca49ec2ef0805 0x1b2249fc86d08e6))) (q (q (w 0xc9421249418d42 0x246633e89189287 0x2102488c7011221 0x41a4a2c1210306) (w 0x174c34947358e6a 0x25260d281fa928f 0x252e41f80ed1089 0x5b24a6c2ef0815)) (q (w 0xf4c2a7494f8306 0x254e2ec869092a3 0x1b224aac5e70d9d 0x1eb43bf49578cb6) (w 0x25660f983670ea6 0x9f24adc60d03f5 0x944138495d8392 0x384004495f81c2)))) (q (q (q (w 0xe6c1cf893892c3 0xe7e19280088737 0x9ea49cc1a504ed 0x19041fd4963858e) (w 0x1c9c3c583f587ea 0x50e25481430e7e 0x1d560f987230ea9 0x7aa4b2c3e50809)) (q (w 0x23242074967807e 0x25ae0e4827e92d3 0x1b2a4b6c25504f5 0x1a940fd496f8576) (w 0x394073886492e3 0x93413848659296 0xd7c1c083609297 0x25d610281fa92e7))) (q (q (w 0x135c4bbc5ed0d9d 0x1e3c3db875892f3 0x1f0c3f0878c8eb3 0x25f62b183f912f7) (w 0x224bfc9270a81 0xaec138498184aa 0x26160e1827e9307 0xfea4c3c2cf03f5)) (q (w 0x1edc3c7497f92fe 0x262e0c888729313 0x21560c8818310a9 0x1fba4c6c7f30fe1) (w 0x1444212498f924a 0x1f1e40587c69323 0x9f24c9c5e70c5d 0x132c2a349958cc2)))))) (q (q (q (q (q (w 0x1d4e3a981f2932f 0x26662e281cd03d9 0x185a4cdc4cf12dd 0xe24317499d875a) (w 0x26064c0827c933f 0x1a224d0c1cb064e 0x8fc0f749a3931e 0x17bc11f8638934b)) (q (w 0x260e1268982934f 0x25824d4c7f31005 0x12b435c496181ea 0x2536269894c9357) (w 0x46a4d6c5f90c65 0x190c35c411b80da 0x20a421f882a935f 0x1ae4253886e9363))) (q (q (w 0x38c09149b38de2 0x162c2148690936b 0x124e2498526936f 0xd8a293c2f50add) (w 0x26ee17789b98796 0x162c4dec46b0d21 0x2706384868a937f 0x18041b3890f0fb1)) (q (w 0x2716381868a9387 0x203c4e3c7f30f2d 0x1dc63f987709393 0x14fc4e5c3410f66) (w 0x273e35086e6939b 0x7ea4e8c7eb0e31 0x1dea4e9c2b30572 0x27461b3800113a2)))) (q (q (q (w 0x1aaa4eac5dd0d6d 0x954331827b053a 0x1c943ff86b893af 0x276e46b86b893b3) (w 0x252413949dd8a82 0x2786126827293bf 0x1a044f1c4ef081d 0x1e24400876e93cb)) (q (w 0x4c4261849493cf 0x17ce2f9856a8263 0x27a615a82bd03f5 0x1c824f5c9150db5) (w 0x1fe43bb47218e46 0x1582391c3670e5a 0x1e243e083f30ca2 0x82c0fd472d8e4a))) (q (q (w 0x22fc1398271059a 0x37400449ed849a 0x1e6a4f7c27101de 0x3744c1479b8f6e) (w 0x27ce12981fa93e3 0x198a4fac0ef1305 0x3441fb49f78d46 0x18ba4fcc6770952)) (q (w 0x162c34649fb8bba 0x235e46b854093fb 0x14f24fdc3b713f5 0xb8c436492f925e) (w 0x249c29e49ff90ea 0x280e2f4856a9403 0x18c41d185f106dd 0xf6c1fb4a058c6e))))) (q (q (q (q (w 0x276e4ed853c940f 0x282631b82090c5d 0x105c505c9130a79 0x11543454a0d82f2) (w 0x18bc50485f8941f 0x284e35481fa9423 0x1cf250ac7b70ee9 0xb8c1f9473d8e52)) (q (w 0x20fe064883e942f 0xfda50cc9351005 0x250dc6b90c9a 0x278a38cc71b0e32) (w 0xf6c34083f71212 0x18dc1c285f88e37 0x16b419f4a1d8c62 0x2886097816e943f))) (q (q (w 0x1cac3d7810f0a79 0x13bc38d89e30f26 0x1ae24f1c3db0d02 0x14450f4a238546) (w 0x1d563aa87de943f 0x9ea512c37d0d69 0x28a60e78a2793e6 0x24181836b13ad)) (q (w 0x275e2b5856d004e 0x9ba183c027060d 0xa743314a2b849a 0x7ec5148253145b) (w 0x9440044a2f839e 0x28ce13888c11463 0x275a51ac1c703f5 0x216a20dc6910836)))) (q (q (q (w 0x72c43189d78506 0x1ca6394875a946f 0x28aa3adca37104d 0xe241814a378366) (w 0x106e01f841a9473 0x15a41fa80c113c1 0x200c393878b05ba 0x129c37885dd0d6a)) (q (w 0x28ba393c6970cde 0x6cc0da800907da 0x162c01f87270ade 0x1d6c4fe89b70b1a) (w 0x16342c586d10836 0x106e356832307de 0x21aa393c70310f9 0x106c393486b8e06))) (q (q (w 0x9643ad441b93fa 0x1ad450c83f6945f 0x72c50f885a9477 0xfec3c487250ede) (w 0xc2c43a89ff10da 0x129c3378323136e 0x1dee3bd836687f7 0xfee20d83fb104d)) (q (w 0x158c51ec19904ed 0x26cc32882a3147f 0x1e243e087ff07e6 0x14419f876f0e4a) (w 0xfbc185885b0b5a 0x21d406084a70cde 0x7ea4d9c86d13fe 0x28cc520c2b70562))))))) (q (q (q (q (q (q (w 0x1d6c42089b3038e 0xc8c4db803f0d2e 0x324060841b13fa 0x28c23adc82707f6) (w 0x26ce13b82710356 0x213a518ca411081 0x277a427ca410e06 0x26ca4efc65b0532)) (q (w 0x213e01f81c7109e 0xfcc4d9c64d0d71 0x1ffe39287890ffe 0x16b4028833f0ede) (w 0x2234457886105c6 0xc2c15187030cde 0x28fa519c6f1094e 0x1f041f98a3f8ca2))) (q (q (w 0xcfc3b787250f12 0x218417185ad00a2 0x28cc381888d115e 0xc8c4db830b109e) (w 0x32406084a70cde 0x28bc1fd875b10d6 0xfee41389fd0836 0x1dba20dc5e70ad9)) (q (w 0xe0c3174725919a 0x1f0601182708eb7 0x9c203bc01900ed 0x1c244fe484f8416) (w 0x22be384868c90d7 0x20fa3b9c7e10ee5 0x20c10b483f819a 0x28ce2fa856c945f)))) (q (q (q (w 0x1b6a521c17d1081 0x249439d4a458c9e 0x1c5438980008e77 0xa0c0e5885e8e27) (w 0x291e435887a8e2b 0x29044f743fb87f6 0x12a429e49ef849a 0x292e0be853c9493)) (q (w 0x73c4f7884d0952 0x21a4378890b09de 0x279448547158e2a 0x1c543d7872b0f26) (w 0x162c01f830b0d1a 0x22841ed8827136e 0xb1c45f471587f6 0x242e2788a0c9143))) (q (q (w 0x27ba506c73b07ed 0xfec43849ef839e 0x293616b88be87f7 0x21f44288a4f90c6) (w 0x72c42d828314a3 0x1bc41fd890b13c6 0x1c544fe866f094e 0xfee41389b70616)) (q (w 0x210414189ef10c5 0x279238ac1cb10b6 0xfea485c4ef1416 0x1a8437443fb8e12) (w 0x294e1ed89e493c7 0xfee2c583fb0d19 0x20244f288a11191 0x218252ac4ef0f26))))) (q (q (q (q (w 0x198c37783d91216 0x12b40fd8299052a 0x9c441e820b02fa 0xc2c12689ef13c2) (w 0x26dc2c6858f007e 0x217419783ab039e 0x209c2c5869108aa 0x1bc44df803f12c2)) (q (w 0x21ac0e5885f13fa 0x2186180856e90bf 0x9cc1288009135a 0xcbc1d1836912c2) (w 0x240da89ac93df 0xda433183e9135b 0x27bc135832f0746 0x21ac0fa8221137e))) (q (q (w 0xfc2c5858f0b1a 0x9ac38186aa84d7 0x7e4435858b0d1a 0xfc4df832f06da) (w 0x27be22a869084d7 0x27ba135c58b04d6 0x9444d64a578b16 0x163c2c5827104ee)) (q (w 0x8840fa886b12c2 0xcbc1d1836904d6 0x9ae01f89bf14ae 0x1440ec85ad10e9) (w 0x2954395874f11fa 0x18cc11a887110fa 0xfa400481b50bf2 0xa6414a86ef0cc6)))) (q (q (q (w 0xda41d183ab03f6 0x1bc422a846b065e 0x1a4413881990416 0x9ac12689e10d1a) (w 0xc2c342896110be 0x163c2c5803f037a 0xfec41389b70b1a 0x7661fd886f10d6)) (q (w 0x8d620889130a7d 0x198a135c3010815 0x2fa1fdc3e904aa 0xfa412a80df025a) (w 0x7660ec88628b1b 0xa0c2fcc1cb10b5 0x22fa0ecc82703b2 0x82c0fd872b852a))) (q (q (w 0x9340e789e104e2 0x12a438d474f91de 0x118c348485f8cee 0x217e068885e90d7) (w 0x1a4247ec46f0d21 0x62409049ad88ee 0x29560c1811c937f 0x276a300c7550c01)) (q (w 0x1d5633882ab02ee 0x21c252bc9ff07e5 0x162c52cc69108c6 0x29762778a5b83b2) (w 0xe5452fc21f0c01 0x230c10082a514c3 0x1ad435c85390dae 0x1fcc3fe87af101e)))))) (q (q (q (q (q (w 0x294c3c987971016 0x129c34b86710d02 0xc2c2ba8a5d14b6 0x1e5e52386f1136e) (w 0x7642c588fd10dd 0xf94210458b8f2e 0x26de02181188f2f 0x1ea22c5c58b10f9)) (q (w 0x48a487c367121e 0x296e23b8a4780e2 0x162a52ec2ab1081 0xb0a2c5c8630e06) (w 0x1d3c2c54a638416 0xb120ecc1d9007e 0x27f2160c2c103ee 0x1c3c45341d983b2))) (q (q (w 0x1efa162c9fd03b2 0x60c52d458b9016 0x27f438182c48e9f 0x229e50c86b8858b) (w 0x27f631b83850c61 0x1a42532c2290135 0xa0c4314a678ba6 0xc44280841094d3)) (q (w 0x19442c04a6b8876 0x93413e4a6d882a 0x1a32534ca6914df 0x116c3474a718b8e) (w 0x436086841494e7 0x1b2432d820504dd 0x1ce40884a758412 0x2a253bca6b0e73)))) (q (q (q (w 0x12cc1fb4a798126 0x1cee39d811094f7 0x1a3253ec4670d1d 0xb6a53fc5bb0e1e) (w 0xd0a540c1f503ee 0x1cec1fc49e793ce 0x107a39dc1750192 0x1f045154a838a1a)) (q (w 0x29ca542c24d0f83 0x2a264388a878e1e 0x2a2e1f58507083d 0xd6c1e183c906de) (w 0xfb42114a8d88b2 0xb8c49083f8951f 0x2a2443c4a918ce6 0x24241fb4a898512))) (q (q (w 0xa2443c4a93918a 0x2a5e3db87ce952b 0x44254cc73d0221 0x19cc1fc4a0d941a) (w 0x214254dc87513fe 0x17343484a9d9266 0x161454b8774953f 0x154c0288311067e)) (q (w 0x174c43a886d13fe 0x1a3443b859b0b8e 0x1dd6218870f14fe 0x1bb254bc0ff1539) (w 0x1cec428851705ae 0x1dd60de87748e77 0x21b44ff80510e75 0x1a342c485c10b6a))))) (q (q (q (q (w 0x21dc38281d10e2a 0x1a04341887d152e 0xf6c21887750c76 0x16261418863049a) (w 0x119c31dc70f0d1d 0x2a2454a858910de 0x20043e4458994d2 0x1cee01f827c8e2b)) (q (w 0x1dd62fe85ff12b1 0xd8a534c6510b09 0x11c44a34a8987a6 0x2a862dd8692953b) (w 0x1a42469c8d3067d 0x6f42c14aa38b82 0x23b44848414954b 0xf6c3418311085a))) (q (q (w 0x2a9e387869291db 0xf2626583c90a9d 0x1f32404c9071011 0x1c543c447cd8fc2) (w 0xf1c286854c8e2b 0x2aa62e9887e920f 0x9f24dac0671369 0x1ac42b24aab837a)) (q (w 0x1efe3c387bf07e6 0x9f401c801700e9 0x1f0a03ac121023a 0x5c08e47c38fc2) (w 0xa5453147e18242 0x14a531c27304e2 0x64c090811d01b2 0x2abe32d8270955b)))) (q (q (q (w 0x1fc2558c1cf04f1 0x1fc634486b91352 0x26a633286970de6 0x1044559c8d10fd9) (w 0x2ad621c83110d12 0x19e421784b31351 0x240e4818688956f 0x2ace3448ab30825)) (q (w 0xa8255cc42f07b6 0xb741ad4abb825e 0x1bcc48188c2957b 0x11443cb4abf8cf2) (w 0x2b0e39d80089583 0x2b162108425017a 0xfda2c4c589104d 0x2b1e344898f931e))) (q (q (w 0x1e4a564c5e70d91 0x25d22c5c5630b16 0x1e2453d47938446 0x14043f7883b1002) (w 0xf6c2178abf0d12 0x25d6379867d0cd2 0x101a55cc67d1571 0x197c1374acb81da)) (q (w 0x2b3e30286e6959b 0x2568c65f04e5 0x143c21247218e42 0x2a2c286836e95a7) (w 0x13c1a14a8b884a 0x1d406c88ca95ab 0x2b5e01c827c80eb 0xb6a56cc1d104f9)))))))) (q (q (q (q (q (q (q (w 0x22fc1138adb852a 0x2b7612686d104fa 0x17242a383870611 0xd6c31a86390dca) (w 0xb544c3435b87a6 0x2b7e00c81b8930f 0xb0a570c4b30d71 0x81c1228ae383f2)) (q (w 0x2b960da8272848b 0x9f246fc6a111bd 0x2b9e12688bf044e 0x2bae1598ae983f6) (w 0x2a0445f4aed8572 0x2bc63528ae895df 0x2bbc0dc85e70d92 0x160a577c24d04de))) (q (q (w 0x2b9c56d4af38aa6 0x268c53d4af5917e 0x2bde33483db085e 0x9c4139820b15d5) (w 0x1cac1614aeb849a 0x9cc105819115d6 0x2bba395c24d04e2 0x754577cae713a6)) (q (w 0xc9c1b04af98da2 0x1694436887707a6 0x2a3257dc59b0b5e 0x6e4222886d05e2) (w 0xb1c5408a8b157e 0x2b1445f873b09ca 0x2b7457b826f10e2 0x2be443d86f315f6)))) (q (q (q (w 0x44c477886f0cd2 0x1cac06080e901da 0x21040c5824d03aa 0x21e433c86d10322) (w 0x213e42782728e57 0xc444768161081d 0x1e5439f886d028a 0x1e2c40087f306b6)) (q (w 0x21ec2598a7b0f12 0xa8c15c82450426 0xf6c33d86691082 0x158a122c86f085e) (w 0x1edc1ad87c513fe 0x250443d8a7b0f1e 0x6cc10788750aa6 0x91413781990f26))) (q (q (w 0x21dc43883db085e 0x1cec0e8866915a6 0x44c477886f15f6 0x213c06080e901da) (w 0x21440b98aad03aa 0x9f40c888410316 0x22fc4c382cf049a 0xd6e2848ace848b)) (q (w 0x21f23c7c50f0841 0x91643c872b048a 0x91408e80750241 0x1a3c0ea824d155a) (w 0x916163827e80eb 0x9c2395c70d10f5 0x93408e818b15ea 0x1caa545c6d10f8b))))) (q (q (q (q (w 0xe447c8afb12ea 0x93445f827d058e 0x3b443780e50182 0x25d654588ef10f2) (w 0x2b1401c85430241 0x9f43e280e911de 0x934368897510e2 0x25d633e8af68f8b)) (q (w 0x1d43e2870710f9 0x5c203ac0750e1e 0x8a6169827f0452 0x9c41518ab71461) (w 0x934575887b15ce 0x21bc22e88710b5e 0x21e4297893f08d2 0x2bba3e2c07508ea))) (q (q (w 0x2a2e36881d502ae 0x1b3c2ed85450c71 0x7ec13785ef0366 0x2b9c16681d113a6) (w 0x151612688bf04fa 0xb344e98a7503f5 0x214445f8ae70a8a 0x11d40ea86f11516)) (q (w 0x23bc03a80e908e6 0x1c3436545458f8a 0x9bc0d981fb0d4a 0x2a6c573849713a6) (w 0x1fbc400878907ee 0x93421485450d12 0x16bc33e83db0cd2 0x11a4437845d10e2)))) (q (q (q (w 0x11d443c852f127e 0x1d43e280c108e6 0x21ec37989748a8b 0x30407288410a8a) (w 0x21c4234886f0f8a 0x14bc49f85af08ba 0x151603a847510f2 0x83c3e2c987117d)) (q (w 0x237c4e9826f1282 0x161253ac24d0e02 0x2a361888a8b8aa6 0x21d415181b304dd) (w 0x5740b08553028a 0x1f2439f840f0b0a 0x23b440087f30f2a 0x21dc3c4878b0622))) (q (q (w 0x21040e884b314f6 0x213c06080e511de 0x9f44288987037a 0x29d443d8933117e) (w 0xf6c33e854510fa 0x21bc43885af0cd2 0x10a42978879127e 0x11d4126845d08d2)) (q (w 0x2724209407580ea 0x2b9c4f68af482bb 0x2a322a2c24d04e2 0xc4419f473f8d06) (w 0x1e2e14488268f13 0x274a03ac0750b11 0x3e23e4c24d11be 0x1f2a46fc0070006)))))) (q (q (q (q (q (w 0xf6c53d47cb8fe6 0x2ae24e4c665085e 0x131c2024a758cd2 0x2ab63328abe951b) (w 0x1d603a828510c5 0x2ade33b80d114f5 0x103a549c3db1525 0x1d443c4ab98622)) (q (w 0x1d423a868e80eb 0x1d0a03ac0750e1e 0xa2443347438eca 0xa0c41a4abf904a) (w 0x209a55fcabf050a 0x1d42c44ac58506 0x1bac3068a1280eb 0xb4437545898dda))) (q (q (w 0x22b2569ca1303f6 0x6e2445c88b05c6 0x238256ec01f041a 0xf453243b38766) (w 0x23d622c88f491c3 0x2662532c70f1539 0x10ac529499980ba 0x1cfe2cf873e94a7)) (q (w 0x1a4245cc6831171 0x3fc5354a9d88be 0x29ee3378a7a94d7 0x1c6a4d4c6791351) (w 0x19b446d471b8856 0xe6e27e839a91b7 0x28ea3aac4ad0ea9 0x1a0c55a4a3b8cde)))) (q (q (q (w 0x27b657389ec956b 0x23dfc6730f7d 0x1c5c000471f8e3e 0x638e80008e2f) (w 0x7ca05bc731016d 0x1d5c12541f38ea2 0x1c763bb83668497 0xd9a398c77906cd)) (q (w 0x1dfc1b347518efa 0xd9e3c083668eaf 0x12221d0c7830741 0x1e8424447778f3e) (w 0x12263d184888ef3 0x15523bec7b90aa9 0x1eec2aa477f8f7a 0x1e063f286548aab))) (q (q (w 0x19523c1c7e70ca9 0x202c1d046558fd2 0x1dde40587768743 0x1e023bcc8010ef1) (w 0x1fcc3c147819002 0x2de3db80b68f07 0x1da23a0c7650e81 0x1fe40f947658ff2)) (q (w 0x1c763fc871c83e7 0x1c5a3b4c7fb0f49 0x1fec39847178ff6 0x1d163f587448e63) (w 0x1daa3a4c7eb0e91 0x1fac3be476b8fd6 0x63ed80008efb 0x1d9a3a8c7db0ea1))))) (q (q (q (q (w 0x1eb43d547678f5a 0x1c7e3d6871e8f3f 0x1d323abc7ad0ead 0x1d8c397474d8ec6) (w 0x1d8e514827e8e5f 0x239a3d0c42b10bd 0x1a041cd47a386d6 0x1e962d18ab48737)) (q (w 0xdba048c0030121 0x15923d5c8e50c16 0x144c1b74565833a 0xf9c2f687ab0f5b) (w 0x1eae263840511d2 0x102c1f482f70011 0xd8a3dbc4c7080a 0xf4c3dcc5c905ea))) (q (q (w 0x9cc4278ade8f77 0xf4c17c83628f7b 0x8fc15f47db8b92 0x1b3c36386390d4a) (w 0xb0a3f2c5cb0bce 0x9cc2b6824f0bd6 0x172c0d68ad104ee 0x1eb628487ac8fcf)) (q (w 0x26640f582050375 0x9c20e6c1cd0b8a 0x196c354884f0586 0x6b412882728587) (w 0x1fae4c3827a8fd3 0xd823f9c2dd080d 0x18c23fcc3d30bae 0x1c623fdc5bf0c0a)))) (q (q (q (w 0x104c20883e30626 0x202e0d582729003 0x10bc462485f849a 0xf1c2a348e78cfa) (w 0x1e4a514c5131333 0x7b40f58279059e 0x72c30285bf11c6 0x18140e58592956b)) (q (w 0x2bae2e5855715bf 0x2bbe13b8add02a9 0x2bd61ef83dd13a1 0x28fa57bc0c907e9) (w 0x19cc1fa83f30182 0x25c251fc925119a 0x82636786cb0412 0x1baa4b8c4550d1d))) (q (q (w 0x83c0dc4af98d42 0x196c13782710046 0x108a57dc6cf0d96 0x13ac29e4afd8cb2) (w 0x146c1f5813095ff 0xfb405f41318d46 0x4b4581c2511603 0x12641f94b0581ba)) (q (w 0x2c26274853c960f 0x126457f4b0b8932 0x23c446483f695ff 0x14f43d887af124a) (w 0x2c3e2ae87e2961b 0x2c22588c6a50d95 0xe2c0464b09893a 0x206c0c288409627))))))) (q (q (q (q (q (q (w 0x2c5e268893c962b 0x2c6602882e30685 0x2c6e04080630155 0x1502164c2c90db5) (w 0x1d7c1574b1d894e 0x1d7e2908424855f 0xa9c58fc69b0d71 0x1c743e985e49643)) (q (w 0xefc38e87849647 0x2c9637f89ce877f 0x1bfc593c2d715f1 0x2cae11589d29653) (w 0x2cb62ef82e90e59 0x2cbe428852310f9 0x2cc601980350b09 0x1a8416b85230dd5))) (q (q (w 0x2cce43d885110fa 0x158259ac6050c6d 0xee43bd4b378aa6 0x21ec37f887c9673) (w 0x2cf62a98b309677 0x1b1a545c67b1515 0xe5436b4b3f8bba 0x225a0c4f30a7e)) (q (w 0xef41a14b43804e 0x1a8437f86ca968b 0x2d2650a87f4968f 0x1b6a5a5c6050b2d) (w 0xddc3964b4d858e 0x1be443d472d86e6 0x2d461208634969f 0x25025a9c60b139d)))) (q (q (q (w 0xc225aac2b90bde 0xddc4634b1b9636 0x1f542f1437386e6 0x73c2c948c78eae) (w 0xaec5a34b578c12 0x2d6e37f8b5496b3 0x108a4fdc5fb13f5 0x261c3754b5d864a)) (q (w 0x1a8437f8b5516bf 0x272e4e5854096ab 0x1b725b0c3dd07e5 0x1b3236ec6df0c86) (w 0xb9c19f46df8d4a 0xf141e5836e96c7 0xf9422a842096cb 0x101c1c3830496cf))) (q (q (w 0x2da600280e1080a 0x1ad25b5c6a50d91 0x6e22afc3f30abe 0x1b225b6ca2b150a) (w 0x2dbe0fd89d30bde 0x1bd45b8c69713b5 0x1b8c3314b7389ee 0x16ec20c8559117e)) (q (w 0x934381868d0d1e 0x2dd616c85888833 0x1dea5bbc2b71482 0x2c325bcc4f309d2) (w 0x2c1a586c4a90192 0x11542024b0787ba 0x1c0c5074b7b87ca 0x2df637e8940941f))))) (q (q (q (q (w 0x108a5bfc4a70a79 0xa8c3ff4b81865a 0xc741b74b83947e 0x2e1e1f288f6970b) (w 0xd7a5c4c3230849 0xd625c5c9730612 0xd625c6c3610036 0x3842034b8f8612)) (q (w 0x14f449383f69723 0x2e562fd8af29727 0x2e5e29e89150dad 0x28425ccc6970dad) (w 0x13444754b9b8c16 0x24c0534b9d8bda 0xb6437440a78476 0x1f245b64b9f8c1a))) (q (q (w 0x2e8e1698ab09743 0x2e960798a4104e1 0x26f25d3c7030d19 0x83c5154ba98ba6) (w 0x1a843e48ba10d92 0x2d160268b449743 0x15825d5c0c914f5 0x2eb633682e10bbe)) (q (w 0x1f525d7c3890609 0xbb62f182ed0ece 0x1d9e1ca83910b01 0x2ac04780810011) (w 0x1f6430147d58152 0x2e0e3368b828fb3 0x9e25d8c4f50a7d 0x146420f4bb38386)))) (q (q (q (w 0x68e0ff81a2976b 0xfd256fc5bf15bd 0x2a4a5dbc2eb0196 0x19343f84bb98cd2) (w 0x263434447f18c8e 0x276c3d986431777 0xb142c94bbd8a7a 0x1a3a162c6d10b22)) (q (w 0xdac26e4bbf88c6 0x1ed43fa44dd89c6 0x2f06072898289c7 0x14fa5e1c46b128d) (w 0x29225e2c181077a 0xf0c2a64a498882 0x1c2c3474bc78a2a 0x10bc1ed8ac69793))) (q (q (w 0x2f2e1918a8e958f 0x48e03380e90245 0x179c5e6c70d0d8d 0x2f462d18688979f) (w 0x102a5e4c4751791 0x179c3634bd3898e 0x1a2440289ae97ab 0x26be49287ef1312)) (q (w 0x4725ebc84f0fd5 0x11d431d4bd981ca 0x2f6e22286888c77 0xcc25eec2e3067d) (w 0x1084211850d0076 0x2f862f4857297bf 0x47a5f1c5e90c71 0xdba5f2c27d0072)))))) (q (q (q (q (q (w 0x244c2094be78916 0x1c2434749138a7a 0x12b41558bbc97d3 0x1a5c3aa4bbd8cd6) (w 0x27644064beb89ee 0x12b415588c30d2e 0x2fb62f786ce93b3 0x1a425f7c4e30d11)) (q (w 0x26542114bf18b8e 0x2fd602d800897e7 0xcc25fbc18f0239 0x2fee2108bf98756) (w 0x4725fec3ed0846 0x2fbc5244bff8312 0x300e2e388fc9803 0x1bba46bc8d70d7d))) (q (q (w 0x213c0dc43b38766 0x30161f384088ddf 0xeca04cc09902e1 0x238c13c43b38cb6) (w 0x29a653488b8980f 0x9fc46887c7037a 0x2ab434482c70fda 0xc442d1867d0cca)) (q (w 0x17ac0d9856c9813 0x30362dd868c9817 0x7662c881d90b25 0x242450bc673142d) (w 0x155c2b649099172 0x1e343e18562981f 0x304e3818a709823 0x17e071805f0231)))) (q (q (q (w 0x2dfa60ac6811185 0x8bc46e4b7f8886 0x305e1f2842291bb 0x29c260cc6831189) (w 0xb8c57b4c1b8e12 0x27ae4f5853c95ef 0x2c8a60ec5b50d19 0x40439041ff83fe)) (q (w 0xd9c400810181fa 0xe6c1d04c1f8ef6 0x104448e85808737 0x1d163a2877a8743) (w 0x2a4a610c5d313dd 0x173454e4c238d02 0x1bac46e8a128b9b 0x2a8a612c9870dda))) (q (q (w 0xb8c4be4aa388be 0x119417a8402984f 0x23443e38a6c9853 0x30ae26386ce94db) (w 0x28da616c3d30c71 0x111c57b4a37856e 0x30be0778ae495ef 0x30c621f82e307e9)) (q (w 0x1164619c3d30a99 0x120c24283f6986b 0x30de0e5827c890b 0x101261cc5570cc5) (w 0x2d0a61dc403004a 0x102413b827104a2 0x251e23b8946987b 0x241261fc60d0dd9))))) (q (q (q (q (w 0x11642a3490588d2 0x19c3ed4c4187a6 0x310e0d682768fb7 0x311630585130dd9) (w 0x47a623c20f036d 0xbd42034c4980e2 0x182c29286ec9897 0x2e3e5c68b8e989b)) (q (w 0x30b41e984590bda 0x10841d58422989f 0x46e0c4811a98a3 0x462629c5d31389) (w 0x101a62ac18900d6 0x1baa62bc405070e 0xcfa14fc29f0536 0x13142054c598ee6))) (q (q (w 0x1c163828a7298b7 0x2a9a539c32b0849 0xf3c2a74c5d88b6 0xb1630282c498bf) (w 0x31862f385ed0609 0xd8a631c47712a5 0x5cc29e4c65878a 0x5e429e4c67892e)) (q (w 0x31ae193835e98d3 0x102a61ac50f1869 0x2c0a636c0ed05ea 0x143c2a34b0381b2) (w 0x31c61f4840498df 0x18d25b5c5e716d5 0xfa46254c738446 0x31de2ab856e98eb)))) (q (q (q (w 0x31e628486a70929 0x108263dc5d50d25 0x1c3c63d4c7d87d6 0x31fe03887bc98f7) (w 0x2aa5bdc0e716f5 0x2b22042c3d1010a 0x18c2640c6a10576 0x7542ed4c838c1e)) (q (w 0x3216278853c8bb7 0xfca636c46d18d9 0x115c4b249a39346 0x139463e496581da) (w 0x322632e856a990f 0x9f23f4c0d90fd1 0x311c2b54c8b84aa 0x323632e8c478ade))) (q (q (w 0x31d2647c1cb03d5 0x16c0904c7581b6 0x2f6e3348bda9923 0x1b1a649c5eb0ae5) (w 0x325635085e70dfe 0x1a3a64bc21d0c05 0x11bc3474c998dfa 0x158424b8b3e9937)) (q (w 0x32762e988fc967f 0x100a64fc07106c5 0x3b41394ca1898e 0x6c012811e9947) (w 0xe401d8bf2994b 0x32a61b5852a994f 0x2a7a655c5bb115d 0x1c40904a9f88ee))))))))) (q (q (q (q (q (q (q (q (w 0x7ba657c473195b 0x31fc08f4cb1840e 0x2d4e2898b5298ff 0xa02659c5eb0ad9) (w 0x4d41504cb585ae 0x32e60d689e0996f 0x1c1c1b483c71735 0x32ee2e3886a9737)) (q (w 0x32f60d6824f04dd 0x27a430482390c61 0x8e40f64cbf8d9e 0xec19a4cc1838e) (w 0x330e1ac8363075a 0x100601284010611 0x12a44fc81771401 0xc440eb833e9403))) (q (q (w 0x119c34541d78e7e 0x129c34b88d88d17 0x6da46cc66f0dea 0xaec4204cc5804e) (w 0x161410e81c0998f 0x155c4984cc98b02 0x129c34b8b969997 0x7ec4f486de999b)) (q (w 0x31406987208dbf 0x1ffe25387fe999f 0x7ea668c98713c5 0x1b1c1098cd3852a) (w 0xfac5da4cd58d96 0x1a5c15589aa976b 0x335e15486b89357 0x33661de817b0a7d)))) (q (q (q (w 0x332a66dc45d0849 0xe4418d4ccb8b72 0x337e3d7853899bb 0xc4439f891d0821) (w 0x33860748ae4923b 0x52e054814b0149 0xcc2671c4f70a79 0x3d44054ce58a1a)) (q (w 0x2e1e2298b869017 0x217a673c50f19b5 0x88c0f3485f81d2 0x24de49b841299d3) (w 0x2502653cca70241 0x131c4b24ceb8bda 0x33b60d98a3292cb 0xcf2677c60513c5))) (q (q (w 0x17543484cf186fa 0x1a5c27786d699e7 0x281e2538a0699eb 0x16a45c187ef17b5) (w 0x16408c4b8385c6 0x33e617a840899ef 0x23f2642c1791909 0x94c13c4cfb8b76)) (q (w 0x2546239895099fb 0x11e2523c473148d 0x11e608e811900e2 0x153a67fc97b142d) (w 0xdd425b4d01874a 0xf4c232854e896f 0xe4432689e49a07 0x94c55d4b419682))))) (q (q (q (q (w 0xb162dd82c49577 0x18e2682c0270605 0x2a32683c5ed079e 0x278a546c3e508a2) (w 0xe1c2004d098c1a 0x33be37f8cee8803 0x2f2a63ac46d18e9 0x11943dd4bcb88c2)) (q (w 0x28a63838a288f77 0x1f6a545c59d1515 0x1bfc64047db88e6 0x33062df8cc09903) (w 0x1eda3d1c4bf0f45 0x19d42b247b788ca 0xb0e35082c28acb 0x2d1233ac6f517d5))) (q (q (w 0x1c5fe4b45889a 0x2f162268bc497d7 0x33d24d5c6711355 0x2cec4864bfd8dea) (w 0x1eae38387aa921b 0x2c620e6c0030399 0x19bc5964b198b5a 0x1cb6339872c965b)) (q (w 0x26ba563c67d158d 0x19043f849af8cca 0x2ee633e8bb88fe3 0xdca536c68314d9) (w 0x1be45de43738cde 0x276637a89d8977b 0x24da3eac1850fa9 0x5f458649378d02)))) (q (q (q (w 0x313e3868c4e961b 0x2e0a65fc5bf197d 0x10e46044b83888a 0x2da61f48b689813) (w 0x2ff24d5c6f51355 0x1740e64bfd8d02 0x2c662238b18839b 0x1cb2596c4af1659)) (q (w 0x19a4563472d86ea 0x2ee62178bb8958f 0x27621b9c4af06e5 0x110c58649d98ce2) (w 0x302637c8c08961b 0x2e2e1af80251715 0x33d624c84a506cd 0x3cc15d8aaf12dd))) (q (q (w 0x279c1f9496f89aa 0x342e38089ce955f 0x22ba686c4cf1081 0x255457d88af8baa) (w 0xfd2687c2bb0e12 0x28ac06081991822 0x154c339843f1306 0x21dc43a886d13fe)) (q (w 0x166c2dd85c70ba6 0x3046384868d0576 0x21ba688c5590cc5 0x133c26a88731822) (w 0x136a608cd0f092e 0x30441b4836d00ea 0x158a687c5d510b6 0x1f1c3b987c303ae)))))) (q (q (q (q (q (w 0xf6c50b87870f1a 0x75e3398553085a 0x290c5a2807f0285 0x1cbc265812b10e6) (w 0x1f4c3eb836f0e26 0x66c59185e50902 0xddc1c88315033e 0x2c6450f85630ac2)) (q (w 0x3243c687730f86 0x2efc413844715ee 0x125c68781d710e2 0x304442087090d5a) (w 0x21b42ea885b0b36 0x27fc2dd88770aa6 0x21d443786730ba6 0x92432a412b8b8e))) (q (q (w 0x21f410c867f03e6 0x1a5435089d30e26 0x2bd436386cf0fa6 0x67c0cd85dd0bca) (w 0x15841bb8391062a 0x1f0c58c8a1f0ac6 0x2bdc3c689890ee6 0x21c45df8827088e)) (q (w 0x19cc2a986ad03ae 0x66e03a88728287 0x27fc09581430952 0x3044420870910de) (w 0x21dc2ea885b0b36 0x21b42e388750b76 0xe24367412b8ba6 0x2bec1ff82708287)))) (q (q (q (w 0x4ac126868f15da 0x1a3438485c70baa 0x3f420a412b8e12 0x1a0c188843b07c6) (w 0x111e2ea868c833f 0x154c240c3110b01 0x1cbe35086628bcb 0x1f5e2f782b90d9d)) (q (w 0x287e1e984650a8d 0x1914222898f17b5 0x7aa31fc6510c7e 0x15024c7c0590392) (w 0x3ea271c68909c6 0x274257dc0070006 0x103c07e8c11862e 0x1ea428240fd9832))) (q (q (w 0xc4420a47a98e62 0xfac2134c198d06 0x12bc51283f29a1f 0x352512c8d5124a) (w 0x47206ac7130e66 0x1bbc651471381b2 0x93440546ef81da 0x344e18284088e67)) (q (w 0x20ea559c4351565 0x205a68ac81902fe 0x345668a817702f6 0x152a680cd010a91) (w 0x328268bc3cf099a 0x8446694d1988a2 0x253c0a88153045a 0xec212415182de))))) (q (q (q (q (w 0x1d4656885a929f 0x13f44ac4cd388e6 0x17d43634d1b89f2 0x14fc1ba853c9a3b) (w 0x348624585289a3f 0x2912691c3b912b1 0x173c34846498c92 0x1640e481ec948b)) (q (w 0x349e2ea885a9a4b 0x9f2694c1a10ee9 0x122c2954d2b91c6 0x34be38f87529a5b) (w 0x7ea698c6170c65 0x196c352827d0386 0x83c10286329a67 0x139c24c8b929a6b))) (q (q (w 0x309e2a98c269a6f 0x34e62f683cb0c5d 0xd43c0825d01a9 0x540a0855d015e) (w 0x1ae435a840f118a 0x23544e383f707e6 0x2ff4406880f124a 0x19cc1ed8697199a)) (q (w 0x2eea69dc68109de 0x10825ddc7b30c82 0xe1c0a14d3d87da 0x1b3c35184da8287) (w 0x640f34d3f8d92 0x10e42074d4183da 0x351632d86c69a87 0x22c255fcabf10b5)))) (q (q (q (w 0x552458c6790cf6 0x165a10ac2150426 0x17fc2c34d47946a 0x333c3be8313037e) (w 0x6fe4ac83670ef6 0x19e427e830d1a85 0xc4c667877e8efb 0x1c5c39a477f8622)) (q (w 0x7d40fc82be8e6b 0x352605780d49a87 0x352e27684e70ef5 0x9ec4f9c1c313e5) (w 0x27cc3f54d4d84fe 0xb7c4e849f384fe 0x3ac236840a9a9f 0x3d42044d5185ee))) (q (q (w 0xcbe01d832e9aa7 0xc6e3bd876b0635 0xfca3b5c6f9158d 0xc4419e4d55924a) (w 0x1a5c37986b49aaf 0x356e01283029ab3 0x33162b68cc50ad5 0x216a6aec0e30231)) (q (w 0x36c0044d5f80ea 0x358e06d811e9ac3 0x3462377c24d0ddd 0xf9461d4d1987ca) (w 0x26542104d65898e 0x1c423988f89acf 0x29a61888a6891f3 0x29a2122c2451191))))))) (q (q (q (q (q (q (w 0xcc2534c8d10f8e 0x10ac29e4d69807e 0x169c0eb4d6b894e 0x35b634b86b683af) (w 0x35be664871f0e95 0x12026b8c3050805 0x271c3e588b90ca2 0x19fc2778bfd101e)) (q (w 0x1584392833c8903 0x198439d83308e4b 0x286650c8a169ae7 0xf641fb4d758d6a) (w 0x35e602181ec9aef 0x2e0a5a4cb490681 0x13bc6044b83894e 0x158c0d185609813))) (q (q (w 0x13cc2fe86d68347 0x1f4e0f987d29af7 0xd0a6bec3191515 0xf8c38c4d7f80a2) (w 0x29d40858ac69b03 0x292e2568a4a9b07 0x28926c2c4a50a81 0x3c41354d8787b6)) (q (w 0x9ae1db8aae81e3 0x462557c0710ff1 0x1946ae47bd8f7a 0x86c10f85829b13) (w 0x362e075811e8437 0x6ea00dc01b0605 0xb8c4904d8d8b96 0x1e5e22b87969243)))) (q (q (q (w 0x35226c7c0d30e31 0xc6420a4d49806a 0x266a6c8c1010e42 0x1e9c25a499b8e1a) (w 0x23c19a44b58ea2 0xebe1ae80a9075e 0xd7c1ae83d308f9 0x1e9e66e840e8ea3)) (q (w 0x92a66ecb4710f9 0x1bcc5cc4d938526 0x12f4266836e9b2b 0x3666144885a9b2f) (w 0x1ada65ac24d1969 0x1c7c125469b8d36 0x1a5c6c383668497 0xd626cdc4f909fa))) (q (q (w 0x6445ec4d9d87a6 0x2bba5ecc93f1082 0x172431c4aef856e 0xc344e84d9f8bce) (w 0x2f044204da185ca 0x331c66e4bc190f6 0x2f044314cdd90f6 0x2f065e088269b47)) (q (w 0x369643184a9094e 0x369e03a88731b32 0x1f125e0cbc110c5 0x21ec43e8da996b6) (w 0x1be437b8dab90c6 0x1d44398da7158e 0x36b60e885949b4f 0x2d3634a8b4d04f5))))) (q (q (q (q (w 0xb22450c8a11559 0x1a741b342c98d3e 0x36be36e86db0732 0x36843bf869d0fc5) (w 0x3141ed82e305be 0x36c6379887a8eff 0x1cd2020c08f0081 0x2bc52480cf02ee)) (q (w 0x364c1cc8756811f 0x33e32786490dae 0x36bc1c8815b0a7d 0x1a7c14786da9b27) (w 0x12946c98cf48d3f 0xfcc2538bc099eb 0x23c05780d5002a 0x103c01a82851b4e))) (q (q (w 0x1fd449288d10f6a 0x1a2453a87ef0fda 0x19f4334819b0dee 0x364e6cc842f07b6) (w 0x36ce257849f0ef5 0x36d62f385c90ae5 0x218a686cd0d10e5 0x546a44db794de)) (q (w 0x249446883f3081e 0x1a2453a87ef0fda 0x10bc1ed867d0cd2 0x103c01a808e9a93) (w 0x1fb43fa88d10f6a 0x19f4334868914ea 0x23e6a4842f07b6 0x35261428d931b55)))) (q (q (q (w 0x352425386f9011d 0x36640cd82851b4e 0xb7c1898da09a93 0x273c14a895a9b27) (w 0x2b246da820b0b12 0x11cc619495b8d42 0x36860c5883a9867 0x21ca6d3c70d10e5)) (q (w 0x36e643e8dab8e02 0x30ca593cb2710a1 0x2104439886d1316 0x41c20a4dbb904e) (w 0xd9c39b839709fe 0x34c1ed8ccf0002 0x40c05b4001818a 0x9345eb40b7824a))) (q (q (w 0x1cde1d6862e820f 0x21425ebc6570ad5 0x15aa526c87d149a 0x29426dec5570b66) (w 0x352427784f1050a 0x1be44d14d4983aa 0x1cd24d1c669094e 0x35240cd4dbf815e)) (q (w 0x2f6402187889a93 0x21cc428818b0232 0x129c3b54789904e 0x1abe3578b0e8ed7) (w 0x220f9c1f3055d 0x246c5af42af81b2 0x208a48dc7010d42 0xd9a587cd491b32)))))) (q (q (q (q (q (w 0xfcc06182e91b22 0x19a41ed8bb707ee 0x1a225ecc42f0cfa 0x10bc33e8669169e) (w 0xedc1ac886c9b83 0x1b9a6e1c6f10a82 0x18142c88dc30cae 0xc2c08788770b7e)) (q (w 0xba41b38101082a 0x285c1f98bd905ba 0x23443da8bb707ee 0x1fbc3f687f5124a) (w 0x19f433483db1b82 0x139c27684e5085e 0x14bc23e8b0f104e 0x21f41f78685081a))) (q (q (w 0x1f3c3cd810c821f 0x1ea41cb839d11f6 0xf6c1fb83f305d2 0x436217867d0cd2) (w 0xba42b085df0df5 0x14143cf88130f52 0x23ea282c5530cd2 0x1a242828397073a)) (q (w 0x24943e387c30fde 0x19a408687870f1a 0x32d2086c42f0cfa 0x141643b88510bf2) (w 0x702086c10d1a92 0x1c7c125874b03e2 0x154c47d85830632 0x8746be824a8383)))) (q (q (q (w 0x1f7c0e0860303e2 0x2edc1fb80b11b22 0x1fb449287810f8e 0x19f433483db0fde) (w 0x2c62a98d49085e 0x9345bb89391849 0x30406488511082 0x1bb40de8b948383)) (q (w 0x91c42882d704f2 0xfdc3c387c70fc6 0xf6c34486f10382 0x154c217867d0cd2) (w 0x1fb446880b08383 0x121c28282590382 0x13946a4810d06ca 0x43c587882710fa))) (q (q (w 0x32451882768163 0x17ec552410d8182 0xf4c2eb863703ce 0x19f42a988ed10da) (w 0x19a41fb87870f8e 0x2d2a087c3db085e 0x21dc0e581c18b7e 0x234420a830b021e)) (q (w 0x8fc08683f70f0e 0x1c1c61281f5034a 0x10bc33e866907b6 0x209c07f8873049a) (w 0x2c42788b0f09ca 0xa1c41340b190fa 0x2c4087c863021b 0x21040c181188163))))) (q (q (q (q (w 0x1c4526886301a2 0x268c3b589ff0182 0x156c217867d07b6 0x21ec6a4885b0162) (w 0x179443b41f190a2 0x1b9a1b2c5fb0c0a 0x7ec0d2827713be 0xd9437682d905a2)) (q (w 0x1c1c50b87870f8e 0x19f41ed8a4710da 0x62c6a4885b085e 0xb5c1b286ec890f) (w 0x1fbc34486f10a0b 0x285c3c389250f8e 0x10bc33e866907b6 0x177c3838dba8bbf))) (q (q (w 0x304243886301a2 0x2144439810909ca 0x30cc282886c890f 0x2b1c3c386f10f8e) (w 0x21cc0c5848707ee 0x19a41ed885103e2 0x2c4272842f0cfa 0x352442d41f190fa)) (q (w 0x1c42eb8a88890f 0x21b449f82dd0a0b 0x177e4398a1707e6 0x1b9a301c4731891) (w 0x1f1c301886d06ca 0xb0c38385df0f0e 0x10bc33e866907b6 0x1bee6a4887310b6)))) (q (q (q (w 0xf4c54484010a8d 0x7246db44018bae 0x36407480090e97 0x216c4c586fb0f3f) (w 0x261a37dc2591a92 0xd94376824d109e 0x1c1c2ef87870f8e 0x19a41ed8a4710da)) (q (w 0x21cc42d842f0cfa 0x96437d879f1a92 0x21da2efcd4910b6 0x158c2a8855315be) (w 0x285c3c687c304ca 0x19a41ed886d13fe 0x352442d855b085e 0x21044c58a4710fa))) (q (q (w 0x352442d80c101a2 0x1004301426590e6 0x21cc436893f00e2 0x309c12d86548803) (w 0x1a5456f88770aa6 0x10041b286e70cae 0x1e1c4c486f10f8e 0x218c13283f7158e)) (q (w 0x13c442d887d0bbe 0xf6c2ad80b103e2 0x3524217867d0cd2 0x6a465940b189ca) (w 0x172c0f341f18b96 0x172c0d48c9284b7 0x216c0608cb884cb 0x2c443a810f1a92)))))))) (q (q (q (q (q (q (q (w 0x1006616886c86cb 0x21dc11f85eb11da 0x9345758c25152e 0x1dac37888730b96) (w 0x209c0878365158e 0x352442d84e50cd2 0x21f4058887510f6 0x216c16b89f286cb)) (q (w 0x268c16e826510a2 0x10bc33e83db09e2 0x21d443d8d4910b6 0x196c30686e68bbf) (w 0x310c3f382731482 0x261c2c44655835a 0xc0c03281ee8df7 0x1bec0d48265047e))) (q (q (w 0x36ec4c58d17066e 0x195443180d11082 0x13941f785cb0e0e 0x42443a8d4910b6) (w 0xd942ef88730182 0x5c21b2c0b110fa 0xb5c4918c550766 0x9ac43643b399ee)) (q (w 0x7bc61686390086 0x99411f85eb05ba 0x21cc2e586fb0352 0xd94563876b0de2) (w 0x216c43d887510fa 0x10bc33483db0162 0x2102058c4e51a92 0x304064826b9306)))) (q (q (q (w 0x2c9a1b2c10f104e 0x13942efcac70de2 0x30921b2c36509e2 0x9343e48a2b034a) (w 0x139408783651b72 0x2c443e8d4910b6 0x19565cf8ad286cb 0x274c16cc2d9187d)) (q (w 0x1a845ad86548f3f 0x195643e86ad1676 0x34442081830765 0x216c060865510c6) (w 0x21f42ef887d1a92 0x2c427284f110a2 0x1f244a5436586ca 0x1b3c30e8d0a8bbf))) (q (q (w 0xaf45af46558a96 0x2d4c1b746558caa 0x2fb43d4c4bb0996 0x139435086eb130e) (w 0x1ea436347cf90e6 0x1f3c10988730d42 0x1a8427286eb130e 0xd940588db910fa)) (q (w 0x9dc0d287c48163 0x1ea65988cc886cb 0x31da3e7c5d706b9 0x1c1c61247df8b72) (w 0x204e2398aae8fcf 0x23b647d8c971515 0x24e62e585e70ae5 0x158a282c4730a09))))) (q (q (q (q (w 0xb4c13f49838aa6 0x256e37f895a9347 0x20fc40f80d11049 0x21546d08846904b) (w 0x60c0c48816907f 0x20ec0c78818902f 0x2d644204817902e 0x1bfc3cf8b469033)) (q (w 0x129c24b8cdc8f3f 0x7b242ac0b10952 0x21ca4efc2430bae 0x28dc577485590aa) (w 0x20f407281910fce 0x1f9e1268d49161e 0x2eca41ec98713e5 0xadc51889f3930e))) (q (q (w 0x25740044aa5849a 0x23041b280dd12bb 0x2902557c24d154a 0x9341b282b713e6) (w 0x12cc55787e6856f 0x215427280b1092e 0xd9605884b31082 0x25723f3c91b10f5)) (q (w 0x1f9a48dc0d901d2 0x2c424b885506ca 0x19521b2c86309ca 0x335232ac7010d42) (w 0x1c043f3c6eb05aa 0xa1c41748558d42 0x2c42538872955f 0x8e411f81fa95bf)))) (q (q (q (w 0x7a62eb81e915d7 0xa1c41b8b291041 0x2abc1b284f109ca 0x2142410cadf06ca) (w 0xecc4284adf8306 0x25aa1d9cadf10b6 0x216c428800905ae 0x21041d980d701c6)) (q (w 0x2c42548d490767 0x21cc272882109e2 0x2bbe0c388509043 0x2ca6413828706c9) (w 0xf02598c1911081 0x1dcc19e833f008e 0x21b418984150f32 0xfc46678a47020a))) (q (q (w 0x10bc33e83db0182 0x27fa023c4af0a5e 0x1bec4a883c184ca 0x21da5a5c2dd0e0e) (w 0x2d7e1888b599996 0xc2c669886d13fe 0x1c64172886c96ef 0x1054081810519a6)) (q (w 0x249446883f916ee 0x19a41ed87ef0fda 0x21da5bbc42f0cfa 0x1e3456787731aae) (w 0x2d2c1b783f90d4e 0x36ec1db83cf078e 0x19a41ed86f10a96 0x216c084852f085e)))))) (q (q (q (q (q (w 0x21b25a5cb311a92 0x1a225cac93f195a 0x19a40238b4b16ee 0xecc24b842f0cfa) (w 0x1e145988d4910b6 0x12bc3bd83670e3a 0x13fc1b280b10906 0x2ca46a484e50766)) (q (w 0x195442040479042 0x1394598804710f6 0x2ca441080b1092e 0x139442a887a808f) (w 0x2c402384b3092e 0x6b451540479042 0xb4c16681fa8163 0xece1268c3686cb))) (q (q (w 0x274a241c0711289 0x11c43e44ff85a6 0x1c7632d899a808f 0x35aa3c2c1ad1271) (w 0x19f433486f917de 0x29340874821885e 0x9ae135887a90ab 0x2ee406080c9021e)) (q (w 0x2156413885501fe 0x1dac4108d83011d 0x215642a88218df2 0x129c24b881910f5) (w 0x11c42a88630952 0x3f443b4819821a 0xf6c49485c505d6 0x34c6df40fd90da)))) (q (q (q (w 0x21ec2ef886290ab 0x2ee437880c10bbf 0x2b1a494c82114ea 0xabc2ef408f811e) (w 0x1c5c005874b10c6 0x414081828b0eba 0x24a404786f114a2 0x121c0848d491042)) (q (w 0x1f3a047c1091b4a 0xc2c19c886d00e2 0x1b9a145c3b705ba 0xabe19a83ab075a) (w 0x1ed429e817308f1 0x1a2456387f50182 0x19a4342840d07de 0xce6297842f0cfa))) (q (q (w 0x2be44f183b10a51 0x21d4484886c8a53 0x1c5e1ed85cb0bae 0xf2c261c4c306dd) (w 0x22e4420886d11d6 0x1ebc49288d113f2 0x130a3a5c3db0f62 0x17bc15e88eb12f2)) (q (w 0x14741e8836e8ebb 0x5fc4288b271036 0x14ec3ae884102ee 0x18c41db83a70e96) (w 0x1fec43b8717134e 0x21ec41e823f0bde 0x121c19c86f10df2 0x17bc47543a7885e))))) (q (q (q (q (w 0x47229dc6ff07a3 0x14ec41e471781ae 0x125c253885b10f6 0x23e6a4808f074e) (w 0x1b2431c822513a5 0xe9e2f683cb1a72 0x147628e852506dd 0x23e40c8047011d)) (q (w 0x149606082b710c5 0x149442080c9104d 0x14960238bb9161e 0x218c29dc24d152d) (w 0x14ec413474b904e 0x14963a585248a77 0x177c5528a3d0f7d 0x32e443a813d0de2))) (q (q (w 0x1d422efc0c107e2 0x374004873b00ba 0x230454d85d7056e 0xfe416e8aa50162) (w 0x10341f7824d0bbe 0x10bc334868507b6 0xade4318b0f027a 0x21ec35087c90d95)) (q (w 0x218c24b88410966 0x1e544688925056e 0x19f453a88c50de2 0x11c292874b085e) (w 0x32e43018a56856f 0x2b1c3f780c1124a 0x19f433483db0d12 0x23bc0834525885e)))) (q (q (q (w 0x121c126827d0392 0x4b40a8410790c6 0x41e08382b682a3 0x18da15bc6990ef1) (w 0x1e7a2efc3d30bae 0x23c43946998a2e 0x1d4608681068e97 0x285c3aecb5910e9)) (q (w 0xc3418987191b66 0x1efe1ed830b0622 0x10c19f82dd0781 0x1e643b98119107a) (w 0x291c43687bf081e 0x10bc33e83db10b6 0x31406080471a92 0x41c0688b3101a6))) (q (q (w 0x30da1e0c74b0ea2 0x2443b87bf84aa 0x33dc03283110f9f 0x216c669811910da) (w 0xf043c388d1081e 0x3524217867d07b6 0x34459880c1008e 0xf063a58751020e)) (q (w 0x210447582151079 0x216c43d8dab1a1a 0x30406883c11662 0x1d2c083808f1a92) (w 0xb7413242158ea2 0x19a41ed83f91536 0x17e40e043c1885e 0xc2c0e0c31110ee))))))) (q (q (q (q (q (q (w 0xf043c388d1081e 0x21b4217867d07b6 0x20f45ca833710b6 0xf066a48b3110b6) (w 0xc343fdc81310d9 0x2cc09487190ef6 0x206c428807d00f2 0x64c0c58147028a)) (q (w 0x1e601a830b02e6 0x216c03c81c11729 0x1d04468840f0616 0xaac3c887871772) (w 0xf6c1e08ab70966 0x11c6a4842f0cfa 0x1d443a58107011e 0x17dc41e4079842a))) (q (q (w 0x144c284836f11d6 0x36ac68688410caa 0x1f6598885b10f6 0x2bec4098ab5055d) (w 0x10341f780710c06 0x125c68e40b38d42 0xdba0e0c3f71536 0x166425d84cb0c22)) (q (w 0x30dc13f865f19aa 0xc2c18888770bf2 0x7043c388d1081e 0x20f40fa80b310da) (w 0xf6c43d86a11b56 0x216c217867d0cd2 0x352403e813d1a92 0x23c023821500f2)))) (q (q (q (w 0x1d443a5810704b2 0x181411f8630808f 0x3244e440798b7e 0x197c2df893080fb) (w 0x11c43e408f986e 0x30dc32f8930808f 0xe441b340b38b8a 0x14fc5858d1f0202)) (q (w 0x209c277810b0196 0x1fd43da84ef14ea 0x1a243f688d113ca 0x11c33e86690dee) (w 0x22083c42f07b6 0x27d406e835f00ba 0x209c43d884101fa 0x1a243f688d11a92))) (q (q (w 0xb7433e842f0cd2 0x14bc23e826b10da 0xc2c1f78685081a 0x1fb446889e5006a) (w 0xdec3b584ef14ea 0xfdc254849907f2 0x1fbc49283db020e 0x19a402386f70d12)) (q (w 0x3f6243867d085e 0x1df41728c1f104d 0x1fb446884ef01fa 0xfdc24c83f906f6) (w 0x1fbc49283db020e 0x19a402386f70d12 0x3f6431867d085e 0x3644083c3b310ed))))) (q (q (q (q (w 0x209c6cd80c30196 0x23443f7848707b6 0x11c37986890fda 0x30e33e842f0cd2) (w 0x54c0d2812f15d1 0x9246c8412f84ee 0x1abc2f08d1b10ee 0x28c435b82191746)) (q (w 0x21d4175812f0546 0x19f433483db1972 0x234434b86f3085e 0x21042808851092e) (w 0x3bc4ae412f849a 0x934097815381ba 0x21cc413884115de 0xfe41fb89751b36))) (q (q (w 0x3f424383db0186 0x361c46a89250a02 0x1a243f686970fde 0x10bc33480470de6) (w 0x197c13c40c38cfa 0x30e0618862825f 0x331c420871d04e1 0x21cc413887b0192)) (q (w 0x70c4d141c18182 0x8664a5821593a6 0x1c843ce80451531 0xbac1b381011b22) (w 0x21dc2a9897d05d2 0x66407c80ad0766 0x2c451587c110ea 0x19f433483db07de)))) (q (q (q (w 0x11c27e84f9085e 0x206c10a8827049a 0x8640b98187031a 0x116023850110a2) (w 0x25ac00480b902dd 0x28ac3e081a506ca 0x11410a80ad849a 0x21cc43d88510432)) (q (w 0x139407e84870382 0x218c06180470a02 0x11c21788a0808b 0x1f8c2be85548187) (w 0x1a7c34d82930d5e 0x3e634b88f10dae 0x364c3f1857d0635 0x19a41658103019e))) (q (q (w 0x1d5c3b0821f006a 0x103c47886d70732 0xf6c33e842f11a2 0x1b5c1cc875701f2) (w 0x234447883f9081e 0x12bc24f892511aa 0x2b1c53a87ef0fda 0x1bcc34b8aad0d12)) (q (w 0x10bc33e866907b6 0x228413540cf808e 0x3e621780c10192 0x7ea07ecd330d95) (w 0x240e180b90542 0xd94699896b04fe 0x93451587c1034a 0x35e205cc2150432)))))) (q (q (q (q (q (w 0x175c08881c30472 0x252c54d817513a6 0x61e43d8cb904d6 0x3f20c6caeb03d9) (w 0x10c0f240fd8fae 0x5d40e182390222 0x3f466389d304da 0x125c39e8925030e)) (q (w 0x308c378879d0f2a 0x214407f8a75118a 0x3e4067887b0172 0x19f433483db104e) (w 0x1142438047085e 0x27fc3c4404590c6 0x12cc42080e51972 0x2e542928877066e))) (q (q (w 0x21440c581090766 0x1a243fa8a1510e6 0x1bcc33e842f0cd2 0x33e02384ef0a02) (w 0x11c280821910a1 0x25aa07cc0cf10f6 0x3a400480ad09fe 0x1e144ff40ad81b2)) (q (w 0x2b407c40fd85ba 0x21440c580cf10f6 0x1394022848710e6 0x218c023850109de) (w 0xce2061c0c3015b 0x3f2067c6f70952 0x103a07cc2dd0a0a 0x66418885530b16)))) (q (q (q (w 0xecc139887510ee 0x180c436824d1972 0x331c067887301f2 0x19f433483db1296) (w 0x41a07ec047085e 0xc2c409886d0622 0x33c43980f91232 0x3f406080e51082)) (q (w 0x121c02380c310f6 0x7b2022c0ad008a 0x218a056c1e51b1a 0xb946a74045808a) (w 0x33e0a880088187 0xcfa07cc9b70685 0x234418984150056 0xae3fa8a150fda))) (q (q (w 0x3e207ec36504fd 0x344000883f06ea 0x234450a83f90182 0x1fb43fa802b124a) (w 0x19a41ed86890fde 0x13bc022842f0cfa 0x42402384f90a02 0x196c66a8db08003)) (q (w 0x21dc0e58c3704fe 0xae378818b0452 0xfe42c3803310a9 0x1db449287c714da) (w 0xc441db833d0ede 0x21cc0c5802b0a96 0x437886d310a2 0x19f433483db0212))))) (q (q (q (q (w 0x13bc2728045085e 0x624b80470a02 0x407cc10d0089 0x41e04788768003) (w 0x269a0c3c30b0622 0x9fc1b28db10b7e 0x269a0e0c6f10396 0xb346d881fb0b96)) (q (w 0x161c43a81bd04fe 0xedc0e088770bca 0x62c1148187067a 0x139433e885110e6) (w 0x1b4c378850109de 0x1e1c3e38259021e 0x1a24022878d0ee6 0x41f989250fde))) (q (q (w 0x19f4217866907b6 0x62c5ca4001808e 0x428084ef10a2 0x20fc08c4001808e) (w 0x21ca0e0c0c101a2 0x602384ef0002 0x30dc1a682530319 0x6362eb81cb0166)) (q (w 0x11412c8001021d 0x1c341e3854a8003 0x3524000885a842b 0xd9451081fa8003) (w 0x210454d82650433 0x1a243f789250452 0x19a41ed86f30966 0xb74023842f0cfa)))) (q (q (q (w 0x9260c58caf07e2 0x46457d83650131 0xf1c1eb83410086 0x994395854b076e) (w 0x61c43a818b0452 0x9ae1858b5e8133 0x9fc166826503f5 0x1b4c0158587037a)) (q (w 0x28543e387f50d12 0x8a433e80990eda 0x27fc13584e50316 0xb8c12484b5027a) (w 0x964217866907de 0x125c16e84ef008a 0x11c27e84f906f6 0x13940c58caf0002))) (q (q (w 0x266657886c8057 0x13bc0c5802b1729 0x1404428402b808e 0x6fa015c02b008e) (w 0x1f1c6ac886d0aba 0x1fb43f188d51b0e 0x97415482a50fde 0x1a5c4d48689158e)) (q (w 0x19f433483db0de6 0x6fe0228047085e 0x5ba067c18b019d 0x24132812d06ca) (w 0xb7406784cf1116 0x33e0c58cf7195e 0x99449c81dd01f9 0xb74067884d1092)))))))))) (q (q (q (w 0x30406881c100ca 0xb8c0228ac7019f 0x14040678044825b 0xac0df84e509de) (w 0xb8c02384f909fa 0x33e000818b195e 0x1d8c0de858710ed 0x1f1c132836501fa)) (q (w 0x61c06783f70f0e 0xf6c09686d313fe 0x1394217867d0cd2 0x6fc16e850109de) (w 0x4015818b195e 0x2e5402384f909fa 0x214402384ef0316 0x13bc43980470a02))) (w 0x352442d80f9008e 0x3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735892529237),(13,954875284611965065),(32,7305658338148032249991),(34,544992735355641908),(35,567520080482197589),(41,84122438606985),(47,720662262310903941),(58,1843241),(59,7379454324941129851014),(60,9445881513402145546409),(62,102763306898245296610058265),(66,7563957791726800871560),(71,15503769769),(72,4422080338314117699579800034803847),(76,1013402835629580360),(83,7674633752569565028492),(86,54408155911284314405404804),(88,125906699329705),(89,127007083511977),(91,1062178850868924119162109984787),(92,139100369002655),(97,27203967239142594794635270),(106,15717068780756244143063044),(120,8449599696438547423365),(124,684613670793830485),(126,11544084639),(128,1842020078028251140),(131,13288939622),(134,10201538613),(135,12080840825),(141,7969898750789071044753),(145,7969898762884168753285),(149,16980582581),(151,15235268774),(152,1139531116677685405),(161,1153060606586691772),(164,837758051981418645),(165,62870636581021727692275848),(168,549711874266461908909560070291),(169,815249400431616149),(174,115759001083088888255889430),(195,92914571616327),(198,127008157278377),(205,786473),(207,12618036865012607426579),(209,59156568563266547544185103954687098884),(216,99517413433477),(230,8523422693281852891271),(235,255046176864326375480163336233),(236,9187550532977523703905),(244,7416428880081804624008),(248,125909249401001),(249,2250764014361342476316),(255,4575283472122610548773),(260,9445872497403912134830),(266,9335065933273747808416),(268,8191138089630942093469),(269,108203214755541699262930991),(276,122057536045215),(282,2596388618048038957796489825615894),(290,14094060140229508710483),(293,2140056527769685770244),(301,1031421083033845924),(309,1031417229239459911),(325,761192455101538373),(335,1153061707239088283),(347,126035128804232467466305562),(352,138551150149788),(353,1148555905836744852),(354,140204444541154),(356,115457138711701986000461855),(364,1153061707238989983),(374,32946918275626545650696196),(387,1026937276696404133),(407,963883583378350217),(412,28083044936574930421128149163242610773),(429,9445881521098727366875),(434,12819202207),(435,224306412503116),(441,940937193274485733610467500109),(461,4605623891780322155403737747064302053372846150),(463,968384434159108228),(464,19608344260406572436277187413438677014),(467,77380587633865028164722869),(471,315820256148460409418912161102249963167880),(473,15503630505),(479,3320778767723590647824),(484,77380587521266241387438240),(488,1153061709319733421),(506,12544200349672429617172),(509,137454121820307),(512,9445795942809799622728),(520,12617996333166656798742),(523,12618009843414641926169),(524,9408960999258379182261),(525,1139538264443338916),(547,17181909161),(572,614085967227608355171911016596),(576,314474552969101674194794111049),(577,7969898756287031877660),(578,102762974739760578751537172),(580,126941712488478997090025498),(585,9371954918370892693659),(603,105181121517887267174752284),(609,1139532215585702045),(622,1135030266232471708),(625,21270102396309607776060446783033704480),(642,1013420430231675033),(654,140202699489439),(659,8560320698775009566884),(660,633902378470176560832933511326),(669,815235103894200343),(674,17047134356),(687,4237604393010014409053639395205983208064327762),(690,107598382910851808959569961),(708,1153061707239112876),(710,117108659953811),(742,136904567349449),(749,9150634525732254580777),(751,9445804946159153053865),(754,886400735498763035597402202185),(761,9335097462319832735940),(764,15503515688),(768,4095636594410358423596),(769,1013420428419604628),(797,16711950489),(799,316949223900469367184646807572),(804,14093889002891697963059),(826,38388006895680449608409117),(837,1153058409375604949),(844,9408979012007419617439),(847,115457138711701986000478267),(878,14093889002892771967038),(879,9335115471767049961629),(887,8412674663849263308932),(893,140754602934444),(898,140204444491991),(905,972877036053012627),(906,2941269),(907,972865490979594387),(908,218254266122244),(909,314471832406338143370275766292),(911,222652312633348),(912,224851335888900),(913,147890354372684),(914,19275996696640531701773554442528407620),(915,17249017982),(916,3547445),(917,17248821372),(918,126034354072504369630814285),(919,1148557008368713906),(920,216060075294796),(921,117110136447109),(922,1106912743459221716996),(923,9445795942808659026119),(924,103668635803040358059900936),(925,13356122247),(926,3547417),(927,13208332683068834390054),(928,3547421),(929,3547423),(930,161084493905996),(932,3252519),(934,3350823),(935,75263048623324056102576276),(937,222105241501740),(938,2596457951153051749317209468690461),(939,222657145061452),(940,2793781),(941,9445804952208547750093),(942,108862993383524),(943,972895730905170079),(946,3187015),(947,108203214755541699263078479),(948,3219805),(952,3449161),(953,3481929),(954,38387490413869084560539692),(955,124826092304153396034289690),(956,126035018123768025208995866),(957,217709342736460),(958,103367843595028905834700873),(959,37726427271556591028104045687359086459100659359750),(960,126035018231867610875183154),(961,127243944051482240049889330),(965,10201538601),(967,1148541614534877394),(969,105015844151461),(971,122060220833945),(973,3514711),(975,9408979010358152175775),(976,38386973832974677473402909),(977,9445872496856035664072),(978,316949224343209240451831373846),(979,465560446382248954751632400465231891464198),(980,7261830582517546880698291272876055),(981,9408979012007151444116),(982,140202833862860),(986,3514721),(987,9335065928324669931654),(988,8449581680390435315848),(989,1031448024021803144),(990,68915450241121649203290260),(991,15503532179),(992,103366241173637),(993,3481957),(994,17114243244),(995,3383655),(996,1153061709319479477),(997,3449191),(998,3481959),(999,92917726216294),(1001,200664764760108),(1002,62870636590033325060661384),(1003,1153060607593193645),(1004,1765480330611507246),(1005,1031448023216103557),(1007,1040457421158686884),(1008,118757994471557),(1009,124826092412252981700476978),(1010,633901773121805018081938186396),(1011,9445881522749269852380),(1012,1031423831812808851),(1013,17114218668),(1016,316950433453500798318284529724),(1017,972894631594459205),(1020,8302007721203017785480),(1021,1013418779152162888),(1023,8458081755156015568616188358983740),(1024,8052963399303364421297108674592772),(1028,3137877),(1029,959366238378991749),(1033,1013420430365892761),(1035,725163654659670032),(1042,810733705034899477),(1054,17114169513),(1063,99517749108884),(1066,25691629156803867679301638),(1071,99517144965253),(1072,8560320698775009263749),(1074,689132662241525788),(1077,136904768675993),(1088,977365238222078024),(1100,972861641279143966),(1107,103065649051647038204903484),(1111,16980582569),(1112,139653412757623),(1115,954873080286290009),(1116,103366958043230825345597513),(1117,123153423212631),(1118,123159664599129),(1119,1556661),(1121,115457138711705835902058558),(1122,103367511432038939215175702),(1123,4021840617514677665836),(1124,14093889002891698135102),(1125,110511187443849),(1126,3416421),(1127,9408812373322977894598),(1128,3383639),(1129,103669226351078687398985736),(1130,3416445),(1131,21270183520993844115684454984462073888),(1132,314474552895283167754157989920),(1133,2596457951153199336783898911285280),(1134,16040476847),(1135,954848893111279751),(1136,113260906135695),(1137,1071984270166614182),(1138,1153061708313116883),(1139,12618117933655130808342),(1140,77380587570808037050065044),(1141,1153061709319864540),(1142,60819442221795472743220150319228502086),(1144,3383679),(1145,2596462903820604222816333502840863),(1146,123709488226505),(1147,7969952822025367494789),(1148,1013420428419653785),(1149,108203214782563847118823494),(1150,136904768659609),(1151,977347095474798616),(1152,977347096280104984),(1153,115759370139584047006679128),(1154,8302025742199402438809),(1155,9445746394417134690464),(1156,17115859209289541455071325853751853129),(1157,2596462895357238023783994054197280),(1158,120954735788132),(1159,192970331111500),(1160,1148557008301686972),(1161,21270041497080665636292930020198055958),(1162,3137889),(1163,115759370031484459931009056),(1164,36573474423088291454156820),(1165,815249400431583381),(1166,255046176938117856474140295190),(1167,17114120351),(1168,881448370657337257603008897060),(1169,17114218655),(1170,3416405),(1171,2892117),(1173,119307279958088),(1174,8707894651363880632489),(1175,21270041497080665636292930020198367264),(1176,1044962122311188649),(1177,11946680446),(1178,3449173),(1179,7748727258272121498166378772488214),(1180,1139536612960837796),(1181,2454411750822624829774249354067988),(1182,8117540287063797637321),(1183,119307280056392),(1184,1153061709319864508),(1185,999917878962102407),(1187,140754200109209),(1188,837769048171552933),(1189,12617949332),(1190,7969952819276588228756),(1191,999917878961578119),(1192,9445746396615218036889),(1193,136903694819497),(1194,1153060608197492924),(1195,1153060608666992819),(1196,3320765255823988736044),(1197,9408979014206577254596),(1199,117110606307475),(1200,117110136283270),(1201,1458239),(1202,9335065929424987136153),(1203,8560185559446818193543),(1204,63477573699765219608126880083576668222),(1205,12752068743),(1206,1556627),(1207,1153060607123431581),(1208,140754200223957),(1209,8560262140434176327816),(1211,1153060607593390268),(1212,1153060606586618013),(1213,2924885),(1214,19275915559573569796066474858350149652),(1215,21270000932260853722454807573319385108),(1216,11141169284),(1217,107598678058758090038738980),(1218,12752117929),(1219,17114325164),(1220,3514709),(1221,88521223381088),(1222,3449209),(1223,1044928033289609351),(1224,1013428677844189343),(1225,9445872507302470000848),(1226,1728678),(1227,77380587521269540660576461),(1228,9445746397716005191887),(1230,1144045712428294318),(1231,9445804950007913750725),(1232,1040442028197224580),(1234,1044930232648499336),(1235,9445872504002324045993),(1236,38388007003775639376035900),(1237,14020097521897922011165),(1238,136904768561305),(1239,844313797031088026777872433212),(1240,7822320290747717984280),(1241,114852675792886372512718908),(1242,7969898751339095335045),(1244,8560262140434176311432),(1245,8560262144832491298952),(1246,136904768659657),(1247,972864940955279496),(1248,139104932921560),(1249,4095636601008770613294),(1250,140204444549336),(1251,3449175),(1253,21269757543345609902387198360010620936),(1254,21269757543346214365297005674597974024),(1255,1153061709319880926),(1256,3320765255821304053764),(1257,139100905971886),(1258,114856697196610189892943932),(1259,11274723353),(1260,314474553264218049226603929629),(1261,21270183535851542438757256940415844384),(1262,21270183535851542438748247541600976928),(1263,905316444975276168),(1264,12148048020),(1265,1153061709319880894),(1266,103367843486943064869191750),(1267,103064763441275221303656456),(1268,139100905914525),(1269,21270224100671354205007912149505785888),(1270,12148007060),(1271,136904768676053),(1272,139100368904339),(1273,1148515773259808937),(1274,139100368904325),(1275,1139534965237235890),(1276,102762273731957281459183645),(1277,1153049055405645905),(1278,1153052362061488304),(1279,125357748035653),(1280,2596388618048038948790388941643805),(1281,1044961022799618244),(1282,77380034150470326601253037),(1283,841837009926003066741935742996),(1284,1153052362061512877),(1285,103670111835338168452448288),(1286,19275672138467955724088101795205906440),(1287,1148554809748152533),(1288,77380550686333686760734924),(1289,140204578291884),(1290,3514697),(1291,102762421323925919114084425),(1292,115153910974975868154822729),(1293,63145226135999178799854289615189409812),(1294,77380550686333686760472748),(1295,9445746397716005167305),(1297,114854926309179113775988828),(1298,8458081755156237015113465793757261),(1299,12752109740),(1300,1148541614803321039),(1301,12617949348),(1302,1017928977325973682),(1303,71333560125763489279221905),(1304,103915996954652),(1305,9335097462319832473764),(1306,1040433780048076967),(1307,125906229502109),(1308,1067469673342738564),(1309,2596457951153457568679633971986452),(1311,8458230324885248585012813404741700),(1312,103915996954781),(1313,85768416796697),(1314,136904567357609),(1315,8301940149613870915732),(1316,871548477747684348346891501597),(1317,871548477895258300936769216537),(1319,17114062900),(1320,8456142878),(1321,12618144956902162473030),(1322,972864941223780500),(1324,136904768168022),(1325,9187383865151929393300),(1326,85770296074293),(1327,4095636594410694066220),(1328,4095636596059961507884),(1329,9298019300196190748820),(1330,16711950537),(1331,16711876809),(1332,8376927351593283010995480424947750),(1333,103367843513964111937658905),(1335,1482918),(1336,17181909221),(1337,999917878962151559),(1338,38690090808160015434293270),(1339,172880557991349938983517529779463591723016),(1340,62870636662092569238446216),(1341,102763306749625409193877524),(1342,140754200305877),(1343,16711999713),(1344,139650795937950),(1345,8302007728900404797638),(1346,12617949317),(1347,16711950551),(1348,8560302678878136598664),(1349,13208413748962578186278),(1350,1139534415213011092),(1351,118761685827731),(1352,7221379649562506678158902086107156),(1353,2393611563733162676467502080507924),(1354,16643334169),(1355,801710008743174167),(1357,102767107283309401096208404),(1358,136904768676041),(1359,136904567234713),(1360,140754200355032),(1361,136904701567177),(1362,9408690757438589345820),(1363,136904768757976),(1364,1121524414547656776),(1365,1458215),(1366,38388007003775639510253630),(1367,1008889887535661109),(1368,127006345150639),(1369,21270102396309607776060447882478239766),(1372,846786653983331405525146026057),(1373,9224227824150619873437),(1374,7969930299079226622021),(1375,136351522816152),(1376,123709958054101),(1377,109413353537668),(1378,10200981545),(1379,38690090808158915922665492),(1380,1153060609606852796),(1381,7969952822025031950489),(1382,124807187701924),(1383,1153061709118496990),(1384,124806717800596),(1385,9445881505701738938527),(1386,812120101089506725772176728081),(1387,11946500231),(1388,15503605895),(1389,1144019321397559454),(1390,125355601207437),(1391,88521223381022),(1392,940873120095352198416231268381),(1393,1135011021691650204),(1394,1031423832416747653),(1395,1482927),(1397,12483698857),(1398,16980091061),(1400,139105066721452),(1401,108203214782563847118823462),(1402,3136320334185749331972),(1403,102762421323924269040902169),(1404,1153061709319749822),(1405,954862087519248519),(1406,138003206561990),(1407,871548476862213607912533917727),(1408,968371786755506323),(1409,968373436022988947),(1410,968373436358566035),(1411,102762974748767778006278212),(1412,871548477969045275582340005917),(1413,871548477969045275582340440096),(1414,2596462901099820161414716639649817),(1416,1153060607593251003),(1417,887303695062114436),(1418,88521356574736),(1419,9335025395928628043977),(1420,99135643833552435346219033),(1421,37887298265750795507885342006801834129),(1422,871548477895258297638033424416),(1423,114852675792886372512530491),(1424,114852675792886372512522269),(1425,4575283472122610548780),(1426,140204713033950),(1427,1153061709319749662),(1429,1139542110049312935),(1430,126035128849273411341033549),(1431,122609975935006),(1432,123705863905308),(1433,1153039710563565598),(1434,9445881511203122577584),(1435,107598678076773038438522948),(1436,14610258205025279508553),(1437,17248010364),(1438,108203214755541699463929863),(1439,59155838735760513194089333094957686852),(1440,4259921507319066984096736471205054338518605856),(1441,108312969494662),(1442,99135754568056224505602065),(1443,140204712886460),(1444,113945095817806883876028424),(1446,115461676840433199319269470),(1447,138547123134561),(1448,9445804952206936744081),(1449,1153061709319774415),(1450,140204712902837),(1451,127558852821167),(1452,125907370319974),(1453,140204712566957),(1454,972895731106521223),(1456,102762974726249779869425732),(1457,812120101569158100485777981445),(1458,14631444681),(1459,136904097587413),(1460,8412688192242479177875),(1461,1153060608197230779),(1462,1026924081281597608),(1463,9445872513896452366510),(1464,21270224108098389977810386484313161760),(1465,2576175539736011340464119670374431),(1466,9445881505701806047391),(1468,1783495277937418316),(1469,9187469458837173674137),(1470,1148557009912430780),(1471,871548477895258300936567914521),(1472,1040450275608510599),(1473,3671433088694405910588113956806729),(1474,981902929958609095),(1475,968391031363379333),(1476,1040453574210543817),(1477,574473094970082794893888102536),(1478,8560262142083443769477),(1479,574473094970082798742581878982),(1480,7969952822025031950483),(1481,21270000932261458332952081026183856148),(1483,21270224100671354684636769964616515616),(1484,115457138711705835902189662),(1485,9408974512256620175567),(1486,1153061709319676109),(1488,9445881522747793121448),(1490,959366238379032733),(1491,17114800360),(1492,16711852233),(1493,102763306749625409193877529),(1494,107599010100150317097787465),(1495,1067478469435760772),(1496,871548476862200092715202641951),(1498,1148538315999994054),(1501,106692426492474327390945363),(1502,2535600813381616266737337235669021),(1503,140754200223897),(1504,68173210812440),(1505,140754200207561),(1506,106390194929471082819952657),(1507,77379554463060768935116959),(1508,139104932864153),(1509,1040449724912705683),(1510,1139548160517742812),(1511,1139548160047980764),(1512,930969599633477189230060568649),(1513,9335065929974743072916),(1514,1153060609606852828),(1515,1130533264413204676),(1517,113643749955258445145481289),(1518,812120101569158107083049582600),(1519,69521536635570077950345353),(1520,1044961021390258340),(1521,9445777926760882086064),(1522,972875386315767943),(1523,122610379243724),(1524,16980582616),(1525,1035946675981058195),(1528,16711983320),(1529,118761685827750),(1530,905307647540011140),(1531,972863841443676305),(1532,1035950523265114246),(1533,69521204589670402100879494),(1534,14093884498193632993367),(1535,972864940955304081),(1536,174244678830568306901487189053811697385501),(1537,136904567333017),(1538,990912328840544404),(1539,1071984270166704294),(1540,38388007003775089955758153),(1541,1044961022799421613),(1542,17181909223),(1543,1062977070912282788),(1544,255042852133805447216663412740),(1545,17114800357),(1546,115457138711705834291388478),(1547,118761685950662),(1548,103366958002694580072947734),(1549,16980582629),(1550,140754200355045),(1552,136903627808969),(1553,2576153250166027710283027342082068),(1556,8449622216635707965641),(1557,9445872506202488479932),(1559,1031423832416821381),(1560,102762421346446116274118676),(1562,9445881507353758081184),(1563,15503605929),(1564,1126026915805282482),(1565,990910679573217413),(1566,66498779337639292866560134),(1568,9445746397716005183689),(1569,1031427680908943508),(1570,1153061707440578750),(1571,70126147164355531113824388),(1573,8449581680390569533588),(1574,1153061706232479903),(1575,5132024102819174754963721633185968),(1576,118761685926095),(1577,140204444418249),(1578,761195758468890769),(1579,972894631594926228),(1580,128452205653178585480462344),(1581,8302007727800557535380),(1582,136904768757975),(1583,9445746396616225038496),(1584,1139541011276013700),(1585,136902687924377),(1586,8560262141533687939208),(1587,106393626312117862257115224),(1588,871548476862227120910640603161),(1589,70126220906298579530875015),(1590,8449599694788474871961),(1591,77380661308244735987212496),(1592,990910679572709523),(1593,9445804952206936891567),(1594,1031441426146336915),(1596,9408852908469007302810),(1597,136904298922153),(1598,122060489294039),(1599,68916741616796748334964884),(1600,1148557008569802909),(1601,9445795942808591663279),(1602,871548476862218111512295497753),(1603,120411020517471),(1604,1062977070777917636),(1605,1360019),(1606,70126147096801536703266948),(1607,1044962118485704840),(1608,972888031169290375),(1610,140204712960220),(1612,140204713124056),(1613,140754200207513),(1614,136903493492889),(1615,70125667467947571225632921),(1616,9335065929974743187652),(1617,959366238378950809),(1618,118760477499525),(1619,972895727750684807),(1620,9371954918370355814558),(1621,16980582631),(1622,972888031773327513),(1623,1013420428419661977),(1624,8560140525649903517832),(1627,75564874335441879278280851),(1628,125906229469332),(1629,136904567349401),(1630,1031427681311695017),(1631,77380587570814084632092829),(1632,127005338443912),(1633,591805464962424588981524570308),(1634,71335183677961894102401192),(1635,139100905971740),(1638,21270224108098994920349051613742800928),(1639,1842018980395655174),(1640,1153061709319880876),(1642,9445872513898734149806),(1643,940873120095352198416700973101),(1644,871548476862227118710610714641),(1645,1013431976379072665),(1647,124524082223690521716129872),(1648,1031423832416788613),(1649,871548477969045276132095819807),(1650,69521536667095274670841990),(1651,1148541614467629209),(1652,8560149533948669903012),(1653,1153061709319610556),(1654,9335097462319832539309),(1655,140204712976574),(1656,812121612837113087063264665670),(1657,16711876777),(1658,305336743308572971925390250801612611789697845096079383),(1659,761196308224704647),(1660,8449599694789079015572),(1661,136904701550745),(1662,12752216230),(1663,107900356057288093106585673),(1664,9445746396616225054880),(1665,9445746396616023679136),(1666,954875284611965093),(1667,9445872504003465158832),(1668,1153061709319487663),(1670,139103052759068),(1671,122060489285830),(1672,1126026365982359730),(1673,564567156693471053444235296900),(1674,711654512695975969),(1676,1139534415213011140),(1679,106390194929471083827011616),(1680,8265145769249180598430),(1681,240187571441019956135555612716),(1682,1044931881915850887),(1683,16712015912),(1684,2576140873486050001007670894960677),(1685,130857454854310),(1686,9371954918371362455710),(1687,2140029502323630850052),(1688,628944875140655635248625090734),(1689,139105066647721),(1690,1071984268623061157),(1691,21270000932260551491008913864999043092),(1693,174245675893527156626787761595267876036632),(1694,122060287959187),(1695,633901773380077451713015414940),(1696,1044931881915957381),(1697,103915929854108),(1698,1153060608667254963),(1699,71939646596761015184359593),(1700,544992735355641897),(1701,1783478785128718412),(1702,12752093353),(1704,990909029500002437),(1705,8117526774614708363397),(1706,126034796753829742013726788),(1708,114852638899400975483502684),(1709,954875284611965077),(1710,720662262310830213),(1711,1843368),(1712,959350843269759108),(1713,972894627769245832),(1714,9335065929974877429893),(1715,122060287959206),(1716,1035941177416278183),(1717,871548477895258300936702566432),(1718,114852675801898521180602428),(1719,59485346393230877836646678015892307972),(1720,564567156804165031984178462852),(1721,1035943926598009031),(1722,174245343525695838983103707213150439489609),(1723,102766479715710725496938516),(1725,945824880326280696911385862223),(1727,812120101089506725772176728089),(1728,1787976886391980036),(1730,871548476862200095464049188896),(1731,8458081755156237015113465927999565),(1732,761196308493181061),(1733,972894627769155717),(1735,14647097629632178044934),(1738,115457101809208290205089886),(1739,123709890871453),(1740,11275280409),(1742,8560302678878136615108),(1743,9445872502353056833712),(1745,84120961450012),(1747,17249050720),(1748,17114833077),(1750,1044962122311188615),(1751,8276168943170207795639795449389118),(1752,138547123183737),(1754,1139536613296603300),(1755,1359924),(1758,129757876101316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b418888d3081d 0x46402180650f9e 0x3445988cf7148e 0x10bc33e83db0182) (w 0x1fea015c001008a 0x2464067c30b030e 0x211a015c0010056 0x1c8467a812d9316)) (q (w 0x34c01a84790e6a 0x103c06080c501a2 0x234447887b507f2 0x1fbc3f687f5124a) (w 0x10341f7868914ea 0x19f4334868507b6 0x40228047085e 0x21ca0b7c02b0212))) (q (q (w 0xac0b781878dee 0x2a6a015c0f9008e 0x10bc19b83db04d6 0x103c18587fb07e2) (w 0x1fbc3f6892511a2 0x19f433483db0d12 0x5be0158001085e 0xc2c17183110eb9)) (q (w 0x2f5a0dfc30b0ff6 0x7065ea85cb0bce 0xcdc3788db11536 0x1414436424985ba) (w 0x1e54492824904cb 0xf6c0b781bf081e 0x4023842f0cfa 0xac1f882dd092e)))) (q (q (q (w 0x6fe5ac8a9a82df 0x2ca07cc16f01f1 0xc440df40b39342 0x249401583f1066e) (w 0x2344207830b0fde 0x10bc33486890fda 0x5be00083db0cfa 0x263c69282cd0f25)) (q (w 0x5ec004885112d6 0x11e440d80e301ae 0x14fc1ae817307aa 0x21cc420828b0bae) (w 0x21b4038830b05ba 0x10bc342840d07de 0x6fc4fc8872837f 0x103c0b7842f07b6))) (q (q (w 0x1fd449288d10f6a 0xf6c34487ef0fda 0x114217867d0cd2 0x61c07c802b0002) (w 0x11408680f9008e 0x3e63a4877a8057 0x1e1c46880cf081d 0x4217867d07b6)) (q (w 0x193c0af8776819f 0x1df43bf80c31b5e 0x23c406283f305be 0x23442078035199e) (w 0x10bc33483f70cfa 0x64404c415f87b6 0xd442a815f1086 0x1fb44688603081e))))) (q (q (q (q (w 0x4023868914ea 0x344060867d050e 0x10bc33480cf07ee 0x266022802b07b6) (w 0x21d46d88d0d0381 0x2cc4523886d05c6 0x30406880990de2 0x33c1f983f705ba)) (q (w 0xac02386690a5e 0x2661ed842f008a 0x304068812d08f1 0x10341f78ac70672) (w 0x2640c380450d0a 0x43c0158001008e 0x352442d804504b2 0xae1ba833c8003))) (q (q (w 0x1a42022c18b0239 0x21a2023c5d908e2 0x151204cc867115e 0x4b636880cf8182) (w 0x93442787c5019d 0x1b442a240cf8182 0x5be10081f282bf 0x4b44314187843e)) (q (w 0x4f4552887c825b 0x213c3e2887c837f 0x4b443180c1049a 0x7ce126891a825b) (w 0x92613889d314c5 0x6fa135c00110f1 0x54c126827102be 0x32144394153849a)))) (q (q (q (w 0x21b46318047104e 0x1614499831110a2 0x201435c864b0d2e 0x24944c487c70f62) (w 0x21ec2598a7b0f0e 0x1a0c1ed82a313a6 0x2f451681fa808f 0x2c400481a50ab2)) (q (w 0x9240238a851456 0x22fc1d9884110ee 0x9f40e481bd15ce 0x4b40a9824d04d6) (w 0x54e0c18cf6808f 0x6340dfc32f03d9 0x8bc1d681fb047e 0x170c47189310d22))) (q (q (w 0x9f4129865f04fe 0x11e0238862831b 0x229444481f30c05 0x10a46798001106a) (w 0x218c218842d0856 0x22bc4564047808e 0x2c44e9887a83e7 0x19cc43c8ae703e6)) (q (w 0x28ca0f9c0010cde 0x7cc04c42498352 0x11e00080470cde 0x164a04cc06f13bd) (w 0x7140f641f38c12 0xf5c2a7428b8472 0xa8647c88888527 0x15b2157c5ed06dd)))))) (q (q (q (q (q (w 0x7ea166c5e70b96 0x175c4b342e59466 0x14b2174c0711026 0x151c18483ab06d6) (w 0x1c34282881307a6 0xc4c26583088627 0x2b3417243138a0a 0x7bc11089d3197a)) (q (w 0x1c42e882e583d6 0x286435c431b835a 0xd3623a8c7a8673 0x1941bac0590011) (w 0x39452082768723 0xf064938a168733 0x2702172c1ad05c9 0x9451c44158baa))) (q (q (w 0x2522238c56f0ada 0x11d61388277049e 0x20a223cc1791225 0x10ac216882f14ca) (w 0x13c423c447d8862 0x19cc59f83f288f3 0x12665ba8ad2890f 0x9ac257c6f1088d)) (q (w 0x1f1c47d4047808e 0xe4417244b58f0e 0x15ca172c7e90b96 0xb321c8c5e905e2) (w 0x122c26d44cf8aae 0xfe412f856289ff 0x19dc49288cd0f02 0xeb457581be84bf)))) (q (q (q (w 0x30dc047825311c6 0xe8c19a408f8396 0x6320dfc35f06c6 0x4041b3418d8396) (w 0x6bc17c85728203 0xd946a645258ba2 0x15761ed89088aab 0x21022c3cd551019)) (q (w 0x1c3c439458b81ae 0x1f4c2f145c384d6 0xb8c152821f0bc7 0x335c5fe88c310da) (w 0x296c1f986b90d6a 0x249446a8d871022 0x3043ca879b02e6 0xf6c54988c51226))) (q (q (w 0x13bc34b84a70cee 0x23441de8cde8bef 0x206c3a78a5310da 0x215462a8841006a) (w 0x209c27780c101a2 0x11dc241461182ae 0xc44402886d1356 0x18441fb871b1312)) (q (w 0x209c253867707b6 0x2dcc0ad88f28907 0x21b454f88748c23 0x209c25384811a76) (w 0x230c0ad853c8c9f 0x1e1c49288f10f62 0x1d4c38f80d307ee 0xa94154864f0bfe))))) (q (q (q (q (w 0x214408181050c22 0x10340c688770906 0x129c023867707b6 0x209c2fb887d09de) (w 0x18ca081c87d008e 0x15542fd83b7047e 0x1ec44288bfd0a72 0x24942ee80ff11e2)) (q (w 0xfdc51d8a930f0e 0x1a5c2778103019a 0x19dc1ed887d0baa 0x129c13586f1008e) (w 0x9ac38185c310f6 0x11c3408726808f 0x31ec439404784d6 0x11c214842b04d6))) (q (q (w 0x40e3d38538808f 0x14e2241c3cf06dd 0x18e22aac3f7124e 0x11c22345c38796) (w 0x1d246a5404784d6 0xc6460845d58f52 0x3e007833e8bef 0x9a2308c5bf011d)) (q (w 0x193e33b897d0ca6 0x194e25d84cb06dd 0xfe61fc87590c9d 0x15245e384bb06dd) (w 0x193e44489010792 0x229444489010791 0x19562e28c8e8793 0x1a6e5e3850b06dd)))) (q (q (q (w 0x1abe36785ef03f5 0x229441a818b0c9d 0x193c1e4869a8c9f 0x20d40c588891202) (w 0x269c41e43c9914a 0x11c384826a8c9f 0x97c34a8486808f 0x154c1718925119a)) (q (w 0x11e023844684bf 0x27e2135c4d70985 0x17742b244479312 0x130e32b8ac8890f) (w 0x2b521e0c3c10a71 0x171c43a44d7877a 0xf6c45c879504be 0x21da12fc4ef0d02))) (q (q (w 0x11dc436825f0b76 0x2f24439868d0d1e 0x33fc2b2425f904e 0xb8c0ce83f88acb) (w 0x27fc2b243f98cee 0x2be22b2c86d10ea 0x1a3e35086e90762 0x177424b8c1b0ac9)) (q (w 0x251c35089410d96 0x15961ed804710b6 0xaf44f489871a11 0x34442085650d37) (w 0x1ade23b8c988acb 0xa8c3e184871281 0x27fc54d83f90f1a 0x1adc60d886d10ea))))))) (q (q (q (q (q (q (w 0x209c42d887d0aca 0x97e02383db04be 0x97c1fcc12b10c5 0x26d438b800884bf) (w 0x1c2412f44879922 0x97c02389d684bf 0x181c2cb404787f2 0x11c2cd868c84bf)) (q (w 0x8842cb40478e12 0xbe40da856e8acb 0x1b4e0a183028d6f 0x23a38bc28510b5) (w 0x23e0e581ed00e2 0x133a309c6130b25 0x1b4c2b544cf835a 0x155c16685e7035e))) (q (q (w 0xbe40d787de8da7 0xcec3d8853885f3 0x27e43d084a9124a 0x18e219dc4ef07b6) (w 0x179c4aa8d3f0706 0x1c7e6af88a48e3b 0x2e4a393c3d31b3d 0x181c1b747358952)) (q (w 0x50c56486310d46 0x33142b5820b040a 0x21dc2f385570ada 0x7542d585a510ea) (w 0x94c61b47498b36 0x21dc0e581ed15d6 0x1c4000859b0b3a 0xf14135474b90da)))) (q (q (q (w 0x2bac39386390e3a 0x21d45b585e712aa 0x216c2cd83ef0e96 0x43a4882710da) (w 0x97a38ec04710f2 0xa1c43c425f863e 0x218c38e8047063f 0x21d436988768e3b)) (q (w 0x1c7419b85a90b46 0x1d2442d859b07de 0x1b4e02388790002 0x2bac14b829504f1) (w 0x1c42fc81ed0e3b 0x1d2442d859b104e 0x21dc3a7c86d0da6 0x11c43c80010b3a))) (q (q (w 0x11c43c8863050e 0x21dc4d081068ea3 0x8e40e180ac8ea7 0x18ba15ec9e9057a) (w 0x21b43fd83d3133a 0xedc12186388eb3 0x1ec40bf85391036 0x27e425489251726)) (q (w 0x1d6443984ef0dee 0xaf44208d4301a2 0x179c29287530aea 0x218c2cd866907b6) (w 0x1d4443a86d30da2 0x1d2442d882700e2 0x21b402388790002 0x11c43c8863050e))))) (q (q (q (q (w 0xe1c65f87e48da7 0x15ac0d783030702 0x21dc2f38557059a 0xcdc2d485a310ea) (w 0x1d463a4885b0b36 0x11c43c80010e9e 0x82c658474f87de 0x167443a8ac9107a)) (q (w 0x209c038874f10ee 0x21b43a4885b0b36 0x1d44369887d0d42 0xfbc02388790002) (w 0x1e62f780788da7 0x21e443182870da5 0x28d430946d3808e 0xbc42f9461383f6))) (q (q (w 0x21dc2fc8a6e8be7 0x1b4c2d587498b3a 0x1d3e02388790002 0xdbc30483c50c5d) (w 0x2b245b586a303f6 0xd142b247518bce 0x274c304862f0c62 0x33b42b582f10ea2)) (q (w 0x169443688770aae 0x15962f3859b0b5e 0x18e4595835103d1 0x168c11c886d0c62) (w 0x2b2443b89d30566 0x24e42b686570aae 0x179c2b2885b035a 0x42cd874f10ea)))) (q (q (q (w 0x7a6369804710f2 0x7ec51a86150b25 0xd4635186a506de 0x159642d831b104d) (w 0x216c2d4874b104d 0xa1c43c80010b56 0x1856431804710f2 0x218c023828510f1)) (q (w 0x239c01a81028da7 0x249446887b113ca 0x19f41ed83f30f0e 0x351a081c4ef0cd2) (w 0x182411c8633068a 0x1b3442089e9056a 0xd4408184970952 0x1f4416e82f10eca))) (q (q (w 0x155c2d882490ad6 0x21e4000859b0aea 0x179c6d386f1008e 0x1ab40f48b3b10ea) (w 0x34ca081c86d10b6 0x32da15ac6570492 0x21440fd800904ae 0xb1c0ad898512d6)) (q (w 0x239c29e85770dba 0x234447887b113ca 0xb741f98787124a 0x13bc334800107b6) (w 0x28042c580be82b7 0x7ec00488510536 0x9ec0e181c906ca 0x15ac32f865d04fa)))))) (q (q (q (q (q (w 0x42cd83db02b6 0x6a44d2415b89de 0xad4366849702b6 0x21e4000859b00e2) (w 0x369c43186f1008e 0x149435681e91676 0x216c43a85e710da 0x1854369810310ee)) (q (w 0xd741088b128207 0x206c12183d50156 0x2e4c185817302fe 0x210406884a90f42) (w 0x209c0388103057a 0xf6c4368525050e 0x21e4000859b0cd2 0x179c43186f1008e))) (q (q (w 0x369c277861510ea 0x216c35681e91676 0x8e431941038da6 0xe1c1c086df0c12) (w 0xb342b581af0606 0x21dc42085570492 0x40c19b85a30676 0x179c59d86d310b6)) (q (w 0x166c35683ef1b4e 0x1bc402388790002 0x185443a886303d2 0x3640e880088207) (w 0x2bb4126827104fa 0x155c35b8289104e 0x1694436887510ee 0x42cd85af0b56)))) (q (q (q (w 0x56e081804710f2 0x21e4000874910e9 0x8460ad8103008e 0x331c0608a430e69) (w 0x15945158cb90576 0xf6c4368211035a 0x1bc402388790cd2 0x13bc0ad885b0206)) (q (w 0x1ab40f48b3b1b4e 0x21d4267887683d3 0x40f485a90b46 0x216c081804710f2) (w 0x2d5c357404782b6 0x40e36586570d4a 0x18c20adc23b14f1 0x2aec0fd41e98442))) (q (q (w 0xad6307862e8423 0x1baa0f4c22b03d1 0x33444c3860b17ce 0x250436585ef0bda) (w 0x334215ec6ff0d42 0x81431c42cd8c32 0x15ac662856d069e 0x17bc166433b8b8e)) (q (w 0x17741858724859b 0x50c6824351876e 0x2b2432b856b0ada 0x50e2e385e70e12) (w 0x151a267c5b3181d 0x842292c3c30a2a 0x84636685f506ca 0xafa2b2c6831571))))) (q (q (q (q (w 0x63c08c42bf852a 0x16be1b28a268b17 0x33822d8c5191a1d 0x11446b245f5849a) (w 0xe462e483908c2b 0x2d4a12fc5bd04bd 0x1c3468345bd8e02 0x1abe22b8d628c33)) (q (w 0x3562369c6791b29 0x1c3439346df8cca 0x1c9e3388cd68e4b 0x35ea2f2c6830bc9) (w 0xf8c05b47358cfe 0x1a6e37f869a816f 0x1ffa166c6230599 0x19bc51246238cde))) (q (q (w 0x1d2e3418a688e93 0x157229dc6d10a75 0x1c94627455d8856 0x1d3e37a8ccc8e4b) (w 0x2aca1d0c6830741 0xf8469b47518cfa 0x1d6637c8b828ea7 0x11e23aec65b1699)) (q (w 0x11cc1894479886e 0xd541a9828a8627 0x7ec2028389060a 0xc10781b9049e) (w 0x19842048569187a 0x1354138865b0d9a 0x83e15d80f304ee 0x1792145c70b14f9)))) (q (q (q (w 0xb8c0eb42bb8b3e 0x54606b815083af 0x2a5a1a9c42b0ea5 0x3fc23c43558da2) (w 0x8464f4821088e7 0x11e628584bb0a8d 0x11a2b4c709128d 0x15a4441447d88fa)) (q (w 0x11f46af842b085a 0x10a420a447d808e 0x1b3220ac47d008e 0xf4c327447d8cae) (w 0x16c1b045698e02 0x11c215871e8bcb 0x3294189464f882a 0xfbc20683c90a0a))) (q (q (w 0x193c21588a50852 0x10c441a842d1112 0x1c342ad8415008e 0x1054023842b114a) (w 0x10ac65788a48793 0x20d421688890c9e 0x1c0620a80470862 0xcd217cc2f90165)) (q (w 0x1fe41e985e70e6e 0x2bec17c870d0ba2 0x22ac38081910c06 0x10a41f7840d0792) (w 0x193c038842b114a 0x10c441a842d1112 0xc4a17cc415008e 0xbe418d82a110be)))))))) (q (q (q (q (q (q (q (w 0x10c441a83ef081a 0x10b4444842b114a 0xa863278415008e 0x222432785d70ad1) (w 0x10ac452842d0542 0x1bb2150c415008e 0x18c426d82230916 0x2f542f385c9074e)) (q (w 0x2b244e9860d1902 0x1ef217cc6ff0d42 0x1c245504313849a 0x2bac0e181ec8637) (w 0xe9e4a582b313a6 0x20ca1e4c9d308e9 0x33ba20ac8230b4a 0x18ba216cb5b130e))) (q (q (w 0x2b241e989d30c1a 0x179c35086ff05f2 0x11d632f827a85f3 0x155c267820b1989) (w 0xa842178046899f 0xa861938008808f 0x1bfc6778079130d 0x2bac502861280f3)) (q (w 0xa0416386dc885f 0x16542cb865f0bf6 0x234447889e50616 0x2cc30844db89de) (w 0x15a62bb840e8167 0xf260388cc10791 0x15de4e98b1103f5 0x184e2d4859d110d)))) (q (q (q (w 0x184c44285a31151 0x33041978d468c27 0x9e2197c1f90c12 0x1b142bb81c319d2) (w 0x9340d685730d82 0xcea327c0b10572 0x155c18d87090bce 0xcee268836e8637)) (q (w 0x182431b46c1897e 0x2184011840a8dbb 0x32ac55f43018602 0x5c41d280a88e03) (w 0x88c0fd470b812a 0x1c0445788788447 0x1c7e14388628e03 0x1cde2ab81af10c1))) (q (q (w 0x301a380c71f0e01 0x232436b82c70bf6 0x23c427784db0c9a 0xf8434e848889b7) (w 0xe04182448989f2 0x2c5c32c8bcc8daf 0x15402047538bda 0x1c0638088268083)) (q (w 0x17ec163812f0b31 0x104449b88c90616 0x4be46888f10826 0x136a2ccc2fb06dd) (w 0x16fc3b1c6810396 0x1dae34d89788ecb 0x41638c81051001 0x2ce238cc5c50ec5))))) (q (q (q (q (w 0x1d8e68f853f1612 0x72c081871d011d 0x23e38684c70b7e 0x153c68087a30905) (w 0x1c3423484c712a2 0x10340478d5e8207 0x328238ec8730e02 0x1c744374777860a)) (q (w 0x36a4433471d808e 0x17246448c4a8efb 0x100a3bfc5e705ea 0x18d23c0c4bf07ce) (w 0x182c4e78785874a 0x33542f782070d82 0x1e2615e86a1130e 0x147437547a185aa))) (q (q (w 0x2cda375c6a1173a 0x20f23d3c5dd05ba 0x1f3e25f87bd87a2 0x273c36282070f09) (w 0x14a43058cd5130e 0x1c5a3c2c6a106de 0x1e144a047d18f9e 0x14a44c382d50bde)) (q (w 0x2e74297840d0fa2 0x1bae16b86ea8f0b 0x36c1ba47d18f0a 0x2b661d8405015a) (w 0x133a1bac259157d 0x9e2267c5e70b66 0x1bdc43e47d38cc2 0x124c0b847df90f2)))) (q (q (q (w 0x24e049870b02d6 0x33420b5c2970e5d 0x5ac0fd41718c16 0xf9c64a83d10ab2) (w 0x350c3c48529097e 0x5ae12c840d0d36 0xaf40b587a119dd 0x1bc43ef86eb0a5e)) (q (w 0x183425f857682d7 0x2d6c4c38cd10a52 0x1bc420688630fbe 0x313214bc16b0a5e) (w 0x12fc5b7836f05a2 0x2e7428e879f05b2 0xa5c43187df0d42 0x2420b5c16b0de2))) (q (q (w 0x81c31a40918076 0xaf61d282978bde 0xb460b586f11935 0xb4416cc9d7104d) (w 0xb460b584af10c6 0x2f540e086a30b31 0x5ac09582d08383 0x5ae21c88828257)) (q (w 0x182c66882bd139d 0x4ae0958872857b 0x2aac39f42d19abe 0xf141b043a58f8e) (w 0x2bac64181fa8927 0x179c32b86a50492 0x10e441442498b96 0xabc47444af887a)))))) (q (q (q (q (q (w 0xf3c2a342af8f46 0x1ef4294c36f0a5a 0x11a4081818b0f46 0x142457c469b898e) (w 0x2e741e8898706de 0xcd21e8c4c71072 0x269c0dd808f131e 0xf4c2eb88131aa2)) (q (w 0x131c20683d10d36 0x1bc41e8c71f011f 0x140708d128d37 0xdbc1f38c790272) (w 0x7e44b78b9d0d32 0x1626387d70aee 0x131c23480ed055d 0x16002887c8273))) (q (q (w 0x142ef860d10f9 0x131c3eb85770472 0x14a2002c6f10d36 0x11a4081818b0f46) (w 0x1b44206810d098e 0xba400442af90c6 0x6ec1f3840501b6 0x11940c58d510a5a)) (q (w 0x287c4d3810f05d3 0xabc1e98d030bae 0xabe36884c7081a 0xec0218a77020d) (w 0x384136800903ca 0x70c18284090182 0x21b407f81750e66 0xd944b58008820f)))) (q (q (q (w 0x142c24a81370e66 0xf9c365810710a2 0x25bc420836b0d46 0x131c3eb85770472) (w 0x351446e8634820f 0x41c1b785ed079e 0x8e409c8827095e 0x131c15787d70aee)) (q (w 0x241404c8194820f 0x8ac1b783e708f2 0x340c2eb85df0c32 0x8e4083846507a6) (w 0xabc4b787d70aee 0x1626386f1000a 0x131c2348a2910f9 0x20e415e89108133))) (q (q (w 0x26626380990e3e 0x2f4c330880b0609 0x131c234890501da 0xed40488332826f) (w 0x1bb410a8195045a 0xdb41b485130d32 0x1f5c2bb860f078e 0x183c31b85bf10fa)) (q (w 0xf1c20685770472 0x2644b781370fae 0x652048c369098e 0x8e4121820913d2) (w 0xec41d585df1026 0x11946818a1f0a4a 0x24626380910133 0x70c36586590159))))) (q (q (q (q (w 0x2b60fa82391a86 0x8562638c3b0eed 0x19643308cd504f5 0x40c0c880ad042a) (w 0xda408784c708d2 0x4a409289d0815b 0x58c17382e10062 0x233436a856102ca)) (q (w 0x1e5448e83a10e86 0x29ac07f81750f3a 0xc618885530a02 0xccc0e283650465) (w 0x214428a8097076a 0x17742df88770062 0x8e430786350c6e 0x4dc2bb8841104e))) (q (q (w 0x16a4056896f0fae 0x131c206886d0872 0x199c1e3838f06d2 0x1bc4002809110ea) (w 0x131c37880050132 0x16168812b10f2 0x2f54018c2490381 0xb4409584c7000a)) (q (w 0x11b458b40058de2 0x2661e185468123 0x21bc002828b0255 0x14242c44005808e) (w 0x17b4109836f130e 0x194c35086cb179a 0x15da092c6f10b7a 0x10d40b5412b8fae)))) (q (q (q (w 0x1c5c5d0886282c7 0x2bc05a80b682cb 0x1d8c00581051002 0x2f0442881770dde) (w 0x13bc00286ad0212 0x21b4431878b0f6a 0x1a243f687f511a2 0x199c43e885b0b56)) (q (w 0x19f40b181650e2e 0xef440d400b800a 0xc4c0b981890a7e 0x1ed4431878b01da) (w 0x216c2d586890fea 0x1c5c333887d09de 0x1433e816302ca 0x21d4439886d0016))) (q (q (w 0x2d638b88628017 0x1a3c3068d210255 0x2d544c38cd10a3a 0x2d443e8b9d16b6) (w 0x354437740b5881a 0x2dc6338122816f 0x218c413846d0dde 0x2d427787170512)) (q (w 0x16ac34487f50f6a 0x19f4002866710b6 0x2e43988750016 0x2a05ac46d0bc9) (w 0xaf41b7400b9176 0x2de2f3887d1282 0x2f5443187d715e1 0x14f45dd892e820b))))))) (q (q (q (q (q (q (w 0x57a0b1c4350cfa 0x218c41380b701da 0xa2408284bf09a2 0x2e005871710b6) (w 0x2de40f817f1029 0x1512082ccc710c5 0x1ea4208415f81da 0x5962b283110ca2)) (q (w 0x24a0b5c8c90ac9 0x1bfc0af40938476 0x218c42d8289104e 0x57e38b852f0016) (w 0xf843a38769096d 0x1f1c46888b902ca 0x22e40de82448383 0x10d43b288770e96))) (q (q (w 0x218a116c8f111a2 0x1f440b8823b96b6 0x2cec5ce87cf06de 0x5c60af86ad10fa) (w 0x23ec2b183e11a51 0xc2c16e8553081e 0x1c641b0836310ee 0x21b449580710bae)) (q (w 0x23443f788cd10ea 0xedc68f87ed0f8e 0x9163fa87b50a7e 0x1c42eb80ed074d) (w 0x32b2124c86d10c6 0x22145c86d1256 0x39c0a98d890b1a 0x24320a9c8511082)))) (q (q (q (w 0xbd464f42bd845a 0xb462e5886d1256 0x11b403885d106c5 0x11c16842e185ea) (w 0x199c43a42d1876e 0x8b403c887c8627 0x11c35681c110ee 0xc4c34487ed03aa)) (q (w 0x1433e843502be 0x18440b2887680f3 0x1e424e83670e9a 0x14fc29e8d1f0772) (w 0x1fd446887c70f6a 0x103418986890fda 0x75421a867d000a 0x21f203cc33702be))) (q (q (w 0x8b45e08b3b0f0a 0x1a243f681090d5a 0x19f421a815f0626 0x1e40bb8157000a) (w 0x21f459d86ea80f3 0x1fb43568851045a 0x10d40af83130d12 0x1e603c80050cfa)) (q (w 0xb1c185896910f9 0x7244b58041123e 0x315407580db0012 0x218a020c8511036) (w 0x125c15e416585ca 0x1a2418887ed02c6 0x218c308866b10ee 0x1420686ad05ca))))) (q (q (q (q (w 0xcdc0af84350cfa 0x5aa0b1c0790ab6 0x218a0b5c8d111e2 0x5dc43281051886) (w 0xaf426a8840820b 0x1fb40bb855b0d5a 0x58c082866b0d12 0x10d4023815f00f2)) (q (w 0x102082c0050cfa 0x23440b9815302fe 0x19ac34487ed11e2 0x57c21a867d000a) (w 0x57c0b2810502c6 0x57c124804180f2 0x245758d2480f3 0x47c12280db051a))) (q (q (w 0x1c46a881710bae 0x57c023886d1256 0x1ed429e84970082 0x1e433586890fea) (w 0xb4400284350cfa 0x1a243fa87b50a7e 0x19f400280790cd6 0x1e6020815f086a)) (q (w 0x10403c81730515 0x1f62020c15f008e 0xaec39f8731043a 0x139437f8b2680f3) (w 0x13bc43e804109e2 0x19742f940418082 0x1060208826820b 0x54e2e882f506b9)))) (q (q (q (w 0x93415c89f313a5 0x5964c3827882c7 0x5c643182870081 0x1b2c1fe85590e5d) (w 0x9340b182710162 0x57c0e0c6a10dfe 0x214210ec57502e2 0x44205cc0ff0172)) (q (w 0x7b42fb8043018e 0x1cf446885d70822 0x1fdc3f6886d07c6 0x19f434487a50ea2) (w 0x6b412d40c7886a 0x70c063866710ea 0x1415989d315d6 0x18ac366422d8172))) (q (q (w 0x8e457582090d4a 0x2433381c9018e 0x252c05880e110ea 0x210458480b9045a) (w 0x83c399804110fa 0x125c68f815f02e2 0x31e00284350a7a 0x1a2432080b90825)) (q (w 0x1ebc3d988d1131a 0x10d433e8005018e 0x8740b8804102be 0x13bc0e0887c818f) (w 0x57c0b88575018e 0x82621681c0818f 0x18f4320815d0db5 0xb1c09787ed0d12)))))) (q (q (q (q (q (w 0x21dc0e5827910fa 0x19f400282090172 0x57c0638041086a 0x59205cc171049a) (w 0x28ac43b85f9034a 0x21f412681d502c6 0x5c40af80b909de 0x83c52140b9818e)) (q (w 0x10602080b902e2 0x31d417a82a106bd 0x2e639b846d00e2 0x21d2063c0ed0791) (w 0x21b2097c8770b3a 0x2420aec8750b52 0xd7c1d1836f020a 0x11b403882e10f02))) (q (q (w 0x4bc020409185ea 0x21dc2d1886c820b 0x57c082809102c7 0x43a048c0410b36) (w 0x4140b182f50c9e 0x1042cd815f0122 0x35443c0833a8123 0x19540e680091686)) (q (w 0x11b403880c704be 0x31e0e587bf0c22 0x41609582390db9 0x103406383b30e01) (w 0x2ca063c15f0122 0x103404880c70e6e 0x106020859b02be 0x65a048c1c303cd)))) (q (q (q (w 0x357c00540b381fa 0x14b2005c0411b4e 0x1eac1f380b50642 0x3b4482818b0f6e) (w 0x287c68183d308ca 0x1d4a05ac70d098e 0x3232063c465098e 0xec1ac40fd81d6)) (q (w 0x104439415f86c6 0x2b4157808e82cb 0x4e2047c0411b4e 0x369c047813706d2) (w 0x1eb4174408f8082 0x204c05a89a70756 0x175c1e980c7143e 0x131c2068103011e))) (q (q (w 0x2c41380411b4e 0xabc1e8408f82ca 0x2b60208da7015a 0x214404b82d30465) (w 0x70443e8a6b020e 0x6f4056812b0472 0x21b415d873f0bf6 0x131c0208da70016)) (q (w 0x1fb43e388d102ca 0x23c21e812f0d12 0x1433e88750cce 0x18e43d38cc2812f) (w 0x218c09582390bbe 0x175c23283d3050e 0x1a243f788cd012e 0x131c43a812f0cce))))) (q (q (q (q (w 0x142068da702ca 0x10f400580410cfa 0x12c5b1408f811e 0xc440cf8d6e812f) (w 0x131c0188bce815b 0x2c02081651b4e 0x1c72018c877011e 0x4aa020c0310082)) (q (w 0xf4c082408f83f2 0xcba05ac5c50e1a 0x16fc0958105078e 0x103438684c70fae) (w 0x2c02081650062 0x31c26380b4818f 0x59401880410016 0x23443e380ac8017))) (q (q (w 0x10624784d88063 0x9fa056c7031785 0x19c6c540b59ad2 0x40e07a8ae4818f) (w 0x2df2082c70312e1 0x41e34687c9059a 0x2fa209bc703177d 0xfb45ef413988c6)) (q (w 0x5c62eb8d5e82cb 0x276a0cfcb8d0011 0x5f425681c18556 0xf2c30b8d34839b) (w 0x100a0fcc1f506d2 0x1fa07ec40b01fa 0x1484198407f86fe 0x1e8a104c4210846)))) (q (q (q (w 0x227a107c89307a6 0x151c107804718fa 0x1894349420f8976 0x83c35184bb0d8e) (w 0x21ba107c4bb0a8e 0x8b6023821d8016 0x83c1168c7d10e1 0x8b601f8280841f)) (q (w 0x262119c31d083d 0xb8c59b40998a1a 0x143422c8232848b 0x250c69e819e8467) (w 0x143422c83c3063a 0x83e283820e833f 0x22ca124cafd0d8d 0x1afa12dc0050dea))) (q (q (w 0x14aa12fc6bb0c7a 0xa2e21284230922 0xa3617a85d10ae5 0x6b42fa898f0011) (w 0x90405542a18fd2 0x1a2447f42af87aa 0x198462b42bd8852 0xb462228bdc859b)) (q (w 0x1592172c00110e1 0x34c2174c3e109f2 0x22189c3690702 0x72c0f5898f00ca) (w 0x39c059432f8f7e 0x324408f81a90142 0x6fc01f898f1a4a 0xbd405c82e106be))))))))) (q (q (q (q (q (q (q (q (w 0x311a01fc0710ba2 0x1c0c4a340a18b8e 0xae1bd802a8167 0x108a05cc90f0a05) (w 0x115c1f2879717f2 0x1d9c187833c85c3 0x1a8437f8ac88667 0xdee1cb89588677)) (q (w 0x5b21bfc0c51b1d 0xcc4213413b8276 0xe063f883f682db 0xe021c7c50f1581) (w 0x11744c843818cd2 0xe8622a8406872f 0x35d21d3c24d0cc5 0x10bc2c843b58cde))) (q (q (w 0x16fc32b86a70d52 0xf263838acf0c0a 0xf46023866f1165 0x9c21f1c0eb080d) (w 0x77413e43fd81da 0x10262d5868883bb 0x2494466892107e5 0x1a0c01844138ce6)) (q (w 0x3232018c04b0092 0xea4051404985ea 0x124625404b8156 0xea628d8c7c8093) (w 0xe8220fcb6506c5 0xe861f280270046 0xec61d683b10849 0x317a216c3291505)))) (q (q (q (w 0x1be4271442f898a 0x11e61f48b90887b 0x14f20a8c18302a1 0x31f2247c4ad02ee) (w 0xbdc1f144918a0e 0x1276260840487c7 0x12de1f480e10809 0x137a268c7071669)) (q (w 0x2dc226ac36906da 0x2c7226cc6f509de 0xbec62d44f98886 0xa4e0c9829285f7) (w 0x3da117c22f03f5 0x84c11745038006 0x84e14a86390c6e 0x308a117c32d182d))) (q (q (w 0x142e277866f0856 0x129c33783db1725 0x146e22f8c528a2b 0x2dfa28ec6091439) (w 0xf2c5f145218df2 0x2fe12b80be8a4b 0x7ba294c5e91b79 0x1184210452b8c5a)) (q (w 0x15de47288ce8a5b 0x32a21c0c9af0701 0x147c592458986d2 0x1a843f345bd8c16) (w 0x13cc1dc85388bbf 0x1ad40c386d28bcb 0x1fb414788d511e2 0x1a2455689a90fde))))) (q (q (q (q (w 0xfca0c3c6790d2e 0x54a065c0cb15ea 0x11ca0a9c05d0642 0x1dea239c4a707b6) (w 0x13bc2fe88b91b02 0xee01d8c168be7 0x2c02275c4eb12b1 0x5f40c34135826a)) (q (w 0x189627b8c688bef 0x1fd43da85f70a79 0x19e422786650d12 0x1a7c165444f8dee) (w 0x1a5c36d8b99043e 0x113a165c7570ec2 0x1c281444f895a 0x17de3328d6c8a07))) (q (q (w 0x2ec2315c6ff1739 0x19c40e0462d8772 0x70634b84ad0dea 0x294054818f0119) (w 0x28a43dd84e0811b 0xcd41b4836d1736 0xc0a31ec3d306c2 0x2d02010c0210716)) (q (w 0x14fc47888d10d02 0x81c111464f89de 0x2bec3014207852a 0xf8459e85f28447) (w 0x158c2b2841105ce 0x23344e387cb175a 0x13bc33f880d101e 0x120418885530cda)))) (q (q (q (w 0xb9c00746038b3e 0x2eb401983e10be6 0x1cfc2b282bb0822 0x13bc18886030b3e) (w 0x1dc44e3880d119a 0x3e2a9880f0f96 0x15fc2bc8a530579 0xce4e3898d0d02)) (q (w 0x4c05782910495 0xfdc3c186b904ce 0xf6c46284a70632 0x10a434b82bd0b02) (w 0x2354492868109de 0x1f2c4e3898d101a 0x4e37a880f0066 0x16742bd8a5311fd))) (q (q (w 0xa4412e824a85cf 0x1e0c35c82eb015e 0x129c18c856307ee 0x160400983db118a) (w 0x1a5c01982e7057a 0x13bc214866d0dea 0x235446689250d02 0x1f2c4e3898d101a)) (q (w 0x352009c553101e 0x2bc12e82eb0282 0xfdc3c183f30d72 0x35ac46284a70632) (w 0x19b415e858507b6 0x203446a89250852 0x203c3e589c7131a 0xce2a988110f6a)))))) (q (q (q (q (q (w 0x23fc1ed84a70abd 0x1a5c00980330b3a 0x13bc214866d0dea 0x203446a89250d02) (w 0x1a22007c429001e 0x19443d440138b52 0x1f1c4688411081e 0x93414a82708067)) (q (w 0x22fa057c0bd117e 0x155c0578663053a 0x302c0fd40af849a 0x29bc0578557039e) (w 0x1adc2388ae4815f 0x2b6400440bd836a 0x2bc1268557017a 0x1664501836e817b))) (q (q (w 0xa0414e866307ce 0x302c0fd824d0b1e 0x181c05e855716ae 0x506430800881ab) (w 0x7440a081b50011 0x2bc06a85950283 0x164a06ac0bd0aae 0x2f405785570282)) (q (w 0xcb46d640af81aa 0x3561f589f6817b 0x1512057c5b3015d 0x506126884f0fd6) (w 0x227a0dac1771779 0x140a0e7c893008e 0xf9c20384030982 0xf7424f82b683a3)))) (q (q (q (w 0x97612987928497 0x1c461b827f03da 0x31a148c5c5065e 0x72c14840c788da) (w 0x5be147816e8397 0xa4643983c910b5 0x348a14ec67b11d9 0x347c29e853f0936)) (q (w 0x32e06583f4856f 0xac36f837719e1 0x1fd450a87ef11aa 0x1bcc33286790d12) (w 0x305410f8b988057 0xb9e33483d0857b 0x4d203fc20300fd 0x116404c413584ae))) (q (q (w 0x80e2e485248133 0xb4212bc6f30bed 0x19cc12242d18b52 0x41e37e8106848b) (w 0x1022109c2070425 0x147c2bb42eb8cce 0xbe62e482f88633 0x1452189c3890625)) (q (w 0xb8c209432d8856 0xfe236803e8793 0x136a0e6c6710399 0x14401843d18d02) (w 0x21642ce88568063 0x12cc453807c87e7 0x24203ec68505ce 0xa8c03e8a310472))))) (q (q (q (q (w 0x11c43d86970162 0x6b400086870b36 0xecc097407d9abe 0x46af882700fa) (w 0x168c2f5840080fb 0x17e443b812f0e0e 0x261c0d2823f03ce 0x1d42cd887d117e)) (q (w 0x43c000807d1abe 0x1fec1938b4280fb 0x1efc2d4826510da 0x166c0978875065e) (w 0x43e0e586108123 0x88c280863d10f9 0x48406081911232 0xd1c1858899023e))) (q (q (w 0x21b449f87fb05ba 0x43c43b85a304ca 0x11c1f7840d0a5e 0x1f46af80010b36) (w 0x166c1508090821f 0x1f46af8001021e 0x246178852880fb 0x43e38386a706b5)) (q (w 0x33f20e5c5691731 0x267c5084223930e 0x284c110859284cb 0x7d457142218cae) (w 0xb9e1dd8d848543 0x21e4437807d10e1 0x14e43ba8a60865f 0xd1e37c8aad0da6)))) (q (q (q (w 0x31c21adc70d1855 0x171c62e440181be 0x10262868998880f 0xe4e1ca83930da5) (w 0x197c12981f103f5 0xa3e147860083e3 0xe561ac8387171d 0x103e49288cd1521)) (q (w 0x104e1f384b91851 0x46a24fc4611711 0x20c157411b88c2 0x136e2e089ac855f) (w 0x33e228ac03904fd 0x36456145258982 0x2f6a294c24d01d2 0x24ea2afc6790dee))) (q (q (w 0xf7c061456589ca 0x30e1fa83f707ba 0xf7e22e83ed0f1d 0x14f44d4813f030d) (w 0x1ed44c6849b0912 0x4fe27784350fea 0x287a0c3c4ef0579 0xbf420544898e0e)) (q (w 0x15a62e9886a85fb 0x197464680190a4d 0x15de2e389c48033 0xc361dc830d1399) (w 0xf8627383e1125d 0x199436f816f0d71 0x336a2bcc6f30d2e 0xb1c60a457b8a1a))))))) (q (q (q (q (q (q (w 0x19ec2228bd08aff 0x14140db45818cd2 0xe4417887db03f2 0xddc35a41f98b92) (w 0x35fa1bbc4ab0a72 0x3fc208450585be 0x14161dd85048b1f 0x264a2c9c49b1385)) (q (w 0xa1c41645958e1a 0x170625488948b67 0x1a222e2c70d132d 0x21d22f9c67d0872) (w 0xbf22fbc863015e 0xb0c43142fd898a 0x18061268ca28587 0x12de25b8c3b0011))) (q (q (w 0x282301c4a707ed 0xbd462585270046 0xcb2050c46b0ba6 0x34ba196c6f509de) (w 0xaa4152821f006a 0x244c06280d313d6 0x242c34b84d90e9e 0x1bd4277832d0d02)) (q (w 0xd625383db0cee 0x31f2069c37d05d9 0xc841ac42ed8a32 0x13662208c008643) (w 0x2272308c50f0df5 0xdba31ec67d0cf6 0x11640cf86558922 0x2a3c2488b848cb3)))) (q (q (q (w 0x1f4448466388b2 0xaac1c0468f913a 0xd1c0ac824a8d27 0x2ab434f853d06ee) (w 0x1fb4478869709ee 0x1b7c10087f50f6a 0x19a434487ef11aa 0x56625384410cf2)) (q (w 0x1362125cd770841 0xddc1a344d98cd2 0x4fc46a88f10f6a 0xa9c3f787ed0fea) (w 0x10d44d48689055a 0x1a5c33286f70cf2 0x12b4422413f895a 0x7c461b4347894e))) (q (q (w 0x7c62ab85b516ae 0x2bc45784cf0285 0x9541f68c388287 0x16d42ab80bd1686) (w 0xf6c2c38bfc899f 0xdac35584cf10e2 0xb74013830303ee 0x186c2b5856d198a)) (q (w 0x16d40ec85fb183a 0x19dc2ab82c510fa 0x21b421f80af10c6 0x21bc0a1887b094e) (w 0x50c47e82d88287 0x16d40f880af10c6 0x19c40668a068287 0xf9c05042d9886e))))) (q (q (q (q (w 0x203449282d910de 0xdbc2e6887117fa 0xc6c048882710f6 0x21f40f88143153e) (w 0x2bc43182c50c0e 0x16d42ab81d90bf6 0x28617f836e8123 0x7c40488d5f10e5)) (q (w 0x50e50584108123 0x1a5c46c810b1475 0x10fc1e0410b894e 0xb160bf81c083e3) (w 0xb66337866d111d 0x7c217fca7f10e5 0xc320f8c3db09de 0x236c2c943038866))) (q (q (w 0x2ff40c3864f0a7a 0x23c434b84ef0d02 0xc3640287b50ffa 0x33443e850b10e1) (w 0x20245fe431b894e 0x33443e8871140e 0x27ec085436b8886 0xf6c18d836b0aaa)) (q (w 0x103433884a7019a 0x42e27786f50da2 0x30c218dc0f30281 0x33e4018935019e) (w 0x2940558167117d 0x1dc1db881b10a2 0x2b6458c84d70c4a 0x2b74102876f0f62)))) (q (q (q (w 0xa8c5158b6d147e 0x129c17180cf0d72 0x1a5c33686f110de 0xcdc084870910f6) (w 0x16b40ea82ff089a 0x9340488c0d10ea 0x297a03bc28310c6 0x2e5c4f58b21055a)) (q (w 0x12b418689db0606 0x13bc34088411486 0x1dc4f788710636 0x1442d6828310c6) (w 0x19b437885bb0aea 0x21ec34b809110ea 0xbfc2268c0d0e12 0x18846a0800880ef))) (q (q (w 0xbfc2dd81d9017a 0x30da067cc8b181a 0x17e40c680cf0cbe 0x281a03bc07710b6) (w 0xb1c0608c151012 0x275c43188bf0282 0x21bc0c6844309de 0x24443a866d0de2)) (q (w 0x21c417f870910f6 0x303403b886d1546 0x16ec03b886d137a 0x1dc26d882680ef) (w 0xaf414786b8819f 0x23c44028c1517fa 0x285c2f087871312 0x7c41ed83b9076a)))))) (q (q (q (q (q (w 0x1a5c33684ef0d02 0x21b452c843f094e 0x209c67d886f019e 0x15d443a887b00ee) (w 0x1bc417f85bb0122 0x218a03bcc0d0e12 0x1dc43e40918766 0x180a03bcc0d0e06)) (q (w 0x21ec33783db0856 0x1040a740cf808e 0x53e33783388083 0x59e26b83c90edd) (w 0x218a0c6c3e70939 0xa8c31141d984e2 0x9c62538a3f03e3 0x21fa147c0390b2d))) (q (q (w 0x21c215ec443089a 0x21c217fc86f008e 0x30a181c87308b6 0x1bd4439430d924a) (w 0xce64a988288637 0x151c2a6819109c1 0x72a1b6c36d06d2 0x72e33f88d111e2)) (q (w 0x1dd217bc2f7037d 0x19345cb42a7854e 0xed63e088628767 0x1bdc25381591351) (w 0xc743af41598882 0x11b417a80fc8783 0x3ce079886281fb 0x1ba224ec3cf0b89)))) (q (q (q (w 0xafa267c60d18e6 0xa5e35086e9052e 0x12620d1c7450345 0x126c1f044998a46) (w 0x396072886287c3 0x218a24dc8bf10c5 0x3ac17e425184a2 0x201c50d40eb88d2)) (q (w 0x51a17ec66f0f22 0x136e25982fd0e82 0x218a0d2c1a510c5 0x9cc431426f84de) (w 0x6c60d8886284e7 0x218a076c0ed10c5 0x9dc431427584ea 0x3de12c80f684ef))) (q (q (w 0x3ea077c0ef10c5 0x37443140fb84b2 0x36606c886281bb 0x218a070c0e110c5) (w 0x3d443140e981d2 0x6ae0d5886281eb 0x218a126c24d10c5 0xac4431424f849e)) (q (w 0xace15988628563 0x218a0d6c1ad10c5 0x9640db41b38366 0x6ee12c81ba836f) (w 0x218a160c2590581 0xae4431426d84da 0x142e51588628573 0x218a291c9ed10c5))))) (q (q (q (q (w 0x27d443145559462 0x164e52088628b0f 0x218a2dac9e110c5 0x213c43145bb9596) (w 0x178653188628b8b 0x218a30dc9d310c5 0x1f1443145458a8a 0x193657388628c43)) (q (w 0x218a327cacd10c5 0x2c14431469995a2 0x1a8e5aa88628d37 0x218a354cb6910c5) (w 0x23dc43144198832 0x1aee5d288628d57 0x218a091c12310c5 0x28dc43146bf98da))) (q (q (w 0x1b4e58188628d9b 0x218a36acc2f10c5 0x31fc43146db92ca 0x1b7e12c8c8c8dbb) (w 0x218a375cb8710c5 0x1f5c43146ed9972 0x1bf638988628ddf 0x2bea380c96110c5)) (q (w 0x354c431470b84b2 0x17d62fa88628e27 0x218a38cc2591a85 0x2bc4431471d8eb2) (w 0x1cbe12c88248e3f 0x218a29dc53b10c5 0xe6443140b18162 0x1cc64f888628733)))) (q (q (q (w 0x218a35bc6b710c5 0xbe443143fd87fa 0xafe12c82be85f3 0x218a047c08f10c5) (w 0x41c431412b8256 0xe9e1d38862820f 0x218a23cc47910c5 0x2bc431473392be)) (q (w 0x5060a08862815f 0x74239bcc0b10c5 0x96428141d184b2 0x40e08188628a07) (w 0x620fcc25903f1 0x14a4431401984b2 0x180630088628a53 0x12225bc4b710c5))) (q (q (w 0x9c4431404984b2 0x3f612c80fc84e3 0xbb212cc259052d 0x12cc349429788ba) (w 0x2e624280b88d27 0x160a242c4b30701 0x25ec57b46518ca2 0x1b2c2ee8497048a)) (q (w 0x27f41b746c98d92 0x19e44818b988d97 0xac413a46f38de6 0x1a642b7424f849e) (w 0x11641f2893c84eb 0x1a6618f88348563 0x30ea158c2b10cc5 0x2d7400483e508b2)))))))) (q (q (q (q (q (q (q (w 0xac6158845907ca 0x13141b783e50465 0x2e12119c2b10972 0x4a158c4bb0996) (w 0x146437340138cce 0x318468c44bb8d4e 0x198e119835b0c2a 0xc7a3a1c04710f5)) (q (w 0x8bc25b431f80ee 0x141c1b784c5063e 0x8be1f28451085a 0x10b626284b906dd) (w 0xf94228822f0841 0x357c18f8090845f 0x19bc1558ae08123 0xf0e1e1836c863f))) (q (q (w 0x124e5c2849306dd 0x12de0bb86f519c5 0xbc42f485c90ad5 0x107e2e4841e8973) (w 0x18c2262c7c31305 0x762283c9e3040e 0xa2442e474584a2 0x11b43dc4747905a)) (q (w 0x3f23a5cc751196 0xf141b740fd8b92 0xf9c3a5874d8706 0xe8c1b740fd81fa) (w 0x1744496835f070a 0xf9c32e846d05ea 0x3f43a58c751196 0x3f43a686be81fb)))) (q (q (q (w 0x31aa07ec3e70e96 0x2fd41b143858b6e 0x172423686908747 0xf4c01f45b790f2) (w 0x3f463a83e30746 0x16c2e4835f064a 0x16dc38b82f508da 0xbd423680fd0b76)) (q (w 0x11b407e83e30012 0x2dc46b403f98ea 0x3f633582870556 0x20da1d1c287103d) (w 0xe8c07e83e3850e 0x207427782c481fb 0x2f0c45a88b31096 0xf5430e86290dce))) (q (q (w 0x7760ee828c858b 0xce441a428d858a 0xfc19b828d086e 0xb16348889e851b) (w 0xb1414689531149 0x772146c3d30b92 0xfc37c80fd0bba 0x16cc01f83e3086a)) (q (w 0x2ec212828d155e 0x312c00b80f700e6 0xf9c24584bf091a 0xf4c1ea83c506de) (w 0xd7c1ac83b70706 0x125c2e4803f05ea 0xa1c01f882680e7 0x3f66d8887c8177))))) (q (q (q (q (w 0x1a400b80191895 0x173443c401785ea 0xfc34c40198176 0x1c3c5e141dd8176) (w 0x179c384862e851b 0xd2c1d6828d09aa 0x77403b81bf066a 0x172417a80730032)) (q (w 0x12e43dd84de8033 0x1dfc024865d00ba 0xc28181d11896 0x172401f82f50032) (w 0xfa418080f68033 0x64201840b0cba 0x662e4803f05ea 0x12e402e8c6506dd))) (q (q (w 0x19741f386df0012 0xbd420180f10802 0x54a024c0190b92 0xdbc36f8009078a) (w 0x1ce2e482f507d2 0x3c61b783c50641 0x1cc62580df0011 0x12426984c101e2)) (q (w 0x1ce17a85c90032 0x13040398017083d 0x172417a80190092 0x3c435b8008802f) (w 0x2534625818d0cba 0x5c23c85c901e6 0x11e4004401985ea 0x57a024c2f5002e)))) (q (q (q (w 0x1aaa039c0f10796 0x12206fc6b70cba 0x5c06f82f500e6 0x199427140498b92) (w 0x37c32f8ac281e3 0xbd400b84790b92 0x10d4332843c81ef 0x20bc41b8415016e)) (q (w 0x54e6cc863d105a 0x197c07b8ad706bd 0x5c23c80df0012 0xd7a07bc2f50b92) (w 0xe120c6c325129e 0x21e40a98327051e 0x18743148bc3031a 0x3dc293856b035a))) (q (q (w 0x122c0af83b707aa 0x1e040048403092e 0x37c024841307ce 0xbd400b84790032) (w 0x3c200bc5c9007e 0x216c1448837082a 0x149200cc63d169e 0xdbc05b83e701e6)) (q (w 0x641ba8d99007e 0x11ac2298429007e 0x5c23583748033 0x366440f4049807e) (w 0x2dc256887a816f 0x1245b28c0501e6 0xfc17a8019092e 0xf2c1ea83b7002e)))))) (q (q (q (q (q (w 0x2c3a34019878a 0x5c229803f0032 0x36f430e85908033 0x172417a80190aae) (w 0x6b200cc0170692 0x15ca024c0190176 0xd5c2e480490a56 0x6600b82f50032)) (q (w 0x21ca024c3e706dd 0x6600b84650032 0x2de1ae80390501 0x37e2f581b30ae5) (w 0x1bb4078cd99104d 0x5c1ff80f7807e 0x8b405b41538176 0x3de05d80f6816f))) (q (q (w 0x36d42b5826d08f9 0x54c2e482f50bce 0x3c20a9c0f70176 0x261c38882130162) (w 0x3d40a98009016e 0x37c12680f701c2 0xfc17a80190176 0x5c232846b0b92)) (q (w 0x44406085b48033 0x2ee4c386e8816f 0x5c235801910f1 0x1b0c15a861a802f) (w 0x3c6277813e8033 0x1c8207bc7071889 0x13dc164402f805e 0x4fe0bb8ce28223)))) (q (q (q (w 0xcf20a9c45d0841 0x109a0afc2df0776 0xe1c020418d87da 0x30a020c4dd0042) (w 0xc620dfc67706fe 0x1a8a0e8cb850c16 0x132c4bb41dd8a1e 0xb401b82d0845b)) (q (w 0x9b60768140806f 0xa06076824d0db9 0xb8c2cf84c50f19 0xe6a146c6731862) (w 0x23441c985fd09fa 0x10e4009428f91e2 0xad62e587168027 0x193a058c0b110b5))) (q (q (w 0x18b427542c58546 0x167c12242b7856e 0xcf4006802e848b 0x1704426400d8686) (w 0x1040aa402f868e 0xdbc0508be08083 0x556457885a8143 0x216a164c3b31725)) (q (w 0x6b442d41ef83de 0x3641288272835b 0xb4606c874484a3 0x16b421f82e302cd) (w 0xbd6522885a82cf 0xc0634b86f513d5 0x216a02cc05910b5 0x6740b34319869a))))) (q (q (q (q (w 0x118c03b8bea82cf 0xc9e5618c168643 0x12120f5c1eb10b5 0x3940a043398192) (w 0xd2606c8140868f 0xd2e126864d0d75 0x31ba116c70d0459 0x175c42d434d8e0e)) (q (w 0xaf615e89b086af 0xf0212dc6f704b5 0x63c02f435988c2 0xcb6196874280bf) (w 0x1d0a009c67d0025 0x5c17c435f9ad6 0xb9e21f82e685f3 0x61a1bac4730e85))) (q (q (w 0x19bc30141878d02 0xe16383861086ff 0x57a1c9c4ad096d 0x1994379415f887e) (w 0xe8e11987248737 0x113a140c03f0501 0x167414e43ad850e 0xdae338836a853b)) (q (w 0x141a01ac0350e85 0x1b1400c43b38dfe 0xa3e18b828e8033 0x962019c6830065) (w 0x110c08542598dfe 0xf6c21584468217 0x1a5c37a831f100a 0x8f442d43178e86)))) (q (q (q (w 0x8fe11f885a847b 0x216a0d3c1a710b5 0x173c42d41a5834a 0xf8e2ec885a8783) (w 0x216a1f3c5cb10b5 0x174442d43ff8b72 0x102e2df885a8803 0x216a121c24310b5)) (q (w 0x8e442d41db83b6 0x8de11b885a8473 0x216a0efc1df10b5 0x1ac42d41e183c2) (w 0x1be037885a80d7 0x216a038c07110b5 0x18442d406580ca 0x15602a885a80c3))) (q (q (w 0x216a02ec05d10b5 0x70c42d41ab8356 0x7160e2885a8387 0x216a0e3c1c710b5) (w 0x6bc42d41a98352 0x1a6034885a835f 0x216a0f1c1e310b5 0x79c42d41c98392)) (q (w 0x7960f2885a83cf 0x74a0f6c1ed10b5 0x7540dc41d383aa 0x6de0ea81b68373) (w 0x220eac59f0d91 0x44c0f744138392 0x107e693868c882b 0x1be41de8b490d11))))))) (q (q (q (q (q (w 0x9341fe44218cca 0x191c67f856287fb 0x1c7417185a90c8a 0x30c221ec4410cca) (w 0x24941e4862304ce 0x1e2133c2e3094e 0x349c4f7407982be 0xa8c1c043c98506)) (q (w 0x11946ce43818182 0xca19acb9b066a 0x1944c040338622 0x113e03881ea888f) (w 0x11d413f83fb0825 0x11ce03b887688d7 0x11f611f823903f5 0xbda245c1c917e5))) (q (q (w 0xd8217bc00308da 0x1daa1b0c07106ae 0x7c0db448d8dfe 0x17a42b8838d041a) (w 0x145400441b7879e 0x16400444b78242 0x329c06b80088973 0x9fa260c11d0fc2)) (q (w 0x314405a44c58392 0x21da05ac3e5182e 0xb540e9422f845e 0x2f2c12a8c8b04f6) (w 0x19c038805b0012 0x4cc05f405b823e 0x2fe2fc827c80cf 0x34aa099c94303a5)))) (q (q (q (w 0x305a265c6050bf2 0x1946c544d3873e 0x137669389c489ab 0xd8c470838b0149) (w 0xda41ab824303da 0xf360cb8369879a 0x305a26fc24303dd 0x6bc43044eb97f6)) (q (w 0x140e129847c89fb 0x9f2283c27d03da 0x17244dc45258392 0xeac6b4452785e2) (w 0x3a40d582768757 0x3d41d085b48a57 0x13ae1f284ea8743 0x1dc1f2803b0411))) (q (q (w 0x158e2fc84468413 0x322c13d822703a5 0xb1c4b6422784aa 0x9f412e81ec8ae3) (w 0x70c0fd425d84fe 0x1fac4c3825304fe 0x16b612a84128b23 0x15122d9c23f03cd)) (q (w 0x6b42da45b781da 0x16ee2fc8db68b73 0x7b22dfc1c91b6d 0x132a2e0c5f90816) (w 0x6a42c844cb8816 0x94400445c983de 0x78e02c806503c6 0x141a2e5c3e31379))))) (q (q (q (q (w 0x2e9a02ec1c900ba 0x81c0f345cf9a4e 0x18426f45d184f2 0x2e6410d837a89bf) (w 0x154c3ba86d911f6 0xd7210dc6970cfe 0xe0c267437b883a 0x17b467586c70c36)) (q (w 0x183425d441d8d42 0x16f420e861b06de 0x1f1c5558582899f 0x154416e83f50f0e) (w 0xf9c2b685730cbe 0x82c14285838cf6 0xafc43b844101a2 0x2be456785fb10de))) (q (q (w 0x1a8428c84bb097e 0x9ac42084970bce 0xcec26785bd192a 0x76c111847c8baf) (w 0x160c31c81a903b7 0x21dc2fd828507ce 0x36f412c844101a2 0x18ac1c3838310de)) (q (w 0x125c2f385d706de 0x16f464a826b1082 0x149a111c33b099e 0x80c1c881e106f6) (w 0x5c27f83870706 0xd3c5da836e83c3 0x256c10982f1068a 0x168c43681e115f2)))) (q (q (q (w 0xecc30288770b4a 0x16f413582230b36 0x78619d85e7192a 0xe1c1b784bf0611) (w 0x96619885b08447 0xfb43508287074d 0xbc4296882685e3 0xfb4178c51904b2)) (q (w 0x1c41b143098aea 0x109a19dca8f0662 0xcc44ff83bd0aca 0xfb419d846110da) (w 0x126440d8d15021a 0x15d431c823f0486 0xcc6437884101a2 0x2ccc09481770289))) (q (q (w 0xccc2b08b2304c2 0x1d043e387730f86 0x1e443c3878d0342 0x21b44ff8c31051a) (w 0x344220833106ae 0x17b420e838310de 0xc241b783710c56 0x167433d85530ab2)) (w 0x78443a86670aea 0x16f41358841092e 0x343 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,16979599447),(5,139102516093015),(6,8296317647994622710120197952544786),(7,7768700182563646550120300613918744),(9,13872528070709118427209),(11,15369674953),(12,76473118375285377283366964),(13,954875284611965065),(16,116561655931021),(21,314474553374930035568724746310),(23,1135023664799686749),(24,1022569908321504767206523871241),(25,8377363106487111451338147499679784),(26,38386973837479377619034144),(27,99136381775375726545264647),(29,972895731307323527),(31,125908377215129),(32,41875225651923098187490784342059417740),(34,1013428674085724308),(35,16979255381),(36,117112150016204),(37,7637744768020833730696),(41,84122438606985),(42,79723788034088),(44,84121834545192),(45,9408812373322373472404),(46,127556838809640),(47,86321931624581),(48,79723788017704),(50,84121834528808),(51,945858736622305427),(52,110510113595432),(53,84122371432488),(55,110510650499112),(56,110511187370024),(57,8560271153680745005191),(58,1843241),(59,2040039),(60,32704756629011106798439131865541730463507066462278),(62,123703179010133),(63,1207024624592855044),(66,7563957791726800871560),(70,4219246330294658315468693994274948),(71,1153060607593242676),(72,15503990809),(73,5152286701149666038394333502251144),(75,812120101569158100485778120709),(76,9445746396616157946057),(80,8560320694376492990597),(83,7674633752569565028492),(86,140204444393673),(87,15504023604),(88,125906698272808),(89,140204444295321),(90,8486475169637701583038),(91,693295991205278315487040815112),(92,462803294765761748747912408612120056545300),(93,1153061709118554284),(94,1044962122311327879),(95,15503605800),(97,6896306495139223013308140112478214),(99,117111478493317),(101,56494542808180514925020285453910351878),(103,1531277205459083284),(105,4021840607618468773892),(106,1139534965237276850),(108,84122639949876),(110,86321663205428),(111,1044961020786090036),(112,117107988783156),(114,86321931657268),(116,84122639835188),(117,1013427027905290373),(118,117108257234996),(119,86321663090740),(120,314474553374930040517197987869),(121,117108525670452),(122,117107988668468),(123,140202833731774),(124,162184005533772),(125,7822122130718134927413),(126,139654889218169),(128,27204041026120535947534340),(129,1031441424602669108),(130,140204444410069),(131,140204713123892),(133,5192871301101062940657951523119129),(134,10201538613),(135,140203236532443),(136,115457138711701986201788447),(141,7933005262641651941521),(145,7969898751338826735668),(146,140204712927361),(149,1153060607593136180),(150,426005),(151,126459139006569),(152,1139531116677685405),(153,569519521424225362647801192489),(154,968376734893375635),(155,140204444410009),(156,139104932782233),(157,549711270762787298127209709710),(159,871548477969045276132095811613),(160,1212468),(161,2596388618048186536256527420096534),(164,837758051981418645),(165,62870636581021727692275848),(167,21270183535847008782439235897457713212),(168,8191345248066774179987),(169,1013431976379170969),(170,16980582440),(172,38388007003775639711555615),(173,7674633752569565028488),(174,125357748330601),(175,99135754568062822179741766),(177,126457259958377),(178,69521536635570077278822537),(179,250093207781356225953725227025),(181,8376952117345392167870998744997950),(182,69521425950599287018160262),(183,4021673968383801278492),(184,15638208713),(195,115457138711705834492715055),(198,122060220711059),(205,786473),(207,1044958823038181577),(208,1569466270612932738246425188993892966358239792909970579496),(209,3969690553638714945877731433721816638453776388),(210,95118829191208),(211,95118829854760),(212,125905692565544),(213,90718635196456),(214,125905154768936),(215,125905155432488),(216,95118292983860),(217,125905692565556),(218,2535600813381616266737337235660829),(219,567044850603538130252585148457),(220,1026915284114505769),(221,1026915284114505781),(223,8052958439684968077836288243703814),(224,314474552489441284032781615133),(225,11745419304),(226,96218475716648),(227,127005338427432),(228,11208286248),(229,68623991745300102137103029644802318418),(230,2596457951153051749317209468674073),(231,1139547059529613432),(232,633902377178868445226508845257),(233,1035923583015108649),(234,42540427933773874762235299084995108889),(235,31133566511758590756855849),(236,103366039601204),(237,1148515223302610984),(238,1148557008301645876),(239,128104984272936),(240,633902378470199082129671790689),(241,1049422835011190824),(242,792724804889280552),(243,1044931881714614312),(244,1153051262549614759),(245,1044926384022028328),(246,1044931881714384936),(247,1044931881580167208),(248,1032499119231913426649661218884),(249,1044962122311000230),(252,628943061641223229214865694773),(255,4575283472122610548773),(257,1153047412447191216),(259,12819341489),(260,75263602232841539947847817),(263,9445872500154771898583),(264,76473782494107422701117597),(265,1153049061915877565),(266,626466576952128180762808254664),(268,8191138089630942093469),(269,4259929638539003912007765164257674918099370028),(270,139096341798996),(272,77078282337941882249027756),(273,9335079443521934499972),(275,126453703295017),(276,122057536045215),(278,139103322087612),(279,1013428127953371161),(281,123709488275657),(282,2596388618048038957796489825615894),(283,97318524297256),(284,11879702568),(285,140204712501300),(286,97318390079528),(287,11879686184),(289,11879456808),(290,13134568225872584286281),(292,77380587570808037050081478),(293,6896568975908937534593931405860884),(294,1466420),(295,842263300809064500),(296,90170222338100),(299,14020097521899533074492),(300,77077507489113046001451142),(301,1116963634611494999),(302,1044926384089137192),(303,14020102025498287898684),(306,77380550686333686760734917),(307,69288605738234452908259457786001825845),(309,139103053660317),(310,14295441460),(311,103366039732276),(312,69288605738234452908259457786001784884),(313,97867541938228),(314,8560320682279046381620),(315,103365100077108),(320,972894630990520372),(325,76775054659769705311027358),(326,255046177048816334215395442708),(327,8376952117346203946215678308704335),(328,1148544913471438888),(329,9445746396616224612497),(331,1148541614736203929),(334,906280312266878369298641436742),(335,1153061707239088283),(336,138551150108828),(339,2576175538225075417860921459310621),(343,7416370328338242347144),(344,9335065932723656401095),(345,139100906020916),(346,128108473557045),(347,3925105400284408239174863588223700058899742751),(348,139100905906228),(349,13208364209366677250121),(350,954873082366664793),(351,860291444220592181),(352,138551149953077),(353,1148555904158957620),(354,124805576106036),(356,1427420575756821687515386645161983137542307860),(357,519972726879302071166366421863002574135326),(358,972894631259168916),(360,103364361871412),(364,125358553669749),(368,8486470664937689784454),(370,117655865196629),(371,106390194929466135286456352),(372,103367843513966311968006217),(373,113643749955258444944179241),(374,140202431152343),(376,347130055760237754631385541592630875439225),(378,136904567357480),(379,574473699359210129510244614277),(380,1148557008569966644),(381,8449622214436684669076),(382,1069618884180896623623756283924),(383,16980295892),(384,2576175540340474259280834415018016),(385,136903761068118),(387,1026937276696404133),(388,42374274374889011700069667944174395495),(390,8458052034620401635952078461501446),(393,76775349870719781284741294),(395,4685909891720541544477),(396,136904298405928),(397,123153960394877),(399,114852675792889670577594397),(400,1121514518138265747),(403,7969961830872345886852),(406,4685909891720541372436),(407,136354543091924),(409,59489605733910268203474826212166672452),(410,347129889647313006964971099539482294648966),(412,2596457950851078521807337546817561),(419,10537345076),(420,10268860468),(421,14295474228),(422,9408852908468806017232),(424,39382618891470494255621747568169001028),(425,316947712484904400320446332948),(426,1148515767353024535),(427,15638011944),(428,968387732828315801),(429,1139540463198052540),(431,106390194929471083759968288),(432,7969930299079226761256),(434,12819202207),(435,224306412503116),(436,65289558329570592602259496),(437,628938222100504030028019179545),(438,5192920848324896140774745310879897),(441,940937193274485733610467500109),(442,38689980096166527360032793),(443,63145469524914422841368397206182887501),(447,102763306790159455309414420),(448,3833744359912111212127247101788245),(450,140202833797292),(455,140202833797333),(456,125907840344228),(457,106390158162085375241347101),(458,574473095154568256077478568134),(459,1013428126947205273),(460,783716505653289012),(461,38388007003778938716274776),(463,968384434159108228),(464,1121514519010517044),(465,76473118393303623680966832),(466,15237812302249389121609),(467,137454121795636),(468,120411020517535),(469,1035950523265114279),(470,314474553374930040517667561497),(471,315820256148460409418912161102249963167880),(472,131406136795343),(473,9408979019155319357629),(474,103366039478324),(479,3320778767723590647824),(480,136904835899432),(481,5192920848324896140774745243721881),(484,1121514519009861657),(486,4543794603279810030776729048514600),(488,8377209640307959279845652187250775),(495,1148541614467260563),(496,2596457949944125916191783693893664),(497,136904835670056),(499,15638241320),(505,8486529181490973843486),(506,12544200349672429617172),(508,16980582452),(509,137454121820307),(510,117110606078004),(511,128108608659496),(512,128108474212392),(515,136904567431383),(516,9445746396616225120463),(517,15638257704),(519,1032473428561955796015093415956),(520,12617996333166656798742),(521,91819019894824),(522,70124191530241297738801192),(523,12618009843414641926169),(524,9408960999258379182132),(525,1139538264443338916),(526,1153061709319610420),(527,17181909032),(528,20771641897886637287967715372755460104),(534,123709890928846),(535,9445746394417000456352),(542,2535600812474921893017518174797860),(547,747681659978039336),(551,8560194564996805632040),(565,1126017017582747688),(568,70126147164364328548991125),(569,2039910),(570,1859774),(572,972894630654926900),(574,12483698728),(576,314474552969101674194794111049),(577,123709689569486),(578,2596457950851078521807337546817556),(579,972888031169323161),(580,9408852909568586064073),(581,972895730300674088),(582,140204712763549),(583,871548477895258300936769232925),(584,123709756735703),(585,70125741290960360201330824),(589,1556532),(590,1139534415682797773),(591,1040453574143320217),(599,900803496478711895),(602,103065280049201673126322246),(603,7969849211742925766788),(604,689131016531509288),(605,1153061708313092311),(608,972895727750717593),(609,1153060608197550268),(610,12751790120),(613,17114652712),(615,9445881522746920771636),(616,9408884439714115485872),(617,7969961830873889390724),(618,972894627769131048),(619,812120101421584147895967621137),(620,2596448046424069914591512599199773),(621,2596457940876739407581917187571724),(622,140204444418088),(623,1044925283235307560),(625,21270102396309607776060446783033704480),(629,8486475169637701582982),(636,871548477895258295988430045209),(638,8560320698775009009704),(639,8265145769249046364316),(641,12013936680),(642,6652887870845617393611912230805529),(643,127554490007592),(645,12617809972),(650,12751806599),(653,140204444410057),(654,633901471001080129457650786476),(656,871547571053319637375010471961),(657,10671521844),(658,11946483752),(659,1031443075682607240),(660,109411675840564),(661,846760851511083048),(662,999917328870744217),(669,1148501473702084631),(674,17046863924),(682,103915526193180),(686,255046177048825345263880806473),(687,113643713061762600675221577),(689,1040415635757121576),(692,136903627710617),(696,1204287),(699,140204444524760),(700,7707630123941009637078583111696412),(701,1013428127551504537),(703,115459463005963822914322519),(704,13872528070709252628553),(707,139098758094900),(708,1144037465621373086),(709,707149264069992584),(710,117108659953811),(711,103366625961301252495368217),(712,17114169384),(713,103915527053364),(714,9335124485567065891024),(716,1031444175731146949),(726,98417498947624),(727,11678351519),(728,140202431144134),(729,1044930232447172648),(730,11007066164),(731,139652272169012),(732,125904013918248),(733,15502573608),(734,140204712845519),(735,9060122664),(736,127005405282344),(737,9445795942808457650352),(738,97868145918004),(740,9408884438611314933800),(741,136903493492776),(742,136904567349449),(743,17114800168),(744,8560140528398481260584),(746,3991994021096221501348298409755340450944057367),(749,9150634525732254580777),(751,1153061709319749852),(752,9298019298545446846516),(753,4021840609816753848364),(754,871548477969045276132096204873),(761,113643749955257345633869897),(762,125904350126132),(763,15502966836),(764,15503515688),(768,117108995465268),(777,1035953272043544681),(778,1139534415213011077),(780,1139538264174731440),(781,139100905914420),(784,17114169396),(785,1032480683002357733374919475260),(786,871548477969045276132095811609),(789,140204712829133),(797,16711950489),(798,126458199482487),(799,316949223900469367184646807572),(804,14093889002891697963059),(806,1433652),(807,124807187562548),(808,108203214782563847118676006),(809,139103322218702),(810,1013428677844254924),(812,1044958823038157001),(817,1139534415213011132),(826,38388006895680449608409117),(837,1153058409375604949),(839,8486515701484524347494),(841,2596457950851078521807337077055508),(845,968361341596360756),(847,115457138711701986000478267),(852,8412688192242478899252),(855,968391028141875336),(861,959364588843016244),(864,139103053717710),(869,9445804950008584847536),(870,125905692500020),(873,968358592548855860),(874,1031422181739896884),(875,1026935627428962436),(877,9335065929424986906676),(885,968391031362986036),(887,1153060607593127988),(893,140754602934444),(894,972865490711109684),(896,117107988676660),(898,140204444491991),(901,954848892909838389),(905,8117526774614707970100),(906,2941269),(908,103915594154037),(909,314471832406338143370275766292),(910,309521584181274929547153317940),(911,139105066647604),(913,147890354372684),(915,114852675792889671047356461),(916,3547445),(917,17248821372),(918,126034354072504369630814285),(919,702645110458195989),(920,139098758209588),(921,117110606028852),(922,115457138711704185628008527),(923,1044961022799355956),(924,103668635803040358059900936),(925,13356122247),(926,3547417),(927,13208332683068834390054),(928,3547421),(929,8322211925),(932,1032480683002470323365603852365),(935,2576175540340953888138649257287712),(938,2596457951153051749317209468690461),(939,222657145061452),(941,9445804952208547750093),(942,14094442946197835399262),(952,3449161),(953,3481929),(956,126035018123768025208995866),(958,1148557009844371508),(965,10201538601),(971,122060220833945),(973,3514711),(982,140202833862860),(986,3514721),(993,3481957),(995,3383655),(998,3481959),(1001,14161526950),(1002,62870636590033325060661384),(1008,118757994471557),(1009,124826092412252981700476978),(1016,316950433453500798318284529724),(1017,972894631594459205),(1035,725163654659670032),(1077,136904768675993),(1088,977365238222078024),(1100,972861641279143966),(1112,139653412757623),(1115,954873080286290009),(1116,103366958043230825345597513),(1118,123159664599129),(1123,4021840617514677665836),(1124,14093889002891698135102),(1126,3416421),(1128,3383639),(1130,3416445),(1132,314474552895283167754157989920),(1135,954848893111279751),(1136,113260906135695),(1141,1153061709319864540),(1144,3383679),(1146,123709488226505),(1149,108203214782563847118823494),(1150,136904768659609),(1155,9445746394417134690464),(1157,2596462895357238023783994054197280),(1162,3137889),(1163,115759370031484459931009056),(1167,17114120351),(1169,17114218655),(1170,3416405),(1173,119307279958088),(1181,2454411750822624829774249354067988),(1184,1153061709319864508),(1185,999917878962102407),(1194,1153060608197492924),(1195,1153060608666992819),(1201,1458239),(1206,1556627),(1209,8560262140434176327816),(1215,21270000932260853722454807573319385108),(1217,107598678058758090038738980),(1219,17114325164),(1220,3514709),(1221,88521223381088),(1222,3449209),(1226,1728678),(1230,1144045712428294318),(1236,38388007003775639376035900),(1237,14020097521897922011165),(1241,114852675792886372512718908),(1245,8560262144832491298952),(1247,972864940955279496),(1250,140204444549336),(1251,3449175),(1253,21269757543345609902387198360010620936),(1254,21269757543346214365297005674597974024),(1255,1153061709319880926),(1258,114856697196610189892943932),(1260,314474553264218049226603929629),(1261,21270183535851542438757256940415844384),(1262,21270183535851542438748247541600976928),(1267,103064763441275221303656456),(1268,139100905914525),(1269,21270224100671354205007912149505785888),(1271,136904768676053),(1276,102762273731957281459183645),(1279,125357748035653),(1284,1153052362061512877),(1286,19275672138467955724088101795205906440),(1287,1148554809748152533),(1290,3514697),(1291,102762421323925919114084425),(1294,77380550686333686760472748),(1297,114854926309179113775988828),(1300,1148541614803321039),(1303,71333560125763489279221905),(1313,85768416796697),(1316,871548477747684348346891501597),(1317,871548477895258300936769216537),(1319,17114062900),(1320,8456142878),(1321,12618144956902162473030),(1322,972864941223780500),(1326,85770296074293),(1330,16711950537),(1331,16711876809),(1333,103367843513964111937658905),(1336,17181909221),(1337,999917878962151559),(1344,139650795937950),(1347,16711950551),(1348,8560302678878136598664),(1349,13208413748962578186278),(1350,1139534415213011092),(1351,118761685827731),(1353,2393611563733162676467502080507924),(1354,16643334169),(1357,102767107283309401096208404),(1358,136904768676041),(1359,136904567234713),(1363,136904768757976),(1364,1121524414547656776),(1365,1458215),(1366,38388007003775639510253630),(1368,127006345150639),(1374,7969930299079226622021),(1377,109413353537668),(1378,10200981545),(1383,1153061709118496990),(1389,1144019321397559454),(1391,88521223381022),(1401,108203214782563847118823462),(1403,102762421323924269040902169),(1407,871548476862213607912533917727),(1411,102762974748767778006278212),(1413,871548477969045275582340440096),(1414,2596462901099820161414716639649817),(1418,88521356574736),(1420,99135643833552435346219033),(1421,37887298265750795507885342006801834129),(1423,114852675792886372512530491),(1424,114852675792886372512522269),(1430,126035128849273411341033549),(1431,122609975935006),(1432,123705863905308),(1433,1153039710563565598),(1435,107598678076773038438522948),(1442,99135754568056224505602065),(1443,140204712886460),(1447,138547123134561),(1448,9445804952206936744081),(1456,102762974726249779869425732),(1459,136904097587413),(1465,2576175539736011340464119670374431),(1468,1783495277937418316),(1469,9187469458837173674137),(1471,871548477895258300936567914521),(1472,1040450275608510599),(1474,981902929958609095),(1477,574473094970082794893888102536),(1485,9408974512256620175567),(1491,17114800360),(1492,16711852233),(1493,102763306749625409193877529),(1494,107599010100150317097787465),(1495,1067478469435760772),(1502,2535600813381616266737337235669021),(1503,140754200223897),(1504,68173210812440),(1506,106390194929471082819952657),(1514,1153060609606852828),(1522,972875386315767943),(1524,16980582616),(1528,16711983320),(1529,118761685827750),(1531,972863841443676305),(1534,14093884498193632993367),(1535,972864940955304081),(1537,136904567333017),(1540,38388007003775089955758153),(1545,17114800357),(1546,115457138711705834291388478),(1547,118761685950662),(1548,103366958002694580072947734),(1549,16980582629),(1552,136903627808969),(1560,102762421346446116274118676),(1562,9445881507353758081184),(1568,9445746397716005183689),(1576,118761685926095),(1579,972894631594926228),(1580,128452205653178585480462344),(1596,9408852908469007302810),(1603,120411020517471),(1605,1360019),(1608,972888031169290375),(1613,140754200207513),(1614,136903493492889),(1618,118760477499525),(1629,136904567349401),(1644,871548476862227118710610714641),(1645,1013431976379072665),(1650,69521536667095274670841990),(1651,1148541614467629209),(1655,140204712976574),(1666,954875284611965093),(1670,139103052759068),(1672,1126026365982359730),(1676,1139534415213011140),(1683,16712015912),(1686,9371954918371362455710),(1694,122060287959187),(1698,1153060608667254963),(1704,990909029500002437),(1709,954875284611965077),(1710,720662262310830213),(1712,959350843269759108),(1715,122060287959206),(1716,1035941177416278183),(1720,564567156804165031984178462852),(1721,1035943926598009031),(1739,123709890871453),(1745,84120961450012),(1747,17249050720),(1751,8276168943170207795639795449389118),(1755,1359924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec1b785ed0eb5 0x68443b86050816 0x240f085bd0446 0x17b41d986ce8343) (w 0x181420584bb06de 0x17b447542238b7a 0x984178836e84c3 0x16f40d082230ab2)) (q (w 0x6860f0800907da 0x2b3c43b85590611 0x7842de86a10a32 0xdbc142841c8447) (w 0x242de81a10446 0x260c19981fe8343 0x9620ffc553048a 0x88e28c83eb0a5a))) (q (q (w 0x30c212cc5bd021a 0x6f44368af30e2a 0x1940f781e506ae 0x69c11f8287104e) (w 0x19ec4e786fb0bf6 0x210414284a901a2 0x986315886f091a 0xedc1de80a51035)) (q (w 0xd5c43689ff1276 0x69c11f809b03de 0x1942c881f5010e 0x5dc13084e5021a) (w 0x55c06884a9050a 0x4bc599886f1082 0x1234315887510ee 0x7842de825906de)))) (q (q (q (w 0x1be400288710342 0x21e37888730dee 0x26e1b7824d01a9 0x16f42ac8087083a) (w 0x21cc002887103c2 0x11f436540878de2 0x181416782850816 0x12ec2de841d19de)) (q (w 0x181425d836f0c0a 0x1443885bd010e 0x6640f240878de2 0x686209827c81ab) (w 0x9661428d450a49 0x17b41b785190df5 0x9662de82590bde 0x17bc2f684ff0df5))) (q (q (w 0x255c10581e484c3 0x164413e8059047e 0x9842098287104e 0x1c1f7825904d6) (w 0x82e2de82850006 0x1b042ef851906dd 0x98212cc5bd0c56 0x133c5a3894104d6)) (q (w 0x21c12c886f0416 0x1bc400288710b7a 0x7ec0d281ee810f 0x79a0e2c1c50072) (w 0x21c5a7420b834a 0xeac69e408790e6 0x111c0048259951e 0x45e02c8065022e))))) (q (q (q (q (w 0x7ce20581c703e5 0x21f2130c3570b85 0x21e43986f7010e 0x15ac20d86191a09) (w 0x2f5414c865708fa 0x9ae1f385e712aa 0x28540ff84a116c1 0x1fd449288cd0f8e)) (q (w 0x4aa14cc7ef0fda 0xd4431b42f18c9a 0x8e42cb85510c62 0x102c0e3860903e6) (w 0x18bc11c8616838f 0x1d40f9c35704c2 0x496092808684c3 0x21c378807504d5))) (q (q (w 0x241c241854e84d7 0x18d40ef827c8613 0x1c646a286170c5e 0xdbc11683cf0bda) (w 0x83c184852f1316 0xa14378812508ba 0x77e043800510e2 0xc1c0d5808b0719)) (q (w 0x18d40f1822b03ca 0x1bbc03a82390c32 0x77c1e785ed0256 0xc244c5840906de) (w 0x1174149820f04d6 0x14438852f0de2 0x176c23e41df810e 0xbc20f1c62f0c6a)))) (q (q (q (w 0x77c3788827050e 0xf1c15a859483bf 0x2a2a115c0870ca6 0x8ac3e388751556) (w 0xec418583f70f0e 0x54c66d866107b2 0x143424b866901a2 0x21bc222852f1a1a)) (q (w 0x14438865308ba 0x193c20d422b810e 0x1d41f381ad0032 0x22135c653078e) (w 0x78a15ac52b05a2 0x1b14159861b0c1e 0xacc03a82b48567 0x1174539822b04d6))) (q (q (w 0xf1c28686f10d0a 0x1443881df0ca6 0x8ae4368877010e 0x6b400c84c30835) (w 0x664137401987ce 0x1e3432d87c31306 0x27fc1598af703aa 0xa1c03a801910ea)) (q (w 0x34342d1822b104e 0x1bc4342886d10ee 0x125c43786690a5e 0x21c0ef8653078e) (w 0x7562fc82788033 0x6403a840b0426 0x17b46a2822d079e 0x1174107840906de)))))) (q (q (q (q (q (w 0x1bc4043800510e2 0x1d40e341df821a 0x2bc43a89ff0b52 0x21b422281df0256) (w 0x21c43786690de2 0x17e42cb412b8032 0x181c19480750816 0x21c400c812b0ca6)) (q (w 0x92200cc087000a 0x2641b785ed0646 0x17b41308459041e 0x1bc404c820f06de) (w 0xf4c002887108b2 0x26609280870032 0x67a092c57b010d 0x494413828906ae))) (q (q (w 0x21c400c86530562 0x6604c8087000a 0x654004803b0149 0x1c6411286db0d52) (w 0x1a940f186170462 0xe2c3638511029a 0x1b5c315849d085e 0x10242cc8215175e)) (q (w 0x2a341f286850cc6 0x346430a8233098e 0x1bc400c8451041e 0xee043800510e2) (w 0x8bc4138b811ac1 0x2a341f2803b0aea 0x21c400c861508a2 0x18e2002c087000a)))) (q (q (q (w 0x661f385eb047e 0xa5c1a68a290905 0x6437d403b88ba 0x3f404386f100ea) (w 0x3f42878099800a 0x142a052c087000a 0x1fa092c1f50aaa 0x51c09480110e46)) (q (w 0x1acc064807f828a 0xccc5d68983166e 0x1d043e387730f86 0x2743c887870f1a) (w 0x4f4259819515ee 0x4942a981730cde 0x293c37d8851034a 0x3f428786f100ea))) (q (q (w 0x1114002887b010e 0x21d441385a30cf6 0x1bc42a580a513fe 0x1404380fd0a1e) (w 0x2764368827050e 0x37c32f8d5b04e5 0x32a052c1b30e6e 0x23ec3588315061e)) (q (w 0x233459687c7166e 0xd0c3b7876d124a 0x7ec05289ff10ea 0x17ec306861f053e) (w 0xfac25d804d18f2 0xf3c1eb836f1036 0xa1c04e83b7078e 0x19ec2d1803b104e))))) (q (q (q (q (w 0x21ec43b866f088a 0x143c378886f10da 0xee00280fd010e 0x143c6738d691acd) (w 0x21c00280fd08ba 0x2961e3836c813b 0x4ae1f381ad0ae5 0x51400881290345)) (q (w 0x260c59b86b3028e 0x1f1c3b987c30666 0x1e443c3878d0e82 0x462a9866f07ea) (w 0x1bc422e80a50139 0x1407e80870a1e 0x443e18bac813b 0x32457b81750f1a))) (q (q (w 0x21b44ff88750aa6 0xf3c6ad80de8023 0x4404c83e70b6a 0x1bec42881a5024a) (w 0x143c3788075149e 0x1443d808701fa 0x168c33d886f088a 0xc54545401190da)) (q (w 0x2cb419980cb006e 0x19bc4ff88750aa6 0x21b42d1867b088a 0xa1c0084037924a) (w 0x125c43b809d104e 0x88c27040118076 0xc941cf8a8905e6 0x11641ab836100e2)))) (q (q (q (w 0xee0c883df07a6 0x30d422c83c300ea 0x143c37880111882 0x276043800501fa) (w 0x3f428783d30131 0x12d204cc005010e 0xb7413283f50bf6 0x34f400480691512)) (q (w 0xc2c19288410192 0xd5c5cd83951b2e 0x310424b83d308b2 0x21c07e850f0de2) (w 0x21bc224867b000a 0x21c04c807510ea 0x27443b8687104e 0x21c342832f0022))) (q (q (w 0x3f41c780868023 0x1bea04cc011000a 0x1524202814903ee 0xdbc3538049092a) (w 0x28a43788547079e 0x62c00280fd010e 0x21c23486f10a92 0x1bec14280188093)) (q (w 0x6b41098276813b 0x274076807507ce 0x21c00280fd0de2 0xe943fe409d8022) (w 0x196c34a85dd0d7a 0xaac16786e703c6 0x21d443686650d0a 0x9342f040cb90ee))))))) (q (q (q (q (q (q (w 0x210404e80cb01da 0x13241e380f70c16 0x1bc40248497085a 0x21ec008808701fa) (w 0x12604c8871000a 0x197404581b70031 0x17a4201838d01da 0x3ac149859905f6)) (q (w 0x11a42178191079e 0x9ec2d6827e8117 0x7dc2f881e30dca 0xf3c07580750b22) (w 0x1424216836f0116 0x4407e80490a26 0x1bc404380050d0a 0x3d407081a08093))) (q (q (w 0xa1c12680750b8a 0x209c00880870df6 0x1407e86f10092 0x16642f4812a8117) (w 0x261c2f881e2813b 0xaec13d85fb059e 0x93403a809d10ea 0xf3c3cc87cd050e)) (q (w 0x1424428836f0b1e 0x22c27285170a26 0x21b443b88270622 0x21c3788049095e) (w 0x4400280fd0d0a 0x2e6a024c09910e2 0x3f4244842d02e2 0x140248011002e)))) (q (q (q (w 0x1cc19a408b810e 0xbbc0b8801708ca 0x22c289850906de 0x21c00880990092) (w 0x882008c00501fa 0x12630284d11412 0x21c29780750521 0x1ce002801101fa)) (q (w 0x102c50480490175 0xdbc1e786050de2 0x4408780730a26 0x1d4002808701fa) (w 0x7140f34005810e 0x1260d4856c8023 0x164032c0650011 0x12c47080a280b3))) (q (q (w 0x8f40f781ed041a 0x22dc439404b80d6 0x9740d3841280e7 0x22e0d2850a810f) (w 0x5046db80e90825 0x1540f240998692 0xae404540a38392 0x2ee172886e8117)) (q (w 0x3606283f10019 0x9d413b82dd03e1 0x102062c3e7035a 0x188c1fa82a30182) (w 0x129c49282dd0042 0x4403281ee8083 0x3941cc824f0472 0x460d6825107ce))))) (q (q (q (q (w 0x16c2032c23b0c41 0xdc40af836f0616 0x27fc43a8b0703fe 0x1ab437f85bd03c2) (w 0x2ec33d866900e6 0x1fbc46689250b46 0x1fd450a87ed0f8e 0x21bc00288770b02)) (q (w 0x1ac2e440cb90da 0x138c1de881b0486 0xf9c253867b0cd2 0x16043f7826710ea) (w 0x85a06fc5a3000a 0x15cc01080410582 0xf9c11f85eb0352 0x21d406f81730b22))) (q (q (w 0x1fbc2d1807304ce 0x21b400288770b02 0x8643780cb10f6 0x30423882c50909) (w 0x6b400880c51082 0x8438e887507ce 0x1fbc2d1867b00e6 0x21bc00288770b02)) (q (w 0x46065887b10da 0x1405883810189 0xdc0868021894e 0x21ec2538011104e) (w 0x1fd43e38a150196 0x168c2c087ef0fda 0x14437887710da 0x35ca008c87300e6)))) (q (q (q (w 0x11740a98cdb014a 0x336c2de8d728083 0x143c383804102a6 0x1060088685065e) (w 0x1a14197828703b9 0xa8c058803680e7 0x69409283390966 0x1fbc2d18445050e)) (q (w 0x1fd450a87ed0f8e 0xe1443680050b02 0x209c039887b10ee 0x44437832f0082) (w 0x1646ae40118d0a 0x34434940378012 0x168c4414041800a 0x2e1449183cc80e7))) (q (q (w 0x21c5c5825501ae 0xd5c11f84150352 0x48402d859105da 0x434008846100e2) (w 0x3162208872814b 0xd8418e82b10075 0xf4c3838c410a9a 0x29401dc4590a1e)) (q (w 0x1642052c10d0022 0x97c00a80d303fa 0x249446a8623019e 0x12c40d4015894e) (w 0xd7c0b9817b0b22 0x12e42884f10f62 0x54065c263019d 0x17ac0244015924a)))))) (q (q (q (q (q (w 0x12c16b859108ea 0x43419b8005002a 0x166c097859d10f6 0xbfc43888bd10e6) (w 0x1a1443b832f0176 0xe4200ac0a50022 0x14241b7820303b6 0x644c386fb01ee)) (q (w 0x21ba024c3d30e0e 0x156404d4015802a 0x16f437f82f9083a 0x3a406c84128097) (w 0x934230805b04fa 0x63403480088137 0x1f7414e830b06ba 0x13d4138875705ba))) (q (q (w 0x21d41db837309ca 0x21ec01084f90a42 0x5e457f83570096 0x1f1c3da809b104e) (w 0x1fb43fa892511aa 0x293c34488510fde 0x21dc439867b0b7e 0x5400886d1000a)) (q (w 0x8605d80c50cd2 0x1a600a804b0021 0x2b0c6cb84df0329 0xf4c1ab8b9b072a) (w 0xe1469e81a50032 0x310461a824d149e 0x143c01d83d30e0e 0x4400a806908b2)))) (q (q (q (w 0x12f40e8836e8033 0x1c1c6208459099a 0x137c004403b8a1e 0xe1469e8195034a) (w 0xec28785bf149e 0x8201dc707186a 0x70c2c940198032 0x10040d680b10ba2)) (q (w 0x6405d4021849a 0x5404c88268033 0x23544d9837e80d3 0x2da04dc4a7124a) (w 0x5841bc83bf013e 0x1ec45bf84f909ea 0x1d040a281290136 0x30426d82fd0e7a))) (q (q (w 0x21444208a430546 0x293c01080b10b72 0x21ec09784a7035a 0x314034804b10e6) (w 0x540088337000a 0xea025c0190cd2 0x4402584590132 0xee00c859b002a)) (q (w 0x13e41bc809f077d 0x136c50684ed0f62 0x2a4c52183530136 0x14ec41382a30182) (w 0x210404c80b10b72 0x4bc1ed84a70042 0xbfc438887310f6 0x4419b8005018a))))) (q (q (q (q (w 0x18f400c8669002a 0x12444d40158076 0x5403e868f0b3a 0x21bc00880190076) (w 0x21d4133887a8023 0x158c283401590da 0xffc2ab80bd0bf2 0x8622e8d668033)) (q (w 0x2aa01dc4cb0021 0x1260c28083047a 0xb3c4c3847d0415 0x102c12685f904f2) (w 0x250c07480088097 0x16e230805b1a7a 0x29440bb83471081 0x1f8425b40698da2))) (q (q (w 0x266142803a80fb 0xec142806510f5 0xec142849a80cb 0x3041dc830c8137) (w 0xa40a084e30fde 0x21dc0e9867b0b02 0x36dc334800500d2 0x53c151850a80d3)) (q (w 0x10f432186470332 0x1a405788750e3a 0x209c16a805b10da 0x129c01d80050512) (w 0x2d4440d405b8132 0x2cbc4c3817b0be2 0xdbc37286e10da2 0x14f41db85190a3e)))) (q (q (q (w 0x1a627280050a72 0xa14323812d07ed 0x1ecc492898d0d12 0x129c02d80690f62) (w 0x21cc334803b000a 0x21c404d80c500ca 0x16e01d80750002 0x19601d85a510ed)) (q (w 0x16ac03280990bed 0x28ba01dc03b00b6 0xa9458f405b8546 0xee01d886e80cb) (w 0xe7a034c4570169 0x1c406384230d5e 0x7ba04cc45307ca 0x1e5c086409b835e))) (q (q (w 0x1c040a0409f8076 0xa2401d809f0b7e 0xec3cb8826813f 0x18ac01d409f813e) (w 0x27c28f851906de 0x2f9427540a590f6 0x115c26580e7059a 0x14641b7803b021a)) (q (w 0x2de19b809f0a3e 0x132c42081630369 0x29419b809f09ca 0x1b4459780b70896) (w 0x27c2878873013e 0x115c0768c56814b 0x1b8c24d40b787ca 0x2740258559074e)))))))) (q (q (q (q (q (q (q (w 0x147c28c836f07ca 0x12e01d80a5013e 0x2dc413409d850a 0x147c28c836f013a) (w 0x12c144803b013e 0x43404c886c8097 0x26ea04ec04b0076 0x272052c35700e2)) (q (w 0x5dc428409d850a 0x11e426940b79082 0x2f622986eb05de 0x27405e804b10d9) (w 0x147c28c836f0076 0x2654213404b813e 0x63204ec32b0392 0x10c02c83410616))) (q (q (w 0x2f6025887c813f 0x141c067cc8b00b1 0x22069c40b0bf2 0xdbc08c809d01c6) (w 0x214443d813102a2 0x2b7c253849709ca 0x103c43a409d89ee 0x22410b81990352)) (q (w 0x8a44f48219047e 0x214443d809d0bda 0x1433c86890fde 0x129c56f84e50cd6) (w 0xd9c006809f09ee 0x1ed41738b0b142a 0x13cc27286890fea 0x19e4335800509c6)))) (q (q (q (w 0x7ec06b81348113 0x90c02487d502b6 0x205c428881b00d6 0xef41db8049827a) (w 0x2f441384f70112 0xf9c0dd4089916e 0x104c0518507013b 0x1ac08c80d70012)) (q (w 0x20c06fc243031e 0x63c12180ab0102 0x14fc1db881b00d6 0x19e434487f50f6a) (w 0xef4413866b000a 0x1fd43da80890a7e 0x1405e86790d12 0xa1c43788b70cd6))) (q (q (w 0x12a4420408190da 0x1fd43da85410107 0x5b2044c0050abe 0x2a41ec85c1012a) (w 0x27e403582430312 0x2494420881b10a2 0x209c27b84e50fde 0xef429881bf0052)) (q (w 0x24945bc8089076e 0x1fd43da82e70fde 0x2f427980050abe 0x2102044c8b70102) (w 0x1fd43da80891492 0x20400280bd0abe 0x206436886f050e 0x131413d8255006d))))) (q (q (q (q (w 0x30c0148008806f 0x19ac06080d701c6 0x2a0402f80de8053 0x21440bd80371036) (w 0x2a6a02fc1730096 0xb1c16982111192 0x22643d80370eba 0xfc41638daf0679)) (q (w 0x17c0448037001a 0x249433c8173000a 0x28543f688f10fde 0x22dc05e855f0fea) (w 0x2042998537092e 0x462006c4a5094e 0x139429a8037813e 0x55c024408982e6))) (q (q (w 0x14e41db83bd00be 0x1fbc49280290112 0x1ed400285e5142a 0x3405e855f0fea) (w 0x21b441388b70102 0x6a40f7400d850e 0x36006886e8053 0x16144ff801910ed)) (q (w 0x109c1858341005a 0xfdc1fa80c307b2 0x249401b80c10c7e 0x28543f687c70fde) (w 0x19ac00286890fea 0x11fc397824a805b 0x5cc2978685005a 0x19e434487ef124a)))) (q (q (q (w 0x13cc272866b000a 0x20405e85330a6a 0xb643688b7001a 0xfdc07d85711191) (w 0x46405580c1003a 0x249440d824300d6 0xedc3f688f10fde 0x5cc0418539077a)) (q (w 0x19e434487f50f6a 0x2f4016866b000a 0x209c45b8081001a 0x340408a4310da) (w 0x640b1400d90de 0xa1c413800d02ba 0x661f18a9c801b 0x130200ec3c10d19))) (q (q (w 0x1c113402d88c6 0x349c435400780ee 0x1266938aa6806f 0xafa02ac0550011) (w 0x10241b7405f9502 0x206386849d041e 0x20e43783c9104d 0x22643984a710f5)) (q (w 0x552041cbe90106 0x2244374095958a 0x20c22a8095013f 0x2565f4809e8107) (w 0xd942d781c304fd 0x20c43c40a990a2 0xee448b87348107 0x20c54388788157)))))) (q (q (q (q (q (w 0x7b410281ba8107 0x12b409c887a817b 0x20c43c88731082 0x30c5bd80948187) (w 0x20c43c8463092e 0x20e04188790c76 0x1ad41ee82df118d 0x249446a83f707ea)) (q (w 0x30e1d4836e812b 0x37e22c88f50ca9 0x83c30c8b850745 0xe52075c4590e1a) (w 0x36c02c40f78562 0xa6200802881fb 0x43e12389630c91 0x197465281af0add))) (q (q (w 0x29cc6288d3d0012 0x18ca092c45d0a1a 0x16bc30b85f1047e 0xd5c03885070386) (w 0x35c02c412b86b2 0x1792096c121023a 0xd82098c735122a 0x4d623083c5063a)) (q (w 0x4e627b81790591 0x1ec417182a90129 0x19dc27c897f13ba 0x5264f383f4812b) (w 0x6a016c18f0059 0x6a40f785730626 0x6e0fa823f0bd6 0xaa42ff83bb0bc5)))) (q (q (q (w 0x4e404a88d9054a 0x2a40bc8b7309ee 0x1a5c06681310036 0x21ec378886f0ce2) (w 0x11340aa8a7113de 0x19fc436855b1a4e 0x21cc03b887710fa 0x21ea04ac407104e)) (q (w 0x16c420413182aa 0x26ac35c82430bba 0x201440d80a9048a 0x6645a286250f86) (w 0x1dbc3d8878d1312 0x27fc00a8c31051a 0x167c4f7886f019a 0x21d422686970dea))) (q (q (w 0x11cc436882710fa 0x349c09886ad0ce2 0x560418879012a 0x541818aa710e5) (w 0x5643c8d27081a 0x7bc1db80430291 0x206c2ee82430c72 0x1dcc3e18b45048a)) (q (w 0x30c4146878d0332 0x29c443a89ff0b3e 0x209c43b886f019a 0x283c03b82bd10da) (w 0x271202dc7031a4e 0x349c00a805b0606 0x2b1443c8083081a 0xa0c00c8878802b))))) (q (q (q (q (w 0x2d200ac827002a 0x2d9c104812102d2 0x2ffa00cc07708c6 0x59c146881b0182) (w 0x21bc65d8875033a 0x21dc43684630032 0x35c200cc03700ee 0x314400185891a5a)) (q (w 0x1dc1f282e10f2e 0x2fdc420405b88c6 0x10fc40d87550182 0x59c34b86f5051a) (w 0x21ec0ce805b10de 0x13dc65d8be910ea 0x21f401b801910a2 0x118c03b886d10ee))) (q (q (w 0x66c01b40198a5e 0xde08280198032 0xa34068802d1081 0x21d40b3819d1036) (w 0x1dc436887710de 0x6426e8577006e 0x6426e819b08c6 0x21e400a856908c6)) (q (w 0x10dc1e840158106 0xb602c81188033 0xde18885a71399 0x39c0c1858d0059) (w 0x13c1de8036805b 0x13e1698092806f 0x48202dc0e7023d 0x62c022808381fa)))) (q (q (q (w 0x39c52a404588d2 0x12ac1dd89ca8127 0x2a600a8870812b 0x21e2055c4f30155) (w 0x107c43c40b58262 0x13c04385ae81a3 0x152027c24303de 0x206c58a804f00c2)) (q (w 0x13f2027c8410b1a 0x21d4163846b08ea 0x167c478816b0eba 0xef45e289cd0f5e) (w 0x13bc21b804d0302 0x1dc43b83110d06 0x18cc15489d4809b 0x61c08885fb056e))) (q (q (w 0x23543d7881117fa 0x23443cd83b70776 0x5e453582350f2a 0x13c121885101fe) (w 0x54188804d1036 0x21dc34186711a4e 0x1a5c0e6887900ee 0x2a421b887d09de)) (q (w 0x172c436404d90e6 0x1bc4381886f009a 0x13605a887901a2 0x134387868b10dd) (w 0x21f2026c8791a4e 0x21cc085804f8b9e 0x13405487431a4e 0xc462c405590f2))))))) (q (q (q (q (q (q (w 0x167c3c3878d0622 0x27fc54d886d0aa6 0x15400e8a6510ea 0xf6c43c807710ee) (w 0x2a40268431019a 0x23c408787e28063 0x13bc1b587870afa 0x1a5c34083f70e36)) (q (w 0x21f4044887310ee 0xc437887030e1e 0x1d0c1ed80cd0862 0x540268677008e) (w 0xc6054887900ee 0xc2026c43710e5 0x15641380318506 0x21e4693886f11fa))) (q (q (w 0x21e049884080c3 0xb1c0b9896d00f9 0x21ec04389d90382 0x1a0c02a846f17d2) (w 0x21e443e84ef08e6 0x206a03ec01510e2 0x4740b9818f006e 0x1bc433a884101ce)) (q (w 0x11bc5f48c9b10f6 0x13bc03e885100aa 0x21e4437847310fa 0xde030801510e2) (w 0x1c0c4378c9b00a9 0x209a01bc879006e 0x21e4030c86d193a 0xde4378031006e)))) (q (q (q (w 0x21e443984670091 0x1f664d88268093 0xdc43980750091 0xc431d882a8093) (w 0xdc439804910f2 0x1f1c3b98078806f 0x1e1c3c684e709da 0xc442cf8a170aba)) (q (w 0x129c1ed847310ea 0x61c2f140498e86 0x204403287270d6a 0x1e543cd88d50e92) (w 0x21f452986f50d2e 0x19dc43c88751826 0x21c43a184a707b6 0x122032c037002a))) (q (q (w 0x1942ad855d09de 0x129c43c84730622 0xdc00a88710e86 0x76387801c8093) (w 0x21cc032c70f083d 0x21cc03a88790092 0x11dc24340498092 0xc5c01a884102e6)) (q (w 0x544388873006e 0x21e4024886d00aa 0xd4059887c806b 0x15443c804910da) (w 0xd643c80550c76 0x10cc215806110dd 0xd418c8873006f 0xc402a801510e2))))) (q (q (q (q (w 0xdc43c404990f2 0xd400a803110e2 0x21ca00ac0490336 0x70c13c40318896) (w 0x228c006889c806b 0x102c00c4037802a 0x6643b88730bf2 0x12643e804b10e1)) (q (w 0x15622884c70101 0x12ac19e837d04bd 0x43400a40618776 0x20601d889680f3) (w 0x21da043c21b10e9 0x2e6c21640918122 0x24e1ab80170912 0x21dc054c0d300f1))) (q (q (w 0x3360968078816b 0x11603c804510a1 0x20e03c80830239 0x11a405287ad0125) (w 0x29617f887a8127 0x1ff43c380cb0d71 0x11841ac80c28197 0x1ac210881a8187)) (q (w 0x1ae03c80150086 0x13c466c858b1035 0x1e4073802d10a2 0xb600a8439000a) (w 0x22e460c864b0ba9 0x12b403087f10d72 0x1ac016884114ba 0x10e405488770622)))) (q (q (q (w 0x1f1c46887ef11aa 0x1fd43da8a150fda 0x54002866b0be6 0x1860678078805b) (w 0x30423e80d504d1 0x1e413f811f059e 0x9f412380150cd6 0x1ca439f81bd00c2)) (q (w 0x17cc3f687c70fee 0x18600a80050cd6 0x44c19f83e90fe5 0x10e03c804300b2) (w 0x36c20983e70a0d 0x21d4021811f09aa 0x20c4c58a5d00c2 0x2854016887308d2))) (q (q (w 0xc4421c85f30fea 0x21dc0b1887d10da 0x18f403c866b000a 0x2c43d80150152) (w 0x31c2d6402d802a 0x2102021c91f1246 0x10d42788bbd00b6 0x5cc00a800b10f6)) (q (w 0x16e03c846d0242 0x214402d809310e5 0x2a443e812f0086 0x1c401f80150016) (w 0xb64388079005a 0x10e00a8c0910d9 0x128c14780f90065 0x140401589a90fda)))))) (q (q (q (q (q (w 0x2cc418884390be6 0x19ac002886d008a 0x20c0c88a5d002a 0x21cc0b1807908d2) (w 0x5405480b50086 0x2f4227402b805a 0xbdc08f80db0826 0x1c401f846d06ae)) (q (w 0x21ec03c802b0152 0xae43880150016 0xb61ed81cb0195 0x2a4015801110f9) (w 0x2240164011802a 0x19ac002886f0176 0x10d429786970d5a 0x2a443b84ef002a))) (q (q (w 0x21ca008c0110056 0x543428011065e 0x21c401580a50056 0x124c1c481f28023) (w 0xf4c1ab813506c6 0x21ba015c45d00e2 0x1427b884109b2 0x54054804b1162)) (q (w 0x1c409081730132 0xb6008807908c2 0xce06183cb0255 0x5402580a91076) (w 0x2e1201fc01100f2 0xa2c26c8369190e 0x4d40198853032e 0x2a402588b1000a)))) (q (q (q (w 0x4840b98099002a 0x4403c846100e2 0xb6016803f0a5e 0x38c004839f0915) (w 0x1184038811f01ae 0x21cc6d3802a807f 0x2a443d88730922 0xb423080150096)) (q (w 0xae0088079007e 0x49c03d81f9010d 0x23c40a281470252 0x206c1b887410f8e) (w 0x64c06f88070ffa 0x210443984b3063e 0xac34b8a5d10de 0x54054804b000a))) (q (q (w 0x30409081730132 0x2d42308071023e 0x4403c803f005a 0x1c401f802d1132) (w 0xae008807908c2 0x65c11b85670145 0x100c07382db060a 0x47c28382530b12)) (q (w 0x72439d81691a5a 0x305c26a8c51022e 0x20c17080690f2e 0x14bc006845707ca) (w 0x1e400a804b0152 0x2a0404e400d8022 0x72426281e50a0e 0x1e44c580cc805b))))) (q (q (q (q (w 0xb2021c02b001a 0x4400a804b0006 0x9ec0e182da8007 0x9541f68c8b00ce) (w 0x1161f3809a805b 0x1e402dc45d10e5 0x44021802b001a 0x17c313835a8087)) (q (w 0x1314001870b0a0e 0x4400a804b0392 0x846728bf280bf 0xf9c09280a08043) (w 0xfd4258829880c3 0x8c03089ff10ea 0x1114010825901f6 0x21ec02f82e110de))) (q (q (w 0x2a402588b10cd6 0x21b44208491016a 0x4408f80c1002a 0x863f7892500f2) (w 0x724001850304f9 0x160402080208007 0xc170886f088a 0x2d4054800500f2)) (q (w 0x5443688410022 0x2a40b280588007 0xa010c01100f2 0x10c439802102ae) (w 0x21cc22e802b001a 0xac006801100f2 0xac00688728007 0x8c01088988047)))) (q (q (q (w 0xc015800d00f2 0x1e4015800d00b6 0x64406640038022 0x103400180488043) (w 0x220a001c011002a 0x2d42d188810042 0x1e400a803f001a 0x860018011081a)) (q (w 0x8e02280290119 0x4d412183d511c2 0x55c0cb812f0a4e 0x48401080a9002a) (w 0x1e400680710a0e 0xa6001859b0022 0x90c1ea83690045 0xcc470819707e6))) (q (q (w 0x5402580a9026a 0x1c428381210042 0xc2cd801100f2 0x86439800d0052) (w 0x2431785431a79 0x70c4ce80250712 0x141c08f897306c6 0x37c02e83d30242)) (q (w 0x166c02580a900e2 0x58c00a801100f2 0xc05480150042 0xdc00680728043) (w 0x5422e845708c2 0x4420680a900f2 0x5414280210006 0x22006c26d0007))))))))) (q (q (q (q (q (q (q (w 0x16fc2dc810301c2 0x209a008c003049a 0xa240084015801a 0x1c1934015802a) (w 0x5600a8878800f 0x8600a8c1b10f5 0x8e001810710f9 0x1452012c0030b6d)) (q (w 0x7240f381eb040e 0x276c47882ca8053 0x50c32087af01fe 0x2ac1f080951496) (w 0x1a5c37a84ef1216 0xae256817d0622 0xc1268455000d 0x546018826800f))) (q (q (w 0x40c00388708067 0xc00a8011049a 0xac1a58840806f 0x21f42d380510d06) (w 0x5c609886d10ee 0x5400880770042 0xc0198037086e 0x46008807510e6)) (q (w 0x2200ac74310e1 0x9ca00bc05700c6 0xc0d840218006 0xde001849a8067) (w 0x9da01fc00303b1 0xc07940418006 0x11600180d88087 0x3a202bc00301c1)))) (q (q (q (w 0xc07a40598006 0x176001824c80b7 0x142a02fc0030365 0xc29140618006) (w 0x19e001855480c7 0x164a034c0030b0d 0xc2da406b8006 0x1e60018a4e80e7)) (q (w 0x178203dc0030b89 0xc30d40838006 0x236001864c810f 0xb0a049c0030d35) (w 0xc35440958006 0x26e00184188133 0x48a04ec0030d75 0xc1da40a18006))) (q (q (w 0x29600186cc8147 0x1b52054c0030da5 0xc37e40ab8006 0x2f600183f8816b) (w 0x17d2061c0030e25 0xc38e40c78006 0x336001871e8197 0x2f02067c0031b6d)) (q (w 0xc6d140d18006 0x356001854481a7 0x1df206bc00314a1 0xc39840d98006) (w 0x23e001808e81b7 0x1cca06fc003020d 0xc0a040e18006 0x39e001816e81c7))))) (q (q (q (q (w 0x15e2057c003015d 0xc29440e98006 0x3d6001860081e7 0x372078c00301e1) (w 0xc13840dd8006 0x39600180e481f3 0x3ba076c00301d9 0xc0d640ef8006)) (q (w 0x3f600181aa81f7 0x69207fc0030501 0xc12841038006 0x2c600180b0820b) (w 0xff2083c0030b71 0xc295410b8006 0x43e0018348821b 0x16fa045c0030115))) (q (q (w 0xc1d041118006 0xe00185ba8227 0x324405080b50011 0x45e07780088143) (w 0x2eaa08cc45b05e9 0x1fb449287c70ca2 0x4a43bc411d8fde 0x1a7427d84a107ba)) (q (w 0x20604088928247 0x1742024c04910f1 0x49604381c307ce 0x6c0fd8295006d) (w 0x31c08280088037 0x173400d410581f6 0xe4432c401b9826 0x4a62218872824f)))) (q (q (q (w 0x17405580dd0011 0x4443740ab820e 0x174092887a8257 0x9ea092c0b101f6) (w 0x1c444ee83b70426 0x124002803b0d2e 0xa8c02e801110f2 0xf9c206866f0d5a)) (q (w 0x4a409288410966 0x2ac4398a430256 0x44408280b1104e 0xa8405780110036) (w 0x44405583e70d5a 0x58a00dc1250162 0x142248339024e 0xf9c00d811910f2))) (q (q (w 0x41405588271082 0xa8c07d80af0222 0x6e092812b0162 0xec08cc32d10f9) (w 0x4441388791486 0x41409581070182 0x6c43880290156 0x3ec05883e710e6)) (q (w 0x290c6098118824b 0x21c44398125104e 0xf9c01481050156 0x41c06080b101f6) (w 0xcba014c01b0256 0xa400d8011003a 0x7607280e28037 0x237a014c42917e1)))))) (q (q (q (q (q (w 0x2341b281d3014a 0x440318037019e 0x6a055c01b015e 0xa8c01f40b180ea) (w 0xcb425389db0182 0x1d0c34b805d09de 0x34c05b84d881f7 0x1427b815901ca)) (q (w 0x21cc07185a50cfe 0x2bc43b887910a2 0x2c4413812b0036 0x21e42d280ba8163) (w 0x2bc008840d10ee 0x12602480d38036 0x21c062848510f5 0x18442083970546))) (q (q (w 0x17c0528ac30182 0x31c2d7810f00c6 0x209c04685a5000a 0x124058887710f2) (w 0x17409580d310e2 0x6a024c01b015e 0x12602488790512 0x80410f85050bc5)) (q (w 0x27ac47887710d3e 0x1ecc5b9874f11b2 0x18940bc84f70f5e 0x209c378866f0d2e) (w 0x21ec04f88730052 0x2f42038cbb14e2 0x169c008886f0ab6 0x6c02485cd10da)))) (q (q (q (w 0x21c405788770cfe 0x214465d80aa8037 0x6e43880490036 0x6c014cc1310f9) (w 0x7405b401b8092 0x10a41ba80fb104e 0x1bc4387869110e6 0x1a0c0248a710b8e)) (q (w 0x1d0c33780af10ee 0x2144008886f0036 0xc44060871a803b 0x12454f886d00c6) (w 0x1d0c33780af10ee 0x11c04f8873003a 0x2ac008886f0036 0x740248a710e1e))) (q (q (w 0x22008c0490052 0x28200dc05700b6 0x3f4010401d88c2 0x15c071402180b6) (w 0x17408880210012 0x21e4012878b0053 0x2af2023c6d110de 0x11402c83f5073e)) (q (w 0x206c08d806d0182 0x14f429c817f076e 0x22024c4610952 0x1c408f804500b2) (w 0x7ea02bc11108c2 0x2a4020829b0206 0x1160868009008a 0x118424f8133019d))))) (q (q (q (q (w 0xfac09d405f811a 0xf40fb8a81022a 0x240dc8425084e 0x21c02c80f300c2) (w 0x234067810f01c6 0xd9202cc011006e 0x24c13d80090066 0x22019c11100ba)) (q (w 0x21ea031c0db00d2 0x21b404380698196 0x21d40888057008a 0x44413808d006e) (w 0x2b7c00e886c80db 0x4f406881590196 0x4441388750cf2 0x12450b886c803b))) (q (q (w 0x4fc42888751192 0x21b2024c0110952 0x139402f805900d2 0x1ed400e88410092) (w 0x1fb43fa892511e2 0x1b42d582eb0fde 0x1b444138037058e 0x4443a8679000a)) (q (w 0xc0410f80e6803b 0x13dc5b9874f11b2 0x214404f887b02f2 0xfbc09e803300c6) (w 0x4ba024c11110e6 0x2c3426c82c703aa 0x19a433c800500ba 0xa9c08e40598022)))) (q (q (q (w 0x21ec3f7872d0672 0x7f4045868909c6 0x17e41b28877025e 0x2144067827b037a) (w 0x12a402c84f709d2 0xa240248a431082 0x19a443a8873003a 0x11c0028679018a)) (q (w 0x21c443c801100ba 0x16c07e8040803b 0x352023c0e10012 0x37408b40498182) (w 0x1b4408880d500b3 0xebc0428b1a80b7 0x18e02180d480bf 0x6644028a2300c1))) (q (q (w 0x32457b828d1312 0x21bc413886d1082 0x1a5c16c887510ee 0xbc378845f10f6) (w 0x27bc435868d0d22 0x16c00e8d2700ee 0x72400d402f8022 0xbc438405b84fa)) (q (w 0xbe00e815510e6 0x1a64368c210039 0x115402e8113064d 0x4400e84550132) (w 0x299a034c069066e 0x352036c01d08be 0x21b2038c6d101ca 0x9040a5406d80da))))))) (q (q (q (q (q (q (w 0xd940e98039007a 0xdc06780d5011a 0x18941db881b10a2 0x1dbc3d88b19168a) (w 0x22443d831b01f2 0x21bc2d082e3017a 0xaf443a8877104e 0xbc03b86d100e2)) (q (w 0x1b419b8069003a 0x14c4df40398022 0x135c1c9881b10a2 0x10fc07c876f0f62) (w 0x21d4437884105c6 0x166c378870910f6 0x118c4358bbf0642 0x74a01ec011066e))) (q (q (w 0x33c06a808d11be 0x1b401c803d0da2 0x1a400e802f00ee 0x87200ec87110e6) (w 0x21a017c87b0e86 0x20d4449810b011a 0x7443d8743005e 0x174046809c8073)) (q (w 0x21b449580fe807b 0x167460480010176 0x60088875081a 0x17400080bf10ed) (w 0x7401c8879104e 0xe6005887a8003 0x70c0e48087008d 0x22cc0e7805d04fa)))) (q (q (q (w 0xbe00e840d005e 0x27403d82391439 0xd5c42085fb0086 0x167443683ad0736) (w 0x17435684ef1812 0x1472023c01110ea 0x10c04e807b0472 0x102c3d78a4b1082)) (q (w 0x13bc02388770032 0x174356801d009a 0x40c2d940198022 0x21442fc827906ca) (w 0x2ec1ba859b025e 0x103402e801910de 0x74000825b0d02 0x1b4401786ad0e22))) (q (q (w 0x4c4000c8790022 0x9ec007857e8033 0x20c4419805d0d22 0x4437a807709de) (w 0x402007cd2711fa 0xddc04b841105d2 0x1ff43b687af138e 0x17f460a816b101e)) (q (w 0xc4413d8481058e 0x1742e5886d0b3e 0x13443a88770cda 0x1dc00e84ef001e) (w 0x400886f50d2e 0x11dc436400f8032 0x209c23986910aba 0x13bc43784a710ea))))) (q (q (q (q (w 0x124196402f8022 0x1bc02f40438da2 0x60440d824307aa 0x11ec42881731486) (w 0x21bc34883750086 0x1034693802f0212 0x1bd403b801d0d02 0x400c800f0022)) (q (w 0x7401c88788003 0x3e00e874310de 0x176c2ee81e90fa5 0x95c0138d510186) (w 0x27415181b91562 0x17408580f500f6 0x210446a80e9092e 0xe6c3f782c7043e))) (q (q (w 0xbac0768aad01e2 0x21e441388bd0b56 0x13bc340840d10ea 0x1c4400e825b0002) (w 0x44368800f0d5a 0x2ea007c001152a 0x4443a88790b56 0x400e840d001e)) (q (w 0x3c05e887a801f 0x9636880248033 0x14401580631081 0x209c0268ba910da) (w 0x21d443b85a1004a 0x7434086d10032 0x4400780770002 0x6e400f80a68033)))) (q (q (q (w 0x1cc01f807b00d6 0xd9200fc01100ba 0x37400b8037055e 0x60440d83d5003e) (w 0x214402181731486 0x21b42e9802f06ea 0x21dc43d855d0dea 0x21d405e886f013e)) (q (w 0x400780770032 0x4400e84ef0d02 0x3e06087388003 0x352000c00110e5) (w 0x310200bc05d00b6 0x11641e9835701ee 0x6600880550e1a 0x11f42868653011d))) (q (q (w 0x21d200cc0eb0032 0x1f8425c401d8022 0x11740c580b50242 0x15c0018612803f) (w 0x17e468840258022 0x241f68c8b019a 0x174088808b0146 0x1c3400c40278022)) (q (w 0xa6014886e8033 0x661ab801910f5 0x44402c802d0011 0x104046806a8057) (w 0x1b4401580fd01de 0x112015c00100ea 0x44401b808d15b6 0x403a86d1104e)))))) (q (q (q (q (q (w 0x12c414c8876805b 0x27fc57b8087038e 0x21ec00c886d004e 0x1fbc49280010e56) (w 0x1401484490d12 0x4433c801d0cce 0xab410d80908033 0x12cc19c8b2d1642)) (q (w 0x48c3e388f10032 0x1a243f787ed11aa 0x214442080290892 0x19e4002800100ea) (w 0xb443c801d0cce 0x2cb405c40278056 0x1fbc08e839d124a 0x643448aad10ee))) (q (q (w 0x3240de85f9058e 0x9f401b88410892 0x209c02e80330052 0x14bc00286790cce) (w 0x1d400f8157003a 0x21c401388790002 0x66000807500ca 0x209c00080750049)) (q (w 0x400e859d0122 0x454388790032 0x1b4400b401990e2 0x1034197800100ea) (w 0x1d403280010032 0x42c41340018002 0x2541fd401790de 0xb5401a40098012)))) (q (q (q (w 0x6c004401980ba 0x174010809d0a4a 0x443e40098032 0xc2ac80088033) (w 0x400880190102 0x2601d88788007 0x13c00c800307de 0x2cc43f40038002)) (q (w 0x3400080811056 0xa006c8270032 0x2ea445a401b8512 0x4446800d0036) (w 0xc144800c803b 0x340568878801b 0x2e9a006c86d003a 0x3404088971552))) (q (q (w 0x37c06c400d8002 0x19c16a827a803b 0x5e02e813d002e 0x13c400b848f1081) (w 0x21ec3fa87b501ae 0x21cc438800b0026 0x64002804b0062 0x44000800d10ea)) (q (w 0x21e4381807c800b 0x1a002c019000a 0x1e43c80030226 0xc44041800f082d) (w 0x214443b8037016e 0x1dc21d805100ba 0x21cc02e83550006 0x21c443c803d00f2))))) (q (q (q (w 0x1400d801d000e 0x1d4437800d0032 0x1e1f780058006 0x1e00380090031) (w 0xa8c033807f0489 0xeec03087410f86 0x1e443c683b9077a 0xa3461881490332)) (q (w 0x1440fa807b0182 0x26c43689ff0df6 0x21dc2d087030a36 0x8c044887500ee) (w 0x4dc41381790252 0x64003892310a2 0xc002887300ba 0x6438280010022))) (q (q (w 0x174c5d34009800e 0x2240eb886d10fa 0x21dc43a80150d5a 0x24438800700ee) (w 0x40088003000a 0x300ea 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h75 h81 h91 h96 h120 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3875,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1085 21),Z2161,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2276,(R u57 Z3011 57)⟩,⟨Z521,Z1758,Z2401,Z3293⟩,⟨Z795,(R u101 Z1932 101),Z2615,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R (R Z2219 u75 75) u123 123),(R u120 Z2894 120)⟩,⟨⟨Z399,Z4131,Z399,Z399⟩,Z1496,Z2336,(R u121 Z3132 121)⟩,⟨(R (R Z616 u75 75) u92 92),Z1798,Z2426,Z3327⟩,⟨Z901,Z1983,Z2651,Z3735⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z3946 u32 32) u96 96),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u120 Z1224 120),Z2235,(R u57 Z2917 57)⟩,⟨Z459,(R Z1549 u96 96),Z2362,Z3199⟩,⟨Z683,Z1843,Z2461,Z3458⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2035 u56 56),Z2681,Z3776⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R u28 Z1299 28),Z2258,(R u121 Z2944 121)⟩,⟨Z495,Z1724,Z2380,Z3247⟩,⟨Z737,Z1869,Z2562,Z3611⟩,⟨Z1027,(R u57 Z2076 57),Z2771,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1106 85),(R Z2168 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z293,Z4111,Z293,Z293⟩,(R u28 Z1414 28),Z2299,Z3073⟩,⟨Z565,(R Z1763 u97 97),Z2411,(R u120 Z3301 120)⟩,⟨Z808,(R u101 Z1937 101),Z2627,Z3708⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u85 Z1167 85),Z2223,(R u120 Z2899 120)⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,Z1518,Z2342,(R u121 Z3144 121)⟩,⟨Z622,Z1808,Z2430,Z3339⟩,⟨Z922,(R u101 Z1988 101),Z2661,Z3752⟩⟩,⟨⟨⟨Z150,Z3953,Z150,Z150⟩,(R u57 Z1254 57),Z2239,(R u57 Z2922 57)⟩,⟨Z472,Z1569,Z2368,(R Z3206 u122 122)⟩,⟨Z698,Z1849,Z2484,Z3501⟩,⟨(R u91 Z970 91),Z2048,(R u120 Z2685 120),Z3786⟩⟩,⟨⟨⟨Z183,Z4048,Z183,Z183⟩,Z1313,Z2262,(R u57 Z2949 57)⟩,⟨Z499,Z1729,Z2385,(R Z3259 u123 123)⟩,⟨Z760,(R u101 Z1889 101),Z2586,Z3642⟩,⟨Z1038,(R u121 Z2100 121),(R u120 Z2791 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1110 85),Z2192,Z2849⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u21 Z1452 21),(R u101 Z2313 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z587,Z1773,Z2415,(R Z3313 u96 96)⟩,⟨Z816,(R u37 Z1959 37),(R Z2641 u123 123),Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1171 85),Z2227,(R u120 Z2907 120)⟩,⟨⟨(R u1 Z414 1),Z4153,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1532,Z2347,Z3172⟩,⟨Z648,(R Z1814 u97 97),Z2437,Z3408⟩,⟨Z926,(R u101 Z1998 101),(R Z2670 u56 56),Z3759⟩⟩,⟨⟨⟨Z161,(R (R Z3966 u32 32) u96 96),Z161,Z161⟩,(R u121 Z1271 121),Z2250,(R u57 Z2926 57)⟩,⟨Z478,Z1595,Z2372,Z3211⟩,⟨Z719,Z1857,Z2488,Z3517⟩,⟨(R u91 Z982 91),(R u120 Z2053 120),Z2689,Z3793⟩⟩,⟨⟨⟨Z187,(R (R Z4069 u32 32) u96 96),Z187,Z187⟩,(R (R Z1337 u92 92) u122 122),Z2266,(R u57 Z2953 57)⟩,⟨Z503,Z1750,Z2389,Z3264⟩,⟨(R Z775 u75 75),Z1905,(R Z2592 u122 122),Z3654⟩,⟨(R u21 Z1050 21),Z2135,(R u120 Z2795 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3897,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2197,(R u120 Z2886 120)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1482 85),Z2330,(R u57 Z3111 57)⟩,⟨(R (R Z612 u75 75) u92 92),Z1785,Z2420,Z3321⟩,⟨Z883,(R u37 Z1970 37),(R Z2646 u123 123),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1215 120),Z2231,(R u120 Z2911 120)⟩,⟨(R u65 Z437 65),Z1544,Z2356,Z3181⟩,⟨(R Z665 u69 69),Z1819,Z2456,Z3432⟩,⟨(R Z932 u81 81),Z2016,Z2677,Z3769⟩⟩,⟨⟨⟨Z175,Z3974,Z175,Z175⟩,Z1288,Z2254,(R u121 Z2940 121)⟩,⟨Z488,Z1599,Z2376,Z3233⟩,⟨Z727,Z1865,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3569⟩,⟨Z1012,Z2064,Z2693,Z3820⟩⟩,⟨⟨⟨Z258,(R (R Z4076 u32 32) u96 96),Z258,Z258⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2270,(R u57 Z3000 57)⟩,⟨Z507,Z1754,Z2394,Z3276⟩,⟨Z784,(R u37 Z1909 37),Z2601,Z3663⟩,⟨(R u85 Z1066 85),Z2141,(R Z2804 u117 117),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),(R Z2164 u122 122),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z287,Z4105,Z287,Z287⟩,(R u28 Z1408 28),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨Z525,(R Z1760 u97 97),Z2404,(R u120 Z3295 120)⟩,⟨Z804,(R u101 Z1933 101),Z2616,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R (R Z2220 u75 75) u123 123),(R u120 Z2896 120)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,Z1500,Z2339,(R u121 Z3137 121)⟩,⟨(R Z617 u92 92),Z1799,Z2427,Z3328⟩,⟨(R Z904 u17 17),(R u101 Z1985 101),Z2655,Z3737⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u120 Z1227 120),Z2236,(R u57 Z2919 57)⟩,⟨Z463,(R Z1550 u96 96),Z2365,Z3200⟩,⟨Z693,Z1844,Z2471,Z3467⟩,⟨(R u91 Z967 91),Z2042,Z2682,Z3780⟩⟩,⟨⟨⟨Z180,(R (R Z4035 u32 32) u96 96),Z180,Z180⟩,(R u28 Z1300 28),Z2259,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z496,Z1726,Z2381,Z3253⟩,⟨Z747,Z1870,Z2565,Z3613⟩,⟨Z1031,(R u57 Z2080 57),(R (R Z2776 u53 53) u56 56),Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,(R u85 Z1107 85),(R Z2169 u122 122),(R u120 Z2840 120)⟩,⟨⟨(R Z294 u69 69),Z4112,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),(R u101 Z2304 101),(R (R Z3099 u122 122) u123 123)⟩,⟨Z566,Z1765,Z2412,Z3302⟩,⟨Z810,(R u101 Z1938 101),Z2630,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),Z2224,(R u120 Z2900 120)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1519,Z2343,(R Z3155 u117 117)⟩,⟨Z625,Z1809,Z2432,Z3341⟩,⟨Z923,(R u101 Z1995 101),Z2662,Z3755⟩⟩,⟨⟨⟨Z156,Z3958,Z156,Z156⟩,(R (R Z1256 u17 17) u27 27),Z2240,(R u57 Z2923 57)⟩,⟨Z474,(R (R Z1574 u27 27) u32 32),Z2369,(R Z3207 u122 122)⟩,⟨Z708,Z1851,Z2485,Z3505⟩,⟨(R u91 Z971 91),(R u120 Z2049 120),(R u120 Z2686 120),Z3787⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,Z1319,Z2263,(R u57 Z2950 57)⟩,⟨Z500,Z1732,Z2386,(R Z3260 u123 123)⟩,⟨(R Z771 u75 75),(R u101 Z1891 101),(R Z2588 u122 122),Z3645⟩,⟨(R Z1039 u92 92),(R u121 Z2102 121),(R u120 Z2792 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3891,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),Z2193,Z2850⟩,⟨⟨Z334,Z4121,Z334,Z334⟩,(R u21 Z1458 21),(R u101 Z2317 101),(R (R Z3103 u92 92) u123 123)⟩,⟨Z602,Z1774,Z2416,Z3317⟩,⟨Z821,(R u37 Z1960 37),(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,Z2228,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1533,Z2348,Z3173⟩,⟨Z650,(R Z1815 u97 97),Z2439,Z3412⟩,⟨Z927,(R u101 Z2000 101),(R u120 Z2674 120),Z3760⟩⟩,⟨⟨⟨Z172,Z3970,Z172,Z172⟩,(R u121 (R u91 Z1274 91) 121),Z2251,(R u57 Z2927 57)⟩,⟨Z479,(R u91 Z1596 91),Z2373,Z3219⟩,⟨Z720,Z1858,(R u57 Z2490 57),Z3524⟩,⟨(R Z985 u81 81),(R u120 Z2054 120),(R u120 Z2690 120),Z3810⟩⟩,⟨⟨⟨Z188,(R (R Z4070 u32 32) u96 96),Z188,Z188⟩,(R (R Z1338 u92 92) u122 122),Z2267,(R u57 Z2954 57)⟩,⟨Z504,Z1751,Z2390,Z3265⟩,⟨Z777,(R u37 Z1906 37),(R Z2593 u122 122),Z3656⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2138,Z2796,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3903 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),Z2198,(R u120 Z2887 120)⟩,⟨⟨(R Z352 u69 69),Z4125,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1487 85),Z2332,(R u57 Z3112 57)⟩,⟨(R Z613 u75 75),(R Z1788 u33 33),Z2421,Z3322⟩,⟨Z896,(R u37 Z1971 37),Z2647,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1218 120),Z2232,(R u57 Z2914 57)⟩,⟨(R u65 Z440 65),Z1545,Z2358,Z3182⟩,⟨(R Z669 u69 69),Z1824,Z2457,Z3433⟩,⟨(R Z934 u81 81),Z2022,(R u120 Z2678 120),Z3773⟩⟩,⟨⟨⟨Z176,(R (R Z4019 u32 32) u96 96),Z176,Z176⟩,(R u28 Z1290 28),Z2255,(R u121 Z2941 121)⟩,⟨Z489,(R Z1603 u96 96),Z2377,Z3234⟩,⟨Z730,Z1866,Z2541,Z3570⟩,⟨Z1016,(R u57 Z2067 57),Z2697,Z3823⟩⟩,⟨⟨⟨Z261,(R (R Z4077 u32 32) u96 96),Z261,Z261⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2271,(R u57 Z3001 57)⟩,⟨Z510,Z1755,Z2398,(R (R Z3288 u32 32) u56 56)⟩,⟨Z786,(R u37 Z1910 37),Z2604,Z3665⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2143,Z2806,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R Z2166 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z288,Z4106,Z288,Z288⟩,(R u28 Z1409 28),(R u37 Z2287 37),Z3052⟩,⟨Z530,(R Z1761 u97 97),Z2406,Z3296⟩,⟨Z805,(R u101 Z1934 101),Z2618,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R (R Z2221 u75 75) u123 123),(R u120 Z2897 120)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1507,Z2340,(R u121 Z3138 121)⟩,⟨Z619,Z1800,Z2428,Z3331⟩,⟨Z920,(R u101 Z1986 101),Z2656,Z3743⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R Z1229 u96 96),Z2237,(R u57 Z2920 57)⟩,⟨Z469,(R Z1552 u96 96),Z2366,Z3204⟩,⟨Z694,Z1845,Z2472,Z3491⟩,⟨Z968,(R u120 Z2043 120),Z2683,Z3782⟩⟩,⟨⟨⟨Z181,Z4039,Z181,Z181⟩,(R u28 Z1302 28),Z2260,(R u57 Z2947 57)⟩,⟨Z497,Z1727,Z2382,Z3257⟩,⟨Z749,(R u37 Z1879 37),Z2567,Z3620⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),(R (R Z2777 u53 53) u56 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2170,(R u120 Z2841 120)⟩,⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1447,(R u101 Z2310 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u28 Z568 28),Z1770,Z2413,(R u120 Z3304 120)⟩,⟨Z812,Z1957,Z2636,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1169 85),Z2225,(R u120 Z2901 120)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,Z1520,Z2345,Z3158⟩,⟨Z645,Z1811,Z2434,Z3372⟩,⟨Z924,(R u101 Z1996 101),Z2663,Z3756⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u121 (R u91 Z1265 91) 121),Z2241,(R u57 Z2924 57)⟩,⟨Z475,(R u91 Z1591 91),Z2370,(R Z3209 u122 122)⟩,⟨Z709,Z1853,Z2486,Z3506⟩,⟨Z972,Z2050,Z2687,Z3789⟩⟩,⟨⟨⟨Z185,(R (R Z4067 u32 32) u96 96),Z185,Z185⟩,Z1331,Z2264,(R u57 Z2951 57)⟩,⟨Z501,(R Z1735 u33 33),Z2387,(R Z3262 u123 123)⟩,⟨(R Z772 u75 75),(R u101 Z1895 101),(R Z2589 u122 122),Z3652⟩,⟨(R Z1040 u92 92),(R u121 Z2106 121),(R u120 Z2793 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),Z2194,Z2851⟩,⟨⟨Z335,Z4122,Z335,Z335⟩,(R u85 Z1475 85),Z2325,Z3105⟩,⟨Z604,Z1775,Z2417,Z3318⟩,⟨(R Z824 u96 96),(R u37 Z1961 37),(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2229,(R u120 Z2909 120)⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1536,Z2353,Z3179⟩,⟨Z656,(R Z1817 u97 97),Z2444,Z3424⟩,⟨Z929,Z2009,Z2675,Z3762⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,(R u121 (R u91 Z1277 91) 121),Z2252,(R u57 Z2929 57)⟩,⟨Z480,(R u91 Z1597 91),Z2374,Z3220⟩,⟨Z723,Z1859,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3525⟩,⟨Z989,(R u120 Z2056 120),(R u120 Z2691 120),Z3816⟩⟩,⟨⟨⟨Z190,(R (R Z4071 u32 32) u96 96),Z190,Z190⟩,(R Z1339 u122 122),Z2268,(R u57 Z2955 57)⟩,⟨Z505,Z1752,Z2391,Z3267⟩,⟨Z778,(R u37 Z1907 37),Z2594,Z3658⟩,⟨(R u85 Z1060 85),Z2139,Z2797,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),Z2201,(R u120 Z2888 120)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,(R u85 Z1488 85),Z2333,(R u57 Z3117 57)⟩,⟨(R (R Z614 u75 75) u92 92),Z1796,Z2424,Z3323⟩,⟨Z898,(R u37 Z1972 37),Z2649,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,Z2233,(R u57 Z2915 57)⟩,⟨(R u65 Z441 65),Z1546,Z2359,Z3183⟩,⟨Z671,Z1839,Z2458,Z3439⟩,⟨Z936,Z2029,(R u120 Z2679 120),Z3774⟩⟩,⟨⟨⟨Z177,Z4024,Z177,Z177⟩,Z1294,Z2256,(R u121 Z2942 121)⟩,⟨Z491,Z1712,Z2378,Z3235⟩,⟨Z731,Z1867,Z2547,Z3582⟩,⟨Z1018,(R u57 Z2070 57),Z2753,Z3824⟩⟩,⟨⟨⟨Z262,(R (R Z4078 u32 32) u96 96),Z262,Z262⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2272,(R u57 Z3002 57)⟩,⟨Z516,Z1756,Z2399,Z3291⟩,⟨Z790,(R u37 Z1911 37),Z2606,Z3666⟩,⟨Z1076,Z2150,Z2823,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R Z2167 u122 122),(R u120 Z2838 120)⟩,⟨⟨Z292,Z4107,Z292,Z292⟩,(R u28 Z1410 28),(R u37 Z2290 37),(R u28 Z3070 28)⟩,⟨(R Z533 u27 27),(R Z1762 u97 97),Z2409,(R u120 Z3298 120)⟩,⟨Z807,(R u101 Z1936 101),Z2619,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3925 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R (R Z2222 u75 75) u123 123),(R u120 Z2898 120)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1510,Z2341,(R u121 Z3143 121)⟩,⟨Z621,Z1801,Z2429,Z3333⟩,⟨Z921,(R u101 Z1987 101),Z2657,Z3746⟩⟩,⟨⟨⟨Z148,Z3952,Z148,Z148⟩,Z1235,Z2238,(R u57 Z2921 57)⟩,⟨Z470,Z1553,Z2367,(R Z3205 u122 122)⟩,⟨Z697,Z1848,Z2482,Z3500⟩,⟨Z969,(R u120 Z2045 120),(R u120 Z2684 120),Z3784⟩⟩,⟨⟨⟨Z182,Z4047,Z182,Z182⟩,Z1305,Z2261,(R u57 Z2948 57)⟩,⟨Z498,Z1728,Z2383,(R Z3258 u123 123)⟩,⟨Z758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2583,Z3639⟩,⟨(R Z1037 u92 92),(R u121 Z2096 121),(R u120 Z2790 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z2191,(R u120 Z2842 120)⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,(R u21 Z1449 21),(R u101 Z2311 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u28 Z577 28),Z1771,Z2414,(R u120 Z3307 120)⟩,⟨Z814,Z1958,Z2639,Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),Z2226,(R u120 Z2906 120)⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1521 u32 32),Z2346,Z3166⟩,⟨Z647,(R Z1813 u97 97),Z2435,Z3380⟩,⟨Z925,(R u101 Z1997 101),Z2667,Z3758⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,(R u121 Z1268 121),Z2242,(R u57 Z2925 57)⟩,⟨Z477,(R u91 Z1592 91),Z2371,(R Z3210 u122 122)⟩,⟨Z718,Z1855,Z2487,Z3508⟩,⟨(R u91 Z980 91),(R u120 Z2051 120),Z2688,Z3791⟩⟩,⟨⟨⟨Z186,(R (R Z4068 u32 32) u96 96),Z186,Z186⟩,(R (R Z1336 u92 92) u122 122),Z2265,(R u57 Z2952 57)⟩,⟨Z502,Z1749,Z2388,(R Z3263 u123 123)⟩,⟨(R Z773 u75 75),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2591 u122 122),Z3653⟩,⟨(R Z1041 u92 92),Z2117,(R u120 Z2794 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2195,(R Z2858 u117 117)⟩,⟨⟨Z346,Z4123,Z346,Z346⟩,(R u85 Z1478 85),Z2329,(R u57 Z3106 57)⟩,⟨Z609,Z1782,Z2418,Z3319⟩,⟨(R Z827 u96 96),(R u37 Z1969 37),(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2230,(R u120 Z2910 120)⟩,⟨Z429,Z1543,Z2354,Z3180⟩,⟨Z657,Z1818,Z2450,Z3427⟩,⟨(R Z930 u81 81),Z2011,Z2676,Z3763⟩⟩,⟨⟨⟨Z174,Z3973,Z174,Z174⟩,(R u121 Z1280 121),Z2253,(R u121 Z2939 121)⟩,⟨Z486,(R u91 Z1598 91),Z2375,Z3232⟩,⟨Z724,Z1862,(R u121 Z2516 121),Z3560⟩,⟨Z992,(R u120 Z2057 120),(R u120 Z2692 120),Z3817⟩⟩,⟨⟨⟨Z191,(R (R Z4072 u32 32) u96 96),Z191,Z191⟩,(R (R Z1340 u92 92) u122 122),Z2269,(R u57 Z2956 57)⟩,⟨Z506,Z1753,Z2392,Z3270⟩,⟨Z781,(R u37 Z1908 37),Z2600,Z3661⟩,⟨(R u85 Z1062 85),Z2140,Z2799,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R Z2217 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,(R u85 Z1493 85),Z2335,(R u57 Z3118 57)⟩,⟨(R (R Z615 u75 75) u92 92),Z1797,Z2425,Z3325⟩,⟨Z899,(R u37 Z1974 37),Z2650,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1221 120),Z2234,(R u57 Z2916 57)⟩,⟨(R Z455 u75 75),(R Z1547 u96 96),Z2361,Z3184⟩,⟨Z674,Z1842,Z2460,Z3454⟩,⟨Z955,(R Z2034 u56 56),(R u120 Z2680 120),Z3775⟩⟩,⟨⟨⟨Z178,Z4032,Z178,Z178⟩,Z1296,Z2257,(R u121 Z2943 121)⟩,⟨Z492,Z1723,Z2379,Z3236⟩,⟨Z736,Z1868,Z2553,Z3598⟩,⟨Z1022,(R u57 Z2074 57),Z2770,Z3825⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4103,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2275,(R u57 Z3010 57)⟩,⟨Z519,Z1757,Z2400,(R u120 Z3292 120)⟩,⟨Z792,(R u37 Z1915 37),Z2613,Z3668⟩,⟨(R u21 Z1083 21),Z2156,Z2824,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
