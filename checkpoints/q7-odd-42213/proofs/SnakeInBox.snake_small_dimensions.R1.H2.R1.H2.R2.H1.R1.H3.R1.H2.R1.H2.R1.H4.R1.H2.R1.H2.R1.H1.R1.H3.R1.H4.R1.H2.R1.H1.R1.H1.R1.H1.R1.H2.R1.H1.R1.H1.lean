import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2694926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (lf 18144022437905) (lf 864796144299327646) (lf 141302345490593)) (node (node (lf 92918464454789) (lf 10201366552) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137479) (lf 44535120453641) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 126455112319016) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 53331750395977) (lf 135805122822326)) (node (node (lf 1261025489527668744) (lf 123159530176596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 135802505322663) (lf 9224371956933029675162) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 88521357631641) (lf 141300197728417) (lf 9076870068535266394310)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 1679555) (lf 1080995317913600174)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605737) (lf 132505178595473) (lf 25636487230)) (node (node (lf 120407194837147) (lf 15033368672) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 139103053766869) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 55530236715013) (lf 57731273269289)) (node (node (lf 96217938911367) (lf 10604019742) (lf 96217938911367) (lf 96217938911367)) (lf 1044931881915941000) (lf 14832771277) (lf 132507057856689)) (node (node (lf 47830836371475) (lf 116561118134336) (lf 47830836371475) (lf 47830836371475)) (lf 97318390276241) (lf 14698602707) (lf 3293443)) (node (node (lf 88521223397525) (lf 16107110512) (lf 88521223397525) (lf 88521223397525)) (lf 106115557138589) (lf 53332690034775) (lf 3293511))) (node (node (node (lf 40134925950983) (lf 126453501706256) (lf 40134925950983) (lf 40134925950983)) (lf 55528357437477) (lf 98531217821735768159698950) (lf 131957033582760)) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 7449862223) (lf 1859795)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 1540282755446259734) (lf 3375385)) (node (lf 88521357615255) (lf 4362592311) (lf 123710025097375) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 53328528793617) (lf 1581121) (lf 9445746397716005126304)) (node (node (lf 110512261111941) (lf 10201530392) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 12101532530700077023240) (lf 62129856897103)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 53331750395921) (lf 2072701)) (node (node (lf 720660063086346376) (lf 131955623329876) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107986125593821334) (lf 53332555816989) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (lf 88521357598865) (lf 9445602264933595480224) (lf 9076870068535266164902)) (node (node (lf 918828892453732493) (lf 10469965852) (lf 918828892453732493) (lf 918828892453732493)) (lf 57727649128487) (lf 1794243) (lf 62129856716849)) (node (node (lf 7822230220957885309060) (lf 116560447045686) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416572945) (lf 132506252353741) (lf 141304224686305)) (node (node (lf 981886983952629915) (lf 1925220) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 139103322218709) (lf 3326271))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 117111478853765) (lf 66527500738633)) (node (node (lf 44532435656713) (lf 10604183582) (lf 44532435656713) (lf 44532435656713)) (lf 1433773) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 117112149942421) (lf 3449251)) (node (lf 103914654638229) (lf 139101174472861) (lf 6510338127) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 85772107743256) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 127008023060679) (lf 909419)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 16040730831) (lf 1024121)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 103366241173652) (lf 999917328870719638) (lf 3490073)) (node (lf 87421577519247) (lf 4228341791) (lf 1008928926708908190) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (lf 53328528777241) (lf 1441187619047702560) (lf 59930162274341)) (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 936859236700815496) (lf 7449927759)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 62128917192721) (lf 139104127525053)) (node (node (lf 87971199090824) (lf 14362116182) (lf 87971199090824) (lf 87971199090824)) (lf 4228358203) (lf 53332555767837) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 581699) (lf 66527500755045)) (node (node (lf 9961593105863934074886) (lf 98966650126366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331929608) (lf 5436448837) (lf 13577312605488242360368)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 141304157569248)) (node (node (lf 33537051025429) (lf 15435915366) (lf 33537051025429) (lf 33537051025429)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3440961))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 8265006124671490523280) (lf 1630279) (lf 66528037642281)) (node (node (lf 82209907429036952849055752) (lf 12215148598) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532067) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 100615582834835) (lf 12885884992) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 117112082825364) (lf 3383707)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 52232909938719) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 810742502000967812) (lf 118211393151111) (lf 1941613)) (node (node (lf 15944596496403) (lf 1335416) (lf 15944596496403) (lf 15944596496403)) (lf 15906218125) (lf 13893165199) (lf 1024101)) (node (node (lf 7895918115861830975622) (lf 13422592072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 9076798001593970114710) (lf 3490079)) (node (lf 8191075032088930599054) (lf 106115691405495) (lf 53332690051153) (lf 3391835)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 106115691421857) (lf 1612349146718330918)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 127005338427527) (lf 1044949476249731208) (lf 132507192058031)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 132505178595529) (lf 1139548160517701820)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 12685107355) (lf 105181121517887267174711324) (lf 3326257))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 123705863938201) (lf 1859779) (lf 62129454243913)) (node (node (lf 113809185431687) (lf 109961766567966) (lf 113809185431687) (lf 113809185431687)) (lf 792726454291169416) (lf 7315497029) (lf 141303419363561)) (node (node (lf 30238247673863) (lf 138550679928886) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783057) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 51129505521685) (lf 16107044971) (lf 51129505521685) (lf 51129505521685)) (lf 103916399665309) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 1368227) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 5436465167) (lf 2023603)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 188022797295686) (lf 3326223)) (node (lf 1302559) (lf 35738356244511) (lf 123710025195735) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 30239321546759) (lf 8486430125394151096454) (lf 110016824868412175078228012)) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 1712209) (lf 696373)) (node (node (lf 10330320810210796666888) (lf 131954818023496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427993604118) (lf 14832853147) (lf 3227943)) (node (lf 1318945) (lf 106115691307167) (lf 12986944728738600452128) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35736342749209) (lf 864796144299262110) (lf 1153045214564942032)) (node (node (lf 110510650499205) (lf 126454038577176) (lf 110510650499205) (lf 110510650499205)) (lf 88858040197222780681601030) (lf 12101532530700077023300) (lf 1080994218401956012)) (node (node (lf 99516071190675) (lf 11275165736) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 62127843418185) (lf 25233924200)) (node (node (lf 84122774184073) (lf 14227898452) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 1810525) (lf 3457321))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88521357631633) (lf 869299194305052832) (lf 9076870068535266394278)) (node (node (lf 112711552868493) (lf 10469802012) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707295297670) (lf 1794253) (lf 1076488969238724782)) (node (node (lf 7822122132367603810436) (lf 105565330604086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695672361) (lf 123709085556937) (lf 25636356158)) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 121510733455517) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 97926681115943859833552900) (lf 66528037642341)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 385069) (lf 15906513101) (lf 141303419347121)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 14430134419) (lf 3326211)) (node (node (lf 86322065875085) (lf 138554572243056) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472885) (lf 6510338139) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 9664552976) (lf 13745036271621) (lf 13745036271621)) (lf 55528088969221) (lf 118211393167559) (lf 128108541313192)) (node (node (lf 1812127763) (lf 819235) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 100949364644900102929432590) (lf 1859763)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995733) (lf 122609976533143) (lf 3408153)) (node (lf 105014166282395) (lf 4362592303) (lf 122610245099679) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 53330676293663) (lf 35738356260913) (lf 1153045214564843680)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 12101532530700077006856) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 11745419407) (lf 62128917192777) (lf 139105067180221)) (node (node (lf 87971199107220) (lf 14228062292) (lf 87971199107220) (lf 87971199107220)) (lf 1107989974220062870) (lf 51133398294557) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 106113677910169) (lf 1153027620231053472) (lf 9076870067985174806694)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241161) (lf 1925339) (lf 62129454063665)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 123709085556881) (lf 141304224686273)) (node (node (lf 981886983818403986) (lf 16107044964) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (lf 8264866511433774596240) (lf 117111747289221) (lf 66527500738601)) (node (node (lf 44533509398537) (lf 138549069316126) (lf 44533509398537) (lf 44533509398537)) (lf 1532077) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 47832446984199) (lf 12885778496) (lf 47832446984199) (lf 47832446984199)) (lf 106114751733905) (lf 121510330671253) (lf 3482023)) (node (lf 121506840682645) (lf 103915996946589) (lf 53332689936415) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 118210990497927) (lf 1941739)) (node (node (lf 14161240211) (lf 1925283) (lf 14161240211) (lf 14161240211)) (lf 15906218149) (lf 14027448463) (lf 991333)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 99517749035156) (lf 1108007568553951382) (lf 3522841)) (node (lf 122608365592731) (lf 4228309039) (lf 1008928926440472734) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 11806208975238779502624) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 98966515908636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774343) (lf 8560226109437932765320) (lf 7449927727)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 16040452239) (lf 101553310987325458780586000) (lf 1153060609606910172)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 68725987057741) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 123708011454623) (lf 1614019) (lf 57731273498697)) (node (node (lf 9961593105864873598982) (lf 100066161770526) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10920940892388331913224) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 17044108140551) (lf 12214689846) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783081) (lf 132505178546321) (lf 141303352131776)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187765) (lf 139103053717709) (lf 3473729))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 303139) (lf 47834058006599) (lf 62129453998121)) (node (node (lf 97317584773257) (lf 12885426211) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064430754) (lf 5436465223) (lf 2056439)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 990909030104334484) (lf 3326221)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 6376087583) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 127007486173319) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 16912769148) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 16040845519) (lf 1024085)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 6376104027) (lf 3522847)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 1585320401457348688) (lf 3178845)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 53328528744465) (lf 141300197744817) (lf 1612345848116068390)) (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298439) (lf 647245) (lf 132507191861423)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 62125695688745) (lf 114912858284177) (lf 1153060608667254972)) (node (node (lf 50029725442067) (lf 15033204832) (lf 50029725442067) (lf 50029725442067)) (lf 12819325083) (lf 123709890978005) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (lf 106113677893777) (lf 1613893) (lf 62129454243881)) (node (node (lf 96217938927759) (lf 116558836432926) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957412) (lf 7315628109) (lf 141303419363505)) (node (node (lf 47830433718279) (lf 12885450816) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607919) (lf 14430150867) (lf 3227907)) (node (node (lf 33537050976269) (lf 983147) (lf 33537050976269) (lf 33537050976269)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 117657408552976) (lf 13745036271623) (lf 13745036271623)) (lf 1466531) (lf 56630687883271) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 14228414548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 6375989319) (lf 2056419)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 12550856883) (lf 188022797295638) (lf 3522833)) (node (lf 86441664369572614550798358) (lf 4362592315) (lf 123710025195679) (lf 3490125))) (node (node (node (lf 110511187370119) (lf 116558433779736) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 8486466154191170060422) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 109962437656616) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 53331750412361) (lf 16577781975)) (node (node (lf 1261025489527685140) (lf 13422755912) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 16846151899) (lf 3309863)) (node (lf 18144022470681) (lf 105015911309471) (lf 1585320401457250336) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 53328528793625) (lf 864796144030826654) (lf 1013431976714698912)) (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 1957999)) (node (node (lf 117108257235091) (lf 131952670539816) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 44535388905489) (lf 16980599003)) (node (node (lf 88520954929289) (lf 126458065109076) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220161190) (lf 53332555817045) (lf 3506473))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (lf 106113677910173) (lf 1153027620231151792) (lf 8781695141208057757862)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 1695939) (lf 1974385)) (node (node (lf 7822230220957885309074) (lf 13087719478) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737416605713) (lf 132505178579145) (lf 210014103650366)) (node (node (lf 837756402579759250) (lf 15435874404) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026781) (lf 139103053766813) (lf 3277117))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 117111747322053) (lf 62129454227529)) (node (node (lf 927837190414786694) (lf 10604077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 483373) (lf 14027432077) (lf 141303419314353)) (node (node (lf 30238650327047) (lf 123158187999296) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 1744981) (lf 3350935)) (node (node (lf 103914386186381) (lf 16912449656) (lf 103914386186381) (lf 103914386186381)) (lf 106115557073053) (lf 6510338135) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 131951059927056) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 127007486189767) (lf 131957033337000)) (node (node (lf 10134659219) (lf 1335396) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 14027448519) (lf 1728691)) (node (node (lf 118209782145171) (lf 983107) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 135804653068439) (lf 3424537)) (node (lf 88521357582479) (lf 4362592287) (lf 122609976598687) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 11806208975238779502624) (lf 1153045214430625952)) (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 110514274869385) (lf 7584211023)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 53331750363153) (lf 141304224653501)) (node (node (lf 84122707067016) (lf 138552693194836) (lf 84122707067016) (lf 84122707067016)) (lf 9076653868811560468630) (lf 53332555767885) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (lf 123705863954585) (lf 1153027620096835744) (lf 1908841)) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 13577312605488510992464)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 62125695639569) (lf 132505178579089) (lf 141304224555201)) (node (node (lf 981886983952621714) (lf 983140) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311901) (lf 139103322218701) (lf 3375425))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773784) (lf 918844288368394372) (lf 57731139051561)) (node (node (lf 82209907356971112272592904) (lf 11275624488) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1433763) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 84023517546408279781031942) (lf 15772155968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607913) (lf 120960574963908) (lf 3514795)) (node (lf 121508719763613) (lf 139100905971885) (lf 6510338079) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (lf 99517413499013) (lf 127007083520135) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992653) (lf 14966972615) (lf 991317)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 846776247694688404) (lf 1108003719927611542) (lf 3522845)) (node (lf 122606218043535) (lf 4228309023) (lf 1004422578034032798) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 1441187619047604256) (lf 61029808136231)) (node (node (lf 7379382255801213173892) (lf 100066027552796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059360903) (lf 1044945627757707400) (lf 110620845065368920025317422)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 1153060609606910140)) (node (node (lf 17044376608787) (lf 14362173526) (lf 17044376608787) (lf 17044376608787)) (lf 1414164371881811994) (lf 53332555702301) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 88521223381137) (lf 1630403) (lf 57731273498665)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 128104984289445) (lf 7315529805) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 132506252353681) (lf 3162371)) (node (node (lf 51129237069837) (lf 15436021862) (lf 51129237069837) (lf 51129237069837)) (lf 106115557187741) (lf 121510330736797) (lf 3506497))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 319523) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 6376005711) (lf 2023651)) (node (node (lf 87421443301511) (lf 13423370312) (lf 87421443301511) (lf 87421443301511)) (lf 12282405043) (lf 120960574849172) (lf 3211535)) (node (lf 8117414155484147122316) (lf 1564735) (lf 6376054863) (lf 3260747))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 127008023044231) (lf 62129722662957)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 14966972559) (lf 827477)) (node (node (lf 1253401) (lf 13422649416) (lf 1253401) (lf 1253401)) (lf 170428463505446) (lf 1558297154291458074) (lf 3178789)) (node (lf 8191210140627843104910) (lf 106115691372719) (lf 12986944728738600452128) (lf 3277149)))) (node (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (lf 53330676293657) (lf 141300197744801) (lf 13208364209916567142438)) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 131407143362735)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622097) (lf 132506252353743) (lf 7449862207)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 139103322218715) (lf 3424567))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 55530505183301) (lf 66527500755017)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 1044928033423917192) (lf 100344827939109294114897932) (lf 141303419347177)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849681) (lf 14698586323) (lf 3252619)) (node (node (lf 51131384569877) (lf 1925240) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 123154966773776) (lf 22541666164743) (lf 22541666164743)) (lf 1859747) (lf 98530627489893313900199942) (lf 132506789159081)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315365933) (lf 7449731143) (lf 2056403)) (node (node (lf 118207768879239) (lf 819267) (lf 118207768879239) (lf 118207768879239)) (lf 12282388627) (lf 188022327394326) (lf 3277077)) (node (lf 86441664369572614550798350) (lf 35738356211759) (lf 123710025162959) (lf 3359055))) (node (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 56627600613383) (lf 8486466157489704943750) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 62127843434569) (lf 16577781943)) (node (node (lf 1261021641035644936) (lf 138551887888456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036613654) (lf 14967070875) (lf 3326247)) (node (lf 35736342749213) (lf 105015642808479) (lf 1585320401323032608) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 35736342749201) (lf 860289795624386718) (lf 1153045214564941984)) (node (node (lf 110511187370117) (lf 131951596797976) (lf 110511187370117) (lf 110511187370117)) (lf 88859811120685952352403462) (lf 12101532526851584983048) (lf 7584211047)) (node (node (lf 99516339626131) (lf 11275272232) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 62128917192781) (lf 16980598971)) (node (node (lf 720660063086346376) (lf 15772319828) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220161174) (lf 68725987057755) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (lf 123705863954589) (lf 1153027620231151776) (lf 9076843046387410583718)) (node (node (lf 918828891648401540) (lf 131951865233436) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663433) (lf 1794255) (lf 62129856913489)) (node (node (lf 7822230220957683957892) (lf 109963377180726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446957) (lf 114912724066449) (lf 210014103650366)) (node (node (lf 981871590655615122) (lf 876644) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 123709890928845) (lf 3326269))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 112713432342661) (lf 62129454227497)) (node (node (lf 1187857) (lf 131951999451166) (lf 1187857) (lf 1187857)) (lf 10994736881380318609442) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 47830836371463) (lf 12885721152) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607917) (lf 1531274456545656852) (lf 3375365)) (node (lf 121506572230797) (lf 139101174472877) (lf 53332690001951) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 9664659472) (lf 40133852209157) (lf 40133852209157)) (lf 88255274414894044026257412) (lf 113812943986823) (lf 893035)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 14966989007) (lf 1126035161941164210)) (node (node (lf 100615985488007) (lf 1597560) (lf 100615985488007) (lf 100615985488007)) (lf 103366241173668) (lf 1108007568553951430) (lf 3473689)) (node (lf 122606352326807) (lf 4228341815) (lf 1008928926708973726) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 35736342732825) (lf 1441187619047702576) (lf 1053968771877191842)) (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707719) (lf 1044949476249747652) (lf 7584210991)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 12819226767) (lf 62127843385361) (lf 141304224522429)) (node (node (lf 87971199107208) (lf 123159664394326) (lf 87971199107208) (lf 87971199107208)) (lf 1531963) (lf 68725987057749) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 565315) (lf 62129454243941)) (node (node (lf 43432789811215) (lf 92369580261406) (lf 43432789811215) (lf 43432789811215)) (lf 10920940888539839889416) (lf 1679437) (lf 13577312605488510992432)) (node (node (lf 30238247673875) (lf 12214632502) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 132506252353737) (lf 141303419248833)) (node (node (lf 1286173) (lf 16912449636) (lf 1286173) (lf 1286173)) (lf 95509714830349899919687724) (lf 123709890863261) (lf 3408193))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773776) (lf 954875284410613892) (lf 66528037642313)) (node (node (lf 82209907429036952849072140) (lf 12080930868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532079) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 131954281152576) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 120960574963860) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 6376087639) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 92369177608216) (lf 40134926016521) (lf 40134926016521)) (lf 774711505958748292) (lf 127008023109831) (lf 1925347)) (node (node (lf 1220629) (lf 983075) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 16040714439) (lf 991285)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 1108007568553853078) (lf 3359007)) (node (lf 7010483411371519295630) (lf 96111964126363120197550110) (lf 1843297) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293661) (lf 1441187618913386528) (lf 1612349146718330950)) (node (node (lf 7379454317793297612932) (lf 105563585773596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005875364007) (lf 1044949476249747592) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 12080414772) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 123709085573321) (lf 1153060609606779068)) (node (node (lf 32437673631771) (lf 14362280022) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 68725987057693) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677893785) (lf 1728707) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (lf 128104984289417) (lf 6241755205) (lf 132507192107185)) (node (node (lf 47830836387863) (lf 12214796342) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 8855446076609906966728) (lf 3187075)) (node (node (lf 51131384569883) (lf 138553901154406) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472891) (lf 139103053717661) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 109960827043856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1351843) (lf 47833655336967) (lf 132506789404873)) (node (node (lf 7674566190327676371080) (lf 1597603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 7449747535) (lf 2023635)) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 1761367) (lf 3293455)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 6376054815) (lf 3293515))) (node (node (node (lf 110510650499207) (lf 13087473688) (lf 110510650499207) (lf 110510650499207)) (lf 56628003282983) (lf 7896134315035445444742) (lf 62129722466349)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 8781650092566125265038) (lf 827445)) (node (node (lf 10330320810210796666888) (lf 15772221512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170428463505430) (lf 14967087323) (lf 3211559)) (node (lf 8191210140627843072142) (lf 106115691372703) (lf 1585320401457348640) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 53330676293649) (lf 106115557105825) (lf 131407277777095)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447522) (lf 1695949) (lf 1080995317913796782)) (node (node (lf 117110136283269) (lf 12080578612) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446959) (lf 123709085573265) (lf 25636487262)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 55531042054213) (lf 66527500754985)) (node (node (lf 113811198713999) (lf 123155906297886) (lf 113811198713999) (lf 113811198713999)) (lf 1044931881915957384) (lf 14027432133) (lf 132507057856721)) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 14295916691) (lf 3260675)) (node (node (lf 85835946946058649289785356) (lf 16912449643) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557138605) (lf 1826911) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 9664495632) (lf 40133852209159) (lf 40133852209159)) (lf 1351717) (lf 98531217785703672605851654) (lf 131957033582792)) (node (node (lf 7674638256168252833928) (lf 14362632278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 5302181903) (lf 2056371)) (node (node (lf 118209782161559) (lf 1597540) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 1540282755446259734) (lf 3277079)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 123710025162911) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 1646665) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 11275108392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243471) (lf 62128917192783) (lf 16577650871)) (node (node (lf 1261025489527685128) (lf 117661971955796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642742935) (lf 14698569883) (lf 3375401)) (node (lf 53328528793629) (lf 864796144299327662) (lf 123710025212065) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271e0fe83df0821 0xe2a4e4c4550ab1 0x1fea1c1c3830db2 0x272e3b2838b9056) (w 0x46413683cb06dd 0x273e1aa8386939b 0x157a4e8c3ed0e45 0x5fc3b087510fca)) (q (w 0x29a4eac5c713a7 0x171c2af40a78996 0x276641d87e493af 0x1fa43a588090c35) (w 0x276e41d879a8e97 0x277e1bb89dd8ec2 0x17344e849e182f6 0x174032800293c7))) (q (q (w 0xfac13a837493cb 0x1dd43c68265058e 0x1cd439d87370e7a 0x1b8c31142658006) (w 0x4f40bd42758db2 0x27a6343872093cf 0x12b405580b901b1 0x153c019844c93d7)) (q (w 0x1d824f6c53d0a9a 0x5fc4f7c55b13b2 0x1d2441e872293e3 0x1b742a749f38fce) (w 0xdda4fbc71313eb 0x20ec41c49f98292 0x175c4f9855a93f7 0x1b5c2b749fd8292)))) (q (q (q (w 0x177423185698ad2 0x83c07c81768adf 0x47c224855093ff 0x275a501c6dd1403) (w 0x20e439249d7826e 0x1b4c3894a058ea2 0x2826116818e940f 0x282e1f983f905a5)) (q (w 0x1eb2506c1170a9d 0x2542507c40d140a 0x28464d088c90466 0x12743aa88350fa1) (w 0x91411588be9427 0x285e41d87f8942b 0x286e2fd8a199072 0x1eb43a888390e45))) (q (q (w 0x287e2358056943b 0x2886404881d0fd1 0x201c3a4883d0e4d 0x1d2641b87e28e4f) (w 0x1f8e2ac8a170fc9 0x1ffa502ca050ff1 0x288e3da8a179002 0x289e2098a258bf6)) (q (w 0x15aa514c4690ad9 0x1d344204a2b8bbe 0x28be50d8722945b 0x105a518c4450a99) (w 0x11ac2b44a33944a 0x28de1f08722946b 0x105251cc6311335 0x28ee41c87510f5a))))) (q (q (q (q (w 0x276c3d64a3d8e42 0x224c08b889c947f 0x290e36c83689483 0x1552522c33f05a5) (w 0xf8420a4a47888a 0x292e1a6842c9493 0x1832526c22103e1 0xf5420a4a4f8a5e)) (q (w 0x160c338871894a3 0x25ac08b890e94a7 0x295641d881692d7 0x45c4944a57900a) (w 0x45c4c54a599212 0x1b7c38a4a5b923e 0x247408b898894bb 0x1e443fb87d694bf))) (q (q (w 0xe22530c2c7093a 0xd641b44a63851e 0x1562533c10b14cb 0x11ac00b4a6989be) (w 0x29b61e1871694d7 0x1e4e16387450f25 0xaf2537c53b0a9d 0x11442ac4a7180aa)) (q (w 0x29d6147838294e7 0xf3c38b4a7787ee 0x29ee38382d294f3 0x290408781111221) (w 0x29f634387249483 0xb4a53fc5b70a9d 0x28b451b4a8185be 0x259c00b47ff8ffe)))) (q (q (q (w 0x19ec38d496791e2 0x2202542c5b91507 0x5a543c8870c86 0xf3c1b44a8986ba) (w 0x2a3614483829517 0x474545c3551515 0x2a4651d8724951f 0x29aa549ca3b0e45)) (q (w 0x20e453e4a6b886a 0x180438b4a958ea2 0x95c12c82bc952f 0x2a6e338871a9533) (w 0x1ec4414c82b1051 0x2a7e2ef8568953b 0xe22550c83b1009 0x180a551c6d70dca))) (q (q (w 0x1e441634aa58b5a 0x20e652a88388f23 0x295632d8293057d 0xe22553c5b114f1) (w 0xa4437e846d1512 0x19f41a186d09513 0x28ee51d89e89553 0x2aae3a887e50ab5)) (q (w 0x2abe2fd8aad8ff2 0x2ac611b810f0321 0x22de45688b7002d 0x2344559c6ff0711) (w 0x2aba55ac25904b6 0xd3415f4ab78b8a 0xf242164ab98cba 0x11944b64abb846e)))))) (q (q (q (q (q (w 0x28fc2084abd88de 0x2b060468188957f 0x2b0e18b81f9082d 0x1042562c3e106e9) (w 0x2afc1ba4ac78f5a 0x20ac3d84abf87c2 0x17142ac4ac98f02 0x2b36105886a9597)) (q (w 0x1e7c3a687eb0ab1 0x1d361f085c506ea 0x20f43f3c82b0fcd 0x1052568c559159f) (w 0x1562569c20b07ca 0x1f1a3f2c7510fca 0x2b5e3fd8ad59056 0x2b6e2fd8ad98912))) (q (q (w 0x20f43cec82b0f39 0x2b7e391837515bb 0x1cea570c14910d5 0x2b8e001878d1046) (w 0x1e02572c3cd05a5 0xeec5724ae79056 0x2ba61aa836a95cb 0x2bae0d085a50b01)) (q (w 0x2bb61af87070dcd 0xef61de83d105a5 0x28ba1e8ca190e45 0xffa517c3e50b9a) (w 0xffe0fb81f10736 0xb4a3a1c7450e85 0xdac1b483fb05ce 0x1faa3a2c355139e)))) (q (q (q (w 0x2bc63cf8aef9002 0x1c8a532c10714c9 0x2bd61c38af387aa 0x2a2a57bc35b05a5) (w 0x1c143734af98232 0x17dc511841095f7 0x1f8e3f185f695fb 0x2752578caf106f1)) (q (w 0xc5c20b49d5826e 0x20043e54aff8d9e 0xac424487850f97 0x2c0619586530a16) (w 0x6043b5c74f0ed5 0x10ac1e28a0a9607 0x17ea582c225085a 0x1cec0014b078a22))) (q (q (w 0xc0c2124b098e7a 0x19342434b0b8612 0x2c3e035817e961b 0x2c462e285cd1179) (w 0x2052586c0711619 0x1c444d4b138f26 0x2bdc1c34b159122 0xd9a57bc259052e)) (q (w 0xe2c3c04b1786aa 0x1e063a787868717 0xb4a3a7c74f0f41 0x194c2444787851a) (w 0xb1a3d0c0710a16 0x2b5c2fe4ae395c6 0x2c6e28584829633 0x121a3c6c78d058d))))) (q (q (q (q (w 0x1f4c24e4b1d80e2 0x2c7e1d982d28fa7 0xee61e583b905a5 0x1ff440dc81d1035) (w 0x2c8e2fe86b31643 0x25a592c6f5135d 0xb9c1b44b278052 0x1f2640e87c89653)) (q (w 0x2cb60c08b2b8ece 0x2cbe285851110ad 0x2792598c7b10829 0xdea599c73d0e76) (w 0x84444b4b35826a 0x1d243b14b37843a 0x1cdc39a80028ec7 0x1cde1f68b348e6b))) (q (q (w 0x1e0a59ac3f70845 0x2ce63b38783903a 0x1fae3f58a2d0e3d 0xc59dc13902fd) (w 0x1cee39e873b13ca 0x1d9239ec20513a9 0x27563d887659056 0x279609580ef02f5)) (q (w 0x22ca59ec5c50fc5 0xf6c5894b3f826e 0x1c7c39183010d2a 0x2d0603381809627) (w 0x1dd25a1c6a90bf5 0x27540bf4b459066 0x5fa5a4c417168f 0x1e6c1bc4b4b80e2)))) (q (q (q (w 0x27c06d47518ea2 0x2d362e687228f37 0x6740764b4f87ca 0xd745a9c10916a3) (w 0x2c0c4014b558a7e 0x374050853696af 0x35a29bc23501aa 0x20ec3bf4b5980fe)) (q (w 0x2d7604580dc96b7 0x74a4fec3ed13f9 0x14ec2b54b5f8342 0x2d8e04e8b5896c3) (w 0x2c7a5b2c0910321 0xb9c1e94b1f877e 0xf4e1a78b5c85cf 0x18125aec5df0c09))) (q (q (w 0x14ec2a84b6789ca 0x2dae107841696d3 0x2db62eb83e50e45 0x194c1588b390301) (w 0x1c41584b6f80e2 0x157a5b9c65316e3 0x48a5bac4550bae 0xb7c1b34b7781ca)) (q (w 0x2de617287150dbe 0x1c7a5bdc0bb01b9 0x20e43584b7d8d0e 0x2dfe415883c9073) (w 0x28b63b48a2d0e45 0x2e0616482cb0805 0x1e225c1c5dd0acd 0x2d161638267168a))))))) (q (q (q (q (q (q (w 0x2e162a085d90acd 0x5945c3c5430ad9 0x5944b34b898dfe 0x1c403588569717) (w 0xed41e282d2971b 0xf163b58178876b 0xb2c1ab826f06cd 0x12245958178971f)) (q (w 0x14c02a83889657 0x39401889669723 0x2e4e1aa8369162e 0x185a5cac4ef0d41) (w 0x206252bc6af14ae 0x205c3584b979056 0x2e6e023818e9733 0x44c0c8802906d5))) (q (q (w 0x2e7e3438616973b 0x10ac21683f50769 0x2e8e34386ae9743 0x1832393c7270c31) (w 0x201a5d2c5ad0a46 0xd1c5054b7f96fe 0x20225d3c427085a 0x14743054809903a)) (q (w 0x2ea62ef860a903b 0x182a55ac15f1569 0x20125d5c51d0bba 0x1144315480596b6) (w 0x9cc095838896b7 0x63c013818a975b 0xda41cb82e6975f 0x43c1b742e786d6)))) (q (q (q (w 0x1f1e5cb87c69763 0xc525cbc3030855 0x1b7c1b44bb38176 0xfd41a382d2976b) (w 0x2ede213842d07e2 0x20925dcc2970709 0x2ef62ad8bbb93b2 0xe7a5dfc3f105a5)) (q (w 0x2b3c2ad4bc1833e 0x9c014836e9787 0x195431f8972978b 0x2f263438618978f) (w 0x189a540c3051501 0xd5c5404bcb8092 0x2f36216836906de 0x122a5e7c1170aa1))) (q (q (w 0x1b8c1b54bd18876 0x2f5629d8bce97a7 0x2aa5ebc4c30c19 0x1d0c0014bd9899e) (w 0x2f6e13d89b48e87 0x15a2379c6f31315 0xcec58f4bdd8bb2 0x194432589aa97bf)) (q (w 0x2f8e14d838897c3 0x10b421583f5163d 0x2f9e05a80dc97cb 0xe22201c3970805) (w 0x2fa61aa89cf0612 0xb4a507c687141d 0x2fae369870717d2 0x1a1c35887c70911))))) (q (q (q (q (w 0x1bf44e747c78a1e 0x273c5f4840297db 0x2ca6594836a8807 0x2fbe003800502e5) (w 0x104c3dbc7b90f6d 0xc2c0fb44139086 0xe0a5f8c3fd0706 0xb40eb4bf38606)) (q (w 0x2fde22a861a97eb 0x2fe62eb8bc316d9 0xda45f487450805 0xca4433440386aa) (w 0x2ff6175871a97f7 0x125a5ffc26f06d5 0x352600c52f0cae 0x217a601c047009a))) (q (q (w 0x10aa602c9ab065a 0x48a603c2331416 0x201a604c00d000a 0xdc455a48079056) (w 0x2ad62d4854e9057 0x302e1e383b705a5 0x2fce1fa8bf30855 0x1dca606c02b0aa1)) (q (w 0x11b460047738f72 0x132459486829803 0x28342aa89f70dca 0x27da607c1170b52) (w 0x45c2d48c0f0cd6 0x19543288978981f 0x2f945ef8bb69823 0xefc1a3842c97bf)))) (q (q (q (w 0x1b7c335871497cb 0xf0c2138369179a 0xd541ac8172979b 0xb4174826e82e7) (w 0x29e01780a69827 0xa7a609c2571825 0x19b4351429f84b2 0x11f621a847c8d47)) (q (w 0x11e234fc66d0d3d 0x10e43074479886a 0x11de21a84768c1f 0x1132227c433089d) (w 0x96414e444d8866 0xa8e12c82a2853b 0x11ea150c2590541 0x19b4350447b886a))) (q (q (w 0x19ae33586828d43 0x9c2137c25704dd 0x95c540427184ae 0x19b63368b948d07) (w 0xa0a33cc6670cf1 0x954143428384aa 0xa1612a8284850f 0x1172217c42f0885)) (q (w 0x10c423044438862 0x117e218845e88bb 0x99a230c6690d29 0x59c53b426784a6) (w 0x295603e8a548d2b 0x2fda53bc23516c5 0x4dc5ba4a818c66 0x2dd61e68b7896c7)))))) (q (q (q (q (q (w 0x2e3a57bc6fd15ed 0x12a44f64b7985a2 0x2a2621a8a8893db 0x1d12534c5d514d1) (w 0x18e43e3474597d2 0x27ae00889ea8f8f 0xa132c25304c9 0x1ce400147418e82)) (q (w 0xe39f80028e73 0xb1a011c7470045 0x1e2c163473f8f12 0xb1e3c782c68e8f) (w 0x12721cac7a30729 0x1f4424e47898f9e 0x1e3e3ea849c8f17 0x12723d1c7d70939))) (q (q (w 0x1f6c25e449d8fb2 0x138e3ee84e2897b 0x15d23e7c7ef0ae9 0x20ec3b745758fe2) (w 0x138e41d84e28edf 0xe523e7c83b0f9d 0x20dc2ba4395906e 0x1da640087688aeb)) (q (w 0x12f23b8c8010ee1 0x1ee43b644bd9002 0x1d6e3dc875a8edb 0x1e2239fc8330e7d) (w 0x20d439c47899066 0x1d1e41a87468e73 0x1de23c5c8350f15 0x208c3df47799046)))) (q (q (q (w 0xe40980028f73 0x1e3a163c813058d 0x1fdc3ab478f9026 0x1efe3fb87c08eaf) (w 0x1e8a3a0c7f70e81 0x1eac3d447a38fee 0x1d663d587588f53 0x1e9a3bec7ab0ef9)) (q (w 0x1eac3a947a78f56 0x1e663d587988ea7 0x5a252c4a5002d 0x10cc00b4437886e) (w 0x10d621a80168867 0x5a21cc439002d 0x12a400b44a18942 0x1eae47c80168953))) (q (q (w 0x5a3e0c95f002d 0x255c00b47d192aa 0x1f5e49e80168fab 0x5a3ecc969002d) (w 0x249400b47db92c6 0x1fbe4b080168fbb 0x5a3f8c877002d 0x243400b47f792b6)) (q (w 0x204e42a80169003 0x12b200bc899002d 0x235c2564015802a 0x2e00584ac9047) (w 0x208a008c0110959 0x97430744ad91d6 0x10e612e84388c1f 0x1f023d5c8cd0f55))))) (q (q (q (q (w 0x23643e847c191ca 0x1f5646d87d48fa3 0x1f623ebc8d50fad 0x23b43ed47d991e6) (w 0x1f7646887dc8fb7 0x1fc23f7c8e70fdd 0x23843fb47f190da 0x200646788008fef)) (q (w 0x5a409c84b1025 0x2bdc1c14017911e 0x20ce25189ec9047 0x27aa41ac20b145d) (w 0x5443eb4837800a 0x112421b483b82b6 0x16a42a785550a7e 0x195432589709097))) (q (q (w 0x2ca4014826e90ab 0x544b3487786d6 0x22664de800b0022 0x235e0ad81510865) (w 0x189a475c3df13f1 0xdda47cc2910dfa 0x1c5a486c8430e9e 0x1b74177c66b05de)) (q (w 0x27dc2a785550992 0xc141a949258b52 0xaf416f827086a7 0x24f6149865b14aa) (w 0x125a4aaca9d0821 0x260a4abc52f0cba 0xdaa4adc6ed0dd6 0x25861aa895f84d6)))) (q (q (q (w 0x258e48e8643122d 0x25a649786431269 0x27ae321864f12e1 0x27b64978649124d) (w 0x28be31886431365 0x26ba177c2ef0e25 0x180a57bc6e90dd6 0x14fc2194b8f8a3a)) (q (w 0x2fde2aa8a0d172b 0x305645c83df124d 0x1bac60bc6ef122d 0xce41a28bbe9833) (w 0x10aa5dfc42d084e 0x302c19c8c1b87ea 0x300c1c44bbf977e 0x1c82601c6ff02da))) (q (q (w 0x1b6c3158c1d8d0a 0x11a43d0897a983f 0xe8420b4c2188a2 0xc1418780d49847) (w 0x309e0188366984b 0xb4c5bccb7906ae 0x10b42138b75060a 0x304c0eb4c29979a)) (q (w 0x142c2454c2b86de 0x6043b18546985b 0x30be2c880f90ec7 0x2c8a58ccb190915) (w 0x19aa591c6730a0e 0xd9c2668c3185d6 0x1b4c36c87150e2e 0x30d62df85709867)))))))) (q (q (q (q (q (q (q (w 0x1c6c38b82e514f5 0x9dc13e8ae294f7 0x2b8e1e18c2884ef 0xda401882eb04dd) (w 0x1c6c38b86df06ce 0x30de20487329853 0x2de61ab8b7906d1 0x30e61a2833905a5)) (q (w 0x304c159805901bd 0x2c2261dc2a504be 0x9ec30c4c3d825e 0x1e42620c687187f) (w 0xdcc1f382ad04c2 0x170c3914c4387d6 0x13fc283849c988b 0x1724339849c988f))) (q (q (w 0x311462385fb0d66 0x4bc3a187411886 0x6040bd806500ba 0x312e08387d49893) (w 0x31366228743188d 0xdb433586df0e31 0x75c609809f0142 0x314633986ac989f)) (q (w 0x1c7a629c6dd0ad9 0x31563548c470b86 0x170c38e8c510939 0x1e4c62a85fb0b92) (w 0x1aa43904c5787ce 0x316e07a818098b3 0x294c3594c5d9612 0xd5c5e04a538bfa)))) (q (q (q (w 0x317e2148c390e0e 0x31860bf83730561 0x318e358871d0bf5 0x262a632c32b082d) (w 0x19a43574c6792b6 0x94c1564c698cce 0x1504575425384aa 0x3b212ac7050bc6)) (q (w 0x6741ac854302c6 0x1bd44d64aeb820e 0x3182636c95b18d7 0x217a630c7810ed6) (w 0x310a637c8c1045e 0x19402e812f0e82 0x310e3b58c6102f6 0x5360a680030ebd))) (q (q (w 0x5b45c9475f807a 0x31b66368c669727 0x19e63d1880f0cf1 0x3cc407c1390e85) (w 0x31c60c0817f01f6 0x31ce09780f302f5 0x31d6032805d0e85 0x17da638cc7318e2)) (q (w 0x4bc1bb4c739432 0x98c13c874318ef 0x31dc63a82b30562 0x5ac1fb838698f3) (w 0x232463dc6ff06aa 0x191c4d64c7d926e 0x170c2fb46478ca2 0xab2640c58518ff))))) (q (q (q (q (w 0x2eb40bd4c83850e 0x160c54d4c85855a 0x19aa54dc5fd0d66 0x97c1b644cd899a) (w 0x19d43574c8781de 0x322e38387169913 0xb1e1d882c70f49 0x154c62782f1014d)) (q (w 0x16dc08e871903ae 0x75c609836c814f 0x313a1d8c5b7023a 0x228c3d2c5b7023a) (w 0x1e9444f4c4f90be 0x1bac62747a590b6 0x7e4108821b191b 0x29a647c2a50d4a))) (q (q (w 0x1d72053c3b10dbe 0x3fc09c80038006 0x5fc1598c77003e 0x1dac3a78c610302) (w 0x4742a743b18f02 0x14ec648c5b70ebb 0x1c7464487929927 0x127463c83eb07ce)) (q (w 0x2c8c2fb84ff0b86 0x3bc2a785830bfa 0x14ec64988a31892 0x2c8e3c0876b0e9e) (w 0x311c63fc58918fd 0x19462480f10e86 0x5a42194c4980ba 0x322636c83590ad6)))) (q (q (q (w 0x30ec64ac2df04dd 0x17dc2df8c8906da 0x153c2a885830892 0x20c43c0853b054a) (w 0x2aa644c82f142e 0x124416a8c978996 0x11ac156826501ae 0x1f040978373016a)) (q (w 0x3bc085811f02f6 0x230442f89711912 0xfb41f38c4911ca 0x1e043b5874f09f2) (w 0x20bc50b882513f6 0x1640d7882d1036 0x1ac02e806500e2 0x2c8c631883118c2))) (q (q (w 0x20bc50b882d1036 0x996418882513f6 0x239442f8c8912e1 0x1d3c6228c4718f2) (w 0x20944fd88310f02 0xdce288850b09f2 0x5ec0ed81b30bed 0x31e446081350b9a)) (q (w 0x1d3c0d9cc45188e 0x20c43b987810ed6 0x20bc50b882513f6 0x4e40328c4c9933) (w 0xdcc077817b0302 0x20944fd876b1932 0xdce418874f18ee 0x9e464cc0650e85)))))) (q (q (q (q (q (w 0x19e416d82ad0566 0x1654270849d18f2 0x1ac42fe85fb0b12 0x99463b83730d66) (w 0x2c8c3c0874f0e12 0x20bc50b882d1036 0x996418882513f6 0x14441f68c4918dd)) (q (w 0x20c43c0876b18c2 0x20bc50b882513f6 0xdce381882d1036 0x311c0ec8c7918dd) (w 0xdcc2888c450366 0x1dcc3c0876b0e9e 0x285c41289fb1062 0x32620d9c703105e))) (q (q (w 0x5ec0c08139025e 0x13841b4849d01de 0x17ec36f85890b2a 0x6cc3588a530bfa) (w 0x285c40d8b2304ca 0x20bc416876b13f6 0x6ce3818831104a 0xac407880f50ebd)) (q (w 0x1e043b5818102fe 0xdce375892e84cb 0xda412f80ef1909 0x1d7e37f8355162e) (w 0x31a412981b306e5 0x1e043af882d1036 0x323c38188310ed6 0x225a0d9c64718da)))) (q (q (q (w 0x31244a34a539492 0x94c3b583e118c2 0x251a591cc690f02 0x311c591841518f2) (w 0x94c3a787b718fe 0x294a591cc690f02 0x88c44b4a53814e 0xfb442988b51893)) (q (w 0x31dc6264c8587c2 0x1745298511190a 0xd8459183b100ca 0x1edc2a286a5054a) (w 0x285c41289fb0e9e 0x20c43c08253105e 0x1c0c416881b18d2 0x294e1528c8c8763))) (q (q (w 0xe441d783e30f25 0x1d4c3d3809b037e 0xfbc1d584168137 0x38c04d82c50586) (w 0x1743a180f102f6 0x1dac3db826500ca 0x1ea43c082530eda 0x38e37589468137)) (q (w 0x1444418809b07ca 0x285c63f8c470a0e 0x20b440d8c69105e 0x11ac3eb409b8e06) (w 0x5ac085811f0ada 0x1bfc46a853b1912 0x6fc5a688b4837f 0x1054429893f1246))))) (q (q (q (q (w 0x1edc38483610136 0x13e441289fb1062 0x206c54d85110a16 0x20bc50b8c8f105a) (w 0x14443528a530e06 0x20b440d8a9b0762 0x14ec381882f142e 0x312442941bf991e)) (q (w 0x9cc5e488a4858b 0x5ac2b6838d08d2 0x225444d86ff06aa 0xd422643af8a76) (w 0x10541ea83ae87df 0x16fc39143af912e 0x1bfc0b5856b0ea7 0xd8404d84151246))) (q (q (w 0x20944fd87b70e12 0xebc38188310a76 0xec40df8c93049a 0x5d43998a9b0a16) (w 0x1edc64786a50bde 0x20bc50b88251542 0x1c0c416881b1062 0x6cc636853b0c8e)) (q (w 0x4bc078817a8137 0x3184599878c8367 0xebe26483ee837f 0xec61f685cd0e49) (w 0x26c3b6c6eb12b9 0x1e9e63c849c8137 0x318c25d84e10ae6 0x17f42fd86b30d62)))) (q (q (q (w 0x264225dcc6904a6 0x26e04d85738dd6 0x22a23d4c4670921 0x294e0fc8211014e) (w 0x5a40b1811f0865 0x160c2b6854f0a9a 0x26d42fb86fb08d2 0x19d435786870e3a)) (q (w 0x23c41f583e70f26 0x2c8e29d89bb11de 0x2cce3a7878118f1 0x11a43a9c7530acd) (w 0x210c62089b50df6 0x25ec4778b33101a 0x26ec63f8c470a16 0x2c8c4644b4d92ca))) (q (q (w 0x31fc6238b4d07da 0x25ec29d89651376 0x131c44c4b238a16 0x178c248854f169b) (w 0x232402c80ef0bca 0x1d4c1f68c611886 0x26d437d84690ace 0x1e0455089fb1882)) (q (w 0x26ec47788030ff2 0x31d25e4c53b12ca 0x2ccc3b58c610366 0x31fc5918c471042) (w 0x13e4285897b1792 0x2c8e4b289bb11de 0x1f345e4cc210acd 0x318c24e85bf1666))))))) (q (q (q (q (q (q (w 0x26ec4778c7f0bf6 0x1acc339853b12ca 0x26d437d868d135a 0x310e32386b10d0e) (w 0x12720dfc3e7037d 0x6cc0df8c451666 0x200c3fc876b13f6 0x19cc347868d1886)) (q (w 0x191c35986b10cea 0x26b44b289bb11de 0x16fc37d8bc8837f 0x285c62085fb136a) (w 0x206440f8aa115aa 0x191c59181bf102e 0x1a9429d8a53135a 0x324445441bf854a))) (q (q (w 0x6fe0df88198a76 0x1d7a5e4c5b31461 0x153a621c76b0f02 0x10e42c18c49823e) (w 0x15b42df816d0bee 0x183c6108b890ace 0x313637f853b137a 0x2e242b6816d12cd)) (q (w 0x1c14501889908c6 0x1f344018c4d0dce 0x142c4bd8bc91886 0x1a9429d8a530c8e) (w 0x24dc1aa86ff054a 0x178c44c4c63837e 0x32162b58c758bca 0x200a647c6ff02d6)))) (q (q (q (w 0x310e2e685fb1886 0x323e29d8bc9191d 0x99440188211535 0x1ccc647897b00e2) (w 0x22a462188c918fa 0x191c2f78c63151e 0x14ec529896511de 0x6fc49b82a50d4a)) (q (w 0x26e04d8c6d132e 0x31220dfc0f10e81 0x58c44c84350b42 0x159c2b5846b08c6) (w 0x14ec5e48c7511e2 0x11a45cf89b4951f 0x543eb4a9b88a2 0x1aca621c00b0022))) (q (q (w 0x142c24582b30c22 0x105c071461180e2 0x191c38188310f6e 0xf0c1e78b370742) (w 0x2c8c25d4c638136 0x280c4b344bb92ca 0x2e242b686e702da 0x24dc37f8355189a)) (q (w 0x262c29d8a9b0976 0x191c308897b0dea 0x2b5440d8a17135a 0x1ed44ed8aa115ce) (w 0x105c3d687b10f66 0x318c4cb89511152 0xe841e183cf166e 0x10fc245409b8136))))) (q (q (q (q (w 0x20c06f44bb80e2 0x1dc5f34611813a 0x2d404f80d49647 0x251c63d892e97cf) (w 0xfa61f48722989b 0x318e02e813302fd 0x31ee1178c7b10a1 0x323261ec1391879)) (q (w 0x1a9415281f90422 0x32364ad809b065a 0x323e2fd86a90e3d 0x17345b0816b1169) (w 0x1bfc1958c8f0b7e 0xa9c13c8c5c9933 0x31762ca87d306ea 0x315462c83e70f25))) (q (q (w 0xcac64c892298ab 0x20bc50b882513f6 0x15aa62cc6470e06 0x160c2df854f13ca) (w 0x279629d85fd0bf6 0x19e44d286870d59 0x17f44f285950df6 0x17344608c4d18aa)) (q (w 0x269c6478c7f0b92 0x1bac627895d11c6 0xcb438486a5054a 0x1dac191831b0656) (w 0x285c41289fb1062 0x1c0c416881b105e 0x31742fe4c4f8c8e 0x24ac0d98c5518ae)))) (q (q (q (w 0x17242e688bd166a 0xc6c18b8c8f18fe 0x20c43b5874f0646 0x20bc50b882513f6) (w 0x2374381882d1036 0xcac4a1899512b2 0xa9462789910f4a 0x191c04d832d0d4a)) (q (w 0x27923d2cc8d12b6 0x17ec2e688b30dfe 0x1c7c2e68c6e91bb 0x31ec46e86a90dd6) (w 0x20944fd832d18b2 0x20c43b5882f142e 0x31ba46ec6470e06 0xec24acc32d0dd6))) (q (q (w 0x38a4cac5cd1686 0xcac46e899512b2 0x20bc50b882513f6 0x323a46ec6470e06) (w 0x4d41bb49598b9a 0x8bc4ac88bc932b 0x1e9446e894310b6 0x26c195832d191a)) (q (w 0x20bc50b882513f6 0x1e964ad86470e06 0x31044f286fb1291 0x24ec191831b18aa) (w 0x3164195894b11a6 0xf0c1e78943166e 0x27ec50b895b0f4a 0x2094417876b1542)))))) (q (q (q (q (q (w 0xcac32387031062 0xfb41bb47a58136 0x2e442b6485b826a 0x42c08f896702da) (w 0xf0c37f835506d2 0x5a451a48d38a76 0x1124085896711bb 0x24ee29d854d0a9e)) (q (w 0x6cc0bf80f5101d 0x9e422e480f8302 0x1f241ba8c410f42 0x1d843b389db1542) (w 0x24ec4bd8071101e 0x12743dc879107ce 0x16fc2e487d30f46 0x17f42fd85830b2a))) (q (q (w 0x265c4b289bb11de 0xa9c40747a198fe 0x1d3c3b583e706ea 0x315462388430f26) (w 0x23224a5c3230636 0x17ec3d089598b9a 0xc8c18d8c7f1296 0x1e864b289bb11de)) (q (w 0x154c2b885b318e9 0x5fc21d80ef0256 0x25ec038848b0302 0x5fa4a5c53b151e) (w 0x232409a8737054e 0x26d437d8c211296 0x27ec56a8c4118aa 0x1fec3a7876b1542)))) (q (q (q (w 0xc8c18d88030ff2 0x27964b289bb11de 0x28d61e1823b014d 0x191c4cb89e50f41) (w 0x234c49b83c314a6 0x262c29d8a351152 0xcb4433899718d6 0x1a9404d832b12a2)) (q (w 0x153a04dc7a5054a 0xbc22647a181de 0x4740eb85530996 0x234e2f285688f4b) (w 0x259a4f2c09b15ed 0x26b251ac6111646 0x30864e28a538de2 0x226204dc09b13ca))) (q (q (w 0x5a44b349e58b46 0x5b45c54c4f82c6 0xbe417d87209717 0xbe417d872498ab) (w 0x3166077818098af 0x1740bf803d055d 0x22ea62ec7810ed6 0x282c2144c7b9926)) (q (w 0x29a647c67d191b 0x42053c9890a76 0x9b43a987d508e2 0xbcc36986dd0b72) (w 0x19f404f87150e36 0x236c4c383d51416 0x1cac649842910b2 0x31ec0538aeb04aa))))) (q (q (q (q (w 0x307436640a78786 0x14543c487de8ea7 0x1bec23485668a2b 0x30761aa83688fbf) (w 0xde25d9c3fd1765 0x1dac3a7817f054e 0x1e663cc849c854f 0xbe617c82f706f5)) (q (w 0xdba001c00301fd 0xfc30d40ff84be 0xbec17b861898f7 0x19407d81809933) (w 0x136c27086169937 0xf0c1e088aa89b7 0x32761e18c1c89c3 0x20c263dc03d18f5))) (q (q (w 0x13ec3e94c9f8ed6 0x328e1e18b169943 0x24e4491872b1269 0x3cc0788598994b) (w 0x1f4c3c78b090fea 0x32a633e8a0a994f 0x1c5a647cc8f0e35 0x32ae1e1836d0dbe)) (q (w 0x1c8a656c6690e3d 0x327c3814caf87b6 0x32c629d8552993f 0xf64208839303b9) (w 0x7766318b090f1a 0x1c42444393829a 0x17ec26b871e87b3 0xf6c2084c638b92)))) (q (q (q (w 0x1d7629d875c9967 0x17ea001c0e10005 0x12742e581dd09b2 0x77610e8743029a) (w 0x60226cc0350865 0x143424545cb80e2 0x32de3ae88a2996b 0x1bac2c785971306)) (q (w 0x42c3e04cb98b06 0x28042a7846b1977 0x77265ec53b0ada 0x1c40c080e101ea) (w 0x269c0958cbd12e2 0x24bc37f895d11c6 0x14ec3d0817a83bb 0x1dd427d87888f43))) (q (q (w 0x31744b882670912 0x32f4000805d007e 0x16543d0812b03ba 0x285c64988a30b12) (w 0x1edc3b587730f96 0xc843818831105e 0x25744d383610632 0x77649786ff0b06)) (q (w 0x1c6c133c67d04dd 0x328c64e872b0062 0x24bc0ee89470786 0x203a0eec583054a) (w 0x1f4c24e8b0900ca 0x1e840d98c630272 0x20bc3b589fb142e 0x16543818831104a))))))))) (q (q (q (q (q (q (q (q (w 0x77464988a30b12 0x160c4ae88e3134e 0x317464381808367 0x2cea0eec76b00ba) (w 0x6cc4ad477580ba 0x32a462f41b3935e 0xf3c59dc72b0e36 0x228c4a388c110be)) (q (w 0x84410e82050436 0x32e44d781b303f2 0x26ac4d488e50b06 0x260a0d9c09b0dd6) (w 0x28044b84c5d96c2 0x5940bf87c100e2 0x317429d812b02da 0x317e4c1876b0dfe))) (q (q (w 0x60413d801f055d 0x1d0437d8065134a 0x238c095812f18ba 0x1e44153877512ba) (w 0x1dac3c088e3134e 0x26bc64988a2990f 0xf5c20883a7074a 0x260c62f892f190e)) (q (w 0x1edc1908319043a 0x16fc37687031062 0x1c0c4178a170bee 0x17342fb4c5f843a) (w 0x2304381882f142e 0x1bec2b84c87989a 0x9ec3e089a508ea 0x7c45182af15d6)))) (q (q (q (w 0x640328181101e 0x1dd44ae88e30e86 0x4d4460812f0256 0x1404221861a803f) (w 0x26942e1827b093a 0x7c3e18c5d0df6 0x14ec4ae89a70256 0x13542df87751306)) (q (w 0x17dc2fe82a7003f 0x1dac3c08aa1142e 0x1c0c4188825105e 0x1f02153cc5f190e) (w 0x317600580150022 0x27ec45180a715ed 0x7e410882050436 0xa9438182a7104a))) (q (q (w 0x6cc62f8947062e 0x29e37686eb0136 0x6ce13180650565 0xa153c53b1451) (w 0xac40bf8181007a 0x327c0bd425384a6 0x60459c82b298bf 0x321e3e5882e9673)) (q (w 0x60415980ef01fd 0x14ec08e855281ff 0x1cac1a88c8e9973 0x23644bb88571172) (w 0x13624bbc97d12f2 0x2a7438144d984ae 0x5ac1c6497d882e 0x323e2df8568953b))))) (q (q (q (q (w 0x3fe3b5878101fd 0x1c8a4a6c94d1885 0x131c2de4c438b92 0x71c06d4cbf8aa2) (w 0x442f2852103e2 0x13da0e3c169016a 0x2f4290869708de 0x4ac65e4cc18bca)) (q (w 0x5421a47a18f42 0xab416c8b449987 0x3fc1c6806504e6 0x230437f835502d6) (w 0xf841f283e3125e 0x1e0420a83d50722 0x1c0c1d088310f6e 0xd844a3821d12fa))) (q (q (w 0x1bac47189a7014e 0x2d1640a8460855b 0xac4407872104f6 0x1e844b8807118c2) (w 0x1dac4ae88e3196e 0x32344604cb78f02 0x17dc28485cd18de 0x31c424e858d0bfa)) (q (w 0xcec65b89831902 0x1c1c63182d305ea 0x1c6c38b867d0da6 0x238c4d389a911ca) (w 0x24bc4d5872b12ba 0x1e043b583c30ebe 0x217c6378c889903 0x3bc038806b12e2)))) (q (q (q (w 0x151400f817b02fe 0x24bc4128aa111ca 0x20c43c0876b0ebe 0xbca00fc8c109f2) (w 0x282c451809f0cfa 0xd442148c3b01f2 0x12c442f8c6f0a8e 0x260c638849d0a12)) (q (w 0x170c2e688c1003e 0x17f42fb84f909aa 0x1d7c4978c810b06 0x1ba44d783c30e56) (w 0x238c4d389a911ca 0x20c43c0876b12ba 0x20944fd88270e92 0x26ac381882f142e))) (q (q (w 0x184459187c0803f 0x2cec4d745478a66 0xf044d488e50dd2 0x814460821b10be) (w 0x7c0fc82111146 0x2c3e047499356 0x26a42d185b5038e 0x26943a48cc112b6)) (q (w 0x25c403882b104f6 0x2bac62683510a8e 0x86c45188c110be 0x7c0fc8211040a) (w 0x102438188310f02 0x29c37589ab055a 0x13e424b401f8136 0x1fec2df80450bf6)))))) (q (q (q (q (q (w 0x153c2b380e50866 0x32f42a687651402 0x256c472853b0f42 0x269423486fb0c5a) (w 0x7c32588550c7e 0x17dc4e5817e814f 0x159c2b685bf0256 0x14cc42f42ad8a76)) (q (w 0xab402c806b092e 0x18b4053858312b6 0x269423486fb17c2 0x7c42a864b0c7e) (w 0x10a465486d0814f 0x2bac1a88546855b 0x228c4a388c110be 0x84410e82050436))) (q (q (w 0x215432580a703f2 0x127200fc01f17c2 0x384001874318fe 0xe9e1d38cb2814f) (w 0x151e18c83210f21 0x1d2608e83cf06dd 0x1d7e34c82970c45 0x10923d0c3f50849)) (q (w 0x7c2b9482787ee 0x17ec56b848a803f 0x2c8e1118a3495af 0x2cee20a8ac90561) (w 0x1dac3c0826504a5 0x2c644018441087e 0x28da129c0710bfa 0x1d74454426598e6)))) (q (q (q (w 0x160c2c785971316 0x30ee00f8a528b1f 0x313637f8b8b0ad5 0xd640858b2917fd) (w 0x5a44ac4bff9402 0x2ffc4b3846b0ad2 0x14ec50088f10b7e 0x11ac0b6856c92b3)) (q (w 0x118c5a64c818dfe 0x2e242a785510afa 0x259c0b2810b01da 0x28041aa8c4d1902) (w 0x1edc208457d8a76 0x1f341ed83a5169b 0x11442ca848914c2 0x14ec64985711152))) (q (q (w 0x31364b289bb11de 0x3134644c6f51315 0x19344a883190642 0x31364bd8071135a) (w 0x3fe3db8c2301fd 0x11444c5853b0ae1 0x3fc3e684890976 0x26b432685f1189a)) (q (w 0x25442df897b00e2 0x17f2611c5c30b92 0x9f430d4ad995b2 0x11bc4da80f50e86) (w 0x32c42d985a11132 0x121c07780e10876 0x1d9456a817f0302 0x10443d687b11542))))) (q (q (q (q (w 0xf6c64988a9074a 0x2b64280849d14c2 0x23bc29d857108a2 0x26b432689651376) (w 0x3136190831900e2 0xf6c1f183ab0f21 0x29a646c415082e 0x5fc0c082b1007a)) (q (w 0x32343d8876515ce 0x121c64984411152 0x14043e688030f46 0x15c412980ff08a2) (w 0x32242a2853b189a 0x1734464816b1846 0xd842df85c90b86 0x25444b289bb11de))) (q (q (w 0x26b43268c3b138a 0x24dc37f897b00e2 0x1042053c01f132e 0x1664129c3a5143a) (w 0x1e2453087f307b6 0x308e2c48818943b 0x313625984fb143a 0x10ec3b58c591961)) (q (w 0x32a62fd8ad71006 0x26ec4778545189a 0x26b432689c512ca 0x1c418c83210b06) (w 0x329a626c95112f6 0x1dac0ee81811936 0x326c42187229937 0xf3c27d8a6107b6)))) (q (q (q (w 0x161421f88a915ae 0x31344c5858d0b22 0x26ec47783190642 0x26b432689c512ca) (w 0x25441aa897b00e2 0xac401e8ca68b1b 0x2b9c0bf81810366 0x166464687b10eca)) (q (w 0x19343c487a30fe6 0x1514611878980e2 0x27144b289bb11de 0x12cc27d8c89135a) (w 0x163407f88030bf6 0x25ec03889ad0c9a 0x137c058458d92a2 0xfc39c83930eaa))) (q (q (w 0x193458c8ad90882 0x60407087730f6e 0x17dc401876b02fe 0x32bc530439380e2) (w 0x7540c987ce8eab 0xf3c2db836d1826 0xa5c30d89b48327 0x9cc0ee803f15ca)) (q (w 0xf541f2838d029a 0x25944de88ef11e2 0xd544cb86ff0c9a 0x604070812b126e) (w 0x386038876b02fe 0x38420881b10f9d 0x60455087b701ea 0x3222070c0710ed6))))))) (q (q (q (q (q (q (w 0x1d5407088a90326 0x3bc1c984fb0a02 0x60419483190642 0x1fe43b580ff13f6) (w 0x29c2c685f71006 0x23bc152893706aa 0x25444cb89651376 0x26b43268c3b138a)) (q (w 0x29e00f897b00e2 0xe943b287b10821 0x127453080e1901e 0x3bc59641938b2a) (w 0x88c4c58c2b0976 0x64c45483cf1926 0xca418c832110ce 0x25944dd88ef054a))) (q (q (w 0x1c44d6864d12a2 0x12dc3c441938b06 0x3fc3e684bb0916 0x26ec47785f10326) (w 0x26b432689c512ca 0x17244a883e100e2 0x64e2e688c90b86 0x1dac3e98c770e75)) (q (w 0x200c220843d0e9e 0x1c432685fd1632 0x22a46498c888363 0xc641908a6101c2) (w 0x127403889ad11de 0x31e2070c9651376 0x1eb43d889db15ce 0x140424e80e1082a)))) (q (q (q (w 0x17242e181930362 0x27144b289bb11de 0x25441f089ad0c9a 0x32a421f898a81c3) (w 0x1dac638419395ae 0x1d5424e8a1d1086 0x262a0eec3210632 0x7742c285891032)) (q (w 0x27144b289bb11de 0x276c57387a683bb 0x210c3d687b1188a 0x13ec0ee80ff082a) (w 0x23bc2c181930966 0x26b432689651376 0x3844a883e100e2 0x64e4fd8a3681ff))) (q (q (w 0x29c07080ff04c9 0x30ec4a8899712f6 0x27540c040a7803e 0x24dc2be8c8881c3) (w 0x7c4cb80ff935a 0x256464441dd814e 0x31d449d4393854a 0x76c0db84108afb)) (q (w 0x1d843b2876f0f62 0x15f4464813502f6 0x14ec2c1854f01de 0x32445e488a904ca) (w 0xe4c64483e10a76 0x27144d680a703ba 0x7c4a889971876 0x313c63a8568814f))))) (q (q (q (q (w 0x7764ed8376836f 0xe4e20a82658f5a 0x122a2bec62b17b5 0x1e922c2c7670f92) (w 0x16361e0823b0b6a 0x121a2f8c46f0c55 0x15c458484510882 0x1cee095812f0272)) (q (w 0x17f40d88c611005 0x30723c4c0710c9a 0xde23d3c3c1023a 0x1d9c4ed87c90e76) (w 0x1f4c24e880f0ec2 0x89413988a90b2a 0x30c34d8429062a 0x282c16988990676))) (q (q (w 0x1b4c36e87070e0a 0x1c6c38b867b0cfa 0x26ec47788f10b06 0x1c43268965137a) (w 0x1dd422e473b8e56 0x1dac5508c3f0f72 0x200c3fc871d0fa6 0x2c642fe81b1087a)) (q (w 0x1724038864d15b2 0x201415741b18b86 0x26ec47781b08fe7 0x232463e873b12ca) (w 0x16fc2e485c30b9a 0x25ec61d89c50786 0x265c04d89c1014e 0x159a0d8c01f135a)))) (q (q (q (w 0x1b4c36e86630c3e 0x19f438a86d10d9a 0x219c11784291416 0xc5c0d884f90a1a) (w 0x265c4de88f1054a 0x271439583c312f6 0x26c4e080a71876 0x7c2e688c90b7e)) (q (w 0x26ec47787888363 0x17244bd89ad12ca 0x210c3a9461f8b86 0xf545058b330cfa) (w 0x12741a8822f0852 0x13e4286850110ce 0x31f439d81b10c3e 0x17242e185cd1192))) (q (q (w 0x26ec47788f10b7e 0x19344cb8965137a 0x1cac1e189ad12f6 0x27040538c3b138a) (w 0xe220d8c09b003e 0x1e0c15782731726 0x3bc12f81810ece 0x1bfc1aa8c9d1946)) (q (w 0x894454461f8786 0x282c39d84290b12 0x19ec44c84d118ea 0x19f4169833b0e0a) (w 0x160c38b87070e36 0x1cee47889bd0e56 0xfb409a8a2d02fd 0x1c44cb873b1192)))))) (q (q (q (q (q (w 0x97c13d82ae8e77 0x1b6437d836d136a 0x11444c588c91296 0x122425d80ef026a) (w 0x1e0456a818102fe 0x17d440187fb0ed6 0x5fa25dc0710c9a 0xfb409a875393be)) (q (w 0x22a421f8c2e8f13 0x22642d985b91316 0x1b3438286630d2e 0x19f438a871b0da2) (w 0x232411784291416 0x143443383510f12 0x24dc39d84bb09f2 0xf0c39581b10c3e))) (q (q (w 0x19340388c3b138a 0x26f447882a512f6 0x7c4e08997135a 0x31f20d8c0a70136) (w 0x1c1444c44bb8b9a 0x282c33e80a30e2a 0x23c44e2872b0852 0x1bc41178351137a)) (q (w 0x37405d80bd163e 0xd44299822f01be 0x23c402c806b10ce 0x16e64e089ad137a) (w 0x110c13187f30c35 0x9ec09781390e86 0x118c28c84f68c3f 0xb4c44c869b0186)))) (q (q (q (w 0x19ec33e87070e0a 0x26f4478871b0e2e 0x1e265478c888e77 0x30fa3f9c5cd1192) (w 0x276c550837b0e3a 0x201613d817f0ec2 0x1f4c24e87b90c3d 0x30fc38e83748c3f)) (q (w 0x200c3fc874f1542 0x10a2407c27b0bfa 0x219c40cc351045e 0x201430f880f0a12) (w 0x1c544da867d1416 0x160c3f986d30df6 0x27141e1872b0e76 0x26ec47788f10de2))) (q (q (w 0x16fc23f8965137a 0x270425d85c30b92 0x12ee2e688c9132e 0xd44299822f0559) (w 0x1e244e242ad8e56 0x18d44da86fb0de2 0x173446485b90976 0x26c00f8997135a)) (q (w 0x271225dc1b1014e 0x187e39585b98de2 0x1f7a39dc9c1135a 0x20dc4b347898a76) (w 0x1c5c33e810b0e0a 0x32444de871b0a9e 0x1c54133836c8fbf 0x124436986d90a96))))) (q (q (q (q (w 0x168444c84630ace 0x27141e18bc90fbe 0x14ec500873b0de2 0xd4402c89ad054a) (w 0x270403588670a66 0x29c4cb89ad1912 0x1cee0d8809b003e 0x1d660ef87590161)) (q (w 0x18d44da87891911 0x4ac22885688fe7 0x1dac550817f0c36 0x2712402c8030ff2) (w 0x203e39585f70b1e 0x22622c7c58f0bed 0x1b4c382856708c6 0x5fc4ee87369277))) (q (q (w 0x6dc09588c90e6f 0x168444c84630ad2 0xf0c5e4893b0e2e 0x2014407858f138a) (w 0x28043c489b504f6 0x1adc38a47898a76 0x1cde09a87368d6f 0x27044cb87891911)) (q (w 0x26b407f873b0fe6 0x29c04d801f132e 0x125a39dc4bb0362 0x19f4055478988d2) (w 0x13cc27a86cd01b2 0x1f7c63a85a10bd2 0x27141e18bc91922 0x14ec500861f0de2)))) (q (q (q (w 0x14cc1a889970bde 0x16439d89ad1912 0x27040358867014e 0x29e0d8809b003e) (w 0x23243b083ed03b9 0x15b40958c4f02fe 0x11a437d853b1402 0x2d5c2c741dd9912)) (q (w 0x2f242a889c501de 0x31d4644853b088a 0x26d413d87371192 0x3fc4d680a703ba) (w 0x265c0d884bb0e76 0x2b744f140a7803e 0x1e942c689e481ff 0x36a0d8c3c10a76))) (q (q (w 0x2f429084a5013a 0x6c42c685a3038e 0x26f4478853b0f4a 0x32241a88aeb0782) (w 0x14cc51a41b1935a 0x219c57583510362 0x86c45489511192 0x7e4108821d040a)) (q (w 0x7c4cb89c1014e 0x131c226401f8136 0x42c04dc54f0aa2 0x31cc39140a7800e) (w 0x71e34c86288363 0x1c520eec0e10829 0x12ee1698ae50cfa 0x15ac2b3805302dd)))))))) (q (q (q (q (q (q (q (w 0x163e005844c8b1b 0x187e2a78551098e 0x276c39bc3e106ed 0x1f7e3a7880c8e77) (w 0x1fce2e485c30f45 0x20162e485c30fa5 0x17da407c74f06e9 0x1bd44c4493b9446)) (q (w 0xd1c19d82d29297 0x25662868ad6868f 0x262612d825706cd 0x17ea3dec7bd08b9) (w 0x27760c089d59396 0x278e08e811f002d 0x108a4f2c3c106dd 0x10b250ec9fb15e6))) (q (q (w 0x11ac6614a2386a2 0xcf406d4a3588c6 0x2b660858434951f 0x2802579cb210bf1) (w 0x1dc24b4b2d8a76 0x278e08589e29667 0x10d412d8afb0959 0xc3414e4afb8872)) (q (w 0x2cc25abc6270c42 0x14cc24b4b318eca 0x19bc3074b9380ee 0x125c015848e8c1f) (w 0x2f6e227848e8cdf 0x2a4a1c9c3e10725 0x42c2a84c2387c2 0x252e4a589aa985f)))) (q (q (q (w 0x2b12613cc2706d1 0x9ec620880d0e9e 0x111c29384909877 0xcac6114c4d8106) (w 0x313e2a184369847 0x31862fb8a190e3d 0x36a638c44f0921 0x2ee2639c33d0176)) (q (w 0xee41b44bb987fa 0x4d445e4c75823a 0x309c133836698f3 0x99e36986d90e2a) (w 0x1172274c4e90d41 0x1b465a4c8d8f86 0x4d41ef83769927 0x32c6264844c9937))) (q (q (w 0x17ea659c4510909 0x10422144db89b6 0x135c2698616996b 0x36a26dc4db196f) (w 0x105a65ec0dd004a 0x285c4174cc1864a 0x86c28685fa9987 0x37401280aa998b)) (q (w 0x145c3054cc781b6 0x7c418780c49993 0x13c423e40c583e6 0x100416784049997) (w 0x1016276847c8803 0x333604381130321 0x2a5a667c72d1799 0x1ca43894a978bfe))))) (q (q (q (q (w 0x334e2d4855499a3 0xedc60583471835 0x1bf45f14bb7976e 0x1f1e22a87c697c7) (w 0x2f2a515c1591455 0x11c0c64bcb808e 0x2ab42fb4cd58712 0x336666185fa99af)) (q (w 0x336e47f86431209 0x2eda66ec2950705 0x1fc0c84bb78e56 0x338603d843699bf) (w 0x338e2b584ed08f1 0x8a4672c155031d 0x18f44804ce780e6 0x99c6194ce991f6))) (q (q (w 0x33ae2c18cd684cf 0x642676c03504dd 0x9ba677c18b008a 0x2ca41374cf18892) (w 0x33d6327890499e7 0x43467bc07f030d 0x5840b387aa99f3 0x33f629d856c99f7)) (q (w 0x1eaa67fccf10aa9 0x157a3d5c11f0216 0x9cc1c14d0188aa 0x34162c181b09a07) (w 0x1d0a683c13d0ab5 0x12742ad81310276 0x114c53484e29a13 0x185a271c9d90d1a)))) (q (q (q (w 0x1f1a534c55f1442 0x33fc1b547c780da 0x342e18182a099ff 0x1c6a686c7c50911) (w 0x14bc3684d0f8b52 0xe0c02681f69a23 0x156c5678b7c809b 0x344e5bf8720959f)) (q (w 0x15725dfc247177d 0xcc2a74d15827a 0xd6426c4d178a9a 0x154c68cc36f06d2) (w 0x34761ef84149a37 0x347e2e283e113e5 0x2c1a690c22d0c0d 0x14bc3014d238412))) (q (q (w 0x46c22485549a4b 0x34545dd87029a4f 0x1ca429a86089a53 0x34b623286209a57) (w 0x2d9a697c8410e45 0x145c3024b678bba 0x1bec2b64d318bba 0x34d6115818a9a67)) (q (w 0x28a269bc0910319 0xf2438b4a298df6 0x34ee2db87189a73 0x34f641289d91a29) (w 0x19ec5edc66f17b5 0x37269fcd110a5e 0x147c3054d418476 0x15ac276856c9a87)))))) (q (q (q (q (q (w 0x2b061148ac09a8b 0x351e114808b030d 0x35262a784c70aa1 0x104265fccbf0a9d) (w 0x82c2fb4d4b84ca 0x353e19484149a9b 0x27a26a8c13d0ac1 0x14c2b54d5387c2)) (q (w 0x13243354d558ace 0x356623885689aaf 0x82c20a4d5b82d2 0x5a42b84d5d87be) (w 0x358633d844c9abf 0x1d326b1c06d02fd 0x10c4565474d84f6 0x359e2e28a369acb))) (q (q (w 0x1554372870f06d1 0x25926b4c117179e 0x1d3c39b4d6b8eda 0x35be29d8bc89adb) (w 0x34ba6b8c21b160d 0x15c23b8c1db0ee2 0x44453f4d2f88e2 0x35ce36e871694ff)) (q (w 0x125a6bac8250e05 0x1b746aa4d7780aa 0x2f5c38d4d798da6 0x1cb4122860697af) (w 0x35f610784109af7 0x10426bfc5df11b9 0x360e1ef8d818406 0x40c1ac854301d9)))) (q (q (q (w 0x5746ac4d8582a6 0x361e3968a6c9ab3 0x130c2a686dd0e25 0x8b42f64d89897e) (w 0x2e7e3178b9e9b17 0x3636197850f0d61 0x1c826c7c32b0d61 0x286c3924d9187c2)) (q (w 0x365604888769b27 0x365e29680a101bd 0x125a6ccc2a50cc5 0x85c2084d9b88ca) (w 0x367e27384909b3b 0x159a6d0c5c70bed 0x16f4253857708f2 0xa4c15e4da39a92))) (q (q (w 0x369e08b8a6e9b4b 0xaf26d4c5410ad5 0x1ec0c74dab8522 0x33526d7c15b1b5b) (w 0x29441c64cd582b6 0x36ce27c86089b63 0x15326dac5770bd1 0xa441c44db78b52)) (q (w 0x36ee08b836a9b73 0x36f601580330319 0x10326dfc1171939 0x2440c7440d8652) (w 0x36566ca818c9b83 0x113a0d1c1a3073d 0x370e247866f0992 0x4400580150fa9))))) (q (q (q (q (w 0x44c3ea4987930e 0x11d46274dc58206 0x313e37d85690ad6 0x29126e3c3070d41) (w 0xcdc15f4a458666 0x1bf41c24dc9851a 0x13bc024847c9b97 0x113a6e6c48f0932)) (q (w 0xa9a6e7c0330a96 0xf3c44b42a78df6 0x186c17e82829ba3 0x82c42442838c2e) (w 0x8745664dd3843e 0x37563278702959b 0x2c00880150fe1 0xe6c0d54885910a))) (q (q (w 0x145c29180108737 0x276c09e83769baf 0x376e1cb82d29bb3 0x377601880270571) (w 0x15a26efc1131651 0x169c5184de182be 0x378e269845e9463 0x156a6f2c5c50ab5)) (q (w 0x2bbe0a4879f15de 0x210c4f449f993f2 0x27ec5b64de78e9e 0x157a6f5c7ad1bd3) (w 0x288622a8a811442 0xb8415c4ded8b9a 0x1c422a873c9bdf 0x1ac19481dc8e7b)))) (q (q (q (w 0x257e08f895e83bb 0x238a531c16d14c5 0x2fe2471c8ef0dd6 0x1ee440848ef826e) (w 0x37ce2e2871e9be3 0x369a6fac06b0301 0x1b941b54df78b52 0x16b433587149bf3)) (q (w 0x2bc6578855a9bf7 0x2b761f08add0e41 0x71a61ac4511869 0x45c5b241c7851a) (w 0x14fc5ff4dfd848a 0x188c277847697ff 0x56c03c81869bff 0x37fe6ff88f89c03))) (q (q (w 0x189a6d0c2051b41 0x19aa701c29308da 0x17ca267c4cf05e2 0x1b742a94e058b8a) (w 0x382619a8b7a9c0f 0x35cc55a4e0b8116 0x139c3064e0d8b52 0x38461f284109c1f)) (q (w 0x19aa709c12b0ab5 0x2140c842e585ca 0x19ec29486d09c2b 0x2f5e2d68bd69c2f) (w 0x2a1270cc53b1569 0xc5c3644e1b8792 0x387e5bf8b7c9c3b 0x37126e7c4c71b9d))))))) (q (q (q (q (q (q (w 0x1cac70d4dc5822e 0x3886318861a9c37 0x36225dcc6fd1771 0x1bfc5314d898982) (w 0x372632c8dc894c7 0x20ca0e3c659038d 0x18ec62048338b42 0x2ffe0098bfe9883)) (q (w 0x2fda49ec0051279 0x199c33c4bf7822e 0x2efe3968bbe8cf3 0x307a0eec21903b9) (w 0x17542714c1f8da6 0x33fe5948cfe89c7 0x4a269fc7291a7d 0x17aa092c125000e))) (q (q (w 0x18a2094c5e7094e 0x30fa2f3c6250daa 0x14fc05345eb8c6a 0x189603e893c814f) (w 0x2692271c4fd09c5 0x219a314c63f0c96 0x218236ac907011e 0x259a49ec85f0c62)) (q (w 0x2e1a61fc90700fa 0x9a46514b8781ca 0x238c07a81be9c47 0xf3c5da8a78837f) (w 0x33a2712c5b7023a 0x133c0eb4bc7978e 0x19f41a486d0899f 0x1c142d28a7899d3)))) (q (q (q (w 0x29e630786e68b4b 0x1134713c4c90e35 0x38ae298860c9c53 0x38b622a81310ab9) (w 0xdd2717c9ef02f5 0x115430b4e318722 0x1f963f288249c67 0x1c0a71ac13d02f9)) (q (w 0xc1c2744bbd977a 0x31764d48c5c89d3 0x38de33e83cd0e35 0x49a71cc1310ab5) (w 0x2b6271dc00d000a 0x38f62a78ad9823e 0x62a66fc11319bd 0x36ea71fc1530206))) (q (q (w 0x642679c11719e6 0xa346d14e41848a 0x12ac5f782b9163e 0x63465f822b083e) (w 0x1400481911a2e 0xf0c1aa86d9010a 0x45c135836f0782 0x107e4af86e51402)) (q (w 0x26b25f7caf71389 0x368e5f786f115ee 0x12a421985bd0aa5 0x19244bc44a98942) (w 0x2bda721c9eb1356 0x1bac4b34e458786 0x52466b4e478f82 0x1bac49789911182))))) (q (q (q (q (w 0x26a437589bc9c93 0x392e5888e489353 0x524726c5d70ab5 0x3946375899a9c9f) (w 0xa2c15c4e539342 0x395e37489a29cab 0x39664d186e91341 0x1fe434289fb0761)) (q (w 0x7e420e85f9062a 0xec438a85b88763 0x171c33589c10a22 0x219c46489971572) (w 0x12c0288a4505a6 0x24dc120822b02ba 0x2d940c689bd135a 0x113421985830122))) (q (q (w 0x9a46a48551141a 0x1b7c372835906ae 0xda44c48c1d06de 0xf0c61043b1822e) (w 0xec620f8e530762 0x1e45228e5505a5 0xd6465f84a90956 0xecc1e0825b0dca)) (q (w 0xdbc1b583bf0786 0x392a254c41f022e 0x160c729822b03f2 0x6340ae8cef141a) (w 0x1b942a8843300f2 0x95c20f836906b2 0xec408b8c1d0952 0x107c72283b0883f)))) (q (q (q (w 0x144428689788763 0x12a67078606883f 0x12ae29485af0c11 0x33024deca1b16f9) (w 0xbb46ed4a1b8432 0x29340e881d3061e 0x1242b44a4d83e6 0x58c6274cbf808a)) (q (w 0x330600980070bbe 0x2e1241cc8390e49 0xdea6edc6fb08d2 0x1c7a707c3ed0292) (w 0x8c40f84e458b9e 0x393609b8e4c9c97 0x174609b85d10ab5 0x29823e1c7c308bd))) (q (q (w 0x395647185cf0baa 0x396e295851f0015 0x5fa72ec6e10aa5 0x17da72fc1370406) (w 0x2c4a730c5fb0966 0x238c13b4b1391c6 0x1cd6471873484ef 0x1d0a39cc8e30e71)) (q (w 0x238c584474391c6 0x1d0647187409613 0x1e4a3c8c8e30f21 0x238c3c6479391c6) (w 0x1cfe471873e8f1b 0x5323a3c8e30e8d 0x238c3aa414d91c6 0x29864718a608eab)))))) (q (q (q (q (q (w 0xb1a2a3c8e30a8d 0x238c65342c791c6 0xe4718002994f 0x342261ec8e31879) (w 0x13ec53048e391c6 0x36061f28d809a13 0x398e3a0877b0509 0x399649786311261)) (q (w 0x36d23c7c78f0fe9 0x20423fac56d09da 0x137422b84611612 0x29826dac9c91596) (w 0x156a733c515064a 0x22c15c4147828e 0x2d3c5a688429cd3 0x18bc3934b4d87ca))) (q (q (w 0x14943634b4f8d0e 0x1d0c24e4e6b8cf6 0x105c1eb85469cdb 0x7fc4354e6f8822) (w 0x1bfc0b2856a9ce3 0x131c7134e738a86 0x1c6c38285ba9c4f 0xa415d45bb8e2a)) (q (w 0x3dc44e4e75857e 0x91430640fd81fa 0x1e1e12c87869cef 0x15fc0d54e798bce) (w 0x114c2ac40eb81d6 0x4dc717457f8baa 0x189a73ec2031cf7 0x39fe37d829308ea)))) (q (q (q (w 0x271a740c2fb08c1 0x271e1ef8377147e 0x155251fc6fd1b71 0x154a6dcc449022a) (w 0x12423b4e83823e 0x2f3e3728bce9d0b 0x45c67783691a32 0x3a2623a8d5e9d0f)) (q (w 0x3a2e0c780e50321 0x33ca746c9fb13d1 0x11542414e8f9402 0x37f66fe83b09d23) (w 0x2f42749c13d0ea1 0x1d0c3e14bd180e2 0x3a5608681868f87 0xa7274bc1430ab5))) (q (q (w 0x1445cd4e9980a2 0xcc07384349737 0xe4e09e839281cf 0x347c2af4e9b843a) (w 0x10fc5864e9d8b8a 0x33ce1aa8cf29d3f 0x36da407c80f1061 0x14ec68b4ea18a76)) (q (w 0x1052752c5a91d47 0x2822753c3e50406 0xd541c24ea982ae 0x3ab60ac81869d57) (w 0xaf2757c9d91391 0x2b12758c08504d6 0x3ace418874f04f6 0x3ad61ea812b0719))))) (q (q (q (q (w 0x274a75bc21d0829 0xd9a75cc203026e 0x1c41594ebb8db2 0x3afe613826e9d7b) (w 0x11e2760ceb30e05 0x2f0c6f9405580aa 0x2f0e34385c5027a 0x26f2761c11706d1)) (q (w 0x1c92762c5c50a16 0x171409e83e1121a 0x3a7430a8ade9d8f 0x4f41f08ec70b8a) (w 0x3b2622a8b9e9d3b 0x37cc41e87e71391 0x142c7024df38b8a 0x3b2e088818a9c0b))) (q (q (w 0xaca49dc93b082d 0x19cc5304ecd84be 0x38420b4ecf8cea 0x11545688b7c81c3) (w 0x35462e28d5095a3 0x2d8637f816b16c1 0xaca010c0210005 0x2d4a768c2610642)) (q (w 0x2d4e29f835d02c2 0x9f613e845b1c41 0x140424584b70bf9 0x17c39c87969c43) (w 0x1c823cbc33100ce 0x134c2ac4ed387b6 0x3b5e03585129dab 0x1d0276cc68d0d61)))) (q (q (q (w 0x122a76dc18100ca 0xcac2074edd80e2 0x3b360388ecc881f 0x3b7e098813b0e85) (w 0x2df2770c68f0f19 0x27646834ee393f6 0x3b9e38188251dcb 0x1dda774c31f0f21)) (q (w 0x1e423a3c2850e8e 0x10aa775c3e307b6 0x2a846ba4eed87ee 0x64e0c988249aeb) (w 0x17ea777c877030d 0x21474a4ef183fe 0x3bd60a58b089de7 0x17ca4aac9550e05))) (q (q (w 0x8dc7654ef78a16 0x2d461ae8b509d97 0x209477cc9d91bc9 0x17409d817c9df7) (w 0x3bfe1d58eea9dfb 0x2a9a780c14b0e85 0x173c6574aa78e52 0x137438f4f03893a)) (q (w 0x378c2ac4f058ab2 0xf3c2d88c2a9bc7 0x37461e18dd09e0f 0x327465180310245) (w 0x3c2e03582b29e13 0x3c361e1872d1851 0x26ba787c6ad1371 0xdea788c92f193a)))))))))) (q (q (w 0x1aca789c7210c2a 0xf046154f15865e 0x43c5454f17821e 0xf0c396842c9e33) (w 0x31a61958c689e37 0x2faa78bc2371e2d 0x1b4c57a4beb9352 0xfd412c82d295eb)) (q (w 0x26a41c3838907e2 0x3c7e34c862a9e3b 0x15a790c3e70e45 0xc6c3c64f23816a) (w 0x2f7c4d5431b8646 0x26a448b892f11ca 0x647 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,815204864639705113),(16,207994783005536658841307095046),(17,124521868339641412000743429),(38,67102393575606632236368007),(42,1035941177416278183),(77,959382182773817476),(83,117111411613843),(98,549707643026093256057979797638),(112,19647258394216945212882952),(113,12885893184),(115,7342691439533838475398),(117,116010960257179),(126,954848886466486293),(127,170980568129567),(146,954862087519273109),(148,123160269340830),(163,1540282755445940231),(166,212945636025492529259076435972),(185,7896021713497137275014),(201,207264250601527),(209,75564874335441879278280851),(216,436900847075967008),(217,89464348029139843910148101),(219,7933018794881413316728),(223,14942159953224739758086),(227,9076883578782177681577),(238,2398355975300804935697),(297,3468280653921994932253),(298,1139531116677685405),(306,176475777458198),(307,9445872512247319142568),(311,94569275629700),(312,98967590576260),(314,1071984270166614182),(315,2150190453584585897409895756611588),(318,108203325431501441642864647),(321,886453928013460628651850924038),(322,10847144907794660253702),(323,10847144912193109417990),(334,819750800968704134),(335,1035927981531660455),(336,1035923583082487942),(337,1035927981531652230),(339,1040449725718405270),(342,42041724006838508032711102438137127057),(354,7084274891259944075280),(355,307041168527758110209454997532),(370,131957301805233),(371,76169411045732989051043988),(375,9445872513900076564684),(380,1396146124343336982),(397,14610330271413866733609),(401,77378373619186238809882676),(419,8892384591956164354210),(425,8855301951524280041616),(441,12214804534),(449,104465886920854),(453,2892073),(457,3210026233041032314905),(458,1878035133500973082),(461,981889732597473426),(467,1441220604597854240),(471,130305551278245),(472,8265100717857529208985),(474,8633945525139679756445),(476,8633927506343123763357),(478,9335106447525364908189),(482,15975024496765919461384),(488,23690199102),(489,72845455238512379174199438),(492,99135754491495030974652441),(500,210013029621791),(503,112163609419941),(511,549703412597448901392638066830),(512,105565935550622),(513,609137228573228533610041229460),(514,1035950524204638342),(518,96716463925156081215733777),(519,11806425149670295044137),(521,14130498728526183006240),(527,1080973868241920017),(535,11953940565911115702276),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,124804368744580),(545,12027664488512367419398),(550,112163609419908),(551,116561924366468),(558,12027736550504854511622),(559,12027736546106405347334),(560,13503521126143398363182),(571,963883583378350214),(572,1035941177416278150),(573,1035945575462789254),(574,1035945575865442438),(590,15053020595190753755202),(592,923326993851793540),(594,932334193106534532),(596,1153045214430617760),(597,77380144799411770892746909),(598,119860593524899),(605,5192923331761462141452026243301538),(606,129661279064764051601522700),(614,131957301944492),(615,72544293924463971663061140),(620,108312969494662),(621,108211847831768195266109472),(624,869298644079050780),(625,1860048774350102601),(628,131957436063921),(650,2271892346101135253292025345753104),(667,39881383643390443131807643919503704200),(675,14905446628855839596585),(692,122060220711062),(695,1013428127551529110),(697,14362288214),(698,1878052727834763290),(702,4990062090268625231845125685321767),(703,188022327468105),(706,10367538587771379154952),(710,609133602644441514852582883474),(711,8634058124478226432197),(722,1153060607526084765),(732,16912416869),(733,633901773380077451713015414940),(741,10330505466592283009044),(744,1540281106178498585),(755,1071984270166769830),(757,13208364209366676987945),(760,74357719596934553157623974),(775,1884387),(776,62871559003799854209179781),(783,70730204187254127261712532),(786,1040442026922156167),(788,126451958226985),(803,7584161833),(821,131957301805228),(822,131957435981998),(823,1044949476249747589),(828,307042076661112988414421516332),(833,1053947328648847525),(842,869295344739147911),(847,131957436235950),(848,131957436039342),(849,131407076245678),(859,77380587633869978248642737),(874,905298849701363728),(889,14228103288),(915,4058752127208505458726),(922,1751936540138848260),(923,170428664832022),(924,1769950938648330244),(925,227053513662486),(926,31133418915280303409061913),(927,1751958533056086060),(928,1823994134176776196),(929,1842008532686258180),(930,609137228241178122638452768916),(931,262474118076930293647676858374),(932,1139527815861141661),(933,1544791853705510950),(934,31133418915278655752429609),(935,3547447),(936,227052842434582),(937,2287643980713353723912),(938,63472786966907651102848931733105393708),(939,3318031),(940,556749474090244277097970156648469169831942),(941,3547409),(942,990910129817165981),(943,74357830281905344559374511),(945,27808430103891370167140360),(946,3449113),(948,3514649),(949,3547417),(950,991299),(951,3383583),(952,3468267126628559306774),(953,3547423),(954,10330424401798990340103),(956,3252519),(958,3350823),(960,3547433),(961,3481897),(963,8634116660276118233255),(964,8560329699926614810760),(965,14499618272979467206722),(966,1783483730447679532),(967,12876304794493026664514),(968,1819512527466643500),(969,1842030525603495980),(971,152458630924802334858062705820768063848457),(972,11252991316006586122306),(973,62870636653085369849487502),(974,3449143),(976,9445602263833748308143),(977,14942340130748496445506),(978,544758000333995134208894566557),(979,959372835784401053),(980,7674777890300112208007),(981,7859128219301800099880),(987,3547457),(988,3252551),(990,14462706768234515324934),(991,3318087),(992,80273342496868),(993,252563344724350999821138575364),(995,34155954825245761330159633),(996,3481929),(997,3514697),(999,1860038329325281306),(1000,900800198816596040),(1001,14610298737421724516418),(1002,954843394345042004),(1003,864771401797632064),(1004,1134987379439861884),(1005,1080944183911415920),(1006,819735405523927094),(1007,2941239),(1009,3579091739247999762464),(1010,207264250781766),(1011,3449175),(1013,23019241566),(1015,1035908187637710950),(1016,684627416702812184),(1017,14942340134597927993410),(1018,609134207402548785087855706262),(1019,1008886589873487968),(1023,194070111068215),(1024,810728206269186100),(1026,14610298741271156064322),(1027,3449191),(1028,3481959),(1031,207262103035942),(1033,657604719426961424),(1036,77380144655278989489987729),(1037,3481969),(1038,9445818456959444705440),(1041,8634116662475879710870),(1043,9445602263833748308127),(1044,3449209),(1045,118209782243481),(1049,139102919499976),(1050,53331683188767),(1051,38884340957047103400135936313234882695),(1052,34156213156235533949059120),(1053,7084373967159050666048),(1061,76472860084835697019748486),(1066,109959283810345),(1069,170427993546777),(1083,815249400364433545),(1090,981897982155882520),(1100,119860593524856),(1115,711649014467035166),(1129,968387732626989206),(1131,7268841412844082880644),(1134,999917328266420359),(1137,56826646987983072070380302455355416580),(1141,1396163717603188767),(1143,47833118138393),(1148,8560329705973257527465),(1158,210560637919254),(1170,9445872508401511735444),(1181,29319919527907518755242016),(1182,1035907087253446672),(1189,16107864176),(1190,981897982156210240),(1194,4464580475937247166496),(1195,8892344063958369771656),(1196,257520848090801437952241180680),(1197,1736825),(1199,959366238378991749),(1200,824258248953725061),(1201,1080962874736451636),(1203,80273342496888),(1204,1080963974248079414),(1205,7379386762146062336052),(1211,36557826843907597420134768808573517840),(1214,4464580475937112850464),(1219,981901280825409620),(1220,12617949347),(1226,1396149973036556313),(1236,235),(1246,4169428084752600662048),(1251,2398346975798534316054),(1252,1540287703718486089),(1253,2892057),(1254,99517413433477),(1255,1107989974220185750),(1256,210013029589023),(1257,28412966809682178847457288),(1258,1265564827913945120),(1259,12618009843414641926169),(1260,3383639),(1261,3383607),(1262,29319919473846178935898120),(1263,154485544902678),(1264,2287643980713353723924),(1265,959366236432547868),(1266,869294244891959444),(1267,10330568524683647590420),(1268,210014305050686),(1269,109959283875945),(1270,900819989153259574),(1271,154487692648470),(1272,3468379716618840883208),(1273,23019110462),(1274,138003474981012),(1275,9445872506202152935572),(1276,423386197889835039),(1277,3383679),(1278,5838921759),(1279,84627943612266493228793864),(1280,959382182841196677),(1281,1130520617948717189),(1282,194071185047614),(1283,1153060609405583580),(1284,1013397337601654920),(1285,8633945526239057166495),(1286,990909030104211609),(1287,279805582186631672750512930848),(1288,725145517147291678),(1289,9998612718994336612418),(1290,869283249036984350),(1291,3514721),(1292,3137889),(1293,11806208974138261053457),(1294,15237879902978077622366),(1295,64987179143083960426365063),(1296,31133566520765789206003734),(1297,9445818439364976574609),(1298,1445708813008764960),(1299,240188780329896536974230421536),(1300,1040449725517078678),(1301,9076811512392851906713),(1302,18858360894),(1303,1080990362527146085),(1304,1013427028241260745),(1305,29319919473864323226796064),(1306,579421832775745762476176982148),(1307,210013029670967),(1308,1008872844031746144),(1309,4169428067158266871840),(1310,495431697299800096),(1311,1040432131183288470),(1312,689132662241525788),(1313,135802303979668),(1314,8633945523490613698722),(1315,990909029768831124),(1316,1441187618577842208),(1317,9445818439364976648352),(1318,318541185977412686956187226029941211709588),(1319,9445818456959310438560),(1320,1441256888481480736),(1321,1024120),(1322,1040442026653720711),(1323,34156213174255431560249392),(1324,6715303975492518330420),(1325,689132664657707060),(1326,1153060608666992819),(1327,8855126288044705611828),(1328,262470492037476332793191841836),(1329,968374537145360519),(1330,103366241001619),(1331,117110606307475),(1332,33249297426092078395867158),(1333,7933005284632488460420),(1334,9445872513898734166197),(1335,120960709206164),(1336,8560185559446818193543),(1337,188029843783767),(1338,855784545856962695),(1339,7674552683927042113669),(1340,1126035162209599666),(1341,633901773306272447823716139170),(1342,1720437186975481918),(1343,1139527817807241369),(1344,13208332683068834390054),(1345,9445872508950931939516),(1346,9445872508949925167261),(1347,1080947481573662744),(1348,571989054014909715107240132740),(1349,1139511323186667668),(1350,855784546259771542),(1351,72845455265533976401526924),(1352,4058707070319363227680),(1353,423374103261872160),(1354,1860048775423967294),(1355,9335178524913900683425),(1356,127554691555464),(1357,108206793860793940805820520),(1358,74356870862035935812698271),(1359,1013428126947205270),(1360,3383655),(1361,116010759012502),(1362,9445872500154973159629),(1363,9335178533710127866013),(1364,77380587593332631719485609),(1365,227055460081686),(1366,194070111248406),(1367,3579091736498750619670),(1368,869294244422164616),(1369,968374537145335958),(1370,1139534415078768788),(1371,436896997979717654),(1372,8892235973167320187016),(1373,9445872482559699689625),(1374,1040445326731427912),(1375,292766964819214368),(1376,7416307274094698725521),(1377,1441249198342676540),(1378,170428664832038),(1379,1855518784765788192),(1380,2629929),(1381,188022998622278),(1382,711652310518341665),(1383,508963389050642454),(1384,508963389050642505),(1385,1441205211434975263),(1386,3449161),(1387,257520848090832965900827885576),(1388,7859209291242790887558),(1389,257520848090832965900962103304),(1390,170981440626743),(1391,51681207705638),(1392,5829855722268025618455),(1393,633901773306150846784882360480),(1394,9335106447525834768546),(1395,3449129),(1396,100617461989524),(1397,968373436358566035),(1398,9335160511064274591891),(1399,1400671166997651487),(1400,423386197419933718),(1401,13614134027244725207072),(1402,14094442976437827977310),(1403,2064505),(1404,1139511323186667653),(1405,5132058759699407531524040141357188),(1406,29319919527907518889558048),(1407,6491004971315210977273829407555616),(1408,279803768023161519357078847496),(1409,1950076232515354632),(1410,77379886400854259230040221),(1411,12987016787982039646225),(1412,1787965337157812228),(1413,1153027620096827559),(1414,99135643779503741924089881),(1415,10330361346455935041553),(1416,117658348167263),(1417,945820043848148902110520942636),(1418,7379454319985005109257),(1419,103366375415972),(1420,257520848017045989605989679112),(1421,99136086640987943144570948),(1422,99135754459968184181399577),(1423,8633945525140149616802),(1424,3023201),(1425,515043811359123902082040602744),(1426,16912449621),(1427,7379454324941129851014),(1428,99517749108884),(1429,2109568691251538281200733216997384),(1430,968391031363379333),(1431,900799097895395409),(1432,1265547233580154912),(1433,8560226109437932347527),(1434,7121289989798958989471),(1435,864776896871931929),(1436,257506036793989633953746812936),(1437,257511175503540295367743766536),(1438,436899747228860448),(1439,6715326459403781218327),(1440,10330505461644010881029),(1441,106389641590200916993515552),(1442,15053047628335000698926),(1443,1445673074249875464),(1444,19647258394216945212899336),(1445,10330505466592283009046),(1446,436884902009634847),(1447,4169428086951623770150),(1448,63475357754257671850197139),(1449,959367336615452819),(1450,7859137221553789517971),(1451,609136625549358428175966994566),(1452,62870046267194771252543621),(1453,9076870067985174544455),(1454,8302025743298779676831),(1455,66499000599473590939918484),(1456,999917329071923359),(1457,12618036865012607475737),(1458,905316444572688532),(1459,8302025743298712887456),(1460,118211795779732),(1461,11806208974138462412825),(1462,210012559908895),(1463,279796513545776008663348224020),(1464,89464347903039054343880729),(1465,89464679944432381115809817),(1466,1153060604975915181),(1467,7822122132367738052740),(1468,103366643851432),(1469,62870636662092569238446216),(1470,210014305050718),(1471,3137895),(1472,105565935476894),(1473,9076811512392852299974),(1474,1108009218089869510),(1475,1108003719121903763),(1476,118210789040275),(1477,968374535333118072),(1478,900799093062967305),(1479,9445818456959444811983),(1480,1107994922022486151),(1481,8892375589155761168519),(1482,7859263343234412232836),(1483,9445602264932722991264),(1484,15200626083974682902576),(1485,91819959591047),(1486,815249399827603589),(1487,1612350795918647366),(1488,633896029395829624506663829661),(1489,13577312604388730921008),(1490,9445872500153832251552),(1491,633898146528692006745246269599),(1492,9445746393866908729503),(1493,9445818456958974943392),(1494,1107986125592780823),(1495,87971199107205),(1496,846776246755106969),(1497,71937838568131166416920721),(1498,138001327235220),(1499,76473450475217251263070368),(1500,1040432131183337631),(1501,3088727),(1502,544992735825420310),(1503,76473192180267822683013265),(1504,75564874335441879278280861),(1505,4169428084752130695193),(1506,103366240837765),(1507,1035937876733272169),(1508,1139527817807634633),(1509,9076843046387410083975),(1510,77380587377131808972079252),(1511,959374484917608601),(1512,99139185693982980500168729),(1513,124806717800596),(1514,968391031027835033),(1515,9445872500153832145056),(1516,1067447680156934276),(1517,8560244127685135638726),(1518,1013430327111630998),(1519,633898146528692003997742284960),(1520,131949516365865),(1521,1040432131183132807),(1522,9445818439364506919072),(1523,435807185773826451725500874887),(1524,1107986125795221654),(1525,76473819180408546650243222),(1526,1040435979809628310),(1527,2064508),(1528,8191178623676855869590),(1529,9445602261084432236694),(1530,66497856797758229383905413),(1531,66498779207020608142491780),(1532,47833118138390),(1533,648584321401495593),(1534,9445872497403912102053),(1535,959377233696587923),(1536,8892371098750474584199),(1537,532369531816794499237045960839),(1538,1080943082117406761),(1539,633896030576466281221019943071),(1540,954848893111279751),(1541,9335106449725394895010),(1542,959382179284066437),(1543,77380587588825184137027737),(1544,1080973869852729385),(1545,11275640973),(1546,7379517371482253041727),(1547,12080586852),(1548,1474681),(1549,9445602261084499468448),(1550,103366375415956),(1551,14094443002827449352254),(1552,2064504),(1553,4169387534761150717984),(1554,7047444454062500708488),(1555,103366241173637),(1556,9445872497403912167592),(1557,66497856869820221669744788),(1558,99136086640987943144554504),(1559,959382182505652371),(1560,131957301805221),(1561,9445872512250808860853),(1562,9076766473643772076103),(1563,141303352131649),(1564,8633945523490613641361),(1565,4169432591648816554025),(1566,14647012062339038109700),(1567,7416248718502241697832),(1568,1612350795918270505),(1569,210013231112254),(1570,210013231210558),(1571,123314603042287727034376258),(1572,990909030104211589),(1573,64079746868077093224218708),(1574,923348437818286213),(1575,8523395679379461947524),(1576,111225344864159682825683021),(1577,1130538760830238870),(1578,25635987503),(1579,210013029539887),(1580,1261089811427696648),(1581,10330320812410021150725),(1582,119860593524836),(1583,4464580457792821968916),(1584,495449291633688608),(1585,1720568578212225056),(1586,11806425149670160670752),(1587,1736788),(1588,13577312603838974795817),(1589,983125),(1590,212),(1591,869283245479673872),(1592,64080743203954847623741572),(1593,72845455265533977341075596),(1594,70730019575680607756501149),(1595,1396149973036507155),(1596,7895918079571503816727),(1597,1612345848115683335),(1598,7932969245937045520414),(1599,1585320401255530525),(1600,968389382095954055),(1601,49187399129987718660769329979488239622),(1602,74356870952119471957000312),(1603,3088713),(1604,14228062309),(1605,1153060607593251003),(1606,15053002578593220976646),(1607,118210788769887),(1608,1139527817807437981),(1609,99135754568056224505602065),(1610,97318054699140),(1611,887303695062114436),(1612,1612345848115896367),(1613,1396151622303997977),(1614,1139516820879220884),(1615,18858582120),(1616,980480551227314684194674253890),(1617,1139516820879220900),(1618,9482446177196128600118),(1619,168797668150216573936684183442075429158916),(1620,299484210213223333887750577621363996172296),(1621,77380587498735597255950484),(1622,25636462686),(1623,210013029670971),(1624,130305551278212),(1625,12101960372664677203976),(1626,12027664488512367419431),(1627,1612345848116158543),(1628,8117535783463230546077),(1629,7859128208855432986724),(1630,7674638256168252850309),(1631,122060220211335),(1632,1040455223410417811),(1633,3088737),(1634,12986944728737324933137),(1635,515044718053547161499015979150),(1636,9445746397715132653728),(1637,1035945575395221638),(1638,905323041642455173),(1639,76472859994752709356159124),(1640,9335178533710866424028),(1641,1139534415078654100),(1642,9076622340863711936647),(1643,3579091739247999451158),(1644,1697910392141512736),(1645,1080956277666684968),(1646,855784546259615879),(1647,815239503753126021),(1648,63778253305456582278062212),(1649,609136020496080754009288392838),(1650,720663361822457991),(1651,87421443252359),(1652,77380587593332631719485585),(1653,8153897781426361991190),(1654,108313439436965),(1655,87971199090823),(1656,7859218307238809895077),(1657,7859137233649155645572),(1658,8855193826645483528232),(1659,5903647236803349586053),(1660,5903665252851260727429),(1661,6752265023136403062824),(1662,1108003720128938134),(1663,66498779297103047728365716),(1664,12618036868861838041110),(1665,104465886789671),(1666,995348850271567904),(1667,1540282755446136857),(1668,17614238560735380151456110419145769004),(1669,1035925232349929606),(1670,15200585535083281694728),(1671,9445872506202488479932),(1672,77380144848956865694474416),(1673,24092983358),(1674,1540278906014588953),(1675,120960574963845),(1676,887312492832915590),(1677,66498779337639292866560134),(1678,11806208971389683367967),(1679,1544788004341030967),(1680,9445746397716004724889),(1681,12987016787982039638033),(1682,9445818456959444811977),(1683,990909029500035205),(1684,4464580488032411901977),(1685,76473450434700800018350225),(1686,74357719601440902302261449),(1687,74357129229057803783684231),(1688,8302025743298712903840),(1689,1040449725517054102),(1690,869282149525799060),(1691,905316444102901908),(1692,9445872513898734166173),(1693,9335178530960543547549),(1694,1697904892972556313),(1695,626470506219336877185846263984),(1696,62871263855893024783581320),(1697,9445746397715132317841),(1698,1108003719927685270),(1699,6235715653377287422097),(1700,117112082899092),(1701,2398355985748178763798),(1702,12986944728738600329247),(1703,11806208975237504303121),(1704,12618009843414642122777),(1705,1720437186975244343),(1706,1108007568553951367),(1707,131957301747884),(1708,999917328669024391),(1709,999917328669073543),(1710,11806353092075787255839),(1711,74357129229057803179778183),(1712,9335137999112780685444),(1713,10330505461644010897425),(1714,188022998622275),(1715,1720428389808480311),(1716,9482765981703577444505),(1717,67),(1718,238048629940246),(1719,1139528917520589001),(1720,12987016787982039588881),(1721,1153060607593439420),(1722,24093073512),(1723,8560226109435851899015),(1724,138003609215111),(1725,9335065933273747693721),(1726,11806208975238779346969),(1727,1013428127148531847),(1728,1441187618913247257),(1729,11806208974138932191257),(1730,968373436022988947),(1731,9335178524913699397813),(1732,1153060607123661005),(1733,68010305583082145873928345),(1734,111225344864159680946511889),(1735,111225344864159681416273961),(1736,210014103412791),(1737,4058720597062372016160),(1738,7416406367030597566612),(1739,72845344589573134576918664),(1740,128108541313065),(1741,8560329696078257004680),(1742,11806353092076257116189),(1743,8228180212511533465736),(1744,12986944727638752878617),(1745,252),(1746,8560329674634894049415),(1747,990910129817165977),(1748,1108007568822427798),(1749,8560329682331811217544),(1750,905311496300576903),(1751,905324141154082951),(1752,6490980194982786978697902001881120),(1753,9445746397716004733009),(1754,465524889391372461626040720308648997437444),(1755,1139534415078768836),(1756,990909029500002437),(1757,959366238378950809),(1758,108312164221061),(1759,9335011874132817518745),(1760,905316444572688534),(1761,8744801642614070255814),(1762,815235655193903188),(1763,131957436039345),(1764,1085494515534733448),(1765,1040435979809603750),(1766,72241878047169870420320452),(1767,14832672917),(1768,1139514621720789020),(1769,711647912471830561),(1770,206716307120201),(1771,8634089656273023344775),(1772,1860034479021023257),(1773,1040455223679312073),(1774,792726454291046533),(1775,815249400700018821),(1776,999917328065290393),(1777,846849518089057877544653094918),(1778,188022998622230),(1779,170981642264638),(1780,227054990139423),(1781,176477455261727),(1782,255046177048793809617839972374),(1783,6973648475517619568776),(1784,3006791),(1785,495452590369857609),(1786,10330361346455935025169),(1787,9335065929424987136153),(1788,116010624778388),(1789,633901773896658350518887219372),(1790,7859218305040390627481),(1791,40878466961410820634091620507504132230),(1792,6752269527285920596103),(1793,74357498236005667703169159),(1794,12987016787981905879113),(1795,1130524467044843668),(1796,62870599741582824055120008),(1797,62870599741582824055185553),(1798,9445872500154369015956),(1799,1396163716931960863),(1800,1441187618913255455),(1801,188026622558295),(1802,761196308224704645),(1803,77380587593332632860598448),(1804,1139534415213011092),(1805,1139543210634780829),(1806,9445818464107210014769),(1807,197369921331294),(1808,871608923411475771952847912968),(1809,9334921796642577686697),(1810,1153060607123431581),(1811,1153060606586691772),(1812,77380587498739446620586116),(1813,9445746396615218036881),(1814,12618036865012607426579),(1815,3468379716618840883220),(1816,1396149423549374502),(1817,13208364209916567281737),(1818,10330568524683177787400),(1819,9445872508950931742893),(1820,1540282755445891091),(1821,954862087519248519),(1822,66498779337645340180627590),(1823,968373436425642131),(1824,1013416029299310728),(1825,131954818097257),(1826,210014103625815),(1827,9798992004),(1828,529893348768651339464027373600),(1829,68010268423848631332905102),(1830,188022327074841),(1831,188022327271455),(1832,15033376864),(1833,1835104),(1834,262472003526792244406432153644),(1835,138553498476640),(1836,16913268832),(1837,8634089656273022886021),(1838,1022438075987951764),(1839,10330568530181138620424),(1840,1585320401457225760),(1841,252559716987521837668862312452),(1842,1035927977974374454),(1843,1248986025796747394734326425294449235749904430),(1844,6494015113553259995281),(1845,77380587593335931865243849),(1846,262470492037476332790507159556),(1847,1000352269719158943043713048608),(1848,5829855727764107403288),(1849,122060220588179),(1850,1044931881915957381),(1851,9445746396615688069273),(1852,589330189420618157237992784041),(1853,3468379716619243560980),(1854,3468379734761185419284),(1855,8560329705974398263431),(1856,13503521126143398363185),(1857,8117526774614708363397),(1858,963883583378350217),(1859,959370086870941849),(1860,74357461301979076927676551),(1861,87971199082632),(1862,227056735281214),(1863,64383048432313004415320217),(1864,99135754595085519656919108),(1865,1860034478551121945),(1866,5903665252851260653701),(1867,1540282755446136851),(1868,819750800968704151),(1869,3579060199205053530137),(1870,3800466176181140906009),(1871,99135643833548586854195225),(1872,1139534415213011140),(1873,120960709206149),(1874,1139534415213011077),(1875,1441187618107940889),(1876,1013410532143865992),(1877,1107989974220185766),(1878,7932820615056929751176),(1879,1860043277261791305),(1880,8560104494653659881605),(1881,1697913688730034217),(1882,9076622340864583655447),(1883,11806353092076257017881),(1884,28412966809700321191993352),(1885,135802303979684),(1886,89464347903039054343864345),(1887,6936791021115424440485),(1888,4464580496828169379881),(1889,959370086871089305),(1890,4169428084752130842656),(1891,4058720593213074628633),(1892,13208377720165559361609),(1893,959372834039341206),(1894,89466598545441379722797081),(1895,2292182188181463838263381710028846),(1896,89464348029149190027550728),(1897,210014103412795),(1898,1540282755446349903),(1899,6815127335798129937043953392230409),(1900,13577312602188096856112),(1901,8215069155849715135436939159814150),(1902,99135754491495030840434713),(1903,15089828501747556081668),(1904,14610330274165867102252),(1905,227056735281246),(1906,1860038328989442073),(1907,4464580491881843449881),(1908,122105677222655503525879852),(1909,1819512527936544812),(1910,9445602261084499345567),(1911,54710461135144919353180308),(1912,12986944728737794744349),(1913,6235720159176139391109),(1914,119989097627488584571437060),(1915,12987016787982040137801),(1916,227055661408278),(1917,207264452108310),(1918,10330568516986596392967),(1919,14905446628856175239197),(1920,123615875086332472095555588),(1921,8276168936519639868079556853768251),(1922,1720563080452825167),(1923,76472859940702366867890324),(1924,626461740068109465145184551058),(1925,89464347790445215033270289),(1926,9335065932172424028328),(1927,111230030337156604477898832),(1928,7121258445356623757366),(1929,115463853218432584549589014),(1930,111225344855152482161532945),(1931,8117436686677363105945),(1932,1139511323186667673),(1933,9335065917328211706016),(1934,9076667379610442629270),(1935,74357830277398994273820838),(1936,210013029621815),(1937,59847953106111429574983815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694926,get4 s2694926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2512059c2ff0165 0xe1217fc7290e56 0x1872792c25b04b2 0x6e4208461d84f6) (w 0x26a416941b9837a 0x20de4d4883685a7 0x208a505c9a91415 0x26a43a248239352)) (q (w 0x2c164d48b048e8b 0xee21dec9a90779 0x26a458f43b99352 0xed64d483b4963f) (w 0x2e9a5d0c9a91741 0x26a45ef4ba79352 0x1a0e4d4868297bf 0x302a603c9a9180d))) (q (q (w 0x26a45724c0b9352 0x100e4d4840295cb 0x2b8a005c9a90015 0x26a453d4ae39352) (w 0x30e64d48c3894f7 0x52008c9a90021 0x26a415640159352 0x12ee4d484ba855b)) (q (w 0x163a30fc9a90c3d 0x26a463a458f9352 0xd1e4d4834698eb 0x28d25dbc9a9176d) (w 0x26a45df4a359352 0x29164d48a44977f 0x396a6ebc9a91bad 0x26a45264e5b9352)))) (q (q (q (w 0x39e64d48e78949b 0x320a3c3c9a90f0d 0x8cc43542d985b2 0xaba4d4ca1510fe) (w 0x2c4004a159a06 0x340e0b383829907 0x1aca793cc1d1259 0xf743c84f298656)) (q (w 0xf0c4c48ae29e57 0x3c6411088b29e5b 0x2c00a87dc9e5f 0x3cce1138f069e63) (w 0x1fba79ac6871b1d 0x3cde00580150022 0xb141178225108d 0x3ce632d848e858b))) (q (q (w 0x320e00a80111905 0x3cee12d825706d5 0x1ab279ec3b71489 0x1c1c6fd44b98972) (w 0xccc5ba8a4514f6 0x37ee1e18f1b1496 0x10b421383f11489 0x302c5228c1a9e7f)) (q (w 0xa0a60dcf3f076e 0xea43c84c7b98f6 0x5843e043a38746 0x255a7a0c1670753) (w 0x86442349578122 0x27c050866a9e87 0x211a7a2c1d70e32 0x21227a3c2210452))))) (q (q (q (q (w 0x3d1e7a3888d046a 0x197415f4f498a22 0xcd406a4f4b869e 0x7440eb81e9077a) (w 0x56c53a4f4d813a 0xcdc1a182d294eb 0x27c0cf82d29e9f 0xef61de81d703a6)) (q (w 0xb4a7a8c2331165 0x3bb27a9c3fd07f6 0x30402b4eed9e7a 0x4400b4f3d8516) (w 0x29327aac00b002a 0x22c42f4f57833a 0x14bc32e86ce9eb3 0x3d7660584249eb7))) (q (q (w 0x3cc27afc35d147d 0xfc41694f318022 0x14262848e6c9ec3 0x23e27b1c355147d) (w 0x196c7b2ca3f0dc6 0x3d467a8892c9ecf 0x268a6fdc72d1bf5 0x23ca4d1c92d193a)) (q (w 0x340a479c2571946 0x3bb479f4f69851e 0xf0c5da8a6c9ddb 0x1cb41198eec976b) (w 0x1e40aa81869ddb 0x3d5e0a78f569ed7 0x37ea7b0c3f51ec1 0x9c415c4dfb9312)))) (q (q (q (w 0x5840b387f69edb 0x3cc07d87429edf 0x3d5e0098f569ee3 0x3dce58b82691ea5) (w 0xae27bac3fd1519 0x3dca7bbcae5060a 0x14743044f7395ca 0x19647b24f798e52)) (q (w 0x2a265448f669ecb 0x10a2241c4b30905 0xccc1da4429868e 0x62a1dacf3f1742) (w 0x1d12259c157045a 0x5844b34ba182ae 0x19b43114f3f82ce 0x22a407c88889ecf))) (q (q (w 0x3df611c818a9ef7 0x21aa590cb210d61 0x100a07cc88d01f2 0x3dfe1aa8b291e3a) (w 0x37be1348def1d75 0x48a1b2c3651eed 0x3dde072800502b6 0x3e061b48ae505cd)) (q (w 0xafa700c2211c01 0x23c7a54f839d0a 0x53c0aa89669e97 0x3e1e34c86229f0b) (w 0x3e2628f852b1131 0x3e2e32e83370581 0xafa3a5c74b1a29 0x183268ac3370516)))))) (q (q (q (q (q (w 0x178444c4f8d8a6a 0x3e462f08f789f1f 0x335a7c9c69b0d99 0x347c2ad4f958b8a) (w 0x219a7cbc13d0b8a 0x1d45f34f9981ba 0x138c2298d0c97cf 0x2ec61e78bb09a1b)) (q (w 0x29c27cdc30503ed 0x29c604889570cba 0x2fe26d2c65b1b49 0x1bb46354bf98292) (w 0x3e7e0a787dc9f3b 0x282603c81551411 0x3e863e0814f1181 0x3e8e08783b906dd))) (q (q (w 0x180a762c2171d89 0x128c261860d1b16 0x3e961778713093e 0x36926f9c6871be5) (w 0x9a41694da580fa 0x3e9e1b4836f06ae 0x266a5f3c34117cd 0x9fc30c4fa98dea)) (q (w 0x16bc00a468b8d16 0x2cc40bf4fab8b3e 0x3eb618f84149663 0x19aa2c2c58502fd) (w 0x8fc1da4faf8942 0x3ec647988d4876b 0x9d42778f4f1f05 0xa4451f8f6506b6)))) (q (q (q (w 0x1264272847c86b7 0x1a142f3447d892a 0x13be22b8e6c892b 0x186251fc1551f3d) (w 0x2e4421a4f659a26 0x3e7e18182a29f07 0x864036832f01c1 0x3ece1fe838c81c3)) (q (w 0x1b427dac5290c19 0x80c0bd4fb78a4a 0x116c22c8e6c9f73 0x19b633688f888b7) (w 0x1ac224ac4510929 0x17144d04e6d8a22 0x22627ddc9510e5a 0x18aa7dec59d0b5a))) (q (q (w 0x196c6d54fbf88ee 0xf5e1eb8f2a9b57 0x283a795c3e514f9 0x175c73e4a0f865e) (w 0x28fc0868f4c9cfb 0x1f5a086c08b11a2 0x3ee251fc14f02aa 0xc1453d4f4d826e)) (q (w 0xe2e1c582b294f7 0x282a7dcc4650c4d 0x3c6e78d842716ea 0x37d2587c21b161d) (w 0x13fc6534df58436 0x3f0e34b85e69f83 0xb4a249c44f0925 0xba406d4fc59782))))) (q (q (q (q (w 0x3f260478e089f8f 0x1c54212867d1415 0x3f3634b86ce9f97 0x247a7e7c0c105a5) (w 0x19144e04fd18df2 0x27f44394fd3935a 0x233432588e49fab 0x2f865f08cda8c97)) (q (w 0x24b266dcc1111f5 0x291415f4fd793fa 0x24454c4fd99532 0x18bc4d64a9991b2) (w 0x8ac0ab8bf29fb7 0x3d9e7b386269fbb 0xa447118f611b95 0xa5c7e24fdf86aa))) (q (q (w 0x3d827e2c6fd071a 0x282c2144fe19c46 0x4f409b8f508853 0x266c77688c09ea3) (w 0x26ac31b89a49ddb 0x3f0e2328fc29fc7 0x3f127e6c5191f99 0x19f41694fc59ea6)) (q (w 0x1c1c3af871b1fcb 0x25ea7f3c7170db6 0xcf45bd4fe98cae 0x34b634b8d2c96f7) (w 0xe3418683030d9d 0x1b1a186c2d31ea6 0x2bbc7074feb8d36 0x83c4504aef8bae)))) (q (q (q (w 0x125613984949c1f 0x2b1434282730bcd 0x27ec565872508a2 0x1d7c1694ac593b2) (w 0x180a7f6c6db0e0e 0x3fc628b8fef8bc2 0x2ce2411cf531045 0x5fa59cc06b0432)) (q (w 0x130c177405d80ba 0xf540ee44c38e26 0x3ece14b8fb28e27 0x1ac27f9c235030d) (w 0x1a345cc4ff58e3a 0xe8a5ccc4fd09c6 0x1bf47d94ff7863e 0x3041898fbe9f67))) (q (q (w 0xbc64b40c18186 0xc4e1aa895e8187 0x385a64bc6571f85 0x19446344e178e52) (w 0x1d7e37e875e8ca3 0x2e8a634c6571a59 0x10c43e14ba38c6e 0x348e2e68d228f87)) (q (w 0x1d12696c9891f4d 0x199c76747459e76 0x116e218845a9d9f 0x302776c8e51dd9) (w 0x3cec20140c18616 0x29361108a4c8807 0x3e0257ac6df15e9 0x13f46864f819e76))))))) (q (q (q (q (q (q (w 0xd6e32c835a9a1b 0x43226ac4d51da9 0x32b4589410d8446 0x3b561e78a649627) (w 0x16dc1b486e50a9d 0x38ca7d3c3cf023a 0xf0c6fd4fbf8c66 0x2f9e1118be69bf7)) (q (w 0x432080c1011ead 0x1c471a410d82ae 0xf3c2d88c289eaf 0x3fe629884969f87) (w 0x83c7fdc9df13cd 0x176c2ce86029ffb 0x400612c8ae49fff 0x61a801cae50e31))) (q (q (w 0x19044d950059796 0x1c1c7f249b38ca6 0x1b3a7f2c7170e36 0x2b2a803c5190d36) (w 0x3e923f3c83d0fce 0x10b2804c7050b3a 0x3e3a172c71505ca 0x13ac3504f8f8bb6)) (q (w 0x15c79e84970bce 0x125a275c46d0526 0x172c4834f3d80f6 0x40367758414a017) (w 0x3fea807c2731b61 0x11827fdc13d07c2 0x1f7c30d50119be2 0x5ea30dc27b06ea)))) (q (q (q (w 0x1d443b05013841e 0x85c10e88688ea3 0x1ac10c8b30a02b 0x40661dd8b78a02f) (w 0x3bba80dc68f1521 0xffa777c35502ae 0x3e3c40e43ff9f36 0x3e3a40ec5ad1f7a)) (q (w 0x207430686070a52 0x8b4777481d845a 0x40761228f2c9f37 0x3f22577c27b15dd) (w 0xa2415f4fc98a66 0x30741dd8ae51e9e 0x34b65728d2c9e9f 0x240280fc85511f5))) (q (q (w 0x18a631488ff0c62 0x18de31b863f1209 0x215480f864911fd 0x304467a8cdaa03f) (w 0x192432a88fe9823 0x203c24a872499b7 0x33d67ff8c5c892b 0x1bbc48b86311231)) (q (w 0x28e651c899c9fff 0x1a141c683d50e49 0x4ac31385e70dc6 0x27ec565855b08a2) (w 0x189e2e286fd13b2 0x220a810c2fd1cc5 0x34b2811c8810c62 0xb4a812c0911b92))))) (q (q (q (q (w 0x239a645cae51916 0x25ca813c8e50c62 0x2692814c6490c62 0x40a681489710c7a) (w 0x1a646e48e851cf1 0x192454c4dc9859e 0x3f8a73cc62d11ca 0x1b6c38b4a2f945e)) (q (w 0x3f8e2ea87c29d0b 0x40ae4518643114d 0x40b6476864311c9 0x40be443809112f1) (w 0x247c818c6f71359 0x31fc2698514a067 0x2c4a81ace610bf6 0x1bdc488503793f6))) (q (q (w 0x1bdc48f50399306 0x3bac80d8790a077 0x38be0988e2ea037 0xbba6f1c7bf1bc5) (w 0x147c302503d8e0a 0x2c8659085faa07f 0x59c820c0771e45 0x1b3a821c29b08da)) (q (w 0xc42aa50458d32 0x2e947c78606a08f 0x26843968a111192 0x14c4433504992a2) (w 0x16a4824860d0402 0x7e44a889a10e5a 0x1c5c2e28af4a097 0x327e64f818095eb)))) (q (q (q (w 0x242a826c0710caa 0x171c73d504f8dde 0x414e2408acaa0a3 0xe2282ac6f711c9) (w 0x410282bc25b04b2 0x1052820c29b08da 0x3fde77584111fee 0x208e37e90571045)) (q (w 0x46e04e811b03ad 0x6840f48e5b01ad 0x178405e81f683d3 0x24563778914a0b3) (w 0x29ee2138a7b0859 0xaec73a82eb04e1 0x16842d98898a0b7 0x417e18282d2a0bb))) (q (q (w 0x2262830cef90ec1 0x418e36e87051792 0x79e52781e71a49 0x37fe14886fd1bfd) (w 0x3602832c20f1151 0x140c35650678742 0x404c75a8410a0d3 0xc9c7754eb5841e)) (q (w 0x188e3368622a0d7 0x10e621c843511f1 0x1bf412e82cd0c45 0x89c0f442cd8522) (w 0x11cc00841e9813a 0xeac77484148c47 0xe3475a83d5074a 0x404c095820f0f6e)))))) (q (q (q (q (q (w 0xeac3c8466d8ed6 0x41ac20b48f9874a 0x140c25e4ee98822 0x41a225ec673087a) (w 0x19ce722849d0ce6 0x3342834c4bf0899 0x2f2633d8bc90dba 0x3fdc77482c30745)) (q (w 0x13aa161c5c51bc6 0xe8e32d816700fa 0x15627fbc0751e45 0x2d6e392868516b6) (w 0x261a835c13d0e75 0x11147c7506d8a3e 0x3b962e28ee4a0df 0x52c1bc80410abd))) (q (q (w 0x14e472d844c8083 0x26b21bcc4bf09ca 0x34aa838c6f70dde 0x10dc2a950738462) (w 0x44005858f002a 0xa44313458f895a 0x41de5b688c8a0eb 0x41d283cc21d12a9)) (q (w 0x10f4277507b8cb2 0x381a244c48b0912 0x58421c448b889a 0x381e218855889df) (w 0x41f602f845713a5 0x391462283e31b69 0x36d62e284fb11c6 0x247a53dc23f14f5)))) (q (q (q (w 0x4206838907f9832 0x33666ea850b19b1 0x41f202ec13b00b9 0x4f46f2507d8276) (w 0x421639d8824a107 0x29ee1e4872d14f5 0x17ea843c3d51bb1 0x1f2c50b8e211b6a)) (q (w 0x2bfa6dac5c5195a 0x142c5574aff8742 0xeac1d2901a955f 0x5fa710cee90656) (w 0xf6c2a3501b8ec2 0x3d14050848aa113 0x46e2db81d70236 0x3f02245c13d167d))) (q (q (w 0x5fc2fd8e610076 0x171c4eb85d11b42 0x156a01dc137040a 0x19dc77045d18b9e) (w 0xc6c28186b30d62 0x51c584431b8fa6 0x19de32d9074828f 0x3282359c2230779)) (q (w 0x275e73085fb18fe 0x1842af803d1601 0x276c562445788ae 0x28ca562c3e10b8a) (w 0x22ba519c50b0656 0xcbc47d884d2082 0x13d43024b018656 0xbc72d858f16b2))))) (q (q (q (q (w 0x153c29e85550896 0x2cfe0a88f5e805f 0x16fc6bd85d71169 0x328605a80d696b3) (w 0x27e2275c65b09d5 0x1bbc4b349f987da 0x368629f85529af7 0x12b421b84331b6d)) (q (w 0x14a4008800b002a 0x293c30684a91066 0x2d12770c7290b52 0x19f421447938f26) (w 0x10a638b871b0e0e 0x302a5a2c44d1b6d 0x3d16215842d0612 0x1094368867d1ec1))) (q (q (w 0x2804164826e9ebf 0x406436f86e50976 0xec41e1836f06d2 0x1b5c36c8e8e9f83) (w 0x168429e854c9d1f 0x1d463a8817aa117 0x1092846c0911571 0x3abc3e2508f869a)) (q (w 0x6047578760a123 0x42562e289f8a127 0x10a62db82250851 0x425e36b86e50709) (w 0x19643c3905b0d91 0x322c3698f1e8d93 0xf0c5368e371d0a 0x416e09e8b0e9e3f)))) (q (q (q (w 0x1b7c84cc26906cd 0xd348478fcb1416 0x8ac5714fcb8786 0x42765ba826ea137) (w 0x25ea475c9db11d5 0x122284fc86700da 0x2b540ed8e970332 0x1fec00c877313b2)) (q (w 0x193413788030ff2 0x1bc4d6867d0bea 0x219c38a84d10a1a 0x41744bd83ed0292) (w 0x24dc12086df0b06 0xda45da8fc106de 0x17bc08b8dbf179a 0x171c47889bb12ca))) (q (q (w 0xf0c71288a903fe 0x1dc3314489920e 0x148405c8f5f01b2 0x3d8471b82e920ba) (w 0x92c4b38351084a 0x328c5ef810b023e 0x184c5778937193a 0xf0c4648e2511e2)) (q (w 0x1a6464545c7920e 0x3f343678ce920ba 0xd444bd8fe90a66 0x2c3c0bf886700e2) (w 0x23c41f68dd90ec2 0x4dc71288a903fe 0x148434b86cc8beb 0x3c7c7b0905d0cfa)))))))) (q (q (q (q (q (q (q (w 0xd4414d8b91084a 0x42c08f824b12ce 0x32741aa8bdf0dfa 0x171c4da85f5126e) (w 0x17bc48384891112 0xf0c71288c911e2 0x1226024883686a3 0x101e16482cb080d)) (q (w 0x171e11581171799 0xd544138c272139 0x17d61e18fcb1946 0x974256853d0dcd) (w 0x42544614aef84b6 0x2f7e84a88c0979b 0xe1c139812b1441 0x30c438a4a21870a))) (q (q (w 0x3b827afc36f0dbe 0x1b742a64fc1848a 0x219c1f2840c9f9b 0x207412181f91192) (w 0x1c472f440d9dc2 0x9ec5404e5f92f6 0xd5475f8ca2a12b 0x1bac47f4ebf8786)) (q (w 0x32ac6768552a13b 0x25da850ca6d0dba 0x3d5c0be81f900d6 0x36ea4bbc13d02f6) (w 0x429667990a3806a 0xd5467990a319a5 0x9cc2be50a3822e 0x24da1bdc14906f6)))) (q (q (q (w 0x180c276837b214a 0x1eb428e869b13b6 0x19ec1f2840d1132 0x1b94370853d0742) (w 0x27dc66988c90dae 0x45c40e8a0d1c1a 0x38dc4788c8b120e 0xfbc1b5437b8b52)) (q (w 0x334c372867b19fe 0xfbe2d48ab513ee 0x10361f0813d1ff9 0xcf403b80b701b1) (w 0x4dc4f78e5e8afb 0x3cfc1c1481d8bae 0x3f924f7c8f11ea6 0x2eb45404fe59816))) (q (q (w 0x11544ec8aa10abe 0x3ff61068d62975b 0xd9a852c6eb11c9 0x429e12b825b0786) (w 0x20cc4fb867b0b1d 0x10d2854c5a9022e 0x14f42a7810514e2 0x255c6dc85ed04e2)) (q (w 0x34ac4294271845a 0x2042106c1f9041a 0x257c2264a718ef2 0x283408b8cd30dca) (w 0x122423d495f8b52 0x345c5a2447b89ee 0x2fc23d44898b52 0x1d2a05fc4a7093e))))) (q (q (q (q (w 0x11543a5447b84f6 0x10cc2a644a784f6 0x4146c484ad0022 0x183480486dd022a) (w 0x16a41228fa5124a 0x249637589aa8e97 0x18aa5a2c2450951 0xa6634e829908e6)) (q (w 0x482695c5170c05 0x129c4bd50ab81ca 0x16a45a2874aa15b 0x42643358d0e8e97) (w 0x16a417786df0786 0x362481e8898a133 0x16a41228b450c1a 0x42be36e8488a07b))) (q (q (w 0x3fba858c6a30d99 0x36248574fef8a3a 0x10da859c5a90986 0x18ec4b950b5895a) (w 0x24024d9c9b312f2 0x26cc48288fb0c72 0x42de1228bb69367 0x3ae285cce371915)) (q (w 0xf242144eb98bae 0x4f4108817e8853 0xcf466350bb80e2 0xbd447c4cc78592) (w 0x38dc6458e6f217b 0x13ec2c185890f46 0x85c2fd85f71cc2 0x39be47c8e6ea17f)))) (q (q (q (w 0x1404860c5950bf9 0x431618c8414a187 0x3bba737ce6f07ba 0x3b7a777c1170452) (w 0x42ec44050c781ea 0x276472788c12136 0x1c0c41888250ed6 0x42ee66d88ff11ca)) (q (w 0x7e4077904d1101 0x24bc1918f111b7e 0x228c47f87092176 0x25f2191c9171c4a) (w 0x151c17a90bb91f2 0x13ec2c187a32172 0x39842fd85f718fe 0x20bc4fd8a17195e))) (q (q (w 0x251c10b8703104a 0x38942e288a30646 0x25c447f891719b6 0x266c4d388e512ba) (w 0xc8e35286ef0dd6 0x153c0c4853f19c1 0x53c21950c99b72 0x36e4864855502aa)) (q (w 0x37d68638df4a197 0x30a2863cdb919e5 0x40d46a850cd8786 0x1dac4ec8a17161e) (w 0x17144188825105e 0xaac80d4d51827a 0x35443818af11dca 0x230484d8881027a)))))) (q (q (q (q (q (w 0x257447289a713f2 0x2202155c5c511fe 0x36fc07788c120a2 0xaac4978f110bea) (w 0x228c47286a50e12 0x7e479642ab9c4a 0x1bbc48b82ab15e3 0xc8c23f86eb128e)) (q (w 0x88486542ab9ca2 0x3c460958fb29aa3 0xbf426e901108bd 0x1c941ba8acb0c2a) (w 0x17146f283e10296 0x29841d58a1a89bb 0x286e63186158a2a 0x298608885b72195))) (q (q (w 0x85c44088c11146 0x23940fc821d0416 0x27644fd84dc9e5b 0xaa456f44dd93b6) (w 0x2a4c26e88250e06 0x286a154c5c507c2 0x285c2fd8e6118fe 0x32bc418882f0f6e)) (q (w 0x189a50dc5c513f6 0x1c0c3168629052e 0x179a313c2f51436 0xa5c37081671c7a) (w 0x18a43af8fb30d32 0x189c41287030c5a 0x431c44088ef1182 0x257447289a72172)))) (q (q (q (w 0x24bc1aa8e251146 0x11fc47f8f2d0552 0x189e37789170d4a 0x118401f8df108bd) (w 0x1c8c59e8cd70602 0x20a4381863f18c2 0x1fe43fd84d113f6 0x16842d985f718ba)) (q (w 0x3cb42e286270b06 0x11fc35286eb11fe 0x3b6a155c2ab0646 0x4312180c1bf1c5e) (w 0xaac728432387c6 0x117e19e82d28557 0x1dd40bd80f5194d 0xf0c0714627827a))) (q (q (w 0x393c4634b3d9832 0x2c1c4224ca7926a 0x30a460c4df1910e 0x8544224b3d967a) (w 0x2bc42fb4e3d90d2 0x3064381882f142e 0x17145f08b3d0b06 0x1e8a578c0e30556)) (q (w 0x105c77486a91c8a 0x17ec7308c63124a 0x20bc50b88310f6e 0x171465689d91aca) (w 0x2f84381882513f6 0x223477788468d53 0x3064712889510d2 0x388463f87a2967b))))) (q (q (q (q (w 0x1dec16c4edb9cc2 0xfc1618de3058e 0x2df476d8acb0ab6 0x28dc205892519b2) (w 0xc8c2fd8c630e46 0x1e043db87090d52 0x42744178a171062 0x32bc65689d91aca)) (q (w 0x1c0c41289fb0b8a 0x28dc59e42c397c2 0x1714381882513f6 0x87c10b820b043a) (w 0xaac5f08af10586 0xb6604684988587 0xee82880f50075 0x102e49f8e131581))) (q (q (w 0x372a354cbcf1d85 0x3f3438b4ac18536 0x2cf614c801095e3 0x398463f8c630f45) (w 0x209441789fb142e 0x255438183211dd6 0x6225e7c5c512fa 0xf5460f4d659c26)) (q (w 0x45c7af8ec29bc7 0xb0e1618e509db7 0x3c9a5d0c1171741 0xd1459a4f27822e) (w 0xc9c1eb43459d7e 0x3ada1ebc4170822 0x25f610b897d1dfe 0x2cd68298c5b11c5)))) (q (q (q (w 0x51a75bc5072181 0x16620a0c55b0282 0x37d428a41478f1e 0x318c59a849d1bca) (w 0x84463f8e610bf6 0x1cac07145998b8a 0xeba3c7c5ef0586 0x8ac38c85532196)) (q (w 0xdbc65386df0dca 0x297c1e18dbf1d86 0x1bdc4768f9d123a 0x1c0c41289d91356) (w 0x2f2c06f43af8b06 0x30e460989731a36 0x290c62086e30dca 0x249c761901906de))) (q (q (w 0x243c64e82410786 0x19944b588d910ae 0x329e70990c89883 0x22c44fc8daf1211) (w 0x329c082880119ce 0x37966dc884f119e 0x37946fac3c31d0d 0x3b0c3728a0c9bcb)) (q (w 0x37941208421109e 0x2a844ec8f9d1882 0x1bdc5f08703104a 0x3792210c4f90b06) (w 0x25c442f82410dde 0xebc66c85110842 0x276484e85ef0586 0x17ec2fb8583104a))))))) (q (q (q (q (q (q (w 0x2f84381882f142e 0x17bc16187330f1e 0x37d448b43af8f1e 0x7e437589470dde) (w 0x1cc0c343af875e 0xebe2e283ae8843 0x30b603484411859 0x31064dc8599110d)) (q (w 0x37967038e971e01 0x20c43a780410e85 0x20944ec8e971c0e 0xd161e183448083) (w 0x37d628385950be5 0x306262dc06518b5 0x31bc313892f068a 0x2c1c4608c6310be))) (q (q (w 0x84401d85f718fe 0x1bac4d389471102 0x1c247038c411bea 0x27ec4ec88310ed6) (w 0x1c0c4178a17104a 0x185a01dc5c517c2 0x318a1a2c68908b2 0x285c412862793f6)) (q (w 0x3e9c8404689905e 0xec37588a3160f 0xee84e878f075e 0x224c4678d51121d) (w 0x19444dc43af9162 0x1e3e37e8ba08ca3 0x3c2a449c0bb198d 0xf3c6154c418652)))) (q (q (q (w 0x1d52615c5b7023a 0x27ec50b832318fe 0x20bc34483ab0f6e 0x1c0c5e78831104a) (w 0x35a25e7c2170b8a 0x1bbc48b8cf30892 0x336c42a82a9125e 0xec84e8217179e)) (q (w 0xb0c352895d134e 0x305a637c6eb0bde 0x28dc663c92f1e32 0x31bc45185c50076) (w 0x354641289fb0dd6 0x1cc2268da10f81 0x31cc53b80dd0142 0x29de05d833d0222))) (q (q (w 0x331a639cd510e05 0x336c42a8f2d0552 0x427463788a318e6 0x215637586a50076) (w 0x27644fd87650b31 0xf8c30a87ad0f62 0x14541948a9307b6 0x8742e28c7f0bf6)) (q (w 0x118476f88148a2b 0xc8c62d871f0ab6 0x1edc3b589d913f6 0x171428a88030ff2) (w 0x14565e7863f043a 0x17ec63184d30fcd 0x27ec78244d38b8a 0x171426987f913b2))))) (q (q (q (q (w 0x2f3c66d851489a7 0x217a28ac21d09a6 0xdbc111825f1882 0x245c08e83cf1856) (w 0x1c0c41887810dde 0x145445188ef1182 0x257435288551102 0x1bac84e803b134e)) (q (w 0xa6c13687c08b33 0x6741c68fb305a6 0x7540f181e1033e 0xdbc37e83551826) (w 0x4741e78c2b125e 0x18a466d90810552 0x145445185b70b32 0x220410e88ef1182))) (q (q (w 0x269c01d909d10aa 0x1bac352895d11ca 0xeac190841683ab 0x1c0c31f8b1303c3) (w 0x1fec3db89fb1052 0x85c73088030ff2 0x11320f1c49b0b8a 0x6842a981d1013a)) (q (w 0x29dc2908c5d0a7a 0x230442f8111077a 0x82c10f8f2d1102 0x16dc47281f9043a) (w 0xd547f68fc48a2b 0x230416a812b0dfa 0x2db4589855b125e 0x336c31f83cf0552)))) (q (q (q (w 0x1c0c48b862d0c52 0x27644fd88290dde 0x145473087f90ff6 0x126c25781e31146) (w 0x427435285c503aa 0x1ccc37588e50076 0x17bc161803b0812 0x75639a87ba8077)) (q (w 0x24620f1c111194d 0x1bbc52042a98dde 0x126e63d855e85ab 0x14562e085890bed) (w 0x23b4453822114c1 0x1a647f2455f918e 0x17dc27c85830d9e 0x311a2ccc72b0bf6))) (q (q (w 0x18562fd85f70b12 0xec2f783b11831 0x24bc83d89a48e3f 0x10ac1878c0a8e6b) (w 0x22c12080dd085a 0x382c1de47bb8696 0x22d444b88530222 0x160c7a38a3711aa)) (q (w 0x28fc08b8d46877b 0x1f9e45a890b10a6 0x203c39282fd11f1 0x643f383e112aa) (w 0x1bbc24e87a30082 0xec28683bd18fe 0x27ec656871f1ad6 0x17dc34489f9104a)))))) (q (q (q (q (q (w 0x285c2fd84f91cc2 0x125a020c703105e 0x24fc048865d14e6 0x17ec27c804109ba) (w 0x20bc50b89d90076 0x1c0c41286a50e3e 0xa145388460877b 0x52c17e89c90afe)) (q (w 0xf8439d880f0e4a 0x276401d82a501c6 0x1c7c381882513f6 0x1684864414b8d4a) (w 0x10cc4a68a3f020a 0x2f405a8449088a 0x214c29983d30932 0x19745308897042a))) (q (q (w 0x235445a893f0122 0xef40fc814b09ba 0x1c0c412803b13f2 0x1cd20a5c6a50e3e) (w 0x1c0c4128eaf0dd6 0x3d3a1dec14b0076 0x24432e8461822e 0x235449f89231216)) (q (w 0x311462b8e6689bb 0x32b41f483e515a6 0x2464228849a8aff 0x24432e8677092e) (w 0x2764152890f1212 0x399c85d449b9542 0x45c79d8d2d05ea 0x1f4c3d187790936)))) (q (q (q (w 0x32b43528d6b18fe 0x17ec27c8e610d12 0x1374657882f142e 0x1c7c0a583bd0dde) (w 0x1c0c41289fb0076 0x22540958a8c8937 0x3e9c696855b07aa 0x51c1d78c451e76)) (q (w 0x13742bf849b1482 0x17dc73085830dde 0x3e7438486890bf6 0x20c43db8d6b0076) (w 0x1c7c4178a1713b2 0x32b41de814b0d4a 0xebe381882513f6 0x36bc74581150fad))) (q (q (w 0x24fc491809116ca 0x22b40f1888c8937 0x298449341e39172 0x351a26ec8d1112a) (w 0x370442b889b0222 0x78a26ec4dd02ae 0x87c26e888d0b6e 0x7e424d820b042e)) (q (w 0xec0a583bd075e 0x1c7c381882513b2 0xebe38f80e28297 0x78e4638f4903c5) (w 0xf5a1dec55f12f1 0x1e8c24dcd2d217a 0x22b445884ff022e 0x13766b588c7118a))))) (q (q (q (q (w 0x23b44bc8a5f2195 0x22c7048d2c8aff 0x2d9446c8857121e 0x23e41ee8fac8cef) (w 0x1a263d183dd87ae 0x144433b81171236 0x35ac7ce857f09fe 0x5540c6457f89f2)) (q (w 0x247452f8db917ee 0x5d4476902f12f2 0x1e8c79d849a8e6b 0x14444278863022e) (w 0x15fc114873509fe 0xec7ce851509ba 0x160c73085fb1ad6 0x3d1c33b449b8bee))) (q (q (w 0x29040f183bd0a22 0xebc47586ef0936 0x1edc01d8f9d0082 0x52c41289d91062) (w 0x17dc2c185fb09f2 0x106381882f142e 0x78e0a58cd91249 0x20ec5448ee31291)) (q (w 0x24fc491894f1b72 0x6321dec82511aa 0x297c6dc8bf702b6 0x24d48178979123a) (w 0x25c224dc17511da 0x384c0c644dd8dd6 0x20944ec84dd0122 0x15fe381803b03c6)))) (q (q (q (w 0x255420a8c9911f1 0x29d431283d51232 0x25ac48d88010f46 0x45c08a810514b2) (w 0x1bbc24d84ff0afe 0x20c43db8d6b0a2a 0xef473088251542 0x17dc2c1804103c6)) (q (w 0x52c4178a170bf6 0x3e7401d87030e3e 0x155446b818c877b 0x25e44538db90222) (w 0x5d44768935205e 0x226c0458ff28937 0x156c0958d3710ae 0x276424d851105aa))) (q (q (w 0x17dc2c185fb104a 0x126e381882f142e 0x126a27fc1571a8d 0x3e7402081e3077a) (w 0x38a020c14b0076 0x78e020871f0416 0x40425281551499 0x354273809d038a)) (q (w 0x382405d83350a6e 0x219404586b30236 0x231c10f85b70222 0x17bc4a788ed114e) (w 0x64c381410183f2 0x85c071411b875e 0x3bcc5aa87d68327 0x248c0888e0102ae))))))))) (q (q (q (q (q (q (q (q (w 0x22320e2c8b5112e 0xef644a884709fe 0x27646e9808b1ac9 0x351a24dc1f9104a) (w 0x3bcc409410d821a 0x21444308157167e 0xef424d8f6b021a 0x142c2f9858303f2)) (q (w 0x115410f882f142e 0x3fda086c03b0fca 0x2234147815b14e6 0x44400b8895108e) (w 0x87c0868115020a 0x46c0c98101038a 0x276401d847f03c6 0x52c38f8703104a))) (q (q (w 0x413a080c04103f2 0x22d4429840b022e 0x276410b81ff042a 0x3592086c703104a) (w 0xb5401d84dd0122 0x20944ec8f9d021a 0x1040fc871f0e06 0xec44a340418202)) (q (w 0x96473488128203 0x4c004800f04ae 0x243c1d8893e821b 0x50e0a18ef48237) (w 0x52e3348fbf1361 0x64e33386691e1d 0x1c0a0e2c8f907ad 0x16cc4a641e39986)))) (q (q (q (w 0xef628d8d9a85ab 0x226a1ebceb70d11 0x102205c90f1f4e 0x1cac7e540418b8a) (w 0x13fe1a58a1c8937 0xf0c24d8df1045e 0x21ac50b86ef10e2 0x1c0c4fc8825105e)) (q (w 0x171443688750076 0x3bec38145378082 0xab229bc537027a 0x10a471e8fc91816) (w 0x21b40fc872b0cba 0x3e9c27f8e3c8853 0x209437788710786 0x14dc0fc803b0e06))) (q (q (w 0x3b9c02085c510ea 0x27ec6b344ff8b8a 0x13fe27f8703104a 0x10429bc6eb1101) (w 0x1e8c62b897c8aff 0x20c43db85151436 0x20944ec8e0713f6 0x1c0c4178a171cc2)) (q (w 0x3d2c05f45f389a6 0x2c2c188867b1e62 0x3f9471b871b0e0a 0x423c1a688d114da) (w 0x160c72440bf8786 0x92c55b84f9017e 0x292c71281290916 0x24d465283c30936))))) (q (q (q (q (w 0x155c38488d11246 0x13fc020803b0bde 0x423a020cc190afe 0x2fe1e18fe10e56) (w 0x30643848fb101c6 0x184c02089250076 0x4a677187f88083 0x3eba27fc4ff06e5)) (q (w 0x2fac1c18719051e 0x3f840858acf0256 0x1a941e18c9d1c46 0x160c01d8c190626) (w 0x3ec402080e30bee 0x4a460c870909fe 0x40041c140418082 0xe8483c83d5151a))) (q (q (w 0xafc14787c08253 0x1ccc35e86c30dd6 0x60438b871900b2 0x3bc085826917d6) (w 0x4a460e8b171312 0x1dac20485ef0626 0x4ac27f87031062 0x285c2fb8bbd0b06)) (q (w 0xec0208703105e 0x3da2020cc190afe 0x171402046679ea6 0x145459a85f28083) (w 0x2764418876b09a6 0x285c73085fb104a 0x2692269c703105e 0x17ce02085158dd6)))) (q (q (q (w 0x3ec42f98fdf01c5 0x17ce60c803b0e12 0x4ac7b184d31149 0x20944fd8cad177a) (w 0x4a457a44d38e06 0x1a943998bbd0256 0x285c2fb858309a6 0x1c0c412882f13f6)) (q (w 0x15fc2f785f30812 0x306427f8fa70082 0x1066b585c50076 0x2cdc446869513c5) (w 0x42046e88fa7183a 0x874108820509fe 0x10601d857f0082 0x258a094c643128d))) (q (q (w 0x40444044d38dde 0x17144fc8fa08203 0x6347c58d1504d6 0x40a408b80911a5a) (w 0xec44088e5125e 0x10431886130c5a 0x239424d8bde89ff 0x39942bfc03b128e)) (q (w 0x17ce02086310c26 0x399460c84ff1d3a 0x252227fc0410c26 0x21e233bc8830762) (w 0x2a64812411b8236 0x393c4394689822e 0x21ac2cc87f913b2 0x21d424d834d0b8a)))))) (q (q (q (q (q (w 0x19dc08d868910da 0xec2f781010c92 0x30641b080410c5a 0x126c5e6467789fe) (w 0x15fa34ac94911ce 0x2ab42cc457f8dd6 0x126c1a685c50916 0x15fc46889231262)) (q (w 0x104316803b0cee 0x1a222bfc4ff1832 0x14347ac459988fe 0x1fe413985fb057e) (w 0x22044b88ac515be 0xf8454983170dd6 0x14da33bc62d0b8a 0x18b401d86770b32))) (q (q (w 0x13fc60c85150082 0x16644f646778afe 0xec33b88731262 0x13fc60c80410c5a) (w 0x13fc7cb837289ff 0x4a44a744ff8afe 0x15fe54383b10253 0x26ac2ad86a70fd5)) (q (w 0x3b943fc85fb0dd6 0x1042bf813d0b8a 0x1044b485ef0076 0x10d22bfc4ff1832) (w 0x179c127846d029e 0x3ac415f8307066a 0x3e9c696818d051a 0xcd608b809116ca)))) (q (q (q (w 0x40b419a8f97150d 0xec2f78a2f1c86 0x25a420480410c5a 0x10460c84ff0afe) (w 0x2524318894689ff 0x19de7ff80408aff 0xec33b85f30d29 0x24fa2f9c0411cca)) (q (w 0x21a2344c9470c92 0x166443a84291ce2 0x4043248fa70236 0x306431685ef06c2) (w 0x17cc01d804109fe 0x251c472849a8203 0x814375811b9182 0x13fc01d81012102))) (q (q (w 0x125c0278cca8203 0x24f4048853307a6 0x155c31690292046 0x8740fc80410076) (w 0x13e27f8101043e 0x102c1e9c6491145 0xd8431685991f4e 0x85c0278c190a6e)) (q (w 0x10401d8101043a 0x28bc020404f89fe 0x1bac7d388a28203 0xebc8408a870422) (w 0xebe02784ff0082 0x390c79686430abd 0x13fc1d7820b042e 0x8745438041009e))))) (q (q (q (q (w 0x10427f804f075e 0x15fc05f8c18809f 0x13c020803b204e 0x39d41a68688875f) (w 0x18b41ad815b0872 0xd6e73c8b3f0522 0x13646dc908b05a9 0x42346d586250fae)) (q (w 0xd6c0488599192e 0xb56148862d167e 0xd6e85c83372089 0x102e29f810b0a9d) (w 0x10a67b18a5502e2 0x10a419b86c32005 0xe1405f8b811fda 0x10a637e829106aa))) (q (q (w 0xd6c214816709dd 0x24fc27c85f70b06 0x41d43248ab70ff2 0x251c09582110b8a) (w 0x2fc7b1889710ea 0x42041898fa71f62 0x18b42ab870905aa 0xec02783af0082)) (q (w 0x244230867685ab 0x40a4027862d0076 0xea21d7c041204e 0x3d4c54683a99ed2) (w 0x2fc2214ce372172 0x3b46968a8d03d6 0x5861aa810b02c2 0x3da403e8def1ea5)))) (q (q (q (w 0x3d2c12881610f82 0x58636b8fa70626 0xa241478cbb1a59 0x3d041c441eb8626) (w 0xc4c46081eb02c2 0x306447786eb06aa 0x40a481383af2046 0x13c020803b0bde)) (q (w 0x1ada0b0c2d50812 0x3d3c1b28fed0d76 0x1145c085e7057e 0x1bf421c816700a6) (w 0xa441aa8dcb1ec6 0x3c12e8dfe84a3 0xd9618980a704a2 0x34b40e3848d0aa1))) (q (q (w 0x94429f810b1e9e 0xd9485283130dfa 0x10431685572102 0x13c0b082d50812) (w 0x40608081618076 0xec8408fdf0251 0x1048168101009e 0xcd426941c782c2)) (q (w 0x404316803b0bde 0x584020902d1c86 0x2b92128c1c70812 0xb5658b82bb060a) (w 0x23bc54986ab118d 0x9a47a98b11156e 0x372c09583d505aa 0x2a1c1aa8f63043a))))))) (q (q (q (q (q (q (w 0x40b40e382512102 0x584020862d0aae 0xec02781010522 0x1067e080e28077) (w 0xec17f82ab0a6e 0xcec70b90ae809f 0x24fa080c5a914da 0x23dc4918949094e)) (q (w 0x13c60c90b90202 0xec17f82ab0b52 0x3b04496404f8c52 0x40601d899d11fa) (w 0x1a6c70681f915fd 0x42a408b8ee10a3a 0x425444041618e52 0x21e443788731106))) (q (q (w 0x23ec22a8d3c838f 0x2552128c90111ea 0x3acc1f088a5041e 0xe8412883730e06) (w 0x2a840b08c29038e 0x1c0c41888250f6e 0x4043948e250b52 0x1ca485c8c190c52)) (q (w 0x13c60c81010b52 0x401c2f6404f8c52 0x29b419d82330e0a 0x349460c90b901c6) (w 0xbfc15585a9149e 0x406027803b0aae 0x17b20b0c03b1ca1 0x212c29e8f3d08ce)))) (q (q (q (w 0x14bc08b8a0d045a 0x1ca42d48d25149e 0x1c042a486e6838f 0x3444367870b1b9a) (w 0x33d2128c52f0e52 0x39ac155c6eb1fde 0x94419e83070492 0x71c61483ef06c6)) (q (w 0x14bc5278e252172 0x30640b085a90e52 0x155c02781010812 0x582027d0a50c1e) (w 0x16fc68340418082 0x2eec39485a91a4a 0x10429b83730e06 0x58402786630c52))) (q (q (w 0x9cc55f83728083 0x1b042f684f5062a 0x14f420083a10d6a 0x28341168e0d13ee) (w 0x10240fc8557022e 0x4062d487292172 0xdcc31483e112a9 0x293c0fc8c290742)) (q (w 0x198c0208c190b52 0x1060b08729009e 0x2c72027c1f912a9 0xec48a425188aa) (w 0x105c0df908885ab 0x1edc107818112aa 0xcd638188310ed6 0x6fc3a0813102f5))))) (q (q (q (q (w 0x255420b83db0a8e 0x20c43b587b7041e 0x88c615433b8e06 0x1ca408b83ee86c7) (w 0xebe75f80e286cb 0x30642d487291c6e 0x14da020c1610082 0x10060b08c1906ca)) (q (w 0x32dc13b87431e05 0x2a040a58ed10882 0x7520a5c4b104fa 0x316c0bf842f0276) (w 0x12c40a588a3041e 0x1c4716825107b2 0x1e043b58d6b08aa 0x27ec55089d91062))) (q (q (w 0x1c0c41787cb104a 0x100428a8f9d09ba 0x1ca47128041213a 0x7565e381611832) (w 0x230213ec5a91791 0xaac47784018dd6 0x30641b2827d0a6e 0x1ca40ea852f0082)) (q (w 0x1872020c1610b52 0x7e402641d59aea 0x21fc8268f6f0fee 0xfdc077811f0216) (w 0x75449689a31e4e 0x175c45f82d50786 0x251456886870b7e 0x25bc22a88fd0e12)))) (q (q (q (w 0xb0c4cf8c370076 0x104608803b133a 0x2a843438e32809b 0x2d620eacdd5104a) (w 0x16a456885bf1a42 0x253c0ea893e8557 0x43320eac72d1292 0xb0e60c804d0b52)) (q (w 0x16fc45a82310c11 0x143c4298ad116c6 0xaac43a83d909f2 0x209441789d90f96) (w 0x253c49f84550e06 0x304416188f71292 0x75402685a90082 0x75602680411822))) (q (q (w 0xaae4828b9f11fd 0xf62161c1171f35 0x38b403882510296 0x24d446382c3110e) (w 0x1e044d590951bd2 0x1f2c4fd89d91062 0x2a841558d6b105e 0x52e22a8703104a)) (q (w 0x428c16d8ebd1101 0x391449784b50cf2 0x3b242718ba31b1e 0x52c1958eb30d0e) (w 0x27ec40d82ab1ad6 0x209441687811542 0x1c2422a87031062 0x1340ea80411822)))))) (q (q (q (q (q (w 0xaca026c4dd1832 0xb6c28984170192 0x1e2c33c87e105ba 0x2e8c6c784b509aa) (w 0x27644fd881b1c8a 0x209441687b70f02 0x1a1c19587031062 0x13602685148193)) (q (w 0xaca0a5c1bf11f1 0x1e2c16d87e11dae 0x1ac425a84d50cf2 0x276441887811746) (w 0x1a1c722882d1036 0x756381882513f6 0x38a155c72d0e95 0x119c62e42c38e5a))) (q (q (w 0x14f46eb84451e7a 0x45c5068bf719a6 0x22046dc86ef122e 0x5842d486eb11ca) (w 0xb560208661009a 0x230460282331c55 0x269c4a38e4d03aa 0x1c2449286eb12ba)) (q (w 0x4274026847f0076 0x1c0c41289d90b52 0x10431b816105aa 0x123a0eac1610586) (w 0x2492161c4990092 0x257406442d58082 0x75432882d50dd6 0x1c24381882d1036)))) (q (q (q (w 0x18dc026847f0076 0xe32020d09d0082 0x10428a404d82ce 0x257c24f90a88083) (w 0x3f0401d82ff209e 0x2aa427682708193 0x14bc6928957038e 0x3b8446a80c90cba)) (q (w 0xbfc2d485571f82 0x10429b80c98076 0xaac07141d582c2 0x7560ea81610aae) (w 0x42641e1844515e1 0x7560ea85368557 0x24ba16ad0a7119d 0x245c05f811b13fa))) (q (q (w 0x10437782d50dd6 0x34a4497411b81c6 0x2b4422a85d71dda 0xec37589ab12e2) (w 0x1cb42d482aa85b7 0xb6c0b08c190557 0x46c51781d50082 0x2fe4460411b81c6)) (q (w 0x26aa0eacee1045a 0x58437581d51aa6 0x46c381882513f6 0x47c3f841d58a6e) (w 0x3494202895685b7 0x1b5c66a8bf685bb 0x45c50683550626 0x1bac60c88e5125e))))) (q (q (q (q (w 0x9c217fc5a90082 0x2aa4233800f038e 0x14bc692895705ba 0x3b8439485a90cba) (w 0x58417f8536838f 0x71c81141d583aa 0x5840ea8a2f2052 0x34f20e3c0410aae)) (q (w 0x1d3c09e83e11e26 0x75641289fb1062 0x33d2138c3fd1ee5 0x16a413e852f1fe2) (w 0xc4c21442dd8e52 0x23044978c1711ca 0x1ca447781d50dd6 0x10438181610b52))) (q (q (w 0x230217fc11b038e 0x18c481482dd11de 0x46c01d82ff1472 0x6fc0e242dd838e) (w 0x1f6a17fc20f2026 0x2c5c08582690cce 0x83c4aa83a1183a 0x231c1898fa7114e)) (q (w 0xd964768935123a 0x7ac13883a90705 0x24bc37789170626 0x75437588e51182) (w 0xb74517870311de 0x106020811b038e 0x6ec25e411b8a2a 0x173c77487d3037a)))) (q (q (q (w 0x17c2ad87411612 0x404c0bf801b01e2 0x3f8c2ad41bb841e 0x3c442580390aba) (w 0x404c0bf80ef0036 0x13c40fa41bd841e 0x9b45ab8a0b09da 0xcb478541c7800a)) (q (w 0xf6c1d2895483ab 0x7d6835882483d7 0x1b8436b865b1c05 0x1b746c380e284e3) (w 0x58484085a9141a 0x13b40808b5685bb 0x32c43018009000a 0x3b848548cd10a3a))) (q (q (w 0x334c851811b0e52 0x1b8436e86d7022e 0x58484085a9141a 0x13c302410185ba) (w 0xdb41bc84ed0742 0x112c01a8b570b1e 0x1b9436b8117000a 0x1994506853d0dc2)) (q (w 0x12542ac431387c2 0x27644fd86050b7e 0x1c0c4aa882503f2 0x1c6425f83a107c2) (w 0x46c1898cb1089a 0x1b7408b8cd32146 0x58484085a9141a 0xdcc080866505ba)))))))) (q (q (q (q (q (q (w 0x4060b090812146 0x3b846928c691b15 0xdb216ec5a90e52 0x2b92189c7191862) (w 0x42941bcc84b167a 0x40422282dd0626 0x1b7437286e10a7a 0x45c5068cd30dae)) (q (w 0x42042d4811b0aae 0x16fc106410182c2 0x225c0388aab02fe 0x4f485088f7127e) (w 0x1c0c418876b104a 0x16a43948e371c4a 0x42040b081010a6e 0xb761d78372841b))) (q (q (w 0x16a43948e37041a 0x14da106d08102c2 0x1c0c41283e11bb2 0x5fa1d4c20d0202) (w 0xe8419ac3350276 0x30a41d7c071041e 0x23d44998927112a 0x1c0c418876b10e6)) (q (w 0x7b40f28608880b 0xf941c6831510d6 0x224c42241ed87aa 0x7e40fe821310d6) (w 0x1afc36081ed12aa 0x7b643487290cf6 0x1822214c1010a6d 0x147427686cf1586)))) (q (q (q (w 0xe84658800508ee 0x3f9c2f38cd11cba 0x16a42ab8fed0ebe 0xa5c34c86fd0e52) (w 0x4ac7fe884c885f 0x22444578fb31766 0x22e2230c29711f6 0x4ac0f2817f00e2)) (q (w 0x25541ea838d062a 0x1c0c418876b03f2 0xcd61078334891b 0x32b44b888a300e2) (w 0x123430485bf0dd6 0x1afc36083a108c2 0x20c43b58cd10e2e 0x1ca4381882513f6))) (q (q (w 0x23bc14b86990dfa 0x105c18b831488c3 0x22e410783fd0182 0x2c7414b86fd1136) (w 0x33b41b783a1213a 0x18ac2a984510876 0x10bc23086db0dba 0x1a6414b842911de)) (q (w 0x20c43db85572172 0x38dc381882f0f96 0x10141aa811b0dfa 0x1ca4712820d0752) (w 0x42040b085a90202 0x223c1d7836e8183 0x23a4466886d11b2 0x1dac10680c104ae))))) (q (q (q (q (w 0x389408087031062 0x30684081610e52 0xf0c375897711fd 0x58435285a90e12) (w 0x23dc7ab893e841b 0x14dc16e8e4f041a 0x20944ec88310ed6 0x1ca471b81010e06)) (q (w 0x8360b085a92102 0x14dc1078b151c69 0x30a41d083e112aa 0x1c0c418876b0b52) (w 0x5843948e250202 0x304077820d2102 0x1bf45c885e685bb 0x42e434c829b06aa))) (q (q (w 0x2e446f18cd08753 0x27ec1d081ed1582 0xd5437e8703104a 0xea485c86990536) (w 0x22120f6c72910da 0x3a14382867b0532 0x42e40f687170e36 0x1bf4394886d0fe2)) (q (w 0x3ad45dc888c83db 0xd5437e80ef0742 0x188c21a4299852e 0x3a14382867b0c56) (w 0xa5c14c87170e36 0xa5e37e90b90d32 0x2364447820f2099 0x7b473e8297119a)))) (q (q (q (w 0x47c10682dd080a 0x389406080ef0216 0x42042d4811b0e52 0x1c0c418876b0f6e) (w 0x154a060c1610202 0xbac36e866b1c4e 0xf0c6558d870e36 0x322a0f6c5a90e5a)) (q (w 0x1d02106cae517fa 0x3eb214bc1bf1682 0xa5c77488f907c6 0x83c0dd813b0262) (w 0x22bc2718f331122 0x240c47f88fb120a 0xcd214cc8ef13b2 0xb7638188310ed6))) (q (q (w 0xb7419ac6eb1145 0x20b440d865100e2 0xb761e783a10e06 0x226c4bc820f18c9) (w 0x1edc1d083cf05ba 0x19b216ec7031062 0xa5c37e83550536 0x404c4f3813111ea)) (q (w 0x24144488039041e 0x1dac48187ab11f6 0xa1a1d4c11d01de 0x1d0c3bd867305fa) (w 0x138c0d98b710e82 0x4c445188a70656 0x1c4826817d041e 0x194441289fb0f02)))))) (q (q (q (q (q (w 0x1dac77e882d1036 0x3020bec7031062 0x3c3407140c19ad6 0xa1e84081610b52) (w 0xc4c1d7c4c90e31 0xa6436e86e505ba 0x42042d48ab519a6 0x20c43b587b7105e)) (q (w 0x209414380c10852 0x36c214cc1610e06 0x83c195829b02ce 0x25e43e886fd06aa) (w 0x5f4493889b1172 0x3bc08f811d0752 0x10a4477906b0532 0x1edc412811b0c26))) (q (q (w 0x420405387031062 0x3066b580c1050e 0xfba0bec3790625 0x1bac3e042998e52) (w 0x47c0c080591802 0x1dac14c80ef0216 0x7e421487031062 0x16a408d8729149e)) (q (w 0xb760b080c12102 0x1b8429e844502f9 0x334c36b86dd0dca 0x1320bec5a9156a) (w 0x2dac447404d8536 0xc4c3a4832b0742 0x111412b88ed119a 0x334c0be86dd0dca)))) (q (q (q (w 0x29420bec5a9156a 0xd5467d838d1602 0x22bc14d820f0dfa 0x1eac482889111ea) (w 0xcea189c11d023e 0x4104423433b91f2 0xcec4f18895111a 0x19409581310e82)) (q (w 0xc8c0c0817b00d6 0x3bf47a6811d0f6e 0x1c0c418876b01de 0x2234821884680cb) (w 0x83c10c89e3112a 0x41ac189865100ca 0x5f4077811d1e9a 0x20b43db876b1036))) (q (q (w 0x14dc3818831104a 0x404840811b05ba 0xa1c0b080c108fe 0x7b407140658eda) (w 0x58408b80c90183 0x26a2064c0652102 0x21d47ef8dfb1faa 0x46c01d80c910da)) (q (w 0x326032908102c2 0x40616882cf2171 0x91c73a80490129 0x37ec1a68fd91e3e) (w 0x4043c380e305aa 0x46c32c87291c6e 0x42041b081610b52 0x256064817500ca))))) (q (q (q (q (w 0x25484080c102c1 0x1b42878b2a8183 0x34a4493893510a2 0x1094188862b08a2) (w 0x1a043c38a451916 0x7e41238f510e0e 0x426438d8e851866 0x3f7c1e18dfb1b0e)) (q (w 0x46c01d872d05aa 0x42041b081610b52 0x30407780e300ca 0x235201dc0c9012a) (w 0x14bc1ad4095a14e 0x38a060c65b0e52 0xec04a80c10556 0x42040b085a90236))) (q (q (w 0x14746e4403b80ca 0x21b404ad0b906b6 0x1964668867b12be 0x32639485a91c6e) (w 0x3e1c506886d1915 0x32436986db0dba 0x38dc08087870cb2 0x252064c7290b52)) (q (w 0x2563948e370cb2 0x3c12e8dff11a1 0x1c0c412906b012a 0x46c2ab86590192) (w 0x19484081610b52 0xe8402740c98076 0x112c219836919de 0x29c6698f3b0dca)))) (q (q (q (w 0x14dc2d48a0d12be 0x4204032803b07c2 0x45c29b404f82c2 0x13e840804f01c7) (w 0x143c0bec6851071 0x18ac1f285d7065e 0x24d402988b310a2 0x6341168243124e)) (q (w 0xa3403c8cef19aa 0x1b94370844b0942 0x334c79d8d2d0dae 0x16a4506895f014e) (w 0x42040b0811b0a6e 0x13c064803b00ca 0x1c0a027d08101c6 0x14e027803b03ea))) (q (q (w 0xa5a071c6fd1d55 0x3ba409d81ed8262 0x2254271820f0376 0x249c499892f126a) (w 0x22320ddc9d91ad6 0xf547a98955041e 0x1e1c0dd80e31e76 0xe841e683bb079e)) (w 0x1dac3db882f104a 0x7d647787031062 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,815204864639705113),(16,207994783005536658841307095046),(17,124521868339641412000743429),(23,4564086918821590725477637479866501),(29,9335011834545096548416),(32,9335088446317437706327),(38,74357461157846294518292615),(39,76472417304387148476768280),(41,76472417304387148476768311),(42,1035941177416278183),(46,10330568516987066195975),(50,9335011860384760791127),(74,42041723999408752877885352179169304738),(77,959382182773817476),(83,117111411613843),(89,9961593115210722435078),(95,76473450290564168848580770),(96,5132046386646576279031591178936482),(97,108313439338637),(98,549707643026093256057979797638),(100,76473450380645503217762391),(112,34154847921514998585786385),(113,1040435979809628326),(115,7342691439533838475398),(117,116010960257179),(124,5829873772402676318229),(126,954848886466486293),(127,170980568129567),(128,9445872508950931792053),(134,792726454089752592),(141,1139537163857109079),(146,954862087519273109),(148,1080969471806218304),(160,119998505593084561080967172),(161,14647106643980540108804),(163,2515281262251981731506388558430236),(165,2150098845719558013830939430526982),(166,212945636025492529259076435972),(176,1139533865322225751),(185,7896021713497137275014),(190,72237487154560795209613360),(201,1657456611449176144),(209,75564874335441879278280851),(216,436900847075967008),(217,89464348029139843910148101),(219,7933018794881413316728),(220,11806335077677747380245),(221,39191118190426288574942267895695393433779322667033),(222,255940361803194272529331818681032604203604936172445718),(223,14942159953224739758086),(226,8194885795656482901271741005561885),(227,1508149236325473505555065350977858699055074614259836207237),(234,89464680084040120937947153),(238,2398355975300804935697),(240,11806208965891655467037),(241,23690420328),(243,77380144799410671112675479),(244,557121078272726585324201902213),(245,4464580475937045610525),(246,67297846576724020700452421334271713286),(250,189339001193864131686712232406739789720215364435361817),(262,77380587498728999716429986),(296,812120101642940573180854870041),(297,3468280653921994932253),(298,1139531116677685405),(306,176475777458198),(307,9445872512247319142568),(311,94569275629700),(312,1040447525889581191),(314,1071984270166614182),(315,2150190453584585897409895756611588),(318,9335137992516583399625),(321,886453928013460628651850924038),(322,10847144907794660253702),(331,8215069157966257656968425051930630),(332,76473450434695849598845076),(334,819750800968704134),(335,1035927981531660455),(336,1035923583082487942),(337,1035927981531652230),(339,1040449725718405270),(340,126455917781094),(341,626470203729573507253239455913),(342,5132046386947922168615372374401169),(353,1044949476249731207),(354,725166955476254736),(355,307041168527758110209454997532),(358,8855482117500010045603),(361,102266259734690),(362,139101174259764),(364,8560226109437798195345),(365,64381978300462753186365464),(370,633901773896658338972136079520),(371,76169411045732989051043988),(375,9445872513900076564684),(380,1396146124343336982),(383,3568500366793346693032449944603238202729480198),(384,67297846594059412490856930431153152006),(390,2854830263308669372652535903918587480829583510),(397,539068415982747392192498287055545553076265),(401,1441187618040913952),(410,10469974044),(418,13208377720715449393231),(419,1085473625552068770),(424,348491185450995819825113599528954009231447),(425,8855301951524280041616),(433,76472417218844597771542673),(434,23112671019667385081372169967250913949707883757593),(441,12214804534),(445,348491185451025536430685546725948682592321),(449,104465886920854),(453,13023869716791220797448),(457,3210026233041032314905),(458,1878035133500973082),(461,981889732597473426),(465,72544072477963946053329031),(467,1441220604597854240),(471,9335178522163913728188),(472,8265100717857529208985),(474,77379554359464781218594973),(476,851279847053607069),(478,8560329695528098078856),(482,15975024496765919461384),(488,23690199102),(489,702628069370306588),(491,3925366735148544090211014647609288722236047389),(492,99135754491495030974652441),(494,1000352269977598010409147957277),(500,210013029621791),(503,633901773564549396597950447764),(511,549703412597462412191520178318),(512,10604191774),(513,9076662876011016405140),(515,105015575683230),(517,120960574726291),(518,3210026233039757189140),(519,11806425149670295044137),(521,14130498728526183006240),(527,1080973868241920017),(528,5903647236803349586055),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,574474000446768720772995268740),(545,12027664488512367419398),(550,112163609419908),(551,116561924366468),(555,6936863888217669286326006142279687),(557,262474421489161483201370275844),(558,12027736550504854511622),(559,8892168410377017901201),(571,963883583378350214),(572,1035941177416278150),(573,31435871731111196889522201),(574,70126184003803232857030790),(577,99135754550044025355288644),(580,9335065928325274370248),(581,819741999438700567),(585,574468258971620402400817381508),(590,15053020595190753755202),(592,923326993851793540),(594,932334193106534532),(596,1153045214430617760),(597,77380144799411770892746909),(598,119860593524899),(601,1013410532143866004),(604,111225344864159681416372293),(605,633901773896662832675353378978),(609,9445872513900076564689),(614,131957301944492),(615,72544293924463971663061140),(620,108312969494662),(621,108211847831768195266109472),(622,13422764104),(624,869298644079050780),(628,131957436063921),(629,594281041739417590175926124679),(644,17614238560735380225211535125561524228),(650,15436030054),(667,10201538584),(675,14905446628855839596585),(692,122060220711062),(695,1013428127551529110),(697,14362288214),(698,1878052727834763290),(702,72845455382635813050351751),(706,257515709381282286892631638024),(710,609133602644441514852582883474),(722,1153060607526084765),(732,16912416869),(733,633901773380077451713015414940),(739,633901772531387595688678514841),(741,10330505466592283009044),(744,188022595969046),(755,1071984270166769830),(757,13208364209366676987945),(760,74357719596934553157623974),(762,633901773564405264917200126111),(775,1884387),(776,62871559003799854209179781),(778,8276094662233603991441753449431069),(781,3837386676580274069545),(783,8043739798320541401236),(787,1860180166660710432),(788,126455112474729),(803,7584161833),(805,92369916469353),(821,131957301805228),(823,1044949476249747589),(825,4549872033103682305615650370734579180217376834),(833,105015844151461),(837,13208377720715449131055),(847,131957436235950),(848,131957436039342),(849,131407076245678),(852,959374485387387033),(868,5192893617573372682423985964941481),(874,905298849701363728),(889,14228103288),(905,7046948992674494054417),(915,4058752127208505458726),(923,170428664832022),(924,1769950938648330244),(925,227053513662486),(926,31133418915280303409061913),(927,1751958533056086060),(928,1823994134176776196),(929,1842008532686258180),(930,9076622342513382047892),(931,262474118076930293647676858374),(934,31133418915278655752429609),(935,3547447),(936,2029313002487754702868),(937,2287643980713353723912),(938,63472786966907651102848931733105393708),(939,3318031),(940,556749474090244277097970156648469169831942),(941,3547409),(942,990910129817165981),(945,27808430103891370167140360),(946,3449113),(948,3514649),(949,3547417),(951,3383583),(952,3468267126628559306774),(953,3547423),(954,10330424401798990340103),(958,3350823),(960,3547433),(961,3481897),(964,8560329699926614810760),(965,14499618272979467206722),(966,1783483730447679532),(967,69823325219978483592323225),(968,1819512527466643500),(969,277332120402588641210264829996),(971,152458630924802334858062705820768063848457),(972,11252991316006586122306),(973,62870636653085369849487502),(974,3449143),(976,9445602263833748308143),(977,14942340130748496445506),(978,544758000333995134208894566557),(979,959372835784401053),(980,7674777890300112208007),(987,3547457),(988,3252551),(989,633901772346920148354513182865),(990,14462706768234515324934),(991,3318087),(992,80273342496868),(993,30830486416546749686530052),(995,34155954825245761330159633),(996,3481929),(997,3514697),(999,1860038329325281306),(1001,14610298737421724516418),(1002,954843394345042004),(1004,1134987379439861884),(1006,819735405523927094),(1007,2941239),(1009,3579091739247999762464),(1015,1035908187637710950),(1016,684627416702812184),(1017,14942340134597927993410),(1018,609134207402548785087855706262),(1019,1008886589873487968),(1023,194070111068215),(1024,810728206269186100),(1026,14610298741271156064322),(1027,3449191),(1028,3481959),(1036,77380144655278989489987729),(1037,3481969),(1038,60450718591158053488549913),(1041,1040432130780553366),(1043,9445602263833748308127),(1044,3449209),(1045,118209782243481),(1049,139102919499976),(1050,53331683188767),(1051,4422080338314117699579800034803847),(1061,76472860084835697019748486),(1069,170427993546777),(1083,815249400364433545),(1097,596749970605233053198351302801),(1100,119860593524856),(1115,711649014467035166),(1129,968387732626989206),(1131,7268841412844082880644),(1134,999917328266420359),(1137,56826646987983072070380302455355416580),(1141,1860034479222349855),(1143,47833118138393),(1145,869295345544487036),(1148,14905446628856040898589),(1158,210560637919254),(1181,29319919527907518755242016),(1189,16107864176),(1194,4464580475937247166496),(1196,257520848090801437952241180680),(1197,1736825),(1200,824258248953725061),(1203,80273342496888),(1204,1080963974248079414),(1219,981901280825409620),(1226,1396149973036556313),(1241,1080990367829262441),(1246,4169428084752600662048),(1251,2398346975798534316054),(1253,2892057),(1254,99517413433477),(1255,1107989974220185750),(1256,210013029589023),(1257,28412966809682178847457288),(1258,1265564827913945120),(1259,8032705744873831707113114852130845),(1260,3383639),(1261,3383607),(1262,29319919473846178935898120),(1263,154485544902678),(1264,2287643980713353723924),(1265,959366236432547868),(1266,869294244891959444),(1268,210014305050686),(1269,109959283875945),(1271,6752283041383740113016),(1272,3468379716618840883208),(1273,23019110462),(1274,138003474981012),(1275,9445872506202152935572),(1276,51682885427231),(1277,3383679),(1278,5838921759),(1279,84627943612266493228793864),(1280,959382182841196677),(1281,1130520617948717189),(1282,194071185047614),(1283,1153060609405583580),(1284,1013402835562471559),(1285,869299742987010207),(1286,990909030104211609),(1287,279805582186631672750512799761),(1288,725145517147291678),(1289,9998612718994336612418),(1290,732917933985560745725237952520),(1291,3514721),(1292,3137889),(1295,64987179143083960426365063),(1296,4989943235028163120981304092057673),(1297,9445818439364976574609),(1298,1445708813008764960),(1299,240188780329896536974230421536),(1300,1040449725517078678),(1301,9076811512392851906713),(1302,18858360894),(1304,1013427028241260745),(1305,279803768797938281253037219872),(1306,65894390187793823386845316),(1307,210013029670967),(1309,4169428067158266871840),(1310,495431697299800096),(1313,135802303979668),(1314,869296994543542434),(1315,990909029768831124),(1316,1441187618577842208),(1319,9445818456959310438560),(1321,1024120),(1322,1040442026653720711),(1323,34156213174255431560249392),(1325,689132664657707060),(1326,1153060608666992819),(1329,968374537145360519),(1330,103366241001619),(1331,117110606307475),(1332,33249297426092078395867158),(1333,7933005284632488460420),(1334,9445872513898734166197),(1335,120960709206164),(1340,1126035162209599666),(1341,9335065932172423872669),(1342,1720437186975481918),(1343,1139527817807241369),(1345,9445872508950931939516),(1346,9445872508949925167261),(1349,1139511323186667668),(1351,72845455265533976401526924),(1352,4058707070319363227680),(1354,1860048775423967294),(1355,9335178524913900683425),(1357,108206793860793940805820520),(1358,74356870862035935812698271),(1359,1013428126947205270),(1360,3383655),(1361,116010759012502),(1362,9445872500154973159629),(1363,9335178533710127866013),(1365,227055460081686),(1367,34155733495849772466307094),(1368,869294244422164616),(1369,968374537145335958),(1370,1139534415078768788),(1372,8892235973167320187016),(1373,9445872482559699689625),(1374,1040445326731427912),(1376,1040435979809603719),(1379,1855518784765788192),(1380,2629929),(1381,188022998622278),(1382,711652310518341665),(1384,508963389050642505),(1385,1441205211434975263),(1386,3449161),(1387,257520848090832965900827885576),(1388,7859209291242790887558),(1389,257520848090832965900962103304),(1390,170981440626743),(1391,51681207705638),(1392,5829855722268025618455),(1393,77380587377131809374748832),(1394,1139514621721690274),(1395,3449129),(1396,100617461989524),(1397,968373436358566035),(1398,9335160511064274591891),(1399,9224480039474923405475),(1400,9445872497405590012092),(1401,13614134027244725207072),(1403,2064505),(1404,1139511323186667653),(1405,5132058759699407531524040141357188),(1406,29319919527907518889558048),(1409,1950076232515354632),(1410,9445602257235269116061),(1411,16980287645),(1412,1787965337157812228),(1414,99135643779503741924089881),(1415,10330613552982870114321),(1419,103366375415972),(1420,257520848017045989605989679112),(1421,99136086640987943144570948),(1423,869298644079460514),(1424,279807698175895012607363776544),(1425,515043811359123902082040602744),(1426,16912449621),(1427,7379454324941129851014),(1428,99517749108884),(1430,968391031363379333),(1431,900799097895395409),(1432,19647332181193240051105800),(1433,8560226109437932347527),(1435,864776896871931929),(1436,257511174986999933356833144849),(1437,257511175503540295367743766536),(1441,106389641590200916993515552),(1442,9445746396615620960409),(1443,1445673074249875464),(1444,19647258394216945212899336),(1445,10330505466592283009046),(1446,436884902009634847),(1447,4169428086951623770150),(1448,63475357754257671850197139),(1449,959367336615452819),(1453,7748727293939270622022410609287230),(1454,8302025743298779676831),(1455,66499000599473590939918484),(1456,999917329071923359),(1459,8302025743298712887456),(1460,118211795779732),(1462,210012559908895),(1463,279796513545776008663348224020),(1465,89464679944432381115809817),(1466,1153060604975915181),(1467,7822122132367738052740),(1468,103366643851432),(1469,72845455265533977341075592),(1470,210014305050718),(1471,3137895),(1473,9076811512392852299974),(1474,1108009218089869510),(1475,1108003719121903763),(1476,118210789040275),(1477,968374535333118072),(1478,900799093062967305),(1479,9445818456959444811983),(1481,8892375589155761168519),(1482,7859263343234412232836),(1483,9445602264932722991264),(1484,4169432582853663203376),(1485,91819959591047),(1486,815249399827603589),(1487,1612350795918647366),(1488,74356797043533342997471385),(1490,9445872500153832251552),(1491,77380144655277888233537695),(1492,9445746393866908729503),(1493,9445818456958974943392),(1494,8377244288122392044371283758735433),(1495,87971199107205),(1496,1139510222534189209),(1498,9445872497404247711892),(1499,9335137974922383736992),(1500,1040432131183337631),(1503,9335065917328345809041),(1504,75564874335441879278280861),(1505,4169428084752130695193),(1506,103366240837765),(1509,9076843046387410083975),(1512,99139185693982980500168729),(1513,124806717800596),(1514,968391031027835033),(1515,9445872500153832145056),(1516,1067447680156934276),(1517,8560244127685135638726),(1518,1013430327111630998),(1520,131952670613609),(1521,1040432131183132807),(1522,9445818439364506919072),(1523,6383334645262242160775),(1524,1107986125795221654),(1525,76473819180408546650243222),(1526,1040435979809628310),(1527,2064508),(1529,9445602261084432236694),(1530,66497856797758229383905413),(1531,66498779207020608142491780),(1533,648584321401495593),(1535,959377233696587923),(1537,532369531816794499237045960839),(1539,77379554359460933129224351),(1540,954848893111279751),(1541,1139516821281816738),(1542,959382179284066437),(1543,77380587588825184137027737),(1545,11275640973),(1546,7379517371482253041727),(1548,1474681),(1549,77380587377132908953485472),(1550,103366375415956),(1551,14094443002827449352254),(1552,2064504),(1553,4169387534761150717984),(1554,7047444454062500708488),(1555,103366241173637),(1556,9445872497403912167592),(1557,9335011867534740947101),(1558,812122821762991257833175326725),(1559,959382182505652371),(1562,9076766473643772076103),(1564,869296994543485073),(1565,4169432591648816554025),(1566,14647012062339038109700),(1567,7416248718502241697832),(1569,210013231112254),(1570,210013231210558),(1571,123314603042287727034376258),(1572,990909030104211589),(1573,64079746868077093224218708),(1574,923348437818286213),(1575,8523395679379461947524),(1576,111225344864159682825683021),(1577,1130538760830238870),(1578,25635987503),(1580,1261089811427696648),(1581,10330361346456203501573),(1583,4464580457792821968916),(1584,495449291633688608),(1586,11806425149670160670752),(1587,1736788),(1588,9076883578784056991945),(1589,983125),(1590,212),(1592,64080743203954847623741572),(1594,7859128224801036189853),(1595,1396149973036507155),(1596,7895918079571503816727),(1598,7932969245937045520414),(1599,1585320401255530525),(1600,968389382095954055),(1601,981897982156111924),(1602,74356870952119471957000312),(1603,3088713),(1604,14228062309),(1605,77380587498728999716487330),(1606,15053002578593220976646),(1607,118210788769887),(1608,1139527817807437981),(1609,99135754568056224505602065),(1610,97318054699140),(1611,1085494517682479270),(1613,1396151622303997977),(1614,1139516820879220884),(1615,4464580457792821952520),(1616,62870046294216368882516103),(1617,1139516820879220900),(1620,299484210213223333887750577621363996172296),(1621,77380587498735597255950484),(1624,130305551278212),(1625,12101960372664677203976),(1626,12027664488512367419431),(1628,8117535783463230546077),(1630,7674638256168252850309),(1631,122060220211335),(1632,1040455223410417811),(1634,12986944728737324933137),(1636,9445746397715132653728),(1638,905323041642455173),(1639,76472859994752709356159124),(1640,9335178533710866424028),(1641,1139534415078654100),(1643,3579091739247999451158),(1644,4464621025928227135520),(1646,855784546259615879),(1647,815239503753126021),(1648,63778253305456582278062212),(1649,609136020496080754009288392838),(1650,720663361822457991),(1651,87421443252359),(1652,77380587593332631719485585),(1653,8153897781426361991190),(1655,87971199090823),(1656,7859218307238809895077),(1657,7859137233649155645572),(1659,5903647236803349586053),(1660,5903665252851260727429),(1662,1108003720128938134),(1663,66498779297103047728365716),(1664,12618036868861838041110),(1665,855784545655709831),(1666,995348850271567904),(1668,17614238560735380151456110419145769004),(1669,1035925232349929606),(1670,4169432582853663203336),(1671,9445872506202488479932),(1673,24092983358),(1675,120960574963845),(1676,887312492832915590),(1677,66498779337639292866560134),(1678,11806208971389683367967),(1679,1544788004341030967),(1681,1585329197751197713),(1682,9445818456959444811977),(1683,990909029500035205),(1685,9445746397716005118153),(1687,74357129229057803783684231),(1688,8302025743298712903840),(1689,1040449725517054102),(1690,869282149525799060),(1692,9445872513898734166173),(1693,9335178530960543547549),(1695,626470506219336877185846263984),(1696,62871263855893024783581320),(1697,9445746397715132317841),(1698,1108003719927685270),(1699,6235715653377287422097),(1700,117112082899092),(1701,2398355985748178763798),(1702,12986944728738600329247),(1703,11806208975237504303121),(1705,1720437186975244343),(1706,1108007568553951367),(1707,131957301747884),(1708,999917328669024391),(1709,999917328669073543),(1710,11806353092075787255839),(1711,74357129229057803179778183),(1712,9335137999112780685444),(1713,10330505461644010897425),(1717,67),(1718,238048629940246),(1719,1139528917520589001),(1720,12987016787982039588881),(1721,1153060607593439420),(1723,8560226109435851899015),(1724,138003609215111),(1725,80273342496821),(1726,11806208975238779346969),(1727,1013428127148531847),(1728,1441187618913247257),(1729,11806208974138932191257),(1730,968373436022988947),(1731,9335178524913699397813),(1732,1153060607123661005),(1734,111225344864159680946511889),(1735,111225344864159681416273961),(1736,210014103412791),(1737,4058720597062372016160),(1738,7416406367030597566612),(1739,72845344589573134576918664),(1740,128108541313065),(1742,11806353092076257116189),(1743,8228180212511533465736),(1745,252),(1746,1040442026183917703),(1747,990910129817165977),(1748,1108007568822427798),(1750,905311496300576903),(1751,905324141154082951),(1753,9445746397716004733009),(1754,2630048225702947489512028332893629458949722828631852515332),(1755,1139534415078768836),(1756,990909029500002437),(1757,959366238378950809),(1758,108312164221061),(1759,9335011874132817518745),(1761,8744801642614070255814),(1762,815235655193903188),(1763,131957436039345),(1765,1040435979809603750),(1767,14832672917),(1769,711647912471830561),(1770,206716307120201),(1771,1013429776953188487),(1773,1040455223679312073),(1774,792726454291046533),(1775,815249400700018821),(1776,999917328065290393),(1778,123625283051928447866822660),(1779,170981642264638),(1781,176477455261727),(1782,255046177048793809617839972374),(1785,508963389251969097),(1787,9335065929424987136153),(1788,116010624778388),(1789,9335065917328211648672),(1790,7859218305040390627481),(1794,12987016787981905879113),(1799,8264843959344669401113),(1800,1441187618913255455),(1802,761196308224704645),(1803,9335137996365679403184),(1804,1139534415213011092),(1805,1139543210634780829),(1806,9445818464107210014769),(1807,197369921331294),(1808,8194885795656483031881627421900829),(1809,9334921796642577686697),(1810,1153060607123431581),(1811,1153060606586691772),(1812,77380587498739446620586116),(1815,3468379716618840866835),(1816,1396149423549374502),(1819,9445872508950931742893),(1820,1540282755445891091),(1821,954862087519248519),(1823,968373436425642131),(1824,1013416029299310728),(1825,131954818097257),(1826,210014103625815),(1827,9798992004),(1829,68010268423848631332905102),(1832,15033376864),(1833,1835104),(1834,262472003526792244406432153644),(1835,138553498476640),(1836,16913268832),(1837,1013429776952729733),(1839,693306872718404111996998115353),(1840,1585320401457225760),(1841,252559716987521837668862312452),(1846,111225344864159682556985361),(1847,1000352269719158940293994381341),(1849,122060220588179),(1851,9445746396615688069273),(1853,3468379716619243560980),(1855,8560329705974398263431),(1856,13503521126143398363185),(1857,8117526774614708363397),(1858,1153060608063275196),(1859,959370086870941849),(1860,74357461301979076927676551),(1862,227056735281214),(1863,9113650949646215086233),(1864,99135754595085519656919108),(1865,1860034478551121945),(1866,5903665252851260653701),(1867,1540282755446136851),(1868,819750800968704151),(1869,3579060199205053530137),(1870,3800466176181140906009),(1871,99135643833548586854195225),(1872,1139534415213011140),(1873,120960709206149),(1874,1139534415213011077),(1875,1441187618107940889),(1876,1013410532143865992),(1878,7932820615056929751176),(1879,1860043277261791305),(1883,12987016787980898795549),(1884,3210048756535586398216),(1885,135802303979684),(1887,9334921796642577678504),(1889,959370086871089305),(1890,34155954870289455863308317),(1891,4058720593213074628633),(1892,13208377720165559361609),(1893,959372834039341206),(1894,89466598545441379722797081),(1895,279807395833728110513388732462),(1896,89464348029149190027550728),(1897,210014103412795),(1898,139100368904339),(1900,13577312602188096856112),(1901,633901773527601860307670442137),(1902,99135754491495030840434713),(1903,15089828501747556081668),(1904,1139543211977121952),(1905,227056735281246),(1906,1860039978256883737),(1908,122113314206249757130063904),(1909,1819512527936544812),(1911,64382052218053883451351185),(1912,12986944728737794744349),(1915,12987016787982040137801),(1916,227055661408278),(1923,76472859940702366867890324),(1924,626461740068109465145184551058),(1926,9335065932172424028328),(1928,8523220018653901873175),(1930,111225344855152482161532945),(1931,8117436686677363105945),(1932,1139511323186667673),(1933,5192923324203904674261184871137439),(1934,9076667379610442629270),(1936,210013029621815),(1937,59847953106111429574983815),(1938,135252682399907),(1940,111225344855152482161532969),(1941,14093821435703147896863),(1943,76471236537145840095379486),(1946,111225344837137533896237097),(1947,1035947774888738918),(1948,8523332621290513662121),(1949,12148039828),(1950,8560226109437932413063),(1951,824246153117728888),(1953,5756032705080064180249),(1954,77380587377129060528570528),(1958,10330568530181138620436),(1961,860288145685758111),(1962,981897982155915292),(1963,84628017435285879810891796),(1965,77380144857960215047700649),(1966,77380587377136757714043042),(1968,869299743725289634),(1969,1040432131384615062),(1970,495453140528119846),(1971,74357793388417197140197542),(1972,855784545857036423),(1974,54408155911284314405404804),(1976,15089819494548301324294),(1978,824254950418931862),(1979,7822243731756700311687),(1980,76473450434700800018735264),(1981,702645112807268373),(1982,1013396238090027156),(1983,9076622342513583374484),(1984,58035486812987758201766036),(1985,74356280534697629862477956),(1986,716156463525953656),(1988,1013429776952729720),(1990,9445818456959310102673),(1991,1013432525396369528),(1992,76473450434699699634307231),(1993,77380144848943670346776751),(1994,436899747228549142),(1995,436896996973273113),(1996,62870636594528677679530000),(1998,85),(1999,1035927981732978822),(2001,6678505071188846551193),(2002,633901773896658350518820323481),(2003,139102516584605),(2004,15033172053),(2005,1013431426018943123),(2009,8523220018653901873302),(2010,9445818456959310471328),(2011,77380144848956864352297136),(2012,74357498236005668106084518),(2013,9482765930569507987520),(2014,1139534415615606904),(2015,13208364209366677250121),(2016,9335137992516583301273),(2017,9445872500152221368477),(2019,62870636653088118829883534),(2023,6862963503626974257287),(2024,12080578645),(2025,131949449257033),(2027,1008906378532282399),(2029,65978281828455),(2030,9445602261084432228505),(2032,76471679394125893476884642),(2034,77380587593326033643094178),(2036,1085495618804056136),(2037,77380144848956864553672879),(2042,111225344837133135849709616),(2043,59848063818106017361830023),(2044,8560302670631597645960),(2045,3210026233039958515732),(2050,4990047236500344072464791652958343),(2052,77380587588825184539951257),(2053,84631006019504898245337108),(2054,122113314174702018609119264),(2055,6490980194982786906593577578848288),(2057,10330469431197724491796),(2058,702645111263600673),(2059,19647332181198187853430801),(2060,139100771754152),(2062,77380587521253595392835737),(2063,109962438058089),(2064,274853518764904977228000968708),(2068,126457259958377),(2069,1080949680596918300),(2070,131952335069289),(2072,983093),(2073,1474680),(2075,124825723405301817501294636),(2076,14228553812),(2077,12080578661),(2078,633901773527655908451336527992),(2079,8302034753246746378385),(2081,8523301086194899755143),(2083,990909029164556421),(2084,76472675563307229744988190),(2085,626462042594428500469887541273),(2086,4464440851152645595156),(2088,3579060181061500870676),(2090,1335349),(2091,135252212474006),(2092,68009715161141307633746065),(2093,84628386433217748785111057),(2094,1139532216055480440),(2095,860289795288826018),(2096,154487893975062),(2097,9335183021915317543032),(2098,702627516929810457),(2099,1441255788969713689),(2100,114912388489348),(2101,1860034479222349849),(2102,68010121088617062100770900),(2103,68010305560557000307499128),(2104,53),(2105,76473450434700800018342033),(2107,1720461927127900225),(2108,36573843402994766265679897),(2110,3468379739159299039239),(2111,1474612),(2112,180),(2113,1540284404713578521),(2114,207262304362518),(2115,1860091655303389209),(2117,139102919499972),(2120,1481740908562669641),(2121,255044061059611529606949142536),(2123,116011228913830),(2124,5192923328738557202039398836117673),(2126,11275280424),(2127,900799098364567561),(2129,76472860084825802690330777),(2130,1335417),(2131,139101174407331),(2133,6641530511650326749316),(2134,495212287326127234760543903769),(2135,9335183028512857096392),(2136,633898146602645627224366383278),(2137,77380587588825184137257160),(2138,65894242622850078675615876),(2139,76473450434684854616735897),(2140,77380587593326032837787810),(2143,17678280272726256659062871672742953437620349178842547730325533),(2145,12986944719391476154397),(2149,544758000001782588701643317396),(2150,9445872497404247711912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c0fa8c1d06e5 0x32403290810236 0xcd2029c04f0076 0x20c43b5813d2026) (w 0xa4407141f58e06 0x404c0f688f881c7 0x22540dd8039041e 0x35ac49389330fba)) (q (w 0x6ee1ea83e301c6 0x249c49982970f21 0xeac18f8f631ad6 0x1054095813b0262) (w 0x83c80981eb12aa 0x1c0c418876b0f6e 0x22340b38f6283d7 0xd940f589e3112a))) (q (q (w 0x4747a681f50376 0x14c077810b023e 0x209441787b70ed6 0x32402787031062) (w 0x19484083610236 0x3cec425404f8076 0x2952029cab504e2 0x125c2f385171b8e)) (q (w 0x304236829300fa 0x42c08f886d0fe2 0x196c2d48053022e 0x9647dc8aee80a7) (w 0x1b8413884451096 0x2ad466986d70dba 0x79c7b140c98cb6 0x1ca406088ad11a2)))) (q (q (q (w 0x4ac27541bb8b52 0x1f7444a81bd00fa 0x11fc30988d11166 0x46c06480ef1e9a) (w 0x6f41d1888c83cf 0x3d8c166812b0872 0x3d3483581bb03ce 0x3bc085811f023a)) (q (w 0x20943b589d90192 0x196c02987031062 0x19401d804f08fe 0x58408d86132102) (w 0x239432488d88077 0x390c80f9081012a 0x5842d4811b0aae 0x11b456c404f8076))) (q (q (w 0xa6436783030bce 0x1ca429790b90d32 0x18b42d4864b17c2 0x16a485280c080cb) (w 0x13c01d8c1900ca 0x3fea04ac11b02c2 0xaac094820f01de 0x32408e80952056)) (q (w 0x13c01d806500a6 0x14e08d81611832 0x1f41348ff906a5 0x10e46d28a5508da) (w 0x40b4029896901c6 0x42c08f80950556 0x13c60c80650192 0x46c0b0803b0c5a))))) (q (q (q (q (w 0x13e39589508077 0x2b42029c03b2065 0x25ec4da89c11f76 0xec8184065809e) (w 0x3062e28ada812b 0x3b7c24e85890fc5 0x247a064d09301ea 0xec4a840e38076)) (q (w 0x122424f85ec8237 0x180c30686dd045a 0x16a485990091f4a 0x23c42e383508253) (w 0xf5456341618076 0x38720ddca21175a 0x4174388893b0d36 0x6ec36b8e830b06))) (q (q (w 0x389401d88a9042e 0xb4c1aa8c270742 0x377c80c8dbb09b2 0x33cc1aa8007000a) (w 0x25442e2874d126e 0x26b4331888902c2 0x241c22a89a111e2 0x274a0dec03b00a6)) (q (w 0x2b6c27d85010192 0x18d403882110b8a 0x26ec4d689071152 0x115401d89a112ca) (w 0x6f60de80531c4a 0xf0c76d85b31851 0x79c762895083cf 0x389401d88a91382)))) (q (q (q (w 0x1c410880c083d7 0x22a428581eb1112 0xec4d089071382 0x6f44d98e2508aa) (w 0x1b5c0dd40c180a6 0xe8438782170aa6 0x36ec1b488a9006a 0x26b408b8cf31e32)) (q (w 0x22a20ddc3550076 0x143443383630192 0x274c56d84fb0a02 0x87439e80711192) (w 0x1d3449b81bb1112 0x26b448386350b8a 0x14c4d089651376 0xec060806508aa))) (q (q (w 0x30627d875480cb 0x25ec01d80651369 0x3f0408d40658076 0x194029888906f6) (w 0xa544b340c98076 0x154c74189ef0216 0x10ec27c830d0dae 0x4ac848825107b2)) (q (w 0x38dc080863513a6 0x83c1aa88f12172 0x3ae44648e251152 0x46e01d845500e2) (w 0x2a8420a871d1f7d 0x6ee3e687c50f6e 0x127447c8edf1691 0x94421e84410f46)))))) (q (q (q (q (q (w 0x41cc43383290376 0x46c2df85d50b9e 0x254475c820f1192 0x1c485689371d7e) (w 0x38dc85c82f50192 0x26ec4b280650b52 0x3894454866311e2 0x241c4d6863500a6)) (q (w 0xec4bd89b508aa 0xf641188db28193 0x16fc0dd88c910ce 0xcac5688eb90f8e) (w 0x1c47868951041e 0x32460789c11112 0x26d4454863508aa 0xec4bd89ad120e))) (q (q (w 0x14c71280650b52 0x1e8c77587208193 0x391428184fd0cea 0x205c41f8d8f0d5e) (w 0x1a1c7648aa11012 0x25444d989c10656 0x25ec4d68907136a 0x1cb439489651376)) (q (w 0x19601d80650192 0x326037838b0bf5 0x1c4108813d13e1 0x5842fa8889126e) (w 0x241c47885c506a2 0x46e01d8e251152 0x2b2c3aa84811da1 0x13ec4ec89fb15ce)))) (q (q (q (w 0x17ec73087ad0f62 0xbd43ff90bf18fe 0x171410b864d2172 0x26ec4b283e11a0a) (w 0x3894454821711e2 0x2b1a0b0c5c50076 0xe8409583e51556 0x2e841b48f7f1192)) (q (w 0x6ee1aa88f1022e 0x5fa0dec13713e1 0x3bac57e41eba0c2 0xc8c1808ed111f2) (w 0x200c3db876b0f02 0x3ecc85c85830bee 0x23240f5812b0276 0x6ec4448071037a))) (q (q (w 0x58449b86fd06aa 0x46c4a882170b8a 0x193447889bb12ca 0x38944548907135a) (w 0x25ec03280530076 0x16243e7411b8076 0x3ca45848ecf0336 0x206c3c68457185a)) (q (w 0xeac1d289d915aa 0x1fe43fd87fd0d1e 0x85c2fd8b211466 0xcac5cc85c50a16) (w 0x389481d41618c9a 0x26ec4b281611152 0x58601d89c1135a 0x40ea0cdce252101))))) (q (q (q (q (w 0x3b9449b41bd8076 0x17ec07787f9193a 0x2224038821113ba 0x22a44e0850b03ce) (w 0x241c0b089510336 0x26b40de85c50076 0x25ec4d0811b0076 0x1d0c339411b8076)) (q (w 0x206c3428e97185a 0x18844ec89fb15aa 0x11cc3fc87fb0ffa 0x160c82e8e0509a2) (w 0x9bc01c82eb0e32 0x19344dd896512ce 0x171401d8907135a 0x6ac11581c682c3))) (q (q (w 0x27e42d0905d1192 0xd640b080051a36 0xdbc36f86e30dca 0x3b0c49b90191486) (w 0x23c47ce8dbf14b6 0xf0c2e283610076 0x24dc1ea8bec82c3 0x238c095813d188a)) (q (w 0x1fe44ec89fb1df2 0x34342fd843d0882 0x2224038821115ae 0x1ccc7d388a902c2) (w 0x19344dd89650b8a 0x27042858907135a 0x1994029803b1342 0x46c01d897b00ca)))) (q (q (q (w 0xca428680c880a7 0x114c81b40c9843e 0x2b6c13081618ff2 0x143403780c90bf6) (w 0x2b6a064c5c50c9a 0x171432685fb02c2 0x6f681b87f882c3 0xc8c0e3c8f90821)) (q (w 0x2324777893683cf 0x276455581411bca 0x127477581e70f5a 0x6f44eb8c7f0f46) (w 0x9840b084fb0a02 0x32443385c504c6 0x26ec4d68907042e 0xc6406040c992ca))) (q (q (w 0x3b4486185fb18fe 0x27ec5738a170566 0x19343d687b10f6a 0x3bac0f340c1842e) (w 0x14040de8c7f0f46 0x85c2e2816109f6 0x324060814183c2 0x241c4d689bb12ca)) (q (w 0x2322064c2170b8a 0xf841f289370f1e 0x1bf40dd416191e2 0x1d0468f8e968377) (w 0x6f610b85c503ce 0x2aac50b814313ad 0x24dc0de87ad0f6a 0x1a403081610376))))))) (q (q (q (q (q (q (w 0x26ec4b286130192 0x18610b85c5120e 0x27644fd82631b69 0x19343d687b50182) (w 0x50403882170b8a 0x222403881eb0262 0x3e9c454821700c2 0x26ec4b280650c26)) (q (w 0xec48389ad12f6 0x1a940278095123e 0xec4d0811b00a6 0x85c10f8846809f) (w 0x1863ff85fa80a7 0x1a61f0813d1661 0x185204ac8eb0f59 0x208c49b40c18e86))) (q (q (w 0x5fc464812b027a 0x105c3d887651cbe 0xe841e6832b041e 0x22a47868c2912a2) (w 0x42044448e2500e2 0x25ec02785a900ca 0x4a401d89c1120e 0x40ca064c04f0aae)) (q (w 0xec7e0895106f6 0x105c8398bfa8237 0x1da44f887b50b7e 0xd547d9812b02fe) (w 0x3bc1f7412980e2 0x241c0948937081a 0x83c2d488f12172 0x3894454888912a2)))) (q (q (q (w 0x4a608d90810076 0x232409483a11851 0x22244838951103a 0x1944bd811b2102) (w 0x32402785a90076 0x13c2d490811e1a 0x1a47d390648193 0xec4448951126e)) (q (w 0x5fc78888c880d3 0x105c3d88765103a 0x1c447883a115ca 0xdba08dc35512f6) (w 0x232412f8f3f023e 0x27ec3c18b6d0566 0x4ac0bf87610ece 0x4a64448951120e))) (q (q (w 0x1e0c3da900f16e5 0x4c619587670ed2 0x19cc20a871d1c41 0x1e044fd87b31042) (w 0x97c159877f0f06 0x4ec76f836f037e 0x402c62d817f01de 0x259408d81290262)) (q (w 0x1bf43268d0d1376 0x2224038806906aa 0x241c4a8832b12f6 0x397a08dd0810076) (w 0x89c09488c90262 0x46c4548c2b079e 0xd5437e89ad0c9a 0x25ec444807100d2))))) (q (q (q (q (w 0x1ca44e089510656 0x324396803b120e 0x1a60329081009e 0x7e41078c2b1151) (w 0x2544840888900d2 0xec02780c90e5a 0x2fdc7c2900480d3 0x84c4648867005e)) (q (w 0x7e478388a903fa 0x1b8436b811711e2 0x2fda017c5a9141a 0x1b8436b802b1796) (w 0x4ac39d411b941a 0x2324116811b0312 0xbc20a87ad11d6 0x428c0b08cd3126e))) (q (q (w 0x23c42d48065022e 0x1cb44a8832b0cca 0x241c06487291382 0x420402780690076) (w 0x26e42858192805f 0x19629d8566809f 0x1a64dd86eb134d 0x326195863b14ad)) (q (w 0x17ea08dc5e1207d 0x9fc7b24129843e 0xecc1a3413187d6 0x4ee5f28ba7180e) (w 0x130a0a0c309172d 0x1c1441981438a5e 0x1c140a141938b3a 0x64e0c9898a8287)))) (q (q (q (w 0x6ee2ce860318d6 0x256a0dec03b12b5 0x180c0a181bb1066 0x128c17741438b3a) (w 0xb440d241bb8e0a 0x250401d894283cf 0x7b683587ac83d7 0x50a0f3c01303cd)) (q (w 0x7d639681438bb2 0x9663778f9d1221 0x1bbc4cb425d8076 0x167453682719226) (w 0x7d6396870503ea 0x222448f80f71cf5 0x29b445488c90bae 0x7e439687050b3a))) (q (q (w 0x9740fa82450466 0x1c142ce8a6d03ea 0x64c30640f78e5a 0x16743968f9d01ee) (w 0x262c7e0903c81ef 0x3da0c9c72d1112 0x167453681f504ba 0x167469c872d0e0a)) (q (w 0x2b8a07bc72d0e0a 0x38c48841f59836 0x236c01d88f081c7 0x26b437b80e284bb) (w 0x291421240e38076 0x3c341e18fe10e0e 0x1cb42d480e31b0e 0x3c22071cc6704ba)))))) (q (q (q (q (q (w 0x16a42ff897f1ce6 0x23cc0fa8fc31e1a 0x7d6071872d0e12 0x3a8468782a71961) (w 0xb241e382a12072 0x1bfc0b28f1d0712 0x3400381f50e5a 0x7d4071827106ba)) (q (w 0xa1e231856684bb 0x2ad214ac1f52071 0xa6629d8ea50242 0xa542d48a7b04e2) (w 0x9760fa80e304ba 0x8fc71384a90959 0x3a8414c85a90792 0x1cb400988df11b6))) (q (q (w 0x38c0fa825d04e3 0x177469541f581ee 0x2644375899684bb 0x4262159c0e3052b) (w 0x23cc1e180bf1c4e 0x52166c72d0e12 0xe1c2ee84191c4e 0xa641ae81651ce6)) (q (w 0xb3413883b51836 0x1cb415986ff1d42 0x9c60fa80e301ee 0x388c78481651e39) (w 0x1bfc1da903906aa 0x7d4138897f11b6 0x3f42071c72d01c6 0x415446741f58dda)))) (q (q (q (w 0x38e7ce80e284e3 0x3322143c5dd050d 0x20ac46f42998bba 0xb3600a81268567) (w 0x236a168c5a918d9 0x3e744c342dd9f3a 0xbae21984371b6e 0x12a425680150016)) (q (w 0x1cb46d78ba505a2 0xb46071824501ee 0x3f745f9815f0bd9 0x183429c8bd71816) (w 0x3dc39686070952 0x2efc85b82d1048a 0xb4616e80f781c6 0x64c07b803b0565))) (q (q (w 0x38c0ba82d10a8a 0xb7460d901c81ef 0x91439680f70b52 0x18aa071d08101c6) (w 0x7d481c40f78dc2 0xace37c88008327 0x3a82168c5a90325 0x4400a84ad0866)) (q (w 0xb762958e5b130e 0x40e47708d890a71 0x181c25485d905ba 0x1cb40fa82d11cee) (w 0x17746a141f5848a 0x1cb480e81f485a3 0x14ac6ee80aa83eb 0x302c3dd8f45184a))))) (q (q (q (q (w 0x43455d8191078e 0xd2c045842d0856 0x31e122872d018e 0x60c23c8bdd0029) (w 0x3db43648e3b024e 0xb3c1648dfb1f82 0x10ac1888abb0282 0x9140fa872d0666)) (q (w 0x16a42ce82cc821b 0x37ec08685391cee 0xccc55d80c7048a 0x64a063c72d03ea) (w 0x39dc6c482451bf6 0x7d439680c70b5a 0x259c3778800818f 0x62c6778153021b))) (q (q (w 0x9140fa8dfb018e 0x31c6ee8e14818f 0x91439683330282 0x9c460540c783ea) (w 0x9146fd872d17ae 0x320c3778898824f 0x1cb40a180c7024e 0x31e0fa82451bf6)) (q (w 0x9145d5849f05c9 0x29141ce872d018e 0x7d4605842d084e 0xae2093c2450e5a) (w 0x385401883330282 0x9c42528127010a 0x13942b4815d02a6 0x37ec06385dd0c16)))) (q (q (q (w 0xc6396824503ea 0x31e6db86ed130d 0x4400a84ad05d5 0xa640a18ba50016) (w 0xc639682450062 0x28a42b385df02dd 0x50c06341278df6 0x10cc25288990e5a)) (q (w 0x31c2063c72d0286 0x17742d48141997e 0x31c6eb801104ba 0x31e3968143146a) (w 0xa642b7823302dd 0x5020c1c00f095a 0x10dc6eb80110bba 0x60c51a80c70a76))) (q (q (w 0x1cb40a1803101c6 0x5061e18192818f 0x35bc02284911c4e 0x60e235872d0a46) (w 0x40ca0c9c6d318a5 0x16b423581931b0e 0x35bc0c98d8704b2 0x60e0c1846b0b5a)) (q (w 0x1f5412b8cab0565 0x8fc09181830942 0x31c2d68d6f174a 0x2c063c0310e5a) (w 0x48e3968143002a 0x1c920c1c00502dd 0x3a420fac5c90d1a 0x59421942598c72)))))))) (q (q (q (q (q (q (q (w 0x6c0bd427182da 0xf846a5401b82fe 0x1c1c1db81a28567 0xb3617b83748347) (w 0xb3e36c86e50acd 0xb7621a84370acd 0x3142172cf9d1251 0x5f431542eb8a0e)) (q (w 0xbbe2868ada82fb 0xbde7ce803b1301 0x2392180c6f10f81 0x96c1b58dc50dea) (w 0x3c0868257001e 0x43643680130012 0x36ea186c4b70905 0xdaa189c25704b6))) (q (q (w 0x95c007825b13c6 0xc6674687ac84b7 0x259a19dc3e70e41 0x3c0098009214a) (w 0x186465a86168013 0xd4e16a88d486a3 0x2ea21adc5ab0aa9 0x130430343638466)) (q (w 0x17642cd860686cb 0x49e234812686f3 0xdee1978219082d 0x2a7a1c3c5ab0eb9) (w 0x1e741bb438b82b2 0xd463dc8350873b 0xe8e21386830859 0x35521d4c5dd1aa9)))) (q (q (q (w 0x23bc46443b58bb2 0xf26374888a878f 0xebe36d84c7075d 0x71609782970389) (w 0xf6628085930bf9 0x36a21f7c035208d 0x13cc2b344058bc6 0x5fa206c6fb0c42)) (q (w 0x2e0a20bc05f007a 0x3ed220cc6fb08de 0x15e40d644298b4e 0x10ae29f8c2e835b) (w 0x36a2174c2e90185 0x4441ad442f8bb2 0x153c0158b9486b7 0x16ac1ad8cef0322))) (q (q (w 0x81c6a744358472 0x110633f8fb68873 0x1c0a229c1530ad9 0x118c00544578c86) (w 0x272c5a54461946a 0x344c2f544738bf6 0x120e1218f8c8903 0x120634383e10901)) (q (w 0x12363dc880516f9 0x1e3224ac3e11a25 0xf9451e435186a2 0xb7224dc32b0406) (w 0xb76627816902c6 0x28ea11dc23b1445 0x14444ea44a187ca 0x1c8a253c21b161e))))) (q (q (q (q (w 0x15ec37344138826 0x3a607486e68963 0x2c2225acc590aa5 0x17f225bc06700be) (w 0x1bec03241e383c6 0x33400e818080cb 0x8142fd401d80c6 0x21c67040cd8b9a)) (q (w 0x12fe3958fe4897b 0x34ca260c2ed0155 0x5941c444c388ea 0x3032269c6ff06ba) (w 0xfb40d84115822a 0x15aa26ac1ff0b9a 0xf446a644e38df6 0x39c2c044e58b9a))) (q (q (w 0xf8483c40e78a9a 0x13b6842870289d7 0x275a277c21b1ac5 0xc4435044f1900a) (w 0x112413882a689ff 0x3cac5bf8b9e854f 0x56c0a887d48a03 0xe5c170905e8a27)) (q (w 0x1c0a2a4c2b9072f 0x4cc58445598caa 0x1ba4379455b825a 0x6842ed8e4a8abb) (w 0x13637e804c8abf 0x2a421e3c3c712a1 0x80c446457b8bae 0x18ac27f838c8aff)))) (q (q (q (w 0x41c08c8e4689ff 0x3a9c1018b468b1f 0x16667ce887a8b27 0x171e42e8207117d) (w 0xb6a2f5cf9d1315 0x149424c42db8216 0x27f445d45ed888a 0xb4612382d08be7)) (q (w 0x8cc1e1872d1e35 0x316c02e8b088beb 0x10860aa84208bfb 0x17dc2fd85871a11) (w 0x184c02045879cc2 0x181e2ef8b608083 0x416216dc11705b5 0x429c05f46098462))) (q (q (w 0x83612b820c817f 0xed20d1c3f30345 0x150c22943b58a82 0x150637f8a9c88a7) (w 0xb72206c46f0819 0x190412842dd8df6 0x182e334879284a3 0x4ea30acf3b1efd)) (q (w 0xca459c413b8e5e 0x186619490168c2f 0xb3230ec13d0ea1 0x194c18d42cd87d6) (w 0xf5e10b83d68637 0x391a1f5c51d09ed 0x6840ce86238016 0x18ae7ce89828c4b)))))) (q (q (q (q (q (w 0x18c62d883cf03ad 0x1fda31bcf610709 0xdda31cc15302ba 0x44c1b743918722) (w 0x19063948d0e8c77 0x2ea2325c2131a9d 0x2a3a1b2c5df06ca 0xec4c246518a6a)) (q (w 0xe1c15446559f3a 0x19544da42a9930a 0x1bb415446559326 0x22aa154c9b50caa) (w 0x15ea020c89d0082 0x2c944c6457b87ca 0x8641978a488cab 0x21e0438e948cc7))) (q (q (w 0x123e24784c717b5 0x16022c9c1370b25 0x189a0d0c1a10b3e 0x199e3b0876b1006) (w 0x2e72334c3291675 0x2832336c1150dca 0x37e2339c53d0b36 0x19de08b81150052)) (q (w 0x3e0a33ccdeb1c21 0x1a261aa81130206 0x36b2210c2290841 0xd54559469582ba) (w 0x6fc0978c5e8d43 0x316c3db8e6f0e82 0x83c38188310ed6 0xcc40fa83d68d4f)))) (q (q (q (w 0x6fc3ca8c9f00c6 0xb3447c873f0e82 0x27ec50b8a49188a 0x4e409787b70e9e) (w 0x209441783a50756 0x1c0c27584ed1062 0x3a02097c3e1043a 0x30f473188110656)) (q (w 0x15c20fac1391ad6 0x643ec847501ee 0x9cc2df868503ea 0x38c47908ed31886) (w 0x31dc45582c715d6 0x1bec4df82d707c2 0x4d4465812b136e 0x1a9c09740f79242))) (q (q (w 0x4e437780f7025f 0x35ac4df899909da 0x29243a782cd09d6 0x420c10e88310f6e) (w 0x1c0c41289d913f6 0x13b409c812e81ef 0x4457d412f9ad6 0x1c1460f8abd002a)) (q (w 0xc3438b86d30dba 0x311c39981e30b06 0x12bc22e8e810d4a 0x1df43c587bf102a) (w 0xa1400c87770ef6 0x3b4c62182731cc6 0x17bc07b82c71c62 0x20bc3e583a10812))))) (q (q (q (q (w 0x27ec62289d92106 0x4e437782d7104a 0x29241668d6b09da 0xf843a78c770f6e) (w 0x87427587031062 0x7d63748613025e 0xcbc2388ff710c1 0x20542578e811e6e)) (q (w 0x1ddc3be87ef0f16 0x9cc73182850032 0x9547188ed31886 0x2bac37480f7058e) (w 0x230c48c88a51202 0x31144ec90831326 0x4ac16b882513f6 0x13b409c86ef026a))) (q (q (w 0x1edc52482cd1ad6 0x20c41f0874f18ee 0x4bc10e84eb0e06 0x16dc65c40f783ea) (w 0xa16233849683eb 0xfa2186cf711919 0x112c2aa43d78b7e 0x94621d825087d3)) (q (w 0x1392225c34908bd 0x285c313445d87ca 0x2b7a22fc7ad0f6a 0x3782238c3e104f6) (w 0x13ec2fd44e58bba 0xbc61788bd889d7 0x2092151c0470545 0x12b423044ed9d26)))) (q (q (q (w 0xd6408183688c4f 0xf0c5bc83468d4f 0x2c7c83f46ab869a 0x1ace1e1907e8d5f) (w 0xea61da83a90021 0x260a1cac3e70729 0x2a921dac03b0dda 0x1b5c20143e78e52)) (q (w 0x1ade10e8d4a8d6b 0x1f3235dc5a316bd 0x130c72346bd8eb6 0xfa62d383e88d7f) (w 0x19b2360c15d0985 0xd546dd4185830a 0x1b2603d8ce48cdb 0x10b20a7c14f1c8d))) (q (q (w 0x2012373c3c30d56 0x8040bb46f3987a 0x3fe07f885a8403 0x252a0d0c5db0341) (w 0x169c52345db8076 0x38fc34a8e468b4f 0x33bc7234695999a 0x1be668c8b688def)) (q (w 0x1c064d586eb1381 0x391a38ec5db1385 0x13da38fc16d02ca 0x2bda27bc4630bba) (w 0x1bb443d472181c6 0x195637486548e4b 0xe0a39ac6ed1139 0x118239ec047008a))))))) (q (q (q (q (q (q (w 0x1bfc0b28b89085e 0xd1c33f90b08e7f 0x127c1f88f6107ea 0xfc63d3907e868f) (w 0x43321fac4bb20fd 0x10da25dc72b017e 0x19fe2a7840b07de 0x2602136c26d0c75)) (q (w 0x195c1a347498dda 0x1a8a1a3c5250882 0x124432b8077094a 0x3e0c29986cd19d2) (w 0x16ec6df8a670496 0x99c137867d068e 0x1e8441381cb1b9e 0x1aac25d8c27084a))) (q (q (w 0xf0c6518c9d0dce 0x2bdc16a872b017e 0x1c84380907f06aa 0x51a05fc6ef09ba) (w 0xbdc4c741cb9cc2 0xbde1da899084cf 0x17f21a3ca050bed 0x5a426143c39c72)) (q (w 0x44608884348883 0x15c221ac71f0d7d 0x2b4a252c46f0bca 0x130e10585cd144a) (w 0x340a00fc01f20fd 0x3ea44c0452587ee 0x227408c8c4a8b77 0xd64085836c8d47)))) (q (q (q (w 0x41fc08e89e48d7f 0x1c8609e90128e3f 0x1823a5c14f0315 0x27ec6c840618a16) (w 0x1d460ae8e468e9b 0x313a3aecc2720fd 0x1be483f47518ea2 0x1d440a98c4e8df3)) (q (w 0x1d7e0ac88d28ea3 0x1d2a1b4c36920fd 0x1d2e1148ce719be 0x2d0a37ac6f51175) (w 0x4f463c476d87a2 0x2e00590b48eef 0x312408f83ef1bf1 0x35c17180aa8ef3))) (q (q (w 0x4431142e381ba 0x16bc7d5859f0c47 0x16be00a86228b3f 0x18940e8809d0a71) (w 0x107c43241d1800a 0x2e008800a883f 0x17062e0858919ad 0x188e47c8139052d)) (q (w 0x18962d085b30b5d 0xd923bec3d10199 0x1bc446043658466 0x1e0e29185ae8eff) (w 0x22f23c3c0ff1175 0x177c4c8478b81fe 0x58c2b5478f9182 0xfb46f347938a86))))) (q (q (q (q (w 0x83c7a1479590b6 0x16bc6eb82848f3b 0x11f6224847c850b 0x2f023d0c3c120fd) (w 0xf061e0835707e6 0x6ea1f9ce8720fd 0x84463041bb8b42 0x56469a47a78b8a)) (q (w 0x1ee6231875e8f57 0x20920b1c1630ad1 0xe1c83f474d8e9a 0x47608e907e870f) (w 0x41fa1f3c52907cd 0x2d41ff410f821e 0x14a61148cf687ff 0x10521acc35920fd))) (q (q (w 0x206c41887b71fea 0x13b438147bb905a 0x2d43cd44ed84f6 0x41b23dfc89d0d46) (w 0xf2c83f47c18a56 0x9a6134907e8797 0x41fa1b3c36720fd 0x273483f436b86d6)) (q (w 0x1f1e4e7907e8f8b 0x41fa1d9c3b320fd 0x45c83f43bf877e 0xdb61b6907e822f) (w 0x4821b7c36f20fd 0x46483f412186c2 0x41e083907e8233 0x41fa081c10320fd)))) (q (q (q (w 0x44c83f410b8216 0x47e08f907e8227 0x41fa135c26b20fd 0xd5c83f435586aa) (w 0xeee1dd907e86af 0x41fa3e7ca0320fd 0xf3483f43cf879e 0x1f46506907e879b)) (q (w 0x41fa3eaca8b20fd 0x2c5c83f47d79562 0x1d163a2907e8fb3 0x41fa3edcaf920fd) (w 0x2ba483f43b98772 0x1f865e2907e8fbb 0x41fa3f1cbd520fd 0x2ca483f47e596ea))) (q (q (w 0xb9e173907e8fcf 0x41fa3f5cae520fd 0x2fa483f44038806 0x1ff65e9907e8fdf) (w 0x41fa3ffcc7d20fd 0x2bac83f48019922 0x203e4b0907e900b 0x41fa0b9c17320fd)) (q (w 0x327483f481190ee 0x2056651907e9027 0x41fa3d2c7a520fd 0x2ffc83f40a7814e) (w 0x208e500907e903b 0x41fa270c4e120fd 0x278c83f482b98ea 0x20ee666907e9073)))))) (q (q (q (q (q (w 0x41fa426ccff20fd 0x29b483f484f9a32 0x214e6c3907e90a3 0x41fa42acd8520fd) (w 0x365483f48579bee 0x2186596907e90b7 0x41fa431cda720fd 0x38dc83f48659486)) (q (w 0x16962d2907e90db 0x41fa1d8c3b120fd 0x337c83f486f9c7e 0x21de712907e90e3) (w 0x49243ccad920fd 0x37f483f412586c2 0x221675d907e9107 0x41fa443cbeb20fd))) (q (q (w 0x2a9c83f488f9e32 0x227678b907e9123 0x41fa30ac61520fd 0x3d8c83f48af97da) (w 0x231e7c0907e9163 0x41fa466ca6520fd 0x333c83f48cf9bf6 0x234e5da907e91a3)) (q (w 0x41fa46acf2f20fd 0x2ec483f48d99f46 0x237e7d3907e91b7 0x41fa471ced520fd) (w 0x3b0c83f48e5a032 0x23a6645907e91cf 0x41fa476ce8f20fd 0x1aa483f420d841a)))) (q (q (q (w 0x406080907e8d53 0x41fa479d0b920fd 0x58483f42ab8556 0x4ee09d907e82c3) (w 0x41fa189c31320fd 0xd84855425b84b6 0x102e205907e86c3 0x41fa215c42b20fd)) (q (w 0x17d483f48f594ce 0xb6e16d907e8beb 0x41fa2c7c58f20fd 0x18c483f46738ce6) (w 0x1a86350907e8c63 0x41fa0fac1f520fd 0x18ec83f48f79bf2 0x1a26344907e8c77))) (q (q (w 0x41fa33bc67720fd 0x1a5483f466d8cda 0x1b9e373907e8d2b 0x41fa35ac6b520fd) (w 0x9b483f46bf8d7e 0x6160c2907e84db 0x41fa351c6a320fd 0x1aac83f467f8cfe)) (q (w 0x12ee25d907e8d57 0x41fa47dcc2920fd 0x1d2c83f46a78d4e 0x1de63bc907e8e97) (w 0x41fa1e0c3c120fd 0x17cc4bf47bf8f7e 0x23f60fd904c8be7 0x23fe01d8f9d1175))))) (q (q (q (q (w 0x3723c1c5170f05 0xee411e83030616 0x15e62bc81a89203 0x240e27c85111f31) (w 0xf0a2e5c5cb12f5 0x1eb43d889d90eca 0x36740f08eea8787 0x85c3d187d30786)) (q (w 0x24162ca85890b8a 0x17458481bf1c5d 0x316c1ed8eeb0f1a 0x199c6ce81e10646) (w 0x171410b890508be 0x31fc730875480bb 0x1dac33389fb1006 0x199e19181e10ec2))) (q (q (w 0x17f23aac0f11c5d 0x25944dd83c30cce 0x3cfc83b43c38eaa 0x14ec518466793f6) (w 0x1cfe009873f120b 0x3204484cea31c8d 0x26d239fc73f0a76 0x242e6ed85158a2a)) (q (w 0x145629d84190a29 0x28c428a890b0b5d 0x39c00a45158a76 0x4842b785690026) (w 0x14ec3698d1706c2 0xba41b34013920a 0x12c36280d90982 0x32fc36c85691726)))) (q (q (q (w 0x39e29783a908d6 0x15b2174c6870e99 0xea40b7842f0c4e 0x17642c04287850e) (w 0x10cc2b781e7095a 0x5be14386d302de 0x11ac2b78bdd0021 0x1cbc073824883cf)) (q (w 0x24142978d250c0a 0x39e29d854d1a2e 0xe646ab87191b45 0x368a0d2c1a50596) (w 0xc1c41b8249018e 0x34c427b869f0592 0x6942c085af0f06 0x1594022804b01ce))) (q (q (w 0x1534090816f03ce 0x14ec14386d31a2e 0x241428a86130e7e 0x17640098da881cf) (w 0x102c072856f002a 0x2422009c905001a 0x4e00980e71afe 0x1534219815d03cd)) (q (w 0x5d46dc8105021a 0x222200ac9050a76 0x1e5446440e58a6e 0x39437789371382) (w 0x5400983871afe 0x42073c73f0a2a 0x70435c858107d6 0x14bc6928605092e))))))))) (q (q (q (q (q (q (q (q (w 0x1594022804b01ce 0x241429d846b03ce 0x35ec36980150026 0x4c08483871a4e) (w 0xea472340e7802a 0x4c693810901ce 0x153c482853b002a 0x16a461040138a76)) (q (w 0x4c2d48af70026 0x16742d684608027 0x39e11384aa802b 0x37b2082c6b306d1) (w 0x18f438141098292 0x1b941ac82868243 0x3584750416f8db2 0x69600986411d4a))) (q (q (w 0x21c20e0c6e109fd 0x1b641b541e78486 0xc1e39a88a8850f 0xd865d58fbd0c19) (w 0xfae03d815d0311 0x108a255c7f30b0d 0x26a19cc3390482 0x8cc09d44ad8a7e)) (q (w 0x171457986b08277 0x22a410a832d0d0e 0x26844e089b510ce 0x1ea210ac997120e) (w 0x1ddc49544c18a36 0x10b459b448b8916 0x14f4005442d83f2 0x99c72b400b8a7e)))) (q (q (q (w 0x13b631f84ec84cf 0x1faa27fc77715c1 0x130228ac70f1fd6 0x143409444c180ee) (w 0x1c0c6438c928253 0x16060fe86788a7f 0x110a2c3d09d120d 0x4640eb4443891a)) (q (w 0x1ca469241d7813a 0xdd401e8376891b 0xf0638383c08c1b 0x189e39483cf0e35) (w 0x16ba31ec5ad1505 0x16a45a28ee10376 0x31b43968245174a 0x166401d88888c7f))) (q (q (w 0x31a31fc63f10fa 0x234c36f8b870eba 0x17fc54b85650ac6 0x1662320c6b30e5a) (w 0x18fe31f80310026 0x1b4c36e85ff0acd 0x24a2b3c7150e36 0x64c0228127000e)) (q (w 0x40c2093c4690dba 0x124409388530dda 0xdc42348f3918ce 0x148c009863f02ea) (w 0x2e9412384c90b5a 0x277c0bb41278e5a 0x64c212812b07aa 0x159407441778e16))))) (q (q (q (q (w 0xedc0d440e98a86 0x15b436c871701da 0x49407e817701d2 0x2142074c54302ea) (w 0x31c07486410326 0x1643308089056e 0x4c31f8dc30922 0x180c26483650286)) (q (w 0x8fc0fc85230b5a 0x183c33d872d174a 0x1f7c54d40e9824e 0x26d41f689950c5e) (w 0x17bc4ad8a11135a 0x1c045d280130c7e 0x49c39684090cf6 0x101c21240e981d2))) (q (q (w 0x24c32e82b70cd6 0x31c227800d0922 0x974388836305a2 0x145c2318dc30e5a) (w 0x60a049c0130246 0x15bc1b18093000e 0xdc407481230a2e 0x1e31f81750e5a)) (q (w 0x118c14c81410acd 0x24e00380130e5a 0x48c2d681410e35 0x1cb400980070126) (w 0x210c03583c4800f 0xfb4123872310ce 0x412c09e84a90bae 0x17bc4cb88992092)))) (q (q (q (w 0x1c14003863f0812 0x3bc3598af1088a 0x1cb442886dd0a9e 0x24e2c38c6d0b52) (w 0x1c049803b0ae5 0x13cc008400798da 0xd342198d251eb6 0x111400383530556)) (q (w 0x214457887050f9e 0x1cb420486b30816 0xbda003cc6d0b52 0x41c400340938dd6) (w 0x25ec6808996800f 0x265c01785ea818f 0x3b62ec889881d3 0x17d446881170be5))) (q (q (w 0xc41228f9d05aa 0x233c47d40fda0e2 0x41c4359872d0466 0x19ec24441238b52) (w 0x1b743598d0f000e 0x1cb483885a910a2 0x175c516412598ce 0x2224464909f02f2)) (q (w 0x317a093c03b09fe 0x265c43e8e430916 0x109407783d5024e 0x29140fc824711a6) (w 0x3f40038371119e 0x16a442887070d66 0x319c091872d20e2 0x1d4a092c1250012)))))) (q (q (q (q (q (w 0x1c424581fb07da 0x25b443e889f117a 0x21dc07e800706e2 0xbc09190710e5a) (w 0x319c00381250b0e 0x102c1d48432800f 0x1c7508ea51c4e 0x214436986dd0012)) (q (w 0x1acc3968c670b52 0xd640824007a0e2 0x1e7ce800681fb 0x52a091c26b06dd) (w 0x35f45248c5500be 0x1eb4421872102fe 0x1e7c4ed874f0ed2 0x83c1f0813d1ad6))) (q (q (w 0x1b943e8405f86ee 0x17c454412591ce 0x254409e83e111be 0xa5401d88891376) (w 0x1c63685a9024a 0x7b41f08d7c80bf 0x6f445488890742 0x6f44a8805f079e)) (q (w 0x10da02fc295000e 0x1de4464840b1412 0x27f42f585a90fa2 0xa5402f8175021a) (w 0x8b4770405f8126 0x17e838805e824b 0x2bc438b8e27215d 0x11fc07441278b52)))) (q (q (q (w 0x1ad202fc09300be 0x1f441f7855511ae 0x2e7a049c66d022e 0x23401740e99c3e) (w 0x39fc2c341418116 0x1c5a0bbc62d0c9a 0x259a0bcc715099a 0x3dd41dc88cd0eba)) (q (w 0x60e7b4835511e2 0x60c79f8119101d 0x6a637f8b848307 0x16620f6c5490709) (w 0x2da20fdc3c90076 0x1bc3344233804e 0xfe01f814c847f 0x430c0338c3d09e1))) (q (q (w 0x1da450b818102f6 0x5362878f1480cf 0x10cc31c846b19f9 0x23b440e88230026) (w 0x14ec3f183131106 0x39043598e58848f 0x26c0028115109e 0x91c3f1853b022e)) (q (w 0x15e442a4115852a 0x213c21987a10766 0x1eac3f188630626 0x1acc2de4247822e) (w 0x32fc67e857710ca 0x63476582450092 0x131c08b815d19de 0x161a12ec8630fc6))))) (q (q (q (q (w 0x4542dd42998582 0xaae324899a822b 0x294a15bc6e306d1 0xc46d142c18dd2) (w 0xda2018c295022a 0xd641b541158dca 0xefc13642d18206 0xc4e597841e84db)) (q (w 0x1b9a1a9c22b1d59 0x40c07e43638e56 0x45c12e86f881fb 0xa54359895b06cb) (w 0x226a1d4c6e917de 0xec42f543b387a6 0xede01883a90bde 0x219a123c25d048d))) (q (q (w 0xea44d6425d90e2 0xf260af87ee878b 0x6540cc80af0a11 0x76c0ef85f904f2) (w 0x1d3c3b98a1706fa 0x164439188431082 0x904454812b10ce 0x1a543eb818d03f2)) (q (w 0xd944c589bb1ad6 0x23241f685cd0d66 0x2be409893706a6 0xce61208c250671) (w 0x219c104806f12b1 0x25ec326843f0672 0xd4c46485cd015e 0x1f84169898b1826)))) (q (q (q (w 0x1acc47283650c76 0x44c13686f117de 0x161c01882950032 0x259a018c3a911e2) (w 0x3222037c15302ba 0xf1414a8031048e 0x15b2018c3a9076e 0x5740c68049022a)) (q (w 0x4563598c20815f 0x2272104c6df06d1 0x319a0d6c1cf035a 0xba123c0310076) (w 0x5f410a402f88fe 0x634288832d1d32 0x1ec164886708ce 0x191c120858320ba))) (q (q (w 0xfcc2a784d919e2 0xfb4017897b0d52 0x268446489370b8a 0x155c4c583b10b0e) (w 0x1b9407e82b710ca 0x204c1b78247020a 0x27045f780311f3a 0xbe5f78f9d048e)) (q (w 0xbe01786e914a6 0x1a9c11b81230ded 0xdbc60981ac81fb 0x1a9c1ab80fd046e) (w 0xda2017c02f06d2 0x155c677818b02e6 0xbe01782450062 0x33bc0c880291c8d))))))) (q (q (q (q (q (q (w 0x8ac1b4835901fb 0x22fa017c36f005e 0x1a9c18041239fae 0x95c1b18bef19de) (w 0x6441b78029005e 0x22a42cb84d482e7 0x48c37489371192 0xc40b9822b046e)) (q (w 0x5247ca412386aa 0x6f449b89a11192 0x2fbc39587170b06 0xbc10483550246) (w 0xc40b9822b03f2 0xd5c1b4403186d2 0xc4122872f0746 0x452017c36f005e))) (q (q (w 0xbc3598bef0dd2 0xbc08b8c66805f 0x1e42c3402f9f3a 0x1e6377802e8063) (w 0x161a08ac2bd0b0d 0x1e481841239572 0x21e41b64079805e 0x4174831871682e7)) (q (w 0x6b6324899082fb 0x9c3f5828903d9 0x9ac1aa880f0eba 0xe1414483b883db) (w 0x212210ac3551e4a 0x259a115c21303fa 0xd6c289423784ba 0x5440ad801711ae)))) (q (q (q (w 0x83c0fe886a8483 0x9142bf8868848b 0x22fc101887e848b 0x85c00b4247959a) (w 0x82c446425d8fee 0x383c43f426d842e 0x7f445b42b7a02a 0xaf60898103002e)) (q (w 0x2122180c6ed1175 0x223445b821300fe 0x5c03f8846865b 0x54419681fd040e) (w 0x7e40c58cef0322 0x1cc1158306802f 0x45c15e8f77031e 0x216200bc1f9002e))) (q (q (w 0x84c115c8670dda 0xff44638117060e 0x10241aa80730e7a 0xaf600b8ea9002e) (w 0xc1e08981031c8d 0x1f9c12f8f531429 0x20c43c083550fba 0xaf418384b2865b)) (q (w 0x1f9c7a94017802e 0x3df215ec3550e7a 0xc1e00b810f02ae 0x43c19cc1f90315) (w 0x81c11b4353802e 0x90211bc1f91192 0x81c18042418dda 0x90403f81850456))))) (q (q (q (q (w 0xd4c0ad8151046e 0x5c0d78175021a 0x5c0878191060e 0x82c45b401783f2) (w 0x374c2e341858fee 0x56c0a8818510e2 0x55e00b81f902ae 0x14c42e82131141)) (q (w 0xa414387ef11b2 0x7e4089818700fe 0x55c00b8175021a 0xaf45a887f680ff) (w 0x43408781870d6a 0xcb42ac418582ea 0x5d408680590556 0x2344b789a10b0e))) (q (q (w 0x84c42e81871a8e 0x55c03f81851142 0x23600b840903f2 0x40c086cce704b9) (w 0x2284109885d011a 0x10240fc88bf030a 0x23603f8157002e 0x40c136810d00a5)) (q (w 0xce403f8017021e 0x3962029c157011a 0x7f410588a1111e 0x1c9200bc01700a6) (w 0x91c0fd887d070e 0x14e101801703b2 0x1fe46588df0601 0x3372029c0530dd2)))) (q (q (q (w 0xa1c1fe84d902ce 0x96c4158b530aa6 0x6bc1aa85ab023a 0x1f5432a408d8dae) (w 0x1a8a086c053011a 0x6160b381578dda 0x32820c3c1fb10f9 0x7bc00881c30a56)) (q (w 0x6841c080470c12 0x4605a86d70da6 0x1bb434187c10f7d 0x3d4c1fd83cb110a) (w 0x86411580110706 0x6140ab8187001e 0x1bfc0d0808d021a 0x5c0fc86d30dae))) (q (q (w 0x73a046c053035e 0x43604e87e103d2 0x1e0406a8b8d055d 0x1c0c21b8831005a) (w 0x9cc18583030aa6 0x161c4268629164e 0x59c10a838509b2 0xda45dc83fd04be)) (q (w 0x20ac5a9836b0e8a 0x256c2d5811d04b6 0x5c0fc8355030e 0xb60468053035e) (w 0xb6016838712b5 0x14e422821d10b9 0x23610c821f10fd 0x2fbc1a487330fc9)))))) (q (q (q (q (q (w 0xd543f886e91806 0x35410e874881ab 0x3d4c41587c5013e 0x201482b87c70fde) (w 0x10241aa86ff02d6 0x234029824703f2 0x99a029c017005a 0x5c0298187043a)) (q (w 0x874444402d805a 0x14e00b802d1342 0x14ac298859f03a1 0x27465e86510a3e) (w 0x3cfc046c0bb0232 0x204406b40d58606 0x3e240c18119013a 0x425c36981a11e7e))) (q (q (w 0xff405d80d5070a 0x464086409d86aa 0x27400483b91e7e 0x23241018888813b) (w 0xb400b81f9013a 0x5c444409d80a6 0x86443340d5805a 0xb404e80d781aa)) (q (w 0x35e01680d6813b 0xee43e288cd12cd 0x43647883fd1ea6 0x342c5a8808d12cd) (w 0xe0c0c186d70542 0x163c08687c7115e 0x444808864811b 0x463e383830e7a)))) (q (q (q (w 0x2f9c3cd8c9506cd 0x441fe8f530772 0x1405a855f1f12 0x80c46488f1011a) (w 0x14c04e80d701aa 0x460fc8355005a 0xb6454820f1111 0x28c06d86830fb1)) (q (w 0xe6c0f885e11eaa 0x3c7a98167001a 0x3f1a006c0b507f6 0x11c1c4888505be) (w 0xd5400684a305c6 0x3c7a98167000a 0x3a34412400d816a 0x229c44d8dd500a7))) (q (q (w 0x36a046c5350a62 0x23400682e105da 0x83c3ce88a5016a 0x3d4c1ea82b703f2) (w 0x59c1aa8be3001e 0x3600b8011048a 0x61c3038c090fcd 0x3d4c15b8355001a)) (q (w 0x5c0088245001e 0x3600b8011005a 0x227c37686e90081 0xb40c3820f114a) (w 0x2f8c00687c70dfe 0x44122835502ce 0xec39a400d802e 0x5ac3e3400f913e))))) (q (q (q (q (w 0x1ba4455800f0dfe 0x83c00b8011048a 0x23630387348083 0x1cd4007883905cd) (w 0xd541078041011a 0x4415b82450812 0x256a006c00d002e 0x340c3800f8c0e)) (q (w 0x5c00882b7048a 0x3600b8011005a 0x462d8867d0c4d 0x5e0ce810703a5) (w 0x22ea020c07f1191 0x1fe37688b90026 0x3bc07c8e191175 0x234826807e811b))) (q (q (w 0x22f40ba800d0082 0x232c464858711fe 0x10400f88be8083 0x161c46588c911fe) (w 0x183c57682d28083 0x22c43f587d904d2 0x22dc0b285430fde 0x1bfc0208a6303da)) (q (w 0x22b446488ff117a 0x18f2020c3551196 0xec172407f8e52 0x142c0f1408d9256) (w 0x28e11a8cf8813b 0x68a06ac65d0b0d 0x20e435140d786be 0x41e2f28d5a81f3)))) (q (q (q (w 0x1aaa086c62f0689 0x145c27b415785aa 0x46e118811a8307 0x19fa0c2c3550c6d) (w 0x243a8418784ae 0x68e1018d1c8343 0x4c20e1c0131a7d 0x10c418641318d26)) (q (w 0x7461f086b6839f 0x1452049c02f0125 0x1a1c24d41d38e22 0x7b619f858683d3) (w 0x161a0f7c3410b0d 0x9a42c341f18686 0x80e199858683f7 0x161a103c34b0b0d))) (q (q (w 0x19642c34215869a 0x8ae32d8586843f 0x161a11ac34f0b0d 0xad42c34237866e) (w 0x22e04585868483 0x161a047c08f0b0d 0x2142c340918122 0x2060408586810b)) (q (w 0x161a03ac0750b0d 0x9ac2c3407d80fa 0x91e1448586848b 0x161a12bc28b0b0d) (w 0xa4c2c3425b851a 0x99e148858684bb 0x161a044c0890b0d 0xaec2c34269851e)))))))) (q (q (q (q (q (q (q (w 0xa2615c858684d7 0xa7a145c2bf0b0d 0xa9414e428d854a 0x9be152826e851f) (w 0x1982148c2a50cc9 0xa9404b4293854a 0xa7610e83c2812f 0x239a14fc2150515)) (q (w 0x398422d42a186aa 0xa42698e46854b 0xabe29787888557 0xad60f8823705a5) (w 0x125a15bc00508f9 0x3b215cc09101aa 0x10c06d40ed8bba 0xec43d404381be))) (q (q (w 0x1b8c5ad40db9116 0x4ac1c1838907aa 0x276437e82671556 0xc472342bb93f6) (w 0xafe045818e857b 0xb56430842b0fed 0x183c1ae84b108c1 0xa9c2b587f719fa)) (q (w 0x2384224844504e2 0x9c629d8c810dfe 0x179a0a7c155029d 0x19b20aac46d04ba) (w 0x22c12742a7848a 0x33f2045c18d0316 0x9c416a42e199c6 0x44c122836e84e3)))) (q (q (q (w 0x14ec640827085ab 0xb8629d82e084e3 0x8ca171c04919f9 0x11417142338056) (w 0xb96042819085c7 0xb9e14c8f9f0229 0x391a0f8c1f10531 0x7dc0ce819f1f9e)) (q (w 0x544723419d83e6 0xe5c135415b82b6 0x91c0c2419f870a 0xa620c2c3bf0d5e) (w 0x95c02382d303f6 0x95c1718288808f 0x1b7c1ab8e4707ea 0x22141b78367023e))) (q (q (w 0x7ce10a86b30d7e 0x7de2d6859d0b5d 0xad2176c5dd171d 0xc0636386cd1b32) (w 0x16ba023c04704d5 0xc1e5d583790852 0x100a185c1fb0fb1 0x25d20a8c1510206)) (q (w 0x5b4350404f809e 0xf34185430d84d2 0xcb632f828a8617 0xcce10e800d10e5) (w 0x37405080b90b5d 0x2f42d740a18086 0xcde1978e6c8173 0x7c219cc78316b9))))) (q (q (q (q (w 0x11ac6af41f183f6 0xd9c1b786e50b1e 0xdfc1cb8288867f 0xd0e1088eb68683) (w 0x37a1a2c35706cd 0x27e111809f03de 0x87c11b825b0515 0x1d40b48f2281bf)) (q (w 0x12620f7c47504ba 0x158c62643498526 0x4645fa836c8697 0xd3616f879a8233) (w 0x22021a7c1590a51 0x1be2017c947005e 0x218c08b870f015e 0xd4e0b48d2e815f))) (q (q (w 0x391a1acc06d0f2d 0xcb2040c0750102 0x12623c80550092 0x352202ac1c505fd) (w 0x17b20e2c53b022e 0x22d217fc0d50122 0x7fe136889703fe 0x88c6cb80b901b9)) (q (w 0x2e429085ae8173 0xbca05cc2351b2e 0x142c79a426d8d02 0x2e611180b885e7) (w 0x172427d86911b25 0x427c2868ca8865b 0x182a1adc97b10ce 0x17343be435d85f6)))) (q (q (q (w 0xd960f7835a86bf 0x16ba1bccfdb1369 0x142c261437d8bc6 0x21c723437f8656) (w 0xc0c146408787d6 0xaa6154899c8607 0xe0628f852b0b5d 0x69439481c9060d)) (q (w 0x3de42d741c99c32 0x1ca42ef822701ce 0x50c17685ae81cf 0xafa176c72907ce) (w 0x35c16942bf8486 0x2c8c481809f0176 0x25ec43386d5040e 0x89427c850b0a22))) (q (q (w 0x30f40bf409f8012 0x427c17740d7896e 0x3a22177c97b10ce 0x38c49b43978df6) (w 0x1a2c1a8439b800e 0x91c7b08f5c86a3 0x14cc047829f19d2 0xa7e004821501aa)) (q (w 0xe8e2da85a30b5d 0x16ba1d4c4050b5d 0xb4a1d8c56f085e 0x2450542d38012) (w 0xee60048b04876f 0x30e21dfc0090fd5 0x2442543c38012 0xab600482ac878b)))))) (q (q (q (q (q (w 0x11821e5c009176d 0x2462743cd8012 0xfbe004888687a7 0x23a21f9c0091ea5) (w 0x2425f43f58012 0x101600490ca87f7 0xb7220fc00911e5 0x2425e42dd8012)) (q (w 0x10ae004844a8853 0xd8a217c0090d11 0x2409d43638012 0x5600480148277) (w 0x74a088c0090221 0x2453541d38012 0x5ce00481728863 0x672049c0090125))) (q (q (w 0x241a0419d8012 0xad600482b48683 0xc02023c009008d 0x240f943018012) (w 0x616004818483e7 0x802004c009033d 0xf340e1419f80d6 0x70e39481431c2e)) (q (w 0x109a100c015091d 0x118c15c4427876e 0x4fc58444338a32 0x7b4213413f828a) (w 0x27820a2c3b9044a 0x181c46043b987c2 0x17341058c22884f 0x10de07f88b48417)))) (q (q (q (w 0x9ae13582a30531 0x3a2151c4271335 0x962213c5c508b2 0x2a843e588170972) (w 0x331212cc5031016 0x427a225c4ef1396 0x123205cc0590172 0xb4a227c5eb0b52)) (q (w 0xedc0ce445983da 0x125c274828a833b 0x11862d485ea88b7 0x2714231c39b12a1) (w 0x422c26085ae88f3 0x122e28d85ae88fb 0x391a0e5c1cb0bed 0x1552044c08900fa))) (q (q (w 0x1ec40778ad517a2 0x386287837b01c2 0x391a1bdc52d0b5d 0x844033448f895a) (w 0x18343a340679ad6 0xd4e2f283528933 0x60222cc20308b1 0x39a24dc06d0436)) (q (w 0xfc24340e784aa 0x1c1c15a403f82fe 0x32c48348cd10da2 0x1ca475085a91d4a) (w 0x6b6316847f035a 0x16ba176c5a905d9 0x23449c44879f22 0x7ae0f58952811b))))) (q (q (q (q (w 0x31fc3f984eb0f45 0x26ba251c2172186 0x2292071c99b01c6 0x15a2154c9b70552) (w 0x160c53744a982d6 0x5ee0bd85f701de 0x122a256c3f30a81 0x95419c448b8a4e)) (q (w 0x1dc0504339844e 0x122c1e186111c8e 0xdf62f2837c80ef 0x179408381631c8d) (w 0x16843128449079a 0x58e29d8a6f0aa2 0xec60b586ff0761 0x138a06dcf9d01b5))) (q (q (w 0x1ee41d443c38a76 0x2f40fb43a982b2 0x58e6b78162817b 0x391a258c46f0ebd) (w 0x173456f407380e6 0x186c228875f1182 0x24bc4d283e104f6 0x41c45f788630c4a)) (q (w 0x11bc2298e468967 0x1852229c6fb0d82 0xf3c69d44b782be 0x27a407b44b9a0e2) (w 0x31dc31144bd87c2 0x1dac52482cd06ee 0x255441887b70e9e 0x12fe1f0820f0e06)))) (q (q (q (w 0x229a0f9c72b03e5 0x17bc3998877097a 0x20944fd80690812 0x2282261d0710e06) (w 0x131e838873310ee 0x223422082e91149 0x38641c380f9114e 0x12fc64d84c3098e)) (q (w 0x1c0c418874f00d2 0x10246b5853b0a8a 0x80c16942e9a0e2 0x130e47c8ee88883) (w 0x1eec44a831f0946 0xccc39985fb10ee 0x24d46b585ef0a16 0x20bc50b88310f6e))) (q (q (w 0xdb2199d0710812 0x4741e788010dca 0x41c31244c7a0e2 0x41c4085811f1c8e) (w 0x13362e68ef08993 0x138e2db89f50971 0x12920f9d07103e5 0x47427144a58df6)) (q (w 0x13e465944e3a0e2 0x8424d44e98bce 0x86838853f09de 0x12da24dd0710e3d) (w 0x12de83886ff022e 0x9c6838801304e1 0xb9e723808505cd 0x95c1df834505a5))))))) (q (q (q (q (q (q (w 0xc414c81150fca 0x96c1df4345a0e2 0xb9c04282d5022a 0x41c416883451c8e) (w 0x23544028086822b 0x21e8388159021e 0x285c10b84a31cdd 0x41c41e042d18f6e)) (q (w 0x201412a807705cf 0x108a1a2d071044a 0x43c07e43c1876e 0xd9a275d07111b6) (w 0x41c41b54367a0e2 0xda6838836886d7 0xdba1b6d07106d9 0x41c408e436fa0e2))) (q (q (w 0x40e8388102823b 0x44a085d0710215 0x41c408f4113a0e2 0xd568388354823f) (w 0xeea1abd07106ad 0x41c435943bba0e2 0xf3e83883ce89df 0x296a27bd0710fa1)) (q (w 0x41c43ed44fba0e2 0x140e83887e289ff 0xefa284d0710fcd 0x41c43f743bfa0e2) (w 0x144683887fc8a1f 0x2012289d0710ffd 0x41c44094515a0e2 0x146e83888148a2f)))) (q (q (q (w 0x29a28fd0710f49 0x41c416340a7a0e2 0x149e8388822858f 0xa270d07109c1) (w 0x41c400f4003a0e2 0x14ae838883a803f 0x213a296d0710eb9 0x41c44284549a0e2)) (q (w 0x157e83888548aa3 0x21822b1d07110b5 0x41c44314565a0e2 0x15ae83888648acf) (w 0x16922b6d07110d9 0x41c44374577a0e2 0x161e83888848aff 0x223a1f7d07107dd))) (q (q (w 0x41c44484591a0e2 0x166683886148b2f 0xfd22ced07111c5 0x41c410643f5a0e2) (w 0x4068388100841b 0x58220fd071083d 0x41c41c34161a0e2 0x167e83888e6870f)) (q (w 0x23d2205d0710815 0x41c420145a3a0e2 0xb6e83882da8807 0x1a822d2d0710c61) (w 0x41c40fa45aba0e2 0x16b683888f683eb 0x19da217d071085d 0x41c433645b5a0e2))))) (q (q (q (q (w 0x16f683886f88b77 0x1afa1b1d07106c5 0x41c407c45c7a0e2 0x61e838818681f3) (w 0x12ea0abd07102ad 0x41c41f844bba0e2 0x1766838885687e3 0x1d2a2f0d0710ce5)) (q (w 0x41c408745e3a0e2 0x45e8388116821f 0x1e822f2d0710ef1 0x41c42c745eda0e2) (w 0x4ee838813a8b1f 0x75a0b7d07102dd 0x41c40f341d7a0e2 0x74e83881d283cf))) (q (q (w 0x102143d071050d 0x41c40b94041a0e2 0x416838810482e7 0x822008d0710021) (w 0x41c41224209a0e2 0x5e8388016848b 0x24a006d0710019 0x41c40fd4093a0e2)) (q (w 0xf2683883c883f7 0xb52150d0710541 0x41c419f42d5a0e2 0x5468388150867f) (w 0x7c2185d0710615 0x41c402341f1a0e2 0xc36838830c808f 0xa9a0c2d0710309)))) (q (q (q (w 0x41c401742a7a0e2 0x4668388118805f 0x712057d071015d 0x28c03941c5a0e2) (w 0x8fa039c10f0312 0x40c0c540a38426 0x1b24295814f1c8e 0x84e2d883388207)) (q (w 0xd9c2c786e5072d 0x17b41b4423f86de 0x79c03782be8673 0x354c4a841e790ce) (w 0xe5215fc9c5000e 0x4fc39b4197832e 0x174c0d0831b0032 0x27ec4ed8a370b7e))) (q (q (w 0x10543d9881b0f5a 0x4fe19583e103fa 0x194c27e868d1b1d 0x65e1d281968343) (w 0x174c2c581990ae9 0xe5627e8ed88637 0xf7e1ef81fd0829 0x391c0b483ff0141)) (q (w 0xf3c2d8838103ae 0x177c28a808104aa 0xcac25040818462 0xffe1958ea68143) (w 0x36606c852106f5 0xa3418182c9106d 0xfac03d8a1f049e 0xe6413785c680f7)))))) (q (q (q (q (w 0x159c2af85790596 0x356427a807a851b 0x14641468e4702ba 0x1ee0e281170aca) (w 0x93c1b6852103a5 0x3664170818f0db2 0x8cc2818035000a 0x1684312807b0136)) (q (w 0x8ce08b853b0ace 0xa3649786eb126d 0xb2e46086eb1191 0x93c34d85210601) (w 0xefc1dd870f0e22 0x26c2da82d50322 0x189408b853b0866 0x148412742d58ace))) (q (q (w 0x16f42da81d30322 0x1ec0ae809b1b32 0x168431282d50466 0x1ee29d81170ace) (w 0x8ce4a386eb12a1 0xb56119845d0efd 0xb865f785670b06 0x139c366842b049d)) (q (w 0x1941dd87110322 0x11bc05785bd0b6a 0x1bec36084530d2e 0xb8453f862500f6) (w 0x39429d81170ace 0x31a42d7407b8e02 0x394c03d8294815f 0xb86375898a80f7)))) (q (q (q (w 0x24e203dc07b18cd 0xdca180c8cb01fe 0xc0e20080ff81fe 0xf4439d876102f5) (w 0x23241f081350b9a 0x5ee10e8303126e 0x24aa1bdc4371245 0x1e1c49443998f16)) (q (w 0x1ec1bd839902f6 0x2374723407b9ca6 0x1b642b1417b8aca 0x5646de809b0752) (w 0x14ec08b8503038a 0xdee4ad85370137 0xdec4c5809b1111 0x914224803686f7))) (w 0x884114814f0152 0xbfc081818d03e2 0xde08b809101aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,25389877308238377689071620),(3,139103321989175),(4,609136623999638260204197675048),(5,117112150016204),(6,12281454625),(7,1013428125940572281),(8,1139543211976794269),(9,123709488275657),(10,9335065932723656401095),(11,8117414157133750182035),(13,1261025489527685125),(14,693328631907169929454030012421),(15,53332085645337),(16,381136357634498110469088052064156211355654),(17,124521868339641412000743429),(22,702645112807104545),(23,6711410712),(24,84121834545192),(27,8892290020760223948840),(29,139102516093015),(31,245464316405211622860920615557715509982258062956756996),(32,6752219967892903673881),(33,7674638256168252833927),(35,8560127016499953066024),(36,72544035607003144633319464),(38,8523251546600273862791),(39,13577884612119143186529),(41,207265525981246),(42,29233155004771096251301176074476658079882593640454),(46,17614238568164833406926900441416704025),(47,1139534415144755255),(48,34155733495842075348230176),(50,1040453574143418566),(51,1062184593820073206847545483284),(52,107),(55,968358042658701432),(57,5903665252851260735633),(58,79723788034088),(59,539802612772142404926092492945),(60,1581209),(61,67706930267885539368288340),(62,110510113611816),(63,1139543211977056444),(64,5132006767728398212135535682658344),(66,84121834528808),(67,626462647057513981711019851806),(68,110510717607976),(69,554655171869065638311988723752),(70,963870384137904182),(71,110510650499112),(72,110511187370024),(73,120960574742681),(74,1445703313504264223),(75,7379382251952721133609),(77,118211795476633),(78,36574175475930884628619296),(79,5131927522639630921859504332742696),(80,4169428067156857454623),(81,257513593465923039463133650961),(83,14295826579),(87,74357830277398995616235721),(89,9961593115210722435078),(92,4888600516789338750449156830208009),(94,9335065932719897845903),(95,869295341517537352),(96,479136350120297425260026517543042636890116),(97,108313439338637),(98,549707643026093256057979797638),(99,103371053684300245210218518),(100,34156213174254879589802025),(102,1585320400517324825),(106,132506789158952),(107,8052809881137044397161287738605572),(108,72845824204910803681378440),(109,684615321202122776),(111,1085494515534463016),(112,36558090317136647953978319133451952145),(113,869295341718765664),(114,1245208),(115,76473450434699700171169949),(116,508963389520461894),(117,116010960257179),(118,1013432526134935672),(123,2454434036766015504572192984989721),(124,81922609545244),(126,743181909715222674),(127,819721659144724505),(128,1153060609002799291),(129,110511657312409),(130,139101174382740),(131,118211392823431),(132,255046177048793809618980880415),(133,14295408787),(134,13208377720165559361615),(135,10537345173),(136,123709353599129),(137,10268876933),(138,77380587552772744329502760),(139,14295441557),(140,8117414167029421940869),(141,1013430876330254481),(142,14295474325),(143,14295408773),(144,206716307038281),(145,8892235973167118614568),(146,9335137992516583022745),(147,9445872500154369114300),(148,12986944728737325260817),(151,299613529878641466431978577945),(152,57181517307951),(157,132506252222623),(159,172874362284813016881043661921343299829623445675827229),(160,9335011852140034465879),(161,1153060607929049303),(162,9445602263832137539624),(163,2515281262251981731506388558430236),(165,2150098845719558013830939430526982),(166,111225344855152481691770897),(167,87421443301508),(168,1107991073731584147),(170,8781695141206379520040),(171,139104395731121),(173,100615582834820),(176,8523355112895135883327),(177,9335020892328396316820),(183,557138004968402315688916795544),(185,7859209295092155449478),(187,69823804979414295523401801),(188,9445872513900076302508),(189,8191322759758404116626),(190,77380587467217548032311416),(193,8781663607213298098318),(194,1107991623890296872),(195,990909027084042374),(201,138003139313814),(203,15384877323888829390877),(205,140754468642973),(206,549703714459905872631067492484),(207,84626320145663420233056273),(208,13577312588443731632169),(209,11806208971389683359769),(210,9335137992516717682876),(212,1013430327111631031),(214,5132046384832744381842732343697448),(216,436900847075967008),(217,89464348029139843910148101),(219,7933018794881413316728),(220,11806335077677747380245),(221,1153060608935682261),(222,16979533911),(223,14942159953224739758086),(224,40878629220683116080474544848105685142),(225,76473450466227646342176944),(226,118211795853465),(227,1000352269719158944142620622877),(228,9335137992516717682845),(229,479138177808791629520237438207410460426268),(231,252565763055637102942576877574),(232,3578961117264472121366),(233,76473450466225446849208509),(234,89464680084040120937947153),(235,8117414157133615865989),(238,2398355975300804935697),(240,11806208965891655467037),(241,4464580493531446640672),(243,8302003191209875800080),(244,4169428067156857446425),(245,7896071222853985009728),(246,106114751766568),(247,8523364123394603802664),(248,1085495065156059176),(249,76473450389659854130413608),(250,1139528917520515229),(251,139103322218702),(253,11611185192),(255,864778000343506977),(256,626467785877970314489765691593),(257,106114751782952),(259,106114751537192),(260,16845865108),(261,4169401045560032829471),(262,1153060607593136293),(265,9335065929424181649565),(266,132504104607784),(271,132506789404712),(277,128108608430120),(281,1572928),(282,132503030603816),(283,132503030849576),(285,9445818439364976550033),(287,69823657405490846865023133),(288,128104984256552),(290,11074052136),(291,100617059360808),(296,99139185689483229163495449),(297,3468280653921994932253),(298,1139531116677685405),(299,96218475716648),(300,888875104420059277859792461897),(301,127005338427432),(302,127004801294376),(306,176475777458198),(307,127005875298344),(308,100616522227752),(309,70126183859674299409661992),(310,76472122102469014796402828),(311,94569074032681),(312,968391031363395680),(314,1071984270166614182),(315,2150190453584585897409895756611588),(318,9335137992516583399625),(321,886453928013460628651850924038),(322,70125999554378543873982599),(323,16577233044),(324,792724804889280552),(325,1044931881714384936),(326,1490998),(327,819750800901324841),(328,131957033336873),(329,131957033582633),(330,1753174),(331,8215069157966257656968425051930630),(332,1044931881580167208),(334,8052413747579061154962553893527577),(335,633901773564441299211911307304),(336,117110606323865),(337,7933059319027762724894),(338,479135186984953884648568406876631385391108),(339,959367336212602920),(340,1035896090862026780),(341,7932924201697455186054),(342,626470506219228780348556173457),(343,72846340961486832418758792),(345,292766964819165206),(346,132503634845736),(347,70126184003809830262341765),(348,8892267502764704342056),(349,15238051037009635106856),(350,689131016531509288),(351,115460717366542587558420535),(352,125),(353,1044949476249731207),(354,725166955476254736),(355,37480611392548597035008028),(357,1294366),(358,170427993694255),(359,122060220711091),(360,71953166688051145660678611619396526109),(361,12483674284),(362,864777998263132252),(364,8560226109437798195345),(365,117107988676632),(366,1040453574142976132),(368,14227906644),(369,1108003720128438407),(370,720660062952005672),(371,1139516821147476125),(372,344405636525108736316810224986898632605721),(373,111225344864159682825822285),(374,9335137992517187461333),(375,4056838483733260222415673632227353),(376,130302598029444),(377,911158024905830687024360202281),(379,139102583201892),(380,1396146124343336982),(383,8892290022962065776680),(384,9297978755151536332825),(385,819742001720991769),(387,9445818456958974992544),(389,139100503253032),(390,118209782013992),(393,1080973871396167761),(396,176479200403518),(397,1878051078097068061),(401,1441187618040913952),(406,3800466171783631323168),(409,4204034875559506929353679214613396957046513718),(410,10469974044),(411,111225344864159682557124625),(412,106114818744468),(413,210014103363639),(415,609133602644400985754874142877),(416,57733181580107307199561768),(417,12987016787980898770969),(418,76472491095906629052506257),(419,4058720597063177322528),(420,72544035616010893442220073),(421,67405547466815706261233797),(422,62870525936592130573213838),(423,7932816108158431928453),(424,3991987216445864941503620530024376271848792108),(425,9076766473647597805703),(426,1499315),(427,1532083),(428,18610672720312785016853357644136726537),(429,299484210213461032581131089897459684737049),(430,33854018585804027250221100),(431,436893148481052697),(432,633901773564549397699273949304),(433,139104395731104),(434,172874819695533912509495272517390240860862844344991769),(435,12617924772),(436,12617924756),(437,11946721428),(438,103366039732372),(439,12617810068),(441,12214804534),(444,126451891183721),(445,118208170983448),(446,122609976574111),(447,4169401049958750429215),(448,123709689569425),(449,104465886920854),(451,123709488275613),(453,1013428126947205273),(456,1396149423549374486),(457,3210026233041032314905),(458,13577312602188029698096),(459,8523395679382683246727),(461,139103321989240),(462,231451358846998),(465,121510330744989),(467,1441220604597854240),(471,1139535514053419196),(472,8302003219252859297951),(473,900805695502098460),(474,139096341905495),(475,106115691282591),(476,2398324445155611033620),(477,16980091067),(478,8560329695528098078856),(479,16980091054),(480,7121289985950399856799),(481,1040453574143418518),(482,9335065928324669931654),(483,864777997927505945),(484,1108003718115483801),(485,1139543209829392544),(486,981902929958609095),(487,16980091037),(488,23690199102),(489,1040453574142902404),(491,210021686665247),(492,12987070831176427577376),(494,1000352269977598010409147957277),(495,11806208971389683359773),(499,1139543211977195725),(500,1013427027905249413),(503,1139548706716352662),(504,117110941868189),(505,105015642783903),(506,1153060607593136300),(509,1139543211641413806),(511,11806425149668885520409),(512,10604191774),(513,1107991073731559572),(514,66498779297091501581082772),(515,105015575683230),(517,14765695123),(518,8560329705974398599375),(519,11806425149670295044137),(521,3468280653922062172192),(523,10330505465492771381255),(524,1040455223410835663),(527,1153060609002799278),(528,716156463324733575),(531,4169428086951825301583),(532,950370032562618505),(534,77378189223827284806606873),(535,1107994922022281365),(536,968384434159108228),(538,8523364151434700537988),(540,11806208975237504294929),(544,869296994543566888),(545,4259596158163557556744481477947382837711224838),(549,3579091728798478155793),(550,112163609419908),(551,9335137992517187346552),(555,206716307120229),(556,106115355779112),(557,594283460734899088633894076456),(559,176478126465056),(560,139103322218616),(561,139103321391168),(568,463922443028193321),(569,240188780329932554224498057238),(571,963883583378350214),(572,123703380607040),(573,31435871731111196889522201),(574,76472417322445533625852039),(576,4169428086949677555753),(577,9445818456959310045329),(579,626470505961059945454511587487),(580,9335065928325274370248),(581,119860794826897),(582,9335137992517187502281),(583,959376681725902980),(585,574468258971620402400817381508),(586,197369719693367),(588,51509735024641985656579100647662878759),(589,117110941712541),(590,15053020595190753755202),(593,1002837821204430742962548776989),(594,8523364151436311257238),(595,34155733495824480477560849),(596,999917328065290399),(597,4516380041046413477258176878303836370794545184),(598,7932924208294994952351),(600,1040449725315408025),(601,313095504890254007998482468591988833263657),(602,693312920779150597624422408200),(603,118211795673241),(604,1139548160517644445),(605,1139543211641413815),(606,63473091250098264033353466779384741913),(607,2454434036764945453804329382420505),(608,932355636938809479),(609,1000352269977598010408543977501),(611,139102516445341),(612,9335047915026477473941),(614,1585320400517324829),(615,72544293924463971663061140),(617,118209782268051),(618,436899745081057309),(620,108312969494662),(621,108211847831768195266109472),(622,13422764104),(624,106115556671516),(625,139104060350621),(626,8302003220901925413017),(628,6653219679582668614819682835791880),(629,1139498677192302738),(630,4464575984431777783833),(631,16980123837),(632,8032705744873831626048321559461917),(635,120960574963865),(637,84122639728724),(639,139100503122053),(640,34155954888307702462160927),(641,118211795779737),(644,11946795156),(647,135252212572310),(648,15235055764),(649,968380030810243102),(650,118208171581587),(651,139101174423700),(653,139101174423716),(655,66498779337645890406187165),(658,869295344537821319),(659,117112082866309),(660,5866753748655930482821),(662,12617924741),(667,10201538584),(671,36573843402999164714557457),(672,7932955736241568268447),(675,14905446628855839596585),(676,108314513014918),(680,1153060609606779073),(684,206716306792489),(685,14647012049144898576388),(686,1736829),(690,118211795820677),(691,120960709206169),(692,122060220711062),(693,16577429652),(694,1153060609002799277),(695,1013428127551529110),(697,14362288214),(699,140754468692125),(701,4058675545121031979039),(702,72845455382635813050351751),(703,118208238657683),(704,391848905735921693),(706,257515709381282286892631638024),(707,16577429668),(710,609133602644441514852582883474),(711,10537312390),(712,139100503122073),(713,3210026229191600709640),(715,1139548160853287069),(716,135252212367508),(718,16979828883),(719,117110606282905),(721,14295728275),(722,9335065899184659005580),(723,1013427027905683604),(725,118209782268054),(726,14161313940),(727,14631420108),(732,16912416869),(733,117110270623897),(736,3579078225696647258134),(741,84632186611108023470596116),(744,188022595969046),(748,1139534415213011097),(749,1139542655241158743),(752,123709756711065),(753,87421443276945),(754,14765695109),(755,1071984270166769830),(757,1736824),(758,12953559197),(760,74357719596934553157623974),(766,8052809885368284702762095335383058),(771,1013428127954034847),(773,33854018585804027250196524),(779,31434469571377318393446417),(780,2398355975300804952081),(782,3209981187697835974676),(783,8043739798320541401236),(786,139103053717710),(789,1736804),(803,7584161833),(805,11806208975237504278545),(817,11806425149669824995345),(819,124828343063657559538458689),(821,131957301805228),(823,1044949476249747589),(837,13208377720715449131055),(861,66196547783641049131622548),(862,2695441),(874,905298849701363728),(889,2150175607069490846926199471661060),(890,116558836572190),(896,1966192),(905,7046948992674494054417),(910,1080932088410931287),(915,4058752127208505458726),(924,1769950938648330244),(925,227053513662486),(926,104465886683271),(928,1823994134176776196),(929,1842008532686258180),(935,3547447),(938,3468379716619109343251),(939,3318031),(940,556749474090244277097970156648469169831942),(941,3547409),(945,27808430103891370167140360),(946,3449113),(948,3514649),(949,3547417),(950,34156250018198482768502816),(951,3383583),(952,3468267126628559306774),(953,3547423),(954,10330424401798990340103),(958,3579091732649251954713),(960,3547433),(961,123709689569481),(966,1783483730447679532),(967,1013432518416449566),(968,1819512527466643500),(969,1108007568553533587),(972,11252991316006586122306),(977,14942340130748496445506),(979,4058720595963329880089),(987,3547457),(989,933440945612931493829139628064),(990,14462706768234515324934),(993,30830486416546749686530052),(996,3481929),(997,3514697),(1001,14610298737421724516418),(1018,609134207402548785087855706262),(1027,3449191),(1028,3481959),(1036,77380144655278989489987729),(1037,3481969),(1043,9445602263833748308127),(1044,3449209),(1049,139102919499976),(1050,53331683188767),(1051,4422080338314117699579800034803847),(1097,596749970605233053198351302801),(1141,1860034479222349855),(1143,47833118138393),(1148,14905446628856040898589),(1150,36572699452641923228180500),(1153,435803256100726314392596783185),(1158,210560637919254),(1181,29319919527907518755242016),(1197,1736825),(1246,4169428084752600662048),(1251,2398346975798534316054),(1253,2892057),(1256,210013029589023),(1260,3383639),(1261,3383607),(1269,109959283875945),(1273,23019110462),(1275,9445872506202152935572),(1277,3383679),(1278,5838921759),(1279,84627943612266493228793864),(1283,1153060609405583580),(1287,279805582186631672750512799761),(1289,9998612718994336612418),(1291,3514721),(1292,3137889),(1299,240188780329896536974230421536),(1301,9076811512392851906713),(1307,210013029670967),(1316,1441187618577842208),(1319,9445818456959310438560),(1321,1024120),(1326,1153060608666992819),(1332,33249297426092078395867158),(1340,1126035162209599666),(1342,1720437186975481918),(1346,9445872508949925167261),(1352,4058707070319363227680),(1354,1860048775423967294),(1355,9335178524913900683425),(1357,108206793860793940805820520),(1360,3383655),(1361,116010759012502),(1365,227055460081686),(1367,34155733495849772466307094),(1370,1139534415078768788),(1376,1040435979809603719),(1380,2629929),(1384,508963389050642505),(1386,3449161),(1387,257520848090832965900827885576),(1390,170981440626743),(1395,3449129),(1400,9445872497405590012092),(1403,2064505),(1409,1950076232515354632),(1411,16980287645),(1412,1787965337157812228),(1414,99135643779503741924089881),(1420,257520848017045989605989679112),(1421,99136086640987943144570948),(1433,8560226109437932347527),(1437,257511175503540295367743766536),(1445,10330505466592283009046),(1446,436884902009634847),(1447,4169428086951623770150),(1459,8302025743298712887456),(1463,279796513545776008663348224020),(1465,89464679944432381115809817),(1467,7822122132367738052740),(1469,72845455265533977341075592),(1476,118210789040275),(1477,968374535333118072),(1484,4169432582853663203376),(1485,91819959591047),(1487,1612350795918647366),(1492,9445746393866908729503),(1495,87971199107205),(1505,4169428084752130695193),(1509,9076843046387410083975),(1521,1040432131183132807),(1527,2064508),(1546,7379517371482253041727),(1552,2064504),(1553,4169387534761150717984),(1562,9076766473643772076103),(1565,4169432591648816554025),(1566,14647012062339038109700),(1567,7416248718502241697832),(1569,210013231112254),(1570,210013231210558),(1578,25635987503),(1580,1261089811427696648),(1586,11806425149670160670752),(1587,1736788),(1588,9076883578784056991945),(1589,983125),(1590,212),(1595,1396149973036507155),(1599,1585320401255530525),(1600,968389382095954055),(1602,74356870952119471957000312),(1604,14228062309),(1607,118210788769887),(1609,99135754568056224505602065),(1611,1085494517682479270),(1624,130305551278212),(1630,7674638256168252850309),(1632,1040455223410417811),(1634,12986944728737324933137),(1641,1139534415078654100),(1644,4464621025928227135520),(1653,8153897781426361991190),(1662,1108003720128938134),(1675,120960574963845),(1681,1585329197751197713),(1682,9445818456959444811977),(1696,62871263855893024783581320),(1698,1108003719927685270),(1710,11806353092075787255839),(1717,67),(1718,238048629940246),(1719,1139528917520589001),(1720,12987016787982039588881),(1721,1153060607593439420),(1723,8560226109435851899015),(1724,138003609215111),(1726,11806208975238779346969),(1727,1013428127148531847),(1728,1441187618913247257),(1729,11806208974138932191257),(1734,111225344864159680946511889),(1735,111225344864159681416273961),(1736,210014103412791),(1737,4058720597062372016160),(1740,128108541313065),(1743,8228180212511533465736),(1748,1108007568822427798),(1756,990909029500002437),(1763,131957436039345),(1765,1040435979809603750),(1767,14832672917),(1770,206716307120201),(1776,999917328065290393),(1785,508963389251969097),(1794,12987016787981905879113),(1803,9335137996365679403184),(1804,1139534415213011092),(1805,1139543210634780829),(1812,77380587498739446620586116),(1816,1396149423549374502),(1825,131954818097257),(1827,9798992004),(1832,15033376864),(1833,1835104),(1834,262472003526792244406432153644),(1840,1585320401457225760),(1841,252559716987521837668862312452),(1858,1153060608063275196),(1869,3579060199205053530137),(1870,3800466176181140906009),(1871,99135643833548586854195225),(1872,1139534415213011140),(1874,1139534415213011077),(1879,1860043277261791305),(1891,4058720593213074628633),(1892,13208377720165559361609),(1894,89466598545441379722797081),(1895,279807395833728110513388732462),(1896,89464348029149190027550728),(1897,210014103412795),(1902,99135754491495030840434713),(1905,227056735281246),(1906,1860039978256883737),(1909,1819512527936544812),(1915,12987016787982040137801),(1916,227055661408278),(1934,9076667379610442629270),(1936,210013029621815),(1950,8560226109437932413063),(1951,824246153117728888),(1963,84628017435285879810891796),(1971,74357793388417197140197542),(1981,702645112807268373),(1986,716156463525953656),(1991,1013432525396369528),(1993,77380144848943670346776751),(1994,436899747228549142),(1995,436896996973273113),(1998,85),(2009,8523220018653901873302),(2025,131949449257033),(2036,1085495618804056136),(2054,122113314174702018609119264),(2064,274853518764904977228000968708),(2068,126457259958377),(2081,8523301086194899755143),(2086,4464440851152645595156),(2088,3579060181061500870676),(2093,84628386433217748785111057),(2097,9335183021915317543032),(2099,1441255788969713689),(2100,114912388489348),(2103,68010305560557000307499128),(2105,76473450434700800018342033),(2110,3468379739159299039239),(2115,1860091655303389209),(2127,900799098364567561),(2145,12986944719391476154397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea054c37b0529 0x58c6b7810b06fa 0x217a0bdcaf702c7 0xdee37589710a7e) (w 0x179c1cb84d902e5 0xdec316902904ea 0xcec13985bf0d0a 0xb5c1638e311e42)) (q (w 0x29242088c5500d2 0x20943db874f13f6 0xf8429d821d1062 0x15a0b9c43b02f6) (w 0x2b41d784751796 0x6400e85af1c8e 0x4e41398e63094a 0x35b463b83750256))) (q (q (w 0xf843a7876b0eb6 0xc7437d87030c5a 0x1b8c26c836c803b 0x16fc3428621072e) (w 0x12140948d9108a2 0x14ec3e688031086 0x15e37d850d0876 0x15c3db801d1491)) (q (w 0x40a4090850d00da 0x1c0c4b8885f0c5a 0x147c11181730dd6 0x16dc1e7825503ea) (w 0x7c0d7811d0a2a 0x1c240bd853b043a 0x1a40978334803b 0xb3424c837480db)))) (q (q (q (w 0x310c1ae412187c2 0x4843a78add1086 0x292420882d7074a 0x1bac4d383e1043a) (w 0x3d401e90208243 0x31dc1ba83771b22 0x1ed44ed89fb00ce 0x269c4b881210f5a)) (q (w 0x40a41d986130dd6 0x5ec57b801d00da 0x35ac1b9801f07c2 0x26b40b185b8803b) (w 0xf642558790807b 0x113400c800280db 0x4e43b584af0302 0x2c642c287cd028e))) (q (q (w 0x143464985c30b92 0x10ec111886706b6 0x9540fa851f0172 0x26ec29d81af0b6e) (w 0x30f2001c9c512f6 0x1e3414b817f0002 0x31dc62a88f906b2 0x292416b874f0ed6)) (q (w 0x61f08411074a 0x4862518c5511f1 0x104452480011006 0xbe2097c3e1043a) (w 0x6e447c85f70de6 0x19c25190c301ea 0x21043a78147942e 0xc454812f1086))))) (q (q (q (q (w 0xf44bd89c11376 0x10441d08a4914a6 0x5da097c3e1043a 0x642d78e47075e) (w 0x4ac09c8e63094a 0x1d3c6b68c771c62 0x219c18e82c700ae 0x7d428f80b90446)) (q (w 0x47428a85b704aa 0x27144dd853b035e 0x26d431683a105ae 0xf44bd89ad0c66) (w 0x51c420401987c2 0x1044524874f0002 0x482000c3e1043a 0x22a400088031086))) (q (q (w 0x2924208812f0032 0x25ec4e089bb043a 0x652983e1007a 0xe4e283cf0005) (w 0x430c07a80d709e1 0x121200cca1700ce 0x1bec2868129186a 0x5fc4da88670256)) (q (w 0x2e421d86330446 0x9540fa80030a3e 0x6445485b7079e 0x2b543b28a1718ee) (w 0x1eb43d887b513b6 0x25ec52989c50002 0x26b44e083e1007a 0x14ec00e89371376)))) (q (q (q (w 0x2a410e801f1ad6 0x614a8c6700f6 0xe03380f10031 0x8ca00ec5b70a3d) (w 0xf3c00e40018002 0x60008e52803b 0x391a02bc4b70a6d 0x1002033c5a30a5a)) (q (w 0xc3403383a1169a 0x341aa8057003e 0x47c723407b92b6 0xc3420180a98216) (w 0x5ac37f8057003e 0xdaa03dc07b12b6 0x100a05cc11f048a 0x2e45c58e470216))) (q (q (w 0x12dc444801f061a 0xd5437f807b1316 0xefc033407b8002 0xfcc1c1824704d2) (w 0xa5206bc3550616 0x594201407b80f6 0xc3405c8e470216 0x394a078c6ff06aa)) (q (w 0x7c43a407b80f6 0x25144a184b701e2 0x6000807b1282 0x249c45c89c71135) (w 0x152472383a10aca 0x22c095815d02a6 0x1ee04d8503022e 0x62c6a281cd0ad5)))))) (q (q (q (q (q (w 0x391c0e682e48217 0x42c0ae81530a92 0x159c08b853b0746 0x27403d810b8a06) (w 0x54c72385651c86 0x42c0ff808b02ba 0x45c2b385830136 0x1bac259407b8d4a)) (q (w 0x191c2b3858305aa 0x1bec3fa83c2813b 0x1ec04e85670a76 0x357204ec0010a6e) (w 0x22e44938c1504ca 0x5740a98e470aca 0xcac04d809d0256 0x276000853700f6))) (q (q (w 0x11442df80651185 0x2c6c77b82f302b2 0x1f2c50b881b0312 0x20bc416802b03f2) (w 0x1564226837f03c6 0x191c04e847f0a16 0x71403d85830876 0x14dc08b85670a06)) (q (w 0x14c07b402b8002 0x2314321845707c2 0x1372029c8c11166 0x3fc00f805302f6) (w 0x24e41d3806c80a7 0xc7c03484bd0666 0x1edc4fd8a17064e 0x20c4412882f0f76)))) (q (q (q (w 0x3754285864f19b2 0x5d400f821d00a6 0x46b586a50056 0x96c34e85f08057) (w 0x14441df86250cbe 0x15945f78115050e 0x1bc37884d90a92 0x26c045815d02a6)) (q (w 0x26b435287330216 0x22242b38503022e 0x23240ac8c8480a7 0x12044da86fb0416) (w 0x14ec44481c500a6 0xd42029c9ad126e 0x1dcc1c881df09be 0x140424a88430e9e))) (q (q (w 0x26d41bc868714fa 0x1961f089ad1376 0xef40be86f10601 0x25ec36a80650456) (w 0x198c433801f135a 0xe8410e8a49064e 0x173439d87ad1b06 0x1964648937026a)) (q (w 0x2324032850b06bd 0x128a032c93707c2 0x8741ee80551396 0x1d9463b801880ab) (w 0x1eb43d887b513b6 0x1fec09c839c8033 0xf7418f84a300aa 0x8741f080191492))))) (q (q (q (q (w 0x22a40cd85b88033 0x19401e897b0032 0x24dc4dd89ad00a6 0x35ac35287330056) (w 0x394c14a8c670002 0x7c02b40018466 0x222200cce5101e2 0x12dc00c89a1003e)) (q (w 0xa54633800101e2 0x33c02d80b28003 0x1bb4000401981a2 0x1054065817e8057) (w 0xf443d687610bf6 0xf610e83e10e76 0x14e2fd8a191e41 0x6000802b18d5))) (q (q (w 0xae2ce84ff1c8d 0x1562f682250781 0x154438c872b0cd5 0x367c312405789de) (w 0x161c0fd80570a96 0x33f42b481930ad6 0x13bc2d184310112 0x80c18a405b8aca)) (q (w 0x35e42f482d309e6 0x19602b87050e0e 0x1b60f681fb0511 0x11f4101824b0845) (w 0x15ac1cf854b05a6 0x1e42c682cf1af2 0x14403684310a76 0x2242b28e4700b6)))) (q (q (q (w 0x13bc2d185a1034e 0xc54169407b82c6 0x4141b783570482 0x13cc24b84911b9e) (w 0x194312807b09ce 0x1b4025843102c6 0x1594723805b00a2 0x19627785a30112)) (q (w 0x13bc10a872b0849 0x1ec0fd83b680f7 0x9141b7409b83e6 0xb6c059ce47013b) (w 0x95c09140cb8b46 0x61403340cf80fa 0x3461aa86ff061a 0x1024017c6eb005d))) (q (q (w 0x3fe3b5800281ef 0x152082c0d10605 0x5140fd8731042a 0x42e27088ab0936) (w 0xfe41db81fb04d5 0x7bc211865f0243 0x841628847040e 0x226c6b584090072)) (q (w 0xecc38188310ed6 0x8407c80b28043 0x168c0858b070136 0x110a010c0d109c2) (w 0x17ea07ccb9f09b6 0xe5c0f785bf0626 0x390c01c80f912e6 0x27207cc97112f2))))))) (q (q (q (q (q (q (w 0x3e404ece47023e 0x13c00189790686 0x2a844fd8a171036 0x2094417882d0ed6) (w 0x168c72187031062 0x84457b84ef0136 0x35ac29d817b0042 0xdcc00080f7020a)) (q (w 0x2dda001c00101a2 0xc2c2968f1d0056 0xd5437f830d0a2e 0x2ca010c4ef00f2) (w 0xc4ad404f8b1e 0x26e2d180b28007 0xce2001c6e90005 0x168c04e40b3823a))) (q (q (w 0xe0018e50813b 0x10a07bc03504dd 0x1422690690996 0x102400f802e81f3) (w 0xe72880030002 0xbe03e825d0245 0x85403d80d50241 0x1b4220828a820b)) (q (w 0xb9c044804f04ba 0x42e11584ef0a2a 0x7ec33e8a5d06cd 0x13bc395807b076e) (w 0x91428c8492823f 0x15dc14c83cd0b5e 0x85439580d51c36 0xa090c59d0112)))) (q (q (q (w 0xb4a001c5730dda 0x26c0fd8357019e 0x47424d85ed0166 0x2ce0018c208137) (w 0x17e44da8a950ff1 0x160c14589030456 0x5e438c841d0836 0x33e4e083d509de)) (q (w 0x3a146b9840d1369 0x2b5c2c1862d0c66 0x173421f81b10a1a 0x7e42d78867213e) (w 0x8ec1ea88c912f6 0x47c09083630aee 0x26b4395807b1c36 0x13bc03c88891342))) (q (q (w 0x219a090cb071316 0x81410d88c9068a 0x3502091c0791112 0x2b427c8867040e) (w 0x285c0ef80cd1a46 0x1c8c42188410ee6 0x1e4444813507da 0x42c4de89b4815b)) (q (w 0x48c05688c9013e 0x2c1c0108937187e 0x167402780051382 0x164056409f89de) (w 0x1e4444820515ae 0x7ec13640ad8a16 0x11642d78055014a 0x23241738255020e))))) (q (q (q (q (w 0x25ec21f8fd3015a 0x262c4d089ad013e 0x27045838021126e 0x13bc2ce8121009e) (w 0x8fc19f865e8043 0x6740fd8587008e 0x894173816908b2 0x842df85cd1192)) (q (w 0x2684090804f000a 0x16742778003132e 0xd1a010c0b30002 0xc2434283f50b06) (w 0x14cc203828b0d9e 0x85414f80d5011e 0x1ec1ea811f0e56 0x16842908836808f))) (q (q (w 0x362027c6250b66 0x1c6c187870505e2 0x1d402783fb0aa2 0x34404e8407000a) (w 0x1ec395821509de 0xd8c1258c89023e 0x13e03c89ad023e 0x10ec43380630045)) (q (w 0x124441b849d0e86 0x16540ca81b513f6 0x3bc273825f0b12 0x1dc4391845909a2) (w 0x8246bc836709aa 0x1b7c382870720c6 0x144025866b019e 0x11ac032805b080e)))) (q (q (q (w 0x26ec4b28d6f00fa 0x173402788a90422 0x13bc04e80391342 0xfb403c8889026a) (w 0x8e46480d1126e 0x8c4bd850b0ef9 0x2224068893707da 0x173402789c100f2)) (q (w 0x26b464489a11192 0x18942b583528047 0x26d2028c53b0992 0x142c10889bd06ca) (w 0x274028816312f6 0xd4c024857080ab 0x1c641c786d308b2 0x5a427786711d9e))) (q (q (w 0x3fc40f4049872e 0x4c402486ad1042 0x17241cb89b50d0e 0x14402a85bf0b86) (w 0x58c4bd8fd30a16 0x26ec4b2853b013a 0x222410884ef135a 0x76428989c100f2)) (q (w 0x26b402780231912 0x405989971342 0x7c00180211152 0x1e400189a11112) (w 0x57c2cc40018002 0x26b41da8af68007 0x2c2338e46803f 0x36e415c84f70816)))))) (q (q (q (q (q (w 0x1dcc3ac402185fe 0x29a417e8281093a 0x424196850d0fda 0x25ec06384550c66) (w 0x165441a84f90042 0x17142ab85830b12 0x22a410b89bb1ad6 0x23240a4895107c2)) (q (w 0x23240a48f950002 0x2c1c4548217003e 0x8e000803b12a2 0x10845bd83bf0195) (w 0x13e443381410452 0x3abc3fc85fb0252 0x85c011803712f6 0x2c1c01d88a912a2))) (q (q (w 0x222400085c5022e 0x2fbc7ce82e10076 0x7c3788001003e 0x176c57b40238002) (w 0x8e00080231382 0x254437886ed03d5 0x155c0118e9d128e 0xd5c2cf40238002)) (q (w 0x37c0f883bf05a6 0x134423b4037843e 0x1a6419285e70c16 0x364c51382f504b6) (w 0x14341d083bf00a6 0x24443380cb12f6 0x87c01b81410062 0x25444da821707c2)))) (q (q (q (w 0x155c583803b1152 0x222400080230b8a 0x3e745f78c670076 0x176c4e040238002) (w 0x1bc40008bef0046 0x7aa011c001003e 0xc67ce85571f2e 0x39842e884d70f31)) (q (w 0xf444f985fb0662 0x74401e82d705f6 0x3a6c76383e1043a 0x35ac2e289bb12a2) (w 0x1ba40184037827a 0x8e0008023006e 0x22a018c1bd17dd 0xa9c01bc15b01ae))) (q (q (w 0x262c27d89370b22 0x2fbc7ce80311112 0xf616080230002 0x1c6403e86c30515) (w 0x3541df841f013a 0x1f4386809c8093 0xc4414586cb0d9e 0x13e06a8049046e)) (q (w 0x30c17782350085 0x153422a86331c8e 0x2a8c027897b014e 0x2e458389ad0706) (w 0xc2c1f783550bd6 0x9a41df809c8087 0x160c021404f848e 0x4dc41a8f9509f2))))) (q (q (q (q (w 0x171406b88c9049a 0x2c1c4a8821d02ea 0x10e00085eb009e 0x12616987070091) (w 0x8dc145840b0111 0xa0a024c0d50092 0x5c43bd88090072 0x115431984a30fd2)) (q (w 0x1244bd80c7014e 0x3cfc3fc85f70b06 0x1714021812b0cce 0x26b44dd896502ea) (w 0x2e41858951043a 0x13c58388a906aa 0x24dc00085570bd6 0x11411a80dc8087))) (q (q (w 0x33140b888670096 0x13e4024897b014e 0x3e5412685fb0b06 0xe241f987f90256) (w 0x26d437e8dcb0576 0xd54583804f0086 0x24dc2f5821d0616 0xc44e08951138a)) (q (w 0x5d401185c50aae 0x1ba4011c001007a 0x9ba011c02314a6 0x74c147836d0592) (w 0x119428c803d9e7a 0x153c2938625192e 0x9ba021c6d70db2 0x111405740518cfa)))) (q (q (q (w 0x13dc2aa86e10a7a 0x1b8c337803c80a7 0x325c2328c690a32 0x3fa402180530c4a) (w 0xdc423f8471136a 0x155433e80f6807b 0x10e2db84e3098e 0x12e41b6811900a1)) (q (w 0x16dc00e86dd0dca 0x210200ec221079e 0x22a451b884305a2 0x232401e897b003a) (w 0x27044dd85c513fa 0x401d8f9d09f6 0x6340958cea803b 0x9bc01a80290aaa))) (q (q (w 0xd5400685bb0a12 0x222427d801d126e 0x35ac5f7803b12a2 0x47ce80230b8a) (w 0x72c2fe87d2803b 0xf610e8e611f3a 0xc841d5805d1275 0x1e32028c21d0b8a)) (q (w 0xf2029c3e307b6 0x27ec3b28a17188a 0x1eb43d887b508be 0x1d54129878d0646) (w 0x14c028821d0b8a 0x25942e2829d00a2 0x474021403d9376 0x2fbc01d803d1152)))))))) (q (q (q (q (q (q (q (w 0xec4a940438002 0xec4e0405192a2 0x740288bef0086 0x3e7463380230002) (w 0x1424137401d8582 0x10e06d88888047 0x4141b180470495 0xa7c03c80010b8a)) (q (w 0x274216824b005e 0x13bc3958363023e 0x10c04d821517de 0x66a017c00100f2) (w 0x13b44db40478e56 0x3d41524053938a 0x4f43aa85c10c3a 0x3be423d87f90422))) (q (q (w 0x22a44da863504f6 0xec02389bb135a 0x10c09e85c500a6 0xab4433405380f2) (w 0x2fbc277803b1192 0x195c555876120b6 0x171409e89fd00a6 0x24da029c0790086)) (q (w 0x373c2604055811a 0x209c033824b0c4a 0xd8c0ab84bb0a2e 0xfc44e284ef0e56) (w 0x14c02a8355017e 0x155c23f8701005e 0xbe000801d00f2 0x3e542c18e2915e1)))) (q (q (q (w 0x47c10888c9026e 0x270445480050e56 0x13bc01d8b07013a 0x14e03c804317de) (w 0x219c3b090871031 0x2324108844b1696 0x1cac02388a912f6 0x17145f784ef0076)) (q (w 0x1e402189fd027a 0x16e38e89c0808f 0x160c46481371f29 0x12ec0ab882703f2) (w 0x13bc01d872b0796 0x16c023805517de 0x155c021802f00a6 0xb04000801d00f2))) (q (q (w 0x664509401d98da 0x23240ef81db0162 0xbac19b88670bc6 0x1dcc403881b021a) (w 0x9fc421883d107e 0x1a1c5a78a7d0502 0xf846b585c50c5e 0x16ba017c2171376)) (q (w 0x122c1de82d9088a 0x4541228f85049e 0x4ac01789b50456 0x25ec0488191031a) (w 0x45c00f805106e2 0x1a9439981bb0086 0xec58388a9003a 0x85c030800117de))))) (q (q (q (q (w 0x2fbc01d8b071152 0x4028801d0b8a 0x3a6c3b68ec6803f 0x7400085c5043a) (w 0x85c611402f87c2 0x7c01d819b1152 0x1714028802f17de 0x7435287330002)) (q (w 0xda00fcf9d18ce 0x10c5f781170b22 0x7c02a83550172 0x26ba017c0010aae) (w 0x130a01bc9ad05ee 0x1e8c2c183f505ea 0x1eb43fc8c7f0bee 0x26f477184270a0e))) (q (q (w 0x11e185800d0b8a 0xc3c4bd86d501b9 0x13e41fa83050a16 0x17ec12688670b06) (w 0x1fe41f98d710bee 0x11c4da82bb1b96 0xc2c4b289bb1152 0x2fbc01d819b009e)) (q (w 0x1ccc2e2802f02ea 0xdc1aa801d0d4a 0x7c02a8051001a 0x25ea017c0010aae) (w 0x184c6f98293056e 0x104a023c6a50aae 0xa402389b502c2 0xec28483a104de)))) (q (q (q (w 0x2fbc08b82a10b76 0x341aa85c50086 0xf445440478656 0x11c5f7803b0336) (w 0x1a943998051005e 0x155c00f8055003a 0xb047ce8c670002 0x1c1c2c18056803f)) (q (w 0x371c22c87a7093e 0x554145806d0d0a 0xbe12e822b00fa 0x26d40178aaf12f5) (w 0x1a942e2813d1786 0x22a410884ef013a 0x2322017c03b160e 0x145c29280ef20a2))) (q (q (w 0x8440178055009e 0xec583809d1152 0x155c0218bef09de 0x7c03c801d0002) (w 0x1dd400d80c0805f 0x1d5477287610ff2 0x8446b5813d0b8a 0x5c35d80768037)) (q (w 0x22a408e85b705ce 0x8bc4dd84ef0036 0xec43389fd1192 0x6e2e2813d094e) (w 0x3bc2c184cf09c5 0x8447ab8e051152 0x3b9423987610ff2 0x8bc00d897b0a16)))))) (q (q (q (q (q (w 0x13bc01d88c910ce 0x4f44fe84a717de 0xbc00e86a50b8a 0x400f80790086) (w 0x219c27c8b328037 0x11443fc8d710bf6 0x184c0748ee30526 0x240a01ec6a50b8a)) (q (w 0x160c266820d083a 0x2aac7ca88c90ff2 0xfdc09580450096 0xd542e28ac117c6) (w 0xf44bd40458a36 0xb7c02289b51be6 0x22a413782110592 0xec28d852d00ce))) (q (q (w 0xd541f88bef09de 0x10c01b801b00aa 0x1e400e80010aae 0x31b4160802f003e) (w 0x17644ad40019ca6 0x3541008d248037 0x7617687290a5e 0xad42ee81f70201)) (q (w 0x26b200ec1c3003a 0x6b425f401f8036 0x228c4b880ef209a 0x66c0098e1903f2) (w 0x1ca44d3895d060e 0x400389471322 0x26b400f888112b6 0x7e4c889ab0002)))) (q (q (q (w 0x107c21784e503ed 0x439483c90006 0x3bc47e402f8dfe 0x386415189711146) (w 0x17bc13880f10336 0x2204394895b125e 0x24bc0718991005e 0x26bc00085ef003e)) (q (w 0xda00fc9ad1356 0x274200fc01f0aae 0x1ba400f402f8b7e 0x644042814e803f) (w 0x7c4d640378316 0xee11c84ea803f 0x15fc0c78baf0579 0x39a01ec22d02b2))) (q (q (w 0x1bac00f40458b62 0x1c4428e8f92808f 0x12e1df872903ee 0x2fbc00085d91911) (w 0x13e00f86f1003e 0x12e1df833d0095 0x11c4cb804f1111 0x14ec053858c809f)) (q (w 0x8641948a4880a3 0x1561f383b080a7 0x134c1f7826714f1 0x14b4723854302ca) (w 0xd5437f830d0616 0x12b412383be80af 0xd54185804100ae 0x76394801c80b7))))) (q (q (q (q (w 0x1ca42d88577090d 0x18605483c480bb 0x2a468b859b0c3d 0x177c1cb82dd0832) (w 0x35400e40638a76 0x281c17180d8803b 0x2a41248237016e 0x20cc1df8cb10996)) (q (w 0x38642d483070912 0xe1c0d28ea51d42 0x322400e87290a76 0x2714003817503b2) (w 0x41cc05e80dc80cb 0x427c29a82350462 0x19e2ef801d00b2 0x1b62ef82ed1911))) (q (q (w 0x1d64e280651192 0xf3c54280ed0919 0x15a203bc7290b62 0xf341b4852d16ee) (w 0x4c03f80ed02de 0x271403b87290286 0x9ec342872680f7 0x195c33d89b50d9a)) (q (w 0x12340e185bf01da 0x1ec1df804b067a 0x14bc1b080770492 0x271400383710e52) (w 0x9bc1b3407b8002 0x442cb86df0a5a 0xcf406c4011879e 0x92450382e3016e)))) (q (q (q (w 0xefc65884cb0152 0x38642d483070912 0x14ec0d28ea51d42 0x3224042c7290286) (w 0x4400381d900f6 0x5d44e283e100ea 0x1a6c0c1407b8002 0xb3c29681e5077e)) (q (w 0x7dc00a81b70ade 0x2ea42ef8d2507ce 0x2714394852f1192 0x5d404286f4802b) (w 0x1ec00a806d138a 0x13c00f80750022 0x402389c5000e 0x11c4e2800712a2))) (q (q (w 0x143c20f40118002 0x1bfc394856f03ee 0xd4019836c80db 0x14bc03f83cd0922) (w 0x3b201ac7290286 0xd4025848d0696 0x9240368b8b0106 0x1ca4297836100ee)) (q (w 0x15201ac355138a 0x271449b80350bbe 0x12e0e48c88806b 0x21402acc89003d) (w 0xd44e2801f0096 0x12e00081750812 0x12c2ef82ed00a9 0xd2025c001138a))))))) (q (q (q (q (q (q (w 0x118a01ac9c50736 0x271402780110096 0xaba008c001008e 0x76412489b501a6) (w 0x70c03b83610c6a 0x1ca4297801d002a 0x564e2862d0736 0x1a6412d84e90d9d)) (q (w 0x160c3e4841f046e 0x10fc0c087630ece 0x19c4c5802d1ef6 0x26d44648063008a) (w 0x25ec326863300ca 0x25443948175002a 0x431689c50736 0x99c1558008802b))) (q (q (w 0xc344da83bf01be 0x1bfc326863300ae 0xd449b897b06aa 0x265c008862d002a) (w 0x5d400f8001138a 0x1ef2004c047009e 0x6cc158873904f6 0xbf454840119ad6)) (q (w 0x1d043c685471676 0x561f281330ab6 0x1c0400f86f10011 0x76378801e8013) (w 0xda01ac06f07a5 0x160201bc22d022e 0x14bc0104045875a 0x334c4fb85e51962)))) (q (q (q (w 0x8608b872908c2 0x2324010804517dd 0x408880371152 0x3224444807912a2) (w 0x8600f80470012 0x1ca41e78a8500b9 0x18412b8048808b 0x126394856d083e)) (q (w 0x71a025cf3f01ad 0x41f43d68761052e 0x4dc1f28aab0eaa 0x2e402588c90bae) (w 0x25ec02f893706aa 0xbd4454802d0092 0x17ac4a8841f0336 0x2714394839b08c2))) (q (q (w 0x26ec0ba85570002 0x84023801d12ca 0x89c02240218012 0x10e404a8936808b) (w 0x2324433809307ca 0x11842f581250906 0x1e44a880010e52 0x12400e8bee8093)) (q (w 0x11c44480090042 0x924055857c803b 0x113c52785e51f1e 0x25ec297827d00c2) (w 0x17c20f856d0336 0x16e439484610bd6 0x155c00f80010812 0x74023893702ea))))) (q (q (q (q (w 0xe6c2dc40498012 0x40248951009f 0xdaa024c047003e 0x13c1e340238046) (w 0x11c004801f0002 0x3e3c227404f803a 0x13c00f85b904fa 0x154a02ac0470002)) (q (w 0x3ecc36b89b504a2 0x3bc0958ad5071a 0x77430c87b104e6 0xff41aa864b0146) (w 0x25c0268d9880bb 0x224c5bd8cbd1c2e 0x14d4118833d0176 0x1961fe804506aa))) (q (q (w 0x2c240df82630c2d 0x19e1ed878d1dd6 0x1b67688ac903c1 0x243aa907d00cd) (w 0x62033c01f0c9a 0x10f404c8edd0d7a 0x19c2ea8e550a0a 0xf6c0368eeb0eae)) (q (w 0x194433832900ba 0x107c02282f51152 0x26ec004872908c2 0x340ec817512ca) (w 0x4027813b12a2 0x1c400f864d0092 0x74023805512f6 0x11c00f85b90042)))) (q (q (q (w 0x2638080470bd6 0x6600080130529 0x200ecc3b0011 0x2fbc072859d0076) (w 0x228c37588a8803f 0x64636401f803e 0x8602f896c8033 0xcbc41087b707bd)) (q (w 0x65c767403b9b1a 0x1ecc18d881b029a 0xf7c347868d0f5e 0x79c004832f0076) (w 0x35ac375898b12f6 0x401085d90c56 0x190c322897a8077 0x242ec862b0076))) (q (q (w 0xa3407280010042 0x25ec0d0813e8077 0x42ec895b136a 0x743d9881b1ad6) (w 0x10543d781970c8e 0x7f400483e50656 0xa3407280010042 0x6400f803b00d2)) (q (w 0x7e165801997de 0x401dc22d0205 0x21f41098868808b 0x1165f78001008a) (w 0x16941b683bb01d5 0x31437280250052 0x28ac089834f031e 0x12c437d82dd08ea)))))) (q (q (q (q (q (w 0xe2c323801d0552 0x17bc116803d02b2 0x39400085df0012 0x2fbc00080450042) (w 0x131429c4025803e 0x18140398b670b4a 0xe2c2d8810f0a2a 0x177c043822d02b2)) (q (w 0x944958873112a 0x2fbc00486a50002 0x101200cc01f0032 0x9611685a9022e) (w 0x394000803b003d 0x400d80208077 0xdb41dd81aa8037 0x14a401486e5018a))) (q (q (w 0x44c0c78a2b1b52 0x12c437d8cc108ea 0x7400d89b5006a 0xf40ac838b0c8e) (w 0x177c0d78009045a 0xec07280010042 0xa3400c801f17de 0x2a5c5cd40198582)) (q (w 0x10bc7238de10326 0x5442d583bf0226 0x1bfc0af83c90006 0x10242b980038002) (w 0x102400189970032 0x1572001c0e50032 0x2fbc14a80e5096e 0x2692001c0190006)))) (q (q (q (w 0x256a00cc92f003a 0x256a00dc0010026 0x6c4f5897105d2 0x24352892f135e) (w 0x25c200dc0030dd6 0x228c109823f1d9a 0x23043c783a1041e 0x1e041ff840f082a)) (q (w 0x6438188310f6e 0x2419580030002 0x9bc05a834c8033 0x95411f8e470702) (w 0x6200bc01703ae 0x191c1f08af70dd6 0x661b9801b0012 0x26b400080131911))) (q (q (w 0x35e200fc0190037 0x49c07c87190c02 0x3a9475080a91962 0xafa010ce190b52) (w 0xf840008135121a 0x322201ac009126e 0x861d083170042 0x22a40168d7d1492)) (q (w 0x219c01a88c90102 0x27140ba84090cc6 0x241f089ad0002 0xf840048319126e) (w 0x846c04035926e 0x44e289ad0346 0x2449b866310ce 0x23240318c888043))))) (q (q (q (q (w 0x26d400089ad0042 0x64001801f006a 0x14401788c88043 0x24dc0ba800100c6) (w 0x27ec644802f8df6 0xd44da80210f5a 0x644d68003003e 0x177c2d88016803f)) (q (w 0x219c1d081f9005a 0x14c2078a491192 0xf840ba800107fe 0x191c00e89b50656) (w 0x4474f40178012 0x2dcc1ca898b04f2 0x2b9c40d8c77005e 0x1ecc4ed89fb15aa))) (q (q (w 0x1c400b87ad0f62 0x744da801b12f6 0xf8400f86470656 0x644d68937138a) (w 0x1ba4008c0030012 0x16a008c01114a6 0x256a00bc05720ce 0xd2200cc40901e2)) (q (w 0x148c7238469088e 0xec46bf87930ad2 0x177c37f80090d4a 0x10200dc16b0002) (w 0x400c83ff001e 0x3e00880030012 0x37544ad801309b9 0x400787b11052)))) (q (q (q (w 0x9c1b6400f8012 0x6c3c98e470052 0x177c37f83551afe 0x1f2c01f40198002) (w 0x1e1407d80f30ed2 0x1c45b9843f16de 0x262c139801912f6 0xe841ea86070a82)) (q (w 0xffc63284151192 0x2400b86470656 0x341aa83710006 0x27144b289ad0022) (w 0xd0200bc001001e 0x2e2c4ff824500b2 0x91c28783850256 0xac4c583bf1152))) (q (q (w 0x102418680f100ae 0x70200cc6ff06aa 0x5b4640829b0ade 0x1bfc1aa80090d4a) (w 0x754433401b8002 0x4641b6823d04be 0x191c00085b10b1e 0x323c00a401d8012)) (q (w 0x1ac0cf812b025a 0x761e7801c802b 0x4ac00a83d70ad1 0x6cc0ea819f04c2) (w 0xdaa00ac0090656 0x20c24884d90066 0x391c0d4878306aa 0x7e0008b890036))))))))) (q (q (q (q (q (q (w 0x3dec00f801510cd 0x26d400d8e47003a 0x341aa81750142 0x2b9c4fd896500d2) (w 0x2a6c5c480131316 0x191c3d68aa1135a 0x5c3d887650032 0x3c0048003138a)) (q (w 0x12a2009c0010022 0x2a6c00988c90bbe 0x6432387ad1542 0x271400b87b10eca) (w 0xc008800f0002 0x3a9421a40138012 0x56000853b014e 0x10fc20b81cf1619))) (q (q (w 0x26d400a898b0b96 0x262a00ac97b135a 0x9dc303818101e6 0x1a1c0f48ed31192) (w 0x2dcc1ca8ed1002a 0x6cc009897b00e2 0x206c00c86470656 0x27ec56a8ae70eca)) (q (w 0x5c3d687b10f66 0x3c4d68965138a 0x3400180090002 0x1ba4001c01100d2) (w 0xe14a800314a6 0x251c0718007125d 0x11e2003c5ef135e 0x1e00080070dd6)))) (q (q (q (w 0x294c37480038006 0x1ba401880038006 0x26d2008c9ad001f 0x90c1158867141e) (w 0x167c07e82850742 0x10a403085d703fa 0x102c46486e50b5a 0xdc27b897b0b4e)) (q (w 0xf8402f84fb0bc2 0x2c1c49b88891152 0x3c00185570012 0x4e00085a90a8a) (w 0x1254345814b0771 0x4f44dd8d6b0d0e 0x24583802d1152 0x25ec030803902ea))) (q (q (w 0xc2ab893700be 0x4f41598001001e 0x56001800f126e 0x974236845b02a9) (w 0x1f400486a50456 0x26d41bc8014802f 0x17c4bd8061002e 0x5d45838937005a)) (q (w 0x155c00480010026 0x3c610800f0006 0x23ac3d683de8027 0x2c1c01288a91192) (w 0x24dc444805f12f6 0x400780030aae 0x16e400480130656 0xe4a008c011001e))))) (q (q (q (q (w 0xc5838937005a 0x24009832b001e 0x3c610801102ea 0xb04003401198da) (w 0x4604980078022 0x12c46488ef0005 0x11e400383550172 0x27142d480110086)) (q (w 0x3c7ce898b0002 0x41bc16140138006 0x1a9414980610c0a 0x4c4da81e90082) (w 0x10c23c80070012 0x44e285a90022 0xc0078f9d1316 0x20840358b02802b))) (q (q (w 0x13e42988d8f10ce 0x191c4da8687001a 0x4402184790012 0xd5401180ef0b52) (w 0x262c0308005000e 0x3c4e280031f3a 0x35da00bc0130002 0x219c38983830e7a)) (q (w 0x3bc00b80150462 0x7a402081670046 0xd5435289b50526 0x16a40088043000e) (w 0x14004801308f2 0xc7ce898b00c2 0x56000800f138a 0x6cc0ca87c30ac1)))) (q (q (q (w 0x1dbc4ec8ae703b6 0xffc34687ad0f62 0x175c1f281370af6 0xcac003800d0006) (w 0x31641b640178012 0x2b9c3b281d504be 0xefc20a806b0f62 0x410c7d983d510ce)) (q (w 0x5c0208167009a 0x22a401c80150c26 0xd5423f8b0700c2 0x10c003800d135a) (w 0x262c4e285a90022 0x11e419580031f3a 0x4c3238001001e 0x19d480640158012))) (q (q (w 0x96406487a30f6e 0x3b2422a85cf101a 0x25944dd868715a2 0x2e64003800d135a) (w 0x4c195864712f6 0x3c004801508f2 0xa00bc0030002 0x32c425a40198b26)) (q (w 0x1b843d887190eca 0xefc7b384150db6 0xa6c0268fb307aa 0x24352800502ce) (w 0x3400085a906aa 0x219a002c0070dfa 0x2c1d0811b01c2 0x61c55a83e906da)))))) (q (q (w 0x2a43238355091e 0x1c00c8041000a 0x25ec0388017136a 0xcac00a86a50522) (w 0x4402180130012 0x44e284790b52 0x3c0018f9d1316 0x582)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h92 h108 h114 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,Z782,(R Z1602 u127 127),Z2471⟩,⟨⟨Z179,(R Z3932 u114 114),Z179,Z179⟩,Z956,Z1825,Z2799⟩,⟨⟨Z486,Z4027,Z486,Z486⟩,(R u21 Z1144 21),Z2022,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4115,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1385,Z2325,Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1648,Z2641⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,Z985,(R u101 Z1890 101),(R Z2856 u127 127)⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,Z1193,Z2047,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z648,(R Z4138 u124 124),Z648,Z648⟩,Z1500,Z2361,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,Z1728,Z2657⟩,⟨⟨Z343,(R Z3973 u114 114),Z343,Z343⟩,(R Z1041 u92 92),(R u101 Z1933 101),Z2898⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1220,(R u121 Z2102 121),Z3325⟩,⟨⟨Z698,(R Z4162 u124 124),Z698,Z698⟩,Z1538,Z2383,Z3649⟩⟩,⟨⟨⟨Z151,Z3911,Z151,Z151⟩,Z896,Z1791,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,Z1288,(R (R Z2196 u41 41) u59 59),Z3432⟩,⟨Z751,(R u63 Z1560 63),Z2417,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z786,Z1606,Z2485⟩,⟨⟨Z183,(R Z3937 u124 124),Z183,Z183⟩,Z967,(R Z1843 u44 44),Z2812⟩,⟨⟨Z492,Z4034,Z492,Z492⟩,(R u85 Z1166 85),Z2026,Z3158⟩,⟨⟨(R Z613 u108 108),Z4120,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1391 u92 92),Z2333,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1656,Z2645⟩,⟨⟨(R Z297 u69 69),(R Z3958 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,Z996,(R u101 Z1898 101),Z2869⟩,⟨⟨Z511,Z4054,Z511,Z511⟩,Z1199,Z2051,Z3304⟩,⟨⟨(R Z668 u69 69),(R Z4143 u114 114),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2367,Z3612⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,Z1753,Z2661⟩,⟨⟨Z371,(R Z3978 u124 124),Z371,Z371⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2907⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1224,Z2152,Z3333⟩,⟨Z709,Z1542,(R u63 Z2390 63),Z3656⟩⟩,⟨⟨⟨Z157,Z3918,Z157,Z157⟩,Z920,Z1799,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,(R (R Z1337 u92 92) u122 122),(R Z2218 u108 108),Z3437⟩,⟨Z761,(R u63 Z1569 63),(R Z2432 u127 127),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,Z790,(R (R Z1629 u28 28) u64 64),Z2560⟩,⟨⟨Z187,Z3943,Z187,Z187⟩,Z971,(R Z1866 u108 108),(R u63 Z2823 63)⟩,⟨⟨Z498,Z4039,Z498,Z498⟩,(R u85 Z1170 85),Z2031,Z3204⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4125 u114 114),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u21 Z1449 21),Z2342,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨(R Z323 u5 5),Z3964,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1014 u28 28),(R u37 Z1906 37),(R Z2884 u64 64)⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1205,Z2055,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z677,Z4148,Z677,Z677⟩,Z1525,Z2371,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,Z829,Z1765,Z2665⟩,⟨⟨Z379,Z3986,Z379,Z379⟩,(R u85 Z1069 85),Z1958,Z2911⟩,⟨⟨Z541,(R Z4076 u124 124),Z541,Z541⟩,Z1228,(R (R Z2167 u108 108) u122 122),Z3341⟩,⟨Z719,Z1546,Z2395,Z3663⟩⟩,⟨⟨⟨Z161,Z3923,Z161,Z161⟩,(R Z934 u114 114),Z1809,Z2753⟩,⟨⟨Z460,(R Z4012 u124 124),Z460,Z460⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z560,(R Z4106 u114 114),Z560,Z560⟩,Z1341,Z2222,Z3465⟩,⟨Z772,Z1580,Z2437,Z3735⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z794,Z1635,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,Z981,(R Z1870 u108 108),Z2839⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1187,Z2043,(R Z3209 u122 122)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R u85 Z1481 85),Z2354,Z3551⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z816,(R u101 (R u65 Z1704 65) 101),Z2653⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,(R Z1036 u92 92),(R u37 Z1911 37),Z2890⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,Z1216,Z2060,Z3319⟩,⟨⟨Z684,Z4154,Z684,Z684⟩,Z1532,Z2375,Z3620⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u85 (R u65 Z868 65) 85),Z1782,Z2680⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,(R u21 Z1081 21),(R u37 Z1962 37),(R u121 Z2938 121)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R u121 Z1271 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3390⟩,⟨Z724,Z1556,Z2409,Z3670⟩⟩,⟨⟨⟨Z175,Z3928,Z175,Z175⟩,Z944,Z1814,Z2778⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,(R u21 Z1131 21),Z2011,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R Z587 u44 44),Z4110,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2311 101),Z3501⟩,⟨Z777,Z1587,(R Z2459 u64 64),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z783,(R Z1603 u127 127),(R Z2482 u108 108)⟩,⟨⟨Z180,Z3933,Z180,Z180⟩,Z957,(R Z1839 u44 44),(R Z2802 u114 114)⟩,⟨⟨Z488,Z4028,Z488,Z488⟩,(R u85 Z1156 85),Z2023,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z593,(R Z4116 u114 114),Z593,Z593⟩,(R Z1388 u92 92),Z2329,Z3512⟩⟩,⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z805,(R Z1653 u92 92),Z2642⟩,⟨⟨Z289,(R Z3953 u114 114),Z289,Z289⟩,Z988,(R u101 Z1891 101),(R Z2858 u127 127)⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,Z1195,Z2048,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,Z1501,Z2362,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,Z1737,Z2658⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,(R u21 Z1044 21),(R u101 Z1934 101),Z2900⟩,⟨⟨Z528,Z4069,Z528,Z528⟩,Z1221,(R u121 Z2106 121),Z3327⟩,⟨⟨Z702,Z4163,Z702,Z702⟩,Z1539,(R u63 Z2385 63),Z3651⟩⟩,⟨⟨⟨Z152,Z3912,Z152,Z152⟩,Z899,Z1796,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u1 Z417 1),(R Z4001 u114 114),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1105 85),Z1983,(R u121 Z2943 121)⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,Z1320,Z2214,Z3433⟩,⟨Z753,(R u63 Z1562 63),Z2421,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z787,Z1608,(R Z2486 u108 108)⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,Z968,(R Z1844 u44 44),Z2813⟩,⟨⟨Z495,Z4035,Z495,Z495⟩,(R u85 Z1167 85),Z2028,Z3193⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4121 u124 124),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1392 u92 92),Z2336,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z809,(R Z1657 u92 92),Z2646⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,Z999,(R u101 Z1901 101),Z2878⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1200,Z2052,Z3305⟩,⟨⟨(R Z669 u69 69),(R Z4144 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2368,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3899,(R u65 Z125 65),(R u65 Z125 65)⟩,Z825,Z1756,Z2662⟩,⟨⟨Z372,Z3979,Z372,Z372⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2908⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,Z1225,Z2161,Z3335⟩,⟨Z710,Z1543,Z2391,Z3658⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z923,Z1800,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,(R (R Z1338 u92 92) u122 122),(R Z2219 u108 108),Z3439⟩,⟨Z766,(R u63 Z1571 63),(R Z2433 u127 127),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R Z1630 u64 64),Z2594⟩,⟨⟨Z188,Z3944,Z188,Z188⟩,Z972,Z1867,(R u63 Z2824 63)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,(R u85 Z1171 85),Z2033,(R Z3205 u122 122)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R u21 Z1455 21),Z2343,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z813,(R u101 (R u65 Z1692 65) 101),Z2650⟩,⟨⟨(R Z326 u5 5),Z3965,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1015 u28 28),(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,Z1213,Z2056,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,Z1527,Z2372,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R u1 Z836 1) 21),Z1770,Z2666⟩,⟨⟨Z396,Z3987,Z396,Z396⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z542,Z4077,Z542,Z542⟩,Z1232,(R Z2168 u122 122),Z3380⟩,⟨Z720,Z1550,(R u63 Z2398 63),Z3665⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,Z936,Z1810,Z2765⟩,⟨⟨Z463,Z4014,Z463,Z463⟩,Z1128,(R u101 Z1998 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z564,Z4107,Z564,Z564⟩,Z1358,(R u37 Z2278 37),Z3467⟩,⟨Z773,Z1582,(R (R Z2456 u44 44) u64 64),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,Z795,Z1641,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,(R u37 Z1873 37),Z2842⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1189,Z2044,(R Z3210 u122 122)⟩,⟨⟨Z625,(R Z4133 u114 114),Z625,Z625⟩,(R u85 Z1487 85),Z2356,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,Z817,Z1712,Z2654⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,(R Z1037 u92 92),(R u37 Z1913 37),Z2894⟩,⟨⟨Z521,Z4065,Z521,Z521⟩,Z1217,(R u121 Z2093 121),Z3321⟩,⟨⟨Z688,(R Z4156 u124 124),Z688,Z688⟩,Z1533,Z2377,Z3632⟩⟩,⟨⟨⟨Z146,Z3908,Z146,Z146⟩,(R u85 (R u65 Z873 65) 85),Z1785,Z2683⟩,⟨⟨Z403,Z3996,Z403,Z403⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,(R u121 Z1274 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3399⟩,⟨Z747,(R u63 Z1557 63),Z2412,Z3677⟩⟩,⟨⟨⟨Z176,Z3929,Z176,Z176⟩,Z945,Z1815,Z2793⟩,⟨⟨Z474,Z4022,Z474,Z474⟩,(R u21 Z1133 21),Z2016,(R u121 Z3039 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4111 u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3505⟩,⟨Z778,Z1591,(R (R Z2460 u44 44) u64 64),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z784,(R Z1604 u127 127),(R Z2483 u108 108)⟩,⟨⟨Z181,Z3935,Z181,Z181⟩,Z959,(R Z1840 u44 44),Z2806⟩,⟨⟨Z489,Z4030,Z489,Z489⟩,(R u85 Z1157 85),Z2024,(R u121 Z3137 121)⟩,⟨⟨Z596,Z4117,Z596,Z596⟩,(R Z1389 u92 92),Z2330,Z3514⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,Z806,(R Z1654 u92 92),Z2643⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,Z989,(R u101 Z1894 101),Z2859⟩,⟨⟨Z508,Z4052,Z508,Z508⟩,Z1196,Z2049,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4141 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1503,Z2365,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,Z1749,Z2659⟩,⟨⟨(R Z349 u69 69),Z3975,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1046 21),(R u101 Z1935 101),Z2903⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,Z1222,Z2117,Z3328⟩,⟨⟨Z705,(R Z4165 u124 124),Z705,Z705⟩,Z1540,(R u63 Z2388 63),Z3652⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,Z906,Z1797,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4002 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z554,(R Z4097 u124 124),Z554,Z554⟩,Z1331,Z2215,Z3434⟩,⟨Z755,(R u63 Z1563 63),Z2426,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R Z1627 u28 28),(R Z2487 u108 108)⟩,⟨⟨Z185,Z3940,Z185,Z185⟩,Z969,Z1848,(R u63 Z2814 63)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,(R u85 Z1168 85),Z2029,Z3199⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4122,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1393,Z2340,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,Z810,(R Z1658 u92 92),Z2647⟩,⟨⟨Z300,Z3962,Z300,Z300⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1201,Z2053,Z3306⟩,⟨⟨(R Z670 u69 69),(R (R Z4145 u114 114) u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1516,Z2369,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3900,(R u65 Z126 65),(R u65 Z126 65)⟩,Z826,(R Z1761 u114 114),Z2663⟩,⟨⟨Z375,Z3982,Z375,Z375⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z2909⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,Z1226,(R (R Z2164 u108 108) u122 122),Z3337⟩,⟨Z713,Z1544,(R u63 Z2392 63),Z3660⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,Z926,Z1801,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,(R Z1339 u122 122),(R Z2220 u108 108),Z3458⟩,⟨Z768,(R u63 Z1572 63),(R Z2434 u127 127),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,(R (R Z1631 u28 28) u64 64),Z2613⟩,⟨⟨Z189,Z3945,Z189,Z189⟩,Z979,(R Z1868 u108 108),Z2829⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,Z1180,Z2034,(R Z3206 u122 122)⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,(R (R Z1470 u25 25) u61 61),Z2344,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z814,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,Z1028,(R u37 Z1908 37),Z2886⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,Z1214,Z2057,Z3317⟩,⟨⟨Z680,(R Z4151 u124 124),Z680,Z680⟩,Z1529,Z2373,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R u1 Z842 1) 21),Z1773,Z2667⟩,⟨⟨Z400,Z3988,Z400,Z400⟩,Z1076,(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z543,Z4080,Z543,Z543⟩,(R u121 Z1265 121),(R (R Z2169 u108 108) u122 122),Z3384⟩,⟨Z722,Z1553,(R u63 Z2399 63),Z3666⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,Z941,Z1811,Z2766⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,Z1129,(R u101 Z1999 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2299 u41 41) u61 61),Z3488⟩,⟨Z774,Z1584,(R Z2457 u44 44),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,Z796,Z1642,(R Z2619 u59 59)⟩,⟨⟨Z284,Z3950,Z284,Z284⟩,Z983,(R u37 (R Z1888 u5 5) 37),Z2851⟩,⟨⟨Z504,Z4046,Z504,Z504⟩,Z1190,Z2045,(R u63 Z3231 63)⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,(R u85 Z1488 85),Z2358,Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,Z1724,Z2655⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,(R Z1039 u92 92),Z1931,Z2896⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,Z1218,(R u121 Z2096 121),Z3322⟩,⟨⟨Z690,(R Z4157 u124 124),Z690,Z690⟩,Z1536,Z2379,Z3644⟩⟩,⟨⟨⟨Z149,Z3909,Z149,Z149⟩,(R u85 (R u65 Z875 65) 85),Z1787,Z2692⟩,⟨⟨Z404,Z3997,Z404,Z404⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z547,(R Z4087 u114 114),Z547,Z547⟩,(R u121 Z1277 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3417⟩,⟨Z748,Z1558,Z2413,Z3680⟩⟩,⟨⟨⟨Z177,Z3930,Z177,Z177⟩,Z946,Z1817,Z2794⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,(R u21 Z1142 21),Z2017,(R u121 Z3040 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4112,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2317 101),Z3506⟩,⟨Z780,Z1596,(R (R Z2461 u44 44) u64 64),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z785,(R Z1605 u127 127),(R Z2484 u108 108)⟩,⟨⟨Z182,Z3936,Z182,Z182⟩,Z962,(R Z1842 u44 44),(R u63 Z2811 63)⟩,⟨⟨Z491,(R Z4031 u124 124),Z491,Z491⟩,(R u85 Z1159 85),Z2025,(R u121 Z3138 121)⟩,⟨⟨(R Z612 u92 92),Z4119,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1390 u92 92),Z2332,Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,(R Z1655 u92 92),Z2644⟩,⟨⟨(R Z296 u69 69),Z3957,(R Z296 u69 69),(R Z296 u69 69)⟩,Z995,(R u101 Z1895 101),Z2865⟩,⟨⟨Z510,Z4053,Z510,Z510⟩,Z1197,Z2050,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R Z666 u69 69),(R Z4142 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1504,Z2366,Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,Z1751,Z2660⟩,⟨⟨Z353,Z3977,Z353,Z353⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2906⟩,⟨⟨Z530,(R Z4071 u114 114),Z530,Z530⟩,Z1223,(R (R Z2139 u41 41) u44 44),Z3329⟩,⟨Z706,Z1541,Z2389,Z3654⟩⟩,⟨⟨⟨Z156,(R Z3915 u124 124),Z156,Z156⟩,Z908,Z1798,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z555,(R Z4098 u124 124),Z555,Z555⟩,(R (R Z1336 u92 92) u122 122),(R Z2217 u108 108),Z3436⟩,⟨Z757,(R u63 Z1566 63),(R Z2431 u127 127),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z789,(R (R Z1628 u28 28) u64 64),(R Z2537 u114 114)⟩,⟨⟨Z186,Z3942,Z186,Z186⟩,Z970,(R Z1865 u108 108),(R u63 Z2815 63)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,(R u85 Z1169 85),Z2030,Z3200⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4124,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1447,Z2341,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,(R u37 (R u1 Z1666 1) 37),Z2648⟩,⟨⟨Z309,Z3963,Z309,Z309⟩,(R Z1013 u28 28),Z1905,(R Z2881 u64 64)⟩,⟨⟨Z515,(R Z4057 u114 114),Z515,Z515⟩,Z1202,Z2054,Z3310⟩,⟨⟨Z671,(R Z4146 u114 114),Z671,Z671⟩,Z1522,Z2370,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,Z827,(R Z1763 u114 114),Z2664⟩,⟨⟨Z377,Z3984,Z377,Z377⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z2910⟩,⟨⟨Z539,Z4075,Z539,Z539⟩,Z1227,(R (R Z2166 u108 108) u122 122),Z3339⟩,⟨Z718,Z1545,(R u63 Z2394 63),Z3661⟩⟩,⟨⟨⟨Z160,Z3922,Z160,Z160⟩,(R Z932 u114 114),Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,(R Z4011 u124 124),Z459,Z459⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z559,Z4105,Z559,Z559⟩,(R (R Z1340 u92 92) u122 122),(R Z2221 u108 108),Z3460⟩,⟨Z771,Z1574,Z2435,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z793,(R (R Z1632 u28 28) u64 64),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z191,Z3946,Z191,Z191⟩,Z980,(R Z1869 u108 108),Z2838⟩,⟨⟨Z501,(R Z4042 u114 114),Z501,Z501⟩,Z1182,Z2042,(R Z3207 u122 122)⟩,⟨⟨Z621,(R Z4130 u124 124),Z621,Z621⟩,(R u85 Z1475 85),Z2345,Z3546⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z815,(R u101 (R u65 Z1703 65) 101),Z2652⟩,⟨⟨Z332,Z3968,Z332,Z332⟩,Z1034,(R u37 Z1910 37),Z2889⟩,⟨⟨Z519,(R Z4062 u124 124),Z519,Z519⟩,Z1215,Z2058,Z3318⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,Z1530,Z2374,Z3619⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u85 (R u65 Z862 65) 85),Z1774,Z2679⟩,⟨⟨Z401,Z3992,Z401,Z401⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z544,Z4082,Z544,Z544⟩,(R u121 Z1268 121),Z2170,Z3388⟩,⟨Z723,Z1554,(R u63 Z2401 63),Z3668⟩⟩,⟨⟨⟨Z174,Z3927,Z174,Z174⟩,Z943,Z1813,Z2769⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,(R u21 Z1130 21),Z2009,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z586 u28 28),Z4109,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3500⟩,⟨Z775,Z1585,(R (R Z2458 u44 44) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,Z797,Z1646,Z2626⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,Z984,(R u101 Z1889 101),(R Z2854 u127 127)⟩,⟨⟨Z505,(R Z4047 u124 124),Z505,Z505⟩,Z1191,Z2046,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,Z1496,Z2359,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,Z1726,Z2656⟩,⟨⟨Z336,Z3972,Z336,Z336⟩,(R Z1040 u92 92),(R u101 Z1932 101),Z2897⟩,⟨⟨Z524,Z4067,Z524,Z524⟩,Z1219,(R u121 Z2100 121),Z3323⟩,⟨⟨Z692,Z4158,Z692,Z692⟩,Z1537,Z2382,Z3645⟩⟩,⟨⟨⟨Z150,(R Z3910 u114 114),Z150,Z150⟩,Z883,Z1788,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z405,Z3998,Z405,Z405⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z548,(R Z4088 u114 114),Z548,Z548⟩,(R u121 Z1280 121),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z749,Z1559,Z2415,Z3689⟩⟩,⟨⟨⟨Z178,Z3931,Z178,Z178⟩,Z954,Z1818,Z2795⟩,⟨⟨Z484,(R Z4026 u114 114),Z484,Z484⟩,(R u21 Z1143 21),Z2019,(R u121 Z3041 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4114,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1384,(R u101 Z2320 101),Z3508⟩,⟨Z781,(R Z1601 u127 127),Z2465,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
