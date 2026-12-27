import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2692897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 127008023060679) (lf 12986944728738600517664)) (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 16040730831) (lf 66528037642281)) (node (node (lf 117108525670547) (lf 116557896908816) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 12544200349672429617172) (lf 1007715)) (node (node (lf 33537319477275) (lf 131953475846196) (lf 33537319477275) (lf 33537319477275)) (lf 4362592315) (lf 68725718556749) (lf 7986864223))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 99135754527527676485877828) (lf 1153045214430625952)) (node (node (lf 918828892453707908) (lf 3457383) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 125354526933016) (lf 47830433718291) (lf 47830433718291)) (lf 8120508441) (lf 1108007568553951430) (lf 1126035161941164210)) (node (node (lf 34636831121435) (lf 123158187999296) (lf 34636831121435) (lf 34636831121435)) (lf 141300197744829) (lf 139103322218701) (lf 1157563659344281824))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 1794255) (lf 125909249589412)) (node (node (lf 6493974569610265067656) (lf 3506547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 114912724066449) (lf 7449927727)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860061) (lf 53332287332425) (lf 2040054)) (node (node (lf 8191210140077751713934) (lf 125358553464916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734143692805) (lf 53332690001999) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 483375) (lf 13758931085) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 5704933395) (lf 13577312604388730732592)) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 14832853147) (lf 1711436586065559612)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 1026932878649892996) (lf 123710025162911) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 118211393151111) (lf 123710025212065)) (node (node (lf 7379454313395251101828) (lf 3228003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 16040845519) (lf 68727060930661)) (node (node (lf 117108525703317) (lf 131951059927056) (lf 117108525703317) (lf 117108525703317)) (lf 99517749035156) (lf 117112082825364) (lf 679987)) (node (node (lf 85837127663781805736230924) (lf 1638472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228243487) (lf 105180088500219139439820828) (lf 1720442135247568958))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 114912455614661) (lf 15504023779)) (node (node (lf 96216999387271) (lf 3211631) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 47830836371463) (lf 138548666662936) (lf 47830836371463) (lf 47830836371463)) (lf 94905178124558541550665754) (lf 1108007568553853078) (lf 8121147479)) (node (node (lf 86441664369572614550798350) (lf 136352327729216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 141300197728417) (lf 121510330736797) (lf 9482761497348356702400))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 6241787981) (lf 61029942616135)) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 123709085524113) (lf 132507191861423)) (node (node (lf 84628054144109948558278664) (lf 1294366) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221912093) (lf 48933972287513) (lf 8389615707)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 11953940561512800755716) (lf 53332689936415) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 1695823) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14698586323) (lf 132507057660081)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 53332555817045) (lf 141304224768189)) (node (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 56630151028807) (lf 1008928926708973774) (lf 3522847)))) (node (node (node (node (lf 1409359877) (lf 3326265) (lf 1409359877) (lf 1409359877)) (lf 8264866511433774596240) (lf 1035941177416278150) (lf 123709890896033)) (node (node (lf 86321394720901) (lf 3391845) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 1712209) (lf 68727060930605)) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (lf 4362510361) (lf 52232775721031) (lf 2023635)) (node (node (lf 121508719763613) (lf 1867876) (lf 121508719763613) (lf 121508719763613)) (lf 105015844126878) (lf 139103322218715) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (lf 1026915284316102788) (lf 936859236700815496) (lf 59930430971973)) (node (node (lf 113811198713999) (lf 3342703) (lf 113811198713999) (lf 113811198713999)) (lf 8781505959783715618958) (lf 123709085573321) (lf 1135039063399170220)) (node (node (lf 87421443301511) (lf 1277980) (lf 87421443301511) (lf 87421443301511)) (lf 16845889723) (lf 66526426882133) (lf 16712130791)) (node (node (lf 105014166282395) (lf 123158724870216) (lf 105014166282395) (lf 105014166282395)) (lf 1153027620231151776) (lf 8265136760400524181660) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 7315628109) (lf 108203214782563847118798886)) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 8265082710607389065360) (lf 131957436039342)) (node (node (lf 88520954912905) (lf 117658348077086) (lf 88520954912905) (lf 88520954912905)) (lf 68723570810925) (lf 66526963769369) (lf 16980599003)) (node (node (lf 53328528793617) (lf 131955757547606) (lf 53328528793617) (lf 53328528793617)) (lf 125908377215173) (lf 6376054863) (lf 3178773))) (node (node (node (lf 84122371432581) (lf 3178845) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 6375989319) (lf 66527500755017)) (node (node (lf 46731190509573) (lf 3539327) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 1744981) (lf 1085498367919390896)) (node (node (lf 120407194820755) (lf 1474612) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 51133398294557) (lf 141304224522429)) (node (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (lf 56630687948871) (lf 1004422578034032798) (lf 3227943)))) (node (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 44535120453701) (lf 1013431976714698912)) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 53331750412305) (lf 13429734148748914294828)) (node (node (lf 6641530511650192507012) (lf 109961363914776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120606745) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 8117414157133615939732) (lf 2064508) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356260897) (lf 139103053766813) (lf 141303956250849))) (node (node (node (lf 4764917767) (lf 3408201) (lf 4764917767) (lf 4764917767)) (lf 1324083581899038726) (lf 745549) (lf 13134568226422339960868)) (node (node (lf 927837191354310790) (lf 3457393) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416605713) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 118208171532423) (lf 117658213859356) (lf 118208171532423) (lf 118208171532423)) (lf 35738222026781) (lf 53332287348761) (lf 1693419988264484952)) (node (node (lf 8191075032088930599054) (lf 136352864600136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1613893) (lf 9298167940976408625308) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 3424597) (lf 40133315338245) (lf 40133315338245)) (lf 96768366002340) (lf 15906513101) (lf 1108016365720846502)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 8855446076609772716176) (lf 62129856913489)) (node (node (lf 84122707067016) (lf 131951999451166) (lf 84122707067016) (lf 84122707067016)) (lf 106115557187765) (lf 8255152219) (lf 68727732019293)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 117111747289221) (lf 105784551419033653416149022) (lf 3277079))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 7449731087) (lf 62129454227529)) (node (node (lf 86321931657363) (lf 98965710602256) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834773) (lf 12544200349672429731908) (lf 1007735)) (node (node (lf 981886983952629915) (lf 117659824472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 53332555767837) (lf 1153060609606779068)) (node (lf 123708011454623) (lf 12027736550504854511622) (lf 53332689952801) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 118210990497927) (lf 12986944728738600452128)) (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 14966972615) (lf 62129453998121)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 121510330671253) (lf 1007699)) (node (node (lf 33537319477269) (lf 136351522422836) (lf 33537319477269) (lf 33537319477269)) (lf 4362592303) (lf 51132995575837) (lf 1720442135784570974))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 99135754527523827993837576) (lf 1859683)) (node (node (lf 1171471) (lf 3506535) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 53331750395921) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 1405158271601672216) (lf 999917328870719638) (lf 2023543)) (node (node (lf 34636831121431) (lf 125357211287616) (lf 34636831121431) (lf 34636831121431)) (lf 141300197744817) (lf 123709890863261) (lf 1157563659344150720))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (lf 126455515512999) (lf 14631420108) (lf 1062975421309026468)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 13503521126143398363182)) (node (node (lf 1677910025) (lf 136349911810076) (lf 1677910025) (lf 1677910025)) (lf 35738221977645) (lf 66526963769429) (lf 2097401)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 6510338135) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 163831125229612) (lf 15906611405) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 6107619411) (lf 132507192107217)) (node (node (lf 10404368998033204142098) (lf 109962437656616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 53330676293649) (lf 136354743648356) (lf 53330676293649) (lf 53330676293649)) (lf 1026937276964839556) (lf 123710025097375) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 127007486173319) (lf 141302345490641)) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 14966972559) (lf 62129722662989)) (node (node (lf 99516071190661) (lf 138548129792016) (lf 99516071190661) (lf 99516071190661)) (lf 846776247694688404) (lf 990909030104334484) (lf 13651140118577370775602)) (node (node (lf 88521223397525) (lf 1736788) (lf 88521223397525) (lf 88521223397525)) (lf 11732417495893935505438) (lf 105181121531399715726917660) (lf 1720439936224313406))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 114912455614601) (lf 1876069)) (node (node (lf 113809185431687) (lf 3244399) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 10256524826167014998022) (lf 86871887822876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819341499) (lf 9076798001593970114710) (lf 974951)) (node (node (lf 86441664369572614550765582) (lf 138551351017536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 141300197630113) (lf 139103053717661) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 7315529805) (lf 61029808365639)) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 132505178546321) (lf 131407143362735)) (node (node (lf 88520954929301) (lf 105563719991326) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311917) (lf 66526426865689) (lf 8389615675)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 11953940565911115702276) (lf 6510338079) (lf 3211529))) (node (node (node (lf 92919001325703) (lf 3359067) (lf 92919001325703) (lf 92919001325703)) (lf 12483674284) (lf 5436465223) (lf 66528037642343)) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (lf 1378133375302656018) (lf 14295916691) (lf 141303419117745)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 106115557073053) (lf 68725987057755) (lf 139105067180221)) (node (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 1008928926708973726) (lf 3244321)))) (node (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773776) (lf 1035945575462789254) (lf 141302345474209)) (node (node (lf 95117487743109) (lf 3424613) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 53331750412361) (lf 62129722466349)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (lf 8120705077) (lf 103367511432038939215151174) (lf 2023603)) (node (node (lf 103914386137229) (lf 1884262) (lf 103914386137229) (lf 103914386137229)) (lf 1581121) (lf 123709890977949) (lf 141304224686305))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (lf 1026919682631049348) (lf 110514207752328) (lf 13134568226422340206660)) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 132505178595529) (lf 1135037413527748780)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 48934106603545) (lf 16712130775)) (node (node (lf 87421577519247) (lf 125357748158536) (lf 87421577519247) (lf 87421577519247)) (lf 9445602264933595480224) (lf 9298167940976811344028) (lf 3252619))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 100344827939109294114897932) (lf 108203214755541699262988326)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 8855378520966094717072) (lf 131407076245678)) (node (node (lf 720660063086346376) (lf 123155906297886) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810909) (lf 66526426767385) (lf 16980598971)) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (lf 117111478853765) (lf 52232641437727) (lf 3326229))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 7449731143) (lf 66527500754985)) (node (node (lf 46732801187861) (lf 83572547584016) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 48933972369477) (lf 9445818464107209818288)) (node (node (lf 120409073901723) (lf 105565196386356) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 68725718605853) (lf 139104127525053)) (node (lf 123705863954585) (lf 56630687883271) (lf 1843297) (lf 3309863)))) (node (node (node (node (lf 4630814725) (lf 3309887) (lf 4630814725) (lf 4630814725)) (lf 10773348923201055662084) (lf 48933166964805) (lf 1153045214564941984)) (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 53331750395977) (lf 13429788193594314162220)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362412057) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 8117414157133615939724) (lf 109964048269376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592305) (lf 123709890928845) (lf 141303956250817))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 181425459019852) (lf 130307497435301)) (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446957) (lf 132505178595473) (lf 7584211023)) (node (node (lf 711652314142883974) (lf 123155772080156) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723839311931) (lf 66526426882121) (lf 17181909238)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 1826911) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (lf 92919873962120) (lf 14027432077) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 1728595) (lf 13577312605488510992464)) (node (node (lf 87971199107208) (lf 136350046027806) (lf 87971199107208) (lf 87971199107208)) (lf 106115557187741) (lf 6376087635) (lf 68726792364093)) (node (node (lf 53328528777233) (lf 136354475212896) (lf 53328528777233) (lf 53328528777233)) (lf 125907840311429) (lf 123710025195735) (lf 3293463))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 100949364644900102929432590) (lf 66527500738633)) (node (node (lf 99516071190675) (lf 1179664) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 12544200349672429731860) (lf 974947)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401632412) (lf 68725987057741) (lf 1139548160517701820)) (node (lf 88521223381137) (lf 118211393167559) (lf 53332555735073) (lf 3244331))))) (node (node (node (node (node (lf 141838207991812) (lf 3195187) (lf 141838207991812) (lf 141838207991812)) (lf 123708011454621) (lf 127007083520135) (lf 12986944728738332016672)) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 16040714439) (lf 66527500509225)) (node (node (lf 86321931657349) (lf 125353990062096) (lf 86321931657349) (lf 86321931657349)) (lf 103366241173668) (lf 120960574963908) (lf 1007667)) (node (node (lf 51131384569877) (lf 138550545711156) (lf 51131384569877) (lf 51131384569877)) (lf 4362592287) (lf 68725718556701) (lf 1720442135784570942))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 99135754527527676485877768) (lf 6913040483)) (node (node (lf 9961593105863934074886) (lf 3178861) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 47830433718279) (lf 131951596797976) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 1108007568553951382) (lf 991351)) (node (node (lf 34636696870935) (lf 126456722931776) (lf 34636696870935) (lf 34636696870935)) (lf 106115557105825) (lf 139103322218653) (lf 1157563658807279808))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (lf 126455515504774) (lf 1679437) (lf 129757741613220)) (node (node (lf 7674638247921714299016) (lf 3375481) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 123709085556881) (lf 132507192058063)) (node (node (lf 18143619751945) (lf 138548935098396) (lf 18143619751945) (lf 18143619751945)) (lf 35738221977629) (lf 53332287332377) (lf 2056315)) (node (node (lf 18144022470681) (lf 131955623329876) (lf 18144022470681) (lf 18144022470681)) (lf 55531042021381) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 14832738445) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 5839151123) (lf 141303419347153)) (node (node (lf 10404369013426366930962) (lf 116559507521576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138605) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 87045020344130017658339344) (lf 138553766936676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1630279) (lf 122610245099679) (lf 3326235)))) (node (node (node (node (lf 9798992004) (lf 3506485) (lf 9798992004) (lf 9798992004)) (lf 123708011454609) (lf 127008023044231) (lf 141302345490593)) (node (node (lf 24740957921293) (lf 3342691) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 16040714383) (lf 62129722662957)) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 120960574849172) (lf 2056439)) (node (node (lf 103914654638235) (lf 1753174) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 105181121517887267174711324) (lf 141304224751857))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 114362699792580) (lf 59930162520133)) (node (node (lf 96217938927759) (lf 3260783) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 101553901283135817486237712) (lf 139104127393965)) (node (node (lf 87421443301523) (lf 92369446043676) (lf 87421443301523) (lf 87421443301523)) (lf 12685107355) (lf 53332287348821) (lf 974935)) (node (node (lf 88521357615255) (lf 116561655005256) (lf 88521357615255) (lf 88521357615255)) (lf 869299194305052832) (lf 139103053652125) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 6241755205) (lf 61029808136231)) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 132506252353681) (lf 131957436235982)) (node (node (lf 84122774184073) (lf 109961766567966) (lf 84122774184073) (lf 84122774184073)) (lf 68723839311901) (lf 66526963769417) (lf 1007707)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 117111747322053) (lf 6376087639) (lf 3326223))) (node (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 6376005711) (lf 62129454243913)) (node (node (lf 46730922074117) (lf 3473791) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 14698602707) (lf 1153054011731837136)) (node (node (lf 102814874558611) (lf 131952670539816) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472877) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 47833655336967) (lf 1008928926708908190) (lf 3326245)))) (node (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 1035945575865442438) (lf 141302345375905)) (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 117110136348821) (lf 1245208) (lf 117110136348821) (lf 117110136348821)) (lf 3557105689) (lf 103366625961301253300994070) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 1966192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592317) (lf 139103053766869) (lf 141304224686273))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 114362699792520) (lf 13134568226422340206628)) (node (node (lf 927837190414786694) (lf 3408241) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446959) (lf 114912858284177) (lf 1957999)) (node (node (lf 118207768879239) (lf 109961632350236) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 53332287348809) (lf 16577781975)) (node (node (lf 105014032031887) (lf 126457259802696) (lf 105014032031887) (lf 105014032031887)) (lf 1153027620231053472) (lf 9298167940976811278492) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3375445) (lf 13745036271623) (lf 13745036271623)) (lf 97318121808009) (lf 14027432133) (lf 108203214782563847118569510)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 720660063086346376) (lf 125354929586206) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 1794139) (lf 16846119099)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 125907571875973) (lf 6376054815) (lf 3211543))) (node (node (node (lf 110510650499205) (lf 3342685) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 5302181903) (lf 57731273269289)) (node (node (lf 46732801122309) (lf 85771570872336) (lf 46732801122309) (lf 46732801122309)) (lf 4094074931) (lf 51132995625029) (lf 1153054011731607728)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 53332555767885) (lf 1153060609606910172)) (node (lf 106113677910161) (lf 12027664488512367419398) (lf 53332690051153) (lf 3326247)))) (node (node (node (node (lf 9463472261) (lf 3326271) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 57729796874311) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468943) (lf 62127843418185) (lf 13429788191944442740780)) (node (node (lf 7822230220957683957892) (lf 117657945423896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120705065) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 8117414157133615890572) (lf 116561118134336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362575921) (lf 139103322218709) (lf 141303956119745))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 1695949) (lf 129757741859012)) (node (node (lf 82209907429028706310520840) (lf 3359091) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446953) (lf 123709085556937) (lf 7584210991)) (node (node (lf 963857191810515078) (lf 125354795368476) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064504349) (lf 48934106505241) (lf 17181909238)) (node (node (lf 8191210140627843104910) (lf 117661971955796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 55530505183301) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (lf 96768366002312) (lf 14832738501) (lf 1108012517094375590)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 5839167571) (lf 13577312605488510992432)) (node (node (lf 87971199090824) (lf 98967321215016) (lf 87971199090824) (lf 87971199090824)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (lf 125908377182341) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 14027448519) (lf 66527500738601)) (node (node (lf 117108257235091) (lf 105562780467216) (lf 117108257235091) (lf 117108257235091)) (lf 4094074901) (lf 12544182333624451366932) (lf 974931)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298010295745849426076) (lf 53332555702301) (lf 1153060608667254972)) (node (lf 106113677893785) (lf 127007486189767) (lf 12986944728738600517712) (lf 3309867))))) (node (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 127008023109831) (lf 12986944727638820388896)) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992653) (lf 13893165199) (lf 1941613)) (node (node (lf 99516339658901) (lf 126453501706256) (lf 99516339658901) (lf 99516339658901)) (lf 103366241173652) (lf 120960574963860) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 1572928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228341791) (lf 68725718491165) (lf 1720442135784439870))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 99135754527527676485861384) (lf 194620404039779)) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 53331750363153) (lf 139104396091565)) (node (node (lf 47830836371475) (lf 136349643374616) (lf 47830836371475) (lf 47830836371475)) (lf 4228341811) (lf 1108003719927611542) (lf 8121147495)) (node (node (lf 34636696838159) (lf 131954281152576) (lf 34636696838159) (lf 34636696838159)) (lf 141300197728433) (lf 139103053717709) (lf 1157561459784024256))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 5436448837) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 2214797321) (lf 98966650126366) (lf 2214797321) (lf 2214797321)) (lf 68723839311925) (lf 66526426865737) (lf 1024123)) (node (node (lf 18144022470673) (lf 136353669906516) (lf 18144022470673) (lf 18144022470673)) (lf 11953868503918762827780) (lf 6510338127) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 15906480269) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 14430150867) (lf 141303419347121)) (node (node (lf 87421711769747) (lf 123156577386536) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 131956831289446) (lf 88521357631641) (lf 88521357631641)) (lf 47834058006599) (lf 122609976598687) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (lf 7084274890716363292816) (lf 963883583378350214) (lf 141302345474257)) (node (node (lf 42333143965709) (lf 3375461) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 8781650092566125265038) (lf 68727060930637)) (node (node (lf 117110136316053) (lf 86871619387416) (lf 117110136316053) (lf 117110136316053)) (lf 4362510377) (lf 1761367) (lf 2023651)) (node (node (lf 86322065875085) (lf 1835104) (lf 86322065875085) (lf 86322065875085)) (lf 106115691307167) (lf 123709890978005) (lf 141304224751841))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502202318980) (lf 936859236700815496) (lf 55531981545509)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 101553901350691461298487312) (lf 1080994217999302828)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 48934106603593) (lf 7986798679)) (node (node (lf 88521357615247) (lf 117661166649416) (lf 88521357615247) (lf 88521357615247)) (lf 1153027620231151792) (lf 9298167940976811344076) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (lf 89464347790445215167578120) (lf 7315497029) (lf 108203214782563847118798918)) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 8855446076609906966728) (lf 131957436235950)) (node (node (lf 88520954929289) (lf 116558836432926) (lf 88520954929289) (lf 88520954929289)) (lf 33538661785629) (lf 53332287234073) (lf 1007675)) (node (node (lf 35736342749201) (lf 126458199326806) (lf 35736342749201) (lf 35736342749201)) (lf 125907840344261) (lf 6376087583) (lf 3522833))) (node (node (node (lf 110512261111943) (lf 3440987) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 7449747535) (lf 62129454243881)) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 14430134419) (lf 1153054011731837104)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 68725718605909) (lf 141304224653501)) (node (node (lf 88521357598865) (lf 138554572243056) (lf 88521357598865) (lf 88521357598865)) (lf 56629748359175) (lf 1008928926440472734) (lf 3211559)))) (node (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 1646665) (lf 1153045214564942032)) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 8120606761) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 8117288054694580748428) (lf 2031736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356260913) (lf 121510733455517) (lf 141304224555201))) (node (node (node (lf 2617434119) (lf 3375433) (lf 2617434119) (lf 2617434119)) (lf 56628003266567) (lf 114362699776136) (lf 13134550210374361710628)) (node (node (lf 927837191354318991) (lf 3441009) (lf 927837191354318991) (lf 927837191354318991)) (lf 26941055115281) (lf 132506252353743) (lf 7584211047)) (node (node (lf 118208171532435) (lf 116558702215196) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026805) (lf 66526963769431) (lf 2039929)) (node (node (lf 7010483411371519295630) (lf 131954818023496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620096835744) (lf 9298154428528259072156) (lf 3293443))) (node (node (node (lf 40133852209159) (lf 3391829) (lf 40133852209159) (lf 40133852209159)) (lf 792726454291169416) (lf 14832771277) (lf 1108016365720846534)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 8855446076609906933904) (lf 62129856946257)) (node (node (lf 87971199107220) (lf 126454441230366) (lf 87971199107220) (lf 87971199107220)) (lf 95507501207548606221221916) (lf 6376104027) (lf 2072701)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 125908377247941) (lf 6375989279) (lf 3227927))) (node (node (node (lf 92919001325701) (lf 3211615) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 7449862223) (lf 66528037642341)) (node (node (lf 83417800140907063963435012) (lf 86871082516496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187621) (lf 51132995510293) (lf 1153054011597390000)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 68725987057749) (lf 1153060609606910140)) (node (lf 123705863954577) (lf 12027736546106405347334) (lf 53332690051105) (lf 3522857)))) (node (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 57729796874309) (lf 1153045214564843680)) (node (node (lf 918828892453732493) (lf 3424615) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 44535388905489) (lf 139104396091621)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 8120705049) (lf 135804653068439) (lf 1728691)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 11806208975238779502624) (lf 123709890928797) (lf 141303419248833))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 1794253) (lf 129757741858980)) (node (node (lf 114910844690577) (lf 3391859) (lf 114910844690577) (lf 114910844690577)) (lf 62125695639569) (lf 132505178579145) (lf 7449927759)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 66526426882073) (lf 17181909238)) (node (node (lf 8191210140627843072142) (lf 123159530176596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55531042054213) (lf 6510338139) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (lf 96768365985928) (lf 15906480325) (lf 1108016365720617126)) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 14967087323) (lf 1711436586065690684)) (node (node (lf 53328528744465) (lf 126459138850916) (lf 53328528744465) (lf 53328528744465)) (lf 954875284611965060) (lf 123710025162959) (lf 3473689))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 14966989007) (lf 66528037642313)) (node (node (lf 99516339626131) (lf 109960827043856) (lf 99516339626131) (lf 99516339626131)) (lf 3557072917) (lf 12544200348022960848916) (lf 974899)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 68725987057693) (lf 8255299679)) (node (lf 123705863938201) (lf 113812943986823) (lf 106389051217826615441096736) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26b24f9c31d12bd 0x144a4fac54d0a86 0x26524fbc3eb0a6a 0x27ee4c989f98cd6) (w 0x27f64de8537137d 0x27f42a185311395 0x194038800c93fb 0x444110830c93ff)) (q (w 0x280e3a387869403 0x13e2502c4dd0a2d 0x1e1a503c75d0e06 0x32504c6fd0e06) (w 0x2242505c06d00f2 0x283e45a8a0d91b6 0x145628d86fd0a29 0x217a28dc367060d))) (q (q (w 0x20de41b8a1191ce 0x21f4509c8db11b1 0x285e300875d142b 0x1e1250cc6950af6) (w 0x2ac0624a1b8d6e 0xf82062c4430142 0x1414283869f0056 0x287627487510eea)) (q (w 0x62e0c580d702e9 0x287e2f185dd0885 0x28863ba87170a0d 0x288e26e852f09f5) (w 0x289607d810b0019 0x235c513c8e711c9 0x17543b087871453 0x32515c7470e5a)))) (q (q (q (w 0x28be0968a2d8262 0x148e29187110a51 0x1422294c5df07f6 0x28ce08b8a3187a6) (w 0x1d7445aca131169 0x23943c54a358db6 0x1a7c4be4a378f92 0x26824c2c981130a)) (q (w 0x26aa51cc7910f1e 0x28ee51c89dd0f3a 0x56a51ec70d0ee9 0xe3c1354a3f83e6) (w 0x7c40ad4a41871a 0x2916312864e9487 0x291e47288e71189 0x2082524c10f0a0d))) (q (q (w 0x239c42a4a37946e 0x236c4114a4b90be 0x293e46a8842949b 0x294610581f112a5) (w 0x239c43d4a5382b6 0x181452bc8e514ab 0x296e52584fc94b3 0x22f63e488bd0e15)) (q (w 0x268252ec5370c09 0x7cc4a54a5394a6 0x294e0ad8a530416 0x219252fc40300a1) (w 0x265a530c8a11176 0x1c1c31b4a638e86 0x299e46d885694cb 0x295442f4a6990fa))))) (q (q (q (q (w 0x1972535c51314ab 0x22144414a6d8802 0x29be20085269107 0x2162538c7470f05) (w 0x1c0c3c14a739196 0x23ba53bc51314eb 0x21f43034a798f8a 0x17fa53dc8570f7e)) (q (w 0x17fe2a1850114d2 0x9aa53ec3cd0a09 0x100c2914a7f843a 0x2a0e0fe892a9503) (w 0x4aa542c8e711ad 0x79c0db4a878faa 0x24bc08789369513 0x2a36168826a9517))) (q (q (w 0xeda547c3cd0a19 0x79c0dc4a9185be 0x2a56233877a9527 0x25d254bc4c70c41) (w 0x22ca54cc9ad021e 0x2a7644d8a9b91ce 0x2a7e4b8810f1315 0x2a864c1810f138d)) (q (w 0x1df2551c7010c6d 0x1ee43ed4aa58d3e 0x1f6e38c87768f73 0x10ec3fe88791091) (w 0x1ccc39f4aa784c6 0x2aae4dc89af1553 0x40c556c2ef060d 0x2ac6081800c955f)))) (q (q (q (w 0x11e623a847914ed 0x3253bc2df075d 0x8741864ab38806 0x2ade1b48778956b) (w 0x1ffe13187bd0ffd 0x96a55cc4e70a0d 0xdd43bc4abb809e 0x2afe3a9826a957b)) (q (w 0x25da3ebc8c30fad 0x25de54581070212 0x10d2545c5ab0a0d 0x1f72560c43308aa) (w 0x9ec13547dd8f7a 0x2b16352877c9587 0x22ec42d4ac78b5a 0x18dc27e8ac9912a))) (q (q (w 0x249433b89209597 0x2b3e2b185ec959b 0x1402568c375060d 0x221442e4ad394f6) (w 0x2b5e2bb892895ab 0x2b664bd820b12e5 0x2b6e4df820b1339 0x2b764e5820b133d)) (q (w 0x268256fc2df04bd 0x1de2570c1ff03fa 0x79c4a94ae38c1a 0x232c4644ae583fe) (w 0x2ba653388c695cf 0x110a575c5db1501 0x2bbe2cd8aed8b1e 0x1e1a578c8e71135)))))) (q (q (q (q (q (w 0x1c143c34af38e9a 0x2bde3a8856495eb 0x2be6201823500a1 0x1bba57dc5a10c2d) (w 0x16642214afd8d3e 0x1ff63fe826295ff 0xe4254dca9b11c9 0x1e12580c32b054a)) (q (w 0x8fc12e4b039536 0x1f0e3e188cc960b 0x1bd2583c5a51579 0x11742214b098f3e) (w 0x1884241855f1617 0x2ba439c4b0d8c3e 0xb4410e825e961f 0x1a9c16a86f69623))) (q (q (w 0x2c5650485169627 0x21ec3e4885f11ca 0x3258bc5370c0a 0x2c6e09a8b19825e) (w 0x9ac02582c504b9 0x2c4406d82ed027a 0x7f4083815c81b7 0x2c5e2e18b16963b)) (q (w 0xeda58fc2df04b9 0x2372590c1fd06de 0x45c5584b239196 0x2c962bf87609563) (w 0x1d82593c5a9151d 0x76c3014b298e8e 0x2cb603f815a9657 0x1d82597c7470ebd)))) (q (q (q (w 0xa7c1d64b318df2 0x3e40064b33854a 0x1d0259bc105166b 0x293446c4b398e62) (w 0x2cee082815c949b 0x1ac20c7c18f0181 0x158c2f44b3d88be 0x2cfe1e886408ac7)) (q (w 0x238a5a0c7550e41 0x144a5a1c7610f8e 0x293c4544b458b86 0x218a454c6c30876) (w 0x2d264758b479196 0x232c41d4b4b8a26 0x10945a6c87f1077 0x1ec25a8c605169f))) (q (q (w 0x143fd8b539186 0x190414286b096ab 0xa1412f4b578c7a 0x9aa5acc6b104fe) (w 0x21125adc36106e6 0x2d4e21d800516a6 0x1d825aec6870ebd 0x1d825afc7bf11b2)) (q (w 0x2d8e3038b61942a 0x2d125b2c8c31089 0x236c41c4b678e5a 0x16642b24b6990ae) (w 0x1aa431e4b6b82d6 0x2dbe354863e96db 0xd8e1b1837704d5 0x1e1a1bbc5ad15fd))))) (q (q (q (q (w 0x172c30285ad94ae 0x1ef43dd4aff870a 0x9fc3738b3c8f77 0x88c31f825f0c82) (w 0x2cf638386328f7b 0x1efc42b889109f2 0x23bc44185fc9123 0x13e41dc863c96e3)) (q (w 0x2dd650888d696e7 0x2ab2433c88510cd 0x1d143c34aad81fe 0xe645014b7786fe) (w 0x235c47586010ec2 0x218c3e487c110f6 0x1374396851310be 0x1d721ccc5770e8e))) (q (q (w 0x3cc27d47c98e8e 0x1cc439e4b798af2 0x2df650a860696f7 0x266a535ca6b0c01) (w 0x18025bfc9a3077e 0x1a244ca4b8194d2 0x12943034b839322 0x2e1e26e84fa970b)) (q (w 0x1bb25c4cb610c01 0x18025c5c6f504fe 0x2e2c3594b8d94aa 0x221441f4b8b8dda) (w 0x1f863e387e0907f 0xedc1da836b1481 0x12ac302488583d6 0x2e461df84f8971f)))) (q (q (q (w 0x23725c9c0eb125d 0x1d742808b9594e6 0x18fc32086870772 0x1d8438184fa972f) (w 0x1f043e288dd10ba 0x123e2c80b101a 0x13ea3d8c7b30f62 0x2d123d9c7c110b2)) (q (w 0x137439684fb1496 0xa9414f83ae8f83 0x203624886ec9017 0x1bbc37a84590d65) (w 0x170c2e5895090b3 0x2d062768b4092a3 0x2622458c7ff1161 0x1d725a2c991077e))) (q (q (w 0x12443784b99889e 0x25c4111895e9737 0x14025cfc641173b 0x1f1c3fb4ba181c2) (w 0x2e8e18889708fef 0x9aa5d2c2ef0019 0xdc41af8ba7847a 0x1f1e3e3880e9753)) (q (w 0xf7a407cb5504c5 0x1fec1314b5588be 0x1d745ca84fa8ff7 0x13ec381875c9757) (w 0x18ca5d6c85511ae 0x211421d4baf8e02 0x2ec61ac826a908b 0x18dc5d9c2150619))))))) (q (q (q (q (q (q (w 0xdc41af826a976b 0x13e4381876086e3 0x2ede3df885711b2 0x22045dcc8bb1171) (w 0xefc33c84209103 0x2ef62bc8ad29777 0x20e25dfc02d07bd 0xa041834bc1941a)) (q (w 0x2f1618d89869787 0x2e8c4c34bc792be 0x2f263c6873c9747 0x26525e5c7910e79) (w 0x22ec41e4bcd8f1a 0x2e4a3efc7df107b 0x12ac47f4b9381de 0x2440ce4bcf894a))) (q (q (w 0x1efc42b850097a3 0x2f4e355863e8f7f 0x2f560f081d71265 0x1eae3d687ab0009) (w 0x2d9a3d6c57909f5 0x15e43004bd789ba 0x2f6e0eb860097b3 0x2d9a1ccc5c30731)) (q (w 0x15e45eec5c3171a 0x2f862bc893097bf 0x22c25f1c1231291 0x1e1c14d86c30702) (w 0x172c4a74be58f06 0x2fa6248843697cf 0x325f5c0230019 0xf743204bed89d6)))) (q (q (q (w 0x2fc6016800c97df 0x6625a1cb43104d 0x2540634bf382ce 0x145452a860497eb) (w 0x2fe61ee850c97ef 0x1f023b1c7470ec5 0x133a5fdc0f30af2 0x2ff606480c108b6)) (q (w 0x1bd25ffc07d0191 0xc3c4af4c018f1a 0x30163c889869807 0x13ea603c1e702ad) (w 0x2e22604c6351592 0x1d72605c3530396 0x22c43614c0d8d12 0xcfc237829b1163))) (q (q (w 0x1e0c50182790dae 0x23ac3ae87610bfa 0x239c46588d710f6 0x1cb45eb885f10c6) (w 0x303e2e185770e8e 0x304634883510ebd 0x21da609cb470a25 0x57243bc43b149e)) (q (w 0x47c28c4a4f8106 0x305e160839e982b 0x2ec260cc7030a25 0xb845ff4bb186ca) (w 0x1e0c54d86dc97ff 0x1d9c5ca84f89837 0x142260fc3bf183b 0x239c4474c2189ce))))) (q (q (q (q (w 0x30960f38a4e9847 0x309e2ea83850f0d 0x288c614cb950ec1 0x30ae1a980f30b0a) (w 0x8c2616c2a70171 0x1e743a14c2f84f6 0x2c0e58186dc9863 0x1464619c7070c9d)) (q (w 0xec41658bb0986b 0x3ac4984c37876a 0x30ee2c28a229873 0xc1261ec5d51291) (w 0x9fc3bb871904f6 0x31062548424987f 0x1614614cc2909f5 0x322622c7471887))) (q (q (w 0x1adc3c14c47815a 0x312e2c284fa9893 0x57e0af8161154d 0x1e0c626ca9b0dbd) (w 0x314646588ea989f 0x1cf253cca791405 0x2da42134c538f32 0x3156156839096d3)) (q (w 0x224a62bc79d1551 0x18e43af88939646 0x316e2ef852098b3 0x317627685db0a41) (w 0x13f262fc4ef0a4d 0x1d72630c3bf14ca 0x292c27d4c638e02 0x17545024c65940a)))) (q (q (q (w 0xd6c1b5826a98cf 0x31a61dc864286d7 0x31ae1f586b70ca9 0x19443af8a851135) (w 0xc1244dc6250d12 0x2a1613382ed0462 0x522636c205076d 0x265a3efc4250fbe)) (q (w 0x31c61908c6f9862 0x1b42639c8db1139 0x1b045534c75890a 0x20dc2114c778d7e) (w 0x22de46588b698f3 0x2f1a63dc89f0dba 0x1472638c24718e2 0x31f61f5864f0e0e))) (q (q (w 0x31ee3448c7b0ca1 0x226a63fc04102b5 0x31ea44dc7470d6e 0xc2263dc6250d6e) (w 0x3206085815d0042 0x1b72641c1f3145e 0x1adc3274c85941e 0x322635b86dc990f)) (q (w 0x1882645c7010c9d 0x1d92646c5a1097a 0x1a543b2c4ff172a 0x2b243194c8f8786) (w 0x324e34387769923 0x110a628cc51113d 0x1d1c6274c9588d2 0x325e6188986989f)))))) (q (q (q (q (q (w 0xec41db82d91481 0x228645d88a09933 0x187a639cc7310ad 0x186a64dc4b70bbe) (w 0x2cea64ec5db0b26 0x16145154c9f80f2 0x328e344875e9943 0x31661df868918b1)) (q (w 0x2252652c7010f0d 0x7c0ab48959176 0x41c18648bb82b6 0x55c07d89fe994f) (w 0xed2654c20902b6 0x2ec45208cab853e 0xb5c5204cad86ca 0xac2657c3b1076e))) (q (q (w 0x32b452082cb015a 0x32b665783651762 0x1de4658c719060d 0x13e427e856701c2) (w 0x1c6464986389967 0x32d61868307042a 0x1ce43b08b231191 0x231265bc7471647)) (q (w 0x1ce428a8cb99422 0x32da65dc53b07d6 0x32f639285310b0a 0x141c28680dd17e1) (w 0x291e5238738997f 0x32e639c8cb90a2d 0x46a660c53109ba 0x1e5c3bc859d0b4a)))) (q (q (q (w 0xcca661c0070016 0x291c5014cc582d2 0x841864cc78e4a 0x3845d94cc9803e) (w 0x31c663889149997 0x1ce4574cae909f5 0x1c943408531199b 0x26d2667c58509ba)) (q (w 0x2622668c6850ce6 0x32dc58d854700f2 0x1c9465e8585131a 0xbbc5f5850899a7) (w 0x333c4ca4cd58e3e 0x333e3cb879f1332 0x1614511cb0f1445 0x1a7c3bb4cd78e52))) (q (q (w 0x271435b89c299b3 0x33762ea8cc699b7 0x146431b8c2310bd 0x217e31283eb077e) (w 0x2b0a611c797160d 0x10c32e4ac38542 0xedc13d830c99bf 0xbb45614ce186ca)) (q (w 0x338e1db8307061a 0x3840838ccf1261 0x33961b48998999f 0x1422660c7291981) (w 0x12e40614ce7821e 0x284022869f05ca 0x53451282310886 0x16842c882a104fe))))) (q (q (q (q (w 0xedc1d88ce3060a 0xda461187790eee 0x29e2061c20b0f2e 0x24c4625885d0baa) (w 0x1c8c67180e1020e 0x12e61bf853109ba 0xcd41b38ca11261 0x333c25c485d86fe)) (q (w 0x1c4c105885d060e 0xcd466989308973 0xc1c28d815d0d02 0x26343cf8ccf132a) (w 0x21761058c811636 0x24c44ca86811979 0xcd41b38bb1059a 0x12e442e83b1076a))) (q (q (w 0x25244c680c31332 0x1c341238a2f1636 0x12e610587131902 0x1a143918335196d) (w 0x16ec663485d8a8e 0xdfc66b898d0a46 0x151c342885d0762 0x1adc627485d8b0a)) (q (w 0x1cd429189930b76 0x333c4ca898d0952 0x384391885d0f3e 0x41c4988ca911f6) (w 0x26243428a250086 0x55c07d815b1416 0xb9242ec20b0972 0x9ec11882a10d3e)))) (q (q (q (w 0x1ddc1d88305076e 0x21744cc879706d2 0x1c4c64084b91952 0x12e610582470e1a) (w 0x1ddc34f8ca905c9 0xbb41988a850186 0x42c1508c3f04d6 0xda41d88ce3076e)) (q (w 0x30e123820b1332 0x30e06187971331 0xb963ae88b50dc1 0x2e9242ec6290cc1) (w 0x308e1838a799992 0xd9c0838b1d007e 0x335e64b89969943 0x2a7c6678b1b1319))) (q (q (w 0xbcc0ad815d0216 0x32041184ce98416 0x262c675ccd50612 0xd9c1b2893119a6) (w 0x33b601f814d066a 0x33be01f814d1845 0xf44678c53b1311 0x3742b38509196e)) (q (w 0x2c6c0068cbf131a 0x262c66a8c810612 0xd9c676893119a6 0x53401f8cef066a) (w 0x12e442e40dd8e4a 0x2e0c35a86b71326 0x12a42dd82e5189e 0x10c4c689890a46)))))))) (q (q (q (q (q (q (q (w 0x24c450585850082 0x2a7c5128ccf11f6 0x55c654810701f6 0x1c943a38ce901ba) (w 0x1e7c63789950d02 0xb9610582f3048e 0x319a25cc71d0609 0x217642b88db10c2)) (q (w 0x109a617cc2f0619 0x1c741844c678952 0x333e2738ce6997f 0x30ba669c4630d65) (w 0x1882617c3b71992 0x32fc3204cef88b2 0x33d6010802319e7 0x28267bc4c70de9))) (q (q (w 0x133406386f308ce 0xaac1568cf70112 0x1267cc2cd076a 0x2340af47bb8f76) (w 0x2360e381870312 0x1bca0afc5db0a45 0x61e16683b5055a 0x33ee31487350cb9)) (q (w 0x312a67ec05f084d 0x1ca429884dd10ba 0x2c6c517898d1292 0x24c4070810b153e) (w 0x56c58e815d023e 0x30ba42ec20b05e6 0x30be105815719da 0x2ec41d8837f198d)))) (q (q (q (w 0x157c2db8463030e 0x187c31089950b76 0x20e421384910952 0x151c280885711b6) (w 0x16144c48b4511f6 0x3ec4988a0b13fe 0x13c461780e1020e 0x61e02987570416)) (q (w 0x55c670803f19d5 0x19f40c3898b153e 0x82c17982471322 0x1a0406e418790ba) (w 0x308c5d88cf9132a 0x338401f8ca119ea 0x2174105824702ae 0xdfc1d84187830e))) (q (q (w 0x1c9465b8cc7066a 0x288a2dbc5230b76 0x151c2db898d0e52 0x161402189890d0a) (w 0x28940a689311416 0x38408380fb153e 0x82c179885d030e 0x290466e8948830f)) (q (w 0x61c63745b786fe 0x2782061c0c305ca 0x572172c6810cfa 0x4d40978a2513fe) (w 0x21763ce899690af 0x82c1db818719c9 0xafc65488fa830f 0x33a44cc899501ba))))) (q (q (q (q (w 0x91c0c387970f3e 0x93463782b30416 0x1cb461340c38186 0x61e1c28a2a81bb) (w 0xdea126c5850ec1 0x8b418449ff84d2 0x1adc51b839e9447 0x28de31286509457)) (q (w 0x13742988b0f1895 0x22e43e18738985f 0x22e620284348f87 0x23225e1cbc30611) (w 0xc744c348b7916e 0x31be06188c9932e 0x328600480070279 0x31ba66ec0c3130d))) (q (q (w 0xcd45d94c6f8e86 0x30be3948c2e9767 0x33861a68585030d 0x2622672c31d132d) (w 0x1adc337807f18fa 0x73c4c9815d11f6 0xcd41cf8b390386 0x175439682bd060e)) (q (w 0x33844984c7d870a 0x31f40838a9f19d3 0x232c4108863113e 0x37447288eb11ce) (w 0x26541798c831292 0x1e3c4cc87470f32 0x31bc06188c919ba 0x1c4c3a04863823e)))) (q (q (q (w 0x218c06188c911cb 0x61e0c3894890c7 0xcd43af8a4d073d 0x32041838b830386) (w 0x2d0c1cf4a4d9446 0x7fc498834d0b0a 0x190c5c14b438386 0x236c46c875f0d0e)) (q (w 0xcd40e7839f1046 0x308c010802311f6 0x1c745a1815d10ae 0x2c6c09a8a25149a) (w 0x308e309815c90af 0x215c4c58cd51492 0x25241c28a4d0e3e 0x4d40998b1b144a))) (q (q (w 0x26643a38863131a 0x1e644ca82bd0f1e 0x337463780c31192 0x209e414882690af) (w 0xd34431c8f1073e 0x2524498838501ba 0x1d1c0e181f303fe 0x26242978c44949b)) (q (w 0x24c450584dd069a 0x38408380fb153e 0xbcc526815702b6 0x139c5a1898a949b) (w 0x18344a48525070a 0xe7a5a1c74703e6 0x236c4a48823070a 0x1d8429188d90bc2)))))) (q (q (q (q (q (w 0x1614021834d03b2 0x41c54f8a251262 0x1ccc5a1815702b6 0x32a447d8a4d131a) (w 0x26543a382bd10ae 0x1e3c3cc8cdd1332 0x30c1798c6f1192 0xfac31286528187)) (q (w 0x1a1c3a2877a857b 0x309c5a4851690af 0x236639687470baa 0x243215ec72f0579) (w 0x293619a8367197a 0x14245a1c3d10461 0x13746224c6f8612 0x26e263ec0eb0a66))) (q (q (w 0x29041da4c818a7a 0x30c6384c8383f2 0x1954628878a8187 0x31c639683eb0d6e) (w 0x312a44fc8cb113d 0x141a465c53109ba 0xd741354ca98b3a 0x3cc6254cbd86da)) (q (w 0x994134837c99ab 0x33ae314865699bb 0x1422632c4dd18c9 0x4340ae8ced8046) (w 0xfac2894cf58e22 0x23ac2ea8c1299f3 0x1fa641487e89827 0x33fe4b88317132d)))) (q (q (q (w 0x25c2680c2ab1979 0xc3c64b4d038186 0x30e68180c319fe 0x340e48983211305) (w 0x340c18b8315124d 0x309e3a38c269a07 0x34164cc834d1261 0x341e4f5834d127d)) (q (w 0xf2421d8b651059 0x1a1434089b6905b 0xd9416c83b696cb 0x342e38a86429a13) (w 0x338e1b48ce30761 0x280a686c2ef0279 0xa0c1184d0f8baa 0x11c6164283804a))) (q (q (w 0x30b63998740808f 0x146a688c7990e85 0x1c4c183451b820e 0x34560378b049a27) (w 0xaf25ebc52d17ad 0x1cbc4fb42bd8cce 0x345e3958a1a93ef 0x309a68cc7250f0d)) (q (w 0xdcc61f4c278e5a 0x32de3928cb6987f 0x1f02687c72d1a1d 0x14b41cc47c18a5a) (w 0x32be0fa8cae8733 0x226a63dc66318f5 0x1604647489b8cc6 0x11e62e88478991f))))) (q (q (q (q (w 0x303a58bc729162d 0x15fc6054c0f8a5a 0x32ee3978cba9817 0x28aa62cc67918b1) (w 0x19b46384a2b8e56 0x32b60fa8cac98e3 0x1242fc72f10bd 0x1ebc00247b78f6e)) (q (w 0x163da80048f5f 0xbaa131c7f904c5 0x201417547b5900e 0xbae40482ea8ff3) (w 0x10ea194c8130651 0x210c21d48059082 0x2026423843a900f 0x10ea409c8490875))) (q (q (w 0x2134229443b9096 0x11ee427847a88a7 0x1572420c86b0ab9 0x21bc2ae484390da) (w 0x211e44486268abb 0x189a424c88d0c4d 0x22fc38546279116 0x1c2e460870a9097)) (q (w 0x210223dc8e708f5 0x236c229484191ce 0x210e46d884288a7 0x1f9a425c8db1095) (w 0x20a43e747e79052 0xca641483288f9f 0x2012131c8d304c5 0x23543d7480591a6)))) (q (q (q (w 0x1fe646a87f88f5f 0x1fc2403c8d5100d 0x230c41947f19186 0x1ed646187b49053) (w 0x22b2419c8c3108d 0x22bc0024847915e 0x20264578808800b 0x1eda426c87910a5)) (q (w 0x21e440947b790f2 0x207640f881c9027 0x1fb23e6c81f0f99 0x207c3f247ed903e) (w 0x1fd640f87f48fcb 0x200a3e9c81f0fa5 0x207c4084803903e 0x207e2968bfa9023))) (q (q (w 0x226a427c72b18f5 0x10fc50e48538e56 0x11e6396847890d7 0x32ea436c1d315fd) (w 0x1c062486f8ce2 0x217e333885e818b 0x21e63b386870c85 0x143427583d30019)) (q (w 0x26ca444c59d0a0e 0x10da445c6850cfa 0x226e263888d87a2 0xc245e180210461) (w 0x131c1ea8436915b 0xbb4351837a915f 0x32fc18683090c7e 0xa243bc48bf8446))))))) (q (q (q (q (q (q (w 0x117c38b88c18d5e 0x167451085070a1a 0x96c13d82329187 0xc22469c23f1a2a) (w 0x3246ac22305de 0x239e07e88db821a 0x25c250ec4c70869 0xfb43d84aff8626)) (q (w 0x2fee28b851509ca 0xef4047849f08a5 0x25fa229c6950b0e 0xc2224fc9810d6e) (w 0x19dc4ca4c7b8442 0x19ec4a64cbb9322 0x19fc4d94d1b92aa 0x19ec4c44d1d8cee))) (q (q (w 0x19ec4d64d1f9322 0x14c45024d219382 0x19dc4f34d238e52 0x23043ba4d258cca) (w 0x349e25b86169183 0x12a439c88b70dc1 0x15144e34d298cfe 0x34b61dc850a9a57)) (q (w 0x3022a7c54f1709 0xc125c2c2a10556 0x2a141768d2f8052 0x30fc150826b150b) (w 0x34c667183b70762 0x6721e3c82b078d 0x18d2699c30d0506 0x318e5068a1318c6)))) (q (q (q (w 0x34d627084df16a5 0x2b4a69bc4a5084d 0x18da569c57901d6 0x1c1c5da4d39842a) (w 0x2ed628084f901c2 0x2ed269dc2850d5d 0x34ea5daca67141a 0x1ddc3bc830508c6)) (q (w 0x14aa231c70d0e26 0x9fc55f4d3d8b76 0x34c255fc77d0ef2 0xa141184d3186d2) (w 0x1c6418283070052 0xc1a69fc77d0ef2 0x9aa542c2ed150a 0xeb26a0c2d70596))) (q (q (w 0x16fc5794d4386fe 0x125c250843a9a8b 0x352638b85269a8f 0x2daa6a5c02b0235) (w 0x2dae3a885e509da 0x3536277813701bd 0x353e07f816705de 0x1a726a8cd4111f5)) (q (w 0x180234ec813114e 0x16fc6a28d5394ae 0x15a427c4d458ad2 0x355e2df86009aab) (w 0x282427d4d598ad2 0x21f443d8a67144e 0x18b445e4d5b8c02 0x357e3a987789abb))))) (q (q (q (q (w 0xf826abc56d1aad 0xffc2174d61805a 0x359608a85069ac7 0x141a6b3c5a714f9) (w 0x17942214d69822e 0x215c3c14d6b8bce 0x1d406548578db6 0x1a1c36d40758122)) (q (w 0x35be3a7838a9adb 0x302643c625190d 0x1e1a6b8c0a7012a 0x4e45404d73870e) (w 0x35d634486329503 0xd5a6bbc7471945 0x179c2914357902a 0x35e63a58760902b))) (q (q (w 0x1e126bdc6890f91 0x1e2a6bec293052a 0x1bca6bfc293052a 0x229434d4d818d6a) (w 0x2014428469b900a 0x1482452c4ad10a3 0x1fea6c1c7350802 0x2d6a3dac3270f6a)) (q (w 0xcec6bc4d858552 0x361e01c86529af3 0x362614a8291146d 0x13ec28083c31a69) (w 0x363623b864e9b17 0xd9c4a24d8f88e2 0xdc6c34d9186d2 0x364e31286329b0f)))) (q (q (q (w 0x36564c387951329 0x38c2c64d979332 0x20243d8887301ca 0x1a9c52040e3908a) (w 0xc2c38c87789b33 0x34626cec3691b37 0x18ca6cfc3810e9e 0x100432b4da188a2)) (q (w 0x181423787829b47 0x139c6b24da58b8e 0x36a65d7875e9b4f 0x18026d5c6a70461) (w 0x139c5374dad8b96 0x36c63938a369b5f 0x22426d9c2150c71 0x23ea223c4470896))) (q (q (w 0x1b0a6dac99505c6 0x1d3c3c24db79156 0x142422e85b49b73 0x204c45386989b77) (w 0x36fe24884349b7b 0x109a6e0c34b101d 0x370e3028b4d969a 0xbbc0818bc318dd)) (q (w 0x2d3c3034c6f9466 0x371626f84f8969f 0x1e263c586f90f11 0x2923c5c6871b01) (w 0xdfc1d74dc78f9a 0x10d26e5c3351b93 0x12fc2214dcd8802 0x11741f04dcf8966)))))) (q (q (q (q (q (w 0x40c6e8c5070a12 0x1d4c3bb4dd38012 0x354e6a98a029bab 0x9ac5ad86a70eed) (w 0x1484026813a9baf 0x1d1c5c44dd98a4a 0x14226eec5cb1bb7 0x204a585c5071616)) (q (w 0x21126efc5c70b7e 0x356a6f0c5c70b7e 0x35526f1c57901d6 0xab45d84d5589be) (w 0x7d46578cad186e 0x37962bb8600995b 0x379e2ba84a30c0d 0x37a616c82cd04d5))) (q (q (w 0x17f26f5c5771331 0xcd45db4b4d969a 0x1a244484ded976a 0xd9c1864def8aee) (w 0x37ce1fd84429be3 0x37d637088810c05 0x1d726fbc4e71465 0xee45f44df98e92)) (q (w 0x37ee1f1843297d3 0x132c21a4dfd9582 0x2b0426a4dff80d2 0x8c2164e01886a) (w 0xf8c2164e03886a 0x381e08185089c0b 0x1804704ca6909f5 0x34be69783069c17)))) (q (q (q (w 0x159c2bc8abd1261 0x383e277800c9c1b 0x295e3008a570f05 0x384608a8371060d) (w 0x1812709c4810da1 0x3856249842108e2 0x181270bc45f07c1 0xec1fa4d8f9b1e)) (q (w 0x225c56a84f89c33 0x1a541e18a069c37 0x193a70eca1314ce 0x363e6c7846f08d6) (w 0x32c05380910019 0xfbc11c4e1f8192 0x17262e486049c43 0x388e1e280ed0a01))) (q (q (w 0x2c8e37e87031645 0x16ca712c3470ebd 0x233a2d9c5b9087e 0x389e30085b99106) (w 0x285a714c10f060d 0x1d0a715c1d70afe 0x740504e2d8f36 0x2b42717c0c70192)) (q (w 0x2f62568c713020e 0x41c1834bd98a86 0x38ce258861e9c63 0xaac05a4e358bc6) (w 0x306a05ac1bb0372 0x306e39586b70e8e 0x1cfa71bc5910885 0x121c20a4e398f1e))))) (q (q (q (q (w 0x38f624184149c77 0x2c0e34487471605 0x333629884dd1999 0x3ec71fc06d0019) (w 0x572720c15702b6 0x3904721c0790216 0x39163cb8ce29c83 0x1dd2571c60915c5)) (q (w 0x392634f8e478f26 0x1432725c6710e71 0x1a7c3ba4e4d8b3a 0x1ce44708b309c9f) (w 0x2cc653388c715aa 0x39462a38585196d 0x1d9638087070ec9 0x108a729c5470e71))) (q (q (w 0x10c2084e55877e 0x395e29285270bbe 0x110a348c691154d 0x10466f4e598986) (w 0x2844396851699bf 0x28543014e5b90f6 0x396e72d8604942b 0x39763008a550a2d)) (q (w 0x1ce272fc6870c65 0x16e43024e618e4a 0x19dc4b64e638e72 0x1d1c6054e6592d2) (w 0x2d7c4744c0b8b96 0xd4c501874716bf 0x16e439c4e678afe 0xd4c3818b889cd3)))) (q (q (q (w 0x180443e8a6719aa 0x19fc39c4e6b8aee 0x19fc2528e629cdb 0x39be038815c9cc7) (w 0x39c629284830821 0x7bc739c13102b5 0xfa43274e7580ca 0x1adc3c44e778d72)) (q (w 0x39ee1c285cb1cf3 0x39067208e431635 0x1ce273ece6917b1 0x284c573875d0df2) (w 0x25aa73fc87d10fe 0x1d9a740c9630ce2 0xfc0ae4e839126 0xf4c5a14e8582ae))) (q (q (w 0x1eac41583c89687 0x2df65be87669d0f 0x3a261848bc30461 0x2a9a745c6ab0ef5) (w 0x1e1c23986bd0e9e 0x284451385130f12 0x1a8c114863e9d1b 0x3a4633f896c9d1f)) (q (w 0x3a4e0e985c50c09 0x3a564fb8a4b1721 0x145a74bc6290c7d 0x18a431e4e999422) (w 0x3a763968a029d37 0x149a6f2c5451bc9 0x1cbc5024e9f89ce 0x2d0e5a1850c9d43))))))))) (q (q (q (q (q (q (q (q (w 0x21b443d87031d31 0x2f1a436c72d0c0a 0x35044424bc78726 0x16b4300435b86b6) (w 0x3a8e3c88aa89d33 0x1a6a752c6bb0f05 0x4943dd427784ee 0x10ec5fd8ea78242)) (q (w 0x11e423d4ea9908a 0x289c50886bb07ce 0x11ee530864e88f3 0x35d2530c72b1891) (w 0x2a6c36d4c498c4a 0x35d635b8a611537 0x3192755c4e70a09 0xd6c6574ead8e5a))) (q (q (w 0x32be1df8aca86b7 0x319a757c3d10a09 0x2d0c1844eb180ba 0x28445788c349687) (w 0x3ace24886de986b 0x16743be4eb58c32 0x3ae626386f69d6f 0x146275dcc9109f9)) (q (w 0x284441e84230286 0x137427e885510b6 0x310602e8c408287 0x3af62a083bf0a01) (w 0x3afe31286630c69 0x156e2ab855b09f5 0xedc1d8832f1585 0x1c8631487209d83)))) (q (q (q (w 0x3b0e282802b0a0d 0x181a762c0771675 0xbbc5f84ec783ae 0x142c764c30d060e) (w 0x15e40ee86009d97 0x2ada766c52d0b86 0x7445c74ecf8f22 0x3b4e26386169da3)) (q (w 0x3b5608983d30a19 0x186276bc2230619 0x1d1c45e4ed98922 0x3b7639a85269db7) (w 0x1df276fc285045d 0xb7c5904ee186de 0x3b960f881569dc7 0x29ba773c08302b1))) (q (q (w 0xdbc3bc4a6f8e6a 0x3b06760830c9dd3 0x1dea775c3d10a11 0x380c7024eed8b56) (w 0x3ae426386a51c0b 0x3bc61e886449ddf 0x4140ce801d02a9 0x2c1e3c78b06803b)) (q (w 0x3bce29284830a4d 0x17b277ac7330a49 0x3bde29285270906 0x3be60f7807d02a5) (w 0x3bee283845d0a11 0x14926ddcdbb0a0d 0x1aba77ec521009a 0x70c0d44eff88be))))) (q (q (q (q (w 0x3c0e20485229e03 0x139c77e4f058272 0x4e42954f078e66 0x314e3998c529e13) (w 0x1b6a785c69f0c7d 0xf82507c633141e 0x972786c69f0d4a 0x1dc41834f0f80d6)) (q (w 0x43c673850d0e3e 0x3c4e2738d669e23 0x2a2a78ac1df171d 0x3c5e2738a8b8212) (w 0x10da78cca410759 0x3c761f18f1b8966 0x3c7e2b381c30c01 0x1802790c4910bf9))) (q (q (w 0x10142194f23839a 0x1c3438b8efc9e4b 0x33be677877c9e4f 0x3ca63cb820b0c35) (w 0x10ba795c5e11501 0x662796c4bd079e 0x1bda797c20506ce 0x13bc06f4f3185be)) (q (w 0x3cce09780fb05de 0x2bae2948aeb0885 0xed279ac4eb0a0d 0x375279bc259054a) (w 0x4d47814dd58d3e 0x22ba79cc5df1e07 0x3cb457548af80f2 0x3cb603681350806)))) (q (q (q (w 0x190279dc4eb1dd5 0x176c57b4f3d8c52 0x3d063cb8ab69e7f 0x1dd27a1c2dd076d) (w 0x115422c85050e2e 0x1cd4200865e9e8b 0x3d26105861e9e8f 0x321a7a5c1f30be1)) (q (w 0x12a436f4c878cc6 0xa243584f4d8582 0x3d462768efc9e9f 0x1e22537c4ef14dd) (w 0x20c4564f5394b2 0x3d562e189f6915b 0x10ba7abc6c90ddd 0x148c0368f5988fe))) (q (q (w 0x10442904f5b826a 0x3bec2da84410abe 0x7f408381989ebb 0x3d8611f825a9ebf) (w 0x2ae2587cb0f09f1 0x19ec39c4f63821e 0x3d9e1e88eaa9ecb 0x18f27b4c4ed0a49)) (q (w 0x3ec46a4f6b8e36 0x190476f863c9edb 0x131c21b4edf8e36 0x3cee07e8f3a9edf) (w 0x212a7b8c1ff02ad 0x157c2f642fb85f6 0x3dce3928e529097 0x14127bac083086d)))))) (q (q (q (q (q (w 0x43c1844f778b3a 0x8c01581589ef3 0x3df621f85ec9ef7 0x56a7bfc5670ef5) (w 0x22b40ac4f818106 0x380c22f83e2915b 0x10347074f83885a 0x383e39a85230a4a)) (q (w 0xc127c2c2a30da1 0x2f5a7c3c22305da 0xb145464f8987e2 0x1b1c16486ee951b) (w 0x9727c5c77d06c6 0x10527c6c23d0592 0x10b421b84850086 0xac28183e29f1f))) (q (q (w 0x2de40e58b809f23 0x92c2114b818af2 0x10ea125c2bd07d6 0x36ba7c9c4510aae) (w 0x1d1c50b4daf8e6a 0xb41174f958aee 0x194c14c82389f2f 0x1d1c52b4f998c9e)) (q (w 0x19b473b4f9b8aee 0x3e7618889149cef 0x3e7e1b787950ef9 0x3e8607480f50f75) (w 0x3cfa5dbc577176d 0x5ea79fc59109da 0x12f4221417b865e 0x19fc4f34fa38962)))) (q (q (q (w 0xcac1354fa58ce2 0x3ea629b86009f4f 0x3eae014801f04ad 0x2c920bdc17b0371) (w 0x1d82592c74706a6 0x744302435186a2 0x166c53e4fad894e 0x3ebe23583f694fb)) (q (w 0x217a7d8ca2701b9 0xd345c4485f89ba 0x12945a74fb38afe 0x31ee08b8c7a9f6b) (w 0x145a455c8291155 0x16747b14a7594ea 0x3ee638f83089f6f 0x3eee2d086af0eed))) (q (q (w 0x3baa7dec1f10761 0x18a46d14fbf89ce 0x3f0622784209b47 0x2e5a7e1c10b0619) (w 0x82c1da4fc581c2 0x1d1c2e18a609f8f 0x1d043898f789f93 0x1d1c2e187829f97)) (q (w 0x2e1e2bb8b869f9b 0x19ec6f688c71ca5 0x47c2954fcf877e 0x31be2758c6e9fa3) (w 0x3e1a7e9c1f11e31 0x12142074fd586b2 0x1ac0a94fd78cb2 0x8fc202865c9fb3))))) (q (q (q (q (w 0x3f7622c863c9fb7 0x3f7e233828b0d5d 0x5527f0c5c30bf9 0x11fc3104fe38106) (w 0x3f9e10383b69fcb 0x29ba7f4c07702b9 0x130c37b4a6f825e 0x16846774feb8d4a)) (q (w 0x2b1e1b78ac699df 0x29825cdc6b51735 0x11747c84c5198a2 0x3bd62738ef49f23) (w 0x36c2563c795158d 0x115c7a24db18cca 0x3d7e1b38f5e9e8b 0x3872435c59510d5))) (q (q (w 0x14bc42f4e1d8b02 0x234e00388d290bf 0x3cda666c7291999 0x1cbc61a4f37858a) (w 0x2b4e0eb8ad2986b 0x387a731c54d1cc5 0x174423c4e1f83d2 0x29d63968a7488f3)) (q (w 0x21b26f1c1d71bc5 0x2f0c5a1486d8b86 0x3bbe3c98eee9687 0x50a7e7c5471f9d) (w 0x10f426b41438a7a 0x11042f744d789b2 0x1c3c32f44d98bd6 0x1cac643453d8cb6)))) (q (q (q (w 0x17be2758dd28bd7 0x234a32dc72d1f99 0x1124223465f80de 0x234e2a28ad2888f) (w 0x378a23cc49508f1 0xac6fe4ad38a8a 0x19f44ef4c878866 0x19944834dd38ce6)) (q (w 0x1bc0064907920a 0x317e06a8c5e9bc7 0x3f362b485750875 0x4541ba8cb11579) (w 0x33447404fed8b56 0x3f7e7ef819c9d03 0x2af25b4cb6909f1 0x18da7f7c7510b32))) (q (q (w 0x2bc441e88950496 0x13745c8885510b6 0x1df27f8c6250a5e 0x11745df4ff388be) (w 0x393c31e863f177f 0x1a7c3c6870d0e1e 0x3fde035800c9feb 0x18947fcc3eb0c9d)) (q (w 0x108426d8d2c9ff7 0x20fc4628a110a26 0xdcc3be4ffd919e 0x2ba472943738d4e) (w 0x2ba638386fb0a8e 0x149c2928483159d 0x1ce42dc86068a4b 0x2c003811c8b73))))))) (q (q (q (q (q (q (w 0x4841f88b52959f 0x1462750cea10a26 0x18ca7ffc72f07d6 0xef638383bd0d16) (w 0x3a1c21d856f09f1 0x2e6427c50018f76 0x400e5098a670b02 0x13e43b080191b81)) (q (w 0x37065098a6709f6 0x1eae3d587d101ed 0x55a3e8c10b1cdd 0x572737c12f01f6) (w 0x8f47ae50058416 0xe9465082571762 0x574761815903e2 0xda43898077000e))) (q (q (w 0x43c110830d06ce 0x3d7663d871f1466 0xed2803c4a70b71 0x72c7315009951a) (w 0x278433d89b6a017 0x15fc498500d9a3a 0x4046394898ca01f 0x1802809cf0f0019)) (q (w 0x40444cb50159cd2 0x2cce5999012a02f 0x3280cc23b04ad 0x28bc0a9501b825a) (w 0x3a0e7418ebea03b 0x572809cf5d2025 0x17ba1d2c3a504aa 0x88c12e90130106)))) (q (q (q (w 0x38021d2c10f074a 0x36ec42c8441082a 0x17bc09782a9047a 0x3806006826b09d6) (w 0x1ac546901904d5 0xd941ac82ef001a 0x3d74087830d0612 0xd641d48e00a027)) (q (w 0x8741118f5d06d2 0x5741038b1d04a2 0x404c12981590096 0x333c6864e01821e) (w 0x12c70083071d92 0x94c0ae815903e2 0x36a129d013021e 0x56409a8e8503e2))) (q (q (w 0xc1c177800d00d6 0x32e206dc10f1eba 0xe9406d4cb98a6e 0x24aa06dd01304a6) (w 0x23d2129c8f703b6 0x94e12981cb03a2 0xe9625584a7136d 0x2812700cfe50c35)) (q (w 0x15dc29685fd14aa 0xa4414c86de94ab 0x1c0c37e8ea49ebb 0x1b7c139869c9d4b) (w 0x29645304fe58db6 0x40661a58760a027 0x66415582871f4d 0x2a4e0dd8a93032e))))) (q (q (q (q (w 0x3e9e08188d50bdd 0x407e025804f0a45 0x408601f80430a45 0x2a9a626cc4d0f11) (w 0x18dc31a844f0d1a 0x1cd42008c5ca047 0x1d342e6878298bb 0x48c2ea8a74a04b)) (q (w 0x20d641a83f6a04f 0x40a60618f8112bd 0x40ae2e685d1154d 0x1aae46086ab0ee9) (w 0x40b630284490c01 0x2bd2817c7331791 0x1cc44c946ff8dfe 0x40c673d8af58e82))) (q (q (w 0x40ce3a18bcd1331 0x172c50189972062 0x1e344e25031870a 0xc4c81850359392) (w 0x26443328992a063 0x40e64048872a06f 0x8e281dc78d0e85 0x361c3db903d8fe6)) (q (w 0x1cac57a503f819e 0x40c439289972062 0x4106041825ea063 0x14d4821cc2d1319) (w 0xacc82090459312 0x23ec03e825ea08f 0x41044c490471f5a 0x24c2823c2b30b96)))) (q (q (q (w 0x1c8c73385070212 0x41263a090330e22 0xaa438683630ef1 0x24c46008bc90f1a) (w 0x262c2bb85791332 0x265403e825d2092 0x172c7d684a511f6 0x2632600c4910ace)) (q (w 0x1d044c5873317ae 0x914132823307a2 0xb41f28b39009e 0x20c21b843504ba) (w 0x18142488c011312 0x30062e582f30c02 0x262c399852d1319 0x99411983d10e82))) (q (q (w 0xb459c804f048a 0x412e0418437086a 0x28da826c52d2085 0x14141e889910cc6) (w 0x2bd438887230d6e 0x41344c587412092 0x412c24886030ace 0xbcc041825d046a)) (q (w 0x3e748238c01208a 0x23ac44f8b470b96 0xe7c15988ef1106 0x40c447888271806) (w 0xc4c4cb81d3070a 0xa1413d86f091e3 0x1fec3f8823884f7 0x300e25286de9803)))))) (q (q (q (q (q (w 0x40c62e1852d1ab5 0x41162de85691c15 0x32ba823c06b02b5 0xf9c2104caf8c4a) (w 0x29e418250498926 0x31b61b58c6c94f3 0xeca825c53716cd 0x1a7c37b504d8402)) (q (w 0x11747f9504f898e 0x1df43a885b09fe7 0x1a5455350518eee 0x97401082588d2b) (w 0x415629d8512a0a7 0x271a681cd0312bd 0x18822a4c5530a92 0xa240ce50578416))) (q (q (w 0x2e9c29e50598516 0x407c8108a5ea0b7 0x8ac322505d826a 0x1e0c23686da8457) (w 0x2ee44628a270d76 0x1b0432a505f919a 0x3e8441983ed046e 0x8de553843b108a)) (q (w 0x1c942e883e720a9 0xfb47d088488d83 0x1ebc543483387d6 0x2a1e206865c9093) (w 0x211282ac0cf0f55 0x27a830c5c10b7a 0xeec5a9428b8516 0xf4c086850ca0c7)))) (q (q (q (w 0x17540918516a0cb 0x10c20750678e5a 0x3b2438f8ce6a0d3 0x41ae0878e85060e) (w 0x41b632c804f0cad 0x41be422882907ed 0x572784c40d1e11 0x16e2838c15b01aa)) (q (w 0x1d1c50d50738956 0x2c0e35b8b029437 0x55a83ac5790b71 0x401283bc0fd025e) (w 0xfac2105079821a 0x41f60878a4ea0f7 0xf7a41ac7bb1069 0x4140a9507f8056))) (q (q (w 0x420e061895ea103 0x56263fc04b18fd 0x32842c12f01fa 0x3dda843c02b01ae) (w 0x139c761508989ce 0x13420a508b8b3a 0x9d413c8634a11b 0x423e099815284eb)) (q (w 0x2c0a848c2ef0609 0x1fc21a4b038cc6 0x1d242b7875ca127 0x2eec36b8ffaa12b) (w 0x42663898304a12f 0x104284dc04f0489 0x14b4300509d809e 0x19d47f8509f8aee))))) (q (q (q (q (w 0x2dce5338b729fe3 0x21ec3808af11ff1 0x129433686052026 0x42862e186b70e56) (w 0x17aa851c56b18ed 0x1cac50d50a587d6 0x27dc3838ff8a14f 0x196c4758b47113e)) (q (w 0x3f82854c72b0b86 0x345a855c4a50a6a 0x23b465186dd072e 0x2bc44508a131166) (w 0x1d1c35b8689113a 0x18cc5e08420872f 0x428629a90a0a15b 0x2a9a857c10902ad))) (q (q (w 0x2e42858c68d0d16 0x42ce3ae8b95972a 0x2d2e3958b4b14c1 0x383a85ac3970bd5) (w 0x42de0f981331176 0x3fe285cc49d0dc1 0x2d2c4758707113e 0xfac35b872b14c2)) (q (w 0x42f6032815aa177 0x3f3a85fc0490821 0x1afc3c150c18aee 0x15bc6e250c38b8e) (w 0x12be42884ae9b8b 0x144a428c3811b71 0x1b7a752c46b1d4a 0x431e23690c58d76)))) (q (q (q (w 0x1d7a864c061084d 0x2982865c74b067e 0x9cc36d50cd8e8e 0x15fc5ed42738dbe) (w 0x433e2ba860697b7 0x1b6a868c4490dc1 0x284c347875d0892 0x434e4668bb9118e)) (q (w 0x43561c183810ff9 0x400a86bcc8b1a2d 0x1694770500389ba 0x44c5fc50d98f2e) (w 0x436e083815697f3 0x298486ec7010ca1 0x42452750df8d6e 0x438e03b9080a1c3))) (q (q (w 0x439614b829b0ca1 0x439e1dc8491085d 0x42ba874c2790dc1 0xefc5da50af83fa) (w 0x29961df8a64a1d7 0x1ec2876c0430a55 0x15c440350ef81ea 0x43ce01c9054a1e3)) (q (w 0xf0e1e18da109f1 0x363675083f11b19 0x1744289847314e1 0x1ec46c688449b43) (w 0x36365788a1109ba 0x162e40488730b15 0x3ea423585691089 0x1ca452e8513205a)))))))) (q (q (q (q (q (q (q (w 0x1d7a439c53109ba 0x1d3445e50f58d2e 0x43e619382eaa1ef 0x1e0a87dc32112bd) (w 0x43fe3bd90fd8e8a 0x254a880c74b0ebd 0x6da881c1eb040a 0xa6c1c5510582d2)) (q (w 0x32dc5388cc7064a 0x44263db82eaa20f 0x17443a390030875 0xd2c87a510b8b9a) (w 0x9261248a36a1eb 0x34ce08383671a65 0x44361e083e716a5 0x443e1b48797076d))) (q (q (w 0x23d2699c1fd1a65 0x55a888c1fd040e 0x24c4083911383fa 0x43ec660811f122a) (w 0x27cc4c789870af2 0x2ddc1d851158186 0x445467f51178ef2 0x36ca88acccd0e6e)) (q (w 0x366e3be8d9b0d0e 0x3c42b8858316a5 0x7cc10488f68b07 0x11ac23986da96a7) (w 0x4466061898e9b67 0x391288dc3bb0875 0x447648a898f0416 0x35ca88fc20b221d)))) (q (q (q (w 0x1d3421d4d738e9e 0x44863c4878708e6 0x1e243a684730b15 0x1b1c33051239a32) (w 0x443441990f6a24b 0x3a426e83bf0776 0x43de263842c9067 0x2f6407881cb1091)) (q (w 0x11cc4095127819e 0x1c1437f878321f2 0x11ac0d18604a1f3 0xc943c35129a242) (w 0x44a47e6512b8e9e 0x1f747e651298aea 0x35cc3c1812b08e6 0x2f2896c0390e9e))) (q (q (w 0x1fac1c581e51afe 0x18143dc87d71036 0x448423584750256 0x15d401c8fcd2252) (w 0x55c48a40bda25a 0x35fc14c824e83cb 0x29478081e48533 0xfdc326824e814b)) (q (w 0x1ff40528fad056e 0x792052c7890532 0x2ea0f2c9152222 0x68c0d387fd056e) (w 0x201c41880a50712 0x29601c811f1026 0x2940e8846b0c09 0x1f740b2812b03ca))))) (q (q (q (q (w 0x44b405e87cd0fca 0x13e46aa8575130e 0x4400c8015002e 0x449c07080cf0f56) (w 0xe44f98317222a 0x284451388830a26 0x1fdc3f487cf14ce 0x231c46288cf023e)) (q (w 0x446439c8cc111a2 0x43ec29884dd0e52 0xfac4098626802b 0x189c45e40a587ce) (w 0x24c41b789868177 0x16042b78844817b 0x26c42d28934834f 0x93e34f864483cb))) (q (q (w 0x26844d390f71335 0xade88d84f88533 0x13e4289801921e5 0x231c4628a671422) (w 0x137439487391982 0xfb488644758a62 0x7cc495464d8776 0x1e4c3ca89a08f9b)) (q (w 0x162c22890d08f9f 0x14623f5d0c70aae 0x1f6423885d30256 0x13747d080050876) (w 0x52002c0e901ea 0x1adc05d40158b86 0x1c5431e40bb8efe 0x263c3c989948ba7)))) (q (q (q (w 0x160e07385828eff 0x1fde00c864d1069 0x35fe2248011084d 0x212200ac2470029) (w 0x29476d4f01819e 0x1464068847120de 0x3b6e5088f010f56 0x243a00ac0152231)) (q (w 0x431e528891f03f2 0x43460fe820b1275 0xeb2879c5771999 0x400c55350f78566) (w 0x284c6bc85312032 0x318c5d98766a21b 0x318e3ac8d5c9767 0x13f21abc26306ad))) (q (q (w 0x98411c4d5d8b06 0xfcc3db91090fe6 0x22f43128a450ca2 0x1bd2130c62515e2) (w 0x2eca884c4c70d6a 0x8145484bb39426 0x8d451b511186ce 0x1ce45d988c6a22b)) (q (w 0x34246414bb38d12 0x3ffa88dc79f05be 0x20c7b74a4b9496 0x5641f28c14a24f) (w 0x33ca60ac083143a 0x7e44954cf38446 0x1912881d1031276 0x21e2894c21f0d46)))))) (q (q (q (q (q (w 0x88c1868cbf066a 0xf7c03b825e90f3 0x44be54683aca25b 0x7c454151319482) (w 0x3f4c10f825e9507 0x3f543a98fbaa267 0xb1461f8a8d157e 0x3eee1b4910f1522)) (q (w 0x6fa887c6250c69 0x5ee09880b302f6 0x44d64b880ef1229 0x44de48780ef128d) (w 0x1d9a6c3cd871f31 0x21e44c84767868e 0x30544ca48799332 0x21e43158bb3168a))) (q (q (w 0x38400a895f131e 0x23145088a13199a 0x231c53384f90772 0x14c426e87290e72) (w 0x305603e88fe90f3 0x25ea89cc1ff149d 0x287289dc91f01de 0x189431b513d8106)) (q (w 0x24340798912a27f 0x25c3574b939726 0x45060ce877b012a 0x59c135809b0019) (w 0x26e0ce819902d2 0x1f3657287cd1275 0x2b960f381ef11e9 0x2b9449581fb11ed)))) (q (q (q (w 0x451618f8914a287 0x18e28a3c2e104b9 0x88c79e51498d12 0xd8c16380c0a297) (w 0x2440cb819d0366 0xb2416a826a8367 0x26e1b1809a858f 0xd8e54181e71295)) (q (w 0x25228a6c2c10fd5 0x5a4897514f83f2 0x1c641119140a25f 0x45061ba8307061a) (w 0x11d2780c0f51e01 0x137427d8fa903ba 0x70c0ab44758a62 0x384441860122a3))) (q (q (w 0x1ca439c8ccd119e 0x12ac47e51538a62 0x45560e181fb0c0a 0x454e660811f22a5) (w 0x231c533831308e9 0x14c439c88cf1106 0x12ac47d44758e52 0x1ec40e98872a2af)) (q (w 0xe406780f51e02 0x137439485310a26 0x30e661c891490e7 0x2a4a8acc2150c69) (w 0x444006515b82ce 0x457e486915d81fe 0x328b0c7491085 0x1f403b89051eda))))) (q (q (q (q (w 0x59c006516380d6 0x54c549807700d6 0xee46798b44a2cb 0xf9c3268d5c99e7) (w 0xf9e2b8853109ba 0x257a465c0eb1195 0x11ac21d4d5d802a 0x18146ac902d1d4e)) (q (w 0x3a9e2e1814101da 0x220c2e18cc1122a 0x23145088b67119e 0x14c426e87290e72) (w 0xbb45d3865ca2cf 0x3a8418389930e3a 0x344c4c8821d078a 0x13746c88ed7061a))) (q (q (w 0x24544c385310e52 0x340378432a2d3 0xee44988a0101fe 0x45b63438634a2d7) (w 0x26244c38d9122d5 0x2d9c01c83e522d2 0x170c66088c51422 0x15a427e844d21e6)) (q (w 0x13748b384fb0af2 0x14c439c88c714ce 0x2452879cd5d0e52 0x43cc36083c11d52) (w 0x11344628a110b86 0x459c27d856909fa 0x1ce44638a6709ba 0x3aa64b887290a62)))) (q (q (q (w 0x87404e87191529 0xc340ce83072282 0x159c7974a959402 0x26544c88167181a) (w 0x280488d8ed7001a 0x30e44c7894906ce 0x21143d8803101c2 0x39480185d10b9a)) (q (w 0x2454465910301da 0x299c6ae87471426 0x1ca42988739118e 0x232e4c385d51d52) (w 0x85460684f72291 0x38476b830d1242 0x431c88d8925149a 0x28343a3891f121e))) (q (q (w 0x14c439c88c71426 0x16dc8974a4d8e52 0x66410e90f39292 0x35744988367061a) (w 0x299c26e84fb0ace 0x14c43948739118e 0x44be61785d52206 0x6f60de80450375)) (q (w 0x16de4a490f30b6e 0x102c68a906904ad 0x264c35a823f0cc2 0xeb41bf8a1b0f0a) (w 0x87416884b92132 0x3488d89950b6e 0x1ca4287898f1292 0xd9c3a385d50b76))))))) (q (q (q (q (q (q (w 0x289c6ae80ff0222 0x14c43948739118a 0x44bc49885d52206 0x4464658c2f1d52) (w 0x8740b4c1692261 0x16de1b38f2f061a 0x6f60b48a410379 0x662088c111130d)) (q (w 0x4444b848cb82d2 0x286e06a800c8223 0x2d7631f833516b9 0xeb423282dd0139) (w 0x5a452088cb032a 0x232e8a7898e88cb 0x2662797c7971f75 0x3eee4c78e459c8a))) (q (q (w 0x3e3e16f8f8f19ed 0x263c879cf2f1331 0x444898c8cb225f 0x261c6ae8ea90baa) (w 0x69c883411192e2 0x293407687b11032 0x11cc6608039019e 0x144c3a38a270f06)) (q (w 0x14c439c88c51422 0x245240cc4dd0e52 0x206666088190246 0x29364c791031c89) (w 0x2934722c1231981 0x2064070891501d6 0x20666ae81111d52 0x318c45e864b0c4d)))) (q (q (q (w 0x1e0c8959101064e 0x41ba193c747144e 0x43e432688bd0c96 0xa6c01c838b024e) (w 0x1e0c23988131036 0x14c45088513144e 0x204c19384dd0e52 0x13f4289878308e6)) (q (w 0x299c5098a11144e 0x231c46285810ade 0x331c39c8ccd1982 0x14c439484dd0e8e) (w 0x35747549130949b 0x20660888819149a 0x318e1b48cb1156d 0x3022658ce451229))) (q (q (w 0x2062604c5670d0e 0x25c44c381111962 0x16142db89308223 0x21e44c789490ace) (w 0x44422dbc75714a2 0x17542db48198f3e 0x1eec15b45b78b86 0x16dc7dd42b78b06)) (q (w 0x170c2ea8a5101c2 0x29605288bc90f3 0x30bc2db81071261 0x2a3412f45b790f2) (w 0x44ba43cc2231faa 0x4446ae8a510b6e 0x54a2dbc5d50b86 0x456a528c06b0262))))) (q (q (q (q (w 0x39c15b4cb1825a 0x16dc4c340e781e2 0xb4452042b792e2 0x39167de83b70b6f) (w 0xdb41ae8a8d1905 0x454a754c7971c8a 0x82c4c781fd17c2 0x24c27ddc2b70222)) (q (w 0x33042bc811f21b6 0x47c0ab4fbda2a6 0x44415b8fbb1982 0x43cc7de898ea1b7) (w 0x8ec03582569f7b 0x3845268fbca1e7 0x4446ae8fbb21b6 0x4464b88987056e))) (q (q (w 0x44215bc3c120c5 0x3441754a4da28a 0x35e43e4862d117a 0x1d1c00c84f7105a) (w 0x32fc5ae40d19026 0x1af43c242eb861a 0xefc86a8699105b 0x34480c910d0f92)) (q (w 0x284c39484dd09ee 0x400c40988a7144e 0x2622068c7470a62 0x3e345c14699949e) (w 0xcd41b8862b0ebe 0x3c03b8a011db6 0x264c5288cb1001a 0x4fc2dd89491262)))) (q (q (q (w 0x1a647ff83ed0f9a 0x1d1c5088a130a32 0x170c2ea87cd0b9a 0x4ac00080f6914f) (w 0x159c2c288a7019e 0x231426e80d109f2 0x17342ea8d5d14ce 0x1f4c3a390030ba2)) (q (w 0x293409f910b0fba 0x1ca40888739118e 0x88c17540018a62 0x1f3434c8417168a) (w 0x1d1c00084fd185e 0x231c5098a6709ba 0x170c39485310e72 0x65268d5d0baa))) (q (q (w 0x20fc213805302b9 0x1ca42988739119e 0x1f342c584490d32 0x1464019842281a3) (w 0x20fc4628a1107da 0x7cc34c40f7919e 0x3dc175c98f1292 0x137427b80d10b06)) (q (w 0x170c39485310e72 0x35742e885cd0baa 0x33ca000c001149a 0x13e46ae83ed882e) (w 0x1ce44638a670002 0xbac29884dd0e52 0x357452685d50b86 0x13f41f682ea8003)))))) (q (q (q (q (q (w 0x231c53384dd0002 0x170c39485310e72 0x66ae8a4d0baa 0x345a175cc2f1261) (w 0xe0c11c43ed8e02 0x1adc38086551a2e 0x3d844c983eb1f32 0xc4035824f132a)) (q (w 0x2d144cc800d0446 0x289c5788015082e 0xee408580fb118a 0x299c26e80e109fa) (w 0x14c43948739118e 0x160e0418a3e8847 0x340f980831ce5 0x108c4c789491312))) (q (q (w 0x113440987f305d6 0x3ec0858ccd09fa 0x137400080e1020e 0x44439c88c714ce) (w 0x17542e187290a62 0x29346ae85d10b9a 0x1f347c089348003 0x1f5c0d38dc08b17)) (q (w 0x1d1c663812b0706 0x289c6cf88c7184e 0x284426e85130072 0x1ca42988739118a) (w 0x1b5c31c47d39982 0x448414d86270d86 0x10e42ac9025117a 0x34421387f9108e)))) (q (q (q (w 0x1f643ee87b909f2 0x3c400880170faa 0x299c424812b0782 0x233c41f88c7141a) (w 0xe45138d9f1aba 0x33c3e9851307d6 0x284426e86c11982 0x1ca42988739118a)) (q (w 0x3460888001027e 0x13e482a8d7f2245 0xe143a682b701ce 0x231c53380d101ba) (w 0xe4467883f144e 0x330406787d30a26 0x231450884dd0d82 0x4fc39485310e72))) (q (q (w 0x458a068c1110002 0x4ac25380dd1546 0x70c00880171b86 0x415427b87dd02b2) (w 0x3b3423a8fcd02ae 0x231c50680cf01a2 0x47c4678883144e 0x466085130072)) (q (w 0x13743608d5d027e 0x44439c88c51422 0x29200bc7290a62 0x1ca426e87470ade) (w 0x294403b800c814b 0x3344a481f302a6 0x34609f811f1092 0xe1409383e72245))))) (q (q (q (q (w 0xe44c780d1184e 0x3448a88a5c81a3 0x13f422683c10832 0x231c5338017199a) (w 0x144c4678883144e 0x1ce44628a1109ba 0x330408f87290a62 0x5e6ae81110002)) (q (w 0x108c49890f10fdd 0x231450886c105d6 0x13f4666844d020e 0x231c53384dd01c2) (w 0x34629887290e72 0x5a073cecd1261 0x5e6ae811101a2 0x2622068c7cd0d31))) (q (q (w 0x5c08f8d5d1dce 0x28da095c0011982 0x3e044c442eb8472 0x263c4a481f30833) (w 0x23fc89e89088847 0x458c1f2815b0412 0xd241cf82b9131e 0x41bc1e28e7918ee)) (q (w 0x448423981c90f76 0x49c3a687892246 0x108c61380dd070a 0x289c6cf88d1104e) (w 0x13742898039023e 0x14c439c88c51422 0x39c2268cc10e52 0x3840838ccd09fa)))) (q (q (q (w 0x231c53380170256 0x46ae88cf1106 0x14c4088873909ba 0x244a000ca4d0e52) (w 0x44b84017863e 0x39e2f184428003 0x1e4c48b914d1249 0x24a421380630f2e)) (q (w 0x160422487cb0c36 0x44dc00287af03da 0x3cc07a8b932276 0x2ee427e80ef01d2) (w 0x3dc5338a11107e 0x231c46288cf119a 0x14c439484dd0e72 0x16ec00082f3002a))) (q (q (w 0x159c2e685d50b86 0x8f411f809a8223 0x3e2c371853c8257 0x263c3bf89950c3a) (w 0x108e75489868573 0x4ac15c87eb0582 0x1f2c1f2899300c6 0x14647ff8999084e)) (q (w 0x160422489310f5e 0x3a407980f51e02 0x2ee427e800501c2 0x3dc5338a11107e) (w 0x231c46288cf119a 0x14c439484dd0e72 0x17342dd8001002a 0x263c0f9813f0ace)))))))))) (q (q (q (q (q (w 0x175408889490b86 0x14c439484dd161e 0x18e1898000800b 0x1a6207bc319123d) (w 0x231c53384fd01c2 0x4464c781f30e72 0x444095c3191229 0x1ca426e80051292)) (q (w 0x17542e180010a62 0x8da002c01512be 0xba405241118c5a 0x2212052c3bf0c9a) (w 0x40aa11bc79f05be 0x1d6c36e86550522 0xc0c05d8627067e 0xc415b82e9117a))) (q (q (w 0x459408280f9001a 0x8dc4ca8c110436 0x261c0528519023e 0x541e083bf0626) (w 0x17544a481f30b76 0x23443e385c3131e 0x23145788a111426 0x400c40988cd1772)) (q (w 0x1fb42e685d10e8e 0x299c66a89312216 0x14c43948739118e 0x13dc2b384dd0002) (w 0x414516421b800a 0x1a647c0823781aa 0x25240f9821b1312 0x24c42e1898f0baa)))) (q (q (q (w 0x1ce44638a6719aa 0x137400085310e52 0x22f408886988437 0xd4417c833f01c2) (w 0x86c65b8ccd0f92 0x2314509900315e2 0x13743a38739118e 0x173400085310e52)) (q (w 0x25240f980050ba2 0x162e1898f0baa 0x18c088c1f30845 0x25244c780051332) (w 0x1b72002c5d50b86 0x14095421b8d7a 0x1600a895f0002 0x3a407a87b1034d))) (q (q (w 0x106215cc4fd09f2 0x48c14c891521a2 0xfdc189838b219a 0x2944148817064e) (w 0x69c2bb88071026 0x400c509811f0ade 0xa6c1f28cd50e8e 0x29c423982b90772)) (q (w 0x28442898039144e 0x1374298872914ce 0x3a407a880e814b 0x32dc27d83512256) (w 0x29c401c829b014a 0x284c5088a270a26 0x330446388c514ce 0x13743a38cc70e72))))) (q (q (q (q (w 0x1400085310e52 0xfac63c8512814b 0x24ec1898ae08533 0x119c82c809c8573) (w 0x261c05e90d9033a 0x54c189807700fa 0x3cc49881ff0ace 0x47c53384fd01c2)) (q (w 0x137439c8cc1118e 0x1400085310e52 0x261a17cc0a51332 0x13f443980e12226) (w 0x47c5338a111106 0x24c446388c5119e 0x263c2bc87391982 0x1ca426e813f05f2))) (q (q (w 0x4ac00280010a62 0x1a7c2e942f98002 0x249449083279c9e 0x1e54771433f9252) (w 0x266c4dd89b7126a 0x10663ca83ae87ef 0x49c09483e70179 0x1e5c4a48513222e)) (q (w 0x299c5088a270416 0x231c46289870222 0x137439c8cc100c6 0x159c00285310e52) (w 0x321f3c0a51332 0x7f400e8423a08e 0x193449880bd019a 0x28442b485790a26)))) (q (q (w 0x231408f8987131e 0x1ce4660806307ce 0x14298872909ba 0x2944cc82f90ace) (w 0x8e43f88844803b 0x144c1f2843280c7 0x137439c88c51422 0xee400285310e52)) (q (w 0x744c4808305f2 0x210200ec0010256 0xadc8908705034a 0x13e41dd86c11066) (w 0xe47d08a2701d2 0x13ec3948a110a26 0x52c4dd0a62 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641908),(2,544992735892529237),(10,544992735355641897),(11,810731503931105332),(14,6235544489649586757717),(35,113260906135695),(49,27203708975703518253211654),(58,62871559003799854209179781),(70,47189460025189667374672626098035130385),(77,626464157218668824716580651142),(82,562202964797615523143835003518041979084823),(90,549707643026093256057979797638),(93,8377635457527363615099092881522738),(94,139100905013276),(97,1843241),(98,4422080338314117699579800034803847),(104,51082761248990163995181084),(109,8265100717857529208985),(110,1720442133703827487),(113,2515249074903823188992562502352900),(115,1013432526336262303),(123,1008889887535661109),(136,9335065904132595589184),(149,10201538613),(161,2393581851056341321034930111848468),(175,1013430327111630998),(180,477901681024119831346986328219),(189,4503234736435614099234905578946695),(195,5829734127829013504060),(197,837758051981418645),(199,435803256654214220941869826184),(211,1783494178157273166),(217,344402312521997222101737868195732145635461),(222,4503172833691694953947636771823751),(242,9335047906772287815708),(269,13577312604388730470447),(277,1062975419295572101),(283,716158662683582613),(292,7261394825205866787613916289900581),(293,487338849888236706186831970438570788069413),(294,14020088513048594579485),(295,1139543212245418148),(297,711654512695975969),(304,37726371519692598125394890727722489538908981968900),(305,213858904293420),(313,13577312605488242360365),(314,13134550210374361653293),(315,37480832969667857997201445),(317,1085498366040055973),(321,125355601207437),(325,1067465272343003277),(332,19608222563470349995623340293432573960),(347,27203967239142594794635270),(348,67705786439128238143217692),(350,13208332683068834390054),(355,132503634845865),(370,1080989263015518249),(373,59488916131985557472325847239551680518),(381,1032478869355378394698168442901),(403,9445872508951536042180),(404,130870721258093759498174490),(415,633891798266001797567702925336),(424,14020088513049064284205),(427,19345063877848428137775132),(429,1153027618150523025),(433,5940558740992907526172),(437,106115557081245),(440,103915996954781),(441,9445872508950931742893),(443,139103053660317),(459,108505704505395335228334145),(460,4612122915425703477313),(466,1080973868241920017),(478,107598567378292547061915721),(481,7221379649562506723196548432937037),(483,14315051745353585434628),(502,1720437186975522878),(507,495227098475293022528681279516),(524,9335137974922853712048),(529,6235720156976914776196),(541,224306412503116),(547,126034354072504369630814285),(553,126035128835749417312296977),(561,77380587620358628872519861),(562,3914970570949589658394512000712836),(572,15237519560026333241417),(573,103669742959008987713650758),(591,1080990366486618164),(599,33853465129440271045066768),(604,124807187701924),(619,1080987069898621072),(620,123160269340830),(650,12617996333166656798742),(653,869294245831483545),(657,122060220711062),(658,74357203016034095333597334),(660,1013428127551529110),(670,130857387475110),(676,1117009261793714201),(679,106389641527147772021833753),(685,12544213862120780636180),(686,126941712488478997090025498),(689,1008928926440472731),(705,8301940149613803806870),(709,418470887030802782734336114716),(726,1589837746590695486),(729,1135030266232471708),(731,869299743322611871),(732,299617156656100325165124681760),(740,106389051190798420002734111),(757,1612350795918647366),(759,1026937826452086931),(767,2454411750822624829774249354067988),(813,1720443784515035223),(815,8523422693281852891271),(840,309519165997544756920166334510),(842,309517956776577237110430744620),(844,761196308224704584),(845,37480832969667857997201452),(846,37480722248671019093557292),(853,77380587633869427217891501),(895,210013029646387),(901,15790962431127678763058),(912,9224480049372071608498),(945,1711436585126035516),(946,309517654471344368206515503124),(947,14020088505352482988085),(964,210014103650366),(965,9445818447610508075117),(981,15717068780756244143063044),(982,102762273731957281458987028),(983,216055242866692),(984,218254266122244),(985,15532572889613377093652),(986,2324523968508660645906),(987,222652312633348),(989,224851335888900),(990,77682782100701645718757512),(991,15384998937023700566036),(992,3579082729299831734292),(993,1661894790872891480),(994,93394131665628081068408852),(995,3547445),(996,208915598770268),(998,725163659088871452),(999,1157564208629153856),(1000,815239503753126021),(1005,1153060608666992819),(1007,17281748995341499459303909360840900616),(1008,3547417),(1010,3350811),(1011,3547421),(1012,3547423),(1016,3252519),(1018,3350823),(1019,16949482578549265417196542980394205190),(1021,217707194990636),(1022,222105241501740),(1023,224854020571180),(1025,3350833),(1026,213861052039244),(1027,216060075294796),(1028,220458121805900),(1029,1153027620096827559),(1030,1153054011731837009),(1032,3350841),(1033,222657145061452),(1034,968387732626989206),(1036,8892344059559182409885),(1038,3350847),(1039,3579060210201176481821),(1043,3547457),(1044,3252551),(1046,14093861976347406483503),(1050,30830486416546749686530052),(1051,2810185),(1053,3449161),(1054,3481929),(1055,3514697),(1057,126035018123768025208995866),(1058,217709342736460),(1061,1008928926910234782),(1062,3318097),(1063,4612194981816907989030),(1064,1720439936224075835),(1065,4612194981816908087334),(1067,520012606274994458467215622316329590833232),(1068,77380550699847784177467564),(1070,141302345244792),(1071,31133566489239492302766102),(1073,14130498728526183006240),(1075,3514711),(1077,9445872508950864896200),(1078,240186967199489087704200896534),(1079,4464575988282216226838),(1083,192970331111500),(1084,1031430429688012936),(1088,3023201),(1089,3514721),(1090,1153027619291390109),(1092,9335065928324669931654),(1093,1026930674324283433),(1094,1031441426616492168),(1096,1032474637598514425730978979908),(1097,3121509),(1098,3481957),(1101,8892362091552025682056),(1103,3449191),(1104,3481959),(1106,33853243727977340482420752),(1108,33854018585810625662386222),(1109,3006791),(1110,68916188124400893555818644),(1111,8892362091551219982469),(1112,33854018585804027250196524),(1114,3121521),(1115,3088753),(1116,1040445876621869191),(1117,87971199107205),(1118,15237560108916392214578),(1119,623994626029937016361509421204),(1120,77380587633869427754893516),(1121,77380587588826834210037908),(1124,16644571177),(1125,106113677393950),(1129,3579051200253008257049),(1130,1031423831812767891),(1132,37782178881772386510954518),(1133,959350843269857414),(1138,2039987),(1139,117108257235078),(1144,436884902009806879),(1155,8486529173794392449040),(1192,117658348167263),(1211,689132662241525788),(1218,8744567407048492089396),(1273,11275280449),(1274,954873080286290009),(1275,103366958043230825345597513),(1276,131949516365927),(1277,131956831363177),(1278,1008923978503233625),(1279,9298023808193663434908),(1280,846776247090651269),(1281,1720443785051881534),(1282,103367511432038939215175702),(1283,940937193163728710173769506884),(1284,210013029818430),(1285,110511187443849),(1286,3416421),(1287,279807698323500494243930701892),(1288,3383639),(1289,3416445),(1290,14056855885013754445856),(1291,309521886043776935682948923424),(1292,309521885785522518650746675232),(1293,83023128215684),(1294,1085491218744918152),(1295,123710025072799),(1296,9445872506202152935572),(1297,1031423832416747653),(1298,99516071190662),(1299,3383679),(1300,3137917),(1301,279805582186631672750512930848),(1303,87421443301508),(1304,959382182840926341),(1305,959382182841196677),(1306,309521886228302930912586989648),(1307,108203214782563847118823462),(1308,1157564209166024768),(1309,1157562001754161216),(1310,1153060609405583580),(1311,1013397337601654920),(1312,106115691282591),(1313,869282149525799048),(1314,108203214782563847118823494),(1315,1724945185656078424),(1316,990909030104211609),(1317,103064726547790922779271190),(1319,905316444572688532),(1320,6235720160275651002503),(1321,5645379301272462032926),(1322,309520676712115436784521445398),(1323,302093036956032015699217678368),(1324,14130642861308324216864),(1325,12654862798066708676628),(1327,64987179143083960426365063),(1328,1720442135448969310),(1329,2097272),(1330,107598235323379625314820132),(1331,3416405),(1332,2892117),(1333,2393564522011669832017055712854048),(1334,9076838540038265970854),(1335,1040449724912705683),(1336,1720443785052012638),(1337,3449173),(1338,115465033841591145481297942),(1339,9445818439365111021737),(1340,846776246754943110),(1341,12581116358017210253344),(1342,1013427028241260745),(1343,837769048171552933),(1344,999917328266420359),(1345,869283249036443676),(1346,1026924081684324520),(1347,9076838540038265684103),(1348,57429843203460139597349006),(1349,1139527817807241369),(1350,106115355779241),(1351,990909029768831124),(1352,9445818439364976648352),(1353,4503239673990855957787666187206804),(1354,5132043907440586469611377580548244),(1355,9445818456959310438560),(1356,7379386762146062336052),(1357,14130714927699797540944),(1358,3023207),(1359,84122639433780),(1360,9150274193224595308596),(1362,9445872508951536042172),(1363,3320765255823988736044),(1364,17181909207),(1365,1153031463823392840),(1366,103366241001619),(1367,117110606307475),(1368,117110136283270),(1369,968384434159108228),(1370,846776247359185044),(1371,9445872513898734166197),(1372,120960709206164),(1373,896309245586243719),(1374,9445872513898734067869),(1375,9445872497403912134830),(1376,112713432350856),(1377,105015844151461),(1378,9445872508950931939516),(1379,1139543210634780829),(1380,2924885),(1381,2109620692289638961272484285153300),(1382,8855464059666629992472),(1383,954862087519248519),(1384,1139546507558756505),(1385,3579091735398031007769),(1386,3514709),(1387,9297843613625530097688),(1388,6641553030194527731764),(1389,7822144650911939199040),(1390,7895931627206777421888),(1391,1085473624411111560),(1393,9335178524913900683425),(1394,725166961448943632),(1395,3449209),(1396,36573843412016810471006228),(1397,8302003219252859027591),(1398,1013431426489106636),(1399,123709890928846),(1400,3383655),(1401,1720439935150547006),(1402,2039910),(1403,9335052421375286984858),(1404,64987179071021967939264551),(1405,9445872500154973159629),(1406,9445872508952140095664),(1407,12080586817),(1408,105016045396126),(1409,37783285803521946683949104),(1410,1040428282288341127),(1411,9335178538108174377117),(1412,8892402623948336406704),(1413,981901830849675412),(1414,9445746390018014355616),(1416,869294245496037512),(1417,9445872508950126370985),(1418,945889557525462568962145894422),(1419,36573585103549984395231254),(1420,968358042658717828),(1421,118207768879236),(1422,869294244422164616),(1423,1085473624411127944),(1424,9445872482559699689625),(1425,37783396443447944108728380),(1426,1711436584387518493),(1427,959379434061930644),(1428,208915598639164),(1429,106389051217826614903808017),(1430,905311496300576913),(1431,208915598770236),(1432,103065538353158300222816316),(1433,3914970572158736879470971823734916),(1434,707149264137011332),(1435,86321931657350),(1436,2040039),(1437,720662262310830213),(1438,13134568226422340083780),(1439,1031448573777617060),(1440,9076816018191838306482),(1441,66498779297103047728365716),(1442,125357748035653),(1443,3449175),(1444,3137879),(1445,302091525540489566283062984774),(1446,2109610787560546446077945300156424),(1447,2109610786955935926285395525107720),(1448,2109610787560398836092710112460808),(1449,1013398437112299536),(1450,1067469673342738564),(1451,9298240002969432588484),(1452,9298240007366002417800),(1453,139100905971886),(1455,1724947384947671100),(1456,1589839396126556220),(1457,309521885637926044763861516320),(1458,1080973869852729385),(1459,12618009843965539008582),(1460,2109598406346506581414622848909320),(1461,1139531116677685405),(1462,1139536614974398660),(1463,1139536614974398628),(1464,14130642861308592717904),(1465,1032513327836991062245378793554),(1466,3121495),(1467,1720513059183575134),(1468,102762273731957281459183645),(1469,17181909223),(1470,309517654397557393561750044704),(1471,8412616123095850721344),(1472,240188780625134525140777033757),(1473,131956697178221),(1474,7047444454062500708488),(1475,102763306790159455443656724),(1476,309521885637935054162676383776),(1477,77380550699847784177729740),(1478,12654903335411828588576),(1479,106389641527148872540094481),(1480,102762421323925919114084425),(1482,115153910974975868154822729),(1483,4645231397704560358676136479858708),(1484,14020088513049064480837),(1485,1085497264380436561),(1486,125905154768936),(1487,1031448572635545640),(1488,12544457057050414456900),(1489,12886376473),(1490,99517815898244),(1491,1040433780048076967),(1492,8523247041900530950301),(1493,309521886043754414385807376404),(1494,124523971592764575579807764),(1495,13134635782615975370820),(1496,106115557138606),(1497,30076785510776646253000355524079485016),(1498,8458230324885248585012813404741700),(1499,126035128817741066922393660),(1500,3481969),(1501,812122821652252239999162458182),(1502,240186967125702113058630115348),(1503,995412079304810661),(1504,2924873),(1505,99517749108884),(1506,12885237785),(1507,11274821657),(1508,139104933036273),(1509,139104933036225),(1510,141304224751728),(1511,900799097895395409),(1512,66497856775238581375606917),(1513,1139536614974136484),(1514,864776896871931929),(1515,1540284404713824326),(1516,106389936675054051691593757),(1517,106390084249006641569308697),(1518,29319845722928921512034336),(1519,240186967199511615050736730141),(1520,85768417288277),(1521,86867257270295),(1522,7748182561631967943457841244282924),(1523,954849988931477588),(1524,110510046060613),(1525,108311694352518),(1526,117112149426308),(1527,1031448573777313925),(1528,108312969494662),(1529,66497856775239681491239059),(1530,62870636653085369849487502),(1531,240188780625143531241661005846),(1532,1031445275242373253),(1533,8052963399303364421297108674592772),(1534,4868332964281059952614886513688712),(1535,72845455238512379174199438),(1536,2140029502325107515398),(1537,111225344864159682557190192),(1538,141304224751680),(1539,716158662683574420),(1540,39382862045172596918201545018046709780),(1541,4612122915973311488029),(1542,14020088513050473963612),(1543,37782695435645196773670965),(1544,14020088513050473570349),(1545,115759001056066740400209951),(1546,7379458821942680289296),(1547,96718234826099057001496593),(1548,103367696007569365969592390),(1549,37783101313563761341874224),(1550,309517654213071936777011888188),(1551,2535568626033715987675235796721724),(1552,118211795779732),(1553,9482639885309171630216),(1554,7416352313389977116820),(1555,1720443782971269151),(1556,309521885453440587979123294228),(1557,37783433260371048564957213),(1558,2040023),(1560,16711950529),(1561,108203214782563847118676038),(1562,1022571721747150195846537592854),(1563,9445602264933125587089),(1564,85772108210197),(1565,102763306745121808962527252),(1566,10603978839),(1567,1153060604975915181),(1568,812122821762932697843678519313),(1569,309521885305853122939820679188),(1570,37782178872765186920652820),(1571,62870636662092569238446216),(1572,107599010140684363347304516),(1573,102763306749625409193877524),(1574,34156213156235533949059120),(1575,309520677302483314083717840944),(1576,1616859344019447902),(1577,136905372737751),(1578,131404458836126),(1579,136904298913985),(1580,309521886228262385869476298788),(1581,9076811512392852299974),(1582,1040455223679312073),(1583,1108003719121903763),(1584,7221379649562506678158902086107156),(1585,9445872497404247711892),(1586,292182262422707962826025254932),(1587,812122821762932697843544236040),(1588,1062975421308764229),(1589,886400735609443500038719873062),(1590,9445746381770133455005),(1591,959377233696587923),(1592,34155954856778656981172262),(1593,2941269),(1594,131957435981998),(1595,4095641104608263618604),(1597,959366238378991749),(1598,4612077878328240087065),(1599,91819959591047),(1600,9150485846462082768921),(1601,9445746381770133438623),(1602,13171484235866900856880),(1603,8412670171246765449352),(1604,13577312604388730921008),(1605,108203399286036679835312198),(1606,9445872500153832251552),(1607,309521885785468468857410125844),(1608,12581165904211053658180),(1609,1153060609606516845),(1610,14631403599),(1611,16711950400),(1612,9445818439364976574623),(1613,9445818456958974943392),(1614,9445746396066401747101),(1615,905311496569036933),(1616,117658348609669),(1617,14020088513050473963580),(1618,1720439935486115902),(1619,846776246755106969),(1620,1139534415078768788),(1621,9445602264932722991264),(1622,1153027619626934417),(1623,2109625644956490467504556098224148),(1624,549711874266461908909560070291),(1625,6896653167013176940439740651028548),(1626,7221171720671603667255883295662148),(1627,4612231011163079114812),(1628,299617156656100326264569217046),(1629,131956697145449),(1630,139101174472878),(1631,124806717800596),(1632,4464580491881843695638),(1633,626473226044032464684051505287),(1634,75564874335441879278280861),(1635,4612231011163213332542),(1636,103366240837765),(1637,103366240018453),(1638,4464580490782332067860),(1639,968391031027835033),(1640,1035937873579024425),(1641,1135037413527888044),(1642,102763306749625409194074141),(1643,15100477504),(1644,9445872513900143747260),(1645,1080990368634101844),(1646,1135011022027219100),(1647,1108012517093875847),(1648,4612077878328575647773),(1649,9445872482560035258516),(1650,16643530793),(1651,959382182505652377),(1652,5755947148785262010399),(1653,1108016365720871110),(1654,959382179284066437),(1655,9445872500153832145056),(1656,109959283679319),(1658,1112506216687542405),(1659,9445818464106471563440),(1660,846786653983331405525146026057),(1661,1040457422433992870),(1662,812120101089506725772176728081),(1663,16644472873),(1664,1139516821416157327),(1665,136351522816152),(1666,138548934615101),(1667,9298194926832661831741),(1668,9445818439364506919072),(1669,1130533264211607716),(1670,7896021713497137275014),(1671,1720443782971244575),(1672,16712081633),(1673,135802303979668),(1674,1040442026653720711),(1675,1720442135448969278),(1676,1720442135985766462),(1677,8412616104406569263134),(1678,1026930674324349033),(1679,125357748330601),(1680,8412670170691841892436),(1681,12618117933655130808342),(1682,1080990362527146085),(1683,9445818456959444811983),(1684,299617156988191255887767535633),(1685,9150539889658148102169),(1686,990909030103941189),(1687,103366241173637),(1688,77380587534764394274947232),(1689,68916889154720540321357977),(1690,3136320334185749331972),(1691,812122821762973238486863740936),(1692,13134824931601100324932),(1693,1080994217999302821),(1694,9076766473646993752159),(1695,77380587534779238151790760),(1696,106115355779217),(1697,869298093987987519),(1698,35666890756857810613944352),(1699,1837530776884428881),(1700,1130538760830238870),(1701,7822306782151550607506),(1702,7932901679850289528979),(1703,968373436358566035),(1704,106115355779088),(1705,309520676712115439533501693984),(1706,12544222869320035377220),(1707,12986944727089064181789),(1708,12986944727089064615968),(1709,240188780772721990179206987796),(1711,1153060607593251003),(1712,1026932878649893029),(1713,7674777890300112208007),(1714,990909030104211613),(1715,1139527817807634633),(1716,990909030104211589),(1717,122609976574111),(1718,13577871053491706593360),(1719,11732683208822041722910),(1720,435807185773826451725500874887),(1721,1720439935150284831),(1722,36876406948852789460844624),(1723,1711436585461653564),(1725,1711436585461653596),(1726,1720442135784071215),(1728,9445818463005818880111),(1729,1040453574143393993),(1730,1139542110049312935),(1731,7261830582517546880698291272876055),(1732,108203214755541699464142895),(1733,6896269356938044451899889581867012),(1734,309054069957797685824332545302592165809729676377112580),(1735,59490092511740755843565005894603890720),(1736,869298644079050780),(1737,13134568226422474448964),(1738,141304223629376),(1739,141295566585920),(1740,9335137999112310874271),(1741,59155838735751448907120173000556322884),(1742,77380587498735597255950484),(1744,945889557783825072385136672847),(1745,9076870067985376272585),(1746,945892579987693649463685537824),(1747,990910129817165981),(1748,940942028867007175288410374204),(1749,76473450488747290592059524),(1750,12986944727638819995679),(1751,1040449725718405270),(1752,13208413752811003355174),(1753,13577312604388730724423),(1754,106114751266832),(1755,14610325770565971460142),(1756,1720439936224051259),(1757,76170591758968490734878868),(1758,33853944789827131569438764),(1759,110514207260753),(1760,4649875535349688529548571576065493279774490630),(1762,12544348970109601751108),(1763,15089787958355189424134),(1764,1153027620096835647),(1765,1153027619290603581),(1766,1040449725382860936),(1767,132505782591689),(1768,8412674679794329354372),(1769,1035953266741813289),(1770,9445872508951535780027),(1771,77380587633869974691815598),(1772,74357129229057800495366290),(1773,37782510954696409776357408),(1774,37782510945687009619083295),(1775,222657614962764),(1776,217709812637772),(1777,905316443633033348),(1778,106390084249006641368006681),(1779,106389051190801168647585809),(1780,132504104681649),(1781,138544975421525),(1782,8458212976799737115084156371116100),(1783,8458074323888559693652228924153924),(1784,869294244891959444),(1785,981902929958609095),(1786,2292179711696774801765023678332960),(1787,968391031363379333),(1788,1711436585126035547),(1789,68916594056365953998979204),(1790,8412670171246765342852),(1791,1085478024403624071),(1792,1153045214430617760),(1793,114362699792517),(1794,8412670175095459225798),(1795,959382182505652371),(1796,13023815695588878073876),(1797,240188780772721990180549165076),(1798,77380587633836983369572437),(1799,1040453574142902404),(1800,959366238379032733),(1801,131957436063918),(1802,7140220300586809573380627290947616),(1803,1067478469435760772),(1804,12027664488512367419431),(1805,13171389648178554486852),(1806,15385147562958430838861),(1807,62870636590033325060661384),(1808,88859848099756237056704551),(1809,102762421323925919113617413),(1810,14020088513050138124341),(1811,13909281932424078098464),(1812,959370086871089305),(1813,309521886043776935682680004633),(1814,16712081601),(1815,515044718053547161499015979150),(1816,846776247694631065),(1817,9445746397715132653728),(1818,9445746389468392456351),(1819,1139534415615606988),(1820,139104933036257),(1821,1035945575395221638),(1822,1035950524204638342),(1823,905307647540011140),(1824,968384432951263385),(1825,905323041642455173),(1826,77378373745318368485040281),(1827,9335178533710866424028),(1828,9335178533710396661980),(1829,13872496543862593617993),(1830,1139534415078654100),(1831,9445872513900143747292),(1832,37783396443444094811209757),(1833,13872496543862660702281),(1834,812120101569158107083049582600),(1835,609136020865038158979241525385),(1836,1085491219885859022),(1837,240188780625143532341843722262),(1838,2393564522011669832017055712542742),(1839,13135149190774271000644),(1840,206716307046488),(1841,36574359983904018504687648),(1842,8855464068462723014696),(1843,37783285731459402226376733),(1844,1589837196834963544),(1845,309514329740854972839673200669),(1846,13872496543863264706633),(1847,968373436425642131),(1848,609136020496080754009288392838),(1849,720663361822457991),(1850,87421443252359),(1851,108203214796074095909396553),(1852,1720437186975481918),(1853,14093821435703349223455),(1854,2454463747326773872759900983263261),(1855,106692315812004387575529560),(1856,1035937876733272169),(1857,309519165960709828213360525348),(1858,87971199090823),(1859,30225949719762040749342724),(1860,8412530547011919970436),(1861,9335178527112722612397),(1862,562166078558473214294722552173522621808684),(1863,1085493419445756077),(1864,8855193826645483528232),(1865,106389051190802268360810527),(1866,17115859209289541455071325853751853129),(1867,129757876101284),(1868,302093036476403157884106948640),(1869,129757876101316),(1870,1720443783441211454),(1871,1108003720128938134),(1872,31240913382126718609381001687943051324623807365124),(1873,139104932782273),(1874,7748727255249290368234849328308303),(1875,7139648367452587500838432855482389),(1877,120960709206212),(1878,28413151358217949831938068),(1879,1031445275242807497),(1880,812122821762932697843544301585),(1881,13577744952702140219440),(1882,7464483874264993413778714647134256),(1883,9445872506202488479932),(1884,9445818463006959935664),(1885,2190757759251544668354817846444052),(1886,102762421346446116274118676),(1887,13134590746619634556964),(1888,77378373745324965554774164),(1889,120960574963845),(1890,761196308493181061),(1891,106389051208817216625811481),(1892,887312492832915590),(1893,66498779337639292866560134),(1894,12986944724889839869981),(1895,9335178538107838931125),(1896,106389641527148872540086289),(1897,9445818456959444811977),(1898,990909029500035205),(1899,1031427680908943508),(1900,1013431976714305617),(1902,1040449725517054102),(1903,8449559153044570308740),(1904,9445872506202152771741),(1906,869282149525799060),(1907,905316444102901908),(1908,9445872513898734166173),(1909,1031441426750709908),(1910,9335178530960543547549),(1911,626470506071762924596169851056),(1912,1062975420436652196),(1913,1108003719927685270),(1914,1121518367436087446),(1915,74357203029547646484463766),(1916,6235715653377287422097),(1917,117112082899092),(1918,1108007568553951367),(1919,1080994217999245484),(1920,25691629156803867679301638),(1921,999917328669024391),(1922,999917328669073543),(1923,1121518367436087431),(1924,74357461301979076927676551),(1925,1139543212245663908),(1926,9335137999112780685444),(1927,792726454291079303),(1928,9482765981703577444505),(1929,1139528917520589001),(1930,106389641527148872540037137),(1931,1139528917520195737),(1932,7121289985950399856799),(1933,1085481323140251784),(1934,596756015529623170903727734916),(1935,12987503211926369583192),(1936,12987449133546267705432),(1937,106389051217826615440695321),(1938,1040442027995627655),(1939,138003609215111),(1940,9335065933273747693721),(1941,1013428127148531847),(1942,8449622213886123122823),(1943,9335065917328211648672),(1944,9445818463005819019433),(1945,968373436022988947),(1946,120960574455955),(1947,9445602256685983105184),(1948,1013428127551135879),(1949,1031441426146336915),(1950,127008962543780),(1951,1139534415481462938),(1952,9335178524913699397813),(1953,9445602263832808652945),(1954,1153060607123661005),(1955,1071983719337238694),(1956,9445746397715199697049),(1957,68010305583082145873928345),(1958,111225344864159680946511889),(1959,1135039063399170237),(1960,1108007568822427783),(1961,33249039131139350811099168),(1962,12618036870511105556553),(1963,9445818463005751771311),(1964,8228180212511533465736),(1965,64987400661665223802036359),(1966,13577312602188096593959),(1967,8117436686676624883865),(1968,1040424433662099591),(1969,990910129817165977),(1970,13872496543862459400265),(1971,1031445275377049801),(1972,1108007568822427798),(1973,129757741736132),(1974,1031423831812808851),(1975,1085491218744901768),(1976,1013396238090027156),(1977,1693419987324805193),(1978,936859236566376601),(1979,1139534415078768836),(1980,959366238378950809),(1981,108312164221061),(1982,1008928925903593630),(1983,1139548160517439581),(1984,905316444572688534),(1985,8744783628215560773830),(1986,131957436039345),(1987,1031427681311695017),(1988,12618036870511105581135),(1990,1085494515534733448),(1991,42540184495352216030265569345459986601),(1992,125359158239381),(1993,1837528577726980174),(1994,37782916796577929780437024),(1995,887308094182588581),(1996,7261830582517546880698291272876038),(1997,309520677191744297348343963680),(1998,10201079861),(1999,9335137998564367016093),(2000,1842018980395655174),(2001,123709689569481),(2002,1080990362527146057),(2003,959376683940782227),(2004,106389936675054052161806368),(2005,792726454291046533),(2006,106389051217824415410806801),(2007,12027736547755672788998),(2008,1860053722152312863),(2009,309521885637935051962109394973),(2010,2292169806060655839924442538180616),(2011,9335065929424987136153),(2012,116010624778388),(2015,1031442526463664276),(2016,812121612837113087063264665670),(2017,846776246755074181),(2018,4645231397705445815918966363324501),(2019,9445746381771072995481),(2020,14093875484396838723671),(2021,1121513417351659673),(2022,1837521980522930254),(2023,448172077617814162800445661257),(2024,9076798001593970114583),(2025,7121289985950399848601),(2026,1031430430090764457),(2027,609136323133382041686701817990),(2028,6235720156976914792583),(2029,9076838540037326184583),(2030,1031448573509214404),(2031,594282856124500891624589729940),(2032,12986944727638820446288),(2033,7416352313939464470676),(2034,61147003104704681136616215439278194764),(2035,9445602263833278357649),(2036,761196308224704645),(2037,9445872508951267483824),(2038,1153060607123431581),(2039,1153060607526084765),(2040,255046176864326375480163336233),(2041,1153060606586691772),(2042,76473745681695617138196680),(2043,761192459464155268),(2044,886400735498763035597200875593),(2045,886400735498763035597402202185),(2046,4203989953799610364607341038379338966522994758),(2047,103366958002694580072947734),(2048,3791296841550801413123966087799968236669288452),(2050,1013416029299310728),(2051,2454463747326773863752700923215889),(2052,9445602264933461205152),(2053,299617156988141719590401204253),(2054,1080989268317249641),(2055,85770296369245),(2056,14362288247),(2057,302091525540503080380547072032),(2058,299617156656100326264904810528),(2059,16644751479),(2061,716156463525970052),(2062,5903674260050381176964),(2063,122060220457095),(2064,122060220211335),(2065,59152937982236026147248892085931458596),(2066,1720439936224288855),(2067,115465033841587846878847001),(2068,1013420427815624854),(2069,3505273228957730586668),(2070,12986944728738331992096),(2071,139104932995287),(2072,29319845718424221030547476),(2073,16711123056),(2074,9482747966750479745108),(2075,126459139006569),(2076,191870819483724),(2077,16980582641),(2078,1819479540909793286),(2079,487303957653347351236924142602197741510660),(2080,905320293467455641),(2081,2039894),(2082,240187873930778823019364352020),(2084,812120101421584155593287475268),(2085,12618117935304398225478),(2086,77378373754336014173970577),(2087,77380587593330983593124016),(2088,633901773380077451713015414940),(2089,96768366002309),(2091,9445746396615688069273),(2093,8781690619463803961513),(2094,8191322753158112985223),(2095,113945760035719670531948623),(2096,1783478785128718412),(2098,990909029500002437),(2099,12617969311018800898073),(2100,963883583378350217),(2101,959370086870941849),(2102,1108016365720846471),(2103,30830929165428868883472390),(2104,87971199082632),(2105,2454463750047115234822846666768401),(2106,2454463747326773845736653616054301),(2107,968391028611686547),(2108,8301994206003068993669),(2109,812120101642945084477869203524),(2110,7859218298442515480729),(2111,954875284611965077),(2112,5903665252851260653701),(2113,1843368),(2114,968391028141875336),(2115,108312298430598),(2116,1139534415213011140),(2117,1139534415213011077),(2118,1035945575865442455),(2119,7932820615056929751176),(2120,103366241058963),(2121,936859236700463249),(2122,1711436585126027349),(2123,32704756618123566560166246141011056930231182499910),(2124,135802303979684),(2125,126457193283751),(2126,1035941177416278183),(2127,106390084249006641502658592),(2128,4169428084752130842656),(2129,309518561313305554164793163820),(2130,13208377720165559361609),(2131,1720443784716410942),(2132,37782990615084370416558153),(2133,12987016787981905879113),(2134,2190757759251544668352068463411268),(2135,959372834039341206),(2136,34156176249234388490338350),(2137,2535603290470768222057908778188873),(2138,37783101295548812942164033),(2139,8523409194030191599769),(2140,111225344855152481960271920),(2141,302091525577423590125730455625),(2142,720660063086321799),(2143,1035941177416278159),(2144,448172077617814162800781205577),(2145,14093861976346735681615),(2146,13577312602188096856112),(2147,869283245211238424),(2148,812120101089506725772176728089),(2149,1711436585125765173),(2150,1720443784716410974),(2151,106389051190801168849281056),(2152,869283249036984348),(2153,113945870734198511432958029),(2154,222105711403052),(2155,7748766869330547572470037304885310),(2158,108203399286036679835312166),(2159,945894393228826604668931784742),(2160,7859218291844841709721),(2161,6235720159176139391109),(2162,108203214755541699262930991),(2163,905332385880088645),(2164,111225344837124888237309997),(2165,8458230324885248585012813404741705),(2166,74357129229057799958372487),(2167,14647097629632178044934),(2169,6494042136800291659911),(2170,14020088513049668362285),(2171,869299194304921649),(2173,11275280409),(2174,1720513054284562526),(2175,945862663279975253389173702750),(2178,57430876234641815261855886),(2180,9445818456958035165295),(2183,13134568226422474448932),(2186,108205022599515166275854437),(2188,786473),(2189,72846082535908822301802655),(2190,9334921795540850835480),(2191,9335065917328211706009),(2194,74357830277398994273820838),(2195,8892344063958235553945),(2196,1085493417432424617),(2197,1720439935150301243),(2198,524948239253386518023917306009),(2201,567034875600269069930091192456),(2202,98966247743509),(2204,8301940149613669589140),(2206,8892344063958369771673),(2207,13134550211474074664996),(2209,725163654659670032),(2210,10201538625),(2211,1085460430070096008),(2212,107599010140684363212816420),(2213,1040457421158785193),(2217,378846225864729374830329782357),(2218,58489926435844348162013877882845855808),(2219,79172421296209),(2220,13134824933800324931682),(2222,99516339626118),(2223,6678405983748827086872),(2224,126035128804232467466305562),(2225,6678482547141717557264),(2230,13135149190774271000612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692897,get4 s2692897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38407982b902ad 0x33046669153023e 0x7fc7f142b98002 0x3c0405289890572) (w 0x284449885130072 0x47c07080f314ce 0x330466688c7118a 0xc6448a80050e72)) (q (w 0x1ca42988001003a 0xdfc87b400189ba 0x44af40058dbe 0x11242104001802a) (w 0x760839138802b 0x1972052c2c506d5 0x31d432c42b99fae 0xf9e44086de85f3))) (q (q (w 0x220c5028ea70a25 0x10e639684dd10ce 0xd5a224c1cb1bb9 0x11d614d835784f2) (w 0x29c43b0875d064a 0x174e3a385771406 0x137476685791c11 0x1d1c1a68c428bc7)) (q (w 0x189e6098c268c3b 0x194c3808623172d 0x18b663985ea8c47 0x2b5451388e10ba5) (w 0x19362bb84fb10aa 0x328a329c21f17a5 0x2e5459446c1916a 0x451a3adc34d0b0a)))) (q (q (q (w 0x2ad4232477f8102 0x1962232c3671402 0xb2412f47b98d8e 0x1f4e7218a2e8f97) (w 0x1bca3eac3e521cd 0x1dcc16487d78d92 0x129453d47d996b6 0x292c5c847dd9722)) (q (w 0x19c6b847eb89ba 0x190c1778d4a8fdb 0xcd418684b9060a 0x13c45d587610d0e) (w 0x203e35b8c8a8ff3 0x9aa40bc375194d 0x44cb483397a6 0x20c55d913c9083))) (q (q (w 0x21261058f2e908f 0x120c439c43f0be1 0x44f4263861707c6 0xf8a241c793224e) (w 0x120e89384830b42 0x20ca453c405190d 0xa7c5ad8f870972 0x20c419c25b04be)) (q (w 0x70c72e48b58446 0x8041d64a2d823e 0x3dc4528901a8403 0x1d82525c1f3020e) (w 0x3b145254a4d972a 0x3a146864a4b83e6 0x292c0ff8f710612 0x426439f4a4b820e))))) (q (q (q (q (w 0x261c526879d066a 0x292c498875b0b0a 0x1cfe3a384dd0a1e 0x3dc408f885f15e9) (w 0x325a52ec215020e 0x1cfc52e89310eb6 0x1cfe26e89991312 0x29760358131147d)) (q (w 0x1a5239fc73f1081 0xa3c3a4874b0d2e 0xcd41b88a4d183e 0xeb234ac107061a) (w 0xcd41bf81c305be 0x3a743008995130e 0x170c855875b149a 0x1d2e2bb84dd0e8e))) (q (q (w 0x26545c18baf1819 0x2f942e9475b8c56 0x1c0431286970b86 0x85431b86390df6) (w 0x4124474817f0d2a 0x1d6c36a8ded1072 0x216c44a8ad511c2 0x174e2bb84dd1722)) (q (w 0x23a42e9874b1261 0x263c2bb8ded10fa 0x18ac4cc8989168a 0x1dc7fb45d38e7e) (w 0x9ac1768e308c73 0x1a1c60e469586e2 0x190431f85770772 0x292c65f8335131e)))) (q (q (q (w 0x143c4c882231dae 0x1bee2e9810709ba 0x1cf41bd879b0d61 0x1c4c176828908be) (w 0x32fc18486410c7e 0x188a39fc2231dae 0x264c11a872f07d6 0x1ac5788f6104b6)) (q (w 0x42c625800d10aa 0x3db42c2873f01c2 0x26244c889310446 0x174c42086fb09ba) (w 0x41c1b8830c8c47 0x1d0c38787bc8df7 0x27947b686390e82 0x174e42085d30c46))) (q (q (w 0x3c72311c3e3086d 0x9740278415087a 0xdc411082c91bfa 0x2c7471883090f4a) (w 0x1cfe041801d020e 0xc2414f909b190d 0x1c4c041904104b6 0x188a3a5c7410e62)) (q (w 0x188e6fe843d08fa 0xee456586251325 0x1cc426e8615086e 0x275c2bb8bdc8eb7) (w 0x10dc1dc8acb0c4a 0x13743ad87a50dd6 0x1d6e0e183ab0e62 0x1d6c49e861d1345)))))) (q (q (q (q (q (w 0x10da3adc3ab09ba 0x277456586150772 0x27944f585e30c4a 0x3843ad89451356) (w 0x974456815b0756 0x188c20a804f009a 0x8541108dfd07ca 0x1d0c3de873f0e96)) (q (w 0x20c38787130e62 0x143c27885d30e82 0x42822e9c84109ba 0x263c4c3899503ba) (w 0x1d6e4c489311326 0x26542bc81dd0fb9 0x2624498898f130e 0x96c03582b88fbb))) (q (q (w 0x38e45e4875b047a 0xc245ad83690e26 0x205c287830d197e 0xfac31684fc93bb) (w 0x26244c98b45132a 0x3d2c30b462d89ba 0x10f421f84590c42 0x255a525c8c10eea)) (q (w 0x18b2526c00d14ba 0x29766888e390e62 0x42641b4903b0eb5 0x297440b87410e62) (w 0x1d6e4c889dd01c2 0xfac31b8bc11775 0xa8c78749dd8c4a 0x8f438e86590572)))) (q (q (q (w 0x1f741ba86951c62 0x27744c9873d0f22 0x2d144c78995094a 0x38e426e850f1312) (w 0x2b2465942b99792 0x386c31b4695996a 0x87410a82b88fbb 0x277642085d30eb6)) (q (w 0x223c578903f0579 0x32bc42f863701e2 0x13744c989310c4a 0x1c8c10a8247077e) (w 0xa3c1ba88410e62 0x26242e98d1316b6 0x21042e9875b13ba 0x13746578992857b))) (q (q (w 0x38415c89890e62 0x1d6c10e8215057a 0xae64c888410ba6 0x18e415ec2231065) (w 0x174c15c875b9eda 0x22cc75984368573 0x1adc5658af10772 0x275c4ec86250bd6)) (q (w 0x25042f5893e9067 0x2f7443285791142 0x137441984dd16ce 0x24f2419c78d0f1e) (w 0x70c41989d517be 0x56c15980e1020e 0x13c026825d115a 0x37f431183e5082a))))) (q (q (q (q (w 0x1d2c3c782150442 0x2ce438982bd0e86 0x174c15c87410106 0x210426e850f09e2) (w 0x174e29789888573 0x264c4c390b51329 0x338452648339332 0x27764f5893f134a)) (q (w 0x13fc4f785851281 0x225c5788ad50bd6 0x27743128637111e 0x185421b83b909ba) (w 0x20c0ad87431a22 0x33844aa44ff931e 0x275449e89a30b06 0x3841d584ff13ca))) (q (q (w 0x13412e88ad02b6 0xf9420a800b009e 0x8541108dfd0c46 0x1cc43de873f0e96) (w 0x20c3a1870f0e26 0x143c27885d30e82 0x2fa436f43ab8a5a 0x283445982b30c6e)) (q (w 0x13c44e8af104ba 0x188c1f284150bd6 0x88431286b71bfa 0x27544eb89d9042a) (w 0xaf43c7878d0e96 0x26240418b390e86 0xae4296852f0756 0xae6420850f09e2)))) (q (q (q (w 0x26544c986b72151 0xeae4cc8989131e 0x203227fc7411081 0xfac7fd84210d6a) (w 0x1c8c6d486871326 0x26641df83350e62 0x2bc441e889511c2 0x13f442a885b15aa)) (q (w 0x1e644c484dd077e 0x1c4c18480e12132 0x22545c18da88ba7 0x13f456a88e110b6) (w 0x26244cc84dd077e 0x38484c83350ba6 0x210427f87130612 0x263c7aa8af48ba7))) (q (q (w 0xefc27e88551422 0x26442e9898909ba 0x13fc389830901c2 0x35f410d44ff9082) (w 0x16042b78d8c8ba7 0x49406780ed111e 0x217c65786370fba 0x137448a89930c4a)) (q (w 0x1cc43918215077e 0x13fc42087411332 0x13fe4c889890572 0x1c345838c390285) (w 0x1cbc48a83bf1792 0x1e3c5bd899307d6 0x18561ba86948287 0x425a31bc0e11872))))))) (q (q (q (q (q (q (w 0x215442d8af1107a 0x265431b8ebb09fa 0x1cbc31283eb0286 0x13743c78b7b1326) (w 0x5143164143877e 0x2bd432390a10532 0x1cb42e1903b132a 0x137448a8143131e)) (q (w 0x13fc15c8841077e 0x2d520a1c9911312 0xa66320863f0056 0x13fe38787130612) (w 0x50c316c2230e82 0x3afa0a1c84109e2 0xc241308215111e 0x137407080e501da))) (q (q (w 0x1ec066800c84c3 0xf1421987b100de 0x2eac75d81a70772 0xf941f983f104c2) (w 0x20cc31287470d6e 0x26644c889951706 0x1c8c48a8993048e 0x1e743c784dd0572)) (q (w 0x34443a087130e86 0x69e42081431672 0x10f4130c3e30861 0x14f41518f851c26) (w 0x1bc11f8d15080a 0xf8e15c89148547 0x30345d5843911c1 0x264426e89951706)))) (q (q (q (w 0x18de2e187470aee 0x289c6e083831d39 0x21ec09281210676 0x379472e8b8910fa) (w 0x15dc39684dd03c2 0x344a19dc5c30e8e 0x1a560708c3906ce 0x3e6c14d87b51179)) (q (w 0x2b4c42a81210d2e 0x13ec6328bab03ae 0x264c31286950c9a 0x261c3cd873d16f6) (w 0x1d1c2e186370676 0x26644c8898f0aee 0x29fa090c72d09ba 0x18de183830d05da))) (q (q (w 0xae4090437186e2 0x4861f181a71082 0x3972326c2d30fd9 0x40f486f4695839a) (w 0xa8c4ca87b71326 0x341478bc90062 0x280455683711a26 0x91c2788c3906ea)) (q (w 0x10e447788a301c2 0x3b44c785c30e7f 0xa8a3eec72d01ca 0x3e623f6c7311792) (w 0x3f3421887f507ca 0x18146c783b90922 0x299c450887b09fa 0x203643088651422))))) (q (q (q (q (w 0x86434d90d51d19 0x13f45658ebb10aa 0x3e247508813078a 0x170c3968575101a) (w 0x18940f084dd208a 0x1bc3f689931c16 0x2804556800d0062 0x26442f1893106ea)) (q (w 0x1d5c12384dd09e2 0x1f744c781e10b86 0x8540708c088433 0x344c31287771d9e) (w 0xda44eb870d2132 0x28e44d08b7b0e7a 0x3b439f469b93aa 0x3b62e1872d01ca))) (q (q (w 0xebc0e1837f2061 0x1de416f8a910ace 0x1e4439e870d08c6 0x1a6c076898706d2) (w 0x69c1f181210432 0x21040a182b909ba 0x18fc1e78f4e81db 0x1c3c84c86410243)) (q (w 0x69e11187411a22 0xc2210cc68f0d21 0x26621f1c22311ca 0x24540d3898f0676) (w 0x238407f87f88677 0x1ec56a800d0e8e 0x15dc43c84fb00de 0x88c494891f122e)))) (q (q (q (w 0x1a461f180e1034e 0x21e45008aad1bc5 0x15e44d58d91128a 0x77c84f469b8aee) (w 0x299c47d85c310fa 0x261c43c84fb0102 0x1a6c07084dd1332 0x1a440d383e3131e)) (q (w 0x50c15c84dd0676 0x1d0a19dc0ed1082 0x235400643e38f1e 0x3407f89308d23) (w 0x23c0458e868d37 0x1f9c53381890a02 0x3974443887d024a 0x23ec39685c31d9a))) (q (q (w 0xcd42bc81e109ba 0x46c06682ef060a 0x384278869b02fe 0x341b490908117) (w 0x263c348808b130e 0x1ec04083e3122a 0x88c19d82bd00de 0x50c20b80ed0c56)) (q (w 0x2452045c2b91082 0x22e15c808b0a66 0x1a52047cc9109f1 0x1c0481140ed8b8a) (w 0x22e04589708287 0x1f620c4cd111329 0x32847bd42b9896e 0xf3c322433b8906)))))) (q (q (q (q (q (w 0x18a478544838d42 0x185608386148d2b 0x1cfe76b84b90531 0x1ee2047c3bf011d) (w 0x110a3ecc26b174e 0x1d9a3eec5910b42 0x33542c28ad511c2 0x3742f980d08ecf)) (q (w 0x1d9c07082ff18b2 0x235c51384dd0d12 0x58a068c3471946 0x41bc17383290006) (w 0xad41cd86b72056 0x124437086db0576 0x16ec40486190fc6 0x137428c8a051b66))) (q (q (w 0x162c0358b348007 0x47c0ad88bb02ae 0x17cc61387cd0006 0x13740458767068e) (w 0x13f42b3856f077e 0x1a240688c8f1756 0x289c50888e309ba 0x2ee446e8a7311ae)) (q (w 0x22c1a38ca311be 0x34615a821a8007 0xe3a380031329 0x1e640018f9d0115) (w 0x11f420a40038e5a 0x26620b1c433086e 0xe4c888410006 0x1adc522851114c1)))) (q (q (q (w 0xacc370421b8e5a 0xa421b90410922 0x293c838800d0056 0x197c48a808303e6) (w 0x309c10d89491326 0x237c5788a271772 0x26545c18ca311ae 0x14cc17987471312)) (q (w 0x86e3cc83470a5e 0x266215ac04d0019 0x210400189910436 0xf5432240038116) (w 0x3b14006421b844a 0xb9e0f68131025a 0x252461589311f3a 0x13743a388d91312))) (q (q (w 0x24c217fc11f0116 0xb9c194c0e10c3a 0x25247ce81f30d32 0x47c04584dd11b2) (w 0x108a173c2ff082e 0x3dc40ff80f9020a 0xbfe3a38c2b1262 0x3e0477381ff0651)) (q (w 0x22c26e82ff1312 0x2664173808b1f3a 0xbfe387864085cf 0x313a194c22507aa) (w 0x12c248825d0566 0x41c41f2800d086a 0x24c45a381ff0a3a 0x17546138ce111d6))))) (q (q (q (q (w 0x2bd435b8a2f1292 0x1cb408f84dd132a 0x262419489990106 0x14cc48a852f0e82) (w 0x144667489488847 0x160c7c081ff1332 0x14cc48a852f1312 0xb9c4cb87990846)) (q (w 0x12b2001c0010006 0x2dd450242e783c6 0x108e2bb85c31652 0x12b64c48c251261) (w 0xe446e8f010f65 0x13741cc88f11652 0x2eea28cc577068e 0x1464211451d9072))) (q (q (w 0xa745534423868e 0x162e07985e28a33 0x281230ec4dd1d29 0x3f348309049106e) (w 0x3a407a8fa10f62 0xc4c7465f8aea 0x1ece14f82448ecf 0x22c211c3110845)) (q (w 0x1d9e4cc87670e5a 0x1d9c3e6c52d131d 0xe9c0de40038006 0x1e744c341bd85a2) (w 0xc3b3c841131e 0xe9c0b4819a8fc7 0xbcc5d147ed85a2 0x16042b78aa68ff3)))) (q (q (q (w 0x203619a8d429013 0x23bc419c7611406 0x70c43088671426 0x1e8472e8a0505be) (w 0x137439687470b86 0x27c42bb89a90be6 0x1f8c0008003023e 0x20e60708156906f)) (q (w 0x2b5451388e11065 0x55c07084fb10aa 0x250a419c74709ba 0x20cc0e181fd1cd6) (w 0x17cc3d085c305be 0x22c49389f10aee 0x400189a90fc6 0x70c1d64833906e))) (q (q (w 0x1d846f2837f066a 0x1d1c2e18a0305be 0x289c4d485f30f42 0x2384533887d10aa) (w 0x15dc07784fb15aa 0x22c41984dd13e2 0x1cb43f180010006 0x20de00189869067)) (q (w 0x1d1c32d86d70eb9 0x21844338a1311de 0x305242dca0514aa 0x20d242fc153149e) (w 0x2f747cd90130d76 0x25341d281d10252 0x15dc26e8a4f10be 0x1b5c5d548358e8e)))))))) (q (q (q (q (q (q (q (w 0x15dc26e87470cb6 0x299c513887d0bfa 0x216a443c4fb10aa 0x265408f85770b86) (w 0x1f8c41988370f36 0x1294255885e90b7 0x397452a80e10386 0x217e2bb84dd18ca)) (q (w 0x17cc20b8b390755 0x15dc26e88868757 0x3cc07084ac910f 0x20d40fe8930912f) (w 0x3a407980f5112e 0x217c1d5888701c2 0x20dc3cd808b0b86 0x216c48a87e31066))) (q (q (w 0x20cc41b879b132a 0x1c0423d43ab9332 0x42ec1f589f708f7 0x221a41ac6b70b86) (w 0x12ac303485b8b86 0x216c4ca485f83be 0x1e6c1d5899901de 0x20cc3f1808b106e)) (q (w 0x14b43b343ab8e5a 0x449a001c0030756 0xeae263913d161a 0x18823b3c4b720d1) (w 0x3e0c75c47e38986 0x210400187429067 0x20de39789928007 0x2a9a443cc31131d)))) (q (q (q (w 0x8541814897842e 0x236625586de913b 0x10fc2cc809d0fd9 0x5a4544848b0bd2) (w 0xb4416e83a3037a 0x7f4871836f2266 0x166605780c8837b 0x10822f4c3111351)) (q (w 0x197e32f8427006a 0x40223f6c2fd11e1 0x39141b6835d1482 0x1c5478548e583e2) (w 0xe1473c49a99c92 0x28ae1608a2a93bb 0x2c841b782c5157d 0x29363c7898e9473))) (q (q (w 0x170c52ac0031082 0x29ee0f18b8e94bb 0x28bc85585670365 0x1f40f78ef9095a) (w 0x23ec48a89311292 0xbf4478899514f6 0x295400188410f1a 0x21ec04580f301c2)) (q (w 0x1cb452e8a051422 0x42ac27b865e94ff 0x4554527899b094a 0x29fc48b89a71266) (w 0x2194508883d10f6 0x21043c68791140a 0x1cb452e8a550006 0x197e04580f301c2))))) (q (q (q (q (w 0x3844a48ef911f5 0x284443d8a7b023e 0x1cb478080390a26 0x26543f6913509ba) (w 0xc420878d05e6 0x197c0458a5d14aa 0xc4208791130e 0xc5e688408cbf)) (q (w 0x1e2424b85188fdb 0x21b46b983430356 0x1cb40e988f1070a 0x28bc08281b28a33) (w 0x20d457a41b380fa 0x6cc41acf811312 0x24c44a488fb15ca 0x1fb453d8519122a))) (q (q (w 0x15e42b380031082 0x295463285690aea 0x284443d88690fd2 0x2974502886711de) (w 0x197c04584dd0e5a 0xc4208791130e 0xf1434e80d08a33 0x351c24b87bb0ffe)) (q (w 0x21ec45984fd0c0a 0xcdc2ba8e8d10aa 0x49c8228d5b0686 0x74c47883850252) (w 0xc3ab808b09ba 0x3463968a5d14aa 0x12ac16083e714f5 0x25240f38834866f)))) (q (q (q (w 0x265406889151262 0x1e3404584dd0b16 0x1cb452a80031082 0x261c28c811f0cbe) (w 0xc4400188410f22 0x301400140d18116 0x2102001c84101a2 0x144a068c0030e86)) (q (w 0x1adc1f58b4b08f6 0x2dec4c943438e5a 0xe0c15d8c00878b 0x854320447b8702) (w 0x1b6c44086048a33 0x1fb652083b08cbf 0xed437a82ad1979 0x17f40e18491076e))) (q (q (w 0x16dc1d848359c16 0x21a60f588850b6f 0x16de0fc85b7076d 0x33f2436c2a1157d) (w 0x35447f34881894e 0x44644af4a5591f6 0x29ee1b4897094bb 0x1d0a53fcd1312e1)) (q (w 0x43f43bc4a89980a 0x3ab4433856711de 0x3fe2551c72d140a 0x36641d74ab58e5e) (w 0xda47cb4abb8eee 0x2b2631e863f06da 0x1d0a565c66d1329 0x1b1437a4ad38f22)))))) (q (q (q (q (q (w 0xf7c1b68ff295c3 0x18f431f802d1f2e 0x2102572c6290d3e 0x41c6714b079512) (w 0xf3c8284b0f83fa 0x2a244cb4b358c7a 0x1af435d81429513 0x50e6b987890f0e)) (q (w 0x325aac06d02a5 0x40948374b5d845a 0x17f42508ea50db2 0xe45088a2710fa) (w 0x207c632885514ce 0x1cb426e80f316f2 0x28e240fc5790b86 0x1a7c59a4a398b4a))) (q (q (w 0x8b43204b358c52 0xa8c0064b7587aa 0x3fcc1ef4b9381f6 0x1bda5d7c22d172b) (w 0x37a41e784430966 0x27525e0c63d0ea2 0x257a5e6c9670cfa 0x2cd45e64bd3862e)) (q (w 0x2cd61db8b210416 0x258a172c2e51cc9 0x2f4c5444bcd96ca 0x24c45c0894897bf) (w 0x263c26e85c31703 0x239459083b70416 0x1a7c1194be585be 0x1b1c12c90530dde)))) (q (q (q (w 0xdb41ae8cbd174e 0x2f9617982df17ca 0x2c5c818811f1071 0x2afc25581d10ace) (w 0xdfc16e82c511f6 0xec41db89951292 0x7f45c0483991ca 0x170c26e88e51072)) (q (w 0x2afe04189889073 0x41c46508a390239 0x13c44c786991f02 0x20c47282f30a1e) (w 0x1a64105898e8d33 0x2f7c5f288391312 0x97234cca89122a 0x2e9c55f8839951a))) (q (q (w 0x2f7c34c836d06ba 0x1c545e04699922a 0x28e634f8cd91baa 0x275234cc6991325) (w 0x248255fc9d90cee 0x24644888a390cfa 0x25f433e895c9783 0x32cc23987f697bf)) (q (w 0x299c51387891a8a 0x21f443d8039019e 0x39743008bdd1c16 0x1fde39484dd0b86) (w 0x1fdc1058b351361 0x37a42b383af06fe 0x34c45428d3f0386 0x25d259ac4f117be))))) (q (q (q (q (w 0x28e431f863d175e 0x2f0459a86290d3e 0x1a645448b0709e2 0x2604340895c966b) (w 0x2654340895e9783 0x2cd65448b07166a 0x1a7c6f486c70ddd 0xda45ef8bc1197a)) (q (w 0x2a245838b3506ba 0x457c6314b358d32 0x2f063fb85670af2 0x110c3a98591156d) (w 0x2c4c36286c704d6 0x247c2638feb19ee 0x70c48c8d151782 0xb7c1d7837f1522))) (q (q (w 0x544453800c9783 0x318c1fb810b01f6 0x13c43fb85670af2 0xc1a453c1c30eae) (w 0xbb40068bdf81f6 0x3e3412f83910442 0x229c4d880831a2a 0xdfc5e0911f11ca)) (q (w 0x2a244b88a91075e 0x2cd416f86d50d32 0x2f061118694914f 0x2cd434c8971114e) (w 0x2a345d38258914f 0x18a47ea82230ca6 0x25c45f4ccbb17cb 0x2cd434c8a89114e)))) (q (q (q (w 0x20c41c48a7960e 0xda45d3891312ea 0x2cd4453836d06ba 0x28e44f348a78d32) (w 0x1fda59acdd30d02 0x15e40e582df1b92 0x22d44eb89571976 0x2cd44b5884911ca)) (q (w 0x25fc5878369127e 0x2c1c4538923136a 0x2eba34cc6991512 0x2b9431f863d06d2) (w 0x25b44b486290d3e 0x2e5431e48a79d02 0x18a4785869f044a 0x17545c089d492d7))) (q (q (w 0x2c841db8d1b0416 0xb7c4b5892111ca 0x2b964ca84dd09e2 0x70c1bf85790fed) (w 0x2a441d789d5127a 0x25f44908849161e 0x25ae27882df12d6 0x25ac4c08be52019)) (q (w 0x1204268496b95ca 0x1bbc105820708ae 0x1a7c55283b70dee 0x3e9449189df05be) (w 0x19fc33d88a712d6 0x25ae27884170d0a 0x11f44908f0f081d 0x1bd4377905b0d3e))))))) (q (q (q (q (q (q (w 0x2e9c16f8cbd0d8e 0x2654207c35d06da 0x229c4b589930a1e 0x105c342867f0cf6) (w 0x2a2458384f10d32 0x257c3408d948d33 0x25ae34c8a89160e 0x2b961ea82251e79)) (q (w 0x39720dec1310379 0x74431d811f1efe 0x1c3447d843100a2 0x252470986d1091a) (w 0x14f432e82dd058a 0x101411f8d15037a 0x1e5c3ca850f1ec2 0x2dca028c0830c52))) (q (q (w 0x66443085670eda 0x55c08f80d91a46 0x320dec4dd01f2 0x170c0de8ae500a2) (w 0x7f4314872909ba 0x1e5c4c7881f1262 0x1d5c65d8d971312 0xc1a028c9710f2a)) (q (w 0x6f68068d2f1726 0xbb43b6cba71071 0x40340418b11037a 0x13c448a805117ca) (w 0x25ac34c87951512 0x207c4894051960e 0x6f6492891f121a 0x26c44ba881f1269)))) (q (q (q (w 0x9740de8083136e 0xd741b78369174e 0x264c028836d074e 0x1e5c3ca8b0712d6) (w 0x21f42fe40518d32 0x14433f8d94837b 0x1465838a890d32 0x437a34cc0830ed9)) (q (w 0x24823b6caf1144e 0x207e48c89251472 0x258c4b68a3912d1 0x414422b86f692d7) (w 0x82c4c8869f154a 0x13c416f8b21076e 0x365c40f896b132a 0x4339866b0cca))) (q (q (w 0x25ae02887571512 0x2b9641c82a90ddd 0x2a340418cbd0d3e 0x24b44a083f7127a) (w 0x24b61b7835d0eae 0x15e45bc8a691069 0x20d607984dd0b86 0x258c4b4904f12cd)) (q (w 0x1bbc34f89d494d3 0x20c41c82a919ee 0x37a441a8a691312 0x41ae8cbd13f6) (w 0x25ac3238915125a 0x4332866b0ce6 0x2b9241ac0511512 0x26140418cbd151a))))) (q (q (q (q (w 0x25d4489895d1302 0xda41ae8757106a 0x1994335867312d6 0x365c0288a890002) (w 0x1d5c54480010cd6 0x19c4000435d80a2 0x1441ae8a89106b 0xbe617c865c80a3)) (q (w 0x26244ca8a391321 0x24b618c897086bb 0xecc2638b131481 0xb7c465898f1292) (w 0x318c2b387f692bb 0x1ee44c947f786fe 0x1d4c52083911016 0x2adc1b9870d0e2a))) (q (q (w 0x1fdc0708e0b0ace 0xebc54881c309ba 0x19941ae47f785be 0x2654000895f0fee) (w 0x1ee467b89d68fef 0xbb4135880b055a 0xc1c0f2821d0e3a 0x3ac6318d13061a)) (q (w 0x79616f83af01c2 0x2a8a4b5c1231195 0x79468f898f2212 0x25ac000862b0cca) (w 0x43ec1ae8a9105be 0x2654190892d0fee 0x257c5f489fa83cb 0x1fde36a892d06bb)))) (q (q (q (w 0x79619081e50002 0xc844af895d1311 0x25760f285c30baa 0x25b44ec85b712b1) (w 0x170c2ea832112ba 0xc8400087f703ca 0x24b20f2c0511512 0x2a2402881e506d2)) (q (w 0x2a24496805083cb 0x278433589de8b6f 0x16dc190835c8fef 0x1e54544800100a2) (w 0x1b1c65e405183ca 0x37546f441e58dde 0x1cfe111873e86bb 0x105c27888a71322))) (q (q (w 0x19ec33f868506d2 0x1cfc4b648a78002 0x19fc4538795201a 0xda454480010d0a) (w 0x14420b84f10b6e 0xf3c5b64051930e 0x229e2598ae08b6f 0x9aa4aec31b00a1)) (q (w 0xb3c623496d8d4e 0x2a8e187805094d3 0x1bb2570c669221d 0x75449d4ae58d92) (w 0x257c551897083ab 0x2c1e6428ebe9547 0x287a587c3851291 0x38d43ee861b191a)))))) (q (q (q (q (q (w 0x2cd622c88c0943f 0x1dd25b6c72f19f1 0x1d143ba4b35966a 0x2e060828bd096e7) (w 0xa2a5c9c40b0cb9 0x1ccc71c428b88ce 0x2e5639a8da288cf 0x40921b1c17f06c5)) (q (w 0x19e41de4baf8e5a 0x2f463c98fea877b 0x413a5f4c72514e1 0x1cbc7fd4c058f26) (w 0x304e3358c889813 0xe5a581c72b1605 0x1cac86143978cc6 0x1fae29787ea982b))) (q (q (w 0x3b420d3c3e3034d 0x178485b4c1d8b96 0x446088895e983f 0x5ea2f1c52d0bc5) (w 0x7c4722417b8016 0x1876296861c984b 0x3bba3b6c72b0ed9 0x1ca465c4c05980a)) (q (w 0x2a4e0f38a92985f 0x5a2621c66d2175 0xdd454a416983d6 0xd0e3368342952b) (w 0x3b215cc7930571 0x198c58340ed8a72 0x92e333824a960f 0x6ca05dc7810175)))) (q (q (q (w 0x404480a41b383d2 0x311e3968e8c8f03 0x2ab2627cd352001 0x1c7c2834c5986ea) (w 0xdd408a85ab060e 0x30263338c0898e7 0x3fc2326c1e90c99 0x11040bd4c75877e)) (q (w 0x31e60fc911a82f7 0x1192642c0f91961 0x48c076446583d6 0x2ece33b8bb281db) (w 0x13f2398c7311791 0xf942164c89877e 0x323e7fa8bc89917 0x24c40ee85791c15))) (q (q (w 0x257448a874115a2 0x446402884dd0b86 0x2bd24aec95f1546 0x13744c785c30686) (w 0x19d44f34c91932a 0x1d4c4b64ca78d06 0x1bd24b6c7790efa 0x142657c4b30d92)) (q (w 0x56a658c9710622 0x3a4a659c1e7145e 0x220c27e8b670faa 0x23ac4778a67168e) (w 0x32cc4a48e7b11d2 0x265433189910652 0x1d04041878d1326 0x1d0c49880d11672))))) (q (q (q (q (w 0x13742c58989122a 0x263c4b88cb100a2 0x382a194c95d07c6 0x1e345e4870d1c1a) (w 0x26542c5c5c309ba 0x1bc15e82a28fab 0xdd462c8a01001a 0xa8c2f189308547)) (q (w 0x162e2c5805109e2 0x1bc03d869b0d21 0x382c4c88579057a 0x162c4c9808b0cc6) (w 0x170c17984dd0faa 0x26244c7805103c2 0x198c045458b87c6 0x2bd44c889950d23))) (q (q (w 0xbcc48a903b116a 0x2574194858b1312 0x162e1118f0a8653 0x2bd234dc66313a9) (w 0x3443ead03b1596 0xca64ae83291597 0x292a4aec5d513b9 0x247a4eec7510b22)) (q (w 0x1f341944a4b87c6 0x1a6c045432987c6 0x20c4eb89d9057a 0x292c4c482f307c6) (w 0x265a34dcb392076 0x1b421a43298652 0x3ebc45586c29497 0x6ee0b581ba8d87)))) (q (q (q (w 0x243219dc33b224d 0x142455c1dd03c2 0x14b448f4b67978e 0x2d9c48a4bc78a66) (w 0x254472d4b67978e 0x39725e3c4dd0a1e 0x47c0e181fb17c2 0x23ec03f815902ba)) (q (w 0x265433786b7066e 0x20dc26e895f1326 0x40ec59c80e10b86 0x2d9c194898f00a2) (w 0x14bc4d847cd8f9a 0x18545f04cb18a5a 0x26445a2867518ea 0x257c26e89891326))) (q (q (w 0x13c43c68731191e 0x32444c446159962 0x2a8c4c786151962 0x18565b387cd1962) (w 0x276c2968ce500a1 0x2a1230ac61512de 0x28bc0ab473186c2 0x2a8e07989308f9b)) (q (w 0x420c30a4b6792e2 0x31d689a83288c2b 0x26540fd9157178d 0x3cc4c78b67095a) (w 0x70c3a1878d082e 0x20c0ac811f149e 0x31d419480e10c2a 0x323c4c844ad92e2))))))))) (q (q (q (q (q (q (q (q (w 0x3441a18667132a 0x13c41e2898f0b86 0x12b44c44bc789ba 0xf8c30a80d10faa) (w 0x14b45268742895b 0xdd468944ad895a 0x1f560708bc91872 0x264c11186911321)) (q (w 0x30e41ba82a3061a 0x13c44c487d5132a 0x12b4179832901c2 0xa8e30a8acb0c2a) (w 0x884311908d1bf9 0x20c45a81590e96 0x13c428789891672 0x12b419480e10c2a))) (q (q (w 0x19e44ca42a38546 0x26445e3878d01a2 0xa8c27884170c5a 0x3461f18615095a) (w 0x14cc296852f0d35 0x265c30a84ad01a2 0xa8e5ad863681a3 0x248a194c88b12c5)) (q (w 0x10e2256c9110ce6 0x19ec4b446158b86 0x2f32194c88b0652 0x2642311cb651d22) (w 0x32316c95f0cfa 0x27cc028469b880a 0x15923a5c0d10a62 0x19944bf47d582e6)))) (q (q (q (w 0x7cc1d5491192fa 0x14c457f805092c7 0x1924289496981a2 0x3e34083837092fb) (w 0x2484332892292ff 0x24c4041897e949b 0x42f191451a3e 0x1444b4874b131e)) (q (w 0x347a2f1c0d10a62 0x45141518f8d0106 0x1444b4874b0002 0x25fe07080d10a62) (w 0x2b2e0418f8d0545 0x481b897f0bc5 0x1d6c8a245e381a2 0x34429880510bc6))) (q (q (w 0x9aa2f1c9690e96 0x26d24bfcb5b1abe 0x277a5e3c67b0cca 0x2f1e5e389b30ce2) (w 0x344298914500a1 0x110c1fe913c9793 0x2f362c885a11a3e 0x1b1c7c6906920b5)) (q (w 0x33dc3b34c7584d2 0x1b1c7c6905b0dea 0xdcc4bf82690592 0x178c3c9850f179a) (w 0x43a58bc912d2 0x258c19d476781a2 0x1d9c5e3433b8f26 0x13c42878bc90676))))) (q (q (q (q (w 0x178c3a580d10002 0x336415c84428677 0x3c2c2c885a10e2a 0x1e4c19d82231352) (w 0xae63a589690bc6 0x1de219dcd250fed 0x32ec00045e38e2a 0x1fde06882b90ecf)) (q (w 0x451200bc313002d 0xaf401183df0106 0x13c4314914b16de 0x88c068853100a2) (w 0x258e3a587f712d2 0x2dbe4928083136d 0x19ac4da80831245 0x14415e831f16de))) (q (q (w 0x25a43fb874b0a62 0x34415c80011f4a 0x19ac4da405192c6 0xf9c30240d1936e) (w 0xf9e2d58ee08573 0x14323a5c6c70de9 0xf745f787f78052 0x3694381904a92c7)) (q (w 0x1b5c87f446b88d6 0x44c0ce49698d0e 0x18a459f41138122 0x6fc23f80c896df) (w 0x21b41db4bc9815e 0xa14119486d8762 0x110a5e6c25920a6 0x32462ca8c8f8b4e)))) (q (q (q (w 0x10da150c2a104d5 0x1e445bd4cb5897a 0x26725bdcba3132e 0x8945f74cb98626) (w 0x1d342ae4cc18c52 0x1ff22aec5cd09c6 0xf8219ec33d069e 0x24b45bd434f88aa)) (q (w 0x4045f9492d922a 0x2fce33f86da96f7 0x3202439c43d10e5 0xf5c2214c818a7e) (w 0x17a618c85e8999b 0x29d45fd84731b6d 0x21b266ac72d0a2a 0x20ac1e54ce5840a))) (q (q (w 0x145c14d8a088797 0x20ae3968cd514ea 0x33561b7879719c9 0x20aa58ac72d1629) (w 0x145a415ca11144e 0x2fea672c5cd09c6 0x2a9a094c7b10252 0x17544a54ce98afa)) (q (w 0x21b2679c5bb1e52 0x82c4c3486d8f2e 0x3ddc31d8f3699f3 0x1d4427489dd0eea) (w 0x21b47008cbd0be2 0x44410587971e52 0x16744af8aff130e 0x143c4c78cff132e)))))) (q (q (q (q (q (w 0x21ac72c4cfd925a 0x167454b86211c02 0xc4c4c34d138f26 0x265c689820b1a4b) (w 0x35164c78cfd125a 0x260c6898aff15b1 0x24b467e8d4512f6 0x2b661f08f769307)) (q (w 0x31a24c1cb391305 0xa9465e4c698d0e 0x3baa67ec3b5076e 0x351634f83d11ed6) (w 0x352e2ca84e90a09 0x40da6a8c0fd0019 0x20c58f4d5d95fa 0x1bbc34f8bcc9abf))) (q (q (w 0x158c0df46ef974e 0x6de0568bc9036e 0x178c4bf870d2249 0x158e1b48ab706e6) (w 0x1c645e4c21d0609 0xb7c53b8abb1482 0x10c0624abb86d2 0x99413383909ae3)) (q (w 0x261c1a289309af3 0x363670b85049aff 0x3ba26c8c71519b1 0x1d446664d958b56) (w 0x110a193ce4f064e 0x82c6894d998b2a 0x368e29d89b09b3f 0x44726d9c7170a09)))) (q (q (q (w 0x370648f8db7821e 0x1c5c1b48d2d1b35 0x35841844d2d956e 0x393438f86a51686) (w 0x28862ce8ca91442 0x9aa4b6ccbd12d9 0x1d4c32982c71eae 0x32f2163c69f0e2a)) (q (w 0x391a329c2df1eae 0xaa42ce8751179a 0x14ec48c4b438be2 0x211c0064bcd8a7e) (w 0x8cc274850701fa 0x211e0f990650be2 0x393438f8c7b07c1 0x35862ce8a49021e))) (q (q (w 0x104e2478d710825 0x2b662ce8ec315b1 0x110421e80b10825 0x104e16383268163) (w 0x18844ee8f450885 0x38024eec59d0416 0x102c3304d718416 0x342205c6cb0482)) (q (w 0x1c6418240d19f4a 0x1b2e1b48ab70446 0x4626cdc4b10c2d 0x35c44ee4dc381aa) (w 0x1abc75b49dd8b3a 0x230438c83691792 0x12f430b48c18b3a 0x2b6638b8ad89793))))) (q (q (q (q (w 0x329c4db866f1369 0x329e1b9897e936f 0xeaa6b8c2cd1979 0x14dc6d143ab8416) (w 0xecc5bb8d949b47 0x23ec10380bd1262 0x3c7c69843b39b6a 0x36560878d2d16ef)) (q (w 0x1df438b81171b19 0x34b61b48ab71a5a 0x24c26c6cd95130d 0x2ddc6964dc983ae) (w 0x2ddc190891696ef 0x231c50689711b1a 0x19f439c88cf1106 0x368c5e985c312be))) (q (q (w 0x181a5bbc98f0e52 0x2dda696c49b0afa 0x38fa5bbc99113e6 0x3636283815509d6) (w 0x1666171807f0b31 0x25226c6d0651b19 0xece36a83b30396 0x25b26e9c1d71255)) (q (w 0x36544874de39922 0x28bc6c64de5928e 0xe3c1da4d8da0ca 0x37b60f8896d059a) (w 0x251c6f28fed1ba5 0x76c2cc88f89ba7 0x17f449784430922 0x159c2d585950b4e)))) (q (q (q (w 0x16660e18d951bda 0xeca2d3cd9512e1 0x73448a8dd303a2 0xda469f43b39ba6) (w 0x18042b385a71a06 0x34c42cc89128b4f 0x261c2d381c30766 0x220c2e18bd30642)) (q (w 0x23144678a0d144e 0x257c33e8739118e 0x26445bb87290e6e 0x79c6c643b3931e) (w 0x11ae394846a8b33 0x169e08485ab1b19 0x7744908955127a 0x244e0e181e103a6))) (q (q (w 0x25ea1d9c9f30765 0x14fc48f8bd31b6e 0x26825bbc3b30a6e 0xecc29b8b7713e6) (w 0x31c1438e2e8767 0x2a9438a8ac8850f 0x33fa564c69f1c9e 0x2dde4af873706d2)) (q (w 0xebc300837f0b59 0x340e67f895e8b5b 0x1c646818e291229 0x257c1908b7719b2) (w 0x1cdc4af88c90e6e 0xb3c13543b38766 0x2dde39b8cfe859f 0xda44644d0392be))))))) (q (q (q (q (q (q (w 0x34c639b895f1a06 0x363648681db11e5 0x35be73c8d6f14c1 0xd0a6cac1cb0179) (w 0x37d21a1cc430e06 0x295434384ab057e 0x1c6417685670eee 0x2ddc0878e2918c6)) (q (w 0x24544ca86810b86 0x34c41d9895f0642 0xece6d98778857f 0x338a205c40b0885) (w 0x24540e18cff153e 0xafc5e9895f0642 0x258215fc73700a2 0xafe39b82bf1192))) (q (q (w 0xafa4b0c2350ed9 0x37044d042bf93e6 0x2f4c18e832112f6 0x2a2a15fc2bf12ce) (w 0x7f47ef8eed0e2e 0x259e1b785ab0212 0x49e5fd81270251 0x25c2094d0390b19)) (q (w 0x15f42fe458d821e 0xfc4522497b8942 0x11ac3024a558d72 0x23145138a110a6e) (w 0x25d2235c8cf1106 0x16664a3892f0b32 0x1db473c82971add 0x1ad43784b77944e)))) (q (q (q (w 0x145c01c906e9887 0x361c28a4cff8a26 0x34c65b683eb0e0e 0x25644a081e70b4d) (w 0x1d5c36a8d968b4f 0x27ce4f985f3057e 0x292483588831e3d 0x38a439c871f119e)) (q (w 0x1cdc3d38d0306d2 0x17cc15f85370e52 0x257c190891513e6 0x1a044ca42bf8b86) (w 0xafe4af89f3057e 0x159c37a86c712d9 0x1e5430286010922 0x18042b68d4693e7))) (q (q (w 0x32f41d64d038c0a 0xedc68083b49a8f 0xb7403e82070192 0x220c5c788fa9adf) (w 0x23944a44b8f919e 0x94a6cac3931b2a 0x70c4728d951e86 0x56c022800c91cb)) (q (w 0x36564c4906520e2 0xb7403e81b71a8d 0x56c0868a2e836f 0x72c0418a4f1292) (w 0x351e0e189311312 0x3be2698cd311325 0x20aa6d9c8fb153e 0x36cc08f8a2f001e))))) (q (q (q (q (w 0x3be2415c6d51292 0x1e5479841b38366 0x26042d58a949b67 0x1e544724db79282) (w 0x23963ca82df1642 0x54c11f80d90279 0x23ec4c9807d0a7a 0x37060e1819f03a2)) (q (w 0x266c6e9c3d11ee9 0x268a6f2c69f1b66 0x35bc47d4ded81b6 0x265425384910f2a) (w 0x233c4418605130e 0x14dc39487391cc6 0x3e346984df5857e 0x10ec03e82a30fea))) (q (q (w 0x14447d8971153e 0x34c65788a11048e 0x37d418982bf0e52 0x18142538493205a) (w 0x231439c4e098a6e 0x14dc3948e091c1b 0x15647d88e0c9c13 0x18046fa87291c12)) (q (w 0x2db441545598a6e 0x1445088d3109c6 0x129c4ca85591c1a 0x181481684a50926) (w 0xc4c15f85370e52 0x14dc3948e691bea 0x36c4b3892e8ab3 0x25cc63989329057)))) (q (q (q (w 0x23944c3482b9056 0x28bc0078bfa925f 0x9b4623400f823e 0x6dc1bf8a411412) (w 0x252423c8845001e 0x289c508850f11f6 0x251c0d988f8801f 0x25dc49885ab18e6)) (q (w 0x6ce0ee81e30626 0xafc2ac81d3125d 0x1ad46e041b7932a 0x261c1b788570332) (w 0x4247fe83e507d6 0x6dc25289310b56 0x23144668a271772 0x143c0e981cb0e72))) (q (q (w 0x70c15f85370e52 0x23944ca41b78ab2 0x25ec2b6800e84db 0x17f40e185f303b6) (w 0x99404d400f894a 0x6644a4816914a2 0x3c498810906de 0x9b425285fd0ace)) (q (w 0x23144678883130e 0xafc29b87290e72 0x6cc0db85590386 0xafc0288559036e) (w 0x25d406d899a801f 0x419411987ca8137 0x25b413289890106 0x365406441698f2a)))))) (q (q (q (q (q (w 0x20c47d820705ba 0x5a44ca84ab1312 0x1244179800f057e 0x220c30085670c0a) (w 0x14dc3948739119e 0x374c4c441b3930e 0x220c30284910366 0x20aa0d9c739119e)) (q (w 0x36c0b489951a06 0x261c30085670be6 0x1ca439c88cf1106 0xc8c408800f0a6e) (w 0x5a609f82bf048e 0x5a40dbc2bd12e1 0xafc2f9809b0106 0x14dc39481b3001e))) (q (q (w 0x26220b4c00f057e 0x47c61741b3801e 0x43c524815909b6 0xafc0d9808315fe) (w 0x39a47d4416982d2 0x14dc39481690ace 0x293c0848d4682d3 0x3c0b489890386)) (q (w 0x1c6c2db400f857e 0x25d4639893482d3 0x3e2e1800e8367 0x2452136c7951575) (w 0xf442184323801e 0x25c418c83228ab3 0x16de11c8db08adb 0x1a94221877f0161)))) (q (q (q (w 0x1df43a8880b055a 0xb7c55b896d06e6 0x1e02058c36914ee 0x2c5c24880b10ace) (w 0x13645f1821106fe 0x9b45488fed14ee 0x261c4ca8d9706d2 0x14dc2f9850f0eae)) (q (w 0x15b4191800f057e 0x409c5bb400f8c8e 0x1ce44628a11144e 0x14dc3948d03103a) (w 0x31cc4988e690d6e 0x15b419185370e52 0x170c191831f001e 0x2c616f89f2801f))) (q (q (w 0xb74383915904bd 0x26245c78cff0102 0x2c44ca84a512d2 0x18048168d570ace) (w 0x284451388830c0a 0x2314467846b141a 0x26444988739118e 0x1ca41b48be518e6)) (q (w 0x264c2b682bf0a6e 0xc7c4c3400f801e 0x170c191800f0163 0x343268f18801f) (w 0x16ac0898b7b05ba 0x24c405e894911f6 0x7840e182bf130e 0x3c0ef81cd03ae))))) (q (q (q (q (w 0xaa484d400f8646 0xf440418b1f0866 0x191c81b89891aba 0x44e16f87950ce2) (w 0x3662191c00f057e 0x36cc329833f097e 0x246440f869f07a2 0x1d5c3ca8323149a)) (q (w 0x19c4332866b0c8e 0x110a191c2bf001e 0xf4425984bf1a96 0x245c4d1899b1bca) (w 0x199415f89f90646 0x248a191c00f0ce2 0xb1c647433f925a 0x103c66c8aa510d6))) (q (q (w 0x1e5420b867b1a3e 0x229c7c68de2858f 0x264c16389890106 0x3c28782df0f2a) (w 0x2654163c2bf067e 0x1a6c219440f8646 0x33040418f3b07a2 0x264c65d898908d7)) (q (w 0x3c15f840f0cfe 0x261c19182c7067e 0x12fc6cc8326858f 0x25d451c8db30ca6) (w 0x19ac3ab8911130a 0xc643ca86710cca 0x3c09f892d057e 0x4fc496800f13f6)))) (q (q (q (w 0x4fc4968993058e 0x2622163c987058e 0xb1a191c9950cfe 0x37b449042c795fe) (w 0x245c1b484b8864f 0xc9c3ad82230b16 0x24641e8824e864f 0xafc4c8875b0446)) (q (w 0xcfe00786710cca 0x365c4c483691471 0x1b543ab8987206e 0xc7c00786710c8e) (w 0x2692207c2c7067e 0x246226cc92301b6 0x43c565409b8136 0x136404d89150adb))) (q (q (w 0xafc2f983270cf6 0x103c16382f3001e 0x28445138b148137 0x2f8c4f9837f10f6) (w 0x9b416f8a770b86 0x261c6cb899306d2 0xafc29b87570136 0xc9e20786d5058e)) (q (w 0x264c3ad856d1a3d 0xb1c00782bf122a 0xc9e193831f081e 0x88c1b484b9167d) (w 0xcec06889a7081f 0x34226cc6470cd6 0x13644d2833b081e 0x13665f289a6881f)))))))) (q (q (q (q (q (q (w 0x136433f8be51335 0x32ec207822316de 0x103e163800f057e 0x1366491866b1249) (w 0xaf67b68ff70579 0xaf448c458b924a 0x262215ec58b0cfe 0x32ec8a5867f07a2)) (q (w 0xb1c19389fb132a 0x3722163c00f057e 0x44c34f891507ce 0x261c6cb8993206e) (w 0xb1c00782bf0eae 0x9b44a441138daa 0x4fc49681cd130e 0xb1c15f81130136))) (q (q (w 0x10d40248e3a8137 0x241c04184cb17fe 0x26a089cbc7149a 0x1d6c491432795fe) (w 0x143c0898327067e 0x7840e1800f057e 0x44e163809b03c6 0x31cc0d9867b1279)) (q (w 0x24545e082f30ada 0x7840ee8113064e 0xb1c00782bf0136 0x110c0b48d668137) (w 0x374c6a5843308fa 0x2502089c3d10106 0x103a0b4c9350cfe 0x44c26c41b38136)))) (q (q (q (w 0x169a193c33b01a2 0x77480689130cee 0x19fc2cc433f83a6 0x16ac08483131b6e) (w 0x330423582bd02d2 0x74c0ee81c3067e 0xb1c0d981e1064e 0x5a615f800f0136)) (q (w 0x88c6608b6f0579 0xc9c0b4892d159a 0xb1c04d81b303c2 0x1d2a007c00f057e) (w 0x17c204dcca70592 0xb340fc8751195e 0xffc2f84169956e 0x7cc44484e91496))) (q (q (w 0x2a5c263810f1492 0x6ce3c9859d1da6 0x3742ea870316d9 0x263a15eca271422) (w 0x136c7bb42bf801e 0x16ec2108b6d0772 0x82c310861b0922 0x230a163c3eb0b3a)) (q (w 0x420c15f433f821e 0x103e3cb89dc87cf 0x409c4a381f9143d 0x10b2235c973093e) (w 0x1eda24fc4370086 0x261a2b6c7fd07e6 0x162e15f89151b3e 0xafc287840f130d))))) (q (q (q (q (w 0xf341d9440f8b16 0x24522c5c8c106d2 0x1754437440f881e 0x2f8c4a489890b33) (w 0x103c18c897118f2 0x25b22d3c2bf07ce 0xb7c2ce850f1686 0x16ae24481f907ce)) (q (w 0x33dc2d58169194d 0xb7c2d38ed3152e 0x3c3e783e70a1e 0x5a64c382bf0b3a) (w 0x2bc44c490a51329 0x14fc3948739118a 0x16742c545a79322 0xc64235458b8f2e))) (q (q (w 0x1ce44628a11144e 0x169c15f87970b16 0x103c29f83e70e52 0x18a0b4c1690676) (w 0x18e36d8f5d0d16 0x41f20b4c169130d 0x38f489e440f83e6 0x35844ba446b9da6)) (q (w 0x391c1f286a5227a 0x282418987450a26 0x1ca42ea82bd01ba 0x23145138a110b3a) (w 0x7cc0b483e71292 0x1ca458787391a26 0x37668981f302d2 0x2c4c1ff81b3108d)))) (q (q (q (w 0x131c769913d08d6 0x6ce68987930b3a 0x143c06e853b1312 0x37615f891507ce) (w 0x408c600826f1825 0x28dc5d783f32162 0x265435b85eb14aa 0x231c50686250e52)) (q (w 0x2ee44628a2715e2 0x91c1c08383119a 0x289c4ae8994857b 0x16ec76c806288d7) (w 0x7cc51b8baf07e6 0x1adc2f58e7914aa 0x11ac39489951292 0x2bc45138bb9057a))) (q (q (w 0x1ca439c88c5119a 0x103c57f4063848e 0x3de215ec9491312 0x3c4438f83b91a72) (w 0x167457f833f1492 0x26544ae88e9141a 0x18c29d82bd0c4a 0x37448a89910b3a)) (q (w 0x18e15f816907ce 0xcec5e381b31499 0xf9c28782bf00c6 0x4941f98c3480c7) (w 0x5a418f806281bb 0x16742098e4880c7 0x261c3cb82c6824b 0x233c41f89891422)))))) (q (q (q (q (q (w 0x33c43948739118a 0x24541f380630226 0x1e4c0924169857e 0x201c3498c12824b) (w 0x8e460087ef0576 0x11e461a8655006e 0x2ebc578872907d6 0xe0c1c08a270d6e)) (q (w 0x5a61898168806f 0x4944d88113123d 0x2ad20d9c3270ce2 0x21244d342bd87da) (w 0x21244cd42c79302 0x444679432792ea 0xb1c193853b0686 0x3c0d98169048e))) (q (q (w 0x44c15f81250b3a 0x2922088c3e700c6 0x25d454c82231f72 0x1ce445b8036858f) (w 0x3ad201bc53b0e52 0x22cc7a68b530736 0x17542dd86b7006e 0xaf201bc53b0686)) (q (w 0x383435b8af1144e 0xb1c29d8995006e 0x1ca402881130222 0x3c0d98169048e) (w 0x18c15f81250b3a 0x1e5c365403787ce 0xde01b89148223 0x16744c3811112e1)))) (q (q (q (w 0x18c01b8319057e 0x264c01b831f07ce 0xdc0078982806f 0x1c6c3888fda80c7) (w 0x1dec69d830a824b 0x22242058b5a82d3 0x1abc7f9850a8367 0x3d043be82850e2e)) (q (w 0x16743cb83691b3a 0xf340d98168857b 0x1c5c38f871b09d2 0x16746548e4d0e22) (w 0x6ce3c98a2082d3 0xf640068cf91d09 0x43c6b085ef1c9a 0x24541f38063057e))) (q (q (w 0xc9e1348ca6858f 0x8348298043010d 0x3cbc16f88390ac6 0xdcc1938ba7130e) (w 0xafc2ce80370f26 0xb1c09f83e700c6 0xafc15e8986867f 0x1f7a15ec33f00c6)) (q (w 0x265447d805d0952 0xab433083e51312 0x2e9c546897f075e 0x8344b587530d5a) (w 0x1df42f184630386 0xda47978f411182 0x167401b800f0f2e 0x14fc1f38063057e))))) (w 0xcfc15e80e1130e 0xf858e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9482387619404246081621),(2,7464404635824395861757095815282751),(7,626466576509334214815091712064),(10,812120101274010197505650245700),(11,98966248038465),(14,8301940156211544694937),(27,1139537163857109079),(35,113260906135695),(40,16979255381),(49,1139527815793680471),(58,62871559003799854209179781),(69,761165517469425716),(70,47189460025189667374672626098035130385),(71,2190757759251544686370865824809033),(77,633901773564576422045817413801),(82,869298643810984093),(88,12885893145),(90,549707643026093256057979797638),(93,1022660578126969299812276125746),(94,139100905013276),(97,1843241),(98,4422080338314117699579800034803847),(104,1080990367828877417),(109,8265100717857529208985),(110,1022571721747150195846537224199),(113,2515249074903823188992562502352900),(115,1013432526336262303),(118,35666890761360860283920409),(123,1008889887535661109),(136,76473007712841929665716393),(137,9335083942723179585689),(144,623994323798635246088541937828),(146,1040447525889581191),(147,8052963399303364421297108674666500),(148,37480131907821365579317276),(149,10201538613),(161,520010609694610540043954201208922185170975),(175,1013430327111630998),(177,8486466154740724072582),(180,5132043910766608411260080186892436),(189,67103020661321796974485639),(195,5829734127829013504060),(196,16711950448),(197,837758051981418645),(199,435803256654214220941869826184),(211,9187509996730573037737),(217,626470506071762925144583241876),(219,1139536611148628020),(221,67103463518288104782012566),(222,15348127970173423124560),(234,8264843959344669401113),(242,633901773564598946090261651632),(256,7121298999746992775313),(268,37783101318059662709833774),(269,1062975419631083653),(277,1062975419295572101),(283,716158662683582613),(292,7261394825205866787613916289900581),(293,59489605696771159777096836939048624165),(294,14020088513048594579485),(295,1139543212245418148),(297,711654512695975969),(304,564564738657337360201624387716),(305,213858904293420),(310,9335137974922249576607),(313,13577312605488242360365),(314,13134550210374361653293),(315,37480832969667857997201445),(317,1085498366040055973),(321,125355601207437),(323,515044718533180521813973803150),(325,130302598054029),(332,8449626715836416032917),(336,105015844151468),(337,1139510223205376148),(346,109411541598340),(347,27203967239142594794635270),(348,2292184663456931943283924251574304),(351,1139533865322225751),(359,1085469776657350801),(370,1080989266169765993),(371,6815166954715201037145109479039009),(373,59488916131985557472325847239551680518),(380,9076879075184429351078),(381,1032478869355378394698168442901),(383,135805055565988),(401,131954818097257),(403,9445872508950931792053),(404,1026930677478531177),(411,279807698175895012607900786705),(413,1080990369707925609),(414,1819487788119474205),(417,4169428083102930624585),(423,1026935627428962436),(424,14020088513049064284205),(427,32945590042491546430193692),(429,1153027618150523025),(430,77380587593330981445533873),(433,725165861937610782),(437,106115557081245),(440,815247201408360596),(441,9445872508950931742893),(443,139103053660317),(459,13245325257006199382081),(460,4612122915425703477313),(466,1080973868241920017),(469,77380144799400225215422617),(473,9445872497405590012092),(478,13134590742770001485897),(481,7221379649562506723196548432937037),(482,17181909094),(483,14315051745353585434628),(485,14315123807345938309124),(497,16980582625),(499,1139527814988374103),(507,495227098475293022528681279516),(524,9335137974922853712048),(529,309520676712088415186757099573),(540,1062181873626366181079999782933),(541,224306412503116),(547,126034354072504369630814285),(548,37782510945687009619075101),(553,126035128835749417312296977),(561,77380587620358628872519861),(562,7121258456903845126292),(563,139104932864215),(570,274855634311405921422960656412),(572,15237519560026333241417),(573,34154552764596573671055366),(577,1085493418036633764),(591,114362699776135),(598,8486258962214796730392),(599,33853465129440271045066768),(604,124807187701924),(619,1080987069898621072),(620,8855473066865884733464),(639,9113723013288842141860),(648,5829873757559404011585),(650,12617996333166656798742),(652,125909249589285),(653,869294245831483545),(654,1030000268566479168381408321606),(657,122060220711062),(658,74357203016034095333597334),(660,1013428127551529110),(670,130857387475110),(676,1117009261793714201),(679,106389641527147772021833753),(684,8449568166842304348296),(685,12544213862120780636180),(686,1891562427138105370),(694,255041944849063847350633644036),(705,8301940149613803806870),(710,117108257234996),(716,4464575984432985661462),(726,348481215165968094938863262662740004241440),(729,1135030266232471708),(731,7261830583424462606339795325353990),(732,299617156656100325165124681760),(740,106389051190798420002734111),(745,945897415690972116777819766831),(756,136352327180313),(757,1612350795918647366),(759,1026937826452086931),(767,2454411750822624829774249354067988),(778,129660873218383880309121045),(782,255046177048825345263880806473),(785,1080973873006977129),(787,309520676380042515510572097567),(790,125355600846953),(795,846776247426293908),(796,92919001399433),(813,1720443784515035223),(815,2292184664666116030829683314130976),(840,51081285306805033785532468),(842,1139543212379906212),(844,69822882543159460287029401),(846,37480722248671019093557292),(853,77380587633869427217891501),(864,13614260143428863828028),(865,2271904729128305565936462770585606),(887,42540427911506070350592978073182109865),(893,815247201072816281),(895,210013029646387),(901,15790962431127678763058),(912,9224480049372071608498),(920,1139536062601142440),(927,8449563658843757912233),(941,1139536611954204825),(945,1711436585126035516),(946,309517654471344368206515503124),(947,1080989263015370837),(950,15237519568823500128294),(960,529874910657545768368022945824),(964,210014103650366),(965,9445818447610508075117),(981,15717068780756244143063044),(982,102762273731957281458987028),(983,216055242866692),(984,218254266122244),(985,126455716831366),(986,2324523968508660645906),(988,9076883578784056729766),(989,224851335888900),(990,77682782100701645718757512),(991,15384998937023700566036),(992,3579082729299831734292),(993,1661894790872891480),(994,93394131665628081068408852),(995,3547445),(996,208915598770268),(998,720663361822556292),(1000,815239503753126021),(1001,7416406357135395594391),(1002,75566055071195379099197599),(1003,77380144848943670346776751),(1004,74357830277398993468489897),(1005,1153060608666992819),(1006,139103322218702),(1008,3547417),(1009,9445818456959310471328),(1010,3350811),(1011,3547421),(1012,3547423),(1013,31133566511758590756855830),(1014,9445602263833009979551),(1016,3252519),(1018,3350823),(1019,990909029164556421),(1020,12885336089),(1021,217707194990636),(1023,224854020571180),(1025,3350833),(1026,213861052039244),(1027,216060075294796),(1028,37782363340203724858834988),(1029,1153027620096827559),(1030,869291495843684413),(1031,108203399286038329102753862),(1033,222657145061452),(1034,968387732626989206),(1035,1139510222534189209),(1036,8892344059559182409885),(1043,3547457),(1044,3252551),(1046,14093861976347406483503),(1049,5192893614550836889567513665913008),(1050,544992185599828041),(1051,15436013655),(1052,869296994006646920),(1053,3449161),(1054,3481929),(1055,3514697),(1056,136346421878869),(1057,126035018123768025208995866),(1058,217709342736460),(1061,1008928926910234782),(1062,3318097),(1063,4612194981816907989030),(1064,1720439936224075835),(1065,4612194981816908087334),(1068,77380550699847784177467564),(1069,37783101264015368273960980),(1070,141302345244792),(1071,106389641527147773028409361),(1073,14130498728526183006240),(1075,3514711),(1076,9445602263832808644765),(1077,9445872508950864896200),(1078,9335065932172424085664),(1081,122609909473438),(1083,192970331111500),(1084,1031430429688012936),(1088,812120101421584147895967621137),(1089,3514721),(1090,1153027619291390109),(1091,16711688288),(1092,9335065928324669931654),(1093,1026930674324283433),(1094,1031441426616492168),(1096,1032474637598514425730978979908),(1097,3121509),(1098,3481957),(1099,250091091644622525645818544165),(1101,8892362091552025682056),(1102,11363937476332505939988),(1103,3449191),(1104,3481959),(1106,33853243727977340482420752),(1108,33854018585810625662386222),(1109,702645111263600673),(1110,68916188124400893555818644),(1111,8892362091551219982469),(1112,33854018585804027250196524),(1114,9335083936124767641753),(1116,1040445876621869191),(1117,87971199107205),(1118,15237560108916392214578),(1119,623994626029937016361509421204),(1124,16644571177),(1125,106113677393950),(1129,3579051200253008257049),(1130,1031423831812767891),(1132,111225344864159682556985361),(1133,959350843269857414),(1139,117108257235078),(1144,436884902009806879),(1174,139103724535960),(1192,117658348167263),(1200,15237762768151247642718),(1201,1031448574247477381),(1206,9445872508950931841198),(1211,689132662241525788),(1214,6936876271849708409218719309029458),(1236,9335137994716412084388),(1243,1080990367828746281),(1274,954873080286290009),(1275,103366958043230825345597513),(1277,131956831363177),(1278,1008923978503233625),(1279,9298023808193663434908),(1280,846776247090651269),(1281,1720443785051881534),(1282,103367511432038939215175702),(1283,940937193163728710173769506884),(1284,210013029818430),(1285,110511187443849),(1286,3416421),(1287,279807698323500494243930701892),(1288,3383639),(1289,3416445),(1290,14056855885013754445856),(1291,309521886043776935682948923424),(1292,309521885785522518650746675232),(1293,83023128215684),(1294,1085491218744918152),(1297,1031423832416747653),(1298,99516071190662),(1299,3383679),(1300,3137917),(1301,279805582186631672750512799761),(1302,3265841839746673893469335713407058),(1303,87421443301508),(1304,959382182840926341),(1305,959382182841196677),(1306,309521886228302930912586989648),(1307,108203214782563847118823462),(1308,77380587593330981982445756),(1309,1157562001754161216),(1310,1153060609405583580),(1311,1013397337601654920),(1312,106115691282591),(1313,869282149525799048),(1314,108203214782563847118823494),(1315,1724945185656078424),(1316,990909030104211609),(1319,905316444572688532),(1320,6235720160275651002503),(1321,5645379301272462032926),(1323,302093036956032015699217678368),(1324,14130642861308324216864),(1325,12654862798066708676628),(1326,1376352),(1327,64987179143083960426365063),(1328,1720442135448969310),(1329,2097272),(1330,107598235323379625314820132),(1331,3416405),(1332,72845455265533977341075592),(1333,2393564522011669832017055712854048),(1334,9076838540038265970854),(1335,1040449724912705683),(1336,1720443785052012638),(1337,3449173),(1338,115465033841591145481297942),(1340,846776246754943110),(1341,139101174472756),(1342,1013427028241260745),(1343,135802303709236),(1344,999917328266420359),(1345,869283249036443676),(1346,1026924081684324520),(1347,9076838540038265684103),(1348,16979525696),(1349,1139527817807241369),(1350,106115355779241),(1351,990909029768831124),(1353,549711874229559411913618800788),(1354,626470203544961933733667250324),(1357,14130714927699797540944),(1358,3023207),(1359,84122639433780),(1360,9150274193224595308596),(1361,85767611654165),(1362,9445872508951536042172),(1363,3320765255823988736044),(1364,17181909207),(1365,1153031463823392840),(1366,103366241001619),(1367,117110606307475),(1368,117110136283270),(1369,968384434159108228),(1370,108202919607636519910301769),(1371,9445872513898734166197),(1372,120960709206164),(1374,9445872513898734067869),(1375,8855464099249048592480),(1376,112713432350856),(1377,105015844151461),(1378,9445872508950931939516),(1379,1139543210634780829),(1380,77380587593330983257514152),(1382,8855464059666629992472),(1383,954862087519248519),(1384,1139546507558756505),(1385,16980582593),(1386,3514709),(1387,9297843613625530097688),(1388,76473819383094721889534152),(1389,7822144650911939199040),(1390,7895931627206777421888),(1391,1085473624411111560),(1392,13134568225872583925796),(1393,9335178524913900683425),(1394,9445818463005819134127),(1395,3449209),(1396,36573843412016810471006228),(1397,8302003219252859027591),(1398,1013431426489106636),(1399,123709890928846),(1400,3383655),(1401,1720439935150547006),(1402,2039910),(1403,9335052421375286984858),(1404,64987179071021967939264551),(1405,9445872500154973159629),(1406,9445872508952140095664),(1407,12080586817),(1408,105016045396126),(1409,4612194981816908103728),(1410,1040428282288341127),(1411,34156213174254881670037540),(1412,8892402623948336406704),(1413,981901830849675412),(1414,9445746390018014355616),(1416,869294245496037512),(1420,968358042658717828),(1421,118207768879236),(1422,869294244422164616),(1423,1085473624411127944),(1424,9445872482559699689625),(1425,37783396443447944108728380),(1426,1711436584387518493),(1427,959379434061930644),(1428,208915598639164),(1429,106389051217826614903808017),(1430,905311496300576913),(1431,208915598770236),(1432,103065538353158300222816316),(1433,3914970572158736879470971823734916),(1434,77380587633869427754893521),(1435,86321931657350),(1436,2040039),(1437,720662262310830213),(1438,13134568226422340083780),(1439,1031448573777617060),(1440,9076816018191838306482),(1442,125357748035653),(1443,3449175),(1444,3137879),(1445,302091525540489566283062984774),(1446,2109610787560546446077945300156424),(1447,2109610786955935926285395525107720),(1448,2109610787560398836092710112460808),(1450,7416311777694326096007),(1451,9298240002969432588484),(1452,9298240007366002417800),(1453,139100905971886),(1454,1031423831544316038),(1455,1724947384947671100),(1456,1589839396126556220),(1457,309521885637926044763861516320),(1458,1080973869852729385),(1459,98966516178965),(1460,2109598406346506581414622848909320),(1461,1139531116677685405),(1462,103366958029716727928602697),(1463,1040457422299799716),(1464,14130642861308592717904),(1465,1153060608667254907),(1466,1031448572972146821),(1468,102762273731957281459183645),(1470,309517654397557393561750044704),(1471,8412616123095850721344),(1472,66497856775238581711151237),(1473,131956697178221),(1474,7047444454062500708488),(1475,102763306790159455443656724),(1476,309521885637935054162676383776),(1477,77380550699847784177729740),(1478,12654903335411828588576),(1480,102762421323925919114084425),(1481,9076838540037728813191),(1482,1071983720276877513),(1483,4645231397704560358676136479858708),(1484,14020088513049064480837),(1485,1085497264380436561),(1486,125905154768936),(1487,1031448572635545640),(1488,12544457057050414456900),(1489,12886376473),(1490,99517815898244),(1491,1040433780048076967),(1492,8523247041900530950301),(1493,309521886043754414385807376404),(1494,124523971592764575579807764),(1496,106115557138606),(1497,3671482606295977325805707260035160),(1498,8458230324885248585012813404741700),(1499,126035128817741066922393660),(1500,3481969),(1501,812122821652252239999162458182),(1502,240186967125702113058630115348),(1503,995412079304810661),(1505,99517749108884),(1506,12885237785),(1507,1035953272043544681),(1508,9445746397716005101769),(1509,139104933036225),(1510,900803496478711895),(1511,900799097895395409),(1512,1139543211977056432),(1513,11275280437),(1514,864776896871931929),(1515,1540284404713824326),(1516,106389936675054051691593757),(1517,106390084249006641569308697),(1518,29319845722928921512034336),(1519,846776247694598291),(1520,85768417288277),(1521,86867257270295),(1523,954849988931477588),(1524,1720443785253339230),(1525,108311694352518),(1526,117112149426308),(1527,1031448573777313925),(1528,108312969494662),(1529,111225640025578960065265737),(1530,62870636653085369849487502),(1531,240188780625143531241661005846),(1532,1031445275242373253),(1534,4868332964281059952614886513688712),(1536,2140029502325107515398),(1537,111225344864159682557190192),(1538,76473450434695301185454256),(1539,716158662683574420),(1540,13208364209366677250121),(1541,4612122915973311488029),(1542,14020088513050473963612),(1543,37782695435645196773670965),(1544,14020088513050473570349),(1545,13577348635934797389872),(1546,1720442134777831503),(1547,96718234826099057001496593),(1548,103367696007569365969592390),(1549,37783101313563761341874224),(1550,12987016787981636984849),(1551,1040455223410417817),(1552,118211795779732),(1553,9482639885309171630216),(1554,9445602263832808644761),(1555,1720443782971269151),(1556,309521885453440587979123294228),(1557,37783433260371048564957213),(1558,2040023),(1560,16711950529),(1561,108203214782563847118676038),(1563,9445602264933125587089),(1564,85772108210197),(1565,102763306745121808962527252),(1566,10603978839),(1567,1153060604975915181),(1568,812122821762932697843678519313),(1569,1085497266528452719),(1570,37782178872765186920652820),(1572,107599010140684363347304516),(1573,102763306749625409193877524),(1574,34156213156235533949059120),(1575,462804790228369313125336558615152981753860),(1576,1616859344019447902),(1577,136905372737751),(1578,131404458836126),(1579,136904298913985),(1580,139100368904339),(1581,9076811512392852299974),(1582,1040455223679312073),(1583,1108003719121903763),(1584,7221379649562506678158902086107156),(1585,9445872497404247711892),(1586,292182262422707962826025254932),(1587,812122821762932697843544236040),(1588,1031448570488528965),(1589,886400735609443500038719873062),(1590,9445746381770133455005),(1591,959377233696587923),(1592,34155954856778656981172262),(1593,139102516584605),(1594,596756922297770352370051809449),(1595,4095641104608263618604),(1596,8892344059559182409887),(1597,959366238378991749),(1598,4612077878328240087065),(1599,91819959591047),(1600,1117002664724062233),(1601,9445746381770133438623),(1602,67103500276667713489936531),(1603,8412670171246765449352),(1604,102762421305909871135760404),(1605,114362699776071),(1606,9445872500153832251552),(1608,139103053717710),(1609,1153060609606516845),(1610,14631403599),(1611,16711950400),(1612,9445818439364976574623),(1613,9445818456958974943392),(1614,9445746396066401747101),(1615,905311496569036933),(1616,117658348609669),(1617,14020088513050473963580),(1618,1720439935486115902),(1619,9445872508950931742894),(1620,1139534415078768788),(1621,9445602264932722991264),(1622,1153027619626934417),(1624,1008916273667170389),(1625,716158662683459716),(1626,1013422629590696072),(1627,4612231011163079114812),(1628,954868682239672373),(1629,131956697145449),(1630,139101174472878),(1631,124806717800596),(1632,1040457422299537541),(1633,626473226044032464684051505287),(1634,75564874335441879278280861),(1635,4612231011163213332542),(1636,103366240837765),(1637,103366240018453),(1638,1031444175731146949),(1639,968391031027835033),(1640,1035937873579024425),(1641,1135037413527888044),(1642,1139534415548391581),(1643,15100477504),(1644,9445872513900143747260),(1645,1080990368634101844),(1646,1135011022027219100),(1647,1108012517093875847),(1648,4612077878328575647773),(1649,9445872482560035258516),(1650,12618104421207048380438),(1651,959382182505652377),(1652,240188478467435059386320781341),(1653,1108016365720871110),(1654,959382179284066437),(1655,9445872500153832145056),(1658,1112506216687542405),(1659,9445818464106471563440),(1661,1040457422433992870),(1662,9445872482559699771552),(1664,1139516821416157327),(1665,1010265461698397453190225461277),(1666,138548934615101),(1667,9298194926832661831741),(1668,9445818439364506919072),(1669,1130533264211607716),(1670,7896021713497137275014),(1671,1720443782971244575),(1672,16712081633),(1674,1040442026653720711),(1675,1720442135448969278),(1676,1720442135985766462),(1677,8412616104406569263134),(1678,1026930674324349033),(1679,125357748330601),(1680,8412670170691841892436),(1681,12618117933655130808342),(1682,12885893173),(1683,9445818456959444811983),(1684,299617156988191255887767535633),(1685,9150539889658148102169),(1686,106389051190796770332639261),(1687,103366241173637),(1689,68916889154720540321357977),(1690,3136320334185749331972),(1691,812122821762973238486863740936),(1694,9076766473646993752159),(1695,77380587534779238151790760),(1696,106115355779217),(1697,869298093987987519),(1698,9335137994715606622356),(1700,1130538760830238870),(1701,139102919499972),(1702,7932901679850289528979),(1703,968373436358566035),(1704,959350843269759108),(1705,309520676712115439533501693984),(1706,12544222869320035377220),(1707,12986944727089064181789),(1708,12986944727089064615968),(1709,240188780772721990179206987796),(1711,8892235973167320187033),(1712,5132014198391723335806587216666777),(1713,7674777890300112208007),(1714,990909030104211613),(1716,990909030104211589),(1717,122609976574111),(1718,13577871053491706593360),(1719,77380587444692400922108049),(1720,1139543209829441713),(1721,1720439935150284831),(1722,36876406948852789460844624),(1723,1711436585461653564),(1724,12819210398),(1725,1711436585461653596),(1726,1720442135784071215),(1727,105563585749045),(1728,9445818463005818880111),(1729,1040453574143393993),(1730,1139542110049312935),(1731,7261830582517546880698291272876055),(1732,108203214755541699464142895),(1733,6896269356938044451899889581867012),(1734,5756068777312087449624),(1735,59490092511740755843565005894603890720),(1736,9445872508951536099516),(1737,13134568226422474448964),(1739,141295566585920),(1741,9445746397716005118153),(1743,9335137992516583301273),(1744,945889557783825072385136672847),(1745,1008916275814670423),(1746,945892579987693649463685537824),(1747,990910129817165981),(1748,940942028867007175288410374204),(1749,76473450488747290592059524),(1750,12986944727638819995679),(1751,1040449725718405270),(1752,13208413752811003355174),(1754,106114751266832),(1756,1720439936224051259),(1757,76170591758968490734878868),(1758,33853944789827131569438764),(1759,110514207260753),(1761,6641530511650326749316),(1762,12544348970109601751108),(1763,15089787958355189424134),(1764,85768416796697),(1765,1153027619290603581),(1766,1040449725382860936),(1767,132505782591689),(1768,8412674679794329354372),(1769,8449568166842304110745),(1770,9445872508951535780027),(1771,77380587633869974691815598),(1772,74357129229057800495366290),(1773,37782510954696409776357408),(1774,37782510945687009619083295),(1775,222657614962764),(1776,217709812637772),(1779,106389051190801168647585809),(1780,132504104681649),(1781,138544975421525),(1783,8458074323888559693652228924153924),(1784,869294244891959444),(1785,981902929958609095),(1787,968391031363379333),(1788,1711436585126035547),(1789,68916594056365953998979204),(1790,8412670171246765342852),(1791,1085478024403624071),(1792,1153045214430617760),(1793,114362699792517),(1794,8412670175095459225798),(1795,959382182505652371),(1797,240188780772721990180549165076),(1799,1040453574142902404),(1800,959366238379032733),(1802,7140220300586809573380627290947616),(1803,1067478469435760772),(1804,12027664488512367419431),(1806,15385147562958430838861),(1807,62870636590033325060661384),(1808,88859848099756237056704551),(1809,102762421323925919113617413),(1810,14020088513050138124341),(1811,13909281932424078098464),(1812,959370086871089305),(1813,309521886043776935682680004633),(1814,16712081601),(1817,9445746397715132653728),(1819,1139534415615606988),(1822,1035950524204638342),(1823,905307647540011140),(1824,968384432951263385),(1825,905323041642455173),(1828,9335178533710396661980),(1829,13872496543862593617993),(1830,1139534415078654100),(1832,37783396443444094811209757),(1833,13872496543862660702281),(1834,812120101569158107083049582600),(1835,609136020865038158979241525385),(1836,1085491219885859022),(1838,2393564522011669832017055712542742),(1839,13135149190774271000644),(1840,206716307046488),(1841,36574359983904018504687648),(1843,37783285731459402226376733),(1844,1589837196834963544),(1846,13872496543863264706633),(1847,968373436425642131),(1848,609136020496080754009288392838),(1849,720663361822457991),(1850,87421443252359),(1851,108203214796074095909396553),(1852,1720437186975481918),(1854,2454463747326773872759900983263261),(1855,106692315812004387575529560),(1856,1035937876733272169),(1857,309519165960709828213360525348),(1858,87971199090823),(1860,8412530547011919970436),(1861,9335178527112722612397),(1863,1085493419445756077),(1867,129757876101284),(1868,302093036476403157884106948640),(1869,129757876101316),(1870,1720443783441211454),(1871,1108003720128938134),(1873,139104932782273),(1877,120960709206212),(1879,1031445275242807497),(1880,812122821762932697843544301585),(1883,9445872506202488479932),(1884,9445818463006959935664),(1886,102762421346446116274118676),(1887,13134590746619634556964),(1888,77378373745324965554774164),(1889,120960574963845),(1891,106389051208817216625811481),(1892,887312492832915590),(1893,66498779337639292866560134),(1896,106389641527148872540086289),(1897,9445818456959444811977),(1898,990909029500035205),(1899,1031427680908943508),(1902,1040449725517054102),(1903,8449559153044570308740),(1906,869282149525799060),(1907,905316444102901908),(1909,1031441426750709908),(1912,1062975420436652196),(1913,1108003719927685270),(1914,1121518367436087446),(1915,74357203029547646484463766),(1917,117112082899092),(1918,1108007568553951367),(1919,1080994217999245484),(1921,999917328669024391),(1922,999917328669073543),(1923,1121518367436087431),(1924,74357461301979076927676551),(1925,1139543212245663908),(1926,9335137999112780685444),(1927,792726454291079303),(1929,1139528917520589001),(1930,106389641527148872540037137),(1931,1139528917520195737),(1932,7121289985950399856799),(1933,1085481323140251784),(1936,12987449133546267705432),(1937,106389051217826615440695321),(1938,1040442027995627655),(1939,138003609215111),(1940,9335065933273747693721),(1941,1013428127148531847),(1942,8449622213886123122823),(1943,9335065917328211648672),(1945,968373436022988947),(1946,120960574455955),(1947,9445602256685983105184),(1948,1013428127551135879),(1949,1031441426146336915),(1951,1139534415481462938),(1952,9335178524913699397813),(1954,1153060607123661005),(1955,1071983719337238694),(1956,9445746397715199697049),(1959,1135039063399170237),(1960,1108007568822427783),(1961,33249039131139350811099168),(1964,8228180212511533465736),(1965,64987400661665223802036359),(1966,13577312602188096593959),(1967,8117436686676624883865),(1969,990910129817165977),(1970,13872496543862459400265),(1971,1031445275377049801),(1972,1108007568822427798),(1973,129757741736132),(1975,1085491218744901768),(1976,1013396238090027156),(1977,1693419987324805193),(1980,959366238378950809),(1981,108312164221061),(1982,1008928925903593630),(1984,905316444572688534),(1986,131957436039345),(1991,42540184495352216030265569345459986601),(1992,125359158239381),(1993,1837528577726980174),(1994,37782916796577929780437024),(1997,309520677191744297348343963680),(1999,9335137998564367016093),(2000,1842018980395655174),(2001,123709689569481),(2002,1080990362527146057),(2003,959376683940782227),(2004,106389936675054052161806368),(2005,792726454291046533),(2006,106389051217824415410806801),(2009,309521885637935051962109394973),(2010,2292169806060655839924442538180616),(2011,9335065929424987136153),(2012,116010624778388),(2015,1031442526463664276),(2016,812121612837113087063264665670),(2017,846776246755074181),(2018,4645231397705445815918966363324501),(2019,9445746381771072995481),(2020,14093875484396838723671),(2021,1121513417351659673),(2022,1837521980522930254),(2023,448172077617814162800445661257),(2024,9076798001593970114583),(2025,7121289985950399848601),(2026,1031430430090764457),(2028,6235720156976914792583),(2030,1031448573509214404),(2032,12986944727638820446288),(2034,61147003104704681136616215439278194764),(2036,761196308224704645),(2039,1153060607526084765),(2041,1153060606586691772),(2043,761192459464155268),(2047,103366958002694580072947734),(2050,1013416029299310728),(2051,2454463747326773863752700923215889),(2053,299617156988141719590401204253),(2054,1080989268317249641),(2055,85770296369245),(2057,302091525540503080380547072032),(2058,299617156656100326264904810528),(2059,16644751479),(2061,716156463525970052),(2062,5903674260050381176964),(2063,122060220457095),(2064,122060220211335),(2068,1013420427815624854),(2069,3505273228957730586668),(2070,12986944728738331992096),(2071,139104932995287),(2073,16711123056),(2074,9482747966750479745108),(2075,126459139006569),(2077,16980582641),(2080,905320293467455641),(2081,2039894),(2086,77378373754336014173970577),(2088,633901773380077451713015414940),(2091,9445746396615688069273),(2093,8781690619463803961513),(2094,8191322753158112985223),(2095,113945760035719670531948623),(2098,990909029500002437),(2099,12617969311018800898073),(2100,963883583378350217),(2101,959370086870941849),(2102,1108016365720846471),(2104,87971199082632),(2105,2454463750047115234822846666768401),(2106,2454463747326773845736653616054301),(2107,968391028611686547),(2108,8301994206003068993669),(2109,812120101642945084477869203524),(2111,954875284611965077),(2112,5903665252851260653701),(2113,1843368),(2114,968391028141875336),(2115,108312298430598),(2116,1139534415213011140),(2117,1139534415213011077),(2119,7932820615056929751176),(2121,936859236700463249),(2122,1711436585126027349),(2124,135802303979684),(2126,1035941177416278183),(2127,106390084249006641502658592),(2129,309518561313305554164793163820),(2131,1720443784716410942),(2134,2190757759251544668352068463411268),(2135,959372834039341206),(2137,2535603290470768222057908778188873),(2140,111225344855152481960271920),(2142,720660063086321799),(2143,1035941177416278159),(2144,448172077617814162800781205577),(2146,13577312602188096856112),(2147,869283245211238424),(2148,812120101089506725772176728089),(2149,1711436585125765173),(2150,1720443784716410974),(2151,106389051190801168849281056),(2152,869283249036984348),(2153,113945870734198511432958029),(2154,222105711403052),(2155,7748766869330547572470037304885310),(2158,108203399286036679835312166),(2160,7859218291844841709721),(2162,108203214755541699262930991),(2164,111225344837124888237309997),(2165,8458230324885248585012813404741705),(2166,74357129229057799958372487),(2167,14647097629632178044934),(2169,6494042136800291659911),(2170,14020088513049668362285),(2173,11275280409),(2178,57430876234641815261855886),(2186,108205022599515166275854437),(2188,786473),(2196,1085493417432424617),(2197,1720439935150301243),(2198,524948239253386518023917306009),(2207,13134550211474074664996),(2209,725163654659670032),(2210,10201538625),(2211,1085460430070096008),(2212,107599010140684363212816420),(2213,1040457421158785193),(2219,79172421296209),(2222,99516339626118),(2223,6678405983748827086872),(2224,126035128804232467466305562),(2225,6678482547141717557264),(2230,13135149190774271000612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf63c984c70135 0x10d42588f851a29 0x101411f806f0a7a 0x40c08b800d058f) (w 0xdc00782bd02d2 0xf9c03182bf0b3a 0x26c25b8c74801f 0x1e4c2ce8373194e)) (q (w 0x18c15f80370a1e 0x31320b4c3e70137 0x175416084a90d6a 0x252447d8661070a) (w 0x8244c48995009a 0x1ac742815903e6 0x1c6c1ec800d047a 0x17bc72682a30e22))) (q (q (w 0x24542ce8a491ac2 0xf9c03182bf006e 0x24520b4c169001e 0xc7c0318169021e) (w 0x494444400f801e 0xaf416341259952 0x4940818117001a 0xf9c00781258b3a)) (q (w 0x3e15f803700c6 0x3c194809b2019 0x14f42028ab08137 0x1b1c0d986f5053e) (w 0xb943c984c7194e 0x3c03181250b3a 0x3e01b82bf0136 0x34666823f1725)))) (q (q (q (w 0x393438884eb09d2 0x43c66086291952 0x167408889868137 0x3c15f83e700c6) (w 0x44404d91448223 0x3c1f38063057e 0x14d44dc400f806e 0x170c1a1403793b6)) (q (w 0x7740f188f480c7 0x44657981428137 0x2faa092c0712035 0x37ba0a1c15d1d0a) (w 0x33aa0b4c679077e 0x136c29541b38d8a 0x15fc1a98b888547 0x320c1ac8de8857b))) (q (q (w 0x32aa15fcd091932 0x1c3c5ab42c7854a 0xcb40c681748653 0x1de419fc1ad01b2) (w 0x2cd45ba800c86e7 0x134a1ecc4c71e56 0xf9e21f844110d6 0xf9c2638eaf1669)) (q (w 0xde21f3c5910ea2 0x1c3c3bc86ab07b2 0xdcc0b881731ed2 0x7b43a8843f1e7e) (w 0x185c263861b03f2 0x13a41f343d98b22 0x1a1c85643e7938e 0x27a41df86670c4a))))) (q (q (q (q (w 0x1cd41f289e30eea 0x3da429185491c92 0xf640d689b909a6 0x13c402889d31e7e) (w 0x10fc220892707ce 0x7cc30b84910ea2 0x1d0c2c8861b03ee 0x246c18f899c87b3)) (q (w 0x24721f3c051001e 0x2d7417f43ed863e 0x3cac29184291ed2 0xfb61f6899e8817) (w 0xf9c2638b350816 0x5c430b81f307b2 0x7b40b98379035a 0x1dd4144861b03f2))) (q (q (w 0x102e3a885910ef2 0x1cd484e82b104d5 0xfb42208f690a46 0x102c26986e90dc6) (w 0x5cc0d681b1035e 0xf641f3843f0882 0x186c0fb81f903e6 0x1dd43bc82890c2e)) (q (w 0xfb20b9c7510b22 0xf641f381731e7e 0x164430d81f903e6 0x1d4455e801682e7) (w 0xe4c30b84c9041e 0x5e0b985910c36 0x1de4196818b02b1 0x3cfc1b985230856)))) (q (q (q (w 0x186c30b81730ea2 0xc4c4bc41ad8b22 0x420a0d7c05106c2 0x1aac0d78379116a) (w 0x7fc0d68779166a 0x1d4421f8393002e 0x164430b84c70c36 0x17cc0d68adc802f)) (q (w 0x25e20d6c5910c36 0x247455b81af8632 0x1442c88751133e 0x7de09589708363) (w 0x132430d820f156e 0x6343bc43798c2e 0x6c479f8379031b 0x186c3a88017035a))) (q (q (w 0x5e2c8805102e6 0x5d4291800b0821 0x6b63bc832d067e 0x2bfc4cd8b7f0841) (w 0x347c39c88cf107e 0xc9c4c485470e4a 0x148406c83e502ea 0x3cfc0d687351ed2)) (q (w 0x3ca40b9849109da 0x8242698e4903fe 0x1d4422086170c36 0x263400b843f0b22) (w 0x63479f41b180a2 0x6362c887510c36 0x63419fc05107d9 0x6c40b9861b041e)))))) (q (q (q (q (q (w 0x6362c88617099a 0xde62a585471231 0x3da477e80d90275 0x13b479f81ad0e6a) (w 0x5cc220891d07b3 0x8143a8801700a2 0x6c42c8861b031a 0x1d4422083d887cf)) (q (w 0x164430d820502e6 0x63455b83e7035e 0x6c402885910ea2 0xdcc7b4418d802e) (w 0xcfc79f81ad0e6a 0x634269820d0406 0x10fc22080170362 0x164430d86170ea2))) (q (q (w 0x246a00bca6302e6 0xcb40c5418d8632 0x1d442748ca90aca 0x1d443bc898b0b22) (w 0x5c0b985910c36 0x5ce18c891c802f 0x364a0c5c3fb0a41 0x177c0c541ad877e)) (q (w 0x6be1c4882c8317 0x2820d8c5df1c65 0x33f45c284c51f56 0x5741b68cbd1ade) (w 0x1f41db83b51642 0x80e105879705ba 0x534208815f0885 0x367c12e86ef159e)))) (q (q (q (w 0xb1c13482651e5e 0xb141da82ad1642 0x53610590830f2e 0x5342698e3720ad) (w 0x5363cb90830406 0xab416387150cb1 0x82c3cb82c5076a 0x13bc51e8e570eea)) (q (w 0x116408e812f20e2 0x5342d090571e8a 0x1e5c1628b211e5e 0x2c620a6c20b2106) (w 0x82c0a681571d0a 0x5347d58fe8829b 0x82c3cb82c5058e 0x176c00b414da106))) (q (q (w 0x1e5c65e8cee82bf 0x57c0a684430416 0x324c694414d8f2e 0x262447d89950a8e) (w 0x2aa44cb898b0e4a 0xacc700859d0406 0x82c64d9083076e 0x265a101c797029a)) (q (w 0xcc4101433f8e4a 0x32f41db83b1151a 0x80e10587972106 0xa416282c704ad) (w 0x3410180771fd2 0x11f42918135025e 0x420c0a685df0c3e 0x110a0a6c7970416))))) (q (q (q (q (w 0x5340d8815f191a 0x35220a6c7970416 0x161463241b18e1a 0x1aec3c442038a66) (w 0x19b483d43318b8e 0x2de24580b686e7 0x18d21ecc5511a55 0x23ac506889f0492)) (q (w 0x433435b8c1b11d2 0x23da124c6890c4a 0xf9e03f80792036 0xf9c4a6812511fd) (w 0x4960ae81571d0a 0x3bea1b6c36d1481 0x32fc5f743e78e3e 0x15ac21d43ed845a))) (q (q (w 0x1c4c38f85208817 0x10462a38e54881f 0x104e4c680511315 0xcd41a68977060d) (w 0xd14478442985e6 0x11ae1a388f0887f 0x2db2031c53500c5 0x26fa254c4e30b9a)) (q (w 0x2fda262c051001e 0x134e1f584a50a6a 0x521f0cccd07c1 0x21dc2ec4015889a) (w 0x162e2a187ac8ac7 0x43ba2d3c471154d 0x19a412445ab81d2 0x176659184fa8493)))) (q (q (q (w 0x6f22f1ca4717d1 0x17c6252857702d2 0x185e1dd868f140d 0x193a31ac7252029) (w 0x37e2326c6511c32 0x16ec86646538ad6 0x19a62cf850c8cc3 0x1adc3a386c10db9)) (q (w 0x32a345c6890cc6 0x11561ef846108aa 0x369a349c58f0c35 0x15bc3b0469b8b3e) (w 0x17c62a085f08d57 0x1b4230bc5810c2d 0x1ab632e86570552 0x1b061d88ac3076d))) (q (q (w 0x147625281690a39 0x2a9a365c6b71569 0x15cc1a083550ba6 0x8d463546ef8b0e) (w 0x12942de85fc8e97 0x1df62ef8efc8eeb 0x27b23bfc5db1df9 0x3f745ab46838d06)) (q (w 0x8641aa875e8f5b 0x1c0404747b78ffe 0x154442f408f8e06 0x1f3e08685088f97) (w 0x1f2482f86ef1945 0x231c50986890e8e 0x23345dc88c5144e 0x1f7e047875c8ddf))))))) (q (q (q (q (q (q (w 0x30a23fec5851f9d 0x1f1418187050e12 0x1c643b483068f8b 0x283453284f88ed3) (w 0x15ec303481194ce 0x101c0d9481d8936 0x1fde01687f68367 0x1cf240fc3d11dbd)) (q (w 0x207c775473d8f36 0x20ae2f28f68903f 0x21a2423c5c509a5 0x328a052c885014a) (w 0x165c22147058e0a 0x101c62d48498b52 0x166c3f148578e6a 0x5f62b0817c8fc7))) (q (q (w 0x401a42fc4eb1c0d 0x79c64248698afe 0x21a60ed886890df 0xc0a43bc5db1ed1) (w 0x22543e388df0e0a 0x1c163448ebf1132 0x141a3e7c3d30f9d 0x42428348898b2e)) (q (w 0x19a60848668912b 0x86c21b84bd16b1 0x40c283421b87aa 0xda47a744bd89d6) (w 0x229e1f189989133 0x22d60ad806b2105 0x574283802317d9 0x7fc2cf86691d0a)))) (q (q (q (w 0x22de09785268cd3 0x230621e84410b69 0x1352461c5c31bb5 0x25dc28348df88fe) (w 0x239627885670afe 0x1c3c53e83d116ad 0xabc05c48f18e22 0xabe19583908173)) (q (w 0x17aa047c08f2165 0xab413548f9872e 0x37843a68a60920f 0x20c64188829100e) (w 0x383c09c81370019 0x244e00381189223 0x18842ed84b71cb1 0xa2448346218c36))) (q (q (w 0x241e19586f70dea 0x2bb2497c2d10465 0x18863108c9b0fc6 0x1a34609826f1d7d) (w 0x251e3318d9284df 0x25762bb84dd1c15 0x259e2bb8b610bf9 0x289c326c8310c99)) (q (w 0x32f41ae496995e2 0x1534434435d859a 0x218e4318a0290d3 0x3a6a0d9c7350365) (w 0x123405c496b8d42 0x1cd427385208173 0x2bc451390d6891b 0x2cc42ec49738d6e))))) (q (q (q (q (w 0x25d62558b2a8bb3 0x18d21aec79506b9 0xa1a31ac5cb0396 0xa1e16581f5015a) (w 0x19724bbc1331485 0x1cd420086290552 0x3df2366c6cd0da2 0xb8c8264979887a)) (q (w 0x1e0c239842092f7 0x394a3c1c5c70926 0x299c5738b910dfa 0x19ec300887d10fe) (w 0xd41fc497f8a9a 0x17f21fcc421084e 0x2fa24c0c5c70926 0x284c513875d08ea))) (q (q (w 0x32dc46388c5064a 0x1c943a38739198e 0x974497825a88eb 0x1e0e3c18d34925f) (w 0x3b724c1c6d10a79 0xffc2ac4985881a 0x1374076455980de 0x43467640ed8aee)) (q (w 0x81c17180ca93bb 0x27ce54e86da93d3 0x27e639285cb2015 0x281e7838a1b1de9) (w 0x11d20b7c16f1a99 0x172c7914a1b83ae 0x18040f08a1a943f 0x154439c88cf1106)))) (q (q (q (w 0xd2c1c54a1b8e4a 0x29c414d912b154e 0x204c40d87470f0e 0x206e2bf8a1a8717) (w 0x1592489c00b1225 0x52250dc505210e 0x124c2e44a219fa2 0xaf63a382bc8b93)) (q (w 0x291e5068a131b51 0x9e013846107bd 0xefc3448b3d1911 0x37f2525ca0d14ce) (w 0xa82526c0830802 0x246a150c32b04fa 0x13bc09d45498a92 0x35041c6910494ab))) (q (q (w 0x7747d94a6583d2 0x2a4603e914694ef 0x145428987071b0d 0x3254bcaf11422) (w 0x190a54ccb5d17de 0x26ba1edc22d07b6 0x32044e98bcd0aa6 0x25bc34189b88c87)) (q (w 0x1444e946238c46 0x165c4894683938e 0x25be27485090a0a 0x26be26f856f22c1) (w 0xf361e684bf086d 0x1a521abc32506ad 0x2a7634f8e9b177e 0x3b5c45f8ba90cb1)))))) (q (q (q (q (q (w 0x18a4111829909fe 0x8b45d28306956b 0x112c7e04abb861a 0x231c50980150f92) (w 0x1c9439c88cf107e 0x3a7414d8a70802b 0x2b0e2cd8442957b 0x5ba01bcda3006d)) (q (w 0x4fc321416f85e2 0x190e179808a85e3 0x2942565c1fb1701 0x166c5e44a5183e2) (w 0xeae3cf83aa959f 0x1dfa1f6c11707d9 0x13bc45b477f89da 0x28e63ca8a38916f))) (q (q (w 0x33524b6c79512d9 0x19ec20845a58b4a 0x5a62a081688823 0x147256ec6770e71) (w 0x19b4365451d8a82 0xa8615089068d97 0xafa483c7951591 0x14b44ae42bf8f3e)) (q (w 0x20461df881092bb 0x31d24b9c72b12e5 0x14b421c4ac984ca 0x86e03d821a8873) (w 0x10d2377c6770ddd 0x88c68f4af38106 0x1f4c2c14aff92e2 0x22fa2c1d08303e6)))) (q (q (q (w 0x2ad414c86c706e2 0x19fc4c989950c52 0x347c4c48aff0ce2 0xe4c18984f112e2) (w 0x742c1851086e3 0xdc4189899912e2 0x7600080512106 0xdc64ab866512a9)) (q (w 0x2fa200ec01d2289 0x1a1c35a87c91452 0x16142ea8eb919ee 0x19ec486890f1232) (w 0x20643cf82df18f2 0x24a40008acd1242 0x33dc48c451180a2 0x248c26c86710f3e))) (q (q (w 0xd945d88ba70552 0x29e226ccfd5151a 0x96412f84d90082 0x14447ea8223151a) (w 0x748418001122e 0x1e7c67b898889b3 0xaa44c989fb0ce2 0x29e41b28bb1174e)) (q (w 0x2a3412c825f0082 0x2c484182231faa 0x175410145118002 0x24c461c894917c6) (w 0x1ca465d881918f2 0x420c02889990002 0x136405884d90a22 0x744c341f783ee))))) (q (q (q (q (w 0x420c1d58cba803b 0x44b489442039a3e 0x19c44c944d9843e 0x9ac56485119312) (w 0xcac25b84c309b2 0xb7c1da83b70542 0x80c841820b0f3e 0x12c44c142a18646)) (q (w 0x20e457989fb04d2 0x41c40068c7f009a 0xeac04190290436 0x7410582030542) (w 0x13c4287908303ee 0x25aa00ec00100a2 0x25f453841f7879e 0x1edc2c487c88407))) (q (q (w 0x21c421d87470432 0x19cc4b24269900a 0x9944ff42a19386 0x12c602889c08757) (w 0x23ac0a08b470a2d 0x1cb435b8a6114ae 0x433a0a0c5390b86 0x7f452744d98936)) (q (w 0x160e0858fe88a2f 0xa6c36b846f1161 0x331c5f485fd18ee 0x1f4e0ed88fe8f6f) (w 0x29b240cc1350019 0x336241cc7350c52 0x21c63ca869f1a16 0x29041b580950335)))) (q (q (q (w 0x1e4c75b419b871e 0x22fe0808f34871f 0x26644c388f91321 0x123c15686ce92cb) (w 0x102609c8409037e 0x11c6238847317d1 0x11b6237846d17d1 0x11be03f810f02b9)) (q (w 0xa5e14b829b0ca9 0x1a4a0ddc1e70375 0x296c7ff448f8bba 0x1e4840469389ba) (w 0x10b422e8e048d9f 0x299c5068c6092d7 0x260e5868f6e92fb 0x164e0b585930ac9))) (q (q (w 0x27fe274858f1d5d 0x88c7ea8a8d04b1 0x31ec38f8a3294b7 0x29e6200909294db) (w 0x2ad6274858f1491 0x43c4ee80211f71 0x137c27082b693bb 0x10d2564c50109f6)) (q (w 0x8547414acd87fe 0x1a241838309066a 0x32242288d34961b 0x12ba587c3bf0a02) (w 0xf22257c56f0b02 0x4240ae43c9981a 0x1a5c13a8b2e8adf 0x11d213aca13141a)))))))) (q (q (q (q (q (q (q (w 0x15743008cb70302 0x233c4418ae70ad6 0x2af20c0c5c30a6e 0x81c59644758b86) (w 0xf1e40283c68abb 0x45222c0c72d1b41 0x41c415a4b138772 0xb3a15ac15b193e)) (q (w 0x12145c542cf85b6 0x74c2e58e9885b7 0x153c0b4887c962b 0x2c561c28b1482d3) (w 0x1f7e3ef88930359 0x16be21e84410b5d 0x1c6c76f8021167d 0x293c5168158962f))) (q (q (w 0x16f42718a6a945b 0x1f241ab876089c7 0x15fc76345bd8e8e 0x151c7254b23894a) (w 0x124c3024b2b8e4e 0x17f4225875c965b 0x59c0cb444b8af6 0x2cc625285b8832f)) (q (w 0x2eec64483e50545 0x233c41f88c714ce 0x2cd602082448547 0x2cf63af82710db9) (w 0x5ea5a1c487217d 0x30422d84cf08fe 0x29e05380650192 0x282060c2ef17bd)))) (q (q (q (w 0xb2c5c280c908b6 0x2a146f440a184ca 0xb2e16f836906ba 0x25c222dcaa51a7d) (w 0x3f544b84a859762 0x2d5e2638f8e96a7 0x110a5acc44d1731 0x3a3a3bec77f0efa)) (q (w 0x15e44e4477f8c52 0x2bee3c98afa96bb 0x36f2258c00f0961 0x1e1423b8aa7105a) (w 0x260456444779406 0x299c36b81bc96db 0x6f62bb84fb1756 0x1b5e394853b0e71))) (q (q (w 0x2612407c80f14c1 0x1c0c5b14b77826a 0x21f4533835316f2 0x39ca5bdc5770c0e) (w 0x2e0680d8b7f80da 0xeda5c5ce2d1329 0x13ea5c7c3690596 0x4040064b918aee)) (q (w 0x91615282449727 0x21625ccc5c312b9 0xab436948598d6a 0x164e2ee85928da7) (w 0x17763678e3f02a9 0x43e087859b151d 0x3902367c3ff0859 0x3b246104a8f83e2))))) (q (q (q (q (w 0x3ec0978ee6974b 0x2ebe2a18e7c9753 0x273a5d8c08310f1 0x24da5dfc7290e4e) (w 0x176249cc939003a 0x172c5014bc186a6 0x1edc0d089ae9793 0x331c89586010896)) (q (w 0x231451387470b96 0x1f2413c88cf1106 0x1c9439c88c71426 0x11220d0c5770a86) (w 0x432c55344498afe 0x2f7e6eb8970979b 0x2a9a30ac615170d 0x1eda5f2c3870712))) (q (q (w 0x289c44187c90896 0x231446781811426 0x1ce41aa8341118e 0x1d1c3928537196e) (w 0x89c7e141818afe 0x331c4068cb6844f 0x15dc2bf89368f6f 0x15442a1891a901b)) (q (w 0x2fae00f800c97d3 0x428a262c4c51395 0x289c32d4bed8af6 0x17162e2894897ef) (w 0x2e1a5fdc5cb1291 0x14525c3c53901de 0x19e40474b8d971a 0x136c290408f8d12)))) (q (q (q (w 0x17c404783e50b76 0x1852047c5770a3a 0x4e44c2451d8a8a 0x17c654d865a8a43) (w 0xcd41b48ddd1331 0x5a62bb816886d3 0x2fda30ac1db0579 0x2e1c0778855037a)) (q (w 0x1d1c2e184dd0a5a 0x2a6e37c8b62837b 0x24c24c1c4c71305 0x337c0064b8794ee) (w 0x13742968b9097ef 0x1aca5ffc0511332 0x40c18542898512 0x4546f84c2985de))) (q (q (w 0x406c0ab4c2f92e2 0x2f366088bcc986b 0x22f4181862f0ec9 0x1d8447188d70f8e) (w 0x18be2c280f306a6 0x35ea3b2c67921d5 0xefc52348939126 0x206470748bd8d12)) (q (w 0x2e965d28970948f 0x383a047c541011d 0x2052523ca47025e 0x13a444448158266) (w 0x22e666f88b89113 0x2c52183c30712e1 0x1f4461a4c478e8e 0x2eda61ac1ef1cea)))))) (q (q (q (q (q (w 0x31362bb8bb5066a 0x14f25dec1dd1779 0x3e8c7014c5b8082 0x31961a68c7c98c3) (w 0x3a22635c5391185 0x3ee263acdd10e3e 0x1fde6b481170fee 0x292c8a483351995)) (q (w 0x19e41df8a0d117a 0xe961d289088cf3 0xf2a45ecb8b1335 0x6c1e343cb900a) (w 0xf447b58eae8037 0x1a1c2b385851316 0x23a45098e250ec2 0x35fc4c3874714c2))) (q (q (w 0x25c44c989951262 0xf1e6188b39034e 0x261c4c8834d1aed 0x289c8668992900b) (w 0xf1c618880511ae 0x2ce42dd89991312 0x28a46bb4805932a 0x24c2525d0cd1213)) (q (w 0x292c4c84805900a 0xc444b881a715ea 0x31e64ca89990b76 0xad604182b515e5) (w 0x1d0c305860d122a 0x1836402898918f2 0x182c21a83e512c9 0x1d0c0d3806f15ea)))) (q (q (q (w 0x2ab400683931312 0x25c440283351402 0x26544cc860d068e 0x182e68883e3192e) (w 0x10cc24883b9141d 0x2454306c08315e6 0x1a2433188f907ca 0x2bd44c886b70c4a)) (q (w 0x23c43a048059312 0x1b544c48757100a 0x2b3c6cd8442900b 0x26643c7859d002e) (w 0x5e4c4860b100a 0x198c47c83e50c19 0x182e35b86250d12 0x175447d81cf1455))) (q (q (w 0xad44a484c9070a 0x3e04838811d145e 0xf1a15ac083149e 0xad40ff81f3187a) (w 0x264410d8c2d131a 0x1b5417983470c16 0x182c4c8421b9332 0x266410d8971034e)) (q (w 0xf8c48a8af51312 0x5e0c48c97002e 0x190a0c4c5330005 0x2c344c8421b8cc6) (w 0x11ea15ac9951326 0x3e8c56643c787e6 0x25944c9447b8886 0x283a264c3e5132a))))) (q (q (q (q (w 0x2e0c33186b70c4a 0x182e4ca89931322 0x1bc26484350922 0x141425e83b9001a) (w 0x140c64544c994da 0x26544c982b512ca 0x2e8c26485670c1e 0x1d04388871311e2)) (q (w 0x26646888c311672 0x265215ac74307c6 0x26444c6898b0436 0x25c40d38c2d15ea) (w 0x267a10dcd110622 0x1d0c3318189185a 0x30c44d38b39134a 0x69c5d141899a22))) (q (q (w 0x86c4ce81891346 0x26246188017056a 0x26340de89988313 0x1e445c5898f1316) (w 0x2e620d3c9711746 0x26744cf88fd03be 0x1ef471680811342 0x1dbc7a780e11332)) (q (w 0x18fc84c8309079e 0x6240d3822305fe 0x1c4c3878c2d0e86 0x20c48b41a78e82) (w 0x1dbc7a787bd1c5a 0xbfc31f9099079e 0x1d0438787430446 0x38428b8b668437)))) (q (q (q (w 0x2e2c296885b122a 0x180a15ac189131e 0xad44c644c983a2 0x1e444cc898b185a) (w 0x1d0c0d3821b130e 0x28445138202834f 0x12844b442038e56 0x198c6068a3511ae)) (q (w 0x189439586b70d12 0xad660a821b8e8e 0x6f45d68a2715ea 0x2e2c3a385770d12) (w 0x1e444cc854501de 0x261c3a18189131e 0x275c34889ca8a2f 0x147415a89ce8c07))) (q (q (w 0x23744708a2714e6 0x180c2bb8c0d11ae 0x145c61689990e8e 0x1e445c581891672) (w 0x193215ac9870e86 0x86c2bd85f513e6 0x189439590cd182a 0x86e34487470cc6)) (q (w 0x6a28bcc2d1379 0x284c4a38ebf0ca6 0x23a42508497141a 0x1a2428b865b0be2) (w 0x336c4df89c90cc6 0x62459c82b51386 0x1d0c3c88e2d1716 0x50442d401b930e))))))) (q (q (q (q (q (q (w 0x1d1c2bb854509ba 0x69c00d89908283 0x216c0708a2c8037 0x30b44e684dd0b86) (w 0x1e444f285770106 0x2ce44ef872b0e86 0x14b461689cc856b 0x86a15ac921056a)) (q (w 0x30b44e7821b8d6e 0x1d7446b8a271672 0x125e3a38b8b0d12 0x196c7f086d90005) (w 0x289c44184970a5a 0x15dc3ae88d711c2 0x1d0c5c587470d12 0x2e2c0d382b51332))) (q (q (w 0x6c4c387430f22 0x10dc1dc89468007 0x35d44748491141a 0x1a243a38663219a) (w 0x8541599040856b 0x28345dc8ebf0dba 0x125e33188e911da 0x96c1598235109d)) (q (w 0x97228ec0832082 0x223c1598af1222a 0x147410a8ebf160e 0x1adc33186890106) (w 0x28ec4ea891f0e56 0xad22f8cb3913ae 0x246c04185170b86 0xc4e189c11392)))) (q (q (q (w 0x1d0c3c8801b0be2 0x2ce40d389871716 0x85c58340038312 0x13e200dc2bb0d1a) (w 0x69e26e852d0aee 0x266210bc7110e81 0x58a28bc0511876 0x9fc11545f187a6)) (q (w 0x13b42f287d48457 0x180e1b389708bcb 0x62a306cccd0a09 0x4332307c73309ce) (w 0xe34662464396e2 0x25c21b3c36705da 0x198c624438da0d6 0x86c5148d7a8c9b))) (q (q (w 0x1a463818a568437 0x25c23c7c1331dc9 0x68465b47bd9a5e 0x20520d0c5430aee) (w 0x26bc55347d587f6 0xed46b883b0900b 0x213e09b8522902b 0x3182447c3fb1eb5)) (q (w 0x2a7448348ed98ba 0x1a6e34d897091e3 0x2bea08ac11512e1 0x15ac27149078986) (w 0x251e2e08b2c89c7 0x311a083c10712e1 0xbbc4b849658e56 0x25a610b850685df))))) (q (q (q (q (w 0x267e8668a291649 0x1b7e35e8d7d0dbd 0xb5c5fa81b50335 0x1274213419b9482) (w 0x4d46d741b596b2 0x87610e897085af 0x25c228dc51b12e1 0xc244b84305860a)) (q (w 0xd661ac89708613 0x25c21b2c36512e1 0xc344b8430b8616 0x4661798118861b) (w 0x25c208ec2f30239 0x3ec4b840ff81fe 0x40e081897081f7 0x25c2085c10b12e1))) (q (q (w 0x8844b84117822e 0xdf6179837c8443 0x25c2176c2ed12e1 0xd844b8435f86be) (w 0x88e111897086c3 0x25c2114c22912e1 0xbcc117422d845a 0x8ce1798232845f)) (q (w 0x25c21bac37512e1 0x2c744b849af9492 0x272e5888970937b 0x25c24e7ccc912e1) (w 0x333c4b849d799ce 0x27ce61f897093cb 0x25c2500cbc312e1 0x288c4b84a0f96b6)))) (q (q (q (w 0x28b661b89709447 0x25c225cc4b912e1 0xbcc66e4a35997e 0x29266a789709477) (w 0x25c2536cce312e1 0x2ed44b8446388c6 0x2b3e6868970959b 0x25c246ac8d512e1)) (q (w 0x31bc4b845ef8bde 0x28ce519897095e7 0x25c257dcd8512e1 0x32b44b84b079c22) (w 0x2c467218970961b 0x25c258ecda712e1 0x3b5c4b84b599d96 0x2d9e764897096b7))) (q (q (w 0x25c25b8cec112e1 0x3d044b84ab7956e 0x2eb679989709747 0x25c25dacfb712e1) (w 0x3de44b84a25944a 0x22b645689709787 0x3b7a5facf5f12e1 0x37dc4b84c0d85e6)) (q (w 0x30ee7b18970986f 0x25c261ecfef12e1 0x36c4b84c3f9f96 0x311e737897081b7) (w 0x25c23e8c7d112e1 0x3e9c4b84c499f9e 0x2ac6558897098df 0x25c263cd09912e1)))))) (q (q (q (q (q (w 0x34cc4b84c7ba182 0x2ece5d9897098fb 0x25c243cc87912e1 0x452c4b84c81a2be) (w 0x322e7978970990b 0x25c254aca9512e1 0x318c4b84c8da2c6 0x1196232897098c7)) (q (w 0x25c237dc6fb12e1 0x205c4b844ff89fe 0x2ab65568970902f 0x25c23adc75b12e1) (w 0x18dc4b84c7398e6 0x1cfe39f89708c6f 0x25c2568cad112e1 0x1cc44b84c5998b2))) (q (q (w 0x2dd65ba89708e63 0x24b2647ce2912e1 0x9b44b8492d85e6 0xc9e193897084db) (w 0x25c2214c42912e1 0xafc4b843ed87da 0x324e1798dc2857f 0x25c225ec4bd12e1)) (q (w 0x3a244b848999132 0x1da63b48970993f 0x25c242fc85f12e1 0xf6c4b84aaf955e) (w 0x2a6654c897087b7 0x25c2497c2f3125d 0xbcc4b74ca39d1e 0x329e8ae897092df)))) (q (q (q (w 0x25c2489c2f31225 0x2ad44b84abb9576 0x11be2378970956b 0x25c22c1c58312e1) (w 0xbcc58b4a5b94b6 0x32a67dc8970962f 0x25c2655cfc312e1 0x1ff44b849dd93ba)) (q (w 0x32b672089708ffb 0x25c25c7cb8f12e1 0x30a44b84a8f951e 0x89e11389709853) (w 0x25c2165c2cb12e1 0x3044b8445b88b6 0xbce179881e8183 0x25c240fcba912e1))) (q (q (w 0x43c4b84ba99762 0xda61b48970821f 0x25c23bfc77f12e1 0x30d44b847658eca) (w 0x30d662689709763 0x25c2626cc7512e1 0x19e44b847f78fee 0x31d66b289708cf3)) (q (w 0x420a1b3c36712e1 0xf0c44b4971949e 0x283453386770222 0x1e1c3808a09118e) (w 0x289c3c486bd0d76 0x174c5e64111918a 0x1d1c344905f212a 0x231451388c71426))))) (q (q (q (q (w 0x2f021e1c8cd1772 0x173c5f245d38b0a 0x38741e148978bae 0x11c421243c38cee) (w 0x16142ec446d88da 0x178e39285e28bb3 0xd7e176835f0615 0x218a0bcc56102f1)) (q (w 0x18322b0c3850582 0x1c6c775460d89ce 0x10dc0218ab11532 0x2a12504c85f085a) (w 0x1be486e4287850e 0x293e2e1876c8df3 0x28562bf8a151649 0x24a25e0c70314ed))) (q (q (w 0xc644864be58632 0x32fe62e8992995f 0x330627388571325 0x29f46608cbf0885) (w 0x4ac4cb4cbf89ce 0x29f62738a7c9983 0x324c2948a1b0885 0x29f4273870d1d86)) (q (w 0x33162018dfe9437 0x4ec43b8df30a4d 0x331410748778efa 0x131c76986190f3e) (w 0x191c3058998841f 0x1dec21a83b90922 0x5d4133832d1dfe 0x5d42b2847a82eb)))) (q (q (q (w 0x2bac28f803f041e 0x3b0c282800d0806 0x3d9c27388770e1a 0x3da20baca7d197e) (w 0x14a422185db1436 0x29f400584bd01aa 0x11ee7958ab0841f 0x5d423d8ec30231)) (q (w 0x320bac4e7041e 0x4d4575420f8efa 0x29f483280fd001a 0x1a6c3998cc088f7) (w 0x404107847b02ea 0x139c23d81751daa 0x406273850714fa 0x163c221860f132d))) (q (q (w 0x3ae20bac1010b36 0x2d9a107c79f05be 0x83c64f400b8016 0x245400582890162) (w 0x242ce8cc102ea 0x3efc097840f0c1e 0x3546f985df0a12 0x166c2c784430a52)) (q (w 0x1932005c4e70202 0x26444ca89991126 0x2c4c983b902eb 0x215c06a8fbf0a12) (w 0x159c27384430a52 0x4042cd858f0b3a 0x10bc8108bea8017 0x139c1e88eeb041f))))))))) (q (q (q (q (q (q (q (q (w 0x83e281820e88f7 0x14241dc847b02e9 0x215c107899309ce 0x110c7d18df30bbe) (w 0x163c2ce856709ce 0x11ee00581010b36 0x2c09d803f1439 0x4ee1fd852908f6)) (q (w 0x139c1078a310019 0x4ec795820f87f6 0x11ec263800b0202 0x3c0c107413b8bbe) (w 0x2c08085df0276 0x166c221847b098e 0x37ca005c1010b1e 0x55a080c5910b42))) (q (q (w 0x2c445bf8b81144a 0x203410d413b83e2 0x105c4e28cad15b6 0x20c4de850f0726) (w 0x100c6fe420f9382 0x97c10dc221001a 0x20c40f820f05be 0xa2c1ed809e841f)) (q (w 0x28d40fe820706ca 0x1e41ea830d005e 0xc2a145c22d1622 0x21c422e871920fe) (w 0x1e545528cd91472 0x3c3484443db94f6 0xe3e005838f2116 0x143c23dc00f0825)))) (q (q (q (w 0x38047f983e08a3f 0x7e465e879702be 0x4224005859d2116 0x262c4c68949130e) (w 0x26621f0c999131e 0xf861f0851f8a3e 0x322a294c0511331 0x53446589150632)) (q (w 0x13c452e898f0826 0xe244c383e11332 0x2e521f0c28f0706 0x103c18445658d9a) (w 0x182e10487d08b1f 0xd0a307c7130611 0xd4c12643438a5e 0x6be39281ae849b))) (q (q (w 0x36b230cc9391285 0x1a8431e464d8396 0x4d40aa43cf879e 0x20523bec06d02ab) (w 0xa1411748578f2a 0xbfc31e85090052 0x1912438c70f0e22 0x373c21b48778446)) (q (w 0x20541b68c989127 0x2424853436d8f2a 0x19b434487de902b 0x232e0e58a148fbf) (w 0xc1a45dcca11175 0x572484c375020e 0x7e415f4939820e 0x286e0848eea857f))))) (q (q (q (q (w 0x28c649883531331 0x223679d8a0b1119 0x110a53ec4570b69 0x18f4219845908fa) (w 0x282c274871b07a2 0x110a446c88d1e76 0x27fc2cd8fa31ac6 0x340368eaf07a2)) (q (w 0x166e44687cf1e76 0x29f2505c4b51ac5 0x148c2178c910abe 0x1b409a8403111e) (w 0x56c05f825c885f 0x115c026804f09aa 0x44c6e984331182 0x166c03689d717a6))) (q (q (w 0x3abc3e78f3b001a 0x44e1e8888d1436 0x27c44ad89511195 0x1ea439d89db1286) (w 0xca43a0855d1cea 0x11f40268c9109aa 0x342cd842f13ae 0xf4450d87cf1e76)) (q (w 0x3abc22b84910226 0x340368433111a 0xf4444687cf1e76 0x3cec006806d086e) (w 0x13644687cf07a2 0x32089ce3f086d 0xca644687cf1e76 0x10be3a186eb04b9)))) (q (q (q (w 0x275c21788710e81 0x223479d87cf0226 0x1340368433009e 0x44e194899707a2) (w 0x22344eb8d5f1a49 0x1b40268433009e 0x44c5e9811307a2 0x341e8888d13ae)) (q (w 0x13679d888d0f9e 0xc641a98d8d16f9 0x5cc29b8caf17ca 0xd4c46140f781ee) (w 0x250c4e9853903ae 0x3dc49389f113b6 0x18f434386e50e86 0x132c2638491009a))) (q (q (w 0x1d044cb40f787a2 0x5ce026812a8227 0x148c07b870f0226 0x1654775801f1926) (w 0x12cc22184e90abe 0xf44219842d08ae 0x2d5a07bc567009a 0x7c04241138f3e)) (q (w 0x187c58b820d1dd6 0x1341e88e3d0226 0x2163cf889b098e 0x1ec00f8b171dd5) (w 0x954117411387a2 0xca66168996845f 0x2142f4442f82e6 0x3dc042c4151182)))))) (q (q (q (q (q (w 0x5cc0268927085e 0x14e40eb88c289ab 0x13541fe8aef13b6 0x3dc2b389f106a6) (w 0x274c4a1804d124e 0x1bc21fec42f02e6 0x12140b1827b045e 0x32444968dcf0052)) (q (w 0xff46a58d450d3e 0x10bc02680f707a2 0x2dbc12780848053 0x1341e889270052) (w 0xa6217817301ee 0x6243cc88710e75 0x1bb2042c3d1082e 0x214460869f0f1a))) (q (q (w 0x58c20a842b090a 0x3dc21780291672 0x226c2da402987a2 0xbcc38d806f079e) (w 0x244c4b78eeb1a8a 0x1341e88029000e 0x13ac4b181188053 0xa4282850d0e36)) (q (w 0x110a014c04d07a2 0x341e7806f1e36 0x22fc38d84e9181a 0xa41e8850517f2) (w 0x342598558810b 0xf442758443181a 0x110c25986ce81ef 0x3dc5c98eea8233)))) (q (q (q (w 0x2142d485970232 0x224a07bc3d10052 0x2142cb80f70226 0x32014c3d10052) (w 0x222438d811916ea 0x217c08a8b271dd6 0x32042c3d10052 0x3de1e8802910be)) (q (w 0x44e08c84bf093d 0x4665ba871b1465 0x4641e8811301ed 0x14dc2dc40f78052) (w 0x247448f84ad1b1a 0x1344cb90fb02c7 0x12442b389ff010a 0x405c314849f0996))) (q (q (w 0x464006870f1dfa 0xa4282855f10be 0x5ce07b84e907a2 0x43ec0b1cbbf02c5) (w 0x8be5f1898c8313 0x5cc43b86e904b9 0x1c3c3a08043009e 0x217c08c800d093e)) (q (w 0x58a0b9c3d10052 0x1bc4af89970642 0x3bf43a081730866 0x214026870f0c52) (w 0x14142af856713fe 0x127c265849109d2 0x217c08c80f7001a 0x10ca0b1c3d10052))))) (q (q (q (q (w 0x3c920b9c4032042 0x265c0c4840518b6 0x1b8c372874302e6 0x58c59f863d0446) (w 0x157c24f84910996 0x13a400685050ace 0x21408c80f713fe 0x1341e8802910be)) (q (w 0x21627484428053 0xc2207bc2410f71 0x2b9450741198206 0x1b2437841638ee2) (w 0x6260348a0a82e7 0x9065088a2714e9 0x32127cf4f0619 0xbce7df8c370206))) (q (q (w 0x28445788c330a25 0xf3e2e086b907e2 0x289c50885c314e9 0x6062e1818087fb) (w 0x35ca01ac0350f75 0x20c41fa44158b96 0xee01d8c0087eb 0x552215c4a517e5)) (q (w 0x3d7437c415580ca 0x2bc435b872b0dbe 0x23345dc88c5144e 0x35f414886f8885f) (w 0x3384294449f8e56 0x12fe6328528895b 0xc2a26ac5ab1591 0x1d4c1b344e99742)))) (q (q (q (w 0x1c0472f877a86cf 0x325456444eb8e8a 0x14362b385a10b22 0xeba289c5a11589) (w 0x176c22145599af2 0x1cdc2a385488abb 0x15241bc89ac8a93 0x257c39f8d2086f3)) (q (w 0x1dda2a4c9ad0d0a 0xc1a2c8ccd91b56 0x166e177859794f6 0x420a2d0c2210619) (w 0x2b620fcc1f91916 0x16741d987791fe6 0x16a662885ea8767 0x16ae6bb8a29184d))) (q (q (w 0x2bc451386f91a2d 0x7c61045c18d6e 0x187e29d8f648bd3 0x1ae62e5854d198d) (w 0x6b2355c7490d55 0x4401a41ad8cce 0x296a008c4270842 0x262a01acb53174e)) (q (w 0x2d744a246cf9bd6 0x2f844c546e3901a 0x1ba63e489988dcb 0x181a375c1db16f5) (w 0x263237cc4ab03b6 0x1cee4c7898b003a 0x16c23a4c20b1fd1 0x382a2d8c43d0882))))))) (q (q (q (q (q (q (w 0x5e45d646918d22 0x2d9c006860306b2 0x16343c789e51876 0x29fc53d85b48f1b) (w 0x10c8108e9f0abe 0x3a140ac90af0416 0x279422e858d026a 0x97c4af445d9876)) (q (w 0x1e666f483b48b6b 0x42c4c787492105 0x82c623800c8e93 0x20c63ca8a6c8f53) (w 0x263a438c6030619 0x1d264c687490f52 0x100c00381b71bf5 0x1c7418341b780da))) (q (q (w 0x1e7c16683b68f53 0x263c10588b4859b 0x1d264c68749026a 0xc1a43bc9dd0f19) (w 0x41c43848898e3e 0x8c3c683de90e3 0x337c74b86410d42 0x222c66886290e6a)) (q (w 0x321efc681132a 0xbbc18446a194de 0x1b4006888d81f6 0xf7e4af83df00f2) (w 0x255c18381c306d1 0x2a3c07d82ef188e 0xa8400685430aee 0x19cc03688770d42)))) (q (q (q (w 0xa861ef802112be 0xc1a1efc6851311 0x3ec1778cb7066a 0x1d5c3c6800d0d9e) (w 0x26242a6895f07be 0x21a40ed8a9a90ef 0x23ec4068931094e 0x1c4438833513ca)) (q (w 0x153401089cf0046 0x257c1ef898910ee 0x21de07d800c80e3 0x2d1462486fd16d1) (w 0x34f2447c9891322 0x146c2fe8a7f0e3e 0x233c4988883020e 0x129c3938b2b10d2))) (q (q (w 0x21a430189309127 0x33ec4c987271126 0x262c47d84a7111e 0x10c4fa89890d9e) (w 0x4d422e80650082 0x1d5c4af83df00e2 0x6844a4407180a6 0xa8443b878f111f)) (q (w 0x1b403c878d1316 0x1c63a4898d00e2 0x2ebc4c286731325 0x16ec70586fd09b6) (w 0x342a184030a46 0x38408580fb153e 0xd94113407982b2 0x262c31681a0844f))))) (q (q (q (q (w 0x340858c370516 0x72c03c812f026a 0x257c49889490afe 0x1d244c68977137a) (w 0x2e444e1407980e2 0x2b9c39c86fd0e4e 0xa2e43e887f14ce 0x13ec37e83df0e71)) (q (w 0x21f443f8a6715ce 0x231c5338b6c8543 0x203407080311cc2 0x26243a481070b1a) (w 0x203415083df144a 0x3842c689f5020e 0x257c2c6898b0e92 0x11744c542a180f2))) (q (q (w 0x21de1bf86b88f1b 0x26244a4854d06d1 0x23940e1878d174a 0x262c273897702ba) (w 0x27840e58b308f1b 0xe92449c93d12aa 0x12944ca43a5979e 0x7c4847489b9312)) (q (w 0x22fe0d0894c916b 0x1e341ef88b5111d 0x263403880790542 0x23d2038c95f0e92) (w 0xefc56688810af2 0x1e6467883f118e 0x24f44aa85790c99 0x1e44c842a18a86)))) (q (q (q (w 0x257c39287391312 0x150c038899914f6 0x43b404440798e92 0x4cc45a85e7139e) (w 0xa0c1bb819502fa 0x205c5688c7d0e3e 0x41c0fe8c591212 0x29ec4c6873100f2)) (q (w 0x27203cc0711332 0x159c3bd819d0d52 0x10c29585bb0bfa 0x4d446781531106) (w 0x8a41d2800d0e72 0x20c43b4871f045a 0x205c568872514da 0x41c0fe8c591212))) (q (q (w 0x17f204ec54314f6 0x10c29585bb0dca 0x233c09a888302a6 0xbbc1168739001a) (w 0xc3453f87250e3e 0x150c2788a7b0b2e 0x2db20cec3a5013a 0x299c44189310af2)) (q (w 0x262439c88c7119e 0x3401885430e4a 0x274070810b01f6 0x2634038899900f2) (w 0x41d449843778e92 0xddc0ce87250386 0x1e404e8543074a 0x26343a480711332)))))) (q (q (q (q (q (w 0x115c62a86f4833b 0x116c82883af03e2 0xb2c34f8b8f1baa 0x1e404e819d0f2a) (w 0x29ec3a485f3131a 0x1e627880711332 0x24d204ec795171d 0x25620cec94d0c9a)) (q (w 0x67425289410c9a 0xf7e07d859a86ef 0x42f222bc22d1955 0x29ec22b800d026a) (w 0x1c44cc820707be 0x2822cdc079131a 0x19405383910152 0x9aa032c207000e))) (q (q (w 0x32ac01280a1970a 0x19400689cf044e 0x166c3988d41075a 0xf7c53d87490be6) (w 0x266403c8207013a 0x2841d640a980e2 0x35044e78227004a 0x205c0aa82ed001a)) (q (w 0x81c05481071212 0xf7c53d898d00f2 0x2e92012c0711332 0x262c03cc58d08ba) (w 0x2634038899914f6 0x265451c862c8143 0x2a653d895f0d02 0x180457085cb12ad)))) (q (q (q (w 0x233c50688830542 0x1a1c2a18739118e 0x1ef410a87190eee 0x41747a3800d1956) (w 0x212c40582ab055a 0x1cc42b385b10722 0xb2c51c845b075e 0x1c941ef895f0f2a)) (q (w 0x29ec03c81fd0152 0x32b40e181f10be6 0x2a0c60e88f482ab 0x23da113c20703fa) (w 0x15e42dc864d0956 0x1ce44678883044e 0x1c940548155132a 0x32b40e181f1040e))) (q (q (w 0x23c466840a98a86 0x2a4012888b16ca 0x1e44af87490142 0x2634038899914f6) (w 0x1bf427d898a804b 0x1ce439f900c80e3 0x21fc5338ae700e2 0x27d41d2860710fa)) (q (w 0x286145860080f3 0x2a62a1820f1385 0x148c19d85bb0142 0x36c5598879149a) (w 0x2860ac80e10be6 0x16e406880352019 0x299c03c807106ca 0x27d41d2860710fa))))) (q (q (q (q (w 0x42c0a580a080e3 0x1e6041881f0386 0x20c56f88790435 0x88456f40a1903e) (w 0x83e56f802482ab 0x6744c58c490541 0x220c65b83351fa6 0x20344fa8739119e)) (q (w 0x87411187250437 0x36c05082df041e 0x1d24012898d0be6 0x83c57f825e841f) (w 0x36c4c680a105be 0x83e3a485f3004a 0x41c0fe8b1b02a5 0x26340128155041e))) (q (q (w 0x129c408890082ab 0x19ec7b285b9118e 0x2ebc5828bc6841f 0x344aa82278b96) (w 0x3212fc9c1127a 0x26b41fb894d044e 0xe4c4fa825f041e 0x2c841ef80a10daa)) (q (w 0x1d6c136879505be 0x70c39285f301b6 0x8544cc809d040e 0x1d4477b42278442) (w 0x2adc0a5870d0e2e 0xbb45ef425f98c6 0x95c18282a50e32 0xebc12f8567044e)))) (q (q (q (w 0x29ec3ca826d013a 0x17cc4c681551332 0x55601282df0e92 0x16b2113c3df0019) (w 0x23da145c3690b96 0x346c4a6892b10d2 0xa2e39287470516 0x235400642a193ea)) (q (w 0x13bc2928bac854b 0xa841d48a7f001a 0x53c1138999054a 0x70c0fe81f102a2) (w 0x17cc06d80a105be 0x53e03e807700d6 0xcbc10d87d9178d 0xc343d483ad043a))) (q (q (w 0x36c05082df14fe 0x3ec46a8bad0be6 0x86c1b48d1a82a3 0x27d416f815106ca) (w 0x53c2f980db0142 0x146c39280fb11aa 0x1dc035800d05de 0x1d244c6802502aa)) (q (w 0x41c23242279332 0xd9468f821a8543 0x28416f88d502a2 0x26642f9814f01b6) (w 0x3407d82a10e4a 0x1ac4c68749044e 0x89e012815500ee 0xa9649e81db1919)))))))) (q (q (q (q (q (q (q (w 0x3124155c7d31269 0xd9410d8d21054a 0x3407d88d502a2 0x28416f82a10e4a) (w 0x1dc03585f301b6 0x26b20a8c14f00fa 0x1ae44a7421b917e 0xdfc5e3821b111e)) (q (w 0x1ea41d6821d0fb2 0x180c438816d14fe 0x94c07d8bad11aa 0x26641138151001a) (w 0x17cc06d80a105be 0x53c03e807700d6 0x26343a4802502aa 0x1d244c6814f013a))) (q (q (w 0x2720a7c155004a 0x5463ca826d04be 0x26b44a788770759 0x180c0fe82a10a92) (w 0x5444cc86e30aee 0xb7c050814f0ace 0x17cc01280db131a 0x2dc45fa40a18e92)) (q (w 0x1b8c083860303fa 0x53e2b385f30f42 0x3f620a8c1071529 0x29ec2d0800d026a) (w 0x15e449a415587be 0x272c7e9416d935a 0x544372422780d6 0x17cc06d814f0ace)))) (q (q (q (w 0x2064773414f8e6e 0x25e429141518b42 0x52c0068ab3036e 0x7f437241b78216) (w 0x53e2f980db029e 0x20c4bb81b702a1 0xf7c53d80db195a 0x97e0708070836f)) (q (w 0x16e2136c5f301b6 0x1c941368b5b201a 0x53c0e18207074a 0x36c0db89f514f6) (w 0x94c13642a18be6 0x20445f3426d820e 0x6741bb88930bfa 0x85446388cf1106))) (q (q (w 0xbb480683050e72 0xb741d6806516a6 0x36c4fa8a7b04da 0x42c00681070be6) (w 0x29a032c72507be 0x29ec11340a785ba 0x271466d8c02833b 0x14f41558b6d044f)) (q (w 0x5ec0df86d10092 0x220c5dc85fd0b76 0x231c46788cd14ce 0xc14038873904a2) (w 0xb145a982ed201a 0x67415983a3151a 0x19461280a7074a 0x3401881350e4a))))) (q (q (q (q (w 0x554070810b020e 0xf7c0db89f50542 0x53c2f980db14f6 0x31240d089548093) (w 0xbe2032c725044e 0x41c43887a904a2 0x1cd439285b904a6 0x309416282dd029e)) (q (w 0x1243d08a8d06b2 0x192038c7370be6 0x86c03887250f86 0x2d4c1d28c25201a) (w 0xacc54682dd06b2 0x266439b87a1029e 0x17cc06d89f50092 0x7f4103828a80cb))) (q (q (w 0xcd461283b70386 0x36c4fa900d196e 0x81c12f40718be6 0x36c1db8b5b0386) (w 0x27d465b40a78be6 0xcd41b2803501a2 0x36c0328071014e 0x1cdc2f987a1029e)) (q (w 0x32da032c0491332 0xd6434c833b0152 0x1e40a8833506ca 0x207c656808310f2) (w 0x53c024899900ca 0x263401280db0142 0x263419487490be6 0x12610390bc804b)))) (q (q (q (w 0x56402188890a4d 0x47c5024065826a 0x1e616290f280e3 0x694239829b1009) (w 0x256c43e8279070e 0x397453588c31432 0x427c7ca8e9914ae 0x13742bb81c303e2)) (q (w 0x170c3a3872d0a5a 0xa6c2b688b08143 0x1a2413c832508e6 0x3a6452b8a6b1186) (w 0x14b426e85771f2a 0x32053c5c30e8e 0x14b446140a99622 0x5460988b54829f))) (q (q (w 0x7c40aace850019 0x273c0ae417b8182 0x29a0bdc1f102f6 0x1c6418340a781e2) (w 0x27143718bb2833b 0x1ca43b389bf1382 0x31f20d2c50f13fa 0x142a0bec19502fa)) (q (w 0x231c2b38a0d1626 0x1ca429b8add1766 0x3b420dbc98f032b 0x13447f894d1106) (w 0x1ce44c88e63119e 0x1ca429b819504a6 0x65634080011316 0x9410dc00f1315)))))) (q (q (q (q (q (w 0x29fc5e5899684bf 0x2664012852904be 0x9b653f874084bf 0x265a145caf5132d) (w 0x6dc4c8426d84da 0x36c64782e50e3e 0x9b41868215034a 0x9412f89950eae)) (q (w 0x263c2e18194834b 0x1c7c17686c1040e 0x6945ad830712be 0x9b439b87a1132a) (w 0x854012825f0eae 0x2a345994195861a 0x3040fe85a10c6e 0x5f20d2c30705da))) (q (q (w 0x5f60fe830d0506 0x6940be845702a9 0x7f418380c105da 0x143c39d4155832a) (w 0x6564cb817d8be6 0x3a140ab8acf060d 0x55410580250a1e 0x2a60a880a882ab)) (q (w 0x20a8c17b02a9 0x6964c581559a3e 0x8474280c10019 0x310a0dbc15d061a) (w 0x110431d8a5709a2 0x36ec28483e711ca 0x262c3a387570e3e 0x2d6c4af911912a2)))) (q (q (q (w 0x7c40fe81c30a1e 0xdc39681b7040e 0x5441768de9004a 0x6944e3425f861a) (w 0x143c650825f1ba2 0x1c7c01281b703e2 0x3dc135426d82b2 0x2d6c1148e81159e)) (q (w 0x265c0aa800102b2 0x29fc012850f04da 0x7c40a8830d0f52 0x26b207bc2ed036e) (w 0x131400784b1041e 0x33642b389970a1e 0x266429487950ef2 0xc3410a819d01ee))) (q (q (w 0x6dc10381c302a2 0x3de01280370e5a 0x276c4e380a113c5 0x3de07b83068143) (w 0x3a020aac0db1899 0x22412f800119be 0x29fc0128b5b060e 0x840db82070f52)) (q (w 0x6920dbc30d01ee 0x8401281b702aa 0x5564cb80f7061a 0xf7c3ca86390b21) (w 0x3dc01081551332 0x1cf40a8819d061a 0x55a010c15114fe 0x23ac0e18b4700e2))))) (q (q (q (q (w 0x15dc3a387871aa6 0x3340538a8280e3 0x21041b88d15001a 0x70c5cc895b12aa) (w 0x192445840a7804a 0x1e0413c832508e6 0x2f7405383890142 0x70c7ca8f9b029e)) (q (w 0x15dc038837f075a 0xb7c06d898b09ba 0x1cb436a8b5b0b42 0x263c012850f12a2) (w 0x5440108e2d02f6 0x410188b080e3 0xa6c43d832508e6 0x53c5ee899704f2))) (q (q (w 0x354c7ca8f9b213e 0x2862bb84dd0386 0xe43fd80f10f61 0x9e414d832506ae) (w 0x53c5ee8e5d019e 0x354c5cc8f951f36 0x94a053c57709ba 0x37a417182ed0a36)) (q (w 0x60c01c87aa819b 0x28145eb80cf0032 0x2d1c5ff81a70ec2 0x23a44758a671426) (w 0x3341d6837f0f0e 0xe4c2bb80a1014e 0x38b436a8025027e 0x19f43c040198e8e)))) (q (q (q (w 0x23944cb81c31322 0x323c026871f071a 0x1c44af80191316 0x5ec4c789510e5a) (w 0x143c0a880211c5a 0x14dc4cb4019804a 0x263c716802500e3 0x104a00cc1510032)) (q (w 0x202c6af85911466 0xebc38f82ed0722 0x26643ca82cb0b2e 0x143c010817b0032) (w 0x544186819d004a 0x1b0417683068033 0x54400c820b0f3e 0x82c4b84019861a))) (q (q (w 0x28600e89968043 0x401463789dd1fed 0x84012879d032a 0x28401240a7a106) (w 0x4f4637898a819b 0xd9428782551906 0x33c79b8a84819f 0x94742815d02ae)) (q (w 0x29c61880cd0416 0x8600c80212106 0x254c49d81c71205 0x2d844ba40a784a6) (w 0x240440687470b86 0x1a042dc40cd926e 0x12ac0ed89970a6e 0x15fc012850f202e))))))) (q (q (q (q (q (w 0x24c447d8a7b1332 0x33406d874312be 0x26643018335004a 0x2067c98f14f6) (w 0x844c740f18d02 0x170c8ab896681ef 0x33c07b852d0e8e 0x29ec4cc8335004a)) (q (w 0x3a72067c0190042 0x15dc4a8874716be 0xda0a7c98f0a1e 0xde0ae807f0e86) (w 0x188c03fccc7132d 0x26643a1898b08de 0x81c516837f14f6 0x143c36a8b0d12a2))) (q (q (w 0x36c4c54151804a 0x53c4c7803702a2 0x81c5868a2d06fe 0x266419a8025019e) (w 0x33e010801914f6 0x262403f8685132d 0x257c4c5874308de 0xdfc4a880371522)) (q (w 0x28b41638995131e 0x942878a85161a 0x8400c8a7b1332 0x53a01bc207019e) (w 0x265417183b506fe 0x6453d8999066a 0xdc10380cf0042 0x1e6201bcb0d004a)))) (q (q (q (w 0xd641b289951482 0x1fe0f880cf0032 0x180c19a900f1185 0x9429b8a7b1332) (w 0xdc03f80a7131e 0x265c00c86030042 0x2d3201bc0cf1716 0xee44c484a50a6a)) (q (w 0x159c579885f136e 0x22ec4b4800d00a6 0x36c4af8e8502ba 0x143c07b89510752) (w 0x1b543d08b39004a 0x6453d80370042 0x289c530899280ff 0x20343a3876111ae))) (q (q (w 0x1b543d08b3900fe 0x29ec4cc8603066a 0x254400c80370042 0x1fe012850f01ee) (w 0x1fc4ca879b132d 0x11244a4407f806e 0x3dc03f85371262 0x26643018335004a)) (q (w 0x270a03fc01914f6 0x1ad41f2864920b6 0x28441fe8d230a2a 0x47c65b876111ae) (w 0xcd406d8ee5101a 0x841ac83650c06 0x26642e1874700fe 0x9429b801914f6))))) (w 0x14f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9187433422340619829312),(2,7464404635824395861757095815282751),(5,123709488275657),(7,139102516093015),(8,8296317647994622710120197952544786),(10,37783396443445744347193414),(11,1121520013615366168),(12,869298092444385332),(13,34156213151735781605679149),(14,123703179010133),(16,1013416029299310644),(18,106113140441140),(19,116561655931021),(20,132506520821961),(26,8523427192482896879668),(27,1153027617747796020),(29,2619698892536864374823),(35,113260906135695),(36,869278850789548167),(38,125908377215129),(40,16979255381),(49,508963389251969097),(50,74356870853012241870020660),(56,136345952133207),(58,62871559003799854209179781),(60,7121231435306416414855),(63,869281599769968692),(66,117112150016204),(69,761165517469425716),(70,47189460025189667374672626098035130385),(71,609131483703406362285637804105),(77,702640713217089569),(78,1139543209829204020),(80,136354542051413),(82,1153027618821628061),(83,58336906485034886477127732),(84,60754426109895166410244148),(88,12885893145),(90,549707643026093256057979797638),(91,1004398385019617423),(92,131402243891334),(93,1022660578126969299812276125746),(94,139100905013276),(96,103364361871412),(97,1843241),(98,4422080338314117699579800034803847),(102,4300257116792352869627753522692156),(104,1080990367828877417),(110,1022571721747150195846537224199),(113,2515249074903823188992562502352900),(115,1013432526336262303),(118,37783285731455555479003161),(120,544997683157966889),(125,84122639949876),(127,86321663205428),(128,9335065932723656401095),(129,117107988783156),(131,86321931657268),(133,84122639835188),(135,8301994212603360124980),(136,34437981685325965693753933373532810295574884950047),(137,1085487370454204551),(138,117108525670452),(139,117107988668468),(140,959364588171845684),(142,7822122130718134927413),(144,623994323798635246088541937828),(146,5903647235698736742416),(147,8052963399303364421297108674666500),(148,37480131907821365579317276),(149,10201538613),(157,905329638645112884),(160,37783101291041913840508953),(161,887297097791078546),(166,1139534415212847257),(175,1153060607929049303),(177,626470506366892813178392518708),(180,309519165702428380786294259737),(182,7822320292946741272648),(183,968376734893375635),(185,8892393607403165581487),(186,9298240002411421466692),(188,995397782834741403),(190,123709286195287),(192,309521583664748075585808793629),(195,5829734127829013504060),(196,932355636938809479),(197,9076811512392852299977),(198,954846692007116853),(199,435803256654214220941869826184),(203,66496823753066854013362316),(205,544756488549490769625015885969),(208,4612231011163414634527),(211,12544348973408069525572),(214,13134568225872584286281),(215,14093861977996673802271),(216,138003139313814),(217,1085494519158989007),(218,63144982739655387939105788379632574472),(221,67103463518287554891948182),(222,37783101264014818383667225),(234,8264843959344669401113),(242,633901773564598946090261651632),(251,1085494519158907081),(252,1139534413736173620),(256,7121298999746992775313),(257,1022576255255867242151963975762),(267,2040019),(268,37783101318059662709833774),(269,139096341798996),(270,95119098552372),(272,92919806599220),(273,125905424130100),(275,7464521014883728214300663646593072),(277,1031432078687051909),(278,125905155432500),(279,117658347577367),(281,1026915284114505781),(283,716158662683582613),(288,15237506052526053187606),(290,126456656355462),(292,37783285803521946684211241),(293,59489605696771159777096836939048624165),(294,14020088513048594522141),(295,76171182140342291471171636),(297,711654512695975969),(304,564564738657337360201624387716),(305,213858904293420),(308,63140865380787426840692800519594786862),(311,111234310031324049505558573),(313,13577312605488242360365),(314,15385147564608570802221),(315,37480832969667857997201445),(317,1085498366040055973),(323,515044718680813020649050218548),(324,1135037413527748797),(325,983142),(331,108203214755541697383882799),(332,8449626715836416032917),(337,4204025344662510638139899103886585720677670932),(343,105016045453470),(346,60753540513035247768346718),(347,27203967239142594794635270),(348,2292184663456931943283924251574304),(350,37782510954694208404062237),(351,1085491218207727668),(358,8892344059559652221088),(359,132503634845841),(363,8523364153085175996551),(365,633901471333108000992504938695),(371,6815166954715201037145109479039009),(373,59488916131985557472325847239551680518),(374,12550823988),(375,12013690932),(376,1117010368754556953),(377,8449577176790337634356),(381,1032478869355378394698168442901),(383,135805055565988),(386,103366039732276),(387,103366039601204),(388,97867541938228),(389,846774597487591476),(390,103365100077108),(401,131954818097257),(403,9445872508950931791924),(404,1761400),(408,1720437186572705854),(411,279807698175895012607900786705),(414,1819487788119474205),(415,2031735),(417,4169428083102863499337),(423,1026935627428962436),(424,14020088513049064284205),(427,32945590051500394952376348),(428,106115557187636),(429,1153027618150523025),(430,1139543212245393585),(431,842263300809064500),(432,139100906020916),(433,725165861937610782),(434,106115557072948),(435,9334921798840124416052),(437,106115557081245),(438,1139543209829204127),(441,812122821726039217393512292420),(442,139100905775156),(444,954873082366861401),(446,9298010295745312423989),(453,7748189989271539518900845339451422),(455,9335137992516717682876),(459,13245325257006199382081),(460,4612122915425703477313),(466,1080973871396167761),(469,1135012671898640540),(473,77380587534781988608737468),(478,13134590742770001485897),(481,69293656058230900736189746072754233397),(482,17181909094),(483,2292167327157487853287933605117991),(484,63144901610016973332370042797693640708),(485,30226466282644251840389124),(486,1085484621943611528),(487,8376927354313403025639790586028111),(492,1117009262330716185),(493,76473450452709699157786676),(496,558512880690389039),(497,16980582625),(502,125908376657972),(506,63472928966059913287019987789740040198),(508,54504960150234700260387877024921362500),(516,39881505377466680951602715807198593159),(517,15053106167432971141196),(519,122060220711091),(520,99136381775375726545518600),(521,16980295892),(522,1720439935351611423),(524,9335137974922853712048),(529,309520676712088415186757099573),(532,53802844239533690669473844),(533,111225640025578960065405001),(535,13909353995516412297263),(540,129660873245405478073344021),(541,224306412503116),(543,436884901539864605),(547,126034354072504369630814285),(549,940940819941250607205258559565),(553,126035128835749417312296977),(554,524947030216791854562606645380),(561,77380587620358628872519732),(563,139104932864215),(565,563003284097769503),(566,7748692595044105754853928298160136),(568,1720443785253085255),(570,14093875487145215057967),(571,519972228317374269924244002286638545190956),(572,15237519560026333241417),(573,139102583201879),(577,1085493418036633764),(582,1040453574143418566),(583,9445746396066267529375),(587,7768660581177143586614182725607525),(591,115465624137407002751410223),(596,12618036867212637823049),(598,391859901187743773),(599,309518863286488021993932832784),(604,124807187562548),(606,120960574447668),(607,391859901187727385),(610,1139533865389334624),(612,106389051217826614903824401),(617,279805582297442755326731616278),(618,8052958439684968077836288243703814),(619,1080987069898621072),(620,106389051190801168647921696),(625,309520676712101926535529283616),(628,6896484784499589166412152449826868),(629,881489780646695517812570234948),(639,9113723013288842002484),(646,6896645730911677557128136445034502),(648,126457259958377),(649,9445872508951267483836),(650,12617996333166656798742),(651,12544177830024219697172),(652,125909249589285),(654,497702978959822764238860771429),(655,8322490455),(656,1040449725516734599),(657,122060220711062),(660,8322211925),(670,130857387475110),(679,106389641527147772021833753),(684,9445602263833278521502),(685,12544213862120780636180),(686,1013432526134952140),(688,2535593388461352837504377460875281),(689,29017724957496355706208286),(690,8855477612803018834121),(695,959354692097482888),(704,115465033909141841289822287),(705,761196308224581684),(709,102763159216205216163799060),(710,117108257234996),(711,8191322751509583790132),(713,9224385467181551575197),(716,4464575984432985661462),(722,139103321989277),(723,28715308972093318854197292),(724,4501514517374651056198),(725,37783101282029215551029279),(727,1135030266232471759),(729,1135030266232471708),(730,96768030212136),(731,7261830583424462606339795325353990),(732,299617156656100325165124681760),(734,940872212183241140661859500060),(736,15237519568823499866150),(738,86867928932439),(740,106389051190797869844267039),(745,309521583664707542088912445460),(748,309521583664707542089382207508),(750,60754426100887967289737362),(753,4612231014462419353688),(754,9224362949183750496415),(756,968391031027474565),(757,1612350795918647366),(759,1026937826451808308),(760,69521130793681955910107269),(767,2454411750822624829774249354067988),(769,106115556941876),(773,1013394038529761332),(774,8449599697538193727694),(775,135800693096500),(778,37782510954694208404037649),(779,940937193163751225972681711689),(780,9150598488138068492316),(782,255046177048825345263880806473),(783,13872496543862459392073),(784,9445818456958974992544),(787,309520676380042515510572097567),(791,20771662180297450013018200686637498397),(794,36573843403009611417247773),(801,309519165776215362030210318416),(806,12986944727638819987485),(809,1711436585126076507),(813,1720443784515035223),(815,2292184664666116030829683314130976),(816,1720497661591560295),(820,1013427024684064916),(828,1032479775865289179032518729780),(833,1139547059529613432),(837,4612194981816908087344),(840,2393596709359459421606418275631124),(841,255042247670936173401589596180),(842,1139543212379906212),(845,1013428127953821748),(846,37480722248671019093557292),(848,8523364146484884848772),(853,1711436583985127484),(854,9076879075184429613254),(860,37783396443450691880992799),(865,2271904729128305565936462770585606),(869,13208377720165358035017),(870,8855513641600037798089),(871,138552692973661),(873,131407076245695),(875,1693419987324821577),(879,945897415690972116777551134767),(881,1135023664799686749),(882,116558702321757),(884,208924121595996),(885,309514329519480530407497375761),(887,113945870729697660785958941),(892,106389641527147773028442129),(893,783716505653289012),(895,210013029646387),(898,309519165776233357734404456468),(901,15790962431127678763058),(912,9224480049372071608498),(925,117661972242528),(926,136905708413121),(927,8449563658843757813812),(933,886415545135241752930681544777),(945,1711436585126035516),(946,8458230304333398930565079306412084),(950,15237519568823500128294),(954,871543943390394558302225358921),(958,7933005263191407755399),(959,1085494519158644788),(961,285876298379798687533258921288085919540730566994345988),(964,210014103650366),(965,9445818447610508075117),(967,968380033428299924),(980,124807187431476),(982,9298240002969432629444),(983,216055242866692),(985,126455716831366),(986,2324523968508660645906),(987,3914940856760245861274914191540312),(988,9076883578784056729766),(989,224851335888900),(991,15384998937023700566036),(992,3579082729299831734292),(994,309512818362206001125912772628),(995,3547445),(996,208915598770268),(997,106389936747113295466668049),(998,720663361822556292),(999,959382182840967301),(1000,720660062750679092),(1002,968387732828315801),(1003,77380144848943670346776751),(1005,1153060608666992819),(1006,139103322218702),(1007,309519165776233375328939712585),(1008,3547417),(1009,9445818456958840709280),(1010,3350811),(1011,3547421),(1012,3547423),(1013,31133566511758590756855830),(1014,9445602263833009979551),(1016,3252519),(1018,3350823),(1019,120960574332980),(1020,12885336089),(1021,217707194990636),(1022,309521584181274922949278072861),(1023,224854020571180),(1025,3350833),(1027,216060075294796),(1028,37782363340203724858834988),(1030,954848891298914397),(1031,945894393228826604668931784774),(1032,1032473428561973812063675949092),(1033,222657145061452),(1034,4612194981816908103740),(1035,1139500876215558196),(1036,968358042658816132),(1037,309521583664748079433293996057),(1038,106390084249003342296588320),(1043,3547457),(1044,3252551),(1045,1108005919286091926),(1046,14093861976347406483503),(1049,5192893614550836889567513665913008),(1050,544992185599828041),(1051,15436013655),(1052,1040457422434017446),(1053,3449161),(1054,3481929),(1055,3514697),(1056,136346421878869),(1057,126035018123768025208995866),(1058,217709342736460),(1059,279805582297411222430007156758),(1060,121510330744989),(1062,3318097),(1063,999917328065093779),(1064,1720439936224075835),(1065,4612194981816908087334),(1067,1139543209829449888),(1068,77380550699842283129634927),(1069,37783101264015368273960980),(1070,141302345244792),(1073,309520676601304354207497060384),(1075,3514711),(1076,309521584181288440345229762577),(1077,9445872508950864896200),(1078,9335065932172424085664),(1079,8191345248066774179987),(1081,122609909473438),(1089,3514721),(1090,1153027619291390109),(1091,16711688288),(1094,90170222338100),(1096,1032474637598514425730978979908),(1098,990909030104015001),(1099,427883750270271519),(1100,8855504620655411175476),(1101,131954817900625),(1102,11363937476332505939988),(1103,3449191),(1104,3481959),(1106,33853243727977340482420752),(1107,16711950460),(1108,33854018585810625662386222),(1109,702645111263600673),(1110,68916188110876350577016884),(1111,8892362091551219982469),(1114,7932969233844632977544),(1115,1108003719121936531),(1116,9076838540037796208775),(1118,1121506265894813760),(1121,37782510945687011431252000),(1124,16644571177),(1129,3579051200253008257049),(1132,111225344864159682556985361),(1133,959350843269857414),(1135,8855446084306689687696),(1138,64383048216109430539526196),(1139,117108257235078),(1142,8523409190180961697925),(1148,4612194981816908169281),(1155,1139543211977195725),(1156,1139508572796952628),(1160,1040453574142976132),(1175,68915892922445920463781941),(1180,720662262310830132),(1187,106389051190802268293767200),(1198,37782510954693660795731988),(1200,15237762768151247642718),(1202,37782732329136093173129247),(1203,309521885637935051963451965500),(1204,136903963353236),(1205,8412710709691397251270),(1206,1139543211641413806),(1209,15237519568823499931710),(1210,106389641527148872808505361),(1211,968380033428299912),(1213,77380144655278989489971345),(1214,1032473428561955796015093415956),(1215,299612018463099035160114962464),(1216,12986944727638820380745),(1217,77380144799400225618002056),(1231,37783101291041914310008861),(1236,9335137994716412084388),(1239,990909030103982132),(1253,869289847180820532),(1255,103363288014900),(1259,959382182505422900),(1262,959350842464444468),(1266,968391031027605556),(1268,72845455346594921403482248),(1273,1153060604707446836),(1274,954873080286290009),(1275,103366958043230825345597513),(1276,4464621025926817505309),(1277,131956831363177),(1278,1008923978503233625),(1280,97868145918004),(1281,1720443785051881534),(1283,9187478466036428349572),(1284,8449568166842304331828),(1286,3416421),(1287,139100905914420),(1288,3383639),(1289,3416445),(1290,37782510954689810357551133),(1291,309521886043776935682948923424),(1294,1085491218744918152),(1295,12986944727638819987481),(1296,381157129215548774945545736780762153385992),(1297,1031422181135917108),(1299,3383679),(1301,279805582186631672750512799761),(1303,87421443301508),(1304,138548934582325),(1305,959382182840803380),(1306,124805576818740),(1307,108203214782563847118823462),(1308,9335137994714801250492),(1309,1135011021691519029),(1310,1153060609405583580),(1311,1013397337601654920),(1312,106115691282591),(1313,869282149525799048),(1314,108203214782563847118823494),(1315,1040453574142926980),(1316,968361341596360756),(1317,4612194981816908365884),(1319,124825760307802113252712486),(1320,7121204408210355814535),(1321,5645379301272462032926),(1322,7933050298088102748294),(1323,302093036956032015699217678368),(1324,14130642861308324216864),(1326,1376352),(1327,64987179143083960426365063),(1328,1720442135448969310),(1329,2097272),(1330,58337201659966613343051918),(1331,3416405),(1332,72845455265533977341075592),(1333,2393564522011669832017055712854048),(1336,1720443785052012638),(1337,3449173),(1339,37783433305411993647718429),(1340,8523364150336396927121),(1341,139101174472756),(1343,135802303709236),(1344,999917328266420359),(1346,106115557081140),(1347,9076838540038265684103),(1348,16979525696),(1349,1139527817807241369),(1353,549711874229559411913618800788),(1355,68627358603005040672876071147077681192),(1356,8449626716382547722292),(1358,76473450461726246140805320),(1359,84122639433780),(1360,9150274193224595308596),(1361,85767611654165),(1362,9445872508951536042172),(1363,3320765255823988736044),(1364,17181909207),(1365,1153031463823392840),(1366,103364630306868),(1367,117110606028852),(1368,117107988676660),(1369,968384434159108228),(1370,1013430326977044532),(1371,9445872513898734166068),(1372,120960709206164),(1373,1031427678694064180),(1374,14093875487145013731375),(1375,8855464099249048592480),(1376,112713432350856),(1377,1013431426824708302),(1379,1139543210634780829),(1380,841827035254919529229482885126),(1381,8117414155484079988869),(1385,16980582593),(1386,3514709),(1387,9297843613625530097688),(1390,13872496543863264813144),(1391,1085473624411111560),(1393,9335178524913900683425),(1395,3449209),(1396,36573843412016810471006228),(1398,1013431426489106636),(1400,3383655),(1402,2039910),(1403,9335052421375286984858),(1404,64987179071021967939264551),(1405,1139542110049198132),(1406,9445872508952140095664),(1408,105016045396126),(1409,4612194981816908103728),(1411,959364588843016244),(1412,8892402623948336406704),(1413,981901830849675412),(1415,56494400853596210070464161118846763012),(1416,905311496300437556),(1418,36876591366747332578648095),(1420,968358042658717828),(1421,118207768879236),(1422,990910129816969268),(1423,1085473624411127944),(1424,9445872482559699689625),(1425,871547570758171728896317431833),(1426,1711436584387518493),(1428,208915598639164),(1429,1693419987257696329),(1430,106389051217824415813804064),(1431,208915598770236),(1432,2454463750047115234822846667104288),(1434,126455515504777),(1435,86321931657350),(1436,2040039),(1437,720662262310830213),(1438,7708226811039982178460666365280301),(1440,9076816018191838306482),(1441,126457260597391),(1442,125357748035653),(1443,3449175),(1444,3137879),(1445,302091525540489566283062984774),(1447,2109610786955935926285395525107720),(1448,2109610787560398836092710112460808),(1452,66498779337639290651852852),(1457,309521885637926044763861516320),(1459,887312490618208308),(1461,1139531116677685405),(1463,1040457422299799716),(1465,1153060608667254907),(1466,1031448572971753524),(1467,1040449725516685447),(1468,102762273731957281459183645),(1471,905311496703254663),(1473,131956697178221),(1475,47152719200481452363546689),(1476,309521885637935054162676383776),(1477,16711688304),(1478,240188780772721991279255486486),(1482,1071983720276877513),(1483,4645231397704560358676136479858708),(1484,4612122915425703165972),(1485,1085497264380436561),(1486,125905154768936),(1487,1031448572635545640),(1489,9335178524913699397684),(1490,7933059321779763331124),(1492,8449514115398290841652),(1493,309521886043754414385807376404),(1494,968358592548855860),(1495,299617156656100326264434589725),(1496,716156463324733492),(1497,3002106142924628551719135365234740),(1498,9335065929424986906676),(1499,126035128817741066922393660),(1500,3481969),(1501,812122821652252239999162458182),(1502,240186967125702113060844707860),(1503,126458199482487),(1504,37782510954694210417598493),(1505,959364588171894836),(1506,12885237785),(1507,1035953272043544681),(1508,14093875487145214853151),(1509,139104933036225),(1510,63140865403075486146672815893079564334),(1512,1139543211977056432),(1513,11275280437),(1514,864776896871931929),(1516,106389936675054051691593757),(1517,106390084249006641569308697),(1519,77380587633869974691758132),(1520,85768417288277),(1524,954846692007223385),(1526,37783027504065619404734508),(1527,1031448573777313925),(1528,108312969494662),(1531,9076838540033634934916),(1533,10603995231),(1534,4868332964281059952614886513688712),(1535,1531277205459083284),(1536,2140029502325107515398),(1537,111225344864159682557190192),(1538,76473450434695301185454256),(1539,716158662683574420),(1540,13208364209366677250121),(1541,4612122915973311488029),(1543,37782695435645196773670965),(1544,14020088513050473570349),(1545,13577348635934797389872),(1546,1720442134777831503),(1547,96718234826099057001496593),(1548,103367696007569365969592390),(1549,37783101313563761341874224),(1550,12987016787981636984849),(1551,1040455223410417817),(1552,118211795779732),(1553,9482639885309171630216),(1555,1720443782971269151),(1556,959370085729984564),(1557,37783433260371048564957213),(1558,2040023),(1559,959372834509135924),(1560,16711950529),(1562,8458074321168365901035524510482484),(1563,968391031362986036),(1564,85772108210197),(1565,990910129816936500),(1566,1153060607525888052),(1567,1121513416210718772),(1568,812122821762932697843678519313),(1570,37782178872765186920652820),(1571,968361891083739188),(1573,102763306749625409193877524),(1575,462804790228369313125336558615152981753860),(1577,136905372737751),(1579,136904298913985),(1580,139098758209588),(1582,1040455223679312073),(1583,1108003719121903763),(1584,1013429776416292997),(1587,812122821762932697843544236040),(1588,1031448570488528965),(1589,37782510945686459863269401),(1590,9445746381770133455005),(1592,34155954856778656981172262),(1593,139102516387892),(1594,990909030104014900),(1595,4095641104608263618604),(1596,135802303840308),(1597,309521584181274929547153317940),(1599,91819959591047),(1600,5608481308422950846488),(1602,1040457421158686772),(1603,8412670171246765449352),(1604,102762421305909871135760404),(1608,139103053717710),(1611,16711950400),(1613,9445818456958974943392),(1614,9445746396066401747101),(1617,1085493419445690420),(1618,1720439935486115902),(1619,86321663098932),(1620,116009483796532),(1622,968384431541919796),(1624,1008916273667170389),(1625,716158662683459716),(1626,1013422629590696072),(1627,4612231011163079114812),(1628,954868682239672373),(1629,131956697145449),(1630,139101174472878),(1633,626473226044032464684051505287),(1635,4612231011163213332542),(1638,1031444175731146949),(1641,1135037413527888044),(1643,15100477504),(1645,1080990368634101844),(1647,1108012517093875847),(1650,12618104421207048380438),(1652,240188478467435059386320781341),(1658,1112506216687542405),(1664,1139516821416157327),(1665,1010265461698397453190225461277),(1666,138548934615101),(1667,9298194926832661831741),(1671,1720443782971244575),(1672,16712081633),(1676,1720442135985766462),(1678,1026930674324349033),(1679,125357748330601),(1681,12618117933655130808342),(1682,12885893173),(1683,9445818456959444811983),(1686,106389051190796770332639261),(1691,812122821762973238486863740936),(1696,106115355779217),(1697,869298093987987519),(1701,139102919499972),(1702,7932901679850289528979),(1704,959350843269759108),(1705,309520676712115439533501693984),(1706,12544222869320035377220),(1707,12986944727089064181789),(1708,12986944727089064615968),(1709,240188780772721990179206987796),(1717,122609976574111),(1718,13577871053491706593360),(1721,1720439935150284831),(1722,36876406948852789460844624),(1723,1711436585461653564),(1725,1711436585461653596),(1727,105563585749045),(1728,9445818463005818880111),(1729,1040453574143393993),(1732,108203214755541699464142895),(1733,6896269356938044451899889581867012),(1735,59490092511740755843565005894603890720),(1736,9445872508951536099516),(1739,141295566585920),(1746,945892579987693649463685537824),(1752,13208413752811003355174),(1754,106114751266832),(1756,1720439936224051259),(1757,76170591758968490734878868),(1758,33853944789827131569438764),(1759,110514207260753),(1762,12544348970109601751108),(1763,15089787958355189424134),(1764,85768416796697),(1765,1153027619290603581),(1766,1040449725382860936),(1767,132505782591689),(1768,8412674679794329354372),(1772,74357129229057800495366290),(1774,37782510945687009619083295),(1775,222657614962764),(1776,217709812637772),(1779,106389051190801168647585809),(1783,8458074323888559693652228924153924),(1785,981902929958609095),(1790,8412670171246765342852),(1791,1085478024403624071),(1793,114362699792517),(1794,8412670175095459225798),(1799,1040453574142902404),(1802,7140220300586809573380627290947616),(1803,1067478469435760772),(1807,62870636590033325060661384),(1808,88859848099756237056704551),(1809,102762421323925919113617413),(1811,13909281932424078098464),(1813,309521886043776935682680004633),(1814,16712081601),(1832,37783396443444094811209757),(1833,13872496543862660702281),(1841,36574359983904018504687648),(1843,37783285731459402226376733),(1844,1589837196834963544),(1846,13872496543863264706633),(1848,609136020496080754009288392838),(1851,108203214796074095909396553),(1852,1720437186975481918),(1855,106692315812004387575529560),(1856,1035937876733272169),(1858,87971199090823),(1861,9335178527112722612397),(1867,129757876101284),(1868,302093036476403157884106948640),(1871,1108003720128938134),(1873,139104932782273),(1877,120960709206212),(1880,812122821762932697843544301585),(1886,102762421346446116274118676),(1897,9445818456959444811977),(1906,869282149525799060),(1912,1062975420436652196),(1913,1108003719927685270),(1917,117112082899092),(1918,1108007568553951367),(1921,999917328669024391),(1922,999917328669073543),(1924,74357461301979076927676551),(1925,1139543212245663908),(1927,792726454291079303),(1929,1139528917520589001),(1930,106389641527148872540037137),(1931,1139528917520195737),(1932,7121289985950399856799),(1936,12987449133546267705432),(1939,138003609215111),(1942,8449622213886123122823),(1948,1013428127551135879),(1956,9445746397715199697049),(1959,1135039063399170237),(1960,1108007568822427783),(1961,33249039131139350811099168),(1964,8228180212511533465736),(1970,13872496543862459400265),(1976,1013396238090027156),(1977,1693419987324805193),(1981,108312164221061),(1992,125359158239381),(1993,1837528577726980174),(1997,309520677191744297348343963680),(1999,9335137998564367016093),(2000,1842018980395655174),(2001,123709689569481),(2002,1080990362527146057),(2004,106389936675054052161806368),(2006,106389051217824415410806801),(2010,2292169806060655839924442538180616),(2018,4645231397705445815918966363324501),(2019,9445746381771072995481),(2020,14093875484396838723671),(2022,1837521980522930254),(2025,7121289985950399848601),(2032,12986944727638820446288),(2034,61147003104704681136616215439278194764),(2036,761196308224704645),(2047,103366958002694580072947734),(2050,1013416029299310728),(2054,1080989268317249641),(2055,85770296369245),(2057,302091525540503080380547072032),(2059,16644751479),(2061,716156463525970052),(2062,5903674260050381176964),(2063,122060220457095),(2064,122060220211335),(2069,3505273228957730586668),(2070,12986944728738331992096),(2071,139104932995287),(2073,16711123056),(2074,9482747966750479745108),(2075,126459139006569),(2077,16980582641),(2081,2039894),(2091,9445746396615688069273),(2095,113945760035719670531948623),(2098,990909029500002437),(2099,12617969311018800898073),(2100,963883583378350217),(2102,1108016365720846471),(2104,87971199082632),(2105,2454463750047115234822846666768401),(2107,968391028611686547),(2108,8301994206003068993669),(2113,1843368),(2114,968391028141875336),(2122,1711436585126027349),(2131,1720443784716410942),(2135,959372834039341206),(2140,111225344855152481960271920),(2146,13577312602188096856112),(2147,869283245211238424),(2148,812120101089506725772176728089),(2150,1720443784716410974),(2152,869283249036984348),(2153,113945870734198511432958029),(2154,222105711403052),(2160,7859218291844841709721),(2162,108203214755541699262930991),(2164,111225344837124888237309997),(2166,74357129229057799958372487),(2170,14020088513049668362285),(2173,11275280409),(2188,786473),(2197,1720439935150301243),(2207,13134550211474074664996),(2209,725163654659670032),(2210,10201538625),(2230,13135149190774271000612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc47d8491050d 0x264c44181db1fc2 0x23844c489911262 0x1d8434286730cfa) (w 0x180c19a88c3196e 0x257c80785370e8e 0x180c39b87a1014e 0xdc0108a7b1332)) (q (w 0x29e012807f0032 0x3a140ae89dd0111 0x641d4813b1762 0x2712044c03700fe) (w 0x2a41d28967019a 0xcd45d88157025a 0x942e187470752 0x29ec4cc80370f36))) (q (q (w 0x29c4cb80890c06 0x26b2053c01900fe 0x29c29a852d0276 0x22603f80250112) (w 0xea477285832035 0x1fc5288019006e 0x66010898f0112 0x92010c5d51495)) (q (w 0xde00c858d02fa 0x9461880a11541 0x2e6201bc0370032 0x263c4988a9f0396) (w 0x216a03fc10701c2 0x254c4a780898a5a 0x29e0f88b7e8143 0x1634070807f0141)))) (q (q (q (w 0x945698999014e 0x42c07d800d006e 0x2a7c00c407f8032 0x404489da8143) (w 0x19bc03f80a10a52 0xdc012801901c2 0x2e2c4cb407f92be 0x22433980008113)) (q (w 0x262c03f895f004a 0x22a03fc0190b1a 0x940508089206e 0x22603f8ba90c8e) (w 0x92054c66b0001 0xc4f140cd8116 0xe4c05480cd0cc6 0x105c00c858d004a))) (q (q (w 0x262c044807f1752 0x2b72001c0190b1a 0x21f437c407f8dde 0x289c14b84768113) (w 0x1734347902b15e2 0x2eac1aa834110aa 0xfac1a1866d0fbe 0x26c42c28c450a2e)) (q (w 0x1cbc3a3885b1276 0x384658852909ba 0xc01b8019020e 0x1f02054c0250142) (w 0x2e2a066c529101a 0x44dc40a98152 0x3342e183eb0406 0x2ffc42a84dd0a52))))) (q (q (q (q (w 0x1ac1118ade819b 0x40688bc71d02 0x42c01289b9001a 0xc323801901f6) (w 0x332067c0a90142 0x642c6810701c2 0x9400180a11962 0x276a001c0a9006e)) (q (w 0x2a40678003106a 0xe01280370142 0xb7453380891209 0x275478785791896) (w 0x38401a823f127a 0x7426e8019020e 0x1ac4e585290a62 0xde01280f112be))) (q (q (w 0xdc0688ba913bd 0x2654078867712be 0x6407d810b001a 0x2e6a01bc0250006) (w 0x196c7f086871b6a 0x24c43748b9903b6 0x2b54513887d11c2 0x2ffc406885514ce)) (q (w 0x1b54298852900a2 0x163408380e1131e 0xdc012801d0032 0x226035895e806f) (w 0x944208037132d 0x2bd400c858d1316 0x18c4c940038006 0x20bc1e481a68033)))) (q (q (q (w 0x12847d08a671426 0x298432183f311d2 0x15dc26e80631696 0x216c07a85c30e8e) (w 0xc59c89930a5a 0x1d0c3ce898f1716 0x168c2619056804b 0x960129042806f)) (q (w 0x2662050cc57131d 0x94294898d1d46 0x2a65698998804b 0x350a012c0251315) (w 0x17548538335218e 0x125c42982510b86 0x2a409f851d056a 0x8d4616898d0d6e))) (q (q (w 0x1d0438887cf125e 0xc012804d0106 0x24f42b38894819b 0x23a45098b250eba) (w 0xc06689d50cb6 0x13435b80a90e8e 0x26343a087111862 0x4382066c025185a)) (q (w 0x284c592893d03fa 0x1a244ea865b11d2 0x30c4616898d019a 0x940548003009a) (w 0xe9426440cd8d6e 0x159c03e894d11fe 0x50c283815d025a 0x24d40fe90af0212)))))) (q (q (q (q (q (w 0x1c3c3888b250c7a 0x23bc3a08a131106 0x170c32d89b311d2 0x1b54012800300c6) (w 0x1a2434380cd0d6e 0x33e44390430152 0xeda06dc9690049 0xacc868893b0f3a)) (q (w 0x19b436d86dd094a 0x159c06d8109126a 0x1d7c3ae833506a6 0xc05488d71166) (w 0x30c44a940db804a 0x196c529813101e3 0x281c006898d00d6 0x2a41c980fd021a))) (q (q (w 0x4b4078406b804a 0x3fa47428157001a 0x410a078c13f218e 0x16ec03580f10b86) (w 0x33c06d8a27219a 0x2a43a386b7019a 0x1754050898c80d7 0x289c866806b0b96)) (q (w 0x1d1c06680cf01b6 0x2974035c6b70152 0x264402689888143 0x170c0318249019b) (w 0x257c0508c2d131a 0x94054872b00d6 0x5e00b9082804b 0x9659c80251325)))) (q (q (q (w 0x1ae4a48c0b1261 0x19a2012c0251715 0x21ac4ca40a18212 0x21a44fc89991b2e) (w 0x252449888fb1312 0xe4c3928511131e 0x56c1058049215e 0x3bcc55985ed132e)) (q (w 0x82c0128efd1d3e 0x4214006813502b6 0x39a47d640cf92ee 0x36e28889890a9a) (w 0x25b42ca8f910225 0x22cc6b6877a81e3 0x25d435b876d0ace 0x32f407889950956))) (q (q (w 0x128c3f3808c81ef 0x15fc1c488e30932 0x28c47338b25142a 0x2362e589311332) (w 0x23ec05b8af901ed 0x1e207bc9490b96 0x1e600182650466 0x297c4ca896110f5)) (q (w 0x1e405b80f101ee 0x40dc2918bd3011a 0x172c06d804d1566 0x263c4a4893111f6) (w 0x1c3439189971326 0x70c10580e1019e 0x42bc0ad804902b2 0x94001800d026a))))) (q (q (q (q (w 0x345bb8977210a 0x96c4af4049a10a 0x23658f895e80f3 0xa3205bc3251b71) (w 0xf8441640cf85b2 0x3c607585d881b7 0x3de0ee81d31255 0x43645581d5123d)) (q (w 0x2632089c7930a25 0x2944af413188f6 0xd410e8e96814b 0x43ec4c886871326) (w 0x5a473f87270256 0x1504252854f0b72 0x45144c3867f1316 0xd63ab86cf027e))) (q (q (w 0x105c301873f21f5 0x23c4c8812b0277 0x19fc000898d0e6a 0x4fc8a289871316) (w 0xd601a81d71262 0x32047c13f0255 0x148c1858139045a 0x51421283e5081e)) (q (w 0xfbc212413981c2 0x39dc27082b7028e 0x2ba427d85010ab6 0x231c53387270cfe) (w 0x233c41f88c515e2 0x2d1421341439656 0x50c09cc1450272 0x16ec0478a490c06)))) (q (q (q (w 0x220c4a489310bfa 0x233c0e681d7107e 0x105c3938b2b0b72 0x44c68541094a) (w 0x4fc8a289870cfe 0x105c07781388287 0x264418c813a81df 0x244400480ef1d7a)) (q (w 0x20fc44185fd0b76 0x252449880bd14ce 0x7340eb88c7119e 0x261c2a085b90e72) (w 0x1c944c58001131a 0x50c4c980351332 0x262c33f84a5228a 0x16c3c14009827e))) (q (q (w 0x13f469b870300ae 0x231451388c714ce 0x150439c88cf107e 0x18f45a240358cfe) (w 0x3be3bd87150772 0x1adc87d8c851325 0x2d1407786870856 0x159c4cb84170772)) (q (w 0x51470a80e281df 0x34dc01a805700b6 0x2ee4047837501de 0x233c466883f1106) (w 0x15a4367833f0e72 0x2437285770aea 0x262c4cb867f0a82 0xd658781ac8013))))))) (q (q (q (q (q (q (w 0x3c1202bc7550bc9 0xe64294405b8bce 0x38e5cc8528811f 0x14a2077c7290c3d) (w 0x303c29441399856 0x50e39582488277 0x2af20a2c95d0a51 0x150426c41478e5a)) (q (w 0x3b60768528829f 0x14a20a8c72d08e9 0x14d44a34155837a 0x5ee0058c0482d3) (w 0x1a4a0bec3470851 0x1cbc1e741838a5e 0x67614a849e832b 0x1bba0d2c5c30871))) (q (q (w 0xc6440d41a78e4a 0x6f62bb84ae836f 0x15820e3c72b101d 0x1dcc0b141cf839e) (w 0x7563978a9682c7 0xbea0edc0b30811 0x1cbc3f581ad0eb2 0x92c4af808b0c4a)) (q (w 0x60c43288a1107a 0x3ffc4308a0d227e 0x14a433384dd0a5e 0xb444af408b877e) (w 0x6b6169895e8307 0x257a0fbc2d512bd 0xb144af420f843a 0x88e16e895e843b)))) (q (q (q (w 0x257a114c2df12bd 0xb244af424985c2 0x1f603e895e8497 0x257a040c08112bd) (w 0x1dc4af40838106 0x1ce039895e80ef 0x257a033c06712bd 0x8844af406f80de)) (q (w 0x8ee11d895e8443 0x257a11ec23d12bd 0x87c4af423f847e 0x896112895e843f) (w 0x257a03dc07b12bd 0x95c4af425184b2 0x95e12e895e84ab 0x8c2121c2470485))) (q (q (w 0x20c2194231848e 0x966195837c848f 0x3af212dc5671fc1 0x299c4088bb70602) (w 0x23a12ec3bf0aee 0xfac0ea425f87d6 0xa0e2638dcc84db 0x32a01ac3e90069)) (q (w 0x24e04981ad00e6 0x181c30285c71f99 0x248c01289a4850f 0x92c13542959672) (w 0x228c0e3429783ee 0x1c2f841c791de 0xa9604184348543 0x31a155c5df0ab9))))) (q (q (q (q (w 0x265a01ec0cb007a 0x1e742f980c78e76 0xb0c34790b8855b 0x98c43a88010b12) (w 0x3ac413882638ffe 0x127422686e12192 0x9a43e48b2f0b0e 0x1af41c38ce50432)) (q (w 0x284423c883f1772 0x23341208cc71426 0x175446388c5119e 0x26544a483231cda) (w 0x17cc1c989891332 0x263427887970f3e 0xbc4156822f202e 0x8be3ce89970f3a))) (q (q (w 0x2cbc3b085730431 0x284c05089311462 0x231c1c483870d76 0x175436b8cc70bc6) (w 0xc8c29d87470006 0x245439d89951292 0x21744c689891332 0x1e5c3cf85f3045e)) (q (w 0x1aec5098268845f 0x231c2b98587070e 0x39b465b8cc70bc6 0x9062ea853b0cfe) (w 0x246a134c07720f1 0x24c2156c929001e 0xec485783350482 0x398c4c7822f0416)))) (q (q (q (w 0x4ac392811f0346 0x17540a380011316 0x4c44cc8d0f06fe 0x1b5c4628a270a1e) (w 0x16413141a38cfe 0x1d7422581b506a6 0xc4c10c8aa7165e 0x1d1c608867f062e)) (q (w 0x261c0d18ce4836b 0x30443fd8127036a 0x4c44cc8747028e 0x20fc4418bb91ae6) (w 0x284c5088a2708f2 0x231c46288cf119a 0x14ec33f86d70002 0x1754189850f0e4a))) (q (q (w 0x68e044800c824f 0x49e4a481271311 0x9a45bb90770019 0x24544c784e70416) (w 0xc4c18b89871316 0x6d62a3854d0aa6 0x56a117c0890091 0x380c006424180fa)) (q (w 0x18a436684811172 0x98e2008735172a 0xad6202823f0a79 0x5640ab807d0425) (w 0xb167388e9e856f 0xb1e314822517dd 0xb2617b82f50e09 0x1d04504870f0f59)))))) (q (q (q (q (q (w 0xf7461042cb87a2 0xb4e0448a5285a3 0x6fe2918b43037d 0x8be00384e7045d) (w 0x95c03c81830465 0xb661ee89e485ab 0x95a16ec10b1445 0x30fa16fc2350566)) (q (w 0x88418642e1973a 0x139c16242e38216 0x10e0218e9e858b 0x10a172c0230bd1) (w 0x2e741844043807e 0x572178c5ef05de 0x1ecc03c42f580ee 0x7dc2da42f78b6a))) (q (q (w 0x29c487285a683ef 0x189463b8785148a 0x2c8217cc7470e56 0x83c2da42fb8452) (w 0xc0611d804104d6 0x2a72192c2810465 0x1a7c0f28aa51472 0x10c12a41e586ba)) (q (w 0xbb40068bdf0476 0xc3418281170e32 0x8a453d8c2918f2 0xcae11e87b88087) (w 0x349a197ca7b0eed 0x3644785433b8bbe 0xd1e5ce86448687 0xd764578f2d0019)))) (q (q (q (w 0x21a1b4c20b076d 0xc0412843718476 0x186c25b8aec8603 0xdde1058f490fc6) (w 0x110a073c48f01cd 0x82c64d8c9d006e 0x9445808fc6806f 0x1f8c073822906d2)) (q (w 0x3a5a073c20b06ee 0x16e21bbc21f0d46 0x1dc006437d83ba 0x16d21c8c089071b) (w 0x245213fc27f050a 0x263c4c489950012 0x44c642858e6e 0x13dc00843999316))) (q (q (w 0x9c4874401181d2 0xc041c685b484e3 0x41c37d835f0496 0x110a1afcb9d111a) (w 0xf406480970156 0x25e07985d2807b 0x2cea02cc05918cd 0xb0446c40ab83fa)) (q (w 0xbf617e8bfe81e7 0x41ca0fbc20f03ed 0x1c74274438d83c6 0x1a1c322863f0772) (w 0xea60ff89388747 0xea21d8c24b0b69 0x13c17b43b58106 0x88c100404f80f2))))) (q (q (q (q (w 0x88c04085b48403 0xe8e19a83a28793 0x20c10589831439 0x197420680b8879f) (w 0xe62023c0470cb2 0xe440ad40b98646 0x91c1ea86a087bf 0xf8641c823f0802)) (q (w 0x4b60ae812d0721 0x190414c845f049d 0x93e3148b9d0c7e 0xa6413582ed0611) (w 0x18a43bf8b9d0656 0xfa6176830487cf 0x32a1fbc629173d 0x6b60f48095035a))) (q (q (w 0x7a6125823d04ad 0xc321fecd1f0731 0x190414c845f1132 0x10163148b9d0c7e) (w 0x3d3a204c60b148d 0x31a484a440d88be 0x109e5098a671b8a 0x2aea214c4b90531)) (q (w 0xbb45a04439994e 0x10e630184388893 0x2324226c0031229 0x1136226898688af) (w 0x116e4d180031241 0x2e9222ec4cb14f1 0x30ec2c6877100ca 0x19c039800c80cb)))) (q (q (q (w 0x1ec11285b480cf 0xacc029825480e7 0x11be11f8a8688cb 0x11ce84288db02b9) (w 0x11ca23ac0b11229 0x11ce0e1825300fa 0x11de273858d1df5 0x252a1e6c0830799)) (q (w 0x3de07b89330396 0x398c4cc8b6b17f5 0x253a23cc9950e4a 0x89c2e582b3110a) (w 0x129473186070aee 0x23345dc88cf1106 0x1d5c3d087250e72 0x36f223dc5f30e6e))) (q (q (w 0x26041a8c7c906a2 0x271412e85770e8e 0x220c23c881d08f6 0x1ce446388cf1426) (w 0x34942aa89f50e4a 0x6ec0cd80b488f3 0x2fec099816b1e12 0x398c2dc85bb0ace)) (q (w 0x13b422084a50e4a 0x5920cdc73503fa 0x28c0d581a901a6 0x88c1008bfd06fe) (w 0x10ec1d287e500fa 0x10542e4814f0c0a 0x1fa451388830b96 0x234446288cf12b2)))))))) (q (q (q (q (q (q (q (w 0x3dcc1b78b6b0e4a 0x17cc0cd89c513de 0x5fc2aa844113ea 0x28e23c8d2503fa) (w 0x5ac7848b371525 0x159c2bb894f0266 0x398c2dc85bb0b96 0x1cd427684a50e4a)) (q (w 0x16e41ad83a481a7 0x15dc0d0872512b2 0x1d5c3d080d3138a 0x1cdc69284790146) (w 0x24ca051c9f50be6 0x33a2069c5790626 0x24dc0ce82bb10a2 0x89c4ce89c319b6))) (q (q (w 0x289c57885c701a6 0x1ce44668bb9118a 0x1c9425285b91cc6 0x1641f7803482cb) (w 0x3f9416183bf0bd6 0x1adc2178c0304e6 0x3f3449f88030022 0x2834533814f0af2)) (q (w 0x20fc4628af1118e 0x23345dc88cf1106 0x388451b4035894a 0x3e4c34e87f50bd6) (w 0x67421582730afa 0x89c4e18cdb126e 0x5941c985c7006a 0x2bc42528e630b72)))) (q (q (q (w 0x23345dc88c5144e 0x16e201ac7250e72 0x26542528035101a 0xd62aa89f50e4a) (w 0x22d431482250531 0x15e40698bbb127a 0xf944c584a513ea 0x5c42958391001a)) (q (w 0x2bdc5fd81331e12 0x16ec2b386e3107e 0x1ce473185b9119e 0x13b44fa84a50e4a) (w 0x28c4ca80350e6a 0x24a45b5890c806b 0x172c2bb8579121e 0x1c942528e630b72))) (q (q (w 0x133c01a891b124a 0xd64fa85f30882 0x3f943438a3d0545 0x269409986b70856) (w 0x1cdc3d389ab1296 0x23345dc84a50be6 0x1c945fd8e6280b3 0x29940c781b88147)) (q (w 0x340ed80b309ae 0x21bc1c888b5020a 0xd8c02c80a30266 0x15d47e683130022) (w 0x16ec23485f30aee 0x233c41f85670aae 0x12942dc87390b96 0x2ce3928e6313ea))))) (q (q (q (q (w 0xc4c094847b1339 0x2cc66d842b08a2 0x16e446685571772 0x27d439287391cc6) (w 0x2ce252817f08d2 0x3f9438d86b50cad 0x4409982a30a56 0x15dc143857517f6)) (q (w 0x155c2dd8735094a 0x2ee44678883107e 0x398c2dc898b119a 0x2cc20387250e72) (w 0x4ac252846913ea 0x1b942dc40b3932a 0x322069c725094a 0x7bc05789a70446))) (q (q (w 0xe944ac831300fa 0x15e42dc864d0922 0x34c4e289251282 0x1c9439c88cf1106) (w 0x27d401a84430166 0x3f9201ac3191312 0x2bc435b842f05d6 0x2be4668bb9118a)) (q (w 0xc439284a51326 0x111402c88b5166e 0x21bc1c887250e72 0x1eec0188b3680b3) (w 0x3f9405d82e902a6 0xfe415183c109ea 0xe4402c86470e6a 0xd8c051813310de)))) (q (q (q (w 0x172c2dd88c50a1e 0xc4c4668bb90ace 0x378441487f11bbe 0x12942dc80110aee) (w 0x171c22285bf0876 0x1ce4467883f1cc6 0xd44fa812b0e4a 0x1664c489951316)) (q (w 0x2640568cbd1fa5 0x88c06580c90133 0xc4c03e81ef134e 0x27bc24883a512b2) (w 0x15e404b85b90c9a 0x34c4e289251282 0x1c9439c88cf1106 0xc6402c803513ea))) (q (q (w 0x2ff404c80ca8147 0x7bc189899b0446 0x12441d2894d00fa 0x2ebc2dc89bb0b96) (w 0x5b43928919012e 0x28c4d68319126a 0x17cc01a843d00b2 0x1e5417d403593ea)) (q (w 0x261c04cc99900b3 0x1c942dc85770626 0x9ac07c816e8147 0x9240d68e1f14d2) (w 0x450c4a588fd00fa 0xd4404c40ad82fe 0x1b5475e84fb0e06 0x1ce44638a1314ce)))))) (q (q (q (q (q (w 0x27a204cc5c70e4a 0x54c47b8b1b0122 0x2ce0bf9143116a 0x21bc0b385af0169) (w 0x1dc1c888f71636 0x26407080b300fa 0xc418980ad00b2 0x299c2f98de109aa)) (q (w 0x220c0a78d59118e 0x16ec3928739119e 0x450c2fa84910b8e 0x172c0bf80a3094e) (w 0x2664fa80350256 0x54c0c98d97076d 0x1f44f480911636 0x8a40fe80591216))) (q (q (w 0x12444c380918daa 0x1ce446788830c0a 0x329431940a38e4a 0x1a1c490837f077e) (w 0xdbc7cf8aa512f6 0x245c47989290f2a 0x159c0de83130146 0x181430084a70926)) (q (w 0x283401a86d50132 0x220c4628a27118e 0x27d43928739119e 0x2664c483191316) (w 0x233c4418be10c0d 0x7c41b640a39ee6 0x2ce6928949015b 0x284c3a3825d06a1)))) (q (q (q (w 0x16fc2e38f73118e 0x172c0598998816b 0x28c2fa80b50256 0x233c441814f0daa) (w 0x27d401a80991ee6 0x215c68083b68147 0x2ce10387950192 0x24cc4a2807d0492)) (q (w 0x124c0de890d11ea 0x18041898491094e 0x220c051860517b2 0x1b544fa8f73119e) (w 0x28e18c8099006a 0x172c4a780ad1971 0x231c5098b251392 0x2d649b87250e72))) (q (q (w 0x92418980b31339 0x1244253890100fa 0x233c44180b50c0a 0x231c5098b251392) (w 0x63449b87250e72 0x26401a89f50146 0xc400640359312 0x38407c81051592)) (q (w 0x1904138889c8133 0x3f343148aa70022 0xcc44c886bd1326 0x1bfc08887891cf2) (w 0x2b2c100845506fe 0x105447d807d0446 0x266405e8995183a 0x5fc4fa89871292))))) (q (q (q (q (w 0x289c46887c70e4a 0x233c441883f118a 0x159c7b988cd1772 0x70c2ba85690aee) (w 0x4601a85f70bf6 0x3f9431486b520d9 0xfe439a83bf168a 0x143c01880af1326)) (q (w 0x23345dc88cf107e 0x6640b383908147 0x20a405140af916a 0x15dc7e688450fea) (w 0x12051c5750ad2 0x2cdc05183310d76 0x266405e8995015e 0x289c392817f130e))) (q (q (w 0x3dcc4668bb9118a 0x70c00885770ace 0x27d401a85fb0626 0x261c02c86ce800b) (w 0x1600283130023 0xf9406f87130a55 0xe4421284ef02ce 0x252445a813300a6)) (q (w 0x16ec2fc85cb130e 0x8a43db80908147 0x1244253889b130e 0x70c04c80a30bfa) (w 0x260441f88c714ce 0x147b988cf1106 0x245418989f5006a 0x164c583191312)))) (q (q (q (w 0x264c18186290a31 0x3f9436f86b7067a 0x2d140568ddf132a 0x1c2438183b90776) (w 0x2de42808ebd1332 0x24544a48987012e 0x1f1c4c489311546 0x289c4638a6711a2)) (q (w 0x1ce44668bb9118a 0x172c2df85c70e4a 0x1418985f70bf2 0x2652048c9f5006a) (w 0x26644a484a5015a 0x261c04b81cb0bfa 0x262449889150dca 0x233c441809113ea))) (q (q (w 0x1418987250e72 0xd46e489f5006a 0xc8a002c98b000a 0x1912008c0050022) (w 0x1a8c10f80cf004e 0x172c4a480279fa6 0xdac1d6837f1aa6 0x18a40fe89990656)) (q (w 0x261c11480590e6a 0x27d468f83230a22 0x245400280110e4a 0x220c79040358626) (w 0x23ec477807d0192 0x11c2e581d11406 0x1cd40e187251292 0x144431483230366))))))) (q (q (q (q (q (q (w 0xeb41bf80271a3e 0x18a44cc832b06d6 0x261c11480590e6a 0x27d468f83230a22) (w 0x1418980110386 0x4618c8915006a 0x261c4cc8d9703c9 0x1f437588fa804f)) (q (w 0x29cc28085b5083e 0xd4c3e288dd042a 0x19fc1148027164a 0x2a8c48a86e5130e) (w 0x347c19185111262 0x4418989f51312 0x164c58319000a 0x1bc2008c7190ef5))) (q (q (w 0xa7c12140278d3e 0x11e2338998806b 0x241c0af833b0885 0x82412040598f26) (w 0x26656b891a8123 0xa4c3b6803b038d 0x21ec441874f0d1a 0x404c32f82b91ea6)) (q (w 0x28e33186b70c0a 0x2b62498a591829 0x1832057c7351e11 0x2912059c5db0bbe) (w 0x315c4cb40b58836 0x11e02389968177 0x2f60ab80771635 0x32611782691aa1)))) (q (q (q (w 0x261a01bc79f006d 0x4dc29540cb804a 0x20ac22140cf89de 0x25410f828c81a7) (w 0x191411586b0812b 0x37cc0bd407380e6 0x37e3c9815f17a2 0x23b2080c10112d5)) (q (w 0x3f41c841058802 0x4cc521878f01fb 0x55c07c83908223 0xe4405540f982b6) (w 0x4a607c812f1636 0x4ae25983fb0549 0x119209bc23f04ad 0x60c3f6414f846a))) (q (q (w 0x29020b2c88503d6 0x23ec1118201012a 0x252434389871706 0x214401d4095866a) (w 0x177c56180b282cf 0x5ae473815c8167 0x5b600681351de5 0x4cc2f081f3037d)) (q (w 0x37746e58d5282df 0x16d20bdc1cd0b96 0x19420c6c251166a 0x235c57880dd0472) (w 0x37642287f1179a 0x63e1f885d11695 0x1d1c1f885d10b51 0x23ac44f8d888327))))) (q (q (q (q (w 0x170c32d80dd1836 0x1a2435b87470a72 0x3760c986250cc6 0x17548338b492199) (w 0x30620c9c53309ba 0x66e0e385a910ce 0x6761f5867516a1 0x17e0f1805f094e)) (q (w 0x7742bf8bc114d5 0xb4c47381568353 0x89465a8072835b 0x1e7c1e7407387aa) (w 0x6ee2ce86828373 0x16d431f81830d61 0x6fe2bf8fb4837b 0x266a0e3c0631311))) (q (q (w 0x7464d389a500c6 0xca44c68b390031 0x263c4c48995132e 0x796194898c83b7) (w 0x81e4cc83111511 0xe0c4598c01149d 0x23ec51580f30702 0x56c47381ef0062)) (q (w 0x20c1508a2f02b2 0x6c21f830f1292 0x3344c38d7f0cc6 0x262c48a86b7004a) (w 0x2ce419482071326 0x7942e18529082e 0x6e4ca899703b6 0x774079c0cb1229)))) (q (q (q (w 0x6e4cb801b03ae 0x31aa0edc0251229 0x267a10fc57f06a6 0x87c14a82258b86) (w 0x246c012899c843f 0x265c10f89948457 0x8d63d28742843f 0x87c1c982398eae)) (q (w 0x87e4cb81e50036 0x77414a82251329 0x7944cb821f03ae 0x6e4c789310036) (w 0x229c4cb421f99ae 0x906188821e844b 0x28bc51f80fd02ad 0xb7a12ec1f319ea))) (q (q (w 0x23ec638886300fa 0x17540e783850392 0x24543a0825d1292 0x2bd459c8837068a) (w 0x1d1c09c898a839f 0x265c11280c3039e 0x9044c6821f0036 0x255a09cc9890652)) (q (w 0x4e44ca41cf8b56 0x30c43fc80168273 0x6c09c8417132e 0x18c4c7401b9262) (w 0x7460e889a08273 0x6266a581890885 0x2a64cb80a9130d 0x2a2a10fc1391311)))))) (q (q (q (q (q (w 0x12d42214225842e 0x141438d87ac8483 0x1eba12ec3d1086e 0x1fbc1b984e50026) (w 0x2844136883b13ee 0x1814019887b10fe 0x129433683eb16a2 0x89448a40338a6a)) (q (w 0x81e10389970036 0x8960f3812d01f1 0xe4c4cb82070469 0x14a44c540a98152) (w 0x2a4194898d040f 0xa2a054c997114e 0x264210fc1e5043e 0x159c2b5825d01ba))) (q (q (w 0x284c225872d0eae 0x23ec040874711d2 0x196c47788831e2a 0x37629c85c30d6e) (w 0x287c3ae80950ec1 0x284c4418f1501ba 0x170c32d88e911de 0x263c35b87470a72)) (q (w 0x2a400d821f15ea 0x134a04ac1e5132e 0x1bc00640338066 0xc4404a407b80f6) (w 0x126c5a74095932a 0xc5404a40dd8af6 0x87e0318294812b 0x87c48c80251335)))) (q (q (q (w 0x1d0c0ed87a4804b 0x265c0548757012a 0x3ce0798996812b 0x2520edc0cd1229) (w 0x87e1888997192e 0x6c10f80a11229 0x4e457a4095812a 0x26c40a089ac8273)) (q (w 0x2a44cb8af50272 0x263209cc1e5012a 0xca409c898f004a 0x8d44cb4025932e) (w 0x9409cc3930eae 0x5544c540258152 0x5564c781e5012a 0x299c5098d7b189d))) (q (q (w 0x2d2c47484a107e6 0x196c07480f50c86 0x1adc42d85c3031e 0x15dc29684dd0e8e) (w 0x263404a822b052a 0x265c05484170652 0x960128155131e 0x9204ac0951315)) (q (w 0x964ca80a90272 0x1e7405281931291 0x6c0128af5130e 0x2a404a81e5132e) (w 0x3e411b822481d3 0x3a607480f281eb 0x3a607480c30049 0x7fc07a40f38622))))) (q (q (q (q (w 0x14bc31389151292 0x5c39784dd07d6 0x794079809515ea 0x6c054802501d2) (w 0x265401280c3132e 0x6e2e380ac802f 0x265c531879b0ff1 0x14e44c74025802e)) (q (w 0x2a60848224812b 0x265c00b8e2d122d 0x2b64cb80cb004a 0x24c2065c0251229) (w 0x2e2c4c340a98152 0x170c4c640e98daa 0x40ec4cc40f38652 0x2a207ac997002e))) (q (q (w 0x11ac3a3894914ee 0x2b407980f5122a 0x3a2054c98b004a 0x2a400b8997061e) (w 0x263c68880168153 0x265a054c0a9132e 0x3d600b80f39a22 0x14a207cc2e70bf9)) (q (w 0xca44c680a90846 0xca44c6828b0e5e 0x2a607a898f015a 0x13c35a827b0465) (w 0x124451382a50cb6 0x7745928a1511ae 0x1f3c4a48cb31262 0x1c44315808308d6)))) (q (q (q (w 0x1d040ed89891332 0x14d429685c31316 0x32c688898f2076 0x263400b89971672) (w 0x2b40548329004a 0x263a00bc0ad061e 0xc6400b40258a9a 0x15ac3ba40a9922a)) (q (w 0x32e39a8992815b 0x3d6327803b0ca1 0x5a09cc19f024d 0x167402c41558626) (w 0x4c60988998831f 0x355c6ef8b2d1025 0x113c3b141e59a5a 0x87e24d857b0842))) (q (q (w 0x89662e8fa31b99 0x263c115c00b1315 0x902119c5510a96 0x7410d42378982) (w 0xf200ec4c5131a 0x350403a800d00d2 0x15ec205403d846e 0x1d6630891080d3)) (q (w 0x231c00b87250785 0x8de1148b088437 0x20ca115c22b1319 0x15444c742418802) (w 0x16c427800c84bb 0x32441e98df30bce 0x139c55c85090b2a 0x3174200807484e3))))))))) (q (q (q (q (q (q (q (q (w 0x14a415640758bc2 0x98c277818a84e7 0x263a0c5c7350aca 0x2a4041898d0506) (w 0x2c6308dfc84c7 0x27444ec840118ba 0x347c054808304c6 0xda2131c993002e)) (q (w 0x1e7c0508fc704b2 0xda212cc0a90452 0x8a43cf8fc7055e 0x5544c3827b983e) (w 0x1cd4314832b0152 0x291c2ed80b2850f 0xa1c4ca40b3858e 0x264c4c68263131e))) (q (q (w 0xa1e041822484c7 0x2a468e8abf139a 0xa2e00b86770daa 0xa2c4c683e10645) (w 0x2a400b82630daa 0xc9407342639326 0x8a43cf826906d2 0xa0e041828281cf)) (q (w 0x1e7c13d8a3b06d1 0x349405480370452 0x261a13dc0170eae 0x2a4145c999029a) (w 0x26344ca815504f6 0xd4c72889c284f7 0x27ac49f8621136a 0xdc10581b90f3e)))) (q (q (q (w 0x279c0aa89a5029a 0x98c054801704f6 0x141a01bc98f131a 0x262c27380c90b3e) (w 0x1ce40d3821b1262 0xa2c4c88989036a 0xdc13182871a4a 0x5c392898d0152)) (q (w 0xde4c7899302aa 0x151c04b81291261 0xa2c4c4898b0416 0x3260548017130e) (w 0x322094c1290151 0x98c1f080b302aa 0x264c054898d006e 0x39c4c34037931e))) (q (q (w 0x1cec4ca80a9131e 0x5c01b850f02aa 0x9a451781ac8167 0x2a44c389490416) (w 0x239c11f82d48193 0x20c4c38269200a 0x5c064819f024e 0xdc0aa80a9131e)) (q (w 0xdc287873b0166 0x96469240b3802e 0x2cc00b800f06ee 0x2652073c037131e) (w 0x263c00b80c90272 0x13401b815501ce 0x23ea059c0a90166 0x39e029807d18ce))))) (q (q (q (q (w 0x2a40ab80fd02b5 0x143c059873a81fb 0xde4c98017006e 0xb5c12383d30d41) (w 0x7f42b740b38802 0x5ae053816a8273 0x6620cfc155130d 0x145406c841d04b6)) (q (w 0x54c11f811f027a 0x3eb447d807d04ae 0x220c1bb8a411292 0x23ac4778d1f168e) (w 0xeb41bf8a03198e 0x5c29b850f0e4a 0x8a432380370b86 0x2a40fe81091312))) (q (q (w 0xe8437a40d9833e 0x41a4243847d0562 0x7a4363823d0a7a 0x143c49880d906d6) (w 0x49a06cc19f0452 0x5c4988995014a 0x17cc39b80d90f42 0x191c01b8017001e)) (q (w 0x8fc47340d9833e 0x28bc03e825702a6 0x252447d82c70452 0x32dc0e18d1f0646) (w 0x15fc1a98615057a 0x5c29b80d91816 0x2a432380370b86 0x239c09240d9833e)))) (q (q (q (w 0xaf44a481c3014e 0x4e44988c0b0c2a 0x14dc06c84170106 0x191c01b85c3002e) (w 0x3c4cc819f0152 0x7f409440a7802e 0x4260f8816a81b3 0x24c2092c0a71319)) (q (w 0x25242a68c0b01b2 0x5c09281111312 0x5544c38647006e 0x2fc42da41278152) (w 0x265409782290722 0x24c464889f91de6 0x252478b85090a0e 0x44447389991312))) (q (q (w 0x494273822f0196 0x191c01b8017024e 0x4960548155130e 0x29c09280b31319) (w 0xbf43b040a78152 0x49646b88550167 0x2ca093c0a71315 0x2ce2bb8a671426)) (q (w 0x21f47f0841d1311 0x26643a385770166 0x4ec05385f313fa 0x49c0008647006e) (w 0x60938051002e 0x160401c86d90d85 0x348c7f0865b028e 0x2cc430887d11d2)))))) (q (q (q (q (q (w 0x27f44cc87470d9e 0x5c1cc85c30be6 0x104c4c5813b09ba 0x191c01b8001082e) (w 0x34a000c98d014e 0x17fa01cc1330faa 0x2ac12986e51546 0x25242e5819f0792)) (q (w 0xee401684910072 0x262c1238ac1086a 0xf8404184011bfa 0x29c00080cb000a) (w 0x2a400b8647006e 0x1fbc25488068003 0x1afc00a81d51422 0x1ce42f183eb118a))) (q (q (w 0x170c4c985111312 0x5600080170a6e 0x47c4c485990191 0xdc4c7820b01fa) (w 0x5c0008bbf002a 0x4c4054819f0726 0x14dc0354015802e 0x28c40104051802e)) (q (w 0x6e44ca80c9019a 0x4e40288037131e 0x3c0cf83930212 0x540418417002e) (w 0x263400b81310152 0x860008992802b 0x1b3c26e82030249 0x170c010898b0732)))) (q (q (q (w 0x1d5c00a80170a6e 0x5400b873b0e8e 0x564c680170262 0x8600a80d90151) (w 0x262c27387cf0091 0x25240e585cb175e 0x20c01089771262 0x54054819f0e4a)) (q (w 0x159c7134037802e 0x252428387390b96 0x3c5c01288e708e6 0x2624273822f0222) (w 0x67c3928037000a 0x17cc00b80150152 0x24c42e582bc8093 0x9401084731292))) (q (q (w 0x144c4822f0222 0x67c0248999006e 0x17cc00b80150152 0x365c35a8afc800b) (w 0x172c60586911332 0x24c437289490396 0x844bb85431546 0x33404182291316)) (q (w 0x19ac288903713f6 0x1c9400286650ce2 0x54054819f0726 0x160008993002e) (w 0x2e0c16484f30c5d 0x474039899102ea 0x265404b8aa30b0a 0x8ac005815d20e2))))) (q (q (q (q (w 0x1c9428780830372 0x53410580011326 0x5c1c9828b0e8e 0x144c780211262) (w 0x960cf80a9002a 0x8bc1348b1901f9 0x144c7819f0416 0x9201bc0a9002a)) (q (w 0x2cac4c481b913f6 0x262c12688dd15ce 0x843a38931006e 0x264c002898f0516) (w 0x4054819f0726 0x9c2000c017002a 0x289c23640059e26 0x56467883f118a))) (q (q (w 0x8660484a918ed 0x600b83170001 0x2e74178860f02d9 0xb64273804d0b1a) (w 0x22dc00640178002 0x9639a8b77080e 0x324400b80031191 0x1ccc03240379876)) (q (w 0x401b80011552 0x3c4c640379332 0xb82024c0371332 0x265a026c9970002) (w 0x644ca4051a076 0x1444cb8b39019a 0x13488c898d0c56 0x664cc80370092)))) (q (q (q (w 0x333413580010891 0x1dfc0d9832b173e 0xde00087350c52 0x3d3c0de8aaf17ed) (w 0x3a5c1638b9f08be 0x45ce87350c52 0x100c03784328093 0x13600083d105e6)) (q (w 0x1c82021c7950085 0x41778c290ed6 0x1442378a9880a3 0x3e9439a86291d2e) (w 0x14600084e7173a 0x3242035c21d04d5 0x40c08b800d00b6 0x4021405b8002))) (q (q (w 0x1ce00c89148087 0x9542dd803f21d9 0x1a1c10e823b0cbe 0x31e4745801104d6) (w 0x29ec18282ed0e32 0x252201fc001173a 0xfc2b3805b0c6a 0x144639893109ce)) (q (w 0x2abc1868117001a 0x1344c484a514f6 0x45ce8043132a 0x1adc8368992807f) (w 0x263c0eb803f0d6a 0x45c38c800d1986 0x12e463c8305132a 0x29ec0218aaf061a))))))) (q (q (q (q (q (q (w 0x262405889310aa6 0x1cc1908b9d009a 0x44cc8c730032 0x45c168403f8262) (w 0x45ce89a880a3 0xf4417f874080b7 0x265a04bc001173a 0x31e45e5403f807e)) (q (w 0xca053c00114f6 0x4344c989950b86 0x2ce44c481d1131e 0x40ec04b898d014e) (w 0x31cc00c8b9d185a 0x401f899907c6 0x645e280728033 0x6601f899915a6))) (q (q (w 0x110c006855f1ea1 0x30ec16c860f111a 0x45ce858d002e 0xdc200bc00108ee) (w 0x9440c685b5041a 0x8a43cf862107da 0x5c0268b9d006e 0x328c1bd40338002)) (q (w 0x56201bc00106be 0x3404482550096 0xbb41bd83dd04fa 0xc24050888d13ae) (w 0x1d5c2c6830d1952 0xfe0008b9d0032 0x1902039c4b90c7d 0x643ab8e97081a)))) (q (q (q (w 0x2a1204bc001173a 0x407c63c8255043a 0x29e0008efd2042 0x462054c1d3108d) (w 0x461740ab85de 0x116402784308167 0x14600080508193 0x6f2055c0010155)) (q (w 0x2a6422f8c7919be 0x18a474b8097173e 0x2e7405580190eae 0x5c48a40cd8002) (w 0x34e31581da802f 0x1fd4454867104d9 0x5a40a880690ad6 0x170c32d844b0c02))) (q (q (w 0x289c4638a130a76 0x1d1c4678883118a 0x87c00983ca80d3 0x2b41f5842506e6) (w 0xc8c4c984a5032a 0xcd401b8097132a 0xc3451a898f05da 0x1634001803f1786)) (q (w 0x643ab84f10c56 0x231429d8417173a 0x220c41f88c71426 0x34c48a8001119e) (w 0xda009c017131a 0xc3451a832305da 0x1d5c2c680031786 0x24540008b9d0032))))) (q (q (q (q (w 0x34c20b80130dae 0x422b8017131a 0xfb4020800c8027 0x36f200bc5b504a2) (w 0x32dc3e485bf04f2 0x2c8c0eb8d2d1b4a 0x284c3a3857f17b6 0x220c4628a27118e)) (q (w 0x1c942a98739119e 0x264c33080a6806f 0x1444ca8049001a 0x289c01b898f0066) (w 0x26242a98739118a 0x263439284e7009a 0x2ac00c87570c56 0x45ce80b31262))) (q (q (w 0x9fc06486b08067 0xf447788b6f00f6 0x2ac00c87570052 0x60201bc001173a) (w 0x8a400b403f8002 0x5e0008b9d0156 0x88c033874b04a9 0x264c1f58c4111f6)) (q (w 0x262400b8995019a 0x233c578883f006e 0x1ca429f8739118a 0x2e7405580b10066) (w 0xce00980010642 0x2c401b80170645 0x4e00980330642 0x48c5c48a270715)))) (q (q (q (w 0x3745ed8b8d10f6 0x1d1c2e1801b09c6 0x5e2bf81d707d6 0x632009c013132d) (w 0xf5c1d58f4f0dce 0x183c17f863f022a 0x1d0463c87430e1e 0x2ce400c8757173a)) (q (w 0xc0200dc0010026 0x1d0c63c83a706b2 0x31d2019c0010e82 0x252201bc0010b3e) (w 0x6a44b291430f9a 0x170c29a88e500be 0x1d041f6898f0e22 0x163441b80191a22))) (q (q (w 0x264c31581db07d6 0x400989151672 0x79c2e2819c8093 0x5640ab80530386) (w 0xcc00d404d8a6a 0xfb45ce80ab001a 0xb2a00dc0010026 0x400980190eae)) (q (w 0x4a019c995038e 0x2a44a44051a086 0x24c2033c11f145e 0x13402981c3037e) (w 0x19d429a815902ae 0x275a026c4a507d6 0x19c11683dd1952 0x24544ca858d009a)))))) (q (q (q (q (q (w 0xc6c0ed89930092 0x6431580510036 0x12600080131672 0x29fa026c001089a) (w 0x5c49881150c06 0x1cf445e867500c2 0x20dc00c86d50052 0x2ce44c980510a72)) (q (w 0x13400d89870026 0x264c01980010092 0x4e0098b3900a2 0x4e00991190035) (w 0x2ef200bc3a30f91 0x246c5f48c810922 0x2bec07d8027124e 0x92c1808251001a))) (q (q (w 0x283c1b080e10056 0xd1c25c8a350772 0x2e74009869f1e16 0x27d455540198002) (w 0x15c109401b8026 0x110c6ff829718fe 0x13c2da807905ee 0x4ac1f080830906)) (q (w 0x9e000835f173a 0x27d400d8541138d 0x17cc00980270037 0x14ac2dd8b888053) (w 0xc2419a82990e36 0xa5c04d82ed060a 0x4d42da804f0492 0x13fc1f3880d0112)))) (q (q (q (w 0xd7c2d98027173a 0x1d1c00985f30726 0x1dc17b402b8002 0xf9c0158033801a) (w 0x16cc014802709fe 0x2e74009835f111a 0x42f983930f46 0xa68a28926804f)) (q (w 0x263400c8999004e 0x9e05f88de8033 0x8ec50783e904d5 0x2242da807913e6) (w 0x8f4507402b8002 0xcc03b82e300f2 0x4446802b001a 0x1e9c5ce89990057))) (q (q (w 0x42f983930032 0x10d456080268093 0x16d403c804f203e 0xf840418cad0066) (w 0x9e0008b9d111a 0x6e2f980130036 0x89c00080171651 0x23345338a131772)) (q (w 0x1c940688739118e 0x2d8a00bc013101a 0x1d1c252834d03ba 0x262400b89ed1286) (w 0xacc11d86fb101a 0xcc04485b500f2 0x1d5c1278b9d111a 0x12400d80010026))))) (q (q (q (q (w 0x6401383930f4e 0x232401485f3131a 0x29242ee40178726 0x4099810703ce) (w 0x6e2dd81c08033 0x5e00080170899 0x12e404483b1141d 0x223434a8f0b0066)) (q (w 0x2e1a013c001173a 0x12629b85c30e8e 0x5c1af80271332 0x81a026c31d0002) (w 0x8f403c40518026 0x12404189fb0df6 0x4c02880b90732 0xc740008b9d0a1e))) (q (q (w 0x5e48a8017009a 0x16d413e827f00e5 0x265a026c001173a 0x5e000844d002e) (w 0x14600b813f2289 0x180c55689cf0019 0x6c4a440538002 0x75c3a38ddd1712)) (q (w 0x46c15380d701aa 0x6341228335003e 0x2e5c31484b9146a 0x10402989311872) (w 0x2e7411482510b6a 0x262c00b83d9027e 0x26643a380130d9e 0x261c00b83210002)))) (q (q (q (w 0xc845ce401b80a2 0x5c4c3801b07b6 0x6e00080510026 0x1aa02bc00106cd) (w 0x1bc17685b5009a 0x2e743018439060a 0xfdc4fd404d8002 0x1b9446985b90772)) (q (w 0x77c255804d1262 0xf645ce83c911f6 0x4fc14289950e4a 0x261c2f9801b002e) (w 0x4009898b00a2 0x2dac02b803c8037 0xf600081eb1492 0x5e00b83210035))) (q (q (w 0x6e18684b91f89 0x16d4029806f0531 0x180c114830d0972 0x1460008b9d0026) (w 0x265a00dc0010035 0x40d43a14017802e 0x14c294904280a7 0x262a029c0170026)) (q (w 0x41c60340618026 0x252453b8a2f1262 0x264c4b287470b86 0x14b43878b75089a) (w 0x2ce4616898d0e82 0x5c02980610aee 0x2622029c9150002 0x184226899304be)))))))) (q (q (q (q (q (q (w 0x14c59c8c2d131a 0x32029c001002e 0x41c0fd8e850fa2 0x40bc20940618002) (w 0x19e00b80131332 0x6a039c4290619 0x26343a388c3066a 0x1b3c00b8b9d185a)) (q (w 0x4009898b0eae 0x262c2a281e10636 0x2e2c03389870026 0x1c2a00dc053002e) (w 0xd2c32583830f6a 0x354c7cd80e5034a 0x170c07188c3011e 0x13740f085450e8e))) (q (q (w 0x6c4ca40538002 0x400980728037 0x30b4209823480cf 0x6c36a85f30026) (w 0x42268393002e 0x504294898c80e7 0x264c00d8c2d131a 0x1cc009898b1672)) (q (w 0x41824017802e 0x1ce00083088037 0xd9203cc001060d 0x418540898002) (w 0x25e000830c811f 0x3ea04dc0010229 0x408140a98002 0x2b6000810a8157)))) (q (q (q (w 0xbba05cc001022d 0x417640bf8002 0x33600083608193 0xdd2068c00114f5) (w 0x44d740d38002 0x35e0008a9e81ab 0x279206cc0011509 0x450040dd8002)) (q (w 0x3960008a0e81c7 0x28d207dc0010971 0x452440fd8002 0x42600084628207) (w 0x28ca085c0010bdd 0x4583410d8002 0x4560008b108223 0x2d6208bc0011639))) (q (q (w 0x45b341198002 0x48e0008ab6823b 0x2eb2092c0011745 0x445641278002) (w 0x4e60008c368253 0x29fa09dc0011875 0x461e413d8002 0x5360008c3e828f)) (q (w 0x31e20a8c001188d 0x463d41558002 0x5ae0008bb282d3 0x13fa0b6c0010df5) (w 0x440b41758002 0x6560008aac8303 0x2dd20ccc00118b1 0x4193419d8002))))) (q (q (q (q (w 0x696000869a833f 0x12f20d4c00118e5 0x447241ad8002 0x6d60008aae8367) (w 0xd5a0dcc00103f1 0x455841bd8002 0x70600085bc837f 0x1ff20e1c00113b9)) (q (w 0x45d241c78002 0x276000809c8397 0x30a20e8c0011959 0x408741d58002) (w 0x76e0008c74821f 0x2ad20f0c0011769 0x407f41f18002 0x7e6000876481ff))) (q (q (w 0x41a0fdc0011869 0x42c641078002 0x80e00087f683fb 0x329a105c0010c05) (w 0x433c421b8002 0x89e00082be843f 0x163a116c0010c15 0x4484422f8002)) (q (w 0x58e0008162846b 0xa11ec0011739 0x406040038002 0x91600087a88183) (w 0x83a110c0010441 0x4446420f8002 0x926000835e848f 0xed2126c00105c5)))) (q (q (q (w 0x41d442538002 0x7de00081f684b3 0xb7212dc001065d 0x4127425f8002) (w 0x98e0008404849f 0x1132134c00108b5 0x4204426d8002 0x9e600083e684e3)) (q (w 0x11da032c00100c9 0x3cb401940018002 0x10d2019c23d048e 0x48417f427b80de) (w 0x2a40ab412182aa 0x2dfc08a8a2f001a 0x9e60098278822b 0x3a5c015876f00cd))) (q (q (w 0x4c127402b847a 0x1f7425b816280cf 0x8f43c9805b0686 0x634154825080b7) (w 0x32da0c6c229046e 0x5d42a382790a22 0x34141ae85851312 0x9244cc82471262)) (q (w 0x4c4c5823d004e 0x263c4ca8c53132e 0x263c0618915002e 0x265c1c980b1002e) (w 0x5c4c7899518a6 0x131c2668086804f 0x18a407e818d003e 0x1d1c0208585172e)))))) (q (q (q (q (w 0x16d412889311872 0x16c11480511332 0x152c09f8987047a 0x314c4cb802704da) (w 0x262c00b898f132a 0x5c4c780c30026 0x9e1058078803f 0x4c00f873b01e5)) (q (w 0x7e00b898f132a 0x4c026819d0235 0x4d412f800c8083 0x193c1f28523081e) (w 0x39e43c285bb0e02 0x1465788a270d6e 0x1a1c19a80fb0c7d 0x3ea02dc75d0ec2))) (q (q (w 0x284c3558427066a 0x202410c8b3c810f 0x3f6064826a81e7 0x15c426f81611085) (w 0x431208dc74d0b9e 0x1c3c0904161892a 0xca090c23d0e82 0x2f412c40338316)) (q (w 0x305a05ec10703fe 0x1b54019418d83b2 0xce00b898f003e 0x7c36a802b00cd) (w 0xe140b789488057 0xac4c9805106fe 0xc8c2a38739118a 0x265c39280331312)))) (w 0x1b5411e8c2d048e 0x9b4009898b003e 0x30c00b898f122a 0x15c017131e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118211795853465),(1,1581209),(2,9335020892328396316820),(4,9150539885809857273881),(5,123709488275657),(7,139102516093015),(8,1139540462862303411),(9,1876181),(10,933444573017620173018421075976),(11,1876065),(12,968384431474843801),(13,12617924772),(14,139102583201888),(15,1876080),(16,59489889650505610900482773850169753644),(18,8523364151436311208068),(19,106114818744468),(20,136349642924056),(21,15369691160),(26,126455716831273),(27,123709354033309),(28,9076766470348660269209),(29,2619698892536864374823),(30,76472491095906629052506257),(31,37783396443450692820533277),(32,567044849717972788384376176680),(33,76473450389659854130413608),(35,123709487546488),(36,5755947167477765169217),(38,1031434828539732008),(39,1035937326709145640),(41,2535593385439149090544283684446233),(43,1139516821147476125),(44,9335137992517187502295),(45,14020556910502270156892),(47,2089328377956747197193959917297681),(48,86321931632785),(49,508963389251969097),(50,9482765999846794633369),(52,7646777942160639645808879500328992),(53,869296994543566888),(55,110510113611816),(56,136345952133207),(57,11946721428),(58,1040455223410761887),(59,84121834528808),(60,12617924756),(61,110510717607976),(62,84122371432488),(63,37783396506509884636463133),(64,110510650499112),(65,110511187370024),(66,117112150016204),(67,126038966042269914910883925),(68,12953559213),(69,3800484190580992712726),(70,1085473624209555496),(71,103366039732372),(72,1013394038865403944),(73,7674624745369370665000),(74,123151275712537),(75,12617810068),(76,9298113859840010592280),(77,14295474325),(78,139104395731104),(80,123709353599129),(81,2292167331389687583249103782740000),(82,1153027618150522920),(83,67103316034425649930231848),(84,10268876947),(85,14295408787),(86,10268876933),(87,8523395679382683246727),(88,12885893145),(89,117110941712541),(90,7261394825205866787613918974517317),(91,1720439936224043067),(92,14295408773),(93,123709488111736),(94,1013428124195692584),(95,1466515),(96,12617719955),(97,1843241),(98,4422080338314117699579800034803847),(99,136353804877920),(100,1532083),(101,16577650790),(102,16980091067),(103,9076798001593164488851),(104,16980123837),(105,16980091037),(106,120960574963865),(107,10268876884),(108,12953559214),(109,945823671215989137946159349807),(110,118211795779737),(111,9335137992516717584560),(113,11946795156),(114,16980091054),(115,6653009201059647979803269803835432),(116,16712081472),(118,4353868498393769435161),(119,1693419987123494985),(120,309521583664707542089382207513),(121,34714767393886930421585172504707327104185543376942),(122,59485346408086460724119696396121374760),(123,864778000343506977),(124,3925388513053690981686093550623829330972123169),(125,15235252388),(126,12013912236),(127,10537312403),(128,626466576952150699860590985417),(129,118208171581587),(130,1040455223410761861),(131,10537345173),(132,9445872512250809188540),(133,125358621393043),(134,117112082866309),(135,1013427027905683609),(136,117109935161501),(137,1139543211977056444),(138,110511657312409),(139,120960709206173),(140,8117526774614171222150),(141,1878051078097068061),(142,108314513014918),(144,9298280541413594177576),(145,1153060609606779073),(146,1139548159779504321),(147,118207836004499),(148,8412620619003460763796),(149,8892299031260832145448),(150,5903674260050582601768),(152,14362312825),(155,1040428280073740328),(156,118211795820677),(157,120960709206169),(158,16577429652),(160,37783101291041913840508953),(161,4612194981816908365865),(162,3579091736499086163988),(163,140754468692125),(166,136903493189785),(167,738617279608315913),(168,118208238657683),(170,16577429668),(175,1153060607929049303),(176,13577312602188029698096),(177,9335137990317224616125),(178,9445602263832137539624),(179,7748172655692289221512762744963111),(180,37783396506503287298236489),(181,366468035024979071254777266264),(182,95668518756505),(185,8892393607403165581487),(186,1112515016270610596),(188,995397782834741403),(189,42539210805963489819498962817420353561),(190,6567730009708702474301),(192,139099228053657),(193,106114751766568),(195,5829734127829013504060),(196,76472417322445533625852039),(197,8855477612803689996489),(198,96718234826099057001472017),(199,9335137992517187461333),(201,37783101291036416147709977),(202,12617752723),(203,66496823753066854013362316),(204,16979828883),(205,2393604139115647400142690881036358),(207,1153060609002799291),(208,4612231011163414634527),(209,689131016531509288),(210,123709488275613),(211,13909408048058460839965),(212,16980287645),(214,14765695123),(215,14093861977996673802271),(216,138003139313814),(217,7859258815443045720157),(218,14295728275),(219,37783396443450693290008601),(220,139103321989279),(221,9335169517714511937656),(222,4021678473083544256540),(223,14295408774),(224,114852564963774553303400476),(225,117108257136773),(227,37783396506503286492831773),(229,968391030490693766),(231,4665345435675399664215249155268668),(232,118210990178457),(234,117110606168211),(237,120960574963869),(240,1139534415213011097),(242,122416726180706642729107485),(244,1085494515534463016),(248,123709756711065),(251,132502762094632),(252,1032498816446948111641245032521),(253,1032479775533247790653750550596),(254,14295441557),(256,7121298999745717608488),(257,14765695109),(259,14228095063),(261,12953559197),(263,11611185192),(267,2040019),(269,10537312390),(270,106114751782952),(271,126035128889805807987368009),(272,11074052136),(273,106114751537192),(274,1040455223410761864),(275,132506252222623),(276,132504104607784),(277,123708547711060),(278,123705326968965),(279,999917328065134740),(280,1026915284114505769),(281,968384428924149785),(282,139100167577753),(284,1121528263644545149),(285,96218475716648),(286,15369281576),(287,127004801294376),(288,42540184497829003209060941734260318384),(289,126455515504681),(290,15235252372),(293,132503030849576),(294,103364361756712),(297,1013420427614298152),(298,792724804889280552),(299,96768164429864),(300,123705595469960),(301,1153060609606910145),(302,123153423212569),(304,564564738657337360201624387716),(305,72544072604080680618958888),(308,125351036977176),(310,524312),(311,111234310031324049505558573),(312,8523409194030191550609),(313,684615321202122776),(314,15385147564608570802221),(315,37480832969667857997201445),(317,936859236700315688),(321,72846304040971588737376296),(322,8855446078258771329145),(323,8523409190180961329192),(324,1135037413527748797),(330,136896043286552),(331,132503634845736),(338,936859236700463144),(341,123710025162956),(346,1071983718397173800),(347,554655171869065638311988723752),(354,74357424376964631934189702),(358,8892344059559652221088),(359,132503634845841),(365,633901471333108000992504938695),(370,118211795296389),(378,720660062952005672),(380,63477898210884285922307801557326315564),(401,131954818097257),(408,1720437186572705854),(411,279807698175895012607900786705),(413,9445818456959310553295),(415,2031735),(423,1026935627428962436),(444,954873082366861401),(446,2454463747326773863752701393248285),(453,7748189989271539518900845339451422),(454,2454463750047115234822846667038737),(455,9335137992516717682876),(459,13245325257006199382081),(460,117661972242536),(473,77380587534781988608737468),(478,13134590742770001485897),(482,17181909094),(483,2292167327157487853287933605117991),(486,8892290022962065776680),(495,720660063086329896),(497,16980582625),(506,63472928966059913287019987789740040198),(510,1026938377013362809),(519,122060220711091),(520,99136381775375726545518600),(521,16980295892),(524,9335137974922853712048),(535,13909353995516412297263),(547,126034354072504369630814285),(549,940940819941250607205258559565),(553,126035128835749417312296977),(558,8892371093252916584593),(563,139104932864215),(568,1720443785253085255),(570,12886147193),(582,1040453574143418566),(598,391859901187743773),(607,391859901187727385),(629,881489780646695517812570234948),(646,6896645730911677557128136445034502),(655,8322490455),(656,1040449725516734599),(657,122060220711062),(684,9445602263833278521502),(689,29017724957496355706208286),(709,102763159216205216163799060),(713,9224385467181551575197),(722,139103321989277),(724,4501514517374651056198),(725,37783101282029215551029279),(730,96768030212136),(731,7261830583424462606339795325353990),(732,299617156656100325165124681760),(736,15237519568823499866150),(753,4612231014462419353688),(757,1612350795918647366),(779,940937193163751225972681711689),(780,9150598488138068492316),(782,255046177048825345263880806473),(784,9445818456958974992544),(809,1711436585126076507),(837,4612194981816908087344),(854,9076879075184429613254),(860,37783396443450691880992799),(869,13208377720165358035017),(871,138552692973661),(873,131407076245695),(881,1135023664799686749),(882,116558702321757),(925,117661972242528),(958,7933005263191407755399),(964,210014103650366),(965,9445818447610508075117),(991,15384998937023700566036),(997,106389936747113295466668049),(1003,77380144848943670346776751),(1005,1153060608666992819),(1006,139103322218702),(1008,3547417),(1012,3547423),(1032,1032473428561973812063675949092),(1034,4612194981816908103740),(1036,968358042658816132),(1043,3547457),(1055,3514697),(1060,121510330744989),(1062,3318097),(1065,4612194981816908087334),(1068,77380550699842283129634927),(1069,37783101264015368273960980),(1076,309521584181288440345229762577),(1078,9335065932172424085664),(1081,122609909473438),(1089,3514721),(1096,1032474637598514425730978979908),(1099,427883750270271519),(1103,3449191),(1106,33853243727977340482420752),(1121,37782510945687011431252000),(1124,16644571177),(1148,4612194981816908169281),(1205,8412710709691397251270),(1209,15237519568823499931710),(1214,1032473428561955796015093415956),(1215,299612018463099035160114962464),(1216,12986944727638820380745),(1276,4464621025926817505309),(1277,131956831363177),(1281,1720443785051881534),(1286,3416421),(1288,3383639),(1289,3416445),(1291,309521886043776935682948923424),(1295,12986944727638819987481),(1296,381157129215548774945545736780762153385992),(1299,3383679),(1303,87421443301508),(1312,106115691282591),(1317,4612194981816908365884),(1322,7933050298088102748294),(1323,302093036956032015699217678368),(1327,64987179143083960426365063),(1331,3416405),(1339,37783433305411993647718429),(1344,999917328266420359),(1349,1139527817807241369),(1363,3320765255823988736044),(1369,968384434159108228),(1379,1139543210634780829),(1390,13872496543863264813144),(1393,9335178524913900683425),(1395,3449209),(1396,36573843412016810471006228),(1400,3383655),(1402,2039910),(1409,4612194981816908103728),(1413,981901830849675412),(1418,36876591366747332578648095),(1428,208915598639164),(1431,208915598770236),(1432,2454463750047115234822846667104288),(1436,2040039),(1442,125357748035653),(1465,1153060608667254907),(1467,1040449725516685447),(1475,47152719200481452363546689),(1477,16711688304),(1495,299617156656100326264434589725),(1500,3481969),(1506,12885237785),(1508,14093875487145214853151),(1512,1139543211977056432),(1514,864776896871931929),(1526,37783027504065619404734508),(1545,13577348635934797389872),(1547,96718234826099057001496593),(1550,12987016787981636984849),(1553,9482639885309171630216),(1555,1720443782971269151),(1558,2040023),(1564,85772108210197),(1577,136905372737751),(1583,1108003719121903763),(1590,9445746381770133455005),(1603,8412670171246765449352),(1604,102762421305909871135760404),(1608,139103053717710),(1611,16711950400),(1627,4612231011163079114812),(1629,131956697145449),(1635,4612231011163213332542),(1641,1135037413527888044),(1665,1010265461698397453190225461277),(1666,138548934615101),(1667,9298194926832661831741),(1672,16712081633),(1676,1720442135985766462),(1679,125357748330601),(1686,106389051190796770332639261),(1702,7932901679850289528979),(1706,12544222869320035377220),(1709,240188780772721990179206987796),(1717,122609976574111),(1722,36876406948852789460844624),(1723,1711436585461653564),(1725,1711436585461653596),(1728,9445818463005818880111),(1729,1040453574143393993),(1733,6896269356938044451899889581867012),(1735,59490092511740755843565005894603890720),(1739,141295566585920),(1752,13208413752811003355174),(1754,106114751266832),(1756,1720439936224051259),(1757,76170591758968490734878868),(1759,110514207260753),(1763,15089787958355189424134),(1767,132505782591689),(1768,8412674679794329354372),(1772,74357129229057800495366290),(1774,37782510945687009619083295),(1779,106389051190801168647585809),(1783,8458074323888559693652228924153924),(1785,981902929958609095),(1790,8412670171246765342852),(1794,8412670175095459225798),(1799,1040453574142902404),(1803,1067478469435760772),(1809,102762421323925919113617413),(1813,309521886043776935682680004633),(1833,13872496543862660702281),(1841,36574359983904018504687648),(1846,13872496543863264706633),(1858,87971199090823),(1868,302093036476403157884106948640),(1871,1108003720128938134),(1877,120960709206212),(1880,812122821762932697843544301585),(1897,9445818456959444811977),(1913,1108003719927685270),(1921,999917328669024391),(1929,1139528917520589001),(1930,106389641527148872540037137),(1932,7121289985950399856799),(1939,138003609215111),(1948,1013428127551135879),(1964,8228180212511533465736),(1970,13872496543862459400265),(1976,1013396238090027156),(1981,108312164221061),(2001,123709689569481),(2004,106389936675054052161806368),(2006,106389051217824415410806801),(2020,14093875484396838723671),(2054,1080989268317249641),(2062,5903674260050381176964),(2064,122060220211335),(2070,12986944728738331992096),(2073,16711123056),(2075,126459139006569),(2095,113945760035719670531948623),(2098,990909029500002437),(2099,12617969311018800898073),(2104,87971199082632),(2122,1711436585126027349),(2131,1720443784716410942),(2150,1720443784716410974),(2153,113945870734198511432958029),(2154,222105711403052),(2170,14020088513049668362285),(2197,1720439935150301243),(2207,13134550211474074664996),(2210,10201538625),(2230,13135149190774271000612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692897 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xce3a3858500b5 0x6c07d80bf0081 0xcc4cc80d1012e 0x4c4c5804d1262) (w 0x231c50980b1047a 0x1b540c589fb0e72 0x152c392813f003e 0x5c4c78c2d132e)) (q (w 0xce009898b0056 0x1adc4b981670b81 0x3cc0e04041944e 0x21c0d783870bae) (w 0x26643a390a7219a 0x4c4c5817f0b4a 0x261c5098017131e 0x225a026c01f0d6e))) (q (q (w 0x433486980f106aa 0x289c2a58747214e 0x193a028c6b7118a 0x159c2868ae907de) (w 0x34400d8719024a 0x24c461c80511332 0x98c4c986b7009a 0x5c4c7831f130e)) (q (w 0x299c2a5823d027e 0x23145138af1118e 0xc8c72988cd1772 0x1c944c5801f0daa) (w 0x265a026c9890026 0xac6168051863e 0x5840a7865480b7 0x1adc2b18471002a)))) (q (q (q (w 0x264c8668617010e 0x261c0dc82631332 0x2ee4026894900b6 0x299c5098af1144e) (w 0x394c46388c5119a 0x152c01989890646 0x8f461689970e4a 0x4c4c5801f0daa)) (q (w 0xac2878017131e 0xae00b898f0186 0x8f409081750e81 0x265c209801f0daa) (w 0x5c009802b0e76 0x4e00b898f0186 0x36e200bc543131d 0x994062401f870e))) (q (q (w 0x297c1098243006a 0x752015c77d00da 0x5e4133832d0462 0xce009813b024e) (w 0x4d4781848b0055 0x4e42598033001a 0x58a015c00103fa 0x1c4c109808f0976)) (q (w 0xb400382c502b6 0xac6e882e501ba 0x139c09d85951922 0x1bb2019c01303fa) (w 0x1dcc10986c90976 0xd60ae80e50ee2 0x4ac6e881c3049a 0x4ec64881fd09ce))))) (q (q (q (q (w 0x70c01a404d8026 0xac09a8dd10396 0x1654648804d0066 0x4c27381fd0276) (w 0x9340c8815c8057 0x139c0958dd10386 0x4c09d884903fa 0xd66828b288067)) (q (w 0x2524026c3851791 0xcfc01a88d7144e 0xca01ac13b0ace 0xd413640339192) (w 0x84a019c9990066 0x57423f86f3059e 0x70c24680cd0ee6 0x1b1420380650396))) (q (q (w 0xac39a8b77004a 0x4ec0198a8b1922 0x265448a84e703fa 0x964c5898f131a) (w 0x94015c051130d 0x4e4540800c804b 0xe438981288067 0x40998f7b1ba2)) (q (w 0x4c27381fd01ba 0x54a01cc915006b 0x41c0f382210346 0x16e09981810206) (w 0xba01cc0391315 0x28bc04f822107a6 0x5640fb81e703de 0x7f404183cd022a)))) (q (q (q (w 0xe601c898c805f 0x3c4c0558d6b0065 0xac01c4005800a 0x8840394025804a) (w 0x64409e402b8172 0xbd2019c1571de6 0x4bc08e800d0322 0x139c4248033026a)) (q (w 0xce06e813b03fa 0x4bc00681391311 0xd401982b7026a 0x1534598403983fa) (w 0x3409c900d0072 0x3dc15b8135025e 0x4ec2b380350066 0x232400986d503fa))) (q (q (w 0x265c012833f228a 0x261c4c7898d1316 0x8548b68010804b 0x1b940c0823501a6) (w 0x18044cc87010ace 0xe142e5804d1a32 0x231c506899103a6 0x233c44188c5144e)) (q (w 0x321a008c0130e72 0x56405480ad1566 0x9da019c0130106 0x20444c081dd1a5a) (w 0x16c37289311122 0x26246aa81fb1332 0x25240998033168a 0x233c53388830022)))))) (q (q (q (q (q (w 0x26442788739118e 0x5b410940358026 0x5740f481330442 0x20c0198dfd190e) (w 0x40dc68f845d0802 0x23248a28995006a 0x9400b833f09e2 0x23ea01ac98f0026)) (q (w 0x74437281ef071a 0x4c36a8cbb0032 0x1b941be89308033 0x37bc252899900b6) (w 0x252400c8b451312 0x32ec56e8011118e 0x23248a28991131e 0xcfc27880350daa))) (q (q (w 0x265c0098025002e 0x3c62008c98d130e 0x9b200cc20b03d6 0x1e5435740258726) (w 0x4c06881230ef6 0x140c7ac8c90806b 0x4f40aa820f006a 0x1ec74f85230362)) (q (w 0x4e406881b51566 0x122410e82b08073 0x1d4c79385ed04d6 0x95201ac0350ea2) (w 0xeb2026c183041e 0x9ac0c4821d0422 0x3c9c09e83330a06 0x139c0018dd9081e)))) (q (q (q (w 0xe4025804d1566 0x5dc03d8139001a 0x1406881b50b2a 0x16c23f843480b7) (w 0x2acc00280351922 0xe4025804d008a 0x6d403d8139001a 0x8a420c403581a2)) (q (w 0x83c520404581a2 0x25a021c043008a 0x6fc02dc00d0442 0x8ec0464065836a) (w 0xa746e3406780de 0x1e241988f151a06 0x1fa451388830356 0x172c46888c5119e))) (q (q (w 0x25244988add039a 0xdfc04689951322 0xd4018811f0096 0x3c4c03d800d0072) (w 0x6a412e87250272 0xd600980d1036a 0x159c3c387450245 0x220c0228a1f06fe)) (q (w 0x233c4ca8d97144e 0x172c7b289f9118a 0x26444a489311312 0xe4c4cc81a9006a) (w 0xd6009825d0e4a 0x2ac6a681711b75 0x8a400c4039817e 0x12e0b2820f0f42))))) (q (q (q (q (w 0x18942f58d8f07e9 0x1adc2db406d8e4a 0xc40578993085e 0x4c4628af11322) (w 0x3405c811880e7 0x159c0f287f300e6 0x233c2dd85b91106 0x75c7b28e63094a)) (q (w 0x24c44c48d1f132a 0x6a40028043036a 0xd44c8899901a2 0x9412e872509ce) (w 0x16a002c0130022 0x144c540358436 0x159c3d0817a800b 0x343ab811700ce))) (q (q (w 0x9ac10e81950442 0x1e406480b3041e 0x23ea021c20b0136 0xdfc44182011f5a) (w 0x347c7b286b9119e 0x172c10580431312 0x1c944c889491262 0x32021c01304ba)) (q (w 0x1ad40da8139056a 0x295c19a90371a3e 0x25242e58ddd036e 0x1c9402181d70afe) (w 0x10e009874704ba 0x12e059820b0095 0x16a039c2210019 0x12c498405b836a)))) (q (q (q (w 0x6da03cc7570086 0x2a0429085bb206e 0xe400640878026 0x139c3ab8139010e) (w 0x2bc049800c8073 0xbe41d689931482 0x2bc451381f5036a 0xd541a084910936)) (q (w 0x23ec2dd85bf066a 0x16e446281a71b6a 0x3d9443481b7196e 0x264401c89891a3e) (w 0x12c03c81d70afe 0x97439284e70086 0x144c580130eae 0x9a002c011004a))) (q (q (w 0x144c740278136 0xe4c190826c800b 0x1600280110073 0x1e8411481f70031) (w 0x10e08180a500f6 0x12e037823f0119 0x285c43e86310f7d 0x1ac12b406f8c02)) (q (w 0x1ec01a823f009a 0x136068810300ae 0x83c35387db0035 0x3443ca80451482) (w 0x285c1c481bc8037 0x7342e58e991bba 0x266436789490e8e 0x15e1c9817f0e4a))))))) (q (q (q (q (q (q (w 0x6840e685cb00dd 0x30e44cc89490e8e 0x13c437180031322 0x9427880570026) (w 0x884259826080af 0x51c2da8df30886 0x1ec1148795158e 0x4da035c0130332)) (q (w 0x1b447d89930446 0x289c441902d183a 0xc446288cf15e2 0x265401a8cbb15ba) (w 0x1c9420b807b00d6 0x6642e5899101a2 0x13ac3c3406b8026 0x159c1bf8a0d144e))) (q (q (w 0x25fc02288c7118a 0x2d1468f82851eca 0x13c439280031312 0x4c4c880d1002e) (w 0xdfc0228cba80f3 0x30e44988d5b175e 0x172c03c806b0dca 0xc02b8949039a)) (q (w 0x9400b84f10e4a 0x15451040458026 0x32c6c584db0802 0xbe4711858b1326) (w 0x1f845338af1144e 0xd541a08447114a 0x23142dd85bf0b8e 0x3c42dc88d1118e)))) (q (q (q (w 0x26443928739175e 0x15600981d71312 0x1ec00682210b69 0x100402585bb019e) (w 0x15481b806f0e6a 0x26243a386d50452 0x75c392899102d2 0x265202ac013004a)) (q (w 0x30e4498805500fe 0x1b3c0b489890086 0x13c439280031332 0x10e0098991002e) (w 0xc40ef8de700d9 0x13401a88fb1326 0x3440128103007a 0x23145138af11976))) (q (q (w 0x265456e88cf1106 0x4c4c887250036 0x290410785b48063 0x7d41118081075a) (w 0xc437287cb11f6 0x2456e88cf1106 0x34400d8995050a 0x9402289910086)) (q (w 0x5c27887250006 0x263c0098011000a 0x164c680110072 0x83c064806704d5) (w 0x2cc105802700b6 0x144cb40098136 0x460098990800b 0x164c68c2d0009))))) (q (q (q (q (w 0x6b404283ff0019 0xf3483282a501aa 0x6e16d8442802f 0x20c1e68dcf086a) (w 0x3f408840318026 0x265a01ac1e903ee 0x3ea201cc0050a3e 0x2fb4010884d01f2)) (q (w 0x2bc4441844b21aa 0x1afc50982751422 0x231c46288cf0702 0x189439c8cc70bc6) (w 0x1d1c2e1872d0cca 0x8600989910a6e 0x26240f180690e71 0x1f404188fb1a3e))) (q (q (w 0x14dc3968993006a 0x29dc49889950026 0xd63a385370b86 0x5b40f382212039) (w 0x20c58a81e91292 0x143c1fe89930d9e 0x14dc3a387570e5a 0x26540248013020e)) (q (w 0x261c0108915006a 0x2c40028039132e 0x1dc406a4021932e 0x1d043a18711027a) (w 0xf68198020806b 0x212466984b302e5 0x76c0718dd10496 0x4c015809b0222)))) (q (q (q (w 0xae3a087110e26 0xbc0d9817d030d 0x3a448a87110e26 0x13c429a87411312) (w 0x1d5c0158b86805f 0x170c01789870057 0x1d1c015402f8e8e 0xbc04a89870b86)) (q (w 0xf40108995000a 0x25240f381148057 0x29dc58a89151262 0x18744c4402f8e8e) (w 0xbc00989911326 0x15dc59c85c30e5a 0x261c017c98b0a5a 0x264c36780528087))) (q (q (w 0x2ce43ab872d1316 0xac4c380050086 0x2324010c021007a 0x1d0201ed0330057) (w 0x4341184045827a 0x53402287110502 0x245400981fd0e82 0x2622024c02b0042)) (q (w 0x17c47d404d8a6a 0x2e1c4c4899300c2 0x24540098b390216 0x142e18049009a) (w 0xf43a3802b0042 0xf64c380210636 0xac01e802f040d 0x261c010831b000a)))))) (q (q (q (q (q (w 0xae13989268043 0x192017c71f1ba1 0x230c81b83350096 0x24c40eb857f007e) (w 0x4c4ca80090726 0xba004c025132e 0x2cc04d80270442 0x347c01f402f8026)) (q (w 0x1400983931262 0x2401789970042 0x140108025012a 0x8401283210072) (w 0x81c0024009932e 0x641078096805f 0x51200cc20b0436 0x644988c3903ae))) (q (q (w 0x40dc4a482290096 0xe644c880ed0cfa 0xc28789951316 0x1cb428783fd0026) (w 0x944cb80130b86 0x2e2c01080050012 0x43d44c340098042 0x194c895844b154e)) (q (w 0x289c441829b1aee 0x417c66385e31426 0x19dc46388c5119e 0x1d1c2e1872d15ba) (w 0x4403889970d12 0x6601c8009000a 0xe2c13a870720cd 0x194c895844b154e)))) (q (q (q (w 0x289c441829b1aee 0x331c2f18a131422 0x231c46288cf20be 0x170c3968add0cee) (w 0x864cb86890e8e 0x36fa01ac1fd0069 0xd448a403d8102 0x1cb40cd40359332)) (q (w 0xf4051403f8cc6 0x18c19b898911f6 0xfc1f286b70cc6 0x261c57a85c30022) (w 0x26640d48bd5012a 0x140048019006a 0xf45e28034807b 0x1b5411c40358032))) (q (q (w 0xd60048019006a 0x5044c5402f805e 0x1402183c5007b 0x1d5c3d280350032) (w 0x6600486d5005e 0x3443c881090e81 0x1b5401c80131332 0x42017c0190012)) (q (w 0x1401280950042 0x8601780190012 0xf94248827b00c9 0x16a46ba8919066a) (w 0x18c0a18a4b0cc6 0x170c13482950d12 0x112012c0130e8e 0x38ac498820b0136))))) (q (q (q (q (w 0x1d1c2e180110d12 0x2541c98003004a 0x140178021004a 0x6400183930012) (w 0x249c7e48294804b 0x38446b816b144e 0x264296885b1af6 0xe4c39682691236)) (q (w 0xf400987570006 0x2400c8025005e 0x8459c8993000a 0x4047694005931e) (w 0x4c0c78793098e 0x177c3ee819e8013 0x2606f8009052e 0x100c027812f00e5))) (q (q (w 0x131c15280830066 0x4b40ab40198016 0x110c79c800c8043 0x57c089824d0182) (w 0x5441ef40258f26 0x62017c1f30266 0x4c68f80198506 0x1dcc25b87d68067)) (q (w 0xd607287930fba 0xd402c8bd10555 0x27b401280e50496 0x52c291403988ce) (w 0x41c7b8403d845e 0x10e0448558807f 0xe3a004c7930011 0x1164c3899901a2)))) (q (q (q (w 0x81410582cd18d9 0x2952024c2290f3e 0x12e6c18e0f2042 0x1d1c3c2878b0eb9) (w 0x13e06180bc809b 0x45144cb4053922a 0x1244c38005009e 0x2dca024c0050186)) (q (w 0x16ec2218d190d4a 0xd451380590676 0xe14729824b118a 0x25244c4815f01ca) (w 0x24540f080251316 0x1406180090f26 0xd601c8926804b 0x30c01a87250049))) (q (q (w 0x12143764025800a 0x57401e82890c26 0xb425b85df049a 0x45858dd10046) (w 0x139c0f8813b01ba 0x26240e380d71316 0x30c48a80191262 0xcfc4cb80131332)) (q (w 0x940088049000a 0x385c36986f28003 0x2c755833b069e 0x3d9200cc013000a) (w 0x2b9c44f913f016a 0x1e1447488eb141a 0x1bcc05386b5042a 0x6466986090c22)))))))) (q (q (q (q (q (q (w 0x139c06182290c8e 0x1c002879f0c42 0x413640078026 0x5541f285268003) (w 0x854208811f09b6 0x25f441f81491912 0x233c02e87e114ce 0x394c47d88d1118e)) (q (w 0x262c1bc820d01d6 0x244c480d1013a 0x30c0088999008a 0xc7c392813f000a) (w 0x32c6ec40098162 0xdfc66380070b76 0x10c3928065075e 0x1d5c3cf80c30452))) (q (q (w 0x1e00284e70e8e 0xd3c1c38d811b71 0x1a5c7558203154e 0xa3c2b385730d0e) (w 0xcd406c8cb7165e 0x114c5138015000e 0x231c462805d1426 0x154c106873911f6)) (q (w 0x262c4c4810b0c42 0x44392813f0456 0x30c05882290f3e 0x25240e28009000a) (w 0xdfc02640078026 0x131c5098a27075e 0x262446388c5066a 0x16140e3873901e2)))) (q (q (q (w 0x71400480070a96 0x24c44a4879f0452 0x1c9400280c30162 0x12400089970022) (w 0x30c01784748003 0x44cb8005044e 0x314c4c64001931a 0xca000c0050002)) (q (w 0x1e48a80050186 0x1e7c1148241206d 0x262400584c7130e 0x4433d8007063e) (w 0x4c00080050186 0x26340028c53132e 0x309c0984001932a 0x82003c50f1292))) (q (q (w 0x26e2004c1f303fa 0x2662005c927022a 0x5628785f3003a 0x334c35988731da5) (w 0x4c00284c70dee 0x253c04589568033 0x5c00781ba803b 0x131c287802b1332)) (q (w 0x249c0f88030801f 0x43c00d82a48043 0x131c010914503e2 0x5a00dc0130186) (w 0x131c0fe80831846 0x3c3ab801b122a 0x7cc005400f8186 0x1cec4e384ad12b6))))) (q (q (q (q (w 0x105c00782530c32 0x14061850f0be6 0x3ba005c051122a 0x1c4c488eb15ce) (w 0x244cb80010022 0x14448a80050186 0x17cc06380010016 0x344400280010a1e)) (q (w 0x10c00c4007800a 0x143cf82270452 0x3e00a89968017 0x347c2ea88590bc5) (w 0x8a400589490086 0x2c429f879f044e 0x1d5c00280c30a1e 0x1400789970026))) (q (q (w 0x3444000800704da 0x13f2000c995000a 0x2b8a003c4f9030a 0x2acc09a85230362) (w 0x30c060824d001a 0x28345dc826e8017 0x208441188250082 0xcd4072839f051e)) (q (w 0x264c47d82c10016 0x26440e882870412 0xe1400086d51976 0x14061802f1292) (w 0x36c553400b8026 0x1c0b08703077a 0x17cc1ce83490672 0x28345338547000a)))) (q (q (q (w 0x2ee44628a27118e 0x1e0008e53119a 0x24411690711031 0x1c60b88fb0412) (w 0x209c08d883f01ce 0x151c46888c7119e 0x2c4c48b451ca6 0x262c65d83850392)) (q (w 0x1b544c889311292 0x784061802f0002 0x265c00980051332 0x1e0028053067e) (w 0x280c47d85bb04e1 0x209c5138993031a 0xe1447188d7102a 0x24c468289491aee))) (q (q (w 0x1401780011322 0x14c00380130eae 0xa419f80050186 0xe7440a4007931a) (w 0x1a005c0011606 0x142003c98d185a 0x2634002899908ce 0xe6c345400f800e)) (q (w 0x264c0058395002b 0x5e00980011322 0x5600080150015 0x5e0288b39002d) (w 0x2e00583950029 0x1e0038017001d 0x3444c5822b0765 0x4c4c389990f2e)))))) (q (q (q (q (q (w 0x435b8db0801f 0x177c12286ac802b 0x41403d804b18be 0x1cd403a8401044a) (w 0x5e00280010daa 0x24c410f81a51315 0x6e00389868033 0x1d14609868704b5)) (q (w 0x7c07a80db0522 0x1adc312801504de 0x433b87250be6 0x21b200ac0050f2e) (w 0x3ac42b388fb041a 0x5c4c48b4503f2 0x20fc5dc80151326 0x23345068af1144e))) (q (q (w 0x1ce446388c5119e 0x6e4068854b1292 0x1c940618999001e 0x1c00880010cee) (w 0x6c0028003122a 0x3e00280470026 0x35dc84a80b705f1 0x284c13a8af1144e)) (q (w 0x1ce446388c521a6 0x1a2439287470a96 0x1894000866b0d6e 0x154c0d38f64802b) (w 0x8ac0d289891262 0x1413680151316 0x443928001001e 0x3c44984015800e)))) (q (q (q (w 0x8ac11983350416 0x3c00280c3002e 0x4433b801b0006 0x264c003826d0002) (w 0x69c00c4003802a 0x26242a98e6d118e 0x14008826d0006 0x1c94000800f000e)) (q (w 0xc05d801a8007 0x147c001c98d000a 0x252468285aa800f 0x1cec4c880090142) (w 0xc28780010be6 0x1406180070eae 0x16aa007c013228a 0x1c7c01b4015866a))) (q (q (w 0x1ce40d38931004e 0x1cb4002853f0162 0x4433b80070006 0x1cec007826d0002) (w 0xc28780050be6 0x1c1f18996800f 0x2c008400f800a 0x73a005c00f1332)) (q (w 0x248c05080091a0e 0x266400180011672 0x1c4cb4009800a 0x1c0058008800f) (w 0x26028800f0022 0x2e0028217006d 0x1a2c47c83c71029 0x2c682899310a6))))) (q (q (q (w 0x3c4cc80091672 0x30c00880030002 0x81c0014009800a 0x30400a801c8017) (w 0x1dc08f800d145e 0x96401f8e851312 0x1408381ff04a6 0x2ce400580030002)) (q (w 0x1c0048991122a 0xaec01d400d8026 0x1a2c42983830702 0x264c68288f9102a) (w 0x1c59c800d0022 0x24000800b0eae 0x65a007c051001b 0x381403d846101fe))) (q (q (w 0x3e8c216843512d6 0x1d0438687110b26 0x1b2c1f281ed1312 0x189447c83971292) (w 0x262c4c889930326 0x340018001000a 0x24007800b1672 0x12fc49840018026)) (w 0xc00680011316 0x600280c30012 0x1c0008c970009 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h58 h63 h64 h91 h108 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2692897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,Z1799,(R Z2458 u64 64)⟩,⟨⟨Z186,Z3761,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2665⟩,⟨⟨Z492,Z3907,Z492,Z492⟩,Z1305,(R Z2143 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z674,Z4046,Z674,Z674⟩,(R u63 Z1557 63),Z2346,(R u63 Z3228 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1839,(R Z2487 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3789,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2025,Z2791⟩,⟨⟨Z516,Z3932,Z516,Z516⟩,(R u28 Z1414 28),(R Z2217 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z727,Z4070,Z727,Z727⟩,Z1636,Z2369,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u101 Z1895 101),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z400,Z3840,Z400,Z400⟩,Z1202,Z2050,(R u63 Z2824 63)⟩,⟨⟨Z566,Z3957,Z566,Z566⟩,Z1510,Z2234,(R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z776,Z4116,Z776,Z776⟩,Z1727,Z2387,Z3333⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,(R u21 Z1050 21),(R u101 Z1938 101),Z2646⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,Z1227,(R u57 Z2074 57),(R Z2885 u64 64)⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,Z1533,(R u101 Z2311 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z796,Z4144,Z796,Z796⟩,(R Z1761 u97 97),Z2415,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,Z821,Z1809,Z2465⟩,⟨⟨Z190,Z3769,Z190,Z190⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2764⟩,⟨⟨Z498,Z3914,Z498,Z498⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z697,(R (R Z4053 u27 27) u91 91),Z697,Z697⟩,(R u63 Z1573 63),Z2351,(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,Z927,Z1845,(R u121 Z2516 121)⟩,⟨⟨Z332,Z3820,Z332,Z332⟩,(R u85 Z1168 85),Z2030,Z2796⟩,⟨⟨Z530,Z3938,Z530,Z530⟩,Z1470,(R Z2221 u108 108),(R u57 Z3002 57)⟩,⟨⟨Z748,Z4076,Z748,Z748⟩,Z1648,Z2373,Z3316⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,(R u37 Z1907 37),Z2600⟩,⟨⟨Z404,Z3860,Z404,Z404⟩,Z1215,Z2055,Z2842⟩,⟨⟨Z587,(R (R Z3965 u27 27) u91 91),Z587,Z587⟩,Z1514,Z2238,(R u57 Z3111 57)⟩,⟨⟨Z780,Z4122,Z780,Z780⟩,(R Z1735 u33 33),Z2391,Z3341⟩⟩,⟨⟨⟨Z174,Z3724,Z174,Z174⟩,(R u85 Z1066 85),Z1958,Z2651⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,(R u57 Z1245 57),(R u121 Z2096 121),Z2901⟩,⟨⟨Z647,Z4026,Z647,Z647⟩,Z1539,Z2330,Z3188⟩,⟨⟨Z805,Z4151,Z805,Z805⟩,Z1771,(R Z2429 u127 127),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3587,(R u1 Z37 1),(R u1 Z37 1)⟩,Z825,(R Z1814 u97 97),Z2476⟩,⟨⟨Z284,Z3776,Z284,Z284⟩,(R u21 Z1130 21),Z2011,Z2768⟩,⟨⟨Z502,Z3922,Z502,Z502⟩,(R u28 Z1406 28),Z2175,(R u121 Z2937 121)⟩,⟨⟨Z713,(R (R Z4057 u27 27) u91 91),Z713,Z713⟩,(R (R Z1605 u91 91) u127 127),Z2358,Z3303⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,(R Z932 u81 81),(R Z1867 u116 116),Z2553⟩,⟨⟨Z336,Z3825,Z336,Z336⟩,Z1180,Z2042,(R Z2803 u117 117)⟩,⟨⟨Z543,(R (R Z3945 u27 27) u91 91),Z543,Z543⟩,(R u85 Z1488 85),Z2226,(R u121 Z3027 121)⟩,⟨⟨Z753,Z4105,Z753,Z753⟩,(R Z1655 u92 92),Z2377,Z3321⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,Z1016,(R u37 Z1913 37),Z2616⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1219,Z2059,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z602,Z3971,Z602,Z602⟩,Z1518,Z2242,(R u121 Z3137 121)⟩,⟨⟨Z786,Z4129,Z786,Z786⟩,Z1752,(R u63 Z2399 63),Z3412⟩⟩,⟨⟨⟨Z178,Z3742,Z178,Z178⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2655⟩,⟨⟨Z477,Z3886,Z477,Z477⟩,(R u121 Z1280 121),Z2117,(R Z2908 u116 116)⟩,⟨⟨Z657,(R (R Z4034 u27 27) u91 91),Z657,Z657⟩,Z1543,Z2336,Z3200⟩,⟨⟨Z809,Z4165,Z809,Z809⟩,Z1782,(R Z2434 u127 127),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1819,(R Z2483 u108 108)⟩,⟨⟨Z289,Z3783,Z289,Z289⟩,(R u21 Z1142 21),Z2020,(R Z2776 u53 53)⟩,⟨⟨Z506,Z3928,Z506,Z506⟩,(R u28 Z1410 28),Z2194,(R u121 Z2941 121)⟩,⟨⟨Z720,(R (R Z4063 u27 27) u91 91),Z720,Z720⟩,Z1609,Z2365,Z3307⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z957 u17 17) u27 27),(R u37 Z1875 37),(R Z2567 u58 58)⟩,⟨⟨(R Z352 u69 69),Z3829,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1196,Z2046,Z2812⟩,⟨⟨Z556,Z3951,Z556,Z556⟩,Z1503,Z2230,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z772,Z4111,Z772,Z772⟩,Z1712,Z2381,Z3326⟩⟩,⟨⟨⟨Z154,Z3710,Z154,Z154⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1934 101),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2063,Z2865⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3977,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1527,(R u37 Z2284 37),Z3166⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,Z1756,Z2404,Z3427⟩⟩,⟨⟨⟨Z182,Z3756,Z182,Z182⟩,(R u21 Z1085 21),(R u37 Z1974 37),Z2659⟩,⟨⟨Z486,Z3901,Z486,Z486⟩,Z1294,(R Z2138 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R Z668 u69 69),Z4040,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2342,(R Z3207 u122 122)⟩,⟨Z813,(R Z1791 u33 33),Z2444,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,Z818,Z1800,(R Z2459 u64 64)⟩,⟨⟨Z187,Z3762,Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2666⟩,⟨⟨Z495,Z3909,Z495,Z495⟩,(R Z1313 u58 58),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z683,Z4047,Z683,Z683⟩,(R u63 Z1562 63),Z2347,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1842,Z2488⟩,⟨⟨Z300,Z3791,Z300,Z300⟩,(R u85 Z1159 85),Z2026,Z2792⟩,⟨⟨Z519,Z3933,Z519,Z519⟩,(R u28 (R Z1415 u27 27) 28),(R Z2218 u108 108),Z2999⟩,⟨⟨Z730,Z4071,Z730,Z730⟩,Z1641,Z2370,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z984 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2592 u122 122)⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,Z1203,Z2051,(R Z2829 u53 53)⟩,⟨⟨(R u28 Z573 28),Z3958,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1511,Z2235,(R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,Z1729,(R u63 Z2388 63),Z3335⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),Z2648⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,Z1228,(R u57 Z2076 57),Z2888⟩,⟨⟨(R Z640 u5 5),Z4022,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1536,(R u101 Z2317 101),(R Z3182 u64 64)⟩,⟨⟨Z797,Z4145,Z797,Z797⟩,(R Z1763 u97 97),Z2417,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,Z1810,Z2469⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z2765⟩,⟨⟨Z499,Z3916,Z499,Z499⟩,(R Z1339 u122 122),(R Z2168 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z698,(R (R Z4054 u27 27) u91 91),Z698,Z698⟩,(R Z1574 u27 27),Z2353,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,Z1851,Z2541⟩,⟨⟨Z333,Z3821,Z333,Z333⟩,(R u85 Z1169 85),Z2031,Z2797⟩,⟨⟨(R Z533 u27 27),Z3940,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1475 85),Z2222,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z749,Z4077,Z749,Z749⟩,Z1652,Z2374,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u37 Z1908 37),Z2606⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,Z1216,Z2056,Z2851⟩,⟨⟨Z592,Z3966,Z592,Z592⟩,Z1515,Z2239,(R u57 Z3112 57)⟩,⟨⟨Z781,Z4124,Z781,Z781⟩,(R Z1737 u33 33),(R u63 Z2392 63),Z3352⟩⟩,⟨⟨⟨Z175,Z3733,Z175,Z175⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),Z2652⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,(R (R Z1256 u17 17) u27 27),(R u121 Z2100 121),Z2905⟩,⟨⟨Z648,Z4027,Z648,Z648⟩,Z1540,Z2332,Z3193⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,Z1773,(R Z2431 u127 127),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,Z827,(R Z1815 u97 97),Z2477⟩,⟨⟨Z285,Z3778,Z285,Z285⟩,(R u21 Z1131 21),Z2016,Z2769⟩,⟨⟨Z503,Z3923,Z503,Z503⟩,(R u28 Z1407 28),Z2191,(R u121 Z2938 121)⟩,⟨⟨Z714,(R (R Z4058 u27 27) u91 91),Z714,Z714⟩,Z1606,Z2359,Z3304⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z934 u81 81),(R (R Z1868 u108 108) u116 116),(R Z2562 u58 58)⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,Z1182,Z2043,(R Z2804 u117 117)⟩,⟨⟨Z545,Z3946,Z545,Z545⟩,Z1496,Z2227,(R u121 Z3028 121)⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,Z1656,Z2378,Z3322⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,Z1018,Z1931,Z2618⟩,⟨⟨(R u1 Z417 1),Z3866,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1220,Z2060,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R Z612 u92 92),Z3972,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1519,Z2243,(R u121 Z3138 121)⟩,⟨⟨Z787,Z4130,Z787,Z787⟩,Z1753,Z2400,Z3420⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2656⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,Z1288,Z2119,Z2909⟩,⟨⟨Z660,Z4035,Z660,Z660⟩,Z1544,Z2339,Z3204⟩,⟨Z810,Z1785,Z2435,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3611,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u17 17),Z1820,(R Z2484 u108 108)⟩,⟨⟨Z290,Z3784,Z290,Z290⟩,(R u21 Z1144 21),Z2022,(R Z2777 u53 53)⟩,⟨⟨Z507,Z3929,Z507,Z507⟩,(R u28 Z1411 28),Z2195,(R u121 Z2942 121)⟩,⟨⟨Z721,Z4067,Z721,Z721⟩,(R u28 Z1611 28),Z2366,Z3308⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2586⟩,⟨⟨Z374,Z3830,Z374,Z374⟩,Z1197,Z2047,(R u63 Z2814 63)⟩,⟨⟨(R Z559 u91 91),Z3952,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1504,Z2231,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,Z1723,Z2382,Z3327⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1935 101),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,Z2064,(R Z2880 u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3978,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1529,(R u37 Z2287 37),Z3178⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,Z1757,Z2409,Z3428⟩⟩,⟨⟨⟨Z183,Z3758,Z183,Z183⟩,(R u85 Z1103 85),Z1983,Z2661⟩,⟨⟨Z488,(R (R Z3902 u27 27) u91 91),Z488,Z488⟩,Z1296,(R Z2140 u58 58),(R u57 Z2920 57)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1550,Z2343,(R Z3209 u122 122)⟩,⟨Z814,Z1796,Z2450,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3555,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z819,Z1801,(R Z2460 u64 64)⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z2667⟩,⟨⟨Z496,Z3910,Z496,Z496⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2164 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z690,Z4048,Z690,Z690⟩,(R u63 Z1563 63),Z2348,(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,Z1843,(R u57 Z2490 57)⟩,⟨⟨(R Z323 u5 5),Z3810,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),Z2028,Z2793⟩,⟨⟨Z521,Z3936,Z521,Z521⟩,(R u21 Z1449 21),(R Z2219 u108 108),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z736,Z4072,Z736,Z736⟩,Z1646,Z2371,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z988 u81 81) u91 91),Z1905,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z402,Z3858,Z402,Z402⟩,Z1213,Z2052,Z2838⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,Z1512,Z2236,Z3105⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1732,Z2389,Z3337⟩⟩,⟨⟨⟨Z172,Z3721,Z172,Z172⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z2649⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,Z1231,(R u57 Z2080 57),Z2899⟩,⟨⟨(R Z643 u5 5),Z4023,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1537,Z2325,(R Z3183 u58 58)⟩,⟨⟨Z798,Z4146,Z798,Z798⟩,Z1765,Z2421,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3569,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z823,Z1811,Z2471⟩,⟨⟨Z261,Z3774,Z261,Z261⟩,Z1128,(R u101 Z2000 101),Z2766⟩,⟨⟨Z500,Z3918,Z500,Z500⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),(R u121 Z2935 121)⟩,⟨⟨Z700,(R (R Z4055 u27 27) u91 91),Z700,Z700⟩,Z1582,Z2354,Z3301⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R (R Z1865 u108 108) u116 116),Z2547⟩,⟨⟨Z334,Z3822,Z334,Z334⟩,(R u85 Z1170 85),Z2034,Z2799⟩,⟨⟨Z539,Z3943,Z539,Z539⟩,(R u85 Z1481 85),Z2224,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z751,Z4103,Z751,Z751⟩,(R Z1653 u92 92),Z2375,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1007 28),(R u37 Z1910 37),Z2613⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,Z1217,Z2057,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z593,Z3969,Z593,Z593⟩,Z1516,Z2240,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z784,Z4125,Z784,Z784⟩,Z1749,(R u63 Z2394 63),Z3390⟩⟩,⟨⟨⟨Z176,Z3735,Z176,Z176⟩,Z1076,(R u37 Z1960 37),Z2653⟩,⟨⟨Z474,Z3884,Z474,Z474⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R Z2906 u116 116)⟩,⟨⟨Z650,Z4030,Z650,Z650⟩,Z1541,Z2333,Z3198⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,Z1774,(R Z2432 u127 127),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,Z883,(R Z1817 u97 97),Z2481⟩,⟨⟨Z287,Z3780,Z287,Z287⟩,(R u21 Z1133 21),Z2017,Z2770⟩,⟨⟨Z504,(R (R Z3924 u27 27) u91 91),Z504,Z504⟩,(R u28 Z1408 28),Z2192,(R u121 Z2939 121)⟩,⟨⟨Z718,(R (R Z4061 u27 27) u91 91),Z718,Z718⟩,(R u28 Z1607 28),Z2361,Z3305⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R (R Z1869 u108 108) u116 116),(R Z2563 u58 58)⟩,⟨⟨(R Z349 u69 69),Z3827,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1191,Z2044,Z2806⟩,⟨⟨Z547,Z3949,Z547,Z547⟩,Z1500,Z2228,(R u121 Z3039 121)⟩,⟨⟨Z764,Z4107,Z764,Z764⟩,(R Z1657 u92 92),Z2379,Z3323⟩⟩,⟨⟨⟨Z146,Z3707,Z146,Z146⟩,Z1027,(R u101 Z1932 101),Z2619⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2061,Z2859⟩,⟨⟨(R Z613 u108 108),Z3973,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1520,Z2276,(R u121 Z3150 121)⟩,⟨⟨Z789,Z4133,Z789,Z789⟩,Z1754,(R u63 Z2401 63),Z3424⟩⟩,⟨⟨⟨Z180,Z3749,Z180,Z180⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2657⟩,⟨⟨Z479,Z3896,Z479,Z479⟩,(R u28 Z1289 28),Z2122,(R Z2910 u116 116)⟩,⟨⟨(R Z665 u69 69),Z4038,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,Z2340,(R Z3205 u122 122)⟩,⟨Z811,(R Z1787 u33 33),Z2437,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3612,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1824,Z2485⟩,⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1145 21),Z2023,(R Z2778 u53 53)⟩,⟨⟨Z510,Z3930,Z510,Z510⟩,(R u28 Z1412 28),Z2196,(R u121 Z2943 121)⟩,⟨⟨Z723,Z4068,Z723,Z723⟩,(R u28 Z1617 28),Z2367,Z3309⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R u101 Z1889 101),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z376,Z3833,Z376,Z376⟩,Z1200,Z2048,(R u63 Z2815 63)⟩,⟨⟨(R Z564 u91 91),Z3953,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1506,Z2232,(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z774,Z4114,Z774,Z774⟩,Z1724,Z2383,Z3328⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1936 101),(R Z2644 u116 116)⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u57 Z2067 57),(R Z2881 u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4017,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1530,Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z793,Z4139,Z793,Z793⟩,Z1758,Z2412,Z3430⟩⟩,⟨⟨⟨Z184,Z3759,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2662⟩,⟨⟨Z489,Z3903,Z489,Z489⟩,(R u28 Z1300 28),(R Z2141 u58 58),(R u57 Z2921 57)⟩,⟨⟨(R Z670 u69 69),Z4042,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1551,Z2344,(R Z3210 u122 122)⟩,⟨Z815,Z1797,(R Z2456 u64 64),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,Z820,Z1808,(R Z2461 u64 64)⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z2753⟩,⟨⟨Z497,Z3911,Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2166 u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z694,(R (R Z4050 u27 27) u91 91),Z694,Z694⟩,(R u63 Z1569 63),Z2349,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,Z1844,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,(R u85 Z1167 85),Z2029,Z2794⟩,⟨⟨Z525,Z3937,Z525,Z525⟩,(R u21 Z1458 21),(R Z2220 u108 108),(R u57 Z3001 57)⟩,⟨⟨Z741,Z4075,Z741,Z741⟩,Z1647,Z2372,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R u37 Z1906 37),Z2594⟩,⟨⟨Z403,Z3859,Z403,Z403⟩,Z1214,Z2054,Z2839⟩,⟨⟨(R u28 Z582 28),Z3964,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1513,Z2237,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,(R Z1734 u33 33),(R u63 Z2390 63),Z3339⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z2650⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,(R u57 Z1242 57),(R u121 Z2093 121),Z2900⟩,⟨⟨Z645,Z4025,Z645,Z645⟩,Z1538,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z804,Z4150,Z804,Z804⟩,Z1770,Z2426,Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,Z824,(R Z1813 u97 97),Z2475⟩,⟨⟨Z262,Z3775,Z262,Z262⟩,Z1129,Z2009,Z2767⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,(R u28 Z1405 28),Z2170,(R u121 Z2936 121)⟩,⟨⟨Z702,(R (R Z4056 u27 27) u91 91),Z702,Z702⟩,Z1587,Z2356,Z3302⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,(R Z930 u81 81),(R Z1866 u108 108),Z2551⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,(R u85 Z1171 85),Z2035,(R Z2802 u117 117)⟩,⟨⟨Z542,Z3944,Z542,Z542⟩,(R u85 Z1487 85),Z2225,(R u57 Z3013 57)⟩,⟨⟨Z752,Z4104,Z752,Z752⟩,(R Z1654 u92 92),Z2376,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1012,(R u37 Z1911 37),Z2615⟩,⟨⟨(R u1 Z408 1),Z3863,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2058,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z596,Z3970,Z596,Z596⟩,Z1517,Z2241,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z785,Z4126,Z785,Z785⟩,Z1750,(R u63 Z2398 63),Z3399⟩⟩,⟨⟨⟨Z177,Z3737,Z177,Z177⟩,(R u21 Z1077 21),(R u37 Z1961 37),Z2654⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R Z2907 u116 116)⟩,⟨⟨Z656,Z4031,Z656,Z656⟩,Z1542,Z2335,Z3199⟩,⟨⟨Z808,Z4163,Z808,Z808⟩,Z1775,(R Z2433 u127 127),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1818,(R Z2482 u108 108)⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,(R u21 Z1140 21),Z2019,Z2771⟩,⟨⟨Z505,Z3925,Z505,Z505⟩,(R u28 Z1409 28),Z2193,(R u121 Z2940 121)⟩,⟨⟨Z719,(R (R Z4062 u27 27) u91 91),Z719,Z719⟩,Z1608,Z2362,Z3306⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R u1 Z102 1),(R u1 Z102 1)⟩,Z955,(R (R Z1870 u108 108) u116 116),(R Z2565 u58 58)⟩,⟨⟨(R Z350 u69 69),Z3828,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1194,Z2045,(R u63 Z2811 63)⟩,⟨⟨Z551,Z3950,Z551,Z551⟩,Z1501,Z2229,Z3052⟩,⟨⟨Z771,Z4110,Z771,Z771⟩,(R Z1658 u92 92),Z2380,Z3325⟩⟩,⟨⟨⟨Z150,Z3708,Z150,Z150⟩,(R Z1036 u92 92),(R u101 Z1933 101),(R Z2641 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2062,Z2862⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3974,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1521,(R u37 Z2278 37),Z3158⟩,⟨⟨Z790,Z4134,Z790,Z790⟩,Z1755,(R u63 Z2402 63),Z3425⟩⟩,⟨⟨⟨Z181,Z3752,Z181,Z181⟩,(R u21 Z1083 21),(R u37 Z1972 37),Z2658⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,(R u28 Z1290 28),Z2135,(R Z2911 u116 116)⟩,⟨⟨(R Z666 u69 69),Z4039,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2341,(R Z3206 u122 122)⟩,⟨Z812,(R Z1788 u33 33),Z2439,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1830,(R Z2486 u108 108)⟩,⟨⟨(R Z297 u69 69),Z3787,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),Z2024,Z2790⟩,⟨⟨Z512,Z3931,Z512,Z512⟩,(R u28 Z1413 28),Z2215,(R u121 Z2944 121)⟩,⟨⟨Z724,Z4069,Z724,Z724⟩,(R Z1630 u64 64),Z2368,Z3310⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,(R u101 Z1891 101),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z399,Z3835,Z399,Z399⟩,Z1201,Z2049,(R u63 Z2823 63)⟩,⟨⟨Z565,Z3954,Z565,Z565⟩,Z1507,Z2233,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,Z1726,(R u63 Z2385 63),Z3331⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1937 101),(R Z2645 u116 116)⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,Z1226,(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨Z621,(R (R Z4018 u27 27) u91 91),Z621,Z621⟩,Z1532,(R u101 Z2304 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z795,Z4141,Z795,Z795⟩,(R Z1760 u97 97),Z2413,Z3436⟩⟩,⟨⟨⟨Z185,Z3760,Z185,Z185⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2664⟩,⟨⟨Z491,Z3906,Z491,Z491⟩,(R u28 Z1302 28),(R Z2142 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,Z1553,Z2345,(R u63 Z3225 63)⟩,⟨Z816,Z1798,Z2457,Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
