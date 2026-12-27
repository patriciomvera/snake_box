import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2306161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214689846) (lf 155653) (lf 155653)) (lf 89464347826474012186542088) (lf 14966972615) (lf 3490055)) (node (node (lf 110512261243017) (lf 15772450916) (lf 110512261243017) (lf 110512261243017)) (lf 797232803100295312) (lf 14967070875) (lf 3457353)) (node (lf 7822230220957683957892) (lf 139100906021021) (lf 13208337187768711561254) (lf 100065222246416)) (node (lf 86441664234464075638292494) (lf 56629748359175) (lf 13577299093589848621104) (lf 12080930868))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 5839151123) (lf 3375389)) (node (lf 96217938911367) (lf 93089501971846011145191444) (lf 139103053717709) (lf 3473751)) (node (lf 118207768879251) (lf 4228243487) (lf 7047258185) (lf 98966247473176)) (node (lf 1351843) (lf 1646665) (lf 2056403) (lf 15302156388))) (node (node (node (lf 4764917767) (lf 2064579) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 120960574963860) (lf 3424553)) (node (lf 10403094675) (lf 11437260579666835947542) (lf 123710025212113) (lf 3359079)) (node (lf 84626873552489231146975240) (lf 565315) (lf 1117020816129196200) (lf 10940022812)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 16712122600) (lf 116559507521576))) (node (node (node (lf 40133852209157) (lf 16644735060) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 1108003719927611542) (lf 3522869)) (node (lf 117108257235091) (lf 31339638497305) (lf 107598678076773038304280612) (lf 3252619)) (node (lf 981886983952629915) (lf 117111747322053) (lf 1135037413930401964) (lf 92369580261406)) (node (lf 127005338443943) (lf 14027432133) (lf 778303) (lf 15033860148)))) (node (node (node (node (lf 1335429) (lf 1572931) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 5436448785) (lf 3522833)) (node (node (lf 42333143965709) (lf 15772467302) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 51132995575837) (lf 3244363)) (node (lf 30238650343447) (lf 106115557073053) (lf 9076870068535266394278) (lf 109960827043856)) (node (lf 999886538786652302) (lf 98531217785703672605851654) (lf 1007715) (lf 1573027))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 14698602707) (lf 3359007)) (node (lf 1187857) (lf 93091568025196665124454420) (lf 9298154428528259072156) (lf 3440987)) (node (lf 100615582834823) (lf 106115691372719) (lf 136904835916005) (lf 13087473688)) (node (lf 29140078370853) (lf 99135754527523827993837576) (lf 1728691) (lf 1335403))) (node (node (node (lf 10134560903) (lf 125357748158536) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 1761367) (lf 3162411)) (node (lf 1220629) (lf 100617327796375) (lf 123709958095056) (lf 3506535)) (node (lf 84628054252200188107210760) (lf 1614019) (lf 876643) (lf 12886179868)) (node (lf 30239724216359) (lf 1794253) (lf 2056315) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 48934106603545) (lf 3506487)) (node (lf 86321931657349) (lf 12685107355) (lf 130307766132901) (lf 3416479)) (node (lf 33537051025421) (lf 117111478853765) (lf 909391) (lf 10603749406)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 3162371) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 14362869846) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 123709085556937) (lf 3522835)) (node (node (lf 918828891648401540) (lf 2031851) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 123709890977949) (lf 3391829)) (node (lf 47832447000599) (lf 139100905971869) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 18144022470681) (lf 127008023060679) (lf 811059) (lf 13423108168))) (node (node (node (lf 13221601413) (lf 15301640259) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 102762974726248130400632900) (lf 3490079)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 6376054815) (lf 3514795)) (node (lf 118209782145171) (lf 860289795624386718) (lf 136904835915945) (lf 15033630744)) (node (lf 55528894275589) (lf 128106595147913) (lf 7852433461) (lf 2064419))) (node (node (node (lf 11208417415) (lf 16644636744) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 12617969311018801217558) (lf 3326251)) (node (lf 46731190542357) (lf 1107989974220161190) (lf 6913040483) (lf 3408241)) (node (lf 84122707067016) (lf 46734412161093) (lf 2056427) (lf 117658213859356)) (node (lf 56628540153895) (lf 1925327) (lf 16980598971) (lf 16912810024))) (node (node (node (lf 110511187370119) (lf 16913186902) (lf 110511187370119) (lf 110511187370119)) (lf 26941055115281) (lf 6376104027) (lf 3244351)) (node (lf 117108257235077) (lf 1548349) (lf 1062977070778040484) (lf 3441023)) (node (lf 85837127663780156267462668) (lf 7822338331541218279556) (lf 131407344681134) (lf 15033679902)) (node (lf 22542605918217) (lf 15906480269) (lf 3252619) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 1572971) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 1728595) (lf 3424537)) (node (lf 25840603766799) (lf 1482805) (lf 139103322218709) (lf 3539285)) (node (lf 47832447049751) (lf 4228341815) (lf 57731273498665) (lf 86871619387416)) (node (lf 303139) (lf 7896134315035445444742) (lf 2023651) (lf 14362632278))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 102762974726246480931749908) (lf 3227943)) (node (lf 1204243) (lf 1499191) (lf 123710025162911) (lf 3424613)) (node (lf 7895918115861830975622) (lf 106115624304816) (lf 128108474212521) (lf 16644243480)) (node (lf 125906229469349) (lf 1044949476249747652) (lf 16577781975) (lf 12886278184))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 122609976533143) (lf 3391797)) (node (lf 46732801122309) (lf 9076653868811560468630) (lf 1876069) (lf 3359091)) (node (lf 17044376608787) (lf 55530236715013) (lf 139104127590605) (lf 10469859356)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 139105000063164) (lf 13087703092))) (node (node (node (lf 110511187370117) (lf 1925344) (lf 110511187370117) (lf 110511187370117)) (lf 106114751783057) (lf 14967087323) (lf 3260741)) (node (lf 117110136348821) (lf 106115557187765) (lf 1892455) (lf 83572547584016)) (node (lf 990895282651873420) (lf 47834058006599) (lf 909393) (lf 16912728094)) (node (lf 31338833158153) (lf 14027448519) (lf 3391749) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772074038) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582280) (lf 16040845519) (lf 3178761)) (node (node (lf 7379454313395251101828) (lf 16644866148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466419) (lf 9224371956933029675162) (lf 3490121)) (node (lf 1237015) (lf 106115557138605) (lf 13208364209916567142438) (lf 12886081552)) (node (lf 86441664369572614550798358) (lf 56630687948871) (lf 958563) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 14430150867) (lf 3440925)) (node (lf 113811198828687) (lf 93091568025198314593337380) (lf 139103053717661) (lf 3490135)) (node (lf 87421443301511) (lf 11732412989545260630046) (lf 7047258153) (lf 100065759117336)) (node (lf 1368227) (lf 40136939708425) (lf 2056371) (lf 15435874339))) (node (node (node (lf 4765048839) (lf 116561655005256) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 117112082825364) (lf 3457321)) (node (lf 14161191059) (lf 11437233557518980268054) (lf 123709958095056) (lf 3408231)) (node (lf 84628054144109948558278664) (lf 581699) (lf 1117020815994978472) (lf 92369446043676)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 2040054) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 16913170516) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 1108007568553853078) (lf 3359031)) (node (lf 99516339626131) (lf 4228358203) (lf 107598678058756990325784612) (lf 3449251)) (node (lf 981886983818403986) (lf 125907840344261) (lf 909415) (lf 98966650126366)) (node (lf 127005875314855) (lf 14832771277) (lf 8255168575) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 1597632) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 5436416017) (lf 3358995)) (node (node (lf 42334217805837) (lf 16644882534) (lf 42334217805837) (lf 42334217805837)) (lf 3959873587) (lf 1567303803656044572) (lf 3293515)) (node (lf 47830836387863) (lf 139101174472877) (lf 8781695141208057757862) (lf 116557896908816)) (node (lf 999903581552459926) (lf 118211393167559) (lf 1007699) (lf 1335363))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 14430134419) (lf 3408159)) (node (lf 82209907429036952849055752) (lf 93091568025198314593222676) (lf 1826911) (lf 3178845)) (node (lf 118207768879239) (lf 106115691372703) (lf 128108608659657) (lf 109961363914776)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 1126035161941164210) (lf 1925283))) (node (node (node (lf 11208302727) (lf 126457259802696) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 48934106488855) (lf 3195179)) (node (lf 29139004465171) (lf 135802505322647) (lf 15101313232) (lf 3539303)) (node (lf 84628054252200188107194376) (lf 1630403) (lf 1007723) (lf 10469531676)) (node (lf 25841275035655) (lf 1925325) (lf 1007707) (lf 11275165736))) (node (node (node (lf 79791760533807327459983364) (lf 14362173526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 48934106505241) (lf 3522871)) (node (lf 99516339658901) (lf 12819325083) (lf 128108474179749) (lf 3359103)) (node (lf 51131384569883) (lf 125907571875973) (lf 909359) (lf 109961766567966)) (node (lf 8486322024707362447522) (lf 13758931085) (lf 3187075) (lf 16644472884)))) (node (node (node (node (lf 1335443) (lf 1835200) (lf 1335443) (lf 1335443)) (lf 385069) (lf 123709085556881) (lf 3178773)) (node (node (lf 918828892453707908) (lf 2064491) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 139103053766869) (lf 3424597)) (node (lf 47832446984211) (lf 139100905906333) (lf 1908841) (lf 16644177936)) (node (lf 18144022470673) (lf 118210990497927) (lf 679987) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 102762089264516544363790356) (lf 3522847)) (node (lf 936845489248256140) (lf 99517749035156) (lf 123710025195735) (lf 3342691)) (node (lf 100615985488007) (lf 106115624304816) (lf 128108608430249) (lf 125354526933016)) (node (lf 88255274378863047984037892) (lf 128107132035269) (lf 16712130791) (lf 2064547))) (node (node (node (lf 13355901063) (lf 16913072200) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 12617996333166656798742) (lf 3440941)) (node (lf 46732801155093) (lf 1107989974220161174) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 10268885140) (lf 55530505183301) (lf 1941613) (lf 15033663516)) (node (lf 56627600613383) (lf 1794243) (lf 1135045110511911098) (lf 100067638165556))) (node (node (node (lf 110512261111943) (lf 15302656100) (lf 110512261111943) (lf 110512261111943)) (lf 3288703017) (lf 8255152219) (lf 3547567)) (node (lf 117110136316053) (lf 33539064504349) (lf 1044961022799544484) (lf 3473791)) (node (lf 85837127663781805736230924) (lf 8412634141899923931268) (lf 909421) (lf 125354929586206)) (node (lf 31339370061863) (lf 1695823) (lf 3293443) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 1925312) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 5839167571) (lf 3473689)) (node (lf 96216999387271) (lf 29140480991253) (lf 139103322218701) (lf 3359063)) (node (lf 47832446984199) (lf 4228341791) (lf 7047274569) (lf 10200834072)) (node (lf 319523) (lf 8486430125394151096454) (lf 2023635) (lf 1835043))) (node (node (node (lf 4764803079) (lf 2031683) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 102762974726248130400518164) (lf 3309863)) (node (lf 1543675923) (lf 31339772698647) (lf 123710025097375) (lf 3457381)) (node (lf 7896026205551422750854) (lf 12953567408) (lf 136904835670185) (lf 16912678936)) (node (lf 125905424130181) (lf 936859236700815496) (lf 16577781943) (lf 11274838056))) (node (node (node (lf 40133852209159) (lf 126458065109076) (lf 40133852209159) (lf 40133852209159)) (lf 11879702671) (lf 1108007568553951430) (lf 3424565)) (node (lf 83417800140907063963435012) (lf 31339772813353) (lf 55531981545509) (lf 3391859)) (node (lf 32437673631771) (lf 55531042086981) (lf 139104127590573) (lf 15771861020)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 139104999932092) (lf 109963242962996))) (node (node (node (lf 110512261111941) (lf 2031840) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 14832853147) (lf 3227975)) (node (lf 117110136283269) (lf 106115557187741) (lf 57731273482279) (lf 10939924496)) (node (lf 990895282651824268) (lf 56630151028807) (lf 892977) (lf 11274616867)) (node (lf 57728186064937) (lf 14966989007) (lf 3514795) (lf 15033876534))))) (node (node (node (node (node (lf 1106053) (lf 16644489270) (lf 1106053) (lf 1106053)) (lf 89464347826477860678565896) (lf 14966972559) (lf 3178765)) (node (node (lf 15944059559941) (lf 16913301604) (lf 15944059559941) (lf 15944059559941)) (lf 3691421747) (lf 1810525) (lf 3539273)) (node (lf 30238247673875) (lf 106115557138589) (lf 13208364209366475784230) (lf 9664225296)) (node (lf 86441664369572614550765582) (lf 47834057990151) (lf 958547) (lf 12215148598))) (node (node (node (lf 78582687194285503361908741) (lf 14227767363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1053944579064430754) (lf 14698586323) (lf 3490077)) (node (lf 927837190414786694) (lf 93091568025198314593337364) (lf 139103053652125) (lf 3539287)) (node (lf 100615985504407) (lf 106115691405495) (lf 57731139051561) (lf 12886147096)) (node (lf 1466531) (lf 99135754527527676485877828) (lf 1859795) (lf 15436374118))) (node (node (node (lf 79187223900077411688054791) (lf 117661166649416) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218125) (lf 990909030104334484) (lf 3506473)) (node (lf 10403111059) (lf 11437260579666835849238) (lf 123709958095056) (lf 3424615)) (node (lf 84628054252200188107210772) (lf 680003) (lf 893035) (lf 98966515908636)) (node (lf 8412490009117514285188) (lf 1695949) (lf 16712122600) (lf 15033761832))) (node (node (node (lf 40133852274697) (lf 15034138710) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 9076798001593970114710) (lf 3408183)) (node (lf 117108525670547) (lf 94905178124558541550665754) (lf 107598678076773038304034852) (lf 3187075)) (node (lf 981886983952621714) (lf 112713432342661) (lf 7449927759) (lf 100066161770526)) (node (lf 127005875364007) (lf 15906513101) (lf 7449862207) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 13423345736) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 123709085573321) (lf 3391763)) (node (node (lf 9887797121270329483268) (lf 16913317990) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405331) (lf 123709890978005) (lf 3342667)) (node (lf 30238247673863) (lf 139101174472861) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 999903581552459918) (lf 127007486189767) (lf 1007667) (lf 1597603))) (node (node (node (lf 13221568645) (lf 1835075) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 1744981) (lf 3440927)) (node (lf 792713258540826760) (lf 103915996881045) (lf 6376087639) (lf 3277149)) (node (lf 118209782161559) (lf 106115691307167) (lf 128108608659625) (lf 116558433779736)) (node (lf 55528894308389) (lf 99135754527527676485861384) (lf 7852564565) (lf 2031651))) (node (node (node (lf 13355786375) (lf 13422649416) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 12617996333166656897094) (lf 3244331)) (node (lf 46732801122323) (lf 135801968320663) (lf 15101296848) (lf 3285391)) (node (lf 84122774184073) (lf 1728707) (lf 1941739) (lf 109961632350236)) (node (lf 56628003282983) (lf 1695939) (lf 1007675) (lf 15771959336))) (node (node (node (lf 84122371432583) (lf 15772336214) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 48933972287513) (lf 3473723)) (node (lf 117108525703317) (lf 16845889723) (lf 130307497435301) (lf 3383707)) (node (lf 51131384602653) (lf 125908377247941) (lf 7449927759) (lf 116558836432926)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 3195139) (lf 16912908340)))) (node (node (node (node (lf 1597587) (lf 15302393956) (lf 1597587) (lf 1597587)) (lf 483373) (lf 123709085524113) (lf 3375385)) (node (node (lf 1171471) (lf 2064619) (lf 1171471) (lf 1171471)) (lf 12550856883) (lf 139103053766813) (lf 3473749)) (node (lf 30238650327047) (lf 9298010295745849426076) (lf 7047274597) (lf 16912613392)) (node (lf 18144022437905) (lf 127008023109831) (lf 13651140117477859147826) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 15435874371) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 102762974726248130400632852) (lf 3178789)) (node (lf 936845489248256136) (lf 846776247694688404) (lf 123710025195679) (lf 3375461)) (node (lf 118209782145159) (lf 106115624304816) (lf 136904835899593) (lf 126454038577176)) (node (lf 99517413531813) (lf 128106595131529) (lf 16712130775) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 12617996332616565440534) (lf 3440943)) (node (lf 29139004465157) (lf 1107986125593821334) (lf 15504023779) (lf 3482023)) (node (lf 10268885128) (lf 55531042054213) (lf 7315693645) (lf 125354795368476)) (node (lf 56628540203047) (lf 1925339) (lf 139104127525053) (lf 12886376500))) (node (node (node (lf 84122371432581) (lf 15436873830) (lf 84122371432581) (lf 84122371432581)) (lf 3288670225) (lf 6376087635) (lf 3178821)) (node (lf 99516339626117) (lf 33538661785629) (lf 1062975421309026468) (lf 3506559)) (node (lf 121506572181645) (lf 8412670172895966150788) (lf 7449976913) (lf 126454441230366)) (node (lf 26940786663433) (lf 6376005711) (lf 3326211) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 2031808) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 6107603027) (lf 3490073)) (node (lf 113809185431687) (lf 33538930286629) (lf 123709890863261) (lf 3408215)) (node (lf 87421443301523) (lf 4228309039) (lf 7047274537) (lf 10939990040)) (node (lf 417827) (lf 8486466154191170060422) (lf 2023603) (lf 1835171))) (node (node (node (lf 4764852231) (lf 2031811) (lf 4764852231) (lf 4764852231)) (lf 11611185293) (lf 121510330671253) (lf 3375401)) (node (lf 82814444134824463330082835) (lf 34638307581975) (lf 122610245099679) (lf 3506533)) (node (lf 1253401) (lf 12953551024) (lf 1117020816129425576) (lf 86871887822876)) (node (lf 99517413499013) (lf 1044945627757707400) (lf 16577650871) (lf 13087604776))) (node (node (node (lf 22541129293829) (lf 14227955796) (lf 22541129293829) (lf 22541129293829)) (lf 16040468655) (lf 999917328870719638) (lf 3473717)) (node (lf 86321931657363) (lf 31339772813337) (lf 57731139018789) (lf 3506547)) (node (lf 50029859676187) (lf 55531042021381) (lf 139104127393965) (lf 16644276252)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 139104060407996) (lf 116560312827956))) (node (node (node (lf 92919001391241) (lf 2064608) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 14967070931) (lf 3375433)) (node (lf 6641530511650192507012) (lf 139101174472891) (lf 13208364209916567371846) (lf 92368640737296)) (node (lf 1302559) (lf 56630687899719) (lf 7315529777) (lf 11275624488)) (node (lf 89464347826477860678582308) (lf 16040730831) (lf 3547567) (lf 125356540198966))))) (node (node (node (node (node (lf 1204357) (lf 16912924726) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 1712209) (lf 3440913)) (node (node (lf 24740957921293) (lf 15435915366) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 51133398294557) (lf 3162443)) (node (lf 47830433718291) (lf 139101174472885) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 122606218043535) (lf 56630687883271) (lf 958515) (lf 1572899))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 14295916691) (lf 3522845)) (node (lf 927837191354310790) (lf 93091568007182266614972436) (lf 9298167940976811278492) (lf 3359067)) (node (lf 118208171548823) (lf 106115691405471) (lf 7047028777) (lf 10201096216)) (node (lf 1351717) (lf 99135754491495030974873608) (lf 1859763) (lf 1925155))) (node (node (node (lf 9597689991) (lf 15034024008) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 120960574849172) (lf 3522857)) (node (lf 14161240211) (lf 11437260579116744491030) (lf 15101313244) (lf 3457383)) (node (lf 84628054252196339615170568) (lf 811075) (lf 909419) (lf 100066027552796)) (node (lf 1368103) (lf 1679555) (lf 2040040) (lf 125355600674856))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 48934106603593) (lf 3473719)) (node (lf 117110136283283) (lf 12819341499) (lf 130307766132933) (lf 3219847)) (node (lf 1286173) (lf 125908377215173) (lf 7449927727) (lf 12886196254)) (node (lf 127005338427527) (lf 14832738501) (lf 1720442135247568958) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 14228652116) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 123709085573265) (lf 3424531)) (node (node (lf 112711552868493) (lf 2031723) (lf 112711552868493) (lf 112711552868493)) (lf 12282405043) (lf 139103322218715) (lf 3375445)) (node (lf 47830433718279) (lf 139100905971885) (lf 9076870068535266164902) (lf 15033565200)) (node (lf 999903581552427150) (lf 113812943986823) (lf 811091) (lf 13422362659))) (node (node (node (lf 10000375941) (lf 1835203) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 64327403610133) (lf 3473695)) (node (lf 936828446616682632) (lf 103366241173668) (lf 6376054863) (lf 3318163)) (node (lf 100615985488019) (lf 105015642808479) (lf 136904835915977) (lf 117657945423896)) (node (lf 55528894341157) (lf 128107132035271) (lf 7852564533) (lf 2031779))) (node (node (node (lf 10134610055) (lf 15772221512) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 12617996333166656897046) (lf 3309867)) (node (lf 29139004497941) (lf 855784546461073558) (lf 1859683) (lf 3375473)) (node (lf 84122707067016) (lf 1613893) (lf 1958123) (lf 116558702215196)) (node (lf 30239321546759) (lf 1794255) (lf 16980599003) (lf 16644374568))) (node (node (node (lf 92919001325703) (lf 16644751446) (lf 92919001325703) (lf 92919001325703)) (lf 3288719401) (lf 1794139) (lf 3178813)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 125908377182341) (lf 131407143362735) (lf 117658348077086)) (node (lf 1384489) (lf 14832738445) (lf 3227907) (lf 12886392886)))) (node (node (node (node (lf 873787397950718084) (lf 15436611686) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 941365585509941392) (lf 3408153)) (node (node (lf 17043571204103) (lf 2064632) (lf 17043571204103) (lf 17043571204103)) (lf 12282388627) (lf 123709890928845) (lf 3490133)) (node (lf 47830836371463) (lf 1564735) (lf 57731273498697) (lf 85772107743256)) (node (lf 18143888220177) (lf 127007486173319) (lf 2056439) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 102762974708232082422267924) (lf 3211559)) (node (lf 936845489248239752) (lf 103366241058964) (lf 123710025162959) (lf 3391845)) (node (lf 6715326495144419672198) (lf 12953567420) (lf 136904835899561) (lf 15771828248)) (node (lf 125905692598437) (lf 128107132035209) (lf 16712130743) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 15034122324) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 118211661586583) (lf 3375413)) (node (lf 46732801187861) (lf 1107989974220062870) (lf 8634112179769926238370) (lf 3539313)) (node (lf 10268868744) (lf 46734143692805) (lf 7315693613) (lf 126454307012636)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 139105000063196) (lf 12080144436))) (node (node (node (lf 92919001325701) (lf 1835115) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3227973)) (node (lf 117108525670533) (lf 1423171021246398492) (lf 1062977070777794724) (lf 3539327)) (node (lf 121508719730837) (lf 1630279) (lf 7449976881) (lf 16644292638)) (node (lf 31338833174537) (lf 6375989319) (lf 3350935) (lf 116560447045686)))) (node (node (node (node (lf 4630618117) (lf 2064576) (lf 4630618117) (lf 4630618117)) (lf 1532079) (lf 5704933395) (lf 3522841)) (node (lf 96217938927759) (lf 31339638464533) (lf 139103322218653) (lf 3424599)) (node (lf 100615582834835) (lf 4228309023) (lf 57731273269289) (lf 92369177608216)) (node (lf 811043) (lf 8486466157489704943750) (lf 2056419) (lf 15301640227))) (node (node (node (lf 2617434119) (lf 2064451) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 120960574963908) (lf 3408169)) (node (lf 10134659219) (lf 11437260579666835947558) (lf 1004422578034032798) (lf 3539301)) (node (lf 31337759301641) (lf 1597507) (lf 1049465172316979368) (lf 10469269532)) (node (lf 125906229502117) (lf 1044949476249747592) (lf 16712122600) (lf 109962437656616))) (node (node (node (lf 40133315338245) (lf 15772319828) (lf 40133315338245) (lf 40133315338245)) (lf 12819226791) (lf 1108007568553951382) (lf 3506485)) (node (lf 99516071190675) (lf 31339772715033) (lf 107598678076773038304280644) (lf 3539315)) (node (lf 102815008776339) (lf 97926681079912863791333380) (lf 1067481769849749676) (lf 16912711708)) (node (lf 96218610196615) (lf 7315628109) (lf 909375) (lf 117659824472116))) (node (node (node (lf 110511187435657) (lf 126459138850916) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 16846151899) (lf 3408201)) (node (lf 7822122132367603810436) (lf 139100906021045) (lf 13208364209916567371814) (lf 98965710602256)) (node (lf 17044242358287) (lf 47833655336967) (lf 663601) (lf 12080021539)) (node (lf 89464347790445215167578120) (lf 14027448463) (lf 3383707) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22660368075002d 0xb3e167859d05ad 0x113a16bc28f05a5 0x1e400b489b8836) (w 0x1ba435b489d80e2 0x2461f58090913f 0x16c4450c0d30549 0x1bb434d48a3850a)) (q (w 0x114c453c67d114b 0x22a61be851f0752 0x1854455c6ed0cc5 0xa140a282c1115b) (w 0x72415f48af81a6 0x19340d98217063a 0x17bc2f585f10c6a 0x1852458c0030bd2))) (q (q (w 0x12d41eb48b3914a 0x164c22748b58976 0x175c2d08440916f 0x46414282c09173) (w 0x106c23384349177 0x37c0778016917b 0x230637686ea917f 0x230e08e8123002d)) (q (w 0x106c233811908a1 0x11742cd8462918b 0x16262c485e688bb 0x1762463c5d70fd9) (w 0x23264078863060e 0x175a465c5d7112d 0x233e2e188cd8b2e 0x2346193832d0449)))) (q (q (q (w 0x1102469c4d109f9 0x14ec2e348d581e6 0x1fac3ed87b511af 0x1a6c376868e91b3) (w 0x23762c484fc91b7 0x195c2ff86eb0bcd 0x17fc36c85948dd7 0x196e371865a8db3)) (q (w 0x1a82325c6e70c95 0x195a46fc6c70daa 0x1bac15448e19156 0x238e46b87f48dd7) (w 0x1ddc3b588d70ec1 0x239e374869091cb 0x1ee440e85371029 0x1ccc29a873891d3))) (q (q (w 0x14e427748eb8e56 0x23be1c8846091db 0x188c478c6e30d25 0x117a479c1730872) (w 0xd8421f48f58972 0x23de2ce82b086c3 0xafa47cc27b0449 0x161c15048fb8cc6)) (q (w 0x1bb436742a18556 0x16dc2e242ab8d82 0x17ee2fd862491fb 0x189617a82f3042d) (w 0x23fe43180f30fd9 0x240632786af0d15 0x170a481c2170786 0x16dc2e149058b6a))))) (q (q (q (q (w 0x24260738016920f 0x10ea485c3070bb5 0x176a219c4330b0a 0x2436242843b85e2) (w 0x194610b85f70ca1 0x892487c3110bb5 0x128c22049118ba2 0x245611982249227)) (q (w 0x5a48bc6e90cb1 0x197a48cc7af107a 0x247634b891b8d62 0x248621b891f854e) (w 0x248e35d86d50d29 0xac2492c4e3086e 0x1ac434b49278622 0x24a620683d68d2f))) (q (q (w 0x24ae0d081a30419 0xf5a496c5530bb9 0x892497c497091a 0xcb419389318472) (w 0x24ce25c845c865b 0x10da49ac6ed0d81 0x193c10b49378b26 0x24ee24f890e9273)) (q (w 0xb5249ec5970bb5 0x68c0d287850b7a 0x249e1478926927f 0x2506094811f002d) (w 0x24224a1c30d0679 0x16cc2df490981f6 0x97c12b8332928b 0x1964374863e928f)))) (q (q (q (w 0x252607481568cb3 0x1a7a4a5c36709e5 0xc8410b494d8dc6 0x19c37c494f8636) (w 0x254637085ee8df3 0x15824a9c0030c9a 0x255627784f3047e 0xbfe17f830f0449)) (q (w 0xf0c00189510d11 0x255e14282a292a3 0x19fa4acc6e10d11 0xafa4adc6910dd2) (w 0xc4c112495d850a 0x17dc2fa43018602 0x17d635886a28627 0x38c49345f78cd2))) (q (q (w 0x257e0d681fc81c7 0x249a14ac2950449 0xd54406492781ea 0xbc419c4961902a) (w 0x259620d844c92c7 0xb0a4b3c5f708a5 0x1ac434149698bee 0x187a4b5c6450d07)) (q (w 0xc24468461f8bfa 0x10c24b6c33d0676 0x3443a2496f86aa 0x17c42f7800292e3) (w 0x23ee2ff88fa8be3 0x25ce15385930869 0x25d63ed83550fc5 0x68c0f2829505a5)))))) (q (q (q (q (q (w 0x25de14782ae852b 0x19aa323c5fd0c8d 0x784112466b8bfa 0xb7414282a683c3) (w 0x17f4330497981a6 0x19864a982168bfb 0xf0a326c64d042d 0xbe411249538d12)) (q (w 0x25f636a86d292f7 0x25fe1aa85210749 0xac24c0c89f0c7d 0x8ec15849838066) (w 0x16c406982a68477 0x42418f88ae930b 0x1a0636a8680915f 0x10da4b8c0d312e1))) (q (q (w 0x156c278498792b6 0x262e47386169313 0x17a62f585e90005 0x186c2f5c6d50c85) (w 0x26364b484508c87 0x114a4c7c32b066d 0x17f44c249918206 0x10d44c581449327)) (q (w 0x1fbc16f87b8932b 0x38c4938016932f 0x249e085876481c7 0x17fe2ff86630585) (w 0x246e30e891b0549 0x111a4ccc27d0165 0x1bb431e499b86de 0x10d2331c663133b)))) (q (q (q (w 0x55a4cfc4e11246 0x17dc22849a18102 0x4740b145f7858e 0x25ea4d1c18f031a) (w 0x11a43ef497b8606 0xa924d2c7210fba 0x25ac1d448e191c2 0x269e32381fc92d7)) (q (w 0x13824d4c6ed0d69 0x17da4d5c2a70b22 0x29a4d6c31f0232 0xcc00b49af84c2) (w 0x25ec4bb82b1017e 0xd2c0d181e5051e 0x1a410149b180aa 0x8cc0e249b38a4e))) (q (q (w 0xac4157833d01ea 0xc1c40340f5860a 0x71401982b1136b 0x8cc19e49b78f0a) (w 0x26d415789b71373 0xcc4dc81c4936b 0x3d407f49b78562 0x25dc01980bf037e)) (q (w 0xa3c4bd82250562 0xdf4258845281eb 0x163c27e49bb88d6 0x9e44bd49bd88a2) (w 0x10fa4dfc33b066e 0x270624c85c30b36 0x16742ec84e9055d 0x13a62e385c30b2e))))) (q (q (q (q (w 0x17642d18233055d 0x22cc0a149c38472 0x13a44db49c59376 0x1e144e3c307055e) (w 0x26dc0df88d09393 0x201a4e5c2af066e 0x170c2ce89c99392 0x7bc48387d3132e)) (q (w 0x225a4e6c2df05c2 0x260c4bb49cf860e 0x4cc00b89cf051e 0x1ebc19582cf025e) (w 0x1214465412f907a 0x32444185ad086a 0x25dc158823f037e 0xb52099c28f0b2e))) (q (q (w 0x1bb4347813301ea 0x894258844f0d36 0x273c19b83250652 0x7bc216841b08d2) (w 0xa3c3d78891027a 0x207409787770216 0x1c4c20a80b08267 0x1a4031809510a2)) (q (w 0x18b40a1818500ae 0x1a7c37686e30c2a 0x57448149838d36 0x26e411249d182b6) (w 0x1ebc44883250652 0x1fac16f880512ee 0x123449449d385c2 0xd9c21f83bb092e)))) (q (q (q (w 0x1a423589c49253 0x8cc0e2892910a2 0xb44024859b066a 0x1d740c889d3059e) (w 0x32407c890901f6 0x22440f789770562 0xa3c445883d0f5e 0x201409787770216)) (q (w 0x24a617087eb05be 0x253a4e2c53d0779 0x22404383c31202 0x21844e789289203) (w 0xb843f5881d0266 0x24a616f89cd100a 0x25da4e9c98b0285 0x25ec11281bd837a))) (q (q (w 0x4c419283291232 0x16f416a82d1026a 0x2014147892910de 0x22443d7881d0fd6) (w 0x24a616f82e1139a 0x24624e6c40d0775 0xb5409a8131037a 0x2244194822512f6)) (q (w 0x16ec16883250f5e 0x10f426141bd851e 0x3d420684030776 0x27563d788910ae2) (w 0x275e23489831135 0x275c430843d1195 0x2c41dd8713032a 0x10fa058c0c90962))))))) (q (q (q (q (q (q (w 0x6544eb8861091a 0x10441d9871307ae 0x16940588415081a 0x275428785110b3e) (w 0x2fc09c8049009e 0x8fc41e813d0192 0x12c44bb823d0466 0x6f4437832b0eee)) (q (w 0xb54081831703de 0x2244194822512f6 0x16ec16883250f5e 0x18da058c81d051e) (w 0x94c0ee82170c96 0x60c2f381ff02b6 0x18b43788645030a 0x113c37186b10b16))) (q (q (w 0x50c4c186190c3a 0x12c43d6888f0322 0x1c4c0ca89d684a7 0x1d7407c80ad10c2) (w 0x1a4235852504a6 0x214401c8049009e 0x2fc05888830272 0x8f415881bf0192)) (q (w 0x12c44bb81a70466 0x89411381bd10de 0xc94194877712f6 0xb4408183170656) (w 0x201414785bb05aa 0x22443d7881d0fd6 0x170a01cc4f9027a 0x256c1d640b18b66)))) (q (q (q (w 0x3444e984368273 0x24143fc41bd8322 0x24a4058803884a7 0x1f7a01cc2df05c2) (w 0x10ac23043b3920a 0x246230cc5bd0262 0x192e02886458262 0x25ec11289b912ed)) (q (w 0x22440d1825f064a 0xcea494c2e10fd6 0xcdc4bd895b84ae 0x26e640e88910346) (w 0x1a6a4e9c4271231 0x236c21a49d5933a 0x251c40e49d99136 0x2776258889a93b7))) (q (q (w 0x20743f589291371 0x1c22494c03905c2 0x25ea384c06900c6 0x8924dcc307112a) (w 0x10da17dc2fb0612 0x20544b083098b5a 0x203429a881493bf 0x24a6483892893c3)) (q (w 0x11424f1c5350b89 0xcea4f2c50311be 0x27a612b89e784be 0x7bc4cb81a303d6) (w 0xa440e282ae83d7 0x2c40f549eb8436 0xe449482df100a 0x7ae4db82ae8073))))) (q (q (q (q (w 0x24a616f85c31009 0x27262ce81ef1391 0xb7c40287d31252 0x1ba4361492985c2) (w 0x27264e485c293db 0x25ec07a89090561 0xb54192832900a6 0x3d6147834b05a2)) (q (w 0x14941aa896b03fd 0x21840df888308da 0xc940d38909044a 0x25ec16b82af0562) (w 0x71c02a81e51362 0xddc09e81ef01ea 0x1ebc448828f0696 0xb524b5c069120e))) (q (q (w 0xb5a4d8c05300aa 0x7b40e083290c96 0x1ebc44880f50566 0x16aa325c28f1362) (w 0xb5c18384570ba6 0x7b410f8329128e 0x130a22bc28f1362 0x115c07a45d38952)) (q (w 0x22441a5864b09ae 0x224407a44578f5e 0xc142e940f58f5e 0x3d40f68947060e) (w 0x10041fc84571212 0xe6c1ce83c5079e 0xd2c09e81ef12d6 0xa3c4d889070f5e)))) (q (q (q (w 0xcc48c40f58742 0xa3c1588977017e 0x3d607a8928860b 0xb54194897b0609) (w 0x26c43d7889105a2 0x115e4948907051e 0xacc22181c113a5 0x7063d7890906ce)) (q (w 0x275a26bc58f0a01 0x12c40c8823d0466 0x21bc3bb82250216 0xe4418b832b064a) (w 0x24240f682d710c2 0x251c182875d0192 0xc1c07182b112ee 0x3d44288457112e))) (q (q (w 0xa3c1a581ef1362 0x24a448387af1122 0x273c4ed40e38072 0x7bc099805503da) (w 0x176444b40f58f5e 0x25ec4bb823f05af 0xb3c1928329044a 0x115e48387af1122)) (q (w 0x242407ac0f510c1 0x7122e9c7af0696 0x1ebc0e08443006e 0x174c07a81c18566) (w 0x115c02a81ed0432 0x1ebc147834b03de 0x6444c140f5920e 0x3e411e82330eba)))))) (q (q (q (q (q (w 0x25ec15889770192 0x42c25889bb044a 0x218418b83250652 0x4bc09982cf0eee) (w 0x21441ce846b00aa 0x2244147834b01ea 0x241c437888b0f5e 0xc0c0e0886080ab)) (q (w 0xc14099839d0ba6 0x21bc02a82cd00a6 0x165c2cd85bb0b7a 0x7bc147890701c6) (w 0xe601c89290696 0xe43f589071251 0x1354284403985c2 0x38e29785c480ab))) (q (q (w 0xe440e8907132d 0x11ec0b1403983de 0x7b4025815481eb 0x4be16a82d304be) (w 0x119c45e88db08a1 0x207a099c41b06fa 0x3ae07582b10622 0x3bc0ab802b0565)) (q (w 0x115211ec8c30383 0x199c35082c70b26 0x179c2c682c6859b 0x1b8c36a86f10cce) (w 0x2782182c6c50d8e 0x140c27f837d09a2 0xe762588563060a 0x40c11e8767063e)))) (q (q (q (w 0x115e28987891016 0x144c18f81190739 0x19f420583aa873b 0x3d22e9c80d0a26) (w 0x131c0c7818905d6 0x1bb434d844d0956 0x106c233837d0ba6 0x11c407880d0e06)) (q (w 0x37c079807100da 0x5540a98057117e 0x3ac22b839d0ece 0x1fbc0e882db0faa) (w 0x16742da85b71022 0x205c3c4880b0b86 0x22fa075c0390e4a 0x3ac2e34047808e))) (q (q (w 0x1ac4364850081d7 0x13f207ac6a30b22 0xca417d45d38ac6 0x4ca325c33b067a) (w 0xc1c39d46a38206 0x114407a85f68d8b 0x234418189ca81eb 0x236e2b185028bef)) (q (w 0x12c416649098a26 0x272a166c31f0232 0x1b5416687190d8a 0x1c740f789090d8e) (w 0x242639181d10e6e 0x1cac29a86c503d5 0xb6c390890906fa 0x16d42db872f0e46))))) (q (q (q (q (w 0x7bc38e85c30b3a 0x12c418249098b8e 0x8f43bc831f1253 0x13fc03881550206) (w 0x221415984d1117e 0x214c4208535038a 0x25ae2ce81c10a26 0xc1c18187b30ac6)) (q (w 0x126c20884cc9307 0x96c45a89a29377 0x96e11288d10676 0x24a618f81191251) (w 0x231c247825b0ec6 0xc3417e89bb0abe 0x134427f87ed0616 0x1fa43ed85350fc6))) (q (q (w 0x144c4c187810fb2 0x157a4c1c5630b2e 0x1fb42ec89bb0472 0x165c3f487db0a6a) (w 0x8cc274896a9347 0x268c15781a1136e 0x16742b18983067a 0x268e18284fe9307)) (q (w 0x1ae223bc15d08ed 0x64c04649b78dc6 0x5c40b78439003e 0x7aa00fc6210d1e) (w 0xc1c27482af0342 0x7bc1be8982811b 0x271c438417183a2 0x7bc0b887990fbe)))) (q (q (q (w 0x137a0b8c5b50b3a 0xb6c0b849cf9246 0x5c601c89090b8e 0x18941e1815d02dd) (w 0x1abc370864f0d12 0xc0c985f30bde 0x227403f80b90e02 0xd3c1ad835d0776)) (q (w 0x1d1c20d80d70872 0x126424f87650fee 0x132c26688b5090a 0x16043e981cd080e) (w 0x188c4da869509fe 0x1b8c36a86c30da2 0x1adc35c86bb0dd2 0x200c3c287f303de))) (q (q (w 0x1ff426888010f06 0x7aa2f7c9bb0ac6 0x17bc27041eb860e 0x7ac3e981ad09a2) (w 0x17be3fe81ef0f0a 0x253c2e682870dd5 0x1bb400f4217842e 0x172c0ae84770d4e)) (q (w 0x1abc302868b0786 0x85c324864f0dca 0x106c06b87650962 0x126424787f704b6) (w 0x8944678247090a 0xc3417e855f0e8e 0x16d43fc82f10616 0x1e0c40187850fe6)))))))) (q (q (q (q (q (q (q (w 0x176200fc5b71002 0x155c00f82178aa6 0x1fe42cb85ef0aaa 0x6b44dd85630b6a) (w 0x16743c281eb0fa6 0x16bc2db87fd03de 0x1ff440381eb0fa6 0xdf41c387f50a6a)) (q (w 0x5c43fc87850706 0x144c0f7834306ee 0x167401c89090b8e 0x1f4a0b8c5b70b6a) (w 0x16bc0f5c80703d6 0x7aa2f7c4d90f0a 0x7ae26c878503de 0x7c24783f307ad))) (q (q (w 0x15542ab85d9119e 0x1bb435a84e10aa6 0x158c4dd84fd0d82 0x7ac0d688070a7e) (w 0x7bc26c84d10bde 0xe448485c70a26 0x3ac0b8859d0b2e 0x16dc3f888030fe6)) (q (w 0x7ae25584ca803f 0x1a741d5844d080e 0x55437480570cfe 0x4cc45e81030d22) (w 0x119c20d85b101ae 0x181618384e88bdf 0x1fdc3a385ef0fa6 0x201c2428499093e)))) (q (q (q (w 0x1fd42da87f90a26 0x11322f7c5b70a6a 0x1b5420d84670d42 0x16044e086d30fee) (w 0x201c467855309ce 0x131c26684ab080e 0x14d43fa85630bde 0x144c3fc801f0ffa)) (q (w 0x16d401c89090b8e 0x7e07581710b6e 0x17be4c1846712c9 0x233c46a88711192) (w 0x16d42cd8597118e 0x140c36386d50d42 0x63a312c5130ac6 0x17dc0aa8153008e))) (q (q (w 0x21041668779047a 0x21c43f687b3112a 0xecc2f787dc808f 0x11c24c85d9060e) (w 0x16742cb86250982 0x1b1c36a86a10b6a 0x1b3c20385810aa6 0x158c28186c10dda)) (q (w 0xb343b144c18a26 0x1f643f483b304b6 0xc1c18582fd0f02 0xf8c24f848f0bb2) (w 0x130425584c7008e 0x165c20385810aa6 0x1b1c36a85b50b3a 0x140c36086ed0d9e))))) (q (q (q (q (w 0x1d8a023c5130ac6 0x18143ec87e9116a 0x260c16683a10a7e 0x158c28186c70daa) (w 0x271c3ef425b8a26 0x167424d825b0f32 0xab427a425b8b6a 0x22d40a983ed07ce)) (q (w 0x1de429f823d1396 0x21044c182cd0742 0x21c43f687b3112a 0x11c26584cd04b6) (w 0x158c28186c70daa 0x16d42ce85990a26 0x2362ce808c808f 0x1a4211ec6d50d8d))) (q (q (w 0xb6c023425b93da 0x7bc0b8801f03a2 0x3ac01c89090b8e 0x11e25c84ca803f) (w 0x131a0b8c12d127d 0x267436042ad8922 0xeec22c839e8923 0xf141e38365000a)) (q (w 0x2fc0bb84a90202 0x13340aa815708f2 0xd9620a807f0996 0x56404b80990cc1) (w 0x64c0c1818502b6 0x7e00f85c2812f 0x2343f282db0ffd 0x7c44685c30b6e)))) (q (q (q (w 0x1de200fc1ef01d6 0x179a046c8710962 0x1b5435d40eb8ae6 0x554014815282b7) (w 0x16cc29485c488b3 0x7e058801e8953 0x5540a980df1131 0x25ec468895a8983)) (q (w 0x9f446845ef8606 0x9a22fbc337067a 0x17bc4688279013e 0x9a62fb830312f6) (w 0x176c2f7c5a30561 0x10c421b84850192 0x168c10b84e48c4b 0x192615b82b1034e))) (q (q (w 0xb42327c2390679 0x127c07f468983ca 0x1400685db0932 0x1a2e192822481ff) (w 0x5a353c34f0775 0x117c23180c31362 0x7c01c87388187 0x15342ec88948073)) (q (w 0xcf411982250aa2 0x216a231c9b912ee 0x158c27f46b78ac6 0x138c4d4869a8d73) (w 0x13441be835508a2 0x1b4612c89148d77 0xac415b8291067a 0xca419284628dd7)))))) (q (q (q (q (q (w 0x22d6079844288c7 0x13c140840f015d 0x53445f83d70126 0x126c24782590472) (w 0x176419e83370dd6 0x536183893b0bb6 0xbb40a684c10501 0x3bc12c89c3044a)) (q (w 0xc1c19b86eb067a 0x22440f7883d112e 0x169c157414d803e 0x231e20583ac917f) (w 0x1332464c25d0675 0xc4c00148d587ca 0x5cc04389d08627 0xcda484c19302de))) (q (q (w 0x24fe1788915862e 0x253e194895b05a1 0x118e1838463066d 0x8944adc9071121) (w 0xcec17c83030652 0x5344c1c26b067a 0x26a61be80f4933b 0x25ac182837d0a05)) (q (w 0x23444681190ac6 0x234443885b30ef2 0x22542e389050b86 0xc0c18b8807112e) (w 0x7bc19e833b060e 0x5340f981fb04d6 0xc1640e814d933a 0xaca4b5c4d109fd)))) (q (q (q (w 0x7cc22b423b8476 0x7c40888170fde 0x1c002813a88af 0x8fc24d855e8277) (w 0x165c2ec85db09d2 0x26762e1859d055e 0x24142e3814d08ad 0x170c2db85b30b3a)) (q (w 0x9d43814457860a 0x534405801f0982 0xea20a6c457060a 0x95c1674305930e) (w 0xdf4268850088af 0x1c0e483881c8983 0x261e2b1837d13c9 0x1c2a4dac2750e29))) (q (q (w 0x260c01c470b84ea 0x2142381c703029a 0x265c392498388d6 0x1ce416f8804938f) (w 0x274e468833a9397 0x1b1613586c50679 0x272c36282df1391 0x7bc01c8703138e)) (q (w 0x119c44d4039829a 0x5c615c8170829b 0x69415783070f65 0xe601c87890342) (w 0x1b163d789070f09 0x131a381c4990881 0x12c00b49c78956 0xc2c17e82249393))))) (q (q (q (q (w 0x118402680169397 0x16a62de85a9052e 0x27260aa84591391 0x20c04784131331) (w 0x7b41eb89af0722 0x12cc25b82250c32 0xc9419489c90096 0xb4c16a80c30656)) (q (w 0x54c0aa84590b52 0x222a025c5bd025a 0xeac1bb837d0a22 0x102c34d86ed0cfa) (w 0x1e44288467029a 0x177c2c0408f80ae 0x175c2668553080e 0x10d40d48485012e))) (q (q (w 0x1a3c367862d0552 0x1a7c37686e30cae 0x106c2d8889b0d36 0xf02061c0d70962) (w 0x14f44e283d707f2 0x224446584f5091e 0x25a1c8c897107a 0x7e40d480ab1202)) (q (w 0x182422a82a90706 0x19cc350862f0cba 0x1b4c36b846f0daa 0x101c1fd8581097e) (w 0x154c2ea84c7099a 0x7bc44585630722 0x12c420d85b10892 0x21444dd819301ae)))) (q (q (q (w 0xc343ae80c308ce 0x1fac3bb82f1103a 0x223c41d87ad0072 0x123c25f41f9912e) (w 0xebc1c684cd0996 0x21440fc85110a12 0xcc01a80c308ce 0x1eb441d888f02ae)) (q (w 0x1d7417880190892 0x1fac40e8897061a 0x1ddc258808f0072 0x9ac12e82790e26) (w 0xa0c2d185a70592 0x272c194894f0676 0x40c40e8891112e 0x23e092883d1282))) (q (q (w 0x30e10c821f0629 0x974284851d1115 0x253c19d85a70592 0x225a10fc5130652) (w 0x23c10f82c99396 0x2732047c81d1122 0x21441a78377113a 0x1a7c45e843908aa)) (q (w 0x18b437686e30d1e 0xf5c06b80970c52 0x127c24d848f0eba 0x224444785dd090a) (w 0x16c43d6883b107a 0x8e438988970836 0xca4112822704fa 0xcf419b8317064a))))))) (q (q (q (q (q (q (w 0x207444884b1011e 0x47c08180390fd6 0x250400c81250eee 0x126444b408f907a) (w 0x3c40ab802d088e 0x20f44a0808f10c2 0xca422b833a811f 0x224404782c9043f)) (q (w 0x106c4ec4315903a 0x5cc042809688af 0x16a60c986230c5a 0xd3c441852b0771) (w 0x1a4c0ff8439035a 0x27422efc5b10c82 0x5a404c80ab0812 0x18b42d48183030a))) (q (q (w 0xee204cc1930c0e 0x177c21c8513069e 0x9520b4c5b10d26 0x5fc04489d10ad6) (w 0x5be0c9816f02e6 0x25420bfc5cb08ed 0x14ac441835d06b6 0x20ec447834f0772)) (q (w 0x135444141858f5a 0x7fc28985230a0e 0x10e434886e90c7e 0x5bc14e817f030a) (w 0x19543548099022e 0x100c0b486e30c46 0xe3420681c70996 0xfcc04182d5025e)))) (q (q (q (w 0x106c00680b9052e 0x4043ae83d70b62 0x127c24d848f10c2 0x7bc2ee84850932) (w 0x1eb441d883d111e 0x1ddc258831704d6 0x1c4c11c82270656 0xcdc192822504fa)) (q (w 0xc5419e8891043e 0x15c0a980c908b2 0xe43f5881d02aa 0x2aa047c897011e) (w 0x13fc1c1890103ee 0x182436084550bce 0x19cc37686a10de6 0x1b5c367846f0daa))) (q (q (w 0xfec2c083d70da6 0x175426384cd080e 0xe442c685910aa6 0x55c019803503f2) (w 0x223c0f7889d1376 0x1eb441d883d1122 0x225c20d84b10032 0x64c44585630a3a)) (q (w 0x229c1d540998eee 0xdf40a6840b00ce 0x147404c885108ce 0x225c4e582790e26) (w 0x12c4445881d1122 0x165c3ae826b0eee 0x49408185bb0b32 0xcec41e8941023e))))) (q (q (q (q (w 0x23c165881d066e 0x26418688968133 0x23c165881d066e 0x55c01684428133) (w 0x2182055c59b01e2 0x20f44a080ab0132 0x8e416b4099811e 0xcf419b8325044a)) (q (w 0x224410f82c91122 0x207404c808f0b2e 0x2661be844c811f 0x2074047804b10dd) (w 0x241c0f78891107a 0x23e33986328097 0x54c0aa80e11131 0x1fac16d8804822f))) (q (q (w 0x2d413189ca825f 0x14bc03f841506ca 0x5a62e3833d0676 0x1d8c3f28119130d) (w 0xc2c2e189d30b66 0x1f6c23387ed0fd2 0x1fa4216841b02d2 0x1bfc3ea826b067a)) (q (w 0x7c0fd81f304ea 0xe4025812f0fa6 0x2d4202892e82df 0x1fc20a84cd0996) (w 0x1d8c461811682ff 0x140c36386d5059a 0x158c0bf87db06fa 0x170c2d980ab0fca)))) (q (q (q (w 0x9d437f816f0fba 0x7ec13587e90fb2 0x4bc3e9801f03e6 0x4bc1d980390096) (w 0x271a08bc0390096 0x22f4226816f890a 0x1b54064868f0d42 0x1b0436381530dda)) (q (w 0xdf44c385030206 0x170c2d987ff0ac6 0x16c40b487f508ce 0x7ec401842d0836) (w 0x1c043f7826b03e6 0xe4097801f04ea 0x5a608b82db0096 0x12644e084e70bad))) (q (q (w 0x165c2d9853f100e 0x5a43fb817f0b86 0x171c40187f303de 0x7c13a870104d6) (w 0xb6c0258039025e 0x45c16d8253022e 0x12e01c804b025e 0x45e3f582e10e71)) (q (w 0x1c8416f89070fa5 0x4be01c804b022e 0xcf419489cb0e75 0x7c13587370676) (w 0x45c39282db0e46 0x4bc02582e10072 0x1e0416d86c4803f 0x19da00fc039003e)))))) (q (q (q (q (q (w 0xe61af83c312b2 0x12e3bc8119100d 0x4be2eb859f09e9 0x1bac2d1854d0bb1) (w 0x5a618383370562 0x5fe3ba81190ffd 0x61642983551109 0xe7a048c0310121)) (q (w 0xd2c1cd41f38696 0x7e61a5839883ef 0xdc20fdc34906e9 0xd241b941ff8692) (w 0x7a60d181e8844f 0x15c20f6c1a303d9 0x15342af42538a9e 0xa762a6856084ab))) (q (q (w 0x70a0e2c1a10389 0x68436841c38342 0x7660cd81d88593 0x76a0eec19b03b9) (w 0xd041af41db8336 0xb5e1a183888597 0x6ca18ac54909a5 0xb7445141b38332)) (q (w 0xd962d8897886bf 0x1302071c5b301c5 0xc3c4e143718a2e 0xdce16e88ae861f) (w 0x27aa14ac5bb0529 0x146c4c342238446 0xe260cc88b086eb 0xa1c8c5f30005)))) (q (q (q (w 0x17e401240038bda 0x1163008044804b 0x2f21ccc60b0179 0x183c05e439b8c1a) (w 0x2f630880bc873f 0xb92118c6530461 0x1a1c1e142e58cda 0xf0e34683c28767)) (q (w 0x165218ac6b30629 0x1b7c2ca44098db6 0x11de36e859488df 0xe62260c6ed0c51) (w 0x1ba401243998dda 0xe6e374839a804b 0xe7a204c6e90811 0x1ac430e439f8dc6))) (q (q (w 0x153e358863089a7 0x189a022c6b10089 0x19cc05e455f8ce6 0xece37283b2817b) (w 0x18e2001c6e70005 0x1b8433d45618dc2 0x15c636686788ad7 0x5a1c8c6af0721)) (q (w 0xd3400b43cd879a 0xd261a48016869b 0x5a19fc33f002d 0xf1c00b434b8696) (w 0xf4e1e98016878f 0x5a2cac7bd002d 0x208c00b45a99066 0x17b641380168bbf))))) (q (q (q (q (w 0x5a2f9c80b002d 0x20ac00b45f99082 0x181e3f980168c03 0x5a304c837002d) (w 0x20bc00b460b8e52 0x183e3ec80168c1b 0xf5a00bc707002d 0x1e341eb4015802a)) (q (w 0x2e00583d68c23 0x1842008c01107ad 0x1e2c19f43d78f56 0xc560cf8314867f) (w 0x16a22cac77d0b29 0x1e442ef45a98f42 0x17b63ca85ec8bbf 0x17e22f9c7890be5))) (q (q (w 0x1e6430045f98f66 0x181e3c286068c03 0x182a304c7a50c11 0x1e74306460b8e3a) (w 0x183e3c0860e8c1b 0xb3a00bc6fb002d 0x145c35d4295852a 0x18660d689aa8c23)) (q (w 0x1982272c1ad09c9 0x6ac30ec289050e 0x712313c2a1054a 0x18a6159823b0056) (w 0x2c00880151231 0x47c1a4462d9122 0x47c48c462f8252 0x19ac16046318252)))) (q (q (q (w 0x95412185da8c67 0x111c1f485a10c73 0x190624c88b90882 0x194e3ed837d0fc9) (w 0x175a32ac5630fc9 0x21447946398c72 0xe62336c5ad06ba 0x22ea1ccc28902b2)) (q (w 0x1a2a339c28511c2 0xcf419b827904fa 0x19e6194833a8cef 0x19ee33b89cb04f2) (w 0x1a1e12c82630159 0xa44345c033055d 0xc3c12c82250446 0x88e0b4833d066e))) (q (q (w 0x1a3620f841d12a1 0x10ca348c0d10865 0x952349c14b1316 0xabc34dc3ed047e) (w 0x165c2ce85d90bb6 0x239c49b82a48d3f 0x8e448846a9922e 0x1982357c5dd0bb6)) (q (w 0x88a0e6c1cd03a6 0x8fc0e24223860e 0x168c15782b10066 0x892358c5dd0bb6) (w 0x17c213ec27d04f2 0x74427f4105820a 0x25aa359c4d10ac6 0x6640fe46bb83a2))))))))) (q (q (q (q (q (q (q (q (w 0x9f438946c18336 0xb02362c7af1122 0x148c44146c7851a 0x10d42c982c08d9b) (w 0x185c30a88e71156 0x812368c109028a 0xfac04946d380ae 0x1b560e8850087d7)) (q (w 0xd821c7c38f0775 0x542f943618942 0xb0a36dc00b0022 0x13442e941cf839e) (w 0xcce19583328ba7 0x1912082c10d0209 0xc6415f4645826a 0xa3c158428b8516))) (q (q (w 0x1b7e2c885008dbb 0x1b860cd81990401 0x25aa020c0410a01 0x1b72126c24d0492) (w 0xfc02046dd860e 0x10626884de807f 0x176a371c30712ed 0xc1c15a86e58b46)) (q (w 0x1b9e2a985d6856b 0x16a2374c0690755 0x1bae00580150022 0x26e2376c42311dd) (w 0x1b6a37dc3070f66 0x541a546db9036 0x2c00886008dff 0x117a383c86d002a)))) (q (q (q (w 0x80a322c5bd0c8a 0xd641d447298922 0x138c4c082008f13 0x8023c6c4d103a2) (w 0x173c31647ab83a2 0x110c1f382268f7b 0x72c10147d98882 0x1fce33586ca8397)) (q (w 0x202e0a488ad0589 0x522411c8fb0c79 0x25ea321c2030c86 0x17dc13489bf04ca) (w 0x6940d082ae84d3 0xe2c1c986fe904f 0xefc01683b88dff 0xefe34582b08773))) (q (q (w 0xb1210bc2f1042d 0x4d422e468b8fe6 0xcbc34441358726 0xe4e084876e865f) (w 0xb0a344c3e9044d 0xe94410482b83ae 0x24a417c3430682 0x9e05980b5004e)) (q (w 0x12ec419c40d0995 0x131c24787d0906f 0xeec208800b096a 0x171c297883703e6) (w 0x165403c8157006a 0x1f3408e8123024e 0x62413180a4907b 0x2961e784b50316))))) (q (q (q (q (w 0x1f420c4c8370029 0x30405281891376 0x554038807f0b2a 0x1f3441e845902a6) (w 0x24240458172814b 0x64c047855f012e 0x188c0ac839e8117 0xd6c1e189090626)) (q (w 0x1a6423784390b96 0x268c33681d70116 0xa1418f80d70836 0x4643e0856307e6) (w 0x126424784bf0f6e 0x233c2db87c3090a 0x26ec12a85c3120a 0x1dec3a180c30326))) (q (q (w 0xa643b087cb0f76 0x1f24268851305e2 0x14d43e385af0a5e 0x22e12384ab0b8e) (w 0xa04045830d0fa1 0xcdc19d82350dfa 0x9e44e587d08313 0xcdc3be87cd0312)) (q (w 0x2c08041898676 0x2fc0618499091e 0xa040ab815502ee 0x10542068411076e) (w 0x8d40c484cb098e 0x1f3419b85c70676 0x241c3db40c38532 0x29406187b882ef)))) (q (q (q (w 0x1f4411187b88187 0x1df43e685c70a6a 0x1f42061c0c30f6a 0x13c0534189860e) (w 0x29e2028263009f 0x24a027c405009d 0x8dc01783ef02ea 0x29c017c0af016a)) (q (w 0x132c266815702aa 0x7ca053c41500fe 0xa0419e40af8802 0xcc20bac21b05ce) (w 0x5d60538175120e 0x5540c5c13b0201 0xedc206801502ae 0x22c24c848f0996))) (q (q (w 0x95448287b5119e 0x1f444dd82231286 0x86412c8329067a 0x14d405386fd02ea) (w 0x29406187b90b8e 0x22e3e7877d0f9a 0xcf412c830f0501 0x3bc0ab40a5860e)) (q (w 0x12c422b40a780f2 0x5d624c84468187 0x8d6080800d0105 0x8de22c815302aa) (w 0xba173c9070f9d 0x44036809d081e 0x3bc19b8595014a 0x1f340b4830701be)))))) (q (q (q (q (q (w 0x27624d848f0efa 0x1a3c15d893511b5 0x1f2445e837d0266 0x24142d985130f86) (w 0x35c3e785c30b8e 0x1d0c04e87b50b62 0x22c3df8485093e 0x237204ec2e70f6e)) (q (w 0x1bd419d80a5862e 0x1a842fa827d047a 0x259420b82fd0ac6 0xfec2ed846706fa) (w 0x1f0c1f287c90956 0x133426385970a26 0x171c48288cf0b66 0x1efc3be87cd0b86))) (q (q (w 0x22e045809d0f9e 0xf9404ec4e70c71 0x171c46789c10b2e 0x126426687cf0b86) (w 0x1f443dc808b0f82 0xaee48287c28117 0x118425b804d03ed 0x22c3e2404d88be)) (q (w 0xcdc19685d88117 0xd32173c96d061a 0xec4230432d80e2 0x117c20081f6873f) (w 0x7de2da842b08c2 0xec6036812302a9 0xdee2b2837b09f9 0xfbe01b84eb0389)))) (q (q (q (w 0x1260a9804902ad 0x10162f486750595 0x138a237c30d0e85 0x239c44f8437053e) (w 0x16b44b7429f8b5a 0x15961aa869089cf 0x19b622988df09f9 0xfba33ac8df0a01)) (q (w 0xd54492423b8476 0x16b4268851707df 0x1bf61b3843e8d23 0x26f23e5c065118d) (w 0xb2241ec8a5126a 0x13a43e84841864a 0xabc19e8233038a 0x1f3c2e1859d077e))) (q (q (w 0x21044bb41898312 0x226633e83aa9083 0x60a44ec4990bb9 0xb740bb418382d6) (w 0x1c7c0c487b50f9e 0x273c21b408b8116 0xea409f845082ef 0x1a3c34a88a50d02)) (q (w 0x1ee20c4c41b086e 0x11b42b2408b8116 0x228e20d83748acb 0x229e268851509c1) (w 0x12dc457c40d0985 0x11c423a84349163 0x66c0ce82be88e3 0x22e6088845088eb))))) (q (q (q (q (w 0x11022d5c4d50b55 0x2522461c43f006a 0x33c0a248c780ee 0x233e20384c89197) (w 0xd141a184691171 0x1204263882c91b7 0x247415248ef88f6 0x11ec24084c691f7)) (q (w 0x17f421d835e88f7 0x1206051818e8877 0xcfa480c1b9056d 0x63a19fc0150016) (w 0x20ca488c4cb07fe 0x8fc0e14833896e 0x24de18685dc925f 0x1b561a383430da9))) (q (q (w 0x11124a0c30d0bb5 0x110a276c89d09da 0x1264276494986ce 0x120625d848089db) (w 0x1a924a8c3170581 0x269c35f46338c66 0x25be2cb85c292b3 0xcdc175816505ce)) (q (w 0x23bc18688390f16 0x132a173c83b1012 0x17f435f4977881e 0x25ee2cd844292f3) (w 0xba4175c2eb066d 0x23bc40482e702c6 0xcf412c893085cf 0xbac41c878b066e)))) (q (q (q (w 0xa92175c8090bb2 0xb02498c6d90cae 0x2606142810905ba 0x54a175c96f05d5) (w 0x1a724c3c0c50182 0x236c23485b10d52 0xd044168703104a 0x20b246dc0cf05ba)) (q (w 0x236c41485b511ea 0xc1c3a581610fae 0x261c3938809061a 0x31417582f105d2) (w 0x1fc417380c1018e 0x110a063c83b11de 0x1b520b0c44107ce 0x31c41f42e78a3e))) (q (q (w 0xba618f8980818f 0x14e22d805308bd 0x165c11383e90bad 0xbae24c85c31382) (w 0x52236ac5c90811 0x144c2e3474b80ca 0x236e46a85dc8faf 0x1312477c2850811)) (q (w 0xd9c22344c58822 0x20e4008833e91eb 0x20e62478482867f 0x13ca4a4c4271291) (w 0x23ec21b498189aa 0x12cc25b833e91f7 0x262e2d085d6930f 0x26661f083e5087e))))))) (q (q (q (q (q (q (w 0x269e266849b107d 0x20ea4d5c59b0b85 0x14542e949af8b86 0x26e62e3883a8ba7) (w 0xcfc08c84bb0ed1 0x1334255847908aa 0x17d448288290996 0xd0c2b184fd0d92)) (q (w 0x20ec3f88347068a 0x11e64dc8513134e 0x11e44d3c0b11069 0xaac2c044799076) (w 0x149c13a856305ce 0x103420788210e0a 0x175c2418553067e 0x31e20380c70fe2))) (q (q (w 0x9d417380670e51 0x103c41087050a4e 0x31c247833f081a 0x166c2d9883503a2) (w 0x1fc441f89af0b2e 0x31e00f84791076 0x20c4289857309bd 0x179c2d985ab0b7e)) (q (w 0xa0c2c3858d106a 0x1bd416282c103a2 0x1a742fa866b113e 0x46418f84550d4a) (w 0x11f423f84b50ed2 0x261c1fd8829067e 0xd0c00f80c70956 0x1fc41a38341068a)))) (q (q (q (w 0x20fa063c4791076 0x171c055853705d6 0x119c23588250e4e 0x13f43648683105e) (w 0xd1c1a183a10a36 0x20d42b185b51052 0x235c41042ab8b66 0x1eec23c84070556)) (q (w 0x31e41d89af018e 0x101c41d82ab0b85 0x11e406384111042 0x24d417389a68557) (w 0x149c03383a70cfa 0xd041a182ab0f76 0x2084203883b0fe2 0x31c20987050822))) (q (q (w 0x8cc4c440c788f2 0x31e063882c8557 0x13ba173c42908bd 0xbae2d284f3125e) (w 0x25220f1c1e30419 0x1c40aa433f81c2 0x241c06344798252 0x1214373447d9076)) (q (w 0xa6c204447f89be 0x16ae24c843e8907 0x552373c0f30565 0x57c17747058102) (w 0x21c4233886282bf 0x22dc16142ef90a6 0x2c00a85ec8e4f 0x94a2f6c85f0022))))) (q (q (q (q (w 0xa44157425384ba 0x9dc47c42918372 0x1fc62dd82d08f77 0x7ee01a843d03f5) (w 0xdc41be81f10751 0x1bb62dc86ec887b 0x20be18c831d1205 0x13f4280824f03b1)) (q (w 0xdee28d837a849f 0x182a418c5870581 0x1cdc0058011002a 0x103420880108c17) (w 0x44445b82c08e6f 0x232a41ac8a51156 0xa410448cb8322 0x187415248f98066))) (q (q (w 0x19a42fa814c8c3b 0x18420a6c8bb0232 0x121422b46118836 0x25261838786925f) (w 0x67c0cd837d0a01 0x269e0968460930f 0x67c0cc835509c5 0x1560f28054935f)) (q (w 0x26e6333823d09fd 0x26f60cf819b0d71 0x25244ce49c18a26 0x15c0aa47a78f4e) (w 0x9542ec49498206 0x1e9c3d6499d8936 0x270e08882c28f4f 0x1e6a4e2c5370b8d)))) (q (q (q (w 0x24143cb479b8f4e 0x1e9e0df89888f2f 0x7fa4e4c3070679 0x1e6c3d849cd87d2) (w 0x275e17c82908f37 0x1e8a4ecc1970295 0x270a4edc5b3137a 0x1dfc0ce819b05ba)) (q (w 0xbc415449c38f36 0x24b6178892c93c3 0xfc61f8824504a9 0x14a43c789af0f3d) (w 0x1ad44de87a30a5e 0x172420486d90d86 0x1dfc2d8819f033a 0x1cfa4dec5130f36))) (q (q (w 0x121406b85db061a 0x1af434b84e7086e 0x1dfc2d889af06aa 0x178c4b249af8f36) (w 0x19ac20485f508ea 0xb6c36586c30d92 0x1e8c3bd837d130e 0x26bc3cf85290a6e)) (q (w 0x26f4289819f033a 0x1eb43cd877f0b62 0x258a4d7c7b10836 0x1b04151831704d6) (w 0x19ac32385fd08ea 0x1dfc16d8199033a 0x1b2c4e049bd8f36 0x14bc3bd87a3137a)))))) (q (q (q (q (q (w 0x144c4d7878f0a76 0x1eb43cd877f0b62 0x1e1a297c7ad0b8e 0x1dec4ed86cb137a) (w 0x170c2e388d70a26 0x26f624f85da935f 0x1e3c48389af0f05 0x1e6c3bf85b108ce)) (q (w 0x14bc3c349af8f5a 0x241c3c1452f935e 0x1cfa297c7ad0a5e 0x1684222473f8946) (w 0x27062fe86ca935f 0x33c178873f0bb9 0x138415382a30aa6 0x176406489e08e7f))) (q (q (w 0x13841a785530886 0x1b0c2fe889f09c6 0x166c4ed85af0d96 0x14dc2e1879f0b2e) (w 0x6640ce82db0ef6 0x144c3cd877f033e 0xd3c4bd85c293b7 0x227c15384e30192)) (q (w 0xdc436586c30bfa 0x1e3c3cf87a30b5e 0x66c29d85370a62 0x1dfc0cf8199033a) (w 0x1e0c4ed85130f36 0x14bc3c985c7120e 0x3240a8497b8f62 0xa9c0a8c10300ae)))) (q (q (q (w 0x191c2fe82c30dc2 0x6640ce819b0cd6 0x276c289879b0efe 0x1ec42e389070f06) (w 0x14bc3c9897b0ef6 0x9ac19d87868337 0x17ac23a86c1062e 0xa9c32b865d1156)) (q (w 0xd3c4d584430192 0x6740cd86bf09c6 0x1e4c4ed819f0332 0x1e0c4bd877b0a5e) (w 0x171c28987b1120e 0x66e3cd877f0b5e 0x199448b889f0e7d 0x16bc0cd871b1386))) (q (q (w 0x1dfc0cf8199033a 0x14bc3c989db0f36 0x144c3d889070f06 0x9ac19d41998b8e) (w 0x191c23a86c1062e 0x1e1c4c386cb0cd6 0x14a429a87a30f1e 0x25ec3bd81990f3e)) (q (w 0x144c483878313b6 0x14bc3c987b10b8e 0x131c1fd84cc8333 0x6660cc87ac8337) (w 0x1e5a02ac5bb00a9 0x1dc0ab41998332 0x6660cc87ac833b 0xcf20cfc49b11b5))))) (q (q (q (q (w 0xc521fdc26b05e2 0x61c0274315868e 0x61e1f381fa809f 0x26620fdc5bb065d) (w 0x32c1cc432f87c6 0xe6628e86b2868f 0x7da23ac5af09c9 0x119c30841f7801a)) (q (w 0x14be2d886a889cb 0x1862308c4671145 0x14643c646198b5e 0x62623581888d53) (w 0x142e28585990a1d 0x1392287c5190d75 0x1cc48c44e58b5a 0x16bc27140738f9e))) (q (q (w 0x243a359c4d1035a 0x128c07c83110bde 0x1c2437c872a81f3 0x120e24184368d77) (w 0x1774360c3f102f5 0x2ec01f86608dc3 0xa9c151824b05c6 0x17f44ae82c303fa)) (q (w 0x744142866b0c8e 0x8ac151424b8332 0x191c2fe824b03fa 0x7f2125c1d1050a) (w 0x146412682511046 0xe42126c50f03a2 0xb0c010803f0176 0x227c45582a709c6)))) (q (q (q (w 0x16bc31f863d122e 0x134415c80c7050a 0x6640e88519035a 0x92c00d82a68043) (w 0xae406382850bfa 0x1afc2bb84e08497 0x8040fe824b8496 0x14642d789390042)) (q (w 0xa1412684d103a2 0x6642878547035a 0x151c2d7824a8043 0x146410081fd0a1e) (w 0x1b62125c4d103a2 0x4e4218424d862a 0x106c23383550273 0x10160cc840484a3))) (q (q (w 0xbc421a891d0541 0x15de2eb85d9090a 0x243a330c49f0e91 0x138a24ac5cf092a) (w 0x24d4340815b087a 0x106c273868f0d2a 0x10f62d684d108ce 0x1b9a37cc3e90bb9)) (q (w 0x166c2ce88b50476 0x1c9a11dc0f30b86 0x1142373c8ab114a 0xdf42358421020e) (w 0xa9c4bc84e28e13 0x22cc44d471b8b5e 0x4440994145828a 0xdc27582268e4f)))))))) (q (q (q (q (q (q (q (w 0x13ae1be84fc806f 0x4440a3473f89a2 0x1bae44086ea8ef7 0x1dfe186849f0dc1) (w 0x1e0e00680050201 0x137a3c3c37d08a1 0x163c2c283530aaa 0x44c14682c28f1b)) (q (w 0x17a430980da8f1f 0x227c30c40db8332 0xf742ab89028c27 0xf760cc84e309c2) (w 0x1e4e18f81190589 0x1e5e00f87050115 0x2a3cdc2871141 0x175a3cfc413081e))) (q (q (w 0x25a3d1c6390ab6 0x6644e840978332 0x1ec60cc89088f5b 0x732313c1990c4d) (w 0x6642f441cd8332 0xe0cc80028bd3 0xc4a346c1990d19 0x6642f843138332)) (q (w 0xe460cc83908be3 0x1942411c1991271 0x66432646518332 0x22860cc89028c9b) (w 0x20ba082c1990209 0x66430e482f8332 0x14c429b887e8333 0x37407489188c3b)))) (q (q (q (w 0xe4431d81da81bb 0x76e1c8882281d3 0xfc1c8863b03b1 0x6b43e140bb8176) (w 0x1f410441d990ce 0x180e2f486029147 0x1cfc1aa829f0d85 0x13441f7429f89a2)) (q (w 0x2c008860c87df 0xf0a306c879002a 0x4c422f48b38626 0x1be222fc42b0b7a) (w 0x6b415343e787ce 0x83c015820a8df3 0x22d608b808a8417 0x5ea46dc46d10c1))) (q (q (w 0x782121c2450486 0x11a444d41e18346 0x24261a888b29207 0x7fc016803502ad) (w 0x111c01483ba805b 0x44416041ff86d2 0x1762487c28505ba 0xb5a48ec54d0aa2)) (q (w 0x55a16bc9530ad6 0x80a2b5c155017e 0x121409946638cc6 0x25ee0e8895c9273) (w 0x51a405c1d11015 0x187c0a3498781a6 0x26ae29a85c69333 0xa94275c59109d5))))) (q (q (q (q (w 0x1a6434785fd126a 0x106c23380d7086a 0x26ac42f884f0b62 0x121448e82f10932) (w 0x270e2a8854d0bae 0xf541e883cb0c19 0x274400f89c293a3 0x276e3ad85630a3a)) (q (w 0x1fa44ed89050e0d 0x225448e830d060e 0x1f341ea83d10796 0x824edc8811122) (w 0x25ec1518319045e 0x24d44558917050a 0x18fc44f84e10c7a 0x8628c84d1035a))) (q (q (w 0x24724acc95909c1 0x88611088950df6 0x7f237dc4d31195 0x74416d89e18042) (w 0x16bc0d6895b1006 0x146413582210fd2 0x27424adc7cd13b6 0x276e2d8885f0932)) (q (w 0x14ec0aa86a3109d 0x217c06b85c7040e 0x15442a685d7090a 0xc343ad82210fd2) (w 0x2244482886d123a 0x1832351c95b112a 0xf2c4ed86a30932 0x15342eb83d507a2)))) (q (q (q (w 0x225411087e90aa2 0x1cfc4e082a48d47 0x1bac16e828513b6 0x16d429b880310da) (w 0x170c2e3884f0b6e 0x182c06787d711ae 0xc343f4875b0d46 0x24742eb822105e2)) (q (w 0x15342a888951122 0x158c1e583d507a2 0x7c306460b92b6 0x1f341e883cb07aa) (w 0xa8a1e8c5310797 0x6b414282050cb2 0x178416243d58b5e 0xb641bb89908c1b))) (q (q (w 0x2242351c5bb0a22 0x182e30588890162 0x22a375c113089d 0x1440f4495b803e) (w 0x121c244895280a3 0x251206dc5f101b6 0x108c2d541e98a62 0x126421188c29323)) (q (w 0x8b411784e09383 0x182e305881a845f 0x7440d685af13c1 0x180c03549db8a32) (w 0x180e36f82be80d7 0x25aa36fc59d055d 0x18ea4afc95f0922 0x213a4f0c24f0722)))))) (q (q (q (q (q (w 0x25ec45e87cd11ae 0x195c32f88ab0d2e 0x217c18b80d7054a 0x16bc43c84990676) (w 0x22243ad84850c16 0x175c18682f10162 0x16d443685510a9a 0x170c2db8803050a)) (q (w 0x182e48e83070fd2 0x144c2b189c313a1 0x182c44047cd8b8e 0x170c2da886d0f9a) (w 0x1d6c3f480b11112 0x225448e830d060e 0x1d6e1be85d28c17 0x18460e881110c21))) (q (q (w 0xf4630583d10b8d 0x158c20d8467053d 0x241424c886d10be 0x225411085d70fd2) (w 0x182c289854d0aa2 0x14dc44083d11112 0x21e42e3853b109e 0x812110c60b0796)) (q (w 0x1554450429f834e 0x24d41cc43cb8aae 0x886110881a87a3 0x15360d685af0545) (w 0x70a082c1050c99 0xbc415245518066 0x71c02b820e8aab 0x34c1aa852e8c17)))) (q (q (q (w 0x1fa625783c28f9b 0x2242171c2e30f35 0x43c18942218442 0xcac19d479b820e) (w 0xa840d486269007 0x213e24f89369037 0x51a42fc0f71335 0x1142436c059021e)) (q (w 0x1e6e3cd8313070e 0x77243cc3070d61 0x77610082050492 0xe2124c5970a19) (w 0x51c1fb801d0746 0x240c23883a388a2 0x106c21a843707b6 0x143624f84c688e3))) (q (q (w 0x165c357894705b1 0x220611085db0672 0x22261ab83791165 0xc9419481a30449) (w 0xb4e11082d305aa 0x22462a585490db1 0x54a44ac26d0c99 0x3240a9491d8206)) (q (w 0x1b963728880926f 0x6b414281a90711 0xbdc11581fc9103 0xde4165422b857a) (w 0x1aac35683b30ae2 0x1fba165c3db0916 0x193217bc747061a 0x2252139c27304de))))) (q (q (q (q (w 0x127c3a6427184e2 0x19844094379908e 0x10dc1ed84048767 0x175427a4405886a) (w 0x1de424f873c8ae3 0xd441bf88888c9b 0x6a417a82a08cc3 0x114408985e88d5b)) (q (w 0xf6c24582cb0d56 0x25ec2f285028597 0x178c126448b83a2 0x93616182c103a2) (w 0x13ba355c1d10a05 0x178c36c48958b3e 0x178c08986c68bc7 0x156c0e1428d851a))) (q (q (w 0x89611082248387 0xa522f1c22111a1 0x8844b642958442 0xc0611083008d8f) (w 0xbea468c22112a9 0x88432542fb8442 0xb2611082c88c97 0x274a2fbc2210bed)) (q (w 0x8844e549558442 0xbfe11082fe92db 0x2a4dfc221137d 0x884111400b8442) (w 0x19de11086768447 0x9f2357c2210d5d 0x884008427d8442 0x5611080148023)))) (q (q (q (w 0x1bfa134c22104d1 0x88433d46ff8442 0x210611088408cf7 0x1cda3ddc2210f75) (w 0x8843cf47378442 0x78611081e08f3f 0x1ac0fa828b04e1 0x183a035c47d0be2)) (q (w 0x209c11141f58016 0x1b6a138c3070443 0xa2e247849b106e 0x181a307c0a70bf1) (w 0x1cdc303c00b002a 0x272e00a85f89387 0x104420687370016 0x54008860893a3))) (q (q (w 0x121426346098016 0x2f60ac80bc93a7 0x5661fb83f50749 0x7d600a801103e9) (w 0xfd60d281a10565 0x16521fbc2fd0f75 0x26722cac00b002a 0x1eec35789d70ba2)) (q (w 0xc1c4e48277061e 0xcdc19287ba933b 0x1eec33c49d7867a 0x19e64eb82fd12da) (w 0x26024f5c03f049d 0x444e549818a5a 0x34c3f049cb8016 0x134427149ed8e62))))))) (q (q (q (q (q (q (w 0x77e0ef820c93df 0x25c438b80d70e41 0x1f8c069873293e3 0x27d612d873e93e7) (w 0x200a4fbc10b1195 0x96c21b43f787ee 0x6040ae83c29007 0x2f201ec03d070a)) (q (w 0x442ca40bd8512 0x181a0c0c9bb02bb 0xc9411243858022 0x275c10f896c8b2b) (w 0x27e64ce88068c0f 0x27ee0d086e30f65 0x63a1fbc3f713ad 0x17bc48549fd862e))) (q (q (w 0x154c4cf45ef860e 0x9ec2f1499f890a 0x25524ffc337067a 0xc2c17e8a018f76) (w 0x1652502c9ff1407 0x209c4ce45958652 0x24261ab8908940f 0x282625a84bb03e9)) (q (w 0x205c44687a507ed 0x192c13b82fa9417 0x237c1b842fb93ae 0x34439c464b8f0e) (w 0x22447948df8eba 0x10da479c48906b6 0x18b2506c8e71212 0xea2507c40f0826)))) (q (q (q (w 0x19d445c4a1180ae 0x284e25d862c8ceb 0x11c250ac3e50991 0x19a447384d30bea) (w 0x156c1124a178cca 0x22fc4c482249433 0x84412b82ff0522 0x6e40408539041a)) (q (w 0x89403981de8423 0x262414980350692 0xadc45f82af09e6 0x6e43d781ef0522) (w 0x1bc2fc41df8a72 0x23542eb425780ee 0x25241d442918c72 0x106c1aa837d0f0e))) (q (q (w 0xbfe2ba83a48527 0x16b432489230c49 0x56400d80da874b 0x1a5c4b283a909ce) (w 0x1ad435e88a50d06 0x139427181130236 0x106c268837d07de 0x203200dc3550b5a)) (q (w 0x171c29b869f060e 0x22e439d40db8b86 0x5662e986c90bea 0x10dc34789350ba5) (w 0x16b420d835506fa 0x19260e3820c89cf 0x5da45cc66b12a1 0x266435241778b5a))))) (q (q (q (q (w 0x13c401a89cc91ab 0x1674159803589e6 0x75c07a44f18b32 0x3244cf40f5870e) (w 0x13442ec890b034e 0x21d42cb86df11ee 0x16b40f485c1060e 0x13fa4a4c8731026)) (q (w 0x19224a8c56703aa 0x273c2184649834e 0x16b412d84309333 0x1f8c4ba85d3090a) (w 0x171c2cb85370522 0x194c3f2841b0b86 0x10c2329c8d703d2 0x10da23fc5ad08fe))) (q (q (w 0x22ac418401d803a 0xe1c4f248318c2a 0x8f437a88dc933f 0x15b422686a10bea) (w 0x20724e6c383095e 0x21ec44b89cf933a 0x27e43f74a1b8f5e 0x286c48387850ff6)) (q (w 0x174c068880293f3 0x258440b874906fa 0x200e2d6841b101a 0x14dc0dc84f10b81) (w 0x258645289dc89e3 0x18962d683550c49 0xd648088bf0069 0x1a5445286810525)))) (q (q (q (w 0xacc06484370d1e 0x106c1aa801b034e 0x16b409e82b9018e 0x167442988850037) (w 0x10b446b84f10b86 0x286c0f4888d13f2 0xa4c23388528527 0x562149ca1b11ae)) (q (w 0x22141be84670836 0x223446b84f110a6 0x27e450d81e9085a 0x6c47441598526) (w 0x167434f8307102e 0x170c27885c701b6 0x27e40f7842d11ae 0x6e50d815903d2))) (q (q (w 0x211c43989f50c49 0x21d420d842d09e2 0x119c06d429383d2 0x56450d88d70036) (w 0x205c3d2899c8037 0xc4440187248c4b 0x139c06483a5060e 0x2672188c41b06aa)) (q (w 0x189418888150f42 0x7a446b842d09e2 0xe961838a068623 0xc4646b8311101a) (w 0x17044a481b90dbd 0x158c18382930a76 0x7a418888751026 0x235c39542938836)))))) (w 0xa4c188c46908ce 0x6e0ac8a1b0036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,54710128814497624928985140),(14,841834288809837219199997517829),(15,15099961385),(16,735371445984768881072695320617),(18,126033025614159698469126149),(19,62871669684270893469147278),(22,954875284611965081),(23,8154397711225463095432),(26,574473397053909695618010652836),(27,1049450876786745509),(28,2150183033198643116711202311913476),(30,37271480902796758061489407976490776195775143788551),(31,13208337187768711176199),(32,107598678076773038438522948),(34,129659876868988179732037639),(35,123709488234655),(36,10268868743),(37,1135007172259405847),(38,609136020865038158979241525385),(39,122607224676495),(40,819750800968704151),(41,1108007568553951367),(42,8781695141208258961583),(53,3456759797460008978036807328195271469486358532),(57,9150490364358582894632),(69,11274756136),(70,138552827691103),(71,3547423),(72,108313439240333),(75,389300641935207681905832873525591345864708),(76,103366958029716727928602697),(78,76473782530143369633038533),(82,945894395922037728631644209222),(83,110513066549381),(85,135803981471877),(87,1035950524204638342),(88,2040039),(93,3991974965117418938032051443494425045818843140),(94,1072080858955935917306779172883),(97,287229897655078177119402115092),(99,1491011),(109,9335174007567559237704),(110,1116979029519540358),(113,16711999689),(116,252559716987521837668862312452),(117,1720442135180460094),(122,2109625641027444646747068654862343),(124,139102516584605),(127,76473782476075430529114247),(130,2150098843603716468584700197396484),(139,1116991673835397161),(151,9335115476717939490980),(153,287233222348656069942127542292),(154,999917328266616967),(156,19275915537287626663686616996913905672),(157,963870386419851397),(162,1906764406487444022109312037077012),(166,1906761930002459846718472539512863),(168,84114183200777),(173,3481957),(174,981897982156013608),(175,75564874335441879278280851),(176,117112082899092),(180,1139516820744847508),(183,15100272733),(184,118209782243481),(186,1139534415078654100),(187,2190757759251544668354817846444052),(191,8486322015906839584791),(192,76472860107356446553079848),(193,5801001907481576369783034735730710),(194,1135032463845400645),(195,125359158239381),(196,19275915524907319133692195713340088340),(197,4340960596770880803947945057755282),(204,3434472669205577010997255577311419462680887300),(205,15101296847),(206,92919001415813),(207,139103322087612),(217,10773348923201055662084),(222,19275591001400993670816077920654770184),(224,99517748945029),(225,76473302878739515617616004),(226,1026915284316102788),(229,732891937394506637977682247687),(230,2150190453584585897409895756611588),(231,93693817303195486557224967),(236,8412679160296561352741),(237,262463237744553761983627837444),(238,49187399129987718734583325122975825926),(239,76473708707120683442151593),(240,1040433780048076967),(241,8560329682331811217544),(244,16711999657),(245,15101198431),(246,1035923583082487942),(249,1035945575865442438),(250,981897982156111924),(251,9187514494832574906515),(252,963883583378350214),(253,1040432131183337631),(255,8117526773515532419205),(261,1044931881915957381),(264,76473007604734096521314457),(267,139104999022653),(271,106115154436246),(272,9335079428127563620520),(273,9335079428127093751970),(274,102266259734690),(275,1026932878649892996),(277,3523920652971514735558536809083703230088839191),(279,107598678058756990325727277),(280,126941195826498353548787724),(282,4300366066397728973297321344311428),(283,524947029589566525060976656528),(285,9187528004530670469273),(286,3481959),(289,1067474069576982676),(292,9261310487124506099878),(293,7261835529744121306507266079662116),(294,4605659275829326494095734590263079093867454486),(295,7261830578286269596025549368918022),(296,2353017036080536666313911580565512),(297,16040706225),(298,130307430383788),(299,1135000025098764425),(301,2941269),(308,869294244757758097),(312,1139536063003795624),(313,1783483730447704105),(318,869296994543485073),(325,9335065932722716803231),(326,68627683116605125258552477582379900947),(328,1139548159980871900),(330,1040435979809554582),(334,138554371571884),(335,89466598545432033873960968),(336,11363464596172608667668),(341,9335097462319832506541),(342,123709958086813),(346,9335043399330074755220),(349,136900472651816),(356,105015844151461),(357,255924466266701601743596894596940334306574828201623556),(358,15643230826159879274527),(359,104465886920854),(361,9076667379610442629270),(363,2150187984958800258232302042628102),(369,762606126184793325330426667033),(370,128150638163960843855085594),(371,1108007568822427798),(372,1396146124611641369),(373,70126147096801536703266948),(375,1135024768070254681),(379,1139514621787815964),(381,869295344739172509),(383,812122217484562397106763513924),(384,1139514621251829917),(386,19275915527383199544317861489042161672),(388,102762421305909871135719444),(391,139100369068205),(392,9187239740613239431253),(393,1842008532686258180),(394,224307217989731),(406,63778253305456582278062212),(407,139102516814029),(409,869298094457880735),(415,1031441426146336915),(419,124824616379946375282081811),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(431,11363577188362450542617),(432,1139527817807634633),(434,11363577185613537116185),(440,13208332683068834390054),(441,26599504225741491178561561),(442,31133086873891926586998806),(444,1139532215181967388),(445,1612345298024783945),(450,981897982156128310),(452,28317776298905680239081928889019472716925268705284),(455,7674777890300112208007),(456,1823994134176776196),(457,7895918079571503816727),(460,1612345298225913897),(461,126033542186047456325828627),(462,616564566577125571947724587039),(463,74357535057427424991166601),(465,17175866822351480671240075736124603316648595696737319752220692),(466,1139534413736353961),(472,87421443252359),(473,139103053545500),(476,1044949476249747589),(479,103366241173637),(481,15053020595190753755202),(483,923326993851793540),(485,269902968825080357342314709038),(486,932334193106534532),(488,1860043277731291177),(489,986377388634980484),(490,2109620680803662948188856632287240),(491,119860593524899),(494,3969690553971082799482829887041415022196932644),(499,139101979844796),(501,887303695062114436),(503,19275915564526236647572706930163220500),(504,15906668685),(506,12148039828),(507,9334921796641772290207),(509,12952510513),(514,3791284591385592259339281184908107224923029508),(516,15385134060406556999730),(537,12544200349672429617172),(541,1072132547803592818863674662937),(542,2109625644956638050465994297081897),(555,287230502265566441726428758036),(556,10268885125),(558,122060220711062),(559,122060220588179),(561,1139516820879220898),(567,9334921799940239065116),(568,255945842735245942702987815526939476941764786531778580),(570,107598382910851808959569961),(571,15790962430028167135282),(572,110513200767111),(573,15101288603),(574,67),(575,484618587817305862075757153863399555874884),(576,8301967182757513912470),(577,567647482688687419338054847308033073520677),(581,59489240615874778846687620244458348585),(584,2941225),(586,139102919237789),(596,16711999717),(608,3383583),(610,1013431976714674377),(617,3514649),(619,13208337187767704928294),(626,31133566489239492302766102),(627,31133566493744192247373844),(628,1139547610291863733),(629,108202919607636519171989555),(630,626466879183569571970475663508),(632,9187509989583680348329),(645,1071984270166769830),(646,139103322226845),(647,13208364209366676987945),(663,1032468592268291441402105470996),(678,93091014622876103306788905),(679,3514655),(680,810742502202318997),(682,93094261502034655320621076),(687,3547421),(688,3252519),(690,102762421323924269040902169),(693,10268860552),(696,76473007717346079250292900),(699,344407298485793898796376122307242885414932),(708,1720435537439604798),(714,869299743725289634),(724,1026900988382969956),(725,1139534415078768836),(745,196819494412358),(751,900800198816596040),(753,869299742987010207),(756,1751936540138848260),(757,3481897),(758,981901280825409620),(759,1139531664957284500),(760,1787965337157812228),(761,105562915258500),(762,3514711),(763,869298093048455313),(764,138548264091780),(765,3514653),(766,3547445),(767,15237262836703147900950),(768,963850593599782998),(769,7261870192367526602089158662348838),(770,1139547610291904693),(771,9334921796641772290198),(772,1035947774888738918),(773,1044931881914916873),(774,11437409198454539075606),(775,9298064336190786650246),(776,31133049971391630902894617),(777,8458527408431780868292013197697044),(780,7221300422609028972431230869250068),(782,1121524411662123108),(783,3547417),(787,3434472669205577010997255577311419464090288134),(788,8412530547011919970441),(790,136354073264332),(791,7268841412844082880644),(792,1116993323170717828),(793,12654745688531666354198),(796,1139548159980830924),(800,1139536065151541396),(801,17281748935912820717348933904443293704),(802,9150584977888808198276),(803,3547433),(804,1044928031409627173),(805,255046176716752421241219235862),(806,1013431422796677148),(807,130305081442477),(808,1842030525603495980),(809,5132066191872155678981702231433268),(810,126455917699124),(812,2531625),(813,3449141),(816,2150158273491421285300415744196626),(817,93997819650032720083730440),(821,3547447),(822,2231322579063310946033274303594518),(825,2352974934330993490893130210467860),(826,17282053276055929747872016554103455769),(827,869298094457766033),(828,1139516820879122594),(829,1139516820879065233),(832,3481929),(833,3514697),(835,860283745827127432),(836,1067478469435760772),(837,13245041498890371907606),(838,262468981064678267941168398340),(840,255046176716743414041964478484),(841,1866199586675050582155596822380552),(843,3514709),(845,130307430523045),(847,1139546510713127093),(849,465545827166514644037136952800634645184599),(851,936859236700323909),(852,2353014560199572512209739983388680),(853,108202919607636518030991401),(854,93089354384378223936118804),(855,9335043396581027332258),(856,9335079442970970595496),(857,107598235332395619655786537),(859,126458065182804),(860,1612345848116297766),(861,900803498021822473),(864,8744783632612264747156),(866,1116998822943662096),(867,869291495978688669),(870,136354743525417),(872,157906306158329487247986210662206088093716),(873,89465565527763906139070500),(874,15385715024758487793714),(876,15237560107816880586802),(877,119860593524928),(878,1139516820879220884),(880,9335079442970970398868),(881,1139516820879220900),(882,626464157919780223451028275350),(883,1022566885453503851782761398294),(884,812120101089506725772310945817),(885,103366625961301253300871187),(886,1040449725718405270),(892,762606126775057607192803090452),(893,1062179152141161841785389129750),(894,1031445275242807497),(895,65894390187793823386845316),(897,1139534415078768788),(898,110512261243030),(899,981902380337037398),(900,12618036865012607426579),(901,954842291477291049),(909,2109620692288900960889202582781972),(915,2353014557480190524965911041089556),(916,108504929485408270180204552),(923,1013429776953188487),(927,108202919607636520111628361),(933,693273021061321329719944331281),(941,1612345298226176073),(957,693273021577830176428195479560),(959,9335079445720085012628),(961,954862087519248519),(963,103366958002694580072947734),(964,812120101569158100485777981445),(966,13134550210373355151433),(967,11437373169657520111635),(969,11437373169657520111647),(971,1013420427345838137),(973,67963718123630520544414784668303507460),(975,1013429776952729733),(977,1139548159443828909),(979,9335097462319832539309),(981,732891939128536614101445804040),(982,2150128559605231334346751075393563),(984,3166850113202627131669033295454382120826470417),(989,869296994543542434),(990,1139548711078707404),(997,99135754527523827859267601),(998,8458014895210186520411667782082585),(1003,2039913),(1004,8412674679794329354372),(1012,123314344738327250707513410),(1016,1040435979809603750),(1017,2941239),(1029,17115595451297405072822095441796710408),(1037,419247152002633912475250924964772682301446),(1041,1819512527466643500),(1043,12617949347),(1045,93695551301644764265496583),(1047,262470492037476332793527459884),(1048,10367597124669789364246),(1049,123709488226505),(1050,1022566885453503855081363529753),(1051,123708951306399),(1052,76473782476094126723580058),(1054,1022571721747150195846537592854),(1056,7121303503347090104497),(1063,1139540463197888669),(1071,1031445275242373253),(1078,693273021577830168731614085127),(1084,9335079442971306139816),(1088,3456759796463128548495021636956875970997960708),(1092,144294679154210597108698960016868626284550),(1096,1860050424959746098),(1098,1130533264413204676),(1100,124523196739434889154707464),(1101,12617996333166656921622),(1102,1139540463198052540),(1103,3416421),(1104,262470492037476332793191841836),(1105,6494015113553259995281),(1106,3383639),(1107,13134604257418516668452),(1108,2089320948503085798949074168365064),(1109,3383607),(1110,2547993),(1111,1013431976714690761),(1112,1013430876867518665),(1113,262470492037476332790507159556),(1114,1116991674909917241),(1115,12617996333166656643094),(1116,15975740586151316439062),(1117,93694961032856553415680031),(1118,102762974726247580644745236),(1120,3383679),(1121,120960574963845),(1122,103366367693365725098336287),(1123,92919269892229),(1124,131404593086639),(1125,693273020434118519865450110998),(1126,139104798736604),(1127,123709958094929),(1128,9298203974172413624516),(1129,13208364209916567396422),(1130,103668635911126749116792840),(1131,16711753897),(1132,98960878764072),(1133,1117009261793714201),(1134,945894392933638166542572634174),(1135,1116978479696093205),(1136,93998262389909286474366996),(1137,1121496374115369014),(1138,86866250760222),(1139,3416405),(1140,128105990357032),(1141,1049422282772512792),(1142,8707894651363880632489),(1143,126035018222850514941829173),(1144,3449173),(1145,19275854672725841474703588600423022609),(1146,1031445275242733716),(1147,135802303979668),(1148,792726454291046533),(1149,19275591001400993670946697155134767124),(1150,16712007863),(1151,1134991228736798772),(1153,12617996332616766398486),(1154,2040023),(1155,2039991),(1156,2150158272886700121074969509773318),(1157,1139548159443738805),(1158,139104998891581),(1159,11437373172956055117849),(1160,8302034746098779938966),(1161,1139527817807241364),(1162,12953550911),(1163,3416373),(1164,136349240836228),(1165,84931318742799567664070676),(1166,10268868631),(1167,103065206019002957306298388),(1168,19275591001400993670928681107156402196),(1169,2924885),(1170,19275915559573569796066474858350149652),(1171,6715326459403781218327),(1172,13245257688714915921951),(1173,127554691555464),(1174,139102985756733),(1175,547204559681291156210543935508),(1176,2474741203356326116778611925467156),(1177,1013428126947205270),(1178,3383655),(1179,10268885013),(1180,547204560013328044837371559956),(1181,1139548159779184797),(1182,139104798605500),(1183,12952526909),(1184,1139548159443738781),(1185,139101174366365),(1186,16712007911),(1187,106115489980583),(1189,8560320698775009566884),(1190,3449175),(1191,1107991623487602863),(1192,13208337187768711438383),(1193,14610298737421724516418),(1194,869291496649801887),(1195,93091568025198314727579684),(1196,19275996696640531701629421660118761508),(1197,15100870713),(1198,11437260579666835972134),(1199,2231322579063421455341686649856038),(1200,15237406969485758554134),(1201,106115624206397),(1202,12617996333166656921670),(1203,11474298200596664598550),(1204,12654718666383810674710),(1205,13208364209916567396390),(1206,1139516821281816738),(1207,2056441),(1208,810733700538114069),(1209,56498437090246746967971529794016018452),(1210,8412616116498780954676),(1211,123709957988497),(1212,2924853),(1213,93695551328666912121331753),(1214,3481969),(1215,99135643847065983477424198),(1216,1040457421158686884),(1217,1117002664724062233),(1218,93090424309049696622772249),(1219,693273021504043199033845661704),(1220,9335097462319832473764),(1221,139104060408019),(1222,1785067471473744751977227037753366),(1223,106115490046111),(1224,1139534415213011140),(1225,130869356172006858332340249),(1226,19275672138467955724196192034754838548),(1227,864791195288018969),(1228,19275996696640531701791573239889805380),(1229,1031445275242299525),(1230,9335065917328211648674),(1231,2231322579062941979623300897357831),(1232,110512261243028),(1233,2231322579063310946018978504687638),(1234,7896161325634938413108),(1235,9076766473646994022553),(1236,17282053251296826546201529867038933014),(1237,16711983305),(1238,217903744076384856869003640863),(1239,1130524467044843668),(1240,1107994922022486151),(1241,89463204128345290686382105),(1242,138548129177641),(1243,3449189),(1244,11474370266987869519910),(1245,139103322087625),(1246,1139548159779242141),(1247,869299193835176081),(1248,1139534415213011077),(1249,557138911847256997492134690870),(1250,16711983273),(1251,15101296735),(1252,139101174407344),(1253,138553096519884),(1254,31435871735624144177979454),(1255,9335169517711827214498),(1256,1135030815786934473),(1257,15101313117),(1258,2810153),(1259,869298094457823394),(1260,693273020434010430175254290440),(1261,31133566349611409837785129),(1263,841868142865338989790855053332),(1264,487301631484059930168359232224634370834436),(1265,136905708314825),(1266,2231322579062941979623303044972566),(1267,106114684674215),(1268,12953444519),(1269,7261830578286269596025549368918039),(1270,1008905282778734613),(1271,107598678058758090038738980),(1272,810733705034899477),(1273,8412526029114077519893),(1275,693273021577830175329086578713),(1277,106115154485411),(1278,999886538518151231),(1279,869298093518241951),(1280,7121280976551920550047),(1281,9334921799940307173535),(1282,1139516819939541151),(1284,8302039248048468779060),(1285,1035928530951856230),(1286,38091680010452851256318753550251776113793724203014),(1287,1117016417277452433),(1288,99136972084698533400723524),(1289,9150598493086273863839),(1290,1067476821644902605),(1291,3467923787004062616970095867279814289302667284),(1292,9335119980315284979874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2306161,get4 s2306161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2306161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb20acc0650379 0x13ac16041bd8036 0x1a94350866b047a 0x119c32942938f0e) (w 0x1f843f588d70fb6 0x123c24d81f489d7 0xcdc2ad85e28c4b 0x1b7e50186538bb2)) (q (w 0x6f600d84eb0379 0x139434e88e70905 0x119c2d8841b0f0e 0x138a241c4d106aa) (w 0x227c20484370536 0xb5a14dc5b111ce 0x240c22884af0076 0x106c30b869d028e))) (q (q (w 0x240c3cd87e88077 0x7ca16bc41b0076 0x7ce1de83c107f2 0x102625783830cd9) (w 0x54c024811f0b51 0x35c4f98755118e 0x18b208fc2990192 0x22ca228c40d0822)) (q (w 0x1a5c238437f86fe 0x195c32f88a509a6 0x138e088835f08e3 0x6ec1b581e303e5) (w 0x20429c86310252 0x6ee2cc84f28253 0x78e298853b1095 0x158c1be883d1131)))) (q (q (q (w 0xb0c324836483e7 0x220c50b84710a5a 0xb74069883b0b62 0x19ac48744e5850a) (w 0x16a629b85c489d7 0xea602b89090751 0x13aa2e2c5b111f5 0xd5423844eb8bc2)) (q (w 0x16c420d835f0b8a 0x1926088828501a6 0x138a3cdc53711f9 0x1cfa271c0d30b62) (w 0xbfc0bb47e98ac6 0x2234268837d0e7e 0x1a5449a868103d2 0x61442984370d1e))) (q (q (w 0x106c3cd88d7110a 0x32402b830485ff 0x226a401c15302aa 0x54c45284ab0206) (w 0x121406486b5098e 0x106c4cc817709be 0x235c429489989a2 0x1d5a463c897117f)) (q (w 0xbee0f487a505f6 0x23ee4e288d71091 0x1b2408185f50f0d 0x6141be87e91006) (w 0x14c429b888d110a 0x235c429841b0b8e 0x225c0de85b10e76 0x243c49f835e8fd3))))) (q (q (q (q (w 0x19ac2fe82ff100e 0xbfe06985b10d32 0xb740d384711309 0x201c0dd82850222) (w 0xd5429b879b0b82 0xbfc21b834f030a 0x16c420d88d710a6 0x34c41f8897103e)) (q (w 0x22ca17fc1bd0fd2 0x177a3f4c3870706 0x1dc03783910172 0x7540eb82091046) (w 0x119c463406f838e 0x8c21b42ff85fe 0x245c47382a7080a 0x18cc44d44058b62))) (q (q (w 0x22ce25887768c67 0x231e247849b0c59 0x1ebc40e8a051165 0x20dc247862c9167) (w 0x240642889bb098e 0x2632481c8b305fd 0x14424a4c1d7070e 0x26ec42841f983f2)) (q (w 0x1dfc3ae499990f6 0xa423bfc0c901ae 0x27760cd862d0b9e 0x10dc24283551332) (w 0x1a74473877f08ae 0x16c420d881d1136 0x240c26c82ff037a 0x12d4316490390f6)))) (q (q (q (w 0x46440249f3906e 0x207450286070eee 0x1ebc17f89030206 0x2406480887a8c0f) (w 0x27ca481c0d70eb9 0x21ec42889011332 0xc3413b86ae9203 0x5b40c149f39286)) (q (w 0x158c3f488dc82db 0x69c01189811116 0x121c1a7816d0552 0x2f422b843707b6) (w 0x106c4f9875d01ae 0x181c441883b0b62 0x23c18f81bd050a 0x1a7447386a50bfa))) (q (q (w 0x17d437a86a1047a 0x19e440281191136 0x20743d78a050eee 0x115a011c2ff1166) (w 0x8c242849f1206 0x1ddc33c88050232 0x21ec40e88b3140a 0x1ebc17f81bd0b62)) (q (w 0xd8c44a85d68047 0x1ebc33c41838ab2 0x21ea1b1c81d05ff 0xc5c4b14607938e) (w 0x1c4c487835f04fe 0x1a640cb866b0bfa 0x127c4ca84350eba 0x16c420d8607090a)))))) (q (q (q (q (q (w 0xb74088887b01a6 0x225648387fe8c0f 0x165c148490383d2 0x170c423837909b2) (w 0xc521bcc8d711f6 0x24c41ab83550626 0x212a18ac5b10b8a 0x241c471496391ae)) (q (w 0x23f44a287fe91c7 0x25144b1499583c6 0x227c23f41e383c6 0x120c34e85c911ce) (w 0x13441aa841b0f0e 0xa6c2e4847e8907 0x2ea14dc8e7113e 0x1b0c1b888d30ace))) (q (q (w 0xd5426884830536 0x2ee06c837d0836 0x234a08fc79b023d 0x19fc361897f0aea) (w 0xd5426881770536 0x1b0c31d89ea82ef 0xa6c083810f0722 0xd5426884830362)) (q (w 0x34c2d8841b07de 0x28440a743ef86fa 0x120c14d81030cfe 0xdf420d84d106aa) (w 0x11fe48682a4829f 0x47c2b3c9c50ff9 0x159a05dc1ef0176 0x2ec0bb85c30b6e)))) (q (q (q (w 0x240c1be847d0836 0x241c39140bb91c6 0x13441aa829a823f 0x2ee05d81bc8537) (w 0x30a2b3c5e3066d 0x35c242876b0232 0x1e441bc8291140a 0x13642cb8847101a)) (q (w 0x16c447d85c311ae 0x121c05e8a0c8187 0x3d44e686a50d3a 0x46418f88c50266) (w 0x16a42cb86df0e32 0x1c5c4f884e70e66 0x6f42d882990836 0x1cd41be871d08fa))) (q (q (w 0x17443dd40f583d2 0x15d618689bd067a 0x1c74392873101ea 0x3d60de80bb0186) (w 0x120c1aa81031005 0x18ee1be85b10836 0x35c08c89390521 0x170c3aa87730b2e)) (q (w 0x1b7e2d8863b10e6 0x243d08101029d 0x10b436f8a050026 0x53e0de89c50532) (w 0x35c2e3817711d1 0x7bc20d814f0e92 0x2ec061837d01ea 0x25f42c040f5837a))))) (q (q (q (q (w 0x158c2ec86a10aa6 0x1c3c2e888c50816 0x28142ba87bb0ee2 0x9fc135830d06fa) (w 0x165c4de414f9286 0xc340a7879d0b86 0x171c29b8290829f 0x204c1d985c30b2e)) (q (w 0x30c07a8167029e 0x24ba061c1bd0176 0x1d5c14884b101ae 0x14dc2cb817f0eea) (w 0x171c2e18a050aea 0x30c40b88750f4a 0xae40f481bd0b62 0x14ec4ef40bb8176))) (q (q (w 0x69c10683370a6e 0xd940e3805705e2 0x239c161814706be 0xc5c335861f0bfa) (w 0x113c31986a50d3a 0x44414280d30836 0x25bc2ed40c385ba 0x10ec35240f5890a)) (q (w 0x106c22b844f090a 0xb5a0a7c0d30b62 0xd7445588a5051a 0x1e44502876a82ef) (w 0x83625885c70a76 0x285c1788915121d 0x16c410684e70c92 0x6f416e811101a6)))) (q (q (q (w 0x16a2106c2b9018e 0x205424282f1127a 0x203427387270c92 0x34c2d8820d11ae) (w 0x6f405d80c305ba 0x1dd2106c2b9018e 0x192417889ff0962 0x205c3d288d71096)) (q (w 0xb7406180c7041a 0x7a40de80bb0572 0xc8c2bc88dc8187 0x4fc10a82130756) (w 0x164415482a50366 0x19c431a8637049e 0x42c2f885e90006 0x4fe1be810f020e))) (q (q (w 0x6ce3b2879b0ee5 0x6440a1860b06e9 0x19e43fe82f70a6e 0x187c50187bb0366) (w 0x106c1be844d0d4a 0x1e820a1c2fd01a6 0x50a106c7850f36 0x17f40f782f1027e)) (q (w 0x1a8411e86810d4a 0xd5c23e85f50dea 0x16c406988e7086e 0x113434e829b041a) (w 0x29209fc41b06fa 0x17443dd83350ac6 0x1214106813f0bb6 0xa6c11e86f5086a))))))) (q (q (q (q (q (q (w 0x1a7435085f511ce 0x34c2d8841b089a 0xfbc0d940a586fa 0x83209fc1ef0ed2) (w 0x28140f7878b07de 0x238c05284b1027e 0x29605d81bd0186 0x203447e83ef11d1)) (q (w 0x7bc05287ef1012 0x2ec0de80c311ae 0x42c1aa8158814b 0x19ec3ba861d0e22) (w 0x265450582fb11fa 0x106c40b87a50ffe 0x16c406180a503d2 0x5da052c1bd0176))) (q (q (w 0x171432b891706b6 0x34c2d8841b06be 0x92a05dc4ad050a 0xa9c32b80c3926a) (w 0xa142d881ad0042 0x6ac440413f85b6 0x56613581fd0287 0x1aa0bbc969089d)) (q (w 0x84100824b0fe6 0xb6c0e881ad13b6 0xf2c1ad88988043 0x173411783831142) (w 0xa942e989510b96 0x17f449a86d902b6 0x10d434c868f0d2a 0x127c268874301ae)))) (q (q (q (w 0x26ac14887c7090a 0x1efc045871f0f8a 0xa142d8847d0836 0xe220d9c5c30b2e) (w 0x80418c82290356 0x18fc02b897b0406 0x46c20281550cca 0xa1420d81030226)) (q (w 0x83609f82db03a2 0x10dc00083db0071 0x12b44738405086a 0x26340bb86650706) (w 0x23ac10689490586 0x16c423e841b027e 0xe616d81d1050a 0x2552106c11b1291))) (q (q (w 0xcf43a0873d0616 0x17ac101826b1286 0xb0c0bb86670962 0x54c0ab810300ae) (w 0x334106802111d6 0xe406480d701b2 0x171c0d981d105b6 0xa142d880a50836)) (q (w 0x255413e82348073 0x6ce18582fd061a 0x54c22c87610ca6 0x1df4081811902aa) (w 0x4ca109c5c30b2e 0x11ba099c5b108fe 0xc5c099833701ae 0x84c41e82930cae))))) (q (q (q (q (w 0x165c31d87c70ac6 0x10b4045871f0b86 0xe8414282990836 0x122c226413386fa) (w 0xb6c45588a5126a 0x10d417880f48427 0x1aba07ac5b1054a 0x1b1c19b821584b2)) (q (w 0x1c6438b830d093e 0x35c49b871d13da 0x84c32b868f01ea 0xb6c4c689ad0206) (w 0xe41be813303a2 0xa1414c80a50836 0x4ce05887c88073 0x6cc4de85f70469))) (q (q (w 0x55422c87a502fe 0x170c0a985970b66 0xd54490417f8206 0x21ca114c5b1035a) (w 0x10d2117c8750952 0x1a5c227816f82de 0x106c32b865f114a 0x1a6445c8336846b)) (q (w 0x8d415280f505e2 0xa6420d842d02fe 0xb6c14282b90b62 0x12a439a417f8266) (w 0x8a4117817f0e66 0xb6c1d082850836 0xc344de417f8266 0x165c2d98757049f)))) (q (q (q (w 0x544102428d8b86 0x1a6433586470582 0x9ac24283170862 0xc344a186e1066e) (w 0x1d4c26c81ad06aa 0x16c420d828d045e 0x35c06482db050a 0x251429486e082a3)) (q (w 0x27c439a830d093e 0x5fc064815113da 0xe405282990266 0x6b448f843482a3) (w 0x18e406b887f090a 0x212c4dd828d1356 0xb6c2cb85b310ea 0xa142d881330b86))) (q (q (w 0x29420d803902a2 0x50c11582a28073 0x191c2fe897b0632 0x72099c2850cd6) (w 0x80432f806b0d2e 0xc640a182a703fa 0x1014332863f12f6 0x74414285b108fa)) (q (w 0x2c440b401d827e 0xdf4208880c80d7 0x1a9425a89650db6 0x5dc08c81330ece) (w 0x131c0cd84cd0956 0x17a433788130766 0x16c406b80d9019a 0x106c14282db041a)))))) (q (q (q (q (q (w 0x1ee423e806b03a2 0xb2a099c0a50072 0xa9421a843702d6 0x245c473839b0bea) (w 0x5dc3328669095a 0x106c00081130f1e 0x1b6a000c2850b62 0x67c263819b096a)) (q (w 0xa9421a82f1090a 0x26b432b868f0ece 0x400e837d0426 0x744099813f1026) (w 0x1ee416d806b041a 0x29420d82850072 0x1fd2000c5b108fa 0x4e201cc7ff01c6))) (q (q (w 0x4ce27a806b869e 0x54600080b11129 0x1fec3a382f71379 0x170c0b5c5970b6e) (w 0x1ff20bfc00101ae 0x193a0fec7f50a6a 0x15dc14882550baa 0x6b400f85351376)) (q (w 0x1edc3fd87f503fa 0x171c2e185970b6e 0x13f2100c5b10836 0x239c11e80f50b22) (w 0x1a9434e86a10bfa 0x20c0d985f681eb 0x11640aa87650f06 0x113408184b102a6)))) (q (q (q (w 0x158c0b380f50f0e 0x1e1400f85c302d6 0x106c21687b70ff6 0x8041be83a10532) (w 0x47c0a8817f120e 0x1fba07ac001014a 0x600080f5120e 0x1afc35a86470185)) (q (w 0x30e26881ad09c2 0x17042ec85350d35 0xadc15888f70b46 0x1c8439583070bde) (w 0x47e327825481eb 0x1f6c1f685c70a6a 0x54615885db0bb2 0x18943c988370ec5))) (q (q (w 0x19ac3f0801f0522 0x1f8c0e883990d96 0x1f6c2e385350f6a 0x54418387d30fca) (w 0x165c2ce85b30b6e 0x405280c90b86 0x170c274869e82a3 0x5fe3908167860e)) (q (w 0x16b421a83d10d1d 0x1f8c3da87d30fca 0x12142db85b30d3e 0x1f6a100c5970bb6) (w 0x106c10089ab09d2 0xa443f042018b86 0x1b0c4738435090a 0x16b4268865509fe))))) (q (q (q (q (w 0x1f6c0e889ab0fc6 0xc1c3da87d30fca 0x165c2d985b70402 0x29420d81510b86) (w 0x23dc2e141518002 0xdd2100c721060e 0x1f943e981d1123a 0x106c47b822b8f6a)) (q (w 0xa362e185b70b66 0x16dc14683070455 0x106c10085c30b66 0xcdc18785e28403) (w 0x1214357422b9392 0x1ed421e87e4851b 0xe8434f87e312ea 0x194c08c87628537))) (q (q (w 0x1f943e981d106ea 0xa6c27487b50f02 0x165c20d85db090a 0xa6e2e185b70b66) (w 0x11640aa81b30ec5 0x7441ba81030232 0x1ed43c087e50fa6 0x16cc2db829b060e)) (q (w 0xe84100817f0b86 0x29420d842d02a2 0xa2c14840018002 0x7441ce87671026) (w 0x205c2cb85b70fde 0x38c4d585c30b8e 0xea20a8c0a50f72 0x11340aa84af095a)))) (q (q (q (w 0x46c08986830bea 0x1aac4f286c90206 0x1fbc1be856303a2 0x170c2d985b7102e) (w 0x1c943dc8151101a 0x11f4052841b0002 0x7c426d87c68003 0x239c0a38365086e)) (q (w 0x17d423b861f0bfa 0x5dc2e486a50d3a 0x444142814f1136 0x54606985b10836) (w 0x24920bfc2e10115 0x10da0d9c2290b22 0x245c34b803b06b6 0xd9201dc3650cbe))) (q (q (w 0x199450b8917035a 0x16c4088890f0403 0x8a401d428b81a6 0x34c2d8841b035a) (w 0x51a01dc2850222 0x1a941b2861f03e2 0xa1444d847102ee 0x34c2d8841b0222)) (q (w 0xa6e46a889a8453 0x774102856104e5 0x51c12686148547 0xd940d481f10ca2) (w 0x11c418c831d0586 0x444142828b142e 0x7c606985b10836 0x16c40d683550365)))))))) (q (q (q (q (q (q (q (w 0x7c60f882288367 0x34c3fd8875027e 0xa1c1394229818e 0x191c2fe8205130a) (w 0x34c09f803a849b 0x20dc24789c28077 0x1d944dd84c70996 0xac646a878684e7)) (q (w 0x140c46e82e30399 0x8f437a85630352 0x1a842fa85fd049a 0xd5c2f8844d0d4a) (w 0x43c2d8837d060a 0x1fd403482b1020e 0x106c06980c703e2 0x12bc2568908849b))) (q (q (w 0x43c0838305049a 0x1fd41be80690562 0xac6247815c849b 0xade08584b10535) (w 0x192a165c3411211 0x1f4c3ed81d10222 0x18443ed42e38fca 0x1fea17bc7e50fa6)) (q (w 0x5da17dc95b05be 0x4440e884570b0e 0x12b401d43058836 0xee0bf81f102a2) (w 0x1a5c150890d0869 0x138435f86bd0bfa 0x6b426885770aa6 0x106c01d87ff0ffa)))) (q (q (q (w 0x5fc06985b1018e 0x54641b87648077 0x9ce13984b50709 0x5120a8c76502a2) (w 0x51608584b10322 0x9320a8c9bb02a1 0x7c406985b10836 0x1ffc0a28151018e)) (q (w 0xec26c81f102d6 0x31c2d985970452 0x5fc06985c30b6e 0x176a01dc0a50002) (w 0xbc44dd88370562 0x134424180bb0f7e 0x53c258876102fe 0xbc432940bb8222))) (q (q (w 0x1d8405d87c709c6 0x1f24088814f0962 0xec3be87c50f6e 0x165c00080a502fe) (w 0x170c2db80c70b66 0x2ee183869e8077 0x25c4182840d03d5 0x176c4de84850c4a)) (q (w 0x20dc31284c6829f 0x1d8c0a8c9bb1412 0xc344b88745028a 0x1f943f182e3029e) (w 0x165c20d80bb0fc2 0x18ca0a7c5b70b66 0xbda0f5c4b1063e 0x16cc0a789ab0c0a))))) (q (q (q (q (w 0x13a405d414f8b6e 0x53c3e98229860e 0xec2e185b70002 0x16dc00080a505f6) (w 0x8a43da414f8b86 0x2942e1803b029e 0x53e35686268077 0x16c414282010585)) (q (w 0x154c30c42018222 0x1a742ee85fd113e 0x115c22784850d4a 0x206a114c5b10836) (w 0x16c414d847100b2 0x17f4150405981a6 0x8a444d82f10d4a 0x24b430c4229835a))) (q (q (w 0x34c100424d8542 0x12d423d88388403 0x1d9c41b89bb0db6 0x18440688145101a) (w 0x8043ea893b0e92 0x1fbc4cb81d11026 0x166c2d985b7102e 0x1ee440485c30b2e)) (q (w 0x605280010076 0x113c27f82bd0bcd 0xee34e86c30dde 0x10d2052c5b111dd) (w 0x1a3c0b740d193a6 0x29406b88910076 0x152c20d85b1050a 0x88201dc5490a8e)))) (q (q (q (w 0x5be183899d09d2 0x93c3ac803b0fce 0x16dc443880110ee 0x20642e185970b66) (w 0x10da000c0010f52 0x17f4473836509ba 0x44444d86a50d3a 0xee06985b10836)) (q (w 0x7aa000c7d70001 0x178444d41eb8232 0xa140f542b18582 0x191c3698154857b) (w 0x10d411486990206 0x17743ae848501ae 0xcf42ca8239109e 0x7c2d6841b066e))) (q (q (w 0x19ec3898275035a 0x40c11442e38f5e 0x25b43ae821f01ae 0x201425882e3061a) (w 0x1ebc4808777057a 0xbde39c887b003e 0x1fac17b877f0365 0x136443d801f0446)) (q (w 0x8c3e787af0836 0xaac2ca42f78002 0x152155c337067a 0xc2c4b685951192) (w 0x115a02ac4d50556 0xcdc0648259051a 0x1fac18389c902d2 0x4640f582bd0b0e)))))) (q (q (q (q (q (w 0x1ddc2588055100a 0x1ebc42889010a56 0x102c242806a80ab 0x1c4c35784f500ce) (w 0x17dc12c855b0466 0x1ebc19b833d0ace 0xac4089866080d7 0x1a5c1d588bd090e)) (q (w 0x197c45588a50d02 0xa942e286570cba 0x1d74033840b01ae 0xbf418689550d8a) (w 0x1ddc03582f10616 0x1ebc20d82bd050a 0x8c3e7801f1106 0x1214099406b8b62))) (q (q (w 0x1654357855b0466 0x44e19b833d04b2 0xa943bb89610cad 0x35c08181250506) (w 0x25b43ae821f129e 0x102c08982f1061a 0x19ec2dd871300ce 0x106c2d8806b100a)) (q (w 0x7c44184d50f5e 0x115a035c0230f9e 0x12c408c81eb0b0e 0x20143578777090a) (w 0x32442082590ace 0x27240b48337061e 0x15403587eb060e 0xbdc441887b003e)))) (q (q (q (w 0x222c3d7873908fa 0x1ae00080230f9e 0x44e27781c309e5 0x1f3c4ad80550d99) (w 0x15d4080405590f6 0x19e4099c56b0276 0x15404089a10e0a 0x1124216887b1202)) (q (w 0x222c3d7873900d6 0x70e00088510532 0xd3c15481a71301 0x35c22b843702da) (w 0x17f447385750eba 0x226c352869d011e 0x201408c831f050a 0x281433c88b30eee))) (q (q (w 0x149c29087cf1106 0x43d7841b10f6 0x1484441428d8b62 0x1ac14681c28557) (w 0x1520e1c0011116 0x1ac3d7887b133a 0x40e187eb1116 0xa364ce887a80ab)) (q (w 0x1543d785270f9e 0x1ac00081c30fd6 0x165414b87f080ab 0x55409989a080d7) (w 0x24ac3dd820e8267 0x62e2b5818a8387 0x156000888f00a9 0x199c2f5823d0495))))) (q (q (q (q (w 0x24043bb420f835a 0x8c3e782db057a 0xb8c43d42f7911e 0x12c444780230f9e) (w 0x201439c898f0eee 0xdac31742e385ee 0x167c2d184f505aa 0x156c0f685d90b2e)) (q (w 0xc942ca83290592 0x220c23c8337067a 0x21443d784f905c6 0x201439c888f0046) (w 0x16444d142e385ee 0x7ac08c84b1063e 0x21ec480895b0eee 0x223c01187cf03a2))) (q (q (w 0x61c1de41eb8ac6 0x14f434f86b11362 0xbde038828f0dba 0xbee0df8595066d) (w 0x3bc06f891905ee 0xbde3d786dd0dc6 0x1fac17b81eb1009 0x223c27c802305c6)) (q (w 0x1e5a0f5c8510e72 0x21ec4d085750316 0x204224842d057a 0x1ddc15c87eb10a2) (w 0x62e3d78739140a 0x62c15ec6791009 0x1f3c28a88830422 0x1ce402a81eb0a3a)))) (q (q (q (w 0x62e00088510f5e 0x7432b88ab0f1d 0xb6c142820d054a 0x762d8841b03a2) (w 0x1412092c125043d 0x164414381cd0fd2 0x1ab415280bd047a 0x1a943508489090e)) (q (w 0x226c22b82350032 0x256c10f81030c62 0x4943bb84b110f6 0x106c2b1801d100a) (w 0x16c406b873908fa 0x15444780230f9e 0x1d743d7896d05e2 0x62c18387eb061a))) (q (q (w 0x279c0e1401d8002 0x14743e787bb0102 0x144c42887af0e72 0x25b417e8055003a) (w 0x76000818b0f5e 0x2260b980890f61 0x1ddc40284b10299 0xc5c3d785e30b2a)) (q (w 0xd3c27b8882829b 0x102c242813904a2 0x8e436285dd00ce 0x256c0a6821b0466) (w 0xcdc19e854110f6 0x16c41d084f90836 0x8a0b9c51f03de 0x5cc0c5c7cf0a36))))))) (q (q (q (q (q (q (w 0x4447801d00aa 0x1ddc08c829282e7 0x210418b85e3100a 0x27244ad8337061e) (w 0x1ebc20d856310f6 0x6f20e6c51f03de 0x1fac0e687cf0a36 0x223c00e805502e6)) (q (w 0x84c40241738002 0xeac081867d043e 0x1b14033840b03e6 0x21ec4ad814d0676) (w 0x147c0f7837d0836 0xc1c4b6818b0fd6 0x1540b9830b05fa 0x43d7888f003a))) (q (q (w 0x1ddc03182b6803b 0x201433b832b0e26 0x223c19b83170516 0x45c06987af1076) (w 0x7402ac13d0532 0x15c272414d8002 0xb74303803b0536 0x223c01180d30222)) (q (w 0x43d782bd0077 0x222c0a687cf003a 0xe34285414d8002 0x1abc316894704ba) (w 0x1254427849f0ab2 0x5a20b9c52b0f5e 0x1d720c5c7af0192 0x51419e887b02e6)))) (q (q (q (w 0x1e9c19b85e30eee 0x74110852b09aa 0x1dda0b9c0010f5e 0xc3c22b83330216) (w 0x1ac40e285ad090a 0x21ea0e6c6e31106 0x62c0b981eb92b6 0x5343f5888b10a2)) (q (w 0xa320b9c1ef0002 0x5cc3e780010f5e 0x536000814d0fd6 0xa94402828303f5) (w 0x52c30b891706be 0xcec3628063032e 0x222c0a287770bc6 0x25b417e830b05e2))) (q (q (w 0xc343ae89710f5e 0xc1c08b87eb0b62 0x7409e8001029a 0x2014035807282e7) (w 0x1eec01d81c30416 0x5cc3e7853303c2 0xc2c17e83070fd6 0x21443d7801d029a)) (q (w 0x1faa035c0011116 0x536000801d00aa 0x1ae20b9c1d10401 0x5dc3508591047a) (w 0x74088841b1136 0x143446f41c383a2 0xb142f284fe83c3 0x1a64347866b126a))))) (q (q (q (q (w 0x106c2d684d101a2 0x21ec25581d10222 0x160c4dc82c281a3 0x285c30641fb8b0e) (w 0x784068856303f6 0x7440e184ab10f6 0x223c00e813d0222 0x346000851d1076)) (q (w 0x7bc3d782fb0399 0x400e818b0dc6 0x1dda0c5c28f077e 0x20140c584b1131e) (w 0x7ac0a6800101a2 0x176a068c00103de 0x121434e84fb0daa 0xa1422b889b02ee))) (q (q (w 0x34c2d8841b0222 0x223c01187af057a 0x20120bbc01d0002 0x12c4303877707ee) (w 0x43d7801d02ee 0x77c28a888282ef 0x8c0bb818b8fd6 0x444780d10f9e)) (q (w 0x73616e82bc8387 0x62c00087af003a 0x3443e780230386 0x44288001111e) (w 0x8a402c40d180d6 0x62e081821e80b3 0x91c0b9880500b2 0xbc43f587af12da)))) (q (q (q (w 0xc344b8888f1076 0x16609e8307022e 0xf7414485cd1261 0x245c452815b05ae) (w 0xd741ad86570cba 0x13440d689250542 0x267a0e1c5b10836 0x70c238814f03a6)) (q (w 0x62c2b185b10836 0x201402c84af095a 0x4f408b851d02e6 0x1fac3d7896d048e) (w 0xc1c18689710eba 0x74447883b05e2 0x166000806b01a2 0x25c40a28a030eed))) (q (q (w 0xc1c186875d003a 0x734035c0010f5e 0x743d780590f9e 0x406883070fd6) (w 0x2c00885de80b3 0x14940d940d1802a 0x17f4123814e828b 0x62e25d891082e7)) (q (w 0x22f41a884731111 0x1a5c2e28315089a 0x195c32f8283114a 0x91c0f2814f05b2) (w 0xbc4186896d0eba 0x1ebc41d888f0836 0x15444585bb0b62 0xa6c081810f020e)))))) (q (q (q (q (q (w 0x5140f888050656 0x1ddc41d888f0836 0x1fac0698069056e 0x400e813d022e) (w 0x40c1d1405580b2 0x62c1a8861f114a 0x18b409c86990d1e 0x123c24d8407117a)) (q (w 0x21ec26384cb090a 0x223c20d84ab095a 0x4e615b87771076 0x25b435281730eb9) (w 0x53422682f1061a 0xa6c02a810f06fa 0x201419585270272 0xadc3bb814503e2))) (q (q (w 0x4f420d811700d2 0x1ebc41d888f00b2 0x43f580d30b62 0xec4454055803a) (w 0x416e806b02ee 0x1543e782bd003a 0xee00087af0fd6 0x127c02ac19b0c59)) (q (w 0x237c24a887b033e 0x1a4183813d0536 0xac2035c2df0222 0x22ac45284350b0e) (w 0x121430b861511ce 0x21ec0f084c7028e 0x4f420d806b0956 0x16403480010076)))) (q (q (q (w 0x7600e82df0222 0x1b8c3d7830705f5 0x7bc00e88050446 0x7600087af0076) (w 0x144c15581b90069 0x10b41d0803b060e 0x743e7802300b2 0x1b6a00ec001111e)) (q (w 0x2072011c48f0936 0x211a000c001003a 0x12d40ae401d81c6 0x127c28689bb0336) (w 0xee2e88a18806b 0x1662ac84a50bad 0x1772035c3e50c71 0xee18085db0076))) (q (q (w 0x45e32f86971179 0xea035c06b0bad 0x66c3de4139893e 0x21ec24f89990bb6) (w 0x28413381f8828b 0xc41f540a18146 0x28e28c86b28063 0x1a320a6c5210f19)) (q (w 0xb6c4ed415d868a 0x2f606580bc82e7 0x1f32065c5ad04a1 0x15141e5417788da) (w 0x70e1a187e88367 0x2820e6c2db041d 0x16b449240a184c2 0x78628c895e83bf))))) (q (q (q (q (w 0x92a061c5190185 0xb6c0a141eb835a 0x1be426806e8287 0x10fc1f4809d0b8d) (w 0x165c24c85d70b36 0x145c39f409d8b86 0x7e616d897a83e3 0x7aa061c5af0185)) (q (w 0x208403741eb85b6 0x7ee034877a80df 0x602100c3550611 0x26ec1394181906e) (w 0x123c148420b906e 0x26ac399420d8b9e 0x82e0be820a841f 0x26ac3fd813f10e5))) (q (q (w 0x1f84071890710ea 0x7aa108c7c5108e 0x1aaa0f5c9350bd6 0x199436182c30896) (w 0x4fc107421383a2 0x38c39a89070e46 0x10b44d2871f0e56 0x423384690892)) (q (w 0x47e08f85d8841f 0xeec3d8807f0e01 0x17ec051834f06b6 0x91c32e865f02b6) (w 0x47c178896d0542 0xfcc20684cb0802 0x18e41068485070a 0x1d944dd859702d6)))) (q (q (q (w 0xe410581ad0b86 0x1edc3f787851002 0xe626c890712b6 0x20dc3ba831f1175) (w 0x195c45589bb0c12 0x16b40d6813f054e 0xbc447040a3850a 0x165c18f811f1176)) (q (w 0x6042e188e51376 0xa1410680a30f72 0x83c4ad847d0072 0x84407185ad09b2) (w 0x268a01cc00108ce 0x464258831f0caa 0x1d8c268851903a2 0x5443da87d30fca))) (q (q (w 0x84448380e30072 0x212a01cc00108ce 0x1fd409f85c30b66 0x241c01c87bf0fb6) (w 0x171a01cc00108ce 0x245c2aa40a383fa 0x26ec2cb8213023e 0x170c2d882850ac6)) (q (w 0x20543e387e310fe 0x38c2e385130a6a 0x84448380a312b6 0x1bdc2c4416b88ce) (w 0x464258866b1346 0x194c18b876b03f2 0x245c15282f1066e 0x212c0e885630426))))))))) (q (q (q (q (q (q (q (q (w 0xa1425485130b2e 0x21242e385c30b62 0x1efc40687910fb6 0x241c01c80a302d6) (w 0x4233821112b6 0x14d405d85c28073 0x119c42385c71026 0x7441ce87668147)) (q (w 0x205c3dc87ef106e 0x26ac14880bb0046 0x16cc2cb85c7120e 0x1e440b740238b86) (w 0xe40518023101a 0x2011c00108ce 0x211a01cc0230622 0x4233802311ae))) (q (q (w 0x6c41ad81c282d7 0xaa421c85cb08aa 0x2f447380a5129a 0x1bdc37786f10bfa) (w 0x134414285b10836 0x1ba052c4b10232 0x1be0d381b1035e 0x1bc45389790551)) (q (w 0x179c2e585cd0366 0x91c13b89a3014a 0x25b408c84b1063e 0x281408f876b05e2) (w 0x126c06883f3101a 0x8341488563090a 0x21343c8828509a2 0xde42cb85130a6e)))) (q (q (q (w 0x235c47181e311f6 0x16c40b585c30b8e 0x11f4233803911b2 0xe601181ef0002) (w 0xe4037c8d701b5 0x8e00084670046 0x140201cc4b51425 0x17fc30a40a58fe6)) (q (w 0x1fc20a86a681a3 0xeea06dc7130872 0x3aa0b5c157030e 0x3ae15386190b1a) (w 0x18f448b889f1182 0x6060d685230c7e 0x155c043865b0461 0x6b413a86ad05ea))) (q (q (w 0x227c37a80ea810f 0x25c315854f122e 0x374081875d010e 0x15c02e815702aa) (w 0x20ec4478181040a 0x1760d6852304ea 0x6422a803d0721 0xd1c47986511046)) (q (w 0x40c31884c1114a 0x87c32b8193010e 0xc344b682a10eba 0xc6c190833705e2) (w 0x106c0d6805d062e 0x256c3e7883b111e 0x16c448087770962 0x1c4c233885108f2))))) (q (q (q (q (w 0x1ce440e87af0cf6 0x8c000887b08d2 0xdac3178154807b 0x167c4c484f5076a) (w 0x1654164855b0bb2 0x17619e8337064a 0x21e2cc85a7129d 0x22940a7838708a9)) (q (w 0x160436b86cf0bfa 0x133444584070ac6 0x15c42a985130a56 0xcc04384f509e6) (w 0x18c403c836b02ae 0x1d74123821f0206 0x174178830d12da 0x1c4c13a803d1106))) (q (q (w 0x20ec447841b0cf6 0x256c3e788510f5e 0x24043bb84b10e72 0x119c234887b103a) (w 0xf601185b10002 0x1d740b6809701b5 0x6a40d58377028a 0x153c2fa82a708aa)) (q (w 0x1994334891711ce 0x46433988bb05e2 0xf44028285063e 0x20ec447841b0b62) (w 0x256c3e788510e72 0x21ec48087770962 0x8c000846708d2 0x55402784ca807b)))) (q (q (q (w 0x1abc0388415005e 0x37c12c89190502 0x5a4053830f066e 0xf43f589c9060e) (w 0x11a439c87af103a 0x4233885110f6 0x9ec12a402f8046 0x4ec080884f1286)) (q (w 0x20740ab856b0e0a 0x10b4224899906c6 0x2144017808110f6 0x11a448084d90e72) (w 0xf6011800108ce 0x4ca027c1290e09 0x1124027881d140a 0x20443d87af085a))) (q (q (w 0x1ce42338851005e 0xf4441800108d2 0x1ebc43d89cf0046 0x2632011c023005e) (w 0xbe08886750b22 0xf60e8868b0731 0x21d4135817310e5 0x204c00e89431356)) (q (w 0x1fec3f080d70ea6 0x241c00080a30f8a 0x211a00ec0230742 0x21ec00e800108ce) (w 0x16743148156803b 0x103c264404f8b86 0x74428f89a8810f 0x29e10684be8147)))))) (q (q (q (q (q (w 0x66c26387f50416 0xc342f940db893e 0x1b840058011002a 0x127c0cd89bb041a) (w 0x8408d82c281bb 0xa140e681d10043 0x212c28c80cd01b2 0x37442688490fb6)) (q (w 0x10bc23384690192 0x1efc01a80a681bb 0x66c05880db01ba 0x256c224849f098e) (w 0x1d1a01ac467120e 0x1f6a053c7d301ae 0x1d5a06dc74d01ae 0x1d5206ec7e501ae))) (q (q (w 0x82075c7e301ae 0x36414281cd0eb2 0x119c23480d7019a 0x8628c81d1085e) (w 0x5443b189290a1d 0x29c0e880210caa 0x36c07180dd120e 0x2362010c0eb08ce)) (q (w 0xd4010874301ae 0x119c00e895b0046 0x3d439240218002 0x11a423380c90532) (w 0x40648021009e 0x165c12740218046 0xd64d5880d0b86 0x119c01a89ab01b5)))) (q (q (q (w 0x400e80210046 0x26ac0b7880c806b 0x119c010803507ea 0x7401180c90002) (w 0x19ac11e8602803b 0x2072010c6a50d42 0x42338145061a 0x8c3f580d70eba)) (q (w 0x5a440e4035803a 0x1ebc01180c9006a 0x25f4333401d803a 0x236406b8378806b) (w 0x7bc011800108ce 0x119c037404f803a 0x13e00e804f0002 0x119c39c89a110a1))) (q (q (w 0x74027800108d2 0x176a000c0230192 0x227c126401d8b3e 0x184a011c1ad122e) (w 0xcc0ba404f922e 0x14ac1b3894b0226 0x109c489406f89aa 0xe426340cd81ca)) (q (w 0x36643d87771376 0x3d644186cd0045 0x44e19c82790d5d 0x56c1d6857d08e9) (w 0xa9c001865d06b2 0x77408382870c6e 0x21b40a382050546 0x6b430b863f0cfe))))) (q (q (q (q (w 0x223c44180f50b5e 0xe29380691076 0x17b2083c1e50449 0xcf2094c48f0936) (w 0x18b2099c337042a 0x5162d085cf06c2 0x230c1e0842508a1 0xbfa03dc36900f6)) (q (w 0xbd4411415183d2 0x1084074416d85e6 0x20d4373844f063a 0x44415c80c7114a) (w 0x5d62d786f881d3 0x7ec428806f1106 0x1994334891709a6 0x4430828502fe))) (q (q (w 0x1004288406f8f9e 0x167c2e784bf0806 0x541a441818b2e 0xdbc1b683d70022) (w 0xeac1a9837e830f 0x165408941b3875a 0xc340bd82430122 0xc3442785db135e)) (q (w 0xc3409940918946 0x3a402184528227 0x10e45281110dce 0x249a074c6150291) (w 0x1084375417b8222 0xc740e4895c8387 0x77613a82028393 0x73a04dc09b0159)))) (q (q (q (w 0x165414a40ad8236 0x73e11385aa8237 0x32410286590541 0x78e0aa815300ae) (w 0xcec19e825f12d9 0x82e11d85c683fb 0x16bc0f0857312b1 0x10fa0f0c4d1035a)) (q (w 0xa92107c493084a 0x229422788b70b0a 0x232c30b8615122e 0x1ce445a810b019e) (w 0x1bec33442118532 0x84e08c890f05ba 0xc7c08c89671175 0x8e0118616842b))) (q (q (w 0xcc20dac1b5055d 0x22a10dc2190436 0x3f4222408b85b6 0x540058011069a) (w 0x8862ac818707ae 0x1532109c31f0425 0x85e14280c3042e 0x782113c4a31281)) (q (w 0x30e0e880c30af6 0x2634161858f0149 0x8e01181fa814b 0xbe01785930149) (w 0x29627a85510889 0x7120f0c1d106e1 0xc1c14786e3077e 0x8a60cb874a838b))))))) (q (q (q (q (q (q (w 0x6840d28307055d 0x8562588214834b 0x73e24c88c3039d 0xba118c37d0cd9) (w 0xbe0e8837d0222 0xf5c0088349087d 0x168407880e1065e 0xa4432084cd041a)) (q (w 0x1b404d420d8932 0x292119c3d30137 0xc2c183859f0b42 0x66a052c89d0bae) (w 0x13b415a42358932 0x8e624c85db0b42 0x15bc0f383970a21 0x6e42d182ae83cf))) (q (q (w 0x130a11dc3071216 0xe3420685070806 0x21444c182308487 0x21444c1802e8463) (w 0x1ec21380728497 0x1f3c42883610782 0x220c36683e90a42 0x144c24c863900d6)) (q (w 0x12640cd820c80e7 0x21ec24c89dc80f7 0x6d412a889c841b 0x126431c85a3060e) (w 0x44c067875c836b 0x21443d787eb0046 0x1f3c4ad87391306 0x8c427586ca8047)))) (q (q (q (w 0x44426885630eb6 0x94c284424d90a2 0x8942f189470672 0x742cb85d10aba) (w 0xc1c485888b113a 0x12642a180230496 0x1ec39c88830f5e 0x93e3e7895b078a)) (q (w 0x51a06cc49901b1 0x197c02184d300c2 0x1d7406782a50cae 0xa1408882f1061a) (w 0x364502824e8087 0x20743d784bf02fa 0xf241e2844910f6 0x6440744251841a))) (q (q (w 0x12c418f875d106a 0x8c034877701f2 0x12644288983049e 0x1ec39c81111106) (w 0x243a011c7cf12b6 0x1d742f080cf11c2 0xa14178830d0086 0x285444e404385ba)) (q (w 0x220c2d7824d0086 0x1ec39c898310a2 0x944262802303de 0x21ec40e820d0932) (w 0x10c1d287ea8087 0x83412884c50046 0x8e43d881d0932 0x1a0c102857f0dd1))))) (q (q (q (q (w 0xdf436586c90c8e 0x1d72021c0690eb6 0xc06480cf0122 0x1ebc24c81ad0086) (w 0x214401188051106 0x207403d87391306 0xe3e7887b12b6 0xc021c8790fd5)) (q (w 0x19e440e887b0932 0x8c402881d0f5e 0x8e07a80428007 0x364262817d097d) (w 0x8341e283c90006 0xe43d84990892 0x38413c809b0691 0x1104461896d0062))) (q (q (w 0x83c2ed87a3044e 0x105c31685cf084a 0x12640cd84cd065e 0x70c0a140318f5e) (w 0x22942f083190542 0x243c05682f1122e 0x1bc09986170c2a 0x44c3ae80cf03f6)) (q (w 0x126412582851116 0x21443d7888f1076 0x207401887391306 0x1fac3e7887b12b6) (w 0x18f414f84f28087 0x20f41a784cf0afe 0x42c454823103e6 0x260c25580390eee)))) (q (q (q (w 0x158c3e7806912b6 0x105a037c85106fa 0x1b941ff896d013e 0x101c0f98103031e) (w 0x1ebc3bb84c90656 0x7ca03dc851103a 0x1bc03d810b119e 0xc24c84f90a82)) (q (w 0xc439c80691306 0x1f3c428887b103a 0x1744083818080df 0x126444e85db0ab6) (w 0xc34108875c80f7 0xe43bb807b05e2 0xe63d784490956 0x18b40f2856f0d45))) (q (q (w 0x17442e782250b2a 0x22742ed855b0b46 0x84430a82f1114a 0x1ce43d7849913ee) (w 0x1ee25884d512b6 0x173c48c81e70c59 0x24401d80e501ee 0x13543d78499044e)) (q (w 0x126409940918b76 0xf3c33d84168137 0x6340c780c502c6 0x26c4b682fd0142) (w 0x1ec3bb84c90656 0x16ec01c80910eba 0x2014037888b09aa 0x126422487eb0086)))))) (q (q (q (q (q (w 0x1ce44c180030f5e 0xe643d881d0062 0x222c125806f1009 0x156c316822503ce) (w 0x17442e780fb1232 0x39c44e801d0b2e 0xe4183890b0472 0x1ce400187af0932)) (q (w 0x21ec4ad881d0062 0xdb4052401d8f9e 0x21ec24c801d0ab2 0x1dda00ec003103a) (w 0xdf410a8039940a 0x10e16e881d0f5e 0x89c01d89470491 0x8543ae8377061a))) (q (q (w 0xb743d784990426 0x14b401dc03909aa 0x21443d780431116 0x1fac01887391306) (w 0x201424c881d0476 0xc43d801d06c6 0x175c2ac8054803b 0x1bf41b3820f0b42)) (q (w 0x21ec24c8003003a 0x1fac01d88048007 0x220c4c1823b02a2 0x148439c87cf1116) (w 0x214401885270a36 0x144c40e87af0932 0x167c1218144803b 0x175a018c4990b2e)))) (q (q (q (w 0x1454445803100e6 0xc628984991106 0x1bf40c1842500a9 0xc289801d0062) (w 0x1152001c87b0932 0xc7c00ec5e70b16 0x1bcc25880318232 0x1b2411e87710bea)) (q (w 0x158c3ad837d140a 0x171c3fd88750a7e 0x1e742e189070b66 0x204c0018873108e) (w 0xc640ac833a8077 0x2b40fc878f062e 0x140c365866b0c8e 0x7442b1808b050a))) (q (q (w 0x241c11787fb06fa 0x13643e28877105a 0x1f8400188470076 0x2714409800302ce) (w 0x30a01dc03b0006 0x1f143fd87e10116 0x10e46b89070416 0x1560e881cd0585)) (q (w 0xb7c3f08111050a 0x38c43a87c502ce 0x204c46b89070ff6 0x38c43a80430e62) (w 0x26ac001803b10e6 0xc3eb80030076 0xcbc2d081ce8077 0x16aa021c49900d6))))) (q (q (q (q (w 0x12640c382211316 0x1be1eb834c80d7 0x217c2d080590022 0x61c03585ab019a) (w 0x27401d40598932 0xc7c01e40038006 0x1b2c2fe82168077 0x216c3ee81e10116)) (q (w 0x16dc2d980bb0fee 0x1f0443088590b2e 0x215a01ec0030002 0x2182035c0010006) (w 0xba039c0030002 0xf42e1402f88d6 0x40398843101e 0x241c3fb403d8006))) (q (q (w 0x241c01887f680f7 0x1b2411e85f50de6 0x1db43ad86b70962 0xdf442c8795140a) (w 0xc00081e910b6 0x210c039803d101e 0xba018c0010006 0x9ac0f1403d8a3e)) (q (w 0xbc4081833b0286 0xb0c05683170632 0x1db414281f90ca6 0xb343ee85970f1e) (w 0x8f40b785c30cd6 0x158c281872d0d96 0x20941be81d1005e 0x149c4ad879510ba)))) (q (q (q (w 0x210c018806b00e6 0xbe00180010f82 0x1cc01784a910b5 0x1ec00180010062) (w 0x203c03980030002 0x2182017c0010006 0x4018802f138a 0x30c3ee402f8006)) (q (w 0x1cc071885b02ce 0x148c035895b005e 0xc00087c110b2 0x1fdc48388608063) (w 0xc600180010062 0x401789ab10c1 0xc40780310006 0x235c43040318002))) (q (q (w 0xc401780030002 0x2cc12080268007 0xbe4138780804f 0xcf419d826312d9) (w 0xc613f807d016a 0x6840d188a3002d 0x5e0098009001e 0x1b8a035c5391295)) (q (w 0x2c1a640738372 0x24607882ea80f7 0x278204dc0610f11 0x92050c37d0e12) (w 0xd6406a808500be 0x164c0ef40258362 0x6b429283550e36 0x21ac482888e80bf)))))))) (q (q (q (q (q (w 0x111c048843e810b 0x2962cc88d08123 0x18e2056c48f098d 0x16fa059c5cf0792) (w 0xc42a40b58b36 0x2b625980ac8177 0x30e3ee80010fbd 0xb440a082831235)) (q (w 0x31608d81e50206 0x2b4066c90710dd 0x43ca40d58006 0x19e411140d98f32) (w 0x3a620081fe81cb 0x16f405f80ff0c01 0x251c16882cf0b2e 0x6fc2ca83350502))) (q (q (w 0x1b8c019828f060e 0x2fe4fd867b0dba 0x39600189fb01ca 0x264444e86ed0d11) (w 0x86418581ed10c2 0x241409882d305aa 0xa5c00680070b7a 0x215404e886e801b)) (q (w 0x116a006c003001a 0x241443040f58716 0xc07cc85501ef 0x270407e870281f7) (w 0x44c43780ff8846 0x3407d8499013a 0xf5a006c0e50006 0x126418683e70336)))) (q (q (q (w 0x1e643ca899101fe 0x39400680ff8026 0x162006c0d50006 0x108c4e08645096e) (w 0x3ec06a809d10de 0x3600180e5001a 0x1cc072c0ff0cf1 0x1ce006800301aa)) (q (w 0x27407fc00310dd 0xc1c1f381b4820f 0x1cc083899101ca 0x3e4006800301aa) (w 0x236c428400d8006 0xd540204073885a 0x39648282fe8083 0x21ba07cc9050e71))) (q (q (w 0x34483810b8002 0x4ca072c0e50237 0xcac0ca81970c9a 0x592098c32912da) (w 0x1b0412281790182 0x25b424f884f0272 0x17742ad80228183 0xca44b6859512b6)) (q (w 0x1b8c02787ea8047 0x154c2ad823f1106 0x3d625b80f4809f 0x1fac0d385b112e5) (w 0xd5444180bf09ea 0x167c2d080f510a2 0x1a4c1a7804f0bb2 0x239c0118485118e))))) (q (w 0x237c0a58617122e 0x35409889050182 0x3944ad800d0002 0xc94195811b0b7a) (w 0x18c194896d0b2a 0x47 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,2072663),(5,119860593524869),(6,9335065917328345727060),(8,119860593524871),(10,119860593524883),(11,792726454089752592),(13,54710128814497624928985140),(14,945889557230314663231896403990),(15,15099961385),(16,849258302821425414186044153894),(17,2821350553815852463701799783914219821024354321),(18,126034243265919892595023877),(19,62871669742819887648219278),(22,954875284611965081),(23,12617801780),(24,76472232805447606161580177),(26,3023159),(27,1049450876786745509),(28,9335169500118835806238),(29,31133566349611409032339478),(30,31133049917339089525612569),(31,13208337187768711176199),(32,881448370804924730888380129353),(33,9335079445721427615944),(34,129659876868988179732037639),(35,123709488234655),(36,10268868743),(37,1135007172259405847),(38,609136020865038158979241525385),(40,819750800968704151),(41,1108007568553951367),(42,255046175536016669391269994518),(44,626466879183592091619088040088),(46,626466878298035772344906301593),(47,2048766032816022954160487756275732),(53,8449626716386238996644),(55,65894242622850078675615876),(57,1117002664724045849),(61,65894242622850079749456006),(66,876630),(67,1013431976714690705),(68,3166850113202627106908418604445470220431294481),(69,92362802389045),(70,138552827691103),(71,3547423),(72,574473397349116151990498689177),(75,389300641935207681905832873525591345864708),(76,103366958029716727928602697),(77,812120101569158100485778120709),(78,139104932864213),(80,32704912704282481968812347122509707757882659880964),(81,2089306092920198452038083394478102),(82,9298271529816292950212),(83,6715425576530815139861),(85,135803981471877),(86,139103322202327),(87,1035950524204638342),(88,2040039),(89,139103523537115),(90,16712007891),(93,139102583947348),(94,130869245478019521155612691),(95,5132016674271063942218150225051734),(97,1139528367697461300),(98,12354752385557850991724175838979384906306317950379572018184200),(99,1491011),(101,257522056942897136030431387656),(102,14362796118),(104,10367322401243826274326),(106,139103322202295),(108,139102583947427),(109,7379508363184359145493),(110,8486313007608073199637),(113,16711999689),(114,9335065917328345866392),(116,67405731970289092424966277),(117,8412526031313100775445),(122,9076811512392852299977),(123,14430142548),(124,14429650968),(125,16980279380),(127,16980574422),(130,2150098843603716468584700197396484),(131,139103322161365),(133,139104865665109),(137,1139531664957128861),(139,93393799624234204540772372),(141,9335065928873889161368),(143,9335178526561893097660),(146,869295345141801113),(148,9335065932723455115348),(151,9335115476717939490980),(153,1139531664957341858),(154,999917328266616967),(157,963870386419851397),(159,31133566480215799031472148),(166,1603336998251765833),(167,3434472669205577010997255577311417814017540102),(173,3481957),(174,32039670540121858879045636),(175,75564874335441879278280851),(176,117112082899092),(179,139104932602037),(180,1139516820744847508),(181,68916926115773679280529544),(182,14905446626656480772125),(183,9335174021312259989666),(184,118209782243481),(185,3800484172986658979881),(186,93091014604860055328464916),(187,1032472521277227706945060118553),(189,819741999438700567),(191,92362802372633),(193,9335097462319430082761),(194,1135032463845400645),(196,19275915524907319133692195713340088340),(197,1013423728363823254),(204,3434472669205577010997255577311419462680887300),(205,15101296847),(206,92919001415813),(207,139103322087612),(210,139101174407331),(217,245448422574926069058715598029328151317532899547348996),(221,1112516666678870180),(222,6235476935654773530676),(224,99517748945029),(226,76472970675218252400263336),(228,11437233557519181668393),(229,732891937394506637977682247687),(230,11474338740137988890665),(236,8412679160296561352741),(237,262463237744553761983627837444),(238,89464347826474012186386440),(244,16711999657),(245,128463605808585524549951529),(248,13208364209366677250121),(250,981897982156111924),(251,9187514494832574906515),(252,11437445230550093045801),(254,1139516820409344162),(256,102762421305909871135760404),(265,26599578012717785949642777),(269,105015575683230),(271,106115154436246),(275,1139548158973976733),(276,693273021061321328070676889617),(277,9334921799391356666015),(281,4442283510990026319052137879928964),(282,139103322153167),(283,524947029589566525060976656528),(286,3481959),(298,130307430383788),(299,1135000025098764425),(301,2941269),(308,869294244757758097),(312,1139536063003795624),(318,869296994543485073),(328,1139548159980871900),(334,138554371571884),(335,89466598545432033873960968),(342,123709958086813),(349,136900472651816),(357,262470492295739760873408970758),(358,15643230826159879274527),(370,128150638163960843855085594),(371,1108007568822427798),(372,1396146124611641369),(375,1135024768070254681),(391,139100369068205),(393,1842008532686258180),(406,63778253305456582278062212),(407,139102516814029),(415,1031441426146336915),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(431,11363577188362450542617),(434,11363577185613537116185),(441,26599504225741491178561561),(445,1612345298024783945),(455,7674777890300112208007),(456,1823994134176776196),(457,7895918079571503816727),(460,1612345298225913897),(463,74357535057427424991166601),(466,1139534413736353961),(472,87421443252359),(476,1044949476249747589),(481,15053020595190753755202),(483,923326993851793540),(486,932334193106534532),(489,986377388634980484),(490,2109620680803662948188856632287240),(491,119860593524899),(499,139101979844796),(504,15906668685),(509,12952510513),(516,272378244514564321168350371862),(537,12544200349672429617172),(555,287230502265566441726428758036),(556,10268885125),(558,122060220711062),(559,122060220588179),(561,1139516820879220898),(572,110513200767111),(576,8301967182757513912470),(584,2941225),(596,16711999717),(617,3514649),(619,13208337187767704928294),(632,9187509989583680348329),(663,1032468592268291441402105470996),(687,3547421),(690,102762421323924269040902169),(693,10268860552),(724,136905708314793),(725,1139534415078768836),(753,869299742987010207),(757,3481897),(758,981901280825409620),(760,1787965337157812228),(762,3514711),(763,869298093048455313),(764,138548264091780),(766,3547445),(768,963850593599782998),(775,9298064336190786650246),(788,8412530547011919970441),(790,136354073264332),(801,17281748935912820717348933904443293704),(809,76473782494092580233691295),(813,3449141),(817,93997819650032720083730440),(821,3547447),(822,2231322579063310946033274303594518),(828,1139516820879122594),(829,1139516820879065233),(832,3481929),(835,860283745827127432),(840,255046176716743414041964478484),(841,1866199586675050582155596822380552),(843,3514709),(852,2353014560199572512209739983388680),(853,108202919607636518030991401),(854,93089354384378223936118804),(855,9335043396581027332258),(861,900803498021822473),(870,136354743525417),(872,157906306158329487247986210662206088093716),(894,1031445275242807497),(895,65894390187793823386845316),(897,1139534415078768788),(899,981902380337037398),(900,12618036865012607426579),(901,954842291477291049),(909,2109620692288900960889202582781972),(916,108504929485408270180204552),(923,1013429776953188487),(941,1612345298226176073),(961,954862087519248519),(963,103366958002694580072947734),(975,1013429776952729733),(981,732891939128536614101445804040),(982,2150128559605231334346751075393563),(989,869296994543542434),(997,99135754527523827859267601),(1004,8412674679794329354372),(1029,17115595451297405072822095441796710408),(1045,93695551301644764265496583),(1047,262470492037476332793527459884),(1048,10367597124669789364246),(1049,123709488226505),(1054,1022571721747150195846537592854),(1063,1139540463197888669),(1104,262470492037476332793191841836),(1106,3383639),(1109,3383607),(1110,2547993),(1111,1013431976714690761),(1112,1013430876867518665),(1118,102762974726247580644745236),(1119,138555176591432),(1120,3383679),(1123,1139547060267884750),(1126,139104798736604),(1131,16711753897),(1133,1117009261793714201),(1135,1116978479696093205),(1139,3416405),(1142,8707894651363880632489),(1144,3449173),(1146,1031445275242733716),(1148,792726454291046533),(1151,1134991228736798772),(1154,2040023),(1155,2039991),(1157,1139548159443738805),(1163,3416373),(1164,136349240836228),(1169,2924885),(1177,1013428126947205270),(1178,3383655),(1183,12952526909),(1185,139101174366365),(1187,106115489980583),(1193,14610298737421724516418),(1194,869291496649801887),(1195,93091568025198314727579684),(1197,15100870713),(1198,11437260579666835972134),(1205,13208364209916567396390),(1206,1139516821281816738),(1211,123709957988497),(1216,1040457421158686884),(1219,693273021504043199033845661704),(1224,1139534415213011140),(1225,130869356172006858332340249),(1229,1031445275242299525),(1232,110512261243028),(1235,9076766473646994022553),(1237,16711983305),(1241,89463204128345290686382105),(1242,138548129177641),(1243,3449189),(1245,139103322087625),(1247,869299193835176081),(1248,1139534415213011077),(1250,16711983273),(1252,139101174407344),(1253,138553096519884),(1256,1135030815786934473),(1258,2810153),(1259,869298094457823394),(1260,693273020434010430175254290440),(1265,136905708314825),(1268,12953444519),(1271,107598678058758090038738980),(1278,999886538518151231),(1279,869298093518241951),(1280,7121280976551920550047),(1282,1139516819939541151),(1287,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2306161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb2c450826d0395 0x3d4179885106a2 0x106420f841d054a 0x17ac35684350b26) (w 0x185c30d891711ce 0xfcc0cb814b0d26 0x121424f88c70eba 0x34c2d880631076)) (q (w 0x1abc4a382d0809f 0x3062ed83350b46 0x53c44581d303b9 0x404285b1018a) (w 0x241441d85bd001a 0x185c48b80230236 0x65c0a5861b0bd6 0x91c03180e512b6))) (q (q (w 0x31418387ea818b 0x304178830b12da 0x34089875d11be 0x8c08d89050b7a) (w 0x71418783348183 0x13c3f58307017e 0x3400080850182 0x8c2de80e512b6)) (q (w 0x19ec08d89050e26 0x8e08d89050f5e 0x8c0398833118d 0x46c48280e50f9e) (w 0x26ec316404f801a 0x35402788b1010b 0x1f3c011800d00e6 0x3608d890501ca)))) (q (q (q (w 0x21440c188b10c59 0x144c3e786cd0a4e 0x117c1dc834c8047 0x10341c580f5026a) (w 0x2142027c4b70b7a 0x231c02780bf8a4e 0x1ebc28980d50046 0x3943e78739001a)) (q (w 0x1e62006c11b120a 0x20cc05d404f82e2 0x12644dd80d50bda 0x87c096886e8183) (w 0x34483805d12da 0x304000804f0002 0x54080405d801a 0x20cc0a984590183))) (q (q (w 0x42c43040c5825a 0x31407ac90701cb 0x126406a89bb093e 0x176006805d04e2) (w 0xe942b580090201 0x17404089a10cf2 0x1760068499093e 0x438385bd134d)) (q (w 0xd2c1a685ab0bda 0xf5c00a800b0692 0x11e44dd805d0336 0x12fa02ec00d01aa) (w 0x25b4092821f025a 0x66c2668417033e 0x19ec02e80d5098e 0x5c406c4081801a))))) (q (q (q (q (w 0x204001804e818b 0x314231404f801a 0x206006804f0932 0x356027849901e9) (w 0x20406a812d046d 0x127c06286790cf6 0x3402e804f0932 0x4040418156801b)) (q (w 0x1464f48050809f 0x16e422d85a50a21 0x201409f888280bb 0x2063e787eb1116) (w 0x202062c5a509e6 0x1504062845b0376 0x6ec2d2845a8103 0x5cc3fb40c589e6))) (q (q (w 0x1f0438587dd10b6 0x31404080d590b2 0x3d62a080c90066 0x35c3a181ad0d51) (w 0x3741aa87eb0b5a 0x20405380db01d6 0x15c01580c501aa 0x1742a080f502ae)) (q (w 0x132c1fc83fd00a2 0x484027800b096e 0x241401682370256 0x127c24d895b001a) (w 0x171c011404f891e 0x8e26384b30a26 0x197409785eb053d 0x35c1ea82a51106)))) (q (q (q (w 0xbc4186875d04ea 0x67c1f283e100ce 0x1f3c316871310a2 0x24144ad82850046) (w 0x131c259819b099a 0x3440280f70b62 0x13c3f58023920a 0x7d4209804f920a)) (q (w 0x131c259819b099a 0x144507802280a3 0x241426684c70966 0x103c4634023885a) (w 0x132c25b88c680a3 0x1440274081920a 0x204011842d120a 0x25dc02740238046))) (q (q (w 0x8c24c8129096e 0xf5c1a48990809f 0x1e7c2f68011002a 0xcbc20b40518826) (w 0x66c259805101ee 0x8c02784cd098e 0x13e25b89768047 0x4cc12c8281118e)) (q (w 0xc1c017830f066e 0x241401182991392 0x104c47c80928047 0x25b401881fd0d0e) (w 0x5c4a181570616 0x9fc03e833d0676 0x123c06040178152 0xe9420b84cd0932)))))) (q (q (q (q (q (w 0x8c13b8943002e 0x45417281da8063 0x6bc2b480970f5a 0x9446082a90bce) (w 0x19f4340808f0bfa 0xd541d386850cfe 0x21443ae88830b62 0xa14430888f0eee)) (q (w 0x20143f58407062e 0x1424289852d0e26 0x34063859f0b92 0x28144f48247074a) (w 0xcf41788943043a 0x175c13b833b04ca 0x2334230804d06ee 0x4842b5842b00ae))) (q (q (w 0xf9425581010172 0x126c26684c7065e 0x2414064803107b2 0x9dc4a18017074a) (w 0x48448c40258046 0x241401281530092 0x9447c819c804b 0x96011827713d2)) (q (w 0x24140cf87af12d9 0x2b448280250c5a 0xe4420f80bc804b 0x1b5c2af808902da) (w 0x75c2ec85530b02 0x174445856303aa 0x223c22e8103038e 0x158c2c040318326)))) (q (q (q (w 0x26042ec888b0aa6 0x13401a82c6809b 0x1ddc3ae82850062 0x31c43088050e26) (w 0x144c18b845d0206 0x241400687eb018a 0x12141f98017074a 0x66c24c802d093e)) (q (w 0x117409383fd080e 0x47c19e826b066e 0x132c1fc83c50046 0x3241768025096e) (w 0x640ce80330f76 0x25b41e6833d066e 0x1174090812b0046 0x9425b84cb07f2))) (q (q (w 0x9dc4f48208802f 0x5c03b819d0066 0x4ac09087af079a 0x12dc26583f908ba) (w 0x5e4828023004a 0x5c41980ad0109 0x12e409b4017920a 0x18b42da845b08c2)) (q (w 0x1bfc00b800d079a 0x20cc0084019815a 0x6605680190047 0xd32012c83307ad) (w 0x2b401280190046 0x2b400a800b1376 0x174417e815e8033 0xc0c17c8a008047))))) (q (q (q (q (w 0x802012c95b13fe 0x362016c05f0b1e 0x140a018c09d120a 0x1eca019c1d70702) (w 0xba018c79d0062 0xb2017c781060e 0x7ac32e402d81a6 0x11b401640358cae)) (q (w 0x1361f184c6805b 0x4c00480311231 0x12342634009801e 0x4e20980b6801f) (w 0x261a018c1271265 0x241448c405180d2 0x1c1c00185f88103 0xf4c1e383cd0102))) (q (q (w 0xb8402840818012 0x21625b805280a3 0x110a029c4b300a5 0x3bc300408f81e2) (w 0x1b4300409781be 0xdc221407580ea 0x3440a4403782c2 0x1eaa053c05b03ae)) (q (w 0x12cc17340a980d2 0x23e1b4808e816f 0x2e621380e70881 0x8411e84d708a9) (w 0x1f440e8851f059a 0xdf408c84b112b6 0x2f648388068043 0x30610184910d55)))) (q (q (q (w 0xdf40e889b50ac6 0x170c28985b3111a 0x256c3e888530b8e 0x17e412b807100da) (w 0x54c22c805701c2 0x2212036c09d02aa 0xb0442981cd1356 0xa144ad87d10042)) (q (w 0x1bcc00e4021863e 0x158c364823d0bea 0x214c442837d0eb6 0xc7c01088d7138a) (w 0x40c0918779011a 0x21c42d9806d111a 0x10b447f89050b86 0x27407880e10bf2))) (q (q (w 0x1de401087ec803b 0xdc08e85370566 0x40c1da83490fb2 0x110c44681570092) (w 0x16742d9801d00da 0x21c440380ab0b36 0x241448385c70b86 0x30a00ec09d0f66)) (q (w 0x863f6842d120a 0x1f84010809d0fb9 0x16c2f840218fda 0x49c173403780c2) (w 0xfc415405b8b6a 0x9e404f8026807f 0x18603c832c804f 0x7da036c2410125))))))) (q (q (q (q (q (q (w 0x24e2da842b073e 0x27e39780cf0ea1 0x2ae39680010e5d 0x8aa05fc0bf0f9d) (w 0x33c4ec40c3860e 0x33e24c8128818b 0x6a02dc4bd00b5 0x6940b7401b8532)) (q (w 0xf616f803c81a3 0x14a011c3270045 0xb6c0e440538852 0x36624f811281ab) (w 0xb2020c5ad0081 0x11b4028402d85c2 0x36e2b6840880a3 0x29a054c51f0151))) (q (q (w 0x64c04440a7821a 0x1cec06987ec8113 0x39e005808081bb 0x3ae0d6803512ad) (w 0x13625c804d008d 0xa14160893f0549 0x3e25a800e81df 0x207a07ac8310da1)) (q (w 0xaa440382f113ae 0x1afc2c985fd06ca 0x34c3d989ef0d22 0x119c10040f788da) (w 0x1b0c05041018836 0x3dc0bb81b10d3a 0x374088810f0312 0x13441be883f0e76)))) (q (q (q (w 0x224c00d81bd0b5a 0x96c080401b8fa2 0x6c0a980c90eb6 0x61440f89ff05e2) (w 0x221442987d10f66 0x1cec08880bc8037 0x6e00d8863003a 0xbbc235801d0e75)) (q (w 0x14dc00d888c8143 0x171c289853b0a62 0x12a00dc8710fa2 0x6e438801b120e) (w 0x271411e81f11109 0x37620d87870d42 0x7a44468563117e 0x218c00d88710fa2))) (q (q (w 0xb1c04a89fc81ef 0xc4c01b81d7008a 0x164c0a683c312a6 0x19ac2fa87870e12) (w 0x1b24255808d095a 0x26c06d866d0d96 0x201c44284d103e2 0x224c2e389070a6e)) (q (w 0x20f435a867d107e 0x158c438851b06fa 0x1cec45f81e9111a 0x6c3e880f7003a) (w 0x235c05088528037 0x6e43887d10036 0x218c177856301b9 0x6c0818871003a))))) (q (q (q (q (w 0x7a444688d710a6 0xdc0d940458fa2 0x132c0a6840712a6 0x12b42fa87870e12) (w 0x19b4364809b0956 0x7c433e86b501b6 0x158c442883d09a2 0x11ac2e385130a6e)) (q (w 0x22341be80450e76 0x224c46b81e910a6 0x40c43887d1107e 0x223200dc9050036) (w 0x106c05180378162 0xfe44e5404588ce 0xc402d804d008e 0x2644ea82028063))) (q (q (w 0x201c01b805b83a2 0x149c03384ab120e 0xf8c4da8715098e 0xbbc00d801f0826) (w 0x214c00e88630836 0x302046c03110e2 0x201c0e8856306fa 0x22142548907111a)) (q (w 0x1c5424280670196 0x272c207819b136a 0x171c431808d0a26 0x7c4e88853003a) (w 0x101c01888710036 0x35c08b82a480cf 0x1fb417885b1050a 0x207c20b82690bee)))) (q (q (q (w 0x6c00f87b310a6 0xf241e7803110e2 0x3c43182ad0ebe 0x19c25a84c7090a) (w 0x48c3078020801f 0x22342b5815502e6 0x38c4da83b7110a 0x3c20a85c71356)) (q (w 0x2232007c0bd0036 0x26ac0718885027e 0x40c11b40678036 0x35c03382ef08ae) (w 0x6c0f787ed0b62 0x1214255803110e2 0x12743af849710c6 0x132c25a84bb1396))) (q (q (w 0x241c403800f099a 0x26ac06f862880cf 0x16a046c0830bf2 0x1c442982ef136a) (w 0x7c0f78057011a 0x218c20d84ab0036 0x12d425d89cb092e 0x21c400784cd0996)) (q (w 0x201c2e385130062 0x22342ce81c1120e 0x16e03385c30b66 0x15ac0aa81230bf1) (w 0x170c2ce81c100b6 0x26401b405b80ce 0x35c45e868f114a 0x1d7c24284ab0b62)))))) (q (q (q (q (q (w 0x21c4431841b093a 0x125c01882ef10a6 0x132c25a84bb1396 0x207a033c00f099a) (w 0x1ecc033802104d2 0x2bc0b5406780b6 0x19c4d580e300fe 0x132c266805b0762)) (q (w 0x2f2007c031001e 0x7c0aa81030076 0x26ac442800f0ef2 0xc600d80e3111a) (w 0x40c08c809310e1 0x17e405e888d0076 0x2214018807900e2 0x6c00f89ab01c6))) (q (q (w 0xc62e3800f0ef2 0x201c025831f0089 0x241443889070ef2 0x74431800f0036) (w 0x21c2007c03110a6 0x3c39d803d120a 0x1ca41cc40318036 0x26d4442851300c6)) (q (w 0x26fc4d585c70e2a 0xb0c18b82850042 0x1cec00f87b3058a 0x6c0e8881f001e) (w 0x221200fc03110a6 0x214c00d89ab0732 0x7c333823d0062 0x2dc4e880468037)))) (q (q (q (w 0x42443887790b6a 0x214c00d81030222 0xdc007873b0062 0x1a642c88992801f) (w 0x34c0d6802d00be 0x3c05e401b88da 0x109424686fc801f 0x107420f82ca803f)) (q (w 0x572016c433086a 0xd54219820107be 0x7bc0bf801a8063 0x1f7c0b3886e806f) (w 0xde4088871006e 0x1c1a010c0210fd5 0x8201dc48f0936 0xdc42a403d860e))) (q (q (w 0x14c0428010806f 0x3ac1fd8172808b 0xa1401a81748097 0x14e0e681f8806b) (w 0x15614282dd00a9 0x1d4202dc00f10f9 0x133202fc74f0002 0xe4a021c4990086)) (q (w 0x1cdc03d40638222 0x1ba033c411081a 0x44073400b8016 0xde01b886680df) (w 0x2a00ac01500dd 0x128400a400b8022 0x22b402840118926 0x52037c10905d2))))) (q (q (q (q (w 0x4422407b8822 0x1fe04e89051086 0x21646b800f801e 0xd9c29a80b50885) (w 0x24e00087d0811b 0x24c3e0809d0fa1 0x1c6a049c7c50576 0x2ca04ac35d0362)) (q (w 0xd9c04840998926 0x24e04987ce8123 0x8204dc2b30041 0xa6407e40a181e6) (w 0x2be0b480208147 0x1e0a059c90b0041 0xe9401040b58532 0x2f62788020816f))) (q (q (w 0x82060c0d10041 0xa6402c40cb82ce 0x96012802080b3 0x8205cc0b90041) (w 0x25c01040c38186 0x24614c80908043 0x25e43080b110b5 0x312024c0b50091)) (q (w 0x354082406580ca 0x13fa05ac2850586 0x18f415289350b06 0xbc418689b3013e) (w 0x4f419d833704d6 0x31605888690a3a 0xbc4186809f0331 0x9ac1378583067a)))) (q (q (q (w 0x8f44d984ff0066 0xc5c0fc86670bd6 0x4f4414886b018a 0x6a40e882dd050a) (w 0x21a42b1851d0356 0x2d2062c8710162 0x6a416e895d0632 0x27c15240b58356)) (q (w 0x2112068c2f1061a 0x7bc0ec80c51356 0x215404e8864818b 0x31643880c506ca) (w 0x121402089230ac9 0x1062ec85db0aa6 0xfc1bd803109bd 0x1994361815b0d2e))) (q (q (w 0x344297865d0cbe 0x134404a804105e2 0xa1409e886b06aa 0x11b42d8851b05ba) (w 0xc44e288668063 0x2114058886910aa 0x2d405440318b2e 0x195c32e88ab0bd6)) (q (w 0x20a443581d1018a 0xfe16e80b110d2 0x211401f89c50f85 0x146c2b1896b10ce) (w 0x2c44348935108a 0x26ac43340418cae 0x27446b8030812b 0x1e6406c809f0ea2)))))))) (q (q (q (q (q (q (w 0x2540204031827a 0x1f0c0e880c5006a 0x21c406c809f0062 0x2c4434813d0f32) (w 0x106432803185ba 0x219c01f85a90f85 0x364438403f8082 0x52020c7990ea2)) (q (w 0x1dba04ac19f0336 0x1ea04ec76d0002 0x198c161407b881a 0x2a6078899a813f) (w 0x26e2e1859d0135 0x7441428275013d 0x54c3fc809b0206 0x2114386851f019a))) (q (q (w 0x1e403a87c312b6 0x15c014802b00ee 0x1c058886910ca 0xbc43298870800f) (w 0xb0c3328917054a 0x170c3e1859703a2 0x2c44348799138a 0x28144384029850a)) (q (w 0x219c01a87c30057 0x2c443487990052 0xa62d880cd0ff2 0x2154014802b0115) (w 0x4ec06480f10042 0x11643fc81570206 0x143cc8811019a 0x3044384005800e)))) (q (q (q (w 0x1f0c4ad804a800f 0x6c40ae40218b5e 0xcc21c82a9029a 0x24d4478865b136e) (w 0xfcc04486210c46 0x91c14884850076 0x1c3419e82f112da 0x35c2b5807d040e)) (q (w 0x165c3b783550c02 0x281442a80490082 0x21c400e85c301b2 0xa1401080850ac6) (w 0x1e6443580070b5e 0x1405888691052 0x144c06687f910ce 0x1e43788110b8e))) (q (q (w 0x8c185827d12a9 0xfec10140218bee 0x199c48b85eb054a 0x1dbc18f81f90cca) (w 0x15ac02b80830042 0xa1406b85b10c02 0x36442a80410092 0x1674438801d0182)) (q (w 0x26ac2e1851303a2 0x1e6406685c70ff2 0x1c00280b110d2 0x20444ad87c310de) (w 0x164378007138a 0x3fc44b400790ca 0x1841e085350846 0x760048367067e))))) (q (q (q (q (w 0x225a010c3e3094d 0x19c01080910a6a 0x2419f8425003a 0x6dc1f2829c8043) (w 0x16941b3806b11da 0x23444b4023803a 0x86011802101da 0x108c003c003000d)) (q (w 0x23443d40218042 0x7403380210142 0x7619f8009084a 0x125c39b838f0029) (w 0x1c437e8367003e 0x74047833f0102 0x2944f188968043 0xd9c1d783f90022))) (q (q (w 0x4600e86fd07c6 0xef4011c53510f5 0x20401080710022 0xd9c00e808f067e) (w 0x4401183c08023 0xcfc04080710042 0x4600e808f06ce 0x760bd80630ff1)) (q (w 0x2e21384250015 0x440cd80990029 0x12008c9bb0932 0x4405d40058002) (w 0xc3974011800a 0x5c07c40118022 0x20cc00c40118022 0xc42e140199376)))) (q (q (q (w 0x39400880030043 0x6407280cb0032 0x170c00c80fe8047 0x8c24c80b30b2e) (w 0xa600f80588033 0x126404c807b0999 0x3a4051402b8046 0x109c03388af044e)) (q (w 0x7c47a80290b42 0x6401580090dfa 0x4409e80230932 0x8d407c80aa8023) (w 0x6400b80068033 0x1fc001803e800f 0x8d407280070022 0x1c4c24f80868033))) (q (q (w 0xdcc0c881950eba 0xf6c243882e803f 0xb415f87cb045a 0x22ac340835f06ca) (w 0x185430d891711ce 0x65c03280a70c2e 0xb7414282b9018e 0x8e28d80d30b62)) (q (w 0x103c2fb802712d9 0x24c0e880230e26 0x1d7400f8777140a 0x1ebc447807301b2) (w 0x12dc482886110a2 0xfcc1e280110032 0x21a200cc007046a 0x8e00080b1120a)))))) (q (q (q (q (q (w 0xc2c4b685e30901 0x12dc23285a10ca6 0x245c45580ee804f 0x40c02886170c2a) (w 0x16c416e8093004e 0x1ddc502800701a6 0x12dc2dc8395003e 0x1ebc441888b00e6)) (q (w 0x25c01180e510a2 0x1c11a80110032 0x24c3d780388033 0x6411a88610036) (w 0x1c16e801110a2 0x218403984b7003e 0x1c11a801101ca 0x448280208037))) (q (q (w 0x11ac1098006803f 0x241406c885500be 0x6c11a801f0f2a 0xc5c0c54023800e) (w 0x24c02a80530206 0x1e5404b876d140a 0x6c007801f0046 0x1c11a80110032)) (q (w 0x2b402c8042800f 0x3e0038011020e 0x214443088db06e5 0xfc400982548033) (w 0x176c2e780148027 0x15c10d80130ab2 0x213c18681470672 0x1c4c3ae84d304fe)))) (q (q (q (w 0x6540c880930cd2 0x42400c806f05d2 0x21843bb88db01a6 0x4415c8851118e) (w 0x241400782dd000e 0x2b402680148027 0x4e07c8013000e 0x2ac000802110dd)) (q (w 0x4c05d800f0026 0x24099400f801e 0x3c00b8005019e 0x1405d4013800e) (w 0x8ca00cc00f002e 0x2c13e870301c2 0xcbc20b806d002a 0x6402184cd0152))) (q (q (w 0x4c17e830d12da 0x3c00b8005019e 0x1e00880070012 0xbc05780a10175) (w 0x160038017000a 0xd22005c10701f5 0x27041f380b9008a 0x1684004800b1322)) (q (w 0x3ec24c80b30b2e 0x1ce2005c007007a 0xf404a400f80e6 0x222a009c0ad000e) (w 0x190c0e381d100ba 0x1d74389819704ea 0x117435d81030e72 0xff41fc8093017e))))) (q (q (q (w 0x3c0238025016e 0x140058007120a 0x12dc004849f0022 0x126c0568015009e) (w 0x3d411440098026 0x1c4c46f8191063e 0x1ce43ae877710a2 0xfe422e8103001e)) (q (w 0x14008895b0996 0x127c24289050016 0x2b400a804f096e 0x2dc00480130936) (w 0x1a44054009800e 0x2f4049895b063e 0x21a4008884508da 0x64415c801d0162))) (q (q (w 0x1405580d900be 0x1c07280c3013a 0x2c21680010f32 0x2dc049400f8012) (w 0x2ac422800f006e 0x2c21680010012 0x60088007000a 0x2194000800d0ff1)) (q (w 0x2012001c0031022 0x207444b8001001a 0x16482800190f6 0x4002800300b5) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h56 h59 h63 h64 h80 h92 h108 h120 h122
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u60 := (R u64 (R u63 (R u56 Z3269 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2306161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1013,(R u101 Z1995 101),Z3347⟩,⟨⟨Z187,Z4143,Z187,Z187⟩,(R Z1231 u120 120),(R u101 Z2317 101),Z3656⟩,⟨Z510,Z1536,(R Z2618 u59 59),Z3902⟩,⟨Z746,Z1775,(R u56 Z2882 56),Z3984⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u57 Z2080 57),Z3451⟩,⟨Z343,Z1309,Z2372,Z3721⟩,⟨Z542,(R u63 Z1573 63),(R u56 Z2659 56),Z3923⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R u121 Z2940 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4100 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R (R Z2166 u108 108) u122 122),Z3510⟩,⟨(R u65 Z437 65),(R Z1364 u59 59),Z2463,Z3784⟩,⟨Z586,(R u37 (R u1 Z1666 1) 37),(R Z2698 u120 120),Z3942⟩,⟨Z929,(R Z1870 u108 108),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4023⟩⟩,⟨⟨⟨Z156,(R Z4121 u60 60),Z156,Z156⟩,(R u85 Z1167 85),(R Z2220 u108 108),Z3570⟩,⟨Z489,Z1408,Z2563,Z3854⟩,⟨(R Z668 u69 69),Z1749,(R Z2803 u120 120),Z3963⟩,⟨Z969,(R u101 Z1932 101),(R u64 (R u63 Z3221 63) 64),(R Z4041 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4065 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1036 u92 92),(R u56 Z2027 56),Z3399⟩,⟨⟨Z262,Z4149,Z262,Z262⟩,(R u57 Z1245 57),Z2347,Z3665⟩,⟨Z518,Z1540,Z2642,Z3906⟩,⟨(R Z772 u80 80),Z1788,(R u57 Z2923 57),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u121 Z2102 121),Z3460⟩,⟨Z353,Z1313,Z2380,Z3737⟩,⟨Z546,Z1584,Z2675,Z3927⟩,⟨Z894,Z1842,(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2170,Z3517⟩,⟨Z459,Z1381,(R (R Z2485 u80 80) u128 128),Z3791⟩,⟨Z590,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3946 u32 32)⟩,⟨Z941,(R u101 Z1891 101),Z3105,Z4027⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,Z1180,Z2227,Z3578⟩,⟨Z496,(R u85 Z1481 85),Z2580,Z3875⟩,⟨Z679,Z1753,(R u63 (R u56 Z2814 56) 63),Z3967⟩,⟨Z983,(R u101 Z1937 101),Z3317,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4069 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),Z2048,Z3410⟩,⟨⟨(R Z296 u69 69),(R Z4157 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2359,Z3708⟩,⟨Z522,Z1545,Z2646,Z3911⟩,⟨Z778,Z1799,(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z2138,Z3465⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),(R u63 Z2401 63),Z3763⟩,⟨Z554,(R Z1605 u127 127),Z2682,(R Z3931 u48 48)⟩,⟨Z903,Z1854,(R u57 Z2956 57),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4111 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R Z2194 u59 59),Z3525⟩,⟨Z472,(R Z1389 u92 92),(R u57 Z2490 57),Z3827⟩,⟨(R (R Z613 u80 80) u108 108),Z1723,(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z945,(R u101 Z1896 101),(R u121 Z3138 121),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z176,(R Z4131 u62 62),Z176,Z176⟩,Z1194,(R u37 Z2278 37),Z3609⟩,⟨Z500,Z1500,(R Z2589 u122 122),Z3883⟩,⟨Z696,Z1760,(R (R Z2856 u120 120) u127 127),(R Z3972 u48 48)⟩,⟨Z992,(R u101 Z1941 101),Z3322,Z4051⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4073 u32 32),Z35,Z35⟩,(R u85 Z1060 85),Z2064,Z3434⟩,⟨Z308,Z1288,Z2367,Z3715⟩,⟨Z531,(R u63 Z1566 63),Z2651,Z3919⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u121 Z2936 121),Z3998⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u85 Z1106 85),Z2142,Z3501⟩,⟨Z406,Z1341,Z2415,Z3778⟩,⟨Z560,(R (R Z1656 u80 80) u128 128),Z2689,(R Z3937 u60 60)⟩,⟨Z924,(R Z1865 u108 108),(R u121 Z3039 121),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,(R u85 Z1157 85),Z2214,Z3564⟩,⟨Z479,Z1393,Z2541,Z3833⟩,⟨Z619,Z1728,Z2796,Z3955⟩,⟨Z957,Z1905,(R (R Z3206 u122 122) u128 128),Z4037⟩⟩,⟨⟨⟨Z182,(R Z4136 u48 48),Z182,Z182⟩,Z1216,(R u101 Z2304 101),Z3637⟩,⟨Z504,Z1527,Z2594,Z3895⟩,⟨(R Z721 u80 80),Z1770,(R u64 (R u56 Z2867 56) 64),(R Z3979 u62 62)⟩,⟨Z1003,(R u101 Z1985 101),Z3330,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1014,(R u101 Z1998 101),Z3351⟩,⟨⟨Z190,(R Z4145 u60 60),Z190,Z190⟩,Z1235,Z2325,Z3658⟩,⟨Z512,Z1537,(R Z2619 u59 59),(R Z3903 u32 32)⟩,⟨Z747,Z1782,(R u57 Z2916 57),Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u121 Z2093 121),Z3454⟩,⟨Z346,Z1310,Z2374,Z3722⟩,⟨Z543,(R Z1574 u32 32),(R u56 Z2660 56),Z3924⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R (R Z2167 u108 108) u122 122),Z3512⟩,⟨(R u65 Z441 65),(R Z1365 u59 59),(R (R Z2482 u108 108) u128 128),Z3786⟩,⟨Z587,(R u37 (R u1 Z1672 1) 37),(R Z2699 u120 120),Z3943⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4024⟩⟩,⟨⟨⟨Z158,(R Z4122 u62 62),Z158,Z158⟩,(R u85 Z1169 85),(R Z2221 u108 108),Z3572⟩,⟨Z491,(R u21 Z1449 21),Z2565,Z3861⟩,⟨(R Z669 u69 69),Z1750,(R u63 (R u56 Z2811 56) 63),Z3964⟩,⟨Z971,(R u101 Z1933 101),(R u63 Z3227 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4066 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1037 u92 92),(R u56 Z2030 56),Z3401⟩,⟨⟨Z267,(R Z4151 u60 60),Z267,Z267⟩,(R u57 Z1248 57),(R (R Z2353 u48 48) u62 62),Z3668⟩,⟨Z519,Z1541,Z2643,Z3907⟩,⟨(R Z773 u80 80),Z1796,(R u57 Z2924 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u121 Z2106 121),Z3462⟩,⟨Z379,Z1314,Z2382,Z3742⟩,⟨Z547,Z1585,Z2676,Z3928⟩,⟨Z897,Z1843,(R (R u121 Z2945 121) u122 122),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4107,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2179,Z3519⟩,⟨Z465,Z1386,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3792⟩,⟨Z591,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3947⟩,⟨Z942,(R u101 Z1892 101),(R u63 (R u57 Z3117 57) 63),Z4028⟩⟩,⟨⟨⟨Z163,Z4127,Z163,Z163⟩,Z1182,Z2232,Z3579⟩,⟨Z497,(R u85 Z1487 85),Z2583,Z3880⟩,⟨Z681,Z1754,(R u63 (R u56 Z2815 56) 63),Z3969⟩,⟨Z984,(R u101 Z1938 101),Z3318,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4070 u32 32) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),Z2052,Z3412⟩,⟨⟨(R Z298 u69 69),(R Z4158 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),Z2361,Z3710⟩,⟨Z528,Z1546,Z2647,(R Z3915 u60 60)⟩,⟨Z779,Z1800,(R u57 Z2928 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z2139,Z3467⟩,⟨(R Z403 u80 80),(R (R Z1338 u92 92) u122 122),Z2409,Z3774⟩,⟨Z555,(R (R Z1653 u80 80) u92 92),Z2683,Z3932⟩,⟨Z906,Z1856,(R u121 Z3027 121),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),(R Z2195 u59 59),Z3530⟩,⟨Z475,(R Z1390 u92 92),Z2511,Z3829⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1724,Z2753,(R Z3952 u48 48)⟩,⟨Z946,(R u101 Z1898 101),(R Z3155 u127 127),Z4034⟩⟩,⟨⟨⟨Z177,(R Z4133 u48 48),Z177,Z177⟩,(R u56 Z1195 56),(R u37 Z2284 37),Z3620⟩,⟨Z501,Z1506,(R Z2591 u122 122),Z3884⟩,⟨Z697,Z1761,(R u64 (R u56 Z2861 56) 64),Z3973⟩,⟨Z994,Z1958,Z3325,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4074 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u57 Z2067 57),Z3436⟩,⟨Z332,Z1296,Z2369,Z3716⟩,⟨Z532,(R u63 Z1569 63),(R u56 Z2653 56),Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,(R u121 Z2937 121),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4097 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),Z2143,Z3505⟩,⟨(R u1 Z408 1),Z1349,Z2417,Z3780⟩,⟨Z564,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2693,(R Z3938 u62 62)⟩,⟨Z925,(R Z1866 u108 108),(R u121 Z3040 121),Z4020⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,(R u85 Z1158 85),(R Z2217 u108 108),Z3566⟩,⟨Z480,Z1396,Z2551,Z3835⟩,⟨Z621,Z1729,Z2797,Z3956⟩,⟨Z959,(R u37 Z1910 37),(R (R Z3207 u122 122) u128 128),Z4038⟩⟩,⟨⟨⟨Z183,(R (R Z4138 u48 48) u60 60),Z183,Z183⟩,Z1219,(R u101 Z2311 101),Z3645⟩,⟨Z505,Z1529,Z2598,Z3899⟩,⟨(R Z723 u80 80),Z1771,(R u64 (R u56 Z2874 56) 64),Z3981⟩,⟨Z1007,(R u101 Z1986 101),Z3337,(R Z4056 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1015,(R u101 Z1999 101),Z3372⟩,⟨⟨Z258,(R Z4146 u62 62),Z258,Z258⟩,(R u57 Z1239 57),Z2329,Z3660⟩,⟨Z515,Z1538,(R Z2620 u59 59),Z3904⟩,⟨Z749,Z1783,(R u57 Z2917 57),Z3986⟩⟩,⟨⟨⟨Z61,Z4081,Z61,Z61⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3456⟩,⟨(R Z349 u69 69),Z1311,Z2375,Z3724⟩,⟨Z544,Z1580,Z2663,(R Z3925 u32 32)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1839,(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨Z113,Z4104,Z113,Z113⟩,(R u85 Z1112 85),(R Z2168 u122 122),Z3514⟩,⟨(R u65 Z443 65),(R Z1366 u59 59),(R (R Z2483 u80 80) u108 108),Z3787⟩,⟨Z588,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z932,(R u101 Z1889 101),(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z159,(R Z4124 u48 48),Z159,Z159⟩,(R u85 Z1170 85),Z2222,Z3574⟩,⟨Z492,Z1470,Z2567,Z3866⟩,⟨(R Z670 u69 69),Z1751,(R u56 Z2812 56),Z3965⟩,⟨Z980,(R u101 Z1934 101),(R u63 Z3231 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4067 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),Z2042,Z3403⟩,⟨⟨(R Z270 u5 5),(R Z4152 u62 62),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1251 57),Z2356,Z3670⟩,⟨Z520,Z1542,Z2644,Z3908⟩,⟨(R Z774 u80 80),Z1797,(R u57 Z2925 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4085 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),Z2117,Z3463⟩,⟨(R Z400 u80 80),Z1331,(R u63 Z2394 63),Z3746⟩,⟨Z548,Z1587,Z2677,Z3929⟩,⟨Z898,Z1844,(R u57 Z2954 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R Z2191 u59 59),Z3521⟩,⟨Z469,Z1387,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3823⟩,⟨Z593,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3949⟩,⟨Z943,(R u101 Z1894 101),(R u63 (R u57 Z3118 57) 63),Z4029⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,Z1188,Z2238,Z3594⟩,⟨Z498,(R u85 Z1488 85),Z2586,Z3881⟩,⟨Z687,Z1755,(R u63 Z2823 63),Z3970⟩,⟨Z985,(R u101 Z1939 101),Z3319,(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4071 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),Z2055,Z3432⟩,⟨⟨Z300,(R Z4159 u62 62),Z300,Z300⟩,(R u121 Z1274 121),Z2365,Z3712⟩,⟨Z529,Z1551,(R u56 Z2648 56),(R Z3916 u62 62)⟩,⟨Z782,Z1808,(R (R u57 Z2929 57) u59 59),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4089,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),Z2140,Z3488⟩,⟨(R Z404 u80 80),(R Z1339 u122 122),Z2412,Z3775⟩,⟨Z558,(R (R Z1654 u92 92) u128 128),Z2687,Z3933⟩,⟨Z920,Z1860,(R u121 Z3028 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,(R Z2196 u59 59),Z3539⟩,⟨Z476,(R Z1391 u92 92),(R u121 Z2516 121),Z3830⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1726,(R u56 Z2765 56),Z3953⟩,⟨Z954,(R u101 Z1901 101),Z3204,(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z178,(R Z4134 u48 48),Z178,Z178⟩,(R u56 Z1201 56),(R u37 Z2287 37),Z3632⟩,⟨Z502,Z1517,(R Z2592 u122 122),Z3885⟩,⟨Z715,Z1763,(R u56 Z2862 56),Z3974⟩,⟨Z995,(R u37 Z1960 37),Z3327,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4076 u32 32) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u57 Z2070 57),Z3437⟩,⟨Z333,Z1299,Z2370,Z3718⟩,⟨Z539,(R u63 Z1571 63),(R u56 Z2654 56),Z3921⟩,⟨(R u21 (R u1 Z847 1) 21),Z1815,(R u121 Z2938 121),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4098 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1108 85),Z2161,Z3508⟩,⟨Z429,Z1358,Z2421,Z3782⟩,⟨Z565,(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z2695 u120 120),Z3940⟩,⟨Z926,(R Z1868 u108 108),(R u121 Z3041 121),Z4021⟩⟩,⟨⟨⟨Z153,Z4118,Z153,Z153⟩,(R u85 Z1159 85),(R Z2218 u108 108),Z3568⟩,⟨Z486,Z1397,Z2557,Z3840⟩,⟨Z622,Z1732,Z2799,(R Z3958 u60 60)⟩,⟨Z962,(R u37 Z1911 37),(R (R Z3210 u122 122) u128 128),Z4039⟩⟩,⟨⟨⟨Z184,(R (R Z4139 u48 48) u62 62),Z184,Z184⟩,Z1222,(R u101 Z2313 101),Z3652⟩,⟨Z506,Z1530,(R Z2615 u59 59),Z3900⟩,⟨Z724,Z1773,(R u56 Z2875 56),Z3982⟩,⟨Z1011,(R u101 Z1987 101),Z3339,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4063 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z2011,Z3394⟩,⟨⟨Z261,Z4148,Z261,Z261⟩,(R u57 Z1242 57),Z2336,Z3661⟩,⟨Z516,Z1539,Z2641,Z3905⟩,⟨Z768,Z1785,(R u57 Z2918 57),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u121 Z2100 121),Z3458⟩,⟨(R Z352 u69 69),Z1312,Z2379,Z3733⟩,⟨Z545,Z1582,(R u56 Z2666 56),Z3926⟩,⟨Z883,Z1841,(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4105 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R (R Z2169 u108 108) u122 122),Z3515⟩,⟨(R u65 Z450 65),(R Z1367 u59 59),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3789⟩,⟨Z589,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z936,(R u101 Z1890 101),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4026⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R u85 Z1171 85),Z2225,Z3577⟩,⟨Z495,(R u85 Z1475 85),Z2579,Z3868⟩,⟨Z671,Z1752,(R u56 Z2813 56),(R Z3966 u32 32)⟩,⟨Z981,(R u101 Z1936 101),(R u63 (R Z3237 u59 59) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u92 92),Z2046,Z3405⟩,⟨⟨Z289,(R Z4156 u60 60),Z289,Z289⟩,(R u121 Z1265 121),Z2358,Z3707⟩,⟨Z521,Z1544,Z2645,(R Z3909 u48 48)⟩,⟨(R Z775 u80 80),Z1798,(R u57 Z2926 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4086 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),Z2133,Z3464⟩,⟨(R Z401 u80 80),(R (R Z1336 u92 92) u122 122),(R u63 Z2399 63),Z3756⟩,⟨Z550,Z1596,Z2681,Z3930⟩,⟨Z901,Z1850,(R u57 Z2955 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R Z2193 u59 59),Z3524⟩,⟨Z471,(R Z1388 u92 92),Z2488,Z3826⟩,⟨(R (R Z612 u80 80) u92 92),Z1712,(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z3137 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z175,(R Z4130 u60 60),Z175,Z175⟩,(R u56 Z1189 56),Z2276,Z3598⟩,⟨Z499,Z1496,(R Z2588 u122 122),Z3882⟩,⟨Z694,Z1758,Z2851,Z3971⟩,⟨Z989,(R u101 Z1940 101),Z3321,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4072 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2060 u120 120),Z3433⟩,⟨⟨Z305,(R (R Z4165 u60 60) u62 62),Z305,Z305⟩,(R u121 Z1277 121),Z2366,Z3713⟩,⟨Z530,Z1553,Z2650,Z3918⟩,⟨Z788,Z1810,(R u121 Z2935 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2141,Z3500⟩,⟨(R Z405 u80 80),(R (R Z1340 u92 92) u122 122),Z2413,Z3776⟩,⟨Z559,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2688,Z3935⟩,⟨Z922,Z1863,(R u121 Z3029 121),Z4018⟩⟩,⟨⟨⟨Z141,(R Z4115 u48 48),Z141,Z141⟩,(R u85 Z1156 85),Z2211,Z3563⟩,⟨Z478,(R Z1392 u92 92),Z2537,Z3832⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1727,(R u56 Z2766 56),Z3954⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R (R Z3205 u122 122) u128 128),Z4036⟩⟩,⟨⟨⟨Z181,(R Z4135 u48 48),Z181,Z181⟩,Z1213,Z2299,Z3635⟩,⟨Z503,(R (R Z1524 u32 32) u62 62),(R Z2593 u122 122),Z3886⟩,⟨Z716,Z1765,(R u56 Z2863 56),(R Z3978 u60 60)⟩,⟨Z997,(R u37 Z1969 37),Z3328,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4077 u32 32) u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3439⟩,⟨Z334,Z1302,Z2371,Z3719⟩,⟨Z541,(R u63 Z1572 63),Z2657,Z3922⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4099 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R (R Z2164 u108 108) u122 122),Z3509⟩,⟨(R u65 Z434 65),(R Z1363 u59 59),(R Z2434 u127 127),Z3783⟩,⟨Z573,Z1659,(R Z2696 u120 120),Z3941⟩,⟨Z927,(R Z1869 u108 108),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4022⟩⟩,⟨⟨⟨Z154,Z4119,Z154,Z154⟩,(R u85 Z1166 85),(R Z2219 u108 108),Z3569⟩,⟨Z488,Z1402,Z2562,Z3841⟩,⟨Z656,Z1735,(R Z2802 u120 120),(R Z3959 u62 62)⟩,⟨Z968,(R u37 Z1913 37),(R u64 (R u63 Z3220 63) 64),Z4040⟩⟩,⟨⟨⟨Z185,Z4141,Z185,Z185⟩,Z1225,(R u101 Z2316 101),Z3653⟩,⟨Z507,Z1533,(R Z2616 u59 59),Z3901⟩,⟨Z735,Z1774,(R u64 (R u56 Z2879 56) 64),Z3983⟩,⟨Z1012,(R u101 Z1988 101),Z3341,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
