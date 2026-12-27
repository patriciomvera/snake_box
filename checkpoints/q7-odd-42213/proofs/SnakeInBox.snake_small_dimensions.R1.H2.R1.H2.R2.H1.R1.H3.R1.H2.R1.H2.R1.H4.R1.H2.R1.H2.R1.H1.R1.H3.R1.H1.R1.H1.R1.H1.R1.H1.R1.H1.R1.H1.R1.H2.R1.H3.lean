import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2728200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (lf 53328528777233) (lf 68723570745373) (lf 436900846807679008)) (node (node (lf 9887797121270329483268) (lf 92368640737296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 35738289045536) (lf 16980484301)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 26941189333009) (lf 14966972615) (lf 16577781975)) (node (lf 828750302635262088) (lf 101717107859607) (lf 1810525) (lf 3260675))) (node (node (node (lf 2508919334607006007301) (lf 3211591) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106113677893785) (lf 139100905906333) (lf 128108474179749)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 6789194545579406164104) (lf 56630687883271) (lf 16040911023)) (node (node (lf 47830836387863) (lf 1753174) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 1728595) (lf 16846119099)) (node (lf 51129237020685) (lf 136901614297257) (lf 16980386013) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3162451) (lf 4764917767) (lf 4764917767)) (lf 10773348923201055662084) (lf 34638307647519) (lf 127008828350631)) (node (node (lf 7674638256168252850312) (lf 139648446742556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 1794253) (lf 958515)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 47834326425623) (lf 2089087)) (node (lf 52229017165847) (lf 1531963) (lf 69825498701855) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 3244397) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 140200686117023) (lf 16712016103)) (node (node (lf 1220629) (lf 1376296) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 15906611405) (lf 1859763)) (node (lf 13745439023113) (lf 103915996995749) (lf 6376104027) (lf 2072825)) (node (lf 8191210140627843104910) (lf 1548349) (lf 122610245099679) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 106115557187741) (lf 6913040483)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981531652230) (lf 12953575585) (lf 130307497500845)) (node (node (lf 10268876933) (lf 126456051843126) (lf 10268876933) (lf 10268876933)) (lf 35737416605713) (lf 16040714383) (lf 136905708339384)) (node (lf 10404369013426501148690) (lf 9076653869361651925142) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 123705863905425) (lf 35738356244535) (lf 1044961022799544484)) (node (node (lf 113810124972175) (lf 86871887822876) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034123400) (lf 127008023109831) (lf 140203773452495)) (node (node (lf 30238650327059) (lf 2031736) (lf 30238650327059) (lf 30238650327059)) (lf 11879653521) (lf 1761491) (lf 68727731888189)) (node (lf 103914386186381) (lf 136902151184565) (lf 14832738461) (lf 3326223))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 96111964126363120197550110) (lf 8781695141208057757862)) (node (node (lf 1812111379) (lf 105563719991326) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 5436448837) (lf 811091)) (node (node (lf 118209782161559) (lf 139653278580836) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 396364601467912214) (lf 69827176546366)) (node (lf 3468267126628559306774) (lf 8254890043) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 92918464454791) (lf 3162479) (lf 92918464454791) (lf 92918464454791)) (lf 56628540203047) (lf 105015642808479) (lf 15638241449)) (node (node (lf 15944596496389) (lf 138549740404776) (lf 15944596496389) (lf 15944596496389)) (lf 4228243471) (lf 6376005711) (lf 8121131109)) (node (lf 396330512580509704) (lf 846777897163571348) (lf 6376087579) (lf 2072769)) (node (lf 18144022470681) (lf 33539064504349) (lf 140202699579551) (lf 3244337)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 106113677910173) (lf 106115557138605) (lf 59930430972003)) (node (node (lf 112711552966797) (lf 86871619387416) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 1613893) (lf 69826438291503)) (node (node (lf 12147990677) (lf 1572928) (lf 12147990677) (lf 12147990677)) (lf 106114751783081) (lf 53331750395921) (lf 8389615675)) (node (lf 981886983952629915) (lf 106115288719541) (lf 12839366271999406604316) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 35738356211743) (lf 61029942616135)) (node (node (lf 927837190414786694) (lf 105563585773596) (lf 927837190414786694) (lf 927837190414786694)) (lf 163831125229612) (lf 126458200178887) (lf 1958097)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 14430134419) (lf 563017031415988284)) (node (lf 8117288054694580748428) (lf 106115288604825) (lf 53332690034775) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 96114251527134608588390430) (lf 1908841)) (node (node (lf 5570224147) (lf 125354929586206) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 6241755205) (lf 2056439)) (node (node (lf 100615985488007) (lf 139654620758136) (lf 100615985488007) (lf 100615985488007)) (lf 33538661720085) (lf 1108007568553951382) (lf 9408965512754617893054)) (node (lf 122606352326811) (lf 12819341499) (lf 105785658223678075989245982) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (lf 10847144912193109417990) (lf 9371810785588751483038) (lf 1941613)) (node (node (lf 10182728842672787832836) (lf 1474612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819243183) (lf 7449731143) (lf 7852564533)) (node (lf 88520954929289) (lf 1499191) (lf 16846135515) (lf 16711950529)) (node (lf 35736342749209) (lf 35738221977629) (lf 1843297) (lf 3162419)))) (node (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (lf 123705863954585) (lf 139101174472861) (lf 4280131071041755430980)) (node (node (lf 9961448981879765196806) (lf 105563317338136) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 468396903785332744) (lf 15369543813) (lf 1648378493358686254)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 14027448465) (lf 16980599003)) (node (lf 33537319477275) (lf 106115288719529) (lf 16980353243) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (lf 55528894308389) (lf 69823350956063) (lf 495453140528414790)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12483674284) (lf 745549) (lf 1908913)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 11289668611578937106450) (lf 14094467220) (lf 16980484317)) (node (lf 8117414157133615890572) (lf 9150449853405433594024) (lf 69825498701911) (lf 3277079))) (node (node (node (lf 13745036271623) (lf 3293535) (lf 13745036271623) (lf 13745036271623)) (lf 1026915284316102788) (lf 106115691372719) (lf 66527500738601)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 14027432133) (lf 2056419)) (node (lf 6715326495144419672198) (lf 522446697188851732) (lf 66526963769431) (lf 2089209)) (node (lf 122606218076303) (lf 16845889723) (lf 140202833862871) (lf 3162411))) (node (node (node (lf 756688309476966532) (lf 3219847) (lf 756688309476966532) (lf 756688309476966532)) (lf 100616656707719) (lf 35738356162593) (lf 1639378441399271468)) (node (node (lf 10268876947) (lf 126455917625396) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 4058707078566841466894) (lf 16712130743)) (node (lf 720660063086346376) (lf 34088551858214) (lf 14967070875) (lf 3187075)) (node (lf 53330676293663) (lf 68723839311901) (lf 53332555735073) (lf 3309875))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 155653) (lf 155653)) (lf 53330676293661) (lf 95507501207548606221221916) (lf 436899747296051232)) (node (node (lf 9887797121271134814221) (lf 100065222246416) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005875298439) (lf 35738154827808) (lf 16980484269)) (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 16040714439) (lf 16577781943)) (node (lf 32437673631771) (lf 105015642742935) (lf 68725987057755) (lf 3285391))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 9298023808194401632412) (lf 130307497435301)) (node (node (lf 96216999387271) (lf 126454038577176) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034123428) (lf 1468220762757849094) (lf 17114718415)) (node (node (lf 30238247673863) (lf 1835104) (lf 30238247673863) (lf 30238247673863)) (lf 12953460909) (lf 6107619411) (lf 1144052860663316666)) (node (lf 3394345040695296950284) (lf 136901614297241) (lf 15101304989) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3227987) (lf 4765048839) (lf 4765048839)) (lf 10773348927599370608644) (lf 69823216672815) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 92369580261406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 1794255) (lf 1007715)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 52232641372183) (lf 69827243663423)) (node (lf 52231030431767) (lf 4228358203) (lf 69825364451415) (lf 3277083))) (node (node (node (lf 22541666230281) (lf 3260781) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546759) (lf 105015911309471) (lf 15638257833)) (node (node (lf 15944596496403) (lf 117659019165736) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 8707854109071898083468) (lf 1728691)) (node (lf 18143619768329) (lf 103916265447589) (lf 6241869907) (lf 16980582625)) (node (lf 8191210140627843072142) (lf 35738222026805) (lf 140202699612319) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 103916399665309) (lf 15504023779)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 12953559225) (lf 1135037413527748780)) (node (node (lf 12147957909) (lf 136351656640566) (lf 12147957909) (lf 12147957909)) (lf 35737416572945) (lf 8781650092566125265038) (lf 2056315)) (node (lf 87421711769747) (lf 9076626847213796245654) (lf 53332555702301) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (lf 123708011454617) (lf 35738356244511) (lf 1062975421309026468)) (node (node (lf 96217938911367) (lf 92369446043676) (lf 96217938911367) (lf 96217938911367)) (lf 8560118009301034107016) (lf 118211393151111) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 2064508) (lf 47832446984211) (lf 47832446984211)) (lf 12953460881) (lf 1794259) (lf 68726792364093)) (node (lf 121506572230797) (lf 101716973658265) (lf 16980353181) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 96114251527134608856891438) (lf 9076843046387410583718)) (node (node (lf 5570207763) (lf 1294366) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 6241787981) (lf 811059)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834789) (lf 423386749323493398) (lf 69827176415294)) (node (lf 3468267126628559306766) (lf 4228341811) (lf 69825364418591) (lf 3309861))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (lf 56628540137479) (lf 140200551833775) (lf 136904835899561)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 7449747535) (lf 8121131061)) (node (lf 396334361072549896) (lf 828761849185206420) (lf 4501428942933745877018) (lf 16980385985)) (node (lf 35736342749213) (lf 68723570860085) (lf 140202699514015) (lf 3260721)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (lf 123705863954589) (lf 106115557138589) (lf 59930162520133)) (node (node (lf 918828891648401540) (lf 92369177608216) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786647049) (lf 178125984538628) (lf 69826438094895)) (node (node (lf 12147925125) (lf 117660629778496) (lf 12147925125) (lf 12147925125)) (lf 97318524493969) (lf 1513254010252525584) (lf 8523833435)) (node (lf 981886983818403986) (lf 101717107974313) (lf 12839492372788972978204) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 69823350956087) (lf 61029808365639)) (node (node (lf 927837191354310790) (lf 1277980) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 117661570228358) (lf 1941737)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 14698569875) (lf 563017030879117372)) (node (lf 8117414157133615939732) (lf 136902151184553) (lf 69825498701915) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 96114251522628260181950494) (lf 66527500755045)) (node (node (lf 3025491222364862709779) (lf 126454441230366) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906349229) (lf 7315497029) (lf 2023651)) (node (node (lf 118208171532423) (lf 139654889193596) (lf 118208171532423) (lf 118208171532423)) (lf 270245118056103956) (lf 1108003719927611542) (lf 17114833145)) (node (lf 122608365609119) (lf 12685107355) (lf 123710025195735) (lf 3260711))) (node (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 1581121) (lf 68726792429645)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 5302181903) (lf 17114800375)) (node (lf 101715631349911) (lf 34638307680279) (lf 14832853147) (lf 1843393)) (node (lf 53328528793625) (lf 68723839311925) (lf 53332690051153) (lf 3195187)))) (node (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (lf 106113677910161) (lf 103915996946589) (lf 4280131071041755430948)) (node (node (lf 9961593097067841052678) (lf 1245208) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 468400752277372936) (lf 125358017388676) (lf 1648386740299874350)) (node (node (lf 47830433718291) (lf 136352327729216) (lf 47830433718291) (lf 47830433718291)) (lf 11879702673) (lf 123709085556881) (lf 16980598971)) (node (lf 51129505521685) (lf 106115288719513) (lf 14832853149) (lf 3260685))) (node (node (node (lf 4764803079) (lf 3260753) (lf 4764803079) (lf 4764803079)) (lf 55528088969221) (lf 34638576148511) (lf 495453140528414758)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 745551) (lf 1071986469257216176)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 120960373522580) (lf 16980484285)) (node (lf 1302559) (lf 9150418326558640242840) (lf 53332690001951) (lf 3293463))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (lf 1026919682631049348) (lf 106115691372703) (lf 15638257893)) (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 14832738501) (lf 2056403)) (node (lf 7895918115861830975622) (lf 522450545680875540) (lf 53332287348761) (lf 17114800321)) (node (lf 7010483411371519295630) (lf 12550824091) (lf 123710025162911) (lf 3195179))) (node (node (node (lf 756688309946753158) (lf 83572547584016) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875314855) (lf 35738221944865) (lf 16980484325)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715618958) (lf 14027448519) (lf 17114783975)) (node (lf 828750302635278484) (lf 34088551858198) (lf 14698569883) (lf 3195139)) (node (lf 35736342732825) (lf 33538661785629) (lf 436900847076180048) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3162431) (lf 155655) (lf 155655)) (lf 35736342700049) (lf 95509714816837451367415836) (lf 1013431976714698912)) (node (node (lf 9887797121271134789636) (lf 105562780467216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 819750800968704134) (lf 12953575613) (lf 15906480301)) (node (node (lf 10537345173) (lf 117659958689846) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 13893165199) (lf 16577650871)) (node (lf 10404368998033204142098) (lf 7010591510958326464662) (lf 53332555816989) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 9298010295745849426076) (lf 1062977070778040516)) (node (node (lf 113809185431687) (lf 136349643374616) (lf 113809185431687) (lf 113809185431687)) (lf 8560081976655523119240) (lf 1468229558850871302) (lf 17114718383)) (node (node (lf 47830433718279) (lf 1867876) (lf 47830433718279) (lf 47830433718279)) (lf 11879686289) (lf 5839151123) (lf 2072701)) (node (lf 3394471143134332092428) (lf 106115288703145) (lf 123709890863261) (lf 3260687))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 69823216672799) (lf 9076870068535266394310)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 14631420108) (lf 1007699)) (node (node (lf 100615582834823) (lf 136354743648356) (lf 100615582834823) (lf 100615582834823)) (lf 12550824083) (lf 423386749323591750) (lf 69826438225983)) (node (lf 2287540397372235497486) (lf 4094124083) (lf 52232909938719) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628540153895) (lf 140200551866551) (lf 136904835915945)) (node (node (lf 29138736029715) (lf 123156577386536) (lf 29138736029715) (lf 29138736029715)) (lf 3154436111) (lf 1695823) (lf 1126035161941164210)) (node (lf 18143619751945) (lf 101716973625493) (lf 8255152219) (lf 16980582593)) (node (lf 8191210140077751713934) (lf 35738222026781) (lf 140202699579599) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 139100906021045) (lf 15436906723)) (node (node (lf 112711552868493) (lf 139647641436176) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663461) (lf 12953559201) (lf 1957999)) (node (node (lf 99516339626117) (lf 138550679928886) (lf 99516339626117) (lf 99516339626117)) (lf 11215841098488869093392) (lf 1712209) (lf 8523849851)) (node (lf 102815008792731) (lf 9076653869361651826838) (lf 68725987057693) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 69823350956091) (lf 1062977070777794724)) (node (node (lf 113810124955783) (lf 98966515908636) (lf 113810124955783) (lf 113810124955783)) (lf 483373) (lf 127007486173319) (lf 140203773255855)) (node (node (lf 30238650327047) (lf 2080894) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 1728659) (lf 563017031416119388)) (node (lf 121508719763613) (lf 136901614280873) (lf 9298167940976811278492) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 96114251527134608856891422) (lf 9076870068535266164902)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 7315529805) (lf 679987)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 1108007568553951430) (lf 69826371108926)) (node (lf 3468267126628559273998) (lf 4228341787) (lf 69825364353055) (lf 3162407))) (node (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012546469894) (lf 140200551833759) (lf 16712016041)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 4058562945784431820814) (lf 5436465167) (lf 8389566565)) (node (lf 396334361072533512) (lf 846776247694688404) (lf 14967087323) (lf 2040033)) (node (lf 53328528793629) (lf 68723570860061) (lf 9371954918371161194702) (lf 3309873)))) (node (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (lf 88521357598865) (lf 139101174472885) (lf 59930162520101)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 216195324652584968) (lf 15369609413) (lf 1648386740300070990)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 15101206735) (lf 8523833403)) (node (lf 981886983952621714) (lf 101717107974297) (lf 15101305051) (lf 3326217))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (lf 55528357437477) (lf 35738356146207) (lf 61029808365607)) (node (node (lf 1771031555610981269512) (lf 117658213859356) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1532077) (lf 126457663250566) (lf 1941681)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 14765670596) (lf 563013732344234044)) (node (lf 8117414157133615939724) (lf 136902151184537) (lf 53332690034719) (lf 3211543))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229436549) (lf 106115691405495) (lf 57731273498665)) (node (node (lf 10134659219) (lf 136350046027806) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 7315628109) (lf 2023635)) (node (lf 118209782210711) (lf 522450545680990244) (lf 1108007568553853078) (lf 2089213)) (node (lf 87421577519247) (lf 16845873339) (lf 123710025195679) (lf 3309863))) (node (node (node (lf 684626317392527492) (lf 3252619) (lf 684626317392527492) (lf 684626317392527492)) (lf 96218610196615) (lf 35738356260913) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 7449862223) (lf 16712130791)) (node (lf 101715094462601) (lf 30239992635415) (lf 14967070931) (lf 1144052860462039232)) (node (lf 35736342749201) (lf 35738221912093) (lf 53332690051105) (lf 3227955)))) (node (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (lf 123705863954577) (lf 139100905971885) (lf 4280113054993776934948)) (node (node (lf 9961593105863934074886) (lf 117657945423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 468400752277356552) (lf 1630279) (lf 17114718439)) (node (node (lf 17044108140551) (lf 138551351017536) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766697) (lf 14027432081) (lf 17114816731)) (node (lf 51131384602653) (lf 136902151184567) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1543626759) (lf 3293521) (lf 1543626759) (lf 1543626759)) (lf 55528894341157) (lf 69823216705591) (lf 468430992672604198)) (node (node (lf 7674638247921714299016) (lf 136349911810076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703013) (lf 181425459019852) (lf 1007733)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 14765555860) (lf 16980353213)) (node (lf 52229017165851) (lf 9150449853405433495704) (lf 69825498701903) (lf 3326231))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 22541666164743) (lf 22541666164743)) (lf 1368103) (lf 140200686117047) (lf 136904835916005)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 15906480325) (lf 2056371)) (node (lf 1253401) (lf 103916265447603) (lf 66526426882073) (lf 2089185)) (node (lf 8191075032088930599054) (lf 16845856923) (lf 123710025097375) (lf 3244331))) (node (node (node (lf 756688309946753156) (lf 85771570872336) (lf 756688309946753156) (lf 756688309946753156)) (lf 127004935774343) (lf 35738289143856) (lf 15906676941)) (node (node (lf 10537312403) (lf 138550545711156) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 14966989007) (lf 17114783959)) (node (lf 828746454143238280) (lf 30239925518358) (lf 16846119067) (lf 3227907)) (node (lf 53328528777241) (lf 68723570810925) (lf 436900847076180000) (lf 3195197))))) (node (node (node (node (node (lf 141838207991812) (lf 3211583) (lf 141838207991812) (lf 141838207991812)) (lf 53328528744465) (lf 106115557187765) (lf 1859683)) (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487942) (lf 12953575601) (lf 139104127590573)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 14966972559) (lf 2039929)) (node (lf 10404369013426366930962) (lf 9076653869361651925158) (lf 68725718605853) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (lf 106113677861009) (lf 1564735) (lf 1062977070778040484)) (node (node (lf 96217938927759) (lf 139648178307096) (lf 96217938927759) (lf 96217938927759)) (lf 8560118005452542083208) (lf 1468229559387742214) (lf 16040714415)) (node (node (lf 47832447000599) (lf 1884262) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 1522266157846519826) (lf 68727732019293)) (node (lf 86322065875085) (lf 106115288703129) (lf 16980353229) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3342675) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 69823216607263) (lf 9076870068535266394278)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 1679437) (lf 1007667)) (node (node (lf 118207768879239) (lf 138553766936676) (lf 118207768879239) (lf 118207768879239)) (lf 837769598330101906) (lf 423386749323591702) (lf 69827176546398)) (node (lf 3468132018089646800910) (lf 4094124059) (lf 69825364451359) (lf 3195173))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (lf 56627600613383) (lf 140200551866527) (lf 16712016101)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 5436465223) (lf 8389599349)) (node (lf 396334361072549908) (lf 846777897163571364) (lf 6376087635) (lf 2072801)) (node (lf 1318945) (lf 68723839311931) (lf 122609976598687) (lf 3211569)))) (node (node (node (node (lf 9798992004) (lf 3326271) (lf 9798992004) (lf 9798992004)) (lf 88521357631633) (lf 139100906021021) (lf 1876069)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 7121298999747529801888) (lf 69826438291535)) (node (node (lf 10537312389) (lf 139650191573046) (lf 10537312389) (lf 10537312389)) (lf 11215908654132681342992) (lf 53331750412305) (lf 8389615707)) (node (lf 120407194837147) (lf 9076653868811560468630) (lf 68725718491165) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 8265006124671490523280) (lf 35738356211759) (lf 1892455)) (node (node (lf 113811198828687) (lf 100066027552796) (lf 113811198828687) (lf 113811198828687)) (lf 483375) (lf 127008023044231) (lf 1958125)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 14698602707) (lf 563017031416119356)) (node (lf 6936696433977169445004) (lf 136901614280857) (lf 1826911) (lf 3227925))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 96114251527134608856825886) (lf 9076870067985174806694)) (node (node (lf 3422740499) (lf 123155906297886) (lf 3422740499) (lf 3422740499)) (lf 11611185293) (lf 5436448781) (lf 549502932790951986)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 29140480991253) (lf 999917328870719638) (lf 17114718431)) (node (lf 105014166282395) (lf 4501284810151336230938) (lf 105784551419033653416149022) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794660253702) (lf 140200551768223) (lf 1117020816129425576)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 6375989319) (lf 8389566517)) (node (lf 101715094462613) (lf 846777897163456660) (lf 14832853203) (lf 2040001)) (node (lf 18144022437905) (lf 35738221977645) (lf 9371954918371161129118) (lf 3326257)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 106113677910169) (lf 106115557073053) (lf 59930162274341)) (node (node (lf 43432789811215) (lf 100065759117336) (lf 43432789811215) (lf 43432789811215)) (lf 468400752277372964) (lf 13758931077) (lf 1648386740300070958)) (node (node (lf 17044108140563) (lf 125357211287616) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 123709085573265) (lf 17114833147)) (node (lf 1286173) (lf 136901614297269) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (lf 29139809902597) (lf 69823350956079) (lf 61029808136231)) (node (node (lf 2951623176328392572936) (lf 123155772080156) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1532079) (lf 647245) (lf 1908945)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 14765670548) (lf 16980599005)) (node (lf 8117414155484147122316) (lf 136901614182553) (lf 53332690001999) (lf 3227927))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 106115691405471) (lf 66527500754985)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 6241755149) (lf 2023603)) (node (lf 118209782145159) (lf 522450545680990228) (lf 9076798001593970114710) (lf 17114833089)) (node (lf 105014032031887) (lf 12819325083) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005338443943) (lf 35738356260897) (lf 1639370194458083372)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 7449731087) (lf 16712130775)) (node (lf 6789122479188201341064) (lf 34638307581975) (lf 16846151899) (lf 3162371)) (node (lf 53328528793617) (lf 68723839311917) (lf 53332555800609) (lf 3277107)))) (node (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 139100905971869) (lf 4280131071041755185188)) (node (node (lf 9961593105864873598982) (lf 123155503644696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 101716168335497) (lf 56630687948871) (lf 16040911055)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (lf 11879686313) (lf 15101206673) (lf 17114816699)) (node (lf 33537050976269) (lf 101717107875993) (lf 15101305037) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 69823216705567) (lf 128108608413863)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 1695949) (lf 958547)) (node (node (lf 87421443301511) (lf 136354475212896) (lf 87421443301511) (lf 87421443301511)) (lf 12148170899) (lf 1761367) (lf 1139548160517701820)) (node (lf 34636831121431) (lf 9150449853405299277976) (lf 53332689936415) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3195245) (lf 13745036271621) (lf 13745036271621)) (lf 30239724216359) (lf 106115691307167) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719375) (lf 13758931085) (lf 1859795)) (node (lf 18143619768341) (lf 101716973740197) (lf 66526963769369) (lf 2089153)) (node (lf 8191210140627843104918) (lf 9224227824150620029082) (lf 140202699612375) (lf 3260715))) (node (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (lf 100617059360903) (lf 35738289143840) (lf 15906676909)) (node (node (lf 12147925139) (lf 139650057355316) (lf 12147925139) (lf 12147925139)) (lf 35737416622121) (lf 14027448463) (lf 17114783927)) (node (lf 828750302635278472) (lf 34088551759894) (lf 9224371956933029675162) (lf 3252619)) (node (lf 35736342732817) (lf 68723570810909) (lf 436900847076114464) (lf 3244349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25560f5843108fd 0xfc439f85ab1179 0x1b4007495787c2 0xe324adc06712b3) (w 0xe221c2c3850dae 0x1c343a5438d8676 0x1d2a4afc44512bb 0x156c2a549618d8a)) (q (w 0xe9c1b449638b76 0x1bf42f2854c92cb 0x25a62e0895e92cf 0x25ae26f84db036d) (w 0x25b602e8061000d 0xac4221825f06f1 0x1dfc3e287dd0482 0x1c3bb877d0ef2))) (q (q (w 0x1b5c370864692df 0x6e41e9819492e3 0x1b1c1bd43d38362 0x13124bac74b12e7) (w 0x151a4bbc5dd0baa 0x3f400749798d9a 0x25ee29a85370062 0xdea4bec6db0a6d)) (q (w 0x1bf42a8497f865e 0x12d24c1c1431303 0x26162a785510e02 0x3a4c3c70d0e61) (w 0x15524c4c139027e 0xd5a2a7c54f0daa 0x1afc1f8855581d6 0xd040c9498b8d9a)))) (q (q (q (w 0x4844b1498d8686 0x1f4e43787d292c7 0xae24c7c21902fd 0x5fa22fc45708be) (w 0x182431c4991842e 0x265608585369327 0x218a4cbc8791055 0x85c467486390de)) (q (w 0x26661d8817f0456 0xae24cdc5590c01 0x266448a499d88de 0x864464499991ca) (w 0x26660bf89990456 0xe224cfc46d0709 0x24024d0c6ff08da 0x23724d1c8df073e))) (q (q (w 0x268e4d1839b0762 0x225c44983991131 0x1c141c449a39346 0x247c4d08900934b) (w 0x26a63628746934f 0x10cc3a549ab8a8a 0x1e0e3c187a4935b 0x22a23d2c8790f7d)) (q (w 0x1ed409947bf8442 0x26c610681da935f 0x22b24d9c2450571 0x1b5c1b448ad8216) (w 0x26de18e82b8936b 0xb9617482e506f1 0x114a174c32f06b1 0x26e636383310e8e))))) (q (q (q (q (w 0xd4e1ad86c106a5 0x23ea1adc10b11e1 0x1e1c3dd49bb8216 0x1f8442d88308f0f) (w 0xae23ddc2b1097a 0xcfc1b449bd8d4a 0x3fc00749bf81fe 0x13cc27b89aa9383)) (q (w 0xac43c587e289e7 0x1f8e294853689ef 0xe124d5c6ff0711 0x271622d89c384f2) (w 0x260a4e3c6cb0c39 0x8340bc49838bd2 0x1ede43a87b69393 0x22b2174c6eb05d1))) (q (q (w 0x16ac29b48ad820a 0x166c2d484c49397 0x236c1cf88ec939b 0xeac1ca88dc939f) (w 0x1e2c3de48dd939e 0xae24e7c1330f7b 0x107c1b449d18592 0x2756139838493a7)) (q (w 0x24524ebc4650571 0x233a4ecc2230442 0x5e24edc223041a 0x176c2a749dd8446) (w 0x2786389874a93bf 0x278e36a86e30715 0x13123f0c7e10561 0x279e2b689e589b6)))) (q (q (q (w 0x3a4f4c9610a8d 0x23324f5c147027a 0xe2a4f6c9eb1312 0xcec4e949ef8e0a) (w 0x51409d800e93a7 0x27ce2ac854a93e3 0xd1a4fac4a91241 0xecc1d48285056e)) (q (w 0x1b94196837c93ef 0x14e426d84c50ae2 0x240c08a825d0a6e 0xfc41ab49f98702) (w 0x1c8a4fec32f13f7 0xa1437282b70ae2 0xecc3ad876513ee 0x249437889fd1222))) (q (q (w 0x22cc29a88f10c52 0x43c0188113005e 0x27e407080d5001e 0x14a44c283811206) (w 0xffc39843b38e12 0x1d96377875b8b1a 0xd5a4c2c9cd12f5 0x27e61ff89f7865e)) (q (w 0xe84470823906a5 0x1bb41ff89f91206 0x27f608989c093f3 0x3844fc89ff91e2) (w 0x24ac3128539124a 0x13142d384e109b6 0x261445987090ada 0x1d844954a018a52)))))) (q (q (q (q (q (w 0x125449289f91407 0x23c43728577098a 0xc400780ff01ae 0x280429b853501c2) (w 0x1c241d989851166 0x14c37a84b30a52 0x1cc21d9c6410c7e 0x27d41d949f98b1a)) (q (w 0x42407c800e9403 0x281e2c08730940b 0x261424b85710b59 0x1b94504c5390a6e) (w 0x5bc09e89eb068e 0x14e44f385369417 0x1a2c35d49e7940a 0x1c343768730941b))) (q (q (w 0x14a44f38550941f 0x284e21983789423 0x14a40b78a0913d5 0x27e61fc89f893d7) (w 0x282644a8397112d 0x28241d183af11d9 0xd1c39b86e491db 0x28440b7813d0a6e)) (q (w 0x3d4007416f8a52 0x4040c04a098202 0x15e62bc85ec942b 0x285e0f181db0a02) (w 0xcbc3ac8a131259 0x1c241d1890304ba 0x23c4488863f0dea 0x1bd438483b5075e)))) (q (q (q (w 0x1c843724a198c7e 0x1bbc1ff83549437 0x156c50c889a943b 0x3540074a019402) (w 0x14dc2a880311433 0x14a42b885770a6a 0x28860fc8890943f 0x288e25e899710d5)) (q (w 0x289e21b8a258d32 0x14c25985291309 0x28ae36389ac9453 0x1202516c5b91426) (w 0x28c60fc8a2f8872 0x1f74519c8750ef9 0x107415c4a35800e 0x28cc4164a37881a))) (q (q (w 0x1a62519c4bd000e 0x25743a38a39886e 0x83c4c64a3b8e1a 0x28f61c481e303ca) (w 0x186a51fc32f06a9 0x16e42a24a418d86 0x63c2ce857e9487 0x291e1978378948b)) (q (w 0x103e20784210571 0x37a3c4c78b0f11 0x21dc414478b867e 0x292604284bd0f2e) (w 0xda423182cd0571 0x292e19d838d06d6 0x1b92526c239052d 0xd0415c457b8af6))))) (q (q (q (q (w 0x29462198a46949f 0x152a529c71f0571 0x117a52ac5b9024e 0x1df40034a57882e) (w 0x6340ef4a598efe 0x2976031816a94b7 0x21ca52fc52f1435 0x4540b34a6189ee)) (q (w 0x2996269872c94c7 0xa04527ca4f0711 0x29a619d836694cf 0x6d2535c4270e91) (w 0x28d41584a6d831a 0x1f763ee82b0946b 0x29be470827b1205 0x12f2538c6c30c31))) (q (q (w 0x101c15c482d905a 0x106c20582b894e7 0x1d643b0895294eb 0x178c0c7857e94ef) (w 0xbc1b4457f8e3a 0x29ee166836894f3 0x29a206dc0db068d 0x1df44b64347872e)) (q (w 0x1a1c313477d8efe 0x25b608f837e8eff 0x29f610481fd1161 0x1a53fc6c70e95) (w 0x25b23bbc7790eee 0xf842474779888a 0x2a060fe85fc92db 0x152a541c1270a91)))) (q (q (q (w 0x178c3a84a85822a 0x48c0b5471d8e3a 0x2a2609088c6950f 0xbac34c842d14c1) (w 0xdf2545c7470e96 0x160429b4a8d865e 0x1312548c0e1151f 0x14e429b84db0b32)) (q (w 0x1c22549c4b30a52 0x2a5631f86f5075a 0x2a5e2a486cd06f9 0x1d8454cc7590e45) (w 0x2a6e02984b30986 0x283454ec4990c51 0x1b942968a9f801e 0x1bd41ae83631536))) (q (q (w 0x1d8432086430c7e 0x12fc17782b70566 0xd7602984b309f6 0xdac1b1c33f153d) (w 0x12cc27d84bf13fa 0x283612a8a0c9537 0x1b942968a9f801e 0xd8425984fb097e)) (q (w 0xacc177835d1536 0x18fc32186410ec2 0x15221aec6f500a6 0x2a641ae43618d9a) (w 0x12cc26182b70ec2 0xea4211435d80a6 0x12a429489850e12 0x18fc02986f506ba))))))) (q (q (q (q (q (q (w 0xd7615b82b30ec2 0x2a7a4c2c4a90765 0x2a661b4836f067e 0x1aea1b1c35f06c5) (w 0x96429685390c46 0xd8c1b68a0d001e 0x1904321863f1532 0xacc3b08a9513fa)) (q (w 0x13ec25f835d05de 0xd7602989850966 0xa141b1c3970e11 0x14c37a8a9506ba) (w 0x1b04398435d8c7e 0x5b2311c70d1426 0x84424746c181da 0x24dc52a890c93fb))) (q (q (w 0x2a560c581b2941b 0x2954528876f1225 0x974500889b130a 0x14c2594a99893a) (w 0x1c8c06d86e49537 0x141428081e5031a 0x1d944578a9b0986 0x231c2908115084e)) (q (w 0x258c521854b12ba 0x1c3454c89050b72 0x12743a08985141a 0x226c50086410dea) (w 0x2fa3b2c35d0ec2 0x1b1c39849858112 0xd5a54cc357141b 0x1d644874a9f8dde)))) (q (q (q (w 0x16044bd4aa18eca 0x1d4436d870b0e62 0x97437a8a47084e 0xfcc377864300a6) (w 0x49c54b497b8a02 0x12a44bd89391547 0x280412e849d1452 0x25ee44d8aa10eca)) (q (w 0x25ec3b287591181 0xcbc37783f30aaa 0x1d9453b889b1542 0x25ec3ac891e92f7) (w 0xe223b2c76f0eca 0xe74384497b865a 0xe763b2863f0dea 0x24423b2c325017d))) (q (q (w 0x126429e439d873a 0x2a862dc892c9453 0x1d644964aa593ea 0x2aa6398870d154f) (w 0x2aae50186ef07e6 0x2ab629683430dc9 0x20ac43c886b1475 0x18bc4968aa5097a)) (q (w 0x16242c1875909ca 0x37a51dca031556 0x2aae07e8aa58316 0x23c2557c52d0686) (w 0x23c251dc35d1476 0xd761ae8a3b073a 0xeca1cec4670ea1 0x1d6447f435d86ba))))) (q (q (q (q (w 0x23cc254816e8767 0x1d4c15b88ff145a 0xed447e828511de 0xe8c47683af076e) (w 0x14c37a825d0e12 0xd740ae86410c7e 0x1d4e03680ba82df 0x1c2247ec11502ed)) (q (w 0x18fc37a8a3b8746 0x63c0d94ab186ba 0x2ad627586989567 0x9743b78a511239) (w 0x3743724ab7921a 0x2adc53b40dd8326 0x5be558876102de 0x144a53bc431148d))) (q (q (w 0x17f255bc85b107a 0x26b44644ab983da 0x1c8c06e4abb918e 0x3742be857a81bb) (w 0x78c06dc0db041a 0xadc17a82f303ca 0xedc1da82851576 0x3761a480530e12)) (q (w 0x28442f6857513cd 0x15d628085f100a6 0x3722bdc3b70e11 0x18fc37a8ab10aea) (w 0x1c34392835d0c82 0x14a42a840dd82de 0x28462548a108aeb 0x233450b80db03c9)))) (q (q (q (w 0xadc17a82f31422 0x1c241d183b7050a 0x190431f80530dea 0x5bc392835d0be2) (w 0xd2406e85af0b72 0x12742dc854a81b7 0x294448940dd822a 0x37612e80dd120a)) (q (w 0x37425485291415 0xedc1da8285056e 0x14c37a87090746 0x28042f886410c7e) (w 0xd240b7872506ba 0xf6c37240db81b6 0x10e43a540dd87ba 0xed44b4890107b7))) (q (q (w 0x1bd438485c10e1a 0x36c0b7835d0c7e 0xd7431f86f51476 0x265c42b40db925a) (w 0x19062e883dd897a 0xe723a9c0870ea5 0xbd4058439d8e3e 0x265e18584828163)) (q (w 0x1512500c3ff1161 0x1d6406d4a0b8d8a 0x279c4f5875081b7 0xedc14282f31422) (w 0x1bd438485290746 0x17c4321863f00a6 0x12a41ae816f0e4a 0x27ae1d7870893cf)))))) (q (q (q (q (q (w 0x23fc0a189691189 0x1c244f38a1111da 0x18fc02986f513d6 0x36c0b7835d02ba) (w 0x23bc51683b282df 0x23b41d783b511e6 0x36c1ae815d04ba 0x1bd431f870902de)) (q (w 0x5be2088a7281b7 0x18121aec2cd0845 0x1db44a143b38bb6 0x124429e463f81b6) (w 0x23ce27d860491db 0x18fa4f3c5290a71 0x172c1ed463f8eb2 0x2846365861a87b7))) (q (q (w 0xed43844a2d86b2 0x2ce17a80b2876b 0x11c2539c0a70181 0x56a558c2b3056a) (w 0x6e20adc00b0012 0x175c2a64abb8112 0xcec53c8346957b 0x53c2988552868f)) (q (w 0x53c0074a798e0a 0x2b060318886957f 0x102620484170571 0x20dc40ac8791029) (w 0xcf412c83669587 0x14c1c54ac5856a 0xb3c0dc4ac780a2 0x1a3c34887ba9593)))) (q (q (q (w 0x2b3630586469597 0x41c0c0802706d5 0x2b462e5895e959f 0xe241778145050d) (w 0x12743274ad3870e 0x4541c54ad58d1a 0x940bd4ad784ba 0x160429e4ad982fe)) (q (w 0x1bd432e870895b7 0xda41e8835c95bb 0x29c17d435d86d6 0x2b86373898695bf) (w 0xe1a1efc18d07bd 0xdba571c6ff08ba 0x6ca572c025004e 0x195c4934ae7831a))) (q (q (w 0x274617889d095d3 0x78a575c0490c95 0x42c29c4aed8b5e 0x2bc6370836a95df) (w 0x1a579c52915dd 0xa0c1c547898f12 0x2bde05381e295eb 0x275a57cc3d108e1)) (q (w 0x9541b549d788d6 0xe34179838a95f7 0x1c6c15c8afd8676 0x182431d4aff8da2) (w 0xe3457e8af89603 0x29ee53d836a95f3 0x18f2581c02b0371 0x292c57c4b058c12))))) (q (q (q (q (w 0x2be619d836915fa 0x2c1e023804b0171 0x1092584c5a10a6d 0x1912212c2b3056e) (w 0xa429c4b0b8c16 0x2c3e22d8384961b 0xf6a588c70d0e91 0xfe44574b138e1a)) (q (w 0xfe445d4b15921a 0xfe44594b17929a 0x5044d04b199256 0x1b643154b1b8676) (w 0x2c7e2e5895c963b 0xb3e01582cf04b1 0x2c2059c04b0165 0x1bdc38440b18096))) (q (q (w 0x2c6e1ca8b1a9643 0xd1a4e2c1511389 0x87c3a94347872e 0x299e3818a668ea7) (w 0x2ae2279c5c909e5 0x2bf45254ab98b1a 0x26e619789b89497 0x1a3c2c785000d)) (q (w 0x1e04003477b8ef6 0x1e063ec82b0800f 0xac23ecc7db0561 0x1fd419c42b18fbe) (w 0x1f7e3fb83388fb7 0xce23f9c7f30671 0x1fc419c47f58ff2 0x1fc641484bc8673)))) (q (q (q (w 0x12f23fbc82b0979 0x20c425e47f9905e 0x12f641984bc9053 0x149a415c8430a4d) (w 0x211c293482f908a 0x149e42085269063 0x1e7a402c8771009 0x21dc3e6479f90ee)) (q (w 0x207e43b881e8f9b 0x21a2419c87710a9 0x21dc3c0484190ee 0xce643b83388f03) (w 0x149a3f8c8770fe1 0x21e43cc452790ee 0x1eb643c87ac8f33 0x1ff23e3c8790f8d))) (q (q (w 0x21e442547fd90f2 0x211643c885e9087 0x1f623bdc8790ef5 0x21e43f947d990f2) (w 0x1fde43c87f68fe7 0x1eba3c8c8750f21 0x21d43e447af90ea 0x1f4643a87d08f93)) (q (w 0x208a40bc875102d 0x21d43ed482390ea 0x20ae43a882a8fb7 0x1e6a40cc86f1031) (w 0x21bc3f5479b90de 0x20ee437883a8fd7 0xac2003c86f000d 0x21bc3fc42b190de)))))))) (q (q (q (q (q (q (q (w 0x1e4e42d87928ff3 0x1eca3d3c85b0f4d 0x216c40d47b390b6 0x209642d88249037) (w 0x214241ec85b1079 0x216c42c484790b6 0x1e1642d87849097 0x203a414c85b1051)) (q (w 0x20443d4480f9022 0x1f5e40887d68f53 0x1e723cac8110f29 0x20443f7479d9022) (w 0x20461cc89c48fdf 0x287a428ca670709 0x8e451648558da2 0x1cd4338862a90b3))) (q (q (w 0x14f429c85810dbe 0x217e11c861e90b7 0x21a611c89c706a9 0x21be1f883f3117d) (w 0x28d243ac6591249 0x8dc43bc3330662 0x21a243cc35306ae 0x4bc1bd48698de2)) (q (w 0x1c0c32549c58862 0xda250fc27b138f 0x1b7438f8a7b0846 0x26ae4eb89aa945b) (w 0x120a533c43908fd 0xfc45334afd87e2 0x2c9626987ba9647 0x2c9e30d861d0582)))) (q (q (q (w 0x2ca621c8431121d 0xcec595c24b06d5 0x2cbe13c800e965b 0x2cc637386e9128d) (w 0x240a599c52d001d 0x23da59ac8cb0862 0x255247bc6e90dd6 0xbc1b34b3787f2)) (q (w 0x2b16562833d06cf 0x1cb259cc2cf0371 0x2cee376861b0d86 0x28d2508ca1106f5) (w 0xda259ec26104ce 0xae2562c33d158a 0x296259fc321062e 0x109c2474b418232))) (q (q (w 0xa5c11a87e09687 0x2d162218377087a 0x5b24f0c5b313c1 0x16d42fe4b4781d2) (w 0x2d2e19e83de9693 0x2d360b583770535 0x25d25a7c1191465 0x29124bac445023e)) (q (w 0x291638c85e10a5e 0x2d46298814d01bd 0x2d4e07d818b067e 0x2d125aacb3f1105) (w 0x18402e81190f0a 0x1ee25a2cb4d02ce 0x2d6609b8b57800e 0x2d6e4418225115d))))) (q (q (q (q (w 0x4645aec33706f5 0x55422d838896bf 0x2d86382833b0722 0x298a5b1c25f0fb9) (w 0x2d96247838503ce 0x59a5b3c5b30bf9 0x114256bc29715ae 0x231a226c44d055e)) (q (w 0x2362228c90f08c2 0x1146228845b08ba 0xdea230c11702cd 0xac44004b698d9a) (w 0x1c3d84b6b880a 0x2d9e2c28b6696db 0x124a5b7c4df0129 0x1ba430c861b0476))) (q (q (w 0x8c40708ad696e3 0xcec1c88a6906d2 0x1b0c5b84ad78e0a 0x2dd607181a296e7) (w 0x16ac5bbc1110a6d 0x59a5bdc52916f3 0x1f725bec11901c6 0x10a42178b4d0efa)) (q (w 0x2df424183f50902 0x2dfe1638b6a8efb 0x1d325c0c2650c79 0x14da5c1c4450b82) (w 0x17842624b858226 0x38c3c24b878bce 0x2e2e36383789713 0x22ba5c6c26306f9)))) (q (q (q (w 0x2e3e0fe8a7d16c2 0x1d2a5c8cb611205 0x4740b54b93887e 0x2d844414b9580ba) (w 0x48c5a048838436 0x5a25cbc37d1683 0x2e5c1b9833701e6 0xdce3d782990476)) (q (w 0x22a25ccc11f06f5 0x2e3e0fe81f3171e 0x2e6e3c087fb0805 0xdcc1bc4b9d8792) (w 0x186c149828d0fba 0x2e7e36386c30e22 0x2e8622782b11015 0x18241384ba38786))) (q (q (w 0x2e9e0708536974b 0x2e7639a8b9d0e59 0x14ec26f802d0935 0x22c25d4c1110372) (w 0x19025d5c52916ee 0x2eb657087310e1e 0x19043f083c30e91 0x1842494baf9052)) (q (w 0x153a5d8c29d0c3e 0x1c443984bb38bce 0x1d425dbc3ed176b 0x55c55f4bb98dfa) (w 0xb741708748957f 0xb74170874c9777 0x2efe08e8a32977b 0xdbc1b6833b0779)))))) (q (q (q (q (q (w 0x5ac01f82989783 0x21143f34bc380ba 0x1334422c30f0cf2 0x217433c4bc58582) (w 0xb042668bc78fe2 0x2f2e03082989793 0x2dee0fe8b7b1165 0x2eea5e3c2c1178d)) (q (w 0x2e2e16e82db1716 0x18245e6c6990e8d 0x1e043f24bcf8d86 0x187a5e9c30f17a3) (w 0x2dec4954bd5803a 0x144c3f8883496f7 0x1b2c146837897af 0x19e25ecc6190c3e))) (q (q (w 0x1e2440e4bdb8582 0x2f7e00e8bdd8926 0x2f8619d839106d1 0x15d256fc46915bd) (w 0xa441be4be38e0a 0x740b64be582d6 0x1dec42b85d097cf 0x2fa637e857490af)) (q (w 0x249c38c84a90989 0x155c30386090dca 0x1324382833b0c32 0x2f242948155098e) (w 0x1ba44658bd71206 0x4dc3de84bc97d7 0x16bc5f547bd9786 0x2fae2d985c109d2)))) (q (q (q (w 0x2f2421984c917b1 0x2fac374891117ae 0x24425ecc5b309d2 0x1d544964beb8616) (w 0x2fbe3aa891e97db 0x2fc61e587db0fb9 0x1da45f58bd917d9 0x157c5bd86030bfa)) (q (w 0x2f6634c874896f7 0x2fae38281550ae9 0x19025f9c6cb0c79 0x2dec4954bbf977e) (w 0xc3c3f784bc96f7 0x1cb45dd82bf0ce6 0x1c3457085b30b7a 0x1d7c4874bf58dd2))) (q (q (w 0x1144209848f0722 0x79c5c7891108a3 0xdfa5fbc1f30412 0x29625fcc2dd05b6) (w 0x58c0af81230042 0xdec04186130c2a 0x1fa41e287990d9e 0xc3c5e98b5f0fce)) (q (w 0xa62041c2c11746 0x58c09180070476 0x100c5af837f1002 0x20c15782dd05b6) (w 0x19045d6870f0ace 0x184e37482c10ce6 0xa345fdc2dd06f1 0x2cec15f86c7173e))))) (q (q (q (q (w 0x149a5cfc7350e5a 0x1cc40418ba316be 0xc3c5e987e50e22 0x1ffa041c6730582) (w 0x1cc411d840314b2 0x58c09186c70532 0xb6c5af837f06f2 0x20c5d1c2af05ba)) (q (w 0x2e7c16086130976 0x81c5fa8bf70dd2 0xd240fe820903e6 0x2f5a309c55f05fa) (w 0x19cc2d9860309d2 0x1ba42af870d0e5a 0x1eec1f680f2973f 0x1eac3dc81370002))) (q (q (w 0x5ac06387f10ff2 0xd245cf806302da 0x16cc2e0860309d2 0x19cc57082bf1776) (w 0x1ba42af870d0e5a 0x1c9423987748003 0x18243674b9f8e82 0xcd45ffc69917fb)) (q (w 0x20a443887bb175e 0x5ac06387f9105e 0x2e7c5fa806302da 0x2eec15f86730002) (w 0x2b842e085b30e5a 0x13a437485f10e1a 0x1cd2000c55f0c06 0x2ebe33a8b9f857e)))) (q (q (q (w 0x144a5fac3e71769 0x1c4441e872d0ce6 0x2ebc1878bd30fda 0x157c30184e90dd2) (w 0x20dc3f986ce9803 0xa6406386150a26 0x1fce1a4816d02d6 0x1dec0408b750805)) (q (w 0x144c41b87990ffa 0x144a3ccc06100ba 0x8ec0918a591072 0x5ac14c87f30232) (w 0x159c2b4872d0f32 0xd243208bad0e1e 0x2f5a320c4e90dd2 0x13a432087f38b6a))) (q (q (w 0x1cb2320c55f0c06 0x2dd633984c914e2 0x300415782db0c81 0x184c3018b75175e) (w 0x1f82320c6e90abe 0x180c5ba84e9156e 0x3006374855f17ea 0x3002561cac30a25)) (q (w 0x184c5d7864105fe 0x2f0c5ef46418dd2 0x185436746178c2e 0x2db65b680f29803) (w 0x253c601c7010ae9 0x159c5df4c0597d2 0x182430e86cf0476 0x1cc430b83c5180a))))))) (q (q (q (q (q (q (w 0x16bc37487110e5a 0x300230bc0c7022a 0x29640918bc30fbe 0x2eb4396840301d2) (w 0x1fec2e8870f0ace 0x1e0415887dd1096 0x1ba41a486170fc2 0x2e9430e4617818e)) (q (w 0x2efc3ea823b0532 0x47c08e8bdf1052 0x5ac06386170b6a 0x18c185830102da) (w 0x13a40008b750c82 0x2dec5d786130c06 0x2f4a000c6e90abe 0x2b844ae8bbd0786))) (q (q (w 0x185e1188bc08c27 0x20f428984bb0105 0x2ebc1878b9d0fda 0x20c5d78ba28107) (w 0x81c0f9820903fa 0x81c3098bf716ea 0x42fe85fb0412 0x157c1a48b7b175e)) (q (w 0x18f2000c6e905fa 0xb6c58040838082 0x182430d461385c2 0xdba3efc6e90c83) (w 0x18e23f6c39102de 0x2f9a425c4ef09ea 0x31c3c44b7b80c2 0xa4c11d816d02d6)))) (q (q (q (w 0x2e8e5f7891c973b 0x2842041c03f0105 0xab416082bd089e 0x2fe440487e9061e) (w 0x1b2c5e2861a889f 0x5ac5f28bf90526 0x2e9626484929423 0x18625d7c4cd17b5)) (q (w 0x61c0e54be78c12 0x2f5611d8bd4830f 0x219c3bb8b9d1795 0x28dc1b64bcb90ba) (w 0x1fb619d87ed123a 0x1fb25f7c8151749 0x2723f6c16d01c2 0xab422581cd09da))) (q (q (w 0x20243d187e9061e 0xc3c156844a839b 0x1e7c3c187e51016 0x7240e384ed013a) (w 0x1840e68a590192 0x71e5ca816b02ce 0x73625d84b90a25 0x112e48687691201)) (q (w 0x1eb43fb858b01e5 0xb64063830f0fce 0x8ec3f6816b02da 0xd2411882bd0526) (w 0x134426a861e8f07 0x213c07185928f47 0x1eb641687f914b2 0x1a6415684490e91))))) (q (q (q (q (w 0x1fbc4388bbb061e 0x12f441486c31016 0x2f1c3ef861b0ff2 0x157c37487830f46) (w 0x1e0e2de85610bea 0x2dc26b81a11491 0x31c11d8b59007a 0x1fb43d187bc8fdb)) (q (w 0xc1c0b5816d018e 0x17042de878300c6 0x1ba42fa85f30ac2 0x32c29343078abe) (w 0x12ec2c947838ac6 0x1b3c3048699096e 0x1ef642081690f06 0x2c1c3f6c0890571))) (q (q (w 0x2f04086800f04fe 0x2324442841f16a6 0xe341c78391123a 0x109c1e587bd022a) (w 0x1c54421874b0e8e 0x2f4c3f387e50782 0x8c415e8293061e 0x1c1417e828b02ba)) (q (w 0x21121c6cbbd0676 0xe4446447bd8582 0x1c141c7838702aa 0x34c3bd47ef8676) (w 0xc3c5e987e7079a 0xf3640a849281a7 0x34c1568449100e 0x18402e816502c6)))) (q (q (q (w 0x109c3f7825d0532 0x1b2c36186c90e96 0x1e8c3de861b0c3e 0x7cc1038b8f071a) (w 0x34e5de81e703fa 0x1d1c5f884eb17fd 0x31c42087830e96 0x5ac0b687e50e2a)) (q (w 0xaf4149830f17a6 0x21aa0b2cbbd0692 0x1d1c275869917de 0x186c30f86c316f6) (w 0x1ba45e281650fbe 0x5962af8601177a 0x5b41c6c0e10fc5 0x34c0b280630fdf))) (q (q (w 0x1604374844b060e 0x1dea069c55f0002 0x1f9c0b2c1230232 0xa4c11d830f02d6) (w 0x2d3c5f24307857a 0x186c30f86cb16f6 0x112e5e187a3178e 0x2dc26b81a10109)) (q (w 0x1ddc3d08797013e 0x5b409181190ef6 0xa4c11d830702d6 0x17042de844b057a) (w 0x6862fa85f30ac2 0xa34149837306fd 0x59415e830f0fd2 0xaf411d830f0fce)))))) (q (q (q (q (q (w 0x1a641e6886a86e7 0x213c40c8492879b 0x2f541e684bb0b26 0xf361be829102d2) (w 0xf340b183770531 0x1b2c361874b0e8e 0x1ef43ef861b0c3e 0x7f410383730f46)) (q (w 0xdce2af8b8b0dd2 0x29643a3886d1569 0x2f0c08c86c316f6 0x28443ef861b0c3e) (w 0x2e2c3748bc5060e 0x2ebc5e78b70860f 0x2e745e5881d10e6 0x27821e6c4cb051a))) (q (q (w 0xf3414c844b06ee 0x143c0b581230232 0xdcc300830700c6 0xd240698b8b0342) (w 0x34e2af80010dd2 0x2f620d0c4d5178d 0x1eec3fb842d10d6 0x1e8c30d87df0d86)) (q (w 0x13dc43343078dd2 0x3ca1e6cbdb06e7 0x1b0c3a3444b8b0a 0x112c3dd84eb16e2) (w 0xac427b87b1103a 0xf8423f842d079a 0x5b407080c71782 0x8c4149823b02d6)))) (q (q (q (w 0x11cc145834902ba 0x1804265830505fe 0x2782225c55f0412 0x135e1e681a1085a) (w 0x186c3ef86c31515 0x186a26bc6e909ae 0x1d1c21686c3079a 0x1ba426b84eb0e9a)) (q (w 0xa4c3f744d78996 0x15842de81a1060e 0xbfc104855f0b02 0x1c543a54797860a) (w 0x135a404c42d0f7b 0x43cb86010896 0xc1417f82090abe 0x1da448f40d381a6))) (q (q (w 0x5941be444b8eaa 0x2f4c18783350fce 0x129e25384f882cb 0x112c48e875f12a5) (w 0x205c426859289af 0x1e5e5ef849301c6 0x18721c6c38d02cd 0x59c365833717be)) (q (w 0x205e3d18bc317ca 0x14ea421c6090105 0xf1c0e548458a52 0x29643ee842b08fe) (w 0x1f7c13841cb972a 0x21365f6892a878f 0x10a43ee40d381a6 0x1e0c0688168910b))))) (q (q (q (q (w 0x1cbc30a86cf0a4e 0x1f945e983cb0786 0x81c2fa830f12ba 0x1c345dd85830dd2) (w 0x2f323c1c2bd0abe 0xc3c05b85f30a1e 0x21043cd87eb010a 0xf442187ab0f62)) (q (w 0x5b40638b6d01e6 0xa4c11d878302d6 0x2eec2c68589057a 0x240a2f9c55f0e1a) (w 0x2eac209848f0722 0x17d45c7895d084e 0x16342c082fd03ce 0x4dc21f895c8f07))) (q (q (w 0x1fdc3ec87870b7a 0x182413887cf0faa 0x2dec5ea861d0582 0x5ac0b680c716da) (w 0x1c345dd86e90532 0x187a508c55f1786 0x204c18784930cea 0x13ac3a34a498fca)) (q (w 0x1cba55ac5bd0c02 0x2572583c675057e 0x17d43c18bd3087a 0x1e0e3868bbb040e) (w 0x2844132837717b1 0xc3c031829902d6 0x1fc43fb87e510d6 0xd242f98783156a)))) (q (q (q (w 0x2eec2c685830b12 0x1ba42af870d160e 0x3cc3f887aa8be7 0x8ec0b5816d018e) (w 0x10b423f47838526 0xc1c3dd872b10d7 0x17cc1048ab50f06 0x16342c185890692)) (q (w 0x157c3868b071776 0x14a45bb43078dd2 0x209c25384bc8be7 0x184c5af81230f12) (w 0xb7417082df17f2 0x17e42fa8bf702ca 0x160c2c482fd040e 0x8ec14682bd060e))) (q (q (w 0x2dc28787f082cb 0x1c9e3938c008f07 0x1c9c508ca710e5d 0xabc19c84030926) (w 0x1ffc0428783061e 0x149c40c879b0fd6 0x1ec43d78123007a 0x31c0798b6d0f56)) (q (w 0xd240b2816b02da 0x163437485830b12 0x8ec14982bd0abe 0x28441e58726807b) (w 0x124c3c083e708fe 0x1ec429388190b12 0x5b406380f30f56 0xf410482ff02d6))))))))) (q (q (q (q (q (q (q (q (w 0xd2415e82930476 0x157c2c686e90b06 0x2160638b6c807b 0x16fc0e584ed0c01) (w 0x8243c48b59097a 0xce6019800e82cb 0x124c23f872b0c3d 0x1e04403881308a6)) (q (w 0x17cc45443cb8fb2 0x30142f487748e4f 0x1c9c23987250be2 0x45c1e5871117fa) (w 0x16240b280d1019e 0x1ba42c0858d0b06 0x4542af82091786 0x1e1c215813681a3))) (q (q (w 0x11fc3e787d50fb2 0x187c304872b04e2 0x1845bd82990c3a 0x2f0c37480d10006) (w 0x11fa068c55f0412 0xe320b2c3e70856 0x157c104858101a2 0x1b2c214837881a3)) (q (w 0x5b430e87e10522 0xbfc0428bdd0f0a 0x11fa1e5c119060a 0xa6430f83770e56) (w 0x205c1e5806116f6 0xbfc1828bc301a2 0xc1c2c483490412 0xf42af858d0dd2)))) (q (q (q (w 0x22ba068c00101a6 0x1c9c5b0888308a2 0x61e16f81868797 0x29242df82af05ba) (w 0x1e243bb87c3097a 0x2eac1e58117000e 0x1f443f4478385fa 0x18241608271061e)) (q (w 0xa6430e861f05b6 0x1e0e3c1806116f6 0x143c09b8097016d 0x1f3c3ea87f70f0e) (w 0x2dec30e860904e2 0x5b40638b6d0032 0x1e0c03183010532 0x71c30040978692))) (q (q (w 0x18452487f10b7e 0x7120e3c16b00c6 0x3240e382dd05be 0x18c5d58b6d0796) (w 0x25c0b5816700c2 0xbf41a48bf71786 0x1b2c5fd8a48812f 0x1ddc0b6861d0522)) (q (w 0x71e08c808517ba 0xf3c3f387a50309 0xb043958bd3061e 0xb6c1ba83770d86) (w 0x2dec14c861d0c3e 0x46408f81c700c2 0x24b42f48c04838f 0xa4614c82650e4e))))) (q (q (q (q (w 0x45408f81c700c6 0x16241a48bc3102e 0x71e2c0858d0b06 0xb7e33a8a41160d) (w 0x58e08a81630521 0x99404c8697094d 0x1fdc3cf884104c6 0xcd43f387e506fa)) (q (w 0x113c5e9830f1046 0x17d416f816317f2 0x71c0f982070bf2 0xc1c01e80d1012e) (w 0x34c2c485830b1a 0x157c37480010b02 0xf602e8a868003 0xa62000c0011249))) (q (q (w 0xb045cf40978036 0x16f40e184528133 0x114c08b81ca81a3 0x13b45d8823b156a) (w 0x204c40380d10c02 0x1ba43dd87810fb2 0x157c24184810786 0x34e34e875081a3)) (q (w 0x58e37e85e90ae9 0x71e46081111781 0xa5c118872702c6 0x34421b843505c6) (w 0x11cc145815d022a 0xe34240848307c2 0x1ca42af848307ee 0x16242c1858d0e56)))) (q (q (q (w 0xf1a068c4830b02 0x8d416382971786 0x201c40587d90fa6 0x19e45b98ab482c7) (w 0x10142c2858b1052 0x1f843fd881310ba 0xf0c0b184530f02 0x58e2af84810906)) (q (w 0x2ec413887d71039 0x1e8c5e181cb8fbe 0x58c11a82c7052e 0x58e2af84830dd2) (w 0xa4611d80610539 0x1e1420280e308c1 0xb7e3c087e10ff6 0xb1c14b87a30395))) (q (q (w 0x58c5ca82df046a 0x120c24083c30dd2 0x18020b1c55f0522 0x18020e5c561039a) (w 0x164c25b84cb0ba2 0x20cc41d88470396 0x10143fd88011006 0x120421b884c85bf)) (q (w 0x3461a480d102c6 0x4640b1c28f06f9 0x204c3c28bb1066e 0xfdc14887810fc2) (w 0x1e5a180c5890e56 0x20540b388370396 0x187c3d18bb106ee 0xa4411a82c7052e)))))) (q (q (q (q (q (w 0x1df416f41cb807a 0x10c403183010396 0xf45a6842f0866 0xf0c374834901a2) (w 0x42af84830902 0x5b401f808481a3 0x25720e5c29b02d6 0x3840b342df8b82)) (q (w 0xc1e2f988b28603 0xdd62c6830f8b02 0x24aa1c6c7691255 0xe3448843c7882a) (w 0x34606883750797 0x5b414e80e10c2d 0x14a4088853a86eb 0x3440fe830e889f))) (q (q (w 0xc3e59c8bc081a3 0xe3a230c4270e95 0x14c2ab44a782aa 0x240c382833b071e) (w 0x1204213800f0efa 0x44c07f8167022a 0x17f42d787e301c2 0x13b648885290abe)) (q (w 0xdd22fcc5af0a9d 0xc1a1bac28b02ba 0x13b6068800109da 0x16cc08c8be9121d) (w 0x4542d787f70ef6 0x1f8c07081670c2f 0x1740318513106e 0x157c30185fd09d2)))) (q (q (q (w 0x1ba45ba87ef0d2f 0x1c9e2af86030522 0xe32394cba702d9 0x1c9e2af8ad70e4e) (w 0x4542678be30d2d 0x1f8c0708167034a 0x17f42d786030522 0x1ca4393855f07c2)) (q (w 0x2d8a0d2c5290abe 0x18c5d6829b0802 0x20e441685130b6a 0x13a401e8b7d14b2) (w 0x157c5db86030bfa 0x40d283068d2f 0x17e20d2c4ed01a2 0x2d2276c115093a))) (q (q (w 0x7f418340b5813e 0x2e4446541a5834a 0x17e62de874a860f 0x4540b380e11781) (w 0xa5c11881c717d2 0xfdc3ec843705c6 0x120c2408bf507c2 0x17f42d7828b02ba)) (q (w 0x448886e90abe 0x1ba45ba8513106e 0x34430185fd09d2 0xfe424141c78abe) (w 0x10042b487988e4f 0x2edc3938bad0fee 0x20dc0008349038e 0x1ba45ba80630a26))))) (q (q (q (q (w 0x34430185fd09d2 0x10d424041c78abe 0x18c3f981c68e4f 0x180c5ba85fd09d2) (w 0x71e37480d10abe 0x1ca65d683e106e9 0x1ca42e085b5177d 0xa440b5816d018e)) (q (w 0x180c5ba85fd09d2 0x40e386e90abe 0x132456141c781a2 0xb8c5bf4729974a) (w 0x1e0e1e182970c3e 0x7342e8843716d5 0x1fec40088331076 0x13a43c18235080a))) (q (q (w 0x1df413844058786 0xb8c3ee86090fa2 0x1df624082970c3a 0x204289879d107d) (w 0x1c3e14081899e 0x68c06685690312 0x2f0407081670102 0x10141fa877d0462)) (q (w 0xdd402e80630e52 0x120c24083e10786 0x1ba4145834902ba 0x180c2fe84e90522) (w 0x1df2040c9110abe 0x8c430f8783058e 0x18c07087291782 0xf840e1837502ce)))) (q (q (q (w 0x57424184810856 0xa44374828b0692 0x2e8c2af8b9509d2 0x180c00080810b82) (w 0x71c068855f0bfa 0x1cc438785d08103 0x2d7c13840cd95c2 0x100c3bd82af0786)) (q (w 0x2cec30e86750c12 0x6263fe8291052e 0x22bc5aa8b5b08a1 0x1fdc30b85b306fe) (w 0xa3c20183c10786 0xa441a48189046a 0x18c02e86e908e6 0x97c18341898ffa))) (q (q (w 0x2d9c3fb41a3852e 0x180c2748697089a 0x1fc20e1c55f0bfa 0x70c176869516ce) (w 0x1f640d1828f160a 0x2b5c0c48bb70802 0x26c25180cd07c2 0x1f3440f88331082)) (q (w 0x20dc41a88050f3e 0x17403187290a26 0x11cc2fe84e90522 0x1ba42af860316ea) (w 0x3361a481ca8137 0x4dc289825f0169 0x1dec3d087b5106e 0x31c0668bad033e))))))) (q (q (q (q (q (q (w 0x5ac0b6829b007e 0x17f427482910136 0x1ba42af860316ea 0x2d60318bd68137) (w 0x2d40b58117177d 0x2dd404d85c10b6a 0x17f427482910dd2 0x135a04dc55f0c06)) (q (w 0x144c41b87f70b66 0x2d1442b40b589d2 0xdf41bc81610232 0x186430f86cb051e) (w 0x157c05a84b9099a 0x18c394805d0dd2 0x243205ac29109d2 0x2b5c23980b50ed2))) (q (q (w 0x1d2205ac3c70abe 0x1b5c2ba40cd8e2a 0x3840b5811506da 0xf1c14e823102da) (w 0x2d62d7855f016a 0x135a0c4c11f06f9 0x17f404d80b50b82 0x204239855f0c06)) (q (w 0x16b2000c0d10002 0x2442040c53909b6 0xc6c15c409b8412 0x34604d8000816b) (w 0x2fa0cfc75f1259 0x179c28c81dd0356 0x68e0a980a1098a 0x70e0548519017d)))) (q (q (q (w 0x68c0078087098a 0x2d4c2d4859b0656 0x68e45988cb110e 0x68a0e3c68d14d5) (w 0x81c0f981fd03ce 0x1a7c254850a8347 0x72e2f380a90a32 0x69400081a301a1)) (q (w 0x219433b4001924a 0x68e26680d19052 0x20d2c8730d31 0x21aa000c92110ea) (w 0xc143f042af87ce 0x107c5e0430785fe 0x10dc24043758222 0x1a8414086468783))) (q (q (w 0x100e3718536878f 0x10160dc82cf06da 0x1202226c80b08a5 0x1b643a84451885e) (w 0x6000892888a7 0xdea25cc8090f75 0x4445f044cf9456 0x21c434c450b8826)) (q (w 0x15d641384a28ad3 0x16d608a849d0a9d 0x2c822e8c8250fc1 0xd1a30bc3970cc2) (w 0x2154007872307aa 0x15443728157029e 0x1bdc29487610eb2 0xd1e30b860d0676))))) (q (q (q (q (w 0x15dc39183d51589 0x1d64330860d0dca 0x1bdc2948b210ec2 0xd1e19d8397068e) (w 0x14dc29c84db0935 0x1a5600580ff0c2f 0xdfa34bc9871259 0x10cc4ae472984ca)) (q (w 0x235c2e089528efb 0x1e5e385874a8f07 0x15442a6805102b1 0x56637b85290d2a) (w 0x1e6629b89e50a71 0x20b2228c2ff08a1 0x19323cdc5bd0b66 0x232a3cec69f13ea))) (q (q (w 0x27e23cfc92d0bd2 0x24ac45986ed0e1a 0x19543048b808f43 0x2a4c2cd87a08f4b) (w 0x249c55384a90f32 0x3c08987e30f4a 0x15340ac8153093a 0x1a5449286f70aa2)) (q (w 0xa2c1a389030a52 0x1ca608f872882b3 0x2a9c3b0877d1255 0xd1c48181590b5e) (w 0x4145815d1222 0xd1e0aa89a082b3 0x180a3d0c5810bf9 0x1dbc0ac47a58a22)))) (q (q (q (w 0x16342fe40018002 0xc8c18c82b882b3 0x1ec618d80be8f5f 0xa12267c433099d) (w 0xbde325864505ee 0x3a1b3c36706d1 0x1c343a347c38a62 0x1f4e04581b88f9b)) (q (w 0x1fa618d80a7017d 0x1fae0888a7506d1 0x2e2000c0011241 0xc0c39347ef8142) (w 0x1c9e30984808607 0xa923f9c84b0c01 0x9a41bc47fb80ae 0x9ac1be47fd885e))) (q (q (w 0x1f743c28b410fff 0x139c31c48018fc2 0x1fce3f9880389d6 0x2016034806f001d) (w 0x2fa409c00111c1 0x120a40ac0c10046 0x177c2a648178612 0x207e36287309033)) (q (w 0x1d04322863f0c8d 0xfcc397463f8de6 0x30401180948de7 0x10cc23f4023817e) (w 0x20ce2d7874a812b 0x5ea41cc70315e9 0xf84503483f8292 0x212e02484b49083)))))) (q (q (q (q (q (w 0x21362a885530bae 0x2a7242ac04715d5 0x11c0be4857804e 0x170455c485d8716) (w 0x220e13f838490d7 0x3a4f2c06d0301 0x198438449f580ce 0x5244f18552940f)) (q (w 0x284628084b493c7 0x602515c5530aa2 0x30a524c17b008a 0x94c3134a6b8112) (w 0x36c3234a718cfe 0x16ec3004a878c8a 0x182c3134a9383f2 0x2b160a8800e9587))) (q (q (w 0x14a42a94ad78296 0x2bd6027828695d7 0x1bd432e860b150d 0x13ce27984f8960f) (w 0x2baa27cc5290a69 0x16c42fe4b3982ae 0x2642414b3b8b06 0x182c372409987ee)) (q (w 0x14d40188536968b 0x2d560fe8602969f 0xdbc1b4833f0671 0x2d8e075816696b7) (w 0x78a5b8c20902cd 0x1b40bc40af815e 0x260e294898296e7 0x23ca5b9c10116e5)))) (q (q (q (w 0x1b8c57748f38bae 0x5ea5bac36916b6 0x1c042a94b7b842e 0x2be2ee80ae96fb) (w 0x154a5bfc5ab0e7d 0x15425c7c5510a02 0xcbc5cc4b918dee 0x8540398176972b)) (q (w 0x14dc26d85389733 0x2060408536973b 0x12024b3c4a912cd 0x167c29e4b9f8616) (w 0x153402885509747 0x2eae255854e974f 0x7e42404bad82a6 0x14a45d34baf8862))) (q (q (w 0x54c2ab4bb18dee 0x2efe33d8626976f 0x126a5e1c04f0aa5 0x1df2340c67b0d02) (w 0xcbc54f4bc58b72 0x8c4070885a953f 0x155a5e5c35506ae 0x4144e544ab8956)) (q (w 0x117c2474bcd8a52 0x2f6628685fa979f 0x2e9a5edc1f30bf9 0x11fa5eec6d10db6) (w 0x7c423f4be183f6 0x37a5f4c43117cb 0x4f407b833f0a62 0x2fde296853697df))))) (q (q (q (q (w 0x11f25d5c1471755 0x10cc1bd4bfd8866 0x14bc5d34bff865e 0x301633287089803) (w 0x301e28e808b0185 0x11fa337c28b0cdd 0x16ec2fe4c098406 0x303608587e29817)) (q (w 0x1542607c427071d 0xfc423f4c118a5e 0x21760a2885c9827 0x1a6a60ac705071d) (w 0x11741c2469b85ce 0x30662d08534982f 0xdaa60dc27b0715 0xc40be4c1d8216))) (q (q (w 0x1244f14c1f8052 0x17ba4f1c705008e 0x1be451d4c218982 0x308e19683569477) (w 0xdaa591c1eb1645 0x1f441384c258676 0x1bfc236838e984f 0x30ae1c983689853)) (q (w 0x30b61c9824d1849 0xdf2617c3f308fd 0x119c5a54c3192f2 0x2d2e15c8a5314ea) (w 0x1f0a619c3250636 0x1c042a78551095e 0x26de18889b68f87 0x191261ac703070d)))) (q (q (q (w 0x1c042594c378df6 0x1eea61cc6470c92 0x95a61dc43d0886 0xb9c1364c3d8066) (w 0x287a31cc6390c7a 0x4441b54a1f8c16 0x21fa61fc33b072e 0x2882620c20b03f2)) (q (w 0xf5c0c94a218412 0x49c4bc837a87af 0x31162ac85fc9887 0xd5a5b1c1e916c5) (w 0x14bc40c487790ee 0x4fc4e448198dfa 0xf5e1eb81dc9393 0x18aa3adc70d0eb5))) (q (q (w 0x197c50f46898d12 0x4c45c68240943f 0x1f843ee87850f92 0xd541628734988f) (w 0x10c2a44c4987fa 0x1292625c13106fa 0x16e44f44c4d89ce 0x10e44f44c4f8866)) (q (w 0x2caa628c5cb0aba 0x7ac23f4b2b8226 0x4846284c5387f2 0x2b361408acc98a3) (w 0x151a62ac82310d9 0x18c0b64c579352 0x316e4f1817e98b3 0xdaa62ec5a11819)))))))) (q (q (q (q (q (q (q (w 0x1fe44174c5f8dc6 0x1d4436d855698c3 0x1c2436b8c1c98c7 0x1c342dc874698cb) (w 0x31a60f98c0a98cf 0x18fa503c6f5140d 0xe84384463f8d3a 0x1b6c29d4c6b8df2)) (q (w 0x31be07088ec98db 0x3112638c4cb0b25 0x290a639c5b90412 0x31d655a84e70d8a) (w 0xf7a566c7031599 0x198431f4c778682 0x2c262948b088c7f 0x5fc244c4890709))) (q (q (w 0x2e462948b9098f3 0x2c12596c3931659 0x194c4214b058ca6 0x2a1e37a8a869087) (w 0x2ce25a2c6f51689 0xebc6324b398e0a 0x217e378885e98cb 0x1f7a38bc7171459)) (q (w 0x7d418147df8ca6 0x1d6e377875a8607 0x216240fc6bf103d 0x1bec06948598de2) (w 0x1ec004807c81a7 0x1924369864c80f7 0x1926296869480fb 0x1872326c6eb13ed)))) (q (q (q (w 0x1a5630482390de2 0x2382074c0e91711 0x2b0444d4a2d95d2 0x31c0418a349713) (w 0xd641aa82dd0786 0xcbc523837d052e 0xafc1aa4c7b84ca 0x9941978c7b052e)) (q (w 0x31ec009835898f7 0x134c2494c7b865e 0x31ec14c4493802e 0x182413286550de2) (w 0x8fc1ac4c7b8472 0x99c02e829898fb 0x149408d854884cf 0xf0c1e2837898ff))) (q (q (w 0xcc310849a878b 0x320e09381689903 0x2f7a136c03904d9 0x32160b6816b018e) (w 0xdf2643c11b0a8d 0x2792644c12b066e 0x49c61849e5820e 0x323611581809917)) (q (w 0x24e2647c58d15c1 0x2362648c5c10b76 0x324664888cd0b72 0x27a2355c6ab0ea1) (w 0x27a609785cb088a 0x151a649c6e30c2d 0x15644904c958ab2 0x18641628678992f))))) (q (q (q (q (w 0x326636486bf0c3a 0x30aa417c567105d 0x81440b4c2b8676 0xde401f81349937) (w 0x1242a74c9d86f6 0x5343e14c9f808a 0x1d1a650c00b0bb6 0x151a651c7130b86)) (q (w 0x1d222e2c1210b8a 0x209c2524ca592e6 0x170c2e487ba994f 0x146c28b84c49953) (w 0x32ae36f853a8a37 0x32b630084cb0bf9 0x144a5f2c43917c9 0x1fdc3dd88370612))) (q (q (w 0x1ac13c82a88613 0x20de5e688ba8fef 0x32be3c287d504dd 0x31c4658c7f9109d) (w 0x10e40fc847e9967 0x32de2b685ee996b 0x72606380c90391 0x31aa65cccad0611)) (q (w 0x25c41c54c6b8cca 0x186c26986789977 0x8e437886090d2a 0x1943bb878c997b) (w 0x9043c287ca997f 0x1f843e081869983 0xc1a0c3c78514b2 0x330e23f84830852)))) (q (q (q (w 0x290a662c20302b1 0x1b2c31d4cc78ab2 0x53c2a84cc986fa 0x6e2665c5310e0a) (w 0xd620e8c1b703a2 0xb4c0dc4ccd8472 0x5245f142d585aa 0x1fc4424859097c7)) (q (w 0xd5c00d8cc09093 0x1dec4d74cc186aa 0x333e1c98a68935f 0x33462db85b11059) (w 0x2bea669c2e10d31 0x1d4266ac107072a 0x1c0c60d4cd793ae 0x2cae1c98b2a9837))) (q (q (w 0x3366197812706f5 0x191a66dc0e105d1 0x197c3134cdd8cb6 0x42c5248b7499bf) (w 0x191c029864496eb 0x20b441184a499c3 0x2ede2578bb699c7 0x602672c1490715)) (q (w 0x291a673c17f01aa 0x171c5654ce984ca 0x5aa675c74912ba 0x2bd41c441ef83de) (w 0x1d141bf4af5870e 0x33b60848c8c8e8b 0x1f2677c1090301 0x1e246534cf1893a)))))) (q (q (q (q (q (w 0x33ce386872c994f 0x2a161c7849d1509 0x33d61be86cd1505 0x30f63138c3d0c49) (w 0x151a67bc5250d9d 0xe6c41f4cf98256 0x4f407c817c907f 0x33f60a4817e99f7)) (q (w 0x2a0a67fca7f06f1 0x30625b4c12716d2 0x14a45a74c198a52 0x150c1bf4d018b42) (w 0x17ce2d185f28a87 0x340e1328bf31425 0x34162138115071d 0x5e2683c2090901))) (q (q (w 0x33fa425c5531096 0x9942198d030a86 0x2f0e0298bc28a87 0x1cba684c0530969) (w 0x16e43a54d0b8e1a 0x343e2c18aca9a1b 0xd52688c10502f5 0x12d2689c2390de2)) (q (w 0x3944004d15809a 0x2d043ee4d1781da 0x346e19883549a33 0x34762de868f0e8d) (w 0xeca68fc8430f09 0xc1414e43b38b46 0x52c5554d21846a 0x332555c52d0686)))) (q (q (q (w 0xb9c27b4d23885a 0x1f741318a589a4b 0x1c3c2b0872c9a4f 0x46c09287889a53) (w 0x1c441f5872e9a57 0x34be1048c2e9a5b 0x33d2540c58d1501 0x33d6093803b0072)) (q (w 0x11fa698c7d90f9d 0x34c41374d33884e 0x10dc21687e09a63 0x28a60878a289a6b) (w 0x6e269bc25d06fd 0x1b0c31d4d39805a 0x34f627587ba9a77 0x16ec09789791389))) (q (q (w 0x35062d887ba9a7f 0x29623d2c5890f49 0xbac31d4d438262 0x4240be463b85c6) (w 0x291c14683549a8b 0x2d5c64e4d4788fa 0xc0c28787ba96af 0x32761108d108607)) (q (w 0x2e7a6a4c3431549 0x4940b44d4b8416 0x10c14d4d4d80ba 0x34d26a7c4a50076) (w 0x12842a44d5187ea 0x1f326a9cd2b0f12 0x17242a28d5589e2 0x356633a872e9aaf))))) (q (q (q (q (w 0xa626adc0630539 0x1c2c3a34d5d8086 0x18d43674d5f8e7e 0x358e31b8a4c9ac3) (w 0x359646289a111fd 0xe2c38186ff129d 0x8e41f883529acf 0x1fd63c287f49ad3)) (q (w 0x35ae1f7823d06a5 0x274a6acc3f71ab1 0x305a4e9c103072a 0x309c3ee4c178736) (w 0x35b61e486ce984f 0x35be1cd845d0711 0xe226b8c2830c95 0x1186368870b08c2))) (q (q (w 0x35ce22a84590571 0x4c04b4d758712 0x4c00d829c812f 0x8cc1f783529aef) (w 0x2e4e38a8b929af3 0x13c46bdc7130979 0x19e26bec74d0e96 0x8e442c8353058e)) (q (w 0xcbc119896e8cf3 0x28402a496f8472 0x1c541e1874a9aff 0x1a743058c369b03) (w 0x1bfc6b74d838cb6 0x361637f838e9adf 0x346a6c3c39b02f5 0x10d43ee4d1b87d6)))) (q (q (q (w 0x8644544d898856 0x357601d8d5c9b17 0x152401f80370531 0x1da448a4d5d9aba) (w 0x29644304d8d8ece 0x8cc1fd83529b1f 0x182c34e8cdc9b23 0x5140074cdd8df6)) (q (w 0x365632d86249b27 0x12925aec12b16b9 0x182c6ca4d9784ca 0x35b619a8d6c9b2b) (w 0x22da6ccc0c7135d 0xe126cdc2210456 0x10bc3f04d9d82a2 0x274c10688c69b3f))) (q (q (w 0x2b7e3508ade9b43 0x189a6d1c32f1895 0x19a41248da58cfe 0x117c4db848e9b4f) (w 0x1efe10b87be9b53 0x4fc05683d703c5 0xcf44de8750815b 0xfcc39a43d78dba)) (q (w 0x36ae3638354937b 0x36b61f183ef0fc1 0x1cc26d7c3f91155 0x182430e4db19b56) (w 0x1bec23786aa9b67 0x276c6c588b68d57 0x83410a887c93b7 0x22a410f887e9b17))))))) (q (q (q (q (q (q (w 0xfbc3dd4db59b16 0x36e61f3847e9b6f 0x75420783130171 0x75604381b10372) (w 0x5aa6ddc0a70171 0x5144e14dbd80b2 0xc5418f82b89387 0x2d8e0908b629b7f)) (q (w 0x6cc044818d0571 0x9026e0c40f0372 0x7a40b34dc38f8a 0x93466741e98242) (w 0x11a423182b8999f 0x178c2f584c488c7 0xfbc11e83549b8b 0x306e1a18c1a9b8f))) (q (q (w 0x3726111822910f9 0x30d26e5c2e304dd 0x6346d44dcd84f6 0x36a6247831d0366) (w 0x9cc2348ad70709 0x2cb65968c2b146e 0x3a6e7c2791b39 0x11a44ea4dd180e2)) (q (w 0x375616283549ba7 0x375e3a48cd308f9 0x296e2318a5b0571 0x1dcc6ecc7671239) (w 0x37765dd847c9bb7 0x377e0a0821902f5 0xcec53d8d7515f1 0x2e6e1638b9a9bc3)))) (q (q (q (w 0x9243bf4de385d6 0x379635086468eff 0xdba6f3c12702cd 0x3342081c10314ea) (w 0x8144434de994b2 0x301637a8c049bd7 0xda41b7833d1365 0x165c2d284c49367)) (q (w 0x37b617387488b2f 0x32ba356c6ad0ea1 0x10dc6ee4def8072 0x37c6346807c9bbb) (w 0x18f26f9c18b001d 0xbbc1444df58072 0x19ae33587089bef 0x19da5a1c3e11685))) (q (q (w 0x29646c44df986e6 0x37f60f881669bf7 0x28ca6ffc18f0361 0x28d2519c4a1093e) (w 0x12746f84e0184d6 0x270c24387f69be3 0xd641f78240890f 0x10a46cf47f786ae)) (q (w 0x380e02f86c09b3f 0xd04702cde50571 0x1c0c231838f0dc2 0x37f60908dfc9c0f) (w 0x25ba704c20f0171 0x134259496f846e 0x29761038a5c809b 0x21e2705c20718b1))))) (q (q (q (q (w 0xd0461a4d919b22 0x26de4db82a89c1b 0x32ea539c31b14e5 0x31dc15c4cbb8e06) (w 0x190632a864098ef 0x189a707c1fb116d 0x1cfa164cc3d0592 0x37c22cec7190b3a)) (q (w 0x119c4ce471984ba 0x267623181e288cf 0x2b0a6f8c14102f1 0x118c4284ac38cb6) (w 0x384e28786009c23 0x31da70ac7851b59 0x1a1e39f868708c6 0xd524dcc9b906a9))) (q (q (w 0x1740b54c7792de 0x138e04584e29c2f 0x2dba70cc23306a9 0xcec5954b6f805a) (w 0x335619d8cd49657 0x1a524e1c39f1385 0x1b9c67946958caa 0xece10983b299e7)) (q (w 0xf321e3c703078d 0x156c63443cd8582 0x171629185c498d3 0x320a63ec6f118f9) (w 0x1bfc66b4c838aba 0x29562ad8a5499af 0x1bca6e3c6f11b8d 0x1bbc4de46f38dde)))) (q (q (q (w 0x121e1cd8486937b 0xf5a624c6ef1891 0x3405643d78dae 0x386e3738730815b) (w 0x118265ec6551979 0x8446d444618dba 0x16ac20183689b53 0x2cb2201c41f0222)) (q (w 0x130c0564b2d8726 0x2d8e2ae8b62815b 0x752343c40f0d0d 0x1dfc15c41d5841e) (w 0x1c6e34386d90e36 0x387636886dd071d 0x296e2318af714b5 0x59a57bcc550d31))) (q (q (w 0x63c0ef4c5583f6 0x388611b83589c3f 0x388e1018209111d 0x11be2f5846f0d59) (w 0x2382356ca371365 0x1b841c449b390ea 0xb3461e4e258da6 0x1d32713c60b1586)) (q (w 0x1b84346838f084e 0x127408a864b00fa 0x16e43818a430a8e 0x18c631885449c53) (w 0x2494715c653124d 0x1d1c55a8a269c5b 0xccc1ac4a2792c2 0x38c608d81669c5f)))))) (q (q (q (q (q (w 0x59a552c52d1549 0x8fc43b4e33824a 0x35ae3788d6b06a6 0x20a462685630a89) (w 0x4942a34e35904a 0x20a471a85631c6f 0x38e669a847e8ac7 0x24a2138c03904e1)) (q (w 0x145c3024e3b8ec2 0x16642d384c48a2f 0x3f429689ca9c7b 0x3906017853c9c7f) (w 0xa4e241829306a5 0x59a721c5b908c1 0x1d42722c5590242 0x23042d7846d0d52))) (q (q (w 0x22c42628c73188a 0x26340ef4e478e06 0x17f408a85af0712 0x2a4262498d82ce) (w 0x26341178a3d1c93 0x59c08a87030be2 0x23fa4c6c5fd0b5e 0x109c236891f1826)) (q (w 0x16e4723898d931a 0x17f42d385ab0b32 0x1c1c1df85810e6e 0x1a0c5bf4a3d8ab2) (w 0x21441c484210dba 0x304e38383bf0e06 0x1e14723c3e3060d 0x269c6b2847f1a0e)))) (q (q (q (w 0x269e21386dd1c86 0x384420786830e7d 0x23fc3c28e389acb 0x2b0c47b835711de) (w 0xf8416688ef8eaa 0xcb436e86830e7e 0x23de15d87030712 0x23bc26b86c71a19)) (q (w 0x1cfc1f082cd08fe 0x23dc21389a70d06 0x1c9451e8e110576 0x5b40308d4d1c8a) (w 0x15640b381150236 0x135e71d8707077e 0x120469a875511b1 0x1e141498dad05fe))) (q (q (w 0x135c46488c51af2 0x5b40b380610236 0x38ec72285591a9a 0x31cc4c688aa89af) (w 0x16042d385ab0b32 0x3914461855911be 0x35922d3c707077e 0x231670882b30dba)) (q (w 0x26844758e431ac9 0x231670882b3118a 0x11fc1ab842712f5 0x231445583f111df) (w 0x1bac0b381150b4e 0x135c46d88df1186 0x1c1c7228559077e 0x331a26bc7031c76))))) (q (q (q (q (w 0x169e2738ab50d8a 0x1da426b48c58c02 0xcb41c744d79206 0x26e3b4809a91b7) (w 0x250a26bc89b09ae 0x120247bc7670eaa 0x1e141f18d35060e 0x23dc6c68d790526)) (q (w 0x5b4092811b00c2 0x1d9c47242938aba 0x38ec26b829312f7 0x38ec2ae816711e2) (w 0x216632c88588527 0x2fc36c86b710a9 0x3594192800f0172 0x6e40da810f03ae))) (q (q (w 0x2abc04484210566 0x22dc70885ab1826 0x1c1c1df88cf1116 0x1ade0fd87670e06) (w 0x135c6c681e7040a 0x38ec08a82930242 0x18c0f386b6931b 0x21c08781b88d6f)) (q (w 0x1684560800f1343 0x28f62778ca68b43 0x1b3419989790a92 0x5440a585a09827) (w 0xd5c1f088b31196 0x7ec35b89231826 0x135c37589111bfa 0x1846a6829303ce)))) (q (q (q (w 0x1574317898d02d2 0x135c4bd88f11c76 0x2a40f142939206 0x30235bc5dd0b43) (w 0x25ee05481e309fa 0x329a26bc4d71245 0x1dac26b498d8076 0x236a149c89b0526)) (q (w 0x255c1ab847f084e 0x9ec3818c6b1236 0x29f408a87370e72 0x16ac53e81670b56) (w 0x19ec4a244d78ab6 0xb646d68785047e 0xd641ab86830572 0x387419683410e7e))) (q (q (w 0x236e48d8703071e 0x16e434187970e7d 0x109c236846312a2 0x46c09288d511b6) (w 0x1e5e13d81150242 0x59a226c2b10899 0x31ac48d82090f2e 0x135e2ad829309ae)) (q (w 0x4540908e0711a9 0x1dfc24e854904f6 0x2514305865f143e 0x135c35f86f118d6) (w 0xe3a26bc55b0526 0xd5c1968a631a66 0xbc617882b88d7f 0x156c13d87030d7d)))))))))) (q (q (q (q (w 0x182c66f46bf8412 0x246c35f86f1128a 0xd4c118873b18d6 0x135e14984d707c2) (w 0x135e26b8761127d 0x135e26b876111f5 0x135e26b87611215 0x1da426b87631251)) (q (w 0x2ad421b8db689af 0x1b14291896106ae 0x38a44048cad0d9a 0x230235fc6eb0b72) (w 0x16042d588b718e6 0x3154682847e8e77 0xbf43fd476383f6 0x24b23bfc48302da))) (q (q (w 0x157413d82090d7e 0x38740e386468d7f 0x1a0c39f86d90e16 0x222a0e3c7031c0e) (w 0x43c102805703aa 0x45456b816702d2 0x9ec39d88b7038e 0x15746fe86bf119e)) (q (w 0xfc46118762838f 0x1afc0e388f683ab 0x9ec37581d50eaa 0x2b7a0e3c55d0e06) (w 0x22dc445840f0652 0x1dfc1048205119e 0x71c1f083530462 0x15743758dfd03aa)))) (q (w 0x289a0e3c27b0e06 0x32b471486c50a46 0x23d447f82090b72 0x15743178755038e) (w 0x93c54e41c784f6 0x1d58c16 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,220453289377796),(17,515044718053547161499015979150),(30,3246874677494522519559),(38,117661570228367),(61,92369178460297),(62,1071984270166769830),(64,9298167939327006572692),(65,468430992672219143),(66,1918587497101152796676),(74,571992890830938144),(75,468396903785209861),(76,4612208486566060204064),(77,139094730743833),(86,67103020661321796974485639),(87,68009715161149554038136982),(88,113260906021007),(89,113260906135695),(90,102266461061265),(102,69826370846779),(104,4021840617514677665836),(105,1148555359436914878),(109,1121523314164293729),(110,1108009767241474203),(116,1823973793681547270),(129,6789217066326187810969),(172,4612122919274195189789),(173,963857191877664901),(177,2029367050631890780169),(178,562985691508899871),(183,106115557138606),(195,1048257536285724293920558600276517646350991364),(196,247725469846462489),(207,1581182),(208,4575283473772683313201),(209,4021840617514879008812),(210,1837529677708247086),(225,7637744768021773295756),(227,2821360088036628549479488453274426689089380372),(228,3468267126628559265811),(229,1040449725315408017),(230,184724061036560),(232,67405731857672160349945996),(234,1044962122512277637),(244,3247018787184838909972),(247,3246766582306701451272),(307,3837386660635610390535),(310,10846928735012546469897),(312,10847144912193109417993),(328,3837377657284981891077),(329,626467481986069718775355588628),(343,572025876515348512),(344,220455974060076),(356,71335183677961894102442152),(359,125355601207437),(362,8744747577974843482260),(367,572025878662856735),(370,30239925592079),(372,544965795038658580),(376,105015844151468),(379,609136625549358428175966994566),(384,671084725137514518),(385,1967616585244835444633674426081297),(387,1819489987478298665),(388,222853690697250030531020988462),(391,337597995446056364462690448302451536887956),(412,108312969494662),(419,9408807852679108116639),(425,32988905898004),(429,10268876852),(430,623979815286658158755778363540),(432,396364600662450198),(433,1121531562716225717),(435,846777897163571333),(441,200664764760108),(442,626472620363583494314794393752),(450,855785096552431766),(454,1581180),(462,9408947493956987871391),(473,1013428127618293917),(474,1121531562716307609),(480,571992890025566240),(482,33539064520742),(483,1044962122311065775),(485,1015872),(486,4575283464424686755886),(489,544759509646406076895413289100),(491,9408839381174900383916),(493,572024228724351007),(494,192970331111500),(495,75564874335441879278280861),(513,139100570427549),(514,564567155771003225575670390932),(516,106115557081245),(519,139100905914525),(530,1135011022027219100),(549,16979574848),(550,38083487868852574695555102),(551,990910128676315293),(552,292764215503298592),(553,9408947493957323702462),(559,106115691282591),(560,9261094287949012394078),(561,105015642783903),(563,140200551743647),(567,9408965512752537133215),(579,8560158545545971048583),(580,7121271975399778427030),(585,178128199131145),(595,74356870862035935812698271),(597,74357129229057803783684231),(604,314465183056012789434441646124),(606,224306412503116),(615,572008834085085206),(619,5132021612429292696282166200573972),(625,71334740861516989099909265),(630,118203875909655),(633,314470018906910242585411444806),(635,224854020571180),(636,14765711556),(645,106115154485405),(651,8302034753246746378385),(653,123709689569425),(659,1751949738842415122),(673,38387232159450402621153321),(679,122060220711062),(682,4279914870218672021529),(689,67294236325151776694114821531589247001),(692,1819515279198765102),(698,1837515932202229766),(700,9371954918370892693659),(701,1121531562716111001),(703,9408830389920510238877),(715,123709890871453),(718,1139540462795194525),(720,67103020796430335752716433),(723,314473343563594647257966305312),(730,122060219670551),(738,409875950441062425),(744,179774043832364),(761,123709488013469),(764,572024229395554366),(777,468430992873758767),(779,125358419640452),(785,38388006873149807557795878),(792,33551565774483883175895122),(796,727940178971584252433408524294),(797,468430992672546863),(799,140204444541154),(800,4280131070491999150116),(804,15302303891),(806,544968543952085012),(821,1121531562514907305),(823,1117020816129425449),(828,901257829137542566309928443924),(832,139104127328388),(835,626473226191728011716364329117),(836,8449626711987856973988),(842,463926291520200745),(843,1143983032614223932),(845,1648386740299874343),(853,9408965504507206557855),(854,9334881263145949929620),(859,68009715161141307633746065),(864,3246865665346995552261),(889,563017030878896181),(907,77078282130749907755303060),(908,1044962114592628775),(909,5132024103121221598290560886759581),(910,9408947493956786569375),(915,31435871794158843363450912),(916,3800308532600386084889),(930,4685972946511357853718),(937,7674552683927042113669),(941,572025878662783005),(946,7674624745369370738828),(955,213856219611140),(956,571987391796207641),(957,216055242866692),(958,572025878461554743),(960,213858904293420),(961,9372080983420290474079),(962,222652312633348),(963,3318039),(964,224851335888900),(965,7748447747163028619411),(968,3252489),(969,3318025),(970,3350793),(972,119860861976724),(973,1783495277937418316),(974,9076843046386135253078),(975,122609975935006),(976,995348850271780896),(977,4280113054993441464356),(978,4612122915974922108945),(979,3318031),(980,3350799),(982,2515249074903823188992562502352900),(983,12953534641),(984,7674633752568625479820),(985,3318037),(987,3252503),(989,3320765255823988736044),(990,69825297104955),(991,869283249036443676),(993,1040453574142902404),(995,3219749),(996,3252517),(998,69827377872990),(1000,3252519),(1001,66498484090639526938181777),(1003,3350823),(1004,216057927548972),(1005,14646976032994075500562),(1006,217707194990636),(1007,544994935452770340),(1008,222105241501740),(1009,14765711508),(1012,7674633752569565028492),(1013,828761849185288349),(1014,837765198739808397),(1015,53198639737299335484866695),(1016,213861052039244),(1017,31435871780665638412476448),(1018,17531416866987303042596868),(1019,5922750836580945777829956307550212),(1020,220458121805900),(1022,463906499438460975),(1023,463901001544548359),(1024,2089231806845254059076751080964100),(1025,468430992672694351),(1026,92918531629193),(1028,69825297129531),(1031,3350847),(1032,869295344739147911),(1033,8412530541509596594201),(1034,7674638256168252850309),(1035,292766964148076561),(1036,140202431144134),(1037,3318085),(1039,68725651431484),(1041,3252551),(1042,3318087),(1044,222657145061452),(1045,1787978535861379090),(1046,217709342736460),(1047,1801492083522560018),(1048,1837518131762454546),(1049,122604070322238),(1051,9335088447419096809500),(1052,8523224525002509566087),(1053,3285329),(1054,3318097),(1055,7932969247039242313876),(1056,995399429887311988),(1057,544992186538844167),(1058,120960709066900),(1059,3318109),(1060,3542193746400837730332),(1061,4990042279903893563844248003068052),(1062,74357424422001728390611081),(1064,8523251547150365327510),(1066,9076843046387410083975),(1067,1044961022799061125),(1068,4464598510126361813012),(1069,69218235035286125534937148),(1070,74355727132375417971966087),(1071,3984965149812410720297),(1073,3285357),(1076,3837377668281373466665),(1077,4686035998007867203613),(1079,1134992872366907445),(1082,125352446599209),(1083,287220224957064504800886964228),(1084,287220224957064504802296365062),(1089,7010591510958125006983),(1090,14610114074992051601452),(1110,84122639171612),(1122,314473343563621669405888995360),(1134,833250047327371304),(1142,14765162565),(1143,40877493286884628375772194670289092628),(1145,8302025743298712887456),(1147,16979574880),(1150,6789122479188067024919),(1194,292766964819157021),(1196,689131017068421254),(1197,84122438606985),(1198,69827377741886),(1199,572025878461472799),(1200,69825297276990),(1201,436896997308620825),(1202,7121289988699581522068),(1203,1148544913002610895),(1204,572025878662799391),(1205,7564052382712138514580),(1206,7121298997547969544253),(1207,314454301432251563378183651334),(1208,1071984270166614182),(1209,67624126308374),(1210,572008833413799961),(1211,123710025072799),(1212,423386749323337750),(1213,512564606734553706001419346056),(1214,16846127252),(1215,34088551882774),(1216,1148539965200285846),(1217,140202162249881),(1218,62870636653085369849487502),(1219,572025879938170940),(1220,87421443301508),(1221,373834506756661273),(1222,3763487110841554247684),(1223,8301863582922177691784),(1224,7121271962204766388360),(1225,495453140528439366),(1226,120960373399705),(1227,292766963879641105),(1228,455608181404255965171851526174),(1229,4464548966684452061216),(1230,67102135271650004401569934),(1231,9408668240539762811030),(1232,8117414157133615865989),(1233,833201119059836952),(1234,7932955736791659724950),(1235,845947320493142246789927616106522951116402097202410302626330054803460),(1236,69826371108947),(1237,9408668240540568223894),(1238,572024229194113079),(1239,16321605477540953080250372),(1240,57429843203460139597349006),(1241,125355600846953),(1242,1112492474403037332),(1243,70124818818631641123307656),(1244,52839165864339650265800111195896971294),(1245,1116976830227611700),(1246,563009333223759925),(1247,103366442524819),(1248,99515802632324),(1249,855784545856987271),(1250,391848905400533023),(1251,8560329705973257527462),(1252,5866771764703707332743),(1253,139102315061396),(1254,14832746653),(1255,123614657439076978249580550),(1256,105015844151461),(1257,1139511323186667673),(1258,7010591510958125162646),(1259,140200551833772),(1260,725165861937872960),(1261,725163659088871452),(1262,8301741982433502462088),(1263,1013428126947205270),(1264,69825498669118),(1265,7932928714642126086279),(1266,6789217058628868120709),(1267,14430011540),(1268,572005537026596895),(1269,1121531562716209305),(1270,689133764974657566),(1271,7932928714643804045462),(1272,100615582834820),(1273,4464548966684451979286),(1274,689131017068421252),(1275,522450545815232532),(1276,4612235521360111607837),(1277,4279937388216808874004),(1278,58337681405931764137058461),(1279,10000318516),(1280,7084252354570109820981),(1281,2039932),(1282,10268876934),(1283,16711999672),(1284,86321931657350),(1285,553994437119369286),(1286,563013731270230067),(1287,572025878931537980),(1288,126458804101254),(1289,571992890495352870),(1290,6789122481387425824901),(1291,5152286701149998147341654684778638),(1292,83023128215684),(1293,9076816018191502762162),(1294,562979093835186205),(1296,711652310518341665),(1297,201766424133708),(1298,4095636601008770613294),(1300,125908846616709),(1301,9076834030390988685446),(1302,126455112474729),(1303,571992890025443359),(1304,572010483352469535),(1305,31133160660864922755940356),(1306,2140029502323630850052),(1307,139100905971886),(1308,110621398467688930677891135),(1309,136904768413849),(1310,3763563672035219521540),(1311,522450545815232548),(1312,4538421519069932724260),(1313,4685909892270431813702),(1314,1139531116677685405),(1315,34088551882790),(1316,828750302635262087),(1317,74355727132377067642077332),(1318,3837377660034230853670),(1319,74355948497810652302508182),(1320,571992890495377446),(1321,140204578291884),(1322,4685909891719534927897),(1323,869299744127836317),(1324,218254266122244),(1325,549700692145356836058130727057),(1326,3579064689608527888401),(1327,9076816018191838306482),(1328,201764276387884),(1330,4612235521359776161861),(1331,571992890830749727),(1332,846777897297813668),(1333,62870636653085369849487496),(1334,66497856896837421320347788),(1335,127004800630824),(1336,1044961022799421613),(1337,7674633752569565028488),(1338,103915996954781),(1339,292764215905927199),(1340,118210789040275),(1341,828761849185280148),(1343,69825297104947),(1344,4612122919274195165209),(1345,3247018815225137127449),(1346,4989965520064675247398296608243799),(1347,9187550532977523703905),(1348,6715326459403781218327),(1349,38387896237737305700835372),(1350,30240126844950),(1351,14094073949),(1352,14093623317),(1353,3579064714900986667039),(1354,66497856775239681491239059),(1355,3247018808627060588566),(1356,4612208486565724725268),(1357,117661570228391),(1358,1044961022799282309),(1359,562982942461566996),(1360,139644487065687),(1361,3247018808627060588569),(1362,6567757048903082606739),(1363,2039934),(1364,1121465034477371452),(1365,100615985537171),(1366,1126035161940942995),(1367,824246153520529555),(1368,1144019871287582878),(1369,66499000599473590939918484),(1370,4686022487208985485344),(1371,1824002384541089808),(1372,4612122919274195181597),(1373,66497856833787026402869393),(1374,9076811512392852299974),(1375,118209782145156),(1376,79167588868105),(1377,129757876101284),(1378,824246153117843588),(1379,9076694401758298259591),(1380,66497856833789775383339156),(1381,38387490413869084560539692),(1382,8781695141208258961583),(1383,6789217068524942598277),(1384,572025877991710751),(1385,4990042272347147856988088550359193),(1386,9076838540034976899143),(1387,100615985488004),(1388,828750302635278469),(1389,13154549853),(1390,136904701681848),(1392,572025880273715260),(1393,9408708773487305965734),(1394,846777897163235461),(1395,66497856896837421320347796),(1396,126451958226985),(1397,135254360244374),(1398,7010483411371250794591),(1399,115461875736729),(1400,1022418282630906004),(1401,118210654806169),(1402,609136019573626447386241253544),(1403,1472738107891236910),(1404,628947895979257966596365402260),(1405,8449437547608159715461),(1406,292763116058705949),(1407,76473819184913246393303190),(1408,495453140528439334),(1409,66497856797758229383905413),(1410,544992186539229222),(1411,1121527164602982497),(1412,139103322169492),(1413,9076870068535266418886),(1414,115458654150789),(1415,7121271975399778410646),(1416,69827377872958),(1417,572025877991792671),(1418,9297978754048064987190),(1419,9298194926832661831741),(1420,138548934615101),(1421,1148518522441425049),(1422,1130533264211607716),(1423,572025877991768095),(1424,136904768676024),(1425,571992890360979485),(1426,32946549349750620708782124),(1427,19275915559573569869821912760382242852),(1428,1144014365272825887),(1429,100617462030469),(1430,9334876759545986932884),(1431,824251651749724292),(1432,138553766912117),(1433,14161068164),(1434,100066161860671),(1435,562985691240456221),(1436,118210789040263),(1437,4612122917624928198688),(1438,31131979875570177766735876),(1439,106115355779217),(1440,1787959290313760772),(1441,7121271971551084273725),(1442,9224493560170953719986),(1443,3246771088105553330181),(1444,3579082731499056005151),(1445,9408654724793481027741),(1446,2109588495269298967992738181750792),(1447,14765670533),(1448,7932901679850289528979),(1449,968373436358566035),(1450,3579082729849251667993),(1451,1744440747103489872843257378029572),(1452,25993897505195122300600324),(1453,7268863942938726662278),(1454,47832917008403),(1455,34088551653395),(1456,968380035039142047),(1457,4464503908144431472665),(1458,32071479521656861362491207388598837268),(1459,4685909893919765954589),(1460,3247018808627530489881),(1461,37478951172067865758367772),(1462,1918587496001439842308),(1463,108313439338637),(1464,3579064702802667421716),(1465,5903665252851260727429),(1466,846777897163423897),(1467,120960373399709),(1468,139102315258013),(1469,7121271962204766388372),(1470,1040449725517054102),(1471,1139548160517439645),(1472,3837386691973973729321),(1473,572017632325591071),(1474,120960373399685),(1475,122609976574111),(1476,83572547723273),(1477,69822679752751),(1478,247725470047715335),(1479,1108003719927685270),(1480,136904097587350),(1481,69825297080351),(1482,279253417023758361),(1483,14646962519995230396420),(1484,55616823417926319323906193),(1485,32945590042491546430193692),(1486,14094540948),(1487,292768063391268881),(1488,38083524784860919274766366),(1489,123708817047700),(1490,178126320082948),(1491,1108007568553951367),(1492,68916889231285583149793437),(1493,999917328669024391),(1494,999917328669073543),(1495,436884901674221599),(1496,136904097587335),(1497,968387732626989206),(1498,563013731270230075),(1499,74357461301979076927676551),(1500,9408965508355497582782),(1501,69827176046639),(1502,69825296998447),(1503,1139538264443338916),(1504,614076294861681134167680811156),(1505,1108003719927357575),(1506,4686035998007800373303),(1507,4575283472122610548785),(1508,4575283472122811891761),(1509,69218234859628143518851122),(1510,139102650605721),(1511,58337607600936672474431647),(1512,167679415926828),(1513,2361444477154332344336),(1514,35062833733974056664997893),(1515,405368501919383568),(1516,941305654743367768),(1517,3579091739248066551833),(1518,138003609215111),(1519,342311506240749574),(1520,292768064666312729),(1521,122060220588185),(1522,571992890830741529),(1523,4280131071041889673284),(1524,292766964819157017),(1525,122060220588191),(1526,2072702),(1527,968373436022988947),(1528,19042574141505591390339090),(1529,468430990793400358),(1530,563013731270271035),(1531,14765162643),(1532,30239858483222),(1533,247725470584791078),(1534,571992890830938160),(1535,571992890495377430),(1536,1108007568822427783),(1537,127008492937366),(1538,136904701313193),(1539,7563957791726800871560),(1540,436884902144081949),(1541,3579082729849721454623),(1542,120960708944025),(1543,9076622340864584368191),(1544,1108007568822427798),(1546,7932955736241568268438),(1547,9408708772936409096342),(1548,139103322169540),(1549,8523224525001905586323),(1550,828761849185206425),(1551,887310291930628229),(1552,9371954918370355814558),(1554,828762948898160788),(1555,30829748465705265861550086),(1556,9408663734191356371094),(1557,846777347407683732),(1558,1031424932129874068),(1559,562985691710398496),(1560,3468384250457051414550),(1561,9408654726441876037777),(1562,8523251547150365376678),(1563,9408911461862038323398),(1564,71939646596776409689276550),(1565,38386715538020300621275180),(1566,71335183677961894102401192),(1567,1121496924677243037),(1568,711647912471830561),(1569,3468384250457521315865),(1570,4464548966684787662880),(1571,16617114660564635238629881849370001412),(1572,563000534513369133),(1573,3247018815224130453511),(1574,1468229559052197894),(1575,38386973837479376276873238),(1576,4686017978110256078873),(1577,562985691710218269),(1578,3246919706893256671252),(1579,4685968442364189663254),(1580,3246811622151467204625),(1581,64986552030352146263359623),(1582,1139534415212748953),(1583,950360688592978068),(1584,3320801288470640820242),(1585,631423777755100336306609701014),(1586,1121523862712123545),(1587,572025879535558743),(1588,436899747228540953),(1589,136904701305001),(1590,138003474841748),(1591,14764515349),(1592,12839492372788973019164),(1593,38387859321730061237231641),(1594,38386973837479377350811680),(1595,21103847341169899244127726452871413766),(1596,58337460022474984337358984),(1597,463926290647785513),(1598,454892702778163205),(1599,396364600662237203),(1600,128106796458149),(1601,4464503909243540373512),(1602,26599172247387013847777286),(1603,3468384250458863247379),(1604,47832447107091),(1605,3468384250457051414553),(1606,8301904129062719357064),(1607,4686036011202610954269),(1608,1144031963700273247),(1609,125356339265668),(1610,4464548966684452077590),(1611,117655865139289),(1612,110016824845891427021455428),(1613,292766964148019217),(1614,869295893689606294),(1615,122060220211335),(1616,1040455223410417811),(1617,69826371084375),(1618,572017629976780822),(1619,3763487110841554223108),(1620,38386900045993434027507756),(1621,124809335308436),(1622,436900846807654432),(1623,30829305680793252013326340),(1624,191870819483724),(1625,37480131907819716311875612),(1626,572010483352567839),(1627,9371954918371362455710),(1628,132045178619909362844486364537723604549664),(1629,71939646596753318401589398),(1630,110016824841387825380556841),(1631,1475820599486753849348),(1632,2353007120167293719528285115924486),(1633,14905261978522136944672),(1634,4612122919274195460125),(1635,4686017983609291030598),(1636,4058752127205888016406),(1637,122060220588179),(1638,4280099517803394310164),(1639,1031427681043259561),(1640,1783478785128718412),(1641,1648378493358686257),(1642,1031424932129742981),(1643,9408965508355497320620),(1644,391847256133115929),(1645,671102868623106084),(1646,140203236565158),(1648,9076870068535266394247),(1649,3763541157889266212870),(1650,74356870835014338048475289),(1651,828750302635253896),(1652,463904850171043881),(1653,2576175541549621358743060123844639),(1654,8301904129062719258757),(1655,828750302635163781),(1656,1071984270166507591),(1657,572025880273846364),(1658,3247018800378709876743),(1659,4501528025423814213651),(1660,3468384250458863493139),(1661,968375085223272584),(1662,7932928714642595979400),(1663,572008833883758630),(1664,139103322169477),(1665,38387232159441056772317225),(1667,436884902143983641),(1668,126457663250599),(1669,572025879938302012),(1671,2576175538225075449395465706487852),(1672,828750302903738518),(1673,454896551270432809),(1674,126457663250575),(1675,2089231806845364757556692634509333),(1676,17531453733450004876681220),(1677,563013729055580196),(1678,572024229798355023),(1679,122408203811973330150506500),(1680,3837377666631099293704),(1681,69826370871355),(1682,1842033274382549031),(1683,143617668984422448746939432964),(1684,563013732344258651),(1685,1842020078028251140),(1686,563013732343963701),(1687,4612122903329531928601),(1688,30829748429675369062522886),(1690,1819524072808636460),(1691,91813382119446),(1692,66498188942734347585355909),(1693,554003234286264358),(1694,33551012273072582468943916),(1695,3579064714899979952159),(1696,240189082819664412155060797484),(1697,14647106637931078631428),(1698,828746454143139973),(1699,287221736446443472858439368745),(1700,63475357754257671850197139),(1701,436884902143926289),(1702,3247018792682128572423),(1703,98531291680769657035685929),(1704,14905541204448350019613),(1705,1012666085222314956790849224708),(1706,572025878461669447),(1707,4686035993059998187599),(1708,4612235521360380043309),(1709,3837138962656105013265),(1710,31435318328795581733175303),(1711,76473265944723366846775390),(1712,36876517642827479434805287),(1713,274854124593148583168899940393),(1714,42041906541093673257339450227298640022),(1715,55617340012335922936791142),(1716,3726535066004918345748),(1717,30527775292244086690578438),(1718,4280086022948169146423),(1719,9408708772937214402710),(1720,74357498236005667501957255),(1721,106115691372716),(1722,74356059178275094828253334),(1723,468400752277233669),(1725,1837538475210555468),(1726,15053115172981817532478),(1727,59847953106111429574983815),(1728,69825297096763),(1729,140203236565190),(1730,9408695262138332397718),(1731,7121267459154894831764),(1732,1783461190794838047),(1733,725166961448943632),(1734,16979329088),(1735,200662080077828),(1736,287220224957064503152223617030),(1737,824242854582960260),(1738,129757876101316),(1739,98530332310453589293457414),(1740,16321605477540953281576964),(1741,869283249036984348),(1742,7010591510957521100935),(1743,1819489987813892140),(1744,76471236537145840095379486),(1745,3247018815224130478087),(1746,1044961022799356068),(1747,125909249401001),(1748,4462608015089444886276357775138964),(1749,554006529867948068),(1750,1819489987679658030),(1751,6198808639032118452264),(1752,4612208486565724725284),(1753,4280113056093489889316),(1754,725163654659670032),(1756,562985691710447648),(1757,53199193144132843315757192),(1758,3246771085906328821767),(1759,12483698857),(1760,626464157218668824716580651153),(1761,14315123785353289572356),(1762,140202699489439),(1763,454899300049502253),(1764,1013398437112283152),(1765,10847144917140509089798),(1766,8523251547150365376681),(1767,7010591510957722427527),(1768,761192459464155270),(1769,6789226074075533926550),(1770,4280135550448905371693),(1771,906210496653136089734894305340),(1772,123707944042560),(1773,15100510272),(1774,572024227247915055),(1775,8301863596116719902868),(1776,76775866172376166591283348),(1777,274855634311405921422960656412),(1778,9076843046387410395302),(1779,3247018800379179769876),(1780,29319956398883712532529156),(1781,79169199546393),(1782,572024227046481959),(1783,30829305680793252013350916),(1784,6752228994339518447752),(1785,716158662817661060),(1786,3837386691973973352455),(1787,1035927981732978822),(1788,4021840609816753848364),(1789,19647369056666438735020036),(1791,66499000473372251483439244),(1792,255033179546521786635035754500),(1793,3246865665346995625989),(1794,74357498236005666696560806),(1795,70126220757663846895968406),(1796,53198602834803988945272968),(1797,3579064689608527872017),(1798,8523251548799699968166),(1799,8264843959344669401113),(1800,8523224525002106986646),(1801,3579091737048439324689),(1802,19647295310230786880356356),(1803,3246811622151467220999),(1804,4279914870218672152617),(1805,563017031751532604),(1806,1130507972356915350),(1807,67103463518288104782012566),(1808,4279883343371408932869),(1809,702645111263600673),(1810,1022421581367271574),(1811,71335183686970743228629160),(1812,4706091011659818522455006903984210),(1813,126451958227045),(1814,126459139006569),(1815,522446696249196563),(1816,3247018787734326247443),(1817,3247018787734326247431),(1818,67294236325151776694114821531589246982),(1819,3468384250458863247367),(1820,14905541204448148553760),(1821,2072696),(1822,16980353230),(1823,16979828883),(1824,120959433744517),(1827,14905261979071758606377),(1828,981896879624298639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728200,get4 s2728200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71e14981c709ad 0x1a3403e89711509 0x1b144b08747084e 0x1afe38185b91c52) (w 0x24542ae827b0896 0x1d9c14984d7038e 0xa4e3318292838f 0x135e1f283f50fc1)) (q (w 0x15aa0e3c293038d 0xa4e2e185230e26 0x15ae1f483fb0fc1 0x226c4818769038d) (w 0x1cee1988356838f 0x109c32786e11869 0x315c4b0849d0d1a 0x1d8e38185470a96))) (q (q (w 0x32943468cf116d1 0x49c69b855d024e 0x1e5e2928cae8eff 0x33d416183c31a61) (w 0xdf4641864d05c6 0x49c19782e919b2 0x1c6462b42c38aba 0xb0a38cca551862)) (q (w 0x49c19782e902c6 0x71c3178c8311e2 0x71e07e8a9482c7 0x30c42a384430f2d) (w 0x120a3cbc1271886 0x1fee1f78353057a 0x1c620b1c1631251 0x58a38cc5b9024e)))) (q (q (q (w 0x1bc466641638ec2 0x236e2ad89228de3 0x27ca0b1c1631135 0x23d6098837d0086) (w 0x131247dc55d1251 0x1244434493f892a 0x1afe13d86be92af 0x248a50fc20908fd)) (q (w 0x1abc39f4a278ece 0x1b7c6f28647081e 0x1afa531c9cb0db6 0x13c44c64a7d8cc6) (w 0x3b40b089f318ae 0x5862dc855b01ca 0x313463885231485 0x494695882710a6))) (q (q (w 0x266c639816102d6 0x58648589010412 0x3ac317872514fa 0x29f62dc855b01da) (w 0xe2465684271af9 0x151c08a815f1a56 0x272c3718521198e 0x3b407580e11166)) (q (w 0x24a4381855b0b72 0x3ac317872502c2 0xefc2dc855b01da 0x5860b18a2714fa) (w 0x272a53ec2390531 0x1da40b049cb8a42 0x49470b416191e2 0x198c38c8d8c950b))))) (q (q (q (q (w 0x19442788d4e952b 0x16e438c89f318ae 0x20843f082bf1b1a 0x25bc3bd878506aa) (w 0x10f454a88df04c6 0x33645ff837d0886 0x49c317855d0dd6 0x2ffc48d4821865e)) (q (w 0x49c07680e51042 0x5860b0816311e2 0x208611c8233188d 0x2a5624783171b81) (w 0x152a0b0c76902c1 0x49c61887970086 0x10642d58a948f2f 0x1d840b044198436))) (q (q (w 0x11fc216830682c3 0xcbc4104a958906 0x2b7e6d68cc29043 0x2632609c16111ed) (w 0x272c2a385490b6e 0x2a224c6c62f02d6 0x9ec5314a89824e 0x298e2d587030cc6)) (q (w 0x359436e89a70711 0x4540928e110566 0x247c1df8209131a 0x1c0c1b880e501da) (w 0x298c47585ab0376 0x38460980eb1182 0x1da40b0875502c6 0xec27387ac91d7)))) (q (q (q (w 0x31a40b58601195a 0x4840f989630b8a 0x1d5429f8c9111b2 0x58439288eb131b) (w 0x23ae609816301da 0x2b7a4d3c9cb1b45 0x223420c891f0412 0x32bc1458a5d0776)) (q (w 0x109c17189a70f0a 0x49c1978cd906fa 0x38431788c1121e 0x39407680eb02c2) (w 0x1d544758c1302c6 0x3b40b08725131a 0x1d8447d8c1302c6 0x148c2a3416191e2))) (q (q (w 0x226a1ddc5c302c7 0x1eac078416182c2 0x149467c44198eee 0x23ae1078dc08eef) (w 0x10646cc85250a8d 0x110c12f8a4691f7 0x269e56a8544931b 0xb40148df107a5)) (q (w 0xe7c09d8c1a87a7 0x25844d3874c9397 0x2ee05080ba934f 0x133a531c9e91191) (w 0x2e32097c5cb025e 0x31bc1a945cb8262 0x13dc0d24ad590d2 0x2b7e6b98850834b)))))) (q (q (q (q (q (w 0x15ac07380ef0f09 0x2e361978d128ad7 0x2f7a609c0ef18f9 0xdf25efc3530666) (w 0xbea60dc32f04ca 0x196c7134c238d4e 0x15e40f14c438cf6 0x15e6053897b03b6)) (q (w 0x226a4bdca5d110d 0x42c4b24c478aba 0x7a62ae81e892cb 0x248a29dc6d50a75) (w 0xc6c0114c4d8ab2 0x135c66140238566 0x162e2c5860298d3 0x31a2637c2ff0901))) (q (q (w 0x3544241445188a2 0x2d9c41483070902 0x120a634c6010b4e 0x17c3c44c7189ae) (w 0x38c471984bd17ae 0x32b45b380eb02da 0x302a661c5b90c02 0x2bdc2524c0b83f2)) (q (w 0x331c31b82e709e2 0x25843a68a7f06f2 0x16e462784330262 0xf341a787de95ef) (w 0x23ea627c4831ad6 0x1846904ccd9aee 0x31ba5f8cbf10fea 0x10f463b4c6f886e)))) (q (q (q (w 0x31de19785cb0eee 0x25ba20ac41511e1 0x31dc1aa85cb0f7a 0x26ba3dec32f0eee) (w 0x57c00e8d5d037e 0x1b3453f833312f2 0x21a411c8d1306a6 0x1ddc20c41bf8f7a)) (q (w 0x26be0a08b0e8f7b 0x32b469a85a7156d 0xc14185847f0c02 0x2ade2dc85590906) (w 0x42c1ca81411bc1 0x256e4ad8578961f 0x1e1463bce030399 0x10dc1048dad107a))) (q (q (w 0x148c2a3811b13c2 0x337e3b48910907b 0x1e8c658ccb10b25 0x2dd61d38b7499e3) (w 0x8e46898bdf10d1 0x2f7e0308d2a90d3 0x59c0b5805d0f59 0x1845a34cf99a56)) (q (w 0x341603086c0968f 0x2312686c49f1325 0x202463448c58ab2 0x15641018cad18d3) (w 0x238466f8bed1a67 0xa7401c8ccc9a6f 0x19e611c8679149a 0x31142fd820b17ad))))) (q (q (q (q (w 0x333666f87251962 0x13126a8cd370ab2 0x1f5c1384d658a32 0x8d46908873052e) (w 0x9c64d68a8b0d32 0xa5c067823b0fe9 0x9c430486370d9e 0x10423c8477037e)) (q (w 0x10dc4d685470a8a 0x11d46b18e34837f 0x10dc32c8ab71b5a 0x9c62ac899b188a) (w 0x22cc20f8da10809 0x160413888ad11e2 0xf6c4d681bf188a 0x202438989e11946))) (q (q (w 0x15142a3804117da 0x1ba466f8d510a46 0x34dc2ac88e10cb2 0x1b0c3048a8a87b7) (w 0x134430c8477846a 0x187a23cc4d50f46 0x1334264861908ee 0xf6c5f684790bf6)) (q (w 0x238432c86e919be 0x107c20243db8ab2 0x19e445688b311e2 0x211c431830715ee) (w 0x17ec2c08593109e 0x57447086590e4a 0x79c40484bb096e 0x1d5449688c503f2)))) (q (q (q (w 0x337c2ac83db1a6e 0x13ac4d48cc6880b 0xf6c496840509ce 0x16e45f643db8eaa) (w 0x12f21edc3db080b 0x2e9464c447799f2 0x152c695881d10ce 0x2d1c23b84e70a8a)) (q (w 0x31144cd88a70b0a 0x156432c8d33195a 0x297428945938406 0x11dc41a8d2b0c06) (w 0x11de2ac87f1097a 0x164a011c0a70045 0x238439287551542 0x3334289ccdf07b6))) (q (q (w 0x20240df45938ab2 0x159445387470e96 0x1ba430085fb0412 0x19e629185590cb2) (w 0x363a3f8c3db1135 0x1a5465e8c85002e 0x21a41f78161129e 0x356a3fac7250692)) (q (w 0x6e4107888d0616 0x11cc5e08231059e 0x1fd447f841f0222 0x15a2167c8c111b2) (w 0x2fc436786090ac6 0x27846518c6f04e2 0x49c08d82cf1012 0x16042b287f10b8a))))))) (q (q (q (q (q (q (w 0x19643748707188a 0x15142a380410a26 0x164c33c85590a46 0x238466f83db0eaa) (w 0x27840df8ca284e3 0x82445388090e26 0x337c2c9852304e2 0xf6c47086590dd2)) (q (w 0xb3a0dfc5590eaa 0x258c2a581250236 0x169c2c084e7114e 0x337c3838c451336) (w 0x144c1ed88e10cb2 0x9c60df85590eaa 0x16ac088841f061d 0x228c3478d0c859f))) (q (q (w 0x229c44782cf02c2 0x6fc13881e70412 0x196466f84730e0e 0x1d5428983db11c2) (w 0x1334264885e837f 0x11e416785fb112a 0x79c10488a7111e 0x1c1c0df84b7195a)) (q (w 0x19643748cdf08e6 0x144c1ed855911c2 0x2f1c5ea41bf8eaa 0x11dc030829102da) (w 0x9c62ac86590dd2 0x8c411c837511fd 0x1334264861e859f 0x9c41678cf10c06)))) (q (q (q (w 0x16c445388c10412 0x1d540df85b90b6e 0x337c23987070e4a 0x156447086590dd2) (w 0x31a20dfc51307b6 0x9c610185b90ab2 0xb3e10183f1156d 0x23120dfc1bf1249)) (q (w 0x20f455b430f8b72 0x148c2a381250412 0x120a1bac5590b72 0x32b21edc3f5060a) (w 0x11de2dc85590406 0xb246af868d0d75 0x19ec32d860b1886 0x1d1c17586988593))) (q (q (w 0x1326362896108f3 0x15142a3804119c5 0x16c42c28c448a27 0x32b41388bec8ad3) (w 0x337c47084050ab2 0xa5c1a586ce8b27 0x249c23a86370c66 0x23c416486eb156e)) (q (w 0x278465189d30a8a 0x32cc48185230aca 0x24b4459830f15ee 0x32b42c0850d11c2) (w 0x6fc3928c450c02 0x337c3aa85930ab2 0x24b2164c7551542 0x32b43928cb1118a))))) (q (q (q (q (w 0x1b6c5bf434b8ab2 0x23c42d3c41f16f2 0x226c459892d06ea 0x31141a5867b0c02) (w 0x6fc47087550ab2 0x101466f85930592 0xd2e18d85788593 0x504557846312b5)) (q (w 0x23ac48182b30636 0x221c57b85ab020a 0x14fc49688b31196 0x80c0fc81e70ab2) (w 0x1d5466f82c90416 0x82444d43758be2 0x337c16483750af3 0x1c0c1ca8af88593))) (q (q (w 0x23c4481849913e2 0xb3c57b862506b6 0x1564516892d0c16 0x337c459865108e6) (w 0x23840df867b0eaa 0x1c2c54542cf8592 0x310c61e8b7f0576 0xc3c57b890313a6)) (q (w 0x19ec3288cdf0ab2 0x24b4516860b0c5e 0x6fc16787550592 0x14642ce84c486eb) (w 0x1a8461e86bb083e 0x221c47582b30636 0xdd40fc820b1196 0x28b43058625092a)))) (q (q (q (w 0x19ec16785ab020a 0xb243288cdf037e 0x24b423b8270859f 0x1d5466f88e11166) (w 0x28b42d3816084e3 0xb240df867b04e2 0x19320dfc405059e 0x1d320cec19d0336)) (q (w 0x2bdc4884271888e 0xb262ac8bed0ed2 0x2c8c21c89e11961 0x32b42fe88c51222) (w 0xb7418442cf8ab2 0x2d9c1f88afd08fe 0x36b440b81cc8637 0x1ee43c387d91076))) (q (q (w 0x18cc54541cd8f6a 0x31c06787fb0d9e 0x10dc02081cd0266 0x278465185470a8a) (w 0xc6c65885230e26 0x1bac16789111012 0x17f430088c502ba 0xc22067c559195a)) (q (w 0x10e451889e1177a 0xc2463841339726 0x23c408586ad05b2 0x32b44628b671052) (w 0x202414588dd0c02 0xb2439280cf1222 0x2fb42ac81bf0ed2 0x22bc08a89d4839b)))))) (q (q (q (q (q (w 0x100c3568547084e 0x32c4478852313c2 0x33c46e81cd115a 0x1c9446285fd195a) (w 0xb243b481bf0516 0x2e62067c55917da 0x50444388b3020a 0x82c4658903073e)) (q (w 0x24440e6c1f90406 0x1da40df82c9019e 0xb3e4f8817c819f 0x1d5449688c50265) (w 0x4ce2ac8cad0c02 0x232c0a08dd30e35 0x30b448141338266 0x350a184c8f106b6))) (q (q (w 0x10a43ec412b8256 0xdd636c864e8637 0x1e22067c405019d 0x1eb2202c0ed01ca) (w 0x32b42a584e70b0a 0x162a223c6010bfa 0x1942238cd10a22 0x38c52c877b0f1e)) (q (w 0x33c44d44478026 0x161641287d488ef 0x5ac29280ed197d 0x12842ac8c9502ce) (w 0x1eb22c5c5590a96 0x32540b3852301da 0x164e2ac8cad0bfa 0x17144b1849f1965)))) (q (q (q (w 0x31da2cec55916c6 0x201c405877b1076 0x46c36783310892 0x15141758633024a) (w 0x15944f08ca3192a 0x23146618cb30a46 0x32b42ce86eb0896 0x1c942ac86010bfa)) (q (w 0x112e47882c908ee 0x112c0678161124d 0x167616489028897 0x152c287803b0b25) (w 0x1564300858b02d6 0x2f5c02f8a328b17 0x1564075856902da 0x1fcc6594593893e))) (q (q (w 0x169e36485231316 0xec223852516d9 0x59c2a3854b0026 0x19ec35d444782d6) (w 0xbf462789250cd2 0x1a3431984830d9e 0x2784651883d086e 0x1bac286892d1012)) (q (w 0x32cc2b28541024a 0xa2c2c5811b0b26 0x1c9424f8601195a 0x11dc0df85590bfa) (w 0x32b439285a70a8a 0x156423b85fd0c02 0x1506225875511e2 0x32cc4f08a391945))))) (q (q (q (q (w 0xc3c2b18cc310e2 0x150447c8755129e 0x112c30085fd195a 0x58423b85590e4a) (w 0x33e3aa8aa1019e 0x28da223c559088d 0xf8450f842713aa 0x2cbc154444b8726)) (q (w 0x1cfc02b86b30d6a 0x3fc1228aff02da 0x112c6158a6901c2 0x4542ce83931656) (w 0x337c2fe84470b02 0x6fc14585590e4a 0x111e067834908ee 0x2cac59688111381))) (q (q (w 0x1d54648890f123e 0x3c2318dce8a83 0x30ac53480ff048a 0xe4c5958ad70896) (w 0x15043aa8c91121e 0x6fc29f84470b72 0x26c06784770592 0x33e716809b88ee)) (q (w 0xb2648c8653122d 0x111e29186311945 0x112e29680ff0a6d 0x20242238cb91335) (w 0xc241f88483177a 0x1564101830f124e 0x4ca184c92d0b72 0xc2445981cd0b56)))) (q (q (q (w 0x16e41cf83710ca2 0x337c0678755125a 0x4ce04d81bf0b3a 0x1aec15e868d1371) (w 0xbf45de8d35101e 0x11fc25e88290a1a 0xc3c4cd8cad0906 0x80c1f88b230ad2)) (q (w 0x7362dc85590dd6 0x32b46598447124d 0x15641878c451336 0x24b40e685790b72) (w 0x1c9447881330eaa 0x19ec66f809b0ca2 0x9cc1514133819e 0x333c2068a371b7e))) (q (q (w 0x33c0998393049a 0x167404d8651037e 0x156435f892c819f 0x33c3aa809b0ca2) (w 0x383204dc1bf0b3a 0x248a067c9b708aa 0x38c43c2409b8136 0x120c216830701d2)) (q (w 0x4ce2ae81fb08fe 0x26a0dfc30b110d 0x49c5ff409b8ece 0xc2607484d6839b) (w 0x379a187c52b0afd 0x12842a5440d8aba 0x14946434447824a 0x191454d864688ab)))))))) (q (q (q (q (q (q (q (w 0x1506219877e88ef 0x22ca2b1c43708f9 0x10622b2c89b03f6 0x26c4944569818e) (w 0x15fe51d89028af3 0x38ea2c5cbd10619 0x156c44d45938136 0x1c5421e874a8b3b)) (q (w 0x171668483848b4f 0x153230fc11315f5 0x14c4426454d8a52 0x18ce34f8b0a8c63) (w 0xa5a33ccd390a79 0xebc4784699802a 0x1ace12f8d268d5b 0x18120c1c183079d))) (q (q (w 0x145a2eac5d50b2a 0x1b242a245178bba 0x2e5a35fc80309d2 0xcbc07280ed0d66) (w 0x1c6e1348b008e27 0x191c32280530509 0x1b4436b83de850b 0x1dfe08f81668ef7)) (q (w 0x1e223c7c09b1225 0x1eb625e8117023a 0xe3a3dac39913a9 0x18c0f747d580a6) (w 0x1ccc35e873483df 0xc3e2cd830e8d7b 0x1cce35484a9186d 0x4e0b5801302cd)))) (q (q (q (w 0x9ae13584a11545 0x128604c8bf50fb9 0x1bd4305865d0c89 0x221c09c89588fe3) (w 0x6040bd8a491196 0x200e22d89a48feb 0x20266c1805319b9 0x1542405c3fd1c31)) (q (w 0x1b4436d870b1066 0x20763718b9c9023 0x23ea0acc20102b1 0x2bc454e42018f7a) (w 0x160c25e483384aa 0xe401d863c906b 0x120241dc84302d6 0xe451a483d97f2))) (q (q (w 0xdfc009816b066a 0x210e5af883d06f6 0xf841fc88ad06d1 0xfc465a484d8692) (w 0x217e32e8628909f 0x265a431c3f31969 0xfcc1aa4895840a 0x238a462c6e71147)) (q (w 0x174425148dd8002 0x190416082968ba3 0x13544244235846a 0xf761ee85ce91f3) (w 0x154a2e7c3f908fd 0x1c140a48be31422 0x1a3c1ee48fb8a52 0x14142848c6291ff))))) (q (q (q (q (w 0x12d2284c1e30dfa 0x10f4066495989f6 0x256e2138d2e819b 0x30a24b0c5a30a79) (w 0x81462c498b82aa 0x148c2e18e369337 0x3ac07285910f0a 0x296a423c84701da)) (q (w 0x50c4ef49a582aa 0x18ac1668ac89353 0x1b1c70d42cd85aa 0x148c694854485ab) (w 0x177410c80ac8c57 0x26b60858368815b 0x26de5ae8cd916d9 0x18ee304863b0e4d))) (q (q (w 0xdbc5ce8c810a71 0x26e65068d128e4f 0x18ca4cbc20b132d 0xcc72049c18952) (w 0x30c27f80b893a7 0x13fe33e86248187 0x178460849d58cce 0x228e37788a293bf)) (q (w 0x14a4019802f0a71 0x15b4280893e805f 0x1c0429487c30aa6 0x1c042548abc941b) (w 0xb1c16084829423 0x28e62b981949463 0x2a2e186842917a1 0xc3254dc32f1189)))) (q (q (q (w 0x1e143f381251b7a 0x11fc16e87e10fb2 0xe6c62d4aa38906 0x2ade2e98c10955f) (w 0x24fa42fc60b10bd 0x4144604abd8bc2 0x2bde2cd85369593 0x2524b0c10512c1)) (q (w 0xa45994afb87f2 0x258452481810a6e 0x2e7a57ec2230b46 0x4f42a94b0183ea) (w 0x12fc26185ac9617 0x2cb62dc85fc9657 0x16042c688ad0a6d 0x2d8e24a8ba2965f))) (q (q (w 0x2ce25bcc30b0535 0xcd43594b39895e 0x2e6628e84c4972f 0x1c8a5cfc5b912b9) (w 0x15f606e86e50afa 0x35c2a885770dc9 0x36437240d781aa 0x14dc29c8571141a)) (q (w 0x182c380852901ae 0x36638089c081af 0x15c649f867d1b29 0x12d206bc00b01ad) (w 0x155a2bbc8191802 0x386a391c1550e0a 0x2024259481987c2 0x1c042a648099b06)))))) (q (q (q (q (q (w 0x283621987489383 0x17c05b801902d9 0x1bdc0a18c108033 0x2e8e37b854c816f) (w 0x1d32041c0830ffd 0x18023ffc5c10872 0x28325d2c5c103e6 0x17044ba497392e6)) (q (w 0x2f0625f8c2092eb 0x1d2a06cc65b01b1 0x19c05d447988f2 0x269610789a4978f) (w 0xf0c3968de30f99 0x2f46386895d15c2 0x2f562b380cb18c1 0xe2a5bec4af16f9))) (q (q (w 0x2fb63828343029e 0x2772586c1091619 0x28645c849dd820a 0x167c2624a199762) (w 0x2ec62e08bda9723 0x36043dd83f70891 0x1c343a587cd05d6 0x287a406c829101a)) (q (w 0x166c6ff4bdb8866 0x2f6c15f848097e3 0x2fe610484331086 0x29b2608c6e71a15) (w 0xc5e18b8b3f0812 0x1f8a536c4991089 0x28662948b4f1432 0x120259fc4331a95)))) (q (q (q (w 0x20ec51a4b4f8866 0x2642309c6090c26 0x139c35f4a358286 0x16e463a86008d7f) (w 0xf4416582f09843 0x3b400a82e885e3 0x26c49543d18d82 0x45c08e8dfa8d83)) (q (w 0x45c08e8a589853 0x10d421587809857 0x14ce2998a1a985b 0xcec1b483810f15) (w 0x2b3417c838e8f17 0x12ca17cc7030502 0x191c1c78503029e 0x1b941ec800d138e))) (q (q (w 0x1c0c305833b0a5a 0x271c07f878a938f 0x14b437280dd07aa 0x37619d860b0e06) (w 0x182c1408a710571 0xd946d243d581ba 0x35417c838b0572 0x182c1ea80dd0676)) (q (w 0xb4c1b640d58e06 0x35470282530c4e 0x182c38180dd07aa 0x13fc26240d58676) (w 0xf64372852b127e 0x190c2598051071e 0xf1c53882b90676 0x37634f87030c16))))) (q (q (q (q (w 0x3a169ca9d001d 0xa0c169c2d304aa 0x35406e864b05f3 0x191a06ec7030c16) (w 0x1c0c06a860b05f2 0x35416940dd81ba 0x12bc6b840d58c16 0x37406a82d38e06)) (q (w 0x173a06ac65b0c16 0x10741b640dd83f6 0x311c49042f984a6 0xf66129868887ab) (w 0x2be227fc09b1241 0x173e19d8a7b1356 0x192e44581f5119d 0x2892344c93f0c49))) (q (q (w 0x1d2417084f50ac2 0x1bcc26a847d0e96 0x1b9c1f989870e1a 0x271e1a089d08f17) (w 0x1eea4e8cb1b161d 0x11fc39a82dd099a 0x1cd604c8bf50906 0xf0e39883c31735)) (q (w 0xe601d8039152d 0x161625285851b95 0x286e5a38a8514b1 0x1cbc6eb84d51445) (w 0x158438686e715c2 0x13d4373870d0e62 0x264a511cb1112ba 0x26da34dcb050d36)))) (q (q (q (w 0x10341bf80130086 0xdf2206c12716d2 0x29824dbc37b1b96 0x1cba530ccd31716) (w 0x2a5e1fb847d0582 0x2b364ae82eb0f99 0x75257cc18d03c1 0x313449441d58cbe)) (q (w 0x2c6e37b89ea961f 0x2da5cdc5db17d5 0x11643da40b78bc2 0x1ade10e86b688b3) (w 0x34b23dac1131065 0x55440148338dde 0x18ce32d86329007 0x129a298c5311615))) (q (q (w 0x17ac28444a78e0a 0x202e377880a8a13 0x1612557c145155d 0x83c52d40438086) (w 0x8d632a82348b0b 0x36c252dc39b18f1 0x89418b4b0b8dde 0x2fae0728e2e862f)) (q (w 0x26e241ec42f1079 0x2e3c42549b98dda 0xc601883d29097 0x20ea1e9c55b0e31) (w 0x194c30947198ca6 0x191c17782848c27 0xfdc421483b8d76 0x310e1fb8c9a986f))))))) (q (q (q (q (q (q (w 0x240c623c0d511e1 0x12f42e18478989f 0x28fa62ccd7b10e6 0x1b9c1fe8c11058a) (w 0x1c3c2b0873098b7 0x186e15e861a8ac3 0xe461c88d73070d 0x6925fdcbfb052d)) (q (w 0x17ec56582eb09d6 0x1552630c95d0f9a 0x18ca2aac6ef07fe 0x182c4ea84c5095a) (w 0x3f45fb46338dea 0x2fde1d68c0493ab 0x35523d8c51f0f61 0x13a43e64c0589de))) (q (q (w 0x32ac31444eb89d6 0xae2631c24f0932 0x55c60a4c699b4e 0x31d61f9848298e3) (w 0x31a6370834118d1 0x22fa207c40f16fd 0x83470f4c778136 0x12644f345e38bc6)) (q (w 0x320622288d698f3 0xbda642c63718ad 0x1b8c5674c878966 0xdc01c4acf961a) (w 0x28fc2b582e88073 0x16544ca456b8dd6 0x9c62f45958a56 0x27ba085c10b161a)))) (q (q (q (w 0x4640b349ef8676 0x2d1c228878501d2 0x17c186445183f6 0x3a43f28c9582da) (w 0x2e2c26b87810f0a 0xfd40918119169e 0x8245ed8bf907ca 0xf4470a43f58abe)) (q (w 0x48c22883f49933 0x334a1fac55f17f2 0x9be13787d710e6 0xf241e28d230bf2) (w 0x17e453043c996d6 0x10cc3868b1107ce 0x326415f83c9057e 0x2d3c5c58bf90246))) (q (q (w 0x8245ed843316be 0x113a1e4c3f50abe 0x194c5f344518b56 0x9ec06747d78dd2) (w 0x59c5ef816c819f 0xc141fb848294c3 0x17f40f68bd097b7 0x2b840cc8bd097bf)) (q (w 0x15642c182930bfa 0x16e456641998b72 0x21ce69288728527 0x14f21b0c36106f5) (w 0xc9405a4acd892e 0x2f463768d58816b 0x30425fcc4331811 0xf0c6794c999462))))) (q (q (q (q (w 0x1d921e1c70d0dce 0x160457047658112 0x2d562c68b549947 0x190e2ab86430ea1) (w 0x28ca39ac7350c05 0x13343964cb18026 0x32c2659c5890bf6 0x7cc4b1812108aa)) (q (w 0x31a41c44cb18b76 0x10bc3c04c6988b2 0x5c00f829c996b 0xa766028a24802f) (w 0x30ec51282650469 0x340c2da837e846b 0x16d621982650cae 0x2fa408f81f1186d))) (q (q (w 0xa26023828897d3 0x322a14ec5230539 0x34523a2c1270e8a 0xafc69e4c378a0a) (w 0x27845c98cad0c02 0x120453387ff177a 0x2fea3ffc43903f2 0xffc3264bbd84be)) (q (w 0x5be0b788f097f7 0x132268c4d114c9 0x464400404d8a0a 0x299604b8b6c9003) (w 0x32e6305865b14e1 0x1fa265ec2651609 0x29c10781e10352 0x1b541ca85ce8353)))) (q (q (q (w 0x2d74217888483c3 0x1f2c3e487b301e2 0x8023e5c01b0482 0xc5c6dd420191ea) (w 0x82424143178812 0x2ace2cd8ab2910b 0x2fa599cb330c2d 0x13fc4944b5d97b2)) (q (w 0x32fe2208dee97b3 0x2df2661c59f1599 0x1c5c4784ccd828e 0x5c60b88ace8e2f) (w 0x3072567c337172d 0x144a5cbc33b072a 0x128a289c5b91aae 0x18dc52a4ccf904a))) (q (q (w 0x2bd622e8af499a3 0x30ea14ac3510529 0x316c375895d1966 0xf445a04cd38e1a) (w 0x9a45c582ec99c7 0x9a622182e50d22 0x3802172c3750ea1 0xcbc4bf837d05c6)) (q (w 0xdd65ad89e685db 0x15541ff858d05a9 0xec6588ca685ab 0x258c3008cad09ce) (w 0x4c0b585bb1676 0x1c8a2aac1f30abe 0x141c0ed49638bce 0x31c6f44ca783be)))))) (q (q (q (q (q (w 0x1e947058a850bfa 0x33da658c20714ba 0x13843454cf18666 0x1a2e1ff8c1089c3) (w 0x33de02380450709 0x24b267cc58119e5 0x116c22e88cb163e 0x1c3440c4b1f884e)) (q (w 0x3844191848e9033 0x342e1cd845b0282 0x198c06784871ba1 0x2482067c39b1396) (w 0xe1437082d3163e 0x27c400782831072 0x342c51c44878736 0x23c20b81af0372))) (q (q (w 0xa742a3408f856a 0xa4c633854b1966 0x5240a089211922 0x22cc0478adf022a) (w 0x248c373862f0eb6 0x24ac496870d0ee6 0x23e084839b0ed2 0x232a14ec83f192d)) (q (w 0x142c4e888b310d6 0x42414e808f11e2 0x1c0c3b98923090e 0xad649687691256) (w 0x121e09d80f91b0d 0x2f7a41fc9f11b0d 0x22cc465858d0b82 0x23c478850b13a2)))) (q (q (q (w 0x1b9c239829d107e 0x1da44958487125a 0x1d7c3b989230e06 0x28741968838811f) (w 0x8e44f8800f1166 0x23c1ad8109020a 0x121c15a865b124a 0xe6c3b4892b0ebe)) (q (w 0x24b2047c0cf11c2 0x2c340be40cf95c2 0x2f6415ac5290292 0xad464b48398212) (w 0x42441c892b10d6 0x3c1418488856b 0x232c1cd82b513e2 0x67c11088b3042e))) (q (q (w 0x32444ae892a856b 0x33ec496842717b2 0x272c03b8d6f0712 0x2c00683430276) (w 0x23c10b8227056a 0x1dcc491876f0e06 0x1d6c1c6400d8736 0x2ae2047c2211166)) (q (w 0x89e4908c970b76 0x52447d8bc3182d 0x24aa15ac6ff0a52 0x24b415a8bd9044e) (w 0x85c4658923011e 0x2592047c2211166 0x23c478833b091a 0x22cc1f08c8e811f))))) (q (q (q (q (w 0x142c4b2892d044f 0x248c478833b0ebe 0x2bd215ac7691256 0x1d6c212892d0dfe) (w 0x10961a4892b032e 0x152c2a385251465 0x50400889211922 0x122608a89f10292)) (q (w 0xa6415e823901a1 0xe1402b825d0536 0x16242c1848902ee 0x3044470829d15c2) (w 0x28b415a870d1a3a 0x1da4495892d124e 0xe6c3b7800d011e 0x41414ec7731246))) (q (q (w 0x1094459875f090a 0xe6c3b482b507c2 0x109600687731246 0x293467880171679) (w 0x248449286090d2a 0x1ad43698705187a 0xbf41918ad30d72 0xa7424783eb07fa)) (q (w 0x41438688e10692 0x1d7c496875b1166 0x28b437382b5084a 0x23c3b4892b124e) (w 0x248c1cd876f001a 0x170446540178ee6 0xc8e213845b12ba 0x248c3af892d002e)))) (q (q (q (w 0x5e3b987691256 0x414191896d0539 0xad4496875b1166 0x1dbc04787691256) (w 0x343b989230736 0x1d7c00b83410f5e 0x122422c8408802f 0x16242c685831166)) (q (w 0x325c1f0892d15c2 0x249c24789c311f6 0x1da4495875f064e 0x17043a5429d8736) (w 0xa74213845b1196 0x5c3af892d0e1a 0x3404787691256 0x363b989230ede))) (q (q (w 0x24b200bc50b11e1 0x23e1c6845d0646 0x30ac41685bf1c25 0x232c4438b8902d6) (w 0x157c0f38211044a 0x22cc2c185891136 0x308a14ec8e10b1a 0xbea052c27f014a)) (q (w 0xdca051c27f0146 0x30441ab86770662 0x7cc22442b58dce 0x1f6455a85f9100e) (w 0x1c3415a83eb0f76 0x1a4c3e642b58abe 0x28457643238b7a 0x2f5c5d288cb101a))))))))) (q (q (q (q (q (q (q (q (w 0x31a21b9c887044a 0xdcc70588e10732 0x55c19180d10e5e 0xad414989210e0a) (w 0x1b9c047837108e6 0x163445985830b12 0x24ac3af892d0e1a 0x1dcc491855f0ed2)) (q (w 0xdce307800d1136 0x3044162c2c506a5 0xc8c416442587fa 0xccc11f887714b2) (w 0x1166373835706a6 0xe64193827916c9 0xf84395885911c2 0xd41b9892508b2))) (q (q (w 0x10942c18589011e 0x1d7c49689230abe 0x343b4892b1136 0x17c3d643738ee6) (w 0x59c55a88cb110e 0x79c108822502da 0x221c70588e088bb 0x232a242c32b064e)) (q (w 0x3c5eb8aab174a 0x221c15a89a10646 0xe644708e0b10b2 0x11cc1f0872b091e) (w 0x10942c0808f06e2 0x22cc386845d06e6 0x12142c485830b1a 0x1da4495875f125a)))) (q (q (q (w 0x248c006889b0abe 0xc8c06843738ee6 0x1d1a15ac425056a 0x249c38c8acb0bea) (w 0x8e447083991b9a 0x1b2c19882b508b2 0x30441ab8353065a 0xdc4239842506e6)) (q (w 0x160c2c486e7011e 0x24ac3af892d0e1a 0x1dcc491855f0ed2 0xbea15ac00d1136) (w 0x1024053868d04e6 0x123c46588870f9a 0x79c0f982070bea 0xc8e1cc858d1166))) (q (q (w 0x20ac38c85b90991 0x157c30a834f0d9e 0x1c64493434f81ca 0xd5419686cb1b9a) (w 0x3a1a7c55f069e 0x24943348c6313aa 0x16043738c11069e 0xe64070858d1166)) (q (w 0xd44148871105a 0xc8c55a84bd0f12 0x1c342af808f064e 0x16242c1875f125a) (w 0x1dcc3b4892b1246 0x226c15a80e501da 0x4746de434f801a 0x36a411288cb110e))))) (q (q (q (q (w 0x1e241a783e1091e 0xc9c1918ab5097a 0x16242c0808f0732 0x1c342c688b30b06) (w 0x1da4495875f125a 0x3843b989230abe 0x226c15a80e501da 0x26cc53e4225801a)) (q (w 0x2aac0078a6d124a 0x248408e803f1196 0xd402e8a8502d6 0x157c55a84bd0f12) (w 0x70c5cc432391c2 0x21c20487e917e2 0x7421a7c32b1342 0x78c204818d0fda))) (q (q (w 0x54405080a303b6 0xcac346834f001e 0x232c44387cd1556 0xc8c0f982070bea) (w 0x3b40728225053a 0x24b438682b501c2 0x16342c188b30ebe 0x24ac04785810b12)) (q (w 0x226c3b989230ed2 0x2244bd41d1801a 0xb6414982b916b2 0x386c1f583fd0fc2) (w 0x1d7c0c6892d0e1a 0x8442af81b90366 0x33a112c7851196 0x9fc05582fb0d4a)))) (q (q (q (w 0xdc411283e10812 0xd446588e1011e 0x1ebc2048ae6844b 0x67a14ec2110632) (w 0x3c33c83e115c2 0x226c0728aab044a 0x8443b4892b1246 0x3a112c8cb053a)) (q (w 0x221c352834f0146 0x2b845558e0b125a 0x23c2af83e10812 0x28e14e821111c2) (w 0x22c15c80a50989 0x19e4443800f0112 0x6340c7818b1c16 0x89405181b90366))) (q (q (w 0x157c4658211053a 0x248c3b4892b011e 0x744006889b0ee6 0x2ec40cf40a591c2) (w 0x157c5d842258abe 0x248c11280a4853b 0x744006889b0ee6 0x896112889a814b)) (q (w 0x6e403f88ed0041 0x89446582110146 0x2940768061046e 0x1dcc49187691256) (w 0x23840e8800d1136 0x69c2d78b5c8043 0x2840a881db03c6 0x2aac0878887001e)))))) (q (q (q (q (q (w 0x232c10884851c16 0x23c2af80e1044a 0x3444d87731246 0x329a03fc8e103a2) (w 0x20540d5807902a2 0x146405481c30182 0x2acc2d484c50147 0x226c2428e0b110e)) (q (w 0xa62052c21111c2 0xfc36780d10c22 0x17f45ac8bd50b66 0x81c52e8cb10f4a) (w 0x1c3444d88871712 0x6ac19580a28357 0x2acc2d484c509ca 0x3b40728351069a))) (q (q (w 0xf841fe8cf3014a 0x157c1b8870d1c36 0x1da449586e7011e 0x3444d87731246) (w 0x1fc01088e103a2 0x8940cf88cb0422 0x74400687731246 0x232c1f089fc8043)) (q (w 0x24b43868bb11c36 0x841cc83270ebe 0x157c0e882d51166 0x1da4495889b011e) (w 0x863b98923001a 0x2d8454085b91241 0x16342af829d1196 0x142c459875f125a)))) (q (q (q (w 0x1da4495802111e2 0x1dcc491800d1136 0x112c4e9800e801b 0x6646598c608043) (w 0x1564570840107da 0x1fe2c6870d0dce 0x23e4ae8b4315c1 0x24c2051c09b1265)) (q (w 0x124c6d940a58136 0x162468741998fbe 0x1f6440384488357 0x89602881e283a3) (w 0xad66378dad1529 0x2c2a18cc5330989 0x3841a9432387e6 0x1a242958537069b))) (q (q (w 0x23c41f983230b02 0x182c313823101aa 0x2a1c34f892b0d5e 0x240c3b0865d0c16) (w 0x154a06ac76f1222 0x1b1c37943238702 0x1c842b78b44869f 0xe063b6892286e7)) (q (w 0x54c5be40d581aa 0x11761fb84f688b3 0x2b52242c34f06ad 0x16044dc44898472) (w 0x16ac3f144938912 0x142e00088f08993 0xc8a299c45b1b39 0x240c1c086f501b6))))) (q (q (q (q (w 0x24ac0b0892081b7 0x346c55a81a482c3 0x31bc11c8c6717a2 0x23c4377870d0412) (w 0x1a7c254807c8647 0x18463b789108adf 0x5544ef834d0f31 0x218c1f982391196)) (q (w 0x36c47888e10f3a 0x14a459083970742 0x35437a89251242 0x184448183810cc2) (w 0xd361d18a0681b7 0x36e3b080db1255 0x226a30acc6b1205 0x23821a6c903069a))) (q (q (w 0xd342ad86150646 0x3543178349124a 0x280c06d86110702 0x23c41b1890281ab) (w 0x24b433086f501aa 0x2dcc4fa40d58eb2 0x16c40b140db82f2 0xc8e508879882c7)) (q (w 0xd3626289cd1599 0x2440dc81cf036d 0xfcc54f40918b52 0x18562148db8836f) (w 0x199437a857b1135 0x19962c089868af7 0x19843b883b5113d 0x1db444f43b58dea)))) (q (q (q (w 0xdec567837e8cf3 0x10cc3b689148d27 0xed43ac80d5125a 0x1c861978d468d6b) (w 0x1bd44f588f10dde 0x15ec47286b50cf2 0x19841da891501aa 0x1cae4f588f08d6b)) (q (w 0x1bd433086b507e6 0x280c1da89150cf2 0x19e61f98720876b 0x1db41da46b58dde) (w 0xdd61ba88f0876b 0x2bda3b8c1431765 0xebc503479d8a56 0x1eb610a8bc6875f))) (q (q (w 0x2a9a3f6c4330d69 0xed406a8611178a 0x226c37a89ea900f 0x203640389310cba) (w 0x35431f87ed1259 0x24c4305880d11e2 0x18442bd880711c6 0xcbc11c88a28c7f)) (q (w 0x18fc44d83af11e2 0x354308857b11c6 0x3542198aa6875f 0x2904379463f8c22) (w 0x7e4617480d8dda 0xebe40383ae9057 0xebc3308b1b1135 0x3d433281b0900f))))))) (q (q (q (q (q (q (w 0x1eb405f800f03b2 0x2dcc28e808b0f86 0x15bc05b8143098a 0x224c46188811156) (w 0xebc52886b504ba 0x79c60486ed0cc2 0xbf423f820b03f2 0x23c41f983b508fa)) (q (w 0x15ec308863f100e 0x7663ac892d01aa 0x2c1c05b86af0d11 0x239c461856f0c16) (w 0x218c52886b504ba 0x3542bd8b1b11e2 0x19841d78611076a 0x2a9c44d81d90c7e))) (q (q (w 0x36bc47440b79406 0x248c3308a8683b3 0x1b7c29484b30a06 0xebe225800f170a) (w 0x2e1436f866105ed 0x2fdc06a83710dea 0xbde225800f075e 0xebe24d874f1781)) (q (w 0x24441dacbc51255 0x35446e8593154e 0x1bd438483a917ee 0x19841d4c923016e) (w 0x13e41d7807c8967 0x14a45d18bc308b2 0xbdc00486f50966 0x1abc313407d8cc2)))) (q (q (q (w 0x1bd4384853706ca 0x24fc31943af8c16 0xd9442f44598d3e 0x14ac22c45038a7a) (w 0x198403e87f1075e 0x24fc281407d85ee 0x12b429583a915ba 0x198403e82f7095e)) (q (w 0x1f425784b28753 0xebc323445985ee 0xea422c860b0cba 0x1bd417b807d00a6) (w 0x237a03ec8f10eda 0xd7c1b941d983b2 0x1abc56186890572 0x32e430586610d42))) (q (q (w 0x9741fc862285ef 0x191c45b89151256 0x1bd430582f7160e 0x2cac330858101aa) (w 0x283a1afc759125a 0x22dc48a892b07f2 0x76450743739276 0xf4c00088e711d2)) (q (w 0x1d64496835f06e6 0x160450386610ec2 0x2dc03e876f0eda 0x606a88f117ee) (w 0x35405b83d31025 0x1d64496866117ee 0xacc270883a816f 0x1a7c322828509f6))))) (q (q (q (q (w 0x185c019853883b3 0x76437086df06da 0x1314376898707c2 0x160405b893b1256) (w 0x3541b88bf70eda 0x1d6449686f50cc2 0x2c1c34f82f6816f 0x198438480b71246)) (q (w 0x166c2d4876d0dea 0x1f400085ab0222 0x754643400191e2 0x34c203ec60b0012) (w 0xd1418c40b787c6 0x76651e854683ab 0x2aa2142cb4112fd 0xd5c07087e30b02))) (q (q (w 0x354197891107e6 0x1dbc0008a030dde 0x2f1430840019242 0x606a8a030002) (w 0x1bbc1fe8dd50e5d 0x2a7c38987dc81ab 0xe0217bc32f1016 0x63ac892d0002)) (q (w 0xd5a18cc3ad11e1 0xcbc57d89870336 0x27521a2c3f90dde 0x10a465a435f8b46) (w 0x2d605a881486e7 0x14d21d4c41311e1 0x115c1ef43ad927e 0x20b21d7c413067a)))) (q (q (q (w 0x312c52c8cc10ce6 0x1b1438780e701de 0x312470d864d0d7a 0xf4e373832f07fe) (w 0xf4c70d84e71415 0x50c5bd43df87fe 0x115e0c58ca68827 0x156422a81210aa9)) (q (w 0xd9e1b388f08243 0x25fa22cc5eb0b41 0x105c04944ad888a 0x13041088ab317e2) (w 0x2e402489588127 0x105e61b8089130a 0x12ce4d081c7001d 0x34d2260c5c10ffd))) (q (q (w 0x2fc426244e19932 0x27340438845092e 0x16ec0904497841e 0x139e21989728243) (w 0x2fa227dc5f311e1 0x44447845038862 0x19ec49f8d948223 0x14e63778a988a57)) (q (w 0x155626185df0aed 0x217219fc33f11e1 0x160c2fe43a38746 0x35636680d48aef) (w 0x1fea1d3c3a711e1 0x36aa2bdc1fb01d6 0x28c424186f3057a 0x23c22c9c3ef0dd6)))))) (q (q (q (q (q (w 0x106c478459b96ea 0x94612888f08837 0x23c2122c24511e1 0xda4478436b86d6) (w 0xe5e1cb88f086d3 0x23c2203c40711e1 0xdb447844118822 0xdbe1b788f086db)) (q (w 0x23c2086c10d11e1 0x3dc47840fb81f6 0x3fe07f88f081ef 0x23c2083c10711e1) (w 0xd9447841138226 0xe961d288f086cb 0x23c21d5c3ab11e1 0xe4c478424b8496))) (q (q (w 0xe561ca88f08727 0x23c219dc33b11e1 0x102c478433d867a 0x93612688f08817) (w 0x23c2129c25311e1 0xd241df425584aa 0xee61a483b8877f 0x96a12bc34904ad)) (q (w 0x107c478425b8692 0x107620e88f0883f 0x23c22d0c99511e1 0x292c47845eb94d2) (w 0x189e53a88f08be7 0x23c2319cae511e1 0x2bcc478463f95de 0x198653d88f08cbb)))) (q (q (q (w 0x23c21aec35d11e1 0x2bc44784689946e 0x1ad65a988f08d43 0x23c2227c44f11e1) (w 0x192447846bd9752 0x1b163f588f08c93 0x23c236fcb5b11e1 0x317447846f597de)) (q (w 0x1c3e60e88f08e13 0x23c23a7cc2511e1 0x30fc47847ad981a 0x1fae61988f08f87) (w 0x23c23f8cc6511e1 0x335447847ff93ca 0x204e57f88f0900f 0x23c240acde111e1))) (q (q (w 0x2d2c47843d787ae 0x20ee4da88f09073 0x23c2081c10311e1 0x213447844038806) (w 0x1ed63da88f0907f 0x23c2426c9ad11e1 0x1c9c478444b8896 0x21664df88f08e4f)) (q (w 0x23c22e7c5cf11e1 0x29c447843d987b2 0xbe617c88f090bb 0x23c230fc61f11e1) (w 0xe4447845958b2a 0x217e4f788f08723 0x23c2228c45111e1 0x42c478487198be))))) (q (q (q (q (w 0x22065cb88f08217 0x23c21b1c36311e1 0x5c447841e183c2 0x8601088f082e3) (w 0x23c20b0c34902c1 0x2ddc47843499972 0xebe1d788f09127 0x1d244ae84f507b9)) (q (w 0x2d040b443dd8e1a 0x10ec22087e09147 0x1c3c287b9026a 0xdf44c68d18800f) (w 0x3b4710443b865e 0x291c21e843a8883 0xf4a21dc2370466 0x17ea1e9c58d0ab2))) (q (q (w 0x16341e985b707be 0xcf437243d38ab2 0x2aec41c43df8e3e 0x102c1b645fb8c4e) (w 0x15cc0c8440b867a 0xeb629483ac8323 0x188a22ec3e708b9 0x1bbc242462384ca)) (q (w 0x1b961ff88a8890b 0x33aa38fc95f0c9a 0x23fa3dcc3350e1a 0x2b84588895d0b0e) (w 0x161c2c78ae08b0f 0x1d14664458787f2 0xde43658b809157 0x186e160861a8d97)))) (q (q (q (w 0xff414b82c11821 0x32b441642338466 0x20b6076815f14b2 0x30645c78ab7127d) (w 0x311c28548c38a52 0x237e36b836a91bb 0xdf2365c2650d95 0x62096c263025a)) (q (w 0x66186809f0a22 0x1bcc04fc4d50ced 0x98e1f986ef0e62 0x1eea33bc26514a1) (w 0xcb41b548e3956a 0x239e1b98dc291cb 0x4d2474c33f1549 0x284c1bf8041066e))) (q (q (w 0x1edc13286570d96 0x4d621987dd034a 0x346c4198239013d 0x168c4a0409f855a) (w 0x1cba19bc3f310de 0x163429c47b78d8e 0x23b61fc89868a73 0x18b2028c0510fa9)) (q (w 0x1e5a3eac67f04a6 0x49c6458a55190a 0x22aa3cbc0ed0b72 0x22ae093865704ca) (w 0x1cb2229c6d308a5 0x2a1420246d38dce 0x16e462b48f194c2 0x1fe2dc807e91ff)))))))) (q (q (q (q (q (q (q (w 0x11fa0d5c1ab18e5 0x49c22444e189c2 0x3164291880f0a8e 0x9441b64449944a) (w 0x94c1b642518836 0x1fac04381c2901f 0x1eec287830c9267 0x59461682dd0fca)) (q (w 0x31d423f8cad0aee 0x238a287ca930b26 0x16242c182c1055e 0x1bcc1048ddd0906) (w 0x1b9c38683f3130e 0x238e2d985768583 0x1f4a4b2c5c11725 0x1bac4fd496d8b52))) (q (q (w 0xd8e37c836292e7 0x6e24bdc3e30e75 0x28fa0dcc087021a 0x173425e4985857a) (w 0xb6c69d45cd8b8e 0xfc4bf49959776 0xec447049ad948e 0x1f3c217831a8763)) (q (w 0x1406389b712fe 0x27c40f04005865e 0x22041ad85a113a6 0x110c6f68a46818f) (w 0x34143c282b48637 0x201640288e08f9f 0x13ca24bc10f092d 0x13ce275868f0b92)))) (q (q (q (w 0x55c13f84691829 0x9601289e69367 0x2d424daca910e61 0x10cc3c549b78316) (w 0xcbc0758972937f 0x329c05889b09387 0x99c3e740b1841a 0x4dc00180649363)) (q (w 0x11745dd83c08007 0x238c41484bd09c2 0xf06386820b0f4a 0x185c5868c8d1245) (w 0x2484294835b074e 0x101c0c886f489c3 0x1eb436f800f0752 0xd6c1d384130cba))) (q (q (w 0x20ec20a85ac8323 0x12464f8aeb0ada 0x29240be8c9d0456 0x136c1ad83a7028e) (w 0x1382203c7ad0cba 0x197420381910932 0xaac47041919242 0x13861d4836e8557)) (q (w 0xda2126c24d11c1 0x25a446546df8dc6 0x3dc19f836a8deb 0xf843af869681ef) (w 0x14a42038375165e 0x24841ad86e7074e 0x101c1ba41918322 0x24ac20a83a706b6))))) (q (q (q (q (w 0x1dbc49489210322 0x12436f85528323 0x20e2203c14702fa 0x154e53987eb14d6) (w 0x238234bc6dd06d1 0x27a4483466b8cd6 0x2cbc2fe46df919e 0x14fc36f8c910dc6)) (q (w 0x2c3c2cd821703ce 0x1d7c496833b0322 0x1dbc1d3884d071a 0xea411341918ee6) (w 0x6460c884151256 0x644113c76f1251 0x1dcc491875f125a 0x1ae03588e08323))) (q (q (w 0xe9e37789b5153d 0x240a20ac10515f9 0x3c0a38bc314b6 0x1c14481459b99f6) (w 0x1c7c496459b8b36 0xffc45946df9256 0x1c7e0c8892b0c9a 0x2382246c48d0e7d)) (q (w 0x1da436f42a7854e 0x238e0c880e11077 0x1efa246c6810919 0x193449683ff0b82) (w 0x384471848d0f06 0x2fec4a046818322 0x1a046cd848d11c7 0x2f740c880e10456)))) (q (q (q (w 0x5f464e8a351302 0x166c113814702fe 0x20ec0c8448d8a6a 0x1d5c38f46818b5e) (w 0x32742cd8a350d02 0x89c0a3817d01c2 0x19342e086e48d03 0x1b7e36f8783125a)) (q (w 0x38f436f88e31b35 0x1a044c08bab091a 0x166c51a8191044e 0x3840bf822b193a) (w 0x32ba113c14702fa 0x301c262448d85b6 0x1a0611c880c8b37 0x37ca36fc9ff06d9))) (q (q (w 0x1b960f181df0142 0x283438fc4f50349 0x1e0e3638a7f0eaf 0x11fc2bd82dd10ed) (w 0x5b40b38483006e 0x15ee07583f10dd6 0x26b42b4c01b0ad1 0x27c241dc97f101b)) (q (w 0x7c444f48e382e2 0x22a24daca21119e 0x227a4e5c20303f2 0x21fa4e8ce231c1e) (w 0x22a400781ff00da 0x3c036887c90ff 0x4ec43f81eb03ea 0x79c0bd8a490302)))))) (q (q (q (q (q (w 0x377a0f5c39506b6 0x7ae1ca81eb06b6 0xe540fac1e702f5 0xe5447181eb020a) (w 0x7ac08281e70302 0x310432541eb872a 0x4ec00787ff0c97 0xe540f38141028a)) (q (w 0x7ac491414583d6 0x7d410188ac83d7 0x5161ca814503d6 0x11c05d41eb9136) (w 0x21ec104888a8177 0x814105889e83eb 0x21f60f888ca8fff 0x22d243fcdeb03d5))) (q (q (w 0x5142b2488b8136 0x161420d81b8828b 0x2ec00745658dca 0x22c3f486270372) (w 0x1adc2cb856512ee 0x2ee28f833b071e 0x70c0eb85970369 0x189c04483250eca)) (q (w 0x6d628f846908c6 0x1dec04587e90571 0x28405d89770eca 0x6e40078ad70dca) (w 0x25da05dc1b50a3e 0x6a405387b10116 0x2d20d4c51f0c4e 0x1adc0548ad715f2)))) (q (q (q (w 0x147c2d2859712ee 0x62c07d81b2816b 0x6d40d480b50176 0x2ee05081da816b) (w 0x21fc0f380b50289 0x2d60f582091246 0x2d605a887d03d5 0x3ee08a825d1829)) (q (w 0x1cfa0a2c09b1209 0x15842bb41a9963a 0x6e63828c0e836b 0xf520e1c1911135) (w 0x179c5d641d782ba 0x7d63ff81f483d7 0x7820a5c14b1a91 0x43c1a641e18322))) (q (q (w 0x5c60ba8170869b 0x15c20bac6ef1a35 0x1bf42aa43d5897e 0x87610e8516897f) (w 0x342a1c8c33b0721 0x1be41d14517842e 0x15561f9883e8747 0x26522b2c6910e35)) (q (w 0xfcc242457185c2 0x31e0c880c6890b 0x1a6a005c00b0061 0x1bec32140318ca6) (w 0x16963868ddc8b2f 0x36a18bc21b062d 0x83c2fd40db843e 0x127e24f84f28bf7))))) (q (q (q (q (w 0x1032279c2371041 0x182438c440d8aba 0xede1db88e08c87 0x2382336c66d11c1) (w 0xc7c470431d863a 0x91e12388e0863f 0x2382122c24511c1 0xc9c47043118622)) (q (w 0x19a633488e0864f 0x238232fc65f11c1 0xe8447046638cc6 0xe661cc88e08743) (w 0x23821d2c3a511c1 0xc5447043298652 0xc4e18988e0862b 0x2382039c07311c1))) (q (q (w 0x1bc470407180e2 0x1a603488e080df 0x2382125c24b11c1 0xe4c470439f873e) (w 0x9ce13988e08727 0x238213ac27511c1 0x9f4470427784ee 0x9ee13d88e084fb)) (q (w 0x2382124c24911c1 0xa7c470424f849e 0x9e613c88e0853f 0x23821d5c3ab11c1) (w 0xa8c47043198632 0xa8615088e08547 0x2382154c2a911c1 0xa2c14342a5854a)))) (q (q (q (w 0x9661458258850f 0x1ea12bc28b04ad 0xa2c1de407b8516 0x1de1458076877b) (w 0xefa03cc28b00f1 0xa2c1dc43bf8516 0x11fc15f88428517 0xcd409a43b98902)) (q (w 0x1a6e2c18b48826b 0x95a35bc24d0c51 0x95e314862505a2 0x2312168c6ff1259) (w 0x163420c434f869e 0x2132065c0cb103e 0x1ada20cc33b072a 0xe641c246258cd2))) (q (q (w 0x1022314c45b04f6 0x116c1c2848f04e6 0x38e2372c39902aa 0x357238cc2051886) (w 0x1c6e1aa88690d9a 0x1f3a3bdc42503a1 0x27c25047b1950a 0x3943c28a59060e)) (q (w 0x2a14682886710f2 0x1fa61f986ef11e2 0x1e0a2c5cbbb0b15 0xdec1bf833505ce) (w 0x13a42b08734866b 0x13c422444e98c06 0x319c52a8cb30b4e 0x16e45e28b9f0526))))))) (q (q (q (q (q (q (w 0xcd2278c9e90e1a 0x1c342198a0d17a2 0x5a400a8358866b 0x198c152416981da) (w 0xa921acc32904f6 0x3a3c1c31f0492 0x1ffe1cf807117da 0x207e382839f19c9)) (q (w 0x15ec0b6801506a5 0x3a2bdc0eb07e2 0xe14556882184f2 0x20fe1d086f91c4a) (w 0x9422bdc1fb0af5 0xae2128c6dd021a 0x2b8a426c31f062a 0x18b2433c27b0732))) (q (q (w 0x1382434c67d092a 0x1c467644e18222 0x339c6c9817e90fb 0x21fc67b800e90ff) (w 0x109c37089a6913f 0x1d8c08a83850716 0x3a3b1c70304f6 0x902470c87f00d6)) (q (w 0xcc40ba83570036 0x1f1e3e387d907d6 0xe12471c06b044d 0x1712478c27902ae) (w 0x1c142948aeb171e 0x25de039817e8b8b 0x241a4cac11512fd 0x12b608a8149095a)))) (q (q (q (w 0x124a4d3c55f1245 0x25fa4e9c65907e6 0x125429e49d58862 0x5242e249e58b52) (w 0x27ae12588808b8b 0xaaa4f7c0711a89 0x93c54e49f58652 0xda232fc65f0c16)) (q (w 0x89a420c5371082 0x14a41cd800913c6 0x278e65b8536844f 0x78a256c4ad119d) (w 0x238a4fdc54f186e 0x238e00485290762 0x207c15483411099 0x126432e481f873e))) (q (q (w 0x5fc145810693fb 0x4a470a4a0782f2 0x16d42d78cfe9417 0x33bc43f4a0f84ca) (w 0x28462808d0890ff 0x41e083824b06dd 0x2baa50ec5291455 0xa40124a218092)) (q (w 0x28860228a20804b 0x2052515c27b0ffd 0x9341b54a2d872a 0x28c61d58649067e) (w 0x2fb41c482f3050d 0xa9a179c343029e 0xaa251ac2ab1bee 0x271e1c2838b138e))))) (q (q (q (q (w 0xaaa51bc2730571 0x9343a7431f863e 0x14b42be80de8e9f 0x15f611c871a8a5b) (w 0xaa238dc07302ed 0x293251cc27b0cc6 0x741744a3d8cb2 0xfac279401d803e)) (q (w 0x1cea00fc2e9153e 0x13bc2a3473b87d6 0x2fcc1aa44ef8a92 0x290626a8df88a8f) (w 0x1fba361c6c30e5d 0x271c15347ef80d2 0xe1c17882a29497 0x27d603789f494b7))) (q (q (w 0x298621b86911621 0x29a62ad85b9088d 0x293414c805b17a5 0xfa42b580e70d66) (w 0x8e43788bbd07f6 0x16e1978c13171a 0x10440b782730721 0xae412282aa82df)) (q (w 0x211214cc275008e 0xa8a1c8c93f0b52 0x284466543fb848a 0x1c43ff800f14f2) (w 0x9dc6f2441180d6 0x7cc3bf46b38cc6 0x19a4126862c8eff 0x1ffe49f867d0c5b)))) (q (q (q (w 0x2c144c988730061 0xa6614c82a28063 0x2382439c44519d1 0x8ac243839b10fa) (w 0x92433f8ac2890f 0x19fe038800e8493 0x91c41048e180d6 0xd0c4704247938e)) (q (w 0x264e12285ea9043 0xa824e3c24b06d5 0x217a508c27900d2 0x55e1c9827902ae) (w 0x10761c9841d1325 0x40a42fc7f30f75 0x105c2334993848a 0x10c408f83b8949b))) (q (q (w 0x9043e4886094d7 0x29c63fd880090c3 0x1b6423386af1771 0x17a435b862d0faa) (w 0x19fc155462d8cd2 0x40c20583150532 0xeac07b8669020a 0x347c1764103849a)) (q (w 0x11fc2148d9f11ce 0xa6654d83f30b26 0x29aa176c39f19f9 0x2184131467f83e2) (w 0xeac4c9883884c7 0x1ade12e82a08d5f 0x1923eacce302cd 0xd4c0b38015023a)))))) (q (q (q (w 0xec2a3401582da 0x184c0b5824104da 0x39407687851856 0x1e443e487d1002a) (w 0x1bac2158d890fc2 0x37e4242401585ba 0x9041a7403b8e76 0x5946c48df90f92)) (q (w 0x98c0ba42418b26 0x3b4120844d0e22 0x1f9c18687a50076 0x221423f82dd0f8e) (w 0xfcc10485930dd6 0x178c22c84c48483 0x17d46244215842a 0x19cc4de42638b26))) (q (q (w 0xd3e3f2830c84db 0xcbc3e582630401 0x8060db8a9b0036 0x182432184a30c71) (w 0xc7e122831e84c7 0x10a46cf8ccf0061 0x2a2a242ca1f1936 0xbea242c4850c36)) (q (w 0x1a9418a82750156 0x92c41c8467001e 0x121423f4467848a 0x1fcc321863b110a) (w 0x242c2090c12 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,46196027622603199355924068726632161286),(2,252559415088166876883751968787),(3,1744443222983347055652775141621764),(5,544759511011577729990475849861),(6,12953510009),(9,396334361072549893),(10,6076872075081096519305917573482637558738286624718450707341328),(11,106115154288692),(12,1863716624540600491071390044178322314247068182133382103045),(14,544973491754409989),(15,2535600808242131822202296369053714),(16,120957353115700),(17,62871669679760696973426833),(18,14429528197),(23,14429757573),(24,2555883222985489329609869976092716),(28,396364599655473159),(29,2535588432771522699445232151658516),(30,3246874677494522519559),(33,3763487110844574400551),(38,14362927247),(40,9076694405056833142919),(45,299612925304902570389738430493),(52,79723788034088),(53,84121834545192),(55,79723788017704),(56,84121834528808),(57,84122371432488),(59,648593671881523241),(60,684622468900487209),(61,83572548509737),(62,609136625549371947772552855685),(63,314474553374898509820704751645),(64,9298167939327006572692),(65,3837386691972967055367),(66,1918587497101152796676),(71,3914960668637869004936133393236060),(72,61964495758257750625460372),(73,66195809783272061550067844),(74,571992890830938144),(75,468396903785209861),(76,4612208486566060204064),(77,16979533911),(79,110016861793418370311692329),(81,1139537163924217958),(82,1139536064412590180),(86,8301967165713808564359),(87,68009715161149554038136982),(88,470467693448185180483509993616),(89,113260906135695),(90,100609676443681),(91,2068966730215651793863039443591174),(93,57429880105955486069825671),(97,7637744768020833730696),(99,120958561230900),(101,309514329334900468891244347396),(102,69826370822199),(103,1143983032949768252),(104,4021840617514677665836),(105,1148555359436914878),(106,563017029201076269),(107,1040457422702567571),(108,127008962699471),(109,5792966772361092284561),(110,562985691710201881),(116,1823973793681547270),(123,828752501658509364),(125,7932955736241567227927),(127,10000425012),(129,1031410636598706216),(131,6936804518167793008680),(133,828746453270700084),(134,86321663090740),(136,10537312308),(137,10000310324),(144,4612231007314452406297),(149,1787976884513071108),(150,247725470047789063),(151,572004985794387999),(153,21103948820068795428488092630357426180),(154,11602018592498214711982074808562220610060055461912),(162,1139528365683712054),(165,7748456757111532191891),(171,968374534258720808),(172,4612122919274195165201),(173,963857191877664901),(176,1040449171868319797),(177,436899197540294678),(178,562985691508899871),(180,35062095634499488666796037),(183,9076667382909312073768),(184,689133765310586932),(186,68723436593188),(193,36874525164759746403885085),(195,1048257536285724293920558600276517646350991364),(196,247725469846462489),(200,12953264180),(204,802221719743082816760656986121),(206,4464530930843183751197),(207,1581182),(208,4575283473772683313201),(209,4021840617514879008812),(210,4095636594410358423596),(212,76473265985273360310304932),(213,172884214037717294613900813555206646497305),(218,37783211944481459865616416),(219,562985691240636436),(220,7932924208294592167999),(223,79169199677481),(225,12952436760),(227,8117414157133750182035),(228,3468267126628559265811),(229,1040449725315408017),(230,4685864843627626668057),(232,19345137664825822487609374),(234,9076816011044274528403),(235,117655865073689),(236,2069023683316546772584944172580868),(240,7785350241959946649652),(244,4464503896049669316628),(245,118211392823431),(247,3246811621601711407121),(250,1008889889078911009),(256,11419330872861255594058094492116860724041465692184),(266,631411082262823192958776557713),(270,1013430876330254481),(274,67102725648525156399825031),(275,968380035038912647),(281,314474553374930016325123514406),(282,172882718453373177816531445364251940995113),(288,171523084570006304265462166858921807249433),(290,95118829191208),(291,40878466845031459475914359228731555880),(292,127008962355240),(293,90718635196456),(294,125905154768936),(295,125905155432488),(296,1130498624762978356),(297,125905692565556),(298,125905155432500),(299,70126147164355527891656745),(300,1026915284114505769),(301,1026915284114505781),(305,29781374234875278603019584103400328618467288940569),(307,3837386660635610390535),(308,572013781216280623),(309,3800425643783823237127),(310,4612140932572455116853),(311,274853519207667371243443904518),(312,572017632124198943),(313,100617059360808),(314,96218475716648),(315,127005338427432),(316,100616522227752),(317,127005875298344),(318,127004801294376),(322,14646994047942407692292),(323,1035923583015108649),(324,1035927981531652233),(325,9150449853405432553513),(328,3837377657284981891077),(329,572025878663061551),(330,18438074320190232779202568),(332,20771641860736647532980918168276058116),(334,4686017983609626157081),(335,101716033871912),(336,6789194543930004275240),(337,8560118009300832780328),(338,8560081975006121230376),(339,8560118003803140194344),(340,8560118009300832550952),(341,8560118009300698333224),(343,572025876515348512),(344,220455974060076),(346,14905541204447678767136),(352,314474553374898510370527682585),(353,299612320325443395514253123604),(354,490925348289355796),(356,8486529200182671515712),(358,567044850418962585529831628948),(359,6789226061979496546436),(360,16577388670),(361,8560329705974398378119),(362,4612231007312170688537),(367,572025878662856735),(370,631423777755140872551546732710),(372,544965795038658580),(374,7932924198398114988072),(376,12819341489),(377,609136020495963651069638131753),(379,309503145848709327832360493081),(380,9335083923479846879284),(384,671084725137514518),(385,1967616585244835444633674426081297),(387,1819489987478298665),(388,19647295278696244109811718),(391,140202430685341),(392,106114751782952),(393,97318524297256),(394,11879702568),(395,544751954929949145337651363976),(396,136901613223976),(397,572024226576769071),(398,106114751766568),(399,8560118007649551155240),(401,8523409191831168762004),(403,12953460776),(404,11879456808),(410,38388006918205595376345110),(411,9298154361448183603253),(412,108312969494662),(413,12282388532),(414,12550823988),(415,12013690932),(418,4686035980413466746909),(419,9408807852679108116639),(420,127008962355252),(421,42207532655818064186526380050776989832),(422,119860593139845),(423,14314894102872073764880),(425,32988905898004),(428,8523220010955307024424),(429,10268876852),(430,623979815286658157105034461236),(431,15100780691),(432,3247018808627530489878),(433,136904768413748),(434,101715899752500),(435,846777896961876020),(436,846777896961998900),(437,828760198978109492),(438,846774597487591476),(439,846777896022474804),(441,1751935993403334700),(442,7932946729590055813172),(448,2039904),(450,855785096552431766),(454,1581180),(456,69219046921740840957354132),(457,101717106917416),(458,101717107744820),(459,136901614297140),(460,106115288719400),(462,9408947493956987871391),(463,101717107744808),(464,136901614297128),(465,9187302805305969246343),(466,106115287646248),(467,7748195527985669267509),(468,106115556941876),(469,101715093651496),(470,1031445275578392782),(471,9224241334397867106356),(472,106115288473640),(473,1013428127618293917),(474,9297731023634443018295),(475,136901614051368),(476,26598766387504839699669014),(477,572007186361409558),(478,9150449853405433364521),(479,9150449853403419287593),(480,314474553374898510371400196113),(481,2576175541246984021427135044763676),(482,33539064520742),(483,1044962122311065775),(484,314473343748102608295335100441),(485,1015872),(486,4575283464424686755886),(488,36573252918026624127148037),(489,309521583406448604964677025821),(490,127008962724045),(491,9408839381174766108724),(492,8449626711987856973876),(493,292758717542432797),(494,314474552452529780388885151774),(495,9408947487359112798260),(506,38387859321715215682478105),(509,70124486732196270561460264),(513,139100570230836),(514,1842001386330562566),(515,609131486028015899737309896756),(516,106115557081245),(517,842263300809064500),(518,36573216056064773611290649),(519,1139548160517324957),(520,8486470648441861120040),(521,7932969247588931018900),(522,123707407442073),(523,69520577224711166858862737),(524,103366375186484),(525,103915459944500),(526,1139511322648936488),(527,139100905775156),(530,4686036011199658041364),(541,38385424153325907137044505),(544,4279883343371408973829),(547,3800452665933490757639),(548,95042822770879580410568210117864794868779015158874137),(549,14765154356),(550,38083487868852574695555102),(551,990910128676118580),(552,1139528916379344948),(553,1148548762098712766),(554,423386749323124755),(555,62568921648468431511666835),(556,77076658808251026444042385),(558,1842040971433844782),(559,106115691282591),(560,9261094287949012394078),(561,105015642783903),(563,77075109142135596252561448),(567,9408965512752537133215),(571,74357719601440902302318798),(572,13503588686185123004494),(578,94295447527208320107749493192340535582053639750221849),(579,1013416031312617512),(580,8117035822322813411369),(582,30829416361257694270636036),(585,4612154448317998604329),(587,7933027780640057204869),(591,4686036001306402545743),(592,119688268350334854356123680),(595,7932955736241568268447),(597,74357129229057803783684231),(598,554662123192514910529805615157),(601,66497856775239681491214470),(604,314465183056012789434441646124),(606,224306412503116),(607,140203169374423),(608,572010484896112671),(612,139102650605716),(615,572008834085085206),(616,563017031415865413),(619,1819489987679600669),(624,869295894159401012),(625,71334740861516989099909265),(627,572017630178107414),(628,2535588431865529432625493901279264),(629,69827377635407),(630,118203875909655),(631,396364601467985942),(632,2576175539736195830422856714870809),(633,215419098289421144135301373970),(635,224854020571180),(636,14765711556),(637,123709487816756),(639,16980295801),(641,4612082370932415651865),(644,77076954032733892203765910),(645,8412152194057900466201),(647,1393961287692549893860890330479552483880599583),(649,2576175535504770962805720116510796),(651,8523265060148270588057),(653,123709689569425),(659,1751949738842415122),(661,1139537714687459534),(662,628949711360424896934249136275),(664,1108003719121936531),(665,7121271975399778410631),(668,4612122900580148682772),(669,135804451586196),(672,574473998380517170498289197081),(673,38387232159450402621153321),(678,135254830145734),(679,122060220711062),(681,631412290081838163164841181236),(682,6789203543979815608381),(688,563013731471810620),(689,571992890830880815),(690,4685941425715099918383),(692,1365185175439756402694),(693,36572035423906712019771398),(695,1044962121573064870),(696,572014334193311791),(698,1837515932202229766),(699,4612122919274396975136),(700,16980574295),(701,4464508418342605004825),(702,2353017036080389092356372759486505),(703,136904768167990),(706,67102135271649454511538321),(707,21104030033898618830230241173674639389),(709,38387896039554180803002384),(713,4612230989719984775200),(714,123709756219444),(715,5172633488774476053746941877870742),(717,65894058020277164241461384),(718,83569393999959),(720,120960373170228),(722,572025876515356719),(723,69825297080375),(730,549710361891531115279700910121),(738,8486470652292232568985),(741,391843407506776071),(742,1837538473331490847),(743,74356022284786945529905204),(744,25994783133577488414113798),(746,1013430326641557663),(757,846777897297674292),(761,74355727132364972410175540),(764,572024229395554366),(765,631415917375805841116434145332),(776,2039872),(778,562985691509088288),(779,125358419640452),(781,4280113054993776779309),(783,1031425481684066356),(785,314474552710793193074127724585),(786,1031448572635545640),(787,103915527053364),(788,8523265057397880832040),(789,37783211994021055766913094),(790,77077470577600051557072936),(792,74357424422001724364054665),(793,846777894210412596),(797,3837386693622905561120),(799,115461875507252),(800,4280131070491999150116),(801,36573806527533659726225415),(804,15302025268),(805,1008893187613794337),(806,544968543952085012),(814,118210654576692),(815,127008962027560),(816,828760199582089268),(817,15638257704),(818,995365345026801724),(820,15638241320),(821,1121531562514907176),(822,16712015912),(823,1117020816129425449),(827,4685936901221664596009),(828,37783211800350326656507945),(831,396352505027747865),(832,37782916828106973918961705),(835,626473226191728011716364329117),(836,139100905914420),(837,4686036011203349094429),(841,2287643987311497232388),(842,463926291520200745),(843,1130506872912248884),(844,3837138962656239099909),(845,4612122917624927748127),(848,1022418281489924148),(853,9408965504507206557855),(854,136901614051380),(855,77075441183528923494252584),(857,1108012517094187048),(858,968361341596360756),(859,6789194542828612812839),(862,68916889231285581740482612),(863,3837386686477556654159),(864,8322490455),(865,563013732344291388),(866,828760199649271860),(869,3837386676580274069545),(873,563017031751663708),(879,846774597487476788),(882,532372554315810976548017905704),(888,454892702778335252),(889,563017030878896181),(890,711638568502304823),(900,1139534415212519476),(903,828760198978150452),(905,982941922646356913473246666773),(907,77078282130749906077515828),(908,122106193817057960447385617),(909,55616491349509745386070056),(910,9408947493956786569375),(911,4095636603756207259692),(912,35061247124809994245414953),(913,8191322758108935544991),(915,8597128597636841111604),(916,3800308532600386084889),(917,1121531562715979828),(921,9408884439714182652111),(922,20771540433841510343916365919721848864),(925,563013729055580180),(930,38387490346313439473090585),(935,8449437548705657290792),(937,7674552683927042113669),(939,2576168107864461350941290377101356),(941,572025878662783005),(945,571983915489628299758756618280),(946,7674624745370176069774),(952,968387732626989209),(955,423386749323370515),(956,571987391796207641),(957,172884214037600916159510796999939458318356),(958,572025878461554743),(959,3579064697305511960596),(960,213858904293420),(961,8560320669634796781608),(962,222652312633348),(963,3318039),(964,224851335888900),(965,38388007003774538052255797),(967,1139528366354800704),(968,3252489),(969,3318025),(970,3350793),(971,2576106206630961520332417897013269),(972,119860861976724),(973,1783495277937418316),(974,14698127508),(975,122609975935006),(976,995348850271780896),(977,4280113054993441464356),(978,4612122915974922108945),(979,3318031),(980,3350799),(982,120960708714548),(983,12953534641),(984,2576083923407211262830772337451026),(985,3318037),(986,1044961019980455988),(987,563013732343971891),(988,2576175535806227528339347684556831),(989,3320765255823988736044),(990,1906764406486337091359701582528516),(991,869283249036443676),(993,1121496923536334900),(996,3252517),(998,69827377872990),(999,2576083916757676479044399046737926),(1000,3252519),(1001,66498484090639526938181777),(1002,982960964445509964894031781908),(1003,544994935452770372),(1004,216057927548972),(1005,14646976032994075500562),(1006,217707194990636),(1007,544994935452770340),(1008,222105241501740),(1009,14765711508),(1012,170155806733153449549166769915529905045529),(1013,9408636702147627589684),(1014,4686035980413466746921),(1015,53198639737299335484858408),(1016,1121523861571182644),(1017,31435871780665638412476448),(1018,6789122479188066156560),(1019,5922750836580945777829956307550212),(1020,220458121805900),(1021,292763115857379348),(1022,463906499438460975),(1023,8449590683741196812328),(1024,2089231806845254059076751081005060),(1025,7932969247590541836447),(1026,80274080735272),(1027,1031424930250530868),(1028,1148544913942167758),(1029,562979093835259945),(1030,153521189556928375632842383381),(1031,8449455560357066211380),(1032,1130521714037350462),(1033,76473819184913245789143092),(1034,76775866172376164510892084),(1035,292766964148076561),(1036,851250156950986844),(1037,3318085),(1038,13758783636),(1039,70125630461850188782829608),(1040,824257148368265256),(1041,3252551),(1042,3318087),(1044,222657145061452),(1045,4612122903329531928607),(1046,132045178619909361936869482459837818355718),(1047,1801492083522560018),(1048,1837518131762454546),(1049,68726724976693),(1050,15053106167432971141196),(1051,9335088447419096809500),(1052,9408623198495705374772),(1053,18740379584585983353618453),(1054,292764215503224854),(1055,75567051060247575357587496),(1056,519990433655269480112784834612),(1057,217897094246439653417228115990),(1058,120960709066900),(1059,67294743390343628143016938562010685461),(1060,3542193746400837730332),(1061,609136020496080732015968829588),(1062,12483698728),(1063,4685909879623765975069),(1064,8523251547150365327510),(1066,9076843046387410083975),(1067,1044961022799061125),(1068,103366442246196),(1069,69218235035286125534937148),(1070,1044961022799355956),(1071,141574580437472460322190449119267658235936),(1073,4686035998006323879967),(1075,9408879915220948369448),(1076,127558718431396),(1077,4686035998007867203613),(1079,1134992872366907445),(1080,950360687451996212),(1081,4685936895723972141087),(1082,125352446599209),(1083,287220224957064504800886964228),(1084,287220224957064504802296365062),(1086,8301904129062719234088),(1087,828762947488784520),(1088,100616321048628),(1089,7010591510958125006983),(1090,436884902009765913),(1093,1139528363938881564),(1097,120960373202996),(1098,292766963879583761),(1103,57430765657760713921413252),(1105,119989134471420643213639684),(1109,314473343784955576140735782937),(1110,84122639171612),(1121,9335160512714548895894),(1122,4612230989719984816164),(1133,123151275712537),(1134,69822218027972258880102425),(1135,1112490274037334068),(1136,84122438541352),(1137,968380033025499176),(1138,828752501322186803),(1140,5866771763054439981108),(1141,76472675441731484377055377),(1142,4686036008453496381469),(1143,40877493286884628375772194670289092628),(1144,7932955736791659372584),(1145,8302025743298712887456),(1146,36573585135079029607907335),(1147,16979574880),(1148,4021822604766240948252),(1149,1035946124077375622),(1150,6789122479188067024919),(1151,4685968444013457104918),(1177,631411987850383259507547480116),(1183,125908712800453),(1194,292766964819157021),(1195,7268485594932174037033),(1196,126457864577158),(1197,7047219239441146486809),(1198,69827377741886),(1199,572025878461472799),(1200,123708212748441),(1201,7933045821429597528223),(1202,69825498406943),(1203,1148544913002610895),(1204,572025878662799391),(1205,7564052382712138514580),(1206,7564011834922329342097),(1207,314454301432251563378183651334),(1208,1071984270166614182),(1209,4464404828953904390164),(1210,572010482681241625),(1211,6789122479188201316392),(1212,423386749323337750),(1213,522453294862737428),(1214,16846127252),(1215,34088551882774),(1216,1148539965200285846),(1217,140202162249881),(1218,4279914871318385139757),(1219,572025879938170940),(1220,87421443301508),(1221,9408807852129016660127),(1222,571987392802971689),(1223,8301863582922177691784),(1224,7121271962204766388360),(1226,83017289097269),(1227,436884902009708561),(1228,455608181404255965171851526174),(1229,3246919713490326421521),(1230,67102135271650004401569934),(1231,9408668240539762811030),(1232,8117414157133615865989),(1233,833201119059836952),(1234,67103315912816914783772817),(1235,123153423212569),(1236,1013428126947205273),(1237,9408668240540568223894),(1238,34088551882759),(1239,7121271975399778410649),(1240,172880724449088029615778438938986404847634),(1241,7932924208295196221575),(1242,1008893188150665249),(1243,7932901679850490855571),(1244,4612140932571314167849),(1245,1116976830227611700),(1247,38388007003774538052198453),(1248,127008492937414),(1249,4464404830053617344537),(1250,391848905400533023),(1251,6789203541231573303336),(1252,5866771764703707332743),(1253,711654509541597217),(1254,14832746653),(1255,123614657439076978249580550),(1256,1008892088639037473),(1257,4612231009511999447081),(1258,292764215905869846),(1259,140200551833772),(1260,725165861937872960),(1261,725163659088871452),(1262,1013396238090027144),(1263,1108005919286091926),(1264,69825498669118),(1265,76775054691292153923223700),(1266,125907839983764),(1267,14430011540),(1268,572005537026596895),(1269,824242853374230568),(1270,689133764974657566),(1271,828746454143115304),(1272,100615582834820),(1273,4464548966684451979286),(1274,8560118002702353473576),(1275,522450545815232532),(1276,4612235521360111607837),(1277,69521425950588288814538902),(1278,1031442522436575284),(1279,10000318516),(1280,7084252354570109820981),(1281,2039932),(1282,10268876934),(1283,5030513005692728290866909575946281),(1284,86321931657350),(1285,1318507669546836975705700224253956),(1286,572024230267854903),(1287,532352604752062255020540092457),(1288,55617340003327623834951720),(1289,571992890495352870),(1290,6789122481387425824901),(1291,5152286701149998147341654684778638),(1292,136904097628375),(1293,982950990770541594116064747538),(1294,1108011966599970950),(1295,436884902144081945),(1296,135254359744647),(1297,38388007003774538052255804),(1298,4095636601008770613294),(1299,2072672),(1300,125908846616709),(1301,69823399006939383589814312),(1302,76775866167856072209104948),(1303,571992890025443359),(1304,689132116713570344),(1305,31133160660864922755940356),(1306,574473698252265853157117050920),(1307,837770147548946472),(1308,8523224525002375233576),(1309,136904768413849),(1310,4464566958540355608614),(1311,522450545815232548),(1312,4021840619162602684460),(1313,4685909892270431813702),(1314,1139531116677685405),(1315,34088551882790),(1316,828750302635262087),(1317,609136623815170812868958421032),(1318,5172583961500354207818467184451729),(1319,74355948497810652302508182),(1320,571992890495377446),(1321,140204578291884),(1322,4685909891719534927897),(1323,869299744127836317),(1324,218254266122244),(1325,4990047223805073543605530114949160),(1326,3579064689608527888401),(1327,9076816018191838306482),(1328,572025879065534511),(1329,58034269084635029630877751),(1330,257507245719818253582884552710),(1331,571992890830749727),(1332,4685936918815997894663),(1333,3246919721187377668121),(1334,1031445275376517253),(1335,127004800630824),(1336,1148576860777745168995188323105316881930813444),(1339,292764215905927199),(1340,118210789040275),(1343,69825297104947),(1344,4612122919274195165209),(1345,3247018815225137127449),(1346,3247018792682598375431),(1348,819741999438700567),(1350,30240126844950),(1351,14094073949),(1353,3579064714900986667039),(1355,4612235521357964099629),(1357,4612230989720119058468),(1359,562982942461566996),(1360,139644487065687),(1361,119793849829129694672346391959510620192772),(1363,2039934),(1365,100615985537171),(1366,1126035161940942995),(1367,7932969247039242313863),(1368,1144019871287582878),(1369,8080520668986331078804),(1370,4686022487208985485344),(1371,1108009218089869462),(1374,8449613206687204286623),(1375,118209782145156),(1376,79167588868105),(1378,824246153117843588),(1379,9076694401758298259591),(1380,1143998427991883804),(1381,38387490413869084560539692),(1384,572025877991710751),(1387,100615985488004),(1388,828750302635278469),(1389,13154549853),(1392,572025880273715260),(1396,126451958226985),(1397,135254360244374),(1408,292768063391260689),(1409,66497856797758229383905413),(1412,139103322169492),(1415,136354474958935),(1416,69827377872958),(1417,572025877991792671),(1418,9297978754048064987190),(1419,9298194926832661831741),(1420,138548934615101),(1424,136904768676024),(1425,571992890360979485),(1426,32946549349750620708782124),(1427,19275915559573569869821912760382242852),(1428,1144014365272825887),(1430,4685909894469522219040),(1432,138553766912117),(1433,125354258776196),(1434,100066161860671),(1435,562985691240456221),(1436,127008022913159),(1437,4612122917624928198688),(1439,4685909879623900274705),(1440,1787959290313760772),(1441,7121271971551084273725),(1443,3246811622151735681029),(1446,2109588495269298967992738181750792),(1447,571992890495336480),(1450,4612122915975123410969),(1451,1744440747103489872843257378029572),(1452,25993897505195122300600324),(1455,34088551653395),(1457,125909182554260),(1459,4685909893919765954589),(1460,3247018808627530489881),(1461,37478951172067865758367772),(1462,1918587496001439842308),(1463,108313439338637),(1464,3579064702802667421716),(1468,3837215523849904463880),(1470,1040449725516660871),(1471,1139548160517439645),(1473,572017632325591071),(1475,122609976574111),(1476,83572547723273),(1477,69822679752751),(1479,1108003719927685270),(1480,123709890969806),(1481,69825297080351),(1482,279253417023758361),(1485,123709488029855),(1486,14094540948),(1487,572025878663061566),(1488,38083524784860919274766366),(1490,4685909892269961633817),(1491,1108007568553951367),(1495,436884901674221599),(1496,4685909894469521760281),(1498,563013731270230075),(1499,74357461301979076927676551),(1501,69827176046639),(1502,3837170492802037260324),(1503,1139538264443338916),(1504,1144037465621373086),(1506,4686035998007800373303),(1508,4575283472122811891761),(1509,69218234859628143518851122),(1510,139102650605721),(1511,58337607600936672474431647),(1512,563017030409134125),(1515,405368501919383568),(1517,562985690569449504),(1520,292768064666312729),(1521,122060220588185),(1522,571992890830741529),(1523,4280131071041889673284),(1525,522446696249237523),(1526,968375087236694163),(1528,8080394567646874599564),(1530,563013731270271035),(1532,4685909879624235933725),(1533,4612230984222426505236),(1534,571992890830938160),(1535,571992890495377430),(1536,1108007568822427783),(1537,127008492937366),(1538,69827377619015),(1539,7563957791726800871560),(1540,436884902144081949),(1541,3579082729849721724959),(1544,572025880273846332),(1546,7932955736241568268438),(1549,463901001746030614),(1551,887310291930628229),(1552,4685909892270431789088),(1555,30829748465705265861550086),(1556,19647369056666439204921348),(1557,1787946096174227460),(1558,1751935993403244575),(1560,3468384250457051414550),(1562,8523251547150365376678),(1563,15436669071),(1564,71939646596776409689276550),(1565,38386715538020300621275180),(1568,711647912471830561),(1570,4464548966684787662880),(1571,127008962437172),(1572,563000534513369133),(1574,123153423212631),(1575,127008961380404),(1576,4686017978110256078873),(1577,562985691710218269),(1578,3246919706893256671252),(1581,4686036011199792324653),(1587,572025879535558743),(1590,138003474841748),(1591,571992889958408224),(1592,7932955736241568268423),(1595,702629719711604764),(1596,125908510998661),(1597,463926290647785513),(1598,454892702778163205),(1599,396364600662237203),(1600,9297870651718048931895),(1601,4464503909243540373512),(1604,47832447107091),(1608,1144031963700273247),(1609,125356339265668),(1610,50512448813203952637728450889788850181),(1611,117655865139289),(1613,292766964148019217),(1614,869295893689606294),(1615,122060220211335),(1616,1040455223410417811),(1617,995365345026842684),(1618,572017629976780822),(1620,38386900045993434027507756),(1621,124809335308436),(1623,30829305680793252013326340),(1625,37783433390982036238041165),(1627,9371954918371362455710),(1629,71939646596753318401589398),(1630,4464575992129365925929),(1631,2068961776641626276041733942878212),(1633,123708816654469),(1634,4612122919274195460125),(1635,4686017983609291030598),(1638,1040449725516685447),(1640,314470321470447071964445335577),(1641,21104030033896805367731869979041521717),(1643,9408965508355497320620),(1644,391847256133115929),(1645,671102868623106084),(1646,140203236565158),(1647,2072640),(1648,9076870068535266394247),(1652,463904850171043881),(1657,572025880273846364),(1658,3247018800378709876743),(1660,995365345026842732),(1663,572008833883758630),(1664,139103322169477),(1665,38387232159441056772317225),(1666,3246865670295267778565),(1667,436884902143983641),(1668,126457663250599),(1672,828750302903738518),(1673,454896551270432809),(1675,2089231806845364757556692634509333),(1678,572024229798355023),(1685,1842020078028251140),(1687,4612122903329531928601),(1688,30829748429675369062522886),(1690,1819524072808636460),(1693,554003234286264358),(1695,3579064714899979952159),(1696,240189082819664412155060797484),(1701,436884902143926289),(1702,3247018792682128572423),(1703,98531291680769657035685929),(1705,1012666085222314956790849224708),(1707,4686035993059998187599),(1712,36876517642827479434805287),(1714,119860794851473),(1715,55617340012335922936791142),(1716,3726535066004918345748),(1718,4280086022948169146423),(1722,74356059178275094828253334),(1723,468400752277233669),(1727,59847953106111429574983815),(1729,140203236565190),(1730,9408695262138332397718),(1732,1783461190794838047),(1733,725166961448943632),(1736,287220224957064503152223617030),(1739,98530332310453589293457414),(1742,7010591510957521100935),(1743,1819489987813892140),(1753,4280113056093489889316),(1754,725163654659670032),(1757,53199193144132843315757192),(1758,3246771085906328821767),(1762,140202699489439),(1763,454899300049502253),(1764,1013398437112283152),(1772,123707944042560),(1773,15100510272),(1775,8301863596116719902868),(1785,716158662817661060),(1786,3837386691973973352455),(1788,4021840609816753848364),(1795,70126220757663846895968406),(1796,53198602834803988945272968),(1797,3579064689608527872017),(1800,8523224525002106986646),(1801,3579091737048439324689),(1802,19647295310230786880356356),(1805,563017031751532604),(1806,1130507972356915350),(1813,126451958227045),(1814,126459139006569),(1821,2072696),(1822,16980353230),(1823,16979828883),(1827,14905261979071758606377),(1828,981896879624298639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c22e85750061 0x1cd2018c48507ee 0xbc415044a38b12 0xafc05b42f18706) (w 0x2ebc16d847f135a 0x2de53b81f90862 0x1194470884d1471 0xe7c65d8c350276)) (q (w 0x1a74331827b12e2 0x60409c88e08707 0x1acc36c86aa8a8f 0x9dc15445758df6) (w 0x35fa13bc663062a 0x12bc13e806902a6 0x20ec1b987aa84fb 0x3c6002801b01e2))) (q (q (w 0x41447e423d847a 0x32fa18ac25d151a 0x624009816b01ca 0x7cc3bf8b95023e) (w 0x21341fd4189865e 0x9ec61a846513ae 0xdce331833b0726 0xfee2408e4708fd)) (q (w 0x1f4a232c2f5050d 0x1b8c2cb45e3843e 0x282c3904597933e 0x29dc218825f12fe) (w 0xfea309c32f025a 0x29643c287fb1b12 0x5b408b811d00c2 0x165a08bc1f302ce)))) (q (q (q (w 0xd1e1a381550dba 0xdb21fdc3df0571 0x203a086c10d1606 0xcf452f441b8836) (w 0x17602e8a588b2f 0x15ae1978bbd0ad5 0x1c11b809705d1 0x33a460d82650252)) (q (w 0x227a003c32f025a 0x12c232463995b2 0x4ac34c829a8097 0x18c5a6412b86ee) (w 0x64444b429b840a 0xcbc40544659202 0x386c163872c8d33 0x1a960c888a0858f))) (q (q (w 0x245a355c3eb1769 0x228c3ee46a58d4a 0x362402e816a8e23 0x184614405d9852) (w 0x31c2396c16d02ce 0x31414b800f04ba 0xdb4079824304aa 0xcec24183e11aee)) (q (w 0x1fca121c0e10c1e 0x1b0e3dd8df90d86 0x11d436184b70945 0x1eac3e2872d0486) (w 0x14fc285860f185a 0x10d4104869b0856 0x59c0308c2a8487 0x16fc04e447582da))))) (q (q (q (q (w 0x30ac0e480c9038a 0x3ec009409d81e6 0x8c4133809d012e 0xcec23a80e106da) (w 0x3414072805c813b 0x109c121872d00bb 0x32637381f917b6 0x10bc21483f305ed)) (q (w 0x3ee17f87e881e7 0x166a0e2c1410429 0x384a036c93300da 0x4ac0b188290b6e) (w 0xf9c2178d9f0fba 0xc2c4cb8d4b0f4a 0x30a2095c20b17b6 0x2c044cd81ef1aee))) (q (q (w 0x164c07d41c98616 0xdd207dc209110a 0x1eb41ad873d080e 0x85641d8a9a83df) (w 0xcbc3fe8a7116e1 0x54c25542438412 0x85610a81b684cf 0x173a203c39f0b89)) (q (w 0x275446b447593fe 0x2cd423f44a3921a 0x1d4c62044ab87e6 0x3c25184ab1396) (w 0x30dc4ac8115027a 0x260c2a68551174e 0x6c2251c5290dfa 0x22c034806f1be6)))) (q (q (q (w 0x6c61948c070b52 0x128e3aa84a31135 0x3c0d680250301 0x28c426d85ad06ea) (w 0xd6c1d584bf174e 0x14a437e865d0f5a 0x33142c684e88957 0x22c3f744b787f2)) (q (w 0x22e24b84c5001e 0x1d5425184ab1135 0x90a251c9111246 0x8241e8864d07c6) (w 0x39414c89268487 0x24ac48181b707a2 0x1d9452944db8412 0x146405482fb0ea2))) (q (q (w 0x1314213825d0d46 0xca40d8897f151a 0xa640f381f502be 0x38407280ed061e) (w 0x270c0db88cf116e 0x24f448389410cfe 0x57437e875509b6 0x126431642998946)) (q (w 0x136e3aa892a85f7 0x13a612686690549 0x166e481867f1195 0xf5a045c20f0115) (w 0x25ac16b836d039e 0x137442683e10d7a 0xf7c242846709be 0x18347168925089e)))))) (q (q (q (q (q (w 0x1d0426287ff0b52 0x44429486fd0a7e 0xc20e7c6b5061e 0x38b4492863b0c86) (w 0x1394133800f05f6 0x1d0445986b5039e 0x240c29486fd0a7e 0x82437384b70b36)) (q (w 0xa6425184db124e 0x21c06140319246 0x20bc6b040c380de 0x30dc11284b4839f) (w 0x12ac1d581ee844b 0x1bf4491855f1136 0x24444e188b28533 0xf5e2af889a85f7))) (q (q (w 0xb92101c203096d 0x25fc546842704ba 0x1aa42548557022a 0x24aa172c5290dfa) (w 0xf7e48188cb0a06 0x24aa018c0311221 0x24444658b351056 0xf5c01844678eaa)) (q (w 0x119e49184671306 0x2552242c6eb0405 0x247446b88bf10de 0x1d7c23344a3921a) (w 0x9742298c3888cf 0x4541bd8a8d084e 0x14a437e8ccd0aa2 0x226a255c2e5065e)))) (q (q (q (w 0x12ac1eb88cb0312 0x198c34e862f1206 0x6da0c4c4671246 0x226454d848501e2) (w 0x1c744ad88b081e3 0x31b406944ab861e 0x16a426c80e1084e 0xbec35d81b71a5e)) (q (w 0x12ac26286851222 0x240c17280f105aa 0x198c31783d709b6 0xaec42689830ebe) (w 0x1a7437e839d0572 0x3c623381890aea 0x248a0c4cb411519 0xa6401840f181e2))) (q (q (w 0x602018c75f01e2 0x1e7403889f5045a 0x28c4262800f0672 0xd6c1d58967173a) (w 0x198c2948ccd0cba 0xb9644d82998ebe 0x232c0f98a6b1221 0x1d7c1eb890305ca)) (q (w 0x248c07880310532 0x1ccc04884c48533 0xdb412886e101a6 0x1ad41878627001e) (w 0x22cc37e8529176e 0x14a45db820313fe 0xd24598898307ae 0x1bf41ce82b9048a))))) (q (q (q (q (w 0x1d5433185750d3a 0x1d7c14c892b1222 0x248c3aa80f10062 0x3c60878a6c8063) (w 0x1d0430782411135 0x1e9442f425187ae 0x249400a81650c12 0x94449388cb1136)) (q (w 0x11fc16e8593036a 0xdc44da83f30906 0x136c5f183d70dd6 0x34441940158062) (w 0x1d7c48841b5855a 0x56491801504a3 0x5429481551301 0x34bc48840158062))) (q (q (w 0x109c495889b1246 0x1d7c13d864708a6 0x5434e86630533 0xc45f187550dfa) (w 0xf5c1208910802b 0x248c715875f1136 0x2f8c3aa87411256 0xab600a803106e2)) (q (w 0x1944156869d0531 0x2f8c3aa86fd002a 0x3844e340158062 0x4540a78167001e) (w 0xa660ab83930676 0x53c0078113138d 0xcec1c9815708ea 0x1bf401880150ebe)))) (q (q (q (w 0x3cc33c40158eba 0x24944e982508063 0x4f4007810918f2 0x1bf444d8551174e) (w 0x3ce26d80150a52 0x5448180311221 0x136c079875f0dd6 0xab620b872281e7)) (q (w 0x221c46589a5041e 0x287c17e830b0192 0x14a45748927110a 0x22cc5f1889b07ae) (w 0x45c182805c85cb 0x1761048885143e 0x17421383471195 0xb541f982e5143e))) (q (q (w 0x1c1c1df889b1222 0x540798be307ae 0x3ce491875f09b6 0x131430583d907f5) (w 0x142461b80a7127e 0x14a437e855703c6 0x83c4998496814f 0x445ed8692822f)) (q (w 0x7e408a813d001e 0x24442a88ba70862 0x1bf44c181911196 0x352a17dc0150a52) (w 0x29a14dc30b0536 0x2edc0a98557149a 0x1fac1078117001e 0xc3c35a85290dfa))))))) (q (q (q (q (q (q (w 0x2ba434b80d2814f 0x352c14d83e1084e 0x4440538887132e 0x24441ef82031166) (w 0x1b9c3928707077a 0xf5c29f889b0a16 0x240c26d80f305f6 0x272053c75f002a)) (q (w 0xc1c3ee87a70f66 0x3241f08d0705fe 0x80c0b281c905ca 0x1b9c05a8bdb15d2) (w 0x226c46e892707ae 0x221a04ec53f17c6 0x269412e8b8916f2 0x275c04e88cb1316))) (q (q (w 0x80c45981110836 0x2ba4285833b0dce 0x5444d853f11ba 0x29c1288be307ae) (w 0x1d7449180f309b6 0x27608285e2802b 0x301a053c93f1089 0x47441640c9843e)) (q (w 0x7cc0b6816b01ca 0x14a41ad8b9c81e7 0x24745e688b0822f 0x251a08ec1f903da) (w 0x29c29e83e112ae 0x2762628105013a 0x22da0e4c1051739 0xfcc1f88941179a)))) (q (q (q (w 0x10d4616834e8537 0x164c181848308fe 0x59634d83f302ca 0x22ca172cbcd1255) (w 0xbee5ce80e10a72 0xc0e57483d510e9 0xbea182c3f31401 0x14a40e488b307fe)) (q (w 0x542f285df098a 0x23220e4c89b09b6 0x7b64e588b103da 0x13140e481171135) (w 0x72600a85e50bbe 0x16bc300816509b5 0x17942ef84c5098e 0x1e7c0e485d9134e))) (q (q (w 0x59648880150e82 0x244402e83f309b5 0x7244d387410f3e 0x1d7c0b280150bb2) (w 0x1d040f9879e80bb 0x55c14c847482cb 0x1bf448883df0726 0x1742ec89a70bd2)) (q (w 0x543aa81c902ca 0x2a0426d42998ebe 0x17f42c0844f1166 0x24fc2ec89a70b5e) (w 0x17429f82990a16 0x17942ef81c902ca 0x542ec8923002a 0x207c5f688e0802b))))) (q (q (q (q (w 0x96a02ec66304f6 0xf042c541658cd2 0x392406041c9855e 0x301c6b2820f180e) (w 0x5449640c18652 0x2c60c680b084b7 0x6e619681b914fd 0x2a43b285e71339)) (q (w 0x2a610781550a32 0x11a414380530e45 0x11841c4838b0b5e 0x14e38286db0dba) (w 0x9c656582710f75 0x10cc39089ad1c29 0x37e214cc98d0dd6 0x28da17dc80b1a26))) (q (q (w 0xe241c282bb0682 0x30610780c0860f 0x22a1a3c6dd0e7d 0x22e55583290152) (w 0x2fe2170c2e10349 0x27dc481434f87e2 0x2c841d080e1073b 0x1bbc1f987e30cda)) (q (w 0x109c1838d3487ab 0x24a42c083d4860f 0xf662318a4e87ab 0xf5671d83d51255) (w 0x179449f86951249 0x218c493892d097e 0x13e446584910002 0x195424943fb9432)))) (q (q (q (w 0x24fc4938925082f 0x286427c85e70bc2 0x24a41fd800107e6 0x22e21eac58107aa) (w 0x229a1fdc8a1020a 0x179c55e44319592 0x114e0008926886b 0x280c49444619252)) (q (w 0x26921eac3d508cf 0x83c29785e1055a 0x24a41ea8380855b 0x11d642a807687ab) (w 0x1842114c22912ed 0xc4c6dd43d587aa 0xf561ea89288957 0x62c0e38a5703bd))) (q (q (w 0xc5a0c5c211029a 0x8444d0808700de 0x77e10886e4838f 0xeb218bc701176d) (w 0x21421d6c5d30bae 0x77c22d8155063a 0xc441ec44b78732 0x1c140ef8155063a)) (q (w 0xff43ee41df8732 0x1bbc4c344bf87d6 0x291404544db87e6 0xe461c884c48117) (w 0x1c8c371804b1829 0x13760f1804b986e 0x104c07cc0f911c1 0x31e2209c1431322)))))) (q (q (q (q (q (w 0x3bc5ab44df8212 0x172077c32f01ce 0x3d4470405d873e 0x17fa07ac17f02f6) (w 0xf1c20444f98b82 0xf1e305865b0a2e 0x335a26ec15509b9 0x7ac007450394a6)) (q (w 0x145e5cd88d08a13 0xeb62eb8b910759 0x14be0078147171d 0x24a21d6c3ad17c5) (w 0xa2415545398c22 0x136c49542898546 0x161226dc761125a 0xab62f082ad064a))) (q (q (w 0x14e41ea84db1251 0xf5628b893a864b 0xc9226dcb8f0f31 0x2532192c9290eb2) (w 0x81c6de45178fda 0x2be23480ae8aa3 0x1c344c388f90e5d 0x162e13d8e068aeb)) (q (w 0x34d22cdc05f0f09 0x285a2d6c47f1936 0xc7415c404d809a 0x16fe4708176863b) (w 0x1f624c853b00f9 0x1f412b8093127d 0x2c43d7407d8c16 0x5041c2848f0656)))) (q (q (q (w 0x294a049c22108b6 0x1aa43dd875105b2 0x1d8a058c6fb09ca 0x2084525453b873e) (w 0x1c0c331827b0716 0x2aac2df45c5873e 0x4141cf8141041a 0xa0e1418d7e8baf)) (q (w 0x23aa1a5c4690695 0x3e443f45d98b56 0x177e1cf82191bbe 0x36a09dc13b11c1) (w 0x130c00589f106be 0x36e08289610446 0x3d2261c59d1241 0x14ca2cec20d0a8e))) (q (q (w 0x178e555800f04f2 0x28ca2f2c5830d55 0x49c52a816902c6 0x16e42ad8455065e) (w 0x17a60af854a82d3 0x302313c3251241 0x18b6037808717e2 0x156c47f8cd11861)) (q (w 0x91c1ec46478b72 0x201419482ab0696 0x189c0e68538848f 0xd2c55389288697) (w 0x4441f434b9206 0xc1c1c487850dba 0x394519854a8023 0x16242bb8b7101da))))) (q (q (q (q (w 0x42183c5b9165a 0xc1c08a811b024a 0x114c1d086f911b6 0x109c494876d0696) (w 0x189c29c84671a5e 0x46494876d1246 0x91c56b810f0c59 0x27444da81f51556)) (q (w 0x574192801103ce 0x1db43ac85390cda 0x24a41a583a10df2 0x464948759125a) (w 0x319a0fac5a510f1 0x162469584bd0d1e 0xc1c59685771a0a 0x16e42ad82091256))) (q (q (w 0x189c23080111c76 0x24b449483810a72 0x1672008c9290eb2 0x243a123c8af020a) (w 0x2482183c8a71476 0x226a192c3251542 0x1df4496434b8022 0xe8619284670a72)) (q (w 0x28ec4638cc5048d 0xc1c44d8863076e 0x14e419284670742 0x1d6400889290cda) (w 0x19dc49640119252 0x428b894e848f 0x1c9429c82471252 0x28ec3338924848f)))) (q (q (q (w 0xc1e22984171206 0x91c30883f30696 0x1d64008892908ce 0x4649483811252) (w 0xfcc4c385f708fd 0x4421984670dde 0x24a43b689230a72 0x19b41a5892d0afe)) (q (w 0xfcc18340119252 0x444948467048e 0x24a43ac834b0a72 0x443cb82c28023) (w 0x1f746988188848f 0xc1e4d68d308313 0x25fc0c28b410f81 0x169c21e83cf0b66))) (q (q (w 0x28fc00d89750e2a 0xcbc1ab80e501d6 0x18a20c2c0110dd6 0x61417b432582aa) (w 0x28e051894c85ef 0xa121a5c88b117d 0x1aac62487dd1742 0xa1619780110dd6)) (q (w 0xa621d0c76b1225 0x4660088bff0232 0x22ec45783251151 0x1bac39d87108533) (w 0x6f41e743258022 0xfac1988b93087e 0x9cc1c341bd8e1a 0xe861d089368663)))))))) (q (q (q (q (q (q (q (w 0x123c1a083110639 0xc461cc845b070e 0x4437587b706ad 0xede2bd8010863b) (w 0x2c421e7c317001d 0xf660e8895d0e3e 0x27c26a884710c9 0x27e00886eb1066)) (q (w 0x1c146808abf1185 0x241400a890e882f 0x13140488e1c88a7 0x5545228421081e) (w 0x5449b40918566 0x62c007446192a6 0x13ac1758a248317 0x32cc3e6895d0b06))) (q (q (w 0x1c342e08bb1174a 0x3042233c0110dd6 0x145e00883fd0cea 0x11e6436879b08f1) (w 0x95c21a83170315 0x182c32d89cd01e2 0x244229cc52901b2 0x5446c454b8ee6)) (q (w 0x54489455b919a 0x544a14577923e 0x1bac018457b925e 0x20141ac40318022) (w 0x13140a6845686b3 0x1a40378ab3001e 0x84415182a50916 0x5361f5818480df)))) (q (q (q (w 0x341a0c2c32f1a2d 0x2002152c571086e 0x24321f5c32f0ffa 0xb1418e4145828a) (w 0xb4c00742c587fa 0x244207810f0db2 0x25ea048c2b31556 0x2ff2169c0110dd6)) (q (w 0xfbc00886eb130a 0x5d4406837a863b 0x28fa1fec32f087a 0x2ffc1a281b7101a) (w 0xfcc00886eb0866 0x53c1a18d74868b 0x354663414f8e0a 0x14aa06ac0110e1a))) (q (q (w 0xb8c588440f81b2 0x445dd8a3d05ce 0x11a444144378e1a 0x16ac0788687001e) (w 0xdc0b644579556 0xe84497448b82ce 0x24e426488c08743 0x543b589428993)) (q (w 0xa1d0c4610742 0xe0b3816d0916 0xc1e219830714a1 0x14ae4a480151261) (w 0x442af8ddb1245 0x15fe513892a8ae3 0x2422cec25b1241 0x15bc0aa858b0d06))))) (q (q (q (q (w 0x240c53788b31196 0x249c49086631256 0x441db83c90982 0x42048c3cb0afe) (w 0x15be49083cb84b6 0x157c51340918122 0x246048892b0022 0x14fc0b0c1610145)) (q (w 0x2442048c0110122 0x17de481857f801a 0x129a14cc2991161 0x110408c44a788c6) (w 0x337c19780110dd6 0x2440088015125a 0x240c00680108233 0x12bc14146278232))) (q (q (w 0x384421089a1001e 0x45402b8aab041e 0x13040b3816d1196 0xedc45985ab0412) (w 0xa52141c99b110e 0x5ac4cb830b007e 0x17643e78ac1110e 0xacc14180e101ca)) (q (w 0x130446581551c22 0x22cc4818a270412 0x189c1df8911076e 0x4408c80910e0e) (w 0x38fc459403f924e 0x3404465800f1646 0x249c4818b391736 0xfc2af89230ae2)))) (q (q (q (w 0x5449681190022 0x1ec201fc92b0022 0x15742dc820908aa 0xfc0b040918022) (w 0xf8c1f5403f8022 0x10cc5ff831d08fe 0x90c07084c88233 0x157c4e183d10232)) (q (w 0x4400a853f0412 0x18243f982628233 0x4dc02f83330fee 0x20943e487d10006) (w 0x1f843ee87930f0e 0x1fec0b3816d0916 0x442af86eb05a6 0x99c00740038412))) (q (q (w 0x14a449f8a6d086a 0x1e141a885ac826f 0x4dc49286431b66 0x291442288870922) (w 0x1c142d5814b0116 0x1bac48188b31196 0x38400883b70a52 0xa9400180e501da)) (q (w 0x130408c853f0412 0xd1a001c0110abe 0xccc253835707c2 0x17c13c8b590f06) (w 0x19ec0788887001e 0x38b42d5808b1556 0x1bac48188b31196 0x15c328853f0022)))))) (q (q (q (q (q (w 0xde0b3816d006e 0xdc07081371089 0x1c142d58a451556 0x240c45988cb1c5a) (w 0x18bc1db84c10006 0x46410480110abe 0x54496803f19be 0x13fc00840038022)) (q (w 0xf8c0c240038006 0xde19787fd07de 0x28fc15e84290309 0x90c01b848308fe) (w 0xcbc3fe82090dd6 0x24e201bc0110abe 0x26c202fc09b0eaa 0x4432b86eb17d6))) (q (q (w 0x55402984568117 0x240c45989251196 0x130404582390c5e 0x1c1c23983bf076e) (w 0xfc2af86770412 0xfe008800319be 0x337c01f80911241 0xf2c02f40038006)) (q (w 0x15da001c0030022 0xc513403f8742 0x122c08d859a8007 0x14e2ae816702da) (w 0x17e48184171249 0x1a441308d3b0e8d 0x3c61cc85e28117 0x12ca001c0031255)))) (q (q (q (w 0x221c13e81cb139a 0xf8410887d5040e 0x240c18d864d097e 0x244416a88b3096e) (w 0x232c008855f0e1a 0x22d208cc921124e 0x46400141378532 0x71c2f0818a8233)) (q (w 0x6c40e589cd098a 0xd40918551110e 0x22cc46581890422 0xb5449089271222) (w 0x1c3418d814d18b6 0x38400180110abe 0x240a08cc11901da 0x248448888cb03be))) (q (q (w 0xb5408c81370297 0xc23380030022 0x1dea08cc0110abe 0x4de00886eb0e76) (w 0x157c60285e91841 0x179422441618b72 0x32cc09b8161144a 0x16e41498c6712ba)) (q (w 0x1bac08c8121048e 0x442af80030e1a 0x442af80030582 0x230400a88b48233) (w 0x62e08c856e8313 0x5ac2dd85f50509 0xb8c6578cf511ea 0x49c07680e5151a))))) (q (q (q (q (w 0x157c19782c319b2 0x11bc20441c78022 0x8441a683110dba 0x3c437d8867061e) (w 0x22cc4658a6f1206 0x71c4938911125a 0x4640c5801105aa 0x62c00181210006)) (q (w 0x39455140f18022 0xfcc16183d10852 0x157c10485931a5e 0x13646e241c78022) (w 0x34c34e86630d76 0x24b4465853d12fa 0x3842c08671124e 0x113439d86ab1066))) (q (q (w 0xb7409082fd038e 0x34bc4428593084e 0x62c07883f30412 0x4400186eb0232) (w 0x20c032832481a7 0x19a4492860918fa 0x61432887d5040e 0x9a43c0878d0fba)) (q (w 0x157c62d814d065e 0x1f5400840838022 0x2840d381da81e3 0x43c00781530fde) (w 0xa7c03740fd81fa 0x3f455981b10182 0x1be1938211091e 0x25745af81cf148d)))) (q (q (q (w 0x221c03784271622 0x8c404180f1040e 0xac454f82e907c2 0x22cc46581850fba) (w 0xb5437589211222 0xcbc13489690e1a 0x442af814d18b6 0x1012037c0110b3a)) (q (w 0x12f45eb842500b2 0x1a6c2c4827101e6 0xa742e08ba512ca 0xb54459814b03e6) (w 0x442af8d1d00de 0x167400180d30e1a 0x157c16040598022 0xc02c859d0022))) (q (q (w 0x160c57040598022 0x101452c84bd097e 0x32cc0b4813701da 0xb04090845512ba) (w 0x29a468e82930b72 0x442af86eb0e1a 0x20e2c4883480df 0x3c62db86bf0c01)) (q (w 0x1bc07ec2511259 0x1b246fa816a821f 0x28cc2028d531a56 0x3b42c485830106) (w 0x442af80f101ca 0x164087800281cb 0x194c12040ed81a6 0x157c01b820901ca))))))) (q (q (q (q (q (q (w 0x113439d86ab0022 0x164c090803705ba 0xfcc1048d2f110a 0x34c02c806f01da) (w 0xde00180110dd6 0xdc02cc54b1245 0x13443398be681a7 0x151409284a481cb)) (q (w 0x12ec2e185230776 0x24941278ac481db 0xaec28b83590b16 0x2aac38c8d35110e) (w 0x240c331878b108e 0x2c4c49388cb1166 0x2b8460884d5039a 0x3c6008855d07e6))) (q (q (w 0x209c42980ed0b21 0x3c416982c509ee 0x2b8460884d50b4a 0xedc008855d07e6) (w 0x24b2078c0110aba 0x466491810f8eba 0xc01b80d301e2 0x57c2c98d3481e3)) (q (w 0x211c2e183bb12ba 0x127c37580eb0aea 0xfcc5708c1109aa 0x21da092c0110aba) (w 0x157437585c3088e 0x37e411f87bb0022 0x298416982c506a6 0x2b8460884d5093e)))) (q (q (q (w 0x494008855d07e6 0x34c01b80f10232 0xfcc5f240f18006 0x52e2d187e2824b) (w 0x3ac07089211166 0x5a601b892301e2 0x24844658b9b0739 0xfcc00886eb024a)) (q (w 0x232c5cd8902830b 0x3c40b481848317 0xdc491800301a6 0xde00880f10b3a) (w 0x240c5cd81251195 0xdc2a589210062 0x1c4c25f40318006 0xc94147843a81a7))) (q (q (w 0xbdc0a680d281e3 0x263407882e881a7 0x1bac197844118b6 0x18c07940f18022) (w 0x2784592406397ae 0x74468e86950c82 0x10dc28b817507b2 0x4438686eb0472)) (q (w 0x160c275806281e7 0xa742e08ba50b12 0x29c070813680c7 0x17844ae808b139a) (w 0x2ba426e85af0bce 0x3cc4928539124e 0x240c22d82110022 0x22cc49088cb1222))))) (q (q (q (q (w 0x269c49182c105aa 0x34c078408b8022 0x29e008898d18b6 0x22c031c0630021) (w 0xc44d38923014e 0xc601b80030022 0x4437583f303e9 0x1bac162803a8117)) (q (w 0xb14045403b8022 0x22e008855d1a9a 0x1b341dd8d570ae9 0x34e15a82fb02be) (w 0x34a045c08b0a95 0x169404f84d5108e 0x1bac1f989870de6 0x3ac008855d0e1a))) (q (q (w 0xc42f8808b0a96 0x3b2045c003006e 0x32cc23c8a251046 0x319c2dc806f02c2) (w 0x157438686eb0526 0x18c4ae81370022 0xa4c2dc8091014e 0xc42ae808b1246)) (q (w 0xc601b80030022 0x15f2031c0110b3a 0x1be34089b909aa 0x1ba045c031021d) (w 0xfcc00886eb0cb2 0x26e43d1857c80df 0x4432c82390dd6 0x15741f980fa8123)))) (q (q (q (w 0x24b449182510022 0x18c04580370006 0x2f2a001c89b0062 0xeb2018c0110dd6) (w 0x2d8c0ea4037956e 0xae46668a05001e 0x36432f82490a52 0x18e380860b0d66)) (q (w 0x86465088e102f1 0x240a045c0030286 0x44001805d137e 0x29e02e8902813f) (w 0x57459180ef12e5 0x10cc4d6832f0006 0x1d9c49540d38022 0x11f204fc09f01d7))) (q (q (w 0x2ca453b89ad091a 0x1411f808b11b2 0xfcc0db8a3f01c2 0xcbc6e380150dd6) (w 0x23dc23040058022 0x27c2958453000a 0x152c008800300ba 0x1649189271242)) (q (w 0x3d44f880711429 0x12b2045c003073e 0x249a04fc0030286 0x14001892100c6) (w 0x2c4c46540059246 0xc48185df00c7 0x248c008809b1256 0x42076c059000a)))))) (q (q (q (q (q (w 0x4404d892b137e 0x3b4491854b000a 0xc1c1892c81db 0x3b408740ef9206) (w 0x21bc32640ed9246 0xc00880e1020a 0x5ec07c817e81e3 0x2fec45840f58006)) (q (w 0xc00880e1020a 0x524515817c81f3 0x3ee5028903073e 0x29e00180a71241) (w 0x3bc2dc853b1205 0x18bc07685590006 0x143a053c011014e 0x802077c1f90b76))) (q (q (w 0x34fc001815d07a6 0x6dc11e80110ab2 0xc0ae8a9b07a6 0x24ac092c01101da) (w 0x29c008862f0136 0x2de05b80ec826f 0x4de00881370b39 0x1bac1aa856906ad)) (q (w 0x536001815d0022 0xd2c44481050bb1 0x24dc64880030022 0x1d3410585af1806) (w 0xb6416d82e70902 0x26b40a683e3060e 0x4541a7831d1426 0xcbc31780ed12fe)))) (q (q (q (w 0x57e05384330e82 0x4da0b0c1151805 0x44317878b02be 0x57e05381370866) (w 0x4dc0af809b0769 0x29c008862f01da 0xcbc098814c814f 0x57447a87bc8263)) (q (w 0xd5c1aa801b0006 0x442ac86eb065e 0x4de05389108037 0xc9c247415f833e) (w 0x6c3df842707c2 0x27a42dc83d312ba 0xc1d880110ab2 0x29c488892b02d3))) (q (q (w 0x26c31780ed02be 0x61648181758022 0x6142e2813b1471 0x29c0ba89a3064e) (w 0x5d609b800302ba 0x5d403889ed1a21 0xaa20c2c0030762 0xc1d88185062a)) (q (w 0x61609b83270cc6 0x61445a84131151 0x18bc07689690f7e 0x4dc1d8817502be) (w 0x18bc076875b0006 0x5d449040ed82be 0x4dc076838c82bf 0x244c02e890081db))))) (q (q (q (q (w 0x57c47180fa80bb 0x29c0ba80ed00ba 0x49448c405d8006 0x20c13640a780ba) (w 0x16dc2d884f71052 0x85400d84291b3e 0x1ff41008dc707e6 0xf4c197800302ba)) (q (w 0x29e05389110022 0xcbc05389c51221 0x4404d8c971256 0x442ce819f0232) (w 0x21fc09d80f4814f 0x3bc46540ed8006 0x121448188b30bae 0xfcc0088003192e))) (q (q (w 0x24ac08c80a71222 0x16740cf80110136 0x2f1448140a78022 0x3ee053891101df) (w 0x17242e1819d1091 0x2b844ae847f09aa 0x10cc1f980111822 0x29c07d89031222)) (q (w 0x3ee008809b1256 0x232a092c1691205 0x3d44c4890315a2 0x494491822b10fa) (w 0xc07d83b1014e 0x3ee008809b1256 0x80c46585d71165 0x1bac2ac89110982)))) (q (q (q (w 0x2442092c0030022 0x248c00185df00c6 0x18e07d80a7024a 0x3b6459822101d9) (w 0x564502871b110d 0x26bc10b88b304f2 0xc1cf81410bae 0x232c43580ec824b)) (q (w 0x442ac85b9024a 0x121c4918003073e 0xc07d80a700c6 0x2484008809b1256) (w 0x6f454b84f680c7 0x1bac21c8a670b9a 0x29e1f980110e1a 0x3b6008825b00c5))) (q (q (w 0x212c47086d7136d 0x235c45f820d02f2 0x34c294800301e2 0x18c5ff81150a7e) (w 0x22ca07dc0ed00ba 0xc1207dc0fb179a 0x3e429b83a70b46 0x240a07cc5290e1a)) (q (w 0x496001815d068a 0x1d9c07883370a6d 0x2ffc4d6814d0536 0xc197843301a6) (w 0x4de031853f0a52 0x49607681251221 0x244429f80d301f6 0x3ee031800301da))))))))) (q (q (q (q (q (q (q (q (w 0x2f3439f867b1171 0x160426a87d71256 0x1f9c18685110bfe 0x61c56587d9003a) (w 0x17045c1812904d2 0x3ec08e80b7175e 0x53440883e107c6 0x2ffc4d689e1022a)) (q (w 0xcbc21980d3063a 0x14fc07689110006 0x240c092801100c6 0x4dc3b3890c803b) (w 0x2de00e892301da 0x135421c80a712b9 0x1bcc37583f30e62 0x22ba053c0110e1a))) (q (q (w 0x327c21389dd0b0e 0x176c47984b5044a 0x231c4d481430432 0xfcc3988581014e) (w 0x2dc386834514c2 0x4402e86eb02ba 0x14fc00280ed0006 0x16031801d1246)) (q (w 0x1448080f91bb1 0x18c076801d1246 0x7617288b2800b 0x20205bc8371299) (w 0x14dc06f85730ed2 0x327450e800f0dae 0x11141bd811513de 0x14a42f8832f00ba)))) (q (q (q (w 0x18c4718a050762 0x18c20988cb0006 0x3b400180050762 0x22dc3b388be81bf) (w 0x3e63b9892281db 0x16481800501be 0x8b418986211421 0x14d408284710936)) (q (w 0xb3c52583411782 0x9e456381d3196e 0x2bac4f78b8f0822 0x3d447d840717c6) (w 0x5402e85f10a52 0x524382839f0022 0x37e0318003000a 0xa845258ab102c9))) (q (q (w 0x282417e827911e2 0x27640be8a2f0202 0x5404581e70822 0x1c141cf801100ba) (w 0x18c00180050292 0x22ca07ac1bb01be 0x37c02c40fb9646 0x17431888e08203)) (q (w 0xc00281490e0a 0x3ec080411d80c6 0x38447740f581ea 0x1bac176817d03ce) (w 0x140a48705073e 0x40600880630006 0x402092c0df1245 0xbb44cc89db07e2))))) (q (q (q (q (w 0x5241cf8125023a 0x37c0318003000a 0x88c04540f581ea 0xc00880df0af6) (w 0x22e00280630a7e 0xc1a188e10201 0x223206fc3f1000a 0x30240ff857b0452)) (q (w 0x37c1c4842708fe 0x15dc045818907e2 0x4400a853f01ea 0x140a48705073e) (w 0x23ea045c0630006 0x18c02e800311c6 0x3642002c08b000a 0x143758c6f07e2))) (q (q (w 0x2ffc481405d8022 0xd1406980b680c7 0x14001815d0cee 0x22e48889030a7e) (w 0x2cfc0698d8b13c5 0xc5028529002a 0x240c008853f000a 0x1c046018b8f02f6)) (q (w 0xc2948ccd140a 0x2dc08a8062816f 0x14383828b1222 0x14fc2ce808b0022) (w 0xa6c39040638022 0x241c2bd89150866 0x14375853f0006 0x1e72031c0630022)))) (q (q (q (w 0x174459408b820a 0x22c4e5853701c2 0x5400185ef196e 0xd601a85290022) (w 0x14202ec1051391 0x2f8c425881d03a6 0x277c2628a1d15d6 0x1c140a48529171e)) (q (w 0x10d471e85348117 0xd5c4b983fb10de 0x17404580e10de2 0x342451081b9006a) (w 0x140ae86eb143a 0x5242948b8f15d6 0xc5f185af0e0a 0x277c3cc40358022))) (q (q (w 0xd459c8a0513c6 0x2e3c5f18011002a 0x1c1400181490a52 0x158a01ac91100c6) (w 0x248a02ec00505fe 0x52c01ac3cb006a 0x231a031c003020a 0x5742518345014e)) (q (w 0x22e437805d0006 0x17459180a7117d 0x52401b405d90de 0x2b842c0848907aa) (w 0x22c382805d11ae 0xc01a85f110de 0x176008800500c6 0x372411b8cdb02f5)))))) (q (q (q (q (q (w 0x10e44578b010c26 0x1437580031646 0x34c463408b8022 0x265445740a79152) (w 0x29c59184390116 0x4400287070516 0x29e03180fa8117 0x3846b4841711a1)) (q (w 0x22c05388a91612 0xd429f800500ba 0x281202ec3cb00c6 0xa2c4c7817b0092) (w 0x8640a189a90e0e 0x14001803500ba 0xd402e8b9b0022 0xfa40c140359222))) (q (q (w 0x15ac094896f0e2a 0xcbc222812d06f6 0x2ba2024c011000a 0x14008852916fa) (w 0x7202ec003028e 0x1674481834f0fda 0x4429f80031246 0x1fb44954063800a)) (q (w 0x18c2ce89030ece 0x18e00280110a7e 0xc42788630039 0x76008853f0b3a) (w 0x232c00e80371245 0x21d400181490e0a 0x18c01a80050022 0x277c18184c4803b)))) (q (q (q (w 0x2ba443a80d9003a 0x1c140088005006a 0x244400180630292 0x241c43988ce803b) (w 0x14008857b127a 0xde1c6801c806b 0x14fc37a87730069 0x37e201ac037003a)) (q (w 0x20c2628cf3098e 0x27ec27b85e70bc2 0x31ec68e8427087a 0x2634008869919d2) (w 0x85c0a1870d000a 0x18e493801d0006 0x131c29a8df919f1 0x17845c3893b127e))) (q (q (w 0x10f44fd85db0bce 0x1a646748c7b084e 0x50c002898d0022 0x14a400e8003042e) (w 0x1dcc49e408b80c6 0xd400e80630116 0xffc2184035806e 0x178449f803113ce)) (q (w 0x540ae89fb0bce 0x7400182170022 0x156c08a84270a56 0x1c60d8ce918f6) (w 0xdc34c8035129e 0x5429f800302ba 0x240c1978011000a 0x2e3c4f18c02800f))))) (q (q (q (q (w 0x14a46668a050e02 0x2f3402d88a88063 0x111426f88d711a2 0x45409e897f001e) (w 0x44002801d08e6 0x5401840358006 0xc600180070022 0x1c2948ccd006a)) (q (w 0x136a01ac5f10006 0xd401bc14313be 0x14a46668a050e02 0x544968003000e) (w 0x1bd449640358022 0xdc0088015006a 0x14a46668a050e02 0x3b201ac003000e))) (q (q (w 0x167c0248077013a 0x13140bc88d71986 0xc42e9822b0ece 0x1c040028b8f1806) (w 0x1c2948ccd140a 0x11cc008803f0006 0xc601a853f003a 0x27c4bf87671901)) (q (w 0x14fc01f8031022a 0xd4008801d08e6 0x257c3b988ce8063 0x1c00e8c030b5e) (w 0x27a018c031006a 0xd400e80310ee6 0x15ec3b9801c8063 0xd4008853f0062)))) (q (q (q (w 0x14a46668a05006e 0x1e00387010006 0x240a018c4a90ee1 0x281429b4007800e) (w 0x2f8c1138b8f196e 0x17c40a487050a52 0x7400880150006 0x2fa01ac923000e)) (q (w 0xc8405984c5011a 0xbcc0a78bed0952 0x1dc007851b14f2 0x2adc56c817f155e) (w 0xe6c00280350456 0x1c0a48705003a 0xd0c31c40358006 0x52410b839b1006))) (q (q (w 0xc01a801d08b6 0x35c49f4007800e 0x17426f800f04ae 0x36430586510006) (w 0x440038ae910ea 0x26c46b4007800a 0xd627f892a803b 0x248201bc011000e)) (q (w 0x353c2a4403f800e 0x306c54680cb051a 0x15a411b88250b6e 0x23142428d9f0036) (w 0x57433c83f3036e 0xcbc2e586990006 0x442ac80050dd6 0x12601b803f1222))))))) (q (q (q (q (q (q (w 0x355c02089cf0105 0x1b3419989791486 0x3044659842d05f6 0x1c345cf85b915c2) (w 0x57437584c10526 0xfcc00880050006 0x12602489028083 0xa44b0885b1171)) (q (w 0x276c5248181001e 0x8c427980c501ce 0x274c2178429147e 0x27141f981b701e2) (w 0x4400286eb0cf2 0xcbc00189230e4a 0x1c1c145803f1222 0x1240088037000a))) (q (q (w 0xff439d40299206 0x44001815d0dd6 0x27cc6028cd28093 0x296404b837702c6) (w 0x1243bb87dd003e 0x26343ad8b9f0b72 0xcbc2e585590d32 0xfc0cf8011000a)) (q (w 0x240c01b802901f2 0x2acc4b684c4803f 0x118c05d800e8053 0x63c5f88089010e) (w 0x32ac166405b9556 0x1762f6893f0b0a 0x147433e849509c5 0x24fa031c1c50b52)))) (q (q (q (w 0x168c06d40778f3a 0xfcc4cb88868113 0x22e0028923006e 0x139435f8809124d) (w 0x302c2658b3b17ae 0x265c0038a9303f2 0x1564020892d07e6 0x1401f801f06e2)) (q (w 0x11b4031408d8022 0x104496808d1196 0xfc00f83710ab2 0x172020c0030022) (w 0x140a02dc05b139a 0xa0428085050eca 0x202466e8d830a32 0x10401b405d8d3a))) (q (q (w 0x2492020c08b1246 0x10401f800500de 0xfc49180370ab2 0x11f2020c8b30022) (w 0x11c1c78427037e 0x22436a86e313ba 0x24fc29b89f1001e 0x168c1af879d0932)) (q (w 0x1400f810512c2 0xc020803707e6 0x444e989251166 0x8ca020c037000a) (w 0x1eec51280d50c6e 0x7dc4b2869b1842 0x16e46598c670526 0x156438680050dd6))))) (q (q (q (q (w 0x342023c011007e 0x2b8424f82330b06 0xf84493825d1822 0x232c04983c7135e) (w 0x1c342dc8cb3008e 0x221c1cd875f125a 0x14375801f1222 0x183c008803f0ab2)) (q (w 0x248c01b80410006 0x1b3431b851280c7 0x37e417d80d50466 0x1c346598c670526) (w 0x304401f85590b72 0x1be00880050dd6 0x232c272814100b5 0xf84037843f036a))) (q (q (w 0x32cc2138583091e 0x1c345cf85b9011e 0xe6c195875f125a 0x1564375801f1222) (w 0x4401f80071246 0xc10f860f020a 0x16e020803700c6 0x1d7c44380471259)) (q (w 0xfc04d892b1222 0x3cc49640478022 0x11c488875f124a 0x26c00f83711256) (w 0x1040028011007e 0x2445a18b9e808f 0xcac3af8925125a 0x1449589110736)))) (q (q (q (w 0xfc2ac809b003e 0x11c001821f0022 0x22cc02d89230082 0x24aa00fc0410a96) (w 0x7c04d86eb0406 0x106008803f0ab2 0x7c01b875b01f9 0x37e2020c9230082)) (q (w 0xec0cd83db055e 0x1a2c57085a50b1e 0x43c1ff8011000a 0x10424987731222) (w 0x1400f803707fe 0x4400384fe803f 0x139406a81a4806f 0x1c0c3228477093a))) (q (q (w 0x1c4b48b931206 0x2ba430586570ca2 0x319c34682930b72 0x7c01b892b007e) (w 0x1f201dc0050022 0x33cc27285810052 0x24446fc81a507c2 0x26fc34c80490036)) (q (w 0x195c32880071206 0x32cc1498c6715d2 0x156438686eb0b72 0xec465820d020a) (w 0x24ac01f875b1166 0x1400f8659006e 0x191200dc0030022 0x6c3818141009a)))))) (q (q (q (q (q (w 0x109c01d88cb041a 0x1d6c4ae868d1166 0x1c3a085b918ce 0x24ac01f85f10ca2) (w 0xc574860b006e 0x6e00f80050022 0x17448181311519 0x265c4598887043e)) (q (w 0x244412e83f3090a 0x6c496875f19ba 0xfc2ac800715d2 0x4400f80371256) (w 0x1fd2003c003000a 0x1c43a401b9b6a 0x1e0028011003e 0x1d7449687ed0a95))) (q (q (w 0x248c00280371256 0x2c4c01f403b800e 0xdc49587731222 0x1c491875d125a) (w 0x2c10e8474807f 0x168c4ee879d00ee 0x182c328810512c2 0x240c0a08ae90e06)) (q (w 0xfc46582190076 0x248c0028011003e 0x14b2005c003000e 0x215442b800f0686) (w 0x1d7401b865102f2 0x50457487030c16 0x232c10c803b1206 0x14008801f007e)))) (q (q (q (w 0xde00180071246 0x338449f86b10ba9 0x4245028257015a 0x232c10c800b006e) (w 0x2ba43058703007e 0x240c00389230ca2 0x4400f80030076 0x4400f8875000a)) (q (w 0x1a845df4003800a 0xc12686690756 0x1e2d785b4800b 0x1dc446585c119fd) (w 0x10cc1328d03093a 0x1eb471e8903124e 0x2e57480031256 0x144888015125a))) (q (q (w 0x16640c8835b081e 0x16001892b0f5a 0xeac51888df0a5d 0x27f4294835b049a) (w 0x1449140118006 0x16001892b0e12 0x33342548531001d 0x524516401f8e02)) (q (w 0x540028705006f 0x7ba002c00306b6 0xee00186ad0dee 0x1649580051252) (w 0xfe001841f16fd 0x24ac71d80050069 0xae40018596800b 0x3643598625127e))))) (q (q (q (q (w 0xc380860b0692 0x2a41568390806b 0x1060018155188e 0x337a023c0051135) (w 0x1b6401f88b307ea 0x19ec3348bbf1246 0x1674023824d0ece 0xfe001892b0136)) (q (w 0x1d3c30f80ff001d 0xc19d839302ae 0x13fc01f89030093 0x100c459403f9256) (w 0x1c1c23983f5077a 0x248c66f800306e2 0x13600a8767125a 0x14a424c8435079d))) (q (q (w 0x14026804680b7 0x8ba023c03f1256 0x1ad41778b6f017a 0x25640078079050e) (w 0x1c8c26e804b00a2 0x1c142948499086a 0xcec253846302aa 0x1cdc556404b8006)) (q (w 0x79415b86070326 0x127461b82870c7a 0x38f44b185e704ce 0x12c22888450b32) (w 0xbe423184a704ba 0x2ba419d87050a52 0x2e9a025c00302aa 0x44c0078529086a)))) (q (q (q (w 0x38f2026c00301fe 0x3fc089800f03d6 0xd9440940518006 0x1440d4873f04a6) (w 0x3c4d98689009a 0x55402580ff0226 0x17dc00684c11196 0x248c04d859d0cf6)) (q (w 0x240c19d8705124e 0x313c307805f134e 0xfc02380051136 0x24ac27f80031256) (w 0xc18c866a800b 0x44c63c403f8dee 0x1d840028928808f 0x1ad402d40059256))) (q (q (w 0x3c2b68c008097 0x27f446f80f7098a 0xeac00887ad022e 0xc126889b06b6) (w 0x217421140119242 0x13600186690206 0x14028cbc51221 0x5f202ec01100b7)) (q (w 0x3c03582a1009e 0xcf421184990596 0xdac20a80f70c7e 0xd6c1d5836f10e2) (w 0xc12680050e4a 0x13e02e89231136 0x3e402ec00300fd 0xe9427088a5111e)))))))) (q (q (q (q (q (w 0x4402784730322 0x460018005049a 0x1dd2027c3f90c45 0x1439287410be2) (w 0x24f427d8b1680bf 0x257457085af0b6a 0x18e00184330e4a 0x3c06b801f127d)) (q (w 0x27f432e8529199a 0x18c494406f8006 0x143d6858100de 0x17c00889210006) (w 0xc474405f9222 0xcb4118836c80c7 0x69412f8a13052e 0x2a5c1f083e705c2))) (q (q (w 0x1c3458885431446 0x1be00186e70866 0x3c2d086d519c1 0x19441af85a31452) (w 0x1de0018ae90c16 0x8642ee86650c09 0x1dc58c8b131196 0x14540378ae90d3e)) (q (w 0x165426284e50e4a 0x14373835b16c6 0x24a402d89230006 0x226c008805f1222) (w 0x3c05582b88023 0x117c12a83af03c6 0x155c20d836d0da2 0x16bc24e8115065a)))) (q (q (q (w 0x2574365837f06f2 0xea408880050a52 0xc13286b50422 0x110c54783c280b7) (w 0x4440cb8529000a 0xc0e1405f8006 0x132008c01100ef 0xdbc350870f067a)) (q (w 0x1c941ad83ab049a 0x13600180050322 0x19c2a980c91ac9 0x1b44c48063001e) (w 0xc3c106835b0fd6 0x127431540678006 0x360c6e28df90162 0x10bc3d288090692))) (q (q (w 0xc0c1fb83e7084e 0x265c6a5820b15d2 0x14fc03388870256 0x1b9c10188b3061e) (w 0x6444888d3f1196 0xc30780050ab2 0x44026859d125a 0x226c49480110232)) (q (w 0x143410d80228023 0x22cc13a8b5500ea 0x1ed415182890556 0x141d2832709c2) (w 0x934334886902ba 0x2a5c0e440238006 0x24442198d070412 0x249c4658d1d0046))))) (q (q (q (q (w 0x248c01a870d12d2 0x1b9c1b889210b3a 0xdaa011c005134e 0x138201ac33f01fe) (w 0x724683404d874a 0x10cc1048a970bf2 0x132036c70d0dce 0x8c008404d8006)) (q (w 0x1b9c32384f08047 0x269c4918075824e 0x102c4264079800a 0xc12684e91166) (w 0x33d45b68c8904ba 0x5ac00980e100ae 0x1b9c104820316e2 0x8c0938005134e))) (q (q (w 0x67c48880030022 0x8e008802300f2 0x320c1be80e111c9 0xaac151805704ba) (w 0x49c1268669064e 0x248a03cc003074a 0x2c645f040238046 0x167427d84331166)) (q (w 0xc00287251242 0xc023407d8a96 0x8c03e8010808f 0xdfc31b892680fb) (w 0x10cc506854106c2 0x1fe2ae81270e1a 0x19a403c8911021e 0x8c008807d000a)))) (w 0x47 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,53),(2,1876092),(3,532352604752062271513415835689),(5,38219666047537536853635788874283753513),(6,12953510009),(8,136354810224664),(9,396334361072549893),(10,17114521721),(11,106115154288692),(12,1863716624540600491071390044178322314247068182133382103045),(13,6789090951233976631312),(14,711636918966345758),(15,8523364151436311208068),(16,120957353115700),(17,1117018609789886504),(18,14429528197),(20,62266616406588479379767441),(23,14429757573),(24,1040449725315408025),(26,101166076813364),(27,76775866311987753160704052),(28,396364599655473159),(29,139104932782233),(30,3246874677494522519559),(31,136904567349288),(32,69218936097135368879636625),(33,3763487110844574400551),(35,15369691269),(36,125908511285288),(37,69823915659912826265509940),(38,106113879220264),(39,314474552710793193073792065565),(40,7084121750183130882103),(41,122408203739877803095654417),(44,786496),(45,311734375016865118038824934271389725548585),(46,38388007003771790749597725),(47,567041523548358115044163575863),(49,716158662482231443),(51,1148505326691229841),(52,79723788034088),(53,84121834545192),(54,2576175541247168596955362910076953),(55,24593294097562191075567306557899595817),(56,84121834528808),(57,84122371432488),(58,314474553374898510372004093977),(59,1581080),(61,83572548509737),(63,574442566235420213844908630041),(64,9298167939327006572692),(65,1837537373954220110),(66,1918587497101152796676),(74,571992890830938144),(76,4612208486566060204064),(77,16979533911),(81,1035945570361876582),(82,1139536064412590180),(87,68009715129624356646543510),(90,100609676443681),(96,8043496574799511093288),(97,62568405139633267327148072),(99,120958561230900),(102,69826370822199),(103,1143983032949768252),(108,127008962699471),(110,562985691710201881),(114,37783433390985885132824653),(116,1823973793681547270),(117,1843324),(119,6715186868708939849793),(124,1581152),(126,1032256),(127,10000425012),(131,6936804518167793008680),(133,828746453270700084),(134,66497856856305024539598900),(135,1843326),(136,10537312308),(137,10000310324),(139,118211258556468),(140,1032288),(144,4612231007314452406297),(149,2535558721304328306551221196759057),(151,572004985794387999),(153,21103948820068795428488092630357426180),(154,11602018592498214711982074808562220610060055461912),(162,963870384137904182),(171,968374534258720808),(173,963857191877664901),(176,127008492937239),(183,9076667382909312073768),(184,689133765310586932),(196,702630819223224348),(197,123709486972958),(200,12953264180),(204,802221719743082816760656986121),(208,4575283473772683313201),(209,4021840617514879008812),(213,172884214037717294613900813555206646497305),(235,117655865073689),(236,2069023683316546772584944172580868),(240,7785350241959946649652),(244,4464503896049669316628),(246,864778000343506977),(247,9335160505015215530036),(257,4612208489316382941213),(282,172882718453373177816531445364251940995113),(290,95118829191208),(293,90718635196456),(294,125905154768936),(296,2089024),(297,125905692565556),(300,1026915284114505769),(309,3800425643783823237127),(311,274853519207667371243443904518),(313,100617059360808),(315,1040432680737505320),(316,100616522227752),(317,127005875298344),(328,3837377657284981891077),(329,572025878663061551),(339,8560118003803140194344),(343,572025876515348512),(355,4612235524110165966893),(356,8486529200182671515712),(360,16577388670),(367,572025878662856735),(376,472950223541218124266982146088),(384,671084725137514518),(388,19647295278696244109811718),(395,8523395679382683246727),(396,136901613223976),(399,8560118007649551155240),(401,8523409191831168762004),(403,12953460776),(404,11879456808),(408,74355948497810652570968104),(410,38388006918205595376345110),(412,108312969494662),(413,12282388532),(414,12550823988),(422,119860593139845),(429,10268876852),(430,623979815286658157105034461236),(433,136904768413748),(435,846777896961876020),(436,846777896961998900),(437,828760198978109492),(438,846774597487591476),(439,846777896022474804),(441,1148544910853832744),(442,7932946729590055813172),(448,2039904),(450,855785096552431766),(454,1581180),(457,101717106917416),(458,101717107744820),(459,136901614297140),(465,9187302805305969246343),(466,106115287646248),(468,106115556941876),(469,101715093651496),(473,1013428127618293917),(476,26598766387504839699669014),(478,9150449853405433364521),(480,314474553374898510371400196113),(481,2576175541246984021427135044763676),(482,33539064520742),(484,314473343748102608295335100441),(486,4575283464424686755886),(491,83571004678233),(494,314474552452529780388885151774),(495,9297978755149120151577),(517,842263300809064500),(518,36573216056064773611290649),(522,123707407442073),(524,103366375186484),(525,8449410521610939695156),(526,1139511322648936488),(527,139100905775156),(549,14765154356),(551,990910128676118580),(552,1139528916379344948),(553,819724409534857270),(554,423386749323124755),(556,77076658808251026444042385),(558,1842040971433844782),(560,1134976383652405334),(562,819690320177823768),(567,9408965512752537133215),(587,7933027780640057204869),(591,4686036001306402545743),(592,119688268350334854356123680),(597,52896408282395678191190056),(604,314465183056012789434441646124),(608,572010484896112671),(609,117657945514073),(615,572008834085085206),(619,1819489987679600669),(627,572017630178107414),(630,118203875909655),(631,396364601467985942),(632,2576175539736195830422856714870809),(635,224854020571180),(636,4685909894468984897567),(637,123709487816756),(639,16980295801),(644,968387730009636996),(645,8412152194057900466201),(659,1751949738842415122),(664,1108003719121936531),(665,7121271975399778410631),(672,574473998380517170498289197081),(675,55616491376532992619085864),(677,1843264),(678,135254830145734),(679,122060220711062),(682,6789203543979815608381),(685,711638018477965342),(688,563013731471810620),(690,4685941425715099918383),(698,314474553190426567134188896284),(700,16980574295),(703,12281913408),(707,21104030033898618830230241173674639389),(714,123709756219444),(718,8456708182),(720,120960373170228),(723,69825297080375),(735,55616491349509745386078248),(742,1837538473331490847),(743,74356022284786945529905204),(744,25994783133577488414113798),(757,846777897297674292),(761,74355727132364972410175540),(764,572024229395554366),(765,631415917375805841116434145332),(776,2039872),(778,562985691509088288),(779,125358419640452),(781,4280113054993776779309),(783,1031425481684066356),(785,314474552710793193074127724585),(793,846777894210412596),(797,3837386693622905561120),(801,36573806527533659726225415),(804,15302025268),(805,1008893187613794337),(814,118210654576692),(816,828760199582089268),(817,15638257704),(818,995365345026801724),(822,16712015912),(823,1117020816129425449),(836,139100905914420),(850,1026875694917255192),(854,136901614051380),(855,77075441183528923494252584),(858,968361341596360756),(859,6789194542828612812839),(864,8322490455),(866,828760199649271860),(869,3837386676580274069545),(873,563017031751663708),(879,846774597487476788),(907,77078282130749906077515828),(911,4095636603756207259692),(915,8597128597636841111604),(916,3800308532600386084889),(917,1121531562715979828),(930,38387490346313439473090585),(935,8449437548705657290792),(937,7674552683927042113669),(939,2576168107864461350941290377101356),(956,571987391796207641),(958,572025878461554743),(960,213858904293420),(962,222652312633348),(964,224851335888900),(967,1139528366354800704),(968,3252489),(970,3350793),(974,14698127508),(976,995348850271780896),(978,4612122915974922108945),(980,3350799),(982,120960708714548),(988,2576175535806227528339347684556831),(989,3320765255823988736044),(993,1121496923536334900),(998,69827377872990),(1004,216057927548972),(1005,14646976032994075500562),(1006,217707194990636),(1007,544994935452770340),(1008,222105241501740),(1016,1121523861571182644),(1017,31435871780665638412476448),(1018,6789122479188066156560),(1020,220458121805900),(1027,1031424930250530868),(1034,76775866172376164510892084),(1035,292766964148076561),(1036,851250156950986844),(1037,3318085),(1041,3252551),(1047,1801492083522560018),(1048,1837518131762454546),(1052,9408623198495705374772),(1054,292764215503224854),(1056,519990433655269480112784834612),(1057,217897094246439653417228115990),(1068,103366442246196),(1082,125352446599209),(1088,100616321048628),(1097,120960373202996),(1098,292766963879583761),(1109,314473343784955576140735782937),(1110,84122639171612),(1133,123151275712537),(1142,4686036008453496381469),(1177,631411987850383259507547480116),(1194,292766964819157021),(1198,69827377741886),(1199,572025878461472799),(1204,572025878662799391),(1208,1071984270166614182),(1210,572010482681241625),(1214,16846127252),(1220,87421443301508),(1235,123153423212569),(1237,9408668240540568223894),(1245,1116976830227611700),(1248,127008492937414),(1254,14832746653),(1259,140200551833772),(1264,69825498669118),(1266,125907839983764),(1268,572005537026596895),(1269,824242853374230568),(1272,100615582834820),(1276,4612235521360111607837),(1279,10000318516),(1281,2039932),(1283,5030513005692728290866909575946281),(1287,532352604752062255020540092457),(1289,571992890495352870),(1293,982950990770541594116064747538),(1294,1108011966599970950),(1297,38388007003774538052255804),(1303,571992890025443359),(1306,574473698252265853157117050920),(1308,8523224525002375233576),(1312,4021840619162602684460),(1316,828750302635262087),(1324,218254266122244),(1325,4990047223805073543605530114949160),(1326,3579064689608527888401),(1328,572025879065534511),(1329,58034269084635029630877751),(1330,257507245719818253582884552710),(1331,571992890830749727),(1344,4612122919274195165209),(1345,3247018815225137127449),(1346,3247018792682598375431),(1348,819741999438700567),(1363,2039934),(1365,100615985537171),(1366,1126035161940942995),(1369,8080520668986331078804),(1370,4686022487208985485344),(1375,118209782145156),(1378,824246153117843588),(1384,572025877991710751),(1387,100615985488004),(1389,13154549853),(1392,572025880273715260),(1396,126451958226985),(1415,136354474958935),(1416,69827377872958),(1417,572025877991792671),(1418,9297978754048064987190),(1419,9298194926832661831741),(1420,138548934615101),(1424,136904768676024),(1427,19275915559573569869821912760382242852),(1428,1144014365272825887),(1430,4685909894469522219040),(1432,138553766912117),(1433,125354258776196),(1435,562985691240456221),(1440,1787959290313760772),(1443,3246811622151735681029),(1447,571992890495336480),(1450,4612122915975123410969),(1455,34088551653395),(1459,4685909893919765954589),(1460,3247018808627530489881),(1461,37478951172067865758367772),(1462,1918587496001439842308),(1464,3579064702802667421716),(1475,122609976574111),(1477,69822679752751),(1479,1108003719927685270),(1485,123709488029855),(1486,14094540948),(1501,69827176046639),(1506,4686035998007800373303),(1508,4575283472122811891761),(1511,58337607600936672474431647),(1512,563017030409134125),(1517,562985690569449504),(1530,563013731270271035),(1537,127008492937366),(1538,69827377619015),(1544,572025880273846332),(1551,887310291930628229),(1555,30829748465705265861550086),(1565,38386715538020300621275180),(1570,4464548966684787662880),(1571,127008962437172),(1574,123153423212631),(1576,4686017978110256078873),(1577,562985691710218269),(1578,3246919706893256671252),(1587,572025879535558743),(1591,571992889958408224),(1595,702629719711604764),(1599,396364600662237203),(1604,47832447107091),(1609,125356339265668),(1610,50512448813203952637728450889788850181),(1617,995365345026842684),(1618,572017629976780822),(1620,38386900045993434027507756),(1623,30829305680793252013326340),(1625,37783433390982036238041165),(1630,4464575992129365925929),(1634,4612122919274195460125),(1638,1040449725516685447),(1657,572025880273846364),(1663,572008833883758630),(1665,38387232159441056772317225),(1667,436884902143983641),(1678,572024229798355023),(1693,554003234286264358),(1695,3579064714899979952159),(1696,240189082819664412155060797484),(1701,436884902143926289),(1707,4686035993059998187599),(1715,55617340012335922936791142),(1718,4280086022948169146423),(1723,468400752277233669),(1730,9408695262138332397718),(1739,98530332310453589293457414),(1742,7010591510957521100935),(1754,725163654659670032),(1788,4021840609816753848364),(1796,53198602834803988945272968),(1797,3579064689608527872017),(1814,126459139006569),(1822,16980353230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24a201ac0030069 0x161c45940238046 0x249c27d84330e52 0x157c4d381d70b3a) (w 0x30142e840798006 0x249c6818c6f055e 0xf45ed8ae90b3a 0x1d5c3be403d80f2)) (q (w 0x1e63868c6f055e 0xf43178bdb0b3a 0x147c1d9403d800a 0xf7c44389231166) (w 0x7ec10482051242 0x75c27d88b280fb 0x1f4044c003134e 0x7ec00283710e4a))) (q (q (w 0x13ec490403d807a 0x1f600188b31246 0xf6008803d0045 0x322463f84ef1b2d) (w 0x49c4118a590a4a 0x4c5428bdb0fba 0x49c045c83d0c2a 0x249a046c0050aba)) (q (w 0x24b4455807f0cb6 0x157400289230eba 0x4401e808d0412 0x152c4d3403d8046) (w 0x16e02f805a80ff 0x2d9c67982c70345 0x22cc02fc58d16aa 0x232c4918ab500b6)))) (q (q (q (w 0x249c13287790a96 0x2444373860f15d2 0x236002807f0e1a 0x2734465804b089d) (w 0x248403e88b312ea 0x17a025c0030b3a 0x16438686e7156a 0x183c04680d90096)) (q (w 0x14490859d00fe 0x16c0fe88b280bf 0x1de42a588cb1246 0x2444574892704ca) (w 0x12c0fe805880b7 0x167402f805b01b2 0xf401180111242 0x244427880f88097))) (q (q (w 0x157445580050dce 0x17e2ae807480b7 0x12c01e805b0045 0xf407e40118022) (w 0xc53240118022 0x4600889288047 0x114c2d08b151945 0xc392889708ca)) (q (w 0x1c141ad8036807b 0x4448140378006 0x16044d580ce8023 0xe54063825307c2) (w 0x220440389f10832 0x226c001833b000a 0x109c06e404b8022 0x54429983851222))))) (q (q (q (q (w 0x248445981e91196 0x9e43a7811101c2 0xd400780050092 0x93419d83930c3e) (w 0xf0444340358006 0x130446580411a3a 0x167403e89110e1a 0x144908089124e)) (q (w 0x44400b8197188e 0x10602580110006 0x2c645cd8a671195 0x164490859d016a) (w 0x12600180050e4a 0x248a02cc55f134e 0x22cc48882030092 0x16400286e7001a))) (q (q (w 0x10602580110082 0x12663382af0355 0x180c36984cd1bf1 0x1c2c4be858117ea) (w 0x1bfc41c82d908de 0x232c2628049125a 0x249c09089e50f3a 0xcec20d8c470c1e)) (q (w 0x1b9c05a8bdb0222 0xd4020855d000a 0x126001804b0022 0xcec13f81511b09) (w 0x1ec02a40598006 0x9fc05584b10052 0x6cc0c682b9015e 0x54410985a30222)))) (q (q (q (w 0x290460840298006 0xa4007405595c2 0x84c02a83e1021a 0x314415788cb1556) (w 0x311c0ae860f18de 0x44419d841b0a7e 0x168c00280b517b6 0x124491810f0006)) (q (w 0x1040258011006a 0xc00880171222 0x1b9c10188b28053 0x1562ae80050093) (w 0x248c5a38133021d 0x2a1439288b31632 0x2d400280550aba 0xa42bf8003006a))) (q (q (w 0x24a4020804b0022 0x226c333872a8023 0x4437b80030022 0x14244e640299242) (w 0xc29488930d6a 0x22cc2c68622806b 0x1de446580351632 0x1c94493892304ca)) (q (w 0x11c01f80011206 0x443b680050022 0xd45538010806b 0x42014c0291242) (w 0xa601480358c22 0xe0201fc58d009d 0x440028029178a 0xd44818011154e)))))) (q (q (q (q (q (w 0x143338362800b 0x28d2002c0030022 0x2572008c00f00e2 0x283a003c433000e) (w 0x1d0c1bc40298866 0xdaa01ac6c71a76 0xc1b440418006 0x12e001836c808f)) (q (w 0x442027c00306dd 0xc07f40558006 0x1d6001811280b7 0xcf203dc0030675) (w 0xc20f407f8006 0x23600188ac8113 0x17aa047c0031375 0xc2f940918006))) (q (q (w 0x25e00186328127 0x198204ec0030cb9 0xc1ae409f8006 0x2a60018688814f) (w 0x1c5a055c0030d69 0xc3ed40ad8006 0x2c60018648815f 0x2db2059c00316d5)) (q (w 0xc04240b78006 0x2ee001850a810b 0xd9a05ec0030d89 0xc3d640bf8006) (w 0x32600187c2818b 0x2052065c0030fe1 0xc27d40cf8006 0x34e001844a81a3)))) (q (q (q (w 0x216206ac0030e4d 0xc2e740d78006 0x36e00189fe81b3 0x114206ec0030785) (w 0xc08540df8006 0x3b6001888081cf 0xdd2078c00306c5 0xc0f040f38006)) (q (w 0x3de001817081eb 0x5a010c0030041 0xc44940178006 0x3ee001859481f3) (w 0xe5a07ec0030729 0xc35640ff8006 0x40e001835a8203 0x24ca084c0030751))) (q (q (w 0xc2fd410b8006 0x446001840a821b 0x642089c0030631 0xc1d5411d8006) (w 0x4a600183a4824b 0x92a096c0030dbd 0xc05a41318006 0x31e00180c6816b)) (q (w 0x912099c0030725 0xc20c41378006 0x41e00181068277 0x107209ec0030d5d) (w 0xc18f41418006 0x53600188408297 0x5ba0a7c00302ad 0xc4f541578006))))) (q (q (q (q (w 0x57e00186a482b3 0x7ba0b1c00308c9 0xc08b41658006 0xe0018372822f) (w 0x2c441f383f70e3d 0x1b2a0b4ca2312ba 0xd43a5837f09da 0x424023403584ca)) (q (w 0x5c603f82b882df 0x12a0bac76d1251 0x2450e86d70e7a 0x31430b809d0066) (w 0x2600281030a52 0x12020bcc50d09f1 0x1a9c15c417d85fa 0x1cf439c86bb05ae))) (q (q (w 0x1cf4025807f02fa 0x16043a08b2902f2 0x1fe002862f0cde 0x1fc463802911a9) (w 0x38f430b8033005a 0x40c062809d024a 0xa6002852903da 0x240a3873d01e5)) (q (w 0x240a004c103018a 0x1a7c327825d19fe 0x12a44e087010b5e 0x299a03fc0c51c7a) (w 0x1fc370804b07c2 0x14c466683390206 0x12a42948701013a 0x1d0459480c51c7a)))) (q (q (q (w 0x1d0459482de80ff 0x231c00388d4828f 0x111401a4007828e 0x58c48d88c90592) (w 0x1e0038035800a 0x1c484896911a5 0x2b8404a890a800f 0x257c46440958c96)) (q (w 0x6bc1f0809502c6 0x13f40888753032a 0xb40b985af0a0e 0x2e3c298854d0672) (w 0x1c04666801f0952 0x1e744e6892b000e 0x27408185290b56 0xb60628581024a))) (q (q (w 0x49431780290069 0x249c03f88ca8053 0xa6014891103da 0x231a01acb1914cd) (w 0x1401a88d1066a 0x18bc60181151222 0x24ac04080070ada 0x49401681ed0052)) (q (w 0xa62948103018a 0xb644883d70981 0xa403fc899114a 0x2060d681808053) (w 0x14a430b80e7020e 0x25600280c50206 0x235445486e911d9 0x3142c0803511a2))))))) (q (q (q (q (q (q (w 0x20201ac1ed000a 0x333400f80f301ce 0x14a44e68095000e 0x2442003c0c50206) (w 0x1e4958007006a 0x1c004870102c9 0x248c490802900fe 0x269c26088ca800f)) (q (w 0x47c2e084ce8013 0x7e004890b11aa 0x7c48089751191 0x302003c923000e) (w 0x28403481dd031e 0x125a00fc20f02a6 0x83c00f800f0186 0x16bc1e0887b0652))) (q (q (w 0x2ac1eb877d0bf2 0x10cc4fc8125111e 0x14495870d1662 0x946da8a06803f) (w 0x45c0a1849b1a96 0x27e400f83bd013a 0x6ec4958b310e1a 0x2a00fc0050866)) (q (w 0x3140928e3d0062 0x2e00f889b0e4a 0x2740a18c1f0c2d 0x7e00285290206) (w 0x2e481800b1136 0x252c24e86550d95 0x2e1c0928c030a9e 0x10cc08b8143003e)))) (q (q (q (w 0x2c4858945114a 0x2462005c921000a 0x494601849d197a 0x50c00f8b870a9e) (w 0x246c4898899022e 0x14005891702c6 0x2ec036892a8017 0x144924029800a)) (q (w 0x6845e486028063 0x18d401886e90c32 0x4b201ac2090792 0x38b44b883170672) (w 0x16bc34680350ca2 0x169c06685f904ba 0xafc0598715078a 0x2d3c23f8b8b13c2))) (q (q (w 0x10cc29482090176 0x22406f80050922 0xd639281970156 0x2d043f283091929) (w 0x210c3ee87810246 0x11fc5c582bf07ca 0x22cc034c433169e 0x82405d8029006a)) (q (w 0x24a44d38903000a 0x1fe2014c0070016 0x1f943d487890032 0x2ec2938831105e) (w 0x9ba00cc0050412 0x2ad400c8d6d0c12 0x1c541e280cd0b4e 0x278409182bf0166))))) (q (q (q (q (w 0xee423f8b5f1716 0x1ba40368d0700d2 0x24d44988433134e 0x2ec1048029120a) (w 0x14003800b0376 0xb2003c9231222 0x3a005c741006e 0x2a00cc0d7017e)) (q (w 0x36c06c40098012 0x226a005c133029e 0x2a014c741006e 0x55438280290176) (w 0x102004c009000a 0x362005c0750262 0x2c55f800f00b6 0x2ec016c133029e))) (q (q (w 0x1c140048037114a 0x143a0800700f6 0x1ec01640099242 0x24491402d8e0a) (w 0xb405d88988013 0x2448a8913006e 0x1e0028741000e 0x260848211179d)) (q (w 0x6201ac131009d 0x1ec382814f02ae 0x25d446540198252 0x22027c0191206) (w 0xd2004c137064e 0x1a01ac00f00ea 0x24026405b871a 0x2602788b30252)))) (q (q (q (w 0x1a4435d8663124d 0x1eec19387490d1a 0x2d5428684cd1876 0x16f420083ed0ce2) (w 0x17f45708cf30b66 0x240c2c681fd0e1a 0x16c4d380190012 0x5ba004c00700ee)) (q (w 0x35c01a401980aa 0x260048922806b 0x2400380bb00ed 0x24a44908923000a) (w 0x19b40898b20800f 0x36a004c921000e 0x24c1c5804f84f2 0x16e03d800b15ae))) (q (q (w 0x1429480550c2d 0x6040d680d480d3 0x9444d80cb0202 0x3e403480bb005e) (w 0x1c294800900aa 0xfc4814025800a 0x226c01d80371256 0x244449388b30176)) (q (w 0x43a0876f004a 0x248c0028009000e 0x24ac2bc80019242 0x52c0b880bc800f) (w 0x2004c66304ee 0x11a41c2402580a2 0x3672017c13304e6 0xd201bc13304f2)))))) (q (q (q (q (q (w 0x4cc13982790152 0x1c3928774806b 0xfe501803b8e82 0xfa028cbc50001) (w 0x3c44814025804a 0x3314459403f8cda 0x9401f803a80d3 0xee5878000804b)) (q (w 0x12e201fc7a10a79 0x2f6c55a8c450b06 0x1b9c3868cb30526 0x2d4481406d8b72) (w 0x1d60008bc500da 0x964596803315b5 0x2d407e80ed013e 0x23c5e2890b00f6))) (q (q (w 0x401d8075114a 0x1c0128911000a 0x24a403680008067 0x244400088db0412) (w 0xce00380250066 0xca01dc09f04b1 0x1994010406d9406 0x1ec07683a30aaa)) (q (w 0x40c3768bc51206 0x14fc26189250202 0xce401f4021800a 0x1ec05a80ed0746) (w 0x1408180b11206 0x16e401080511136 0x8603680330002 0x221a01fc5b900d1)))) (q (q (q (w 0xe1c17782f51c12 0xac0138895084e 0xf8412c847f02b6 0x2f4023809f019e) (w 0x3fc01f80550192 0x824077807b0df2 0x1d04010815d11b6 0xcc01280010a7e)) (q (w 0x86488800500da 0x324a012c5b91501 0x13402a80190262 0x17c01288bd0033) (w 0x1c000807711b6 0x9e00280210252 0x11cc452800d02c5 0x4a400c4033823a))) (q (q (w 0x340104019800a 0x9445e403f9206 0xcc46d8019007e 0x1c0008021004e) (w 0x9617582348033 0x355c26285211739 0x2acc2c1802509ca 0x42402a80dd1966)) (q (w 0x2244175888f0422 0x27a44ae805d0f9a 0x22940af85590dce 0x8408e84730b72) (w 0x64003870d0002 0x17c4944019800a 0x6600380010032 0x2a0445980171205))))) (q (q (q (q (w 0x6401988db0b72 0x1dbc0008021000e 0x2944a340018042 0x248a003c005128a) (w 0x148c59340018002 0x2bc11d82910d9e 0x13bc25240178f0a 0x2a1408d852518fe)) (q (w 0x40c07d83228033 0x151c0bd40218a52 0x2aac562802e804b 0x9e03d800b017a) (w 0xbe32986e901c9 0x171c2e6845d0ae9 0x257400085f118a6 0x233406888a88067))) (q (q (w 0x22740928046807f 0x7a026c0d100aa 0x13445a888f024a 0x159c1f086cf065a) (w 0x161c1ee803f0ac2 0x2574347802f0066 0x182432985651622 0x10cc37480010be2)) (q (w 0x49420a403f8e1a 0x146068889d009b 0x17645d80211169 0x14401f889b166e) (w 0x17444740518002 0x7c01088d280bb 0x226c00081251242 0x1d9c495803f00a2)))) (q (q (q (w 0x4d200fc0010062 0x15940178a130066 0x257458884f504ca 0x1ba432c8bd10866) (w 0x12a010c0310e1a 0x284c1188055065a 0xfe412f829700ba 0x288c0b4847b07c2)) (q (w 0x19645e8802100f2 0x1d9c495870d003e 0x7e01880010866 0x34448285290079) (w 0x15546514021920a 0xa444e80fd018e 0x7c075802100f6 0xbc3dd401f8002))) (q (q (w 0x2eec27a85c702d2 0x10e45178b1112ba 0xc43868bd1055e 0xdec01787b88043) (w 0x2f4401081c1066a 0xc43be84330e1a 0x400f81748053 0x7c08e8910803f)) (q (w 0x3ac000401f9136 0x17c42c3807c8067 0xa600084330052 0x288c19a8161162d) (w 0x25742d780d10052 0x1c9421980310002 0x7c401040298066 0x840c580008043)))))))) (q (q (q (q (q (q (w 0x7e0198029003e 0x7c010c54b0001 0xdc007401f9242 0xa6213858101a6) (w 0x120402b82fd1471 0xe2c08a80b502d6 0x1c0c13d8387084e 0x24a2019c07b0266)) (q (w 0x7e000876d003e 0x201bc1251135 0x1fd201ec037082a 0xfe423f81e703fe) (w 0x26c45488d70206 0xfe00f8433025e 0x14fc4638b130289 0x24ac2c088188097))) (q (q (w 0x12c04d80c70276 0x9201fc01f007e 0x4012c2190206 0x226c01b803d007e) (w 0x5344f880f4807b 0x2b440b1807b02b2 0x40c012870d1192 0x408e878f1256)) (q (w 0x1dcc44c40518a7e 0xc4374803d00a2 0xde01b801f0002 0x23543b38b131255) (w 0x246c0928001004a 0x7c01b88a5023a 0xcd431b8b68806f 0xf627384330e8a)))) (q (q (q (w 0x2a24018855d0096 0x298c480404b803e 0x3144025801c80a3 0x7600f855d00a2) (w 0x18dc05186630a81 0x10cc652837f16d2 0x157429f8145024e 0x1574093803c8097)) (q (w 0x240c01ec031003e 0x4cc00f804b00a3 0x15e01b81291222 0x206c0b682310331) (w 0xf8426b83090122 0x17632980b50dd2 0x1f9c07480530619 0x10b430d87d90fc2))) (q (q (w 0x1ba400f847f0906 0x190c304805d0062 0x157432980b50c76 0x31da029c031003e) (w 0x232c0518053004e 0x157429f804b0066 0x1b3a025c01f18a2 0x1f742918455015e)) (q (w 0x298424f87bb1952 0x234c029c609005e 0x7405a8033055e 0x2f4401e8c5108e6) (w 0x1ba400f855d0e1a 0xf4029401d8062 0x1574157870d17a2 0x14e01886e9003e))))) (q (q (q (q (w 0x2c5c57080291445 0xcc013800b00a6 0x1c94028807b016a 0x12c00e801f0aba) (w 0x24a401b80570042 0x9e360801e803b 0x19643be85c900dd 0x40c481801f0062)) (q (w 0x226a014c473077a 0x74013802901fa 0x224420a803e8053 0x3dc59940378002) (w 0x8640c08a4902f6 0xdc44d80050206 0x9c58980010052 0x115400b4029803e))) (q (q (w 0x1824017849f1952 0x1c3401886e90cb2 0x1f843ee801f0aba 0x5b450d8022802f) (w 0x646138a5900c2 0x13dc3ee8827002e 0x15740188659150a 0x2d463782af003e)) (q (w 0xf4018870d17a2 0x9c014803d1206 0x10200bc021003a 0x24a200cc0050076) (w 0x6000876d002e 0x229a00bc5591a7d 0x167200ec89d002a 0x1d544a8401f8002)))) (q (q (q (w 0x24ac2bc801f0002 0x76000801c8043 0x205a011c01f1251 0x160c04187bb08ba) (w 0x311404c8d40804f 0x18ec3f987a5004e 0x194c37686090c2a 0x21c4c440278416)) (q (w 0x221c03984ab02ee 0x232c106813d004e 0x10544918c4d002e 0x8444d892d024a) (w 0x4011803100aa 0x234013801a8053 0x1564101888f024a 0x232a00dc6ed002e))) (q (q (w 0x22cc0928955004a 0x248c392889b1632 0x8c01080290036 0x80a00dc9030062) (w 0x20c25040258ab2 0x9c03287950f22 0x1fcc31d816b0026 0x49c37686090412)) (q (w 0x9e2ae865304d6 0x462014c75d1245 0x6c4818001004e 0x6e01180310042) (w 0x83408280630b7d 0x6e00d8928804f 0x36c00780ad1559 0x27c416880d8801f)))))) (q (q (q (q (q (w 0x1ec005889b0206 0x11cc017c0010266 0x275c1c340378036 0x24e40a080350dfe) (w 0x4099807b08c2 0xe2c02780d8806b 0x254c37f813300f6 0x10ac1e6403b8002)) (q (w 0x187423f848309a6 0x11c11883e10fbe 0x59c46580e10082 0x157401d811515ae) (w 0x1ba431d80350136 0x2d400386090ca6 0x2c239802d006e 0x1e00d807b0266))) (q (q (w 0x4cc03d846b0661 0x9e400740358dfe 0x6246298427070e 0x16c2ad8035017a) (w 0x18bc30689390dfe 0x4cc0058473005a 0xb6002800100f6 0x3a01dc0011259)) (q (w 0xc04053400f8dfe 0x9e41c58387022a 0x1bfc01a80bd001e 0x1c94016855d0076) (w 0x1834239800b000e 0x2d4099807b0c5e 0x1e00280370036 0x275c09b82f10121)))) (q (q (q (w 0x9e41c58387008a 0x1ec00580bd001e 0x3e01a86ff0266 0x183400d800712a2) (w 0x1400084730c5e 0x1ae435b837c800f 0x4c40058011065a 0x4fc09c811500e2)) (q (w 0x49446980271312 0x1c40358b328017 0x1408181250012 0x7c00b80070016) (w 0x13445940099166 0x240c44d80091246 0x2cc401280288013 0x7c04d892b0012))) (q (q (w 0x10a004c0050076 0x149463f8c8909de 0x4c2068039016e 0x15741048b7102d6) (w 0x764541400b824e 0xe4657837d0d9a 0x5ac41e801301c6 0x43a008c1fb18aa)) (q (w 0x2c49180138002 0x44004801f000e 0x7c2ae8007024e 0x2649489030012) (w 0x4306800f129d 0x296c04b400b800a 0x4cc03d8131054e 0xca007c27b0e06))))) (q (q (q (q (w 0x3c55f89390aba 0x359c00080030cc6 0x2c099807b04f6 0x242398007005e) (w 0xc4a5400b8002 0x1c004800b12a2 0x1d6401d40038002 0xec3af89110006)) (q (w 0x1e50180208007 0x2649080151251 0xc2ac812b1221 0x5c03388ca8017) (w 0x19640058911110e 0xc400489290006 0x7445240099136 0x3e02489108017))) (q (q (w 0x8c49189290ab2 0x248c01d80070012 0xec3ac890300ee 0x3640a48920800f) (w 0x1bfc08e810301fa 0x87c05c40098016 0x3c05e82f5110e 0x2d424182fd0616)) (q (w 0xac09d83e1023a 0x1ec08180fd0032 0x2444001855901da 0x24491809b1256) (w 0x47406c801901ee 0x40c04f89d7070e 0x3f403d803b0dfe 0x226c4948003000e)))) (q (q (q (w 0xec3ae803b0eb2 0x49c104808a800f 0x2600280030176 0x29741858d770109) (w 0x942005c0031c16 0x16459940098012 0x11b44e6834d021a 0x4600280550f3a)) (q (w 0x42c22c81511665 0x2c443820f0022 0x2d41018055150a 0x342368911001e) (w 0x48446580091206 0x167443a86e91256 0x1c00a89a709fe 0x1449189250076))) (q (w 0x24a2000c0010006 0x4c01d80010eb2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h100 h108 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,Z792,Z1520,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z270 u5 5),Z3900,(R Z270 u5 5),(R Z270 u5 5)⟩,Z980,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2793 120)⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,Z1188,(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨(R Z617 u108 108),Z1375,Z2329,Z3323⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3644,(R Z61 u130 130),(R Z61 u130 130)⟩,Z815,Z1546,Z2583⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,Z1036,Z1785,(R u120 Z2839 120)⟩,⟨⟨Z519,(R (R Z4104 u36 36) u100 100),Z519,Z519⟩,Z1222,Z2064,(R u121 Z3150 121)⟩,⟨Z689,Z1429,(R u106 Z2367 106),Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z906 u17 17),Z1570,Z2636⟩,⟨⟨Z404,Z3960,Z404,Z404⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u57 Z2918 57)⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,(R u121 Z1274 121),Z2185,Z3211⟩,⟨Z731,Z1447,Z2392,Z3445⟩⟩,⟨⟨⟨Z155,Z3813,Z155,Z155⟩,Z943,Z1589,(R u120 Z2678 120)⟩,⟨⟨Z459,(R (R Z4022 u36 36) u100 100),Z459,Z459⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨Z567,Z1319,(R u37 Z2278 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z774,Z1500,Z2421,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1529,(R u57 Z2490 57)⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,(R Z988 u81 81),(R u128 Z1642 128),Z2798⟩,⟨⟨(R u106 Z500 106),Z4058,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1196,(R u101 Z2000 101),(R (R Z3102 u108 108) u122 122)⟩,⟨(R Z644 u5 5),Z1390,Z2343,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,Z821,Z1554,(R Z2591 u122 122)⟩,⟨⟨Z335,Z3940,Z335,Z335⟩,Z1040,Z1808,Z2849⟩,⟨⟨Z524,(R (R Z4111 u36 36) u100 100),Z524,Z524⟩,(R u120 Z1227 120),(R u121 (R u106 Z2093 106) 121),Z3168⟩,⟨Z705,Z1433,(R u106 Z2373 106),Z3390⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1574,Z2643⟩,⟨⟨(R u1 Z411 1),Z3966,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,Z1288,(R (R Z2194 u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z747 u143 143),(R u21 Z1456 21),Z2399,Z3491⟩⟩,⟨⟨⟨Z173,Z3818,Z173,Z173⟩,Z954,Z1596,(R u120 Z2686 120)⟩,⟨⟨Z470,Z4032,Z470,Z470⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u57 Z2948 57)⟩,⟨(R (R Z589 u28 28) u140 140),(R Z1337 u122 122),(R u37 Z2291 37),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z778,Z1506,Z2427,Z3547⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,Z806,Z1537,Z2542⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,Z995,Z1712,Z2824⟩,⟨⟨(R u106 Z504 106),(R (R Z4067 u36 36) u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1213,Z2026,(R u57 Z3112 57)⟩,⟨(R Z668 u69 69),Z1421,(R Z2351 u42 42),Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1559,Z2600⟩,⟨⟨(R Z349 u69 69),Z3946,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1812 u97 97) u100 100),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R (R Z3181 u64 64) u190 190)⟩,⟨Z719,Z1437,Z2383,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1578,Z2647⟩,⟨⟨(R u1 Z421 1),Z3973,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,Z1305,(R Z2219 u108 108),Z3263⟩,⟨Z754,(R u85 Z1475 85),Z2408,Z3501⟩⟩,⟨⟨⟨Z181,Z3824,Z181,Z181⟩,(R Z962 u17 17),Z1603,Z2753⟩,⟨⟨(R Z481 u42 42),(R (R Z4038 u36 36) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u57 Z2955 57)⟩,⟨Z596,Z1341,(R u101 Z2310 101),(R u128 Z3309 128)⟩,⟨Z783,Z1512,Z2435,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,Z810,Z1542,(R Z2562 u178 178)⟩,⟨⟨(R Z321 u5 5),Z3925,(R Z321 u5 5),(R Z321 u5 5)⟩,(R (R Z1013 u28 28) u148 148),(R u106 Z1758 106),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨Z674,Z1425,(R u106 Z2361 106),Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,Z898,Z1563,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1875 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,(R Z1256 u17 17),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z3198 128)⟩,⟨Z723,Z1442,Z2388,Z3427⟩⟩,⟨⟨⟨Z146,Z3755,Z146,Z146⟩,(R Z932 u81 81),Z1584,Z2662⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨Z559,(R (R Z1312 u28 28) u154 154),Z2229,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z765,(R u85 Z1488 85),Z2414,Z3517⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3868,(R Z191 u100 100),(R Z191 u100 100)⟩,Z970,Z1614,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u106 Z489 106),Z4043,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1170 85),(R Z1983 u167 167),(R u121 Z3029 121)⟩,⟨(R Z613 u108 108),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3318⟩,⟨Z787,Z1516,Z2450,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R u1 Z5 1),(R u1 Z5 1)⟩,Z793,Z1521,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z271 u5 5),Z3902,(R Z271 u5 5),(R Z271 u5 5)⟩,Z982,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2794 120)⟩,⟨⟨Z497,(R (R Z4053 u36 36) u100 100),Z497,Z497⟩,Z1190,(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨Z621,Z1384,Z2332,Z3324⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,Z816,Z1550,Z2586⟩,⟨⟨Z332,Z3933,Z332,Z332⟩,Z1037,(R (R Z1787 u33 33) u36 36),(R u120 Z2840 120)⟩,⟨⟨Z520,(R (R Z4105 u36 36) u100 100),Z520,Z520⟩,(R u120 Z1223 120),(R u57 Z2076 57),(R Z3155 u117 117)⟩,⟨(R Z693 u142 142),Z1430,(R u106 Z2368 106),Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z908 u17 17),Z1571,Z2639⟩,⟨⟨Z405,Z3963,Z405,Z405⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z545,Z4140,Z545,Z545⟩,(R u121 Z1277 121),Z2188,Z3226⟩,⟨Z743,(R u21 Z1449 21),Z2394,Z3446⟩⟩,⟨⟨⟨Z158,Z3814,Z158,Z158⟩,Z944,Z1591,(R u120 Z2680 120)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R u21 Z1140 21),Z1957,(R u121 Z2944 121)⟩,⟨Z570,Z1325,(R u37 Z2281 37),(R u128 Z3302 128)⟩,⟨Z775,Z1501,Z2424,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1532,(R u121 Z2516 121)⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,Z989,(R u128 Z1645 128),(R Z2804 u117 117)⟩,⟨⟨(R u106 Z501 106),Z4062,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1199,Z2009,Z3105⟩,⟨Z645,Z1391,Z2344,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,Z822,Z1556,(R Z2592 u122 122)⟩,⟨⟨Z343,Z3943,Z343,Z343⟩,Z1041,Z1809,Z2850⟩,⟨⟨Z528,(R (R Z4112 u36 36) u100 100),Z528,Z528⟩,(R u120 Z1228 120),(R u121 (R u106 Z2096 106) 121),Z3178⟩,⟨Z706,Z1434,(R u106 Z2374 106),Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,Z1575,Z2644⟩,⟨⟨(R u1 Z415 1),(R (R Z3969 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,Z1293,(R (R Z2195 u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z748 u143 143),(R u21 Z1458 21),Z2401,Z3495⟩⟩,⟨⟨⟨Z175,Z3820,Z175,Z175⟩,Z956,Z1597,Z2688⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u57 Z2950 57)⟩,⟨(R (R Z590 u28 28) u140 140),(R Z1338 u122 122),(R Z2299 u173 173),(R u128 Z3306 128)⟩,⟨Z780,Z1507,Z2428,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,Z807,Z1538,Z2547⟩,⟨⟨(R Z296 u69 69),Z3922,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1001,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2826⟩,⟨⟨(R u106 Z505 106),Z4069,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1214,(R (R Z2034 u36 36) u56 56),(R u57 Z3117 57)⟩,⟨(R Z669 u69 69),Z1422,(R Z2354 u42 42),Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1560,Z2606⟩,⟨⟨(R Z352 u69 69),(R (R Z3949 u36 36) u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R (R Z1813 u97 97) u100 100),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z533,Z4126,Z533,Z533⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R (R Z3182 u64 64) u190 190)⟩,⟨Z720,Z1438,Z2385,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,Z1579,Z2649⟩,⟨⟨(R Z429 u137 137),Z3974,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R (R Z1309 u28 28) u154 154),(R Z2220 u108 108),(R u128 Z3291 128)⟩,⟨Z760,(R u85 Z1481 85),Z2409,Z3503⟩⟩,⟨⟨⟨Z184,Z3825,Z184,Z184⟩,Z967,Z1606,Z2770⟩,⟨⟨(R Z484 u42 42),Z4040,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u121 Z3026 121)⟩,⟨Z597,Z1353,(R u101 Z2311 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z784,Z1513,Z2437,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,Z811,Z1543,(R Z2563 u178 178)⟩,⟨⟨(R Z322 u5 5),(R (R Z3928 u36 36) u100 100),(R Z322 u5 5),(R Z322 u5 5)⟩,(R (R Z1014 u28 28) u148 148),(R (R Z1761 u97 97) u100 100),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z516,Z4076,Z516,Z516⟩,(R u120 Z1218 120),Z2052,(R u121 Z3138 121)⟩,⟨Z684,Z1426,(R u106 Z2362 106),Z3376⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R u1 Z92 1),(R u1 Z92 1)⟩,Z899,Z1565,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,Z1076,(R u37 Z1879 37),(R u120 Z2908 120)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,(R u121 Z1265 121),(R (R u106 Z2168 106) u122 122),(R u128 Z3199 128)⟩,⟨Z724,Z1444,Z2389,Z3428⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,(R Z934 u81 81),Z1585,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨Z560,(R (R Z1314 u28 28) u154 154),Z2230,(R u128 Z3297 128)⟩,⟨Z771,(R u85 Z1490 85),Z2415,Z3519⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3895,(R Z192 u100 100),(R Z192 u100 100)⟩,Z971,Z1620,(R u120 Z2790 120)⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,Z1180,(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨(R Z614 u108 108),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3319⟩,⟨Z789,Z1517,(R (R Z2456 u64 64) u176 176),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3606,(R u1 Z9 1),(R u1 Z9 1)⟩,Z794,Z1525,(R Z2483 u108 108)⟩,⟨⟨(R Z272 u5 5),Z3903,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z983 u81 81),(R u128 Z1636 128),(R u120 Z2795 120)⟩,⟨⟨(R u106 Z498 106),Z4055,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1193,(R u101 Z1997 101),(R u121 Z3041 121)⟩,⟨(R Z640 u5 5),Z1388,Z2333,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,Z1551,(R Z2588 u122 122)⟩,⟨⟨Z333,Z3937,Z333,Z333⟩,Z1038,(R (R Z1788 u33 33) u36 36),(R u120 Z2841 120)⟩,⟨⟨Z521,(R (R Z4106 u36 36) u100 100),Z521,Z521⟩,(R u120 Z1224 120),(R u57 Z2080 57),Z3158⟩,⟨(R Z697 u142 142),Z1431,Z2370,Z3386⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,Z1572,Z2641⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,(R u121 Z1280 121),(R (R Z2191 u59 59) u171 171),Z3231⟩,⟨(R Z745 u143 143),(R u21 Z1452 21),Z2395,Z3488⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,Z945,Z1592,Z2682⟩,⟨⟨Z462,Z4025,Z462,Z462⟩,(R u21 Z1141 21),Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨Z576,Z1328,(R u37 Z2284 37),(R u128 Z3303 128)⟩,⟨Z776,Z1503,Z2425,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,Z1533,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z289,Z3917,Z289,Z289⟩,Z990,(R u128 Z1648 128),Z2806⟩,⟨⟨Z502,Z4063,Z502,Z502⟩,(R Z1205 u56 56),Z2011,(R u57 Z3106 57)⟩,⟨Z647,Z1392,Z2345,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,Z827,Z1557,(R Z2593 u122 122)⟩,⟨⟨Z344,Z3944,Z344,Z344⟩,(R u21 Z1046 21),Z1810,Z2852⟩,⟨⟨Z529,(R (R Z4113 u36 36) u100 100),Z529,Z529⟩,Z1235,(R u121 (R u106 Z2100 106) 121),(R (R Z3179 u64 64) u190 190)⟩,⟨Z713,Z1435,Z2379,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,Z1576,Z2645⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1107 85),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1294,(R Z2217 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z749 u143 143),(R u21 Z1461 21),Z2402,Z3498⟩⟩,⟨⟨⟨Z178,Z3821,Z178,Z178⟩,(R Z957 u17 17),Z1598,(R u120 Z2691 120)⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R Z1154 u151 151),(R u37 Z1962 37),(R u57 Z2951 57)⟩,⟨(R (R Z591 u28 28) u140 140),(R Z1339 u122 122),(R u101 Z2304 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z781,Z1510,Z2429,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,Z808,Z1539,Z2548⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1010 u28 28) u148 148),(R u106 Z1755 106),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨(R Z670 u69 69),Z1423,(R u106 Z2356 106),Z3359⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,Z896,Z1561,Z2607⟩,⟨⟨(R Z374 u136 136),Z3951,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1062 85),(R (R Z1814 u97 97) u100 100),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z534,Z4130,Z534,Z534⟩,(R u57 Z1248 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3184 u64 64) u190 190)⟩,⟨Z721,Z1439,Z2386,Z3424⟩⟩,⟨⟨⟨Z139,Z3750,Z139,Z139⟩,Z929,Z1580,Z2651⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨Z557,(R (R Z1310 u28 28) u154 154),(R Z2221 u108 108),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z761,(R u85 Z1482 85),Z2412,Z3505⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3854,(R Z189 u100 100),(R Z189 u100 100)⟩,Z968,Z1608,Z2771⟩,⟨⟨Z486,Z4041,Z486,Z486⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u121 Z3027 121)⟩,⟨Z599,Z1355,(R u101 Z2313 101),(R u128 Z3313 128)⟩,⟨Z785,Z1514,Z2439,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,Z812,Z1544,(R Z2565 u178 178)⟩,⟨⟨(R Z323 u5 5),Z3930,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1015 u28 28) u148 148),Z1765,(R u120 Z2837 120)⟩,⟨⟨Z517,Z4077,Z517,Z517⟩,Z1219,(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨Z687,Z1427,Z2365,Z3380⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R u1 Z99 1),(R u1 Z99 1)⟩,Z901,Z1566,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z402,Z3958,Z402,Z402⟩,(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2915 57)⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,(R u121 Z1268 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u128 Z3200 128)⟩,⟨Z728,Z1445,Z2390,Z3430⟩⟩,⟨⟨⟨Z149,Z3810,Z149,Z149⟩,Z936,Z1586,Z2675⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨Z565,Z1315,Z2233,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z772,(R u85 Z1493 85),Z2417,Z3521⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3896,(R Z193 u100 100),(R Z193 u100 100)⟩,Z972,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2791 120)⟩,⟨⟨(R u106 Z492 106),Z4048,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1182,(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨(R Z615 u108 108),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3321⟩,⟨Z790,Z1518,(R (R Z2458 u64 64) u176 176),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3608,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z795,Z1527,Z2488⟩,⟨⟨Z284,(R (R Z3906 u36 36) u100 100),Z284,Z284⟩,(R Z985 u81 81),(R u128 Z1641 128),Z2797⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1194,(R u101 Z1999 101),Z3052⟩,⟨(R Z643 u5 5),Z1389,Z2339,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,Z820,Z1553,(R Z2589 u122 122)⟩,⟨⟨Z334,Z3939,Z334,Z334⟩,Z1039,(R (R Z1789 u33 33) u36 36),(R u120 Z2842 120)⟩,⟨⟨Z522,(R (R Z4107 u36 36) u100 100),Z522,Z522⟩,(R u120 Z1226 120),(R (R Z2086 u33 33) u42 42),Z3166⟩,⟨Z702,Z1432,(R u106 Z2372 106),Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,Z1573,Z2642⟩,⟨⟨(R u1 Z408 1),Z3965,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1085 21),Z1905,(R u57 Z2925 57)⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,(R Z1282 u81 81),(R (R Z2193 u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z746 u143 143),(R u21 Z1455 21),Z2398,Z3489⟩⟩,⟨⟨⟨Z172,Z3817,Z172,Z172⟩,Z946,Z1595,(R u120 Z2684 120)⟩,⟨⟨Z465,Z4026,Z465,Z465⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u57 Z2947 57)⟩,⟨(R (R Z588 u28 28) u140 140),(R Z1336 u122 122),(R u37 Z2287 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z777,Z1504,Z2426,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3612,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z805,Z1536,Z2541⟩,⟨⟨Z290,Z3918,Z290,Z290⟩,Z992,Z1653,Z2823⟩,⟨⟨(R u106 Z503 106),Z4064,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1206 u56 56),Z2020,(R u57 Z3111 57)⟩,⟨Z648,Z1393,Z2349,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,Z829,Z1558,Z2594⟩,⟨⟨Z346,Z3945,Z346,Z346⟩,(R u21 Z1050 21),Z1811,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R (R Z3180 u64 64) u190 190)⟩,⟨Z718,Z1436,Z2382,Z3415⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,Z1577,Z2646⟩,⟨⟨(R u1 Z420 1),Z3972,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1296,(R Z2218 u108 108),(R u128 Z3245 128)⟩,⟨Z753,(R Z1470 u157 157),Z2404,Z3500⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,(R Z959 u17 17),Z1599,(R Z2697 u100 100)⟩,⟨⟨Z476,Z4035,Z476,Z476⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u57 Z2953 57)⟩,⟨Z594,(R Z1340 u122 122),(R u101 Z2307 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z782,Z1511,Z2432,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,Z809,Z1540,Z2560⟩,⟨⟨Z309,Z3924,Z309,Z309⟩,(R (R Z1011 u28 28) u148 148),(R u106 Z1756 106),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,Z1216,Z2046,(R u121 Z3132 121)⟩,⟨Z671,Z1424,Z2359,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,Z897,Z1562,Z2613⟩,⟨⟨(R Z375 u136 136),Z3952,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1066 85),(R u37 Z1873 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,(R u57 Z1251 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 Z3187 128)⟩,⟨Z722,Z1440,Z2387,Z3425⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R Z930 u81 81),Z1582,Z2656⟩,⟨⟨(R u65 Z440 65),Z3979,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨Z558,(R (R Z1311 u28 28) u154 154),Z2222,(R u128 Z3294 128)⟩,⟨Z764,(R u85 Z1487 85),Z2413,Z3506⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3866,(R Z190 u100 100),(R Z190 u100 100)⟩,Z969,Z1609,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z488,Z4042,Z488,Z488⟩,(R u85 Z1168 85),(R u37 Z1974 37),(R u121 Z3028 121)⟩,⟨Z612,Z1358,(R u101 Z2316 101),Z3317⟩,⟨Z786,Z1515,Z2448,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,Z1545,(R Z2567 u178 178)⟩,⟨⟨(R Z326 u5 5),Z3931,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1023,Z1782,(R u120 Z2838 120)⟩,⟨⟨Z518,Z4078,Z518,Z518⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R u121 Z3144 121)⟩,⟨Z688,Z1428,(R u106 Z2366 106),Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,Z1569,Z2630⟩,⟨⟨Z403,Z3959,Z403,Z403⟩,(R u21 Z1078 21),(R u101 Z1889 101),(R u57 Z2917 57)⟩,⟨⟨Z543,Z4138,Z543,Z543⟩,(R u121 Z1271 121),Z2170,(R Z3209 u122 122)⟩,⟨Z730,Z1446,Z2391,Z3443⟩⟩,⟨⟨⟨Z152,Z3811,Z152,Z152⟩,Z941,Z1587,Z2677⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R u21 Z1132 21),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨Z566,Z1316,Z2242,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z773,Z1496,Z2420,Z3522⟩⟩,⟨⟨⟨Z247,Z3897,Z247,Z247⟩,Z979,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2792 120)⟩,⟨⟨(R u106 Z495 106),Z4049,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1187,(R u101 Z1988 101),(R u121 Z3038 121)⟩,⟨(R Z616 u108 108),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2325,Z3322⟩,⟨Z791,Z1519,(R (R Z2459 u64 64) u176 176),Z3601⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
