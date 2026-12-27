import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522821) (lf 57349) (lf 57349)) (node (lf 53328528793617) (lf 123157382692916) (lf 53328528793617) (lf 53328528793617)) (lf 16845856923) (lf 53332690001999)) (node (node (lf 92919001325701) (lf 3260721) (lf 92919001325701) (lf 92919001325701)) (lf 10847144907794660253702) (lf 140200686117023) (lf 61029942616135)) (node (node (lf 29138736029701) (lf 3342675) (lf 29138736029701) (lf 29138736029701)) (lf 3154436111) (lf 6241787981) (lf 16040911023)) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002839869819446395028) (lf 14698569875) (lf 8389615675))) (node (node (node (lf 78582687194285503361908741) (lf 3195157) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 123710025162959)) (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 11806208975238779502624) (lf 9076870068535266164902)) (node (node (lf 47830433718291) (lf 3244383) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 1286173) (lf 105562780467216) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 9076798001593970114710) (lf 68726792364093))) (node (node (node (lf 1543626759) (lf 3277083) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 53332690051153)) (node (node (lf 44533509398537) (lf 3408193) (lf 44533509398537) (lf 44533509398537)) (lf 8560118005452542083208) (lf 56630687948871) (lf 15638257833)) (node (node (lf 100615582834835) (lf 3408231) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 13893165199) (lf 1859763)) (node (node (lf 8117414157133615939732) (lf 86871887822876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 14832853147) (lf 17114587327))) (node (node (node (lf 22541129293831) (lf 3375401) (lf 22541129293831) (lf 22541129293831)) (lf 125905424130181) (lf 69823216705567) (lf 15436906723)) (node (node (lf 5570224147) (lf 3162443) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 127557309087940) (lf 16980484325)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 1712333) (lf 17114783927)) (node (node (lf 87421577519247) (lf 123155906297886) (lf 87421577519247) (lf 87421577519247)) (lf 9150449853405299277976) (lf 139103322218715) (lf 16711950529)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 53332689936415)) (node (node (lf 10268844169) (lf 3195187) (lf 10268844169) (lf 10268844169)) (lf 127005338443943) (lf 105015642808479) (lf 61029808136231)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122137102) (lf 7315497029) (lf 1958125)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680279) (lf 48934106488855) (lf 13946306041455445753914))) (node (node (node (lf 13221568645) (lf 3211543) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 1867876) (lf 88521223381137) (lf 88521223381137)) (lf 95509714830349899919622172) (lf 140202699612375)) (node (node (lf 9961593105863934074886) (lf 3178813) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26940786647049) (lf 12953575585) (lf 57731273498665)) (node (node (lf 30238247673863) (lf 3440993) (lf 30238247673863) (lf 30238247673863)) (lf 35737416605713) (lf 7449747535) (lf 2056437)) (node (node (lf 51129505521685) (lf 136349106503696) (lf 51129505521685) (lf 51129505521685)) (lf 9076653869361651925142) (lf 66526963769369) (lf 1711436585126035516))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 1564735) (lf 12986944728738600517712)) (node (node (lf 7674566190327676371080) (lf 3547567) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483373) (lf 1468229559387742214) (lf 16712016101)) (node (node (lf 118208171548823) (lf 3178861) (lf 118208171548823) (lf 118208171548823)) (lf 12953460905) (lf 8781650092566125265038) (lf 16712114405)) (node (node (lf 1302559) (lf 1277980) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 14698569883) (lf 17114833089))) (node (node (node (lf 22541666164741) (lf 3522857) (lf 22541666164741) (lf 22541666164741)) (lf 810742502202318980) (lf 69823216607263) (lf 59930430971941)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 127557309087880) (lf 139104127590605)) (node (node (lf 18143619768329) (lf 3375481) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 14027432081) (lf 2039929)) (node (node (lf 7010483411371519295630) (lf 138549069316126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4094124059) (lf 123709890863261) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 53328528744465) (lf 125356540198966) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860061) (lf 69825364451359)) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059360903) (lf 9371810785588751483038) (lf 13208364209916567142438)) (node (node (lf 99516339658901) (lf 3178845) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 14832771277) (lf 1941681)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 1396146124410372118) (lf 12617996333166656897046) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3326231) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938193) (lf 2080894) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665309) (lf 122609976598687)) (node (node (lf 113810124972175) (lf 3309885) (lf 113810124972175) (lf 113810124972175)) (lf 10920940892388331929608) (lf 1613893) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 3228003) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 5302181903) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 86871619387416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115288719541) (lf 6241869907) (lf 69827243532351))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 10773132750418941878276) (lf 139654889193596) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 35738356211759) (lf 12986944727638820388896)) (node (node (lf 7674638256168252833928) (lf 3260741) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532077) (lf 14430036103) (lf 16712016041)) (node (node (lf 100615985488019) (lf 3342701) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 1513254010252525584) (lf 16443547829)) (node (node (lf 86440483642843358226989070) (lf 126454307012636) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288604825) (lf 53332555816989) (lf 2072825))) (node (node (node (lf 92918464454791) (lf 3260715) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 96114251527134608588390430) (lf 13134568226422339960868)) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (lf 15906349229) (lf 745551) (lf 69826438291535)) (node (node (lf 10330573011789929414664) (lf 3473785) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1387137825643986964) (lf 15101206673) (lf 206716307046488)) (node (node (lf 8191210140627843072142) (lf 117659019165736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8254906427) (lf 1008927827197264028) (lf 3260675)))) (node (node (node (node (lf 1409392645) (lf 3326223) (lf 1409392645) (lf 1409392645)) (node (lf 88521357631633) (lf 1572928) (lf 88521357631633) (lf 88521357631633)) (lf 35738221912093) (lf 105784551419033653416149022)) (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487942) (lf 35738356162593) (lf 9076870068535266394310)) (node (node (lf 810733704834072708) (lf 3293533) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040583343) (lf 13758931085) (lf 1007715)) (node (node (lf 120407194820755) (lf 86871082516496) (lf 120407194820755) (lf 120407194820755)) (lf 135802505339063) (lf 999917328870719638) (lf 2072701))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 8264866511433774596240) (lf 136353804124246) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 8265145767599913156766)) (node (node (lf 927837190414786694) (lf 3309887) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716168319113) (lf 15369543813) (lf 1908967)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702673) (lf 14027448519) (lf 2056419)) (node (node (lf 88521223348365) (lf 123155503644696) (lf 88521223348365) (lf 88521223348365)) (lf 106115288719529) (lf 6376087579) (lf 1720444884831944766))) (node (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (lf 95119098552453) (lf 69823350956079) (lf 1859683)) (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (lf 4094042157) (lf 1035945575865442438) (lf 68726792429645)) (node (node (lf 118208171532423) (lf 3285391) (lf 118208171532423) (lf 118208171532423)) (lf 3691405331) (lf 15101206735) (lf 16712130775)) (node (node (lf 86441664369572614550765582) (lf 100066161770526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7084382990303170461848) (lf 68725987057693) (lf 2072769))) (node (node (node (lf 11342520455) (lf 3457327) (lf 11342520455) (lf 11342520455)) (lf 56627600613383) (lf 106115691372719) (lf 9003056068993060733092)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 1794255) (lf 1648378493358686254)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 6107586579) (lf 1121531563521933496)) (node (node (lf 53328528793629) (lf 138549740404776) (lf 53328528793629) (lf 53328528793629)) (lf 16845873339) (lf 1826911) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 9224227824150620029082) (lf 69825498701911)) (node (node (lf 10268778629) (lf 3309873) (lf 10268778629) (lf 10268778629)) (lf 10847144912193109417990) (lf 105015911309471) (lf 61029942616103)) (node (node (lf 29139004465157) (lf 3359063) (lf 29139004465157) (lf 29139004465157)) (lf 7449468967) (lf 7315529805) (lf 140203773452495)) (node (node (lf 828750302635262088) (lf 3441021) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002857884217955877012) (lf 119861130453138) (lf 8523833435))) (node (node (node (lf 9463472261) (lf 3227925) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 140202833862871)) (node (node (lf 918828892453732493) (lf 3359035) (lf 918828892453732493) (lf 918828892453732493)) (lf 57727112241189) (lf 1441187619047604256) (lf 9076870067985174806694)) (node (node (lf 17044108140551) (lf 3318163) (lf 17044108140551) (lf 17044108140551)) (lf 35737416622097) (lf 1695823) (lf 679987)) (node (node (lf 33537319477275) (lf 1179664) (lf 33537319477275) (lf 33537319477275)) (lf 135802505322663) (lf 66526963769431) (lf 1711436586065690716))) (node (node (node (lf 2617434119) (lf 3293467) (lf 2617434119) (lf 2617434119)) (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 53332690051105)) (node (node (lf 82208726765350394861289480) (lf 3440961) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8560118009301034123400) (lf 56630687883271) (lf 16712016101)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 12953460909) (lf 16040845519) (lf 1728691)) (node (node (lf 8117414157133615939724) (lf 92369446043676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297241) (lf 14967070931) (lf 9408965512754617893054))) (node (node (node (lf 22541666164743) (lf 3408169) (lf 22541666164743) (lf 22541666164743)) (lf 99517413499013) (lf 34638307647519) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 114362498449544) (lf 15906676941)) (node (node (lf 18143619768341) (lf 3391859) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 14027432081) (lf 16577781975)) (node (node (lf 105014032031887) (lf 125354929586206) (lf 105014032031887) (lf 105014032031887)) (lf 1531963) (lf 123709890977949) (lf 1843393)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 1490998) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311931) (lf 69825498701855)) (node (node (lf 11342585993) (lf 3227955) (lf 11342585993) (lf 11342585993)) (lf 100616656707719) (lf 140200551833775) (lf 13208364209916567371846)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 7315628109) (lf 1958097)) (node (node (lf 10404369013426366930962) (lf 3383707) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307581975) (lf 47834326425623) (lf 17114833147))) (node (node (node (lf 10000375941) (lf 3227927) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893785) (lf 1884262) (lf 106113677893785) (lf 106113677893785)) (lf 95509714816837451367415836) (lf 122610245099679)) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 57727649128485) (lf 12953559225) (lf 66527500754985)) (node (node (lf 47830433718279) (lf 3490145) (lf 47830433718279) (lf 47830433718279)) (lf 35737416572945) (lf 5436465167) (lf 2007267)) (node (node (lf 51131384602653) (lf 138548129792016) (lf 51131384602653) (lf 51131384602653)) (lf 9076626847213796245654) (lf 1549291054346977304) (lf 16980598973))) (node (node (node (lf 10134560903) (lf 3522847) (lf 10134560903) (lf 10134560903)) (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 12986944728738600517664)) (node (node (lf 7674638247921714299016) (lf 3178821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483375) (lf 14430101703) (lf 136904835899561)) (node (node (lf 100615582834823) (lf 3195245) (lf 100615582834823) (lf 100615582834823)) (lf 11879653521) (lf 1712209) (lf 16712114357)) (node (node (lf 34636831121431) (lf 117658213859356) (lf 34636831121431) (lf 34636831121431)) (lf 101716973658265) (lf 9224371956933029675162) (lf 2089209))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 96111964126363120197550110) (lf 13134568226422340206660)) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (lf 11611185293) (lf 127557309071496) (lf 139104127590573)) (node (node (lf 18143619751945) (lf 3408249) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 1843409) (lf 206716307046488)) (node (node (lf 8191075032088930599054) (lf 139648580960286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8254890043) (lf 139103322218653) (lf 3195139)))) (node (node (node (node (lf 1409359877) (lf 3162383) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 69825364418639)) (node (node (lf 9887797121271134814221) (lf 3473717) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005875364007) (lf 1581121) (lf 128108608413863)) (node (node (lf 99516071190661) (lf 3195229) (lf 99516071190661) (lf 99516071190661)) (lf 11745419407) (lf 15906513101) (lf 1908945)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036613654) (lf 12617969311018801217558) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 123159664394326) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021045) (lf 140202699579551)) (node (node (lf 96217938911367) (lf 3162431) (lf 96217938911367) (lf 96217938911367)) (lf 10920940892388331913224) (lf 178125984538628) (lf 15638257893)) (node (node (lf 30238650327047) (lf 3342691) (lf 30238650327047) (lf 30238650327047)) (lf 11879702697) (lf 7449862223) (lf 2023651)) (node (node (lf 86322065875085) (lf 92369177608216) (lf 86322065875085) (lf 86322065875085)) (lf 101717107974313) (lf 8255152219) (lf 69826438225983))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (lf 10773348923201055662084) (lf 35738356211743) (lf 15101321437)) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (lf 12483674284) (lf 15503777927) (lf 1908905)) (node (node (lf 118208171532435) (lf 3162479) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 15101206735) (lf 1135043461982748852)) (node (node (lf 86441664234464075638292494) (lf 138548935098396) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136902151184553) (lf 68725718605853) (lf 16980582625))) (node (node (node (lf 9731907719) (lf 3309867) (lf 9731907719) (lf 9731907719)) (lf 56628003282983) (lf 96114251522628260181950494) (lf 9003074085041039229124)) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 181425459019852) (lf 69826438291503)) (node (node (lf 10330573015638421454856) (lf 3506553) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387141674136010772) (lf 1728595) (lf 206716307046488)) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94905178124558541550665754) (lf 1135030266232520860) (lf 3293443)))) (node (node (node (node (lf 2483200005) (lf 3522833) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 105785658223678075989245982)) (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (lf 1035927981531652230) (lf 11806208975238779502624) (lf 9076870068535266394278)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (lf 16040452239) (lf 15906611405) (lf 1007699)) (node (node (lf 120409073901723) (lf 92368640737296) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 1108007568553951382) (lf 68727732019293))) (node (node (node (lf 1543577607) (lf 3522841) (lf 1543577607) (lf 1543577607)) (node (lf 8265006124671624773776) (lf 138552827412566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 9371954918371161129118)) (node (node (lf 927837191354310790) (lf 3326271) (lf 927837191354310790) (lf 927837191354310790)) (lf 6789194545579406164104) (lf 125907840311429) (lf 15638257833)) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 14966989007) (lf 2056403)) (node (node (lf 121506572181645) (lf 125354526933016) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719513) (lf 104576584825608357357961242) (lf 1720444884026638398))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692598437) (lf 69823350956063) (lf 6913040483)) (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (lf 7315267629) (lf 14027382981) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (lf 11289668611578937106450) (lf 123709085573265) (lf 16712130743)) (node (node (lf 105014166282395) (lf 105563719991326) (lf 105014166282395) (lf 105014166282395)) (lf 9150449853405433594024) (lf 68725718491165) (lf 16980385985))) (node (node (node (lf 84122371432581) (lf 3178801) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 106115691372703) (lf 9003074083391570215076)) (node (node (lf 29139004465171) (lf 3162451) (lf 29139004465171) (lf 29139004465171)) (lf 3288719375) (lf 14631420108) (lf 1648386740299874350)) (node (node (lf 720660063086346376) (lf 3342715) (lf 720660063086346376) (lf 720660063086346376)) (lf 6936804533563976614036) (lf 1522266157846519826) (lf 2056315)) (node (node (lf 35736342749209) (lf 139649252048936) (lf 35736342749209) (lf 35736342749209)) (lf 12819325083) (lf 53332690034775) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 53332690001951)) (node (node (lf 11342520453) (lf 3326257) (lf 11342520453) (lf 11342520453)) (lf 100617059377319) (lf 140200551866551) (lf 57731273252903)) (node (node (lf 10182728842672787832836) (lf 3424599) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243471) (lf 5436448781) (lf 140203773452463)) (node (node (lf 32437673631771) (lf 3506557) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424645268) (lf 1761367) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910161) (lf 1753174) (lf 106113677910161) (lf 106113677910161)) (lf 68723570745373) (lf 123710025162911)) (node (node (lf 918828892453707908) (lf 3391803) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663433) (lf 1441187618913386528) (lf 1908841)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 33537051025429) (lf 123154966773776) (lf 33537051025429) (lf 33537051025429)) (lf 7010591510958326464662) (lf 53332287348761) (lf 1711436586065690684))) (node (node (node (lf 4764917767) (lf 3522845) (lf 4764917767) (lf 4764917767)) (node (lf 29139809902597) (lf 139653010145376) (lf 29139809902597) (lf 29139809902597)) (lf 139100905906333) (lf 53332555800609)) (node (node (lf 82209907356971112272592904) (lf 3506497) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8560118009301034107016) (lf 1468220762757849094) (lf 1908965)) (node (node (lf 87421443301511) (lf 3457383) (lf 87421443301511) (lf 87421443301511)) (lf 11879686289) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703145) (lf 16846151899) (lf 2089213))) (node (node (node (lf 13745036271621) (lf 3424553) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 69823216672815) (lf 59930162520133)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 1044949476048404616) (lf 15906676909)) (node (node (lf 13745439023113) (lf 3539315) (lf 13745439023113) (lf 13745439023113)) (lf 12282388627) (lf 15101206733) (lf 16577781943)) (node (node (lf 122606218076303) (lf 126454441230366) (lf 122606218076303) (lf 122606218076303)) (lf 4228358203) (lf 139103053766813) (lf 1144052860462039232)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 69825364451415)) (node (node (lf 11342651529) (lf 3375413) (lf 11342651529) (lf 11342651529)) (lf 127005875314855) (lf 140200551833759) (lf 13208364209916567371814)) (node (node (lf 99516339626131) (lf 3211609) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 6241755149) (lf 1958065)) (node (node (lf 10404369013426501148690) (lf 3408255) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1396149973036711974) (lf 52232641372183) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3277079) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938201) (lf 2031736) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 140202699612319)) (node (node (lf 87420906365063) (lf 3244349) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331929636) (lf 12953526433) (lf 66527500738601)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 11215841098488869093392) (lf 6375989319) (lf 2007251)) (node (node (lf 33537050976269) (lf 139647641436176) (lf 33537050976269) (lf 33537050976269)) (lf 9076653869361651826838) (lf 1794139) (lf 9335178535360133824700))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 55528357404677) (lf 138553901154406) (lf 55528357404677) (lf 55528357404677)) (lf 35738356244511) (lf 12986944728738600452128)) (node (node (lf 7674638256168252850316) (lf 3195205) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 163831125229612) (lf 15503843527) (lf 15638241449)) (node (node (lf 118207768879239) (lf 3244397) (lf 118207768879239) (lf 118207768879239)) (lf 12953460881) (lf 53331750412305) (lf 16980549861)) (node (node (lf 52229017165847) (lf 123155772080156) (lf 52229017165847) (lf 52229017165847)) (lf 136901614280873) (lf 1810525) (lf 2089185))) (node (node (node (lf 9740061023700435124228) (lf 3195179) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1026919682631049348) (lf 96114251527134608856891422) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3359055) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 647245) (lf 1135037413527748780)) (node (node (lf 10330320810210796666888) (lf 3424633) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136125476) (lf 15101206673) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341811) (lf 139103053652125) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3211535) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 138550679928886) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977629) (lf 69825364418591)) (node (node (lf 9887797121271134789636) (lf 3522869) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005875298439) (lf 35738356260913) (lf 127008828350631)) (node (node (lf 99516339626117) (lf 3244381) (lf 99516339626117) (lf 99516339626117)) (lf 16040452263) (lf 14832738501) (lf 1712305)) (node (node (lf 102814874558611) (lf 83572547584016) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 12617996333166656798742) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3408153) (lf 13221798021) (lf 13221798021)) (node (lf 123705863905425) (lf 125358687682646) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021021) (lf 140202699514015)) (node (node (lf 113811198828687) (lf 3211583) (lf 113811198828687) (lf 113811198828687)) (lf 101716168335525) (lf 15369609413) (lf 128108608659625)) (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783057) (lf 7449731087) (lf 2023635)) (node (node (lf 103914386186381) (lf 100065759117336) (lf 103914386186381) (lf 103914386186381)) (lf 101717107974297) (lf 6376087635) (lf 1720444884832075870))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (lf 10773348927599370608644) (lf 69823350956087) (lf 15101321377)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 127008023109831) (lf 16712016041)) (node (node (lf 118209782145171) (lf 3211631) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 1712335) (lf 17114800375)) (node (node (lf 86441664369572614550798358) (lf 139648446742556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184537) (lf 68725987057741) (lf 16980582593))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 92919001325703) (lf 92919001325703)) (lf 30239321546759) (lf 106115691405495) (lf 9003074085041039229092)) (node (node (lf 1220629) (lf 3260753) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 1695949) (lf 69826438094895)) (node (node (lf 10330573015638421438472) (lf 3539321) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916265447589) (lf 6107619411) (lf 16712114361)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 12819341499) (lf 1135028616763637916) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 3358995) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 123710025195735)) (node (node (lf 112710479093893) (lf 3473719) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 1441187619047702576) (lf 8781695141208057757862)) (node (node (lf 17044108140563) (lf 3162463) (lf 17044108140563) (lf 17044108140563)) (lf 8781505959783715618958) (lf 14832738445) (lf 1007667)) (node (node (lf 981886983818403986) (lf 98965710602256) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802102669463) (lf 1108003719927611542) (lf 68727732019261))) (node (node (node (lf 2617319431) (lf 3195163) (lf 2617319431) (lf 2617319431)) (node (lf 8265006124671624741008) (lf 139652339056726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557073053) (lf 1843297)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (lf 8560118009301034123428) (lf 125358017388676) (lf 16712016103)) (node (node (lf 84023517546408279781031942) (lf 3539301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 16040730831) (lf 2056371)) (node (node (lf 6936696433977169445004) (lf 136349643374616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 14967087323) (lf 17114718431))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 34638576148511) (lf 194620404039779)) (node (node (lf 1812127763) (lf 3293511) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 13356277897) (lf 1639370194458083372)) (node (node (lf 118209782145159) (lf 3342703) (lf 118209782145159) (lf 118209782145159)) (lf 12282405043) (lf 14027448465) (lf 17114783975)) (node (node (lf 122606352326811) (lf 1294366) (lf 122606352326811) (lf 122606352326811)) (lf 9150449853405433594008) (lf 12839366271999406604316) (lf 2040033))) (node (node (node (lf 92918464454789) (lf 3211569) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137479) (lf 140200686117047) (lf 9003074085041038983332)) (node (node (lf 15944596496389) (lf 3227987) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 1679437) (lf 17114718439)) (node (node (lf 828750302635278484) (lf 3375485) (lf 828750302635278484) (lf 828750302635278484)) (lf 9002857885867424759972) (lf 14698602707) (lf 8523849851)) (node (node (lf 53328528793625) (lf 105565196386356) (lf 53328528793625) (lf 53328528793625)) (lf 16845889723) (lf 69825498701915) (lf 3449251))))) (node (node (node (node (node (lf 141838207991812) (lf 3227913) (lf 141838207991812) (lf 141838207991812)) (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 69825498701903)) (node (node (lf 92919001391241) (lf 3162419) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 140200551866527) (lf 61029808365639)) (node (node (lf 10182836931262867980292) (lf 3473751) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449600047) (lf 6241755205) (lf 1144045712428351662)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 52232775720983) (lf 8255135803))) (node (node (node (lf 11074084997) (lf 3293461) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954577) (lf 1835104) (lf 123705863954577) (lf 123705863954577)) (lf 95507501207548606221221916) (lf 123710025097375)) (node (node (lf 9961593097067841052678) (lf 3522875) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 57727649128487) (lf 12953575609) (lf 66527500755045)) (node (node (lf 47830836387863) (lf 3408225) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 6376005711) (lf 2023669)) (node (node (lf 51129237069845) (lf 125353990062096) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651925158) (lf 66526426882073) (lf 1711436586065559612))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697964) (lf 53332555735073)) (node (node (lf 6493974569610265067656) (lf 3522881) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 385069) (lf 1468229558850871302) (lf 15638241449)) (node (node (lf 100615985504407) (lf 3506535) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 16040714383) (lf 16980582645)) (node (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288703129) (lf 14967070875) (lf 17114833121))) (node (node (node (lf 22541129293829) (lf 3457321) (lf 22541129293829) (lf 22541129293829)) (lf 125906229436549) (lf 69823216672799) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (lf 11879686285) (lf 127556637982856) (lf 15906480301)) (node (node (lf 48929945346069) (lf 3252619) (lf 48929945346069) (lf 48929945346069)) (lf 12550824083) (lf 123709085556881) (lf 16577650871)) (node (node (lf 122608365592719) (lf 136350046027806) (lf 122608365592719) (lf 122608365592719)) (lf 4094124083) (lf 139103322218701) (lf 3162371)))) (node (node (node (node (lf 9798992004) (lf 3260685) (lf 9798992004) (lf 9798992004)) (node (lf 35736342700049) (lf 123157516910646) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860085) (lf 52232909938719)) (node (node (lf 6198790635083801870468) (lf 3391797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774343) (lf 140200551768223) (lf 13208337187768711561254)) (node (node (lf 86321931657349) (lf 3440987) (lf 86321931657349) (lf 86321931657349)) (lf 11879702671) (lf 14027432133) (lf 1941713)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036711958) (lf 12617996333166656897094) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3293463) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893777) (lf 2064508) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 140202699579599)) (node (node (lf 96217938927759) (lf 3277117) (lf 96217938927759) (lf 96217938927759)) (lf 10920940888539839889416) (lf 7121298999747529801888) (lf 15638257893)) (node (node (lf 30238650327059) (lf 3539297) (lf 30238650327059) (lf 30238650327059)) (lf 11215908654132681342992) (lf 7449731143) (lf 2007219)) (node (node (lf 51129237020685) (lf 85772107743256) (lf 51129237020685) (lf 51129237020685)) (lf 9076653868811560468630) (lf 6376104027) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956091) (lf 12986944728738332016672)) (node (node (lf 7674638256168252850312) (lf 3227973) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433773) (lf 15503909063) (lf 2040041)) (node (node (lf 118209782161559) (lf 3309933) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 53331750395921) (lf 16980549813)) (node (node (lf 52231030431767) (lf 125354795368476) (lf 52231030431767) (lf 52231030431767)) (lf 136901614280857) (lf 68725987057755) (lf 2089153))) (node (node (node (lf 84122371432583) (lf 3244331) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 96114251527134608856825886) (lf 13134550210374361710628)) (node (node (lf 14161207443) (lf 3178833) (lf 14161207443) (lf 14161207443)) (lf 12684992653) (lf 745549) (lf 1957999)) (node (node (lf 10330573015638421454868) (lf 3449251) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387141674136125460) (lf 1712273) (lf 25233924184)) (node (node (lf 8191210140627843104910) (lf 1376296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341787) (lf 1135030266232520908) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 139650191573046) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 69825364353055)) (node (node (lf 86321394720901) (lf 3359031) (lf 86321394720901) (lf 86321394720901)) (lf 819750800968704134) (lf 35738356260897) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 3277149) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226767) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 120407060603027) (lf 85771570872336) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 1108007568553951430) (lf 1144052860663316666))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454617) (lf 126458199326806) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 9371954918371161194702)) (node (node (lf 927828394321764486) (lf 3277119) (lf 927828394321764486) (lf 927828394321764486)) (lf 101716168335497) (lf 13758931077) (lf 16712016103)) (node (node (lf 47832446984199) (lf 3391845) (lf 47832446984199) (lf 47832446984199)) (lf 12953460911) (lf 100949364644900102929432590) (lf 2023603)) (node (node (lf 121506572230797) (lf 1245208) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297269) (lf 8255168603) (lf 1720444884832075838))) (node (node (node (lf 13355901063) (lf 3211559) (lf 13355901063) (lf 13355901063)) (lf 99517413531813) (lf 35738356146207) (lf 1013431976714698912)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 3288703013) (lf 127008023044231) (lf 1941613)) (node (node (lf 100615985488007) (lf 3244399) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 14027448465) (lf 16712130791)) (node (node (lf 86441664369572614550798350) (lf 92369580261406) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614182553) (lf 53332555702301) (lf 2072801))) (node (node (node (lf 10268778631) (lf 3440943) (lf 10268778631) (lf 10268778631)) (lf 56628540153895) (lf 106115691405471) (lf 8707908163813707907236)) (node (node (lf 15944596496403) (lf 3293521) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 1794253) (lf 1648386740300070990)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 5839151123) (lf 16712016057)) (node (node (lf 35736342749213) (lf 126455112319016) (lf 35736342749213) (lf 35736342749213)) (lf 12685107355) (lf 1135030266232406172) (lf 3326211)))) (node (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 88521357598865) (lf 126456722931776) (lf 88521357598865) (lf 88521357598865)) (lf 33538661785629) (lf 123710025195679)) (node (node (lf 112711552966797) (lf 3506487) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 1441187619047702560) (lf 9076843046387410583718)) (node (node (lf 30238247673875) (lf 3211615) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 15906480269) (lf 811091)) (node (node (lf 981886983952621714) (lf 100065222246416) (lf 981886983952621714) (lf 981886983952621714)) (lf 100617327796375) (lf 1108007568553853078) (lf 68727731888189))) (node (node (node (lf 4764803079) (lf 3244315) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 53332690051161)) (node (node (lf 26940249612297) (lf 3375425) (lf 26940249612297) (lf 26940249612297)) (lf 8560081976655523119240) (lf 1630279) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (lf 11879686313) (lf 16040714439) (lf 1859795)) (node (node (lf 8117288054694580748428) (lf 139648178307096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107875993) (lf 16846135515) (lf 17114718399))) (node (node (node (lf 13745036271623) (lf 3326247) (lf 13745036271623) (lf 13745036271623)) (lf 125906229469349) (lf 69823216705591) (lf 15504023779)) (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (lf 7315234853) (lf 15637995657) (lf 1639378441399271468)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 15101206733) (lf 17114783959)) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (lf 9150449853405433495704) (lf 12839492372788972978204) (lf 2040001))) (node (node (node (lf 9731907717) (lf 3244337) (lf 9731907717) (lf 9731907717)) (lf 10846928735012546469894) (lf 106115691307167) (lf 1892455)) (node (node (lf 29139004497941) (lf 3277139) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 5436448837) (lf 16040911055)) (node (node (lf 828746454143238280) (lf 3391869) (lf 828746454143238280) (lf 828746454143238280)) (lf 9002857885867424759956) (lf 14430134419) (lf 8389615707)) (node (node (lf 35736342749201) (lf 1474612) (lf 35736342749201) (lf 35736342749201)) (lf 12550824091) (lf 53332690034719) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc529c453093d 0x1304300858e94ab 0x28942d18a2694af 0x296e03d800e94b3) (w 0x1cdc1d64a5d80de 0x1cbc1c243a5874a 0x98c21f837b86f6 0xd741d44385822a)) (q (w 0x45412e837a875b 0x29863be87b894bf 0xbac0de4a6388ce 0x1c6c3dc4a6585d2) (w 0x1dc041800e94cf 0x24de4c0893694d3 0x29ae30285a50b29 0xe42536c98b1205))) (q (q (w 0x225a537c68f0e42 0x182c5314a719316 0x29d64c0897e94e7 0x192c3d18a77924e) (w 0x29ee36c85d514f3 0x29f628c85150389 0x29fe0318069000d 0x19de33b872b0cf9)) (q (w 0xb3423282710719 0x1fbc426886f04a6 0x1c3f387ed0fd2 0xc6e18d80b88cfb) (w 0x2a0639b87410d35 0x2a0e2c88a6d1065 0x1ee4542c71d071d 0x1ffc4c7889f150f)))) (q (q (q (w 0x2a2648289090ffa 0x189c545c61f09f5 0x2a3e3918590951b 0x166a548c351071d) (w 0x2a560a48a938ebe 0x25f454bc98b1311 0x63c08681bc9533 0x4fc0a2800e9537)) (q (w 0x166439a859e953b 0x2a7e31084cb0b33 0x29aa550c0ff06dd 0x256442d4a6b824e) (w 0x28bc3708a2890b7 0x2a9611181809547 0x11de23b847f05a5 0x1a2a23fc2210301))) (q (q (w 0x262c4b44aa78cb6 0x2aae3b78aa99312 0x238a556c9811181 0x8844f04aaf92f2) (w 0x2ac61e88181046e 0x2624559c98b1249 0x20144b08724956b 0x2ade2d1864e92c3)) (q (w 0x224255cc48f05a5 0x2ac450d489192de 0x88c4ed49f393e6 0x27ce0c089f3046e) (w 0x241e4a2895f120d 0xe34558ca711119 0x2af624683a49577 0x2afe3b0848d0751))))) (q (q (q (q (w 0x19ca560c6e10ce5 0x2acc4814ac38d9a 0x2b16402888c9567 0x223a563c92d1255) (w 0x2b1c3264ac9955a 0x2b36493864c9597 0x1ed2567c4cf0b39 0x2b4e2c78ad18e36)) (q (w 0x1d7c31984d10b3d 0x2b5626885988b3f 0x22fa56bc4550f71 0x25e441e4ad99316) (w 0x2b6e11589c0907b 0x22fa56ec8290271 0x85c0f44adf94e2 0x230c448837295c3))) (q (q (w 0x1cdc1bf4ae38936 0x2b9e414813a95cb 0xc0618283010719 0xe32182c21703d5) (w 0xd441b84ae9912e 0x1d2c3a38a0495d7 0x1fd63fa882e940b 0x25ca417c74f13fd)) (q (w 0x24ae495876f0ffe 0x13cc439892311d1 0xa2c1d54aed859a 0x2bc61b0837e95df) (w 0x14d6298853515a5 0x3a569c6d50ef1 0x95c1bd4af389a2 0xb343fc887495eb)))) (q (q (q (w 0x2aee55d8aea90eb 0x13443bc872d0b39 0x26044b54af78eb2 0x2bac3b78af9911e) (w 0x2aee1a88aba95f7 0x163a57ec7610751 0xa2c1d24aff94ce 0x2c0e390866e9603)) (q (w 0x2a52582c4490945 0x85c0bd4a958c66 0x20ae4b3882a960f 0x2724584c11113fd) (w 0x139c28784e89617 0x20c63fc8830961b 0xb8c1694b0f8272 0x2c4e4c0888e9623))) (q (q (w 0xdfa58ac4d10b39 0xa141d24b178886 0x2c6e24282d29633 0x286256ccad91311) (w 0xb1258eca27046e 0x1d0c2ce4b1f8692 0x8b410b89e09643 0x2c964b7896c9647)) (q (w 0x2ca63b68b279186 0x187456a4b2b8946 0x2cbe3128598965b 0x1ee2598c98b127d) (w 0x1d0c1d54b338f06 0x39c0f44b358e6a 0x2cde3b083aa81cf 0xb0a439c8730599)))))) (q (q (q (q (q (w 0x1c1a59cc6c1051e 0x95c1624b3b8a7e 0x299c2c84b3d8676 0x8ac0888182967f) (w 0x5340a1800e9683 0x2d1654e89dc9687 0x2c5a5a3c7670755 0x3a58bc35d0e9e)) (q (w 0x2d2e0a58b498282 0xb0a5a6c5a30b29 0x127a5a7c6d30692 0x22444c14b5195be) (w 0x260e4b7898296a7 0xdcc5aacb530f4d 0x2d662ec87a696af 0x28922dfc5bf0e89))) (q (q (w 0x2240bd4b5b899e 0x2d7e044818096bb 0x1e925b0c6751451 0x63c52e4b639532) (w 0x2d96538897c94bb 0x25f424f86450f4d 0xe3444b898b117e 0xe325b3c77d08aa)) (q (w 0x1df422a87a716ca 0x2da61e789fe96cb 0xf0c5054b6b936e 0x11541c64b6d936e) (w 0x2dc63ef8a1896df 0x43c5b9c109001d 0xe325bbc17d16eb 0x25fa5bcc45516a2)))) (q (q (q (w 0x2dee24f8aad955a 0x2d9a5bec7cb1461 0xd4450c8a31082e 0x9bc3e587df16cf) (w 0x2dfe3a589ff1416 0x29a45c0c10f0305 0x29a25c1c1411696 0x2e0c0c0817d0212)) (q (w 0x28644e4822b170b 0x2b325c3c4170846 0x13ac447854b0ff6 0x60c07a803306e6) (w 0x2d2c4ee8a690c0a 0x268a566c1470282 0x3d45718b898656 0x6040be84490112))) (q (q (w 0x17641068acd0752 0x2b365c38b851392 0x1e9c31f87b916f9 0x223c4bf836d0e3a) (w 0x230440287fb1312 0x230a31fc49f117e 0x2df2432c86512de 0xea40a389dd08b6)) (q (w 0x2b340fa863f0892 0x91c5c387df1432 0x28a45bf828d13de 0x1d2c3a4877513fe) (w 0x2d6c2d289b70e5e 0x2d9a31fc7570d26 0x2db45b583d50f96 0x9bc517863f0ef2))))) (q (q (q (q (w 0x1a4c5ad85a5136e 0x18da31fc7d10eae 0x1e543a246378b8e 0x2b8e2b084ea959b) (w 0x2de25aacb5506d9 0x26c25b3c415041a 0x2abc4aa49b18406 0x2e1637c8b7f89e6)) (q (w 0x242457f4b8788b2 0x227c3fe87ff131e 0x1154301838d1136 0x2bfe4b789048fff) (w 0x1c8c56b858f131e 0x1ffe30187ff0e3a 0x2e2e4c7896f1135 0x1fb25c6c7b9071a))) (q (q (w 0x1c4378b8f92ce 0x10cc22082d29723 0x1c5c788e49727 0x141c3244b8f89e6) (w 0x1fec4bf87a6972b 0x29de53b87a6972f 0x19b25ccc35106d9 0x180c2c74b9b8e32)) (q (w 0x1f603e82c4973b 0x2e7e0c985e50b95 0xe325d0c6e90ce5 0x11141694ba386a2) (w 0x91c3374435886a 0x2e9e55a87b8974b 0x3ca3fbc7f90fed 0x25dc47047f986c2)))) (q (q (q (w 0x2ea604a84f31016 0xdfc24182e905a5 0x2eae1ae83ad0702 0x1d125d6c10d001d) (w 0x24b44844baf86c6 0x2bc25d8c89f1213 0x91c1564af1821a 0x2ed61b182d29767)) (q (w 0x2e8a5dbc115162d 0x11545c64bb988aa 0x2ef63be87a69777 0x1df430584671719) (w 0x2f065bd87a6977f 0xdbc5e1cac9093d 0x29de53b864a978b 0x1e925e3c79305a5))) (q (q (w 0x105c2528bc9955a 0x16545d883909797 0x2ec6301812d06a2 0xdb411f824716c1) (w 0x1b5c46087fb111e 0x2d8620b8bcb094a 0x268a41dc8031075 0x1fb40034bcd8ade)) (q (w 0x20145744bcf8fde 0x2f463a4867295d3 0x5ca5e9c19103d9 0x15f45664bd580d6) (w 0x2f6643a895c97af 0x152c5edc6d70e2d 0x2f7e28487a297bb 0xa4c5f0cbb50751))))))) (q (q (q (q (q (q (w 0x2f961ae837c97c7 0x2282434c80310d1 0xa2416948a19006 0x200e401889497cf) (w 0x2f9244acb910599 0x21bc1664b9184ca 0x2fae390838c97d3 0x13ca5f6c7190cd5)) (q (w 0x10b416948e591ca 0x10fc21882d2885b 0x29425f8c9c717df 0x172a5f9c7cb0fa2) (w 0x260441a4bf58326 0xc41bf4bf7911e 0x2fee174837e97f3 0x71a5fec71d15ad))) (q (q (w 0xedc5f24bff812e 0x1fbc3f68a7e9803 0x30161db83ac9807 0x271a603c1250725) (w 0x1ee2604c213040e 0x1f9c0034c0b8e3a 0x119c60347e78fd2 0xdfc0188bac8fd3)) (q (w 0xd741db8bef1802 0x219e4af8866975b 0x3012603c11b0b29 0x1f0a606c11b0892) (w 0x2eb2607c7910c5a 0x4a40b94bad8526 0x304e4b788369823 0xd8c2014c159186)))) (q (q (q (w 0x30662298392982f 0xc1c37c844f17b1 0xe4260dc7b50f72 0x30345334c1d86a2) (w 0x240c4c48b9d0b2a 0x3036492898b0c06 0x307e2c987230721 0x192a610c3b70ef1)) (q (w 0x1ffc3018a0b181a 0x176410987cb1462 0x308e22a8bc0981b 0x1d5c25f8c0d16b5) (w 0x28bc4db863f04de 0x1df46114c0d8fa2 0x28c43ff8b5a9847 0x18fc13784bf0f96))) (q (q (w 0x30344e48bad1416 0x2eb65b880590e96 0x1f0a5d8cbb116f9 0x1dd41d44c0d891a) (w 0x4040ba4c258e5e 0x1c53f8837184f 0x1fbc49487ed0ffa 0xb34294886f0c9e)) (q (w 0x30945b083251836 0x1ed4224844f08b2 0x84c3ab867f14c2 0x28c43be87df1432) (w 0xc7c5ee47ed8f96 0x25f4252864f0f4a 0x1fb23f7c8bf124a 0x1c8c2bb811b0256))))) (q (q (q (q (w 0x240c4c4858f0b2a 0x1df430187ef100a 0x28645188213082e 0xa344f787df0f96) (w 0x9bc25f8bb11416 0x18fc34a86970d26 0x28bc5d689ff136e 0x2d445d146958fa2)) (q (w 0x1a5634a8b5a8fdb 0x1e9a3f7c0990199 0x25fc1b787fd8e3a 0x1fb23fdc7fb111e) (w 0x2acc32747ed882e 0xd3c1d448058b2a 0x21be1a280cc906f 0x27ea447c023001d))) (q (q (w 0x3ca481c9f10c06 0x121c3e1497f831e 0x1de45b4869494ff 0x281650286930eae) (w 0x1de43a3c747145d 0x1d5c34986950786 0x2d6e1a88bba96a3 0x5ea5b0c98b10c1)) (q (w 0x29760a481e914ba 0x80c10a89e91356 0x2ec629486f8975b 0x27a430587bb0c9e) (w 0x21b44bc895514ba 0xc9420389ab059a 0x2eb42518b790656 0x11541a8805916ea)))) (q (q (q (w 0x22fc25f87ff1476 0x263c44b898b124a 0x9bc5dc889b12de 0x24961a88b669137) (w 0x8a4251832b1355 0x24944e9889b03ea 0x27e417a83130622 0x1de445f83d7052e)) (q (w 0x11545dc88971316 0x16413787df1442 0x1d5c33f8bf3142a 0x281434a863f0d26) (w 0x1d1e3a38b510fa2 0x2dd444bc21702f9 0x9bc3ff8b709137 0x18fc5128a31097e))) (q (q (w 0x24962298ba28fff 0x29da3ffc4cf0ffd 0x282a4fcc4170406 0x8345e047ff8ffe) (w 0x226c20b89c90bb2 0x226e3ba8a190892 0x11ec44d877d1461 0x226e3ab8147184a)) (q (w 0x1542502cbc306d9 0x2dc252ec92311ee 0x25bc4c787b908b6 0x53c5128595120a) (w 0x182c3be84bf0236 0x3cc44781c496a3 0x8ac24883fb07ea 0x27245ba817d02fe)))))) (q (q (q (q (q (w 0x29da447c5cd0bb2 0x2dda5b3c42303f2 0x2d9c50c89c90952 0x1d5c612888f13f2) (w 0x1df43ba872f0e5a 0x27745188b510c16 0x1643ff82931136 0x1dd63a386950c7e)) (q (w 0x1d5c3ffc3c30ef1 0x223e3ba86950d26 0x282c1ea8b5b1431 0x1d5c447826f0ef2) (w 0x1df43ba86950d26 0x7d45bc488f8e8e 0xc4c188841703e2 0x2db414b8a1906a2))) (q (q (w 0x1de41e183d707aa 0x9bc44785f913ba 0x58434980590eae 0xf563ba87470d2a) (w 0x25bc4c78ad716e1 0x28943018595120a 0x27740a381491416 0x223e08d877d097e)) (q (w 0xffe20083ff0e89 0x1d1c34a863f111d 0xd445df43d587aa 0xf543bc83c31416) (w 0x1a54349875704de 0xf5651887750e8e 0x18fe2798aaf123d 0xfdc22347478c36)))) (q (q (q (w 0x111e3c98a7e87ef 0x12923bac3130171 0x108c4e347938656 0x226e38d858e911f) (w 0x1de21eac7cb07a9 0x27fc482c3cf0e96 0x1a54349875713f3 0x10dc21643d587aa)) (q (w 0x1a4e558836e885b 0x1a562518adf0725 0x291253fc6250cad 0x195a557c3d50fba) (w 0x21a41564ab18a72 0x107410284a496a3 0x2abe3e58aae96b7 0x2d9e30a845b0f71))) (q (q (w 0x2db61e181470751 0x1a2a5bbc3130175 0x33a5d6c5930e3e 0x25bc4c74bbb815e) (w 0xb3c16884909787 0x1ac432f869e97bb 0x2640e34bf38eae 0x30ae3a589fe9853)) (q (w 0x24e2382c70505a5 0x18842cb49399306 0xd745fc8c00985b 0x15f430e859697f3) (w 0x30c62bf859c985f 0x3a619c76702aa 0x10f41694c3582aa 0x25e4466442f885e))))) (q (q (q (q (w 0xdf2466c8f1087b 0x30de168835f04d6 0x30e602b80590755 0x30ee37886f315d9) (w 0x1a6a61ec71f0d1d 0x1af43bc4c3f8cbe 0x310e18882989883 0x310a622c04d0301)) (q (w 0x16741d583a91872 0x9c1c04c43829e 0x298a623c1130306 0x2b144c44c498c2a) (w 0x2b165e189429313 0x24fa4a2c95f1289 0x20c5c0493f96c2 0x1bbc25f86a296c3))) (q (q (w 0x9bc08d83aa9787 0x24ee4af893a9897 0x31360c0802502f9 0x1ac4627c7490ef1) (w 0x2bc18e4c518eae 0x314e14983a6863b 0x1e9c4b6c98312d9 0x1df462ac76b1307)) (q (w 0x30f661e859298af 0x1daa62cca6d12d1 0x31642c84c5b9552 0x6442014c5d8ed6) (w 0x318662d8a6098bf 0x318e012802706f5 0xc441d08055052d 0x2c461868b1098cb)))) (q (q (q (w 0xdf2633c04f0d3d 0x19d4634c72b0e82 0x1cac3a0838098d7 0x1fde3fb800698db) (w 0x1a7a637c6230b31 0x197c3578c718ec6 0x31d602683aa98e7 0x7c263bc2950755)) (q (w 0x2b40674c79815e 0x31f61fa849098f7 0xe0258dc48b1635 0xe9a63fc75104ce) (w 0xc441d54c81862a 0x1a32641c35d075a 0x1d946294c858cb6 0x32263b283ac990f))) (q (q (w 0x31f61d68c8318f9 0xe02645c4d309d1 0x188c5494bfb97f6 0x231e46488c6991b) (w 0x7c2250c9930942 0x323e24483a50626 0x342648cb1b0759 0x196c3474c938ae2)) (q (w 0x320c5d58c7c992b 0x324263ec35d06fe 0x2c42a44c918ec2 0x15ac35c84e8992f) (w 0x13402980c69933 0x3400481169937 0x327e02a83a6993b 0x19ca4a1c96f1285)))))))) (q (q (q (q (q (q (q (w 0x1a624b7c6e3096a 0x11ec1d24ca18cbe 0x212e464884a9947 0x1eda5b1cb6314c1) (w 0x134c64c4ca58efa 0x2d9e3be8b669933 0x329e3b78b270945 0x32a61ae8147157d)) (q (w 0x9aa655c61514c1 0xc6a016c02d05d6 0x14c5bb431b8a8e 0x14e029877496ef) (w 0x30123bac74b1801 0xed46544c018eb6 0x167e0ac859e980b 0x2ce25a0c3c71681))) (q (q (w 0xf1459e4b3980f2 0x2fe61db8bf8967b 0x30925b6c75b16d9 0x1d5c6204c258eb6) (w 0x32a609a8c189883 0x14d25f1c76517c5 0x320c5d545358c26 0x1fce3f980069757)) (q (w 0x1a3f5c7eb000d 0x200401040078fe2 0x38e40e80e28043 0xb323f8c86b0599) (w 0x21c4166480190da 0x207643c8308859b 0xd6a184c8770611 0x22241ad486b9116)))) (q (q (q (w 0xd6e443835a90db 0xfca438c8a307e5 0x229c1f94877914a 0x21e647084f287e7) (w 0x13ca443c8e309e5 0x23a4279488991ce 0x13ce47584f29117 0x15ea29bc8ed0a6d)) (q (w 0x23fc2bd48a391fa 0x229e480857a914b 0x16ea2bdc8fb0af5 0x24c432e45bb921e) (w 0x1976499865c91c3 0x1c92471c9630e49 0x25ec3c4472592ca 0x211e4c588468f13))) (q (q (w 0x21c2071c98b01c5 0x262c29b48719316 0x21de4c088768a6f 0x2072471c98111c5) (w 0x24b441c481d92be 0x212649688489073 0x206a422c8c91089 0x2324010481b9192)) (q (w 0xfce46483f28043 0x204a459c9771165 0x25dc42a481392ee 0x23264bb88d690ab) (w 0x254a46bc9771239 0x25dc3f848e792ee 0xd6e4bb835a8fe3 0x15ea43cc97710f1))))) (q (q (q (q (w 0x25e4406457b92ee 0x20864bc8820901b 0x22aa427c979109d 0x25e448948ab92f2) (w 0x23ae4bc894a91d3 0x20023f5c9790fd5 0x25e4436480192f2 0x221e4bc888690db)) (q (w 0x208a403c967100d 0x259c428482392ce 0x21664b3885890a3 0x236a467c967119d) (w 0x259c43548db92ce 0x228e4b388a290d7 0x2342470c96711c1 0x256440748d192b2))) (q (q (w 0x22064ac8880901f 0x1a476c95911e9 0x2564166400792b2 0x22264ac8888859b) (w 0x205a404c9231011 0x248c41348179246 0x210e4918842904f 0x2372469c92311a5)) (q (w 0x248c47b48dd9246 0x23de491891891eb 0x222a3f9c9230fe5 0x22f445d488b9246) (w 0x206645e88189177 0x204242fc8bd10bd 0x22f44424811917a 0x22f63a58bf8910b)))) (q (q (q (w 0x310a47dcbe30749 0x2ca425248fd8ece 0x91c581836c91ff 0x243e22d8b2a9203) (w 0x274a489c0771931 0x225248cc415082e 0x91448ec35506a6 0x9aa491c37306de)) (q (w 0x24b61c08bfb004e 0x240658989371201 0x1b142b584b909d5 0x114c09a838e9263) (w 0x252e3b2869e9267 0x254e4c988a1071d 0x4d41a884671892 0xb04171826c92b3))) (q (q (w 0x9b614786c11672 0x1db44afcaf906dd 0x2c6c57e496386a2 0x259e593849e92cb) (w 0x105447f49778ede 0x25ee4b3876c92f3 0x1b4c274498188b6 0x1424576498b8ad6)) (q (w 0x19b433782db1607 0x116c2298a169657 0x2f8e5948a549673 0xe025fcc14b001d) (w 0x12c43354c4384ba 0x3266593876e9893 0xdf2656c6ef0f6d 0x30dc1af8caf8062)))))) (q (q (q (q (q (w 0xdec01681c6986f 0x19b438c87a29963 0xab2659c93714ea 0xdfa65ac23f04de) (w 0xb4a61bc35f186e 0x2f3a19ac341066a 0x119c4ee4341823e 0xab41218872996f)) (q (w 0x32e6232838b08be 0x1672599c5fd1665 0x3f40ba4cbb8e76 0x32fe13b8c84997b) (w 0x317a660c5ff0c95 0xe2c1584cc386be 0x47c5c74cc582e6 0x18ac2be8b9e998f))) (q (q (w 0x54c0794b9f8f1a 0x63c1b08cc98afe 0xcd44cf4ccb821a 0x21a441d8cc4866b) (w 0x47c3f98cb8998b 0x33140b7806900c6 0x1c4164cb99076 0x2712667c13d199b)) (q (w 0x1fda668c99f045e 0xd641c74cd38252 0xea266bc11f19ab 0xec40ad8cd988f6) (w 0x25c266dc76706ba 0x9c45f44cdd90ce 0x33862fe864a99bf 0x312e1568c4b02dd)))) (q (q (q (w 0x11b623682cb08e1 0x11c650b848113b1 0x11c423d847d13d5 0x120608e816e88e3) (w 0xe3a671c3b117c9 0xb344574ce58e46 0x7c2674c42b19cf 0x1c4124ceb815a)) (q (w 0x33862e88ce099db 0x12ca677c2e304d5 0x33c6335866d0492 0xdfc11f80f51895) (w 0x1d9c1ae83b117ca 0x33ce38c8cf09897 0x271a67ac0f70361 0x5ba67bc9a10432))) (q (q (w 0x2fa267cc11f01ee 0x112c2288cc51806 0x231c25284190946 0x33a2601c83b19f2) (w 0x9dc3474cfb85c2 0x33fe31584fa99fb 0x3dc3f94d018c62 0x341638e838c9a07)) (q (w 0xe42683c11b0b35 0x7940664d0984ea 0x25c03f80d09a17 0x343e0398c7a9a1b) (w 0x31a688c3b1095d 0x34560568d138132 0x271268bc3b10751 0x34661038c0919b6))))) (q (q (q (q (w 0x1ee2688c47b1a21 0x48c0b94d1b88c2 0x4a41a04d1d80c6 0x5c268fc3910683) (w 0x347c1c48359020e 0xe2641182af0492 0x2b52690c125071d 0x3f46694ad582b2)) (q (w 0x334e0ba8cf902e6 0x81c0fe8d191381 0x1fc445484269a33 0xe32692c3eb1a47) (w 0xaa414f8be90712 0x1c7438c87810cda 0x11bc16688b69a4f 0x34943d1446f87ca))) (q (q (w 0x1dfc3a34d258f52 0x1eda694cc570f4e 0x222c3a3887307ca 0x2c560ac8b149a57) (w 0xacc33880690965 0x34be31885989a5b 0x1044698c7810f4d 0x34d63af87c29a67)) (q (w 0x34de6868d0f001d 0x30d269cc153001d 0xbf43db4c3582ba 0xbf43dd4d3b85f2) (w 0x15bc69b4d3d85f2 0x48c5c74d379996 0xe0c1ae83de9a7f 0x10c1574d4186f6)))) (q (q (q (w 0x21a441d806302e6 0x27a469b89aa9a87 0x81c0fe821113a6 0x23ac43e4d4583ea) (w 0x140c475c32f0dbe 0x252436f4d4785b6 0x1a41574d4990f2 0x35361098a189a97)) (q (w 0x35166a28d4f8fb2 0x34ea6a8c2db1a91 0x341617c82f71a0a 0x196c6a9c6f90f69) (w 0x1fc443d4d558e32 0x19c26acc32f1aaf 0xc7c6a24d5b803a 0x154443c88ee9a8b))) (q (q (w 0x1c8414f838c9abb 0x25d4450866b0ce2 0x35626afc96b126e 0x133c2cb4d6188be) (w 0xb6c36f4d638ec6 0x359e3e78a309acb 0x35a625987f711a9 0xec41bf4d6b803a)) (q (w 0x122418e4d6d86ba 0x1c0414989dd063b 0x35be4d18a2b05a6 0x282c5b78d611abd) (w 0x350422084331ade 0xa7c69d817501ea 0x196c11f82d70552 0x19ac33887210e32))))))) (q (q (q (q (q (q (w 0x5846ae84ff0a06 0x20ec450831f053a 0x2a5c4b5893712ea 0x357e3a7877312d2) (w 0x357c6b0c32b1431 0x149c2d4860b0bfa 0x35c63e28a309abf 0x22840b982a50721)) (q (w 0x740ba4d739076 0x1fac48f861a9aeb 0x1f646af8d70923f 0x2b1c6a2864b0ca2) (w 0x35162d4877312e6 0x350c09e883109e5 0x21ac5f44d5f92ea 0xc545c94d7787da))) (q (q (w 0x35ee37c87b69af3 0x1c843474d7d8f0a 0x34fe69f87469aff 0x13ca6a2cd45145d) (w 0xb6436c832f110a 0x17f430387a31a76 0x285a6c0c77d18ae 0x10e425783b10f9e)) (q (w 0x2b4007447188e2 0x7c42b78d0d1b07 0x28240ad848d1996 0x11c44ed89a11446) (w 0x7f410981f51a32 0xbdc1c94d858422 0x29d46c04d8785f2 0x4a40108bce9b03)))) (q (q (q (w 0x1994333816902c6 0x2034471838f0126 0x335c43e887f07ce 0x25ac237832f1ab2) (w 0x8616d89751142 0x4a40038249055d 0x335c1c988af02d2 0xb2c17c82f7084e)) (q (w 0x34a43bf85b50042 0x228416d86d90e8e 0x25d44b58a7510d2 0xbe41c640938ee6) (w 0x1c74693829f0ccb 0x1ea43d18cb305b2 0x15ea693ca75126e 0x1e9c010846f19ae))) (q (q (w 0xcbc6ac887b0f02 0x25ac53a89751142 0x22b2010c6d905b6 0x1e9c1248427179e) (w 0x5a4094871d055e 0xbdc66b8393071a 0x84237c2cb05f2 0x349c16d809309e2)) (q (w 0x29d4434883b1142 0x36143b9897512d6 0x84c0fe82111b02 0x2a5c18f8369040e) (w 0x16a43b9896b12d2 0x149c6ae40938bf2 0x17f44b98ac70ca2 0x29d43be87a30db2))))) (q (q (q (q (w 0x349e2d4877312d6 0x45768411020d 0x222440f882d027a 0x5d40b980d510f2) (w 0x20ec1b48d2700d6 0x2b1c328852712ea 0x34ec2fe860b12e6 0x315c16c8969152e)) (q (w 0x29d43be87a30db2 0x62d4877312d6 0x1ebc3cc84930fc9 0x1be432d88e29a4f) (w 0x256c5768d2b06ae 0x35444488a51116 0x3604035817502e6 0xb6436c80011a4e))) (q (q (w 0x182c2fe87a31a76 0x20ec31e877d18ae 0x29d44b48a9712ea 0x2b1c328852712d6) (w 0x62d4877312e6 0x1b6c693c2d90f51 0x36062058d309a57 0x23d43d186d90aa1)) (q (w 0xcbc6ac88830f02 0x149c4b58a751a56 0x1dcc4b98ac70ca2 0x21b44b04d898b52) (w 0x354333855111e2 0xda40ba8173055e 0x25d4434883b12d2 0x24467a842690db)))) (q (q (q (w 0x23c440688ab0fd6 0x203603480630aa2 0x4a45e788f30aa1 0xabc436811f0492) (w 0x16e43d1880d02e6 0x1d1c694877f0b6a 0x2114434883b06d2 0x1dcc4b58a7512ea)) (q (w 0x17fc6ae47478a4e 0x19442938747101b 0x16a43b98973158e 0x13fc5f687a28e8f) (w 0xbdc3a3486d8db2 0x21b46958d890596 0x25cc56380930ca2 0x1dcc4b5893714ea))) (q (q (w 0x297443947478b52 0x1944436852714bb 0x360449b8973158e 0x16a43b9896b14ea) (w 0x2336466855099eb 0x34ac3a3832119e9 0x1dcc4b58a750126 0x199c4b047478b52)) (q (w 0x33b6676810699eb 0x43a38d671ac1 0x3562000cd450126 0x315c6308d3d07ca) (w 0x24e3b98969152e 0x11c44ed86331445 0x84c0fa8d191b0a 0x8fc6a0474783fa)))))) (q (q (q (q (q (w 0x154427880209ac3 0xcbc692888311ea 0x864b58a751a56 0x25d443488a108dd) (w 0x844b58a751a56 0x8440fe8213040e 0x25ac49b8a7510da 0x84c10880930e8e)) (q (w 0x34ac000864b0c92 0x25cc53a8ac71a8a 0x16a41b4877312d6 0x1143474001863e) (w 0xbf417b8c848043 0x11be49d89708127 0x220e32d87710cda 0x24ee1d8842d06f5))) (q (q (w 0x349629685330d15 0x1fda695c0691ae9 0x9240ba817301aa 0x10ec6b64d458552) (w 0x10c0104d758e9e 0x361641d89748043 0x28626c4c77102e6 0x351c3364d8b9ace)) (q (w 0x35cc6c382a90e42 0x363641d88a102e6 0x35926c7c4ff0965 0x11241c64d918a06) (w 0x1ae42678c709b27 0x196c3354c71949e 0x365e0c581d69b2b 0x352a6adc2491ab5)))) (q (q (q (w 0x25244a887e71a8a 0x1d3c5c983829a97 0x24ee1ae893b1442 0x24ea6ccc43d1b1d) (w 0x154249dc17501ea 0x28226cdc4f109de 0x41a6ceca150fb2 0x21f441088870bae)) (q (w 0x5d417a80d5065e 0xaa4124893b02e6 0x20861b4823f05ae 0x19b4164850b1a91) (w 0x142c3384d499656 0x11ac3db4d9f8a0e 0x34ec19786f90592 0x1c6445b888512b6))) (q (q (w 0x19b444484f31116 0x20846cf8d511106 0x25ac49b89751076 0x16a43b98969152e) (w 0x208630385af0c86 0x31428681af1751 0x3541248ccf0082 0x22146cf8d5e910b)) (q (w 0xc9c0b9817501aa 0x182c303882100d6 0x20ec32186410b5e 0x25ac49b89751036) (w 0x15ea193c5a90ee6 0x177a410c5b101b6 0x196c37c84ed09e2 0x239c0b8882111c6))))) (q (q (q (q (w 0x326c04c82d2910b 0x350408a800f0522 0x26843a784431996 0xebc1d88a2113b6) (w 0xfb4442811b075a 0x23a43dc87b50892 0x21f443d83e30f0a 0xb5c154832f1ab2)) (q (w 0xc7c14e8161047e 0x2a5c69e835d0ece 0x23a616d88ea910b 0xe9c0ad83b113b5) (w 0x23ae1ae8767075e 0x21f41f780e30fd5 0x12ca071c32f1ab2 0x11ac45a83ef887a))) (q (q (w 0x5a44b480e30592 0xabc034806302d6 0x1ee422488eb04de 0x19c439087190e3e) (w 0x22146cf88e90cda 0x81c0fe82111a32 0x25d4434883b03ea 0x2a5c69e896b126e)) (q (w 0x196c37c40e392d2 0x1ed46bb852912c2 0x35447388210f72 0x5cc0ba887b0f0a) (w 0xb5c154832f1ab2 0x5ae54b8d3d06d2 0x14a437c8d9912a9 0x19c438c8d2b0f6a)))) (q (q (q (w 0x351c0b588830cda 0x25ac49b89751076 0x193c4b48a971a7a 0x16a43b98973158e) (w 0x320c1d88a1882d7 0x5cc08d87671276 0x1c646a4488580d6 0xebc2248b330f72)) (q (w 0x221411f82af04de 0x1ac2a681730236 0x34f4071864f02d6 0x36743b3835d064e) (w 0x25d4434883b0002 0x25a454b896b126e 0x16a43b98973158e 0x4a408f87ea81c7))) (q (q (w 0xcbc0b9887d02d7 0xc9e16b82a90492 0x1c846958cc71ae5 0x367c6a8866d0ce2) (w 0x252442c83b1a86 0x2ac062850d035e 0x1fac3f388151016 0x5cc0ba8129023e)) (q (w 0xb5c1548249064e 0x16bc3058607110a 0x206c41d86430c82 0x22841c48392835f) (w 0xa7c15488691076 0x5ac16b832f10fe 0xb5c124832f10fa 0x1be41f789548713))))))))) (q (q (q (q (q (q (q (q (w 0x245c46884b287df 0x356c1f784f10bbe 0xfbe1c882a502e2 0xfbc0b4838b055d) (w 0x1c8438c87b90f6a 0x23a4441866d0ce2 0x81c10883891b3e 0x25ac49b88691076)) (q (w 0x22844b48a971a0a 0x5a62d4877312ea 0x2f3c3da89571761 0x350c08f87191a56) (w 0x3634441866d0ce2 0x24dc41d8d47064e 0x25a454b8d0512d6 0xc9e3b989751142))) (q (q (w 0x25746c88d5519e1 0xa7c6a28d4b11aa 0x24dc4ba88691076 0x1dcc4b48a9712d6) (w 0xe2c59943898a02 0x47c1c482af110a 0x1ac2a681730252 0x6bc0b4864f064e)) (q (w 0x41b480e31a0a 0x25d4434883b1142 0x25a454b896b126e 0x16a43b98973158e) (w 0x5a62858d5081c7 0xb342eb8825020d 0x101424f844f15da 0x5d407a80d51a82)))) (q (q (q (w 0x8fc154824902e6 0x124c14e836902c2 0x1d3c19283210426 0x35ea0d7c6070b5e) (w 0x2bb4443844f12aa 0x367c33688830e32 0x25a454b896b126e 0x5a40d783278ee6)) (q (w 0x231c00085af0c0e 0x16a43b989751076 0x6be07183250642 0x35941c4c87512a1) (w 0x14362e8810687df 0x14a467887190f69 0x209446a850d15da 0x113c1f782cd10ea))) (q (q (w 0x3546a08405093e 0x9240b9817501ea 0xda40b0823f0552 0x25d441d88c7053a) (w 0xc84249896b126e 0x2b1c3278501064a 0x25a454b821312e6 0x2cca286c5a90ee6)) (q (w 0x5a61f78169089e 0x19b444187191835 0x2a5c4b5893702d2 0x19b20b4c77312d2) (w 0x1ed4227871907de 0x24dc0b485290f76 0x1dcc4b48a9712d6 0x234c25941698a02))))) (q (q (q (q (w 0x193c28681689017 0x2b1c000874f035e 0x84c2d4877312e6 0x38e07183250642) (w 0x5a622787850f71 0x288a071c0e3145d 0xe420d7c7c50fb2 0xcbc1ab887d02d6)) (q (w 0x132429b416b9ab2 0x28843e78a508993 0x36143b9450d835e 0x28646ba8a2e90ff) (w 0x233c48a85de910b 0x23a66b584b301ee 0x23ae43389710ee1 0x1c841ac8d6b0cdd))) (q (q (w 0x350c41d8d7302de 0x15bc38b49159b3e 0x256e26786989277 0x28ba5d4c6fd0d72) (w 0x196c0104bb19ae2 0x38e0718bb0998f 0x75a678c63313b1 0x2fa4226849f07d2)) (q (w 0xa0a1f4cd1d179e 0x112c5f44d459106 0x208407081709a8f 0x1e9433388e30af6) (w 0x21ec6ac83ed07ca 0x844321832f18c2 0x29d44ba883b0b9e 0x2a5c3be8d3b12d6)))) (q (q (q (w 0xb5c2d4877312d2 0x19042a68d528ccf 0x220404a832f018a 0x207c41288e7101e) (w 0x33b40838041198e 0x199c0b9817501aa 0x175416b82a90492 0x25d440d883b0bb2)) (q (w 0x2a5c3be8d3b1662 0x19062d4877312d2 0x10e425783b11415 0x346463084491432) (w 0xc7c2d481f50c86 0x4f42308c608ccf 0x221c40087f50c0e 0x196c141885710ba))) (q (q (w 0x34ac6ad866f05b6 0x5cc0ba80d519da 0x24dc434883b055e 0x2a5c3be8d3b12d6) (w 0x1dcc4ba8d4312d2 0x14a43da48218b52 0x1e9268cc6070c9e 0x31826a4c6db05b2)) (q (w 0x190c3338d5908be 0x1df469d85a90422 0x9dc1c58d7a8ccf 0x1ac15781731042) (w 0x221c43d8955065e 0x19043338d1910f2 0x17642e785d506d2 0x2b1c4ba88691076)))))) (q (q (q (q (q (w 0x25a454b8d3b12e6 0x25ac53a877d1a92 0x207a320c5a90ee6 0x5d406a810710f2) (w 0x199e154824902e6 0x1e84410c44f093d 0x3464333832715da 0x17541b486410426)) (q (w 0x20ec46385d90b9e 0x34ec4b98ac712ea 0x1df46a48969152e 0x16a43b9896b14ea) (w 0x237c26484f2864f 0x24c66b81290fee 0xbe417e82fb1b0e 0x191c321874702d6))) (q (q (w 0x173c2ea831f0422 0x25a459889751142 0xb5c2d48773064e 0x21e20b5c249053e) (w 0x33d2264c0c50a9a 0x2fb43d246418f36 0x199e6788a168c8f 0x191a3a3c35d1a2d)) (q (w 0xd6c21384b30c82 0x254264832f0596 0x23444078881115a 0x208c09480410af6) (w 0x41c676881f104a 0x5ac0b9817501aa 0x20ec2e785d506d2 0x25a453a89751036)))) (q (q (q (w 0x17643b9896b126e 0x92415482d70b52 0x5ae21f8d6e812b 0x1f0c2d086971455) (w 0x5ac6a087290e5a 0x282c1ae83af1392 0xfb4320432f9462 0x1fc4205849f0c8e)) (q (w 0x15ec46885d50966 0x354083881f104a 0x84c190817302ea 0xb5c1548249012a) (w 0x20ec46385cf06d2 0x24dc4b48a7512ea 0x16a42ec877312d6 0xd6e06a8cec812b))) (q (q (w 0xfa41f6c52b0c9d 0x1fdc66784f30c12 0x8644d144c98426 0xcbc01681c713ba) (w 0x1d7c4e48a0b02d6 0x1642cc416b9462 0x191e01a800e865f 0x5ac34bc115001d)) (q (w 0x127c22483af065e 0x272424983e30816 0x28c43af8a0b06ba 0x127c3d0867082d7) (w 0x22d446584730966 0x1f923cdc8010fe2 0x1e6431e816b0c66 0x25820b5c9dd0926))))) (q (q (q (q (w 0x1e040b5880f8cb6 0x38406f811d0f36 0xa740b084c901a6 0x231c4b485cf0baa) (w 0x25cc563884b1076 0x25ac49b85cd0bb2 0x1dcc4ba82131a86 0x4f2264c11b0b52)) (q (w 0x217440087f5089a 0x1e84141849f10ae 0xabc33786710cb6 0x132400180691a56) (w 0x24dc434883b118e 0x25d41098d4312d6 0x5aa264c5a90ee6 0x17543cd89dd02b6))) (q (q (w 0x127a0b5c5cd0bb2 0x74a411c40b089a 0x2bb4304864f0a56 0x1e0440741d39046) (w 0x282c0e9879b02d6 0x34c06d80d901ae 0x5cc0b7806919da 0xa741b481610992)) (q (w 0x231c4b485cf0baa 0x25cc563884b1076 0x350c4b589370bb2 0x16a43b989750426) (w 0x1c84225838c82d7 0x5d43378873054a 0xc841ad8d690fe6 0x127a152c11f064a)))) (q (q (q (w 0xabc338838b0f42 0x245415280691a56 0xc841928d4302d6 0xc7c1b482130656) (w 0x20ec45088c70baa 0x24dc193897510d2 0x16a42ec877312d6 0x25600080e3012a)) (q (w 0x27220b5c2fb1b2d 0x2546c542a58872 0x28a400080e3064e 0x2560318c108003) (w 0x349a071c01b055d 0x73c23942fb85b6 0x4741f443278c0e 0x34b41248d1908e6))) (q (q (w 0x22d4193864f0a56 0x2bb43f888011196 0x25ac49b884b1076 0x25cc5638969152e) (w 0x129425183e510d2 0x16a43b98975118e 0xfa639d8a92864f 0xfa4264c6fd0f85)) (q (w 0xd741d7832f0532 0xfa63af86331416 0x115c4ee879b9462 0x46c19382f508b2) (w 0x231c2518449053a 0xc9e2d4877312ea 0x74c45a8d1908e5 0x212c4638aed1002))))))) (q (q (q (q (q (q (w 0x2b1c4b48a9712ea 0x1e6a0e9c77312e6 0x116422b89dd02b6 0x282c06b81d305ea) (w 0x5bc034806319da 0xa741b4832702e6 0x128c1f284491076 0x25d446384a50836)) (q (w 0x1e843cf85a90ee6 0x12942ea85cf0bb2 0x16a43b98975118e 0xab46a18d4483a7) (w 0x200442d824305c2 0xc9e43488b5116e 0x222c36f8cf31a31 0x252421585d10bae))) (q (q (w 0x1fc443988a91196 0x25a454b896b126e 0xc9c2398973158e 0x231c25184a507ca) (w 0xc9e2d4877312ea 0x34b4141885f11a9 0x367c6a1879b9106 0xc9c12182e1055a)) (q (w 0x231c252896b126e 0x16a43b9897510d2 0x92403482b2864f 0x10ac07b8480901f) (w 0x1fc443988a90fe6 0xab46cf879a81ef 0x347407b824305c2 0x25ac49b883b064e)))) (q (q (q (w 0x231c25284a307ca 0x1dcc4ba8869101e 0x366c32740f78b52 0x186c32743278b5e) (w 0xc9c2ef84ed0a02 0x22c446b88ed11ee 0x120621588a9115e 0x231c25184591761)) (q (w 0x3dc2d4877312ea 0xe4207bc36903a6 0xd6408f81d38542 0x21cc46587f31a5a) (w 0x1e8420d880f0fe2 0xc9c474479b8baa 0xe2c21e816f11e2 0xab43388d9f1a5a))) (q (q (w 0x254407824305c2 0xc9c6018480864f 0x1154229806b0f36 0x3dc04a8cc508a2) (w 0x24dc41d88a106d2 0x21a44b98ac712d6 0x231c25284a307ca 0x42d4877312ea)) (q (w 0x5d4021835a81ef 0xdea193c2b102e6 0xab407a823f054a 0xe9c08d826f02de) (w 0xa961d8835d0e8e 0x2774518860b18c1 0xa9466d844908fa 0x21a450c8a0b0ece))))) (q (q (q (q (w 0x17643b989751076 0x1d3c51742a58b52 0x10f63b3874686b7 0x282a23eca191416) (w 0x21fc0b74481910a 0x1204412c0f50f37 0x11f62d4847d0236 0x312a240c8eb0561)) (q (w 0x1dcc4ba883b10d2 0x220666e82b290b7 0x11f423c842d10b5 0xa9450c835b0b52) (w 0x3dc00082a51b3a 0x1d7c37e86a0854b 0x139428c84bc88fb 0x1ae426781c71a1a))) (q (q (w 0x28ac117856f069a 0xd641c882771346 0xda40b780f519da 0x13ea117c439012a) (w 0x64c04d88e50a46 0x10e40e081c71346 0xd3463d485b8436 0x4544d1800f0ade)) (q (w 0x2f3c10d8ccb10b6 0x8bc092811f13ba 0x17445089c9012a 0x203c1938a1900d6) (w 0x1dc44ba883b10d2 0x360a117c5cd06d2 0x1764117485b9996 0x8be2d485d50b9e)))) (q (q (q (w 0x2864441c7d9145d 0x4152822f110b 0x3d46b040f781ee 0x33a117c1750566) (w 0x15bc1a68d0d10b6 0x3a152c9c91346 0x332c4d1807300fe 0x35344ee82a51392)) (q (w 0x8440fe820703ea 0x2c9c3b940f781ee 0x56c1d742a5894a 0x22b60ad89dc90b7) (w 0x58441d8869045d 0x47c505422f853a 0x109466f48b18fd6 0x17fc0358d290562))) (q (q (w 0x2f3c47988e50aa2 0x21a441d809519f2 0x1944325852712ea 0x29d46998973158e) (w 0x232e2d4877312d6 0x1ee2061c0ab0185 0xfa44ee48d18c0e 0xdec45683de87d3)) (q (w 0xfa408d816f01ea 0xbfc156823f1462 0x200417a845908a2 0x3604202841b0892) (w 0xa740b082a50946 0x25d4434883b118e 0x16a43b9896b14ea 0x154447880011432)))))) (q (q (q (q (q (w 0x25ac49b8a7510da 0x2b1c328864b0a4e 0x16a407b877312e6 0x115c25143e980d6) (w 0x1ac40683e8915b 0x1944436864b0a4e 0x24dc53a8973158e 0x3dc2d4877312d6)) (q (w 0x2fa4415813c87d3 0x128c6c08cc505fe 0x21a41588043118e 0x20ec0b9817501aa) (w 0x25ac53a89751432 0x17fc69f480d8ee6 0x354121880d0c16 0x20ec0b981750566))) (q (q (w 0x149c4ba8869101e 0x2b1c328886d0c96 0x25ac49b8a7512e6 0x41f485a90ee6) (w 0x13fc46643e981ee 0xbfc67d480d9b1e 0x25ac49b82ad0ce2 0x20ae1f2897510d2)) (q (w 0x366c30d845919d1 0x22a445788d711da 0x149c41582430856 0x300c14148af87ca) (w 0xbfc5f4865b10b2 0x128c43482ad0cde 0x204447c48cd918e 0x24628280910aa2)))) (q (q (q (w 0x16e40c680071081 0x5bc04881b101ba 0x233411f8d4101ea 0x1ac40688af0832) (w 0x10141f2822f00c6 0xda40b082a50946 0x211441d88c7053a 0x21a4407896b126e)) (q (w 0x1944325852712ea 0x16a43b98973158e 0x2332048ca1906b6 0x8fc338882b05c2) (w 0x1ac07a880d1a82 0x10140e7822f02de 0x58415284a3089a 0x24dc463829d06d2))) (q (q (w 0x149c434880f12d6 0x25d441d8d1d06b6 0x24450c85a90ee6 0x2b1c32586510002) (w 0x3dc2d4877312e6 0x1dfc30d409187d2 0xa0a06ecc570f4e 0x1fac16583e519ae)) (q (w 0x19bc36d865b084e 0x203c49b82ad1966 0x3344238418d9156 0x17f41c989c5066a) (w 0x27720d8c8871162 0xf940d841cf99b6 0x90c150842707c6 0x203c4508369031a))))) (q (q (q (q (w 0x25ac249897510d2 0x1ac03185a90ee6 0x133c23e418d9156 0x284c3db8c710d72) (w 0xc0c138879d0cb2 0x19bc13782ff04e6 0x6c649b82ad1966 0x232c2368ce1110d)) (q (w 0x2b1c32586510a4e 0x8be2d4877312e6 0xc2437b8ce110f1 0x6c41508c95045e) (w 0x63469984251002 0x29c26280dd039e 0x215446488d711ce 0x23c447788b31026))) (q (q (w 0x18c035880d0aa2 0x25a454b8b31164a 0x149c4ba8869101e 0x194443684930c96) (w 0x24dc53a8973158e 0x29e2d4877312d6 0x30a06ec369064d 0x23c409e855104e2)) (q (w 0x6b43f588151052 0x10c06a80dd1a52 0x29c0b981750562 0x21a4407881b1076) (w 0x21b4325852712ea 0x29d44b98ac70ca2 0x16a43b9896b126e 0x30e0358d5c814f)))) (q (q (q (w 0x30c0b9811d1a7d 0x21b4053860b0bfe 0x25ac53a89371076 0x149c4ba8869101e) (w 0x25cc56386510c96 0x1432053c5a90ee6 0x154447888870bfa 0x32e448f40c38a4e)) (q (w 0xe441c68165023e 0x19ac33887210542 0x16a406184ef0a06 0x203403189371142) (w 0x21a4407852700d6 0x30c3ec8a148187 0x25d40e7896b0926 0x1eda061c5a90ee6))) (q (q (w 0x124c286418d8f0a 0x25746be8be8835b 0x5d406a8cd3179e 0x9dc13881ad02e6) (w 0x2a5c0e78a0b198a 0x10c40780dd12d2 0x90c41d82b102e6 0x1dcc4ba88690566)) (q (w 0x30e29385a90186 0x29c061860b0a19 0x25cc56386510c96 0x24424985a90ee6) (w 0x19ba000c0f70002 0x353400040918cb2 0x2c42ae80cc814f 0x3760fe89dc8187)))))))) (q (q (q (q (q (q (q (w 0x3de0fa834d1a6d 0x27220d6c2111345 0x81c06e81ad01ee 0x65148001014e) (w 0x29e445894f0db9 0x28a206ec95d0df1 0x269a000c0010d5a 0x102c41040f78ade)) (q (w 0xc841928872835b 0x73e22c84a28363 0x8be38082930d35 0x11ca000c0011449) (w 0x1cfc34c42cb916e 0x1ae426786fd0b42 0x128c43282b08613 0xcd639c87c2864f))) (q (q (w 0x11f4184869918ca 0xc2626787630dfa 0x1d9c268815d0b39 0x60008a2c87c7) (w 0x127a1f4c16915d9 0x30540ba44279186 0x11c63c787ac88db 0x29c454b8bfd071d)) (q (w 0x11f625188bf08e7 0x1ee2277c93f0561 0x1ae41844505952e 0x1e8c49c866a8613) (w 0x1a3a286c6d909fe 0x196c3548cbf0a5e 0x237c26245ff84ee 0x46c25f85988c37)))) (q (q (q (w 0x1bde26784e88ce3 0x20362aa856109f5 0x1fa63f48b8b14e5 0x2ef2408c3f9186d) (w 0x11b4251481396f6 0x20563be8a7688db 0x10745e048218c16 0x2f2424f48298bb2)) (q (w 0x181c2fe888a9057 0x181c2fe88e49083 0x21565748860908b 0x2196518863313b9) (w 0x13ea436c6ef0f75 0x13bc34748ab8c62 0x13be354865b04ee 0x1942457c15b157d))) (q (q (w 0x176432548b18a9e 0xd0c19b82d29167 0x168439f869e916f 0x232e26584fa9193) (w 0x23363be84551051 0x246ac3390199 0x14ac52e48d796fa 0x19341ab86d90db6)) (q (w 0x2b1c1c781d90f46 0x2644450884b14ea 0x298c1388993131a 0x494305877d0fd2) (w 0xa9c624452b88ce 0x128c27086590f42 0x2864267869f093e 0x263451588c7126e))))) (q (q (q (q (w 0x14ac13782771326 0x119c30587e914c6 0x282c5148bcd145e 0xedc3ac87d111ae) (w 0x14ae00089dd0eee 0x235e45f8a71071d 0x158c473c4b709d5 0x23ae3e5800091d3)) (q (w 0x1662476caad0949 0x18c42cb48ef899e 0xd7c1c148f38996 0x2c3425e84e691f3) (w 0x41db8a0a922b 0x11ce22a8472923f 0x24e62b7807f09d1 0x1a7c34c8315052d))) (q (q (w 0x3c49c89a2927f 0xce45f781bc94bb 0x13ec10c8d0d0326 0xcc017856f1392) (w 0x15bc03f84eb096e 0x23e41694a939346 0x2bc1a2803517e2 0x25c06480d109d6)) (q (w 0x33dc2b7807f022a 0x3a47cc9a1138e 0x297652e84cb1526 0x297652e8ccb1391) (w 0x2972474c07f11d1 0x1cc5864a5d8eee 0x13a2549c9a309f6 0x2a4a574c0730ade)))) (q (q (q (w 0x2c542cc857d0c62 0x2a4e3ac84d102b2 0x286451788cd1461 0x247c5498a5d0fa2) (w 0x43bb852b11d6 0x23e04789148a57 0x2336274802909c1 0x16642be863b0aaa)) (q (w 0x23c005815f0b3a 0xcac2778a2a91d7 0x9dc3f444ef80d6 0x276c5108a23143e) (w 0x13be25f84cf09de 0x155452ec4bd09c1 0x16642be863b09ea 0x2448a804b0b3a))) (q (q (w 0x1f2c51484ef11d6 0xa7431e81610fa2 0xedc48f80bd0eb2 0x13be29580010eee) (w 0xc9a23ec45508f9 0x28ac22a82770d52 0x15f427d43279462 0x13ec2be859691d7)) (q (w 0x23342aa85611a02 0x2f414e8161011e 0xcac1938a28811f 0x1a7c05eca1900d6) (w 0x2c5448a873f009a 0x2f2047c08f0012 0x1d643e5808f099e 0x1ddc29584ef123e)))))) (q (q (q (q (q (w 0x1b3c3bc408f8002 0x1d643a5808f017b 0x32bc1bf408f8002 0x13be54b87b6864f) (w 0x14ae268815d0b31 0x1ed23bbc57f001d 0x193248fc64b156a 0x1df43da464d8a96)) (q (w 0x43ef808e9527 0x2ad61ae88ae811f 0x268449c8ae9001d 0x23e400749399996) (w 0x332c3a5893909a2 0x81c60489db0d9e 0x1f7c10881fd0426 0x71a000c001011e))) (q (q (w 0x2bc066408f8136 0x122462948f98672 0x60008a249273 0x128a456c3231159) (w 0x35c0c549a18126 0x2dee692864e8317 0xe325d8c0470989 0xe425e0c45104f6)) (q (w 0x1fcc1a08bc984fa 0x1a2a5e6c87317d2 0x2dec5f6c5290a4a 0x2fc6495864a96f7) (w 0x8e06780230199 0x165a5fec3290949 0xb7c1284c038c52 0x2ea63af8ba89813)))) (q (q (q (w 0x1a32608c1251831 0x1dec38c87c30dde 0x25a453a8b310f4e 0x315260ac76b12d6) (w 0x2c943b54c198e36 0x1a6a61bc64b1252 0x1d543d78699155e 0x2abe20b87a48eab)) (q (w 0x17ce2fb84f70be5 0x2e22fbcac712e5 0x2e60f681eb062e 0x292624c4f90c3e) (w 0xb9c015851d0376 0x60a0ddc0c9019e 0x1ee2173c0830226 0x1d9463b451d8bf2))) (q (q (w 0x314e0a7817c9897 0x19da62ac04d18cd 0x1c6c2c84c678dc6 0x192c559859098e3) (w 0x31de0a7859a9567 0x29843be8b971319 0x60a5cbc5d90846 0x32be0878c7b80f6)) (q (w 0x32e60a78b350b39 0x602662c6c9189d 0x12c0c14cd1828a 0x2640684cd382fa) (w 0x1b94132867499bb 0x1a641ea869a99bf 0x80c302864e87ab 0x33ce32f867499e3))))) (q (q (q (q (w 0x33d6358865f17a1 0x31e057830b018d 0x3002640c3191901 0x327e1ae875b193e) (w 0x192a67bc0550531 0x197c1ea4ba7974e 0x14da67cc7570d62 0x241c34545358a6a)) (q (w 0x133c27045378b2a 0x182c66d89d6920f 0x2eb2481c9fb1206 0x2e424fdca6d1662) (w 0x45463f4b91887e 0x17ec2ba8ab2975b 0xbec2524cfb8b9e 0x2aac3db42fb8836))) (q (q (w 0x4b42c94d018efa 0x316662c876e9a2f 0x1dbc68eca7112d1 0x349e1a88d25871e) (w 0x34a63a4865f0e89 0x5ba695c2070ca1 0x11545444d2d8426 0x25a43b74d378c06)) (q (w 0x1db4237866a9a7f 0x13263ae84c89a83 0x1c0c6a1c4cd0d31 0x2d40f84d458eba) (w 0x43c03d817a816b 0x2ac63108ab09a93 0xf6a6a5c76312b5 0x35360bd817d011a)))) (q (q (q (w 0x1db26a8c22102f9 0x5fa6a9c93712d6 0x1d8c5674d55811a 0x97c1e2837a959f) (w 0x354e6a9866e9ab7 0x233205ac6270169 0x29726afc4cf0ad6 0xf5c5694a5d919a)) (q (w 0x3586401893c95a7 0x2d726b2c4cb0b39 0xf3c1bf4d6f843e 0x34861a88d209ae7) (w 0x192a6bac8d7093d 0xcac2514d7b8406 0x133c35e8b0c9afb 0x35ce3a58d729b07))) (q (q (w 0x348256bc77d15ad 0x15c2cd4d2188ce 0x80c2514d8b8b2e 0x212444f4d8d88a6) (w 0x166429d88ea9093 0x1d642748b0d0b3a 0x19d244fc04d00aa 0x227c34f48eb8dc2)) (q (w 0x363e02a859c913f 0x2b5a2b2c56509f5 0xd441b74d918c06 0x366620a836e9b2f) (w 0x5fa692c71d1a49 0x12ba256c17b095a 0x1344586447788ee 0x36763188ad49b37))))))) (q (q (q (q (q (q (w 0xe3a6d0c1fd0c95 0x127a424c1d51092 0x189456a4da3840a 0x369e2af86569b4b) (w 0x36a62af84b509c5 0x114c6d5c1fb093d 0x2a7c59684fa9b5b 0x36be353876a965b)) (q (w 0x12926d8c6ad0ee1 0x20c4984c999932 0x13446d48b2c9b67 0x19e26d4c077029a) (w 0x189c32b4db58cbe 0x36e602e817a9b6f 0x1a826ddc4550939 0xe3a6dec763099e))) (q (q (w 0x1de26dfc35108aa 0x15fc5674dc18d7e 0x1d6444f893e9b87 0x197c44fc6bd099e) (w 0x371e046892c9b8b 0x37262b4809b01a1 0x138a6e5c20d093d 0x5342cc80770a76)) (q (w 0x373e03b817a9b9b 0x313a6e8c6050c95 0x15f42cd4dd38786 0x375e2b584ea9bab) (w 0x52c6ecc0770301 0x37763b383ae9bb7 0x26026efc3030df5 0xa341d54de1882a)))) (q (q (q (w 0xa4019817e9bc7 0x1340278cb88053 0xcac4bc404f8ece 0x379e27b863a9bcb) (w 0x195a237c46f0ee5 0x1b246e94de98bf2 0x1d441c04deb8eb6 0x2340c04ded86ba)) (q (w 0x371e6e3817e9bdf 0x3ca141c8590505 0x30326f8c581032e 0x12341d74c0d8ec2) (w 0x105c24f4df38ec2 0x37de54783909beb 0x2f1c5f784871985 0xd1419c8cc385a6))) (q (q (w 0x42c089800e9bf3 0x166c26b87769bf7 0x2e323bbc7630b32 0x1df45bc8b650c86) (w 0x1d941d34dfd88aa 0x38063ae86989bff 0x380e28585af09e5 0x1a825d7c765175d)) (q (w 0x2bb2702c6fd0eba 0x9a2703c45f08ca 0xc0c13f4e09806a 0x325a705c68b0d1e) (w 0x80c4cc4c978aae 0x84c4d84e0d842a 0xb4c21a84709363 0x6761fd819c88e3))))) (q (q (q (q (w 0xe3a707c5530ac9 0x29b4538812d151e 0x384e1fa82d29c23 0x380a70ac5a30c95) (w 0xdbc3d2801b0fee 0x2da701c36d0f4e 0xeec1d28051028e 0x24741b7405180a6)) (q (w 0x1d7c2be8c02816f 0x2c1e0a28b06923b 0x2d663be842316b1 0x1662601c4210f4d) (w 0x34241294e17829e 0x2fa43f98851026e 0xb7c3d44e1990e6 0x29d4589842106da))) (q (q (w 0xe4402385929c37 0x25d44b488a114da 0x180c59f4e1d826e 0x2aac5334e1f88aa) (w 0x169c22d8c590b22 0x107453b4c598c2a 0x12fc2ca4e218bb2 0x389617282ba9c47)) (q (w 0x11b6035832b08d9 0x6e606781b90195 0x25ea577c15d15dd 0x3ca713c41d03ee) (w 0x36140ba4e298e5a 0x31660938c589c57 0x30fa716c1f7093d 0x133c6394c3f8526)))) (q (q (q (w 0x38be46d895698e7 0x2ea2568cad10b21 0x1ac0ba4e318cbe 0x13e02781809c67) (w 0x38d63b88d1d0721 0x1dba71bcd1d0ed9 0x168c3b74e398b52 0x97c3668c6a9c77)) (q (w 0x256e32f895a98d7 0xaf271ec8891149 0x2e2c3db4e3f84ae 0x1f0c39d85a09c83) (w 0x1df430187b49c87 0x391e36e87a49c8b 0x1dba724c22108ed 0x1bf43aa4e4b8b4e))) (q (q (w 0x1d6c1e087788eab 0x25d4401836c9c9b 0x374e3ad8dd29c9f 0x192a728c45b093d) (w 0x14042ef4e538c06 0x180c1098e149cab 0x149438d8b9c9caf 0x1d9461f4e599a32)) (q (w 0x1d5635b8754987f 0x23f6396872f11f9 0x370a44bc149112d 0x393c3b74e5b8286) (w 0x8c42b68d0c9c9f 0x327e1db8c9e9cbb 0x321264ac6a71929 0x1a9c6634e5f8d4e)))))) (q (q (q (q (q (w 0xf563ab83d4998f 0x2e4249cc7651271 0x1d5c6944b918ea2 0x2bbe3b38aee9a53) (w 0x22b265cc7671971 0x1d4463548ad83fe 0x9b6004826c98d7 0x1432414c20d1051)) (q (w 0x83c236450d8a02 0x1a7439986a088db 0x1a863548cbe8d3b 0x2452136c07904d9) (w 0x291a65fc4e70066 0x30c2523c6ab0d5a 0x14640e14c3181ca 0x196c5d24e618a2a))) (q (q (w 0x3f607e8d02974b 0x11be353846f1749 0x22524afc95f0ee1 0xbe41f280d50042) (w 0xe44156837106da 0x228443488031746 0xdb2681c27706a2 0x200c68182ad05b2)) (q (w 0x340e13b835110d2 0x24c18388550559 0x215635082770d52 0x7401080d50fe5) (w 0x29c41b8866f0722 0x218c4308b13126e 0x1aa4123865b06a2 0x4c1b84e6384ee)))) (q (q (q (w 0x340e1a888031a06 0x19b400b85090965 0xabc681893d0cde 0x1aa443988d31cc6) (w 0xd4442a865b04ee 0x15e43924855848e 0x233c25945798f0e 0x1e1e284872591ca)) (q (w 0x21543c385791ad1 0x19bc336850905b6 0xab42ff8d03127a 0x1aa434782af007e) (w 0xdc22bcc65b04ee 0x18c1574787849e 0x23d44a748cf84f2 0x29c45368df69ad3))) (q (q (w 0x15dc09085929bef 0xdc46b0866e9cc7 0xf941f3838c9ac3 0x2fae5f5868c9ccb) (w 0x5c2733c2fd05f2 0x1d843a24e69825a 0xf413f478b8f16 0x39b609085909cd7)) (q (w 0x39be3b585f70ca1 0x39c600680090231 0x39ce09883590721 0x31ea73ac84d04a9) (w 0x42c0be4c7b8226 0x181451e4e778286 0x180c4f54a3d8c16 0x2cfa51eca3d13be))))) (q (q (q (w 0x39e609a861508ce 0x317273dc13f001d 0x82c4e04c5d8b46 0x8044cb4e7d9332) (w 0x378a73ece7d03f2 0x39fe3978727077e 0x37f61a884171bf9 0x2292740c5eb0f59)) (q (w 0x260c3b745b58b6a 0x2ff61078bfc914b 0x11541a888d70939 0xc5c1778e1291af) (w 0x7b418281bf0382 0xe34021813a85df 0x1541974305871e 0xcbe554876c862f))) (q (w 0x2c31281530eed 0x1d8c2678c2e9c27 0x119c09a8392985f 0x1e0c30687b49d07) (w 0x49c30785909d0b 0x3a1e69287b68c1f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,220453289377796),(16,13208337187768711176199),(17,7674638256168252850309),(20,887310291930628229),(22,125355601207437),(39,64986552030352146263359623),(40,62266801009150399167463567),(41,113260906021007),(62,70124486732194071404748933),(71,66498484090639526938181777),(72,13135104154777997049892),(73,13208337187768912715823),(74,84628054247701536751951879),(83,4021840617514677665836),(90,68009715161149554038136982),(91,762589200042650530362150666244),(92,549707643026093256057979797638),(94,136905708437688),(97,7637744768021773295756),(99,52896666541324006669254792),(110,1837529677708247086),(113,89464347758918367367462917),(115,57429880105953286979477646),(123,125358352138256),(126,1823973793681547270),(180,1720444882952659003),(181,3189390417520020448685580660267959151621275666),(197,10404369013426366930965),(198,1720444884026376251),(206,981889732597473426),(214,11806488233050628382752),(215,16979574848),(216,1819489987478298665),(220,62870636581021727692275848),(221,66800826099900788803485832),(231,11806488200064138600480),(233,93693780387184392930508809),(279,9076843046387410460847),(310,8523422683936004055175),(321,14647174191377277050886),(338,36573843362462369485029408),(357,120897230824728158263427102),(358,220455974060076),(371,828761847977156741),(375,4503239673990855957787666187206804),(381,114859759342597481028755488),(384,1396146124410445839),(386,6288235297788053268561628361850898),(388,1148544913472413864),(395,122060220457095),(397,131401304367238),(398,71937838568131166416920721),(403,9002857885867424759941),(407,25703686248),(410,9408947493957323702462),(416,1787959290313760772),(429,16443154556),(445,846777897163456660),(450,828761848849604741),(452,200664764760108),(466,855785096552431766),(470,9076653869361651949718),(490,9187550532977523703905),(497,118211594346631),(500,7748194933777994114737284432904236),(502,106389051217824415813468175),(503,37480722140567033904218156),(505,130870721258093759498174490),(507,9298023808193998979227),(511,9076897086833086128283),(531,1891547581784752160),(534,106115557138606),(535,106115557081245),(538,139100905914525),(542,7932969250889076744342),(547,9408947493956987871391),(566,26598766387497142648471569),(567,36573806527533662142373929),(568,76473561164703735578198173),(569,15237582613718174720022),(571,58337607600936672474431647),(574,38386863053414549262958614),(575,7121271962204766388360),(576,36573843362453022361042952),(592,14130498728526183006240),(598,869278850789572744),(612,1148555359436914878),(631,1860056473280561214),(633,224306412503116),(642,1860056473280430142),(646,37783433336941040001228877),(654,1720497661725851710),(661,122060220588167),(666,562209947727087625842204203496954823041094),(667,2231322579063310946033274303594518),(690,123709689569486),(700,59488956659663841706005026728650768388),(701,1751949738842415122),(716,122060220711062),(719,140202162249863),(730,1801492083522560018),(733,126941712488478997090025498),(735,74357940935342691024781490),(761,138553499295900),(763,3088737),(767,13208332683068297371689),(775,103366515280836811043364889),(781,1837515932202229766),(795,9371954918370892693659),(799,192970331111500),(800,1022576255403432186992226877477),(803,108312969494662),(806,12987449133546267705376),(814,224307217989731),(818,11437229051170506792998),(819,8228216230858358964254),(824,122060219670551),(827,1062977070777794724),(830,421971238504781358268365899946335844483076),(841,1400652473018236948),(842,19647332212727234408218646),(843,815237854217257094),(846,1071984270166769830),(848,13208364209366676987945),(891,1044962121573073032),(898,1148549312122667180),(914,405366852517666820),(931,9076667383459068944534),(938,140204444541154),(954,1121499673590669476),(955,1040453574142902404),(963,11363649242107861958661),(964,15053110685878018850874),(965,77078356151936474907336882),(969,11806208974137992675345),(973,36573843362444225194147860),(1011,213856219611140),(1012,38388006895662306659917849),(1013,216055242866692),(1014,37781330218940160975093792),(1015,62870636653085369849487502),(1016,213858904293420),(1017,222652312633348),(1018,3318039),(1019,224851335888900),(1020,7748447747163028619411),(1021,15385147558008749203476),(1022,1711436584052031539),(1023,9187586568371679191193),(1024,216057927548972),(1025,3547445),(1026,240188780625143531241661005846),(1027,3252489),(1028,3318025),(1029,222656205463556),(1030,1786065),(1031,89464348029139843910148101),(1032,75869098218849482701185192),(1033,38388006873149807692054560),(1034,314474552489441286234153910304),(1035,3318031),(1036,3350799),(1037,3547409),(1038,128452426897000134244352014),(1040,314474552489432276833996636191),(1041,11806479192865621934111),(1042,45036951361133516375138326),(1043,3318037),(1044,4612235510912603635741),(1045,37783433354935644885319712),(1047,16980549684),(1048,3350807),(1051,9076653869361651695667),(1052,3514649),(1053,3547417),(1054,3219739),(1056,1824027674583752780),(1057,3318043),(1058,1783495277937418316),(1059,3383583),(1060,232751467765222564116929134614),(1061,3547423),(1063,3219749),(1064,3252517),(1066,886396201694690895436865437737),(1068,3252519),(1069,74356870862035935812698271),(1071,3350823),(1074,122609975935006),(1075,3481897),(1076,3547433),(1077,14646976032994075500562),(1078,1720506457818644542),(1079,7674624745369370738828),(1080,124826092160020613624643610),(1081,222105241501740),(1082,224854020571180),(1083,126035017979635242799349786),(1084,213861052039244),(1087,154489504727128),(1088,13909313432329279275016),(1089,1581180),(1090,1015872),(1091,216060075294796),(1092,220458121805900),(1093,222657145061452),(1095,7084252354570109820981),(1096,3449141),(1098,2140029502323630850052),(1099,7932928701448255119508),(1101,12618126940854452674630),(1103,9187519004480523124904),(1104,3547447),(1105,1787978535861379090),(1106,4612235524108555321404),(1107,1837518131762454546),(1109,1004422578101125279),(1110,1441187618040832017),(1111,9408807852679108116639),(1112,106389051208817216424509457),(1113,106390084249006641569333277),(1115,12953534641),(1117,3350847),(1118,1121499673590669445),(1123,3547457),(1124,609136625549340423124380074134),(1125,119861197504711),(1126,127557309087877),(1127,89464348038143194538647559),(1128,14093884496543492988990),(1129,3318085),(1130,7674633752568625479820),(1131,38385793119740276307787798),(1133,3252551),(1134,3318087),(1136,218259904036963),(1137,1878068121400131634),(1138,217709342736460),(1139,1044949476517675141),(1140,127557107327109),(1141,9335151507164830122148),(1142,1715907196182986784),(1143,127008492937366),(1145,1108003719927685279),(1146,3318097),(1147,3318109),(1148,7674633752569565028492),(1149,8523251547150365327510),(1150,74055192922045030581207193),(1151,4464580475937112850464),(1152,126034354072493372836585513),(1153,628931877380093160382171701288),(1154,1121531562716209305),(1155,1044962121573073092),(1156,3514711),(1159,38387859353240412604334111),(1161,127008693756039),(1162,1044960471164190852),(1164,1134992872366907445),(1166,140202431144134),(1167,314473646274705433077383626784),(1169,762589200042650530363560067078),(1170,11437274089915827929119),(1173,23690420312),(1174,604183654732200676539210301577),(1176,125909181988997),(1177,11437373174605322534943),(1179,3416421),(1180,8523224525002509770911),(1181,1071986469256954001),(1183,609136625549358428175966994566),(1185,3449191),(1186,3481959),(1189,8560329705973257527462),(1193,1724912745834758166),(1196,4686035992508094652447),(1197,9076870068535266418903),(1199,36573843362459620236214292),(1200,1860053722890649650),(1201,4464580473187998277652),(1202,9408668240540568223894),(1203,1697892797807820832),(1206,3121529),(1207,1099005867797004493),(1211,4464508418343209238560),(1212,36573843258872980180303901),(1213,4464580475937247166496),(1215,63475173286816934754680979),(1216,38387859353240413409640479),(1217,1697925787183448124),(1220,3137845),(1221,123708347064456),(1232,7261894951168312449307894763348000),(1240,711652310518341665),(1273,455608181404255965171851526174),(1276,1121531562715979828),(1277,1022571721747150195846537592854),(1282,19647332235247982129479712),(1310,1144031963700273247),(1315,1035953266741813289),(1321,11806208974138932199455),(1322,11806208974138932191261),(1323,103366958043227526810714191),(1324,123159664599129),(1325,689131017068421254),(1326,1044960471835836614),(1327,6936804533563372576901),(1328,1720444885033271358),(1329,14093884498192558907423),(1330,6383316631413488566420),(1331,1720444882952806462),(1332,10268852361),(1333,12618009843414641926169),(1334,3383639),(1335,886458763716739087168616841238),(1336,3383607),(1337,14093884498192760234015),(1338,3416445),(1339,309521885637935054162676383776),(1340,309521886043776935682948923424),(1341,309521885785522518650746675232),(1342,7564052382712138514580),(1343,8302025743298779676831),(1344,1071984270166614182),(1345,10367493556174091599894),(1346,1396183508611162134),(1347,115463853326531619990200342),(1348,12655038443398636167190),(1349,1013432525530955935),(1350,123710025072799),(1351,12617996333166656643094),(1352,1396149973036736534),(1353,1720444885033402462),(1354,1148536116573626521),(1355,3383679),(1356,3137917),(1357,56826191963905616159858828),(1358,87421443301508),(1359,123709488226454),(1360,11363464594523139842073),(1361,15905816676),(1362,8301863582922177691784),(1363,13208364209916567396422),(1364,3137913),(1365,25703686232),(1366,3121473),(1367,14020088513050138124341),(1368,8302025743298712887456),(1369,240188780772721991280060792854),(1370,9408807852679108141215),(1371,106389936675054051826204704),(1372,1148522920823586975),(1373,2287643992259098345492),(1374,9408668240539762811030),(1375,9408668240540568117398),(1376,9335151507164830122180),(1377,9003074083391570215081),(1378,3137895),(1379,3514721),(1380,2629941),(1381,15827743316089871400992),(1382,74357940935341590908985522),(1383,127008023134358),(1384,945889557857576023181557948438),(1385,1121531563521417369),(1386,122060220391559),(1387,14093884498192558989367),(1388,3137857),(1389,7121168378863580069916),(1390,118476722705714804257079302),(1391,2629943),(1392,57429843203460139597349006),(1393,127557107744904),(1394,9113790554088039424148),(1395,118477903297335521668382726),(1396,127556637565063),(1397,1387138925356941332),(1398,3320765255823988736044),(1399,7932928714643804070023),(1400,9002857885867424587923),(1401,118210855846020),(1402,6936804533563641110676),(1403,9187523502030755905671),(1404,3088693),(1405,4464508412845046923284),(1406,9408695262688423854230),(1407,3449175),(1408,7010591510957722353799),(1409,32946549349750620708782124),(1410,1441256888481480736),(1411,5866771764703707332743),(1412,86321931657268),(1413,84122639171612),(1414,127557107761288),(1415,123614657439076978249580550),(1416,105015844151461),(1417,3416373),(1418,1108003719927292039),(1419,9334881264245931221140),(1420,7010591510958125162646),(1421,140200551833772),(1422,88520954478656),(1423,8560158546095726952584),(1424,1108003719122149526),(1425,725165861937872926),(1426,3449209),(1427,3088705),(1428,21542936680),(1429,59152755433121046056936124568792580132),(1430,1013428127349784711),(1431,1013428126947205270),(1432,3383655),(1433,1720444883154198590),(1434,950360688727212182),(1435,9408668240540568174742),(1436,1144014365272825887),(1437,1144045712428294318),(1438,8560158544446727987336),(1439,945889557857503962288917823510),(1440,869294244422164616),(1441,118207768879236),(1442,84122774044702),(1443,7932928714643804045462),(1444,824242854582861956),(1445,100615582834820),(1446,103367622126017478889357334),(1447,869295894495019144),(1448,15975348768584749072420),(1449,3121461),(1450,37783433282875301464260644),(1451,37783433282875301464145940),(1452,14020097521897922011165),(1453,11806479192864883712025),(1454,720660063086346385),(1455,828750302635278481),(1456,828750302903738501),(1457,38388007008281438160666684),(1458,314474552304843223513463930918),(1459,14093884498192089227295),(1460,136901614051380),(1461,136901613223960),(1462,9187334333253817720985),(1463,11437553318590417354790),(1464,2039872),(1465,707149264137011332),(1466,86321931657350),(1467,113260906135695),(1468,38385793119740276106379296),(1469,7261974179330826700152283356323872),(1470,2039934),(1471,201766424133708),(1472,6789122481387425824901),(1473,6789226065828391362711),(1474,4095636601008770613294),(1475,314470321433522053673241813055),(1476,79169199677481),(1477,3137847),(1478,38387896201690914952200230),(1479,3320765255821304053764),(1480,8449437548707872874653),(1481,139100905971886),(1482,106389051217824415880945733),(1483,38388006895683748747452445),(1484,1387141674270367780),(1485,13134635782615975370788),(1486,103367843486943064869191750),(1487,1139531116677685405),(1488,76473561146694288360972484),(1489,1396149973036736550),(1490,107598235332395619655786537),(1491,314473645795076575262272897056),(1492,140203236540631),(1493,609140250592629665003423842452),(1494,8449437547608159789189),(1495,75566866777478066511241399),(1496,1468220762757849127),(1497,89464348029142593159110694),(1498,100617327853740),(1499,9334881264245931221125),(1500,11437553318590417379366),(1501,62870636662092569238446216),(1502,1711437685778513980),(1503,38388006895662307465281567),(1504,11437445232199360462895),(1505,9076838540034976899143),(1506,19647332235247982129446932),(1507,140204578291884),(1508,11437445226701466550279),(1509,37783433354935644281241632),(1510,51509674068472335329081600336944316420),(1511,218254266122244),(1512,9187541525778134745284),(1513,67102393593621030745907350),(1514,84628054184646193696653329),(1515,74357940935341591244529842),(1516,201764276387884),(1517,1071984268623085677),(1518,1144019871287582878),(1519,14020088513049064480837),(1520,74355948497810652302508182),(1521,36573843258876828940754973),(1522,9002857885867559002276),(1523,1040433780048076967),(1524,217707194990636),(1525,886458763938104537795170590758),(1526,13208337187768711651407),(1527,103915996954781),(1528,4464548966684787671072),(1529,1121523316177813670),(1530,75566055071195379098968221),(1531,2531609),(1532,824242854582960260),(1533,9002839869819446468756),(1534,11806208974138261053457),(1535,66497856775238581375606917),(1536,1121500773102297238),(1537,14020088513049064284205),(1538,1148518522441425049),(1539,12618253041644019048518),(1540,10773389459995748507652),(1541,1720444882952634419),(1542,9408965508355497320607),(1543,9408947493956786569375),(1544,11437274089914821238809),(1545,3449113),(1546,2843679887551635504371544995612674786419245094),(1547,9224227824150620070042),(1548,37783396443447944108728380),(1549,945824577910268267328631742508),(1550,1396146124611698710),(1551,846844681869239050419101286422),(1552,9187586568371679191221),(1553,38388006873149807557795872),(1554,1121531010141839510),(1555,84628054238689389224984581),(1556,66497856833787026402869393),(1557,16712114228),(1558,9076811512392852299974),(1559,127008694296791),(1560,1108003719121903763),(1561,118210789040275),(1562,118209782145156),(1563,36573843403010711197777952),(1564,9076694401758298259591),(1565,38387490413869084560539692),(1566,7261949420530040947505290333700118),(1567,8781695141208258961583),(1568,136905574113464),(1569,73751264213560905203613829),(1570,6789154008234084974727),(1571,73751264213560904599675013),(1572,557139212270719285252192338054),(1573,8523224525002509566087),(1574,828750302635278469),(1575,1121531562716602552),(1576,136904701681848),(1577,7932928714642595979412),(1578,9076843046387410083975),(1579,38388007003775639376035900),(1580,4686017978110256078873),(1581,210564597743704),(1582,36573843403010710862184470),(1583,75564874335441879278280861),(1584,38388007003775639510253630),(1585,846777897163235461),(1586,105014636109975),(1587,1044961021390258340),(1588,1022420481855627428),(1589,8707894630472018731177),(1590,1022418282630906004),(1591,1148541614467629206),(1592,12618126940854452674582),(1593,127008962699430),(1594,74355727132375417770549383),(1595,9076798001593969991833),(1596,67102393539577835217404049),(1597,6789217058628868120709),(1598,5152341179578412069757485218709652),(1599,8449437547608159715461),(1600,9076874545743393079471),(1601,9076626847213997645974),(1602,13208364209916567396390),(1603,8523251547150365376687),(1604,8523251547150365401238),(1605,1044962121102721159),(1606,1148541614467727510),(1607,67102172214685994126139542),(1608,9408668240540769550486),(1609,8301827554674377588872),(1610,13208413748962578186278),(1611,8781650092015765151889),(1612,4464508418343074922528),(1613,6494006103054195196039),(1614,85772108734599),(1615,1121500773102297223),(1616,9076870068535266418886),(1617,7121271975399778410646),(1618,1720444885033402430),(1619,4464508418343209140256),(1620,11437373174605322436639),(1621,14093884498192089202719),(1622,1720506457818873918),(1623,6789122481387425898629),(1624,4624934140076169162931527503552660),(1625,126035128867289459990429732),(1626,10921224683490514436137),(1627,86869941936183),(1628,7932991765588678590617),(1629,1130538760830238870),(1630,84628054144112147782762501),(1631,1044960471164297352),(1632,106389051208818866430148639),(1633,9408654724793481027741),(1634,136905708314808),(1635,13208413748962577801223),(1636,7932901679850289528979),(1637,968373436358566035),(1638,153383080083460),(1639,25993897505195122300600324),(1640,6789122482486937452679),(1641,828750302635262087),(1642,1396149973036482579),(1643,1396149973036507155),(1644,74356059178275094828146838),(1645,968380035039142047),(1646,62870636653085369849487496),(1647,9003056068993060610221),(1648,106390158035981287140098077),(1649,9002880406064719110308),(1650,1396161518378606614),(1651,174276485693484),(1652,37478951172067865758367772),(1653,67102393472023290447011975),(1654,1918587496001439842308),(1655,1026918033095172228),(1656,106389051190802268360810527),(1657,9003074085041173471396),(1658,1121526065091354820),(1659,1035923583082487959),(1660,1121527164602982497),(1661,37782510941183411803652118),(1662,108202698242201285109932073),(1663,1004420928229703839),(1664,4686036011203483598910),(1665,71951726632019340545954069700287954953),(1666,14094708658021262041135),(1667,1108007568553951255),(1668,11437229051169969717255),(1669,552184128157874140629813043340),(1670,7674638256169058181253),(1671,7674638256169192398983),(1672,58337607596435821894566047),(1673,53199119357155448965939336),(1674,435807185773826451725500874887),(1675,103366404595866019574505497),(1676,945892580172179104599290535968),(1677,14093884496543291498527),(1678,3088695),(1679,119997324825803115358003204),(1680,11437553313092724842521),(1681,19345063877848428137775132),(1682,4538444026070134349846),(1683,4464508416693471977494),(1684,9224493560170953719986),(1685,106389051208817216625811481),(1686,84628386437726844896854036),(1687,968387732626989206),(1688,1711436584052031547),(1689,1711436584052023325),(1690,9408965508355497582782),(1691,103670074941846170930438166),(1692,968361341193601156),(1693,1720444884831576111),(1694,1720444882952527919),(1695,27649843288),(1696,4464598511778850947140),(1697,9076870068535266394319),(1698,1148545463832297679),(1699,14610114074992051601452),(1700,5903665252851260727429),(1701,1071984270166999255),(1702,614076294640315697284754096276),(1703,139094730743833),(1704,7121271962204766388372),(1705,4464580495730872451108),(1706,828755250437603476),(1707,167679415926828),(1708,2361444477154332344336),(1709,8449478083853298245780),(1710,405368501919383568),(1711,1044962122244219013),(1712,257522057164172478927826354196),(1713,127008492937426),(1714,1108003719927685270),(1715,1581182),(1716,2990417),(1717,342311506240749574),(1718,9002880406064719110292),(1719,716156463458975889),(1720,2072702),(1721,9187325324955051303060),(1722,19647332235249081641074710),(1723,19042574141505591390339090),(1724,1139542110049312935),(1725,106389051217826615440973855),(1726,11806208975237504303121),(1727,13208337187766832357414),(1728,1711436584052072507),(1729,1121523315238346888),(1730,3088665),(1731,1396146124343336982),(1732,36573843362444225194147848),(1733,1108007568553951367),(1734,11806353092075787255839),(1735,9076766473646993891463),(1736,115457101809195093984813111),(1737,1396220891536703526),(1738,13134568226422474448964),(1739,1387141674270367764),(1740,11363487112521276694548),(1741,1044953324808372359),(1742,118211392823431),(1743,13134550210374026240036),(1744,106389051217826615440695321),(1745,11806208975238779346969),(1746,123709487833223),(1747,1013431976714674336),(1748,1031448024155627655),(1749,11806208975238779363353),(1750,11806208974138932191257),(1751,1693419987257827416),(1752,1693419987123503145),(1753,125909182128261),(1754,9003056070092773687460),(1755,8302025739450421870751),(1756,720660063086346249),(1757,11806488200064943972400),(1758,1071984270166909094),(1759,11437553318590417379350),(1760,9187586568371612090537),(1761,127008022642835),(1762,9187519006129790566568),(1763,604183654732200676538203685012),(1764,7563957791726800871560),(1765,11806353092076257116189),(1766,7933032305682778628231),(1767,720660063086346375),(1768,106389051208817217095598111),(1769,1121523865933504665),(1770,1108007568822427798),(1771,127558449922184),(1772,828750302635278471),(1773,828762947488784519),(1774,7932955736241568268438),(1775,1648386740299874343),(1776,314473343821745462803484106781),(1777,74357461130824696754151574),(1778,299612923976687449788758859793),(1779,9371954918370355814558),(1780,1013430876397371487),(1781,136904567087257),(1782,8449437548707872800916),(1783,828755250907390102),(1784,8080475631340185878675),(1785,9408663734191356371094),(1786,11806479192865823432736),(1787,124825059259460919339827222),(1788,9408654726441876037777),(1789,99516071190662),(1790,38388006895667805359087654),(1791,8523251547150365376678),(1792,9408911461862038323398),(1793,517280375533267470266346813816649917022214),(1794,1148545463832068262),(1795,38386715538020300621275180),(1796,887308094182588581),(1797,7261830578286269596025549368918022),(1798,711647912471830561),(1799,15101280465),(1800,124825059259460919809728537),(1801,1040455223410417811),(1802,106389936675054052161806368),(1803,999917328065290393),(1804,421966752096624259329823143097241952206852),(1805,15385147558008279416877),(1806,113944505517494023846510599),(1807,7748727257968783139535257269100566),(1808,309521885637935051962109394973),(1809,12618469214426132832278),(1810,57128534157826009028919432),(1811,37783396443433098956496925),(1812,9039706321523815121043),(1813,13909241365938074451976),(1814,11806208975238779363357),(1815,3006791),(1816,140203236565207),(1817,84628054184646193696636945),(1818,36573843362456871255719958),(1819,20871848040),(1820,206716306989081),(1821,206716306989143),(1822,3320801288470640820242),(1823,70124486754715918436475046),(1824,1400689311288770622),(1825,631423777755100336306609701014),(1826,14093884498193632993367),(1827,940944446718709452740841930796),(1828,58337607600936672474423449),(1829,206716306907161),(1830,1121530463204597929),(1831,4464508415593826107428),(1832,11806488200064943783967),(1833,106390158035981836896362528),(1834,12839492372788973019164),(1835,871548175516229443590220685337),(1836,63477777053699592164183603969190912032),(1837,127008022667411),(1838,1013406683718885509),(1839,13208413752811003355174),(1840,7564052382712339865754),(1841,12617969311017995542547),(1842,1396149423549374502),(1843,886458763716739078921877053478),(1844,84628054391824420939399176),(1845,10846928735012546469897),(1846,103366625961301253300625427),(1847,36573843403009611417649184),(1848,98966516703367),(1849,1396163716931960851),(1850,14315123789751604518916),(1851,7932928713543084351635),(1852,115465033918149040544342047),(1853,716156463525970052),(1854,711654512695975969),(1855,9039945028248259469462),(1856,76473782561670216627486877),(1857,11437553330685045162015),(1858,1720444884026613847),(1859,945824577873410804678622896150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2bb2744c8df098d 0x13ea745c60d0c26 0x192a2adc5670ab6 0x18e2746c64f0a02) (w 0x116c6d546398b7a 0x3a3e3658e4c9b57 0x2bb447883290aa1 0x1f445174329910e)) (q (w 0x302c1018bc491e3 0xa02748c45b0c16 0x1a0c42ec7f310ba 0x2ee406a81330606) (w 0x3a4e538860b08e6 0x3a5650583bf136d 0x2340bf814f14b1 0x3a5431e89b71416))) (q (q (w 0x28b43b7876d1d26 0xa7407a860b0f76 0x230c59288bf0036 0x80c22d8e91093e) (w 0x245e44489169d27 0x2c947498e391459 0x116c101849f1186 0x75c02087f69c73)) (q (w 0x40c0d380fb03aa 0x13cc43c89111caa 0x192c3278e8d0a52 0x231456388bf108e) (w 0x38e4448836c8083 0x109c22d860b1816 0x18ea0d3c45b0406 0x1d944ad44278b7a)))) (q (q (q (w 0x18f45158a591452 0x1aac1518ba31416 0xa8e123876d0d4a 0x28b22dec6b312b5) (w 0x80c02089ef0546 0x2ccc53087bb0dde 0x22fc538845b0c16 0x2c4c1b688c3164a)) (q (w 0x80c0d3849f1182 0x3a4422d860b1816 0x35406b81d48083 0x182c53088f0834f) (w 0x3932020c04108b6 0xb120eace7f0d7e 0x127a151c6d5011a 0x10436ac993118e))) (q (q (w 0x1c5a020c20308b6 0x214a423c2ed05c6 0x5aa448c2530fe6 0x1fcc5e78873107e) (w 0x2fa442c827e82d7 0x129422581b092b7 0x8344594e39893e 0x39362d18b9c9167)) (q (w 0x2cc41c887210d19 0x39fe4ba89691142 0x1bcc2328e411745 0x5542cd4e4184f6) (w 0x71a748c57f0ece 0xdc20eec1c503ba 0x3fc4e44e93848e 0x3a5e1da8c829d2b))))) (q (q (q (q (w 0x244643c89110bb9 0xdb41b7801b1121 0x3a661e382e69123 0x2f9256ec7eb15b9) (w 0x135c34f4e9b8766 0x239274ec763051e 0x1be274fc6010bf6 0xa145da4ea185fa)) (q (w 0xf043ad83a50752 0x44c1da8c7e9d47 0x3a9e58d87c29d4b 0x378a754c2f30145) (w 0x4b41c74de38eca 0x1abc34d4eab86a2 0x2d465a889749d5b 0x60a757c14f0755))) (q (q (w 0x2e8a758c18101ca 0x184461d4eb384ee 0x1df44c1876c9d6b 0x3ade3ac8cc49307) (w 0x215275cc2770561 0x3acc1b6845f05c2 0x2cc45388b1306a2 0x218c49b866d10c2)) (q (w 0x2186354865b048e 0xd743a38cf7074d 0x33de3d9839290c7 0x1a7275dc8610559) (w 0x4b46fb4ebd897e 0x3b0609685949d7f 0x1e8a744c7f71d11 0x12fc6034ec38efa)))) (q (q (q (w 0x1c8c68b4c07875e 0x38243394ec58722 0x15dc4714e098cea 0x238647088e29d8f) (w 0x1642764c10f02f1 0x4fc0be4ecb8262 0x311602a8c449d9b 0x602629c3bb18a5)) (q (w 0x4b423e4ecf829e 0x165223ec6030426 0x5ea768c6031a6e 0x243a769c22916ea) (w 0x302c1c64ed583f6 0x25d44b488a1152e 0x4b46728d169daf 0x25a453689751142))) (q (q (w 0x345e0a38aa499cb 0xe4a76cc35d074d 0xb84336458d8b1a 0x104c43a4edb85ba) (w 0x2b2424e4edd880e 0x3b7e39783a69593 0x1aa413b82471d75 0x3b8604484e89d77)) (q (w 0x228413b8d7f16dd 0x3b8e4b48b3112ea 0x3b9626287f711bd 0x2b9e1ac87eb15cd) (w 0x30f626181371879 0x2fa2773c2130945 0x1662774c25110a2 0x3b8c3b64eeb8292)))))) (q (q (q (q (q (w 0x1c9c39b837c9ddb 0x3bc676b876c9ddf 0x3b8c76b88a10b19 0x163613b845512ea) (w 0x1646c74ef38eda 0x3bd65ec86fa9b1f 0x1de277bc77d0f49 0x254c3dd4ef98eb2)) (q (w 0x4b422a8d37151e 0x2e3277dc6030b4a 0x34dc7688a8f0d12 0x115477d85a50c06) (w 0x173c61d4b8d825a 0x254e54789529da3 0x4b456b8efd9512 0x31343bb4eff88aa))) (q (q (w 0xdb2780c2230292 0x3e45e64f03848e 0xd045f44f058202 0x3b063018ec09e0f) (w 0x229a431c3b110c5 0x30243354f098fee 0xd4c1b64c098cde 0x3c361ab838c9e17)) (q (w 0x3c3e30386f10f69 0xaca788ccc70fe5 0x632789c243064a 0xc0c43a4f15889e) (w 0x3c662b686569e2f 0x3c6e5f48275179d 0x1fda78ec74d0f59 0x1e9278fc1210256)))) (q (q (q (w 0xeb2790c781081e 0xcbc5304f238766 0x37d61098df49e4b 0x4b401f803d1d89) (w 0xa0440088569e4f 0x116422788729e53 0x3cb605081c69e57 0xe4a583c06f160d)) (q (w 0x1c643464f2f84de 0x3cce2948aec9e63 0x181409a8a8f1265 0x22c62ea88b09e6b) (w 0x2e8a79bc137179d 0x30f279cc49d053e 0xc1c3464c3d84fa 0x259c3b94f3b85fe))) (q (q (w 0x2e8c14f836c92cf 0x231c4508803093a 0xc1666683049e7b 0x22b6456854d15d9) (w 0x91c32d8d03055d 0x25fe1b2897e999b 0x19d2681c2151af9 0x4ac0b84f3f8e9a)) (q (w 0x16cc4b04f4180c6 0x3d162978a929e87 0x1e927a3c6130b1e 0x17a427d4f498db6) (w 0x11c1574f4b8bc6 0x1eb43bd87b49e9b 0x3d463c087a49e9f 0x3d4e123841506e5))))) (q (q (q (q (w 0xb64214cce70851 0x104c125837299cf 0x3d2620d8f489eab 0x27827abc3b51911) (w 0xed46484f59980a 0x13862b584e09eb7 0x10fc6584f5d8d72 0x4441da8b169ebf)) (q (w 0x21b6436869c9ec3 0x2cda7accf59141d 0x102c7a84b37876a 0xa0e1418be89ea3) (w 0x1a7a7b1c3eb12c1 0x11e41694f65852a 0x3d9e1d4847588ea 0xaca071c01301c5))) (q (q (w 0x2cda7b4c0130036 0x1ae47024f6b86ba 0x90420983729edb 0x346e3c28d1a9edf) (w 0x14bc7b8c78309e5 0x19f27b9c7bb0f72 0x19f612383510482 0x1ee202dc0ad00b5)) (q (w 0xab27bac78507ca 0x197c7004f7785b2 0xeba7bcc6af0dfa 0xeec0be4f7b8ec2) (w 0x1b8436286769efb 0x3c2e2078f0a9eff 0x3e06226845717d1 0x16ce2d983eb0f11)))) (q (q (q (w 0x27023c4c3c706f5 0xfc7a64f838446 0x10c01d82ae9e9b 0x286a7a6cf4d0b26) (w 0xdca7c2c7d70fb2 0x3ab27c3c241083e 0x3ab63ae865f0dfa 0x26e27c4c2770d21)) (q (w 0x1abc3394f599eb2 0x33560988cd49f17 0x281a7c5c65f1f15 0x3e364fe87c98f92) (w 0x2b727b1c3571ec5 0x3d645224add81aa 0x55c1d24f599402 0x3e4622888729f1f))) (q (q (w 0x10b27c9c0891549 0x1b9433a4f95850a 0x3e66363825b1f2f 0x19b256dc22115b5) (w 0x1c9c5724f9b8cb6 0x3e760108e0a95cb 0x1ea27cfc56f01a1 0x1c741b64fa1882e)) (q (w 0x36d635a8db49f47 0x3e96203841310e5 0x27327d3c65b0cdd 0x265a591cb231f06) (w 0x26627c1c217043e 0x3e0e7c189c10452 0x259a7d4c41315d9 0x2e447af4fab8816))))))) (q (q (q (q (q (q (w 0x2c6c5f78af49ebf 0xa2c59b4af58916 0x3eb602f8172966f 0x94a580c14b1601) (w 0x97c74d4faf909a 0x120c1694e9b8ea2 0x63c1774fb18912 0x1a5e086869685df)) (q (w 0xd7459b4fb3935e 0x104c125836c966f 0x3ede05780c89f6b 0xa027dcc35d1bc5) (w 0xa2c7c74fbb85fe 0x97c3668b1e9f7b 0xbbe09f82ee8d9b 0x3a7dfc7651d2d))) (q (q (w 0x3f0e0a88fc182ae 0xdb27e2c4891631 0x3a8424e4fc785be 0x2f4c1694fc98f6e) (w 0x34ec24e4fcb9f62 0x3f3e2418b109f9b 0x3f460a3822302f9 0x2c6a7e9c151001d)) (q (w 0x1d841d382bb05ca 0x2fec7b38c7c8577 0xb846914fd586ba 0x3bba7ebc3071a47) (w 0x45a712c2571c4a 0x3f6607280090296 0xdfa7edc7010d35 0xd84086818f1c52)))) (q (q (q (w 0x3f76096816e9c53 0x3452624c1991891 0x134c65f407180e2 0x2fbc1bd4d158d82) (w 0x12f42754fdf8222 0x14e648a84f50a72 0x3f863db86ef0d35 0x1c26e0c7571b81)) (q (w 0xc0c3db4071867a 0x1b8c25a86769fc7 0xb4c5f38fda9fcb 0x17842f384fa97cf) (w 0x179e22c8fcc8bc3 0x14da7e6c6ef0d39 0x3a29bc6130982 0x3ec47514fe7831e))) (q (q (w 0x1c9c39986789d47 0x3fae10a85509fd3 0xa6a61ccc39001d 0x1b2c6274fed8616) (w 0xe261c486dc8d97 0x3e025e9c48717a5 0x2a646c84c4f979e 0x12345b64a99977a)) (q (w 0x130c2608b8e9fdf 0x3fc613e8894971f 0x2a027e6c4bf1f99 0x1c166ff83630e0a) (w 0xdbc1b8841304a5 0x112c22888949fe7 0x3e462258f909feb 0xd8c7edcfdb05a5))))) (q (q (q (q (w 0x1d947d883af0e82 0x3fe616e84289fef 0x19f27fdcb310af1 0x21a47fd467d848a) (w 0x91c336893d126a 0x2f5249ac3510cb6 0x8447194bd58422 0x3e1e7c389229ff7)) (q (w 0xdca7fec6ef07a9 0x1bfc34e4fff9006 0x400e62f82d2a003 0x5e2764c0831d91) (w 0x23459e500580ee 0x12e41338678967b 0x402602a869ea00f 0x36d2475c74d11d5))) (q (q (w 0x305a6dac4b904c2 0x400a60bc1910f1e 0x400e3b283af0526 0x40025fbcbf706e5) (w 0x12d45d05001899a 0x345603c8d149743 0x2eea801cfb12005 0x1bfc6a14bbb8672)) (q (w 0x3e6e3548f9a9a87 0x2732805cad91815 0x17943d6500d840a 0x9bc7e6500f8f1a) (w 0x1ed42278c3a9f9b 0x121c55c50118f72 0x2ae67d881f0890f 0x322679c6af19e5)))) (q (q (q (w 0x3ec447d45578aae 0x404e2a6864e91f7 0x40561e181470301 0x276280bc7f31f49) (w 0x18c0b94b399672 0x158c04d8520a033 0x1ba637484b50bda 0x2ffa80dc24106d9)) (q (w 0xc433c4bff821e 0x407604184b902f6 0x160a805d00b1789 0x2ebc20180f10b92) (w 0x147c75440f186c6 0x160e3b185bc8807 0x16ca2dec35d1d49 0xefc58045b38f3e))) (q (q (w 0x1e7e1d98fb88b93 0x4002580c6c51fc9 0x1aa45d24ea58d72 0xa8e1eb82a2974b) (w 0x37ba754c2351e31 0x1d448034def87ae 0x8be3b2822e9f73 0xfba6a1c6b91a85)) (q (w 0x15d430743ef85b6 0x39a62d38e688c1f 0x3a9a75cc6ab1d71 0x1d8c4644ea78ec2) (w 0x3b062d28ec09193 0x3122366c3c50d99 0x1894780400d801a 0x2bd61d98af49893)))))) (q (q (q (q (q (w 0x24d2733c27b1ccd 0x91c2bc49358d52 0x1d3c2218af08af3 0x1c610c80709e03) (w 0x1ffa177c10905dd 0x219c2bc47ff8eb6 0x1b145604fe59662 0x3ec463c8fca9583)) (q (w 0x38be71786f898f3 0x7b27e5c20502dd 0x9141b850018326 0x402e805849ea00f) (w 0x26be1068213135d 0x36fa2abc0b10aad 0x1ab44f1501f9142 0x1a9c4fb502193ae))) (q (q (w 0x1eea4fbca4713ea 0x180c5ce8ed71f9a 0x408e4b48a9714da 0xea26dbc5531b6d) (w 0x172a812c7330e82 0x11243dd419b8336 0x1a743a086ef075e 0x164425f811b0d3e)) (q (w 0x1d945368a97173a 0x36140b750278c06 0x34645c34d858ede 0x5ba5c3ca670f6a) (w 0x346460d4a839506 0x15dc0908a829837 0xdcc12780b69507 0x4ac2c84f559eaa)))) (q (q (q (w 0x40ae795849ea053 0x16a816c7d11459 0xa54269815700e6 0x3e363018f8c80b7) (w 0x5a40d88f2b194d 0x168c6b887f30c06 0x20e44b9876ea05f 0x21fe43f8174a063)) (q (w 0x27fc50c8f6f205d 0x3d044b48a971006 0x5bc090817500d2 0x168c3b789751076) (w 0x112441b5033a05a 0x40cc4f7483786de 0x353e4db8d4f0fb2 0x353c819c7d7144d))) (q (q (w 0x7842ad80c89a9f 0x2c40f841e18326 0x289a313c627206b 0x12cc33750378fb6) (w 0x7c429d80cea073 0xfc744503b8162 0xb2e16682caa07b 0x402a186c30d05a5)) (q (w 0x11647d4503f88b6 0x15d4533836f1a32 0x5a474687230e36 0x25d44018603204e) (w 0x25cc5638969152e 0x289c6b882130ede 0x2e1a7d4c28d0b4e 0x2a5c813871b0aea))))) (q (q (q (q (w 0x24ac7468e4b12d2 0x280450382130c06 0x169c33f87c51f52 0x24ae6a7902d051a) (w 0x1bbc34e8a81180d 0x1c6c53387b50892 0x29b43b28603204e 0x25a40d78a81952e)) (q (w 0x286c2d3828d0ede 0x6be6a7902d1256 0x6ba2f5c5eb1391 0x8740f041af8fae) (w 0x1b046a741e1812e 0x102420c88729257 0x6be49581ae970f 0x18342ba87830b75))) (q (q (w 0x103420f88728b77 0x282c3ec81ae883f 0xd4c1b741af936e 0x1a8c3a08dfe9257) (w 0x299c25f86ef0892 0x2a5c2c8859515a2 0x3392603c76514da 0x3a1c3b786ef1d7a)) (q (w 0x3cbc2d3812d152e 0x28026a7c12d14e2 0x169c0968d2d0f8e 0x392e6a78d3e8f8f) (w 0x3ca275ec57710b9 0xbfc79382dd07ca 0x3aac1c88e691b2e 0x228441d880314da)))) (q (q (q (w 0x2bec3b7897512d2 0x3c9e2d3812d06a2 0x37dc7d4cfcd15a1 0x28047c68fcd9d82) (w 0x25a45368a970fb6 0x1f6e24985a7025a 0x19fc14e8f2713fd 0x74c7934f8d835e)) (q (w 0x169c096835115f6 0x15b46f4847283a7 0x1f1c50085eb140e 0x5bc0fa8d2d1f96) (w 0x1f6a2f5c12d0b4e 0x39a40e989fd0d72 0x19fc4ba88a11076 0x26742f589fd0f92))) (q (q (w 0x39a40e989ed00d6 0x25d44b488a11076 0x19fc2d38f8d0ede 0x119475e41af835e) (w 0x29b47088df70b22 0xb5c25241d3825a 0x3f322f5c41306e6 0x180c0968a6d152e)) (q (w 0x1f440d78a2c8f8f 0x299c81141af936e 0x1f263018969152e 0x4dc1c880471699) (w 0x1ce43bd8fe08fb7 0xa34540499d8e62 0x2806109896693db 0x2d34568852f2079)))))))) (q (q (q (q (q (q (q (w 0x169407c810102ca 0x27b469f41658c06 0x169435d8a0b145a 0x23ec16a902e93db) (w 0x5940b9811b0256 0x277441d8a6d152e 0x84c62c897512d2 0x28b450c89ef0ede)) (q (w 0x16944f683e11416 0x3e4080867f2066 0x38ea0b2c7d9035e 0x4ac80c41af92d2) (w 0x5960b289fe93db 0x25d44508dbf1431 0x28b409685a70ede 0x25a435c8d4e940f))) (q (q (w 0x27f42d384550ede 0x5960b28a071406 0x27f612382411c31 0x16520b2c7d902c9) (w 0x4b46fb81d3008e 0x1f440b241d394da 0x34dc5c58b3e82cb 0x280e30184551b7e)) (q (w 0x129424f844f0361 0x27f61a889fc940f 0x35c2540c2ff10b9 0x15d42c8416582ca) (w 0x4126b8c60d1a5b 0x3b2a6f4c7e7103e 0x15dc2c84e118aee 0x2e8a56ecde915ba)))) (q (q (q (w 0x2bb270cc46504e2 0x5944db4ebd8bae 0x1eec5e1858e82cb 0x2b40644bc394ce) (w 0x143c29e84fa9d97 0x14f609b8d088a1f 0x3da206ec87501b9 0x40c3f94d098656)) (q (w 0xf5c6e04f8d81f6 0x107e7c6841e9f97 0x3c0a7c6c74d19e5 0xd546b54ac99592) (w 0x9dc71a4d6b86e6 0xdba71ac3510d56 0x20cc5898a6d151e 0xe9a7e6c16f106a))) (q (q (w 0x38d27f0c7350e86 0x18dc0f84e35825a 0x18de057903b03d2 0x3cd273fce7f0ee1) (w 0x3a4a79aca7114da 0x24f4434880301c6 0x1aa412389351f36 0x2e7249ac27706a2)) (q (w 0x2fdc0ba493d8e46 0x38d62d38e3497ef 0xb0a349c6931d55 0x17e42ca50198696) (w 0x21a413b8ccca047 0x409e22f8872999b 0x339e6f48ce71ed1 0x128a71ccb871c71))))) (q (q (q (q (w 0x38e4228902f8642 0x2a244a98b3e9c73 0x1bea4a9c467026a 0x2a264aa86a10bfe) (w 0x397a59fc2031ba1 0x8ba6e8cf9b053e 0x38bc263503b8d72 0x393434483030a5e)) (q (w 0x299c3dd8c0b071a 0x180c70f8455026e 0x38be20c8bfc9c3f 0x387a789c0691e25) (w 0x6bc5388a6d152e 0x387e22c902e835f 0xb4a817c31f019d 0x3d41b9503d8672))) (q (q (w 0x410e7088de8a083 0x2bf2651c1471945 0x177a822c34f0236 0x35ac48045df922e) (w 0x3c7a48bc2471e06 0x1a465e4d6b80d2 0x411e0348c26997b 0x3fae70a8feb0c91)) (q (w 0x412620c83250949 0x412e3da83070df1 0x13aa826c71b14ce 0x174470a504f8d66) (w 0xce431b50518bf6 0x6ac0d489628673 0x18de23487ba8357 0x200279bc1311e6d)))) (q (q (q (w 0x3e43fb50538896 0x309c3f950558202 0x26d40d789bea0af 0x1f243b741af8b46) (w 0x37dc3428594937f 0x1a9c50e468594da 0x4840b75059943e 0x113c0d880fd0fe6)) (q (w 0x231c1028967094a 0x169c3b989751076 0x41760968dbea0b7 0xeba82fc0fd170d) (w 0x18544a9506182ae 0x3f762d38fdc92a7 0x1652716c4151c59 0x39b2831c12b0986))) (q (q (w 0x8c478c4e6d8aee 0x27ec3d985949e33 0x1dcc4b48ce514da 0x353a3d9c5a7025a) (w 0x116424e49fb88aa 0x419628289689a9f 0x3b62830c29520c1 0x3b6614683b30eca)) (q (w 0x292a833c0d51bd1 0xcb249aca4f126a 0x34dc63850699aae 0x180c2d2812d171a) (w 0x83410a8996971b 0x1e1422f87b898e3 0x2004203836ca0d7 0xa0442e8857049e)))))) (q (q (q (q (q (w 0x33541c781371f6a 0xd4445088031746 0x21760a78ace826f 0x1a7a311c6230b2d) (w 0x20aa836c4cf0d82 0x25b43b6506f882e 0x41ce4b68aaea0e3 0x165a650c6ff1941)) (q (w 0x116c83750758e5a 0x2334007506f83f6 0xef61de8cd8a0ef 0x29da66cc6bd0d31) (w 0x211a83cc5d90846 0xb3c27a85610e0e 0x41ee00a82ac908f 0x37a278dc2711e35))) (q (q (w 0x41f65e788e50ba6 0x163a0c2c18510ed 0x2fb65f685270e3e 0x3ec41ae8e250755) (w 0x17262e4828b1ce2 0x38965138b59145d 0x1ca439685cb09f5 0x211c29c81df03b6)) (q (w 0x2b4c04681d504b2 0x17cc1518deb1bde 0x1ebc3e886d1067e 0x51c75181a10eb6) (w 0x1054513804113ba 0x76e3978ad283ab 0x51c1e0875b0752 0x11fc50c8aa503aa)))) (q (q (q (w 0x17246fd89ff1392 0x405410b83c102fe 0x76c55f41d5828e 0xf043ad81d51462) (w 0x347a0eac08d028e 0xd4407c81011e36 0x1a6402c829683b7 0x1cdc62f41df8d36)) (q (w 0x1641d742598e62 0x17263938ede8547 0x3822552c4cb0b2d 0x2a92569c67505d6) (w 0x3a4483b4aa58c42 0x18842a984cb0a56 0x70401580a08aa7 0x1cfc351402b8386))) (q (q (w 0x165a351c7630b2e 0x1c9c83a4d1f8e7e 0x188e3af86229bd7 0x37be27486c50979) (w 0x18ea65dc7311975 0x170e2cc859d0b86 0x3a8e38184d51c01 0x3b7e0b9801302dd)) (q (w 0x3c6e17d8d8117d1 0x40562b7834501a1 0x1a6283ac5a91459 0x41fe3ab865f0d62) (w 0x2240418e7b1331 0x39ee0c1817d19a6 0x42067bc80591d59 0x166a80dc4212035))))) (q (q (q (q (w 0x1cc439d877b0a3a 0x2b768218adc8a3b 0x1a3a841c5cf09e5 0x331c0b9803d007e) (w 0xc8e1918d5c998f 0x329c3b78d1d1b0d 0xd5c01e88949b0f 0xe3c1c98edf02e6)) (q (w 0x228466b883b1b0e 0x329a842c76f12ea 0x3412843c2130b52 0x51c7ab4aab9556) (w 0x1074585837e9eaf 0x2412844c369080a 0x22fa845c75b0d9e 0x1f7471245058a0a))) (q (q (w 0x3d4c40189870fa2 0xef47f78a191462 0x27bc3ad908b13fe 0xf0c6288a291bc6) (w 0x378e20a8040877b 0x28643ea8b97145d 0x289a3eac60b1bc6 0x28c43ea8e258fba)) (q (w 0x27241de89dd0f96 0xeac224829516ea 0x27fc1e1875b0752 0x1ffa14ac0f52116) (w 0x1ac433c43bd8d6e 0xa5439783bc8fab 0xef66f18a18852b 0x2df43ee87df144e)))) (q (q (q (w 0x52c4ee8b751392 0x422c4ff8295028e 0x85c41489c8852b 0x51c5b6817d0892) (w 0x286420b804113ba 0x1d6c3bc87df0e5e 0x422c4ff86b7052a 0x2df43e88a2f0efa)) (q (w 0xa561e187dd144e 0x28645b6c4170081 0x5045b0800e9fdf 0x42361e1814b1392) (w 0x8b4513804116f9 0x1f445178417211a 0x277484589ff1392 0x231c716508d828e))) (q (q (w 0x1f4c5178b671326 0x28c422d8041144e 0x27fc84684150f96 0x27740a78a252116) (w 0x2df23e9cb71028e 0x376c14c508d8c06 0x27744e481d5042e 0x11241888041172e)) (q (w 0x1f2c61283ab1462 0x2dc43ff84170e5e 0xf0c3ad908d0d9e 0x1f7451388f113fe) (w 0x1f4e84582950fa6 0xf0c3ad88fd0179 0xa563e98a25052a 0x1f7c5188fef13b9))))))) (q (q (q (q (q (q (w 0x289c14a87cb03aa 0x422c4ff88f10fba 0xa5611489a283ab 0x1a4a3e9c20f0f25) (w 0xbe4576469386a2 0x393e20b8e4e91fb 0x1d8c72d8d8f20ed 0xb6c1564d8f899e)) (q (w 0x25d443482431f36 0x3b92121c96b126e 0xe4c1c6803f01be 0x9dc7338f3b1d72) (w 0x3e3206fc8691142 0xcbc3db4e678dc2 0x142c488432f8efa 0x18fe31f86189dcb))) (q (q (w 0x3bb2743c4551d0d 0x1bc431f4f8d8d56 0x369e2f48da69fdf 0x390a83bc52d15d9) (w 0x7c43af85410a8e 0x2e42a081ea8a8f 0x137c2ce40b98b32 0x422e22f818c89bf)) (q (w 0x2ec63468bb10d15 0xd444468fe51125 0x38ce1078e329127 0x40a27f2c76320d9) (w 0x17743f985750c1a 0x23dc08080ff01f2 0x56c23d83aea053 0x15b453f506d8ece)))) (q (q (q (w 0x423e0ad8c78a11b 0x1682597c149165d 0x105c6ba50918c66 0x1d3c3c5509386a2) (w 0x236c5d8509586ba 0x426635e893ea12f 0x426284dc0990379 0x1c7445250998eae)) (q (w 0x427e3108d8aa13b 0x128a6c5c61d1b15 0x52c59b50a19f22 0x1fae07c87ea966f) (w 0x196c79d80930935 0x25a45988975118e 0xaa416b8ee88937 0x32644b383f11656))) (q (q (w 0x24dc32d80030936 0x321224dc77112d6 0x213412882a10df6 0x21d43f8877d12ba) (w 0x1bee1f5800319d2 0x268632d8f3b1341 0x33a437d879d0cd9 0x126c1f58edb1342)) (q (w 0x3e406c88e30b6e 0x231c32d8d890f36 0x2cc44b5893712ea 0x3b2a24dc77112d2) (w 0x1ff478145b780e6 0x1e4a37dcb1314ea 0x1aa45bd4793842a 0x1eac1bf47fd8cb6))))) (q (q (q (q (w 0x32823a7c74f0e7a 0x9dc60e47ab89aa 0x3ba63158dd4990b 0x3d9a502c4171409) (w 0x402449f4bb5976a 0x1d8c26a8c2c9ecf 0x354e32d8d52985b 0x402617082db1931)) (q (w 0x5ca851c65f1295 0x17040cf5031a062 0xcb42258d56833f 0x42961a88e4e9aaf) (w 0x21f40958fad0659 0xbe443988010fe6 0x1db2853c4a5093e 0x85c17748819102))) (q (q (w 0x6fc1fb81c685df 0x42a604380d087ef 0x42ae20e82090949 0x3752027c3bb009d) (w 0x197c3ea50ad8c3a 0xd2415e47d58e92 0x3d762678f5ca15f 0x3a387c70f09d5)) (q (w 0xc601880e981d2 0x24041904f09b1 0x81407f8bc4a09f 0x14cc3db50b186a2) (w 0x10c54b907d15ae 0x176c45f801b01f6 0x127c5028bc51aea 0x1df41a88b791846)))) (q (q (q (w 0x41f620e84552162 0x16726bec1ff1af9 0x180c40a50b38286 0x42d6087817a902b) (w 0xeba85bc45b1025 0x1a2c13784bf1642 0x11cc45f468d8d1a 0x22844a18bea88e7)) (q (w 0x1f61a3807c9643 0x263a18ec2930639 0xd1e3db89931642 0x1d5c1ea872b0ef1) (w 0x4b477e8a609643 0x12845304efd8c06 0x42e61b380f28943 0x3e2a3d5c7630f55))) (q (q (w 0x38ac3b750bb8dc6 0x56c3b385a09c57 0x31de3b38c76a17b 0x42fe0ad821b03d9) (w 0x1eda860c4051149 0x640ba50c388aa 0x375200cc065018a 0x2bb2062c7590292)) (q (w 0x34948324a5794ae 0x119c2d481250ede 0x2f260108bc89a4b 0x1eea832c7090f59) (w 0x30da862c60b08b6 0x5246b750c783f2 0x182c0fe864ea193 0x1d0c1cf85a0a197)))))) (q (q (q (q (q (w 0x2a1654290c2873f 0x3492866c64709cd 0x13d46f34d258c16 0x12dc04e85209bcf) (w 0x433e02f8d88813b 0x1ee23d5c6af0f55 0x1bc765504ba096 0x423e10c908ea1a3)) (q (w 0x2a5c3d18fd71525 0x25ac4b483e514ea 0x1df43b58c6118ae 0x434e58581789faf) (w 0x1d9c1b281550755 0xb247ba8e46a1ab 0x81c7eb4e478efa 0x36863058da0a1af))) (q (q (w 0x435a86ccf3b0f6d 0x25cc563864b0426 0x11aa86bc5a90ed6 0xc1c7ba8aed0836) (w 0x22e43be87b91526 0x11545004f759116 0x436c16c84a2a1b7 0x231c1098455210a)) (q (w 0x12ba86ec77312ea 0x115468150df885e 0x41e63be9078a1c3 0x2921fdc3fb0619) (w 0x438e06580cf0452 0x373a872c4550945 0x331c44a4dcf829a 0x1f52049c65b0126)))) (q (q (q (w 0xadc15c869f09ba 0xae63ab865f0d92 0x43323eac1010fd5 0x11fa3f5ce5b099e) (w 0x14945f6447f8292 0x2a5c5368e58912b 0x28a25f6c6030c9e 0xb941864daf9b5e)) (q (w 0x5457d42e587ea 0x16da186cc270202 0x83471045b78ac6 0x21c1eb9018984f) (w 0x163c38f8f9c9c43 0x1c7e5988a6d0b2a 0x313e08e8123189d 0x47608e8123179d))) (q (q (w 0x396622b844d0fe1 0x3e763b284d31ec9 0x2b322dfc5810b7d 0xe6c3fc4acd8b02) (w 0xeba1cdc35d06fe 0x1d941498c3f0632 0x14fc4b784fa8633 0x1d4432f894b0a7f)) (q (w 0xe541bf47f98b02 0x13ea4b7c35d07ea 0x19e433a85171a86 0x3c46448375187f) (w 0x1cec3a8865f0eca 0x3be2c080ef0afe 0x3bc4b787f90d35 0x1d4432f876501d6))))) (q (q (q (q (w 0x252c29f869a81d7 0xd7407587450f2a 0x3be3a887650cbe 0x3946448377187d) (w 0x1e541fe80ef0736 0x3ac3a283ff07f2 0x1d441ae865f0eca 0x286420e89c881d7)) (q (w 0xa4c66f82d281df 0x3c607587510cbe 0xeac16983771f2d 0x1d441ae80e50632) (w 0x1d9432f80f101d6 0x19d417883828633 0xc647ed875104ca 0x197c3b280eb01e2))) (q (q (w 0x197c7ce40eb86ba 0x197c7dc80eb001e 0x3c63a88cde81d7 0xbc63b284d71ec9) (w 0x19ea18cc96d1d85 0xdd63a882670976 0x4182075c6b301d5 0x99467143778eca)) (q (w 0xe6e3a88475085a 0x31f21fec14b1895 0xffe1ae8bfb12ca 0x135e4d281ff13c1) (w 0xebc1d2835d07c1 0xbf42858b848a7f 0x2ef455785330b5e 0x261c3dc87b7093a)))) (q (q (q (w 0x2c4c4018a971182 0x160620b877d111a 0xbf429985af1709 0x231c24e87b90f6e) (w 0x142c4b48a9712ea 0x105c5de877d155e 0x2c4233dc96b14ea 0xcac85547f986c6)) (q (w 0xbe42818aec9297 0x3604252849f0f52 0xf9469142fb85f6 0xfc01e8c1e92df) (w 0x25a453689751142 0x32f44f68bce983f 0x1c7471b8b6e987f 0x1db468e83929897))) (q (q (w 0x169c7254c7d88ce 0x3f242858b7e99bf 0x16bc3be89830f4a 0x25d4463877d0f4e) (w 0x25a454b896b14ea 0xcbc79285330eda 0x1b843628f3e96ff 0x32546ef8aa699c7)) (q (w 0x348e0b1849e9a3b 0x377e1c78fbb0721 0x2f6271bd0ad0ab5 0x1e925eccea11556) (w 0x392e20d849d05b6 0x3cfe53083071525 0x107424e8aad1779 0x6440f74aad88aa))))))))) (q (q (q (q (q (q (q (q (w 0x3e5e3ac89049ecb 0x2ffa062c62b0189 0x1d345d04bff8452 0x189e11386269743) (w 0x328266cc75719b1 0x15f46c54ca18d5e 0x89e113908c9b17 0x20427ddc57f2165)) (q (w 0x1d9c42d48118e52 0x38863688e2090b7 0x151a1cdc4790735 0x52c02745478c6a) (w 0x3f2623d90be809f 0x14da2bcc3510af1 0x86463c45378de2 0x90e354824298f3))) (q (q (w 0x436a6c3c4511b0d 0x16943e34fdb8b52 0x33363548ccc8f8f 0xca248bcb13122d) (w 0x1d9c34643238646 0x1a363538cc68653 0x2ea049c6a70125 0x2ee06880c9061e)) (q (w 0xc3e4f286a713c5 0x3b6423a83491c7d 0x12d485d4cc7851a 0x18f459186569c7f) (w 0x1a6c18581dea033 0xd946f841df8e2e 0x418620d90849be3 0x1522846c41b17f9)))) (q (q (q (w 0x61c2dd45498ab2 0x13cc306904a830f 0x2e622accf7112ba 0x200c2108ef705be) (w 0x3dc64b58a7512ea 0x1eac61784b509f5 0x1aac4f750ab9eba 0x16bc3d350b39456)) (q (w 0x11cc72850bb8efe 0x2d9c56c8daa88e7 0x27c3738520a17f 0x436e16b866ca19b) (w 0x372332c6650559 0x192461d83070a52 0x2a82873cc611526 0xf941c74aa18846))) (q (q (w 0x44c3c450e987ce 0x16de04d85b6a1d7 0x224c00b80131ac1 0x9dc4308b99055e) (w 0x5e123865b06a2 0x430a449ccad0e2d 0x32b610284550daa 0x1a6412f84db03bd)) (q (w 0x3e2c679865f0ec6 0x37020efc7510d5e 0x15c446a4cf3879a 0x116c2828e5091ab) (w 0x3d162968f449ac3 0x14a629485271525 0x37727b8cf710edd 0x105c64c4f8b82ba))))) (q (q (q (q (w 0x18b410b9000a1db 0x42d604190b4a1df 0x310e1ae83b31885 0x25a44508b3114dd) (w 0xfc44714a6f92ea 0x1f9c1ab80db19ae 0xb7c604884d0fe2 0x196c7d38d950036)) (q (w 0x369c46543f1926e 0x64c2f185ca8fcf 0xf1412f90aea1e3 0x43ce3448ad0a15f) (w 0x169409687b30c06 0xb242259084a1eb 0x43e636390aea1ef 0x2c9e3b68b271a05))) (q (q (w 0x3ce645088c71e71 0x20cc41d892f17d9 0x405604c9014925f 0x148287dc26f1ce5) (w 0xec60f45218b9a 0x2e6420f8aea983f 0x168485e8f66a1fb 0x3d9e2be87630c56)) (q (w 0x35f287fc4cf1dc1 0x440e22d91019652 0xd74089810b1871 0x37660a68dd8a20b) (w 0x2a1a5a3c35d168d 0x114c8804a8788ce 0x3f408f879aa203 0x32f44638e390fe6)))) (q (q (q (w 0x8143b989751076 0x21fc032832c9c73 0x1fc43f980fd10f6 0x22848728aab170e) (w 0x1064094811f118e 0x3f6c86e89750812 0x10662d482130ee6 0x10625c3c30d202d)) (q (w 0x16a486e81291c72 0x217c4ae8ea08833 0x3c5446882818502 0x217e67483eb1cca) (w 0xcbc20588d117b1 0x2a5c4ba88a10efa 0xb6422a877312d2 0xb644b48a9710be))) (q (q (w 0x2aac86e8129170e 0x228466b88c721ca 0x1dcc4ba883b08aa 0x10642d482131fb6) (w 0x1a9c32d8d4090bf 0x5bc6b58174970f 0xbcc28f86ec97b3 0x1b6c76d8ef685e7)) (q (w 0x3f5a28fca75126e 0x16ec3258c570346 0x25cc5638b250b9e 0x3cfa0d1c6030b46) (w 0x3c5c4ae45bb8c06 0x35065988c948ddb 0x241a5afc23316bd 0x180c77f49078d7a)))))) (q (q (q (q (q (w 0xd5c6ba4d6b8b4a 0xd1481e4e398816 0x12e404284ea9d43 0x203404288e69e2f) (w 0x1d2474748e789f6 0x1936563864c9d1f 0x3b4e26880891da5 0x40f64c988c721c1)) (q (w 0x17ba883ced30b31 0x6b2884c4f509f2 0xfa45768993118e 0xc944768f48a217) (w 0x2b6470f48ed8836 0x23145638beca21b 0x40f46c8510f917e 0x444622a8dcaa07b))) (q (q (w 0x21ba889d0091ded 0x1764695486f8132 0xb4c5e38bae9a57 0x2f1e39787ac975f) (w 0x2e3a17dc2fb0ca1 0x140c3d151159dbe 0x445288bc5d50c92 0x7f453581271cda)) (q (w 0x15bc68751158c0a 0x11443f84d0f869a 0x2b5c5548e3aa233 0x1b8c38b4aa98c06) (w 0x44762e78b84a237 0x1aac77186710725 0x25d4450845504ee 0x4940fd90608ce3)))) (q (q (q (w 0x33dc75f4dad9b5a 0x4b44ba88a112d2 0x193c16c8f3299ef 0x34f45998d1b1d1a) (w 0x2a5c5638e51218a 0x25d44b48973118e 0x34f622d8203194e 0x9c445088690cc9)) (q (w 0x394621689fe8ccb 0x1fca799c52d0d15 0xd5c1c78bc9025e 0x94442688530fe2) (w 0x19b433582d7003e 0x25a445089371662 0x19ae32d897512d6 0x2f7a21dc43b13fd))) (q (q (w 0x231c6d645078a0e 0xd1a5e4c76f12ea 0xd1e22a82771896 0x2f325efc8951ab9) (w 0x427c27d4c4b823e 0x38c6764d8b9b16 0x1c9600e87249b5b 0x418632f86af01e1)) (q (w 0x427e4e485d9145d 0x8640f781b511f1 0x4cc6f441b5815e 0x2f146ba801b025e) (w 0x28162298351140a 0x41466a84511a8d 0x94c4298851104e 0x1f6c56e48538036))))) (q (q (q (q (w 0x351e10a849e99ab 0x32621fcc3f905a5 0x2a3c6ba50c58426 0x84c69b86030b4a) (w 0x1edc29980a69a6f 0x2b1467e511f94c2 0x334603b8cd0958b 0x3b02890c8dd0989)) (q (w 0x1df45b151238d12 0x449630289dc96c7 0x3c0e80d8f030711 0x300a893c3411089) (w 0x227a5a9d01b16a6 0x427c40a51298e56 0x44ae51784050872 0x381a878c61f21e1))) (q (q (w 0x1df47b88f25222e 0x25cc563896b14ea 0x43d475f512d8ede 0x43d654b8a6d0c06) (w 0x1bcc13d8d051039 0x298a13dc4650602 0x3fc2180cd211716 0xd44548839105fe)) (q (w 0x1d7c3148dd4903b 0x42c0a18d549a43 0x3fc604686cc9bab 0x8e27cacf95215d) (w 0x1f612e8a5f00fa 0x2a8421185d92139 0x445474442398b52 0x193c7468525007e)))) (q (q (q (w 0x29b43028cfb14d6 0x5cc4b98ac712d2 0x25d441d85a91dbe 0x3a7c8094a6b83fa) (w 0x2be411c4aa189e6 0x42f211cc5a90ede 0x15140f44af98c62 0xd54763454583da)) (q (w 0x16402684e299f7 0x3a7e14285c89d13 0x2332763d0711ded 0x3b0a84ec6b9099e) (w 0x108c7635071a0e2 0x3a5674a89b6a15f 0x289285ec06b1345 0x12c1d2512f8b4e))) (q (q (w 0x1bbc1975131809a 0x44d685684faa267 0x44de3b38553186a 0x12ba860c77d2181) (w 0x11ec0a388fb0686 0x1bd454943438776 0xb7c1b946f58c0e 0x44e62108ef705bf)) (q (w 0x16a43b785f71b41 0x81c2d48bf0a277 0x3e567ca8e9aa27b 0x30ec4228b31212d) (w 0x1434212841112d2 0x1a9c7378c570ed6 0x1df451b8a350cb6 0x28de30385fd0c06))))))) (q (q (q (q (q (q (w 0x554007807d095d 0xd745778cdb087a 0x30ec277407d8762 0x109420889690892) (w 0x1dac32d807d0a1a 0x27944f18e6f18ae 0x28dc66d90c1061e 0xd243698cc71f2a)) (q (w 0x1df42d481610762 0x1f62fe860b040e 0x140c2a88d690db9 0x3b0c3288ffb09df) (w 0x20ec53a8ac701ea 0x25cc20284251ada 0x198c3a8897512d6 0x240c000876f114a))) (q (q (w 0x44f4301860700fa 0x1ebc4ff87e3040e 0x265a03ec77d0b52 0x22dc431899904b2) (w 0x7d42578337069a 0x3fec17084ef0ca2 0x2b1c07a839b1d86 0x10146b6883b14ea)) (q (w 0x1d444ba896b12e6 0x1dbc452866301d6 0x1ebc1d889030002 0x180c305877d0b52) (w 0x10e44e544ef8c0e 0x3a286ccdb1a22 0x2bbc21c8a5f1d22 0xd741d88a3d1382)))) (q (q (q (w 0x86c4e549038bf2 0xd244818cdb0a1a 0x1ebc305860309de 0x10e410d8d1089df) (w 0x273c35390d68a1b 0xc1c4b7490393a2 0x208448f8a79174e 0x3f5a410c77d03fa)) (q (w 0x3e54481850d061e 0xec41a486d3198e 0x124c2d4882113fe 0x1aac07589e49207) (w 0x27fc4eb90d72042 0x22dc12c8862923f 0x11ec21c850d066e 0x270c3558fd6866f))) (q (q (w 0x124c075833713a2 0x27dc7eb486393fe 0x124c410891f10c6 0x204462f496f8b52) (w 0xd741d8850d116e 0x1ab486b481188f6 0x10b440889c3139e 0x247c431896f1272)) (q (w 0x1f427788211206 0x27fc1ae83b10926 0x17644e4407d8b52 0x2042410c07d09df) (w 0x20464ff88210872 0x14361a4850d1391 0x22e44a78e4708d5 0x2a5c2dd8f0f1116))))) (q (q (q (q (w 0x31844b5896914ea 0x270c4e886ab0ede 0x198c07583371396 0x16a41c384931022) (w 0x7242e785d50efa 0x1f42ec850d19b6 0x180c512433793fe 0xcde4ff8cdb066e)) (q (w 0x3a6c85988251ad9 0x3172286c0eb0ea2 0x36c4535879b01b6 0x49c0fe85a90d5a) (w 0x11842348aec9023 0x14dc4b58c610a3e 0x28ac32d8daf0d4e 0x20444f786d3198e))) (q (q (w 0xec4093850d1452 0x118630581fd0b52 0x55463084490e8d 0x2bbc515800f0d4e) (w 0x27bc3698cc714be 0xd741d880011452 0x28943b384390b52 0x143408d843c88d3)) (q (w 0x118451284690736 0x10e44ee81fd0c16 0x173c19b89c90b52 0x27fc03e85d50bb2) (w 0x445c873407d945e 0x68c53a8a97158e 0x10444b5896912e6 0x168c62b876b084a)))) (q (q (q (w 0xa620d1c5d90efa 0x3c6aa83379cb6 0x379c25e44119bf6 0x3a5c208852b1d12) (w 0xd743b3814f0756 0x118613190ea884b 0x109426885550b85 0x53c1d58e970822)) (q (w 0x3df2208c35d0ece 0x4460fa8e7d0222 0x10b41cd84610821 0x336c74b8747176a) (w 0x1ebc1d88767029e 0xe6c52c8bf08737 0x2722208c9ff136e 0x17645858f7d0456))) (q (q (w 0xec45af81110822 0x27fc4db839b147a 0x376c6fd41118f5e 0x44411083b11efa) (w 0x4463f189ff136e 0x234162825d1695 0xec61d883490da6 0x28a44f78b251b61)) (q (w 0x1d44277864b1252 0x1ebc51e8d6d14b2 0x28942d1912a8823 0x7d411581770822) (w 0x3a1cdc1470736 0xe6c0a0814b1d32 0x28bc4db81110762 0x1f64ff87e300fa)))))) (q (q (q (q (q (w 0x3a088c6d31679 0x1f45134337866e 0x1f63ec8d670fc6 0x177a1cdc5a9136d) (w 0x16a451343b19d1a 0x10962ea8ed08823 0x10b640088b508d5 0x200c57f893d06d9)) (q (w 0x11867228993131e 0x11a670f8fa5140d 0x26da286cacd09f5 0x1494053453783aa) (w 0x29d456387a50c9e 0x26344c885cf0baa 0x39143018461102a 0x1e5a230c77d0b4a))) (q (q (w 0x15fc694859b0b8a 0xbc461a864706ca 0x84c5188461144a 0xd416882d5136e) (w 0x2f4433a8e09047e 0x105c7478dd30e12 0x198c3ab8755145e 0x1bbc07589ff0e92)) (q (w 0x1f44358865f07aa 0x4002230cb711416 0x12ec27d45c58c5a 0x177e38e8aae8977) (w 0x30fa230c4611c49 0x44a462047479cda 0x208620d88749023 0x195a2efc5df06dd)))) (q (q (q (w 0x2096312815b1c6e 0x27fa431c48b190d 0x82c83c48b58002 0x240e39f8ace9173) (w 0x40fa1e0c3c113dd 0x29ec88e491f83f6 0x39142dd8bed0c96 0x25f454b877d0c06)) (q (w 0x2712494c985158e 0x2db44ee4939984e 0x13ea4b7ca31127b 0x306a2f2c5e50bda) (w 0x1a722f6c927131a 0x241a493c6ff09aa 0x13ec385800f096e 0x1a5e34b89c8920f))) (q (q (w 0x282c35b87571841 0x37d456c8a60930b 0x429a503c603139f 0x40407c87f313da) (w 0x3f3401d8f54946f 0x443c4978a3702ea 0x11642278f2b2216 0x173c2f68b13140e)) (q (w 0x29ec4948a771e92 0x28a430182130b4a 0x105c3be8a250a6e 0xbc448345ed945e) (w 0x166439f863107aa 0x27740ad8acf1dd2 0x133c6198a2f16da 0x11843ab867f0bda))))) (q (q (q (q (w 0x1f445058e250d6e 0x241e4c289ff16e2 0x30d2494cc35159d 0x1c2c2f68acf213a) (w 0x1cb43a583d513fe 0x19fc5b889070e56 0x282c71286b708c2 0xf563e58a310fa2)) (q (w 0x4264026870b09d1 0x197c1ea838717e6 0x17b63a58cf288c3 0x34b2483c7df07b1) (w 0xf4c6e045fb8bf6 0x261620b8d9687a7 0x38e2503c5ed13fd 0x143c2744a378896))) (q (q (w 0x4da287c4e70d3a 0x430a09bc49d05ee 0x9bc54b869b0dde 0x1df45de8b6512fa) (w 0x29e61eb89b6947b 0x13bc4ee8b75112d 0x28f43ee8a2716da 0x28947e5872b1d3a)) (q (w 0x105c4db83d506a2 0x1afe35f875714f2 0x38844638d471345 0x37f46c8826f1326) (w 0x115420b87dd144e 0x2df44db83d50d7e 0x1afe5b888f1140e 0x232244bc5cd1479)))) (q (q (q (w 0x36fc5dc811b04de 0x1f863f08a269193 0xf5451884551431 0x3cf2503c7e10f96) (w 0x2b2436e4a3d86a2 0x2e144a782c70642 0x16bc28585331116 0x2ef43d28ad70f6e)) (q (w 0x1df451e89871326 0x21c2163c41706a2 0x14cc06e8b850b72 0x21c61638b7c8b73) (w 0xf5450387d1145e 0x281e35f89ef0cfe 0x27fc3a583cf1881 0x28644db8a07079f))) (q (q (w 0x52469747e18fc2 0x29e610f90d0940f 0x33e4044870d01a1 0x26dc10f8a290fc2) (w 0x2b2622a82c68e1b 0x1d5c482870915a5 0x33e4358865f0e92 0x1c3451487e10d7e)) (q (w 0x40f45be470d936e 0x1afc4fa83d5159b 0x322a569c7e116e2 0x1c2433a4aef98aa) (w 0x1d243f08cf90cbe 0x1efc0f94b3d8d62 0x13ec51881990c5a 0x33d454b84b51b22)))))))) (q (q (q (q (q (q (q (w 0x4fc1b682ed111a 0x1334007823f04d2 0x2bbc49f831b167a 0x24144ff8351082e) (w 0x1afc1ea83870eae 0x1ac432f89b716e2 0x413a09fc7e119f2 0x2449f84cd0972)) (q (w 0x1d5c32f86b1027e 0x26dc35f83d5070e 0x7ce6b989fe827f 0x4fc4fa8acd134d) (w 0xf545b886bf0e1a 0x14f47fa413f8fc2 0x1c361a888a1147a 0x3de09f8ad301ed))) (q (q (w 0x3dc3f0870b19f1 0x1d5c48240f7827e 0x275a09fc6b1136e 0x4fc4ff8b6d058e) (w 0x197c3aa8a3108aa 0x1f8435f83d50cfe 0x424c1e746b196e2 0x278c2298203026a)) (q (w 0x1f841ea80f70d62 0x28d207bc9b716e2 0x28c209fc0f7027e 0xf5433f87551592) (w 0x28d432f813f13fe 0x2dc435f80f713e2 0x27c433f887081ef 0x4fe5b883d50d7e)))) (q (q (q (w 0x2dc41ea845516f9 0xf3c09f89f8879f 0x4fe4db87570d6e 0x4da358cb9b155d) (w 0x37f41638993118e 0x19fc5be84171b22 0x3dc5b887e107aa 0x1adc4fc83cf027e)) (q (w 0x3cba07bc9b70eae 0x4de2ce869d0236 0xf541c38903113d 0x6b470f80dc827f) (w 0x3dc7cb89b68eab 0x1d0444b47bf8d6e 0x7940848cc9037e 0x1ddc53c80cd001e))) (q (q (w 0x13ec6a485690136 0x270c49380c50292 0x9bc4d989d71336 0x1d5c33f8dfd058e) (w 0x372c1a886b701ee 0x127c10a820303ea 0x105c3f0849d063e 0x2dc41e787bf13fe)) (q (w 0x16e2438c3d50d7e 0x1edc7da84fd0606 0x2a5c58984fb14c2 0x22fc4608927018a) (w 0x21c413789b313ae 0x1df40208dfd058e 0xd4420b87cb1462 0x1afc33f87bf13fe))))) (q (q (q (q (w 0x3dc5b887e107aa 0x27ba2dcc3cf0d6e 0x19fc7cb89ff058e 0x3dc5b883d50d7e) (w 0x26ea163c3cf0d6e 0x1afc1c382c71b8a 0x2df42dc80f707aa 0x35ac50c40f791e2)) (q (w 0x2bc24781ee858f 0x330c5f7909a879f 0x123e086818f079e 0xf3c0de80991985) (w 0x1ade1638b7c8b73 0x1de41e480f707aa 0x27fc3ab874b0d7a 0x1afe3e88a2f144a))) (q (q (w 0x118635e846120fd 0x29723dfce0f1199 0x3892230c6bd08c2 0x203484e46bf8d7e) (w 0x5640a9862b001e 0x1c2c450813682b3 0x379c56b84611326 0x28bc2fc86bd1462)) (q (w 0x165c0ac89e108a6 0x133c1c3889f0e7e 0xf5450d813f0eae 0x44f741378f96) (w 0xe1c6e2858501ee 0x4da000c5ed07aa 0x1f4435f80010fba 0x1af43bc83c90bda)))) (q (q (q (w 0x64ff87570e96 0x12e02580550a1d 0x20a202acb8b2185 0x289209bc77d08aa) (w 0x1054858413f9ad6 0xf262038f2882b3 0xae435e870f19e9 0xf541c387df07b2)) (q (w 0x3dc0b0800106d2 0x1c2c83f42b998a2 0xd9c286446189b6 0x1184577800f17ce) (w 0xf646da8f990572 0x31443ef8e3f1a86 0xe1c3ab87490cbe 0xf54000836902c2))) (q (q (w 0x286215cc6bd01ee 0xf545188a251df6 0x3ff41b3c7cb01ee 0x1c2c52e4461944e) (w 0x118226dc6bd19b2 0x1f7c15c84db099e 0x18ac0af44db8d7a 0x1182286cacf0b2e)) (q (w 0xa7448344618d7a 0x41b48161070e 0x27ba287c0f707aa 0x1adc51343d387a6) (w 0x3dc1ea850f07a6 0x28bc35e87570ef2 0xf4e3958a250fa2 0x18ac518830113b9)))))) (q (q (q (q (q (w 0xf5451784fb123a 0x17e43e8800101ee 0x133c2cb8a5d0a76 0xae435e875707a6) (w 0x18ea180c4db0e7e 0x37ac04287cb1a72 0x118456784cf1b06 0x3704136872b0e5a)) (q (w 0x13d415c800106d2 0x9b63ef830109ee 0x11847f282b71b05 0xae613687df0602) (w 0x3c3de81530c75 0xadc04280790d3a 0x133c6c18acf0b2e 0x1af43ab873f07a6))) (q (q (w 0x9b418084f709ea 0x1546df426d8572 0x1bbc1b340558efa 0x1f7c1ec88111642) (w 0x5841c3826d144e 0x3dc1ea800106d2 0x3812000c7dd0d7a 0x114c84940f784de)) (q (w 0x10847e387a484db 0x365c0ed8be8856f 0x27fa15cc3512036 0x6a41b74301879a) (w 0x10741a8907d177a 0xf363be8bca86cf 0x1df441584551671 0x15fc0a9859a87a7)))) (q (q (q (w 0xf6622a909287ab 0x11861a884551789 0x8a26dc44b2231 0x18ac0cd450f9d42) (w 0x10e44ff419b8afa 0x224436c88e48873 0x3ec0818e1d179e 0x365c3d4871b0efe)) (q (w 0xd442118e1b114a 0x25ac53a89751006 0x7e43028bf08bdb 0x226a0fcc5a30bb2) (w 0x108c2f688a50a4a 0x354235bc96914da 0x49c53546bd8292 0x29b42d18e6d1c76))) (q (q (w 0x27fa35fce3b12d2 0x18d481a4327864e 0x1c3e2658a068e17 0x3dd23a4c6b91b79) (w 0x37323a5ca611c0e 0x182c69e47578996 0x1ef68898f2a8f53 0x2a12302c6050d7d)) (q (w 0x25d44b488a1152e 0x114c5e446bf88aa 0xd4c17c8a568fc3 0x173c6fa84a50e46) (w 0x29b4462836f0bd6 0x20cc41c8b130ff6 0x16941098417106a 0x20a660089fe9023))))) (q (q (q (q (w 0x20d440885d50ff5 0xd861b089fe9023 0x1dfe3bf85cf14ed 0x27fa419c723056d) (w 0x1f8c52c4835917a 0x21c62c2876f1073 0x1dcc4b490f5206d 0x33da448ca2b0b4e)) (q (w 0x286474388978d12 0x1ecc4b48a971122 0x28ac09685a70ee6 0x22465c690328f67) (w 0x25a451386030d09 0x224450c88710fae 0x4b42d38a2b0f66 0x1a943e390328d0b))) (q (q (w 0x1ece34285a71a7e 0x1dcc4b486b913f5 0x1f6450c48718b4e 0x1a143d988711123) (w 0xf1e1e389fe8d0b 0x1ece10280ff0bd5 0x129455782d71f45 0x1fba438c4132012)) (q (w 0x227e4e48697015a 0x27fa21fc43f13fd 0x95c4ff426384c6 0xdf61be89fe84af) (w 0x27fa1c0c38113fd 0xeb44ff4385870a 0xdfe1bf89fe875b 0x27fa1dbc3b713fd)))) (q (q (q (w 0xe0c4ff4437886e 0xdee1bd89fe8707 0x27fa45eca9b13fd 0x4544ff48c594be) (w 0x4661b48118822b 0x27fa086c10d13fd 0x44c4ff410b8216 0x1d4e1b487528227)) (q (w 0x27fa3a8c75113fd 0xf2c4ff43c5878a 0x97612e89fe8797 0x27fa1d9c3b313fd) (w 0xd744ff43b5876a 0xd7e1af89fe86bb 0x27fa218c43113fd 0x97c4ff44338866))) (q (q (w 0x99613289fe84bf 0xf82133c26713fd 0xda41ee43e186d2 0xf6e1b483da87bb) (w 0x27fa134c36904d1 0x110c4ff437986f2 0x110622089fe8887 0x27fa481cb1713fd)) (q (w 0x2f944ff49059682 0x1dd63ba89fe920f 0x27fa4cdcbab13fd 0x2fbc4ff49a7976e) (w 0x26ee63189fe9367 0x27fa4e1cc0513fd 0x2e4c4ff49d797f6 0x27d664889fe93e3))))))) (q (q (q (q (q (q (w 0x27fa4fccc8313fd 0x31fc4ff4a07988e 0x295e63489fe9437 0x27fa52fcc6d13fd) (w 0x24b44ff4a6b9996 0xd6e1ad89fe925b 0x27fa21ec43d13fd 0x35e44ff4a8599b6)) (q (w 0x2b3664f89fe9537 0x27fa569ccb113fd 0x2ad44ff42e785ce 0x2c5e5c889fe956b) (w 0x27fa590cd5b13fd 0x37ec4ff4b39975a 0x2d066e389fe967b 0x27fa5c6cc6b13fd))) (q (q (w 0x37e44ff4b919bda 0x2e6e73b89fe9727 0x39c25d5cc7b13fd 0x3a644ff4bad86d2) (w 0x2f1677789fe976f 0x27fa5e5ce9713fd 0x3c8c4ff45bd8b7a 0x2f967b089fe97a3)) (q (w 0x27fa5f3cf5b13fd 0x3f544ff4bef9ed6 0x2fee64489fe97e7 0x27fa366c6cd13fd) (w 0x1e7c4ff4c019f66 0x30167df89fe8f3f 0x27fa60dccc313fd 0x3a6c4ff4c219c52)))) (q (q (q (w 0x30fe7af89fe986b 0x27fa57acaf513fd 0x3f7c4ff4ae595ca 0x2bc657889fe9883) (w 0x27fa623cf0113fd 0x3b644ff4c519f72 0x317684489fe98ab 0x59262fcf5713fd)) (q (w 0x1e244ff416586d2 0x318e1b48d4c8f13 0xfda634cf9713fd 0x2cdc4ff436986d2) (w 0x1d3e3a789fe87ef 0x27fa59bd09513fd 0xdd44ff43ff87fe 0x3c607889fe86eb))) (q (q (w 0x27fa075c0eb13fd 0x2d1c4ff41df83be 0x310e62189fe968f 0x27fa635d10513fd) (w 0x37544ff46978d2e 0x44608889fe98db 0x27fa63dcff113fd 0x43e44ff4c7fa0c2)) (q (w 0x123e24789fe9907 0x27fa2dcc5b913fd 0x4515489f913e 0x5c2643ca2d13ff) (w 0x118c4394c898682 0x1fcc416813b08ba 0x9041b94007800e 0xe4470c8f0688bb))))) (q (q (q (q (w 0x117c33e446386a2 0x322e0809006905b 0x9045d1845f08c5 0x316c5494463848a) (w 0x168c2f6876e98b7 0x1adc32445ed8bb2 0x25cc56385ed0c02 0x17b62d185d91c76)) (q (w 0x19264d98c291835 0x315235bc4530945 0x10c41c14c5595ea 0xf145c64c9186be) (w 0x327e2d29114971b 0x3baa410c40b1041 0x31943e14cb18c66 0x351438186c10d46))) (q (q (w 0x165c39f873b0b32 0x26ca381c4cf0ec6 0x2eda1e7c5b9079e 0xed41d645b9846e) (w 0x29b4609874698cb 0x3caa3a3c8bf1186 0x23943a38dcb2092 0x1694301820d1116)) (q (w 0x2a0a3a3c5d70ba2 0x2fa44f68bcf01fa 0x387c65e844f1e56 0x443c4978dcb2092) (w 0x1694301820d0e8e 0x1d1e74683e881fb 0x562461c71b184d 0x29d42ef415988a6)))) (q (q (q (w 0x232c2ce45df9626 0x24be6c5815f215a 0x9c5808fe92269 0x2862541c9310972) (w 0x330e22a8c138fc6 0x124c4e480ef1b45 0x178c3f388cc998f 0x36945358a7f001e)) (q (w 0x225c6724cc9843a 0x17e46638cc9144a 0x2a5c2b586d314c2 0x27744ba8969118e) (w 0x330c5e48d010ede 0x1db433889ee912f 0x233451586a50da6 0x56c0078a0b213a))) (q (q (w 0x28c43f3859902a6 0x1f8c3e685e31432 0x8743ee8657145a 0x23366d2856b0c4a) (w 0x18fa5e4c7cd1461 0x14cc61185db0b5e 0x32b445f8a9714c2 0x28c422a877d198e)) (q (w 0x72431e80ef0f9a 0x272410284930b0a 0x1f5c51745af919a 0x28b22d7c5af0c7f) (w 0x1f745188a2b1f1a 0x2cbc3e684bf099e 0x16be4f785af136e 0x252c2e682271345)))))) (q (q (q (q (q (w 0x28c446382279306 0x42cc3b687cd12ea 0x1f745178a2d01de 0x56c2cc84cf0fae) (w 0x18944f785af1416 0x1f8c50c88cd1392 0x3c942e98fee8b5f 0x2b0a656c983065e)) (q (w 0x1a9c51484b50dc6 0x1ccc5188455195a 0x3bc2cd8c8d0e4e 0x1f5c0078a2f0afe) (w 0x18f446588e709fa 0x28b436989c90b0a 0x28ac54f8a190fba 0x26da473c599099e))) (q (q (w 0x81418f800d2152 0x17346118aad03ea 0x6647cc80a50b96 0x1c9c398873309ee) (w 0x15fc0a9859b11ce 0x3c5c4e480ef001e 0x28a42b58da5119a 0x72435286a72166)) (q (w 0x13de33f84930c4a 0x107465685db1305 0x239c46689c891cf 0x16140e4863d09ee) (w 0x1a2451544f788aa 0x37dc3e3859515a2 0x1dbc4b48a6d152e 0x44bc09689ef0da6)))) (q (q (q (w 0x1f1a561ca250c06 0x37dc13b8a2b0d72 0x180c897812d12d2 0x44bc3b78ac3144a) (w 0x37dc7d485948f8f 0x304a561ca9714da 0x39fa4fdc6b913f6 0x28ac859827719ee)) (q (w 0x25a44fd829d025a 0x289c8978a250ede 0x330c66f49fb8f8e 0x1f1c51386d3144a) (w 0x228482e8896991b 0x28ac609876f12ea 0x28bc3e38a27191a 0x27bc8978a250d0a))) (q (q (w 0x1f74516468593f6 0xe343908cfc8f8f 0x25d44b488a11662 0x1a8c352913293f7) (w 0x15fc0af831715de 0x157c2cc85970e7e 0xe1c3428763099e 0x119c64381611456)) (q (w 0xf2c1bd415f93ba 0x48451245978226 0x203c29f87f30ece 0xe2c505895b053a) (w 0x112413781610236 0x417c24d453f90e6 0x13042bb8e6d02de 0x2684536883b0b4e))))) (q (q (q (q (w 0x25a45988975118e 0x942351c6a70eda 0x16cc3ce8cb30542 0x36c21588e30efa) (w 0x40c482f80d901f2 0x21d44ba883b02de 0x1fc44548be910a2 0x24dc76d88730fe6)) (q (w 0x2f2206cc76d12d6 0x12cc5c386df1e8a 0x41d45d88a2709da 0x2a5c3f986a301b2) (w 0x254443988dd11a6 0x12541f2853f10ea 0x196c4b589371db6 0x11c24988c71342))) (q (q (w 0x25a45988e5f154e 0x1a9c3b6897510d2 0x369469c40d98ed2 0x94651889dd18de) (w 0x41d435f86b7144e 0x203c76f827f225e 0x216429f80d90022 0x1da424a83e517d2)) (q (w 0x397c02388691076 0x26842498aa7097e 0x25a45988975118e 0x1db44b589371db6) (w 0x94206cc65b0d4e 0x14b42988f7303b2 0x41d45d88a2709da 0x4476f912f0b4e)))) (q (q (q (w 0x212c41d865b0ed2 0x2a9c25f8a9712ea 0x1a9c3b689691662 0xa7c276903883b3) (w 0x335c351895b1762 0x234c46e81d90fe6 0x11c450887310ea 0x2cc44d08aa71cbe)) (q (w 0x25ac49b8edb12d2 0x231c06c84a30cb6 0x766353876d12ea 0xd6c1ae85730f15) (w 0x282c4718a31145e 0xfac1f3818d0816 0x196c0ec840721d2 0x25ac33f86630cc2))) (q (q (w 0x25a454b89751142 0x76606c86a70eda 0x1d7c09288650b41 0x162c59b8a251416) (w 0x238c5188a2f0ae6 0xfac1f3818d0816 0x94608d84bf080e 0x131213fc8650b31)) (q (w 0x289413f87bb0a5a 0x397c023812d024a 0x21cc46e811b097e 0x2a9c06c81d904a2) (w 0x19fc3318661152e 0x2cc44ba88c71342 0x25ac49b8edb12d2 0x9fe32d86a70eda)))))))))) (q (q (w 0x22d41f2c7cd144d 0xd746f989dd024e 0x1b7c19784171462 0xa7c6e8866f0a12) (w 0x254413f8a0b12b6 0x76408d825110ea 0x196c76d80d90946 0x24dc33f86630cc2)) (w 0x11c1378a9712d6 0x231c4d08aa71cbe 0x1db44b48b3112ea 0x478d4e)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(3,1744443222983347055652775141621764),(6,68010157747890537482051728),(11,314468205850280745918492221481),(12,5679748155003158620277343967625221),(16,13208337187768711176199),(17,7674638256168252850309),(20,887310291930628229),(21,544755279439118145865691381904),(22,125355601207437),(24,98417364869254),(32,4685909879624235917343),(35,299614738767585607312646340633),(37,8560329701575210754183),(39,7932969247039242313863),(40,62266801009150399167463567),(41,113260906021007),(42,38388006954214600514904086),(45,1040432129908023431),(56,6383334645262242160775),(62,106115153993780),(71,66498484090639526938181777),(72,13135104154777997049892),(73,32704221404320528530968475187687253102667914952708),(74,84628054247701536751951879),(78,8707854109071897763973),(83,4021840617514677665836),(90,68009715161149554038136982),(91,762589200042650530362150666244),(92,549710363109187388973622886534),(93,515045321926098099812703469702),(94,136905708437688),(97,7637744768021773295756),(98,1121516718168203417),(99,52896666541324006669254792),(110,4095636594410358423596),(111,39555880058372044848439827320181394541194028326916),(113,10920940888539839766533),(115,57429880105953286979477646),(116,98416291004548),(117,127008962437172),(119,105563586273341),(120,1044961022799355956),(123,1148545463832068135),(126,2576106208142118839890548996939801),(133,84122639949876),(134,86321663205428),(136,869289847180959796),(137,84122639835188),(138,86321663090740),(140,702643465285042229),(142,1787946096174227460),(155,4686035998006323896349),(159,64682217385380667170676761),(172,2398324456700885835801),(175,4564091868162346552633103170854937),(178,1139537709519003701),(180,1720444882952659003),(181,26125390024826175387184786943403835493996145197060),(194,1032478867289171909012273487901),(195,69790189732680891728546416555546869778),(197,10404369013426366930965),(198,1720444884026376251),(205,9224362949183750496415),(206,981889732597473426),(207,995397782834733202),(209,21104030033898921098614673870168686621),(211,86441664369572614550757395),(213,36573843384974869593858077),(214,11806488233050628382752),(215,628928551690120832570972708888),(216,1819489987478298665),(218,549708248595942827329437540497),(220,62870636581021727692275848),(221,66800826099900788803485832),(231,11806488200064138600480),(233,68623971400984126718800201032629690372),(234,16711606425),(237,8052884153005523859052699559600149),(238,67405731857672160349945996),(239,71939794170730649237241908),(240,557121078272726585324201902213),(249,9187325323304106098740),(252,4612231007314452406301),(275,3568425521621356151583980035587671713535827997),(279,1044962122311065775),(284,4612231007312170688537),(289,13909308957866978517030),(299,95119098552372),(300,9113547359708362563741),(302,92919806599220),(303,125905424130100),(305,95118829854772),(306,125905692565556),(307,125905155432500),(308,774711505958502453),(310,37781330187413862662529046),(317,1052364497245899770231578312751),(320,274853519207667371243443904518),(321,30829748465705265861550086),(330,88521223381008),(337,74356280566225577106915463),(338,36573843362462369485029408),(347,114859316620756203868667949),(348,51513832128326560638222427171619938329),(349,5172482445883365844188034225176712),(355,58033125377500208186187801),(357,38083487868852574695555102),(358,220455974060076),(367,11363685274753373151252),(370,12819341489),(371,828750302635139124),(375,8191345248066774179987),(376,8560329705974398378119),(377,138554371768461),(381,4237620758465098451033610514230931155094831136),(384,136901614182452),(386,51509329277412593564895366843241381892),(388,1148544913472413864),(390,693282995252730980567636713477),(391,8486529181490973843486),(395,122060220457095),(396,1697926886896533596),(397,131401304367238),(398,71939609487087990285262993),(401,27203819665191654117556273),(403,9002857885867223064628),(404,7261635009754919340917610303512674),(407,4686036011203483729982),(410,9408947493957323702462),(411,64986183027920525952336004),(412,42207532655818064186526380050776989832),(416,1787959290313760772),(417,69822587372734632724521113),(419,314473344043282059563471659049),(429,16442687540),(430,12282388532),(431,12550823988),(432,12013690932),(435,940927521831035315783253532701),(436,5111711971772292256281481385705525),(442,8707894651364148551732),(443,8523251546600273862791),(444,103914923008052),(445,846777896022474804),(446,9002857885867223318580),(447,9002857885867223187508),(448,9002839868169239298100),(449,9002857882567748780084),(450,828757449729155124),(452,4021840609816753848364),(461,83571004678233),(463,74357129229051205103542439),(466,855785096552431766),(470,9076653869361651695668),(472,58488547073515932024524567287716642844),(473,101717107875892),(474,101717107744820),(475,136901614297140),(478,7084121734787014844445),(480,136901614297128),(482,106115288604724),(483,106115288473652),(484,2068966730215651793863039443591174),(485,101716168220724),(486,38388006945207401125904416),(487,5172564142671518223299024740556852),(489,5152182697259080076884571146649632),(490,1108007568553533587),(492,38388006751547119590703126),(493,9150449853405433495605),(494,9150449853405433364533),(496,9150449853404493840437),(497,118211594346631),(498,2089056),(500,7748194933777994114737284432904236),(502,106389051217824415813468175),(503,4575283464424686755886),(504,38093843180017010050518352020438072711783230119942),(505,130870721258093759498174490),(507,9408663729242681434164),(508,138001394286764),(509,105015240130715),(510,8523224525002509590663),(511,609140250887782074881311670324),(513,130302598054029),(520,123153423212569),(524,314473343821889584590173216793),(527,2250741493063529701382),(530,314474553005990655443782287404),(531,9371954918371362455710),(532,37479061866046405432672284),(534,19345137664825822487609374),(535,106115557081245),(536,103916399468596),(537,139100906020916),(538,139100905914525),(539,106115557072948),(540,106115556941876),(541,139101174472756),(542,7932969250889076490292),(543,103915459944500),(544,139100905906228),(545,139100905775156),(547,9408947493956987871391),(558,11363464594522804396052),(560,38385793119740276307656724),(561,767561209781089096344594063385),(564,122113314269277611119419424),(566,26598766387497142648471569),(567,36573806527533662142373929),(568,76473561164703735578198173),(569,314465182133594509408584589334),(570,106115691372716),(571,58337607600936672474431647),(574,38386973832963681350451225),(575,7932969247588931018888),(576,36573843362453022361042952),(579,140200551743647),(583,631416521322206814367086944308),(589,90552450345192616044453662672920748091871864843059219),(592,314474552378630200908149293088),(598,869278850789572744),(605,1031444175261311109),(612,1148555359436914878),(619,8264852992934283845665),(621,1751935993403334700),(623,9076847541189870796937),(624,127558449938628),(631,85770296369245),(633,224306412503116),(635,4564074523098005924599050870988855),(642,1445725307562344510),(643,1711436586065436741),(646,40878446649287331345985169392615440518),(647,7674683292164526555269),(654,14094442994028134785086),(655,126035202730826948493983789),(656,8707800064226497757277),(660,1720444885033164879),(661,122060220588167),(666,562209947727087625842204203496954823041094),(667,16711606296),(668,1044960471768170628),(670,11437373169107428777991),(674,7637807818416556556438),(675,77076954032733892203765910),(676,8781663611061588770958),(681,1044958823038181559),(683,7637672709877039988872),(684,123324527485177723525644364),(685,123709689569425),(690,123709689569486),(700,886454532439467932373360123908),(701,1751949738842415122),(704,93394205601230858849075253),(705,130857387729111),(710,933445176853336177676560818217),(715,6936736970222039244852),(716,122060220711062),(719,140202162249863),(727,123709487906975),(730,1801492083522560018),(731,7563885733583007129735),(732,1013416029299187764),(733,14093884498192760496175),(734,1031424930250530868),(735,74357940935342691024519315),(737,628947897159989211547749826710),(738,77077101530108795473338518),(740,1103486374659940518),(751,126035128867268016761905172),(752,139103322218702),(754,139103053660317),(755,115464222261428487545389103),(757,96725429056282854917668884),(758,309521583406448604964677025821),(761,138553499295900),(763,3088737),(765,12618009845614873600022),(767,13208332683068297371689),(770,4612231007314452406297),(775,12617982822367774367769),(781,1837515932202229766),(785,1148541614467727558),(787,8301967182756440096913),(795,14093884489946221633567),(796,8265145769249180598430),(799,1843324),(800,1022576255403432186992226877477),(803,108312969494662),(804,5172559195142638352926123196817460),(806,15828247720897538654240),(814,224307217989731),(818,130870057143776410199203876),(819,8228216230858358964254),(821,4203837489187585591071409857254689529898795039),(824,7647018130938571280943393435738153),(827,1062977070777794724),(829,113945944534679554819080245),(830,6287861431433450082987026082316294),(834,963840147366273049),(838,59488632185676630853764878438213296135),(841,26296424243129542303227924),(842,19647332212727234408218646),(843,81922609283100),(846,1071984270166769830),(848,13208364209366676987945),(856,7708197100478522779962657584095268),(862,7932969247588931018900),(869,1121531562514907305),(870,1031430428882436148),(874,1724914395572043808),(884,1139536613564719249),(886,1652882090032988199),(890,14093884498192760430639),(891,1044962121573073032),(893,126035128835757662777286697),(897,1148544913472413903),(898,631419546256333135841051639974),(901,77076658808251026444042385),(902,71946230002444430340019658803351011332),(903,118211392823449),(911,68627358568342417009362104317175578664),(914,405366852517666837),(931,4259921471595435760966903779473255261106700320),(932,130857387614374),(933,63473212974262819592171896763876474910),(935,1139548706783264820),(936,16443547700),(937,1135043461982748725),(938,53171696006934859954622605941270716448),(939,968387732492722311),(954,1121499673590530100),(955,1040453574142902404),(959,37782510954695860020543520),(963,11363649242107861958661),(964,7121289979352054923316),(969,11806353092076122742801),(973,36573843362444225194147860),(975,1040432130579152948),(980,113945944516662409074057247),(981,127008962699471),(985,96725429056282854917644313),(990,67133721417262192591261321829009555488),(991,1044958823239434373),(995,1843320),(996,7647042894575060158912772199399479),(1001,11806208974137992618001),(1002,1769943792292634630),(1005,6937351643846813355839427004743687),(1008,37783396371375504448806937),(1011,68010268689594547740868765),(1012,38388006895662306659917849),(1013,70126220901775185808523398),(1014,37781330218940160975093792),(1015,62870636653085369849487502),(1016,213858904293420),(1017,222652312633348),(1018,3318039),(1019,224851335888900),(1020,860288146155643045),(1021,15385147558008749203476),(1022,7261974179028521453763783190454304),(1023,1121530463204597913),(1024,216057927548972),(1025,3547445),(1026,240188780625143531241661005846),(1027,3252489),(1028,3318025),(1029,222656205463556),(1030,1786065),(1031,89464348029139843910148101),(1032,46691668908190594248489443575610941460),(1033,38388006873149807692054560),(1034,314474552489432276835808804896),(1035,3318031),(1036,3350799),(1037,3547409),(1038,6287802010311564384735479185162244),(1040,1842040971433844782),(1041,11806479192865621934111),(1042,609134509523296185109586370705),(1043,3318037),(1044,1121500773102043188),(1045,37783433354935644885319712),(1046,6287861432944607357505312550699014),(1047,16980549684),(1048,3350807),(1049,114859316620756205881958445),(1050,1121499673590276148),(1051,6247591280041382783849506246402068),(1052,117660697174105),(1053,3547417),(1054,3219739),(1056,1824027674583752780),(1057,3318043),(1058,1783495277937418316),(1059,9371990951015598104741),(1060,232751467765222564116929134614),(1061,3547423),(1063,3219749),(1064,3252517),(1065,421966752096641590490151750466759366475797),(1066,886396201694690895436865437737),(1068,3252519),(1069,7932955736241568268447),(1070,1040449725516931225),(1071,2576165632589104088524123466432537),(1072,89767428043307229095829545),(1073,9408879910273146044591),(1074,122609975935006),(1075,3481897),(1076,3547433),(1077,14646976032994075500562),(1078,945856316234855744563084771390),(1079,7674624745370176069774),(1080,63144820933465520093632123325903118368),(1081,222105241501740),(1082,224854020571180),(1083,126035017979635242799349786),(1084,213861052039244),(1087,36573843362444225194131464),(1088,4464580466589988847624),(1089,1581180),(1090,1015872),(1091,216060075294796),(1092,220458121805900),(1093,222657145061452),(1095,7084252354570109820981),(1096,2072640),(1097,945857525197613888833510654014),(1098,886468435123296014099766976591),(1099,306282212746431114712242197496987237384217),(1101,12618126940854452674630),(1103,4219177004745321274628355721166876),(1104,3547447),(1105,1787978535861379090),(1106,4612235524108555321404),(1107,1837518131762454546),(1109,1004422578101125279),(1110,53171087447981879751596916085639864337),(1111,9408807852679108116639),(1112,106390084249003342296252433),(1113,106390084249006641569603613),(1114,8412152194057900466201),(1115,12953534641),(1116,314474552489441284032781590545),(1117,3350847),(1118,56825417196149820548546612),(1121,37782510954694210417598493),(1122,6936804526965497307188),(1123,3547457),(1124,51512290927688938728386912515430735925),(1125,119861197504711),(1126,123709487833245),(1127,89464348038143194538647559),(1128,14093884496543492988990),(1129,3318085),(1130,8301823051074750234764),(1131,38385793119740276307787798),(1133,3252551),(1134,3318087),(1136,126045163959114853190877234),(1137,1878068121400131634),(1138,217709342736460),(1139,172884214037699963453313920239611280605213),(1140,127557107327109),(1141,1139538264443338916),(1142,37783433323410446352719904),(1143,127008492937366),(1144,2039932),(1145,1108003719927685279),(1146,3318097),(1147,3318109),(1148,7674633752569565028492),(1149,8523224525002106986646),(1150,27203708975712865310089260),(1151,4464580475937112850464),(1152,126034354072493372836585513),(1153,9334881264244320534580),(1154,869281050014056500),(1155,9002857885867558862900),(1156,3514711),(1159,38387859353240412604334111),(1160,3542193746400837730332),(1161,127008693756039),(1162,1044960471164190852),(1163,1032473428561901739074327486470),(1164,1134992872366907445),(1166,140202431144134),(1167,314465182133594508309005803540),(1169,762589200042650530363560067078),(1170,11437274089915827929119),(1171,1044962121573064870),(1172,1040449725516931204),(1173,1387141674538803220),(1174,604183654732187160241427783732),(1175,4990029900503500701046394720551058),(1176,125909181988997),(1177,11437373174605322534943),(1178,628943061603883831368224251945),(1179,3416421),(1180,3691784822940294361216161908531254),(1181,1071986469256954001),(1182,5829743153170881191989),(1183,609136625549358428175966994566),(1185,3449191),(1186,3481959),(1189,11806479192864413949969),(1193,572005537026596895),(1196,4686035992508094652447),(1199,36573843362459620236214292),(1200,1860053722890649650),(1201,4464580473187998277652),(1202,9408668240540568223894),(1203,36573843362462369619345440),(1206,3121529),(1207,9371657626911563587637),(1211,4464508418343209238560),(1212,36573843258872980180303901),(1213,4464580475937247166496),(1215,63475357754257671850197139),(1216,38387859353240413409640479),(1217,4686036011203080978492),(1218,11363757335096324431892),(1220,3137845),(1221,123708347064456),(1229,609140250592629652908191940660),(1230,115461677083684206663426110),(1232,886461786031288140784654999584),(1235,9334881264244320411700),(1239,702645111263600673),(1240,711652310518341665),(1241,103915527053364),(1245,846777894210412596),(1247,4706090994733196705770627907698743),(1249,1148518520964980788),(1255,314474552489441271389002047513),(1259,9002839868169843277876),(1270,84628054391816724827807751),(1272,139100905914420),(1273,455608181404255965171851526174),(1274,9408668240540165390388),(1275,1035953269896061033),(1276,9076626847213594787892),(1277,933438225492831272879117377574),(1278,51509349549918677013035279974718914564),(1279,2039910),(1280,299612925157436709689281183769),(1281,314466089676631050460145819670),(1282,2535462150797482577205063485456408),(1283,73751264200040209642987572),(1293,8449437545956878884916),(1307,4611978784842451255318),(1310,130868618329269356340879401),(1315,1035953266741813289),(1321,11806208974138932199455),(1322,11806208974138932191261),(1323,1022420481855488052),(1324,123159664599129),(1325,689131017068421254),(1326,1044960471835836614),(1327,1022418281489924148),(1328,1720444885033271358),(1329,14093884498192558907423),(1330,6383316631413488566420),(1331,1720444882952806462),(1332,10268852361),(1333,968361341596360756),(1334,3383639),(1335,113945095885355379520225302),(1336,3383607),(1337,14093884498192760234015),(1338,3416445),(1339,309521885637935054162676383776),(1340,7674561691126296838279),(1341,309521885785522518650746675232),(1342,7564052382712138514580),(1343,8302025743298779676831),(1344,30829932870091758138081284),(1345,70126147159862378591600773),(1346,968380035038961716),(1347,115463853326531619520241686),(1348,970653194309637077697504329769),(1349,1013432525530955935),(1350,123710025072799),(1351,12617996333166656643094),(1352,1396149973036736534),(1353,1720444885033402462),(1354,1148536116573626521),(1355,3383679),(1356,314474552489432276284576596023),(1357,1139542110049198132),(1358,87421443301508),(1359,123709488226454),(1360,67798660490772863008425709341061152785),(1361,15905816676),(1362,1108009217821393103),(1363,13208364209916567396422),(1364,38388007003771790749605943),(1365,93696437038112420380680239),(1366,38388006873149807222194205),(1367,14020088513050138124341),(1368,8302025743298712887456),(1369,240188780772721991280060792854),(1370,9408807852679107960884),(1371,106389936675054051826204704),(1372,67102135271650004401569934),(1373,2287643992259098345492),(1374,9408668240539762811030),(1375,9408668240540568117398),(1376,1139544861513105604),(1377,8377209640306520280664074363527190),(1378,115758484614792717451845673),(1379,3514721),(1380,38388006918185803495940137),(1381,15827743316089871400992),(1382,1121500773101920308),(1383,127008023134358),(1384,945889557857576023181557948438),(1385,4624934140076169104380334099824692),(1386,122060220391559),(1387,14093884498192558989367),(1388,3137857),(1389,869283249036443676),(1390,56826403584211638981391907843089678340),(1391,2629943),(1392,57429843203460139597349006),(1393,127557107744904),(1394,1112492474402766900),(1395,212942311368808125136680042500),(1396,127556637565063),(1397,1387138925356941332),(1398,3320765255823988736044),(1400,9002857885865813893172),(1401,118210855846020),(1402,77076068480920418014887988),(1403,9187523502030755905671),(1404,7933045821429597528223),(1405,4464508412845046923284),(1406,9408695262688423854230),(1407,3449175),(1408,15369609380),(1409,32946549349750620708782124),(1410,1441256888481480736),(1411,5866771764703707406471),(1412,86321931657268),(1413,84122639171612),(1414,127557107761288),(1415,123614657439076978249580550),(1416,105015844151461),(1417,3416373),(1418,1108003719927292039),(1419,8449437548707335872564),(1420,7010591510958125162646),(1421,140200551833772),(1422,88520954478656),(1423,8560158546095726952584),(1424,8449478083852492767284),(1425,725163659088871452),(1426,3449209),(1427,36573843402994766265524241),(1428,21542936680),(1429,59152755433121046056936124568792580132),(1430,1013428127349784711),(1431,1013428126947205273),(1432,3383655),(1433,1720444883154198590),(1434,950360688727212182),(1436,8449437545957482864692),(1437,1144045712428294318),(1438,84122639843380),(1439,106389051208817217095868447),(1440,604183654732187151995224883252),(1441,118207768879236),(1442,84122774044702),(1443,7932928714642998607924),(1444,824242854582861956),(1445,100615582834820),(1446,103367622126017478889357334),(1447,869295894495019144),(1448,13909313432329279291428),(1449,37783433282871452972195881),(1450,37783433282875301464260644),(1451,37783433282875301464145940),(1452,14020097521897922011165),(1453,11806479192864883712025),(1454,720660063086346385),(1455,869295893421146257),(1456,828750302903738501),(1457,4686036004055584063548),(1458,314474552304843223513463930918),(1459,14093884498192089227295),(1460,136901614051380),(1461,136901613223960),(1462,4686035998006323879967),(1463,11437553318590417354790),(1464,2039872),(1465,707149264137011332),(1466,86321931657350),(1467,113260906135695),(1468,38385793119740276106379296),(1469,7261974179330826700152283356323872),(1470,2039934),(1471,314474553374930043264500744252),(1472,6789122481387425824901),(1473,6789226065828391362711),(1474,4095636601008770613294),(1476,79169199677481),(1477,3137847),(1478,8707894633221066137652),(1479,31133160660864922755940356),(1480,8449437548706731819060),(1481,9408636702147627589684),(1482,106389051217824415880945733),(1483,38388006895683748747452445),(1484,1387141674270367780),(1485,7932928701997742448692),(1486,103367843486943064869191750),(1487,1139531116677685405),(1488,1139538264443338957),(1489,1396149973036736550),(1490,13134545706772720951337),(1491,314473645795076575262272897056),(1492,140203236540631),(1493,6789122479187865673780),(1494,85771907293237),(1495,631423173033954123608812273836),(1496,886463599641382996314285588558),(1497,89464348029142593159110694),(1498,74356059178275094559817878),(1499,869282699281473588),(1500,11437553318590417379366),(1501,7674633752569565028488),(1502,1711437685778513980),(1503,38388006895662307465281567),(1504,11437445232199360462895),(1505,520008286142058536432497507153451594473534),(1506,1112492474402897972),(1507,9335178530961013309619),(1509,9076622339214444511284),(1510,51509674068472335329081600336944316420),(1511,218254266122244),(1512,9076653868810956357684),(1513,77077212197062438848536726),(1514,84628386437713650757320721),(1515,74357940935341591244529842),(1516,1012719580189832881592311422996),(1517,1071984268623085677),(1518,1144019871287582878),(1519,59489889652982095515754827656871903248),(1520,74355948497810652302508182),(1521,36573843258876828940754973),(1522,1139511321576022068),(1523,9408663730891948998708),(1524,217707194990636),(1525,886458763938104537795170590758),(1526,1022644862607760086704482541600),(1527,9408663727593414115380),(1528,4464548966684787671072),(1529,628947897897719350260078379060),(1530,75566055071195379098968221),(1531,217895582757038166813528195080),(1532,824242854582960260),(1533,8523251547150365147188),(1534,11806208974138261053457),(1535,8117414155484079988869),(1536,5608481308422950846488),(1537,14020088513049064284205),(1538,8523220017003157962804),(1539,68626080974631974412685323056840368150),(1540,7221260807318735326679160785797124),(1541,1720444882952634419),(1542,9408965508355497320607),(1543,9408947493956786569375),(1544,11437274089914821238809),(1545,1843264),(1546,2843679887551635504371544995612674786419245094),(1547,76471568700152851494854813),(1548,37783396443447944108728380),(1549,9408623198495705374772),(1550,1396146124611698710),(1551,13909241396176657391623),(1552,56826302639865358808408116),(1553,38388006873149807557795872),(1554,1121531010141839510),(1555,37783433305411993647718429),(1556,66497856833787026402869393),(1557,16712114228),(1558,1040455223410835663),(1559,127008694296791),(1560,1108003719121903763),(1561,118210789040275),(1562,1031427681043161140),(1563,36573843403010711197777952),(1564,74356280539203979342659716),(1565,38387490413869084560539692),(1566,886468435123296014099766763527),(1567,4462585730052564090721055274074164),(1568,6789185535630768283700),(1569,9002835359620735737908),(1570,828754151395762311),(1571,1139511871331786804),(1572,8523409190179820527769),(1573,51509674068472335329081600336944357380),(1574,828750302635278469),(1575,19647369056666439204921348),(1576,1044961022799028276),(1577,7932969247039242313876),(1578,77077544220446314779017268),(1579,38388007003775639376035900),(1580,4686017978110256078873),(1581,38388007003778938716274776),(1582,604170356326697856800236478516),(1583,8523251546598998745140),(1584,38388007003775639510253630),(1585,614076294640225621443714646069),(1586,9076653868809882615860),(1587,1044961021390258340),(1588,1121523864993734708),(1589,74356280539203977664962612),(1590,7932928706945544773684),(1591,1148541614467629206),(1592,702640713217089569),(1593,127008962699430),(1594,74355727132375417770549383),(1595,999917328870596761),(1596,67102135271649454511538321),(1597,1031430428882575412),(1598,38387859353234914375098390),(1599,127008962355252),(1600,9076874545743393079471),(1601,1031430428882681908),(1602,11437445226701668032534),(1603,983142),(1604,983009019246839631009758117892),(1605,11363433067675876794373),(1607,67102172214685994126139542),(1608,9002853371271070253108),(1609,8301827554674377588872),(1610,13208413748962578186278),(1611,8781650092015765151889),(1612,4464508418343074922528),(1613,6494006103054195196039),(1614,85772108734599),(1615,6937277362004290026742704670760985),(1616,1108012517295775942),(1617,7121271975399778410649),(1618,1720444885033402430),(1619,4464508418343209140256),(1620,11437373174605322436639),(1621,14093884498192089202719),(1623,6789122481387425898629),(1624,1148536115768320153),(1626,10921224683490514436137),(1627,86869941936183),(1628,7932991765588678590617),(1629,138003139313814),(1630,84628054184646193965113349),(1631,1044960471164297352),(1632,106389051208818866430148639),(1633,123703581466679),(1634,136905708314808),(1635,11806618837439822151705),(1638,130879428305966674848686121),(1639,25993897505195122300600324),(1640,828750303037956231),(1641,828750302635262087),(1642,255943100646740840522860267464394908802687697433042948),(1643,1396149973036507155),(1646,62870636653085369849487496),(1648,106390158035981287140098077),(1649,139103590695076),(1650,113944505517487427246546969),(1651,27039163078392112585850225518999891879081376104454),(1652,37478951172067865758367772),(1653,67102393472023290447011975),(1654,1918587496001439842308),(1655,1026918033095172228),(1656,106389051190802268360810527),(1661,15385134050510213914643),(1662,108202698242201285109932073),(1663,1004420928229703839),(1664,4686036011203483598910),(1665,11806353092076256960529),(1666,14094708658021262041135),(1667,1108007568553951255),(1668,89464347867006407691870213),(1669,552184128157874140629813043340),(1670,7674638256169058181253),(1671,869282699684225159),(1673,53199119357155448965939336),(1674,1040456869590769799),(1675,8301863596116719902856),(1676,945892580172179104599290535968),(1677,1720444882952609823),(1678,7424248318090267605799171332358214),(1679,1108010317802823878),(1680,140202431144086),(1681,96716463925156080141918229),(1682,4686017983607143129113),(1683,4464508416693471977494),(1685,106390084249003342497554457),(1688,1711436584052031547),(1689,1711436584052023325),(1690,9408965508355497582782),(1691,2576106206327918440218564071989270),(1693,1720444884831576111),(1695,27649843288),(1696,15237555597070628864038),(1697,135255434215631),(1701,1071984270166999255),(1703,11806488200064943915055),(1705,4464580496830585405476),(1707,160951247718120915927900160016),(1708,2361444477154332344336),(1710,405368501919383568),(1711,1044962122244219013),(1712,38387896201692564555038751),(1713,127008492937426),(1714,1108003719927685270),(1715,1581182),(1717,38388006895679900658098201),(1719,716156463458975889),(1720,12618144953603694714902),(1722,19647332235249081641074710),(1723,19042574141505591390339090),(1725,106389051217826615440973855),(1726,11806208975237504294929),(1727,13208337187766832357414),(1728,1711436584052072507),(1730,4464508400198784040980),(1731,36573252963063720919171094),(1732,36573843362444225194147848),(1734,11806353092075787255839),(1735,70126220901799928511389849),(1736,115457101809195093984813111),(1737,1396220891536703526),(1738,13134568226422474448964),(1739,1387141674270367764),(1740,11363487112521276694548),(1741,1044953324808372359),(1742,118211392823431),(1743,13134550210374026240036),(1744,106390158035981836895903769),(1746,123709487833223),(1747,1013431975707672733),(1748,1031448024155627655),(1749,11806488200064943775769),(1750,6003850749926614263741969265213446),(1751,1693478812337889368),(1752,1693419987123503145),(1753,125909182128261),(1755,1013430876330262687),(1756,720660063086346249),(1757,11806488200064943972400),(1759,11437553318590417379350),(1761,127008022642835),(1764,7563957791726800871560),(1765,11806353092076257116189),(1767,968361891083747463),(1771,127558449922184),(1772,968375085693083783),(1773,828762947488784519),(1774,7932955736241568268438),(1775,767611684168060962188527058950),(1776,314473343821745462803484106781),(1777,4685909879623765975069),(1778,299612923976687449788758859793),(1779,1144037465621373086),(1780,1033125766064871882756),(1783,7674764377852029763716),(1784,8080498149338322731155),(1785,9408663734191356371094),(1786,96718677692073663508422681),(1787,124825059259460919339827222),(1790,38388006895667805359087654),(1791,8523251547150365376678),(1792,9408911461862038323398),(1793,517280375533267470266346813816649917022214),(1794,1148545463832068262),(1795,38386715538020300621275180),(1797,7261830578286269596025549368918022),(1798,711647912471830561),(1800,12617996333166656675859),(1801,1040455223410417811),(1802,106389936675054052161806368),(1803,999917328065290393),(1804,11437553313092724973609),(1805,15385147558008279416877),(1807,11806488200064071442464),(1809,12618469214426132832278),(1810,2039904),(1811,37783396443433098956496925),(1813,4464508400198784024584),(1814,11806208975238309601309),(1815,11806208965890850103313),(1816,140203236565207),(1817,84628054292737532555853841),(1818,36573806464465124410597401),(1821,206716306989143),(1822,3320801288470640820242),(1823,134155922612429),(1824,4686022490505305563183),(1825,631423777755100336306609701014),(1826,14093884498193632993367),(1828,58337607600936672474423449),(1829,114859759342613973703311405),(1830,103367843595034403728408646),(1831,37783396371375504314744868),(1832,106115557081140),(1833,106390158035981836896362528),(1834,12839492372788973019164),(1835,871548175516229443590220685337),(1836,1751935993403244575),(1837,127008022667411),(1838,1013406683718885509),(1840,7564052382712339865754),(1841,12617969311017995542547),(1842,1396149423549374502),(1843,139103724937380),(1844,84629271876933285769805832),(1845,10846928735012546469897),(1846,12617996333166656430099),(1847,36573843403009611417649184),(1849,1396163716931960851),(1850,14315123789751604518916),(1852,115465033918149040544342047),(1853,6789122479188066156560),(1854,711654512695975969),(1856,76473782561670216627486877),(1857,11437553330685045162015),(1858,1720444884026613847),(1861,38386900045993434027507756),(1862,12986944728738331992096),(1864,122060220588179),(1865,11363649242107862130708),(1866,85772107948053),(1871,9039760381214232797353),(1872,12483698833),(1873,9408884439714182652111),(1874,15503843494),(1875,9408965508355497320620),(1876,1013431976714248337),(1877,11437373172956055117849),(1878,140203236565158),(1879,74356870835014338048475289),(1880,828750302635253896),(1881,11437445230550093045801),(1882,314470321470438058718078009375),(1883,136904567349432),(1884,89464975227449398050234376),(1885,38387195256937462955900969),(1886,240188478467435059386320781341),(1887,124825059259460919339827225),(1888,103367843486942513972305945),(1889,1711437685778645084),(1890,6937351633872806301033277738393622),(1891,4686036011203349512252),(1892,6789122481387425939589),(1893,62870046294216368882516103),(1894,6789122482486937550995),(1895,7932928714642595979400),(1897,7932996254342885589137),(1898,38387859353240412604325913),(1899,13909417040410885677094),(1902,1842007985816510510),(1903,10330573015638421454853),(1904,1044949476048052369),(1905,933445176853336168330711982121),(1906,4021822604766240948252),(1907,11806353092076257017881),(1908,1108005919286091926),(1910,314473343821916608937387810857),(1912,38387859353256356462649382),(1913,314473343821916618283236646953),(1914,4649079449018291306540),(1915,1711437685778645052),(1916,1121530463204860088),(1918,314474552489414261885865746457),(1919,314474552378733797443809763353),(1921,51177813408813617934255669873480155177),(1922,51509674068472335439780080278497861653),(1924,3320801288466613714948),(1925,1387177408666705956),(1926,1396149973305188390),(1927,14093884496543895789647),(1928,1002839635146589524105638330372),(1929,732891939054790164705695703045),(1930,1720444884026400827),(1932,1013431976714281105),(1933,980563370873363775201135149088),(1934,9335178530961617551548),(1935,1842020078028251140),(1936,1711436585125765173),(1938,4686036011203080994878),(1939,299612320325443395514253123604),(1940,30829748429675369062522886),(1941,1819524072808636460),(1942,4462635249165255850931743397904516),(1944,13208422760010325221414),(1945,108202919607636519910367311),(1946,124825169939925362268364831),(1947,1787976884513071108),(1948,1072075721353374567144484053029),(1949,13208337187768711503919),(1951,1720444885033271343),(1952,84628054391816724358004743),(1953,15237452008780970213426),(1954,1720444885033148487),(1955,945889557857643573877366472783),(1956,14020088513049668362285),(1957,123709890871453),(1958,6937316976387446558908281954533383),(1959,7748506940007999354957400151801950),(1960,1711436585125814331),(1961,93091014645392451370721300),(1962,762601591975086493424551100422),(1964,67704494910301063121977368),(1966,127008694264004),(1969,15237452002731642806327),(1970,67102393593621030745907342),(1971,574474002033413920233933308063),(1972,10920940892388331790341),(1974,140203236311206),(1975,11363487112520941248532),(1976,38388007003766840799698989),(1979,89464347848994209547993124),(1980,140203236565190),(1981,9408695262138332397718),(1982,7121267459154894831764),(1983,139103590449316),(1984,1783461190794838047),(1985,725163654659670032),(1986,16979329088),(1987,762589200042650528713487319046),(1988,108202919607636518030991401),(1989,7932955736241568268423),(1991,7010591510957521100935),(1992,1819489987813892140),(1993,8301863582922177691793),(1997,13134568225872583925796),(1998,1044962122311065735),(1999,792721505079361672),(2000,14020088505352482988085),(2002,1819489987679658030),(2003,13134550211474074664996),(2005,309521583664707531094400393248),(2006,84628054144109948558254087),(2007,14315123785353289572356),(2008,105015642783903),(2010,11363649248705133297709),(2011,62870599701049876713406600),(2013,1108003719121936531),(2014,7010591510957722427527),(2016,824246153117843588),(2017,100615985488004),(2018,6789226074075533926550),(2020,67103315957858958371430554),(2023,860288146021327007),(2024,8301863596116719902868),(2025,824246153117745284),(2028,824244503850426503),(2029,314473343821889584590508974105),(2030,84629271876933286239608852),(2032,950363987329343654),(2033,14093884496541143916583),(2035,716158662817661060),(2037,479173402654916073845718250449358614528065),(2038,1035927981732978822),(2041,6247705145133200958469876819853316),(2043,70126220757663846895968406),(2044,37479061866046405432614940),(2045,84628386437713650757304337),(2047,1950091627557322772),(2049,5071174386037333283627667467509910),(2050,6789122479188201341063),(2053,314465182133603519358027694100),(2054,8264843959344669401113),(2055,9335151509363181977757),(2056,7748194942240954539450896461865004),(2057,106389051217824415813468177),(2058,779210707002597512),(2059,19647295310230786880356356),(2060,68010268698597895616839708),(2061,11363757328498919055401),(2062,604184865318429909888865058949),(2063,15975452360722967076886),(2065,12618577297518587592726),(2066,1022421581367271574),(2067,14905541203348301398060),(2068,551314261484843848226310763497426805530645),(2069,122113314269277611589206048),(2070,2072696),(2071,7674566190327676338225),(2072,4464508400198784040968),(2073,2072672),(2077,127008761110703),(2078,314474552489409746191140593681),(2080,1387190602873348132),(2081,56826403584211639903729111528567259140),(2082,9408695262688422813719),(2083,84628054238694337497210885),(2084,11806208965891655467037),(2085,115465919361883271307444302),(2086,115465919361872275654205518),(2088,106389936675052402558369821),(2089,14499433610549794291756),(2090,1842001386330562566),(2091,8215069162499249865175168515637254),(2092,8486529200182671515712),(2093,172883549078859006285839713605570126725124),(2094,93696436884977388666396697),(2095,19647295278696244109811718),(2097,103366958029716727928135687),(2098,9335178535360335151292),(2099,1033125767164584837124),(2100,2140043014223769698320),(2101,1720444882952609847),(2102,7932969247040450379935),(2103,314474553411841525468658655257),(2104,4686036011203349512284),(2105,13909408048607880814645),(2106,136345952133145),(2107,28715308972093318854197292),(2108,314474552489441284032781615133),(2109,89464347790445215167356933),(2110,38388006751547119590703133),(2112,140203236565127),(2113,15053106167432971141196),(2114,2454389459136098560951034633723926),(2115,4464548950739855474713),(2117,1720444884026351671),(2118,11806479192864682352657),(2119,67103315912816914783772817),(2120,77078097766906256881344662),(2126,127008023117957),(2127,138548934877277),(2128,122113313990048936328790048),(2129,8560329707622524969126),(2130,37783396371375504448987172),(2133,127008962781399),(2134,1108009218089869462),(2135,38388007003777839204311069),(2137,126455112474729),(2138,720662262310944901),(2139,38388006873149807557607455),(2140,7748474768760792842387),(2141,1711436584253612092),(2142,79167588868105),(2143,38388006850631809420746777),(2144,6973441285742484226136),(2145,14093884496544365289527),(2146,36573585108045337551306777),(2147,299612925157463746132196974621),(2148,968361341327933585),(2149,106390158035979637335777305),(2150,8117504253867792375965),(2151,299612924825143092790459244551),(2153,55616491349509744580001820),(2154,968375087236694163),(2156,7748766872050962707996279720132655),(2157,107598382910851810972803117),(2158,2576165632588919580550989724459030),(2159,58337681387912967446855837),(2160,96718751479049957876768785),(2161,4219246330294658315468693994274948),(2162,11806488200064608370720),(2166,37783396371375504314728480),(2167,77077101530108245583274134),(2168,9224385467181551575197),(2169,63477573697282085089167694072077672470),(2171,299608088273436020566405619734),(2173,1396207699544694803),(2174,93089317490890625937285126),(2175,8560329699926614417553),(2176,36573843258874079222161425),(2177,38387859353240412134563857),(2179,8191322728968857239697),(2180,138553499295951),(2182,14130777953351474946080),(2183,97020982933966261701959712),(2184,96718751479049958212427805),(2187,940940819941250607205258559565),(2189,8781695140107338227888),(2191,63473212974271282773984560858452705324),(2192,1824005133320118278),(2193,6936898554770341732061924385153049),(2194,86867928932439),(2195,314466089934835922396606816260),(2198,172884214037699961639851421868416647487541),(2199,117655865073689),(2200,855785096552194183),(2202,9076811512392583839894),(2203,8560302678328582004868),(2204,114859316629765052390809620),(2205,4686017983609626157081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245206cc2db21b5 0x49e12e800f09a2 0x31b41a486d3058a 0x359a0ecc3c7011a) (w 0x1db44b48a9714c6 0x11fc2cc89dd0bf2 0xf1c0a6807709a2 0x1f45058a290d4e)) (q (w 0x3502128c7df145a 0x1db42ce8969097e 0xd842bf8b410e4e 0x9fe51486a70286) (w 0x17fc35080df1de9 0x90c53a8b311a66 0x29bc4ba896b12d2 0x272408d876d18fa))) (q (q (w 0x2c74115817f09de 0x3c0088bb70106 0x2cf435e89dd04fe 0x1a9c4f7827704a2) (w 0x124c51481d90cb6 0x161403e8a0b078e 0x28a06fc7df145a 0x8cc21b840306ea)) (q (w 0x1e2401b8a5f0456 0x99c5db80830972 0xb6c77b4037878e 0x28e1208421055a) (w 0x2e3450c88970fc9 0x7663cc87af0ed2 0x3d4420d8425144d 0x25a454b88972186)))) (q (q (q (w 0x29d4761877d0f4a 0xdf2119c76f12d6 0x2c84026802501d2 0x286464186cd078a) (w 0x1d440ec86d70466 0x173461140e984be 0x3b41c185cb080a 0x13ec30e90ad01ca)) (q (w 0x1d0439f8aa5125e 0x19d458087330e72 0x1b4c1c3875104be 0x3c9475a832e81cb) (w 0x28a435386db0db2 0x277466186d701ca 0x1bcc33540e589ee 0x1a9c3b68047121e))) (q (q (w 0xd84497404783f6 0x262a0ecc7370e86 0xe0c34b84d100f2 0x1d4412f8b0103b2) (w 0x101420e80471452 0x13dc4ee81fb07a6 0x1da41199075144e 0x1ebc1c38161053a)) (q (w 0x58407284550d0a 0x7ec0928a370d0a 0x3a023cd25144e 0x42ac2678d151862) (w 0x11c515909d0ec6 0x3494513856b0d0a 0x3bc0768a7c81cb 0x15fc2398acf080a))))) (q (q (q (q (w 0x1e40af800f0bf2 0x133c37b8f5d14ba 0x394515909d2156 0x124c34286d3008e) (w 0x289c2b5812503f6 0x1d52023c9dd1a4a 0x31f4594861704ee 0x1ab44768f25065e)) (q (w 0x31f2072c4550efa 0x42ac51590b304ee 0x11c4f780e51452 0x7ec0928d25144e) (w 0x186a023c68513ba 0x3f6c86e88210252 0x14b451386f30736 0x3bb427b8f25065e))) (q (q (w 0x1a142c281610d56 0x3d9c27d40e588aa 0x1eac3a884cf1c7e 0x57e51586af0cbe) (w 0x57c45a85af144d 0x16144f780e51592 0x2334513415f8d0a 0x25d44638cc70d0a)) (q (w 0x115414e885f0eda 0x3c0a98dc283b3 0x764352891500f2 0x7665158685099e) (w 0x289c377839b1a01 0x5840ec90ab0b06 0x76634284551456 0x13a4406857d0a19)))) (q (q (q (w 0x1b040058009010a 0x1d8c1c3816103b2 0x57c5158685099e 0x49413680468017) (w 0x2c023c9dd03f6 0x127c20280e88017 0x1dbc4ba88c71bea 0x289c4f7839b0426)) (q (w 0x1a140b084f701ca 0x8ca072c00b08aa 0x106c20b8c3b0db2 0x3c944bd8fab0bfa) (w 0xe6c10986a71a02 0x3940af8a271452 0x1154005804709ee 0x2392005c68502c2))) (q (q (w 0x4040b18bcf1d1a 0x3967c28a2e808f 0xe02074c0eb1169 0x27ea0afc7270e6e) (w 0x4cc1c841d984ee 0x1b14339413384ea 0x62119c4b50dc6 0x6619680ab0a9e)) (q (w 0x2ae1a884151ae9 0x2abc128c50b0db9 0x37f2136c4170f4e 0x3464576427584ee) (w 0x295456f892484ff 0xdd626d8fae853f 0x3a4c5d2801d0af1 0x14541b4439186a2)))))) (q (q (q (q (q (w 0x1b8c04d83450cee 0x1ea43b743699b92 0xf9e584818287a7 0x3c2c790824704a1) (w 0x29d44ba88030592 0x1764452425192d6 0x100e38e87a487d7 0x1dba215c5d11d79)) (q (w 0x15c15143198632 0x1b94132867680af 0x3b0487981d28547 0x29b4301812d1d7e) (w 0xcd20e9c101152e 0x1a245ce43358e66 0x13de19184a4886f 0x14265ec89ed20a9))) (q (q (w 0x14362d2860f193d 0x2a5c536860315a1 0x14c61a78afc8a2b 0x1ef20d1c6030345) (w 0x231c24f896b14ea 0x11aa29fc76f12ea 0x15d445d8591025a 0xe0a235cb850ab2)) (q (w 0xe0a131c43f04c6 0x2f34794454f84ca 0xd4460e887101f2 0x30a2accd8721ee) (w 0xcb22b9cb93012e 0xbe443d8aed0a9a 0x3a343bf88231cb2 0x33c443890ed093e)))) (q (q (q (w 0x6b413f454d8406 0x32642ea85cf05b6 0x2ef455782130bce 0x25d4463877d082e) (w 0x25cc5638969152e 0x173c325427f8ede 0x182c68d45798bfa 0x114c09a80aa8b17)) (q (w 0x2d9c22d86d48b5f 0x172e203892a8b67 0x174604b8115038d 0x2ec22ffc2d71731) (w 0x1edc400871911b2 0xbdc798418d831a 0x1df4452460f9a76 0x19be13383828cd7))) (q (q (w 0x1d9c2bf81550b41 0x2e8c0218a9082ab 0x1a8638e8e1a8b43 0x363a351c6c918d1) (w 0x1cfc35bc4fb0ac2 0x24747b68ba90c5e 0xc2635c84cf0612 0x27ba35fc7df1459)) (q (w 0x187427d46c187a2 0x215c22890528c3b 0x1406a8ddf1522 0x1e343d6400586a2) (w 0x16be0fb85ae8dab 0x29c454b8fe31745 0x1fcc23446dd88ca 0xc9c0074755a08e))))) (q (q (q (q (w 0x3f1439389b315e2 0xecc7de835d17a2 0x310c74f89b28f13 0x1e247e18115118a) (w 0x184c29a47898766 0x2a5c53685290de2 0xa442448ddc8a6b 0x30d44f7478b82ba)) (q (w 0x1ef622a867a8f3b 0x11962328f71204d 0x319a1e8c3d1163d 0x188a25dc4fb0976) (w 0x14c5704623899e 0x2fda42bc2170a8a 0x1d5244bc10100d2 0x231c41d8869119e))) (q (q (w 0x13d427c85f09153 0x4f4001806c89f3 0x25d446382fa8be3 0x25cc563896b14ea) (w 0x208469d81ce85f7 0x15e444584f30a7e 0x231c3be82151162 0x2b1c4b48a9712ea)) (q (w 0x27ba0e7c76f12e6 0x16e451342c5858a 0x8dc5cd800e8a7f 0x14fc5128a27078e) (w 0x15e66f787568a7f 0x144e28b851309c5 0x145e395874106fd 0x376212fc25f13dd)))) (q (q (q (w 0x14fc51383c7046e 0x29cc5184237944a 0x1db44b48a9713ba 0x14fc59e86bc8a7f) (w 0x28941e380770f9e 0x396c007453f846e 0x42c1b083808b73 0x27dc007875106c3)) (q (w 0xf1c04180770b72 0x1dc2dc90b29177 0x289429f88bb004e 0x10f423c83368a7f) (w 0x1dc505814f168e 0x28941e3853f0106 0xdc06f8a2a866f 0x50c0078a250226))) (q (q (w 0x297a01bca25029a 0x133c3b1893f0fd6 0xdc00781130d72 0x1f41e38143029a) (w 0x170a01bca25066e 0x2b3c39f83091a86 0xc2631e8763099e 0x25cc2fc864d09d1)) (q (w 0x37c3b685990d8a 0x2cf451590b309a2 0x13bc23f8b5f1cfa 0xc2448283c702fe) (w 0x28941e3847f006e 0xde4418337046e 0x1b4c1e886cd024d 0x28941e38c6d011a))))))) (q (q (q (q (q (q (w 0x53c5e54037806e 0x1f7c01b8a2c81bf 0x44c041817e806f 0x2e4c66e8c1a824f) (w 0x51480242379776 0xc26669800e828b 0xcde2d1860318c1 0x3b341e382210611)) (q (w 0x60a184c3c70442 0xf1c11083091376 0x1ca439e837e8613 0x11e68928a26887b) (w 0x282a29fc6cb13dd 0xdc18489dd12a6 0x28b2184c7cf1462 0xc263ef830900fa))) (q (q (w 0x1f7c01b85a31459 0x193452c8a428c9b 0x1f7c01b85850612 0x296461b43098fc6) (w 0x13bc2d190c08c9b 0xc2421d8a2f0872 0x289c6b386bf006e 0x14dc51643098fc6)) (q (w 0x1f3c0d18a308877 0x289c85987d9145e 0x124c3ef8a2d1616 0x1f8c33f8309006e) (w 0x427c35390c68347 0x28a441c89dd08f2 0x28b45858a270fb2 0x1f8c58480370b0a)))) (q (q (q (w 0xde472487df18f6 0xc2404686d307a2 0x68c0888349078e 0x1d603a89ee8223) (w 0x394a0d1c35d07f9 0x1f3c4d18a310416 0x277456382211a1e 0x427c3b781f912e6)) (q (w 0x289c52c87d9145e 0x2cf46438a2b1226 0x2c2401b85851616 0x27ba01bc1110612) (w 0x2d3c4f741118582 0x200c57541f984de 0x12fc1378ec48417 0xb0609686990d36))) (q (q (w 0x33941c984bf01ed 0x4b416083350892 0x25d4450875d0dfa 0x347a07bc96914da) (w 0xb063ae8ba9099e 0x2f9a184c2470d61 0xc9443a4379829e 0x3b7424f84a5089e)) (q (w 0x2b47f343c79c3e 0x3721e8c1f103da 0x1ac686183fd8a66 0x2da35fc71d1816) (w 0x200c24f87b305f2 0x32644ba803b118e 0x10543b78e2b1b0a 0x6c83346cb81fe))))) (q (q (q (q (w 0x349c3d9c5a10d9b 0xe9c14289b29073 0x277245dc3b306ba 0x95c62089c903ee) (w 0x3a462c3b5059e 0xfdc0fa88cd9756 0x270c46289f50282 0x2722462c9b7076a)) (q (w 0x5e415d83a11176 0x44c12e80810b2e 0xed43b081f506ba 0x2f4457a89c88577) (w 0x3c0a0810b0ec2 0x266215dc3f70576 0xaec1d0c20903ee 0xaee4db89c3118a))) (q (q (w 0x2f2c5f78c450531 0x23321fbc3b50ec2 0x26641fb814b0282 0x270c0fa820903ee) (w 0x165e15d89b7076a 0x270c4e08b8307ed 0x2eac4d143f7876a 0xfdc0ff83b51696)) (q (w 0x26dc0fa82bb0b2e 0xa6402690d287ef 0x165c1fb8bcb17de 0x7d44db83b50576) (w 0x84c1f242bb8ec2 0x26e215dc2bb07ef 0x165e4d889e103f6 0x289a45dc14f02b6)))) (q (q (q (w 0xfdc4db48c58426 0x1324242819e87ef 0x44240168639037a 0x26cc620843d15a6) (w 0x2f94584886318aa 0xfdc4e183b50282 0xaec07581f506ba 0x2702016c7cd1176)) (q (w 0x27320cfc20d0406 0x67e0cf8f5903ee 0x1ebc1c381611386 0x26e231cc02d0f9a) (w 0x18e445dc9af201a 0x26da016c7cd005a 0x7fc7ac4639918a 0x14443f78e0d134a))) (q (q (w 0x44242e08b770bde 0x310461f8b1114ca 0xe1c0cf8be51612 0x5843cf87af03ea) (w 0x2fec5f78c051386 0xfdc5f382d1076a 0xb63e682bb005a 0x3c104807b1331)) (q (w 0x1ec4cb419f9382 0x67c0fb81ff001e 0x5f466981830282 0xe844e4419f83ea) (w 0x2cf47ec818100de 0x67e1da81f5033e 0xe861da81f51bb5 0x67c1d08b3d1fa1)))))) (q (q (q (q (q (w 0xed47e8419f876a 0x27721d0c19f1612 0x5f21fbc9a303fe 0x2c241da85c183ea) (w 0x1ec1fb479f833e 0x60c1d0879f1696 0xed40cf8b0903ea 0x2eac70684d6833f)) (q (w 0x51c0a58141001e 0xe860cf83b503ea 0xfde615875b17e5 0x2c2a0cfc19f144d) (w 0xe840cf85c1041a 0xe864db819f876a 0x3eda26bc9dd03f6 0x268c2ad8097004e))) (q (q (w 0x7d44db820f001e 0x17060a88157033e 0x3c943b6849916a1 0x27bc2fc826f0d56) (w 0x7d458c8c8f074a 0x26cc11f8fb10b82 0x2b940af89d7145e 0x43c4393835d1206)) (q (w 0x1d9451587350e62 0x126601684d71462 0x3b2a2e0c1570d2d 0x7a427d81b30ace) (w 0x43c41d1804d0c4e 0x6ce05687350e62 0x2f14588855b113d 0xe947d88483087e)))) (q (q (q (w 0x26dc10789a30366 0x43c424c85c10d2e 0x67c0fa87310e6a 0x3b2a0d9c4d70342) (w 0x22f4007815718ea 0xd741c2843f0132 0x26ec0f081bc83d3 0x23e44d941e1812e)) (q (w 0x1a5c007809703c2 0x3ec41d6815702a2 0x3b2a0f4c1a103d2 0x15c40f443a3809a) (w 0x6cc26b81f51346 0x6ce0cf89b7041e 0x7a64ca82131349 0x126610782151371))) (q (q (w 0x6ce0d9819f0c71 0x3c3ba8b111935 0x45408689b30132 0xeac4fc8fb10906) (w 0x290c3ad882907ee 0x33bc3ba456786ba 0x2c5c04c80711936 0x3ec408a8c011366)) (q (w 0x20a41fb83ab13f2 0x159c10989bd0eb6 0x68401681f506ba 0x12640f485970366) (w 0x31c1d34071833e 0x25c7d889b3004e 0x9e4eb837f0702 0x30040078c2b0eb6))))) (q (q (q (q (w 0x31e0d0835d137a 0x30ac3ad8115004d 0x31c1098a431f86 0x7a4038815702a2) (w 0x7d41ae85970932 0x8a013c1b3033e 0xc2c7e180af0ada 0x25c49680c88047)) (q (w 0x156c3c481151436 0x3f8439890f11f86 0x2bc01183a70b92 0x782011c35d0912) (w 0x55c4d9800f022a 0x26f2011c02302a2 0x8c3ee89e703f6 0x67c0d981f5004e))) (q (q (w 0x67c3ee89bc8047 0x26a2038c0270366 0x8c038820f0fba 0x268a011c0270366) (w 0x14dc4de40c7841e 0x31e0d9819f018e 0x3b2a064c7dd004d 0x31e48988a8d0136)) (q (w 0x15c4056886f1f62 0x23e404d84fa83c3 0x1cc439a829921e2 0x2fec1d286270f12) (w 0xfde0f08571075a 0x26cc1c28c21001d 0x7841fb84891f62 0x1c40fd80c913ce)))) (q (q (q (w 0x6cc0138023018e 0x8144e4402383ea 0x67c4db8023004f 0x67c01389b68047) (w 0x1c677484fa804f 0x56c3128a9f1b4e 0x31e01381f50ece 0xf4463c843f0ba1)) (q (w 0x17441d1800e8193 0x2a3404d88f91366 0xebc3138f4b0192 0x70a064c57106ba) (w 0x21bc06181e31e96 0x3ec44d98099068a 0xb4a061c5710912 0x21bc12c809b11f2))) (q (q (w 0xf4405680c9151a 0x15c42e8800f1f86 0x26c54640c98186 0x2be0da80af11aa) (w 0x143a0cfc5711366 0x189c0588fc31eca 0x15c42f48f4b151a 0x63c08681c08367)) (q (w 0x67c0d980c98192 0x13ea061c9a90186 0x2ba0cfc1570c4e 0x15c421f89b31f62) (w 0x7bc1cb81ea815f 0x67c287800e8367 0x6cc7d8818f0322 0x17e427d80b110de)))))))) (q (q (q (q (q (q (q (w 0x25a424b8a9714c2 0x44bc3be876f114a 0x178c2f48a2f1462 0x15c405780c90b9a) (w 0xe8410780c30fae 0x7d401183b7004e 0x83c4d1802d018e 0xe841098a270742)) (q (w 0x9bc6ee402389ae 0x1d3456040278236 0x2be85d877e805b 0x4242061c6d313dd) (w 0x66a063c75f0292 0xed40d140c98f2a 0x66e24c81e88323 0x343a0cfc737073d))) (q (q (w 0x8642db41a3844a 0x6d60a8897e8367 0x31aa0f0c62f0e05 0x8841a141e9876a) (w 0x7be20b8c5c83d7 0x3bf21a1c4551a6d 0x7dc6f043458b4a 0xe7e17e860e872f)) (q (w 0x177a1d0c6c51505 0x1df483743a3882e 0xfde3538d1c87a3 0xd1a00bc6a9002d) (w 0x1df42f343478d56 0x12663b38824892f 0x19221e7c219079d 0x130429a44d78432)))) (q (q (q (w 0x143e12289fc8983 0x1a3216dc2db014d 0xfe421e45358cb6 0xfe639e872913ae) (w 0x27ba1ebc3d713dd 0xcec4f7443d8da2 0xcf619e89ee8677 0x27ba19fc33f13dd)) (q (w 0xcc44f7425784ae 0xd261a489ee8663 0x27ba2adc6c713dd 0x1aec4f745678d6a) (w 0xee61dc89ee8ae3 0x27ba1e2c3c513dd 0xccc4f7434b8696 0x21e04389ee8667))) (q (q (w 0x27ba045c08b13dd 0x2044f7408d811a 0x1e603c89ee8103 0x27ba12ec25d13dd) (w 0xecc4f743bf877e 0xa1614289ee8767 0x27ba143c28713dd 0xa3c4f742898512)) (q (w 0xa3614689ee851f 0x27ba12dc25b13dd 0x2144f7426184c2 0xad615a89ee810b) (w 0x27ba145c28b13dd 0xc044f743cb8796 0xaf615e89ee8603 0x27ba161c2c313dd))))) (q (q (q (q (w 0xa7414b42bf857e 0xa6614e8298852f 0x9a2135c29d04d5 0xa741ef4269853a) (w 0xf8614e83e087bf 0x204214ec29d07b5 0xb6484243db882e 0x1706653849f0b6f)) (q (w 0x19e22e4c5cf1981 0x9a22e8c75104be 0xbb633c867305da 0x1a7a2efc3490585) (w 0x23427345e7851a 0x2cc437990d88c1f 0x11d486f4627952e 0x200c5cc46398456))) (q (q (w 0x1c74839464992ea 0x37a233cce4f0ede 0x36e06d8c190bb2 0x179a346c311052d) (w 0xee41d245e78eca 0x19b235ac47b051a 0xdc41b987210f42 0x1aee142842e8cdb)) (q (w 0x56c23d83a5095e 0x25b413f46c78772 0x1b5c76346d18ede 0x423481546d3880a) (w 0x1c8c7a64703841e 0x10b238ec36d122e 0x27b43aa4775a272 0x6c41288f1a8f13)))) (q (q (q (w 0x248c07c87f3179e 0x14244f6904712a2 0x200c41d88c7082e 0x14264b58a7512ea) (w 0x3c6c19685d51541 0x1f545e787f710fa 0x2bc7aa810101f2 0xbe42d28213082e)) (q (w 0x34ec83447959bea 0xd5c18186be8f3f 0xbea35fc38f0726 0x149c4b58a752176) (w 0x149e4b98ac70ca2 0x445c835852f08d5 0xd142dd8e451d82 0x39e43be86031ad6))) (q (q (w 0x430c7a486be868b 0x324a35fc77d08aa 0x84c15247a18462 0x25c1a587a08fab) (w 0x5c400a8370812f 0xee42ef41718202 0x1fbe04682c28f43 0x20461df808d0221)) (q (w 0x3aba412c56b0ded 0x7b244fc767077e 0x3ffa45ec1990c3e 0x1b2c7158975002a) (w 0x1b2e07f84150ede 0x1b2a462c28b001d 0x45413146cb840a 0x2882131c73d0e52)))))) (q (q (q (q (q (w 0x23563ef88cd8fa2 0x240e19f833305a5 0x2dd4268828b1971 0x2340a7817f120b) (w 0x30c2744917877e 0x840b6492d811a 0x1876310861c82db 0x1886512862513b9)) (q (w 0x12606880490199 0x24be7588bf90301 0x24fe4979131001d 0x2f0a4a8c1651455) (w 0xe941d584490e82 0x1d941468c070236 0x3a4adca9714da 0x94a4b6c92f00ea))) (q (q (w 0xd4c785836f0036 0x213e4278801081e 0x314c626804f16e5 0x13e0a783bb0456) (w 0xdc24bfc0870301 0xa624c5c0f906aa 0xd9486a8afd0916 0x23403b800f1cb6)) (q (w 0x122e0a7817f0106 0x24b20cac1952171 0x1c5a4cac8cb0aaa 0xc5c14c49979206) (w 0x1c846c98d34862f 0x2cc47c48cfd0dde 0x1a724ccc27714e2 0x32a269c4d3051e)))) (q (q (q (w 0xb0c2758b770a32 0x158c27a80c30696 0x14661a482c48197 0x2cd234ec84704d1) (w 0xefc0a7885d051a 0xb0c1b18902908f 0x366244fc3bf113e 0x1b1457149a9869e)) (q (w 0x4bc80b49af896a 0x29d454b86be9363 0x25d44b589691142 0x46c80f89868d7f) (w 0xc7c16149b9955e 0x1c4433a49bb84de 0x9741bd4711858a 0x10f43bc49bd8226))) (q (q (w 0x279e2bf8af293af 0x35d24ebc3c113ad 0xd4422a846102ce 0xc46188829882cf) (w 0x79e7d881e710dd 0x27be1628fed0221 0xe941d587f90585 0x27d614282d28ff3)) (q (w 0x259458d8363074a 0x27de19f82c492cb 0x1c724fdc25f1721 0x11545bf471d848e) (w 0xa342b882c293fb 0x28de3568bb29437 0x7e00f801d15d5 0x2bec6cb840f0a1d))))) (q (q (q (q (w 0x1dbc4ba88031142 0x24ae207892a9487 0x164e2c9852d0b21 0x200c5988d7f06d9) (w 0x29563b8897512d2 0x12023f7c0c30fdd 0x3e447864a639b72 0xe22532c3250362)) (q (w 0x159c8514a6f8a16 0x1c643d24567851a 0x1fe63fc81109507 0xaf2546c28b00f2) (w 0x3292550c3a705ca 0x41da552c4590de6 0x1edc5538a931e76 0x2b063be865b1876))) (q (q (w 0x2b462d2860320c5 0x134a569c65f0059 0xb12269c0c30dfa 0xa1c02682d304ae) (w 0x2b8612b82bc95bf 0x2faa324c6490ee1 0x2cc44ba88a104ee 0xcac75c477192d2)) (q (w 0x156c12f867695c7 0x2a9c37683f695cb 0x2b7c15e43f7992a 0x2a9e2338eb28ddb) (w 0x29445268a1513d2 0x2bbe1378c1c95bf 0x1d34375825b0ce9 0x2bd6040800e8dd7)))) (q (q (q (w 0x51c4ee4b1180ea 0x2c761b28b109633 0x241a298c4490a61 0x42c1ff4b1f84ae) (w 0x281c4b64b218282 0x23124b6c35d0796 0x2c841ff8bef0226 0x2d1a1ffc3cb0ec2)) (q (w 0x5761d9828b02ba 0x20bc1d98441163d 0x281e12b8c40918b 0x49622981250b81) (w 0x2c7e1a580870589 0x253612988511299 0xffc590817712d9 0xefc3b0875113f6))) (q (q (w 0xffe6e484fa82ef 0x151e2a385c509f5 0x26d22e2c3b31569 0x34d24b6c2130046) (w 0xa8c39c84870e12 0x156c31985d115ca 0x16c62d88f428547 0xccc3768af50589)) (q (w 0x156c5848c411922 0x97c1e5875106c2 0x3bc293864a8ba3 0x1c264b98ac709de) (w 0x20724dac57f0369 0x112c7c883751e22 0x105c438849f103b 0xefc7674ab5a14a))))))) (q (q (q (q (q (q (w 0x2ca6224897a95eb 0x2a4459ac45313b9 0x25ea59bc11b0292 0x25341364b47966a) (w 0x2d3e05884fa929b 0x6243c0835710ed 0xcb443e883d1002 0x20f634b837a86af)) (q (w 0x21de1e58a071835 0x122a503c22b1701 0x3a482c3bf120a 0x12d425c88cb1f76) (w 0x19de3af825b0cee 0x1c3c0a48d2109f5 0x29fe2b58a7e96a3 0x10546cc85311b95))) (q (q (w 0x241424589c901ea 0x200c46383bf029e 0x7d410b8b468a63 0x1da44b180f518c6) (w 0x25d44508a0b166e 0x1b25a3ca190eda 0xdcc6c280150246 0x1db44ba880310fe)) (q (w 0x39ac01f8a5480db 0x4740498d8904a6 0x1b407c81010fe6 0x21cc403885110b2) (w 0x25d441d844d1f02 0xbe43b689691662 0x1b63e28a2e807f 0x2072049ca19082e)))) (q (q (q (w 0x25e46e580fb05ae 0x2d1c00d89c9041a 0x282c04989631732 0x200c45088c70a62) (w 0x1db44b48b3112ea 0x5408e45319432 0xdcc6c28be90596 0x25d4401887f1256)) (q (w 0x433c5e748078eda 0xfe7c0803f189e 0x253432085351e11 0xd4c7a88d811e16) (w 0x40401f82cb0f02 0x2bc17c880701f2 0x105c6fa90ed10e2 0x16143d787c5145e))) (q (q (w 0x25d4401883b118e 0x25a4598896b14ea 0x2ad201fc2130eda 0x257c517880781f2) (w 0xd4418680930f8a 0xe6c4db8213007e 0x200c53a8b310a62 0x25a446388a11076)) (q (w 0x28643b6897512d6 0x2a343728676807f 0xefc0a78d2112ca 0xe8a298c0c30ebe) (w 0x19e21d1c92b0712 0x3e041c4885104a6 0x29d440188711046 0x1dbc4ba88c712d6))))) (q (q (q (q (w 0x1e044a68f0a84a7 0xe8c08082530596 0x213c43e832d1162 0x2b1c862849f05f2) (w 0x200c109887112e6 0x25d4463896b14ea 0x28bc129c4170ede 0x14c41cd89b70f8a)) (q (w 0x28a451387af1416 0x7d452989dc85f3 0x1da459b8c6316a2 0xdd2298c3871432) (w 0x84c862849f05ae 0x3d45808531136e 0xdb41b7823f0036 0x25d446388a11006))) (q (q (w 0xd445148a190ede 0x265427d42d78126 0x114c6ba811b1a42 0x26bc5a889dd0406) (w 0x24c16b839b011a 0x1a9c51482f906a2 0x28ac50c8a27007e 0x2d84497403f8f9a)) (q (w 0x8b416bc08d077e 0xdd65a5896485f3 0x87c877870b09f5 0xe941458b748a63) (w 0x51c246821702f2 0x742594677877e 0x272410687088cf3 0x225447e470b9432)))) (q (q (q (w 0x43b43bf882312f6 0x80c6788e8d10e2 0x200c46389dd08f2 0x29b44b58a7512ea) (w 0x25cc56389691662 0x207620b8a270eda 0x231c43886431c35 0x25ac53a89751006)) (q (w 0x175436c8fa08c87 0x164c3218aed10a6 0x36c56e844b0bf6 0x30f400d88390d9a) (w 0xd4485289851782 0x20740e486771416 0x1b420b870b0342 0x28945158161011a))) (q (q (w 0x29d44ba88031142 0x25a45988a6d12d6 0xfc52c8a190eda 0x140428640db944e) (w 0x25d441d8cf1167e 0x25cc563896914da 0x94c29a87948a03 0x2b1c4b48b311076)) (q (w 0x29d4401887112e6 0x231c10990ed12d6 0x1562427c76d12ea 0x4b44c28c3d061a) (w 0x84c3e28a2f109e 0x296451380db136e 0x231c5128a2b0f5e 0x25d4401883b1142)))))) (q (q (q (q (q (w 0x2cc4536896b14ea 0xfc50c876d12d2 0x11e42a640db8f9a 0x200c4638a2713ba) (w 0x2b1c4b58a7512ea 0x153620b876f12e6 0x94c4db808d0ced 0x3352129c7af1416)) (q (w 0x29b445088530c86 0x429400d835112d2 0x1dbc4ba8803130a 0x156410988068ab3) (w 0x94c85289850036 0x1c2c0d0854d0392 0x29d459887c5145e 0x25a446388a11006))) (q (q (w 0x289c3b7897512d6 0x1f3450c8a2514b2 0xfc51580db0d4e 0x14d42628e0a807f) (w 0x7a465f40db8cb6 0x1d7c04681770916 0x95c4fb41e98766 0x2a5409389e684a7)) (q (w 0xfda093c1491962 0x2ff42258f912242 0x3646ab454d9402 0x178c3f3454d8a9a) (w 0x22c78c823109d2 0x8b41f342318ada 0x2a8414289b287cf 0xd742ad825f0f3a)))) (q (q (q (w 0x17416246438766 0x3d464c8175063e 0x97c3ce89fb080a 0x1dbc4ba883b0766) (w 0x44414389ee8cef 0x1f9e04683cb1882 0x1dca403c3330589 0x2724106839b0e12)) (q (w 0x9745a1484f9432 0x241458487e702fe 0x3a429c08d0796 0xa8e15184b90b3e) (w 0x24dc3ea854d12f5 0x14d446389a112d6 0x196c5bd89751076 0x25cc56389691662))) (q (q (w 0xfda2a6c2130ee6 0x102c1fbc8210c36 0x14d45bd854d0836 0xa8c514865b1342) (w 0x1ebc09289dd14d6 0x20ec46382130b0a 0x2b1c4b48b3112ea 0xbea092c77312e6)) (q (w 0x36457682fb8baa 0x24dc10987d5015e 0x3663b9896b14ea 0x2dec06c841b07ed) (w 0x208c32d89a10a6a 0x171432189dd1452 0x2cc456381251416 0x25a44b988c71076))))) (q (q (q (q (w 0x26dc3b9821312ea 0x28643d788530736 0x30c3af85851456 0x36601f87c5145e) (w 0x7a44ee8be31415 0x3bc42783cb024e 0x30c50c80d91392 0x36601f87c5145e)) (q (w 0x1f844ee8a6b0545 0x190c1cd89b71416 0x30c3af8a1910a6 0x28a401f87c5145e) (w 0x49651580d90d4e 0x27bc1a5823b1bb1 0xf2c09381e9058a 0x1dba093c0c3011a))) (q (q (w 0x834093839b0e12 0x28a412f81251392 0x286451380d90d4e 0xfc3e28a2f1456) (w 0x126c70840d98f9a 0x3f7476f8ced0aee 0x2cc429a8a6d025a 0x1dcc4ba883b12d2)) (q (w 0x2341e583e6824b 0x7a61069050824f 0xf2c12b825d06e9 0x9745a281788547) (w 0x23458487e7042e 0x28ba1bac9dd0796 0xdd43e283e78e16 0x28943b989691e6a)))) (q (q (q (w 0x2864505803f0186 0xdd606c8a59144e 0x1f142e883e71c75 0x29641ba86a71452) (w 0x2894515803f144e 0x1644f7437581b2 0x1a9c6a940598222 0x16411f825f1452)) (q (w 0x15ac6eb892d0962 0x2340618a2b06ea 0x19321bac03f0796 0x28945138479213e) (w 0x26f462084330f9a 0x2d2c35383331206 0xa8c4b28a29058a 0xdd401181771386))) (q (q (w 0xfc04683cb04a6 0x30c06c8a2b1432 0x39cc13782be82ef 0x6846488ced1206) (w 0x17460f80131142 0x40c44ba83e701ea 0x97c3a8876f1b0a 0x4b42d380c30f8a)) (q (w 0x39ba009ca190426 0x1c9409285d709fe 0x2b1c1f885fb16f6 0x307c4508a6d1662) (w 0x25d44b5896912e6 0x361481886a70cb6 0x4c5148daf1b0e 0x4b42d38a190426))))))))) (q (q (q (q (q (q (q (q (w 0x4e5128a0b07ca 0x49601180c30ced 0x12fc162871509d1 0x3c347805d04ba) (w 0x55c0a8826f2062 0x123455f83a70236 0x1d84513850113ba 0x2cc432d83b306ba)) (q (w 0x28a43538daf12d2 0x169c09280c30046 0x4c3e689b7144a 0x28ac06c8177136e) (w 0x19ca009c03f1432 0x41146c2403f8ab6 0x3a3428640d986de 0x289c4ee847903fa))) (q (q (w 0x4e3e78012824b 0xf22063c73f018d 0xbdc24f85a105b2 0x249410184531b1a) (w 0x3a8c26a80c682ef 0x183c25c85b8818f 0x31cc14784cf0ae2 0xb8c58d870484a7)) (q (w 0x2341df88110586 0x3a147c28d0ae2 0x31bc3df857f0096 0x12e61784cf0c46) (w 0x2032151c151075d 0x1d242b88d8f123a 0x2ea439f84cf0dfa 0x1e4042800e85c7)))) (q (q (q (w 0x26419e80d080f3 0x26cc28b40998432 0x1bf47028e010512 0xa2416142f78ae2) (w 0x207a19ec5710666 0x2284082883909b6 0x41600d876f12ea 0x1564002c24b000a)) (q (w 0x1bf414687488497 0x21c6e443758026 0x7c4481869b00a6 0x31c22383350a8e) (w 0x114c4ee8865042e 0x58459b88390892 0x261485288a10f5e 0xf9c0d08803145e))) (q (q (w 0x15c437e89750f8a 0xdd4505876f0eba 0x4c3e78a19144e 0xaf41a08aee810f) (w 0x1144225831f17d2 0x84c6fa90c510e2 0x6c04389b707ba 0x105c8528985047e)) (q (w 0x200c53a87c5145e 0x25d44b588c71142 0x28641ba8a0b0ede 0x15c451387690f9e) (w 0x4ac81140878026 0x21c42248795066a 0x29d45368ac7093e 0x43b420b88c71006))))) (q (q (q (q (w 0x25d44b5896912e6 0x28a425f8213145e 0x1a6c4db81651c76 0xa3c50c8ead1c0a) (w 0x289c3ae87cf051a 0x289400985710dfa 0x92c4c240c7810e 0x1f1451785ed214a)) (q (w 0x289c009867f1266 0x22841a88087144a 0x282c3b789751006 0x1f3c50c424b818e) (w 0x92e0b0824b051f 0x3e460e87db1501 0x4b475585f90202 0x92c4db80f71e4e))) (q (q (w 0x25d44b488a114da 0x31c50583510ede 0x289c33f8087144a 0xe6a043c0130ae2) (w 0x21c52c80c785c6 0x393a043c013144e 0x21a125c23f0e46 0xad41c140878f9a)) (q (w 0x1cac3a082f71366 0x133c5d486970512 0x1c2c0d084d30e92 0x28bc0258a270ede) (w 0x15c437e87cf0f8a 0x289c0638013010e 0x12e00985710096 0x121458d890315c1)))) (q (q (q (w 0xd741d9828d1bfe 0xcf443b40c78ae2 0x33b2144c3cb011a 0x3dc60f85f91cda) (w 0x4b47ee81731dbe 0x68414489b70426 0x3cd44ee87c507ce 0x25d44b4883b14da)) (q (w 0x28942b88a270ede 0x31c50584930096 0xa3c3e68013010e 0x21c3e68a58810f) (w 0x12fc4cc404b8096 0x1d7c2cd85990e76 0x3dec18a8298810f 0x23a02bc0570f86))) (q (q (w 0xa8457d408f8452 0x2a444d88a3c818f 0x4cc492845304e2 0x267a144c3511142) (w 0xb8e14e89c5195e 0xbde32f86b31741 0x8c0a78b0515f9 0x2ea1bac35d076a)) (q (w 0x44c00740bb9b9e 0xed42458e910a56 0x8c10186668227 0x1d4421f854e8793) (w 0xd7e1af8bd687cb 0x43f21f8c063179d 0x25d440183510cca 0x38c57543f78eda)))))) (q (q (q (q (q (w 0x9dc0978007048a 0x200c4348eb3190a 0x1e45083510266 0x1c6c2bb9117171d) (w 0x17ec2c885950022 0x24fa21fc11b1696 0x64c1e74447989a 0x41ec24044858c5a)) (q (w 0x3a240c38b1e6e 0x122e4ee8b4519d6 0x126e5d4873f10b9 0x134e71d85f7167d) (w 0x39d226ac14f18c9 0x112c4008a8909b6 0x9941be451788a2 0x153e03d8dc88a9b))) (q (q (w 0x1bbc25f811b1c85 0x9dc3b881d90726 0x16464ba88a10ebe 0x167e58d848713b1) (w 0x17bc0f1851110dd 0x12141e782cf09ae 0x267c2cf89d91612 0x340c101896d0792)) (q (w 0x107401189c5141e 0x128c24e81f5082e 0x1ebc3b98975118e 0x1a32167c7990096) (w 0x406a1e4cead2102 0xb843d1451186a2 0xfb40eb459f914a 0x2b1c4ba884b0c12)))) (q (q (q (w 0x103c69841d792e6 0x171648e86b687db 0x2c2411489b31851 0x13221bcc0df06f2) (w 0x1b8c27d87910c52 0x1bf43d583c903be 0x175e6448be883bf 0x43fa2f7c41716a9)) (q (w 0x3d41f245f78ade 0x105c3c989a28c37 0x28bc0a78113220e 0x25d446387c507ce) (w 0x12c51387731416 0xfc481846238926 0x2bca1f8cc4f1f02 0x8641b2819f1a1a))) (q (q (w 0x27740ad88af157a 0x268c07c856f07e2 0x43b43c980d9063e 0x411c1f08df510e2) (w 0x28bc2498769082e 0x26dc109804b0f8a 0x313c13c8cce81b3 0x2f541588f6901aa)) (q (w 0xcac8468e3300d6 0x36140348c4e81ab 0x9bc7c5419f82ea 0x99c06982ad001e) (w 0x3da41c1810704aa 0x25d44348c99080a 0x198c1ae87510ee6 0x2a0c5bd427981ea))))) (q (q (q (q (w 0xbea321caed0712 0x9e424a864309da 0x396440f884d033e 0x25ac53a89751076) (w 0x22d433189691662 0x84c2e4844d0b0a 0x115c3b98973158e 0xc9420d8c9884f3)) (q (w 0x151c1328b0085f7 0x27740ad908f0432 0x35413c89a309db 0xf9c0d088691076) (w 0x28bc10982fb0926 0x1dcc4ba88c70f8a 0x12c2c288b51416 0x3614034811c81ab))) (q (q (w 0x1824054454782ea 0x4740d380d703a2 0x9c76f40a9820e 0x8fc46780a901c6) (w 0x20ec2a380f50706 0x1dcc4ba884b10d2 0xd742c288b50ea2 0x2fa440b882709da)) (q (w 0xc840d889a3080a 0x329c6818a011f56 0x161406c88b501aa 0x25ac53a88031076) (w 0xbec24983e70342 0x1f1451789b70426 0x282c3b98975118e 0x186c2a340278096)))) (q (q (q (w 0xc8445a835d17d2 0xb3c6fa8fab13ba 0x9c2248b1b091a 0x188c4db821305f6) (w 0x124c3e28a2f07ce 0x282c2c28a2b144e 0x1dcc4ba883b118e 0x1ff432140278096)) (q (w 0x115c26a8aed082e 0x2a610185c90892 0x259c4d1841706f1 0x29d43af80a91a06) (w 0x2b1c4b48b3112d6 0x208c249870b12e6 0xbec3b98975118e 0xfc2054c04b0406))) (q (q (w 0x9e40cf904701f2 0x1dcc4ba883b0892 0x151a06ac20305f6 0x2fa442181d70316) (w 0x329c19081b115da 0xbec05489b701aa 0x1b445985c91046 0x80c3258e8d0b9a)) (q (w 0x2b1c01385f910ca 0x25d44b988c71076 0x289c02587af0ee6 0xfba013ca0b1456) (w 0x127c4d08407082e 0x24dc5988f9b0946 0x25a41238203118e 0x28a44ee897512d6))))))) (q (q (q (q (q (q (w 0x112424684fd0eda 0x1cfc02b88cb0466 0x44c39d872d0e86 0x28ac025859b0b32) (w 0x15e0a78d210ebe 0x91c480867906e5 0x22446989af1452 0x1e4c47f89a30362)) (q (w 0x231c4b584fd082e 0x2a63b689751006 0x208c05487c109a9 0x1b43b68975118e) (w 0x2194317820309f6 0xe6c0a78d2100ae 0x12c3d78a0b004e 0x21a013c75f144e))) (q (q (w 0x12c22989dd0292 0x46c883405792d2 0x15c59383931346 0xf9c4ba88a104ee) (w 0x124c02587730f8a 0x228420b82b880af 0x2a6228844b1006 0x3ae415680690a2d)) (q (w 0x2cc44ba886904ee 0x175460a40d592d2 0x35424a80af0c86 0x114405488b50cc6) (w 0x9dc3d784490896 0x2cc44b58a7512ea 0x1dcc4b98ac712d2 0x2a6025821305f6)))) (q (q (q (w 0x10141a787510a99 0x28041c688b5090e 0x27740548df50b22 0x15c4db83df1822) (w 0x124c3b487c5145e 0x9dc1c3875f0b0a 0x1dcc4ba88a1118e 0x14bc2a840578096)) (q (w 0x7643278e8d11ea 0x80c1958a650ee2 0x17e44328d8d08a6 0x231c4508ac700ae) (w 0x1ebc3b9897512e6 0xe4a02bc04b04ee 0x21c08d8149166a 0x1db44ba89691142))) (q (q (w 0x21e0258a2b04ee 0x24e249809312f5 0x224114809b0175 0x389c4d180ef1616) (w 0x1f145178b2712f6 0x80c27d85610126 0x18cc317862908a6 0x15c1cd808710ca)) (q (w 0x12c24987af004e 0x342013ca2b144e 0x3a84056818f14b6 0x31e40f6809f0ad2) (w 0x51c2988bd303e2 0xc8428440578432 0x84c3ea82fb010f 0x1e4c4d18057136e))))) (q (q (q (q (w 0x28945158417103a 0xf9c5178975118e 0x296451387730f8a 0x24e249804b004e) (w 0x270c1d68479087d 0x27e3b08a27076a 0x196451486c501e1 0xbd479d89a11836)) (q (w 0x3434039800e8153 0x8642b7848f046e 0xa944d1831f015b 0x2a4165840b0f26) (w 0x27c4db8501024a 0x112404982bb05f6 0x231c5128a2b0f5e 0x25ac53a89751076))) (q (q (w 0x2b1c4b48b3114da 0x1f141f38a2f12e6 0x296451387731416 0x2a6249804b004e) (w 0x28ac40e848d0125 0x28bc0138a59144a 0x10fc0be40938f8a 0x270c584822908f2)) (q (w 0x29645128a27076a 0x26dc05681248177 0xaec653831f0176 0x2a468189a30126) (w 0x124c3e28a2f07ce 0x231c5128a2b144e 0x25ac53a89751076 0x25cc563896914da)))) (q (q (q (w 0x12c0138a590ee6 0x51c29840939416 0x2adc0578bde8153 0x3a842a740ad882e) (w 0x37cc1b28363001e 0x26dc21f8a790532 0x26c47c80ad0426 0x13ec10c84fd0ad2)) (q (w 0x1e4c31686351346 0x231c5158417103a 0x29b44b58a7512ea 0x25cc56389691662) (w 0x1b43b9870b0bf2 0x289c5128a0b0126 0x9c52c84930096 0x1fdc6848d5c815b))) (q (q (w 0x20ec4f68e6d17b2 0x2254279897510d2 0x1dcc4b48b3114da 0x112468189a281a3) (w 0x3444db809f0176 0x385455b8e8d0b9e 0x1b438580ad0576 0x124c50580930bf2)) (q (w 0x231c5128a2b144e 0x29b44b58a7512ea 0x1dcc4b98ac712d2 0x1b6025802714b2) (w 0x429428881051309 0x19c75c40939c6a 0x63c24589a30656 0x26dc10b8b4503da)))))) (q (q (q (q (q (w 0x9dc00880e31fba 0x2994850409f93ba 0x2242b78cdc815b 0x329c10b89a3063e) (w 0x112424389b71a06 0x1fcc071809f1fba 0x20ec46382fb015a 0x228413b8e7310d2)) (q (w 0x29b45988c3d12ea 0x1dcc4b48f3513ba 0x1ec1ff409f8096 0x1bc689407b8ae6) (w 0x122c007848703c6 0x2c241e7848500f6 0x268c4db8b93091e 0x27c0fa82150426))) (q (q (w 0x28bc1f381a10126 0x39cc40184930f8a 0x25d44508a2b04ee 0x289c0368f3513ba) (w 0x2894025877312d2 0x222a037c02714b2 0x2adc05685cf112a 0x228446382fb1c2a)) (q (w 0x25a45988a6d12ea 0x9dc3b98973158e 0x268c0448236813f 0x85c049809f042a) (w 0x1f1451783e71166 0x13ec4db84fd0ac2 0x17e431686351d7e 0x3cd473989dd00de)))) (q (q (q (w 0x200c563806d04ee 0x25d44b489731142 0x9c5128a590ee6 0x289c02584931456) (w 0x112419a8ba8804f 0x28bc20b86fd12ce 0x15a036c0270f8a 0x84c4ee89b7091a)) (q (w 0x268c036806f8406 0xf9c51784170f26 0x1dcc4ba88c70f8a 0x1b6249804b144e) (w 0x1b40748113136d 0x12c5138027144a 0x3a3438e838880db 0x277423c8aaf089a))) (q (q (w 0x26dc26480570ef6 0x259c19085090892 0x200c434887121da 0x25a4536896b14ea) (w 0x268c036849307ce 0x1f1451784170f26 0x289c0138973158e 0x12c3b98975118e)) (q (w 0x105c3c989a300de 0x231c3e283e7145e 0x12c513877312ea 0xa540e3406f8926) (w 0x3a9c22482eb1a06 0x31044d983f90992 0x26dc1da8b0910c6 0x277426985cd0c0a))))) (q (q (q (q (w 0x289c3e28a2f0dfa 0x2eba049c35d0096 0x6d400782632076 0xcd4394873b0d2e) (w 0x24c2468c0d06ee 0x1bf4036806f06ba 0x231c3e283e70342 0x289c3b9802712ea)) (q (w 0x1b5c184406d8926 0x38c435c8a290e2e 0x13ec1528569063e 0x219431786290406) (w 0x24dc01386fd0f5e 0x1e4c4d1896b14ea 0x25d44638a27082e 0x9b2037c04b0ee6))) (q (q (w 0x1c744a485251136 0x193c4118e5915da 0x105c53a80af1d1a 0x3d468581be8127) (w 0xb2c054892b0136 0x26dc114809313ba 0x112418f83210a12 0x259c15285cd0a96)) (q (w 0x1ebc438864b0c9e 0x29d440188691416 0x2b1c4b48a6d12d6 0x1e4c4d185f912e6) (w 0x1dcc4ba88c7082e 0x32d458040938096 0x289438e8a291d5a 0x2246e4409f89fa)))) (q (q (q (w 0x1234054809f063e 0x80c10989dd136e 0x1bc512809303ea 0x25ac20b87931346) (w 0x25a4536880310d2 0x231c3e283e7145e 0x289c3b9802712ea 0x282c03684930096)) (q (w 0xdd41bc8b888127 0x12c51280e9136e 0x2d240be409f8eba 0x22b44d1822917fe) (w 0x64458488631366 0x208c30289b7076a 0x289c04f802306ba 0x38cc4078cec8153))) (q (q (w 0x2e4c18e40ad8656 0x39b405689a309ae 0xddc4db869713da 0x2a44ee848d18be) (w 0x17342e7809f05f6 0x28a4325864f1d1a 0x24c075835d0046 0xf9c0d0806d0bf2)) (q (w 0x29b456387c5145e 0x25cc463883b10d2 0x124c3b9897512d2 0x9c37e8a270096) (w 0x126c52c406d9416 0x289c505806d0736 0x1dec136406d804e 0x112426d84c91292)))))))) (q (q (q (q (q (q (w 0x105c28882471e72 0x1f14517806f214a 0x25d4401806d004e 0x12c3b9896b14ea) (w 0x1c3487d8eac80df 0x144412382451452 0x1f1451790a5082e 0x1b4013806f144a)) (q (w 0x1dcc4ba88031142 0xb04512406f8096 0x10140474093804e 0x13ec2e689671346) (w 0x35ec22982032202 0x17e4432862f0c52 0x22d44db8b090126 0x28943e283e703be))) (q (q (w 0x9c51384930f5e 0x25cc563806d070e 0x23e037804b0ee6 0x17ec44586012025) (w 0x11447c88be90902 0x1e4c68188b10816 0x25d443488c70656 0x25cc563896914da)) (q (w 0x3a049c2fb0ee6 0x2e4c247807b160e 0x277410b8b09090a 0x24e10a809280f7) (w 0x1ec4db86b901ed 0x6f203dc9691e6a 0x3344d9869703ca 0x15a404d88f90092)))) (q (q (q (w 0x1ec316863509f6 0x24c4d182191726 0x1f1451783e70342 0x1bc0478f3513ba) (w 0x12c249877312d2 0x1260368027144e 0x2ea4267873f0b89 0x29640f086b90e92)) (q (w 0x9c37e80490736 0x105c51e4027944e 0x9e3e680268093 0x80c5bb902f21d9) (w 0x92c2c7406d8392 0x15c29885f906d2 0x1b44ee848d028e 0x1a945ba80890452))) (q (q (w 0x133425f90811d5a 0xf9c4b48a6d1ef2 0x1e4c4d1856f0926 0x231c3e28a2f082e) (w 0x2894075876f12ea 0x28ac3568a291c62 0x15e02580270d56 0x84c8628871010d)) (q (w 0x28bc20b8057136e 0x231c4018a750f8a 0x3ac3b7897512d6 0x1ab45148e31144a) (w 0x12c01386ab1456 0x13ec2b0911a80af 0x25a479a89dd181e 0xf2414b830b1c76))))) (q (q (q (q (w 0x1d7435280571416 0x13348408ead0dfa 0x28a47188a251ef2 0x9c3558a2b0d5a) (w 0x1f345138a590096 0x1ab45158a291c62 0x9e02580270d56 0xa3a025c09d04d1)) (q (w 0xb6c3d24027804e 0x22cc2ec852680af 0x1b64b98ac7083a 0x1be2ad82610589) (w 0x834036407b810a 0x21e21183ea80db 0x3c82047c3411839 0x11a049c2c9014e))) (q (q (w 0x5d40b980f90246 0x105c447404783fa 0x2a606184ea813f 0x2b60d681cf0f3d) (w 0x8646e48b4f019d 0x2ee2ae84fa815f 0x2be1a58dc9015e 0x12ba066c25b0589)) (q (w 0x2ae2067c22b0d82 0x1574058886f0c62 0x2bb2068c21902b6 0x405a06acc3b0c6e) (w 0x386422a8a3d0b42 0x9bc83640d79142 0x36680d80a3069e 0xe9416a836313e9)))) (q (q (q (w 0x5240c040e98752 0x200c2f540f7842e 0x8640574105918e 0x41e39e8bc6815f) (w 0x2812089c2fd01b9 0x404893411d882e 0x115423083d9139e 0x3caa091c213082e)) (q (w 0x28b2074c44901d2 0x11244e7412596fa 0x1cbc2cd83a90bf2 0xf044eb815b0e5a) (w 0x27743ac81231416 0x23407b418b96da 0x27740c589b707ae 0x17540928b6d213e))) (q (q (w 0x2f82092ca2d205a 0x2cec4cb418b9f62 0x120c7d885610dce 0x3ba41d484fb0912) (w 0x1cb4397859d1aca 0x41e089d702b6 0x28ba0cfc43d0eb2 0x2df2092d02d024a)) (q (w 0x250c19441a796da 0x23b48088c3b131e 0x6d63be86a90cb6 0x1b8c025d0cd0095) (w 0x6d451484b51602 0x13ec224844f0ac2 0x84c2fc8631139e 0x6d60918a0b02b6)))))) (q (q (w 0x268c36b832b0799 0x232c474880d013a 0x2b541ea8599001e 0x56c77486cf036a) (w 0x1f2c51881231416 0x427c64381a713ba 0x28b43ac87990426 0x173409285d50b9e)) (w 0x13b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,28317943557222744135099128151925380608389577637909),(3,71946574897498993421933261888592011288),(5,4686036011200463429657),(6,68010157747890537482051728),(9,140203168571432),(11,38387195256940211869229097),(12,125072408731856120678455367244188248254542733808217243545684197381),(15,1387146622072692741),(16,13208337187768711176199),(17,100609676443681),(19,2089081),(20,887310291930628229),(21,544755279439118145865691381904),(22,139103590695108),(24,98417364869254),(27,12953264180),(31,9003074083391570214952),(32,4685909879624235917343),(35,479164097572160320097658682721643249475592),(36,130870831952070099880812585),(37,4787193422950786455199692129476649),(39,968380035038945433),(40,62266801009150399167463567),(41,113260906021007),(42,38388006954214600514904086),(43,7707625171273383358596464526196785),(44,574473698805677192465142054952),(45,1040432129908023431),(54,13909408034862643290141),(55,8449437544856561950760),(56,9076766471448373223574),(58,84121834545192),(60,9799016488),(61,1031425481549848616),(62,106115153993780),(64,84121834528808),(66,9195003944),(67,37783433413500033971953693),(69,9731907624),(70,10268778536),(71,119997324825804764625444868),(72,13135104154777997049892),(73,940872212478506147679471886389),(74,84628054247701536751951879),(75,8301741978034516303912),(76,62870525909568882736169000),(78,532352000252231953354133512217),(79,864776898751209525),(81,7708048548278898633409100779954214),(83,4021840617514677665836),(84,114362363740200),(85,19647332212729982784610326),(86,285875567684741415975649954206861402678152743283392544),(87,8043496574799511093288),(90,68009715161149554038136982),(91,762589200042650530362150666244),(92,549710363109187388973622886534),(93,119860794851473),(94,136905708437688),(97,1908776),(98,1121516718168203417),(99,299608087904474109798338691081),(100,990912328974688415),(101,7563993819423502827560),(102,70126146975193351177961512),(103,58337681405927364815429672),(104,7933032297433958424721),(106,63473212919793457863615164668113682463),(107,1072094459814236539240495333380),(108,34714098604299567375037359250983741264254996946985),(109,2194777583539457875834119208572264779113265274604413517849),(110,4095636594410358423596),(111,9076766458802043297844),(113,10920940888539839766533),(114,8322285632),(115,57429880105953286979477646),(116,8194702601991943144583627077574696),(117,127008962437172),(119,105563586273341),(120,1044961022799355956),(123,7932928701448255119496),(126,2576106208142118839890548996939801),(130,15975173130948329078804),(131,1139540462862303411),(133,84122639949876),(134,86321663205428),(136,8560118003803140194344),(137,4095636594410358448172),(138,86321663090740),(140,702643465285042229),(142,309504656895294362931437994008),(146,64984190459764303940984872),(147,1013396238089224232),(153,11437229051169969790983),(155,4686035998006323896349),(159,64682217385380667170676761),(162,6789122482486937550983),(170,999917328065290387),(172,2398324456700885835801),(174,968374534258720808),(175,1112490274037334068),(178,1139537709519003701),(179,314463670976319991123525500953),(180,1720444882952659003),(181,26125390024826175387184786943403835493996145197060),(182,59488632143586669407084212438557589511),(184,762655692254032948622690271237),(187,6491138626824078832721117382508575),(194,1032478867289171909012273487901),(195,69790189732680891728546416555546869778),(197,74355727132373220223869078),(198,520010942184143745065625499635463871643692),(200,1040432129505288244),(202,7748474770410060284051),(205,1008889889078911009),(206,981889732597473426),(207,9372067503961449685032),(209,106113543577735),(213,36573843384974869593858077),(214,11806488233050628382752),(215,628928551690120832570972708888),(216,1819489987478298665),(217,923325345322639495),(220,62870636581021727692275848),(221,66800826099900788803485832),(231,314474553374898510371400196113),(233,68623971388602912900179371904869802005),(234,16711606425),(237,8052884153005523859052699559600149),(238,67405731857672160349945996),(243,552184128711380046182553460881),(244,106389936675052402558640157),(245,8523265060148270588057),(247,73751264200036359472685117),(249,9187325323304106098740),(252,869295892279394343),(261,1950088878778253332),(275,3568425521621356151583980035587671713535827997),(279,1044962122311065775),(280,70125999572398986744700968),(281,134155788370125),(284,4612231007312170688537),(289,13909308957866978517030),(296,113954688291365544941494313),(297,1040457422433624104),(299,95118829191208),(300,9113547359708362563741),(301,125905692565544),(302,90718635196456),(303,125905154768936),(306,125905692565556),(307,125905155432500),(308,774709854475821097),(309,1026915284114505769),(314,314474552710815711071929016361),(317,1052364497245899770231578312751),(319,7707630123941009659610326016368665),(320,274853519207667371243443904518),(321,30829748465705265861550086),(322,100617059360808),(323,96218475716648),(324,130868618297740309718884356),(325,100616522227752),(326,127005875298344),(331,819750800901324841),(332,1035923583015108649),(334,9150449853405432553513),(335,19647258425753688349073437),(337,74355948493304303359090835),(346,101716034101288),(347,114859316620756203868667949),(350,8560118009300832780328),(351,8560081975006121230376),(353,8560118009300832550952),(354,8560118009300698333224),(355,58033125377500208186187801),(358,220455974060076),(363,824246703276367912),(367,11363685274753373151252),(369,337592013149264528660112318194820608917520),(370,12819341489),(371,828750302635139124),(374,604184865318429929678664278057),(375,8191345248066774179987),(376,8560329705974398378119),(377,138554371768461),(379,139103724937421),(380,1013410532009648168),(381,37783396371375503777800224),(384,136901613223976),(386,51509329277412593564895366843241381892),(390,693282995252730980567636713477),(391,8486529181490973843486),(392,1035932928863944745),(395,8486502191232848289833),(396,4686036011203349413976),(397,131401304367238),(401,27203819665191654117556273),(403,9002857885867223064628),(407,4686036011203483729982),(408,106114751782952),(409,11879702568),(411,38388007003775639711572030),(412,42207532655818064186526380050776989832),(413,106114751766568),(414,1040432680737505320),(415,11879686184),(416,1787959290313760772),(417,314466089639638480372145266710),(418,4259959620610037559593086472453869518639783961),(419,38387859380282902230523945),(420,12953460776),(421,11879456808),(427,312047864561856678258408049167157133999874822549684240),(429,16442687540),(430,12282388532),(431,74357940935341591244529716),(432,9002839860471919697972),(435,940927521831035315783253532701),(445,846777896022474804),(446,9002857885867223318580),(447,9002857885867223187508),(448,9002839868169239298100),(449,9002857882567748780084),(450,828757449729155124),(452,4021840609816753848364),(456,7261984144513478249273217291558953),(459,38387859353240412939870237),(461,83571004678233),(463,115465624213968196416708655),(464,8449622213886458642565),(465,69292256571961900360634815544434196500),(466,855785096552431766),(472,58488547073515932024524567287716642844),(473,101717106917416),(474,101717107744820),(475,136901614297140),(476,106115288719400),(478,7084121734787014844445),(479,101717107744808),(480,136901614297128),(482,106115287646248),(483,123624471543795897587802144),(485,101715093651496),(488,38388006945207401125765145),(489,4686017983609358000159),(491,136901614051368),(492,38388006751547119590703126),(493,5699666614769359649473808560234516),(494,9150449853405433364533),(495,9150449853405433364521),(496,9150449853403419287593),(497,118211594346631),(498,8449410521610939695156),(500,7748194933777994114737284432904236),(502,1711436584052023349),(505,130870721258093759498174490),(507,299612923607752568314836262918),(509,105015240130715),(510,4095636603756207259692),(513,1711436585125773363),(520,123153423212569),(524,314473343821889584590173216793),(527,2250741493063529701382),(530,314474553005990655443782287404),(531,9371954918371362455710),(532,37479061866046405432672284),(533,29319882571365127322697757),(534,19345137664825822487609374),(535,106115557081245),(536,103916399468596),(537,139100906020916),(538,139100905914525),(539,6936898554770341732062476288802855),(540,106115556941876),(541,12281905176),(542,16712015912),(543,4237620762121651957866258308742545681855217751),(544,139100905906228),(545,139100905775156),(547,57430765657760713921446034),(558,11363464594522804396052),(560,38385793119740276307656724),(561,767561209781089096344594063385),(562,1000293939749591028959828959285),(564,122113314269277611119419424),(565,19184919452284423721119987106623980308436783542180251798061081),(566,26598766387497142648471569),(567,36573806527533662142373929),(568,76473561164703735578198173),(569,314465182133594509408584589334),(570,106115691372716),(571,58337607600936672474431647),(574,38386973832963681350451225),(575,7932969247588931018888),(587,115464222261430136812830767),(588,68010194889089859217252497),(592,314474552378630200908149293088),(598,869278850789572744),(605,8560320694376492990597),(608,124826276911211768690958415),(618,9076766462650870865972),(623,9076847541189870796937),(624,127558449938628),(631,85770296369245),(633,224306412503116),(635,6490593926859231785693651566805024),(636,123160135065756),(642,1445725307562344510),(643,1711436586065436741),(646,846835615479039308255109308441),(647,6287762396230307252567783200038930),(648,11363757329598632009769),(649,130305886830728),(650,124826276843654475745517590),(652,8560158546095391178792),(654,14094442994028134785086),(655,126035202730826948493983789),(656,8707800064226497757277),(660,1720444885033164879),(661,122060220588167),(666,7261795921103104352260719196184583),(667,16711606296),(668,1044960471768170628),(670,11437373169107428777991),(671,1121531562514907176),(674,7637807818416556556438),(676,8781663611061588770958),(681,1044958823038181559),(683,7637672709877039988872),(684,11419330872861255594058094492116860724041465692184),(685,15638241320),(690,123709689569486),(691,1040457421293019176),(696,15638257704),(700,4361233110410890187778998337069188),(701,1751949738842415122),(704,93394205601230858849075253),(705,130857387729111),(709,1720444883153936415),(710,933445176853336177676560818217),(713,12617969311018801291286),(715,1008893188150665249),(716,122060220711062),(719,114852565098913880152408109),(720,1396149973036736519),(727,3210026233041367851037),(728,1860040528415645746),(729,38388006850631809420754975),(730,1801492083522560018),(731,20106358449242919632721353546200719382),(732,1040449721691324548),(733,14093884498192760496175),(734,1031424930250530868),(735,74357940935342691024519315),(736,6490670681256807985194485699256342),(737,628947897159989211547749826710),(740,106390084249004992301891615),(741,1387144423317872660),(744,1031410636598706216),(747,46524764848134845883052994417496489988),(751,8560158546095525396520),(752,139103322218702),(754,139103053660317),(755,8560329705973257527336),(758,309521583406448604964677025821),(759,37783433282878050243330084),(760,46196027622603199355924068726632161286),(761,138553499295900),(763,1044962121572622481),(765,12618009845614873600022),(767,11363464595622852960301),(770,4612231007314452406297),(775,1044943978355695656),(782,123710025162956),(784,123710024106014),(787,124826276897701520571383855),(796,477900472504160119234267160729),(799,1843324),(800,1022576255403432186992226877477),(803,108312969494662),(804,36573843362459620370456612),(814,224307217989731),(821,4686036011202275639356),(822,7221300427746963705813745826824212),(823,73752924452052735045443636),(824,7647018130938571280943393435738153),(829,113945944534679554819080245),(830,6287861431433450082987026082316294),(834,963840147366273049),(841,26296424243129542303227924),(842,19647332212727234408218646),(843,81922609283100),(846,628943666140936430689460854825),(848,15385147575053326917677),(849,1121522215726293044),(856,63473212966837597392507728418763554860),(858,8523265057397880832040),(861,7121294493397982355496),(862,7932969247588931018900),(863,933445177628094932869316010006),(864,106115288473640),(867,532372554315810976548017905704),(869,4464508418342605004825),(870,1365185175439756402694),(872,314474553374898510370527682585),(873,8744607941095278452840),(874,9335151509363249340604),(878,15237582629110666403887),(884,1139536613564719249),(885,9335097462319832473640),(886,574460400068223070638363279400),(890,14093884498192760430639),(891,1044962121573073032),(893,126035128835757662777286697),(897,1000352270494192412866270928913),(903,118211392823449),(904,604184865318429923083742674984),(910,4650170931352864457312213952875388731694424105),(911,68627358568342417009362104317175578664),(931,4259921471595435760966903779473255261106700320),(932,130857387614374),(933,63473212974262819592171896763876474910),(935,1139548706783264820),(936,16443547700),(937,1135043461982748725),(938,435607955214737622046347609804172169461766),(939,968387732492722311),(954,4237560836700894885840137040723616779854921748),(955,1040453574142902404),(959,37782510954695860020543520),(963,11363649242107861958661),(964,435607955214737628695882393590545460174866),(965,7932924208295196221575),(969,11806353092076122742801),(973,36573843362444225194147860),(974,1031427681042202664),(976,8560158545545769582632),(980,113945944516662409074057247),(981,127008962699471),(985,6287700498321574759799280741048341),(990,113945944534679554819022901),(991,1044958823239434373),(995,1843320),(996,7647042894575060158912772199399479),(1001,11806208974137992618001),(1005,6937351643846813355839427004743687),(1012,38388006895662306659917849),(1013,70126220901775185808523398),(1014,37781330218940160975093792),(1015,828759099600740392),(1016,213858904293420),(1017,222652312633348),(1018,3318039),(1019,224851335888900),(1020,609136623815170812868958421032),(1021,15385147558008749203476),(1023,1121530463204597913),(1024,216057927548972),(1025,3547445),(1026,240188780625143531241661005846),(1027,8560118008750942519336),(1028,3318025),(1029,222656205463556),(1030,1786065),(1031,89464348029139843910148101),(1032,8560113500203512963112),(1033,38388006873149807692054560),(1034,314474552489432276835808804896),(1036,3350799),(1037,3547409),(1042,1044962122244219016),(1044,1121500773102043188),(1045,37783433354935644885319712),(1046,6287861432944607357505312550699014),(1047,16980549684),(1048,3350807),(1049,114859316620756205881958445),(1050,1121499673590276148),(1051,6247591280041382783849506246402068),(1053,3547417),(1054,6936804524215174070300),(1056,1824027674583752780),(1057,3318043),(1058,1783495277937418316),(1059,1040449723704746024),(1060,232751467765222564116929134614),(1061,3547423),(1064,3252517),(1066,886396201694690895436865437737),(1067,470467693448185180483509993616),(1068,3252519),(1069,7932955736241568268447),(1070,1040449725516931225),(1071,2576165632589104088524123466432537),(1072,89767428043307229095829545),(1074,122609975935006),(1075,3481897),(1076,3547433),(1077,14646976032994075500562),(1078,945856316234855744563084771390),(1081,222105241501740),(1082,224854020571180),(1084,213861052039244),(1087,36573843362444225194131464),(1088,4464580466589988847624),(1089,1581180),(1090,1015872),(1091,216060075294796),(1092,220458121805900),(1096,2072640),(1097,945857525197613888833510654014),(1098,886468435123296014099766976591),(1099,217895582757060687011158106117),(1103,70125630461850188782829608),(1104,3547447),(1105,1787978535861379090),(1107,1837518131762454546),(1108,4828284216206328998172098784467309252449607698),(1109,1004422578101125279),(1114,8412152194057900466201),(1115,12953534641),(1116,314474552489441284032781590545),(1117,1008892088639037473),(1118,68010157882999076662984851),(1121,37782510954694210417598493),(1122,1139511322648936488),(1123,3547457),(1124,51512290927688938728386912515430735925),(1125,119861197504711),(1126,136902083575872),(1127,89464348038143194538647559),(1128,14093884496543492988990),(1129,3318085),(1130,16711123008),(1131,38385793119740276307787798),(1133,3252551),(1134,3318087),(1136,126045163959114853190877234),(1137,1878068121400131634),(1138,217709342736460),(1139,172884214037699963453313920239611280605213),(1140,127557107327109),(1141,1139538264443338916),(1142,37783433323410446352719904),(1143,127008492937366),(1144,2039932),(1145,1108003719927685279),(1146,3318097),(1147,3318109),(1148,7674633752569565028492),(1149,8523224525002106986646),(1151,4464580475937112850464),(1152,126034354072493372836585513),(1153,12483698728),(1155,9002857885867558862900),(1156,3514711),(1159,38387859353240412604334111),(1160,3542193746400837730332),(1161,127008693756039),(1162,1044960471164190852),(1163,968374535735943208),(1164,1134992872366907445),(1167,314465182133594508309005803540),(1169,762589200042650530363560067078),(1171,1044962121573064870),(1172,1040449725516931204),(1173,1387177408666705940),(1174,114362498097192),(1176,125909181988997),(1178,628943061603883831368224251945),(1179,3416421),(1180,3691784822940294361216161908531254),(1181,1071986469256954001),(1182,5829743153170881191989),(1185,3449191),(1186,3481959),(1189,11806479192864413949969),(1192,1139494275454263349),(1193,572005537026596895),(1196,4686035992508094652447),(1197,8377207150223629513389973537742888),(1200,1860053722890649650),(1201,4464580473187998277652),(1207,9371657626911563587637),(1211,4464508418343209238560),(1213,4464580475937247166496),(1215,6789122479188201316392),(1216,38387859353240413409640479),(1217,4686036011203080978492),(1218,11363757335096324431892),(1220,3137845),(1221,1387137824704372755),(1229,609140250592629652908191940660),(1230,115461677083684206663426110),(1232,886461786031288140784654999584),(1235,9334881264244320411700),(1236,11364000529476068024340),(1239,15369609352),(1241,103915527053364),(1242,7932924197848627708051),(1244,373896279871193124455749967925),(1245,8560117987302747471911),(1246,6936804518167793008680),(1247,4706090994733196705770627907698743),(1255,314474552489441271389002047513),(1270,84628054391816724827807751),(1271,574473698252265853157117050920),(1272,139100905914420),(1273,455608181404255965171851526174),(1276,9076626847213594787892),(1277,8449437548705657290792),(1278,314474553374930043264500727863),(1279,2039910),(1281,314466089676631050460145819670),(1283,7121271961105254645893),(1293,8523224525002375233576),(1307,89464975218441099283865638),(1313,20771641823605095446427393680902094866),(1315,1035953266741813289),(1323,1022420481855488052),(1324,123159664599129),(1326,1044960471835836614),(1327,1022418281489924148),(1328,1720444885033271358),(1329,26587663495794422669171317464946253862),(1331,1720444882952806462),(1332,10268852361),(1333,968361341596360756),(1334,3383639),(1335,4021840619162602684460),(1336,3383607),(1337,14093884498192760234015),(1338,3416445),(1339,309521885637935054162676383776),(1341,309521885785522518650746675232),(1342,7564052382712138514580),(1343,1013430876867133599),(1346,968380035038961716),(1347,115463853326531619520241686),(1349,1013432525530955935),(1350,74357498024312842293927976),(1351,12617996333166656643094),(1352,1396149973036736534),(1353,1720444885033402462),(1355,3383679),(1356,314474552489432276284576596023),(1357,1139542110049198132),(1358,87421443301508),(1359,123709488226454),(1360,4990047223805073543605530114949160),(1361,15905816676),(1362,14093884498193162969135),(1363,93696436957029485011869727),(1364,38388007003771790749605943),(1365,93696437038112420380680239),(1366,38388006873149807222194205),(1367,14020088513050138124341),(1368,8302025743298712887456),(1369,240188780772721991280060792854),(1371,106389936675054051826204704),(1373,2287643992259098345492),(1376,520010942184180883266804128604303265316908),(1377,8377209640306520280664074363527190),(1378,115758484614792717451845673),(1379,3514721),(1380,38388006918185803495940137),(1381,15827743316089871400992),(1382,1121500773101920308),(1383,127008023134358),(1384,103367843513969610435272711),(1385,139103724937412),(1386,122060220391559),(1387,14093884498192558989367),(1388,3137857),(1389,869283249036443676),(1391,6288175926842787762340842975961129),(1393,732897077063310508672084484104),(1394,1062975419294580776),(1395,212942311368808125136680042500),(1396,127556637565063),(1397,1387138925356941332),(1398,3320765255823988736044),(1400,9002857885865813893172),(1401,118210855846020),(1402,7932924198398114988072),(1403,9187523502030755905671),(1404,7933045821429597528223),(1405,4464508412845046923284),(1407,3449175),(1408,15369609380),(1409,32946549349750620708782124),(1412,86321931657268),(1413,84122639171612),(1414,127557107761288),(1415,123614657439076978249580550),(1416,84122438541352),(1417,3416373),(1418,1108003719927292039),(1419,8449437548707335872564),(1420,100615582834718),(1422,824257148368265256),(1423,8560118002702890442792),(1424,609140250887782074881512988724),(1425,725163659088871452),(1426,3449209),(1428,7047201228890927759392),(1429,59152755433121046056936124568792580132),(1430,1013428127349784711),(1431,1013428126947205273),(1432,3383655),(1433,1720444883154198590),(1436,8449437545957482864692),(1438,84122639843380),(1440,604183654732187151995224883252),(1441,118207768879236),(1442,84122774044702),(1445,100615582834820),(1446,103367622126017478889357334),(1449,37783433282871452972195881),(1451,37783433282875301464145940),(1452,14020097521897922011165),(1453,11806479192864883712025),(1454,720660063086346385),(1455,869295893421146257),(1456,828750302903738501),(1457,4686036004055584063548),(1458,314474552304843223513463930918),(1459,14093884498192089227295),(1460,136901614051380),(1461,136901613223960),(1462,4686035998006323879967),(1463,11437553318590417354790),(1464,2039872),(1466,86321931657350),(1467,113260906135695),(1468,38385793119740276106379296),(1469,7261974179330826700152283356323872),(1470,2039934),(1471,314474553374930043264500744252),(1474,4095636601008770613294),(1477,3137847),(1479,31133160660864922755940356),(1482,106389051217824415880945733),(1483,38388006895683748747452445),(1484,1387141674270367780),(1486,103367843486943064869191750),(1487,1139531116677685405),(1489,1396149973036736550),(1490,13134545706772720951337),(1491,314473645795076575262272897056),(1494,85771907293237),(1496,886463599641382996314285588558),(1497,89464348029142593159110694),(1498,74356059178275094559817878),(1500,11437553318590417379366),(1501,7674633752569565028488),(1502,1711437685778513980),(1503,38388006895662307465281567),(1504,11437445232199360462895),(1511,218254266122244),(1514,84628386437713650757320721),(1517,1071984268623085677),(1518,1144019871287582878),(1522,1139511321576022068),(1524,217707194990636),(1526,1022644862607760086704482541600),(1528,4464548966684787671072),(1530,75566055071195379098968221),(1534,11806208974138261053457),(1537,14020088513049064284205),(1540,7221260807318735326679160785797124),(1541,1720444882952634419),(1545,1843264),(1547,76471568700152851494854813),(1550,1396146124611698710),(1553,38388006873149807557795872),(1554,1121531010141839510),(1555,37783433305411993647718429),(1557,16712114228),(1558,1040455223410835663),(1559,127008694296791),(1560,1108003719121903763),(1561,118210789040275),(1564,74356280539203979342659716),(1565,38387490413869084560539692),(1570,828754151395762311),(1571,1139511871331786804),(1572,8523409190179820527769),(1573,51509674068472335329081600336944357380),(1576,1044961022799028276),(1579,38388007003775639376035900),(1580,4686017978110256078873),(1581,38388007003778938716274776),(1584,38388007003775639510253630),(1585,614076294640225621443714646069),(1592,702640713217089569),(1593,127008962699430),(1595,999917328870596761),(1596,67102135271649454511538321),(1599,127008962355252),(1600,9076874545743393079471),(1603,983142),(1605,11363433067675876794373),(1611,8781650092015765151889),(1612,4464508418343074922528),(1614,85772108734599),(1616,1108012517295775942),(1617,7121271975399778410649),(1618,1720444885033402430),(1619,4464508418343209140256),(1620,11437373174605322436639),(1621,14093884498192089202719),(1624,1148536115768320153),(1627,86869941936183),(1629,138003139313814),(1630,84628054184646193965113349),(1631,1044960471164297352),(1634,136905708314808),(1638,130879428305966674848686121),(1639,25993897505195122300600324),(1640,828750303037956231),(1641,828750302635262087),(1643,1396149973036507155),(1648,106390158035981287140098077),(1649,139103590695076),(1651,27039163078392112585850225518999891879081376104454),(1652,37478951172067865758367772),(1661,15385134050510213914643),(1662,108202698242201285109932073),(1663,1004420928229703839),(1664,4686036011203483598910),(1665,11806353092076256960529),(1666,14094708658021262041135),(1667,1108007568553951255),(1670,7674638256169058181253),(1675,8301863596116719902856),(1676,945892580172179104599290535968),(1681,96716463925156080141918229),(1682,4686017983607143129113),(1685,106390084249003342497554457),(1693,1720444884831576111),(1695,27649843288),(1697,135255434215631),(1701,1071984270166999255),(1703,11806488200064943915055),(1708,2361444477154332344336),(1710,405368501919383568),(1711,1044962122244219013),(1712,38387896201692564555038751),(1713,127008492937426),(1717,38388006895679900658098201),(1719,716156463458975889),(1720,12618144953603694714902),(1723,19042574141505591390339090),(1726,11806208975237504294929),(1730,4464508400198784040980),(1734,11806353092075787255839),(1736,115457101809195093984813111),(1738,13134568226422474448964),(1739,1387141674270367764),(1740,11363487112521276694548),(1741,1044953324808372359),(1742,118211392823431),(1743,13134550210374026240036),(1744,106390158035981836895903769),(1746,123709487833223),(1747,1013431975707672733),(1748,1031448024155627655),(1749,11806488200064943775769),(1750,6003850749926614263741969265213446),(1751,1693478812337889368),(1752,1693419987123503145),(1753,125909182128261),(1755,1013430876330262687),(1757,11806488200064943972400),(1759,11437553318590417379350),(1765,11806353092076257116189),(1767,968361891083747463),(1771,127558449922184),(1772,968375085693083783),(1777,4685909879623765975069),(1778,299612923976687449788758859793),(1779,1144037465621373086),(1784,8080498149338322731155),(1787,124825059259460919339827222),(1790,38388006895667805359087654),(1793,517280375533267470266346813816649917022214),(1795,38386715538020300621275180),(1800,12617996333166656675859),(1801,1040455223410417811),(1802,106389936675054052161806368),(1803,999917328065290393),(1804,11437553313092724973609),(1807,11806488200064071442464),(1809,12618469214426132832278),(1810,2039904),(1811,37783396443433098956496925),(1813,4464508400198784024584),(1814,11806208975238309601309),(1815,11806208965890850103313),(1821,206716306989143),(1822,3320801288470640820242),(1823,134155922612429),(1824,4686022490505305563183),(1826,14093884498193632993367),(1829,114859759342613973703311405),(1830,103367843595034403728408646),(1832,106115557081140),(1834,12839492372788973019164),(1835,871548175516229443590220685337),(1837,127008022667411),(1838,1013406683718885509),(1840,7564052382712339865754),(1841,12617969311017995542547),(1842,1396149423549374502),(1843,139103724937380),(1844,84629271876933285769805832),(1846,12617996333166656430099),(1853,6789122479188066156560),(1856,76473782561670216627486877),(1857,11437553330685045162015),(1858,1720444884026613847),(1861,38386900045993434027507756),(1862,12986944728738331992096),(1864,122060220588179),(1865,11363649242107862130708),(1866,85772107948053),(1872,12483698833),(1874,15503843494),(1876,1013431976714248337),(1881,11437445230550093045801),(1883,136904567349432),(1885,38387195256937462955900969),(1888,103367843486942513972305945),(1889,1711437685778645084),(1891,4686036011203349512252),(1892,6789122481387425939589),(1897,7932996254342885589137),(1898,38387859353240412604325913),(1899,13909417040410885677094),(1904,1044949476048052369),(1905,933445176853336168330711982121),(1906,4021822604766240948252),(1907,11806353092076257017881),(1908,1108005919286091926),(1910,314473343821916608937387810857),(1912,38387859353256356462649382),(1913,314473343821916618283236646953),(1915,1711437685778645052),(1916,1121530463204860088),(1919,314474552378733797443809763353),(1921,51177813408813617934255669873480155177),(1922,51509674068472335439780080278497861653),(1925,1387177408666705956),(1927,14093884496543895789647),(1929,732891939054790164705695703045),(1930,1720444884026400827),(1934,9335178530961617551548),(1935,1842020078028251140),(1936,1711436585125765173),(1938,4686036011203080994878),(1939,299612320325443395514253123604),(1940,30829748429675369062522886),(1941,1819524072808636460),(1942,4462635249165255850931743397904516),(1944,13208422760010325221414),(1945,108202919607636519910367311),(1946,124825169939925362268364831),(1951,1720444885033271343),(1952,84628054391816724358004743),(1954,1720444885033148487),(1955,945889557857643573877366472783),(1956,14020088513049668362285),(1957,123709890871453),(1959,7748506940007999354957400151801950),(1961,93091014645392451370721300),(1969,15237452002731642806327),(1975,11363487112520941248532),(1976,38388007003766840799698989),(1979,89464347848994209547993124),(1982,7121267459154894831764),(1983,139103590449316),(1985,725163654659670032),(1986,16979329088),(1987,762589200042650528713487319046),(1991,7010591510957521100935),(1993,8301863582922177691793),(1997,13134568225872583925796),(1998,1044962122311065735),(1999,792721505079361672),(2002,1819489987679658030),(2003,13134550211474074664996),(2006,84628054144109948558254087),(2008,105015642783903),(2010,11363649248705133297709),(2016,824246153117843588),(2017,100615985488004),(2020,67103315957858958371430554),(2023,860288146021327007),(2025,824246153117745284),(2037,479173402654916073845718250449358614528065),(2041,6247705145133200958469876819853316),(2043,70126220757663846895968406),(2044,37479061866046405432614940),(2045,84628386437713650757304337),(2049,5071174386037333283627667467509910),(2053,314465182133603519358027694100),(2055,9335151509363181977757),(2056,7748194942240954539450896461865004),(2058,779210707002597512),(2060,68010268698597895616839708),(2061,11363757328498919055401),(2062,604184865318429909888865058949),(2066,1022421581367271574),(2068,551314261484843848226310763497426805530645),(2070,2072696),(2072,4464508400198784040968),(2073,2072672),(2078,314474552489409746191140593681),(2080,1387190602873348132),(2081,56826403584211639903729111528567259140),(2084,11806208965891655467037),(2085,115465919361883271307444302),(2086,115465919361872275654205518),(2090,1842001386330562566),(2091,8215069162499249865175168515637254),(2092,8486529200182671515712),(2093,172883549078859006285839713605570126725124),(2094,93696436884977388666396697),(2095,19647295278696244109811718),(2097,103366958029716727928135687),(2098,9335178535360335151292),(2101,1720444882952609847),(2104,4686036011203349512284),(2106,136345952133145),(2108,314474552489441284032781615133),(2110,38388006751547119590703133),(2113,15053106167432971141196),(2114,2454389459136098560951034633723926),(2115,4464548950739855474713),(2117,1720444884026351671),(2127,138548934877277),(2130,37783396371375504448987172),(2133,127008962781399),(2134,1108009218089869462),(2135,38388007003777839204311069),(2138,720662262310944901),(2139,38388006873149807557607455),(2142,79167588868105),(2143,38388006850631809420746777),(2145,14093884496544365289527),(2148,968361341327933585),(2149,106390158035979637335777305),(2160,96718751479049957876768785),(2161,4219246330294658315468693994274948),(2162,11806488200064608370720),(2168,9224385467181551575197),(2176,36573843258874079222161425),(2177,38387859353240412134563857),(2182,14130777953351474946080),(2183,97020982933966261701959712),(2184,96718751479049958212427805),(2187,940940819941250607205258559565),(2191,63473212974271282773984560858452705324),(2192,1824005133320118278),(2193,6936898554770341732061924385153049),(2198,172884214037699961639851421868416647487541),(2199,117655865073689),(2200,855785096552194183),(2202,9076811512392583839894),(2203,8560302678328582004868),(2204,114859316629765052390809620),(2205,4686017983609626157081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bca091c2030239 0x52465882ef216a 0x48c4ee8865042e 0x10ec50582751462) (w 0x27484f8c87136e 0x4942e687990bb2 0x48e80784fa813b 0x2c02092c6e11c7e)) (q (w 0x2d72025c4b50096 0x23c451641a78452 0x2ee204ec09d036b 0x27471241bd84ee) (w 0xd940f3885a813b 0x23e414c800f1d22 0x13ec04d88e90366 0x3ba42b780d10432))) (q (q (w 0x1b3c3ac800102b6 0x346282849e8137 0x17e4310845b14c1 0x1bac142818a8367) (w 0x28b20dfd025074a 0x2a5c652409d813a 0x75e11a897e83a3 0x117204ec09d16e1)) (q (w 0x27451641d98842 0x77e10d86c6813b 0x56c19d83310315 0x77e1dc876703be) (w 0x786207842117d1 0x44d20f1c4171845 0x191c6eb41e5953e 0x3c04282c503cf)))) (q (q (q (w 0xd4474942198186 0x3362ad80cc846b 0xd4407d81030609 0x2284401898501f7) (w 0x2d940fb898704fa 0x105422a907d177a 0xcfc38b410386a2 0xa140c587070dce)) (q (w 0x30c04683bf113e 0x8de3b3870f0292 0x26bc58080830d39 0x1cfc6a1424b8d8a) (w 0x1d8c0a7885d0b86 0x4245884261899e 0x281a131c18102fa 0x98c0a18b431622))) (q (q (w 0x1554265892c84db 0x9dc22987ec84f3 0x7ac117842e851f 0x29720f5c65f0d5e) (w 0x1ae427a8ca10aaa 0x56c7d881be845f 0x9cc1cf82b0837f 0xa961e0853e852b)) (q (w 0x2ef20eac1d51415 0x115420b8049130e 0xae620a91108093 0x2152147c203051d) (w 0x28b215dc9410f02 0x78c51842c196e2 0x78e3e88a2f0426 0x67c164c96f145d))))) (q (q (q (q (w 0x38943e881e31416 0xaac390816c833f 0x2d5c1b789230552 0x268c192809b1d2a) (w 0x200c59887d3094a 0x25f422c88c71076 0x2ef43be8813130e 0x67c47884171462)) (q (w 0x282c0008a2b0426 0x38943e882c903c6 0x26dc516809d0582 0x233204dca2d0f96) (w 0x287c1a88277177e 0x3dc4e4419f8002 0x28c45178103127a 0x451581610b0a))) (q (q (w 0x2dc41eb808d0fa2 0x210456540f783aa 0x21cc05f80c1128e 0x103c6ac82af10aa) (w 0x1aa400b8ebb10c2 0x13f41258a1d048e 0x276c38780c509f6 0x67c13b8e4116a6)) (q (w 0x450f80f706a2 0x23543ef8a230efa 0x309418883aa802f 0xf0c3ff8af70e5e) (w 0x1b3c3ac8001029e 0x1f7c00b8a08817f 0x2d0a00bc0f7017e 0x3b842758ed30972)))) (q (q (q (w 0x26ac4e980890ade 0xe4487082b91492 0x24dc4338945117e 0x226444e8a711626) (w 0x293452882771772 0x1bec15d85ee8183 0x24d452586db048e 0x1c3c06284fb0496)) (q (w 0x124527828f13d6 0x41a880c1082e 0x3dc00b86cf0fa2 0x432412390408093) (w 0x1e4c125899f1422 0x314463880309f6 0x1e9c4ec89870e1e 0x28543be8b6d082e))) (q (q (w 0x2fc00b8049142e 0x38943e8800101ee 0x274516809b0f96 0x298479f842c802f) (w 0x26e1ed816e8093 0x12ba04ec2111f59 0x84c04d40bf869a 0x2d624480b48137)) (q (w 0x29d407c82b706ad 0x226434982fd1626 0x417422a88d700aa 0x1df420b8351025a) (w 0x2ef477287a48183 0xa347fb40c58efa 0x127c5fe8f2a81ef 0x41ac287836c833f)))))) (q (q (q (q (q (w 0x1fe2098c3510262 0x15c414683ab163a 0xce20f1c3bf0eca 0x504588428f8912) (w 0xade0fb85b28557 0xaee24e8ad91949 0x3df402880e7088d 0x1460a383bb08f6)) (q (w 0x39e1b6841f06e1 0xa92122c245112d 0xec432542a58eb6 0xb2e2e783ec8593) (w 0x3b040b885fb171d 0x16947368351025a 0x58c2ca41718c06 0x183410780c0859f))) (q (q (w 0x105c85f8eff07b2 0x2d845a240c1825a 0x277410b83d704c6 0xb6e0ea89b684c7) (w 0x37da177c0171449 0x169453685152246 0x2eec14d42f58c06 0x1694513429b857e)) (q (w 0x282c09683d885fb 0x28b417787d1145e 0x30450743058582 0x28bc1828213040a) (w 0x1f7417e87d10582 0x1f2c5188a2d05de 0x3c3c19140c1945a 0x24244638991094a)))) (q (q (q (w 0x2e3c40285951216 0x1df404d810101f2 0x105c40a85d50efe 0x26e30189cf089e) (w 0x1fcc1b28011001d 0x4ac54680e90752 0x112404d811b0242 0xbf421e8603139e)) (q (w 0x6d417783c10eb6 0xb043ee80c113fe 0x28b43ee8a27145a 0x2eec7e1818a81d3) (w 0x15bc0458d0d0132 0x22ec2cb819b0696 0xb040b080e903ea 0x3041e0875b0fba))) (q (q (w 0x28b43e58a31145a 0x1fcc88784688133 0x125c49140c189e6 0x175478f80c081d3) (w 0x1dfc12281210256 0x84c20b809b102a 0x28ac47886030b4a 0x26451680010582)) (q (w 0x3894516409985de 0x28b43e58a310132 0x27a44a98a148133 0x98c5cb89c88137) (w 0x1154501813511e2 0x28644db82db0c06 0x289451687df1462 0x28b43e580170132))))) (q (q (q (q (w 0x28c413a88f08183 0x4515809905b6 0x30450c87cb145a 0x28b47128a2d0fbe) (w 0x2a6432280d08183 0x11540da877d082e 0x289c30182c10182 0x5c5128a2d0fba)) (q (w 0x2645168a3105b6 0x3c9a00bca2d0f96 0x5c3b7896903a6 0x2fa4794808e8133) (w 0x3062d08f28811f 0x11545dc90e51a0a 0x2a5c4ba88a1118e 0x84c00b876f12d2))) (q (q (w 0x6d6691836e8337 0x2a440c48341107d 0x41ac22f83f30bfa 0x6c69288a10f0a) (w 0xdbc07c80ff1732 0x62600b83511006 0x35a0e9c15b0d69 0x35e4508dbf023e)) (q (w 0x27444e281d31381 0x20ec49585d6823f 0x100c1b741d39006 0x98e3658016848b) (w 0x10b463083fd1a01 0x142c814894e84eb 0x25ac53a8f2104a2 0x5c3b7896914da)))) (q (q (q (w 0xb060138a3084a3 0x9c50b42ef802e 0xc260138a50860b 0x228c2da84f12099) (w 0x14a41838b848623 0x445c5498a610b9e 0x1df43058da12196 0x25a454b896b14ea)) (q (w 0x5c3b78973158e 0xc7671e8640860f 0xc8e21086db1ded 0xca64ab88452095) (w 0x10b468083fd14c1 0x25d440191391256 0x25a454b896b14ea 0x289a198c0170ede))) (q (q (w 0x1dbc4b58a7504fe 0x9c4f54335802e 0xcee0138a228673 0x62219fc0271489) (w 0xd447824357881e 0x173c18e809286c7 0xd4c7858f2107da 0xe7c22c90868127)) (q (w 0x2f04625431d802e 0xb7c122435386a2 0xb7410542458842 0x5c3b6896312ea) (w 0xb76178800e8417 0xb7e20985ff1b75 0x117c78587b3071d 0x1ecc5cc42f186a2))))))) (q (q (q (q (q (q (w 0x11546df8367130a 0x20cc7264367882e 0xcba1b4c0170efa 0x34ec51b830305fe) (w 0x25a454b897510d2 0xbfe3be80170eda 0x21fa181c44f14dd 0x25d441d816f0076)) (q (w 0x21fc2f883718ee6 0x1dcc4ba883b02de 0xdd61468a0a82df 0x30622a80c11771) (w 0x3921bbc0271495 0x1662072c0170b52 0x282c4ee84cf02b6 0x16a4513912f0c42))) (q (q (w 0x2be04580ae86f3 0x11141c6c5e520c9 0x249c3a487390e56 0xa342f3815b01ee) (w 0x15c450589c913ba 0x1da43f28391899e 0x28ac512863d002e 0x124c3b9885f0f52)) (q (w 0xeb600b82630f5e 0xd2c4d587d71349 0x58c57d823f057a 0x30468284a3041e) (w 0xf740da826f080e 0xd4422a8bb91b7e 0x22844638769070e 0x25a454b89751006)))) (q (q (q (w 0x30624980170ee6 0x1d244ce872b0719 0x273414685e7124e 0x116c20287d7141e) (w 0x25d446383911b56 0x5c3b98969152e 0x98c51784cf0ae2 0x28ec3eb8a32836b)) (q (w 0x28ac2b880c1036a 0x3061778885075a 0x5c0dac5a92065 0x282a060c0c1145e) (w 0x101c0c4438d8ace 0x25a454b89750336 0x28a20c4c0170ede 0xe44517419b871a))) (q (q (w 0x221413187a90312 0x62651580170ede 0x232413785f910d9 0x25d445084551772) (w 0x28ba1c6c969152e 0x6260c48391a066 0x5642028a7d1391 0x27740b384fb01da)) (q (w 0x83c6168acf1416 0x15fc6188c331c26 0x1bdc04580791346 0x133c61784e10ad6) (w 0x289c0728a2b0ec6 0x1a9400b81890b52 0x30651282ef0182 0x3060608951145d))))) (q (q (q (q (w 0x1dbc518838d1121 0x133c2b88017004e 0x3965158017036a 0x216a076c11f138d) (w 0x3ed41a7811f9f62 0x66c505837513ba 0x200c44884131b56 0xb543b78975118e)) (q (w 0x3940608a2b099e 0x1cfc49440c1802e 0x30bc50587bf0bce 0x133c2b885a9144e) (w 0x5640608a3082b3 0x28ac00b802701ca 0x59451240c1945e 0x28bc06080e59456))) (q (q (w 0x200c64580d68183 0x1dba06bc97506a2 0x5c44880d7036a 0x2ea06bc2ef0182) (w 0x395432540bb8ac6 0x25843c187b10c9e 0x3a4c154865d210e 0x1d541aa898b01c2)) (q (w 0x25a46c28e2b0076 0x98c4b98ac71006 0x11a447b83c71076 0x1dbc4ba88c70426) (w 0x1eac09240e1802e 0x1ab415741258e9a 0x10c0928a29048e 0x23ec031844502e6)))) (q (q (q (w 0x3a544ee875502b6 0x1ea450580e101f2 0xf8443488c70426 0x30444887690926) (w 0x35c4ba883b1456 0x6d481980170ede 0x5c0138a31002e 0x39a2060c0e5145e)) (q (w 0x4b460e883b018e 0x169c3b789751142 0x39b43c440c7802e 0x20ec46386030426) (w 0x1dbc4b48a6d12ea 0x28ba06bc0170b4e 0x77c4ee40c18182 0x101c1a940e19416))) (q (q (w 0x11546df82df093e 0x2284463830d1462 0x1dbc4ba88031076 0x5c01382130b52) (w 0x196c5bd80da81cb 0x4f403283551fe6 0x2374428885902de 0x21cc5f488090fea)) (q (w 0x4143cd817506e2 0x25d4401883b0b96 0x25cc56389691662 0x84c00b85a90ede) (w 0x4167d2819e81b7 0x232c323857f15f1 0xfc11988eb09f6 0xe404e80210cb2)))))) (q (q (q (q (q (w 0x20ec46381050fe6 0x2a5c18e821312ea 0x16a43b789691662 0x2a8c3a680c3002e) (w 0x4143f985351452 0x27745cf80af1346 0x40407c8e951416 0x20ec463831d01b6)) (q (w 0x25a454b8b3112ea 0x1dbc1e985850426 0x224400b80e50b52 0x232c57c403f8182) (w 0x23ac580873f09f6 0x8cc455859a813b 0xad408f87410e86 0x2e7c04e825b037e))) (q (q (w 0x27743a6876702b6 0x1a9c5148a0b1392 0x98c1e9803f0d4a 0x30444880e50b52) (w 0x5c0138a31002e 0x17482b8104807f 0x30c05784e91346 0x16b42ba8b9d097e)) (q (w 0x39b432782c90a96 0x28943018ad117da 0x25d441d88c7063a 0x25a454b8b3114da) (w 0x27241098973158e 0x1dbc1e989dd04c6 0x2e7206dc0170b52 0xb242ba8e850d02)))) (q (q (q (w 0x36c512860317da 0x25a454b8a6d04c6 0x16a43b78973158e 0xfc06088910426) (w 0xfe00b82c1002e 0x25d4401898b1151 0x36e00b86ab0ede 0x27743628b9f0139)) (q (w 0x91c50589c91452 0x98c1e980db047e 0x25d445081bd0426 0x224406085a90ede) (w 0x2892060c017007e 0xfc44880c101ae 0x1c64799403f85de 0x1154861818d0f76))) (q (q (w 0xfe01f90328183 0x2ec430c88db1241 0x1c643c1868b0a5a 0x11643db87bb1daa) (w 0x2a5c59886f3073e 0x35e00b876d12d2 0x3e1c390806302d9 0x3fc20a82051b32)) (q (w 0x2cc44ba88031076 0x5c355876d12d2 0x396686800e81b7 0x1ed201fc03f145d) (w 0x41637982731e62 0x8941a681a301c9 0xd0401e8c1c81cb 0x24ac450808f03a6))))) (q (q (q (q (w 0xf64018d9703c2 0xc3c3831111c1 0x20041668955007a 0x44e44958a9703c2) (w 0x365c1a8896b14ea 0x1df436e89751006 0x5c2d4876f12d2 0x3b44e54003807e)) (q (w 0x28640708a24807b 0xc01ec03d01c3 0xe00b803f0472 0x1a7c32c831112c1) (w 0x4a44aa8c1d04de 0x2fa42b88763099e 0x28940478801059a 0x3dc41ab86dd1456))) (q (q (w 0x25d4450877d06a2 0xfc3b78969152e 0x3e408080170b52 0x5c11c803d0006) (w 0x16a401f8307007e 0x24ac3ba4003802e 0x3d141678bec807b 0x180c54b8a6d0b52)) (q (w 0x2e14165846a811f 0x298488b803d011e 0x26430185bb1c8a 0x200c3be80030c0a) (w 0x29b44b58a7512ea 0x25cc5638969152e 0x5c2d4803f0ede 0x5c2d4803f0da2)))) (q (q (q (w 0x26601389d48007 0x3612001c00305dd 0x25d441d830d0682 0x392076c0170ede) (w 0x15bc14d40e58ade 0x268c1a4808b0346 0x8440618a1913ba 0x2bec076823f03ea)) (q (w 0xe1c33f836317d2 0x25c41a8827b14e6 0x2a5c1ab8f711142 0x16a43b7897512d2) (w 0x3b600b82c1002e 0x357489c805f20a9 0x175406a804709e6 0x182c865858b0b92))) (q (q (w 0x24a02fc1fd2276 0x2722049c3ed0baa 0x3b407080170472 0x3c3c02f8003007e) (w 0x25d4401883b0efa 0x25a454b896b14ea 0x16a43b78973158e 0xb0401f8003002e)) (q (w 0x16a413f405f802e 0xfc02f82ef002e 0x16a43b7896b14ea 0x173c335405f802e) (w 0x41545e784f303c2 0x445c0b8803d0202 0x1b443028e6d14c2 0x2b4478785bb0c06)))))))) (q (q (q (q (q (q (q (w 0x25d4401883b0efa 0x2a5c536896b14ea 0x1dbc4b98ac712d2 0xb0406ac0170b52) (w 0x175484140e1802e 0x180444a864e81db 0x25d44018244824b 0x300a09ec96b14ea)) (q (w 0x17a0acca750d42 0xe01f800301c2 0x17e0018c13144d 0x38628386d91b29) (w 0x35c42c7812b098d 0x4ae278860d0aea 0x16c04b8fd301ed 0x3cac4d182d50116))) (q (q (w 0x19ec81485710e06 0x272451589dd1416 0x42fc4b48a6d118e 0x142c4ba88a120ba) (w 0x1dbc4b58a751dee 0x5c2d384170cd6 0x246c09585dc80b7 0x172c09e887511be)) (q (w 0x125c536880300b6 0x25d44638969152e 0x25ac53a8ef70a16 0x169c20b866b0ede) (w 0x169c19a405b802e 0x98c02d4097802e 0xbbc00b85a7012e 0x16e01f800300be)))) (q (q (q (w 0x16b438180af1345 0x27244ee80c52052 0x42fc5368975118e 0x3bdc28589690982) (w 0x19ac3b7896b14ea 0x3fc00b85a7082e 0x183483180b6812f 0x25a453689751006)) (q (w 0x2bb400b85a70ede 0x4f41b98389049e 0x2a5c55288030b96 0x142c4b484c112ea) (w 0x1dbc4b58a751dee 0x5c2d384170cd6 0xc02d82ef012e 0x31202dc03f00be))) (q (q (w 0x25e53a86110c2e 0x36ac22d88c101a2 0x1df407f841703f6 0x56c6d381e4815f) (w 0x27745058767043a 0x2c4e48a250c42 0x2bc07f8017016f 0xfc001805f00b6)) (q (w 0xc51380170582 0x247c04b88c081ef 0x2dc04bc4171b56 0x19a488f4165802e) (w 0x2c4c53a83732272 0x23042858611152e 0x247c1cb90b7117e 0x105c6d583d108b6))))) (q (q (q (q (w 0x59e102877d002e 0x7942af84b70151 0x2b540ad8079001e 0x18844ee87671d22) (w 0x8142308a0b144a 0xc0b28167082e 0xfc02f80f700b6 0xe1778003144e)) (q (w 0x28ac35580d701b5 0x18f400b826306f2 0x3fc102846102ce 0x2bc04b405b882e) (w 0x18f400b805b016e 0xa84231405b9826 0xa02fc8a103a6 0x2bea02dc03f00b6))) (q (q (w 0x3dc44508e1900be 0x25d440183511916 0x11a02fc0170ede 0x2c0a023cd5d00d6) (w 0x3c3c5d28f9b1666 0xc8c7858275085a 0x1df412386ad05fe 0x29d449b89751006)) (q (w 0x1dbc4b48a9712d6 0x17e4024406b802e 0x268c072818f1f92 0x20ec09e892b1ff6) (w 0x25a454b89751006 0x8e44e48a0b13ba 0x25ac53a827f1432 0x24a024c0170ede)))) (q (q (q (w 0x1edc549842d0c0e 0x233a04bca970efa 0x10943f9866b06d6 0x1dbc4ba886910e6) (w 0x5c35580f90202 0x160c5158f0f0126 0x200c3be80970dde 0x28944b48a9712ea)) (q (w 0x29d413f806b1452 0x3e400b876f12d6 0x400c20081c08127 0x28ac149842f05a6) (w 0xd3c2e686ab10b6 0xb5480d815901b2 0x25d44018869002e 0x86c0ad896b14ea))) (q (q (w 0x39418d409788f6 0x2a4c2fc81f102aa 0x197c2c18f9d0dde 0x11ec10d815b099e) (w 0xdac70140a98d8a 0xa54156872100c6 0x1aac08282730c4e 0x1bd469d80a91456)) (q (w 0x3d407c80970126 0x272450c8a290092 0x1ac51289dd1416 0x25d440188690efa) (w 0x8e44b48a971662 0x1dbc4b58a7504fe 0xfc0018a27002e 0x12600b805b0822)))))) (q (q (q (q (q (w 0xd5c5f481db00bd 0x228470c8f71144e 0x1dbc4b48a9712ea 0x11a02fc0170822) (w 0x432c2ea85cf0a52 0x289c023d13b0c16 0x20ec001805f0092 0x2b1c4b48a9712ea)) (q (w 0x16c208876f12e6 0x11a024c017007e 0x25a454b89751076 0x5c3b78973158e) (w 0x16e20b80e8808f 0x200c4b5813d0745 0x4f402d405f92ea 0x200c41d88c71e82))) (q (q (w 0x1dbc4b48a9712ea 0x312031c0170b4e 0x58c3918d711e8e 0x40a412884691e06) (w 0x125c131850b00c6 0x304c20b8bbd155e 0x25d440188c70efa 0x25a454b8a6d14ea)) (q (w 0x169c3b7896b0c7a 0x124001803f002e 0x16ec06a83308127 0x2a5c0638063144e) (w 0x5c2d3876f12d2 0x2e1446d812a80c7 0x35404791170652 0x1df42dd8e450c06)))) (q (q (q (w 0x2a5c536896b14ea 0x1dbc4b98ac712d2 0x18c51380170b4e 0x18c0238a2680c7) (w 0x12404980170b4e 0x1c72001c003007e 0x200c43486fb1b3e 0x29b44b5893712ea)) (q (w 0x1ab4123876f12d2 0xc177403f802e 0x26bc30e4003936e 0x11e061808b0462) (w 0x1260c781530171 0xa8a031c2df0181 0x494576408b86ca 0x4240cb81c0811f))) (q (q (w 0x15c404688248127 0xe5c07d8d98812f 0xd44401800302c2 0x25d445084550b42) (w 0xa054c0170eda 0x289c5158a25012e 0x30616b8002815f 0x31600186c104d9)) (q (w 0x50404081e70221 0xa340f18b4b0296 0x289c5058571077e 0xaac3d040c78006) (w 0x3562b8828d03c6 0x3d433489b918c5 0x1db46cb8b990446 0x1ef420b858113ba))))) (q (q (q (q (w 0xc3b4877d12b2 0x11542498017070e 0x304c0578a270c7e 0xb0451380c71452) (w 0x36cc5a540c7802e 0x35e505800303c6 0x88c4e485af13b9 0x318a06cc003045a)) (q (w 0x16045a2898501ea 0x36cc3eb8a2f12b2 0x115424983870ed2 0x35c06c80271462) (w 0xc5138017018e 0x28ac5138c13015e 0x5842f68558818f 0x38ec4b48f350006))) (q (q (w 0x261400280170b46 0xc0b090a50bda 0x25d440188a10b46 0x1600b80c71c76) (w 0xdba06bc177018d 0xc0b0836d0d9a 0x10c53880fa81b7 0x2ac5bc8461117e)) (q (w 0x83420a8de30572 0x11541a8800302c2 0x5843ed90428087 0x25a453688a10006) (w 0xd441b7836d0036 0x168c3b789751006 0xd24257401b802e 0x6c56d8449080a)))) (q (q (q (w 0x254c30185ed14c2 0x168c3b78969152e 0x2ae00186c1002e 0x1dbc17787bd1431) (w 0x3a600b863d14b2 0x28c422a87c91449 0x29643b785711432 0x9c33f80c70c7a)) (q (w 0x7144e440f7802e 0x28640208de3080a 0x52421385c713ba 0x20342be8acf1ac6) (w 0x32fc013863d04f2 0x24540178b0d14ba 0x133c3078253011a 0x31c07b85710006))) (q (q (w 0xbe17780170cfe 0x1f645ac809b13bd 0x119c2578adb0442 0x2e645d184050892) (w 0xb14161823f04de 0xc36083870692 0x29d44ba88031142 0xbbc00b876f12d6)) (q (w 0x2964001808d0ae2 0xbc33f80c70c7a 0xd428c409b802e 0x15c4267860f122a) (w 0x1b0404d8253011a 0x2c62017c003005e 0x1d943fc876f0f52 0x282c50c83bf051a))))))) (q (q (q (q (q (q (w 0xc046857105de 0x31c31e8a59005e 0x282a01ac0170cfe 0xc01a802f01aa) (w 0xc11580c0806b 0x52438780708137 0xd44238a0a80e3 0x287a017c003005e)) (q (w 0x160178a4d000a 0x244201ac7e3144d 0x142c309860d0356 0x3b1c4c18f2512f6) (w 0x30622a8417002e 0x10943a58843030d 0x6c83584651e1e 0x144ac8f711c22))) (q (q (w 0x5c3dc8e450b46 0xe92002c6030efa 0x6e1df80cf0d76 0x5c01780131461) (w 0x445c0028a0a8027 0x29d45368a97158e 0x25ac4b48973164a 0x168c30180871c76)) (q (w 0x4c3be8799002e 0x2dbc34190c2800b 0x26144468a71152e 0x12e45a28c6301ea) (w 0x1a943538dd71452 0xd444ac80c101b2 0x31c5138a0b1432 0x2343b4877d000a)))) (q (q (q (w 0x1600b80130006 0x2a5c3dd8a67086d 0x21e4b48ed714da 0x5c2d186031c76) (w 0x282c50c903308aa 0xbc0028a2f1456 0x2ac50540058026 0x1401a8013000a)) (q (w 0xb0a002c0051106 0x2ae1d281111f9e 0x31e10b8b7502f1 0x2fb455b8e8d09ed) (w 0x27241068ce1082a 0x30c055828b018e 0x2b1c0a38169011a 0x25cc4ee88c7152e))) (q (q (w 0x38ec1e9897512d2 0x141df85a30c06 0x5c50c80130006 0x36cc5a5817e8157) (w 0x1a9c8058a2901ea 0xe5c22d81f70c2a 0x345c4e489dd082a 0x2ac513808d05f2)) (q (w 0xbc00b8a2b1432 0x4c0018005077e 0x31e0178a2a8157 0x2d6421f801b1391) (w 0x25cc53a8a6d158e 0x1dac224896b12d2 0x168c3018349066e 0x4c00b8003000a))))) (q (q (q (q (w 0x268a00dc0ab018e 0x22e405281f51f3e 0x2724393823320f2 0x11d431c8bb5204a) (w 0x28a403d80cd1696 0x1e84142801b0d4e 0x180c1a4808d0186 0xc00283bf0b46)) (q (w 0x2ac0638013002e 0x289c3f180aa800b 0x28940558883000a 0x28a45518f1c800b) (w 0xafc2f2823f1f4e 0x10140618279003e 0x28bc4e4831f02d6 0x80c020858b025e))) (q (q (w 0x212c06b8d8d0c16 0x2a4046896b126e 0x200c46382df0b0a 0x2ee41378b330b42) (w 0x22846df811b0a3a 0x25a454b845512ea 0x1400180170eda 0x13ec27e8c3a8027)) (q (w 0x27745cf84070e1e 0x18c00189c901b6 0xd44598897104f6 0x231c16f85850152) (w 0x22842d08dbf1006 0x2a5c22a8b3312ea 0x5c002876d12d2 0xbc0098a2f1456)))) (q (q (q (w 0x5c0138a311416 0x5841b38a0a8027 0x4c518801b8006 0x29d44ba88031142) (w 0x5c013876d12d6 0x6a009c3911432 0x29d44ba88031142 0x286400b876d12d6)) (q (w 0x5c0138a310026 0x26bc13c81228027 0x27245148aa30e9a 0x14001808d145e) (w 0x28ac00dc0170d4e 0x7e0178041080a 0x2e7c38789af09f5 0x277451789c91452))) (q (q (w 0x5c00186a7011a 0x142c28043003e 0x4245798b0c8083 0x1c3c85a8c6309f6) (w 0x52410b8b9f011a 0x10452689e513a2 0x1da40018043003e 0x5c0028585005e)) (q (w 0x282c1c880130d4a 0x262406d401f9432 0x9f43418055194a 0x28ac22a8351082e) (w 0x142c28dfd0086 0x10600f8013005e 0x28a40ff80471345 0xc0b0811d1392)))))) (q (q (q (q (q (w 0x2bc3538a27000a 0x10e0028585002e 0xa7c45f868303a1 0x115420b80431c5a) (w 0x10e0028585015e 0x27243878f4b14fd 0xc0028b2313ba 0x17340814047944e)) (q (w 0x11c4ee822314fe 0x2bc0018161144e 0x10402180050b0a 0x2864505801f0026) (w 0x4e00b80271462 0x1b0423381f91745 0x5c3b689751142 0x270200fc003011a))) (q (q (w 0x23423f8adb018a 0x10600280030d82 0x23423f801f13b9 0x4c00280030d82) (w 0x21240d2801a803f 0x2e640fa811b080a 0x3d4589818302fe 0x8fc5d18abb1132)) (q (w 0xd2416182c504de 0x23435283510d82 0x28ac30584670006 0x1f644f4401b805e) (w 0x14046847f0036 0x4c00f80030d82 0x2d6453980408037 0x25ac4b48a75152e)))) (q (q (q (w 0x2efc13785de803f 0x1a941a880030d82 0x277400b801f0eda 0xc360808d08fe) (w 0xbbc009801b000a 0x4e5058013006a 0x8da00dc3bd1391 0x7e3b380710ac2)) (q (w 0x5c017802713ba 0x6c00280130006 0x27343eb89d28037 0x1400989170036) (w 0xe5c00b40358006 0x1047c28a208083 0x4c48b801b006a 0x5a01ac0050006))) (q (q (w 0xd404f8a191302 0x245c0468af503ea 0xd600280030026 0x25d41d488031351) (w 0x10544bd876d0892 0x6c01a8b2313e6 0x5fc0fa80f5122e 0xefc00b808d15ea)) (q (w 0xc009814f0ece 0x20dc4bd401b800a 0x2bd40bf81f501ea 0x4c0a78767077e) (w 0xd600b80050006 0x4c00289170005 0xd9458880348087 0x25d440180130006))))) (q (q (q (q (w 0xd620a80170eda 0x82419f81d71359 0xea4224897b1b96 0x10c04c8415006a) (w 0xcec3b68975118e 0xefc00b80270036 0xc009814f0ece 0x334871401b800a)) (q (w 0x15bc5bb803580de 0x41644d782790696 0x7244e4823b1bc6 0x2bd4021802f002e) (w 0x53c1df808d0ff2 0x1a9400287670006 0xd2023c0130036 0xc3c1a5856f0196))) (q (q (w 0x9e400f8b770476 0x10c00b8027005e 0xefc04687f915ea 0x143b38003029e) (w 0x11c009801b0d4a 0x1954748401f944e 0x5fc2758033001e 0x234546856b15ea)) (q (w 0xc0a786a5077e 0x7c00280130ece 0x5c0138a310036 0xc425483a88037) (w 0x1d9c1a480c3058a 0xefc046817f15ea 0x2340bf8bad029e 0x26c001814f077e)))) (q (q (q (w 0x1600d80050026 0x4e33087530e89 0x27144e381bd13a1 0x43844d1401b800a) (w 0x8a400fca0b1432 0xa740018181005f 0xc600280170ed2 0xd650582b91431)) (q (w 0x228446380310036 0x10e00b876d12ea 0x366419c82170131 0xcec1a8820b000e) (w 0x5840218a4f060a 0x1db44ba88030b0a 0x5fc07a8181004e 0x1400b8769053a))) (q (q (w 0x2ec00f40438006 0xc408c802909c6 0x5c3b4829d02fe 0x15f42678e5b000a) (w 0xc22014c003159e 0x26141bb823f1cce 0xc1419d823515d6 0x5fc07a80430052)) (q (w 0x231c3b4829d0006 0x143b689751006 0xbc5b04029802e 0x5c3b4829d0006) (w 0xbe4ba88c7000a 0x231c01780351391 0xa2419c402f92ea 0xbc182833b0063))))))))) (q (q (q (q (q (q (q (w 0x5340a4800f0022 0x25d400180290286 0xa600b80050eda 0x1db44ba88c7003d) (w 0xa40448017000a 0x2b8c4d6402f8006 0xbc52783050676 0x20c03b800f1cb6)) (q (w 0xc014805d0112 0x9c3b6897510d2 0xa65138017000a 0x268a017c53b0af1) (w 0x1401ac45b1afa 0x1044e4404393ba 0x69c023c9dd0083 0x231c001814f0086))) (q (q (w 0xa400b876d12ea 0x1dc6f3802e8087 0x2bcc00785990b86 0x9c0018109021e) (w 0x1d9c0218047002e 0xbe0148003029e 0x42d46e789b5001d 0x2722021c14f042e)) (q (w 0x1400b89a31bca 0x53c6b7804318e2 0x17943d640438006 0x1d0c3c58a2f086a) (w 0x32ec289805b0e5a 0x2bcc01c807707c6 0x53c084810f16ea 0xc3b380710e1e)))) (q (q (q (w 0x11e00280f51ede 0x27247a9824b1451 0x1db44ba88030006 0x5c0138017000a) (w 0x28bc0168a2880ab 0x200c4e48b591ea6 0x1db44b58a7512ea 0xb60198017000a)) (q (w 0x10c07a804700a9 0x1d9c001802f00e2 0x25d440188c70052 0x5c3b68969152e) (w 0x5c0138260805f 0xb408c40558006 0x15402180f5008e 0xbc72d885d0e7e))) (q (q (w 0x200c46380030052 0x1db44b48a9712ea 0xa65138a19002e 0xb600283211a9d) (w 0x1242014c02905dd 0xeac1d4878f0522 0x248a017c1070f5a 0x10e0028f6f005a)) (q (w 0x36fc171910313b1 0x5c00287690006 0x11c0188304808f 0x524450800f0022) (w 0x334c4ba811b0286 0x1da414e876d02fa 0x8b40d08017000a 0x4a018c0030052))))) (q (q (q (q (w 0x1da400187970496 0x6543eb8005002e 0x3c72d83650afe 0x9c0f28077216a) (w 0x5c116817b215a 0xc43b38003029e 0x159432b40138052 0x18940018b2f1562)) (q (w 0x116c6058e928063 0x1cb474089e91492 0x32ec28983e30bf2 0x36a4596829d1c2e) (w 0x1da403b8dd915e6 0x5341168017000a 0x10c2028003001e 0x200c54b8f6f00b6))) (q (q (w 0x1db44ba8969118e 0xe407a8017000a 0x424087800f0052 0x9c51880030026) (w 0x43c0078da5002e 0xc01480130212 0xbbc4ee80410027 0x6c0548a0a8083)) (q (w 0x16143b4829d1892 0xc01480410026 0x143b689751142 0x2ef4517401b802e) (w 0x1d9c85680310b9a 0x52400989190036 0xc01480410446 0x5c3b6896b14ea)))) (q (q (q (w 0x88c534817a8063 0xc31281491d22 0x216c2a080528087 0x3a4405c819d03e2) (w 0x6ec05885e0808f 0x9402384990ada 0x1d0c0218bad0232 0x1d9c7488c77215a)) (q (w 0x2cbc00980310036 0x189400182230292 0x9c51880290082 0x612009ca19002e) (w 0x4bc33e8785081a 0x119c099838f07ee 0x25d4450896b06a2 0x6e00b80050eda))) (q (q (w 0x28aa012c0770005 0x13a429d85c30ec6 0x1a9401384d10b32 0x53400280170d56) (w 0x85c014c0250006 0x6040bf8bad045a 0xc6001814d004a 0x10627384b91451)) (q (w 0x1ab43528a2b099e 0x4c00280170d56 0x3c72d8a2a8087 0x5c35580030106) (w 0x20c2dc4047800a 0x28ac02185b880a7 0xa7401886ab008e 0x4c00280170ed2)))))) (q (q (q (q (q (w 0x357c2dc40318006 0x1563558a2a8087 0x170a02dc005002e 0x133c47784e90a76) (w 0x9c014804700b6 0x366a014c6a5002e 0x291a012c6a5004a 0x9402180478496)) (q (w 0x5c352802703ca 0xc0a78767000a 0x5c02380028087 0x133c5864047800a) (w 0x1c4012804700a6 0x5c01380430052 0xc0a787670d4a 0x19d2009c0310026))) (q (q (w 0x70c01586d705d6 0x248c212840520e2 0x14549892b03b2 0x2a5c4ba8803002e) (w 0x1f6456f402592d2 0x8ac6e780f5004a 0xe44ba88a10026 0x2a5c08286c515d2)) (q (w 0x143b689691662 0x5342cc85f9004e 0x9600b800309a2 0xa60018bad0959) (w 0x38645758a731ff1 0x2794509858b12c6 0x373c07a82c1004a 0x124c01481a10456)))) (q (q (q (w 0x25d440188a10026 0x1db44b48a971bce 0x1ccc3938427000a 0x14ec31d85c70b86) (w 0x9c03b86c509d2 0x13440a68599002e 0x2a9c4f040258006 0x5c19f8a41141e)) (q (w 0x22840128029800a 0x9600b876d12ea 0x245425e871309c5 0x16646f380770012) (w 0x9c00184d1029a 0x3aca012c025002e 0x1db44ba88a1196e 0xae5058017000a))) (q (q (w 0x9dc1208f771731 0xac19c8305000e 0x21a42c2800302c2 0x143b689751006) (w 0x1744404007802e 0x424214817b05b2 0x42d433e800f1732 0x168408d812f0456)) (q (w 0x119c70c8a8713a2 0x182c2c58a730036 0x1c4f28a4f1426 0x4c2498029004a) (w 0x25d440188a10006 0x9c3b68969152e 0x12f2003c017000a 0x379c2a187570b06))))) (q (q (q (q (w 0x240a687770b86 0x242004c4cf0ec6 0x9bc4f1869f048e 0x46c5488c1d08ce) (w 0x139c2e184b10972 0x228400286b9045e 0x1d8c4b5893712ea 0x14c72d800f099e)) (q (w 0xc00b80270012 0x1c50580170eda 0x1f8c00b80271462 0x2d644e440078026) (w 0x25ac53a8a2f144e 0xc009804f0fb2 0x1e00b876d000e 0x28c200dc7e30025))) (q (q (w 0x6c00b8027000e 0x5c0028055000f 0x3c02980408037 0x6c72d84cf0012) (w 0x1ab43528003004e 0x1f8c00b8005000e 0x333452440078026 0x2cc44ba8005149a)) (q (w 0x664007401b92d2 0x18ac80e8ad503da 0x1c427d87270e66 0x3acc12586c50892) (w 0x9c0028a4d0036 0x4c1108149002e 0x228400180070e1e 0x1f64009401b92ea)))) (q (q (q (w 0x25d46668a28804b 0x5c3b689691662 0x129c23f4029800a 0xbb40cc84dd03da) (w 0x407456a8599001e 0x13ec39387330c56 0x1412586c500e2 0x8840a48017004e)) (q (w 0xc003870f0026 0x147498a288057 0xc61a889751006 0x12ac179851b03b9) (w 0x137c37785610e2e 0x18ac39b8a9309f6 0x12407988b70bf2 0x3c2bf818f032a))) (q (q (w 0x1af4015870f216a 0x8840bd8dcf1ade 0xc00381490026 0xe401489d08073) (w 0x6c5ac803101ea 0x2a5c4b58a75004a 0xac00b876d12d2 0x333451f401b9416)) (q (w 0xac00d8a0f1482 0x1db44b48b3112ea 0x9c5188017000a 0x3d4018401b802e) (w 0x1acc009822102f6 0x396c0a48a69161a 0x1c3b18071099e 0x1db400d8a0b0006))))))) (q (q (q (q (q (q (w 0x6e00987e3002e 0x5c002802b148d 0x1c45348b0c804b 0x943b18e5b099e) (w 0x9600180070d4a 0x6c1dd8b5f00a1 0x524110870f004a 0x1e0098003000e)) (q (w 0x192457580e719cd 0x180c8358e110a1e 0xc0b0853d0b46 0x2a5c536880310d2) (w 0x38641a8801712d2 0x4e4ba88a1000a 0x3d1c0228b0f01d9 0x1c8c1aa8a8f173a))) (q (q (w 0x3b1c88b844f1e06 0x1df419b86030cd6 0xc0b083d30b76 0x25d44018017000a) (w 0x2a5c536896b14ea 0x105c4b98ac712d2 0x584178892a8037 0x3d1489640258006)) (q (w 0x38c1c585fb169a 0x38445f48a43179e 0x2d6419b8603004a 0x25ac53a88691c32) (w 0x14444b48a9714da 0xd4429e85a31006 0x143b689751142 0x1c5124025802e)))) (q (q (q (w 0x3742978b9c8053 0x115483587bb14ce 0x4c30182df037a 0x231c5188e190052) (w 0x29b44ba88031142 0x143b68969152e 0x29645138a0b004e 0x28c2009c017000e)) (q (w 0x289c0098029004a 0x4e00b8a0b004e 0x30460940258c7e 0x9c5188a0b0052) (w 0x5c009863d004a 0x15140db85568027 0x405427d8fb108e2 0x2241478435201e))) (q (q (w 0x5c01380070dd2 0x85c0a386e10e9a 0x3ec460b40258006 0x224147901505a6) (w 0xae0018147000e 0x2e141b486890145 0x162c2e48bed15da 0x25d440188690402)) (q (w 0x2a5c72285bb14da 0x2b1c301911712d2 0x1db44b58a7512e6 0xa42d1877d000a) (w 0x6b41c44031802e 0x176c02f81a92092 0x231c8578983092e 0x1db44b48a9712ea))))) (q (q (q (q (w 0xe62118017000a 0x130c3438cfb0271 0x17ec3c18e4d0df2 0x1fd44ae85751d0a) (w 0x2fb423483c70592 0x944d182151c3e 0x25ac00983871392 0x2a5c5368975118e)) (q (w 0x1db44b98ac712d2 0x29641e989dd0c06 0x9c5188a27000a 0x28bc003800302c2) (w 0x3852012c0170052 0xb48248bed0856 0x25d44638415041a 0x5a452c8973158e))) (q (q (w 0x2a5c0038a270c06 0x28c4002876d12d2 0xb600b8029004e 0x12cc2374025804a) (w 0x19c030828311a6 0x2ecc70f84691d1a 0x268c19582151102 0xe1c20284130056)) (q (w 0x25d443488c70026 0x180c0b48973158e 0x85c3b68969152e 0xf4c4ee802d1392) (w 0x9c5188a2714b2 0x1c00282470006 0x2e52015c0170052 0xac480871d09fe)))) (q (q (q (w 0x25d4401886912d6 0x25cc563896914da 0x180c52c80050eda 0x9c5188007144e) (w 0x945148029002e 0x6a012c63f145e 0xe1c0038a2714b2 0x9c518876d0026)) (q (w 0x6e01280170052 0x36dc80c804b1515 0x173455786d70ad6 0x29d420b877d0f4e) (w 0x2d9c4ee822312d6 0x2a5c0138a31004a 0xa4002876d12d2 0x6c00b89c90006))) (q (q (w 0x28c401286630072 0x202a00dc017004e 0x19b47858873003a 0x200c12383231202) (w 0x25d44638497126e 0x1e9c2858969152e 0x28c43be8aaf082e 0x1db44b58a75004e)) (q (w 0x760128017000a 0x6e00e801b1451 0x1b4c38b401d910a 0x28c41a6856f095e) (w 0x6c50c83bb004e 0x740018013002e 0x63c0a2800e804b 0x328c42b80f51d92)))))) (q (q (q (q (q (w 0xc44ee803d028e 0x1bbc11580251346 0xcdc72289c90892 0x1b1451385bb16b2) (w 0x25d440183870fc6 0x25a454b896b14ea 0xeec0138a310eda 0xc009801b1432)) (q (w 0x9600b8029003a 0x101411580bf1345 0xfc4e484490062 0x28a45ac833700d6) (w 0x1f8c0128a2714b2 0x1db44b58a75070e 0xa40138a31000a 0x1c00d8a190776))) (q (q (w 0x740018013002e 0x6e7c18e7a8027 0x4c407382d50851 0x115441684b904d2) (w 0x399c708906b1586 0x180c3e4853d15a6 0x29b454b8e190052 0x25d44b488a11006)) (q (w 0x1a9431e8a590ede 0x1400986ab1456 0x5c0038a2f0582 0x28bc505903306a2) (w 0x1402a8012803b 0x15840254025802e 0x64c015c4fb0dc6 0x27744e485cd0382)))) (q (q (q (w 0x148c07a84051d86 0x37452181310712 0x38448358ac3222e 0x180c72280e915b6) (w 0x25647b88e1916b2 0x1a940018a0b0efa 0x228400986ab0d5a 0x25ac53a89751006)) (q (w 0x2b1c4b48a9714da 0x18f452c876f12e6 0x940038017000a 0x9c518801d0052) (w 0x2b246094025802e 0x945138a0b1462 0x1400986ab003a 0x1ab45148017004e))) (q (q (w 0x7600b80050026 0xd943c685bf0f59 0x9a432384fb05d2 0x2b4c7338d430972) (w 0xbdc3a686ad1546 0x197c7ce8765145e 0x143558a2b003a 0x9600986a5002e)) (q (w 0x105c55781691e05 0x72c4ee81eb1432 0x1c8c2ba8b8517da 0x1a6425f8e4d169a) (w 0x272453091170dde 0x16ec722865f0eca 0x28ac3be8b590c06 0x1aac35280031462))))) (q (q (q (q (w 0x200c012801d0026 0x29b44b58a7512ea 0x25cc5638969152e 0x1431e8a590ede) (w 0xa40038017004e 0x3d2c6f8802a800f 0x2d2c3b28d4316ea 0x197c7ce8db3001e)) (q (w 0x1c5138a2b003a 0x1400b86ab0006 0x1482015c0130d4a 0x29d413487a705d6) (w 0x230437184b51602 0x268c006894b09f6 0x1d946a1856b0efa 0x3e746d9800f1696))) (q (q (w 0x1a943558a2b0cbe 0x272415b89dd0446 0x105c0138a310056 0x4c00e87e31432) (w 0x5c0148025000a 0xb60018007144e 0x1fec377898d1949 0x11241ca85cd0d36)) (q (w 0x13ec30f88bd1d52 0x3e4c6b789af01ea 0x2774111802d0112 0x3c01589c9056e) (w 0xa46d98d431696 0x197c3b284171f3a 0x28c451587e31432 0xc0128007144e)))) (q (q (w 0x1400986ab0d4a 0x28a400e8017004e 0x5c00280130d5a 0x162fc86708007) (w 0x1e169800306bd 0x11f422a85b70685 0x4e10985a9025a 0x101436b8a570ce9)) (w 0x23440568ee6802f 0x231c22a82131c96 0x2a5c4b58a7512ea 0x763be876f12d2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,53),(2,7647000773181431812099627150663721),(3,74357940935341591244423340),(4,76775312950215531042119815),(5,4686036011200463429657),(6,68010157747890537482051728),(9,38387859321727310981685273),(11,604184865318240760900585234484),(12,125072408731856120678455367244188248254542733808217243545684197381),(13,6789090951233976631312),(14,2576175541247168596955362910076953),(15,96721149938628943986565161),(16,13208337187768711176199),(17,100609676443681),(19,2089081),(23,23204159871774093241579207084272596192336356229255),(26,11806564795343805161503),(27,12953264180),(43,7707625171273383358596464526196785),(44,574473698805677192465142054952),(54,13909408034862643290141),(56,1108003719524638873),(58,84121834545192),(60,9799016488),(62,106115153993780),(64,84121834528808),(66,9195003944),(67,7646782888480077183231688337506359),(69,9076653868810755104915),(70,10268778536),(71,267919560965795464688416826085444884200232069248679968),(73,66499000599473590805667987),(74,84628054247701536751951879),(75,1040455223410368552),(78,626467786025530756278613475487),(83,4021840617514677665836),(90,68009715129624356646543510),(91,4563856635375000694346259433226265),(94,136905708437688),(97,1908776),(100,990912328974688415),(104,38387896201692564689485856),(110,4095636594410358423596),(111,9076766458802043297844),(112,940942028867070225683328049229),(114,869282149794201745),(117,127008962437172),(118,1837537373954220110),(119,105563586273341),(120,1044961022799355956),(126,2576106208142118839890548996939801),(131,1139540462862303411),(133,84122639949876),(134,86321663205428),(136,8560118003803140194344),(137,4095636594410358448172),(138,86321663090740),(143,7932924208294994952351),(146,59490093066337893443410860501914738720),(147,1013396238089224232),(155,4686035998006323896349),(159,64682217385380667170676761),(174,968374534258720808),(175,1112490274037334068),(180,1720444882952659003),(197,74355727132373220223869078),(200,1040432129505288244),(214,11806488233050628382752),(215,628928551690120832570972708888),(216,1819489987478298665),(217,115460717812402799763963969),(220,62870636581021727692275848),(231,314474553374898510371400196113),(234,16711360566),(244,106389936675052402558640157),(247,73751264200036359472685117),(249,9187325323304106098740),(268,8301863592267556634664),(275,3568425521621356151583980035587671713535827997),(281,134155788370125),(289,13909308957866978517030),(297,1040457422433624104),(299,95118829191208),(300,9113547359708362563741),(302,90718635196456),(303,125905154768936),(306,125905692565556),(307,125905155432500),(309,1026915284114505769),(316,118211392774184),(320,274853519207667371243443904518),(321,30829748465705265861550086),(322,100617059360808),(323,96218475716648),(325,100616522227752),(326,127005875298344),(331,819750800901324841),(332,1035923583015108649),(338,136904567087144),(347,38388006850631809420746781),(349,38388006954214600984723504),(350,8560118009300832780328),(352,1032313),(353,8560118009300832550952),(354,8560118009300698333224),(355,58033125377500208186187801),(356,7139715218935050282450572527534108),(365,16710549528),(366,70126220951342271513641092),(370,12819341489),(371,828750302635139124),(378,1022576859644963047723443101718),(381,37783396371375503777800224),(382,123151275712537),(384,136901613223976),(385,314469716896838773715000213548),(395,8486502191232848289833),(396,4686036011203349413976),(403,9002857885867223064628),(404,980563968215816864764659351628),(407,4686036011203483729982),(409,11879702568),(414,1040432680737505320),(416,1787959290313760772),(418,4259959620610037559593086472453869518639783961),(419,38387859380282902230523945),(420,12953460776),(421,11879456808),(429,16442687540),(430,12282388532),(432,9002839860471919697972),(440,36573843362444225194131463),(445,846777896022474804),(446,9002857885867223318580),(447,9002857885867223187508),(448,9002839868169239298100),(449,9002857882567748780084),(450,828757449729155124),(461,83571004678233),(464,8449622213886458642565),(466,855785096552431766),(473,101717106917416),(474,101717107744820),(475,136901614297140),(482,106115287646248),(485,101715093651496),(489,4686017983609358000159),(495,9150449853405433364521),(498,8449410521610939695156),(500,7748194933777994114737284432904236),(509,105015240130715),(510,4095636603756207259692),(520,123153423212569),(524,314473343821889584590173216793),(530,314474553005990655443782287404),(536,103916399468596),(537,139100906020916),(540,106115556941876),(541,12281905176),(542,16712015912),(544,139100905906228),(545,139100905775156),(566,26598766387497142648471569),(568,76473561164703735578198173),(569,314465182133594509408584589334),(571,58337607600936672474431647),(592,314474552378630200908149293088),(605,8560320694376492990597),(608,124826276911211768690958415),(618,9076766462650870865972),(631,85770296369245),(636,123160135065756),(646,846835615479039308255109308441),(655,126035202730826948493983789),(661,122060220588167),(667,16711606296),(668,1044960471768170628),(676,8781663611061588770958),(681,1044958823038181559),(685,15638241320),(696,15638257704),(701,1751949738842415122),(705,130857387729111),(710,933445176853336177676560818217),(713,12617969311018801291286),(716,122060220711062),(719,114852565098913880152408109),(728,1860040528415645746),(729,38388006850631809420754975),(730,1801492083522560018),(732,1040449721691324548),(733,14093884498192760496175),(734,1031424930250530868),(736,6490670681256807985194485699256342),(737,628947897159989211547749826710),(744,1031410636598706216),(754,139103053660317),(761,138553499295900),(763,1044962121572622481),(799,1843324),(821,4686036011202275639356),(823,73752924452052735045443636),(834,963840147366273049),(842,19647332212727234408218646),(843,81922609283100),(849,1121522215726293044),(856,63473212966837597392507728418763554860),(863,933445177628094932869316010006),(874,9335151509363249340604),(886,574460400068223070638363279400),(904,604184865318429923083742674984),(911,68627358568342417009362104317175578664),(931,4259921471595435760966903779473255261106700320),(935,1139548706783264820),(936,16443547700),(973,36573843362444225194147860),(974,1031427681042202664),(980,113945944516662409074057247),(981,127008962699471),(995,1843320),(996,7647042894575060158912772199399479),(1001,11806208974137992618001),(1012,38388006895662306659917849),(1013,70126220901775185808523398),(1015,828759099600740392),(1016,213858904293420),(1017,222652312633348),(1019,224851335888900),(1027,8560118008750942519336),(1031,89464348029139843910148101),(1032,8560113500203512963112),(1036,3350799),(1037,3547409),(1044,1121500773102043188),(1045,37783433354935644885319712),(1047,16980549684),(1048,3350807),(1050,1121499673590276148),(1053,3547417),(1054,6936804524215174070300),(1064,3252517),(1068,3252519),(1076,3547433),(1077,14646976032994075500562),(1081,222105241501740),(1082,224854020571180),(1084,213861052039244),(1087,36573843362444225194131464),(1089,1581180),(1091,216060075294796),(1092,220458121805900),(1097,945857525197613888833510654014),(1104,3547447),(1107,1837518131762454546),(1114,8412152194057900466201),(1121,37782510954694210417598493),(1122,1139511322648936488),(1123,3547457),(1127,89464348038143194538647559),(1137,1878068121400131634),(1138,217709342736460),(1139,172884214037699963453313920239611280605213),(1141,1139538264443338916),(1142,37783433323410446352719904),(1144,2039932),(1145,1108003719927685279),(1146,3318097),(1151,4464580475937112850464),(1153,12483698728),(1155,9002857885867558862900),(1159,38387859353240412604334111),(1161,127008693756039),(1162,1044960471164190852),(1172,1040449725516931204),(1174,114362498097192),(1176,125909181988997),(1179,3416421),(1180,3691784822940294361216161908531254),(1181,1071986469256954001),(1185,3449191),(1193,572005537026596895),(1197,8377207150223629513389973537742888),(1200,1860053722890649650),(1211,4464508418343209238560),(1213,4464580475937247166496),(1217,4686036011203080978492),(1229,609140250592629652908191940660),(1232,886461786031288140784654999584),(1235,9334881264244320411700),(1241,103915527053364),(1245,8560117987302747471911),(1246,6936804518167793008680),(1247,4706090994733196705770627907698743),(1270,84628054391816724827807751),(1271,574473698252265853157117050920),(1272,139100905914420),(1276,9076626847213594787892),(1277,8449437548705657290792),(1278,314474553374930043264500727863),(1293,8523224525002375233576),(1323,1022420481855488052),(1324,123159664599129),(1327,1022418281489924148),(1328,1720444885033271358),(1329,26587663495794422669171317464946253862),(1333,968361341596360756),(1334,3383639),(1335,4021840619162602684460),(1338,3416445),(1339,309521885637935054162676383776),(1341,309521885785522518650746675232),(1346,968380035038961716),(1349,1013432525530955935),(1350,74357498024312842293927976),(1355,3383679),(1356,314474552489432276284576596023),(1357,1139542110049198132),(1358,87421443301508),(1360,4990047223805073543605530114949160),(1361,15905816676),(1362,14093884498193162969135),(1364,38388007003771790749605943),(1365,93696437038112420380680239),(1366,38388006873149807222194205),(1369,240188780772721991280060792854),(1371,106389936675054051826204704),(1376,520010942184180883266804128604303265316908),(1378,115758484614792717451845673),(1379,3514721),(1382,1121500773101920308),(1386,122060220391559),(1387,14093884498192558989367),(1394,1062975419294580776),(1395,212942311368808125136680042500),(1396,127556637565063),(1398,3320765255823988736044),(1400,9002857885865813893172),(1407,3449175),(1408,15369609380),(1412,86321931657268),(1413,84122639171612),(1414,127557107761288),(1418,1108003719927292039),(1419,8449437548707335872564),(1423,8560118002702890442792),(1424,609140250887782074881512988724),(1428,7047201228890927759392),(1429,59152755433121046056936124568792580132),(1432,3383655),(1433,1720444883154198590),(1436,8449437545957482864692),(1438,84122639843380),(1440,604183654732187151995224883252),(1442,84122774044702),(1445,100615582834820),(1453,11806479192864883712025),(1457,4686036004055584063548),(1459,14093884498192089227295),(1460,136901614051380),(1461,136901613223960),(1463,11437553318590417354790),(1464,2039872),(1470,2039934),(1471,314474553374930043264500744252),(1477,3137847),(1491,314473645795076575262272897056),(1511,218254266122244),(1514,84628386437713650757320721),(1517,1071984268623085677),(1518,1144019871287582878),(1522,1139511321576022068),(1524,217707194990636),(1526,1022644862607760086704482541600),(1528,4464548966684787671072),(1530,75566055071195379098968221),(1540,7221260807318735326679160785797124),(1541,1720444882952634419),(1545,1843264),(1553,38388006873149807557795872),(1555,37783433305411993647718429),(1557,16712114228),(1561,118210789040275),(1564,74356280539203979342659716),(1570,828754151395762311),(1571,1139511871331786804),(1576,1044961022799028276),(1579,38388007003775639376035900),(1580,4686017978110256078873),(1581,38388007003778938716274776),(1584,38388007003775639510253630),(1593,127008962699430),(1596,67102135271649454511538321),(1599,127008962355252),(1600,9076874545743393079471),(1603,983142),(1611,8781650092015765151889),(1612,4464508418343074922528),(1614,85772108734599),(1619,4464508418343209140256),(1620,11437373174605322436639),(1621,14093884498192089202719),(1630,84628054184646193965113349),(1631,1044960471164297352),(1634,136905708314808),(1639,25993897505195122300600324),(1640,828750303037956231),(1643,1396149973036507155),(1648,106390158035981287140098077),(1649,139103590695076),(1652,37478951172067865758367772),(1662,108202698242201285109932073),(1663,1004420928229703839),(1664,4686036011203483598910),(1665,11806353092076256960529),(1666,14094708658021262041135),(1667,1108007568553951255),(1676,945892580172179104599290535968),(1682,4686017983607143129113),(1685,106390084249003342497554457),(1693,1720444884831576111),(1695,27649843288),(1701,1071984270166999255),(1710,405368501919383568),(1711,1044962122244219013),(1712,38387896201692564555038751),(1717,38388006895679900658098201),(1719,716156463458975889),(1723,19042574141505591390339090),(1730,4464508400198784040980),(1736,115457101809195093984813111),(1738,13134568226422474448964),(1742,118211392823431),(1750,6003850749926614263741969265213446),(1751,1693478812337889368),(1752,1693419987123503145),(1753,125909182128261),(1755,1013430876330262687),(1757,11806488200064943972400),(1795,38386715538020300621275180),(1802,106389936675054052161806368),(1807,11806488200064071442464),(1809,12618469214426132832278),(1811,37783396443433098956496925),(1815,11806208965890850103313),(1821,206716306989143),(1823,134155922612429),(1832,106115557081140),(1835,871548175516229443590220685337),(1837,127008022667411),(1838,1013406683718885509),(1840,7564052382712339865754),(1841,12617969311017995542547),(1842,1396149423549374502),(1843,139103724937380),(1846,12617996333166656430099),(1857,11437553330685045162015),(1858,1720444884026613847),(1861,38386900045993434027507756),(1862,12986944728738331992096),(1864,122060220588179),(1872,12483698833),(1874,15503843494),(1883,136904567349432),(1891,4686036011203349512252),(1905,933445176853336168330711982121),(1910,314473343821916608937387810857),(1912,38387859353256356462649382),(1913,314473343821916618283236646953),(1916,1121530463204860088),(1927,14093884496543895789647),(1929,732891939054790164705695703045),(1930,1720444884026400827),(1938,4686036011203080994878),(1941,1819524072808636460),(1942,4462635249165255850931743397904516),(1944,13208422760010325221414),(1951,1720444885033271343),(1956,14020088513049668362285),(1959,7748506940007999354957400151801950),(1969,15237452002731642806327),(1983,139103590449316),(1991,7010591510957521100935),(2003,13134550211474074664996),(2008,105015642783903),(2016,824246153117843588),(2017,100615985488004),(2037,479173402654916073845718250449358614528065),(2045,84628386437713650757304337),(2055,9335151509363181977757),(2056,7748194942240954539450896461865004),(2070,2072696),(2072,4464508400198784040968),(2073,2072672),(2078,314474552489409746191140593681),(2084,11806208965891655467037),(2093,172883549078859006285839713605570126725124),(2095,19647295278696244109811718),(2101,1720444882952609847),(2104,4686036011203349512284),(2106,136345952133145),(2114,2454389459136098560951034633723926),(2115,4464548950739855474713),(2117,1720444884026351671),(2127,138548934877277),(2133,127008962781399),(2142,79167588868105),(2145,14093884496544365289527),(2162,11806488200064608370720),(2168,9224385467181551575197),(2176,36573843258874079222161425),(2182,14130777953351474946080),(2187,940940819941250607205258559565),(2192,1824005133320118278),(2199,117655865073689),(2200,855785096552194183),(2203,8560302678328582004868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25ac53a82f50689 0x2b1c4b48a9714da 0x96096876f12e6 0x387c0d686b115ad) (w 0x140c05340298efa 0xb62d380248057 0x2862018c0031b59 0xf60018039806e)) (q (w 0xaf408882e52261 0xfe001828b0766 0x10662b8a6f1d8d 0x26da021c60b1ac1) (w 0x26da022c0030796 0xccc376800f0216 0x297c4f884330066 0x1b844758ae514ae))) (q (q (w 0x11e001855b04be 0x240c62280c90475 0x4444f784fb15d2 0x2345808059058a) (w 0x156c12f827904a6 0x27ba024c0030ba2 0x122025c00f0102 0x18f424985d10be6)) (q (w 0x11402389b70006 0x9c5164047944a 0x1db40028f248093 0x3a002c4550d56) (w 0x396c62880710012 0x1d4432f87631c7e 0x2772027c0030d8a 0x17e430585990292)))) (q (q (q (w 0x9dc77684bf1de2 0x28c451584550d56 0x282c31e804f00a3 0x4ec41888de809f) (w 0x1a1c1ac8021098a 0x3b8c5b783930de2 0x25d44508277068e 0x864b484551662)) (q (w 0x124023804f1459 0x26da023c9b7144a 0x11c01c4049807a 0x27c201cc9b70006) (w 0x12c52b8075100e 0xd842ad8e6711d6 0x11e001825f0ea2 0x180c554877d1271))) (q (q (w 0x11c5178a310b46 0xe401380450ba2 0x1f24515404f8006 0x11542d187730b1a) (w 0x1aac4df8a2a80a7 0x11542d186c500a6 0x9c0278a311416 0xe401381af0072)) (q (w 0x3c43a083e48073 0xe4516404f8006 0x10144bb40398092 0x9c51884550426) (w 0x17e46838d8480ab 0x1eb407a85cd17e2 0x1d0439f80550706 0x2a8c47587330e72))))) (q (q (q (q (w 0x2894518800b145e 0x84c01387510cc6 0x41d4001855b04be 0x28c202ac0391416) (w 0x16e50580270026 0x15bc75080730371 0x11b423889a30166 0xdf407a869704ca)) (q (w 0x1eb4083878f0e9e 0xc3a881a10886 0x2a6c36a84fa80bf 0x1eac63985831c7e) (w 0x272420c86ab1456 0x28bc22a875100be 0x2774331800b1546 0xc0138a311a4a))) (q (q (w 0x231c64b801e80bf 0x3bb43778975097e 0x28ac35583470ee6 0x17e469289dd0f56) (w 0x289402f85cd17e2 0x16c02a849307be 0x9c51890750426 0x13ea030c03902c2)) (q (w 0x160c71f8701000e 0x28ac32f876318fe 0x17944e484190d56 0x2c517805f00c2) (w 0x41d43a88a251462 0x16c02a83df004e 0xc01c81610926 0x10e441e40079416)))) (q (q (q (w 0x15600184ef0bb2 0x15433580170631 0xaf41628a2f009a 0x156c1e283490fb2) (w 0x9c518875104be 0x13c79640178006 0x3fec1a080f50022 0x2c0407289a317aa)) (q (w 0xc10d84390d8a 0x19643558cfc8023 0x28471f82331456 0x99c7fd80f5038e) (w 0x39400889a304ca 0x221c47288d9098a 0x5c3a88d19012a 0x29ac10d84390efa))) (q (q (w 0x28c469289dd144a 0x2cc44ba883b004e 0x25cc5638969152e 0x268a008c0030ede) (w 0x29ac008821101ca 0x28bc84f85d50b9e 0x9c5188d2513ba 0xc2e68a251432)) (q (w 0xaa008ca190fb2 0x346432586510bfa 0x272453580e4802f 0x5c10882071346) (w 0x25cc1708a97158e 0x1df4335831912d2 0x34944ee86630ede 0x4400180271462)))))) (q (q (q (q (q (w 0x1f645178685004a 0x41d40138a311432 0x1e50580070072 0x28b2008c66f001d) (w 0x964788007800e 0x1d4412f808d0e21 0x2c2c00d40278006 0x9dc81e81371d06)) (q (w 0x36444c988a1004e 0x33145128a310e66 0x26dc5b586a30f96 0x1da46438b7105b6) (w 0x33fa013c0030d92 0x31440078ad51b3a 0xae00187510466 0x9e0128027000d))) (q (q (w 0x99c25d862b17e9 0x1cfc58a88f3001e 0x427c535802b0e72 0x28c201cc0030b9a) (w 0xc043e58eb7027e 0x1a5c008404d8006 0x10143a0873f162a 0xe45358c230056)) (q (w 0x28944e489dd0eb2 0x1d446b581370fd2 0x9dc10987990d86 0xc3b48c87009a) (w 0x282c3ef8a1916fa 0x1e0128007004e 0x1db42c680051449 0x1f5c2e88a2f0d56)))) (q (q (q (w 0x26dc01b8a190582 0x161c2d540118006 0x1a540688c99121a 0x174c2ed8209110e) (w 0xaec55689a30de2 0x44418f834b04de 0x1d43be80ef058a 0x11c1b0804b145e)) (q (w 0x1d4412f855b0796 0x286416084550cfe 0x444e489b7006e 0x960018007144e) (w 0x11547138ef311cd 0x2724012863f0d56 0x1c51382c10022 0xc4db80371432))) (q (q (w 0x82458f89a28023 0x3bc36b877d1056 0x174433a8a2f1392 0x1d4412f83cb008e) (w 0xb044db80371432 0x1c51387dd145a 0x101404940258006 0xa9c7528dbb09f6)) (q (w 0x2a2a013c22d04de 0x9c65489dd1b6e 0x3c944c988c71142 0x195c00785f90f72) (w 0x15ac4898e3f144a 0x11543a890ab1b66 0xb043be80371432 0x28ac0018a27045a))))) (q (q (q (q (w 0x194c2a44027800e 0x133475282970626 0x178c27d86ff1226 0x1c51380270bd2) (w 0x17d46db40279456 0x88c6b7800d09f6 0x3c15b89dd168a 0x244c71f8a25167a)) (q (w 0x272407790ab1b66 0x9431f8799004e 0x1154515865f0d5e 0x1f7451682c10022) (w 0x26dc51380371432 0x3600180070ea2 0xe12008c0030701 0xc1bf40258006))) (q (q (w 0xae0018382804f 0x42a01cc00306f5 0xc61540478006 0x136001882e8097) (w 0xd72027c0030ea1 0xc21840558006 0x17e001825480b7 0x99a030c00304c9)) (q (w 0xc22140638006 0x1ae001844080cf 0x241a037c0031615 0xc5b540738006) (w 0x1de001882880eb 0x269a03dc0031335 0xc4d940818006 0x24600188348107)))) (q (q (q (w 0x27c2049c0031ca1 0xc4fc40958006 0x26e0018a6a8133 0xd6a04fc00310d5) (w 0xc6bb40a18006 0x2960018ce88147 0x2b32053c0031169 0xc17340a98006)) (q (w 0x2b600183268157 0x7ca057c003162d 0xc59c40b18006 0x2e60018b408167) (w 0x2f9205dc0030b79 0xc57840bf8006 0x3160018c468183 0x3022063c00318a1))) (q (q (w 0xc07840c98006 0x33600180ea8197 0x1a5a03ec00300f9 0xc08640cf8006) (w 0x3560018b3c81a3 0xed206bc0031509 0xc1db40d98006 0x38e0018b6881b7)) (q (w 0x10e2072c0031611 0xc08a40e78006 0x3ae001815e81d3 0x97a078c0030601) (w 0xc01b40f38006 0x3de00183ca806f 0x64207cc0030789 0xc12e40fb8006))))))) (q (q (q (q (q (q (w 0x8e001802281ff 0x95a080c0030765 0xc06f41038006 0x416001879c81bf) (w 0x26f2083c00313f5 0xc09341098006 0x4360018b208217 0x1bb2087c0031189)) (q (w 0xc0ae41118006 0xe00184d4822b 0x2a74007804702f9 0xff2023ccd10156) (w 0x3c94197840b0836 0x1c51340ab96fe 0x28b208cc63f000f 0x1c3ee800d0016))) (q (q (w 0xb04516400d8232 0x1c3ee800d0233 0x3a6074800e801b 0x282c003800d1825) (w 0xac031800e800f 0x18e1118046801b 0x26dc06a855b007d 0x404083810501e6)) (q (w 0xa14550411d800e 0x156c47580950e66 0x4040798055145e 0x19aa091c007020a) (w 0xb04513841109de 0x44dc0428930824f 0x156c07980071602 0x33c0d08405024e)))) (q (q (q (w 0x3cc082855b007e 0x2160038101020e 0x214093c2a51459 0x130402b4085800e) (w 0x174c4b5896914ea 0x19ac3b78c990bb6 0x198c160912f0efa 0x3345158a250046)) (q (w 0x33c0428127000e 0x41c079855b007e 0x1c08284050202 0xaf201fc11d0246) (w 0x156c1a48093050a 0x41408080f31432 0x170a01fc03f000e 0x1840c5802f09f2))) (q (q (w 0x3c61c809500e6 0x2fc5a5810d01be 0x15402780bb01b2 0xbe00387670926) (w 0xcc80780d3022d 0x1b147bf809d199e 0x21fc3cd837100d2 0xe1c027802b01ea)) (q (w 0xfc355858500aa 0x26dc00380cd1456 0x44840d8402b93ba 0x3cc478a86911e1e) (w 0x15bc36287170dde 0xab418f832b1346 0x184467811f04de 0x1aac2c28055047e))))) (q (q (q (q (w 0x1c0668a2b007e 0x268c362893a8067 0x1f4c08f830b062a 0xac202806b012a) (w 0x2cc454b89dd0066 0x25a43d488c710d2 0x26dc1cd877312ea 0x8c02a8a27005e)) (q (w 0xfc35587c51462 0x1f5c00380cd1456 0x40b451786631546 0x7bc594402b945e) (w 0x15402780d90006 0x1aac01587670046 0x1c0668a2b007e 0x3b400b9070805f))) (q (q (w 0x104478782fb10ea 0x2a5c3be8663144e 0x387c4b98ac712d2 0x1db44ba88c7035a) (w 0x8c0668a2b0d56 0x277200bc03f000e 0x24c40ad807f006a 0x14ac748800f0742)) (q (w 0x25d446386c50aa6 0xbc4db80170366 0x1aac3b68969152e 0x1c066803f1456) (w 0x16140158119145a 0xac06d8eb68057 0x2bc64e402b800e 0xbe04c8fb10532)))) (q (q (q (w 0x1aac52c87a90ee5 0x3345158a2d0232 0xac5138007007e 0xce31f80070a6e) (w 0x46406c81ef0b65 0x8c02a804f136e 0xcc003802b144a 0xcc29b80068067)) (q (w 0x5e00b8a2c8067 0xd65128c591459 0x15e08c80330056 0x175441d8aff0a19) (w 0xbf45d38993131e 0x1f743be8cab144e 0x28ac512861511e2 0xcc0158023019a))) (q (q (w 0x2df422d800700ae 0xbc03d403380ae 0x15402780770756 0x36c3ad803f019a) (w 0xac512402f800e 0x1863eb8a5880af 0x180c5f681e90e8d 0x4124819806b952e)) (q (w 0x25cc4638ac71c3e 0x1843b9897512d2 0xac01180bf1392 0x28ac01f86ab00ae) (w 0xc0a030c007019a 0x25ec4c18321064a 0x28bc0f788ff1d8e 0x46435580d900c2)))))) (q (q (q (q (q (w 0x198c515843b136e 0x8c01f8055009e 0xaca030c007019a 0x8fc18f8ea1217a) (w 0x1e3c3778ce30e2e 0x13c3d68f4f0e72 0x272203bc6c5007e 0x1dc202806701fa)) (q (w 0x395c55b85cd0a96 0x25d443480230c06 0x25cc5638969152e 0x1aac015912f0ee6) (w 0xfc00380cd1456 0x198c5178aa32066 0x18402b8a2d0232 0x13ec05a82d280cf))) (q (q (w 0x96487882330196 0x1ccc39a839d0732 0x1b14003804f0e62 0x3f0c63c4077843a) (w 0x17e437787170dca 0x268c7928d011cba 0x277418f832b092a 0x28ac01f86ab0066)) (q (w 0x15ac3628007019a 0x17a03dc49301de 0x198c15882ad00d2 0x33c006405f807e) (w 0x13c04583af02ae 0xe92006c00700aa 0x1dc06380c11f82 0x17c137800d0e66)))) (q (q (q (w 0x214403d84a30892 0x2fa420280ef083a 0x5c0d682fb0082 0x21a43628e1f00ce) (w 0x1aac3b98975118e 0x28b408c89dd225e 0x124c02786631456 0x334019802b0046)) (q (w 0x3601f8061000e 0x272427788c31565 0xbf400786030166 0x46c0ab8151144e) (w 0x277401788f10fba 0xe1c29b81d516fa 0x15c019802300aa 0x36003800d01b6))) (q (q (w 0x286200bc037136d 0x28b4006800700fa 0x1f7c0068a18800f 0x242dc4007800e) (w 0x101407b8a2b0212 0x3c9402186ad0d4e 0x80c51487af0efa 0x1c51389dd0c16)) (q (w 0x268c35c85f6801b 0x28a4356910100a2 0x26ec778402b800e 0xe2017c455121e) (w 0xcf406a87eb012a 0xbc3538a2b0012 0xac07b808d0186 0x80c305800d145e))))) (q (q (q (q (w 0x282c4ee89b708aa 0x28645128a2d144e 0x2600387af1452 0x28b45058d2513b9) (w 0x2c32004ca270012 0x1c426786b90112 0x231c515801f0ec6 0x1ab43b689750042)) (q (w 0x282c4db8a290392 0x134406a401f800e 0x234061817f197e 0xae00380f70043) (w 0x28b44db8149003e 0x5d200fca19144a 0x21ec82f832d00ca 0x2fa43f881290682))) (q (q (w 0x341416c8409210a 0x20ec54b90e5093e 0x25d44b488c71142 0x64444402f88aa) (w 0x16d443d88190fee 0x84c053857b114e 0x15c46a54019800e 0x3d8c32c865b1456)) (q (w 0x41ac68c86ef0032 0xb6405287852116 0x335c5558b330252 0x2a5c56385c1093e) (w 0x231c450883b1036 0x25d44b48973005e 0x1154005876f210e 0x28a45168a0b20ea)))) (q (q (q (w 0x7c10980a70392 0xa02019c0070012 0x346400c8f630cb6 0x1e14732908b20d6) (w 0x2ccc09482d9014a 0x170424f8cd71556 0x20ec40d8a97158e 0x25cc01788c71142)) (q (w 0x1dbc843897512d2 0x28d422a8411003a 0x84c0198a0d1472 0x2400f81c9014e) (w 0x265138a19000e 0x28403980ad04d5 0x116c02a800d0056 0xfd40a780d913ba))) (q (q (w 0x1d9c00180df05a6 0x1ebc0018bdd000e 0xe6c1e9400d8ece 0x11a006c9dd001a) (w 0x231c68189a3043e 0xac356876d12ea 0x1d9c06c80030892 0x660038a2902b6)) (q (w 0xe4517806d019d 0x127c081810f080a 0xea4463818b0892 0x40408a89750132) (w 0x26dc1cd80a70ede 0x154006815b0032 0x28b400387670046 0x28645138a250012)))))))) (q (q (q (q (q (q (q (w 0x3600380208013 0x53c04680d502fd 0x3a00cc1150202 0x11da00ec0c50102) (w 0x2200fc0e70436 0x3fc00740219106 0xbe03e8a0a8057 0x30c08840339a4a)) (q (w 0xb440818025001e 0xd2407c809b003e 0x381c0618892801f 0x33842a585030dae) (w 0x34ac18c859f1a32 0x3c4e484ef040e 0x25cc53a8a97158e 0x1dbc1a4896b12d2))) (q (q (w 0xcc4ee80d71416 0x5c20880210efa 0x26da007ca270012 0x3c0048037014e) (w 0x3a2004ca27000e 0x24512400f81a2 0x1c5144009945a 0x10f40788ef8803f)) (q (w 0x9a010c0090096 0x112420280a9001e 0x1df40258ba714ee 0x84512402580aa) (w 0x8405380748043 0x12c05e80070012 0x289451380090eb2 0x1dbc22a80868013)))) (q (q (q (w 0x16145168a1914b2 0x1f22010c0090c06 0x28ac71d84550ae2 0x16145168a1914b2) (w 0x2862019c0210012 0x93436f40138026 0x12c40648fa71b2a 0x252438f84bf09ca)) (q (w 0x21e42a5885110b2 0x2adc061808d11ca 0x2b1c09281e91d1a 0x25cc49b8a6d1662) (w 0x36bc32d896b12d2 0x8c2d186030d4e 0x282c05f89c91452 0x3fc5a54039800e))) (q (q (w 0x1d9406a83ab0022 0xe451580fb051a 0x282c50c80f700aa 0x28b4517804d136e) (w 0x3faa008c0330012 0x445c795842511ea 0x1bc453a851f158e 0x316c4b58973089e)) (q (w 0x1a9c32d876b18c2 0x28a42d1877d0c06 0x3dc3f74039800e 0x2d2c07f8810807f) (w 0x1d942b880418756 0x3dc02a8a2b051a 0x286401c89b71416 0xcc0048011145a))))) (q (q (q (q (w 0x1ac7178d5c8023 0xa2c7c7403983d2 0xe44e440438202 0x3a3455b8043003a) (w 0x2b1c7d881251342 0x27744638a6d1662 0x84c4ba896912e6 0x36bc08786a7006a)) (q (w 0x16145178a291432 0x7600381010c06 0x74515895b1a7d 0x28b43018a0b0202) (w 0x2400882fd0066 0x73c2e78d5c803b 0x445c68c8e57156e 0x25cc53a8a97158e))) (q (q (w 0x84c3b7896b12d2 0x1df400482fd0c06 0x28b400e80111432 0x136200ec8f10023) (w 0xfc48a8539050e 0x3ac18f808301fe 0x191403784a10162 0x23454c85d9213e)) (q (w 0x26dc39b845503de 0x180c2c287791432 0x1e64078804b0002 0x2452000c007087a) (w 0x2e407f811b1c46 0x1cdc04680e501d6 0x3c40258779000e 0x263c57f89b71392)))) (q (q (q (w 0x1df43018ad7184e 0x10f400480011432 0x416380088003 0x2f6a000c01d0022) (w 0x20c5b189031902 0xce02a840500b6 0xd2c1fd823d1cc1 0x55c27282c3097a)) (q (w 0x30e4054828b151a 0x30408180cf00f2 0xcc0488073004e 0x2644563864f0a96) (w 0x12c004860314c2 0x1d6c02a843d01e2 0x9a019c0071392 0xe9c00782850106))) (q (q (w 0x272401984490152 0x1d6c02a80f10096 0x180c61382131416 0xb6c17e81610efa) (w 0x740008a190012 0x2b1460540018022 0x11541c98b6f0b12 0x90c051400f84ee)) (q (w 0x3a142d8858f0d12 0x29b430185751666 0x4632d8969152e 0xca406e8f13179d) (w 0x463c18e850022 0x8402986b91455 0x28a435680bf1416 0x28645168001145e)))))) (q (q (q (q (q (w 0x1aa00ec0070012 0x168c10690491c3e 0x8400e89c88043 0x25d44638973158e) (w 0x168c5148db112d2 0x240008a2d1432 0x44164401d800e 0x395c70f8bed1d1a)) (q (w 0x4c10989ed1cda 0x5a4010801d136e 0x21a45368a97158e 0x25a44b988c71076) (w 0x168c3568db112ea 0x180c5148a2d1432 0x4600380090002 0x346470a85cf07d1))) (q (q (w 0x25a454b85bb05f6 0x1df44b98ac7222e 0x180c3b7896b14ea 0x443479f40138012) (w 0x4c0118a0a803b 0x28b400485a31552 0x4600080111432 0x1aa456b8b8b001d)) (q (w 0x28a464382db0cb6 0x1e00387690c06 0x38c4a980e50035 0x309c81e89b71392) (w 0xb6c3be8603000e 0x24000801111e2 0x2b1c0d6808e800f 0x26444638aff1286)))) (q (q (q (w 0x173c8088993131e 0x321c4e486a9004a 0x29ec476801d01b6 0x84c5058c27003e) (w 0x2430182fd1ad6 0x23c4003877d0ed2 0x650c80110002 0xb451640079106)) (q (w 0x3c0178a2c801f 0x40048007002e 0x2caa000c0010fbe 0x92440788e30aea) (w 0x1e49b87f3013e 0x15dc7318593098d 0x289a004c9ed0242 0x3e3eb80018002))) (q (q (w 0x134402c81430055 0x24b4061808d001a 0x3bca006c0f70ad6 0x1a9c07040118d56) (w 0x3e0078a2e8027 0x400c80970019 0x2ac0098aec801b 0x3c9469d85330c22)) (q (w 0x24dc22d890f065e 0x231c0d68969152e 0x25ac53a8f4912ea 0x5e00f877d0eda) (w 0x2b9a006c00d1449 0xab45b780150076 0xc8413881cd0562 0x2b5c05580290d7e))))) (q (q (q (q (w 0x22844638455000a 0x29d47a4897510d2 0x2a5c007877d12d6 0x7c356876d12d2) (w 0x17e433f8316800b 0xeac2248f250156 0x36470f800301be 0x1540118767029e)) (q (w 0x1ab43b68975118e 0x3c0028a0b003e 0xe4db8a25001a 0xf400187c70001) (w 0x3c0058003936e 0x360fd8016800b 0x3a445ad831f0431 0x6cc05b8101022a))) (q (q (w 0x25d446380011416 0x343b68969152e 0x560018005001e 0x2dc4ee841d044d) (w 0x1cfc16e40178002 0x357c26789291866 0x231c00b40198d72 0x3400a876d12ea)) (q (w 0x28aa001c00f0006 0x1a9c0008a0b0032 0xe002801f0006 0x28940018c130001) (w 0x17418f8a1a8007 0x46c0119031194e 0xa341d384490756 0x1602a81010eca)))) (q (q (q (w 0x43ee80031459 0x27745b3863e8007 0x1db44b48a970002 0x18c000400d8006) (w 0x1244db8045001a 0x11cc20e863e801b 0x27740fb8615026a 0x56000810b1392)) (q (w 0x1d9414680550081 0x1a9400a8a2b1416 0xdc50c800100c6 0x11400686a7136e) (w 0x365168003003e 0x15d4736809f12c1 0x2a945608e8b17d2 0x28ac32d86a70026))) (q (q (w 0x282c0118005035a 0x3c3be800b1e92 0x29d449b8975118e 0x2a5c5988a6d12d6) (w 0xc2d3876f12d2 0x340008c13003e 0x1bc5314005945a 0x44c08d858704e2)) (q (w 0x2ac309841d0816 0x2b5c4fe90c30d7e 0x25a454b801108aa 0x25ac53a877d1e92) (w 0x7c00186ad0eda 0x282c06c8046801b 0x26dc4ee8223001a 0x2a5c0078b670002))))))) (q (q (q (w 0x14356876d12d2 0x1a006c003003e 0x4c2608e8b1cda 0x24dc4ba88690cb6) (w 0x25a4536896b14ea 0x1df400f86ad0eda 0x21cc5f480030b4e 0x107465e905a800f)) (q (w 0x25d42d3883b13da 0x1a443f40118eda 0x237c0048bcf0062 0x21a443a8be90506) (w 0x20ec4f6896914da 0x262d3876d12ea 0x22008c2050021 0x27b470f81ad000e))) (q (q (w 0x2c0088a0b0046 0x1df47a4800d0b4e 0x25d441d88c7001e 0x1ab43b6896b14ea) (w 0x304c001801f000a 0x43ee8a2d0002 0x45be81188003 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3338,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z786,Z4041,Z786,Z786⟩,(R u85 Z1493 85),Z2387⟩,⟨⟨Z181,Z3548,Z181,Z181⟩,(R Z959 u17 17),Z1589,Z2600⟩,⟨⟨Z473,Z3706,Z473,Z473⟩,(R u21 Z1141 21),(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨(R Z616 u108 108),Z3875,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1338,(R u121 Z2109 121),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z61,Z3413,Z61,Z61⟩,⟨Z809,Z4077,Z809,Z809⟩,Z1518,Z2413⟩,⟨⟨(R Z296 u69 69),Z3579,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,(R Z1630 u64 64),Z2645⟩,⟨⟨Z516,Z3753,Z516,Z516⟩,Z1187,Z1957,(R u57 Z2927 57)⟩,⟨⟨Z671,Z3903,Z671,Z671⟩,Z1384,Z2222,Z3178⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,Z4134,Z894,Z894⟩,Z1544,Z2437⟩,⟨⟨Z372,Z3615,Z372,Z372⟩,Z1039,Z1782,(R u100 Z2683 100)⟩,⟨⟨Z541,Z3786,Z541,Z541⟩,Z1222,(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z720,Z3940,Z720,Z720⟩,Z1429,(R u101 Z2311 101),(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z147,Z3508,Z147,Z147⟩,Z925,Z1569,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u1 Z421 1),Z3661,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1085 21),(R (R u100 Z1865 100) u108 108),(R u120 Z2790 120)⟩,⟨⟨Z565,Z3833,Z565,Z565⟩,(R u121 Z1271 121),(R u120 (R u100 Z2049 100) 120),(R u121 Z3038 121)⟩,⟨⟨Z761,Z3972,Z761,Z761⟩,Z1446,Z2358,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,Z4050,Z791,Z791⟩,Z1503,Z2391⟩,⟨⟨(R u100 Z185 100),Z3555,(R u100 Z185 100),(R u100 Z185 100)⟩,Z969,Z1596,Z2613⟩,⟨⟨Z486,Z3722,Z486,Z486⟩,Z1154,(R u37 Z1911 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R Z640 u5 5),Z3880,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1353,Z2179,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z814,(R (R Z4116 u42 42) u106 106),Z814,Z814⟩,Z1524,Z2420⟩,⟨⟨(R Z323 u5 5),Z3598,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1001,(R u128 Z1642 128),Z2651⟩,⟨⟨Z520,Z3760,Z520,Z520⟩,Z1196,(R u37 Z1961 37),(R u121 Z2931 121)⟩,⟨⟨Z684,Z3915,Z684,Z684⟩,Z1390,Z2242,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z899,Z4146,Z899,Z899⟩,Z1553,(R Z2456 u64 64)⟩,⟨⟨Z401,Z3620,Z401,Z401⟩,(R u21 Z1046 21),(R (R Z1789 u33 33) u36 36),(R u100 Z2687 100)⟩,⟨⟨Z545,Z3810,Z545,Z545⟩,(R u120 Z1226 120),Z2009,(R u121 Z2974 121)⟩,⟨⟨Z724,(R (R Z3950 u42 42) u106 106),Z724,Z724⟩,Z1433,(R u101 Z2320 101),(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z155,Z3515,Z155,Z155⟩,(R Z930 u81 81),Z1573,Z2554⟩,⟨⟨(R u65 Z440 65),Z3668,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R (R u100 Z1869 100) u108 108),Z2796⟩,⟨⟨Z570,Z3858,Z570,Z570⟩,Z1288,(R u120 Z2053 120),Z3052⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,(R u21 Z1455 21),Z2370,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z795,Z4057,Z795,Z795⟩,Z1510,Z2398⟩,⟨⟨(R Z270 u5 5),Z3566,(R Z270 u5 5),(R Z270 u5 5)⟩,Z979,Z1603,(R Z2619 u59 59)⟩,⟨⟨Z497,Z3742,Z497,Z497⟩,(R u85 Z1166 85),(R u101 Z1933 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z647,Z3885,Z647,Z647⟩,(R (R Z1365 u28 28) u59 59),(R Z2193 u59 59),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z818,(R (R Z4123 u42 42) u106 106),Z818,Z818⟩,Z1532,Z2426⟩,⟨⟨Z335,Z3603,Z335,Z335⟩,(R Z1014 u28 28),Z1712,Z2675⟩,⟨⟨Z528,Z3769,Z528,Z528⟩,Z1213,(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨Z693,Z3919,Z693,Z693⟩,Z1421,(R u37 Z2281 37),Z3227⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z904 u17 17),Z4167,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1558,(R Z2461 u64 64)⟩,⟨⟨Z405,Z3637,Z405,Z405⟩,(R u85 Z1062 85),(R u100 Z1800 100),(R u120 Z2691 120)⟩,⟨⟨Z550,Z3817,Z550,Z550⟩,(R u57 Z1239 57),(R (R Z2034 u36 36) u56 56),(R u121 Z2981 121)⟩,⟨⟨Z745,Z3954,Z745,Z745⟩,Z1437,Z2333,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨Z173,Z3522,Z173,Z173⟩,Z941,Z1578,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z450 65),Z3690,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1111 85),(R u37 Z1879 37),Z2823⟩,⟨⟨(R Z589 u28 28),Z3862,(R Z589 u28 28),(R Z589 u28 28)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2057 120),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z775,Z4024,Z775,Z775⟩,(R u21 Z1462 21),(R Z2377 u106 106),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3390,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z805,(R (R Z4068 u42 42) u106 106),Z805,Z805⟩,Z1514,Z2404⟩,⟨⟨Z287,Z3574,Z287,Z287⟩,(R Z985 u81 81),Z1614,Z2641⟩,⟨⟨(R Z510 u106 106),Z3747,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1170 85),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z657,Z3897,Z657,Z657⟩,Z1374,(R Z2218 u108 108),Z3158⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z825,Z4130,Z825,Z825⟩,Z1538,Z2430⟩,⟨⟨(R Z349 u69 69),Z3611,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1029,(R u100 Z1754 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z533,Z3778,Z533,Z533⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z708,Z3931,Z708,Z708⟩,Z1425,(R u37 Z2291 37),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,Z921,Z1562,Z2488⟩,⟨⟨(R u1 Z414 1),Z3644,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1078 21),(R Z1817 u97 97),Z2770⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,(R u57 Z1251 57),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨⟨Z749,Z3965,Z749,Z749⟩,Z1441,Z2345,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3540,(R u100 Z177 100),(R u100 Z177 100)⟩,Z946,Z1584,Z2591⟩,⟨⟨Z462,Z3696,Z462,Z462⟩,(R u21 Z1131 21),(R u101 Z1895 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1331,(R u57 Z2083 57),(R Z3102 u108 108)⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,(R u85 Z1482 85),Z2382,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z4047,Z787,Z787⟩,Z1496,Z2388⟩,⟨⟨(R u100 Z182 100),Z3550,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z962 u17 17),Z1591,Z2601⟩,⟨⟨Z476,Z3716,Z476,Z476⟩,(R u21 Z1142 21),(R u37 Z1908 37),Z2849⟩,⟨⟨(R Z617 u108 108),Z3876,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1339,(R (R Z2112 u97 97) u106 106),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,Z4078,Z810,Z810⟩,Z1519,Z2414⟩,⟨⟨(R Z297 u69 69),Z3589,(R Z297 u69 69),(R Z297 u69 69)⟩,Z993,(R (R Z1631 u28 28) u64 64),Z2646⟩,⟨⟨Z517,Z3756,Z517,Z517⟩,Z1190,Z1958,(R u57 Z2928 57)⟩,⟨⟨Z674,(R (R Z3907 u42 42) u106 106),Z674,Z674⟩,Z1385,Z2229,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3447,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z896,Z4138,Z896,Z896⟩,Z1545,Z2439⟩,⟨⟨Z374,Z3616,Z374,Z374⟩,Z1040,Z1785,(R u120 Z2684 120)⟩,⟨⟨Z542,Z3787,Z542,Z542⟩,(R u120 Z1223 120),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z721,Z3943,Z721,Z721⟩,Z1430,(R u101 Z2313 101),Z3263⟩⟩,⟨⟨⟨Z149,Z3509,Z149,Z149⟩,Z926,Z1570,Z2541⟩,⟨⟨Z429,Z3663,Z429,Z429⟩,(R u85 Z1103 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2791 120)⟩,⟨⟨Z566,Z3835,Z566,Z566⟩,(R u121 Z1274 121),(R u100 Z2050 100),(R u121 Z3039 121)⟩,⟨⟨Z764,Z3973,Z764,Z764⟩,Z1447,Z2359,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,(R (R Z4054 u42 42) u106 106),Z792,Z792⟩,Z1504,Z2392⟩,⟨⟨(R u100 Z186 100),Z3557,(R u100 Z186 100),(R u100 Z186 100)⟩,Z970,Z1597,(R Z2615 u59 59)⟩,⟨⟨Z488,Z3724,Z488,Z488⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z643 u5 5),Z3881,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1358,Z2185,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3425,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z815,(R (R Z4117 u42 42) u106 106),Z815,Z815⟩,Z1525,Z2421⟩,⟨⟨(R Z326 u5 5),Z3599,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1002,(R u128 Z1645 128),Z2656⟩,⟨⟨Z521,Z3762,Z521,Z521⟩,Z1199,(R u37 Z1962 37),(R u121 Z2932 121)⟩,⟨⟨Z687,Z3916,Z687,Z687⟩,Z1391,(R (R Z2245 u36 36) u42 42),(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z901,Z4147,Z901,Z901⟩,Z1554,(R Z2458 u64 64)⟩,⟨⟨Z402,Z3632,Z402,Z402⟩,(R u21 Z1050 21),(R u100 Z1796 100),Z2688⟩,⟨⟨Z546,Z3811,Z546,Z546⟩,(R u120 Z1227 120),Z2011,(R u121 Z2976 121)⟩,⟨⟨Z730,Z3951,Z730,Z730⟩,Z1434,Z2325,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨Z158,Z3517,Z158,Z158⟩,(R Z932 u81 81),Z1574,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z441 65),Z3670,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1108 85),(R (R u100 Z1870 100) u108 108),Z2797⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,Z1305,(R u120 (R u100 Z2054 100) 120),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,(R u21 Z1456 21),Z2371,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z4058,Z796,Z796⟩,Z1511,Z2399⟩,⟨⟨(R Z271 u5 5),Z3568,(R Z271 u5 5),(R Z271 u5 5)⟩,Z980,Z1606,Z2630⟩,⟨⟨Z499,Z3743,Z499,Z499⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z648,Z3886,Z648,Z648⟩,(R (R Z1366 u28 28) u59 59),(R Z2194 u59 59),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z820,Z4124,Z820,Z820⟩,Z1533,Z2427⟩,⟨⟨Z343,Z3606,Z343,Z343⟩,(R Z1015 u28 28),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u100 Z2676 100)⟩,⟨⟨Z529,Z3774,Z529,Z529⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z702,Z3922,Z702,Z702⟩,Z1422,(R u37 Z2284 37),Z3231⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z906 u17 17),Z1559,(R u128 Z2464 128)⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z1801 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z551,Z3818,Z551,Z551⟩,(R u57 Z1242 57),(R u100 Z2042 100),(R Z2998 u106 106)⟩,⟨⟨Z746,Z3959,Z746,Z746⟩,Z1438,Z2339,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3524,(R u100 Z174 100),(R u100 Z174 100)⟩,Z943,Z1579,Z2588⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,(R u85 Z1112 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨⟨(R Z590 u28 28),Z3863,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R Z1314 u28 28) u58 58),Z2064,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z776,Z4025,Z776,Z776⟩,Z1470,(R Z2378 u106 106),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3399,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z806,Z4070,Z806,Z806⟩,Z1515,Z2408⟩,⟨⟨Z288,Z3575,Z288,Z288⟩,(R Z988 u81 81),(R Z1627 u28 28),Z2642⟩,⟨⟨Z512,Z3749,Z512,Z512⟩,(R u85 Z1171 85),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z660,Z3900,Z660,Z660⟩,Z1375,(R Z2219 u108 108),Z3166⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z827,Z4131,Z827,Z827⟩,Z1539,Z2432⟩,⟨⟨(R Z352 u69 69),Z3612,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1036,Z1757,(R u120 Z2680 120)⟩,⟨⟨Z534,Z3780,Z534,Z534⟩,Z1219,(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨Z715,Z3932,Z715,Z715⟩,Z1426,Z2299,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z139,Z3503,Z139,Z139⟩,Z922,Z1563,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z415 1),Z3645,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1080 21),(R u100 Z1845 100),Z2771⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,(R Z1256 u17 17),Z2046,(R u121 Z3029 121)⟩,⟨⟨Z753,Z3966,Z753,Z753⟩,Z1442,Z2349,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z178,Z3545,Z178,Z178⟩,Z954,Z1585,Z2592⟩,⟨⟨Z465,Z3697,Z465,Z465⟩,(R u21 Z1132 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R Z613 u108 108),Z3872,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1335,(R (R Z2086 u33 33) u42 42),Z3105⟩,⟨⟨Z783,Z4033,Z783,Z783⟩,(R u85 Z1487 85),Z2383,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,Z4048,Z789,Z789⟩,Z1500,Z2389⟩,⟨⟨(R u100 Z183 100),Z3551,(R u100 Z183 100),(R u100 Z183 100)⟩,Z967,Z1592,Z2604⟩,⟨⟨(R Z481 u42 42),Z3719,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1143 21),(R u37 Z1909 37),Z2850⟩,⟨⟨Z621,Z3878,Z621,Z621⟩,Z1340,Z2170,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R (R Z4114 u42 42) u106 106),Z811,Z811⟩,Z1520,Z2415⟩,⟨⟨(R Z298 u69 69),Z3591,(R Z298 u69 69),(R Z298 u69 69)⟩,Z995,(R (R Z1632 u28 28) u64 64),Z2647⟩,⟨⟨Z518,Z3758,Z518,Z518⟩,Z1193,(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z677,Z3909,Z677,Z677⟩,Z1388,Z2230,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z897,Z4140,Z897,Z897⟩,Z1546,Z2448⟩,⟨⟨Z375,Z3618,Z375,Z375⟩,Z1041,(R (R Z1787 u33 33) u36 36),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z543,Z3789,Z543,Z543⟩,(R u120 Z1224 120),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨Z722,Z3945,Z722,Z722⟩,Z1431,(R u101 Z2316 101),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨Z152,Z3510,Z152,Z152⟩,Z927,Z1571,Z2547⟩,⟨⟨(R u65 Z434 65),Z3665,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),(R u100 Z1867 100),(R u120 Z2792 120)⟩,⟨⟨Z567,Z3841,Z567,Z567⟩,(R u121 Z1277 121),(R u120 Z2051 120),(R u121 Z3040 121)⟩,⟨⟨Z765,Z3974,Z765,Z765⟩,(R u21 Z1449 21),Z2365,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z4055,Z793,Z793⟩,Z1506,Z2394⟩,⟨⟨(R u100 Z187 100),Z3563,(R u100 Z187 100),(R u100 Z187 100)⟩,Z971,Z1598,(R Z2616 u59 59)⟩,⟨⟨Z491,Z3726,Z491,Z491⟩,(R u85 Z1157 85),(R u37 Z1914 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R Z644 u5 5),Z3882,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1363 u28 28) u59 59),Z2188,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z816,(R (R Z4121 u42 42) u106 106),Z816,Z816⟩,Z1527,Z2424⟩,⟨⟨Z331,Z3601,Z331,Z331⟩,(R Z1011 u28 28),(R u128 Z1651 128),Z2662⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨⟨Z688,Z3917,Z688,Z688⟩,Z1392,Z2276,Z3209⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z902,Z4152,Z902,Z902⟩,Z1556,(R Z2459 u64 64)⟩,⟨⟨Z403,Z3633,Z403,Z403⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1797 100),(R u100 Z2689 100)⟩,⟨⟨Z547,Z3813,Z547,Z547⟩,(R u120 Z1228 120),Z2020,(R u121 Z2977 121)⟩,⟨⟨Z731,Z3952,Z731,Z731⟩,Z1435,Z2329,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3519,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z934 u81 81),Z1576,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z443 65),Z3680,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R Z2804 u117 117)⟩,⟨⟨(R Z586 u28 28),Z3860,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1310 u28 28) u58 58),(R u100 Z2055 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z773,Z4017,Z773,Z773⟩,(R u21 Z1458 21),Z2375,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,Z4063,Z797,Z797⟩,Z1512,Z2401⟩,⟨⟨(R Z272 u5 5),Z3570,(R Z272 u5 5),(R Z272 u5 5)⟩,Z982,Z1608,Z2636⟩,⟨⟨Z502,Z3745,Z502,Z502⟩,(R u85 Z1168 85),(R u101 Z1936 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z650,Z3895,Z650,Z650⟩,Z1372,(R Z2195 u59 59),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z821,Z4125,Z821,Z821⟩,Z1536,Z2428⟩,⟨⟨Z346,Z3608,Z346,Z346⟩,Z1017,(R u100 Z1750 100),Z2677⟩,⟨⟨Z531,Z3775,Z531,Z531⟩,Z1216,(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨⟨Z705,Z3924,Z705,Z705⟩,Z1423,(R u37 Z2287 37),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z908 u17 17),Z1560,(R u128 Z2471 128)⟩,⟨⟨(R u1 Z408 1),Z3641,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1076,Z1808,(R u100 Z2693 100)⟩,⟨⟨Z554,Z3820,Z554,Z554⟩,(R u57 Z1245 57),(R u120 (R u100 Z2043 100) 120),(R u121 Z3026 121)⟩,⟨⟨Z747,Z3960,Z747,Z747⟩,Z1439,Z2343,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z175,Z3525,Z175,Z175⟩,Z944,Z1580,Z2589⟩,⟨⟨Z459,Z3692,Z459,Z459⟩,Z1129,(R u101 Z1889 101),Z2826⟩,⟨⟨(R Z591 u28 28),Z3864,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1325,(R u57 Z2076 57),(R u128 Z3091 128)⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,(R u85 Z1475 85),(R Z2380 u106 106),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3401,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z807,Z4071,Z807,Z807⟩,Z1516,Z2409⟩,⟨⟨Z291,Z3577,Z291,Z291⟩,Z989,(R (R Z1628 u28 28) u64 64),Z2643⟩,⟨⟨Z513,Z3750,Z513,Z513⟩,Z1180,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R Z669 u69 69),Z3901,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1377,(R Z2220 u108 108),Z3167⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3443,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z828,Z4132,Z828,Z828⟩,Z1540,Z2435⟩,⟨⟨Z353,Z3613,Z353,Z353⟩,Z1037,(R (R Z1763 u97 97) u106 106),(R u100 Z2681 100)⟩,⟨⟨Z538,Z3783,Z538,Z538⟩,Z1220,(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z718,Z3937,Z718,Z718⟩,Z1427,(R u101 Z2304 101),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,Z923,Z1565,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u1 Z417 1),Z3649,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1081 21),(R u100 Z1848 100),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z558,Z3825,Z558,Z558⟩,(R u121 Z1265 121),(R u120 Z2047 120),(R u121 Z3036 121)⟩,⟨⟨Z754,(R (R Z3970 u42 42) u106 106),Z754,Z754⟩,Z1443,(R Z2351 u42 42),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨Z179,Z3546,Z179,Z179⟩,Z956,Z1586,Z2593⟩,⟨⟨Z470,Z3701,Z470,Z470⟩,(R u21 Z1133 21),Z1905,(R u120 Z2837 120)⟩,⟨⟨(R Z614 u108 108),Z3873,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1336,(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,(R u85 Z1488 85),Z2385,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3353,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z790,Z4049,Z790,Z790⟩,Z1501,Z2390⟩,⟨⟨Z184,Z3553,Z184,Z184⟩,Z968,Z1595,Z2606⟩,⟨⟨(R Z484 u42 42),Z3721,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1144 21),(R u37 Z1910 37),(R Z2858 u117 117)⟩,⟨⟨(R Z639 u5 5),Z3879,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1341,Z2177,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z812,(R (R Z4115 u42 42) u106 106),Z812,Z812⟩,Z1521,Z2417⟩,⟨⟨(R Z322 u5 5),Z3596,(R Z322 u5 5),(R Z322 u5 5)⟩,Z996,(R u128 Z1639 128),Z2649⟩,⟨⟨Z519,Z3759,Z519,Z519⟩,Z1194,(R u37 Z1960 37),(R u121 Z2930 121)⟩,⟨⟨Z678,Z3910,Z678,Z678⟩,Z1389,Z2233,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z898,Z4141,Z898,Z898⟩,Z1548,Z2450⟩,⟨⟨Z400,Z3619,Z400,Z400⟩,(R u21 Z1044 21),(R (R Z1788 u33 33) u36 36),(R u120 Z2686 120)⟩,⟨⟨Z544,Z3791,Z544,Z544⟩,Z1225,(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨Z723,Z3946,Z723,Z723⟩,Z1432,(R u101 Z2317 101),(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z153,Z3512,Z153,Z153⟩,Z929,Z1572,Z2548⟩,⟨⟨(R u65 Z437 65),Z3666,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1105 85),(R (R u100 Z1868 100) u108 108),(R u120 Z2795 120)⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,(R u121 Z1280 121),Z2052,(R u121 Z3041 121)⟩,⟨⟨Z770,Z3978,Z770,Z770⟩,(R u21 Z1452 21),Z2369,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3376,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z794,Z4056,Z794,Z794⟩,Z1507,Z2395⟩,⟨⟨Z188,Z3564,Z188,Z188⟩,Z972,Z1599,(R Z2618 u59 59)⟩,⟨⟨Z496,Z3737,Z496,Z496⟩,(R u85 Z1158 85),(R u101 Z1932 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z645,Z3883,Z645,Z645⟩,(R (R Z1364 u28 28) u59 59),(R Z2191 u59 59),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z817,(R (R Z4122 u42 42) u106 106),Z817,Z817⟩,Z1529,Z2425⟩,⟨⟨Z334,Z3602,Z334,Z334⟩,(R Z1013 u28 28),Z1653,(R u120 Z2674 120)⟩,⟨⟨Z524,Z3764,Z524,Z524⟩,(R Z1206 u56 56),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨⟨Z689,Z3918,Z689,Z689⟩,Z1393,(R u37 Z2278 37),Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z903,Z4153,Z903,Z903⟩,Z1557,(R Z2460 u64 64)⟩,⟨⟨Z404,Z3635,Z404,Z404⟩,(R u85 Z1060 85),(R u100 Z1799 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z548,Z3816,Z548,Z548⟩,Z1235,Z2026,(R u121 Z2979 121)⟩,⟨⟨Z743,Z3953,Z743,Z743⟩,Z1436,Z2332,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z172,Z3521,Z172,Z172⟩,Z936,Z1577,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z447 65),Z3689,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1110 85),(R u37 Z1875 37),Z2806⟩,⟨⟨(R Z588 u28 28),Z3861,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1311 u28 28) u58 58),(R u120 (R u100 Z2056 100) 120),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z774,(R (R Z4023 u42 42) u106 106),Z774,Z774⟩,(R u21 Z1461 21),(R Z2376 u106 106),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4064,Z804,Z804⟩,Z1513,Z2402⟩,⟨⟨Z284,Z3572,Z284,Z284⟩,(R Z983 u81 81),Z1609,Z2639⟩,⟨⟨(R Z507 u106 106),Z3746,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1169 85),(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨⟨Z651,Z3896,Z651,Z651⟩,Z1373,(R Z2217 u108 108),(R Z3155 u117 117)⟩⟩,⟨⟨⟨Z87,Z3434,Z87,Z87⟩,⟨Z822,Z4126,Z822,Z822⟩,Z1537,Z2429⟩,⟨⟨(R Z348 u69 69),Z3610,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1023,(R u100 Z1751 100),(R u120 Z2678 120)⟩,⟨⟨Z532,Z3776,Z532,Z532⟩,(R u120 Z1217 120),Z1983,(R u121 Z2938 121)⟩,⟨⟨Z706,(R (R Z3929 u42 42) u106 106),Z706,Z706⟩,Z1424,(R u37 Z2290 37),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R u65 Z129 65),(R u65 Z129 65)⟩,Z920,Z1561,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z411 1),Z3642,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1077 21),Z1811,Z2753⟩,⟨⟨Z555,Z3821,Z555,Z555⟩,(R u57 Z1248 57),(R u100 Z2044 100),(R u121 Z3027 121)⟩,⟨⟨Z748,Z3963,Z748,Z748⟩,Z1440,Z2344,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3539,(R u100 Z176 100),(R u100 Z176 100)⟩,Z945,Z1582,Z2590⟩,⟨⟨Z460,Z3694,Z460,Z460⟩,(R u21 Z1130 21),(R u101 Z1891 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z592,Z3866,Z592,Z592⟩,Z1328,(R u57 Z2080 57),(R u128 Z3096 128)⟩,⟨⟨Z780,Z4027,Z780,Z780⟩,(R u85 Z1481 85),(R Z2381 u106 106),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z808,Z4072,Z808,Z808⟩,Z1517,Z2412⟩,⟨⟨Z293,Z3578,Z293,Z293⟩,Z990,(R (R Z1629 u28 28) u64 64),Z2644⟩,⟨⟨Z515,Z3752,Z515,Z515⟩,Z1182,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨(R Z670 u69 69),Z3902,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1381,(R Z2221 u108 108),Z3168⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3445,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4133,Z883,Z883⟩,Z1543,Z2436⟩,⟨⟨Z370,Z3614,Z370,Z370⟩,Z1038,Z1765,Z2682⟩,⟨⟨Z539,Z3784,Z539,Z539⟩,(R u120 Z1221 120),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z719,Z3939,Z719,Z719⟩,Z1428,(R u101 Z2310 101),(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z146,Z3506,Z146,Z146⟩,Z924,Z1566,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z420 1),Z3651,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1083 21),(R u100 Z1854 100),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z559,Z3830,Z559,Z559⟩,(R u121 Z1268 121),(R u100 Z2048 100),(R u121 Z3037 121)⟩,⟨⟨Z760,Z3971,Z760,Z760⟩,Z1445,(R Z2354 u42 42),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3547,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z957 u17 17),Z1587,Z2594⟩,⟨⟨Z471,Z3703,Z471,Z471⟩,(R u21 Z1140 21),(R u37 Z1906 37),(R u120 Z2838 120)⟩,⟨⟨(R Z615 u108 108),Z3874,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1337,(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨⟨Z785,(R (R Z4039 u42 42) u106 106),Z785,Z785⟩,(R u85 Z1490 85),Z2386,Z3337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
