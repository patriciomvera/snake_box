import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 15101313184)) (node (node (lf 11342520453) (lf 3440993) (lf 11342520453) (lf 11342520453)) (node (lf 26940786647049) (lf 16912449643) (lf 26940786647049) (lf 26940786647049)) (lf 1859779) (lf 876643)) (node (node (lf 99516071190661) (lf 16107307024) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 6241755205) (lf 2056371)) (node (node (lf 17044376608787) (lf 1736739) (lf 17044376608787) (lf 17044376608787)) (lf 11437260579116744491030) (lf 103367511432038939215052822) (lf 8523849849))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 16643981379) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 130307766132933)) (node (node (lf 9961593105864873598982) (lf 3195245) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8560081976655523119240) (lf 12027664488512300269574) (lf 132507057627309)) (node (node (lf 30238247673863) (lf 125354526933016) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 14027448519) (lf 8523800679)) (node (node (lf 33537051025429) (lf 117659019165736) (lf 33537051025429) (lf 33537051025429)) (lf 101717107974313) (lf 8255152219) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 810742502202318980) (lf 123159664394326) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691307167) (lf 131407143297191)) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925307) (lf 14027382921) (lf 1076488969238724782)) (node (node (lf 118209782161559) (lf 14228357148) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 132505178595473) (lf 136905775456441)) (node (node (lf 87421577519247) (lf 123157382692916) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184553) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 22541666164743) (lf 22541666164743)) (node (lf 96218610196615) (lf 15033417824) (lf 96218610196615) (lf 96218610196615)) (lf 106115557105825) (lf 16175145191)) (node (node (lf 1220629) (lf 3178881) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 745539) (lf 974947)) (node (node (lf 10330573011789929414664) (lf 14228373534) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11363716796102272647188) (lf 14295916691) (lf 2072701)) (node (node (lf 53328528777241) (lf 15772074038) (lf 53328528777241) (lf 53328528777241)) (lf 12550824091) (lf 1008928926708973774) (lf 3178789)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454609) (lf 14362001475) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 1859683)) (node (node (lf 15944059559941) (lf 3375461) (lf 15944059559941) (lf 15944059559941)) (node (lf 10920940892388331913224) (lf 16644964472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14295867589) (lf 1925347)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 10404369013426366930962) (lf 15435874339) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503480342) (lf 135804653068439) (lf 8523817025))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1032259) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 1062977070778040516)) (node (node (lf 96217938927759) (lf 3342701) (lf 96217938927759) (lf 96217938927759)) (lf 385069) (lf 13893165191) (lf 8855504637150434525356)) (node (node (lf 47832446984211) (lf 16107372568) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 16040714439) (lf 7986798647)) (node (node (lf 103914654638229) (lf 11275165736) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719513) (lf 16846151899) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682631049348) (lf 15772336214) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 860289795624386718) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094042157) (lf 127557309087940) (lf 132507057856689)) (node (node (lf 100615985488007) (lf 126454307012636) (lf 100615985488007) (lf 100615985488007)) (lf 3691405331) (lf 132506252353741) (lf 136905708339384)) (node (node (lf 8191210140627843072142) (lf 16107601972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9150449853405433594024) (lf 52232909938719) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (node (lf 127004935774343) (lf 136354743648356) (lf 127004935774343) (lf 127004935774343)) (lf 869299194305118368) (lf 136905372803301)) (node (node (lf 15944596496389) (lf 9663963152) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 1679555) (lf 1007699)) (node (node (lf 88520954929289) (lf 126454441230366) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447573) (lf 14295908500) (lf 139105067180221)) (node (node (lf 88521357631633) (lf 12214845494) (lf 88521357631633) (lf 88521357631633)) (lf 35738222026805) (lf 1004422578034032798) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 15301640259) (lf 303139) (lf 303139)) (lf 139101174472877) (lf 1876069)) (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104984289445) (lf 16644030584) (lf 128104984289445) (lf 128104984289445)) (lf 14295801989) (lf 68726792429613)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715618958) (lf 15906480269) (lf 8389566565)) (node (node (lf 120407194837147) (lf 16912449571) (lf 120407194837147) (lf 120407194837147)) (lf 135801968320663) (lf 1108003719927611542) (lf 8389402689))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 15302557796) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 1892455)) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (lf 483375) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 87421443301523) (lf 86871887822876) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 8781650092566125265038) (lf 16712130743)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 1126021967331868826) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 30239321546759) (lf 14362329174) (lf 30239321546759) (lf 30239321546759)) (lf 11806208975238779502624) (lf 66527500755045)) (node (node (lf 5570207763) (lf 3195259) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 127557309087880) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 138548935098396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 16174948497) (lf 8389615707)) (node (node (lf 18144022470673) (lf 105565330604086) (lf 18144022470673) (lf 18144022470673)) (lf 1531963) (lf 105785658223678075989245982) (lf 3522841))) (node (node (node (lf 9731907719) (lf 3539291) (lf 9731907719) (lf 9731907719)) (node (lf 127005875298439) (lf 16108011622) (lf 127005875298439) (lf 127005875298439)) (lf 1597507) (lf 15638241449)) (node (node (lf 10182728842672787832836) (lf 9664225296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243495) (lf 1794255) (lf 679987)) (node (node (lf 101715631349909) (lf 138549069316126) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571348) (lf 1761367) (lf 139105000063164)) (node (node (lf 123705863954585) (lf 117660629778496) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 6510338129) (lf 3506473)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1925187) (lf 1351717) (lf 1351717)) (lf 139100905906333) (lf 107598382910851810972958756)) (node (node (lf 17043571204103) (lf 3457383) (lf 17043571204103) (lf 17043571204103)) (lf 101716705222793) (lf 8412670172895966150788) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 13087473688) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 6375989319) (lf 8523817079)) (node (node (lf 981886983952629915) (lf 105564391079976) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076626847213796245654) (lf 53332287348761) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 1966292) (lf 99517413499013) (lf 99517413499013)) (lf 106115691405495) (lf 108203214782563847118798886)) (node (node (lf 44533509398543) (lf 3391859) (lf 44533509398543) (lf 44533509398543)) (lf 1532077) (lf 14027382981) (lf 132507192058063)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 15101206735) (lf 1117028512710705334)) (node (node (lf 86441664369572614550798350) (lf 12080144436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 101716973658265) (lf 12839492372788972978204) (lf 3211535))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 56628540137479) (lf 15772418144) (lf 56628540137479) (lf 56628540137479)) (lf 106115691389089) (lf 132506789404901)) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 745549) (lf 958563)) (node (node (lf 13745439023113) (lf 98966650126366) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 5839151123) (lf 16980599003)) (node (node (lf 35736342749209) (lf 117659958689846) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3522845))) (node (node (node (lf 92918464454789) (lf 3277151) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 1966187) (lf 1384489) (lf 1384489)) (lf 811075) (lf 16712016041)) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 828746454143238280) (lf 12214255651) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 103367511432038939215151174) (lf 8523735103)) (node (node (lf 106113677893785) (lf 12885778496) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 106389051217826615441096736) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 106113677861009) (lf 12885934144) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472891) (lf 123709957996704)) (node (node (lf 11342585993) (lf 3490145) (lf 11342585993) (lf 11342585993)) (node (lf 10920940892388331929636) (lf 16913358972) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1613893) (lf 1007723)) (node (node (lf 117108257235077) (lf 136349106503696) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 7315497029) (lf 1859795)) (node (node (lf 32437673631771) (lf 14362001443) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578662) (lf 103367511432038389123694614) (lf 8523849825))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 55528088969221) (lf 16644595832) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211743) (lf 130307766132901)) (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (lf 8560118005452542083208) (lf 12027736546106338197510) (lf 139104127590605)) (node (node (lf 47830433718279) (lf 126454038577176) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 14966989007) (lf 8523800663)) (node (node (lf 85835946946058649289785356) (lf 123156577386536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101717107974297) (lf 6241869851) (lf 3285391))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631073957) (lf 125358687682646) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105015911309471) (lf 9076870068535266394310)) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128655344124076) (lf 15637995657) (lf 132507192107241)) (node (node (lf 100615985488019) (lf 117658213859356) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 15101206733) (lf 16712122600)) (node (node (lf 7010483411371519295630) (lf 125356405981236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184537) (lf 53332690001951) (lf 3457297))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 106115288670369) (lf 132506789404841)) (node (node (lf 15944596496403) (lf 83572547584016) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 876635) (lf 974931)) (node (node (lf 10330573015638421454856) (lf 117658348077086) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 93091568025196665124454420) (lf 14698602707) (lf 8389615677)) (node (node (lf 35736342700049) (lf 16107618358) (lf 35736342700049) (lf 35736342700049)) (lf 16845856923) (lf 1008928926708973726) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 14362894422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 6913040483)) (node (node (lf 24740957921293) (lf 3391845) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318121824421) (lf 16913399932) (lf 97318121824421) (lf 97318121824421)) (lf 15369609413) (lf 2056427)) (node (node (lf 117110136348821) (lf 86871619387416) (lf 117110136348821) (lf 117110136348821)) (lf 12819226767) (lf 14027432077) (lf 8389599349)) (node (node (lf 10404369013426501148690) (lf 1925155) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730988573316399126) (lf 1108007568553951430) (lf 8523620417))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1597566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 1062977070778040484)) (node (node (lf 113810124972175) (lf 3162479) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 15503909063) (lf 9298240007368015970476)) (node (node (lf 47830836371463) (lf 136349643374616) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833321) (lf 13893165199) (lf 7986667575)) (node (node (lf 6936696433977169445004) (lf 15771959336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 14967070875) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 16107880534) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (lf 3288702989) (lf 114362498449544) (lf 1085498367919587536)) (node (node (lf 118208171532423) (lf 15771861020) (lf 118208171532423) (lf 118208171532423)) (lf 12282405043) (lf 132505178579089) (lf 16712007864)) (node (node (lf 8191210140077751713934) (lf 136351522422836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9150418326558640242840) (lf 69825364418639) (lf 3408153))) (node (node (node (lf 9739988966106397196292) (lf 3539287) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 138553766936676) (lf 100617059360903) (lf 100617059360903)) (lf 869299194305052832) (lf 16175145189)) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 1794253) (lf 1007667)) (node (node (lf 101715631349911) (lf 15771877406) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 117112082825364) (lf 16980590828)) (node (node (lf 106113677910173) (lf 12885450816) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 1843297) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 15302418532) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 59930162274341)) (node (node (lf 112709673787525) (lf 3359079) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716168319113) (lf 16912466044) (lf 101716168319113) (lf 101716168319113)) (lf 15369543813) (lf 59930162339885)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 1062963875027648652) (lf 8389566517)) (node (node (lf 120409073901723) (lf 1032227) (lf 120409073901723) (lf 120409073901723)) (lf 7010591510958326464662) (lf 1108007568553853078) (lf 8120967233))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 15436775526) (lf 99517145063557) (lf 99517145063557)) (lf 69823216672799) (lf 57731273252903)) (node (node (lf 927828394321764486) (lf 3309935) (lf 927828394321764486) (lf 927828394321764486)) (lf 876591) (lf 118211393151111) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 10469269532) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 53331750412305) (lf 16577781975)) (node (node (lf 34636696870935) (lf 11275321384) (lf 34636696870935) (lf 34636696870935)) (lf 106115288703145) (lf 53332555816989) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 56628540153895) (lf 125359358771296) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 57731273498665)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 127557309071496) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 10470015004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 132506252353681) (lf 8523833403)) (node (node (lf 35736342749213) (lf 12214362166) (lf 35736342749213) (lf 35736342749213)) (lf 4228358203) (lf 123710025195735) (lf 3244315))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 819750800968704134) (lf 136354877866086) (lf 819750800968704134) (lf 819750800968704134)) (lf 565315) (lf 16712081641)) (node (node (lf 10182836931262867980292) (lf 13087408144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3154436111) (lf 1925327) (lf 111830139851395718072385586)) (node (node (lf 101715094446217) (lf 10604232734) (lf 101715094446217) (lf 101715094446217)) (lf 828761849185206420) (lf 48934106488855) (lf 16980476092)) (node (node (lf 106113677910161) (lf 123158187999296) (lf 106113677910161) (lf 106113677910161)) (lf 68723839311925) (lf 6510338081) (lf 3522857)))) (node (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 1925315) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 107598678058756990325784612)) (node (node (lf 25840603766799) (lf 3506535) (lf 25840603766799) (lf 25840603766799)) (lf 128104984289417) (lf 1630279) (lf 132507057823917)) (node (node (lf 17044108140551) (lf 14228324376) (lf 17044108140551) (lf 17044108140551)) (lf 11215908654132681342992) (lf 7449731143) (lf 8121147495)) (node (node (lf 981886983818403986) (lf 11274838056) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651826838) (lf 66526426882073) (lf 3195139))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 16644735096) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 108203214755541699262988326)) (node (node (lf 82209907356971112272592904) (lf 3506547) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1925293) (lf 15637995717) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 16174948559) (lf 2039929)) (node (node (lf 86441664369572614550765582) (lf 13087703092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614280873) (lf 1826911) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 16107962464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691323553) (lf 15638257893)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 647235) (lf 958547)) (node (node (lf 48929945346057) (lf 100066161770526) (lf 48929945346057) (lf 48929945346057)) (lf 11363464594523139899412) (lf 6107586579) (lf 16980598971)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 12819341499) (lf 123710025097375) (lf 3359007))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 26940786663461) (lf 1966315) (lf 26940786663461) (lf 26940786663461)) (lf 1614019) (lf 1925227)) (node (node (lf 117108525670547) (lf 125353990062096) (lf 117108525670547) (lf 117108525670547)) (lf 7449468943) (lf 5436448837) (lf 2023603)) (node (node (lf 828750302635278472) (lf 12885426211) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638307680295) (lf 103366625961301253300994070) (lf 8523604031)) (node (node (lf 123705863938201) (lf 15772155968) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919687724) (lf 123710025113761) (lf 3260715))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1736771) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021045) (lf 123709957996704)) (node (node (lf 11342651529) (lf 3514795) (lf 11342651529) (lf 11342651529)) (node (lf 10920940888539839889416) (lf 1032299) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55530505150469) (lf 1941739)) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 7315628109) (lf 1859763)) (node (node (lf 50029859676187) (lf 15033172003) (lf 50029859676187) (lf 50029859676187)) (lf 11437512784544503578646) (lf 122609976631495) (lf 8523849793))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956087) (lf 128108474179749)) (node (node (lf 96216999387271) (lf 3260781) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034123400) (lf 14430101703) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 10201423896) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 16040730831) (lf 8523800631)) (node (node (lf 85837127663781805736280084) (lf 125355600674856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 104576584825608357357961242) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 1026915284316102788) (lf 126458199326806) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 105015642808479) (lf 9076870068535266394278)) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1417261) (lf 15638077637) (lf 132507192107217)) (node (node (lf 118208171532435) (lf 123155772080156) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 16174948557) (lf 136905708339384)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 69825498701855) (lf 3522833))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 22541129293829) (lf 22541129293829)) (node (lf 100616656707719) (lf 15772450916) (lf 100616656707719) (lf 100616656707719)) (lf 7121298999747529801888) (lf 16712016103)) (node (node (lf 29138736029715) (lf 85771570872336) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 10330573015638421438472) (lf 123155906297886) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11363716799950764670996) (lf 14430134419) (lf 8389500989)) (node (node (lf 53328528744465) (lf 136351656640566) (lf 53328528744465) (lf 53328528744465)) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 15033172035) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472885) (lf 15504023779)) (node (node (lf 42333143965709) (lf 3457381) (lf 42333143965709) (lf 42333143965709)) (node (lf 92919941079177) (lf 1966206) (lf 92919941079177) (lf 92919941079177)) (lf 13758931077) (lf 1941613)) (node (node (lf 117110136283269) (lf 10200834072) (lf 117110136283269) (lf 117110136283269)) (lf 16040583343) (lf 15906480325) (lf 8121131109)) (node (node (lf 87421711769747) (lf 1966115) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 999917328870719638) (lf 8389599329))) (node (node (node (lf 13221568645) (lf 3326269) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 14363033686) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 1044961022799544484)) (node (node (lf 96217938911367) (lf 3211631) (lf 96217938911367) (lf 96217938911367)) (lf 876589) (lf 14430036103) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 16040845519) (lf 16712130791)) (node (node (lf 846764701413228692) (lf 16107503656) (lf 846764701413228692) (lf 846764701413228692)) (lf 101717107875993) (lf 14698569883) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 136353804124246) (lf 30239724216359) (lf 30239724216359)) (lf 4362592317) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 1044949476048404616) (lf 1085498367919587504)) (node (node (lf 118209782210711) (lf 16107405340) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 16175079633) (lf 2056315)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 9150449853405433495704) (lf 52232641437727) (lf 3473689))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 15301853284) (lf 127005875364007) (lf 127005875364007)) (lf 869299194036617376) (lf 132506789388457)) (node (node (lf 29138736029701) (lf 100065222246416) (lf 29138736029701) (lf 29138736029701)) (lf 3288719375) (lf 1925325) (lf 811091)) (node (node (lf 101715094462601) (lf 16107421726) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 117112082825364) (lf 139105000063164)) (node (node (lf 123705863954589) (lf 13087801408) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 6510338141) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 15435874371) (lf 417827) (lf 417827)) (lf 139100905971885) (lf 107598678076773038304280644)) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160357) (lf 125908377247941) (lf 13429788191944845393964)) (node (node (lf 17044108140563) (lf 105563317338136) (lf 17044108140563) (lf 17044108140563)) (lf 26941189333009) (lf 1695823) (lf 7852564533)) (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651925158) (lf 9076798001593970114710) (lf 1729451534465105984))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 1736811) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856891438) (lf 56631493189671)) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 127008023044231) (lf 13503516619794991923246)) (node (node (lf 118207768879251) (lf 92369446043676) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 53331750395921) (lf 16577781943)) (node (node (lf 86441664234464075638292494) (lf 100067638165556) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288703129) (lf 68725718605853) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 56627600613383) (lf 126458870415456) (lf 56627600613383) (lf 56627600613383)) (lf 106115691421857) (lf 66527500754985)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 647245) (lf 1085497268139327664)) (node (node (lf 7896026205551422750854) (lf 10603487262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 837769598330101906) (lf 1728595) (lf 8255135803)) (node (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (lf 4094124083) (lf 123710025195679) (lf 3391773))) (node (node (node (lf 10268778631) (lf 3211615) (lf 10268778631) (lf 10268778631)) (node (lf 1035923583082487942) (lf 138553901154406) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 581699) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 14228258832) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 1794243) (lf 2056439)) (node (node (lf 720660063086346376) (lf 11274616867) (lf 720660063086346376) (lf 720660063086346376)) (lf 846776247694688404) (lf 52232641470535) (lf 8523833407)) (node (node (lf 123705863954577) (lf 125357211287616) (lf 123705863954577) (lf 123705863954577)) (lf 33538661785629) (lf 6510321753) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 1966147) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 107598678076771388835266596)) (node (node (lf 43432789811215) (lf 3539303) (lf 43432789811215) (lf 43432789811215)) (lf 6789194545579406164104) (lf 56630687948871) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 5302181903) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 13087604776) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653868811560468630) (lf 66526963769369) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565637) (lf 16913170556) (lf 125905692565637) (lf 125905692565637)) (lf 106115691372719) (lf 108203214782563847118569510)) (node (node (lf 97317584773257) (lf 3539315) (lf 97317584773257) (lf 97317584773257)) (lf 1532079) (lf 13356277897) (lf 132507191861423)) (node (node (lf 100615582834823) (lf 10469531676) (lf 100615582834823) (lf 100615582834823)) (lf 8855234388183685070992) (lf 14027448465) (lf 8121032793)) (node (node (lf 122606352326811) (lf 14228553780) (lf 122606352326811) (lf 122606352326811)) (lf 136901614280857) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557171377) (lf 128108608659625)) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (lf 12684992677) (lf 745551) (lf 958515)) (node (node (lf 10330320810210796666888) (lf 105563719991326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716799950764785700) (lf 14430150867) (lf 16846119099)) (node (node (lf 18143888220177) (lf 125356540198966) (lf 18143888220177) (lf 18143888220177)) (lf 12685107379) (lf 122610245099679) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 3342687) (lf 92919001325701) (lf 92919001325701)) (node (lf 22542605918217) (lf 16643981419) (lf 22542605918217) (lf 22542605918217)) (lf 1630403) (lf 893035)) (node (node (lf 117110136283283) (lf 9664552976) (lf 117110136283283) (lf 117110136283283)) (lf 91277957943850287122137102) (lf 7315529805) (lf 2056419)) (node (node (lf 828750302635262088) (lf 548899) (lf 828750302635262088) (lf 828750302635262088)) (lf 30239992635415) (lf 103367511432038939215151126) (lf 69826438225983)) (node (node (lf 106113677893777) (lf 16107700288) (lf 106113677893777) (lf 106113677893777)) (lf 95509714830349899516968988) (lf 15101313232) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 1736899) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 15101198496)) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929608) (lf 1925246) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1459208065340948484) (lf 1958123)) (node (node (lf 99516339626117) (lf 9664708624) (lf 99516339626117) (lf 99516339626117)) (lf 11745419407) (lf 14027432133) (lf 1728691)) (node (node (lf 50031738740763) (lf 15301640227) (lf 50031738740763) (lf 50031738740763)) (lf 11437512780695877238806) (lf 122609976533143) (lf 8523817057))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 16913031292) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956063) (lf 130307497435301)) (node (node (lf 113809185431687) (lf 3309933) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034107016) (lf 15503843527) (lf 130307497500845)) (node (node (lf 30238650327059) (lf 15771828248) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849681) (lf 14966972615) (lf 7986798679)) (node (node (lf 85837127663781805736230924) (lf 126455112319016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719529) (lf 14967070931) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682362613892) (lf 14362173526) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 864796144299262110) (lf 8781695141208057757862)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703013) (lf 15637979273) (lf 132507191877809)) (node (node (lf 118209782145171) (lf 125354795368476) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 14027432081) (lf 16712122552)) (node (node (lf 8191210140627843104910) (lf 15772057652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7084382990303170461848) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 22541666164741) (lf 3473751) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875314855) (lf 16107995236) (lf 127005875314855) (lf 127005875314855)) (lf 869299194305118384) (lf 15638257833)) (node (node (lf 29139004465171) (lf 86871082516496) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 1695949) (lf 1007715)) (node (node (lf 88520954929301) (lf 125354929586206) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 14295908548) (lf 114852565098911132447113276)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 1008928926440472734) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 15033983072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557073053) (lf 1053968771944571074)) (node (node (lf 9887797121270329483268) (lf 3506533) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318121808009) (lf 138555109113976) (lf 97318121808009) (lf 97318121808009)) (lf 15369674949) (lf 68726792429645)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452239) (lf 13758931085) (lf 8121131061)) (node (node (lf 102815008792731) (lf 16643981347) (lf 102815008792731) (lf 102815008792731)) (lf 135802505322663) (lf 1108007568553951382) (lf 8389599297))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 15034122336) (lf 95119098552453) (lf 95119098552453)) (lf 34638307647519) (lf 1062975421309026468)) (node (node (lf 113811198697607) (lf 3244399) (lf 113811198697607) (lf 113811198697607)) (lf 385059) (lf 15503777927) (lf 1957999)) (node (node (lf 47832446984199) (lf 10201579544) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607917) (lf 14966972559) (lf 16712130775)) (node (node (lf 846764701413179532) (lf 136350717116456) (lf 846764701413179532) (lf 846764701413179532)) (lf 136901614297257) (lf 16846119067) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 138552827412566) (lf 56628003282983) (lf 56628003282983)) (lf 4362592305) (lf 1908841)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 127556637982856) (lf 8892402629997261095088)) (node (node (lf 118209782145159) (lf 136349911810076) (lf 118209782145159) (lf 118209782145159)) (lf 12148170899) (lf 15101206673) (lf 8523849851)) (node (node (lf 18144022470681) (lf 12080627764) (lf 18144022470681) (lf 18144022470681)) (lf 9150449853405299277976) (lf 69825364418591) (lf 3490073))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338427527) (lf 15772467302) (lf 127005338427527) (lf 127005338427527)) (lf 869298094524989600) (lf 16712016101)) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 1695939) (lf 811059)) (node (node (lf 88520954912905) (lf 136350046027806) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571364) (lf 14295793812) (lf 16980590780)) (node (node (lf 106113677910169) (lf 14228652096) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 6510338137) (lf 3457321)))) (node (node (node (node (lf 106662426886276) (lf 3506485) (lf 106662426886276) (lf 106662426886276)) (node (lf 811043) (lf 876611) (lf 811043) (lf 811043)) (lf 139100905971869) (lf 107598678076773038304280612)) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (lf 128104447385737) (lf 125908377182341) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 10201096216) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 5436465167) (lf 2023543)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925142) (lf 66526963769431) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 1925332) (lf 125905424130181) (lf 125905424130181)) (lf 96114251527134608856825886) (lf 108203214782563847118798918)) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 8486466157489704943750) (lf 13503584176538449985582)) (node (node (lf 87421443301511) (lf 98966515908636) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 1513254010252525584) (lf 16577650871)) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184565) (lf 53332555702301) (lf 3162383))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 15033262176) (lf 56628540203047) (lf 56628540203047)) (lf 106115691389105) (lf 66527500738601)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 630851) (lf 974965)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 6107619411) (lf 114248139091603012690067514)) (node (node (lf 18144022437905) (lf 14228570166) (lf 18144022437905) (lf 18144022437905)) (lf 4228341787) (lf 123710025162959) (lf 3490077))) (node (node (node (lf 11342520455) (lf 3244383) (lf 11342520455) (lf 11342520455)) (node (lf 1035927981531652230) (lf 15436071014) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 680003) (lf 16175145129)) (node (node (lf 117108257235091) (lf 117657408552976) (lf 117108257235091) (lf 117108257235091)) (lf 4228243471) (lf 1925339) (lf 2023651)) (node (node (lf 828750302635278484) (lf 12080021539) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163456660) (lf 52232641372183) (lf 8523735135)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 6510288929) (lf 3195179)))) (node (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902597) (lf 1966275) (lf 29139809902597) (lf 29139809902597)) (lf 1564735) (lf 107598678076773038304034852)) (node (node (lf 9961593105863934074886) (lf 3178861) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034123428) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 7449862223) (lf 8121147447)) (node (node (lf 1286173) (lf 14228455464) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 1794139) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 1736830) (lf 125906229436549) (lf 125906229436549)) (lf 106115691372703) (lf 131407143526599)) (node (node (lf 114909770817673) (lf 3252619) (lf 114909770817673) (lf 114909770817673)) (lf 1925295) (lf 15638077639) (lf 1080995317913796814)) (node (node (lf 118207768879239) (lf 13087506460) (lf 118207768879239) (lf 118207768879239)) (lf 1466419) (lf 132506252353743) (lf 13872496543863466164312)) (node (node (lf 88521357582479) (lf 117659824472116) (lf 88521357582479) (lf 88521357582479)) (lf 106115288604825) (lf 53332690001999) (lf 3293455))) (node (node (node (lf 22541129293831) (lf 3211601) (lf 22541129293831) (lf 22541129293831)) (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 136905372803303)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611185293) (lf 876623) (lf 1007735)) (node (node (lf 10330573015638421454868) (lf 10603749406) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11363716799950764785684) (lf 14698586323) (lf 1135045110511911098)) (node (node (lf 35736342732825) (lf 126456051843126) (lf 35736342732825) (lf 35736342732825)) (lf 12685107355) (lf 122609976598687) (lf 3522847))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 26940786663433) (lf 16644923512) (lf 26940786663433) (lf 26940786663433)) (lf 1728707) (lf 909419)) (node (node (lf 117108525703317) (lf 15771762704) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 5436448781) (lf 2056403)) (node (node (lf 1269787) (lf 1597475) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 103367511405016791359471638) (lf 115457101795695841518534718)) (node (node (lf 123705863938193) (lf 136352327729216) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187765) (lf 123709957996704) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a341c6830ead 0xe5a1c9c3930df6 0x235c445439b8696 0x1604371857a8eaf) (w 0x1f243d888630af7 0x16642bd458182c6 0x236c431488b8b86 0x2a5646d881a90c7)) (q (w 0x57c1c28a978f92 0x235c46a4a998682 0x10c4126838291ab 0x1f843fc822b056a) (w 0x1e5c3ce87990f3e 0x1912115c7250012 0x30a54dc6fb0e0a 0x29e27c8095014e))) (q (q (w 0x1f2254ec0d50329 0x13e254fc57d10c6 0x15f2550c5db0baa 0x15a2551c6e50de2) (w 0x2a9e3b58aa58dfe 0x4b4554c3410709 0x236646d88d89557 0x164a556c12d0afd)) (q (w 0x12942c6c58d0df2 0x12442b545938bae 0x2ac637f8aaf821a 0x222a559c0eb06bd) (w 0xf144cc488b823e 0x1bd43b54ab593fe 0x28040fb8970956f 0x7c40bd4ab994be)))) (q (q (q (w 0xee41da89989577 0x10ec22082c2957b 0x2b060f7817a957f 0x1f52561c60b0c6d) (w 0x4142b447d591ae 0x25bc0fb89fe958b 0xf0c55a4ac794ba 0x1d2c3398a8c9593)) (q (w 0x2b36564874a9597 0x26ba567c8d310a9 0x2ad655a8ac9077e 0x21ce43988b11149) (w 0x229610381ef12c9 0x17f2564c3bf02f6 0x22dc3794ad18a9a 0x2b244f948b78f62))) (q (q (w 0x7c44ae4ac99346 0x2b260bd8ac9040e 0x2b4e44c88b510cd 0xe0c56aca951021) (w 0x2b6633c874a95af 0x18a256dc6970c51 0x22144414add8ce2 0x2b7e25585909107)) (q (w 0x243c48a83c11255 0x17642c74ab5956a 0x243c1d9891495c3 0x12242b34abd957a) (w 0x2b96256858c95c7 0x2b623d1c7a30f79 0x194452947bd8776 0x2ba62a684d095cf))))) (q (q (q (q (w 0x1d2a575ca951071 0x1bec1b84aed8ce6 0x2bc619482c295df 0x2bce17b82f30705) (w 0xe0a57ac33508dd 0x15343034af79036 0x2bee1a0836095f3 0xd6e1b286dd06b5)) (q (w 0x28ea1b2c72f14a1 0x1dca57ec9cb020a 0x1c043b64aff8d2e 0x2c0e08281789603) (w 0x1dca3d6c7ad0fad 0x28fa3ebc9cf081a 0x28e2582c9cf020a 0x2162583c9c9020a))) (q (q (w 0xad427287fd10f6 0x2c26397874690b3 0xdc2585c7310e8d 0x1d22586c0fd069e) (w 0xcd42334b0f8cf2 0x2c4e25680169623 0x1dba58ac22d06ed 0x1ea43ff4b17881a)) (q (w 0x2b5c57d47ff856a 0x204c46b88c295af 0x2c6e2ae85689633 0x2b5e1a0871f15ad) (w 0xe4a58ec0590545 0x2c8621f8b1f84ca 0x1dba591c6ef0c35 0x1c8c5484b25882e)))) (q (q (q (w 0x2ca63ad82c2964f 0x2cae267850709a1 0x204a596c2d70585 0x288c00b4b2f91ae) (w 0x2cc634e87729447 0x1642599c885102d 0x2cde37a8b35895a 0x24ba59cc25f0725)) (q (w 0x1d2c55a8b3b8f16 0x11f45894b3d9256 0x2cfe34687729627 0x2b92462c8c71189) (w 0x236c4494b418ba6 0xe625a2c8891687 0x16c25a3c6f90e0e 0xcfc1cc4b498eb2))) (q (q (w 0x1ff63fe82b49697 0x2d3633382690549 0x1b2a5a7c5290d81 0xcd43694b518a1a) (w 0x1a7c19586d496a7 0xe143d5881c96ab 0x1c3c57d83411026 0x4cc00b47ab8e3e)) (q (w 0x165c2bd4b57827a 0x19dc19a82a496b3 0x28ac5ab89e896b7 0x7e4209846e96af) (w 0x2d7e396874296bb 0x2d8648d83bd1379 0x17825b1c4250705 0x1ebc4354b658b56)))))) (q (q (q (q (q (w 0x18b25b3c8250b06 0x231c40f4b69891e 0x22fc3ce481f91ba 0x2db600487f916d7) (w 0x18a431682e10d55 0x101420a82c296df 0x245b5885696e3 0xd041ae4b6b89ca)) (q (w 0x2dd61a5837296e7 0x15e639185c10af1 0xe0a5bbc6a30c51 0x2dee3928b798682) (w 0x101e20384190585 0xb0a20cc7a90f4d 0xdcc1b8844305ba 0x1c223d3c34b0736))) (q (q (w 0x221443447a986a2 0xa0a5bec82310d3 0xd441614b7f8442 0x2dee2128b7a9703) (w 0x11aa5c1c43908d1 0xb6c3654b8587ce 0x1cac5554b878da6 0x1b2c5c386ac9557)) (q (w 0x2e2e5be83869713 0x1f425c6c7831519 0x1e0c51f47d18f5e 0x1e7c3ce8008971f) (w 0x1e7e3d88af68f3b 0x119a57bc069120d 0x1ab25c8c30505fe 0x2e4e36686d30a12)))) (q (q (q (w 0xe5a5cac06902c5 0xdba5c0c26d1702 0x1ebc3f94b978696 0x20963d788248fe7) (w 0x20625ccc2630585 0xccc23247af8f5e 0x2db65b682b49033 0xe0a3fcc7f90569)) (q (w 0x215c2724b9b8dde 0x2e761ff82c290af 0x1f2a5cfc1910b61 0x1fb2409c81311ae) (w 0xb741b84ba18eae 0x2d8e3928b629747 0x18aa5d2c33f06e9 0x4741c44ba78d4a))) (q (q (w 0x78449d4ba98e4a 0x1e5c0044bab83ce 0x10cc5d447978f32 0x2ea643188108f33) (w 0x15fa3f7c8b50fdd 0x4941a08bad9716 0x7cc2324baf8e56 0x2ece1a883e49763)) (q (w 0xe061c486e50701 0xe264f883ab13b1 0x2a325dac11f12b5 0xb8c20d4bb78f16) (w 0x2eee40983609773 0x18b25dec341070d 0x3b40b24bbf892e 0x1ec440d83869783))))) (q (q (q (q (w 0x1f3c599835e8f63 0x15ba5e1c6d71667 0x17044d94bc5892e 0xd4c3844bc79342) (w 0x236c3f54bc98ac2 0x2eb25e6c81b1797 0xf143a44bad8e56 0x2f462ae858e979f)) (q (w 0xf861f183e10e11 0x17442728acf10e9 0x2d618380b4959f 0xf145e9c08502f9) (w 0xe2c5be857e97ab 0x10245ce4bd78e56 0x2f6656a835e973b 0xa0a5edc4830add))) (q (q (w 0x15742b54bdd8fe6 0x206c46d888897bf 0x1bbc30b481b8c2a 0x2f5a5f1c36117c3) (w 0x1d225ebc433025a 0xc1c05b4be58786 0x2fa633989c897cf 0x2fae2bf86ed0c6d)) (q (w 0x11b423483231739 0x2fbe069811097db 0x1db438082d706dd 0x2a40634bf185b6) (w 0x60c0c2885897e7 0x34005815297eb 0x2fe62eb858a97ef 0x2fee2b185d30b15)))) (q (q (q (w 0x51c5fec5650b21 0x51c5114bff8e6e 0x10345418b9c9803 0x100420782c29807) (w 0x103e46988428803 0xd34421c24506dd 0x1641cc4c058572 0xdc1224c0780ae)) (q (w 0x302e33287489813 0xe5c606c30504e9 0x5ea607c707168e 0x301c6064c11809a) (w 0x5042c88399072e 0x1dfc375838a981b 0x231c45a88dd1042 0x100244bc8971132))) (q (q (w 0x231e236846f087a 0xc9416184011705 0x181a46ec8c7065e 0x225c31c4b838a86) (w 0x30563398a7a9827 0x1db2447c885111d 0x2a844ac4c178d1a 0x2afa550c9bb138e)) (q (w 0x3066234846f065e 0x181244cc8b51131 0x17643024c1b8a7e 0x14fc2eb8604983b) (w 0x30862e98600983f 0x28e2449cbcb1125 0x26c5b64bcb8ce6 0x6ec0c181810132))))))) (q (q (q (q (q (q (w 0x25c2611c1d1036e 0x30965278a930b9e 0x5da446c8b51119 0x1d2a613c17b0052) (w 0xbfc2364c298cbe 0x10245ce8abf1857 0x11bc1968abe985b 0x2a41884c2f88d2)) (q (w 0x30b455f83231863 0x30b66178409173a 0xb0a619c70106e1 0x11bc21c843d065e) (w 0x9b41ca4c3588d2 0x30e621c82c2986f 0x30ee104832d018d 0x2a0a61ec6970ed9))) (q (q (w 0x1e0451e4c3f8eda 0x2cb61808b2c9883 0x2cb2621c04f0c91 0x11bc1b88377069a) (w 0x311e082856a988b 0xdba624c44908c9 0x1c141b94c4b8e0a 0x313e2ae8c46989b)) (q (w 0x3146335854d0da5 0x22629c5110129 0x22c5fa44198832 0x6960e881a5034e) (w 0x16320e8c25314e5 0xc945ce4bf58ba6 0x315e32b8a6698ab 0x11bc236843d1739)))) (q (q (q (w 0x316e5e5874a98b3 0x111a62ec0a3018d 0x8fc1b94c5f87b6 0xe6c182839898c3) (w 0x182c31c4c638696 0x319e39a8c3698cb 0xe6e1cd8c6318bd 0x5525d1cba306e5)) (q (w 0x240262fc00d0016 0x20fc41e4c698632 0x31ae17f8392907b 0xe6a636c60b0c75) (w 0xd2c1b88c630f4e 0x1e9e24782448737 0x186a637c3730ad6 0x19842684b45968a))) (q (q (w 0x223c3e74c718a9a 0x7dc55f846c911f 0x104420182c298e7 0xadc15e841c98eb) (w 0x10f4635846c98ef 0x31e621f839298d7 0x2c9a3efc83f0fbd 0x12bc6384b278e3a)) (q (w 0x31f63c48a8c98f7 0x1a7c34b8c0906e5 0x2b142b78aa70e0e 0x189c3544c09820a) (w 0x1c1c28683731746 0x414562856f154e 0x189c3428aa68c4f 0x30d2313cc09020a))))) (q (q (q (q (w 0x11ba604cc5918aa 0x18ba62ac409065e 0x1db262cc76b0dfa 0xdc462287010d0a) (w 0x552622c40d08d2 0x9120aac34b069e 0x2f9a63fc02f05be 0x14c05a4be780a6)) (q (w 0x1d7e345875e816b 0x1afa360c6870d81 0x11f425b46bf8d0e 0x183e240860e896f) (w 0x1aa224cc47b0931 0x1a1435546a98d0a 0x1ab634286ac8d57 0x1d0a5a7c687169d))) (q (q (w 0x19f434a4c818e5e 0x976109825c8d2b 0x128212dc21304b5 0x11d425144a188ea) (w 0x8a610882288947 0x121a35bc67f0d6d 0x19fc35a448788e6 0x2bee3878afa8d6b)) (q (w 0x2d32590c1491641 0x1cb46054b4d80ee 0x2b3639d8acc9817 0x2fc256bc70f15ad) (w 0x1cd45c04bf1882a 0x30be0f98c2e9703 0x303a44bc725112d 0x7cc6164c0f8df2)))) (q (q (q (w 0x304e3948c12985b 0x8aa053c013014d 0x1e94004422b8422 0x1e6e3cd80088f4b) (w 0xad2004c7a10011 0x1fdc15a47a18fea 0xad63fd82b48feb 0xb523fbc80105a9)) (q (w 0x201417e42d59006 0x1fee41383d885fb 0x13921ecc82907b1 0x2154272480190a6) (w 0x139642d84e49007 0x1692402c86d0b49 0x21c42d2482790de 0x20a645c86f28b4b))) (q (q (w 0x1bca429c8bd0de5 0x234434146f39176 0x1f6e46d87da8d07 0x1fda402c8db1009) (w 0x235c3fd47f791ae 0x209e46b88268ff7 0x1f0a414c8d71051 0x22d417e47c3916a)) (q (w 0x1f3e44287ce85fb 0x1f623eec8850fb9 0x20fc3e247d9907e 0xb5641f82d48f8b) (w 0x1f8a3dbc8cf0f6d 0x233c45547e3919e 0x1e8646787a0907f 0x2282400c8cf1001)))))) (q (q (q (q (q (w 0x234c3cd485591a6 0x1fd646987f48f37 0x1a0a401c8d31005 0x22fc3f3468391a6) (w 0x211645f88448fcf 0x211a427c8bf109d 0x22c440648479162 0x264588008901b)) (q (w 0x1efa15ac8b10569 0x21ec42447bf90f6 0x1e9643d87a49093 0x20b23e0c8370f81) (w 0x20dc407482d906e 0x20de50d8016901f 0x5a277c4ef002d 0x11ec00b447f88fe))) (q (q (w 0x216e4bf801688f7 0x5a238c471002d 0x120400b447d88fa 0x13a627480168903) (w 0x5a27ac4f5002d 0x284c00b486d933a 0x21c6503801690df 0x5a43dc9ed002d)) (q (w 0x28ac00b4885944e 0x22ae50f80169143 0x5a458ca0b002d 0x246400b48b593aa) (w 0x22ee50780169173 0x5a45ec9bb002d 0x24fc00b48bf91e6 0x5600a84f8802f)))) (q (q (q (w 0x13e2007c00f09f1 0xe9c59040138026 0x233e5c0839289f3 0x29a468c7371819) (w 0x8845f140a78016 0x2aac575845091a7 0x88430f48d78846 0x884591835c91b7)) (q (w 0x246603a8c7a91e7 0x15bc2b0849108fd 0xd0c5b6493f8ad2 0xd7c10f897f868a) (w 0x123c269499d86b6 0x23ca4ddc54d0cd6 0x23ce38a8b2f0eae 0x3c00980151445))) (q (q (w 0x124c26949d594fe 0x288a4f6c66b0a9a 0x1922503c13d0266 0x20941c24a0b8e6a) (w 0x1aa4171876e941f 0x15bc28686ff1427 0x2aaa50dcaa70ad2 0x2c641af4a1f8866)) (q (w 0x8d41a78372944f 0x2bae241856a9457 0x2c862a6867709a1 0xdca591c70d1461) (w 0x1e245494b818466 0x19445384be38f1e 0x284e509876a981b 0x320e385870d14d5))))) (q (q (q (q (w 0x15bc562856108f5 0x1c3438789c2990b 0x235e1f888d6990f 0x32261a08bd91555) (w 0x223430b4c8b8846 0xcb461c4c8d902a 0x323e23784690646 0xc8c648c43d08d9)) (q (w 0x302649cc8f18ea 0xdba64ac3010616 0x30141a68c978066 0x2fc418082c3180b) (w 0x3266622846f08d2 0x1dba64dcbe10709 0xb6c5944c9d8dea 0x2db2594c7730ede))) (q (q (w 0x326264fc24f04aa 0xb841224c99881a 0x1c041b783710066 0xa0a650c7730ede) (w 0x2e5c1ca82190496 0x30141b84ca38696 0xc8c1614c05869a 0x45c3ce4323865a)) (q (w 0x329637f8590865b 0x2daa653c25318c9 0x8441414b6b822e 0x51406f4ca98426) (w 0x6341a78cab8aca 0xe7c65140f981f2 0x48420c418d8e6e 0x45c1a483849947)))) (q (q (q (w 0x53421f8396995b 0x32be39b834b073e 0x32c64f4843f12e5 0x32ce4a981fd120d) (w 0xe1265ac39f172d 0x1d6c3b74cb78de2 0x32ee051847a9973 0x25265ec0090f8d)) (q (w 0x3f423d450f8a1e 0x88c2434cbf895a 0x330638686150c2e 0x7a647781e91275) (w 0x1574661c10b0ad1 0x331e086887a998b 0x332608b80e302bd 0x11c2665c2530c75))) (q (q (w 0x2752666c0fd021a 0x163c667c5df0bba 0x15745718737029a 0x334e07187a499a3) (w 0x3c009801510f5 0x335e128838699ab 0x2a1c00780131141 0x24403d80c899b3)) (q (w 0x336e0388c5c8123 0x32266ec39f08c9 0xe7c1cb453d8a7a 0x337621f8cdc99bf) (w 0x3386030811b02c5 0x84410b8617130d 0xcb6090832c99c7 0xe12672c14f1141)))))))) (q (q (q (q (q (q (q (w 0x52c5724ce7823a 0x124407e8a2319d3 0x33ae2ae85670ad2 0x33240b180e91945) (w 0x1f7c0db4ca382ca 0x3040e081aa9993 0x10dc15a88328383 0x3842b44ced87a6)) (q (w 0x33c620f846a99df 0x33ce2ae8cc31275 0x288a59ac14b1669 0x288a66dc09119b6) (w 0x300267ac1450296 0xacc18d4c01829e 0x3840b242ad855a 0x58c02282848567))) (q (q (w 0x33de3f987d100c2 0x202267cccaf12e1 0x33ee18d869510aa 0x1a5267ec2cd09fa) (w 0x13f467fc801113e 0xa12680c67d059a 0x121c1748d0380ce 0x229c40788490636)) (q (w 0x184c28186951152 0x19f467f4613859a 0x33fe6628960901f 0x203a259c4b30025) (w 0x1e84403480f859a 0x8c30f4d058636 0x14dc400885c9a0f 0x200c23c8cc09003)))) (q (q (q (w 0x200e29b885f081e 0x187c377827b0705 0x1d5c46688250c2a 0x12ac2c5485d9186) (w 0xb3434a4d098e66 0x121c20c884a9a17 0x343e23980231a1b 0x34461a5839f06e1)) (q (w 0x344e2ae8cc312a5 0x28fc51489931946 0x3302651c6951152 0x215468588030d02) (w 0x345629b885f081e 0xe1a618c4451861 0x1f44412816304fe 0x346601181649a2f))) (q (q (w 0x1e6c11180670c3e 0x345c68dc1170242 0x342c6718cc10dde 0x217c270840f10aa) (w 0x1f4438685371a2a 0x1c7c4618757119a 0x21e440682ac90bf 0x2142156c5d1159e)) (q (w 0x51c4424acf8832 0xba41c04d15829e 0xbac1c14d1d85d6 0x84c10882849a3f) (w 0x32f665e80f29a43 0x348e53b873317a1 0x18ea657ccaf12e5 0x32bc5014047808e))))) (q (q (q (q (w 0xba46324caf93d2 0x48468b4d2585de 0x341440483470f36 0x22344644d278636) (w 0x182c39f86171a53 0xdda695c70d0e36 0x34aa696c39f1806 0x13646328d0b04f6)) (q (w 0x2d0c69285d10d6e 0x1c6c386873f1182 0x88c242861a9a5f 0x174443b82ad0f3a) (w 0x1216685885c855b 0x1bbc156847309ae 0x32b41c083830242 0x203418d82eb05d2))) (q (q (w 0x174443a887910aa 0x230c3ab88cd104a 0x345c6858d1a855b 0x3414404834710aa) (w 0x1384406c7d10636 0x342c660487789b2 0x88c20c884b1152 0x185c309861a9983)) (q (w 0x4843778cc10c27 0xba465683810706 0x23343f9882505d6 0x1c7c39f88c30eae) (w 0x138c43b4cc18e1a 0xab427084d91982 0x1cfc4618757119a 0x1212156c70d0e3e)))) (q (q (q (w 0x59420c8d0f1152 0x32b43e882810446 0x1bbc30988cd104a 0xba41c083830242) (w 0x136c26f880d05d6 0x1fcc3ab82ad09aa 0x1cfc46688c3104a 0x264c3868caf0e3e)) (q (w 0x12164258486855b 0x343226fc0671a31 0x3432271c4df09b2 0x21f427185d109aa) (w 0x345c08b84df0832 0x185c30f86ef08f2 0x230c3e88cf70eae 0x32bc38f873f119a))) (q (q (w 0x1c3415682cd058e 0x33420c42ad9326 0xa04111816502c6 0x203626f848689c7) (w 0x21de206840b12a1 0x28fa43ec40d1a21 0xb843eb4cc19a46 0x21f41b78033048a)) (q (w 0xd2c1cf8a93081a 0x9e4501835713d2 0x1bbc14086129a33 0x1fcc68b875702c6) (w 0x1cfc46688c30fa2 0xab468c871f023a 0x1e1c2f9870d0b3a 0x11a156c7930f1a)))))) (q (q (q (q (q (w 0x28405d4047808a 0x21e43cd87a3003e 0x34bc660461390ea 0x16ec3ce88a3115e) (w 0x1cfc46687c50c26 0x21d618a870d0e3e 0x1a5405087c11151 0x8c00f861f0176)) (q (w 0x174426c88750446 0x1f1418a83170c26 0x1cfc4618757119a 0x185200fc70d0e3e) (w 0x11cc23c84d71946 0x147c6538cc08ba3 0x48408b85d1003e 0x2d0c0b181650226))) (q (q (w 0x230c46087d10eae 0x32bc38f873f119a 0x1a42dd89930e1a 0x1f44466401f862e) (w 0x184e39f81630a3f 0x7c68c871f023a 0x17cc2f882ad00d2 0x1e343c9870d0b3a)) (q (w 0x33fc498401f8f0e 0x17c66898a3e855b 0x33f430b47c183c2 0x345c68e82810dde) (w 0x1f163e8882502c6 0x342a43ac4fb090d 0x21d430f887989fa 0x1e7420c88a31096)))) (q (q (q (w 0x136c26b885e9983 0x19c1408cc110bf 0x1c7c39f88c30eae 0x1e345494cff8e1a) (w 0xe0a68cc7871a27 0x202c18d82eb174a 0xb1c13d82230f3a 0x13ec6874ba58432)) (q (w 0xa141748cfd0c3e 0x280c68c840d174a 0x45c09087f3104a 0x1e1c46187570f8a) (w 0x59407087930f1a 0x1c7c39f88cd0fa2 0x33fc42f870d0b3a 0x1f043e281170242))) (q (q (w 0x233446187570f0e 0x1e4c3c6871f0e7e 0x338a42fc59d0e1a 0x217c157c2af19fa) (w 0x230c3ab878d0f26 0x1c342ce871f0e7e 0x2e96305861490bf 0x13943fc83d7104d)) (q (w 0x1b9c37686810f3a 0x217430a822309c6 0x343c2e88ca30c3e 0x5946908121022e) (w 0xc54299853502c6 0x17e442f8069062e 0x1fcc3ab88830f82 0x233446188cb0fa2))))) (q (q (q (q (w 0x1674657871f0e7e 0x1e1c3c687930e1a 0x21763ce88a28ba3 0xa0466084790c2d) (w 0x57c0b2811500ce 0xb1c660485f99c2 0x1c343ce880b0636 0x33061118d069947)) (q (w 0x1a0427d88051001 0x145c30b861f0dce 0x4540b181b50502 0x338465180d1019e) (w 0x1c3467e885f1982 0x135c270880281a3 0x33f406884db142e 0x1e5c2718d0281a3))) (q (q (w 0xdd226bc89f1152 0x34b450089fb16e2 0x13864f484db8696 0x3840ac82850432) (w 0x45426b887910be 0xba41768a290376 0xabc06882e705d6 0x1d5c4418ce10bf2)) (q (w 0x232c3e887f30fbe 0x1cfc46688c31182 0x3460ed870d0b3a 0x58c157c1150f35) (w 0x186c14082230dcf 0x202442a8d0b0a06 0x21fc3ab82cd0636 0x200644387d119c2)))) (q (q (q (w 0xc6c0b182af1011 0x185c16382810446 0x338443f87571002 0x1382157c8870fa2) (w 0x864140816501c2 0x1f4468585030c36 0x138643f8757110e 0xa04159c2b309b5)) (q (w 0x135c27086170432 0xba417681bb022a 0x1fcc15782e705d6 0x338443f87570fbe) (w 0x28a44c988870fa2 0x138667086e6855f 0x2e5a207c40f10e9 0x27e4373c39f081a))) (q (q (w 0x103c40448019502 0x185416382230636 0x138a207ccfd0c2e 0x46c3ce44e399c2) (w 0x1f243ed81bb022a 0x228c454822309c6 0x46c033879c89c7 0x1fbc0dd8285022a)) (q (w 0x20343e487cd0fb6 0x228c42484e30c36 0x138e27e8879114e 0x27ba27ec6e71525) (w 0x69c27e880399e6 0x1ed4415808f07f6 0x46c26d879d01c2 0x1f543ed81bb022a))))))) (q (q (q (q (q (q (w 0x13ec15987cb0f92 0x185410c82810446 0xba417684e30c2e 0xb9c15882a905d6) (w 0x17e41ab8a29081e 0xc6a207c1db055e 0xacc27082e71012 0x86416382810446)) (q (w 0x136e28b809e8567 0xc6c15584350376 0x138641887bb1016 0x20cc18d82ab0869) (w 0x27c3db87a3100e 0x33c0db81b50a2e 0x57c03384e10f3a 0x14da270cce102c6))) (q (q (w 0x6e226cc4dd09b2 0x69c26c818909b6 0xb24142843502b2 0xc6c12e82ab0596) (w 0x1f4c40588610fd2 0x1e743d288310f76 0xe7c50142cb822a 0xa14125831b8732)) (q (w 0x138408982cb00ce 0xb2e67089e90696 0x6240d384ff011d 0x20ac43083fb09b2) (w 0x4543ce87b50fa6 0x6ec0dc806702b2 0xbac17482ed050a 0xacc16582b10552)))) (q (q (q (w 0x1f6467089e906ae 0x22443e887f30fbe 0x76c15785f9081e 0x1c6c4c989e91452) (w 0x167406887170dc2 0x13f4501408f8e1a 0x9743d287e881a3 0x86430d828509be)) (q (w 0x1b8438d89e901a2 0x58c514873f022a 0x1fcc3ab88c519c2 0x221c43f88810fa2) (w 0xd2c18d41598e1a 0x138c0d985a48313 0x185c51481b39a02 0x1cfc36f86e10dc6))) (q (q (w 0x1fbc3f987571192 0x62412582850fda 0x58c08980d10432 0xaa64f487370e1a) (w 0xf5c15a88330869 0x21d20dac1bb036a 0x6cc3cb86151082 0x20040da81150236)) (q (w 0x27a410c827b0446 0x16940c387a08367 0x19f443c8d01113e 0x1b8437181b30c2e) (w 0x232c514873f0dbe 0x1f3c3e887570fb6 0x14cc15487cb0f92 0x16740ac85f90172))))) (q (q (q (q (w 0xc5c03481db0e1a 0x23e4c9808f062a 0x58c2fc80690f89 0x232c3e887571106) (w 0x47439f88cd1186 0x17440ed808f0e3e 0x1e4c3c68787003e 0x187a00fc70d0b3a)) (q (w 0x33ea047c5010a0a 0x2dac68b40b9859a 0x187c377868109be 0x23c4078ce30c2e) (w 0x2afa0acc7d119ee 0x1c043b741878d3e 0x9ee20681b386ea 0x19f468587ff1151))) (q (q (w 0x3ce2d980f28553 0x1852157cb1b1479 0x1e1c3e042b18dde 0x34606889e88567) (w 0xad617582ed0375 0x3cc27285b71979 0x48420c80090f8e 0x1f440b18165022e)) (q (w 0x167438f873f119a 0x280c13d8a9281e7 0x23343e8816501c2 0xa04068871f0e7e) (w 0x486386859d0432 0x16cc40188771a21 0x26412e82848503 0x6d405c87e300d2)))) (q (q (q (w 0xb3468582b5113e 0x1b8438d8617195e 0x1fbc465808f0e7e 0x1f343e787570fb6) (w 0x2a1438687cb0f92 0x280c43e8cf88133 0x21f458d89ee8173 0x2640af80e1055e)) (q (w 0x343204cc9e90b3a 0x3384370861b09be 0x232405c808f0e7e 0x1fbc07080cd0eae) (w 0x167414281650fda 0x32c466f40b98e1a 0x6d61a587371406 0xdac12eccb308dd))) (q (q (w 0x16cc140880310ee 0x21dc1cf825c8503 0xa0427285b71006 0x2e403380690832) (w 0x6d46708115150a 0x342a05cc59d0226 0x186c30b84df10ba 0x1d5c464873f0dc2)) (q (w 0x97638687ed0fde 0x2a3448385510185 0x974142805d00d2 0x2e428a84d517ce) (w 0x92c189859d19c2 0x6c439b80d10312 0x27a408981b5022a 0x185c4518d0a8173)))))) (q (q (q (q (q (w 0x1cfc03386e10f3a 0x1fbc465808f050a 0x1f2c3e687cf0eae 0x6d408a80b90236) (w 0x34463f81890496 0x27a439b80990226 0x484386859d04f2 0x343c30d40998bda)) (q (w 0x345c0af86ef0692 0x2e60478cf70fa2 0x22a41ec882d07f9 0x16841668d0b0552) (w 0x56466080e90b46 0x59404788c501e6 0xdf41bf82e90fa2 0x1d5c05c87f3050a))) (q (q (w 0x1c7c39f88cd1186 0x187a068c59d0e1a 0x1e744518d0b1a1e 0x2e408b808f19ee) (w 0x16e2079c7d102ca 0x33040748d0b10e6 0x59406884dd01e6 0x23c3e88a8506ae)) (q (w 0x1cfc46688c30eae 0x34638f870d0b3a 0xbac21b82ab1a4d 0x342c30b86ef0706) (w 0x9fc00484d71066 0x474068806700d2 0x1d5c04780b9022e 0x20943e887f319ee)))) (q (q (q (w 0x1c7c39f88cd1186 0x167415981210132 0x7c3c38a850e1a 0x263c389931452) (w 0x7e38d860b008d 0x2204cc71b18d9 0xd2c66f40098f26 0x34601b847a8173)) (q (w 0x22079cb1b13ad 0x1e1c53640098f1a 0x860108284822b 0x3c00a801310dd) (w 0x260048114822f 0x46e11180670511 0x1642090c71b18c9 0x2abc2b48567197e))) (q (q (w 0x27bc4e8855d0e6e 0x62639b80b882b3 0x22d434f8759014d 0x3f457187730ede) (w 0x15442ae840d021a 0x275c4f380f30672 0x6244f089e311da 0x12445ef418982b2)) (q (w 0x21f443d89ef036b 0x3cc157814f028e 0x97666389ee81e7 0x28f4140c10d1109) (w 0x1fbc206818c8553 0x27a40a7825d0552 0x34c0af87cd0f0e 0x62408980f301c2))))) (q (q (q (q (w 0x6262ce805d00d2 0x53c0a3825d01e5 0x280a079c9d102b2 0x1fbc143418d8f0e) (w 0xaae3c385f084bb 0xb843c387d71525 0x34445cb8033048a 0xd5c0c4843d1806)) (q (w 0x21c20c4c39f04f2 0x3172159c0f90146 0x25c42a8833903e6 0x103454589050552) (w 0xad63c38a3e8553 0x31a165c0e11635 0x154419c80910566 0x2466628a3911ea))) (q (q (w 0x159c06380fd1975 0xce42ae8aaf0ad2 0x253447289410aa2 0x1ec43840918122) (w 0x331407c88f500e2 0x15a407e80168567 0x250403d80710aba 0xab404882b311ca)) (q (w 0x177c2ee8012802f 0x11ec256814b0b1a 0x15a42b380fd0912 0x15743c989fb155e) (w 0x44c08e81588123 0x1e3438f80f282b3 0x57c3e788cb0e7e 0x25742b480e102b2)))) (q (q (q (w 0x1c342ce80910f26 0x1e4c4f740918aba 0x27ec66a40918122 0x254408582ae81e7) (w 0xab610c861e82b3 0x2a4c3b78b371141 0x112c0c489e8855f 0xaba0c4c7870f1a)) (q (w 0x44c08e82a90aba 0x1cfc46687d102be 0x17403481890e3e 0x3f408680e10b3a) (w 0x6263c687871636 0x86438f84fd13d1 0x1fbc46582890e7e 0x6240b287cd0f9e))) (q (q (w 0x1e343c38b1b01c2 0xad40cf870d0b3a 0x2604880090556 0x2463c9878d1401) (w 0x7840e680171005 0x240f281db03ce 0x5e08e83868013 0x62639f88991191)) (q (w 0x452154c01508f9 0x61c36a40098012 0x195c08a418788d6 0x9b432240098012) (w 0x4c45842ab8d76 0xabe5248015001e 0xace1cf843d08cd 0xbb61cf843f08cd))))))))) (q (q (q (q (q (q (q (q (w 0x2418dc78714a1 0xdf605b80c28013 0xd3c07e8ba318dd 0x53c2c8437f955e) (w 0x15a21ebc737095a 0xf5c51183d981fa 0xa121fdc55d155e 0x1ee404f43fd8496)) (q (w 0x27941fd8a3a813f 0x33d4667858c87f7 0x10d63c58a90881f 0x135e00484d593fe) (w 0x329a0e8c64d03a1 0x2e8414244d98e52 0x136e30582530c36 0x1376205810b1a21))) (q (q (w 0x137e19c81f308d5 0x61a270cceb1475 0x61e19c855103e6 0x2a442e284e112dd) (w 0x138e0048a4d0b76 0x194c653851b0c75 0x13ee12987290c16 0xd1c1a4842f16d9)) (q (w 0x13f608e80170702 0x87414182cd0c2d 0x1d5c00b84fd0dba 0x227444a88250fe6) (w 0x13fe244856a89fb 0x3422280c0091521 0x29c51145058aba 0x1dbc34f80fd0eb2)))) (q (q (q (w 0x330c53f87730ad2 0x1e0c547840d15c6 0xce402e855d155e 0x2a2403489030aa2) (w 0x135c2808a4d1476 0x141451d45178012 0x1e6228dc65314e6 0xb0a299c163152e)) (q (w 0x1d6c32486430612 0x1dcc3b7869f0dfa 0x14ce08e85328a6f 0x10c0678acf0941) (w 0x5740dd81b70446 0x1f3c3ee82850c76 0x208c35887ef1132 0x94c3cc8c131042))) (q (q (w 0x10cc08e8a730c16 0x138451d896f0a0a 0x1c945268a21131e 0x29a41fd85170a36) (w 0x14042718009149a 0x138625584d0819f 0x1abc3bf451b8cc2 0xe1432586eb0b43)) (q (w 0x14cc54a88d90496 0x58c4b787c90866 0x2abc2c8811319ea 0x12ac39987250aba) (w 0x14ec2a289d48b47 0x19842d18a3a8b4b 0x16ce3c18a8e8b47 0x28ec2dbc55d15c5))))) (q (q (q (q (w 0x94c299896f199e 0xfec28b85a314e6 0x293454484e3019e 0x333a28bc5010012) (w 0x1e6a2d1c55d15c6 0x6dc426894f0302 0x18ec3ee84a11986 0x1e6427e882309f6)) (q (w 0x94c2d1896f0866 0x146c53986530c16 0x1a40ad89030aa2 0x263c02e806700c2) (w 0x15743928a2114fa 0x14da0adca4d1476 0x12ac3c18a8f081a 0x13f653f87330cc2))) (q (q (w 0x38c0c1804316d9 0x6dc0dd8223043a 0x1f74142863b02ba 0x1acc3f788990f9e) (w 0x1e6460988211046 0x253c4b78433023a 0x94c5718cc3199e 0x13f453986530c16)) (q (w 0x145c51d855d02b6 0x140406783fb0e4a 0x29f44c784d709c6 0x2a245268a691442) (w 0x154466d40cf8012 0x25bc48180f90672 0x76c0f2894f13fe 0x33c0e681e103ce)))) (q (q (q (w 0x260048a4d1512 0x1db2067c75b0ed9 0xb0c5b880f98d3e 0xfee00980d082b7) (w 0xe0226bc8251139 0x1faa271c163152e 0x2e8430d44fd8f3e 0x140610882171a42)) (q (w 0x145e543801519b1 0x5722d1c65f0e85 0x174641185b98f9e 0x2e722f6c3690edd) (w 0x30bc6168bed061a 0xedc58445f183e6 0xcbc19282c28d03 0x129425682a88dbf))) (q (q (w 0x1b863948cca8553 0x29ec00a80131155 0x1e7e07e847c8dc7 0x134a3d1c55d155d) (w 0x126426747b5891a 0xc2413947b79656 0x183a3dcc6490c86 0xb426447bb8d12)) (q (w 0x126426447c189a2 0x1f5e07e856a8f8b 0x284a3eccc9706e1 0x2f2c3a147e395c6) (w 0x12342a384ca9003 0xf9c60b448d80f6 0x19cc5db89fc8a8f 0x200e004872f0e86)))))) (q (q (q (q (q (w 0x1d1a402c56508fd 0x1cbc4018807876e 0x111461b48038012 0x202e3398a4a9013) (w 0x20363b783690ad1 0x1d0c3a586f50df2 0xd961b28742901f 0x200c4f880090f16)) (q (w 0x202e40180091016 0x2440583b70e95 0x20ae08e89629017 0x292c00486731015) (w 0x108c1c240099006 0x8641504803823a 0xcb412c83869017 0xcb63fe87f90f4a))) (q (q (w 0xcb2416c25f0729 0x9c04a432d8e52 0x1812013c0c5018e 0x20c62ed80c58a72) (w 0x12da05bc051016d 0x12ac5ff48338a4e 0x1fc080817c9083 0x217e34b876a90bb)) (q (w 0x10fc6358c7508d1 0x1b7c64848618272 0x21ce61a840318ea 0x2b823b3c68f0ecd) (w 0x13462148758276 0x21fe34c86d490f3 0x1642440c26b0725 0x11fa443c141168e)))) (q (q (q (w 0x1894122489f80ea 0x12c0be4625806e 0x12443d348a382ee 0x229e626862c8f4f) (w 0xdcc458cba30489 0x29262af856c918b 0x18aa54bca9b0729 0x218c2be4a9b8c1a)) (q (w 0x2b863348744959f 0x15ba59bc55d0b21 0x15413a4b478f4e 0x1a5c55b8ae096d7) (w 0x2b4e569863a9743 0x18925f3c55d0acd 0xbc0604c179746 0x30be2478566985b))) (q (q (w 0x2faa5a3cb4706e5 0x2cb25f5c8631686 0xbfc13a4c378872 0x2e5a62ec3931887) (w 0x153436a4b97986e 0x31ae1048c92986f 0x175c636c5390bf9 0x324e2a6860498df)) (q (w 0x325e10982150705 0x30e2651c1250afd 0x2bd2159c4670566 0x2a544604af58766) (w 0x329e30687089873 0x2812657c4910acd 0xd3c0684cb38ad2 0x57a65dc37706e2))))) (q (q (q (q (w 0x79c0af4cbd81d6 0x33062a68a1c997f 0x32bc2b480d508e1 0x28a2663ca050b5a) (w 0x230439f4cd58f0e 0x12442b74cd990c6 0x16ac5684cdb8212 0x154c3014cdf943a)) (q (w 0x338e3c78a2099c3 0x2ab623b84751559 0x21aa675c4a70c85 0x175c0624cc99992) (w 0x11d46648582818b 0x338c5124cc988ee 0x54007847099c7 0x186a67ac53f19e7))) (q (q (w 0x311a67bc73f1a52 0x33e61b88cbb0e0e 0x164267dc07f02f9 0x123c2b54cfd8e66) (w 0x3406170824099ff 0x5e2681c4130ee5 0x1ccc56f4d07810a 0x11e423a8cca95bf)) (q (w 0x345e209876e9997 0x33d268dccd51419 0xecc1bb4cf58a92 0x1e045144d23846a) (w 0x2812694ca251a4f 0x12ac2674d2d8212 0x349c3b78a249a5f 0x34b40cd83df07c6)))) (q (q (q (w 0x331c06a847101aa 0x349e552876e87c7 0x1f121f1c3e3127d 0x153434e87c58f82) (w 0xf8c5024d2d986e 0x34c6208876c87c7 0x1dba699c3e70edd 0x4242384d3587be)) (q (w 0x283c4354d3781aa 0x37406a8cb2941f 0x34e62ae8cae9967 0xf7c0cd8d37127d) (w 0x11c465786ff0ede 0x2c3e1e28b0e9a6f 0x18725eecbdd1121 0x1c945144d3b8eae))) (q (q (w 0x11e423b874d116e 0x331c69b8a048e9b 0x34f61db87d89a6f 0xd8469fc7af1121) (w 0x11e423982210c3a 0x350e25285909a83 0x351645b881106bd 0x339a6a3cb1b1409)) (q (w 0x20945554d498682 0x35363328b5e9a97 0x34da6a7c65f1439 0x1e0c5144cb39966) (w 0xa8269bca25141a 0x32cc69b4d518626 0x33d650c8cf49a6f 0x28926a9c3c30e95))))))) (q (q (q (q (q (q (w 0x35565148cb30f0a 0x27ac1e18aed1439 0x35561f18a211aaa 0x33222d1c72d0b45) (w 0x2822664c4330b9e 0x4942c14d578956 0x35226acc47708ea 0x17644af8d5b8866)) (q (w 0x21a44128d591412 0xd0438986f310a6 0x1d3c392847908ee 0xedc57646f38b76) (w 0x26e43c289eb1abb 0x17f2379ca1d0de6 0x28943798a1d19ea 0x355448b8cc71966))) (q (q (w 0xf8c51089d31a6e 0x19cc50e43e39452 0x32ce33a8a1c8de7 0x331e2c580570b1d) (w 0x2cd430783e10339 0x16ac008866f0cca 0x28142ae872f198e 0x208a1f0c3e31432)) (q (w 0xf84640460f8fba 0x34de291801287c3 0x28726aac0550b21 0x19943a14d5f8a7e) (w 0x358e1b3862a9ac3 0x15bc37c86210e85 0x15240094d65954e 0x180430385ab0a46)))) (q (q (q (w 0x16ac29185e89acf 0x28a26b4c6010c0e 0x5fc6b481cd1992 0x257c0968a0d0e56) (w 0x6f42fe4cc99412 0x332450e854d0c0e 0x6f64e983e1141a 0x2eba664c6f30e85)) (q (w 0x245c4cd859904a6 0xedc1e183c11372 0x18a25d7c47708ea 0x1e2c4f54d69891e) (w 0x2ebe3a58a29175e 0x274c1f08a090de6 0x6f60de8d4d142a 0xf861a0871306bd))) (q (q (w 0x66a379c0e106bd 0x15a26b5c75b0b5e 0x35be2ae8d6d81fe 0x28826b8c53b09a5) (w 0x15a26b9c1bd19aa 0x337c0cd4d758b5a 0x446b5876f07be 0xf7e6b98a0d07c6)) (q (w 0x34da6bbc1f70c01 0x1dac30386010a1a 0x35d42b4856f0dfe 0x28640fd8a0501fe) (w 0x35cc50683df07c6 0x35e63c48a289a6f 0x195c2968b531335 0x1c3430a80130c9e))))) (q (q (q (q (w 0x2cc43018a110b56 0x11cc50c854d15fe 0x1dcc346820108f2 0x35e44f58a1d0826) (w 0x166c65188650eae 0x11d41ef8d37122e 0x288438f83e308ee 0x35cc50689d3037a)) (q (w 0x165428484b287bf 0x6742ec814b0c06 0x1bd437f875b0b5e 0x104c3b9876f0022) (w 0x65a0ceca190402 0x652259c5ab0bb2 0x12cc6b58d771a6a 0x331a0cec19d0022))) (q (q (w 0x27aa259c6f50dfe 0xf8c0ce85959af2 0x35cc50681bd1442 0xe120cec3df1412) (w 0x18021efc1b70c1e 0x176467445af840e 0x6f40ce8ce28c1f 0x6f61a0835e833b)) (q (w 0x2d4e50c8d671439 0x4466f819703ee 0x35cc506819d13d6 0x8045a9419787c6) (w 0x28340ce89eb032e 0x11fa0cbc3e31ae6 0xac2648561009e 0x26ec2478c2f16d2)))) (q (q (q (w 0x33d20ceca050a9a 0x123c2b743e38026 0x281266fc10516a7 0x19ac0ce8703185e) (w 0x338e1038594833b 0x34d62a68cf58c0e 0x4a69bc56108fd 0x28a25a0c5931682)) (q (w 0x94c44e88250f32 0x193c50a899b1996 0x12c2688c711642 0x12b4307895f1682) (w 0x15a42b38ccd0912 0x2814504854d0aba 0x286469a89170b36 0x332a5a0c9d30e3e))) (q (q (w 0x257a0c4c71f0312 0x328c556891703e2 0x3364556c47708ea 0x266c59084ad1412) (w 0x31ec50a86510312 0x17f2638c70d0e3e 0x165266cc4b70a4e 0x202c30e4d35866a)) (q (w 0x30dc369868d0c82 0x19dc2a6847908e6 0x31c45908d3519b2 0x2ab443287570ae2) (w 0x1c3438f854d0c0e 0x202e32b873e8c83 0x218c46086411336 0x181c386871f155a)))))) (q (q (q (q (q (w 0x1c7c39f46418a9a 0x1e841e882c290cb 0x1b3c3f0832b0642 0xb4435782f50452) (w 0x185431b863b0d1a 0x23043ab8b430c36 0x266c33b88651186 0x146c50a86510312)) (q (w 0x286423a86411412 0x11cc0028a1712fa 0x1c341ab871f08f2 0x15842b440058a9a) (w 0x11c45028ccd0453 0x14016807705a3 0x274c0ce8a111682 0x11c62ae8ade85eb))) (q (q (w 0x328c50281131412 0x245c3e8886302c6 0x33d450a88cd1182 0x266c32b81890e7e) (w 0x11d4002805d05ea 0x2844386871f08ee 0x153430381cd033a 0x355a002c9d31682)) (q (w 0x218c26489171946 0x2854460866119c6 0x266c32b81890e7e 0x1c3438f847708ea) (w 0x20416841898a9a 0x62433b84d300ee 0x274c2a68607000a 0x165a0819d1422)))) (q (q (q (w 0x33a0c4c01319e5 0x28641f140cf8d2e 0x1c7c405419d8a7e 0x62650c818885a3) (w 0x21408283b902f9 0xf8e03f89ec85eb 0x2d22239c56119fd 0x1450e44798ba6)) (q (w 0x174c2eb8188800b 0x2ab45d4835e8c6f 0x28241f380e10c0e 0x11e43b785690a9a) (w 0x28a43c08a250eb2 0xd0438f81970abe 0x144dc870f13a6 0x19dc4cd4479940a))) (q (q (w 0xc9435e8d410da6 0x31d4508819d0312 0x1dbc34686970a1a 0x1b4a320ca190ed6) (w 0x6740c485fd0a5a 0xf9c32787730a1a 0x2044460835f0e7e 0x19043ad874d0dbe)) (q (w 0x28642b4856701c2 0x190638783410e3e 0x257c188824b17ad 0x17f42ed852f08aa) (w 0x62419286bd0c0e 0x282434e8c75033a 0x1bfc2ae876b0ede 0x1e2451289eb0c82))))) (q (q (q (q (w 0x11dc50c84750f02 0x26e423c8a290682 0x287450289d3000a 0x11e6663847c833b) (w 0x2072320c4a70991 0x357c2fe474d9052 0x4b45b38a1e8f43 0x257c5148a090fc3)) (q (w 0x1e842dd85db0bae 0x26e438f847708ea 0x11dc23a87e08f43 0x2e0c0c4480b8e3e) (w 0x143d081f10baa 0x6742cd891713a6 0x257c4058a28833b 0x274c00289b9033a))) (q (q (w 0x141c303419d8b76 0x174c2db81889017 0x143d0819d1412 0x1bfc3b5419d93a6) (w 0x14244f6c56712fb 0x157c5a44a118a0e 0x17f46948a110312 0x140cb87a1033a)) (q (w 0x12ac325400593a6 0x1450241978e66 0x6760f885e8800b 0x17a458481711a8d) (w 0x139c2fe860703e2 0x32cc3a147a189d6 0x4945074a178e5e 0x2ab61a08a0f9ab2)))) (q (q (q (w 0x28245848a17078d 0x28a43928425155a 0x288448b83570896 0x285e2dd89d3000a) (w 0x266c6a480690ba1 0x2c2451483c10e4a 0x1cac55645d1823a 0x17462dd85d11412)) (q (w 0x3ac2e884331451 0x804478895f127a 0x285c4f5820903ee 0x245c2fe8607039a) (w 0x274c0028a210f42 0x7dc58485e88ba3 0x353c50a493d876e 0x266c41088991996))) (q (q (w 0x257c1dd864f1006 0x1cbc2ec8b090e86 0x1c942128a0f1412 0x24f44f58a290b76) (w 0x245c27584e70c0e 0x332c50a48038f42 0x1be43a18d4d0c9e 0x1ef4244899b0ace)) (q (w 0x35644338899140a 0x33223d0c7a1122e 0x1e8450488678e5e 0x17f42dd88030dca) (w 0x28844e985d11372 0x10941c245d1800a 0x1f844af47a18682 0x11d42ea87e19452)))))))) (q (q (q (q (q (q (q (w 0x1f82401c5bb08ee 0x11d440181890bb6 0x18dc50485bb08ee 0xe042128a288313) (w 0x4946ac886b104a 0x266c48b89eb04a6 0x26e41dd83bd076e 0x16ec31b8a090312)) (q (w 0x168c50a85fd0e52 0x1451085d1143a 0x288450e8aed13a6 0xb8c3554005800a) (w 0x1666080048313 0x2b7a23bc3f306b9 0x19cc64045d18aca 0x2ebc3968a148c6f))) (q (q (w 0x1450689d30e86 0x28744338a090ce6 0x200e1db87448fc3 0x1f8451080051a35) (w 0x12ce25985b0800b 0x1b323f0c48f0991 0x148c26548678d7a 0x24f609f858d00ea)) (q (w 0x2f9a4afc1051635 0x158c2c749d3891e 0x28563818628941f 0x285e3168d010c51) (w 0x15342694aad8e06 0x28644398d289683 0x3dc2394a19800a 0x2d9e03a817a9693)))) (q (q (q (w 0x230c39f4ba9827a 0x2f5e39b839c975f 0x81c1d48a191439 0x2bb45104a19800a) (w 0x2882638ca1d19aa 0xea41d889eb0f26 0x2c2a638c00518e2 0x33060028cb38762)) (q (w 0x31c45068a190b29 0xdca2caccc11442 0xd40bc4a19820a 0x13c4434c71805a) (w 0x1792443c737009a 0x41443e4cc189d6 0x332e18c84509993 0x2eba666c08502f5))) (q (q (w 0x8d45ba4baf8eae 0xcd45a64b758742 0x336603d84ca99ab 0x338e4e881251569) (w 0x13243e0850d0931 0x33d6551838699e7 0x4c007801510e1 0x12d44024d1b946e)) (q (w 0x2016399858d0b1e 0x8d4694c34d06dd 0x2bc618e8af09a6b 0x350613183210549) (w 0x12da6a3c7350729 0x13242698529009e 0x1ea639a87a89a93 0xb746a7c0370481))))) (q (q (q (q (w 0x35663158d578c52 0x1a5c57f876b0dfa 0xa9c17f82a29abf 0x2b626b3cb7106da) (w 0x1b5c1c24d6b875e 0x5445c46d78dba 0x22e6493800f0026 0x35ce29c85430025)) (q (w 0xe126bbc70f0e7d 0x4943958d799546 0xb0a6bdc863152a 0x1dbc3b582e307b6) (w 0x29ec00786e29afb 0x32f60e78cbc8dc7 0xe4c02881390165 0xa7205ac0b50752))) (q (q (w 0xd7a6bfc0330052 0x1a9c317497f92fe 0x1ca46b089888d4f 0x26326b0c9790e2e) (w 0x85423b4d818ce6 0x8d44c344778422 0x11de38984769b07 0x36160af851f0e7d)) (q (w 0xe943988d810e91 0x362607e89809b0f 0x216a6c5c1051301 0x25544998149020e) (w 0x41e06981d903be 0x363642d810d1301 0x1642416c43d1059 0x1e244bd4d8f8282)))) (q (q (q (w 0x364e335898c9b23 0x361c6cac781131d 0x2e060868b809b2f 0x25ea6cbcd971325) (w 0xa441594d998f1e 0x262c20686e7045a 0xa461d08d971322 0x264a6cdc787131d)) (q (w 0x81c4864d9d8f0e 0xa144c6806910e6 0x31ac47482110426 0x364c6504d9f9316) (w 0x26441cf840d0522 0x189c4c042919b2e 0x364e3c489928c4f 0x368e6c38da1931e))) (q (q (w 0xa461488da592f6 0x26126d3cd8b1219 0x2e044c04da98f0e 0x3d4080885a9b57) (w 0x147e28f81649b5b 0x36246d5cdab10b5 0xe841a5839904ca 0x8cc01482a29b13)) (q (w 0x36c66c9897a9b5f 0xa8c152836d172e 0xe346d7885b0096 0xa446c3898f1316) (w 0x26425cbc0d30742 0x1546d54db38f1e 0x36240698b97072a 0x26325cbc3a10696)))))) (q (q (q (q (q (w 0xa943c4897b066a 0xe446d7885b0096 0x264c1d0829101a6 0x2e5e6c3898f172e) (w 0x8b44c683350565 0xace1d0898b06da 0xdbc5ce843d1671 0xe841a5898b0566)) (q (w 0x263c4c98d91172e 0x1e244c742b39b0e 0x2e5e3c0899286db 0x25ec43e8d899322) (w 0x263c1598dab9b46 0x36ac4c742b39b0e 0x10f46c84dab9b0e 0x36be21e8db09b23))) (q (q (w 0x53c0a387a310b5 0x263c2cd89831302 0x36bc1ca4db59b0e 0x263c1a5873504da) (w 0x9ac6c64db79b0e 0x361c4c78daf072a 0x36ac63180d30696 0x15f43bb86389b1b)) (q (w 0x1b6c3e488631686 0x85c1098d8502be 0x26326d7c59b0e36 0x41c4bd898b1812) (w 0x3840898daf039a 0x36dc4c486551b56 0x260c4c982b312ea 0x361c4c78d8d0e6e)))) (q (q (q (w 0x41c6c88392820f 0x369c4c98d87131e 0x3f442d41079b56 0x41c1358981021a) (w 0xe7c6d241079b56 0x8ec1614107820e 0x2dc434b80cf0c56 0x263408382911316)) (q (w 0x262432b89870c1a 0x25d46c3898f0caa 0x361c4c78d890566 0x364630d89869b1b) (w 0x26226d2c5d30551 0x84c24d84ab0132 0x13442418b451b4f 0x1c3410b821109a6))) (q (q (w 0xe8c0a08b02968b 0x26142ce890d1302 0x361c4c78b450a9e 0x3482581cd8d0522) (w 0x216c5ff8da71126 0x2c0c02e807100f6 0xacc4ba8d87131e 0xf5c04348939b1a)) (q (w 0xacc4c087a30aba 0x216c42082749607 0x50403f80750732 0xacc1a58b030746) (w 0x1eda420c737020e 0x36b40828101180e 0xd2c1d1814102f2 0x133a080c7370522))))) (q (q (q (q (w 0x150c3d18bd11b4a 0x14044c289810906 0x24342ce8db500d2 0x23a44208b450202) (w 0x262c4c3870d1126 0x25d41488d87131e 0x40639b8d8d0566 0x40608089d31301)) (q (w 0x414148cba3168d 0x166c48689810746 0x263c1a581011306 0x25ea080c2b31b0e) (w 0x262c5ce8b711b66 0x41e0838d87131e 0xd2c1d18d8b06e1 0x36744c74501820e))) (q (q (w 0x592449cd871083 0x23a43e78b0380d2 0x30d463587f1039a 0x1e244bd898d1b3e) (w 0x38444989851326 0x36341a5898b06e2 0x25d448681070202 0x2d166c3898f0566)) (q (w 0x1fcc47480690509 0x26344668c350412 0x1e3439f897b130a 0x2d144c8870b0f1e) (w 0x3634108898b0426 0x243438e81070202 0x263c15989750a02 0x2e5c4c741019b0e)))) (q (q (q (w 0x36b4443817a820f 0x21f44c28141040e 0x365c4c88893168a 0x25ec1cf81011306) (w 0x2d8c4c941019b46 0x140610a82130567 0x18e2449c95f1301 0x1d2a5a2c8211132)) (q (w 0x1c1c1b94b479b02 0x4b455d8954986b 0x30e41c34abb8226 0x263433b86269b0f) (w 0x7c46d681769b17 0x4b455d895500e6 0x2aee08089790226 0x1a3450c86191b05))) (q (q (w 0x15bc55387070906 0x1d5c4c081050ad2 0x8541098387103a 0x25e439582170422) (w 0x260c3138abb0202 0x36b465d46279126 0x350448c84d316e2 0x26244c6854d010a)) (q (w 0x2d1c4c7898b0ca2 0x359a449c6271b16 0x18ac6268c4b010a 0x263411a898b0d2e) (w 0x224e6c58893130e 0x18a435d8b711975 0x246434b86cb1b5a 0x261c4c6854d0c1a))))))) (q (q (q (q (q (q (w 0x25d432a86571312 0x262c6c586271126 0xaca313cb47131e 0x85410987eb152a) (w 0x4c00a885a8567 0x154c3034893801e 0x263418c88e9040a 0xb0a159c2b31952)) (q (w 0xd9c11d86bb019e 0x183434b862b0d96 0x26344c489870a9a 0xacc32786550cae) (w 0xed44c7897512f6 0x262c31383bd0772 0x31ea159c10112f2 0x26244c6885b00ee))) (q (q (w 0x195c32880fd12ea 0x15743d189870ad2 0x15542b4436793a6 0x23a62be862781c2) (w 0x5c4aa4abb82be 0x22442fe85db104a 0x216c30c8d730026 0x2b8c07e8483130e)) (q (w 0x2ac42b48567185e 0x2c5c34686ff0eb2 0x262c10a82130ee6 0x243438f82170422) (w 0x103408089790566 0x18664c08d9312f6 0x120c40e870d1a75 0x30bc2b38387130e)))) (q (q (q (w 0x1a344c186ff024a 0x84c3b98367162e 0x1c7c10b8211042a 0x4044bc82b3121a) (w 0x18646c9897b081a 0x203c4c042b39302 0x1866159898f06cf 0x18641598d81131d)) (q (w 0x186609283868567 0x2e9a558c6f919fd 0x36041b34c4b8476 0x31ee0f7846886cf) (w 0x15f2654c55d19fd 0x36744c24cbb8db6 0xd9c4c782b31a77 0xd9e20684668567))) (q (q (w 0x35826b3c3bd1611 0x36043a14d618202 0x26426c5c72f1b07 0x36364c282b30f22) (w 0x261c5b4836b19fd 0x1745744d938ca6 0x364c31d8d210936 0x1be43968989131a)) (q (w 0x85c4c087430dee 0x22643f783bb12ea 0x243409283871042 0x2d1c6c58983077a) (w 0x84c08089791ac2 0x1862080cd81042a 0x2862574c2150426 0x36325a3c7490df6))))) (q (q (q (q (w 0x35744bd41018202 0x4a080c98d0202 0xacc6c44d618a5a 0x2f4a080c101131e) (w 0xdfa159c207020a 0xffc69a437f8ac2 0x7740b24d358766 0xd8c1fc89329b13)) (q (w 0x84410a80e101fe 0xd8e08089770e26 0x186c30b868f090d 0x1c4c10b82110006) (w 0x2f926c5c10112ee 0x195c4c4898f0e5a 0x2f4a5f2c64f0ca6 0x2f944ba8bd3877e))) (q (q (w 0x3c43e388471b16 0x25ec49981f906c2 0xc10a83f307f2 0x25dc3898211000e) (w 0xd8c0ab87570202 0x261c1ae8981165e 0x1c4c108821519fe 0x2cbc1b1810112ee)) (q (w 0x1c4c41485551302 0x85410b810112ee 0x40423b89768007 0x195c67f8986800f) (w 0x33fc2418d9081e3 0x1c4c10b82110ad6 0x26221b1c10112ee 0x33fc4c3865316be)))) (q (q (q (w 0x3c632780f1131e 0x181a23bc3c10e95 0x26343e3c54d0402 0x11dc4c7878d130a) (w 0xd8c32780f112ea 0xd8407080eb1266 0xc486800712f6 0x84410a88290aaa)) (q (w 0x4044bb8713042e 0xe3ab8b2f1302 0x84410a876306b9 0xc08089770e26) (w 0x8bc1534003965e 0x3c61d58106800f 0x1e3c4c787311b05 0x25e2078c0f112f6))) (q (q (w 0x85410980f10c32 0x264a078c003103a 0x4044bb897b16f6 0x84c001881d12f2) (w 0xc1e181068007 0x263a001c0f1121a 0xc1d883a91b32 0x2be2001c0f1121a)) (q (w 0x142431440f1840e 0x263c0018aec820f 0x2cfa001c98d172e 0xb94354436387ce) (w 0x354c48644778a22 0x2a545bd8ae912f6 0xf9c070835b1022 0x1dbc2b489791326)))))) (q (q (q (q (w 0x1d0c37a86f90e62 0x4044bb82110426 0x186600189911302 0x18623b1c0e117b5) (w 0x3845a946199b02 0x211e1df8c7a8f1f 0x28442ed85d51125 0x34ec4c586070c02)) (q (w 0x2554280897b03de 0x8541098387025a 0x263c00189911302 0xc7c5f945018c32) (w 0x1406280890c863f 0xd7407083e71a4d 0x140440e8b2f15f6 0x26444c08211042a))) (q (q (w 0x18644c7870f0006 0x2102280c10112ee 0x18744c34ae98c32 0x181a30ec4830d1a) (w 0x81c2d78b3f8a46 0x14344bd801316bf 0x216c499856707e2 0x3fc07b86ff0eb2)) (q (w 0x349c3b9876f0206 0x4044bb898b07ce 0x1d646178a12972f 0x284429185e90abe) (w 0x16bc430860710e6 0x36c44c582070752 0x26442b88ae9130a 0x18644c789810006)))) (q (q (q (w 0xe2808979121a 0x26321b6c61906d9 0x16be0fb850195f2 0x24cc0758bbb1979) (w 0x255408f85010402 0x1c3c10882150b5e 0xc2cd810112ee 0x25ec6d48619131e)) (q (w 0x264c30c898f06da 0xc39189928007 0xc31b89828007 0x14061e1874686db) (w 0xe4a1b6c36d1319 0x1f40be45af887a 0x262c449407d877e 0x124c03f84ce8c33))) (q (w 0x174609a85d090c3 0x163459585631ac1 0x216c09f887915be 0x12ac32188610ba2) (w 0x260c4c587330c1a 0x8618006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712739),(2,1491011),(3,70124486732196270763475077),(4,8412530502476195242009),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,93696104699460626340372505),(15,108203325436006141721239559),(16,89464347758918367367462917),(19,515044718053547161499015979150),(35,108203214755541699262603271),(62,7121204408760111628421),(71,107598678058756989990314020),(72,138551350992993),(76,108203325436006141721624614),(79,14462598659849064669190),(83,38884340957047103400135936313234882695),(90,62266801009150399167463567),(91,927837191354376335),(92,9076667383459068944534),(98,123709488226464),(103,1139543212245352635),(104,108312969494662),(120,132506252222617),(121,981897982156210240),(124,1139548160852983981),(128,1482787),(131,8560320698774741164228),(138,125352446558305),(139,8634103167071704154212),(141,89464348029139843910148101),(144,108203325463028289376133158),(170,7896021713497137275014),(172,9298127404179634749468),(173,76473782548158315616444590),(195,626470506293155368231842865297),(196,1135039063399170237),(198,105561237233728),(203,1071984270166909094),(206,68010305583082145873928345),(210,25942836127355921462632720756362311845709443399697),(217,1139514071965794452),(218,118211795386501),(222,11363716799950899027988),(224,31240428001224638872843214172353298568),(232,41211057931422660685249863994376003623),(244,7084274891259944075280),(276,14295400595),(277,28318010464902690997973752619012672195767316824068),(301,10847144907794660253702),(302,15680200863405396246536),(317,1139516820744863892),(320,76170185763930494244798588),(328,7859141737249454227604),(340,8634058129426028748932),(341,74357830281905344559374511),(342,107600485893723258083909700),(343,981902380337037398),(344,107598678076773038304034867),(345,68009936535594186646560921),(346,14228070497),(357,14430150677),(360,113643491678314068152082473),(362,130870204740245898366582796),(374,7121289989799294664863),(378,959366237774938265),(382,128452426897000134244352014),(397,117655865139286),(399,62870599741582824055120008),(401,1053948428160475281),(406,28317776302989068642130713059196548773031746617348),(429,1387141674136010772),(433,16979435581),(434,136904767946838),(435,9334921800491069776048),(438,2039843),(446,4219251282054889266484086431613062),(447,959367887847751827),(448,1396149973036613654),(452,9187442420738211446838),(457,855785096552431766),(461,609137228573233038310455296148),(491,118211594346631),(492,117112082702483),(495,2393557084698662332589892580884502),(496,11363757332347545362452),(497,1085493419378417797),(509,70730204155725630730969234),(510,10921224649951181832200),(512,1053948428361777309),(515,1139539361270186141),(519,74961333834901890245099640),(524,15089733908562725355524),(538,136347495702593),(568,127008023158934),(569,125908376780947),(571,131957302001805),(572,74357129229057803246780548),(573,108311694327940),(574,109411205955716),(575,116008275722372),(576,124804368744580),(578,224305472905220),(579,178125984538628),(582,112713230590085),(588,1026937276964839556),(592,1468220762757849094),(593,1468229558850871302),(601,8191340775257029165191),(603,1035945575865442438),(618,136352327729249),(619,2941239),(620,108202919607636520111366185),(621,2353017036685331531929664727842824),(622,959372835784401053),(623,8892199942722308792465),(624,1044962121573073032),(625,217896187293743957622208512008),(626,15053020595190753755202),(628,112709740839044),(631,113809252466820),(634,120406322233476),(636,869295344739147911),(637,13208332683068297371689),(638,10957897438628055236646),(639,117112082899092),(640,136905708019865),(642,127008492937429),(647,887303695062114436),(651,119860593524862),(653,1085494518219407496),(655,13909241365938074451976),(665,314463368375831114154378469384),(667,626472017708693332192862453948),(670,7637744768020833730696),(675,139104999022653),(700,103367843486943064869191750),(701,12617996333166656798742),(704,232759326963731751916120752136),(710,122060220711062),(713,123709488226454),(714,1253443),(720,115461233888888550155075646),(721,16712081639),(722,1117025213370474616),(727,7121271975400382447766),(729,1135043454063018081),(731,14430150861),(732,15827450544176243048456),(744,127008022667411),(758,1139548157094830229),(760,8633945522391370424465),(775,123709487833223),(777,2454463750953809558968432324689928),(780,119860593524771),(782,881484945238605493023176687651),(786,1049447026616762533),(787,14294867989),(795,16712081623),(800,1044962121103302852),(832,136903627645109),(833,14499708363666732302394),(842,1639378441399271468),(851,8449626711987856973988),(852,1080994217999302828),(853,1135039063399170220),(854,1135037413527748780),(858,1648378493358686254),(859,1648386740299874350),(863,131957436235982),(864,131407076245678),(875,1396180210076278806),(879,1085496166010273969),(880,108202698242201285109932073),(881,131956026753228),(883,1139516820879220900),(889,11363865449525263376434),(934,93998484012079937745469490),(939,3416421),(943,138555311210682),(945,14294753301),(947,940872213290279993158461399100),(967,15369674773),(971,14351864145614343290884),(972,11437553313091718209561),(973,14499438098204019703812),(974,14647012050793696116740),(975,7859209291241918349444),(976,93696437024588977114882070),(977,118211795656837),(978,14942159955973048942596),(979,959375034069352613),(980,9224412492627606724791),(981,36572293687334791498874900),(982,3514653),(983,3547445),(984,15237542059880044871702),(986,1044949476517675141),(987,8560316187477793636484),(988,609136625549358428175966994566),(989,15436906723),(990,16711590057),(991,3318031),(992,127557309087877),(993,3481873),(994,8560316187478465282246),(995,132506252222621),(999,3514649),(1000,3547417),(1002,3416349),(1003,959382182505652371),(1004,846777897163571333),(1005,3383583),(1006,3514655),(1007,3547423),(1008,1044961021927227590),(1009,9335178533160573640914),(1011,3252519),(1015,3481897),(1017,3547433),(1018,14499618255385133416482),(1019,126034501461787381667758092),(1020,14610298719827390726178),(1021,126035017979635242799349786),(1022,14905446625006743552034),(1023,15089914065743839068194),(1024,16712122580),(1025,1121531562716307637),(1026,1040453574142902404),(1027,136905708019893),(1028,74357461130824696754200735),(1029,123708817055904),(1030,9335178518315958476981),(1031,1139547610493395125),(1033,2531609),(1036,58337681405931763667304593),(1037,93998262606108460088836164),(1039,3137847),(1042,3547447),(1043,126035018123768025208995866),(1044,126035018231867610875183154),(1045,7895918079571503816727),(1046,74356059178275094828277929),(1048,123708950970527),(1049,1035950524204638342),(1051,129202415255684),(1054,3547457),(1055,3187055),(1056,16643792931),(1057,564557484216872361450959863940),(1058,3252549),(1059,7121298999746523029657),(1060,3318085),(1063,3252551),(1065,130568490055422470280331314),(1066,3219821),(1067,14610298737421724516418),(1068,2150158270771006118241827568320546),(1069,80273342496803),(1070,828761847977156741),(1071,139105000104165),(1072,1044962122512146467),(1073,3383639),(1074,13872496542763149099063),(1075,8892393620597305114799),(1076,3514711),(1078,756685010740740136),(1079,1026900988382969956),(1080,116558031536260),(1081,76473450475217251330351264),(1082,9076811512392851906713),(1083,869298644079050780),(1084,9076843046387410083975),(1085,864771401797632064),(1086,1139516820879220884),(1087,8892375604549595537584),(1088,7010591510958125006983),(1089,3514721),(1090,1134987379439861884),(1091,7932928714642126086279),(1093,12618009843414641926169),(1094,3481957),(1095,2924825),(1099,888879335660382870523494055958),(1100,3481959),(1103,950343643813716100),(1104,80273342496894),(1105,828750302635262087),(1106,869283249036984350),(1107,70126147029240945290018964),(1109,131951194325124),(1112,564556275180358766082617671812),(1114,819735405523927094),(1115,124826092412252981700476978),(1116,981897982155882520),(1117,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1122,68915560935102388437680260),(1123,70729281719431207169818781),(1127,70730683699002957085638806),(1128,569517405582540486678446145689),(1129,7221300425027028199148616788811796),(1130,3416445),(1131,215421213909605470835264708637),(1132,3383679),(1133,881448370804924729786653646889),(1134,72846414577303799280697501),(1140,846815366524949575179331354645),(1145,126034354072493372836585513),(1164,1085494518890045575),(1182,7933032305682778628231),(1183,14295400582),(1199,118211795656857),(1214,16980476115),(1215,3434472669205577010996348624683278762053255172),(1230,3434472669205577010996348624683282611283591174),(1245,1085493419378909320),(1257,15369691349),(1258,1117012568181407864),(1270,139104060350660),(1283,9150409303414520447096),(1285,8560329705973257527462),(1287,1108007568822427798),(1288,139102516814029),(1289,1139548160786202828),(1290,1062977070777917636),(1291,70126147164355531113824388),(1292,7859141737249454194841),(1293,1139542662422634644),(1295,11437553330685045284895),(1297,1116972980930379896),(1299,13909367482122682908692),(1301,8449437547607555735699),(1316,120410819035284),(1354,3383607),(1355,609138438975003851867372839078),(1356,2393542229418190921537392270819348),(1357,1062977070912282788),(1358,837756402579759253),(1359,84931392682915844300881942),(1360,8302039248048467902494),(1361,12617996333166656643094),(1362,16846069908),(1363,139104060350612),(1364,11437512784544503603222),(1365,11437373172956055117855),(1366,70126147096801536703266948),(1367,117112082702469),(1368,135805055705236),(1369,93091568025196665124397081),(1370,833231906056503320),(1371,16980566252),(1372,9297884160865784561694),(1373,56830176421892299549991336180533370902),(1374,833265441161150488),(1375,1053948428495978655),(1376,7121271962204766388360),(1377,108203214782563847118823494),(1378,117112082702489),(1379,9150310206077084893214),(1380,455608181404255965171851526174),(1381,16711614590),(1382,1121523860832256040),(1383,124825944730198607066185750),(1384,16175079646),(1385,103669742931986839857840166),(1386,2548021),(1387,36572293687334791633207316),(1388,16711614633),(1389,9335137996365948010692),(1390,1062975421309026473),(1391,127008023134358),(1392,1121531563320582328),(1393,14295908557),(1394,122060220317831),(1395,8412724170455587283040),(1397,117112082432069),(1398,16712081592),(1399,1112492474403037332),(1400,1053948428160475305),(1401,11437512780695877312527),(1402,8892199941622327484576),(1403,648587618325569545),(1404,16175079584),(1405,11363739315200122454036),(1406,1116976830227611700),(1407,139104396026044),(1408,139104060145843),(1409,84628054184646193696636945),(1410,84122639777844),(1411,131951664209972),(1412,16711868600),(1413,16711614647),(1414,959370087072440467),(1415,136905707823257),(1416,8892199942722308997289),(1417,118210855846020),(1418,6936804533563641110676),(1419,139104999710901),(1420,3088693),(1421,14430150804),(1422,70125040170545079710187655),(1423,7010591510957722353799),(1424,1085491218543353992),(1425,125358553636981),(1426,139104999612573),(1427,16643973207),(1428,1139539361203101870),(1429,127557107761288),(1430,1053947328648847525),(1431,3416373),(1432,139104395829436),(1433,10367592619970448998420),(1434,1108003719927292039),(1435,1108003720128938134),(1436,7010591510958125162646),(1437,83569393803288),(1438,8559973863321799819288),(1439,123710025097376),(1440,1085495068646211720),(1441,3383655),(1442,93998336402091954316001318),(1443,75264192519628755205128345),(1444,125908376821907),(1445,9076626847212990808115),(1446,1040432680804884615),(1447,131407076188334),(1448,8892402627796627202245),(1449,15369674900),(1450,9335137996364538290345),(1451,689133764974985270),(1452,103367622126017478889357334),(1453,8892199939422498898056),(1454,9334921797191997825177),(1455,123708951240857),(1456,1121512867863363608),(1457,11437553318590417354790),(1458,1008928926440472731),(1459,828750302635278471),(1460,1044961022799683748),(1461,1035923583082487959),(1462,2150098843603384418178676142686212),(1463,623994323983129723818510745796),(1464,1139539361270243502),(1465,11363716799950899028004),(1466,1031424932129874068),(1467,9335097462319832735940),(1468,11437512784544503603238),(1469,11437553318590417379366),(1470,2810167),(1471,89464348029142593159110694),(1472,7859141737249454235781),(1473,15101173920),(1474,869299193499615293),(1475,1085498367650955437),(1476,623994626362167588914137268428),(1477,12654997889560707645462),(1478,16107151457),(1479,14228103265),(1480,869298094524981415),(1481,623994626362167588914137006252),(1482,84628054184646193696653329),(1483,9335065928321447993379),(1484,8634116660276118233255),(1485,11437512804885938495526),(1486,1053948428361834670),(1487,9224371956382669463709),(1488,1139547611097505976),(1489,828761849185280148),(1490,107598678076773038438522948),(1491,9335097462319832473764),(1492,828762947488784519),(1493,864776896871931929),(1494,217903744076384856869003640854),(1495,13171520269062503202904),(1496,58337681405931764137058449),(1497,9224227824150620070042),(1498,6715326459403781218327),(1499,16106922049),(1500,8744621485983115149468),(1502,11437512780696078565398),(1503,8560320698775009263749),(1504,84628054238689389224984581),(1505,10367606130769331109908),(1506,125908376780933),(1507,963862685744357416),(1508,9224480046622218576019),(1509,16712016084),(1510,2548009),(1511,1121531562716111001),(1512,1108007568553975958),(1513,869287647553724564),(1514,1121489226686472340),(1515,7932955736241568268438),(1516,11474397264393022095380),(1518,13171443669380897226788),(1519,118211795779732),(1520,107598678076773038303895588),(1521,16912425025),(1523,14430150852),(1524,136904835498036),(1525,8376927353406708660923870835425302),(1526,70729281746453355025399953),(1527,7822122132367738052740),(1528,1139511872942645421),(1529,62870636662092569238446216),(1530,1013430327111630998),(1531,963857191877664901),(1532,9076811512392852299974),(1533,1108009218089869510),(1534,1108003719121911955),(1535,118210789040275),(1536,9150553435095270719608),(1537,869298644079460476),(1538,8412562077158187901096),(1539,9076694401758298259591),(1540,72846414577303799280869536),(1541,16711999672),(1542,1080990362527146085),(1543,69521019982603231002017926),(1544,6789154008234084974727),(1545,21103725755664602793293956060455157782),(1546,16712032489),(1547,576939604692820297115325735060),(1548,72846414577305998371061919),(1549,1085491220154278048),(1550,1013428127618302111),(1551,1085491219684516000),(1552,123709756727456),(1553,3189150858733221330172583010611119795462086660),(1554,1135024764445753439),(1555,828750302635278469),(1556,136905372786872),(1557,7121298997547902492832),(1558,53198824209243672341971077),(1559,15369674962),(1560,71937838568131166416920721),(1561,1130506872912519316),(1562,950360688592978068),(1563,1085497268139466928),(1564,3088695),(1565,68009752068147399820951688),(1566,1139548160853319868),(1567,1126029664986824828),(1568,138552693219449),(1569,1035925232349929606),(1570,9334921797192333394068),(1571,959382182505652377),(1572,3914970575181383528456464190668958),(1573,9335097462319832539309),(1574,1022418282630906004),(1575,968391031027835033),(1576,1085498367449768112),(1577,1067447680156934276),(1578,8892199939423304261792),(1579,1080989263015518249),(1580,1139540463466348708),(1581,16711844024),(1582,569509848836932696514374058118),(1583,963870386419851397),(1584,8449437547608159715461),(1585,9076626847213997645974),(1586,108203214782563847118823462),(1587,8523251547150365376687),(1588,1080943079768596521),(1589,76473192180267822750294161),(1590,15101313231),(1591,15101255887),(1592,887310291930628229),(1593,70730462351584870983368863),(1594,1139539361538744494),(1595,1135011022027219100),(1596,7121271975399778410646),(1598,16107118657),(1599,125355601207437),(1600,16712007895),(1601,138553766912117),(1602,7859128211055395782788),(1603,125356406153333),(1604,287228385538451353318900097044),(1605,287228385649131817761157406740),(1606,93393799696301145501483044),(1607,70729281737446155904876689),(1608,7121271975400449630368),(1609,132506252460192),(1610,7047444454062500708488),(1611,1396180759832092707),(1612,626468390451434468412533047456),(1613,484613600473864605426766289015946265002006),(1614,16980566204),(1615,17614360195764927671581866039235985412),(1616,9335079425378516115624),(1617,846786653429897554816791928857),(1618,1130538760830238870),(1619,9224480049372071608498),(1620,125908511531156),(1621,7932901679850289528979),(1622,11437512784544503373843),(1623,14295908485),(1624,869299739899117598),(1625,16711606425),(1626,869298094457921700),(1627,11437512796089845473302),(1628,16980082875),(1629,103367511535625029246705686),(1630,84628054238688839737745430),(1631,84628386437726844896854036),(1632,1008928925903593630),(1633,117112082702493),(1634,118211795656861),(1635,1108007568553951367),(1636,9335011874132817518745),(1637,96716463925156081215733777),(1638,828755250907390102),(1639,9150589481488032718968),(1640,9150553451590092841080),(1641,1002751380351690879196421210116),(1642,8892371081157147959431),(1643,93696104699460626541625351),(1644,936857587298738309),(1645,14295474309),(1646,58337607596435821894566047),(1647,125908377051289),(1648,1085491220153893009),(1649,475424894619898524779206213655),(1650,7932924193449842868350),(1651,93696104730988573316341785),(1652,122060220391559),(1653,9076870068535266394319),(1654,2555846072693576652367855465283614),(1655,14295908373),(1656,869298093987987519),(1657,8744801651410431770822),(1658,6937351642940008283642415102083094),(1659,2454463750953809617551515592458276),(1660,64382236699012565851865222),(1661,828750302635262085),(1662,1040449725517054102),(1663,125908377288852),(1664,1067452079008948356),(1665,139104060186781),(1666,262462633281657466569179283472),(1667,828755250437603476),(1668,127008492937426),(1669,1639378441399271473),(1670,22972136520616394549673988),(1671,2804215866271247515654),(1672,869298094457921684),(1673,138546921807969),(1674,9298127387684947132540),(1675,139104999710877),(1676,16912425057),(1677,119860996194508),(1678,1396146124343336982),(1679,93696104699460627078701094),(1680,1333122667058061320),(1681,8449478083853298245780),(1682,108203214755541699464142895),(1683,139102516641940),(1684,846779546632364196),(1685,36573991008493446672089124),(1686,626470506219350395132292153520),(1687,1044962121572974728),(1688,1139548160517480621),(1689,16980590653),(1690,1031430430090764457),(1691,117112149426308),(1692,14430150789),(1693,15033376803),(1694,9187347846801680384133),(1695,2924853),(1696,72846340961464289745772680),(1697,1108003719927685270),(1698,2474746160557239841457292339200020),(1699,8523251547150365376678),(1700,8818588628804915822788),(1701,15975272215088604815391),(1702,2040039),(1703,887308094182588581),(1704,8560050449808729636913),(1706,9076766473646993891463),(1707,584377824689863841435209760933),(1708,71335183677961894706446504),(1709,93696437024583479422345241),(1710,136905372475573),(1711,9335137996365947633832),(1713,71335183677961894706487477),(1714,9335174023512625668244),(1715,136903627546777),(1716,1062977070778040533),(1717,16711606441),(1718,117112082505881),(1719,118211795460249),(1720,1085495067438252168),(1721,1053966022494265479),(1722,120410818699412),(1723,13872496543862660726837),(1724,6937351642940008283642415571984406),(1725,124825059259460919809728537),(1726,1139548160383246510),(1727,6789194545579406041221),(1730,2454463750953809558968432324689940),(1731,13909376486572957155350),(1732,84628054130599149541924872),(1735,9076766473646994022553),(1738,136347965693987),(1741,136347965464611),(1744,16643530787),(1748,123153826127907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5044bc871f070d 0x260c10a82130226 0x224e1b6898f0006 0x8441ae8b971301) (w 0x25dc1b6898f0e1e 0x1b02574c2150202 0x2e5e36686d50a4a 0x263c32b8861130d)) (q (w 0x81c69d486186da 0x263c4c583a910e6 0x25524c3c98d06da 0x2eee4c981ef0866) (w 0x20745978ae91a75 0x2f961b6898f17b7 0x1fb45978ae91b51 0x7bc0ba805d1a42))) (q (q (w 0x325c4c9843312aa 0xdb44c7871f17ca 0x25542aa887495d3 0x1dd42198985116e) (w 0x2b5c40889930f0e 0x218457480e106c2 0x85c10882150426 0x1c7c08089770e1e)) (q (w 0xdb44c7898712f2 0x1dd600189830e66 0x218620f8bbb08d9 0x2b5c0708b1b1301) (w 0x25d41df833510c2 0x25dc10882130eea 0x263c00189830202 0x261c4bc898d06da)))) (q (q (q (w 0xefc0708d068eeb 0x21d44308ad690eb 0x84410983bf066a 0xdb44c7810112ee) (w 0x21864c38979131a 0x2d0c31c87791325 0x84c1b08ad71022 0x1c3c10b8211042a)) (q (w 0x263c38f810112ee 0x1de431c487586da 0x17469087eb1686 0x10cc4aa81ef02ea) (w 0x195438f82170426 0x3844c9836d131e 0xdb44c7865510ea 0x21d45ed8b7890eb))) (q (q (w 0x1dd44c4886112ea 0x84c4c389790e3e 0x4044bb836d131e 0x25ec1b68da08427) (w 0x6d44c042138426 0xd8407080031306 0xdb44c7870f165e 0x8440808977042a)) (q (w 0x1dd61b68840836b 0x224c42d81b51039 0x260c109813f026a 0x1a7c3b941b58006) (w 0x26143e3897a8427 0x263c3c38789131a 0x1b52420c99306da 0xb0a42dc69d0a92))))) (q (q (q (q (w 0x1b54369869f0d7a 0x1b7c42d86190a7e 0x262c3c4898d12f6 0x1d643ad836d131e) (w 0x21d61b68d9a90c3 0x159c617861d0ed5 0x260c10b89810aba 0xd8440a888d0006)) (q (w 0x8541b6898f0e1e 0x21d44c288610422 0x25dc420893301d6 0x264c0da890d0202) (w 0x6d63ba89848203 0x15742b384c50bf9 0x260408080031306 0x2602080c775130a))) (q (q (w 0x175c2e986190b6e 0x4040da80031306 0x4062098b308007 0x2372001c0031321) (w 0xdb46ca41b58752 0x81c64940038006 0xe00189928423 0x26210ac595122d)) (q (w 0x194409040998ca2 0x7e328801e8243 0xb4210bc7351011 0x198c6a042d18e1a) (w 0x16561de8b4686db 0x235a30cc71511b5 0x194469541d383a6 0x1dd63958ca28c3b)))) (q (q (q (w 0x3212404c39f1811 0x1c9c5f54841820a 0x21d638a88d290c3 0x33d226dc65309b5) (w 0x13c42f348938e56 0x1bdc32545e38bc6 0x194c26c45e78c8e 0x191e3348d5e89b3)) (q (w 0x192e32a865714c5 0x1b9a45bc0d317f9 0x1c5430d48d3845a 0x334a46bc60b0442) (w 0xfea46dc00301d2 0x2a9459243fb802a 0x2ebc46b490d8216 0x6ba48bc71b0ca2))) (q (q (w 0x35da23bc77308ee 0x2db2499c70f144e 0xbac1e980cd008e 0xe1c141836106ba) (w 0x20943f987af16f2 0xc12987290682 0xa0c164835c92ab 0xd043f987af12aa)) (q (w 0x13f414142c984a6 0x1ca43298d2505f2 0x1e9227ec4d904a6 0xe1c0118047019a) (w 0x1d5c54a83610c36 0x1c543f687eb165e 0x182c1bc80050682 0x94c32982210e52)))))) (q (q (q (q (q (w 0x6c1b040478006 0x141a087af0592 0x140c24342c986f2 0x224430d8617003a) (w 0x212402382850592 0x94c32987150ffa 0x8841a084fd0c16 0x212600184d90cfe)) (q (w 0x156e3aa855b10a5 0x140c42b8845090d 0x1d542ad8d0c8eab 0x185c28182cd1092) (w 0x1c5416488910c36 0x19fc27d8379000a 0xa14020828309b2 0x1ca412986530c76))) (q (q (w 0xd822adc0030c16 0x184142467f844e 0xebc3a2475584aa 0xcc436a48458e62) (w 0x94c1c348538d3e 0x25d63dd870892ab 0x2c2a4bbc50d0ee5 0x305c50c43a5874a)) (q (w 0x1d1c37c86fb188e 0x224a4bcc3bd020a 0x203a449ca9510c6 0x153c303480f8ce6) (w 0x260640789ee92f7 0x21124c1c3bd0e95 0x34fc30d49858cea 0xe0a4c3c71506c2)))) (q (q (q (w 0x18e21eac3d307aa 0xbae17782eb1736 0xbbe38e872714e5 0x276c52a84d91345) (w 0x262e09281609313 0x263654587811519 0x45a08ac11514a5 0x10543b9411794ca)) (q (w 0x33468744158d3e 0x336001816502c6 0x263e03982650545 0x264609f81351141) (w 0x1e7a4c9c6571365 0xd241c3479f821a 0x3d40bb4a278252 0x224c4604ae9826a))) (q (q (w 0x2c962cd812505a2 0x22c608288b11431 0x2aba5a3c20702f9 0x2db61da8b810e0e) (w 0x2bc45cdc33514f5 0x2a1a5d7c46d15e3 0x11ec2b64bbb8f02 0x17142e18a5097b7)) (q (w 0x258c2e0897297cb 0x1c7c4f44be597ca 0x1e044b94beb8e32 0x30263c38a9297fb) (w 0x305e38e871f13b1 0x305c4f2872b1499 0x2db40088840982f 0x1545ad8a5a9083))))) (q (q (q (q (w 0xed4082807302f2 0x21065b688411176 0x5e402a8b5b1511 0x15ac23d8085161e) (w 0xdc437d8707069e 0x2a22623c3b5020a 0x5f263dc7bd0cee 0xa92147c461051e)) (q (w 0xed41478c85810a 0x8a4511428f820a 0xa340bc8055159a 0x112c0828c7b051e) (w 0x2db46238279076a 0x311e3838568959b 0x4145668c7b86e6 0x41463d4acd876a))) (q (q (w 0x11fc5ed4c7b876a 0x5e402a8b6d0452 0xed40828c7b051a 0x2f6e623837096db) (w 0x2a2a623c105076a 0x21045ad8c978f1a 0xa3c14b8acd081a 0xed463d8b6d188e)) (q (w 0x3c00a88be851f 0x180214bc8ff0026 0xe9c1c94841967e 0x1d5c43a48bf887e) (w 0x15402c858c959b 0x12c027858c967f 0x1ccc2558bfa96db 0x10cc0968380988f)))) (q (q (q (w 0x328e2488cd898f7 0x2162428c8510945 0x171e00185c70b96 0x308a2e5c7030ad9) (w 0xc0d24c238006 0x2676001899c834b 0x1e5a64fc003193d 0xc3cd47978006)) (q (w 0x106600184188f37 0x1e923cec0030f39 0xc3fe47a58006 0x1ffe00187fe8ffb) (w 0x1fd23fcc0030ff1 0xc42c47f58006 0x334e0018d0490b3 0x33b266cc0031a1d))) (q (q (w 0xc1964ced8006 0xe001897e865b 0x277a4bfcc811341 0x12442674cf58e5a) (w 0x1e943f4825a9a0b 0x277432889de8fd3 0x343e3358a889a1b 0x2682457c79d115d)) (q (w 0x1b3a690ca430442 0x1eca367c2e105ae 0x1b603687978f2e 0x1ece546878b14b5) (w 0x5400780131175 0x15143654d2594b2 0x10642724d2b8d3a 0x15e62cb85789a77))))))) (q (q (q (q (q (q (w 0x2d0c1c386ef0c71 0x233446088251a83 0x357e61c873e9aa7 0x159439b81470b1d) (w 0x360611083609ac3 0x360e152802b053d 0x24c26c5c7010ed5 0x29da6c6c1d703ba)) (q (w 0x24cc6c8c7190e36 0x365607589409b27 0x37606e85ad0335 0x1be40a083a9072d) (w 0xb6c23545ad8e0e 0xed442e4d9785c6 0xadc15e841a9b33 0x1244081856e9b37))) (q (q (w 0x15bc01484ca9b3b 0xe845c04d9f8922 0x1cac09283849b43 0x115c6054da38682) (w 0x29ec19a89aa9b4b 0x1a1c2a686ca9b4f 0x1a2c3b64da98d0a 0xce453d4dab8d0a)) (q (w 0x1e3469248ff91fe 0x29fc27b84f309da 0x114c6d58a831b4a 0x29ec3308da89b4b) (w 0x198453d4da59b4a 0x4144518cf89b5b 0x215c42784a299f3 0x213e37d87d88947)))) (q (q (q (w 0x116c22b8cf9146d 0x3fc51b485788a6 0x36ac54183f91296 0xe0c40e8b2f06be) (w 0x1c3c38d834104a6 0x27824a5c8a301c2 0x369c20f894b1752 0x29bc229845b08ae)) (q (w 0x252e42b89c71b4a 0x4cc0bb80f7146d 0x5ec069817c9b5f 0x1fbc143805d1b63) (w 0x27841298b791042 0x2e6c4d586551b5e 0xc4c38d894b106e 0x29bc22d8457083e))) (q (q (w 0x252e42b89c71b4a 0x94c5bc8bcd050d 0xc4c02e829b1356 0x112214dc7290c9e) (w 0x5ec6d88837026e 0xb0415f83790536 0x3694537845b083e 0x29fc3a58857138e)) (q (w 0x20da14dc4571296 0x2782160c133027a 0x29fc14d88579616 0x33ea14dc4571296) (w 0x116c14d8a370206 0x94c5bc429b88ae 0x94c08e83809297 0x33ee03488fe979b))))) (q (q (q (q (w 0x1a143458bbb187d 0x1a146b44bbb88a6 0x36a453d46898d12 0x35a63908a86987f) (w 0xcfc4e38d3d1085 0x1fac54a83831296 0x26ac15d8253050e 0x18446b4841f10ae)) (q (w 0xcd414b89ab00d2 0x115c1898a7b0672 0x13cc27b829b1172 0x29fc6d28a6f09da) (w 0x369a14dc4531776 0x3694537829b0ca6 0x114e334874a8537 0x29fc14d8a6514f6))) (q (q (w 0x28da14dc4571776 0x75c0b146898d12 0x29ec33586889087 0x19bc3a5468994ca) (w 0x29961298b2490af 0x26aa592c253050d 0x1dac5414bbb99f6 0x2a1c342868b0f02)) (q (w 0x35a63c38d249a7b 0x13f416983ed0ff9 0x2d0c1ae8617008e 0x1fb43f58b2f0eae) (w 0x2a0c38a82210506 0x36ac4e382530682 0xeac22e83b713c2 0x194c305867b0626)))) (q (q (q (w 0x212233dc9ab0d12 0x252c1ae842b05a6 0x2a5459787210682 0x1d5c30b87eb1686) (w 0x194c30582210fda 0x13dc58482ae9b4b 0x29fc33d84ed09e6 0x33ec45c4d3d9a7a)) (q (w 0x2f765ee861699f7 0x31926d3cc150e95 0x2d0c44983810efa 0x1a414387eb152a) (w 0x94c3908653024a 0x2e45b583949b53 0x1b9c54140b98696 0x1df41c04b6b8f02))) (q (q (w 0x366409b88369b57 0x1740f7817b1b62 0x1fcc63d8b2512d6 0x36a44668927104a) (w 0x2c96129865305a2 0xdfc6cc88a3106d 0x249c51b8207020a 0x2c942cb859b14b2)) (q (w 0xc4c53d8339052e 0x1a2427b84f309da 0x369c53f8d3d150e 0x22c214bc9ab13c2) (w 0x1e046014837955e 0x2daa427c2bf109e 0xa5c05c884f048a 0xafc15d8da714fe)))))) (q (q (q (q (q (w 0x1a2430886310536 0x156466c40b9950e 0x173c551857d06c2 0x2eec493813912d6) (w 0x92c12a83930226 0x1ebc43182830512 0x140c46688c10fe6 0xc4c48b873f0c3a)) (q (w 0x2a1c39086530536 0x1a2411087151a7a 0x4e605c89c71356 0xb0403f8103168d) (w 0x81c5d482750726 0x166c52c8927146e 0xa6c15f81390b2e 0x32f209ccd3d0c62))) (q (q (w 0xa6e40b82978f9e 0x4e609c8b0b14fd 0x94c15dcda50505 0x1c54110813913c2) (w 0x194c18980b9138e 0x2e654389ab0d12 0x1cfc1d4859b1171 0x1fbc6d288c913c2)) (q (w 0x194c27b84f309da 0x33ea09cc70d0e42 0xa2412989e10752 0xc4c11081390506) (w 0x194c27b84f309da 0x29fc69e8a871356 0x4e634480b90cf6 0x27842cd8da911fd)))) (q (q (q (w 0x271c1da839f1172 0x2e433d8a7f0272 0x26ac3448a871a7a 0x13dc27984ed0626) (w 0x4e6159828e8173 0x29ba05ccb9b0171 0x181a159c0b91a9a 0x30fc6b442bf8412)) (q (w 0x13cc27b82b314fe 0x224a159ca8709da 0x4942bd42c1824a 0x13ce20c885089db) (w 0xacc05c8dad14dd 0xe1c37887748173 0x1a14345876a8567 0x18ac6a7862889ef))) (q (q (w 0x4a6094857c8cf7 0x3042344c0f708f9 0x3dc0bc468b80aa 0x35423e484f826a) (w 0xe8c4584035806a 0x32dc3ba40d58696 0x218c4668825024a 0x44c6c248519182)) (q (w 0x23fe1a583949163 0x185a2bbc5770701 0x2a0a493c2cf05a6 0x2a1c4fd878509ee) (w 0x1c5415d40b98172 0xaee32982530442 0xdba035c79700d5 0x1646aa44f78df6))))) (q (q (q (q (w 0x1a1c3668a7a8f2f 0x25ae60a80b90d0a 0xd724d5c0ff02ed 0x1c541ae49c795aa) (w 0x1c544e349e18442 0x1e1c52c49c78442 0x25ae4b58a7f150e 0x25aa4fdc0330481)) (q (w 0x1a1434386d10a9a 0x13b205cca7b0172 0x127c04c44ed8b82 0x9443ce425584aa) (w 0x2a8c1b046858ff2 0x46409184188d0f 0x28de1d3846c92d7 0x494020803f0565))) (q (q (w 0x96c3fa87e48567 0x28de21f8a368fcb 0x5e252cc1091789 0x7e44d54a6f8206) (w 0x76408f8d849357 0x127c2bf4a7b8e3a 0x181a53fc96b0832 0xcc0884a8383ea)) (q (w 0x3282088c87d0dce 0x8043004a87881a 0x25c41cf8c789617 0x8044b24b2593ce) (w 0x15342644b6b83d6 0x150c3714b9b8cc2 0x2f1603a88849777 0x304634b866b0da9)))) (q (q (q (w 0x216260ac40d08dd 0xb0a127c49d049e 0x2e41cb8439087a 0x6cc34682ac987f) (w 0x6c01041b38ee6 0xab618a87f88043 0x1a5218ac6bb0c99 0x88443a835b05a6)) (q (w 0xd0410d822a8d2b 0x1e04500422b8442 0x7ec57c4c798f12 0x24e420989d0996f) (w 0x34f61d4817699f7 0x280c53089e9040e 0xc5c1564d55925e 0xba40358284855b))) (q (q (w 0x8543ce87f9055a 0xbc417981b880d7 0x327c03582828373 0x104c235406b842a) (w 0x28617b80a085d3 0xbce4e7887d13d1 0x27a454681f90369 0x6d605c892f12a6)) (q (w 0x2a4a17bc3b506ed 0x6d450142f385e6 0x86c1fa835a836b 0x18f6129863c9ad3) (w 0x18a26d3c6fd0c51 0x19643144da98dee 0x36be00e82849b5b 0x36b26d8c6a50481)))))))) (q (q (q (q (q (q (q (w 0x2e41614dad8c1a 0x29e05c80a68587 0x233a55fc0b9157d 0x2e45c948cf8172) (w 0x101e05c84069727 0x2e725b7c0b916dd 0x2e42004b9d8172 0x2e2605c8b888803)) (q (w 0x3062463c0b9118d 0x2e44044c198172 0x2cb605c8b2c9013 0x31d2639c0b918e5) (w 0x2e45b84c758172 0xe6e05c839a96e3 0x3a5f6c0b917d9 0x2e464c400f8172))) (q (q (w 0x323e05c8c8e9933 0xc8a594c0b91651 0x2e400943238172 0x5605c80148027) (w 0x14da0c3c0b9030d 0x2e40ad45378172 0x17c605c85f082b7 0x21ca36fc0b90dbd)) (q (w 0x2e446e48738172 0xaa605c82a891bb 0x35f2635c0b918d5 0x2e46b94d7d8172) (w 0xfee05c83fa9ae7 0x244a05cc0b91731 0x242a5ccc39f076a 0x36ce452891f03ee)))) (q (q (q (w 0x11da45ec00f1179 0x5445a44778826 0x544424db5801e 0x14e46b9800f1b6f) (w 0x14e428b4db98a86 0x7ac4724dbb8a86 0x28da0f4c1e903e6 0x31546394dbd866a)) (q (w 0x19dc5a04dbf866a 0x7dc4984dc1810a 0x22f25b5cb6b128a 0x233245ec0150026) (w 0x2bc42324d4b9a96 0x100c5784dc3957e 0x3c00a886c9b8b 0x371e18e8b2890db))) (q (q (w 0x2bc260ac40d182a 0x372623784690872 0x100c63a8af11921 0x182c30b4c919b92) (w 0x229e33888a69b97 0x36de00780131b6d 0x23926e6c0851641 0x182c30d41e383c6)) (q (w 0x374633b8c369b9f 0x374e19b86770549 0xb0a09ec13d163d 0x32f258fc3210656) (w 0x8044ae4dd5823e 0x7dc4ad4dd783da 0x47c0e78d849bb3 0x24ea6eec71d1bb7))))) (q (q (q (q (w 0xb0a6efc20703f6 0x28da221c4450886 0x8d445344459b8a 0x1d463a88826914f) (w 0x209e2a686770da5 0xfbe1f7822506b9 0x36d2436c01310d9 0x10e41614a378026)) (q (w 0x371634686169b6b 0x370a6f0c2671a8d 0x276a6e1c1ad031e 0x35244134dd99bb2) (w 0x37226f1c3350cee 0x1dc5ad4445888a 0x10346198b169bcb 0x11160fb84449867))) (q (q (w 0x34d43388af1054d 0xca455f4de7846a 0x36d2194c84708de 0x1cc14e4847887a) (w 0x19b41244db584c2 0x369a6f4c29d054a 0x369e42f866d0d2e 0x37ae6c18249053d)) (q (w 0x11aa6f6c53b0d81 0xc742004def8dbe 0x288a200cdc9118e 0xe6a463c1490286) (w 0xe6e1a58ba3187e 0x20b61a5882d1739 0x374a5d3c231174d 0x4dc5114dd38106)))) (q (q (q (w 0x2c546e14df18262 0x1aec3224b158816 0x1dd656987748c8b 0x2752569c12502bd) (w 0x176c60d4dc38bb6 0x1d6434e89d49837 0x1af43684df38ee6 0x1a5c336862a9beb)) (q (w 0x373433b8b1c9bef 0x13ac2f44b1d810a 0x37ee33a874a9bf3 0x9da6fec0731141) (w 0x6742fe4dff80b2 0x139c27585090c0e 0xe120ceca130ed6 0x8b416142b18562))) (q (q (w 0x38061b88377069a 0x11ea5f9c55117e5 0x209a453c8a71456 0xb0c4ea8e038d7a) (w 0x1d6c3ac869d163e 0x15345aa876f0ee6 0x2a5436b4e058cee 0x382610084009c0f)) (q (w 0x2752638cc5f18e1 0x18b2705c5390a86 0x4c44504e0d8dee 0x204c0af4131826e) (w 0xa8c17f8276826f 0x5244424277854e 0xbc46764e0f8286 0x384e2a486069c23)))))) (q (q (q (q (q (w 0x382270ac5450da9 0xf146fd4e09874e 0x38663c28a8c9c2f 0x386e393872b13bd) (w 0x34ea70ec3c515b1 0x31a69dc49f093a 0x2afc5d74e1f8156 0x7bc19484110806)) (q (w 0x2d742098dc68653 0x2e1620f8b84975f 0xcd434f884708cd 0x261450e4e21874e) (w 0x216c24c4a1d800a 0x132414982991bee 0x37de2a68b210f82 0x8aa711cb430ab5))) (q (q (w 0x2e2c2be421f843e 0x2e2e1808b288457 0x224444487f31c45 0xd0430582210c2e) (w 0x38960f28b949c47 0x1a5659787570d29 0xc8a581c1e51605 0x7cc647846d0806)) (q (w 0x103464e4c8f887e 0x26766b4899c9c4f 0xeac4da4e298f5e 0x1ebc1ad4e2b876e) (w 0xd6c1b188749c5b 0x38be337874290eb 0xd82718c6b90bcd 0x1d643b7421f843e)))) (q (q (q (w 0xc7e041831e9c67 0x2afa71ac81302c1 0x38de3b684670d3e 0x18ac208840d1a9d) (w 0x1a5c61e8e398c52 0x1bdc37a89211252 0x38f60fb89569c77 0x26da71fcaed1391)) (q (w 0x1ae43694e419302 0x27542d286df1c87 0x353c69887590eb6 0x1a5c314862b0916) (w 0x18b2698c65b0c1a 0x18b26a7c6291b62 0x19226d8c493047e 0x14ec36a4e4580aa))) (q (q (w 0x1d6436f848b07f6 0x294a723c62b0c52 0x26b2724c9a30cae 0x99c6424c5798ae) (w 0x392e57882a4990b 0x30f406786fd1c8d 0x264c5364e478d2e 0x1b3434b8a6c9327)) (q (w 0x31d44d986bb0cae 0x3936201864f0dbe 0x393e4e186571329 0x26cc723865714d9) (w 0x2340d24e518c9e 0x19ac723408d834e 0x1b645a28386834b 0xe9c22241a78dba))))) (q (q (q (q (w 0x1b664698846888b 0x294a5a2c54d1821 0x391e52d8c11834a 0x11aa729cabf1bdd) (w 0x6945364dc79b8e 0x33c60e68cf09cab 0x209a72bc3a708cd 0x276c4ef8e598d76)) (q (w 0xe9c12f8dea9cb7 0x397606786de9bd7 0x1b343ac86b901e5 0xb7416b8977187a) (w 0x1834315867b0c52 0x27d44fe89f70d2e 0x193c13c86570caa 0x38c62538e308c57))) (q (q (w 0x2c7c1ee83db1a8d 0x2dde2458b769cbf 0x14da721c53b1c85 0x1bd43ac89d5094e) (w 0x398e35d82c29cc3 0xb0a732c6b90a2d 0xaac3b98e678d3e 0x39a63b786fd0eb6)) (q (w 0x1b32675c6b919d5 0x1a7428b4e6b85fe 0x372e3298dca9cdb 0xc247354e6f911a) (w 0x1bdc6ac8c3c9cd7 0x356633486970dea 0x179a738c7590ee1 0x196454d4e738496)))) (q (q (q (w 0x24a465989e29537 0x1a34646835c9ceb 0x176c2fe4c8d87ce 0x1f2c5814e778a72) (w 0x39ee351876a9cf3 0x19ee3b586fd0cf5 0x58a5becb7d0af9 0x14245094e7d80c2)) (q (w 0x3a061ed841a9cff 0x18ba73fce7f0ed5 0x35ec3e44e8385ba 0x86e10d835c9d0b) (w 0x3682018c0310a1d 0xeb409e450f8696 0x36863308e30827b 0x235a4c7c3ad131d))) (q (q (w 0x1cac51348d78ca6 0x4e61da8138944f 0x3072432c70f10c9 0x1c943d04e3183da) (w 0x6f638781bc8f43 0x33aa155c7350555 0x1c3448b4ceb8cc2 0x19fe38a867e922f)) (q (w 0x252a4c5c59b1315 0x11d4279494b8e52 0x18f6394863c89e7 0xfba276c59909d9) (w 0xecc41643ef8e2a 0x379e1d98de6905b 0x30526e4c3a71b91 0x80446e4c158766))))))) (q (q (q (q (q (q (w 0x10061d3840091bb 0x3242194c3bf0651 0x1cac4284c91874e 0x128e23a84a290a3) (w 0x36fa53dc59b14f5 0xecc58a4dbf8766 0x34ee23a8d3a962b 0x34b20d3c729034d)) (q (w 0x95c1754d2d968a 0xace39582b285d7 0x388a6eec0eb1bb9 0x1cac1154e238ca6) (w 0x2ebe1df8bae8457 0x29fa2adc2210ab5 0x11d41274a7f8e4e 0x105c0858bda849f))) (q (q (w 0xb8c57686a888eb 0x14343a586210ede 0x1bd43b586f90ace 0x1c546d24bdb8e8e) (w 0x36fe0fb8dbe9b4b 0xbaa58ac1eb1629 0x166c6ee42eb8e52 0x3a1e38c8d769bbb)) (q (w 0x37da711c7151c45 0x358c61e4df78cee 0x1bd43a14e898d2e 0x3a362ea85fc9d17) (w 0x399a4c1c6731305 0x3a3e3b787730eb6 0x1af43694e91880e 0x1d6451b4e938a76)))) (q (q (q (w 0x205251bc76f1662 0x1d640ce4e6f9cde 0x3a5e56a894a9d2b 0x3a665a187ef0ab5) (w 0x3a6e39883ab0e8d 0x22541c385730c79 0x18ea31ec253103a 0x207444a83810ae6)) (q (w 0x1c041ce45738e4e 0x17546e14e9d8dea 0x2b6e3358ada9b87 0x18ea74fc07509a1) (w 0x64c1f24ea189ae 0xf963d887c88327 0x368472182ff04e5 0xea443947b18cc2))) (q (q (w 0x1ec648c87b09d47 0x253a48cc49f0b05 0x1bbc5d64ea587e2 0x1dd6092872b0eea) (w 0x3012753c6af09b1 0x372c5394405880a 0x4b45be8c7a9d53 0x370a5bec72b0b9e)) (q (w 0x7c430386010a92 0x32661da8c989d57 0x370c3014ead840e 0x154418f460383da) (w 0x269432889a6863f 0x195453b464b8c96 0x33ac28b4eaf9366 0x1802758c6f50eb2))))) (q (q (q (q (w 0x1bd43224eb38baa 0x18346ab8a9a9d6b 0x29b43288a769537 0x270c32889c49aaf) (w 0x2b9e5738a549d6f 0x248a75cc1491141 0xb0a75dc9210ca2 0x299a75ecb711972)) (q (w 0x1bf43b74c0d981a 0x3b063a1892a9d7f 0x884597875710e9 0x2a7e54f815e90eb) (w 0x2b3208cc5590232 0x353451d4acd965e 0x3b16019856e9d87 0x196c2478b691a9e))) (q (q (w 0x2a6c57f4ec78c1a 0x8a2764c6590d2e 0xeac5ed422981f6 0x23e464789649d97) (w 0x1b4a647c1dd039e 0xce463a8ecd8d76 0xce41744ecf830e 0x2cbc431868685d3)) (q (w 0x2efa343c7cb0f92 0x3b32768c4971d8a 0x19847348c7508c2 0x3b3639a854d15f2) (w 0x25bc5c18dc30c01 0x25ea769ca5d158e 0x57403489030412 0x29744d78ed3023e)))) (q (q (q (w 0x19847344ed593fe 0x19847674ed78e6a 0x241c54685511d9f 0x28e476788f49db3) (w 0x23d417489409d9f 0xff474e42e99472 0x241c2a78a8287fb 0x2da2541ca6112e6)) (q (w 0x31a76dc60d0cb6 0x2ae05581c90a46 0x32bc76ec10f0ad1 0x3b7e3ac855f1792) (w 0x239a279c04109e5 0x3b8608f895700d2 0x2e2e2348b8b08dd 0xa7c6c182e10491))) (q (q (w 0xc0618082c29dc7 0x1bfc3ac8ae313a9 0x134c2af8e0a9dcb 0x382e2488081195e) (w 0x15ac01680d10539 0x1c1c1a88af11afe 0x22fc1ca8143118e 0x1cd41d384f9087e)) (q (w 0x388436a402d84ce 0xfd43fe48bf866a 0x8940014ee787d6 0x7430d400386b6) (w 0x1a744be8ae29dd3 0x3bae2ac87e892fb 0x1bfc2b08d17021d 0x3bb62478c2f0ade)))))) (q (q (q (q (q (w 0x3baa777c0fb1445 0x35ec449857d0862 0xde4002872b10c6 0x1c546c04eeb824a) (w 0x2cbc7638a691b03 0x26bc51d8341103a 0x3b1c3d08a909d8f 0x156410f4ec7824a)) (q (w 0x1704215857d0db6 0xe1c1288379000a 0x368c54883410e56 0x1f245978a9510c6) (w 0x166453e81250f96 0x3acc5c188b8843f 0x17ac4858db31062 0x181c50888b884a3))) (q (q (w 0x242c6d98eb31082 0x375c49d4ef18bd6 0x37e62738df89baf 0x1254009801508f5) (w 0x19843694497892e 0x3bd61008b8a9de7 0x16ac28888411a35 0x340c58581ad035e)) (q (w 0x3bde4a084130402 0x2e7a73ec1231cf9 0x13b25cfc7590abe 0x218c4498eeb0092) (w 0x3bd2775c5c1024a 0x1b7c6394ef58826 0x13ca77cc4110806 0x13ce2be857f0b7e)))) (q (q (q (w 0x4a22dfc1251769 0x9345bc41298ab2 0xd445dc4bb58862 0x3a741ce876f0ed6) (w 0x3dc08188ba9773 0x141c29280129df7 0x4be0978cd68a0f 0xeb47348e5f1909)) (q (w 0x149639a866304ce 0x1a341108be113c1 0x2f8642f876b14a6 0x21d447980e115d5) (w 0x294c110861699af 0x15ba72fc68d0d2e 0x1d8c1ad4efd81c2 0x392411088f30ec7))) (q (q (w 0x321277fc9a314a6 0x32161d48663066a 0x394a780c847119d 0x1dbc3b9875b0d3e) (w 0x39c07787a49ca7 0x6460c88d1a9e07 0x6b2781cf031dcd 0x250460d81010322)) (q (w 0xf9c51a80e11e06 0x3c161a089e08323 0x20740d08b2f1b01 0x4b41a08aab07be) (w 0xdb47728d7c9e0f 0xcd404284671c86 0x10cc7838ab5135e 0x6945348ed713ca))))) (q (q (q (q (w 0x7e44a7872307ce 0x24ac4ff81ef12de 0x9b405a83109afb 0x118463a8e430d76) (w 0x3c261018ed708aa 0x34c453489c71555 0x27941a0835704f2 0x3b9463a876e938f)) (q (w 0xcd40428e4306da 0x27fc4958ab5135e 0x279421989c69e17 0x35f4784896f138f) (w 0x3c2c4ff892b03de 0x5fc07f81ac9afb 0x4b478383df129e 0x27941a087230866))) (q (q (w 0x394c4b7417f87ce 0x3a8c1f3817f1e0f 0x11ec13785e682ff 0x15a42b380f70972) (w 0x34ac36989d50abe 0x31d436f86bb1d26 0x271c4b78e530806 0x35f47518d9d02fe)) (q (w 0x3c2c13c8d3114d2 0x24ac54489ff0cc2 0x165c2cc878b1a9a 0x9be1ab85ef0bee) (w 0x353413785971521 0x10d62cb843484df 0x11b4237830518e9 0x15a402a8d368973)))) (q (q (q (w 0x271e0bc8c5f02f2 0x119c22482b90491 0x288c1f38261034a 0x38407b8103011a) (w 0x6ec04d809d138e 0x207441187d50fba 0xd04219812d0716 0x29f41ab857113ca)) (q (w 0xca44b782a705de 0x240c5ae894f0496 0x19dc15284b90406 0x1692046c335010a) (w 0x388445f876d0eb2 0xa94046825f18ea 0x26bc33b8335010a 0x27fc4958215156a))) (q (q (w 0x694208867a811b 0x1de42b9409b8d2e 0x182c4f08b2f0c7a 0x27612983410ca6) (w 0x388a04dc66b0135 0x80c346890300ca 0x194c142817f0ee6 0xf9c6d282530442)) (q (w 0x15a20bfc9e5013a 0x281c5118c0f01ee 0x31d422a8880842b 0x1bd43808c3e8973) (w 0x12e43b9876f0d3e 0x3a8c6ce8a07042a 0x1a7c42342158752 0x5fa31ec4670daa))))))))) (q (q (q (q (q (q (q (q (w 0x9e404d8a69042a 0x10d44ff8a91011a 0xd5c2f785f70bea 0x165c53985991256) (w 0xb52046c26f05de 0x234544417f8116 0x2b644d6408d8b2e 0xb543d98ab485ab)) (q (w 0xf0c56542d58bd6 0x10d64fe892905df 0x227420f88251295 0xc4c1f3884908ce) (w 0xaec04e83f507d6 0x215c6b68a67129a 0x27f428083c30df2 0x1c8c73a8a711252))) (q (q (w 0x23416a826f086a 0x2dfa16ac5990b2e 0x2cbc3f78573089e 0x10d63058253102a) (w 0xb522f7c0e11435 0x26ca16ac5eb0f66 0x2ad459e878b1c3a 0x24bc1e18a028beb)) (q (w 0x1a343ab8dca8bef 0xf9c424876d112a 0x88404e83f507d6 0x27444fa893b0e2a) (w 0x1de61e18d6d13ee 0x38ec4898d330139 0x17dc3bc8923122a 0x1cc438b86f90dea)))) (q (q (q (w 0x27823bcc2790e86 0x194c21a895307e2 0x27a45368d6d0682 0x112c3c583c714ee) (w 0x17d413c8d590ef2 0x19cc3a186f90e62 0x165c2cc82d515da 0x236046826f06ae)) (q (w 0x56c55782b70489 0xdc420287010e0e 0x10341da81a506ee 0x1bec41b426f851e) (w 0x285467f42d58df2 0x101634b848f0cd6 0x2bf4544826f09a9 0x16642f5892b1396))) (q (q (w 0x26da21ac08d0b2e 0x27222fac3c3077a 0x27223bcc74b12f2 0x24a470e8779077a) (w 0x1f563c589ce8ef3 0x20de4c18aed0bea 0x2452440c9790e95 0x244457683b71676)) (q (w 0x23421a8779106e 0x3bc33f408d8b32 0x1de62af8566886b 0x25e654487871519) (w 0x224a4c1c3f519d9 0xf940af49c784a6 0xf96092834104a6 0x368c1c383f51c21))))) (q (q (q (q (w 0x1f245978a95037a 0x4941a0815f0f96 0x156a50ac0eb0e3a 0x1fbc44c8d8101de) (w 0xd0440e8821165e 0x204e40981bc9677 0x18cc4324b3d82be 0x218c44988c30af6)) (q (w 0x6f2319c811165e 0x361c6bb4b5d99de 0x317e1a0865504a6 0x208c3e488691575) (w 0x4b40ed8da31af6 0x15546778c889577 0x208c434857d0db6 0x2d6a676c12d1556))) (q (q (w 0x15a2699c3bf010a 0x1d642af85b1153a 0x288c1308de8953b 0x32bc2b480f702de) (w 0x25c35e83109a6f 0x1f7c1c581bb0496 0x1a7443589d5104a 0x1bfc2aa876b0afa)) (q (w 0xefc2368a9d1a6e 0x24ac096834106ae 0x10442e084331576 0x75420186df18ea) (w 0x25e4b78413129e 0x2cec1c5c09b14d1 0x25c4d7894b1a6f 0x29cc1ab8413129e)))) (q (q (q (w 0x119a04bc96f0866 0x253a6bec335077e 0x26c6b68a691676 0x94c4a58b7d0aaa) (w 0x361e2198357135e 0x31d404b83051a65 0x361c2f585710bc6 0x2aec495897914e6)) (q (w 0x2c9c54885c10866 0x34ca04bc96f011a 0x1122708c3bf1722 0x25c6be8e111972) (w 0x10cc55d892b1b0e 0x2c9c4bc808d12de 0xde45398a910b82 0x218c65d835e812f))) (q (q (w 0x57c3e587c9165e 0xd0409281e101d6 0xd5c69b83869973 0x32ee4d782530682) (w 0x7240e185ab0335 0x15a407b847b015a 0x1782056c567195e 0x3740e281c30a5e)) (q (w 0x32ec08980ad0abe 0x32e449581ef0652 0x100c63a894f157e 0x15c41f384130822) (w 0x2a442e08b270bd6 0x14d405080ba838b 0x21643df80630112 0x12742ab8ee7065a)))))) (q (q (q (q (q (w 0x15ec2be843104b2 0x218c6bd88930f86 0x57c3e487cd152a 0x3ac1fa83eb0232) (w 0x7cc4a789031972 0x29f451081cd03d6 0x4940d883410b82 0xca44958e530113)) (q (w 0xf2c0448c188143 0x2261bc83571256 0x22405dc1ef1ca5 0x23404b81c50142) (w 0x29cc5488b2712f2 0x25e6e9820c8113 0x281c14e80370add 0x2ce404b816902ce))) (q (q (w 0x17ac64883a704be 0x1b7c208884718ea 0xd7a04bc4130806 0x218c2be8aa30db6) (w 0x2863e587c9165e 0x71608f80eb197a 0x25c10a85e19256 0x17041f38413129e)) (q (w 0x38843b9409792de 0x2a8c6c0838a842b 0x1f2c3e48b2f10c6 0xd5c4d780eb197a) (w 0x14c21c5c92b023e 0x1af405784a90b4a 0x159c65789d508f6 0x3a443b786ff0eb2)))) (q (q (q (w 0x2ca23dfc1010452 0x84c42347c3864a 0x1f0c42cc4670427 0x253c1c58a078752) (w 0x25bc04b82150f7e 0x2c9c2f585710bc6 0x2a9a04bca910b82 0xc446bf8d830d86)) (q (w 0x97c59c81bf118e 0x31d421f8c91074e 0x57a1c5c4030dbe 0x1745f940a18142) (w 0x1f2c58181651206 0x26c534865310ea 0x240a361c9af06ae 0x7cc32988751cf2))) (q (q (w 0x78404d86c314d2 0x253c1ab892b01d6 0x31d420186df0826 0x7bc751409b935e) (w 0x1b0c1c5809a8d87 0x38443a8e788137 0x1bfc53485690ca6 0x137c481876f15fe)) (q (w 0x24ac04d8215135e 0x279404b843f0d86 0x25e40468a730112 0x17042198cec8113) (w 0x14ac326409787ce 0xc441018705016a 0x9b475183a91a8e 0x25c4f28735108e))))) (q (q (q (q (w 0x1704593896f0bc2 0x253c20883e71522 0x1aec20186df0826 0x32e44f2409798ea) (w 0x26e194802d1256 0x205c48187cf1605 0x884136835b1862 0x32e40758a6913ca)) (q (w 0x1aec1ab892b1a62 0x2b205ac09b135e 0x1b4c6f885a50abe 0xe2e35d86611b3a) (w 0x14ae34b86591535 0x2afc05a81ef0715 0x31d44a786df012e 0xf9c20984110806))) (q (q (w 0x25e54885c1164e 0x2d62e084331575 0x22fc10680bf0549 0x27941338c91074e) (w 0x25bc2f5892b016a 0x3c2a05ac663066a 0x9e433180b502ae 0x1efc548844b164e)) (q (w 0x25c2f585710bc6 0x1c541108686816b 0x47c0758a691baa 0x26bc1ab892b1a62) (w 0x1fd40778d68817f 0xbec35a88ad0f36 0x147402186e90efe 0x237c0dd857b0afa)))) (q (q (q (w 0x60c59787dd10d2 0x207441188250302 0x10cc0968aab07be 0x21644f242fb8682) (w 0x170431881d505f6 0xea43e18a2114fa 0x26bc05f82fb13ca 0x1efc4a781d5016a)) (q (w 0x17ac2b885e312de 0x170453e8a21164e 0x2d604b86311522 0x224c00084310fc9) (w 0x57c3e48eeb1af6 0x3ac0f083f507d6 0x18c42e08a7d0136 0xb44f2812504f2))) (q (q (w 0x394a000c3291256 0x87c0af402d83d6 0x3b5c4f2409b824a 0x24ac07581e10136) (w 0x2ec4d7802d129e 0x2d4016894f0002 0x2345488089012e 0x282000cb2712f2)) (q (w 0x11fa044c11f01d6 0x15a42b7856118e2 0xd7407082191b6a 0xd04096863306be) (w 0x15c45f2870f06f2 0xe5204bc3e712e6 0x15ac04dc6f90e0e 0x5a40b3829d01a2))))))) (q (q (q (q (q (q (w 0x97c09e8b390266 0x25c4f48c91108e 0x754044892f077e 0x104c2088c7512a6) (w 0x25cc2b88be507ce 0x194472a4097866a 0x2ee6a58864816b 0x107c05d821513d1)) (q (w 0x1c3c6ee892f1afa 0x361205dc0b512e6 0x1bfc2df81db19de 0x2ebc3b78e21125e) (w 0x2d405d89531a06 0x25e4b9870f012e 0xd7a05dc12d138d 0x2fe551857d0c4e))) (q (q (w 0x12e44ce8c0f19dd 0xea405f81130256 0xb9c6ee892f1d46 0xf9c2098c7512a6) (w 0x23343d78a29150a 0x230405d89e910c6 0x26cc3878eaf0e7e 0x2f944b98a77012e)) (q (w 0x281c497412b8ae2 0x3abc4b9870f1bba 0x4541ac8dca8267 0x361457f868d017e) (w 0x6d4681811f03b6 0x27a4095813312a6 0x1ebc3ab88630176 0x1cfc46688c31182)))) (q (q (q (w 0x29dc04b89b31d5e 0x1c3c225808d0bd6 0x1e1c4b9857117ca 0x1b3434b8ee2812f) (w 0x4ae33180b9077e 0x88447987af0ec5 0x1cfc08a88cd1186 0x4ac4d98e4d0a56)) (q (w 0x1aec0ea8089125e 0x100c63a89530dbe 0x17ac1f384130822 0x2f943878357011a) (w 0x25c3c389730ae2 0x1dbc37a85368113 0x218c445812b8936 0x2d62099cdd50f92))) (q (q (w 0x2aac41188690256 0x107c64289e9025a 0x198c099892f1afa 0x3afc1318eb48257) (w 0x4ac4a98e910ede 0x38443a412b8cc6 0x2bfc37f81150ad2 0x1cfc46181338ede)) (q (w 0x4ac4d9813d9ca2 0x2f944b980970112 0x1c3c04685eb0ae2 0x193c6c140898f0e) (w 0x44c0a18d851142 0xe9c27c825f1672 0x3ac0f08a1513d2 0x104463a8953157e))))) (q (q (q (q (w 0x2a14387844b0826 0x32c472b40978362 0x254c0f08a1513d2 0xcd44978097005a) (w 0x6c4542844b0652 0x3ac091899c812f 0x217c4f081148247 0x2b44f486ff0682)) (q (w 0x48c49781ef0d86 0x1c3c2f580bf0226 0x25c4d98a29150a 0x254c20183e7011a) (w 0x2242088abf0826 0x1ebc3c38c7505ce 0x2b64608863119a 0x1ebc07581231b09))) (q (q (w 0x2fe387873f119a 0x2784070840514d9 0x1b0c4f48341037a 0x2b42f980bf125e) (w 0x3abc39f88cd0f5e 0x26cc5148a850e1e 0xf9c0468089012e 0x31d4173841312a6)) (q (w 0x1b0c4f441238f0e 0xd7405f8341125e 0x2b411087af0be6 0x14ac39f8115119a) (w 0x254c17381231c9a 0x17ac1f3841318ea 0x28a4542870f06ae 0x1e1c04480971366)))) (q (q (q (w 0x17ac09e40ad811a 0x23404b89b30e1e 0x43c38089015a 0x632000cb2712f2) (w 0x4044c4d50f26 0x368c14b88228003 0x7841f24097825a 0x2d940e440ad81d6)) (q (w 0x2a605480ab0386 0x2ae16880bb1181 0x119a05dc0e11b09 0x395205fc3350766) (w 0x1bd418a40ab8156 0x2c5c20a8ebf1d7a 0x348c5364123881a 0x57c39f80e10e1a))) (q (q (w 0x107c6bd87c91182 0x26cc14780bf125e 0x103438e80b50156 0x126c09140ab825a) (w 0x218c449857b0496 0x2d64e782d11182 0x1f240af80e11865 0x2fc497841f1af6)) (q (w 0x10342f5828f0766 0x1b346258e628257 0x183432c8e5d019e 0x26cc05a8a6d0d2e) (w 0x4b40558a770256 0x254c0ea840d0bd6 0x3612055c9cf121a 0x8ec08a89930e1a)))))) (q (q (q (q (q (w 0x47c23388470db2 0x384106892f0672 0xe7c37388091992 0x75405589e905e6) (w 0x25cc486840d12a6 0x1d844e7897917ca 0x404685eb0ae2 0x35e2055c7870e3a)) (q (w 0x2334460882510c6 0x107c05ac71d0e7e 0x1c3432b80b4819f 0x2ae05580888257) (w 0x4f60d38d530e7d 0x5a64e78b0504dd 0x5a449781251c49 0x241c16888cd0fa2))) (q (q (w 0x17ac05f84df1366 0xdba0c6c9cf081a 0x24ba0d3c3b3045a 0x15dc2f58a6502d2) (w 0x23044128b430132 0x26cc12982d1119a 0x11040ad8701034e 0x63420f8abf0876)) (q (w 0x103472a89cf081a 0x1c040d34169939e 0xecc05f8e37157e 0x32620c6c40d066a) (w 0x389476c41b583de 0x1f440da892f024a 0x26cc30882d1119a 0x6d457f8a6c836b)))) (q (q (q (w 0x634206816914ee 0x39741224169939e 0xbb408681b597e2 0x27a4179839f0dce) (w 0x25e4206818d02d2 0x40468761139e 0x2ae04480ab0f0e 0x5a62f5810504dd)) (q (w 0x6ec35986b1013d 0x1f7446f877f0f36 0x1564033806100d2 0x14cc41188250dd2) (w 0x10cc1298bcd16fa 0x1c4061409f823e 0x119c20a88468387 0xe7c404820d0672))) (q (q (w 0x2434510809f13ca 0x24ac4d7840d12de 0x214c35d8ebc842b 0xce433085510da6) (w 0x35ec3e48e251206 0x87e08f85c30866 0x288c1388c070245 0xd2c39a80fd021a)) (q (w 0x87c4f2839f10fa 0x5a4495821514e6 0x7542e185eb135e 0x48e486894f12de) (w 0x5a62068df3162d 0x29a0eac06f014d 0x8cc2988a23009e 0xadc186830b069e))))) (q (q (q (q (w 0x139c700837106ee 0xae4224421589e2 0x1bc053821f856e 0x85407e810d1446) (w 0x5a427384f10a82 0x2bd405f820d0db2 0x48c14783350766 0x2242f18a91081a)) (q (w 0x17ac2b88b2712f2 0x2ac4e5890d011a 0x41462241238002 0x387a10ac1ef076a) (w 0x240c02e81f30672 0x1f242d28e2502c6 0x13c409282531126 0xbb43ec81b484df))) (q (q (w 0x6341cf86e70696 0x39cc44941b5881a 0x16043e486c90936 0x1d6c0348e250eda) (w 0x3bcc19c86df1206 0x9bc53986b90a76 0x7840da89e5024a 0x17044d782151256)) (q (w 0x2a440c6840d02d2 0x253c09189790112 0x405589cb121a 0x20444f04001811a) (w 0x48e33987428157 0x6d634f82d90da1 0x85649a8cb9121d 0x9be4988cb91215)))) (q (q (q (w 0xa5e4a48cb91245 0x2840af86e51785 0x251c44980aa8143 0x85465c8253024a) (w 0x43c2b640ab8682 0x54007801308fe 0x252a176c6a3092e 0xf0c57642f39676)) (q (w 0x248459d8c7a85f7 0x2ac129892f1212 0x104c14b821504de 0x2ae2b88be507ce) (w 0x3602137c433012d 0x22443f987af0042 0x194c1108e231b96 0xa5e12983410e2a))) (q (q (w 0x1c5c37a80ab0edd 0x3ac05040ab8e5a 0x1dbc18ac3e719f6 0x256c489811f03b6) (w 0x112c37a87310156 0x243a055c57117ca 0x26cc4ab893504de 0xe2e1d58aec86b3)) (q (w 0x1d0a055c0ab0245 0x191c05543e59ab2 0xcb477540ab85f6 0x224c6bd867f05e2) (w 0x1f2c3e48b2f152a 0xfac092811902be 0x85407581e107ea 0x26a449a89a5121e)))))))) (q (q (q (q (q (q (q (w 0x1cac2b889b3178e 0x8561bc80050682 0x1fe466980650f39 0x4bc5da82cd0856) (w 0xa5c5bc8285144e 0x369415d86531676 0x141a0872b04a6 0x3b02178c22106f2)) (q (w 0xbc4491865f0e5a 0x249449789091242 0x156a21dc44b0e76 0x194c44c828500ce) (w 0x251c4108da50442 0x94c056838712a6 0x112609283410e56 0x3ac0f081371b01))) (q (q (w 0x35345318949026f 0x85421d81250892 0x104c72942158682 0x85610a843b83d6) (w 0x265c224c7310245 0x13e674d891289ab 0x174476845f0151 0x1f3c0b28b0315da)) (q (w 0x2afc36f8113102e 0x100c63a831506b6 0x17ac2b883e70822 0x3ac4f485c10896) (w 0x2c0c47640a983c2 0x2b3455f87cb09be 0x2a43b6868d0d3e 0x1bd4398893901d6)))) (q (q (q (w 0x135409186530442 0x2a422489dc8153 0x33d2054c21509f2 0x2a409183158e62) (w 0xbec055843b042a 0x20dc00040a98c8e 0x8566a689c48157 0x27e39189b9013e)) (q (w 0x27c26ace2b15d9 0x1704000808d03b6 0xc3c013409f939e 0x61c369841318ea) (w 0x7cc19c855110a6 0x389437c88eb15c6 0x224c3e486730246 0x135410a812504a6))) (q (q (w 0x2ac488809f12b2 0x2a44ca89cf0b82 0x2662013c001011a 0x278204fc9b30f16) (w 0x2a61a082970a8e 0x2ae536878b13e9 0x61e4fb878b14ed 0x8564e8878b13d1)) (q (w 0x1ebc4a5844d13c1 0x2dfa226c341104a 0x22cc42a80471a16 0x13f428186b7115a) (w 0x227446b84d909f6 0xd04501844d1122 0xa5c329822104a6 0x24ec07f8aa6808f))))) (q (q (q (q (w 0x1a34023878b05e2 0x8543b082970cfa 0x2aa023c0011966 0x168c0c380470c8e) (w 0x11e013809f0002 0x41bc83c715d9 0x1dba023c047004e 0x3a7419f8d8b191a)) (q (w 0x2226c715073a 0x9c02382150892 0x13563ea89b6808f 0x37ea013c027008e) (w 0xf9c05040478782 0x79c2b4876f01c2 0x2ccc65f41e7824a 0x13e61a083f101d6))) (q (q (w 0x2e7c1908e930a2d 0x2f9427c89531d22 0x1be457181e70b76 0x24bc09281230dea) (w 0x85433a85711406 0x2ac38a8e17130a 0x2340008027008e 0x19fc218832c83cf)) (q (w 0x1f245978a951af6 0x4641fa83eb0f96 0x2eac0758cb902be 0x17041a0872b1276) (w 0xa8208cc12513f2 0x21ec124826100ee 0x8a465782b70642 0x1d0c37c81191d22)))) (q (q (q (w 0x2ac0f3878b122a 0x11c10a8a1d0cea 0x9c70b8985011a 0x36a409140ab8002) (w 0x1d6424b4119891e 0x4620f3c85f1b4e 0x19d405581198d2e 0x61a055c001004e)) (q (w 0x9c02380ab0b46 0x9c02384d50002 0x1bb475040278002 0x2a32023cbad070e) (w 0x215c53340ab804e 0x345c538894d05e2 0xf0c28086f50e5a 0x61e4fe8a791252))) (q (q (w 0xa5c10acd4d14e1 0x4dc4a68d030d1a 0x1356092834114ce 0x253468b866f1d15) (w 0x1b8a056c4d5015a 0x2b410a44d58eb2 0x26b44fe8723030e 0x61e74d89e2815b)) (q (w 0x23405589fd015a 0x17ac01387b30002 0x2b61e08ad88157 0x1ecc4e480ab13fa) (w 0x9e00085eb004e 0x24bc055c3bd1101 0x1f34227825c89f3 0x11a12ec16309c6)))))) (q (q (q (q (q (w 0x126c023c7750de2 0x1a4483855109a2 0xedc501825d00ba 0x4943958aed0ce6) (w 0x464536425d84a6 0x23412e864f0ca6 0x24344a981e10002 0x353453b408d804e)) (q (w 0x27a2046c001011a 0x26cc000808d0892 0x236000802709f2 0xedc08cce270e8d) (w 0x2360468a8c84bb 0x27f2227c25d1301 0x2343c5844f04ba 0x43de80270002))) (q (q (w 0x117c57c4001804e 0x23637a876f004f 0x113e4a98ddd12e5 0x81c10081f7125e) (w 0x29844c98c8715f2 0x21d2271ca91139e 0x9c3b944f981d6 0x24ba27ec69714c2)) (q (w 0x31cc4b98ddd01e2 0x10442018eaf0dbe 0x254c38787731d92 0x13f454889cf14c2) (w 0x427186971a06 0x335c37f8be089c7 0x230c3ab88cd0f5e 0x1406241861889fb)))) (q (q (q (w 0x1dcc37f868d0ada 0x13f428ec3e70ede 0x230c3ab887501c2 0x1a34280877889fb) (w 0x3a4c69586cd1a4a 0x295444686610d76 0x31d41ae809d102a 0x439183e708ba)) (q (w 0x295204ec3410442 0x1a74692829719d6 0x1dcc37a87590d1a 0x276c04e876f1d7e) (w 0x1cfc2cd891f0752 0x1c3c391800109fa 0x29744d18a531c92 0x27627180011382))) (q (q (w 0x11763278e690c95 0x47c37f85690176 0x7dc22f89570ede 0x166c0468af9039a) (w 0xf2c4d7890f190e 0x37143b5450181e2 0x335c4f086ff0dde 0x38428e82210eae)) (q (w 0xa1228ec75710ea 0xfd412a806b00ca 0x242447189230686 0x166c1ad8d81124a) (w 0x230c448873f0f5e 0x21d430c87ed112a 0x2482032c6570442 0x11744a389671bba))))) (q (q (q (q (w 0xa12032cc8700ca 0x1a411088750fda 0x240c3278a691256 0x3a74369824b00ca) (w 0x17a406580d30a5a 0x82422c8463021e 0x1f1c5688ed703ee 0x384241854d15f2)) (q (w 0x1d642b48567195e 0x1dcc3b7868d0dfe 0x15c4280808d004e 0x3c41e584e30e46) (w 0x47c5ca4065813a 0x7dc104895911d6 0x23343e88af9039a 0x393c643859b0e7e))) (q (q (w 0x1944e589951222 0x138c391809d01e2 0xd7456a8a1e80cb 0x2afc1a08965013b) (w 0xf9c439846d13b6 0x117620186df0822 0x5fa04ec3410139 0x1e74035868d055a)) (q (w 0x39c1a18255154e 0x278444a80e101de 0x1fcc3d78eff06b6 0x8847248a57141a) (w 0x159a156c9a314a6 0x120c4f645018dfe 0xab444888d71cbe 0x392452989a30c16)))) (q (q (q (w 0x9b43308a96855b 0xab452a87350d76 0x115447c809d13b6 0x251422e88a50406) (w 0x8841f3841318ea 0x13f439f859b123e 0x1c8c72489a314a6 0x301c057805a8407)) (q (w 0x59c0b78b9113b6 0xb0c50f8d251df6 0x1a7434f88a50ad2 0x1c043ad8759103a) (w 0x1dcc5c586f50dfe 0x247c101876f0266 0x1c8c27e873f0b36 0x47248a531346))) (q (q (w 0x80e39a8cea8267 0x270452e8c870265 0x4ce03284e30002 0x255c156c5cf0389) (w 0x104420186df18e6 0x11762cd872307ce 0xd642338847132d 0x1a7c3ad81f70dbe)) (q (w 0x11743b9876f1716 0x243c77a859b126a 0x14721acc0f1135e 0x117646688c30f5e) (w 0x186427ecd3f06b5 0x15a4241868d01c2 0x1d642af87790ed6 0x384716452b8442))))))) (q (q (q (q (w 0x9ac6e5893f1122 0x14bc36883110d1a 0x248c29585e90d7a 0x2b4448984551d9a) (w 0x3bc404e854d15f2 0x88422e873f0b36 0x3c439185710cae 0x100c36f8c7507ce)) (q (w 0x173c0e28946813b 0x27449089670b36 0x3c439186df18e6 0x100c208841307ce) (w 0x38409687aa813b 0x166c2b48ef11226 0x195c110845d0e7e 0x166c04b41c581e2))) (q (q (w 0x24844a3896713ba 0x119c20f8847038a 0x1bfc3ad81f70dbe 0x1dcc3b78b8b0d3e) (w 0x1c8c6438ef5013a 0x73c76a409781e2 0x205c63987cf12de 0x1044201835b0dbe)) (q (w 0x276075844b07ce 0x211c54a8aab13c9 0x3b5423387c9083e 0x1d6c0e68ac70dbe) (w 0x1dcc3b78b8b0d3e 0x8844a780eb013a 0x25c534892b1dea 0x25e078844b06b2)))) (q (q (w 0x47c0e788e91b09 0x218c49b89590b9e 0x24442cd873f1182 0x306204ec72301e2) (w 0x3bd404e81f71df2 0x25c4e58e4f190e 0x138c00080650266 0x1a5c335867a80cb)) (w 0x25e3088e470822 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102515896407),(1,419247152002720570091537204958547650068484),(2,1491011),(3,70124486732196270763475077),(4,8412530502476195242009),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,93696104699460626340372505),(15,13208413748962577801223),(16,10920940888539839766533),(19,1085491218207973561),(22,9335137974922719256733),(24,108313439338637),(26,896324638145159302),(35,19608222563468536569923854162829975574),(50,5132063720829551472326859455529047),(53,3300654586388159879863221498903696558469988356),(54,19948751844240868136501252),(62,7121204408760111628421),(68,16644571233),(70,9335165022911245852857),(71,107598678058756989990314020),(72,138551350992993),(75,626470506108651898697191587936),(76,13208413748962578186278),(77,950363987329343654),(79,105564391350312),(80,1906764406486521671394827677384724),(83,4422080338314117699579800034803847),(84,762647537981720837778584281129),(85,1121513417351692441),(86,16711688361),(90,2454458795566506023752210066104342),(91,927837191354376335),(92,1040433780048076967),(93,3022378648101197746874069205327894),(95,8892199942722308972713),(98,123709488226464),(102,693273021172060340957357342726),(103,3874239850849662227978777560277014),(104,108312969494662),(106,68916630855267512113897604),(110,116010960257179),(120,132506252222617),(121,981897982156210240),(124,1139548160852983981),(128,1139543210634780829),(131,8560320698774741164228),(136,626461740068109465145184551058),(138,125359358943332),(139,1026940575633997924),(140,1139547607875911861),(141,89464348029139843910148101),(144,13208413752811003355174),(145,16712122609),(148,103367511432038939214929939),(149,2454421654342791547861161648398358),(151,93696104843578564000686087),(152,716156463525953662),(155,2048763556934763688188181169250326),(156,959372835650085017),(158,2454463749140420897131271312162838),(170,7896021713497137275014),(172,9298127404179634749468),(173,9335178533707510620334),(180,76473708761166628085211256),(191,1072088717232094399419046404113),(195,136905305366582),(196,1135039063399170237),(198,9335137974922249576607),(200,23112682186380684019818481233627465109303711670278),(201,75565944255605904046964895),(203,1071984270166909094),(206,76473782543651420071706777),(210,1139543212245393596),(211,7121289988699581685929),(217,7221164273386064983183097988948036),(218,9335137999663073304749),(220,86441664302022468498087962),(222,11363739317949035880468),(224,31240428001224638872843214172353298568),(225,7674638247921714299015),(232,41211057931422660685249863994376003623),(233,26296534901074886576562205),(234,4422080338314117699586947598655623),(241,5756032705080064180249),(243,9335137994715606663337),(244,725166955476254736),(257,1085494518957596855),(264,1085491220154163353),(265,9335137974922920820919),(266,16712073318),(267,8523224525002509770911),(269,93091568025196665124528169),(271,105015575683230),(276,14295474323),(277,232759326963785807757710770198),(295,17614360255194815450199064448174727207),(296,1013416029231235096),(298,108203325431501441642864647),(301,10847144907794660253702),(302,139104932602037),(311,314463369556499307610327195673),(315,574473698252265855907775185030),(317,1139516820744863892),(320,76170185763930494244798588),(327,8265100717857529208985),(328,7859141737249454227604),(331,3984960646211910934569),(333,93392766430894901254365206),(340,981902929958592644),(341,8892375605650314944687),(342,2576158200112611528821961193136153),(343,981902380337037398),(344,484613600473864605426766289019245269803030),(345,846844681869239042170750574599),(346,14228070497),(349,38387195256937462955900969),(351,123709018349713),(352,124825059259460919339827225),(353,12483674284),(356,4828598639107266825844091419660092787478790153),(357,14430150677),(360,13872496534515737878569),(362,74659582035868850941395097),(372,76472380379411740574842896),(373,108210298305266000844955695),(374,5132036482521540800242596785127576),(375,136902150922366),(376,21103644623549703239168210948208271389),(377,31133566376633007601950749),(378,959366237774938265),(379,7121289988698641997972),(381,136905372475545),(382,128452426897000134244352014),(384,105015844151468),(394,136905774383158),(397,117655865139286),(399,8892118866382264983697),(401,106115355779217),(404,1139516819939516569),(406,3456759802610970293228846808983953707041439748),(429,1387141674136010772),(433,16979435581),(434,136904767946838),(435,9334921800491069776048),(438,8892371076208741654664),(446,4219251282054889266484086431613062),(447,959367887847751827),(448,1396149973036613654),(452,9187442420738211446838),(453,136905372475575),(457,855785096552431766),(461,9076626847213997441172),(466,16711606453),(490,11437512783995016241190),(491,118211594346631),(492,117112082702483),(495,2393557084698662332589892580884502),(496,11363757332347545362452),(497,1085493419378417797),(498,76473745654669071571386536),(503,11363649248705133297709),(509,981897982156251301),(510,6004214746011344322009370697433096),(512,869295344739156125),(514,1139543212245557396),(515,139100905914525),(519,74961333834901890245099640),(522,139104395632813),(524,1842008532686258180),(538,11363649242107862032389),(541,1139543209829195933),(545,105015642783903),(546,9335065917328345866399),(548,16712081591),(550,344406632938971072112178730177760651026468),(551,3205006992754848918030828163211289),(553,136905372770488),(558,933483262038102802707666870313),(568,127008023158934),(569,125908376780947),(570,1139527816062607517),(571,76473413554707504536199316),(572,74357129229057803246780548),(573,108311694327940),(574,109411205955716),(575,116008275722372),(576,124804368744580),(578,224305472905220),(579,178125984538628),(582,112713230590085),(587,1031444175731146949),(588,1026937276964839556),(592,1468220762757849094),(593,32040297760945562395926534),(601,8191340775257029165191),(603,1035945575865442438),(604,626455997522896847766402809991),(618,1139548710541836492),(619,2941239),(620,13208364209366676987945),(621,287233222680611878381157646344),(622,959372835784401053),(623,8892199942722308792465),(624,1044962121573073032),(626,15053020595190753755202),(628,112709740839044),(630,103367843486942513972305945),(631,113809252466820),(633,465525886129827612066691675434680695463940),(634,120406322233476),(635,1112492474403037348),(636,1032518461159475434594930761753),(637,13208332683068297371689),(638,1607818055877165076),(639,117112082899092),(640,16846069956),(642,127008492937429),(643,1076480171736342663),(647,959367338091946117),(651,119860593524862),(653,1085494518219407496),(654,8458527452259363287110775373996073),(655,13909241365938074451976),(658,9335137995813104722073),(661,626463856425807725337151709225),(665,314463368375831114154378469384),(670,7637744768020833730696),(675,139104999022653),(685,7261835529744121302002566739337220),(697,8437739917780722073242583626604582),(700,103367843595034403728408646),(701,12617996333166656798742),(710,122060220711062),(713,123709488226454),(714,9187523500931043066009),(720,115461233888888550155075646),(721,16712081639),(722,1117025213370474616),(726,7933050317332106633369),(727,7121271975400382447766),(729,1135043454063018081),(731,14430150861),(732,15827450544176243048456),(735,819741999438700567),(739,2576128491667288936085707345477676),(741,124808865546388),(744,127008022667411),(753,123160269340830),(755,1071984270166769830),(758,1139548157094830229),(759,1139542662422634517),(760,869295895300268177),(762,1121498022309003316),(763,1121498020497063960),(769,74961702787801061480702072),(775,123709487833223),(777,2454463750953809558968432324689928),(780,107598382910851808959569961),(782,4464598511229095051300),(786,1049447026616762533),(789,76471642451064060195110953),(795,16712081623),(798,5132046386948180423032405784715440),(800,1044962121103302852),(802,74357830281905344559308966),(803,9335174030110768922792),(805,1035953269896061033),(832,136903627645109),(833,14499708363666732302394),(834,17613609726801645310645872814238875652),(836,7859209275848755560580),(837,828754151395762311),(842,8458666062551884109352313714712596),(851,8449626711987856973988),(852,1080994217999302828),(853,1135039063399170220),(854,1135037413527748780),(859,1648386740299874350),(863,131957436235982),(864,131407076245678),(871,8892402627796626940069),(875,1396180210076278806),(876,9334921801040758481065),(879,132504104681649),(880,108202698242201285109932073),(881,131956026753228),(883,1139516820879220900),(889,11363865449525263376434),(934,93998484012079937745469490),(936,126035128804232467466305562),(938,89464348038143194538647559),(939,3416421),(943,138555311210682),(947,940872213290279993158461399100),(956,14698586308),(967,15369674773),(971,1108003719927357575),(972,11437553313091718209561),(973,1769950938648330244),(974,1787965337157812228),(975,959376134184804486),(976,11437553318590417379350),(977,118211795656837),(978,1823994134176776196),(979,959375034069352613),(980,9224412492627606724791),(981,36572293687334791498874900),(982,3514653),(983,3547445),(984,72846304040967189415919769),(985,16107962433),(986,1044949476517675141),(987,8560316187477793636484),(988,609136625549358428175966994566),(989,15436906723),(990,16711590057),(992,127557309087877),(994,8560316187478465282246),(995,132506252222621),(999,3514649),(1000,3547417),(1003,959382182505652371),(1004,846777897163571333),(1005,3383583),(1006,3514655),(1007,3547423),(1008,1044961021927227590),(1009,9335178533160573640914),(1011,3252519),(1012,252559716987521837668862312452),(1015,3481897),(1017,3547433),(1018,1769972931565568044),(1019,126034501461787381667758092),(1020,1783483730447679532),(1021,126035017979635242799349786),(1022,1819512527466643500),(1023,1842030525603495980),(1024,16712122580),(1025,1121531562716307637),(1026,1040453574142902404),(1027,136905708019893),(1028,1085473625350774944),(1029,123708817055904),(1030,9335178518315958476981),(1031,1139547611097374901),(1033,10367615137968720093204),(1036,58337681405931763667304593),(1037,93998262606108460088836164),(1039,3137847),(1042,3547447),(1043,1085498367180931241),(1044,126035018231867610875183154),(1045,7895918079571503816727),(1046,9076667382909313130665),(1048,123708950970527),(1049,1035950524204638342),(1054,3547457),(1055,3187055),(1056,15101190304),(1057,84628054139606348930883592),(1058,136904768413865),(1059,106115691372716),(1060,886396201694690895436865437737),(1063,7933059319581075726472),(1064,113944505517487427246546969),(1065,9335137996364538290321),(1067,16711983288),(1068,76473450290566917829091504),(1069,9335137996365679403184),(1070,828761847977156741),(1071,139105000104165),(1072,1022571721747150195846537592854),(1073,3383639),(1074,13872496536165005320245),(1075,8892393620597305114799),(1076,3514711),(1078,981897982156013608),(1079,1026900988382969956),(1080,116558031536260),(1081,9335137974922451017888),(1082,126039851215756278637076500),(1083,869298644079050780),(1084,9076843046387410083975),(1085,864771401797632064),(1087,8892375604549595537584),(1089,3514721),(1090,1134987379439861884),(1091,7932928714642126086279),(1094,3481957),(1095,2924825),(1097,124825059259460919339827222),(1099,888879335660382870523494055958),(1100,3481959),(1103,950343643813716100),(1104,80273342496894),(1105,828750302635262087),(1106,869283249036984350),(1107,69217792390001096586739844),(1109,131951194325124),(1111,1652857348336697348),(1112,3062943467308501087721963707899924),(1114,819735405523927094),(1115,1108003719121903763),(1116,981897982155882520),(1117,1008886589873487968),(1118,981897982156111924),(1119,626470506219260305545947963561),(1122,68915560935102388437680260),(1123,9150409306713055330424),(1127,8523251547150365327510),(1128,569517405582540486678446145689),(1129,9334921796642577686697),(1130,3416445),(1131,13134545706772720951337),(1132,3383679),(1133,14942159953224739758086),(1134,8892344059559383851165),(1145,126034354072493372836585513),(1151,9076653869361651949734),(1158,139102516584605),(1163,36573806527533662142373929),(1164,846786653983331404975054176263),(1171,107598678058756990325727277),(1177,299617156656059775173943246868),(1182,7933032305682778628231),(1183,14295400582),(1189,11437445230550093045801),(1194,93696104915636158038614038),(1199,118211795656857),(1205,15089828501747556081668),(1210,9224480048822248685746),(1211,139101979844796),(1212,16644964449),(1213,15100805265),(1214,139104395894989),(1215,1121523861839069224),(1217,2555846072693576652371703890165789),(1219,257522057164172478927826354196),(1220,886434589627921210525738639456),(1221,84629271876933285769805832),(1222,16913399929),(1223,8560113501852780404871),(1224,968358042658701438),(1225,1026913082473914473),(1237,7859182271293958594710),(1245,1085493419378909320),(1257,15369691349),(1258,1117012568181407864),(1264,11363649245956354228265),(1270,139104060350660),(1277,810742502202318997),(1285,8560329705973257527462),(1287,1108007568822427798),(1288,139102516814029),(1289,1139548160786202828),(1291,70126147164355531113824388),(1292,7859141737249454194841),(1293,1139542662422634644),(1295,11437553330685045284895),(1297,1116972980930379896),(1299,1396163716931960851),(1301,8449437547607555735699),(1307,9335137982069545025590),(1316,120410819035284),(1324,125908376854661),(1330,299612623073582792313586130969),(1335,7859141721854412128389),(1341,299616552193145467007030992916),(1343,67963718123630520544414784668303507460),(1345,69275675246608),(1347,9335079428127295185064),(1354,3383607),(1356,2393542229418190921537392270819348),(1358,76472749431399451207123100),(1359,2393557092557860895820887300947988),(1360,8302039248048467902494),(1362,16846069908),(1363,139104060350612),(1364,11437512784544503603222),(1365,11437373172956055117855),(1366,70126147096801536703266948),(1367,117112082702469),(1368,135805055705236),(1369,93091568025196665124397081),(1370,833231906056503320),(1371,16980566252),(1372,9297884160865784561694),(1374,833265441161150488),(1375,106115691282591),(1376,7121271962204766388360),(1377,108203214782563847118823494),(1378,117112082702489),(1379,9150310206077084893214),(1380,455608181404255965171851526174),(1381,16711614590),(1382,126034501659974902867107860),(1383,124825944730198607066185750),(1384,16175079646),(1385,84628054391824421409202196),(1386,2548021),(1387,36572293687334791633207316),(1388,16711614633),(1389,1139543212245663940),(1390,1062975421309026473),(1391,127008023134358),(1392,1121531563320582328),(1393,14295908557),(1394,122060220317831),(1395,8486529217774857560160),(1396,7932928713543084351635),(1397,117112082432069),(1398,16712081592),(1399,1112492474403037332),(1400,106115355779241),(1401,11437512780695877312527),(1402,8892199941622327484576),(1403,648587618325569545),(1404,16175079584),(1405,11363739315200122454036),(1406,1116976830227611700),(1407,139104396026044),(1408,139104060145843),(1409,84628386437713650757304337),(1410,84122639777844),(1411,131951664209972),(1412,16711868600),(1413,123709957873821),(1414,959370087072440467),(1415,136905707823257),(1416,8892199942722308997289),(1417,118210855846020),(1418,7121258456903845126292),(1419,139104999710901),(1420,3088693),(1421,14430150804),(1422,72846082495369828250099847),(1423,132503634845865),(1424,1085491218543353992),(1425,125358553636981),(1426,623980117149097099099533393950),(1427,16643973207),(1428,139100838830254),(1429,127557107761288),(1430,105015844151461),(1431,3416373),(1432,139104395829436),(1433,10367592619970448998420),(1434,1108003719927292039),(1435,1108003720128938134),(1436,7010591510958125162646),(1437,93997782959210404992327709),(1438,2454389457624683023001919437324308),(1439,122060220457095),(1440,1085495068646211720),(1441,3383655),(1442,1139543212245655728),(1443,8301904129062719357064),(1444,125908376821907),(1445,9076626847212990808115),(1446,1040432680804884615),(1447,131407076188334),(1448,8892402627796627202245),(1449,15369674900),(1450,9335137996364538290345),(1451,689133764974985270),(1452,103367622126017478889357334),(1453,8892199939422498898056),(1454,93095147369124292949631029),(1455,123708951240857),(1456,1121512867863363608),(1457,11437553318590417354790),(1459,828750302635278471),(1460,1044961022799683748),(1461,869283245211238428),(1462,122060220211335),(1463,76171182117838041390874820),(1464,139100905971886),(1465,11363716799950899028004),(1466,1031424932129874068),(1467,1139538264443338957),(1468,11437512784544503603238),(1469,11437553318590417379366),(1471,89464348029142593159110694),(1472,7859141737249454235781),(1473,15101173920),(1474,869291495843684413),(1475,1085498367650955437),(1476,76171219038349435975893196),(1478,16107151457),(1479,14228103265),(1480,869298094524981415),(1481,76171219038349435975631020),(1483,8892393620598848618670),(1484,869296445055221784),(1485,1085494518890414276),(1486,106115557138606),(1488,1139547611097505976),(1489,828761849185280148),(1490,107598678076773038438522948),(1491,9335097462319832473769),(1492,828762947488784519),(1495,1139516819939500185),(1496,58337681405931764137058449),(1497,9224227824150620070042),(1498,93696437024583479422476329),(1499,16106922049),(1500,5132058754258650952861813956640918),(1501,1080987620258488526),(1502,11437512780696078565398),(1503,8560320698775009263749),(1504,84628054238689389224984581),(1506,9297848144166145523836),(1508,9224480046622218576019),(1509,16712016084),(1510,93695551328666361425813529),(1511,1121531562716111001),(1512,1108007568553975958),(1513,869287647553724564),(1514,1121489226686472340),(1515,7932955736241568268438),(1516,11474397264393022095380),(1517,139104932765880),(1518,2353026940507877404979661744947236),(1519,118211795779732),(1521,16912425025),(1522,117658348167263),(1523,14430150852),(1524,136904835498036),(1525,12214804599),(1526,7121298997548305088657),(1527,7822122132367738052740),(1530,1013430327111630998),(1531,963857191877664901),(1532,9076811512392852299974),(1533,1108009218089869510),(1534,86869808193566),(1535,118210789040275),(1536,9150553435095270719608),(1537,869298644079460476),(1538,8412562077158187901096),(1540,138546787590241),(1541,16711999672),(1542,1080990369707925609),(1544,76473450430181255324401760),(1545,21103725755664602793293956060455157782),(1546,1139516820744904864),(1547,136353804632183),(1548,8892199941622528737439),(1549,1085491219147260063),(1550,1013428127618302111),(1551,1085491219684516000),(1552,123709756727456),(1553,389300641935207681905832873525591345864708),(1554,1135024764445753439),(1555,828750302635278469),(1556,136905372786872),(1557,7121298997547902492832),(1558,53198824209243672341971077),(1559,15369674962),(1561,1139516820946329748),(1562,950360688592978068),(1563,1085497268139466928),(1564,3088695),(1565,68009752068147399820951688),(1566,1139548160853319868),(1567,74356059178275094828253334),(1568,138552693219449),(1569,1035925232349929606),(1571,127008694296791),(1572,3914970575181383528456464190668958),(1574,1022418282630906004),(1575,968391031027835033),(1576,1085498367449768112),(1577,1067447680156934276),(1578,8892199939423304261792),(1579,1080989266169765993),(1580,1139540463466348708),(1581,16711844024),(1582,569509848836932696514374058118),(1583,299617156619166284277745000470),(1584,8449437547608159715461),(1585,9076626847213997645974),(1586,108203214782563847118823462),(1587,8523251547150365376687),(1588,1080943079768596521),(1589,9335065917328413089937),(1590,15101313231),(1591,15101255887),(1593,8301904129064263057567),(1594,139101174472878),(1595,1135011022027219100),(1596,138551351042169),(1597,11437553330685045162015),(1598,16107118657),(1599,125355601207437),(1600,16712007895),(1601,138553766912117),(1603,125356406153333),(1604,287228385538451353318900097044),(1605,287228385649131817761157406740),(1607,5132004285198932490058302759346201),(1608,1139516820879122592),(1609,132506252460192),(1610,7047444454062500708488),(1611,138554572218465),(1613,484613600473864605426766289015946265002006),(1614,16980566204),(1615,2150190453584585897409895756611588),(1616,9335079425378516115624),(1617,959381083127947397),(1618,1130538760830238870),(1619,9224480049372071608498),(1620,125908511531156),(1621,7932901679850289528979),(1622,11437512784544503373843),(1623,14295908485),(1624,869299739899117598),(1625,16711606425),(1626,869298094457921700),(1627,132506251927705),(1630,84628054238688839737745430),(1632,1008928925903593630),(1633,117112082702493),(1634,118211795656861),(1635,1108007568553951367),(1637,96716463925156081215733777),(1638,828755250907390102),(1639,9150589481488032718968),(1640,9150553451590092841080),(1641,32038895664264827462058000),(1642,8892371081157147959431),(1644,342311506240749574),(1645,14295474309),(1646,58337607596435821894566047),(1647,125908377051289),(1648,1085491220153893009),(1649,475424894619898524779206213655),(1650,7932924193449842868350),(1651,93696104730988573316341785),(1652,122060220391559),(1653,1108018014988288207),(1655,14295908373),(1656,869298093987192865),(1657,8744801651410431770822),(1659,2454463750953809617551515592458276),(1660,7859159753297432412313),(1661,9334903781686459678748),(1662,1040449725517054102),(1663,125908377288852),(1664,1067452079008948356),(1665,139104060186781),(1666,1044952224826982533),(1667,828755250437603476),(1668,127008492937426),(1670,8486529194685113376822),(1671,136355080085624),(1672,869298094457921684),(1673,138546921807969),(1674,9298127387684947132540),(1675,139104999710877),(1676,16912425057),(1677,119860996194508),(1678,1396146124343336982),(1679,93696104699460627078701094),(1680,8412679160296561352741),(1682,1008926177124515936),(1683,139102516641940),(1684,846779546632364196),(1686,76473450466227646140825776),(1687,1044962121572974728),(1689,1085473624411127961),(1690,1031430430090764457),(1692,14430150789),(1693,262474421489161483201370275844),(1694,7121267459154894831764),(1696,8377402724799867251619418779992086),(1697,1108003719927685270),(1698,2474746160557239841457292339200020),(1699,8523251547150365376678),(1700,8818588628804915822788),(1702,2040039),(1703,626467786025566774630070681732),(1704,8560050449808729636913),(1706,45340179039300745980985368),(1707,1035953267077488745),(1708,76473745681695617137934504),(1709,93696437024583479422345241),(1710,136905372475573),(1711,11474419814281224454232),(1712,122060220588179),(1713,71335183677961894706487477),(1714,9335174023512625668244),(1715,136903627546777),(1717,16711606441),(1718,117112082505881),(1719,118211795460249),(1720,1085495067438252168),(1721,123709689569415),(1722,120410818699412),(1723,13872496543862660726837),(1725,124825059259460919809728537),(1728,11363649242107862130708),(1729,8560118009301034123397),(1730,2454463750953809558968432324689940),(1732,84628054130599149541924872),(1733,16980476083),(1734,711654505246302225),(1735,9076766473646994022553),(1736,15436030071),(1737,569488991914637386073833357332),(1738,954848886466486293),(1739,1067459227310989472),(1740,869294244623491205),(1741,864795044384989340),(1742,14295441541),(1743,117111948624005),(1744,132506654990502),(1745,11437373172956055117849),(1746,89767428043307229095829545),(1749,93696436993080272397582358),(1750,1085497268072390852),(1751,89464347885020807342358533),(1752,1044961022799421573),(1753,869283245211238424),(1754,55617081744409742328144007),(1755,1135026966690889852),(1756,1135030815786934396),(1757,123709689569406),(1758,8892199938872743035039),(1759,8892344059559182409887),(1760,1085491218409136281),(1761,9150598493085333971064),(1763,9334921800491338113184),(1764,869298094457823392),(1765,107598678076772488547999780),(1766,1085491218543354009),(1767,107598678058758090038738980),(1768,1085497267669303465),(1769,1085468676608802961),(1770,84628054391823321830498329),(1771,8301899612812734611484),(1772,7121262956101197283358),(1773,20106967047813607907317098882370052116),(1774,299616552193145460409961259033),(1775,1013398437112578076),(1776,8523251547150365376681),(1777,596756620472179851530843201705),(1778,8892199939422498898055),(1779,1031430429688012936),(1780,4888516330822665503396764843049092),(1781,4706083587042524787242653369860265),(1782,1085498917272559790),(1783,8892199942722309013664),(1786,8892393607403165581487),(1787,626470505997975948301130211497),(1788,122609909473438),(1789,136905372401833),(1790,6235688627930359955582),(1791,1035937327917416615),(1792,6936804533563708219540),(1793,8892344067255428309161),(1794,76473708761177073110032504),(1795,1860050971695439894),(1796,1013416031312748701),(1797,74961961118784235552940152),(1798,1112516666678870180),(1799,9297983259302731743356),(1801,132506252320928),(1802,1085497268139303088),(1803,136905372278937),(1804,16107151425),(1805,126456051982423),(1806,16711491737),(1808,76473450488728050480898217),(1810,84628386437713650757320721),(1811,139104798384309),(1812,589388335463103144206827516688267554750470),(1813,1121502422502916148),(1815,16712122597),(1816,1013428127618293917),(1817,16980336828),(1818,11400484168065083408392),(1820,626468995062080380993931813032),(1822,8301904120267162320926),(1823,136901547163700),(1824,9335174030108284944436),(1825,1085495069048955056),(1826,74357498236005667501695111),(1827,9335061413729053474912),(1828,8412724196295184293984),(1829,70124818818631641123307656),(1833,9335137974922719264927),(1836,8892371098748797182121),(1837,596742111554387894924957450294),(1838,9335137994714264338609),(1840,5132071150585887069869311606095992),(1842,8892407130847169839230),(1843,1139543212782207150),(1845,1085497268139057319),(1846,9335137999113988718718),(1847,93393799696300595745202212),(1848,139104060399804),(1851,15101190303),(1853,139105000005837),(1854,84628054391816724827807751),(1855,1139548160786202833),(1856,7084410015749225414812),(1857,8707894651363545030829),(1858,84930507212178157044424729),(1859,13872523567109692391477),(1860,626473226634503937973179326645),(1861,16846364904),(1862,123709756670111),(1863,139104395690158),(1864,139104395575453),(1865,1085495067438088367),(1866,76473413554725100682133657),(1867,11400551742402673942569),(1868,8621046651157975999391358970568708),(1869,16711688375),(1870,1130507972356915350),(1871,1044949476048052359),(1873,9335137974922383720601),(1874,9150287688076867641397),(1875,13208945173718607781929),(1876,7221151906677142588437376442638372),(1877,9150670551775863578744),(1878,76472970819338938034225305),(1879,1035920281728655465),(1880,76473819441644816452649086),(1881,123709756276895),(1883,8486529193585601749044),(1884,6752224486341374673022),(1885,8486529178192438960152),(1886,139100369043628),(1887,16980402364),(1889,15503884408),(1890,117111143047301),(1891,2821381866107219026362251344376773698113445908),(1893,1139547609218162871),(1895,76473081441264832278159376),(1896,1044961022799683717),(1897,1116958684728524830),(1898,46528010306037885682541307775812837396),(1901,127008962683044),(1902,64383048337723666600181892),(1903,5132058764535590465852076123717784),(1904,50780714243507894331039753),(1905,586853704731351957705168593062),(1906,9335183041157240832120),(1907,14905446626656480772125),(1908,881448370657337264746679836677),(1910,76473007658783889857642628),(1911,74961259836229473207877752),(1912,76472860084831298301181976),(1914,1139534413736378525),(1915,9335065927774377246748),(1917,8265100695865148883040),(1918,14295793685),(1920,8523265057949247438998),(1921,262463237855265752723526688774),(1922,11363649245956488470569),(1923,626472622171418467728706437150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27631789fb0ad9 0x100c63a86df1be9 0x27424b853f0267 0x104437e86ff0eb2) (w 0x1a5c04b87730ed6 0x2982032c00100ca 0x7164f980978f12 0xd66032800114ba)) (q (w 0xf3c57c81710ad1 0x26cc2958a6c879f 0x159a271c99307ce 0x5423d853788fe) (w 0xf3a2bbc013001e 0x92c22683930df2 0x27a45ab860b17ba 0xc6433081d314ee))) (q (q (w 0x254c19d89070da6 0x36744b98d9b1d02 0x7c40fd82050a5a 0x166c57c85fd125e) (w 0x14fc38e845d0e7e 0x264c4d982211406 0x1a7c271857714da 0x74e643868d0d3a)) (q (w 0x145c226c52d0369 0x12242a68ad10836 0x2be42b3892f03f6 0x1d6422e873f0b36) (w 0x29b44c986ff0eb6 0x321c38e876b1366 0xc5c0bf41d383a6 0x9541a280ef00d6)))) (q (q (q (w 0x1ebc5a189e106b6 0x372c44888890fe6 0x1b4c346866113ee 0x106c19d83d10da2) (w 0x17a4477852d036a 0x7c41028ddf1b36 0x2be42a68cb715a2 0x117439f859b122a)) (q (w 0x27d4315852b0442 0x74c3c4899913f2 0xf9c1ac80650ae2 0x273a035cc870e3a) (w 0x19403589b70f12 0x154069848080d7 0xf744678d470f52 0x322c20d8e8113ca))) (q (q (w 0x3a3407081a912de 0x153457c8569195e 0xf3c295865314e6 0x26bc1f383590abe) (w 0x272c38a806513fe 0x1472077c69f0ed2 0x332a0bfc715165e 0x7344b78903084e)) (q (w 0x6d657c8eab040a 0x1824763820313c9 0x22346e5861714e6 0x253c075835b102a) (w 0x88438a89ff07ce 0x2be20e9c9af1396 0x114418c890303fe 0x180c4b7842703b2))))) (q (q (q (q (w 0x20ec0da892b03a6 0x272c4d783e702fe 0xcea0e9c53f13fe 0x390c26882ff017a) (w 0x29cc57c8da1094e 0x14fc0e9864f0ca6 0x1a7434f80ef13aa 0x26bc1ac80650d1a)) (q (w 0x2be40d48aa681df 0x74e3b5875b0836 0x1534568844d1dc9 0x2a44077876b03a6) (w 0xd64032806b14d2 0x22441f88e2880d7 0x228430c89530076 0x38407b84831ada))) (q (q (w 0x15a42b38caf125e 0x1174173873f0b36 0x29b450189930586 0x273c51489b3150a) (w 0x9ac4e840ef990e 0x25742778a1f00b6 0x149c07b816702de 0x32bc48a85db0a5e)) (q (w 0x166c2fe88410ad2 0x11740bf873f103a 0x3cc31582c30a7e 0x1e244db899913ea) (w 0x6d202dcc8701de 0x3aa2077cd6d1d4a 0xd6c40a8ceb111a 0x88438a83f101d6)))) (q (q (q (w 0x1a40ae4167935e 0x15a40ff80e11206 0x25bc0ec811f15f2 0x24ac0b3894f0c06) (w 0x26bc41d87cb01de 0x398453940ef8a7e 0x1d5c0bf8dcb0c9e 0x275438a822101de)) (q (w 0x272c53489ff1522 0x1d6c3ac805b135e 0x1a7434f86f50dfe 0x1dbc75f8b270d1a) (w 0xd64032806b0ee6 0x19637f8c2e80b7 0x16e02d806b90be 0x29544c4877714c9))) (q (q (w 0x2d0c67589db1346 0x247c2cd873f1182 0xe7c1da869d1a4a 0x3afc3b986f50eb2) (w 0x392438e8b171942 0x27cc2068a530e1a 0x452e8a610f12 0x1f6412240ef80b6)) (q (w 0x10341a586e7073e 0x23e455f84de82cf 0x5be0e781dd12ca 0x714308840d1c8d) (w 0x16c0008a5d01de 0x13647588a7681df 0x1cfc35b88c11686 0x166c28a82e7107e)))))) (q (q (q (q (q (w 0x145c75e870d11c2 0x264c3ca89e9125e 0x43b089b314da 0x3afc20a81670896) (w 0x5fe58b8759081a 0x74e2e784330169 0x255c0ecc1f71835 0x1af4369864f03a6)) (q (w 0x166c092870d0a7e 0x21b44cb8ebd0dbe 0x112c20a8abd134a 0x2c5c3ac875b150e) (w 0x94c63d82508407 0x4b40e942519246 0x944305881a83a7 0x159c24186611246))) (q (q (w 0x1b7c29f86bd0da6 0x2a1c5cc88b91d7a 0x1d643ad86ff1d5a 0x195c386868d162e) (w 0x10343b9869d0406 0x2ea128c41502ce 0xcee2b480bb839a 0x18942b6435995f2)) (q (w 0x9ee58b86ff04f6 0x1bfc2068aeb0365 0x4941ac41b3962e 0x376a20dc59b079f) (w 0x394c4ad444d8b36 0x106c49c844d1bb2 0x230c3ab81b301c2 0x195c128859b0e7e)))) (q (q (q (w 0x1bfc593890d0e1a 0x1dcc34e8203162e 0x80e20a8167081a 0x9462e781cf153d) (w 0x1b6c12881d912cd 0x193c13d80e10836 0x49429f86bd0da6 0x45c75e86df0b36)) (q (w 0x80c4a3892113ba 0x3ab4486800102fe 0x1bfc593841502ce 0x1a7458b87590eb6) (w 0x3bc02d840d0ee6 0x112c5638f0682ff 0x2a545e68a7283b3 0x10cc76a87c90cc2))) (q (q (w 0x9ec07081d9039e 0x1b7c29f86bd0da6 0x5a449589e51d7a 0x5fc4d78a91129e) (w 0x3ab458b81670eb6 0x2434000844b081a 0x59e02d80ef082a 0x20e44488a950561)) (q (w 0x4b42118451107a 0x241c4b9870d0632 0x1a345018a6d1326 0x8140f8848307ce) (w 0x15bc6938aa7039a 0x24bc38e810515f2 0x1d5c2b941699366 0x27dc30582530c2a))))) (q (q (q (q (w 0x3cc21981d30f62 0x120c286868d12ba 0x15bc55381f10abe 0x195c0828af9158a) (w 0x26644fa89150e1a 0x16c1bc81690f12 0x28620b4c16701de 0xe8c06a817f806e)) (q (w 0x15bc38389e903b3 0x80e4978105158a 0xe8c06a817f0add 0x24544e881050696) (w 0x16c0b482030f12 0x1c1c1ac416982ce 0x1c346c280e10522 0x29b44c9895303be))) (q (q (w 0xde409283cd1406 0x166c0ab871d121a 0x15f42dd8ad082ff 0x2c42ed81ca8407) (w 0x25cc2218e6d0397 0x1dac1018113023e 0x1bfc2aa855f01ba 0x1a45414203857a)) (q (w 0x15a40708a7b02ca 0x23043e888630406 0x77c75e873f119a 0x26cc4c9895313d2) (w 0x5fc536870d1406 0x166c38e8415121a 0x8643bd8c9a82ff 0x1dac1b9857d0d1a)))) (q (q (q (w 0xd6437f87070aaa 0x230c3ab88cd104a 0x1c7439f88c110c6 0x1c3432b859b024a) (w 0x36140e68af88407 0xf34092820301c2 0x195c0ab805b13a2 0x166c07787891332)) (q (w 0x2572101c70d0e3a 0x173c24d85310162 0x8162be857f0b76 0x47c4ae84430395) (w 0x14fc35e82050226 0x3743b5869d01e6 0xaf437f85550abe 0x3a742f6839281bb))) (q (q (w 0x9ac0a484430397 0x434226887b12ba 0x3742b480e101fa 0x1cfc46088630406) (w 0x24ec32b8ebd0e1a 0x5fc3c4899913ea 0x438e81690b36 0x16c0778415121a)) (q (w 0x92c0e840dd82ce 0x2792096c12d0702 0x17f4293812d03b2 0x20e429f86bd152a) (w 0x2a4421381b513aa 0x1c0c2af83e70d3a 0x15bc4b786f90e0e 0x3aac5628d27154e))))))) (q (q (q (q (q (q (w 0x105475e89af020a 0x15a43838290825b 0x29605280c28293 0x82c0b4c32700e2) (w 0x159c0188ae31b86 0xc9c0e1417f8a9a 0x275410580af036b 0x1dac34e80951b86)) (q (w 0x2b440bf86ff0abe 0x434511854d15f2 0x3af41e6814901fa 0x27fc096890d082a) (w 0x82c29781b4815f 0x17f449f8e770062 0x275429f856f1082 0x1bfc2af876b0d3a))) (q (q (w 0x105475e890d0ad2 0x3bc0b389ff025a 0x2b42018c0dd00b6 0x72a0a4caf902fe) (w 0x29a0bfc443118e 0xc9c038876b0d3a 0x52410586ff0abe 0x9ac0bf854d15f2)) (q (w 0xc407e810d1446 0x27fc75e812d015e 0x1054486816701ba 0xc6035805b01de) (w 0x1a7469286771d25 0xaf42f18aa7153a 0x2ebc19483350ae2 0x1ae63a8e8e80b7)))) (q (q (q (w 0x3bec08182491b69 0xadc19a83bf00b6 0x1c74156405b80d6 0xd044ed40af8b36) (w 0x98c12f8ae71b26 0x259455f80b10622 0x3ac69286bd015e 0x1dac4a283e70d3a)) (q (w 0x1bfc2af8d170ede 0xadc19a8a610ad2 0x247c2cd89c100d6 0x23e206eca5d00b6) (w 0x2cf40e681dd063e 0x34943278e9281df 0x5bc34e87591b0a 0x3bc1f387730ede))) (q (q (w 0x1c74092826f12ca 0x1ac15b83350e1a 0x193c45840ef8b36 0x37ac4238c8f1672) (w 0x1c3407789db074e 0x1ac15b833514a6 0x1c744e0859b14c2 0x193c3228ae681df)) (q (w 0x22ec4ed81d304c2 0x3afc71089650dea 0xb468b810901f6 0x3bc4a284131a06) (w 0x166c06e80e114c2 0x294c386805b123e 0x22ea016c06b14ba 0x434692854103aa))))) (q (q (q (q (w 0x1d64106869d01fa 0x2c5c57a87731866 0x10341d9828f031a 0x1ac15b802d121a) (w 0x33c46c2402d866a 0x233441281251b46 0x16e38e859b1aee 0xb6000802d0061)) (q (w 0x71206ec53b09a1 0xb60008a5d005a 0x2e9c58f88670585 0x19b434b86fd0eb6) (w 0xcd44338c7481df 0x79c0778c3d038a 0x297401686970cda 0x24ca016c0310002))) (q (q (w 0x1dbc4a983e701d6 0x260c6c941099a2e 0x254c33180eb1bba 0x1d6428b810110b6) (w 0x23344128da30212 0x1c7419a844b0e7e 0x3c4497859b150a 0x39646ab412d8682)) (q (w 0x1114704844e82cf 0x1ac173812d13d2 0x39b2096c0f1125e 0x103458b87730eb2) (w 0x1c340b3812d139e 0x380c035833514da 0x209a096c06b066a 0x35c49f416f866a)))) (q (q (q (w 0x157c38483550022 0x11fc1e7417f8eb2 0x4c45c800f002a 0x636643871d01e2) (w 0x5fc0c6867710b5 0x5bc35d87bb0e72 0x1ac15e83350ae2 0x7dc57c416f86f2)) (q (w 0x6d607581bc831b 0x1aec3dd873902fd 0x6c456888270bd2 0xde40b7859b1de2) (w 0xaf407883350ae2 0x33ec51b416f80d6 0x37746ec8af882ff 0x3c4225891302fe))) (q (q (w 0xcd433b8dea82ff 0x5fc4da41c3856e 0x1ac0e18c8702de 0x5fe72c8eba82df) (w 0x1aec4b4826f1291 0x2be43e3882703ee 0xcd4078865102fe 0x175467088fa82ff)) (q (w 0x2cf44b381cd03ba 0x251c1f380eb015e 0x4943ac8d170ede 0x3c40bf8921022e) (w 0x45e19a864f10b6 0x396a0bfce591d6d 0x5fc08b8d0d0c62 0x40e1816f0e7a)))))) (q (q (q (q (q (w 0xb4096806b066a 0xc3441341178062 0xcd408b840d017e 0x380c018802d00d6) (w 0xb4018833500d6 0xf9c0758c88822f 0x1f1c7028433129e 0x3c4495844b1da6)) (q (w 0x1ac0e189e51522 0x4b653489cb0e2a 0x45c096840d1c09 0x45e01680310002) (w 0x157c1f88cef1915 0x280c28b895312e6 0x7ec0f88dc10912 0x273c643892f15f2))) (q (q (w 0x14944c784b6825b 0x36745aa824913d2 0x24bc2a686771b9a 0x145a096c571025a) (w 0x47c050416f92fa 0x5fe1f380e10143 0x3a343b7856912e6 0x273c0b787590abe)) (q (w 0x2be456881cd0b76 0x4b6096859b0a9a 0x25cc49780e114f5 0x3a343868ac50ad2) (w 0x29b450181670abe 0x153433b885b0a2e 0x4b420a8ebd0642 0x5c458e847c825b)))) (q (q (q (w 0x9242af856901ee 0x7c46e68d9d0bd2 0x15a40bf895c82cf 0x1d642af8e8d0ede) (w 0x5bc4be80f282df 0x16ec0b389150b36 0x19dc56881cd16aa 0x15c44db854d15f2)) (q (w 0x82c1b48dd282df 0x3a343b78ac50ad2 0xc2407987590abe 0x2be433b882710b6) (w 0x105475e83210a9a 0x4b43c4816f121a 0x4b6203820a81e7 0x373419083371652))) (q (q (w 0x39dc2968527104e 0x3ce0798af915a2 0x4419b808306f9 0x59c6cd810f0416) (w 0x288a0b3c1a90a9a 0x3af456280fd0292 0x15a40d4809502ce 0x1a744ea8dc30abe)) (q (w 0x3b947058b550ed6 0x2be4702867715a2 0x45c07985710a9a 0x4b20a4c031005a) (w 0x209c6e68321066e 0x2b4473b852d0a4e 0x3cc0a48af91c0a 0xb60168031022e))))) (q (q (q (q (w 0x3be42f80ef03cd 0x11a016c031005a 0x452d4031824a 0x166c4944047805a) (w 0x45e129803081e7 0x1b8c096c55f185d 0x5be23d85668293 0x40c07b8a110026)) (q (w 0x286c3038e950dfe 0x284a0bfc207033a 0x80423b419d89aa 0x21d407080eb129a) (w 0x25dc28041cb94ce 0x72c4e4840d162e 0x1c3439f88c3033a 0x1c744d68a671252))) (q (q (w 0xb4023817f18ae 0x15c40bf80f30ae2 0x27f2079c047005a 0x28440a441d198fa) (w 0x5260e882070c0e 0x103437e86ff0139 0x1a8c3b9876b0822 0x3cc09686e3092e)) (q (w 0x25b2079c02d03a2 0x2534070844d1cee 0x72c4e4890d0366 0x166c39f88c30eae) (w 0x26b453389290e1a 0x7445af8c570e3a 0x6ce0798047005a 0x7240e380db0335)))) (q (q (q (w 0x7dc2ed8abf0162 0x25344e480af12da 0x104c206840318ea 0x2c627883e70822) (w 0x2a3405880650edd 0x6cc0e88b5f1252 0x196023802d01e6 0x377406dc44512d9)) (q (w 0x3ce4a689c913c6 0x254a0a4c14902fd 0xf9c209893301d6 0x305405d8c3282ff) (w 0x29b44e7870d0766 0x278c70480f28177 0x17a2079c3570e1e 0x2e0c27585fd03ee))) (q (q (w 0x11c2b8819d1422 0x1c041b7419b805a 0x10341d98b17046a 0x7744bd89008367) (w 0x25340758b3d039a 0x27242cd83e70826 0x24a4092819b0366 0x11c03285710292)) (q (w 0x1a8c26a41c7805a 0x36a0e4c7730ede 0x71c4a689e3015e 0x27240e483e70826) (w 0x24a40cd81b3151a 0x11c01685710292 0x8044a940af80ca 0x3ac20f8d9701b7)))))))) (q (q (q (q (q (q (q (w 0x1dcc02d8da30d52 0xd04466817f104a 0x1c7409280bb0e7e 0x2ee536870d0b36) (w 0x273c36c83a106cd 0x24a405d80f313d2 0x284c3ad8af116be 0xb402380af09ce)) (q (w 0x17bc02d40bb80ca 0x1aa40d389c901e6 0x2c453387730e1a 0x1c043ad8af10176) (w 0x19449484e71426 0xb402380af16be 0x371c07580da8177 0x368c578841f00b6))) (q (q (w 0x4240bf88250eb6 0x35dc0798341119a 0x166c38e89cf0e1e 0xb40578b5f1252) (w 0x11c03280bb0366 0x7dc55f8dc680b7 0x3cc35281d312da 0x2c44e487730e1e)) (q (w 0x166c05d81b300b6 0x2bc5af80651252 0x17f202dc02d008e 0x129c29c86430a5a) (w 0x1bfc617864f181a 0x2c43b78ebf0dea 0x2d7c494805b151a 0x744023802d015e)))) (q (q (q (w 0x34c0874047805a 0x196354877280b7 0x284c380840d034e 0x2c62a185fc815f) (w 0x2a2205dcbd91b45 0x358a016c02d008e 0x2e8457f86470dfa 0x11e334869710be)) (q (w 0x2dea06dc727022d 0x27cc53080a915aa 0x2bb409183c30dea 0x276c4e0825314b6) (w 0x387465980ab1346 0x2cec681894481e7 0x94c14b83870d1a 0x270439381250682))) (q (q (w 0x353452a89a304ba 0x4260568e9b13b6 0xf1c08bcaed14b5 0x203c52d414986f2) (w 0x3cc48f81090292 0xb45298d4d14aa 0x48c52d41498002 0xb40a489db0e62)) (q (w 0xf9c37941498002 0x2cbc0bfc76f0ad2 0x1c541a087a1103a 0x1bd437c8a61024a) (w 0x1ef43a189db1382 0x27cc0a486791ad6 0x294c079891f0212 0x40168d4d14aa))))) (q (q (q (q (w 0x1ecc1e089f281e7 0x1a5c352836b0482 0x38343148cff0066 0x1d0c3a586f70df2) (w 0x4079848f0cde 0x1b043684001805a 0x23c447e8c9e81e7 0x52629780c28213)) (q (w 0x14020cdcd650ad1 0x6ce3b9876f0c42 0x71e24b82ed13d9 0x1bfc73d801308fd) (w 0x71c2b3822914b2 0x6cc74541c7892e 0x5c41e341b38ede 0x20345098af9011a))) (q (q (w 0x1be4398856915c6 0x1402046cbdb0dea 0x2e0c3038a13098a 0x272414b8a668393) (w 0x1a344d689e314e2 0x3a6c1db845f0ee6 0x2f6c3a181c91a9a 0x367a0e5c08d0246)) (q (w 0x139c087800b096e 0x1dbc5098bc90352 0x111c5dc41d58f76 0x366c03241d984ea) (w 0x5473b81d9056e 0x286c087801101a6 0xd14034810880cb 0x2f740ae811b0686)))) (q (q (q (w 0x8843e587ed130e 0x29c443a860b0e2a 0x31a408f8a671392 0x1aa416289fd12da) (w 0x7fc0f687730d1a 0x32bc24180650352 0x1d6c3ac8ae30ace 0x15c42fd81d50dfe)) (q (w 0x26b41e381cd01c2 0x5c40e58d4d1252 0x286c5ed87430392 0xb4000808d0246) (w 0x31b4058819c80cb 0x4046812300ca 0x30c1054065805a 0x11ec0098e770a5e))) (q (q (w 0x131c16d82e50bfa 0x2b8c2b386a9098a 0x1dcc3b786ff0eb2 0x243407e8369021a) (w 0x7240b881cb00ca 0x48c50d8bdb0e86 0x193c0168001011a 0x4016808d0e86)) (q (w 0xcdc041814880cb 0x6a42a6820b02ce 0x39dc2ea8014811b 0x6a40878095011a) (w 0xb8c5098af915a2 0x1dac2b48ae3195e 0x1d0c37a86f90ede 0x387433c87bd0782)))))) (q (q (q (q (q (w 0x45ed857100ca 0x1be47174001805a 0x60168001185e 0x2bec1ae812f0321) (w 0x28141108bb50682 0x3a8a016c1f70e3a 0x3840b04065840e 0x1f446ee811f1dee)) (q (w 0x28ec38e873f119a 0xd6a046c0011236 0x11ac1f384131b2a 0x2344b081f7087e) (w 0x267c11082890626 0x1cfc46687af0fe6 0x448d8a3b0e3a 0x4261cf8a86811b))) (q (q (w 0x267c0e9802d12c1 0x1cfc46687af104a 0x105475e402d8e3a 0x346c3ac876a8293) (w 0xcd442d86d50a7e 0x28ba0b3c6970cda 0x7260008191856a 0x404738853b1a35)) (q (w 0x1a344a086d50826 0xaec14b82f10626 0x28e4225899f146a 0x389c40141cb8002) (w 0x72c2d18a3283ab 0x7544de838b13ae 0x28ec51f8a391796 0x7260008a310392)))) (q (q (q (w 0x19bc0d2840d07c9 0x451c80011476 0x64600081c90322 0x7264f7878b147d) (w 0x6460008a2f0322 0x451782b51475 0x28bc0e48191015a 0x3c448d41918002)) (q (w 0x28fc0c8802d0b36 0x267c51886571646 0x7dc729402d8002 0x246c2cd81d312c2) (w 0xb44de840d1d5a 0x6444cf8b230cae 0xb60008a3f1462 0x75451981cb1379))) (q (q (w 0xb451d8ec30ce6 0xb60008a3f1462 0x11ac53f83130235 0x1bc41a288a907ce) (w 0x1a541ad81f7087e 0x377407589611b02 0x1a342818d031282 0x28143b088d70c3a)) (q (w 0x3a6c51d859b0cae 0x267c11087570322 0x375417441c98002 0x8244298961108e) (w 0x23403488f51d9e 0x15340e48a330cc2 0x1ebc3f987d11186 0x1cfc4608863119a))))) (q (q (q (q (w 0x2c8c032891b0b36 0x28ec32b8a3f0e46 0x64401689d71d36 0x196000899f1462) (w 0x275c03281091379 0x31d2016c001005a 0xb40d28b45064a 0xb60008a390322)) (q (w 0x27bc032c789147d 0x2a2046c001005a 0x33cc36540a99d2e 0x136431d86af0936) (w 0x4941c088211132 0x1d0c37a80a916c2 0x28e45e5854d15da 0x182c1298a3f084a))) (q (q (w 0x28ec7618a330ca6 0x6444cf872b011a 0x4518802d13de 0x28ec39888008213) (w 0x408489d7011a 0x28e47448d58811b 0x38bc42b86f50dee 0x2340328a3b0cde)) (q (w 0xb6000802d13de 0x95c3d2842b0ff9 0x21c44eb80cb1b46 0x3b8c03b8081074e) (w 0x92c24d849f099e 0x18540908ac30906 0x89c41287571686 0x233446188c1044a)))) (q (q (q (w 0x28141ab8d770c3a 0xcd4591871d146a 0x246c2cd868d0cee 0x23651886510c16) (w 0x18f44b081d313ad 0x26f41d9840d1b7e 0x2c8c5188651011a 0x1abc33b8c370a9a)) (q (w 0x246c2cd8335104e 0x1e244f78a3901e2 0x40c8802d147e 0x28cc35d806a811b) (w 0x28e419a8827011a 0x451f878913de 0x3542046c02d0322 0x114410c807700b2))) (q (q (w 0x149c0e6835d096e 0x1dbc2fe860707ce 0x207454a8b2f1072 0x28e46d1854d1bee) (w 0x27bc1a084250e2a 0x28fc37a89d7137a 0x1d0c42287bd0782 0x19e456c87bb1236)) (q (w 0x23451d8ec31c3a 0x64400085711462 0x1bdc6fb408d805a 0x3b0c7178857169e) (w 0x1b2c19080651476 0x59c34b8b4513de 0x23451c86710a9a 0x60008191005a))))))) (q (q (q (q (q (q (w 0x390a016c68d1b95 0x1224692408d8cc2 0x2bfc37e8e388197 0x2b4a084c69710be) (w 0x9c46a3412183c2 0x646280876e82cf 0x25aa0e4c3b519f1 0x40c45041cb80ce)) (q (w 0x7560858b1483a7 0x7665e082271dd1 0x2fe20686d9017d 0x3ae20f3c67116d1) (w 0x8d437341ed8286 0x7fe007847e83f7 0x266204ece830139 0x40c55642039c7a))) (q (q (w 0x89e0178240840b 0x132212ec1250f41 0x24ba13dc4d3009e 0x166c5694289960a) (w 0xac60758d84855b 0x5ec16dc0f71bf9 0x151400742e9984e 0x73c0b142ed8a76)) (q (w 0x2eca18cc11f05e3 0xccc5d8431f8872 0xcce15e81488653 0x99c1d0873511fd) (w 0x29dc14b8a6c86ab 0xd760a08ade86b3 0xd9e25586670c91 0x31821bec07f14dd)))) (q (q (q (w 0x15742c543a3821a 0xf9628f873e879f 0x1d2a145c28b08cd 0x93434243f18756) (w 0x106e0c187fa880f 0x159a211c5d50bfd 0x29aa102c56f040a 0x109e52f8a3d1376)) (q (w 0x1b7a221c7251ab5 0x315460c8c7307fe 0x111e1828c2a888b 0x1d642a68c2f1cfd) (w 0x4746c2444f8abe 0x117600089f088a3 0x17f42a6844f1471 0x131e0008a2c88ef))) (q (q (w 0x11da26ac3a71671 0x10443b944e38ba6 0x188c12445018d3e 0x70a28ac2a5053a) (w 0x2cc18886bf10be 0x2ce45fb851500ee 0x11542308c7504be 0x1cd43b7876b0822)) (q (w 0x138c3ac8b1709e2 0x1476103820903ee 0xd4c28a807702a5 0x97c59c839517ee) (w 0x104422a846118ea 0x54e58b876f0ed6 0xe540ae833f1665 0x1456780826d0226))))) (q (q (q (q (w 0x169c61787bb1dbd 0x1a428a8477145a 0x29344d080eb0e1e 0x26fc4a188f7123a) (w 0x3a6c10481cd162e 0x138c0fb820702a6 0x31d422a841107ce 0x54e00087590ede)) (q (w 0x290c69084fd1749 0x28b42b38c2f0906 0x291438780eb0caa 0x250c48e8a4d1342) (w 0xf9c3468001137e 0x1cd428e876f0ed6 0x2c5c74d81530df2 0x54e10384e30eb2))) (q (q (w 0x946391811f04a1 0x1dba27ec70f1bb9 0x54e3ac815308be 0x138c516844f0c0d) (w 0x1d6468b800102a6 0x2fc0e1806a82a7 0x2e4464e83948387 0x211c2338e5d067a)) (q (w 0x1b9c1a5840d0476 0xe7c543839f18d6 0xadc56f8274867b 0x15940a38c3f0732) (w 0x113e1a980110e6e 0x292c12585af00d5 0x1fb40ae82850226 0x3ac0ee88750f96)))) (q (q (q (w 0x29344a185158cae 0x348476580691dea 0x24744d088f71486 0x422789bf145a) (w 0x162a227cc6b067a 0x21d43e5451d894a 0x23744a080eb02ba 0x31ac47a80691472)) (q (w 0x5344b081d70cae 0x147e63588f50226 0x28e446e84f91281 0x211a27cc6570fda) (w 0xe4c380845501f2 0x28e412588730732 0x195c28f84f9050a 0x2c2403482211476))) (q (q (w 0x267c51889bd0e6e 0x4516891b11ea 0x3b7207ccc6b067a 0x145227cc55d1a72) (w 0x29344a18d2100d2 0x24744d088f71486 0x3b2c77a84f9137e 0x4635844f01f2)) (q (w 0x2ffc23d40f9867a 0x34e42db83d70552 0x113e0a9855d17ce 0x23dc3b7806907f9) (w 0x1fb4104845f08b2 0x34c15788751082 0x54c2b48ae301c2 0xeac5268657137e)))))) (q (q (q (q (q (w 0x3b721fec5611486 0x1dbc0c886ff0922 0xff452587c7004e 0x26fc48e89a11a42) (w 0x1a7451c4027889e 0x346c5c1845f0ee6 0x3e40138a2d18de 0x9e0a98001067a)) (q (w 0x1dcc62c8411044d 0x150c24586a30a26 0x3e46378d1a81f3 0x419e8a2d02a6) (w 0x358423c40f9804e 0x34e40e385d7079e 0x3bb20e3c7370aba 0x31b429385231b3e))) (q (q (w 0x1bf437f809c844f 0xabc351876b0ee6 0x3e40e38227092e 0x40a9833d004e) (w 0x71c0778a4a804f 0x9c000815303f6 0x9c0e18a4a813b 0x2ba077c09d0002)) (q (w 0x2be20680bf12ee 0x175c22a89770029 0xd4c0a38d61072e 0x2bc7048c9109f2) (w 0x274077873717ce 0x27601383a702a6 0x2be3b98e211471 0x57402e8b5b1471)))) (q (q (q (w 0xcfc1af88170f9e 0x97c59c83950226 0x2bc1f3845518ea 0x1cdc4de870f01d6) (w 0x32440e68e091282 0x2be1d38b091476 0x234c0888147187d 0x1cdc70480af0696)) (q (w 0xe9c04e8a2d1236 0x31d2013c001004e 0x2761d384551672 0x1472057c71914a1) (w 0x32f447340ef8bae 0x1f446c28d8d11ca 0x210a07cc73f119a 0x1cdc6c7411180d2))) (q (q (w 0x71e2b38d1a8387 0x3c0fdc47b08fe 0x2ea45c18841002a 0x9c1d4820702a6) (w 0x89e61c8b7882a7 0xe0219ec22109b5 0x540fd43cf9abe 0x2e0c0fdc00f0026)) (q (w 0xff610380c509c6 0x11ec27784e3038d 0x113e6378012838f 0x11fa0e3c4e3038e) (w 0x71e27181c7089e 0x3ac22188751039 0x275c4b089411462 0x113e48d89bd133e))))) (q (q (q (q (w 0x1184124829d147e 0x122c208845f081a 0x2cac265864f12ee 0xff40a9804b00aa) (w 0x8040fb85430b6e 0x329222cc4ad1706 0x125e3b584798dea 0x7dc1fe8153089d)) (q (w 0x11e458b8b830402 0x16dc3518cf30c9e 0x125c28684cb00ee 0x1a7454684ad0a86) (w 0x21c42568459092e 0x5400781c70b6e 0x113e0058150838f 0x179222cc0010b65))) (q (q (w 0x13e62c685910b4e 0x14560a7814708f5 0x57a0dac3f90369 0xc228ec1630036) (w 0xc63958259093e 0x3262a883310191 0x31a198c59d1475 0xfdc10d449f8412)) (q (w 0x8fc6268bbe8437 0xfc020863a8a3f 0x316a00fc01f02c6 0x7dc6de45238762) (w 0x2ee1a080ba8a4b 0x14ae1d98b9d1c01 0x285a297c001137d 0x19bc640453f8cd2)))) (q (q (q (w 0x15de33487428adb 0x20522c0c6550e7d 0x16be1a088111d32 0x11ba2f0c1f71839) (w 0x331a234c469165a 0x174c66345e38bae 0xe84132829c8bdb 0x13240838b6e8743)) (q (w 0x154e2a982be820f 0x1e6a2f7c1030ad5 0xd044c345f381ca 0x19d454645fb93d2) (w 0xeec30cc74b0c07 0x2a4a310ca91139e 0x1b3a311c7910002 0x18961fd8e650a76))) (q (q (w 0x189e2698551120d 0x2a32315c05d00d2 0xb845cb46338246 0x1e9c31ec2b705ae) (w 0x1cb43a0856b151a 0x273c1b586330df2 0x2b2c5484633947e 0x188654886210c66)) (q (w 0x15bc5a98037048d 0x123c5568c2e8c67 0x18cc01982470cde 0x19160fb88308c67) (w 0x2ab2323c0371d89 0xd5c3194649891e 0x7f429e46339522 0x1cc41d58ae08a7b))))))))) (q (q (q (q (q (q (q (q (w 0x19a434c86288c9b 0x19263248cfe8cbf 0x5da336c5dd141d 0x4c6098817b05b6) (w 0x4c4081802b02f9 0xb74624410383e2 0x2a32098c2b70572 0x33fc0bec2490c7a)) (q (w 0x1be41ab856b006e 0xd5c247817c85b7 0xb6c019856702fb 0x1be43968619052a) (w 0xa543018742852b 0x5f601b817c852b 0xa5654882950c65 0x2282090c5990241))) (q (q (w 0x145a16dc1450296 0xa5431046038bba 0x45284295947e 0x8342a888be8c33) (w 0xf9c1fc846f1526 0xe9c33b8335033e 0x30fc1a882c28c43 0x11c45ad863d04be)) (q (w 0x32f40b2811300ba 0x18841ad88170f9e 0x55c10c83a70e6e 0x18ce33b897301d6) (w 0x3ac57d811d0535 0x29445f280a08537 0x3ac0ab86210c66 0xa6c4f485eb12e6)))) (q (q (q (w 0x25cc10c859d151a 0x188639b8c3e8143 0x32f46ea811314a2 0xe5413386c08c67) (w 0x157439b80ef104e 0xf74319859b14a2 0x211c2338c77083a 0x9c1d3819f06ae)) (q (w 0x37420cfc33502ae 0x25cc19a819f05c2 0xfe41ad88170f9e 0x29840ab80271526) (w 0x2a3410c80eb0142 0x2d0428d817c804f 0x17454686770a9a 0x166c3e78a5102ba))) (q (q (w 0x2bec08e829b102e 0x284530802713d2 0x9e075821912e6 0x28fa050c0331a9d) (w 0x14b42c6417d93a6 0x51c672419f8a52 0x107672287b887bb 0x18ce01b80330ad5)) (q (w 0x15742b88009048e 0x18cc4c8463d9366 0x18f62ae863d125e 0x12c639984b117f1) (w 0x12c42db8c470a2d 0x18f62ae863d14c2 0x34c0ca84b31141 0x15742e98569198a))))) (q (q (q (q (w 0x30c48344b385b6 0x36ec5b6805100d2 0x34c24188a109b6 0x29b42ae85690ace) (w 0xf744f48991125e 0x16dc25985170bae 0x91c12282b905ae 0x31fc536870d0432)) (q (w 0x18cc31e8a771366 0xdc5ef43dd8aba 0x24ba319c0330967 0x18cc4c882470012) (w 0x26cc2b883dd14c2 0x5e41da808887bb 0x2b7c53b84db00ba 0x313c06a848313d2))) (q (q (w 0xd5c0048289125e 0x15c439d8219048e 0x26cc536870d0aba 0x28fc14a817d07ba) (w 0xfea06aca3f0c66 0x2b942eb85d315c6 0x91c2ae80fd1142 0x3545308be7006e)) (q (w 0x28fc0be829507ba 0x35651f855d0ad2 0x37421eecd1314c1 0x182c67b463d8d5a) (w 0x355c3868a771b22 0x12242e982a88cf7 0x261a33fc59d14c2 0x24bc14483ad1696)))) (q (q (q (w 0x126c31d824b0cfe 0x157439b85910b1e 0x35458d80e1006e 0x22245a18d91147e) (w 0x86453b860b0c36 0x5f4536870d0906 0x2fd41fd43ad852a 0x298424484ad0b26)) (q (w 0xa2407e859d1142 0xa5458d8037139e 0x182c2fd43fb947e 0x29b410c8a77075a) (w 0x5f458d80e10906 0x24ba1d6c3fb147e 0x12d433f88a101ee 0x157439988050b22))) (q (q (w 0xfec6ab83ac87f7 0xfee33d8a6c875b 0x28fc0be83ad1635 0xfea1d6c295006e) (w 0x120c10c83ad08e2 0xeb651f829502fa 0x19442fdc60b130d 0x2a543f3801704b6)) (q (w 0x10bc40882c50ff2 0x2bec1a082490852 0x5e10c83570f56 0x16745308b211519) (w 0x384536870d1b0a 0x1b1c2f3425b9636 0x2a346ab82a509a2 0x254c0e7825b0c9e)))))) (q (q (q (q (q (w 0x5c4e7810b06d6 0xec02b80550096 0x2fac49789731142 0x264416d80d313d2) (w 0x3841d681130a2a 0x2a1424180371636 0x5f45368295147e 0x172a00bc0d504f2)) (q (w 0xa34450836701a6 0x12ac267802b0096 0x193c6ab873308e2 0x79477e83e484b7) (w 0x15345f58a610b3a 0x1b3a146c4c917fe 0x922162c2b7169e 0x12ac26082c50fae))) (q (q (w 0x24bc48388a1051a 0xac042808300ee 0x29b4386855d00ba 0x145a12dc67704b6) (w 0x134c25285450ef2 0x5c33b825b099e 0x28fc14a817d01aa 0xba469e4017951a)) (q (w 0x2c3413288a081ab 0xd2c416839502fb 0x184c02e8b5a84b7 0x355c1c881cf151a) (w 0x7b41aa825b12e6 0x8d41168233108e 0x4549870b0e3a 0x254c1cf81130b36)))) (q (q (q (w 0x38c66c425b89ba 0x734404428d9b0a 0x2a3412a868f051a 0x86453b83fb1b96) (w 0x26cc26e89530226 0x2d0c461875704b6 0x1c2c38e873f1182 0x166c51f80011526)) (q (w 0x29b414a801714a2 0x7b45ce87d8851b 0x85e1cf834b042e 0x2fdc22680e11189) (w 0x1c74146821712e6 0x55c0008a930e16 0x13744a9839f0696 0xa5400b8a5104b6))) (q (q (w 0x1e345304217947e 0x1545588394851b 0x113407084731142 0x8fc42381ed12e6) (w 0x1c2c38e82170476 0xe7c1a580011526 0x5c52884dd12a6 0x228210bca3f052a)) (q (w 0xaac0b38b9d161a 0x8ec11f860d108e 0x193c4c98a8d1d5e 0xd2c1cf825b042e) (w 0x28fc14a801714a2 0x22840698472842f 0xb163068a0a84b7 0x3abc1d38b5b1519))))) (q (q (q (q (w 0x1540258057058a 0x1d740c942c58c9e 0x1a64161851706a2 0x1cd46d682ab19d6) (w 0x2a3475788470c1a 0xdc11b823d17ee 0x193c0ab82c504b6 0x1e3461b8a60806f)) (q (w 0xe9c13383351dc6 0xdc4c98a8d1aae 0x29440008a930c9e 0x241c0f481c0806f) (w 0x184c158806912a6 0x32454641938226 0x3260e68069120e 0x58407581af12a5))) (q (q (w 0xb5c0c981cd0192 0x44c38589b30486 0x273c6bb88cd0fa2 0x3ac1fc835a8193) (w 0x8f411780c88327 0x1ff40c782e70586 0xcc5fb87a50356 0x28a45428019005e)) (q (w 0x7340c9895302ae 0xfdc1a183451b0a 0x15fc020805d06b6 0x2a4c38583610de2) (w 0x218c10c87af0002 0x1f4408981611182 0x166c4e78d77119a 0x2da00cca510e3a)))) (q (q (q (w 0xb5c16f80c10a7a 0xe9c40c40b7856e 0x241c05b88470482 0x640f6897303ae) (w 0x36140b081cd00ba 0x1f44089844b0e16 0x23343d7819312a6 0x1c742cd80371aee)) (q (w 0x29440008a93139e 0x80414640198432 0x254c1208401016f 0x2a4c46687af0326) (w 0x273c6bb82190002 0x6ba060c71d0b36 0x254c06082df016e 0x35dc46687af0326))) (q (q (w 0x2a4c38e859b006e 0x38410c8a510002 0x6ba05bc9cf0032 0x2dc0178bf703d6) (w 0x64c4a9801901c2 0xdc6bb88cd0f5e 0x4549871d0432 0x273c528859b02ae)) (q (w 0x14944dd82428033 0x2a4c3c6898d14c2 0x55c000802b17ee 0x85c00c82dd14a2) (w 0xde51f8295002e 0x9e4a981cd004d 0xcd405bce0908da 0xe9c3c6898d14c2))))))) (q (q (q (q (q (q (w 0x211c01b81ed0482 0x85c4e7801905ba 0x5c52880011526 0x2da00cc295147e) (w 0xde1d383350a4a 0x90c120802b1375 0x273c16e8847006e 0xac43c8086806f)) (q (w 0x264c4dd87350c1a 0x32c43278eaf09be 0x230c6ea8d7712e6 0x64c40b8b2f0f9e) (w 0x4549871d0432 0x2de1bc859b02ae 0x273c05b87c712a5 0x38240138dc8816f))) (q (q (w 0x298401b80b70a4a 0x4549878d131a 0x2632013ca51139e 0x9c52880011012) (w 0x264c11d8f00806f 0x241a05bc39f1d5e 0xf944b9806903e6 0x7342cd871d089a)) (q (w 0x241c104828c8183 0xe4c125828500d2 0x3040708d1108aa 0x2dc39f88cd0fe6) (w 0x1c7410c89b3006e 0x166c0008a930e16 0x13744a9839f14a2 0x2e740be4037804e)))) (q (q (q (w 0x8cc4238b390726 0x9c1cf8037045a 0x5c14a8a3f0032 0x9e1d9828a8033) (w 0x22840138de51519 0x8cc51f83b3161a 0x42c2268952804f 0xe1419f837101c2)) (q (w 0x1c7439f88cd104a 0x166c0008a930e16 0x33546ab4037824a 0x2afc4b98037151a) (w 0x2c344508027083e 0x27a400b8a51052a 0x8b411a8a3f0032 0x2a32013c3b30466))) (q (q (w 0x1d9a01bc64f1726 0xe1427286eb011e 0x1d5c46a80410832 0x172407480e3104a) (w 0x233446188510b9a 0x1cfc05a844d0c26 0xc344b981cf006e 0x28a4542841f157e)) (q (w 0x166c549870b0e3a 0xde1f38a6d024a 0x1874020c50319b1 0xacc1b68a7707f6) (w 0x361430980e300ba 0x209453681250432 0x1cfc4608863119a 0x4549870b0e3a))))) (q (q (q (q (w 0xa5400b8a510b36 0x2dc0e6846c816f 0x254c01b83b3151a 0x9c5ce831d0816) (w 0x644f48235045a 0xa5400b8a510002 0x15843eb40378432 0x179c45084bd016f)) (q (w 0x2d3405c836d0d76 0xdc3278a8d1aae 0x9c5ce83ff063a 0x8d411682330766) (w 0x2982013c295147e 0x924170878d1ba2 0x2a4c54683350c8e 0xa6c4b940378002))) (q (q (w 0x1f1c149895318e6 0xcd43c68a611376 0x166c0008a930432 0x273c01b8a8d0462) (w 0x5c5288a3f004e 0x9e14a801913d2 0x39407683ed080d 0xe1c57d8b730436)) (q (w 0xd0438588250f5e 0x36b40158d00806f 0x264c530848f1376 0x23346bb878d131a) (w 0x273c62f8a77006e 0x1c7410c8a29150a 0x4942cd80011526 0x1e7c52440379366)))) (q (q (q (w 0x129c25785170173 0x123c3148b9b0d32 0x3abc4c98a610c1a 0x1cfc3c6898d0c9e) (w 0x4549870b0e3a 0x25cc21185168183 0x58c18c84a7039a 0x15344a9862b1736)) (q (w 0x2a4c3c68a610f8e 0x1332064c59b0002 0x322072c4af00e2 0x123c31480c98d32) (w 0x3abc4c98a8d0c1a 0x1f444d981250c9e 0x166c01b80c1119a 0x58624780b681d3))) (q (q (w 0x347403388af0d6d 0x289c1418285027a 0x1c7406d8253093a 0x3920bec1250b36) (w 0x3246d640e58aa2 0x228401d817d14ee 0x8fc335848f02c2 0x294409282191452)) (q (w 0x38945cd8a608193 0x12bc33080e5120e 0x15fc28c84a281cb 0x1a3c2cf81618afa) (w 0x186c30f86250dda 0x91407284830912 0x864542800b0076 0x19843188a6d1366)))))) (q (q (q (q (q (w 0x167c097816081cb 0x189437786ed0d1e 0x1e9c244861b0c3e 0x198431882190906) (w 0x8e405b88a0825f 0x38945a08a6082c3 0x584122802b0c4e 0x2a1433080e5025e)) (q (w 0x4549870b0e3a 0x3245368757024a 0x230c460886301d2 0x233441287d10fe6) (w 0x294401b859b0182 0x9540be40e59366 0x32453680e514ee 0x20944d982191452))) (q (q (w 0x2d0c46687f30fa2 0x166c01b80c11182 0x9c5468a5101d2 0x5c51f801913d2) (w 0x15842b54019852a 0xde5f18a02804f 0x5c52880010032 0x1d44504019852a)) (q (w 0x3065a483e31376 0x5c528800117c5 0xcc03e40c9852a 0x27a45ab80d480fb) (w 0x81c5e940d5877e 0xefc6f4898c81cb 0x3a419a8a8c81d3 0x3a6103807d0462)))) (q (q (q (w 0x922097c2d70261 0x1cc345810501d2 0x4bc07280f71142 0x40c03e80d506f2) (w 0x294451f8001040e 0x280c1df8295002e 0xa3400c892f0192 0x5c52880011526)) (q (w 0x41ee407d852a 0x5e14a801714a2 0xac4508b490489 0x7245a388a305ba) (w 0x1f44e78289076a 0x280c00b8207147e 0x32600c892f0192 0xd5c12380c11519))) (q (q (w 0x1f400b80c90c8e 0x5e51f8019125e 0x283a00cc2210bf5 0xcd414f407d8ba6) (w 0x12ac5cd40c18766 0x35624885ee8193 0xd7446883531142 0x74a072c55d07ae)) (q (w 0x3940428d07109e 0x3962ae83d70282 0x2cac107853b0c05 0x12b459f80ff1d3e) (w 0x26444508ccd1a0e 0x3a6042884f0cee 0x2c2488d2f04ed 0xa9c19a833701d2))))) (q (q (q (q (w 0x39433b80850546 0x123c00c8a6c81d3 0xa241a085670906 0x3944f4817901c2) (w 0x15744c88adf14ee 0x136a07fc92f147e 0x321c536822115d6 0x3dc1bf8b49139e)) (q (w 0x3fc02e80751142 0x264456f8a771d5e 0x27a407489b301aa 0x24bc528855d01ca) (w 0x2b2c548859d0b2e 0x3962f58a3f002e 0x19ac5b487030acd 0x3a651f848f002e))) (q (q (w 0x166454886230bed 0xf2207fc0e50b2e 0x2944072844b0c6e 0x40e1bc835701fe) (w 0x2b7c4c8816d1a09 0x4be2ae84ab0cc2 0x22444448b430591 0x2f7c24188d709b6)) (q (w 0x40c2fb8a911326 0x88413c8715150a 0x4bc53b860b02ae 0x39451f80ff14a2) (w 0x36ba081c0e914da 0x6440a85af0fde 0x40c32980e11b02 0x3940978a7704a6)))) (q (q (q (w 0x88407f8a51147e 0x661a080e914da 0xde400c86370795 0xd5c07f8a5101ca) (w 0x18dc548401984f2 0x40e07f8a510b3a 0x24bc1d483b10111 0x39400c89e90206)) (q (w 0xefc1e280888033 0x40e00c89b301ca 0x24bc2ce8c811521 0x644d986770206) (w 0x24ba00cc0ff14a2 0xeec1dc8a910b3a 0xed41de80888207 0x40c4d98009125e))) (q (q (w 0x3a407f8019139e 0x15841ec401981ca 0x3a637a85b081cb 0x2a2a07fc40d0311) (w 0x4be5ed810395da 0x1642098c6a11c29 0x19bc3f04161826a 0xaa4252800e82db)) (q (w 0x6263c285f482fb 0x26da097c12f1379 0x62471f41ab8f0a 0x1be40914189939e) (w 0x5c657c81710ad2 0x27240c4812f137a 0x62600089cc825f 0xd2451385590e99)))))))) (q (q (q (q (w 0x6260c489be8383 0x6220e9c17d0b21 0x43a0c4c9c90c6e 0x2fa43a141e98016) (w 0x1cc43a241eb8e5e 0x27ea0f6c9b51c56 0x1abc5b48cff170e 0x209446f877f137a)) (q (w 0x83e21985cf0f32 0x324c550848b0cbd 0x1534107895903ee 0x4bc48881890e9e) (w 0x38bc37c86f703da 0x7b412987211392 0x26fc4e2899517d2 0x324a097c0ad03d6))) (q (q (w 0x31ec4ac8aa103ee 0x1abc26c889d104a 0x15344de8ae31712 0x1d0c4e186f91392) (w 0x26540f68253025e 0x7ac4df8be9015a 0x4be4e281890ec2 0x7ae39b814d17a1)) (q (w 0x7b636583250d81 0x572107c347080d 0x1e0c0c4421781c2 0x1b5210dc9cb139e) (w 0x353409741ed83da 0x273c4e5821b1382 0x86e2a2887e825f 0x8e61928c751cb9)))) (q (q (w 0x163c11ec5a90e11 0x36b206bc0d301ae 0x1a6c6d642438d32 0x14bc27189c0848f) (w 0x96e03f889e84ab 0x9de29785b71379 0x22f2144c4e71981 0x270412a827718de)) (q (w 0x1e1c4e742558a5e 0x9543b081891396 0x9de25a8cfc84ab 0x1cdc1a981470731) (w 0x1e0409781aa8517 0x163a097c255139a 0x440f441ab8e66 0x3d3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,419247152002720570091537204958547650068484),(2,1491011),(3,70124486732196270763475077),(4,8412530502476195242009),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1351806),(12,132499607658585),(15,3992214526894900011516717763042365766096855047),(16,10920940888539839766533),(19,117111142908051),(22,107603142224867123278454820),(24,31435871735624142365597703),(26,896324638145159302),(27,138551351033977),(32,490930293943975942),(35,1139547611097505960),(45,6641530511650326749316),(50,14228070465),(53,139104395731118),(54,19948751844240868136501252),(62,1108009218089869462),(68,16644571233),(70,132506654990512),(71,107598678058756989990314020),(72,138551350992993),(75,123153423269953),(76,13208413748962578186278),(77,950363987329343654),(78,76471679385118693416771734),(79,105564391350312),(80,5132024103121443017769539025019029),(82,62870636662084321626095751),(83,4422080338314117699579800034803847),(84,626473221542612510257459929129),(85,1121513417351692441),(86,16711688361),(87,117655865319510),(88,15101313229),(90,2454458795566506023752210066104342),(91,117111143178387),(92,8080633280419975307398),(93,287228385538451353318900047892),(95,9335137974922383892649),(96,72846340790325854235574436),(98,123709488226464),(100,1085494518890553540),(101,8265123246852460290144),(102,693273021172060340957357342726),(103,3874239850849662227978777560277014),(104,108312969494662),(106,117112082473093),(107,74357276821027540949966995),(109,257522661258232982507327135769),(110,1085495067438268552),(114,14295670931),(116,1112511168449757338),(119,1108009217821393103),(120,132506252222617),(121,72846488530926476014780590),(124,1761971230809436281661962411121765044579385364),(127,8855504620655411175605),(128,1139543210634780829),(129,138555176714364),(131,76171182117838041390825668),(132,9335137996365947740328),(136,84628054184645643940839441),(138,125359358943332),(139,136904231551072),(140,1139547607875911861),(141,89464348029139843910148101),(144,84628386433217747979804692),(145,16712122609),(148,103367511432038939214929939),(149,2454421654342791547861161648398358),(150,15369724117),(151,12080635956),(152,1085495067303870637),(153,76473450484232698465886397),(155,2048763556934763688188181169250326),(156,959372835650085017),(158,2454463749140420897131271312162838),(164,139104395632814),(169,139103321989303),(170,7896021713497137275014),(172,9298127404179634749468),(173,9335178533707510620334),(176,9076766473646993776787),(179,8523251547150365376647),(180,8892267488467496304775),(182,1121522215592526022),(183,959382179149824132),(184,9187564039926906822809),(190,119861197504711),(191,762647537982216293665072390194),(195,136905305366582),(196,136901278269492),(198,132506252222623),(200,139102516707516),(201,11363757328497979400217),(203,1071984270166909094),(205,1139547610292068500),(206,1139542662422577356),(207,131406069620886),(210,1139543212245393596),(211,7121289988699581685929),(213,1040453574143393942),(217,1139547610292068540),(218,93091900341310668878880793),(220,86441664302022468498087962),(222,11363739317949035880468),(224,302093037177397444332585533459),(225,968389381894627481),(226,123158188204128),(227,76472860107361394691244225),(228,7859182273494592520345),(229,123615875086324775648419849),(232,16107700345),(233,9076779987195460681878),(234,7859182269645496508573),(236,484608615828285880108155105958748060065797),(241,5756032705080064180249),(243,1031448573777354916),(244,810733705035423879),(245,999917329071923359),(246,72846488539945770031890625),(253,14631420108),(255,8043730788922128744582),(257,8301791526421677801502),(258,70126147105808735958007961),(263,2150098842696874520912291057254404),(264,1085491220154163353),(265,9335137974922920820919),(266,16712073318),(267,10330847735215691055112),(269,1085495068914720944),(271,105015575683230),(275,13909376490421583519782),(276,14295474323),(277,232759326963785807757710770198),(284,1139543212245393585),(286,9076816020391130185906),(289,1085494519158907076),(291,1085494519158833325),(295,17614360255194815450199064448174727207),(296,314463369556620892705504043028),(301,116008745582729),(302,93696436884977388666396697),(311,314463369556499307610327195673),(315,1040449725516660871),(317,127557309071495),(320,76170185763930494244798588),(324,123160269267102),(325,968375087236694163),(327,8265100717857529208985),(328,7859141737249454227604),(331,3984960646211910934569),(333,299608087904474107049022824473),(341,8892375605650314944687),(342,84629271876933286239608852),(343,981902380337037398),(344,20106967047813607907163977044795269142),(346,14228070497),(349,38387195256937462955900969),(351,123709018349713),(352,124825059259460919339827225),(353,12483674284),(357,14430150677),(360,13872496534515737878569),(362,74659582035868850941395097),(373,108210298305266000844955695),(374,132505782591621),(375,136902150922366),(376,84628054139608548155506696),(377,31133566376633007601950749),(378,959366237774938265),(379,7121289988698641997972),(381,136905372475545),(382,128452426897000134244352014),(384,105015844151468),(394,136905774383158),(396,84628054391811227068342280),(397,117655865139286),(399,9224241334949502181530),(401,106115355779217),(404,58337681405931763667296401),(406,3456759802610970293228846808983953707041439748),(408,1117009262330716185),(409,139104395681973),(413,35394955092443418976742759085526687766),(414,287233222680611878381962993672),(428,69521646910651719469146153),(429,1387141674136010772),(433,16979435581),(434,136904767946838),(438,8892371076208741654664),(446,959367885968556165),(447,959367887847751827),(448,1396149973036613654),(452,9187442420738211446838),(453,136905372475575),(457,855785096552431766),(461,9076626847213997441172),(464,55315034761450421757214855),(465,8449568153646822473861),(466,16711606453),(487,2454463750953809558984927012503574),(490,11437512783995016241190),(491,118211594346631),(494,138553498517625),(495,2393557084698662332589892580884502),(496,11363757332347545362452),(498,2454463750953809558968432324673544),(503,11363649248705133297709),(504,136904768495799),(510,1139534415212847257),(514,1139543212245557396),(515,2150098843603716459575852614696964),(519,74961333834901890245099640),(522,139104395632813),(524,1842008532686258180),(525,1032478867289171909012273487901),(526,609136625549358428175966994583),(529,1013430326641557663),(531,9298244455434923311200),(538,11363649242107862032389),(541,1139543209829195933),(545,11437553313092724842521),(546,72846082535910472374550687),(547,869295894897680544),(548,16712081591),(550,2454463750953809554464283209965588),(551,6715326495144419672197),(552,20106967047813607907172984244184227860),(553,136905372770488),(556,1116962534630105175),(558,139102583783488),(564,7121289991448763343008),(568,127008023158934),(570,1139527816062607517),(571,139103322226907),(572,138003139313814),(573,108311694327940),(574,109411205955716),(575,116008275722372),(576,124804368744580),(578,224305472905220),(579,178125984538628),(582,112713230590085),(587,1139540462526840982),(588,1026937276964839556),(591,68009752068149049088393352),(592,1468220762757849094),(600,1040455223410835663),(601,968391028947189893),(603,1035945575865442438),(604,626455997522896847766402809991),(611,16980295892),(618,7121298996998146695318),(619,2941239),(620,13208364209366676987945),(622,959372835784401053),(623,8892199942722308792465),(624,1044962121573073032),(625,139103322202327),(628,112709740839044),(630,103367843486942513972305945),(631,113809252466820),(633,465525886129827612066691675434680695463940),(634,120406322233476),(635,1112492474403037348),(636,74357203016031898994720918),(637,13208332683068297371689),(638,36573843357952170841579545),(639,117112082899092),(640,139104395731117),(642,127008492937429),(643,1076480171736342663),(647,959367338091946117),(650,968382234062151812),(651,119860593524862),(653,1085494518219407496),(654,10330573015638421454853),(655,70126147105802138955186309),(657,136903426236569),(661,869294245563146388),(665,314463368375831114154378469384),(667,959374482568429700),(671,616566985794377865346520776836),(675,139104999022653),(681,132506252222609),(685,7261835529744121302002566739337220),(694,16711983319),(697,8437739917780722073242583626604582),(699,136905708413157),(700,103367843595034403728408646),(701,12617996333166656798742),(704,113643491687329514750935081),(710,122060220711062),(713,123709488226454),(714,9187523500931043066009),(720,115461233888888550155075646),(721,16712081639),(722,1117025213370474616),(726,7933050317332106633369),(727,93393320049403090404974596),(729,1135043454063018081),(731,14430150861),(732,15827450544176243048456),(735,819741999438700567),(739,2576128491667288936085707345477676),(744,127008022667411),(752,1013428127618572447),(753,9076811512392852299911),(755,1071984270166769830),(758,9076811514592211124359),(760,869295895300268177),(761,118779396986059571631013892),(763,1121498020497063960),(775,123709487833223),(777,2454463750953809558968432324689928),(780,16980295806),(782,4464598511229095051300),(784,64986884076261718724280470),(785,69275742822465),(793,118211795525765),(795,16712081623),(798,623994625993192159646647156905),(800,1044962121103302852),(802,123708951240863),(803,14295539845),(804,70126147105799939059515524),(805,1035953269896061033),(806,1121528813735911607),(822,1108005919286091926),(832,136903627645109),(833,14499708363666732302394),(836,7859209275848755560580),(851,8449626711987856973988),(853,1135039063399170220),(854,1135037413527748780),(864,131407076245678),(875,1396180210076278806),(879,132504104681649),(880,108202698242201285109932073),(881,131956026753228),(936,126035128804232467466305562),(938,89464348038143194538647559),(939,3416421),(943,138555311210682),(956,14698586308),(967,15369674773),(971,1108003719927357575),(972,11437553313091718209561),(973,1769950938648330244),(974,1787965337157812228),(975,959376134184804486),(977,118211795656837),(978,1823994134176776196),(979,959375034069352613),(981,36572293687334791498874900),(982,3514653),(983,3547445),(985,16107962433),(986,1044949476517675141),(987,8560316187477793636484),(989,15436906723),(990,16711590057),(992,127557309087877),(994,8560316187478465282246),(995,132506252222621),(999,3514649),(1000,3547417),(1004,846777897163571333),(1005,3383583),(1006,3514655),(1007,3547423),(1009,9335178533160573640914),(1012,252559716987521837668862312452),(1015,3481897),(1017,3547433),(1018,1769972931565568044),(1019,126034501461787381667758092),(1020,1783483730447679532),(1022,1819512527466643500),(1023,1842030525603495980),(1026,1040453574142902404),(1027,136905708019893),(1028,1085473625350774944),(1029,123708817055904),(1033,10367615137968720093204),(1039,3137847),(1042,3547447),(1043,1085498367180931241),(1044,126035018231867610875183154),(1045,7895918079571503816727),(1048,123708950970527),(1049,1035950524204638342),(1059,106115691372716),(1060,886396201694690895436865437737),(1063,7933059319581075726472),(1064,113944505517487427246546969),(1067,16711983288),(1068,76473450290566917829091504),(1069,9335137996365679403184),(1070,828761847977156741),(1071,139105000104165),(1072,1022571721747150195846537592854),(1073,3383639),(1074,13872496536165005320245),(1076,3514711),(1078,981897982156013608),(1079,1026900988382969956),(1080,116558031536260),(1081,9335137974922451017888),(1082,126039851215756278637076500),(1083,869298644079050780),(1085,864771401797632064),(1089,3514721),(1090,1134987379439861884),(1091,7932928714642126086279),(1094,3481957),(1095,2924825),(1097,124825059259460919339827222),(1099,888879335660382870523494055958),(1100,3481959),(1104,80273342496894),(1105,828750302635262087),(1106,869283249036984350),(1107,69217792390001096586739844),(1109,131951194325124),(1114,819735405523927094),(1115,1108003719121903763),(1117,1008886589873487968),(1122,68915560935102388437680260),(1131,13134545706772720951337),(1132,3383679),(1133,14942159953224739758086),(1134,8892344059559383851165),(1145,126034354072493372836585513),(1158,139102516584605),(1163,36573806527533662142373929),(1164,846786653983331404975054176263),(1171,107598678058756990325727277),(1177,299617156656059775173943246868),(1182,7933032305682778628231),(1183,14295400582),(1189,11437445230550093045801),(1194,93696104915636158038614038),(1199,118211795656857),(1210,9224480048822248685746),(1212,16644964449),(1214,139104395894989),(1215,1121523861839069224),(1219,257522057164172478927826354196),(1221,84629271876933285769805832),(1222,16913399929),(1237,7859182271293958594710),(1245,1085493419378909320),(1257,15369691349),(1258,1117012568181407864),(1264,11363649245956354228265),(1287,1108007568822427798),(1292,7859141737249454194841),(1297,1116972980930379896),(1299,1396163716931960851),(1301,8449437547607555735699),(1324,125908376854661),(1330,299612623073582792313586130969),(1354,3383607),(1356,2393542229418190921537392270819348),(1362,16846069908),(1364,11437512784544503603222),(1365,11437373172956055117855),(1366,70126147096801536703266948),(1367,117112082702469),(1369,93091568025196665124397081),(1370,833231906056503320),(1371,16980566252),(1372,9297884160865784561694),(1375,106115691282591),(1376,7121271962204766388360),(1377,108203214782563847118823494),(1378,117112082702489),(1380,455608181404255965171851526174),(1381,16711614590),(1382,126034501659974902867107860),(1383,124825944730198607066185750),(1384,16175079646),(1386,2548021),(1387,36572293687334791633207316),(1389,1139543212245663940),(1390,1062975421309026473),(1391,127008023134358),(1393,14295908557),(1395,8486529217774857560160),(1396,7932928713543084351635),(1398,16712081592),(1399,1112492474403037332),(1400,106115355779241),(1401,11437512780695877312527),(1403,648587618325569545),(1404,16175079584),(1405,11363739315200122454036),(1406,1116976830227611700),(1407,139104396026044),(1408,139104060145843),(1409,84628386437713650757304337),(1411,131951664209972),(1412,16711868600),(1413,123709957873821),(1414,959370087072440467),(1415,136905707823257),(1416,8892199942722308997289),(1417,118210855846020),(1419,139104999710901),(1420,3088693),(1421,14430150804),(1424,1085491218543353992),(1426,623980117149097099099533393950),(1427,16643973207),(1429,127557107761288),(1431,3416373),(1432,139104395829436),(1433,10367592619970448998420),(1434,1108003719927292039),(1435,1108003720128938134),(1437,93997782959210404992327709),(1440,1085495068646211720),(1441,3383655),(1443,8301904129062719357064),(1444,125908376821907),(1446,1040432680804884615),(1447,131407076188334),(1448,8892402627796627202245),(1449,15369674900),(1452,103367622126017478889357334),(1454,93095147369124292949631029),(1455,123708951240857),(1456,1121512867863363608),(1457,11437553318590417354790),(1459,828750302635278471),(1460,1044961022799683748),(1461,869283245211238428),(1464,139100905971886),(1465,11363716799950899028004),(1466,1031424932129874068),(1467,1139538264443338957),(1468,11437512784544503603238),(1469,11437553318590417379366),(1471,89464348029142593159110694),(1472,7859141737249454235781),(1473,15101173920),(1474,869291495843684413),(1476,76171219038349435975893196),(1478,16107151457),(1479,14228103265),(1485,1085494518890414276),(1486,106115557138606),(1489,828761849185280148),(1490,107598678076773038438522948),(1498,93696437024583479422476329),(1499,16106922049),(1501,1080987620258488526),(1502,11437512780696078565398),(1503,8560320698775009263749),(1506,9297848144166145523836),(1508,9224480046622218576019),(1510,93695551328666361425813529),(1511,1121531562716111001),(1512,1108007568553975958),(1514,1121489226686472340),(1515,7932955736241568268438),(1517,139104932765880),(1519,118211795779732),(1521,16912425025),(1523,14430150852),(1525,12214804599),(1526,7121298997548305088657),(1527,7822122132367738052740),(1530,1013430327111630998),(1531,963857191877664901),(1533,1108009218089869510),(1534,86869808193566),(1535,118210789040275),(1536,9150553435095270719608),(1537,869298644079460476),(1538,8412562077158187901096),(1540,138546787590241),(1541,16711999672),(1544,76473450430181255324401760),(1545,21103725755664602793293956060455157782),(1547,136353804632183),(1551,1085491219684516000),(1552,123709756727456),(1553,389300641935207681905832873525591345864708),(1554,1135024764445753439),(1556,136905372786872),(1558,53198824209243672341971077),(1559,15369674962),(1562,950360688592978068),(1563,1085497268139466928),(1565,68009752068147399820951688),(1568,138552693219449),(1569,1035925232349929606),(1575,968391031027835033),(1576,1085498367449768112),(1577,1067447680156934276),(1582,569509848836932696514374058118),(1585,9076626847213997645974),(1586,108203214782563847118823462),(1587,8523251547150365376687),(1590,15101313231),(1591,15101255887),(1594,139101174472878),(1596,138551351042169),(1597,11437553330685045162015),(1600,16712007895),(1601,138553766912117),(1608,1139516820879122592),(1610,7047444454062500708488),(1611,138554572218465),(1614,16980566204),(1616,9335079425378516115624),(1617,959381083127947397),(1619,9224480049372071608498),(1620,125908511531156),(1621,7932901679850289528979),(1622,11437512784544503373843),(1623,14295908485),(1625,16711606425),(1626,869298094457921700),(1627,132506251927705),(1633,117112082702493),(1634,118211795656861),(1635,1108007568553951367),(1639,9150589481488032718968),(1640,9150553451590092841080),(1641,32038895664264827462058000),(1644,342311506240749574),(1645,14295474309),(1646,58337607596435821894566047),(1647,125908377051289),(1649,475424894619898524779206213655),(1651,93696104730988573316341785),(1652,122060220391559),(1653,1108018014988288207),(1655,14295908373),(1657,8744801651410431770822),(1663,125908377288852),(1665,139104060186781),(1667,828755250437603476),(1668,127008492937426),(1671,136355080085624),(1672,869298094457921684),(1674,9298127387684947132540),(1675,139104999710877),(1676,16912425057),(1677,119860996194508),(1679,93696104699460627078701094),(1682,1008926177124515936),(1684,846779546632364196),(1686,76473450466227646140825776),(1689,1085473624411127961),(1690,1031430430090764457),(1693,262474421489161483201370275844),(1696,8377402724799867251619418779992086),(1697,1108003719927685270),(1698,2474746160557239841457292339200020),(1700,8818588628804915822788),(1702,2040039),(1706,45340179039300745980985368),(1707,1035953267077488745),(1708,76473745681695617137934504),(1710,136905372475573),(1715,136903627546777),(1719,118211795460249),(1720,1085495067438252168),(1721,123709689569415),(1722,120410818699412),(1725,124825059259460919809728537),(1728,11363649242107862130708),(1729,8560118009301034123397),(1730,2454463750953809558968432324689940),(1732,84628054130599149541924872),(1733,16980476083),(1734,711654505246302225),(1736,15436030071),(1738,954848886466486293),(1740,869294244623491205),(1741,864795044384989340),(1742,14295441541),(1743,117111948624005),(1744,132506654990502),(1746,89767428043307229095829545),(1749,93696436993080272397582358),(1752,1044961022799421573),(1753,869283245211238424),(1754,55617081744409742328144007),(1755,1135026966690889852),(1756,1135030815786934396),(1759,8892344059559182409887),(1761,9150598493085333971064),(1765,107598678076772488547999780),(1767,107598678058758090038738980),(1768,1085497267669303465),(1769,1085468676608802961),(1770,84628054391823321830498329),(1771,8301899612812734611484),(1776,8523251547150365376681),(1777,596756620472179851530843201705),(1779,1031430429688012936),(1781,4706083587042524787242653369860265),(1782,1085498917272559790),(1783,8892199942722309013664),(1787,626470505997975948301130211497),(1788,122609909473438),(1789,136905372401833),(1791,1035937327917416615),(1795,1860050971695439894),(1799,9297983259302731743356),(1801,132506252320928),(1803,136905372278937),(1804,16107151425),(1805,126456051982423),(1806,16711491737),(1815,16712122597),(1816,1013428127618293917),(1817,16980336828),(1818,11400484168065083408392),(1824,9335174030108284944436),(1829,70124818818631641123307656),(1843,1139543212782207150),(1845,1085497268139057319),(1847,93393799696300595745202212),(1851,15101190303),(1854,84628054391816724827807751),(1858,84930507212178157044424729),(1859,13872523567109692391477),(1864,139104395575453),(1865,1085495067438088367),(1869,16711688375),(1873,9335137974922383720601),(1875,13208945173718607781929),(1880,76473819441644816452649086),(1881,123709756276895),(1887,16980402364),(1896,1044961022799683717),(1901,127008962683044),(1902,64383048337723666600181892),(1903,5132058764535590465852076123717784),(1904,50780714243507894331039753),(1906,9335183041157240832120),(1907,14905446626656480772125),(1911,74961259836229473207877752),(1917,8265100695865148883040),(1920,8523265057949247438998),(1921,262463237855265752723526688774),(1922,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd62b380350b61 0x956248851508e1 0x2b02146c0ed0be5 0xb6418042958276) (w 0xc8c24f42a387b6 0x2be59380ae8553 0x2a2a159c01d090d 0x454542c5884e)) (q (w 0x18b45df847a8593 0xb6411f88aa85b3 0xb6e11d86a685b3 0x91a174cc9714b5) (w 0x15142694247891e 0x3ac6c443018912 0x14c18382728647 0x190c2f385310e6a))) (q (q (w 0x2be39d80ae80a7 0x7aa19bc78b0c45 0x10f426a41eb8bb2 0x69e20481a68687) (w 0x147a094c72b0251 0x158c2f64355821a 0x86e335821a86bb 0x16020b0c56502c1)) (q (w 0xd042ad43618e36 0xdae15b8dea86cf 0x7021c8c6fd1d61 0x1c7422641c18e56) (w 0x4f6394813c875b 0x762158c70f0561 0x194400f41d98e2a 0x29d43288a6a803f)))) (q (q (q (w 0x211c1d38de08793 0xcd41d3829e8797 0x90e245824287b3 0xf6e53586571361) (w 0x22d21f1cb511711 0x70e23e847f0386 0x29dc4d988d714d9 0x294c46b8a5487db)) (q (w 0x49474d89dc87ef 0xb1e163861687f7 0x10062b384c50c0d 0xe561cf88470729) (w 0x2aca141cd1f0505 0x22ea217c71307f2 0x261a09ac135027e 0xa142d7801d0036))) (q (q (w 0xd041298da516e6 0x320200dc2210c16 0x1764300401d8cd2 0xca61d98328889b) (w 0x36e2239c0011361 0x2a2a23ec1f11d66 0x17644b8445388a6 0x121e12e8443149e)) (q (w 0x1b0224ecdfb1515 0x374429686ad056e 0x2c840b682991712 0x1be4571854d0b46) (w 0xf8a0b6c6750e86 0x2d044dd86e90b42 0x126c419804f0b06 0x21a42dd854d02da))))) (q (q (q (q (w 0x15c441288df1046 0x127454586750b46 0x1c940928a3d084a 0x29d46148a8a893f) (w 0xfbc4f083e91092 0x26c41e3845314d6 0x112c63c8a8f093e 0x2074597834106f2)) (q (w 0x273424388211132 0x18dc54543e9925a 0x114e2dc881687df 0x2b42243c49d1361) (w 0x28041e28a9307d2 0xfbc52783bb0782 0x2a2c24383af13ce 0x153454543c19362))) (q (q (w 0x7c423e860687d3 0xb140b98cfe83e3 0x820b9ca3d14d6 0x5cc6c083670ca6) (w 0x94c54581230df2 0x1fbc44c8d4d14ea 0x2aac40e8821165e 0x10cc1e085eb149e)) (q (w 0xd040f889711526 0xef44e683b113ce 0x2e220b9c3ef0206 0x7c630884d90d5e) (w 0x22640f88c2f14d5 0x94c57183811042 0x2a4c53a86f9084a 0x168c09186730a9a)))) (q (q (q (w 0x5cc49681251516 0xfbc52741f18782 0xd9a0f8ca3d03e2 0x3b41b3447d9132) (w 0x1fbc40e8b2f1b02 0x622076c8211132 0x3b41c34487900e 0x29ac2438341093b)) (q (w 0x28040b9892d1c5e 0xf04129872903e2 0xedc2228a8a890f 0x25c455c83410312) (w 0x7c45008c7b070e 0xf0412987290bd6 0x62654983ef149e 0x33fc24780290a7d))) (q (q (w 0x2a2c5358a3d058a 0xedc4e6834101da 0x1bdc37c81890206 0xf0413c85eb090e) (w 0x7c45008173125a 0x1f46dc85e08207 0x47452789710e5e 0x24b40818113024a)) (q (w 0x40e0f88a0102e6 0x40e0818d4d14e9 0x279c39881231515 0x2abc51e41038206) (w 0x320c6548a3c82e7 0x19ac07f83cc8313 0x7c63c78a3c81ff 0xdd41b980ff0c5d)))))) (q (q (q (q (q (w 0x1c1c3818b6903ce 0x22143cf8aaf047e 0x2a2a07fc48f016e 0x2a4a11fca3d1376) (w 0x15ec4e68aa90ef6 0x139c54a886301fe 0x13c4c584b70f92 0x55c0f8823f00ba)) (q (w 0x4941bc87270c62 0x40c5478a3d0b36 0x2a4a07fc49b149e 0x218c430857b0efa) (w 0xf2439f88c110a2 0x18c424d80ff1906 0x2a3c2cd81250e4e 0x25c207fca4f0206))) (q (q (w 0x17546bd8a930866 0x40c547859b0b76 0x7c419d85fe83e3 0x230451e81250abe) (w 0x166c31883c90e7e 0x40c54787271906 0x2b4454541f187d2 0xf8c2968db6847f)) (q (w 0x2a2c33b84c90912 0x8fc2dd8a651362 0x28f453583e903e2 0x2a2a0f8c103151e) (w 0x4b46dc84c90cd6 0x28f407f81f1091e 0x170454940ff949e 0x1b6c36e822b03e3)))) (q (q (q (w 0x2440608c968457 0x306578829e8123 0x26c411a86710121 0x2734115824b04a6) (w 0x297c048c70f1906 0x8d469a80c0847f 0x79448240c18766 0x79602e808302c6)) (q (w 0x7544e6828d15f5 0x1e6c28e81e112a2 0x25c421b882f144a 0x18d4414428d8896) (w 0x1564417857f0d06 0x1c9c1bd828d086e 0x112c12b8599024a 0x320c11a89cc8677))) (q (q (w 0x7c405a437b8e1e 0x170c19d41f1824a 0x33fc535433b8b7a 0x34ec29a85f9011e) (w 0x184c28e80e100da 0x15542ab81db1b0a 0x4a42be8b59051a 0x28f45128a810676)) (q (w 0x95c4d88031024a 0x230c3ab88cd0f5e 0x232c44188c110c6 0x23e3c3871f0e7e) (w 0x373a048c1250121 0x182c30b80418082 0x17414e823514d6 0x78409080e30c26))))) (q (q (q (q (w 0x27341d981d512a2 0x1d5c578897116e6 0xf4421483d30f5e 0x1cfc04788cd1186) (w 0x28f438f824b0122 0x23e4d88031024a 0x17042e183470519 0x1ebc1608387144e)) (q (w 0x1cfc46688c1104a 0x23c09e822b05f2 0xc40928a3d0e3e 0x8ac1e7408f9362) (w 0x7c20eac1250e3e 0x297a047c08f0122 0x374c54540919812 0x1e040800683e3))) (q (q (w 0x30a115c237054d 0x1fc5e24237861e 0x2f3c37c8ac4851b 0xc3e51e8a8b0cea) (w 0x280219dc6db159d 0xc3c54783c197c6 0xa3c0428b46861f 0xa3e51e830f0772)) (q (w 0xdfc42e88a31109 0x2dcc7818afa861f 0x123c05c43b98e1e 0xf3e0198cfe8173) (w 0x12bc6db88850abe 0xa3426984cf0a76 0x90c2478edb1692 0x2a2c2a6809087a3)))) (q (q (q (w 0x1d742af8ca687a7 0x33ac1618db706a2 0x91c30687350556 0x19046db43518486) (w 0x123c12183d3025a 0xf6c545864f147a 0xf4e4d8865514ea 0x183423883510839)) (q (w 0xf6e51e87330956 0xa121a8c3511479 0x16ec02e88930fd6 0x1ae4029824b099a) (w 0x297a029cda10a76 0x4b46db43e98f0e 0x24b42cd812500a6 0x123c1e882430432))) (q (q (w 0xf6c5278a3d1db6 0xf4c4d8835113ce 0xf3c12040538c1a 0x90c6db855f0172) (w 0x12bc51e8edb048e 0x2a2c029c053094e 0x9066018cb48173 0x28645d1828f0f4d)) (q (w 0x2b1438381050ade 0x2a3c1da83c08487 0x91e52f82430206 0xa3e17a8105061d) (w 0xef45008793151d 0x91c14782f5876a 0x341c1bf828c851f 0x91c17a810502f2))))))) (q (q (q (q (q (q (w 0x91c0b58242848f 0x2d9a0b5ca3d051e 0x12c1d04243827e 0xb6a123c343110a) (w 0x2da451e428d892a 0x33ac525428f86f6 0x10cc5e689a085b7 0x1af44b189d9104e)) (q (w 0x39dc0a9806b0dbe 0x1e24520845d1496 0x2e9444888250f0e 0x1d6c16d8a450ca2) (w 0xb6e386868d0ede 0x72e0af81cb02c9 0xbd617285110d59 0x3340e5884b0565))) (q (q (w 0x1ed2066ce7d19b2 0x20411541cb8102 0xb961728c528457 0xb02097c12f139d) (w 0x233441288c11b56 0x4ec0ba430f824a 0x31c285809482eb 0x1024151830b192a)) (q (w 0x301436f40c7973a 0xa8e19a840d0472 0xa0a1a1caff1941 0x93612688250fe6) (w 0x2902141c1330ed9 0x2e74097435195f2 0x89e113886486f7 0x292c528878706a1)))) (q (q (q (w 0xb3c0318c2286a3 0x2b440de815d0b76 0x208c59787cf0fba 0x3ac22187ab103a) (w 0xb6a167c433023a 0x3afc51681910906 0x290c34e82af0ee6 0x2bfc3b986f50eb2)) (q (w 0xb3c097840d162e 0x250c0e68a09148e 0x258c10488f70402 0xd44103891d03ee) (w 0x646528815313b2 0xabe44887af16b9 0x292c0c8831b1481 0xb3e2a68de28323))) (q (q (w 0x87418b808b0fed 0xb6e3ab8691124e 0xc5e527878114a1 0x1e24528431b8322) (w 0x4ba18dc31b13e2 0x1e3451e4351881a 0x3f412343a18002 0x2bc45ba850f0482)) (q (w 0x19c406042479a6a 0x3f413088848783 0xdbc1b98b811806 0xf041258387067e) (w 0x1c7439f88cd104a 0x5ac49681250b36 0xf3e11a83b30002 0x13444280fd1455))))) (q (q (q (q (w 0x193c1aa80c1054e 0x8d469a8af1079e 0xa021aac3b30002 0xecc5ce852b161a) (w 0x1e7c25e8026879f 0x1aec04085e7110a 0x2d341e7836d04c6 0x193c1e48a8b066a)) (q (w 0x77448240278766 0x392c02e80830c26 0x2e74694436d8cce 0x86414e831d15e2) (w 0x23343e8808f03ca 0x3fc0138a5f0e7e 0x9e42b8812506aa 0x5ac496859b0e3a))) (q (q (w 0x18f2047c3b30002 0x304236820d15c6 0x7c426e8677066a 0x383c1ca86f902d6) (w 0xd2c0d388470726 0x279c545850f0766 0x23e0008a75011e 0x404783c11905)) (q (w 0xd5412389e6811f 0x3020f2c001046a 0x36fc54540c18cba 0x2a4c61285c114be) (w 0x1cfa0f8c0010ae2 0x23a11acc83004e 0x98c1e740c18182 0x7c4160424784d2)))) (q (q (q (w 0x166c38e82351182 0x9a6000816b125a 0x69e1a581a70795 0x241419481f1019d) (w 0x36141d681dd12e2 0x14ac070810b12a2 0x320c2cd871d173a 0x49412380c1004e)) (q (w 0x5ac49681a713ce 0xdb443b40cf8002 0x1fa428e81cd08ca 0xb04094841f0092) (w 0x289438e80b50af6 0x18c41d982790b36 0x218c0b5892d024a 0xaf4173831d03e2))) (q (q (w 0x233446087d1019e 0x9c0d389e7046a 0x1c7412380c11906 0x40b5892d0b36) (w 0x4f41878a928093 0x166c38e8027046a 0x24b4092824b14ea 0x124047800102d6)) (q (w 0x229c07e8480804f 0x794338828f0456 0x418e8261004e 0x9e024808f0766) (w 0xf3c134804d1bcd 0x23c1258001004e 0x9941e740278092 0x23c01389e704be)))))) (q (q (q (q (q (w 0xb12013c0010092 0x1c7431d86ed0af2 0x132a024cb4310c6 0xfa4047c12d1b72) (w 0x90411d87a7016b 0x221402680591526 0x2e74586834b0fb2 0x2c0c48240c1873e)) (q (w 0x33743e881f31572 0xeb416b88cd12e2 0x304641824506c2 0x2544225827114ea) (w 0x166c4d883d309ba 0x384120816b125a 0xd2c3ec88851a22 0x3061cf8b9d161a))) (q (q (w 0x279c4b88e0f1649 0x94436d83ac819f 0x2a4c06080cf0253 0x2e7468887d901c2) (w 0x13744a8834b073e 0x24b42cd83d313ce 0x166c09440c182d6 0x7742f889048253)) (q (w 0x33c1d18c831b0a 0x13744a8812912e2 0x5ac496859b0e3a 0x279c1a5839f1526) (w 0x1d5c3aa8040834f 0x1cfc46688c30fe6 0x1c745358c830c3a 0x1e1c21340418b36)))) (q (q (q (w 0x184c0f2ca8b00ba 0x7c6308859b0e3a 0x21ac3e881e50631 0x73c0f886db0afa) (w 0x18441d180cf0b9e 0x38c1b982190082 0x2a4c08981a701c2 0x25441a5839f0726)) (q (w 0x166c38e89e709ba 0x297a067c16b125a 0x320c4c6878718a2 0x79602e82c4834f) (w 0x30b20d3c1a71525 0x126c05a41f183e6 0x2a4c02086110092 0x1fcc142805d0f4e))) (q (q (w 0x69c39f88cd1182 0x38407183730432 0x166c38e84dd12a2 0xc24125816b125a) (w 0x319c53a80cf05fe 0x279c21e839f0696 0x3044d883d3056e 0x5940e684468083)) (q (w 0x92c14287f10f9e 0xe7c1bf88848093 0x2d40f88904816b 0x864024805d00d2) (w 0xe7c0b5892d1362 0xbfc183826b07a6 0x2d607e82808093 0x9ac05a804906e5))))) (q (q (q (q (w 0x2a4a024c39f0696 0x10402489710252 0x10f46338a75019e 0x26c41e9859b0182) (w 0xd2c1cf816b125a 0x1064f384dd12a2 0x279c0208e9b151d 0x2d425983728083)) (q (w 0x293c1a5814f1a2a 0xe6c3cb80b48093 0x157439b80490732 0xe7c1a58041149e) (w 0x381c6c2404193ce 0x1c7c09081e10f92 0x1b5c39f4049824a 0x1f243e78a951196))) (q (q (w 0x30ec55f40c18e3e 0x24144b880a30a9e 0x262c0ee81cf00ba 0x12452f80c1055a) (w 0x12620f81250b36 0x73c52f860f12e1 0x297a067c15f03c2 0xdbc11d80090c1e)) (q (w 0x24b42208abf173a 0x57a094ca4f02d6 0x25c408e81cf0182 0x24b4024841f0252) (w 0x2fd46db412982d6 0x297c256859315c6 0x293c2ae81290b3a 0x42c05a89510092)))) (q (q (q (w 0x4a60b5892d01c2 0x5cc5ef848f1189 0xbc06341a78aba 0x58c482805d192a) (w 0x102c20f80c10222 0x73c08e84551806 0xbe0b5892d10ee 0xbc2cd81a7149d)) (q (w 0xdcc5d18abf12e2 0x5ac49689b106e2 0x23a017c3d30082 0x3a2047c2450f4e) (w 0x3146db8bfb0ba6 0xdbc1ff8455032a 0x297c571821f011e 0x43407e83790b3a))) (q (q (w 0x52c2ae804b00ae 0x42c4a88049149e 0x2d40b5892d01c2 0x1041e9802f0252) (w 0x30406740579362 0x44c5278057011f 0x2d409489510092 0x10401780e10216)) (q (w 0xf4c0b5892d1362 0xa34004402f883e 0x17643368a5f0026 0x4746a18971157e) (w 0x384663808f0226 0x15c420f816b125a 0x297c2ec8bd080af 0x2e741bb823b0012)))))))) (q (q (q (q (q (q (q (w 0x5ac4968441157e 0x62439f40c78ae2 0x1c7c6738a951182 0x25c40a580c6819f) (w 0x5ac4968057019e 0xdda02bc159083e 0x110455f8b9d0476 0x1244a840c7984a)) (q (w 0x15f406380e10216 0x230439f86db1906 0xe144118a9510d2 0x24b402b8a4f024a) (w 0x12620f871f02d6 0xd742f18ae30025 0x16742cd8a5f149e 0x1260b5892d0092))) (q (q (w 0x12402bc1731109 0xcfc3828707069e 0xf4c4d8802f0df6 0xd3c02b402f8082) (w 0x140c06640498e0e 0xe1a02bc61b0c2e 0x94c0ea8437068e 0x15f427985c10b86)) (q (w 0x31e03381250e3e 0x31a05cc65b0171 0x218c16088350aea 0x1cfa063c8db104a) (w 0x2a5446483870dba 0x1c7c14287eb0fde 0x2d40248290819b 0x2d62f180128093)))) (q (q (q (w 0x24b42cd8b1b149d 0xd7405a40cf82d6 0x24141048bec816b 0x1f3c0ae80e980d2) (w 0x1ccc53a8bcd1046 0x10cc06780e1016a 0x2b8c549811d039e 0x183c2ae895112e2)) (q (w 0x166c52f8a4f198a 0x24b44d880410b3a 0x33e024802f02d6 0x17407089bb1189) (w 0x10cc299808f1516 0x183c4b8811d039e 0x2c1e9816b125a 0x1bec5498cc512a2))) (q (q (w 0x26c43998a7504a6 0x4a602480cf0082 0x38408e8433011d 0x2d42ec84ff12e2) (w 0x25445498129198e 0x1040b5892d198a 0x1574067804907a6 0x38c063408f8122)) (q (w 0x361417c88cd1182 0x75409e873f0c26 0x289412980db047e 0x297c0f081250e3e) (w 0xe1c13e8056818f 0x2314279833f0dda 0x20943e8875710c6 0x230403380e101c6))))) (q (q (q (q (w 0x184c6c288cd1186 0x2e45358c8305a2 0x297c0f080c714ea 0x1c7c1e989b1144a) (w 0x15e0b5892d024a 0x19e0b580e91259 0x153c038834d0551 0x25c448288c50146)) (q (w 0x262c18c81dd01c2 0x23343e8806702c6 0x29d405c8a6b05a2 0x49401789b101fe) (w 0x293c02b816b125a 0x2c01d80cf011e 0xee22580410092 0x12623286df1515))) (q (q (w 0x320c53a866b00a5 0x33430982531516 0x7340fe890500d2 0xddc1a682190092) (w 0x21dc4a8810b06e2 0x23c52781250076 0x24b44d8802f019e 0x10438f83d302d6)) (q (w 0xb7c55f8c24805f 0x35ec1c2833f06ea 0x49446688c1104a 0x107c0b5892d149e) (w 0x1cfc5a98c828077 0x6bc38f803b0093 0x293c2cd82010216 0xee0b5892d198a)))) (q (q (q (w 0x14e0c786df1319 0x44448283391319 0x6b4235805312e2 0x232c02440538402) (w 0x166c01d80530f9e 0x2446628a4f024a 0x26c443b89510216 0x1c7c1e9816b125a)) (q (w 0xcec3e4403b8082 0x1262cd81630c26 0x1e1c024812b03c9 0x47438f859b0b9e) (w 0x159a024ca930866 0x307c54540539016 0x157461080531b6e 0x14c2588db680af))) (q (q (w 0x22029c55d1842 0x15c40298a5f0172 0x14e4d8816b125a 0x73c0298049149d) (w 0xec0b5892d12e2 0x1264d8804107a6 0x166c01880ff018d 0x15c0484031949e)) (q (w 0x112c0248a750062 0xf4c01d816b125a 0x308a018c9b10082 0x4fc13b403b8446) (w 0x14e1a4820e8093 0x107c4a68b3b16f1 0xc4c237846703f2 0x94c00d82bb07ce)))))) (q (q (q (q (q (w 0x299c4d68a710e2a 0x215c70e864f0cca 0x1c9417d83c30e96 0x15e17782fb13c6) (w 0xd3c5ea88571189 0x228a033c3c301ea 0xbec03388ab160e 0x15c1e1812f10ba)) (q (w 0x81c3c18a5a80cf 0x4bc08c8a8b00ce 0xbbc17d83c300ae 0xa8c23740579d36) (w 0x2e345454067881a 0x1002047c3b70232 0x296c3a3874b0df2 0xedc6ae8a39011e))) (q (q (w 0x1be46174091825e 0x3b45338e2f1472 0x4941a08253070e 0x61c051c929042a) (w 0x2b44d680570122 0x1cac05140b98e46 0x2e605c8a8c8147 0x180430385d31775)) (q (w 0x2e605c8a4b018a 0x334a062c3ab1611 0xa145da80c780d2 0xaec07683d505a6) (w 0x94c14b801b1b4a 0x1c8406289e30682 0x29e42258653151a 0x8544d682210e2a)))) (q (q (q (w 0x1cbc7178a67015a 0x2da40508106818b 0x126c51c848f19fe 0x1bdc37c8a8d09da) (w 0x21a4533866f1c5e 0x94c1c3882301da 0x1cac1a089ad06ae 0x3a6c4f18215024a)) (q (w 0x2b449480c51496 0x24402b80b914b6 0x2e6129849c8143 0x28b43c180011479) (w 0x3b453640c5947e 0x4941298b69070e 0x29dc4d980170682 0x29aa066c9e914a2))) (q (q (w 0x133a067c7830002 0x123c67f853f0052 0x1e0c53a40db8ce6 0x33c6778d8081c7) (w 0x21a4276849b01b6 0xd5c40e8823165e 0xd0409186f90dee 0x252468b80e2819f)) (q (w 0x36e0928341026e 0x33fc5b480330a7d 0x2552019c673091e 0xfec1a080cf819e) (w 0x1c5c6a689dd14c6 0x48c37b86f90066 0x49406740e386ae 0x33e09187170682))))) (q (q (q (q (w 0x33c3c1800113cd 0x48c37b8717019a 0xeac06286731a9a 0x24405080ad15da) (w 0x33c06d8314819f 0x1c5c06686f501c6 0x3146a681230dee 0x19cc0568aed0756)) (q (w 0x11ca067c0910142 0x1c5c06680cf0f06 0x19cc57683ab1a9a 0x2b406281230dee) (w 0x6a067c0910142 0x3b45bc8313170a 0xd0412982bb0ca6 0x26841c48a450e2a))) (q (q (w 0x33401980cf1486 0x48c37b86f90e2e 0xd5c22580c51a9a 0x2bb41d580ad0ce6) (w 0x31a067c0910142 0x19f41668bb507aa 0x3694076801b050a 0x88432982970576)) (q (w 0x31e12983410e42 0x1b3436a830d1bd9 0x3b44a540db88ae 0x18dc06740e98682) (w 0x1c5406340cf8142 0x1d0c3978a4481eb 0x31c00c40ff9a9a 0x25fc07f844b0e2a)))) (q (q (q (w 0x28c207fc5990ce6 0x290a083ca2d003a 0x320437b86f90066 0x41e33981070246) (w 0x41c07f8c810711 0x166433980ad15da 0x2441ab844b019e 0x36c23540cf8142)) (q (w 0x6c346831307ce 0x17dc32982970576 0x243c2258d4d1246 0xfc44898aed015a) (w 0x246a06dc7150ce6 0x15dc37b86f90066 0x2b404883571242 0x36c0508057019e))) (q (q (w 0x2840488057019e 0x1be40198920819f 0xd5c09180db0dee 0x33206dc0ad1236) (w 0x48c64086f70e2e 0x28fc33980ad1a9a 0x24405080db06f2 0xeac4f440ff80ae)) (q (w 0x3fe05080ff15da 0x33c1c58af913b5 0x75c0ae41078142 0x1be40198a2e8233) (w 0x3b452985770dee 0xd041ab8253070e 0x2952076c1251346 0x18dc52080ed1a9a))))))) (q (q (q (q (q (q (w 0x41c57c80ed8e4a 0x28406780db015a 0x24607f80570122 0x2bb4091845f1939) (w 0x33e3978a2c8143 0xfe406dc4330175 0x7dc4a0896101d6 0x28bc4eb8a3f0402)) (q (w 0x33c5c780ff8e26 0x1bdc37c8033147a 0x33e32683570246 0x31604880c501fd) (w 0x33e04880a1019d 0x28451e80c51459 0x39bc0c940c58122 0x80461b89390d1a))) (q (q (w 0x18dc06240ff8442 0x276a062c67307e2 0x31c4a440ed81da 0x41e4a389351272) (w 0x804094c78301d9 0x1c4c1fc8107820e 0x48c38b80cd0896 0xeac6408d4d0f76)) (q (w 0x279a095c67315da 0x26c45358a7501ea 0x1e0c0fb80ec81eb 0x204454a844312d2) (w 0x1c4c22580c713c2 0x2cbc217413d8682 0xe1c100881d128e 0x298c071825301da)))) (q (q (q (w 0xd0409e8a4307f6 0x1eec0918717019a 0x2bb41d58c811a9a 0x4a2071c12b0ce6) (w 0x38c4ee89df01fe 0x48c38b80cd08c6 0xeac6408d4d0f76 0x38e389867315da)) (q (w 0x1c5c066844b020d 0x1c4c6a687bb0246 0x2bb41d586731902 0x80c09080ec81ff) (w 0x2ec40b84330f9e 0xd0407f80eb085e 0x4ac07189971342 0x1c5c06680f50e26))) (q (q (w 0x48c64083ab0f76 0x33c0628aed1a9a 0x19cc048844b0142 0x1d9400d40a1815a) (w 0xcc49082970ca6 0x48c49186f70df2 0xd5c389891b1a9a 0xeac489892f121e)) (q (w 0x15c05080ad15da 0xcc000892c8067 0x2472019c0570142 0x28433980331902) (w 0x3574097403380ae 0x85c46240338066 0x28e44118aaf0f9e 0x1bec2198069179a))))) (q (q (q (q (w 0x25b44808a710df2 0x215c60587471596 0x23c52d81f70412 0x73409280ad135a) (w 0x15c01989290122 0x1a04525408f876e 0x278a047c033011e 0x23e019808f074a)) (q (w 0x278c05680a31359 0x15c047812f1d36 0x1ca405c40918066 0x31c54640a18682) (w 0x299c38a8d4d14e2 0x26b40488a4b0ada 0x4bc74d89e3015a 0x15c0198929011e))) (q (q (w 0x31bc371408f8896 0xbf2048c4e30b6e 0x2bcc359825705d6 0x452540a38862) (w 0x292c0488a388173 0x26343c38a5b0002 0x23c048ca89151a 0x3360478978818b)) (q (w 0x296a067c4a90991 0xe7c09740cd819a 0x16402684ca81c7 0x72c00386ac80b3) (w 0xcd433b8c370456 0x1e2a68153074e 0x3b64968781125d 0x3d633084ab0f81)))) (q (q (q (w 0x26207fcc41147d 0x26cc5368acd112a 0x3fa083c64b14ee 0x3ac56641218b6e) (w 0x24bc4a989b314da 0x174c090800e8253 0x486637815315a2 0x3fa095c32f0261)) (q (w 0x6342f4413182a6 0x139c275813d8162 0x19845a041598242 0x367c2b784b70052) (w 0x5ce248800b0a9a 0x31720c3c4a71735 0x25c20c4c45b08c6 0x47c094818f8f02))) (q (q (w 0x166c39f80f91186 0x4bc18b80ed1906 0xb8401c80e1021a 0x130c34682f50d5a) (w 0x1b4c3688c510c9e 0x7dc1048bf70312 0x20cc29482110c0a 0x336c057800b0a9a)) (q (w 0x5cc0c3800702a6 0x1e046aa40078922 0x36344724039925a 0x3e608f831902c6) (w 0x1f4407c818f12e5 0x1742cd873f119a 0xde42258bf70072 0xc6c01480af0bd6)))))) (q (q (q (q (q (w 0x1fc32281531906 0x328c265864f0cd6 0x12440b980070f82 0x564098854d19b6) (w 0x4ba003c0c50242 0x1e0428b40399baa 0x2ff2057c1531b6e 0x254a07cc59b0632)) (q (w 0x202409741218f02 0x1f4407c812082b3 0x1c742cd873f119a 0x25c401c895081f3) (w 0x23343e880f90062 0x19ac02e8c830e7e 0x132426582cf0c9e 0x1f1c2a681531736))) (q (q (w 0x4ba01cc59b0e3a 0x26c453a8a6b122e 0x1e041f640318062 0x230c3ab803102b2) (w 0x193c33b86610e7e 0x120c24783e31906 0x20c429685270072 0x1c742a681530c0a)) (q (w 0x3b841f240318b36 0x1cfc46687d102be 0x231201cc71d0b36 0x24d207cc39f0696) (w 0x2dac472811f0222 0x38407c812f01d6 0x1cfc46687d10072 0x1c7432786770cd6)))) (q (q (q (w 0xe4a088c1cd0b36 0x211c4dd804d0096 0xdfc5d180f909de 0x192a07cc39f0696) (w 0x19240b1cb890d72 0x3e409780eb0072 0x21a07cc54d02a6 0x123c4dd84c90952)) (q (w 0x3e4070803902c6 0x55c2a681530242 0x8243858111039a 0xe62f587c703ee) (w 0xcd4413852d15a1 0xf2201cc0af0072 0x4bc6a484fd091e 0x19dc0138827011a))) (q (q (w 0x1f1c4a8854d066a 0xf4c27e812e81f3 0x2ae44a880f90082 0xde422580310072) (w 0x2bc3e381530bd6 0x3c407640318262 0xf62018c1530062 0xadc17086c104ce)) (q (w 0x19dc4138dd10d5a 0x3b7201cc153066a 0x13440438011196a 0x18fc5e484f48083) (w 0xb841718041095e 0x16a42af87c70d5a 0x54c5c4873515a2 0x154c278812d0072))))) (q (q (q (q (w 0x1b7a01cc54d01e2 0xe461b8461063e 0x16ac2d4854d0c0e 0xadc356403995a2) (w 0x2e2401c86c103da 0x4b4278854d02a6 0xe408880ec8073 0x181c0c685531906)) (q (w 0x17ac01880f1025a 0x4c43e3854d02a6 0xc600380c50636 0x51c5ff807d02f9) (w 0x164c00940398e6e 0x10639b814f06ba 0x2214043c7811141 0xc402081530072))) (q (q (w 0x118c3684031800e 0x164360850d0c0e 0x15345eb839704d6 0x1c1c0a7873709ce) (w 0x1a84079404187ae 0x10e4423843d0dbe 0x139c2a6804100b3 0x16627380588083)) (q (w 0xaf410d875f12e9 0x13ac0a982751886 0x15342b2805917ae 0x1042748353028e) (w 0xe5c1d387370c62 0x13a41a9814700b2 0x1cdc2a686310082 0x29d43c08a768083)))) (q (q (q (w 0x2be0a9866100b3 0x2f5a02cc15300b1 0x2ffc383847b009a 0x12ac56f80c90a36) (w 0x2bc095884700b2 0x51c27440598a9a 0x4f40208059029e 0x1c01884e709d6)) (q (w 0x56c0974007818a 0x1a5c11c86d48063 0x10341a140418cb2 0x2c4202cc39f017e) (w 0x9c01740af874e 0x24b2013ca4f147a 0x1e0452f402f82d6 0x3260038787017f))) (q (q (w 0x164064800707b9 0x64202cc0c5025e 0x84c06240c98002 0x312079c43d18ea) (w 0x452040f980d6 0x1442a880b28223 0xc44369839d037e 0x1aec136808d0e0a)) (q (w 0x2ce33087350556 0x48648f8787125d 0xf5c0be88b710dd 0x1bfc3ac8b1b195e) (w 0x4ae3b78a310dea 0x1cfc46187870251 0xea402c870f0b3a 0x2cc3258d9108ce))))))))) (q (q (q (q (q (q (q (q (w 0x3e419282bd1bde 0x1a340d280f3015e 0x22ea094c0c50ee6 0x32bc1eb817d116e) (w 0x28bc2ae8edf1636 0x4a40008a410e6e 0xea402c8357000e 0x37bc05987bb08ce)) (q (w 0x3cc07c8325057a 0x3143b9869d034a 0x4c63c389b28253 0x4f62ce861d0442) (w 0x269c43a82cb1465 0x167439f88c3027a 0x4f63258d910e1e 0x32bc11483d71175))) (q (q (w 0x4ac09e8a2f0aba 0x1a7409081290192 0xea405987730d1a 0xaf41928def08ce) (w 0x1c05781a501f2 0x2be07980c500b2 0x2524281875519b1 0x1bbc1a280eb0c2e)) (q (w 0x8844f088f306b6 0x1d5c46687af0fe6 0x76400140b39186 0x182c0f080eb003e) (w 0x26a44cd89a7126a 0x1ebc3ab8b430166 0x233446188c10fa2 0xe387859d0e7e)))) (q (q (q (w 0x1de4692853b0265 0xfdc6e584830d1a 0x28bc40a85b7111a 0x251411080eb06b6) (w 0x44d18a551482 0x364432581150006 0xb9c20983e70e1e 0x12ac064400398ea)) (q (w 0x198435d826d0bce 0xe63a8003003f 0x1e1c08a809914a9 0xd7c08388111686) (w 0x13d403f817901c2 0x1c2419f835302fa 0xf9c387869d0ed2 0x5042c8849b0f76))) (q (q (w 0x362c1cb40b38e6e 0x12e412580b301f3 0x1cdc2d681410726 0x4841d48ea30192) (w 0x3e200fcc75003e 0x2ce39b83a90282 0x32207cc0011485 0x7c34681210166)) (q (w 0x2bc07980070006 0x422001c059018a 0xe06280030cd6 0x10140a184f51a35) (w 0x1dc10d820d00b6 0xdac6998dd31b06 0x27412f8e4b1d26 0xc1d386771922))))) (q (q (q (q (w 0x104c63a8403064a 0x1641ab8007015e 0x40c52f4003818a 0x2763c28a3e803f) (w 0x3144fe40af93de 0x26004812e8167 0x1ab2057c0af0205 0x3f41ba40f385c6)) (q (w 0xfcc1f04107869e 0x179c28384d08213 0x14c1c04121899e 0x14e1bc8005070a) (w 0x29aa094c08f1229 0x49441540f981f2 0x14e46b981fe8257 0x15409041338a86))) (q (q (w 0x191c61a40558096 0x27f2090caaf021a 0x4c0ff413d8f0a 0x53e0fb844c8287) (w 0x56e3c2878313e5 0x58e0758e35085d 0x27f20b9c3bb025d 0x40c056c0ad1c32)) (q (w 0x28e461787e282f3 0x19e43a186f50df2 0x176c360417982f2 0x20c14c820b104e) (w 0x7a46cd88331642 0x15a43b78af90352 0x2d0434e8498830f 0x2c03b876b10be)))) (q (q (q (w 0x61c6fb8527096e 0x1d0c37a86f70df2 0x19d470b8d4d1902 0x2bc0c3c7bd15da) (w 0x30da057c179011e 0x62618182b70d5a 0x15343e28b89169e 0xf8c14c8b40831f)) (q (w 0x1b020c8c54d0da6 0x1dc4dd81910312 0x1be4419852715c6 0x2bc3a18c8102da) (w 0x19d46a68aed030e 0x40a057c179011e 0x77c0f1416d8f0a 0x2bc56880ac82f3))) (q (q (w 0x31b456886e2815b 0x2b400f84770162 0x21b2056c0af0bd6 0xd42b440af8ba6) (w 0xcc4d640b18eb2 0x2ae055812e830f 0x11420c4c7d9025d 0x1e0423941918e3e)) (q (w 0x61c4d789b31342 0x25f43c089b0832b 0x61c4d7899f1366 0x69c0578ad0834f) (w 0x2be0ca8c6f032a 0x24f20cac661032d 0x123c1024197894a 0x6a609189ac834f)))))) (q (q (q (q (q (w 0x6a2085c10b025d 0x1e144d941a98e5e 0x26644d080011362 0x17f20d4c1a9030e) (w 0x1e244d941ad8a92 0x26b20d4c1a9135e 0x2be0d48999015e 0x4c605781311345)) (q (w 0x4c44d78187013d 0x4ba04fc0af1346 0xed409740af869e 0x61e0e4812e8263) (w 0x4ba0d4c13f08e1 0xef409741af845a 0x7261b7812e837f 0x4ba0e5c373025d))) (q (q (w 0x102409741d586e2 0x416082812e83b3 0x4ba0efc375025d 0xd5c08741e386ee) (w 0x3f607e812e821f 0x4ba0f2c369025d 0xecc097410d821a 0x7b6119812e83d3)) (q (w 0x4ba0f8c34b025d 0xd5c1e341f3869a 0x7f61ab824883f3 0x4ba0ffc417025d) (w 0x313c0974203958a 0x83e5d1812e840b 0x4ba108cb71025d 0x330c097421398c6)))) (q (q (q (w 0x5560aa812e842b 0x4ba10bc37f025d 0x337c097421b955e 0x8b658b812e8457) (w 0x4ba119cd67025d 0xd5c556423592be 0x8fe3d1812e8477 0x4ba120c415025d)) (q (w 0x2ba409742478b2a 0x946486812e8493 0x4ba12bc79f025d 0x366409741398272) (w 0x9b627b812e84d3 0x4ba138caef025d 0xd5c6ac427788ea 0xa066d8812e84fb))) (q (q (w 0x4ba146c2d5025d 0x524097428f8666 0xa46222812e8293 0x16a14cc3a5025d) (w 0xbdc097405b86ae 0x396072812e8553 0x4ba155c681025d 0x2c3409740b7816e)) (q (w 0xaee16c812e855b 0x4ba0b5c16b025d 0x19c097402f805e 0x9e013812e80cf) (w 0x4ba083c107025d 0x48409742a38546 0x4be1ab81a68243 0x2eea0d3c31b1499))))) (q (q (q (q (w 0x1c0c67f42bd8a72 0x134c02782570576 0x1b2027c0b70992 0x6ec1fa803d1846) (w 0xf621a835f02ba 0x9a2036ccdb1ddd 0x3ec2744269840e 0x32bc51142bb99b6)) (q (w 0x3a6c2ae83d7000e 0xe62db80388583 0x1e1454742c18582 0x1802165ca91058b) (w 0xb3e2fe854f0416 0x336c6ce800f0ba6 0x157439b80ef03d6 0x2f9a077c5b70582))) (q (q (w 0x15741eb80ef08f6 0x1e044f440398072 0x367434440ef93ce 0x163401a801483d7) (w 0x32bc02d810f0b26 0xd62db855d0dea 0x74a160cad11155 0x74e05a815100fa)) (q (w 0x12b42c98bf50025 0x2b4406282ce85a7 0x159c23d82d30b12 0xe42ae81d3195e) (w 0xd450742cf8b6e 0x34c2c980150ba6 0x462db801101ca 0x183c2ae8caf0581)))) (q (q (q (w 0x4600882cf0bb2 0x159c23d813f05a5 0x16dc2ae8d9d01ee 0x2a2458581d0802b) (w 0x1cbc2db82d30b12 0x162456880150022 0x21ea01ac5b705a6 0x288c45087c70f12)) (q (w 0x336c39780351156 0xd600a801101f6 0x74c455854d1c61 0x336c07d8035016a) (w 0xe42ae80150022 0x462ae85690b6e 0x2bb200ac4a10dc1 0x2cec5bd4035837e))) (q (q (w 0x94c65b8941147e 0x2bb41e189ef133e 0x15da01cca3b1c2e 0xe451840b584fa) (w 0xd451d8e17016a 0xb3416340359476 0x1c1c05781d28073 0x304452f40f78df6)) (q (w 0x2ccc0af40fb93e6 0x1a64335862882bf 0x1e2c52841d38916 0xb0604789f084fb) (w 0x2932055c0ab1459 0x1e2c4f842c79c3a 0xb3e6598a4c859b 0x360446b802306cd))))))) (q (q (q (q (q (q (w 0x2d452140238682 0x1d5c3f788990046 0x20744108a4b165e 0x27641298a5116f6) (w 0x29346a68a45059e 0x294205ac2c71342 0x2d605a8a4f0f0a 0x293405a82c70155)) (q (w 0x69a055ca4d0582 0x7dc14840b5811e 0x19ac0e88a88834f 0x96c24784d30cde) (w 0x134c33580c51692 0x7462478b4904b6 0xa46097866f1a1d 0x8c42d285090d55))) (q (q (w 0x123c0f38b0f15ba 0x7442af87030df2 0x148400741e78522 0x4bc33582e8801f) (w 0x2d242af81d10266 0x14840a1412f83ce 0x19c456e84cf0a12 0x96c2af8703091e)) (q (w 0x3a099c1d11692 0x1c0c267823b16ee 0x19ac2ae80b8801f 0x96c247812f001e) (w 0x4cc5a4855f03a2 0x2a42007cc2f0456 0x4be54780b98f06 0x298201bcc79006d)))) (q (q (q (w 0x2e452e41338f02 0x1584768810e8173 0x123c2b3856f0e06 0x4a0e8c66b001e) (w 0x11fc0e980771ae2 0x8a4381855f0476 0x19ac247856714b2 0x14ec06741d183a2)) (q (w 0x2dc29b40138026 0x9ea067c48f03a2 0x86a009c0130a8a 0x33a0f3c2810e06) (w 0x7440f3848f0026 0x4cc52f40138cd6 0x27620e8cd19019f 0x4a095c5bf0256))) (q (q (w 0x50a009c48f0ef2 0x7420a1c5610abe 0x44405f41e78222 0x8ae22c8a90817f) (w 0x2a22118c0011499 0x3f4455423b8026 0xa060098ca9047e 0xa4625f851302f9)) (q (w 0x1165bc80451551 0xb1e4328b1915f5 0xb3e30c8011147d 0x3c5af8af90339) (w 0x67626382071706 0x6760ce80011239 0x67400883fd1235 0x112c34e80b2833b))))) (q (q (q (q (w 0x71e27181c685a7 0x3422742d598de 0x2a542218960801b 0xb4e16982d485af) (w 0x28ec0de82d71021 0xd4422f87471b2a 0x2e0c3b98ab707ce 0x340c63781c7029e)) (q (w 0x674167801105a6 0x6760478a3a829f 0x53e0a780010169 0x27520e3c3bf013d) (w 0x106424242cf8ba6 0x4742198a9885a7 0x9ea16ac72503b6 0x33cc419800b0932))) (q (q (w 0x35343b585fd0d3a 0x19cc3a186f50a9a 0x1dba16bc279008e 0x1be416b856903ca) (w 0x3a457687430dea 0x19cc6a68a451486 0x11c39d80ab123a 0x9e40a789f1084a)) (q (w 0x27a023c67306ca 0x1d0a023c047015a 0x19cc02389d90e62 0x11c13e8a40808f) (w 0x11c01989f0808f 0x12b459b40479496 0x86c008847b026a 0x4e4007828d042e)))) (q (q (q (w 0x2d42ae82050262 0x4e6153809e815b 0x9a4102c0ad145d 0x5ac0438a22842f) (w 0xaac10383fd0492 0xd440ea40878262 0x2b40438a2e8437 0x1262043c217016a)) (q (w 0x2b60cb84d10cd6 0x81409882070485 0xad2043c0b5010e 0x21e04380b5046a) (w 0x28ea0cbc4d70dc1 0x8cc04380b5046a 0xc746da4087816a 0x5dc0aa81d4816b))) (q (q (w 0x21c2b881311146 0x28e20aac0cd040e 0x5560aa81ef030e 0x5c3c1878114b9) (w 0x40b541778552 0x554019808702ee 0x11a40f981d482ab 0x4c41548155040e)) (q (w 0x31607880c48263 0xd440b5878d0265 0x28ba099c131018a 0x4cc05c41558026) (w 0x314098835102d6 0xce06280cd0066 0x31601980f1160d 0x15c57e83a1145d)))))) (q (q (q (q (q (w 0x3140198105010e 0x1ce039809e8067 0x2cda062c3d713d1 0x213c0e1813f1626) (w 0xadc0fe80b4819b 0x1e1c4ed40b58066 0x314066873713ca 0x70c09f817b040e)) (q (w 0x1aa062c84f00ae 0x296c054809f016a 0x298452981d10866 0x81c0ab8a551b66) (w 0x1e1c066c033001e 0x5ec4278b1308f2 0x1ac4bc4131827e 0x4ce0078057016a))) (q (q (w 0x27c1ac868d0ed5 0xcc00781310266 0x213c5898479019a 0x81c0e8813f02f6) (w 0x2a22066c13f02f6 0x2a3c00780b500d6 0x5ec1038a5d0f06 0x2d602b813f1522)) (q (w 0x10cc05a82f3013d 0x29cc4b78a691522 0x26ac00780cd129e 0x15c019813f0092) (w 0x5bc024c0c5052a 0x10cc53040b5909e 0x55c1038db3018b 0x1db43ad86de819b)))) (q (q (q (w 0x2b0c52941318daa 0x6f44088b4302aa 0x276c530871901d6 0x5ae0aa8a528267) (w 0x2984699809f0036 0x4cc48f89db0e1e 0x104c4a2835107ce 0x1aec52a83090d5e)) (q (w 0x2b9a099c49b18ea 0x31d435d813302aa 0x33ac5958d248267 0x198438185a704b6) (w 0x182c27d801482ab 0x21c062894a802b 0x247c40e809713e6 0xe02043c001023a))) (q (q (w 0x20741298087018a 0x177c2ee8d24810f 0x16dc1408ce9018b 0x1c3c3868a2f14a6) (w 0x2c40be416f8222 0x2c6256855d0b6e 0x29120bbcee50edd 0xde43948c171a9a)) (q (w 0x1574058858a82f7 0x70e71985e4830f 0x21c20f7cb37145d 0x7f623d847f0ace) (w 0x5ea102c677013d 0x153415e417b8e56 0x90e0008046842f 0x312124c78708b1))))) (q (q (q (q (w 0x1c7c55440c58bb2 0x9f638f8bbc84d3 0x34b2022c71f0089 0x36406b42818022) (w 0x36638f822681af 0xb6a00dc6530035 0x12ec14842278e22 0x28e39080a2851b)) (q (w 0x1d2c148c3c5013d 0xa9e33a809e852b 0x27a154c32b013d 0x6bc04f422f845e) (w 0xad619a809e835f 0x27a15ec679013d 0x199c04f42d78cc6 0xb6e1d7809e85b3))) (q (q (w 0x27a16fc3a7013d 0xc8404f41e983d2 0x20e041809e85c7 0x27a042c085013d) (w 0x1bc04f407980f2 0x1de03b809e80df 0x27a0f6c1ed013d 0x98404f425f84be)) (q (w 0x98e131809e84c3 0x27a133c267013d 0xa4c04f40818102 0x996132809e8527) (w 0x27a0b9c173013d 0xa7404f429f853e 0xa96152809e853b 0x9ca04fc2a1013d)))) (q (q (q (w 0x9e413a427384f2 0x91613c824484eb 0x7e2150c2790799 0xad415241f984f2) (w 0x27d400789ee84f3 0x21410284ce85cf 0xbae219826885d3 0xa44177c2a70e95)) (q (w 0xbce0f480268523 0x153403482bf1209 0x108c7098db6857f 0xc644b88ab91062) (w 0xb4446687d1057e 0x1f1c2a68a6b12a2 0x166c2258a3d0026 0x279c52f801f151e))) (q (q (w 0xbc527802701c6 0x9e00f8a8f05e6 0xac149828b03f9 0x9e616f82788057) (w 0x27e2149c54d09c1 0x27c215fca7d011e 0xbd6059808f0c6e 0x11e4539802d0505)) (q (w 0xb611d8a6908e2 0x34c014804b03f9 0x235c2418bdf0996 0xa61108a8f005a) (w 0x119a016c7591a2d 0x15c4fb40d383d2 0xb0a141cd4d1246 0x1342154c2a905c6)))))))) (q (q (q (q (q (q (w 0xb3a161c085040a 0xf5c03642cf8bae 0xa72036c55d0ad2 0x1cc024422f845e) (w 0x50417589da80e7 0x3c1413142eb8226 0x190c75f806b07ce 0x27cc3578195832a)) (q (w 0x1c643c4877f03a2 0xbde33084ab0e66 0x198425587330329 0x1b1463a8772832b) (w 0x1e244f981950d76 0xbdc3a78a5f032b 0x16ec2198b2f11be 0x294c4ed881d104a))) (q (q (w 0x124c0a082eb0b16 0xbb426784f90ac6 0x6c407a807f0a76 0x296c33084ab0e66) (w 0x2b7c0aa880485f3 0x174452d82f9026a 0x2b20aac7330956 0x13e445d825b0a76)) (q (w 0x4d40b08b370b22 0x27cc0e38048815b 0x2a417484990f12 0x2954529878114be) (w 0x1be409a847902aa 0x2b439b89db0866 0x1d603a81b10512 0x27ca056c00f145d)))) (q (q (q (w 0x96e0e887890006 0xa260708b1b145d 0xba640e8b2f1b02 0x57407582291289) (w 0x54447c8a2f03ae 0x134402e80770106 0x208c3e782e9040a 0x44c48f89650886)) (q (w 0x8120a8c9db0682 0x3d43e08a550142 0x5440a2814b03fa 0x294c089825b13b6) (w 0x1224517414b923e 0x31c21280e882a3 0x13240a887c481d3 0x34220a8c14b166e))) (q (q (w 0x14ec0628d250ac6 0x110c4b281510a8a 0x1984399834105d2 0x1c3448f80e914aa) (w 0x3a452a84ab14a6 0x296c48f8a530e1a 0x195c08d82d281d3 0x75e5f38a4082a3)) (q (w 0x276c4b2811d0141 0x22ea12dc3d7166a 0x5f205bc23f016e 0x2cdc3dd8353047a) (w 0x145412a858f1176 0xf5c39b84910912 0x14ec692423d8aba 0x186030828685a7))))) (q (q (q (q (w 0x294a143c08f13e5 0x12c59b42e9815a 0x1bd4116404b895a 0x13c429d80a685f3) (w 0x2cd40e1820d043e 0x7f417c81870096 0xa8c2db82ad08ce 0x157413b835100ce)) (q (w 0x3a9c10240a7847e 0x7420c3c6d50da2 0x166c5208157014e 0x28bc4f98a5b00b2) (w 0x22ea13bc28714ba 0x516674858d028a 0x46a0ebc48903ad 0x21343fa879b0072))) (q (q (w 0x10c0c18181002a 0x1f7437081bb036e 0x1d5c35987ef1132 0x21c60988211046) (w 0x10cc08e81cf0f32 0x28342dd80c512ca 0x1c343058a4114ae 0xbe42c5401584a6)) (q (w 0x16dc4a280150162 0x9dc0f481d1042a 0x4c4ed8a5315ce 0x27cc5308a5b00b2) (w 0x166c520855d0c62 0x56517828714ba 0x2bc6558d750195 0x22ec05b84a504ae)))) (q (q (q (w 0xe611f8ce9028a 0x23402a82ff04e5 0x70c0f484f11b42 0x12ac0ab8351014e) (w 0x16452d86610a0a 0x166c52089f308e2 0x29546a68a5d145e 0x141406281d1002a)) (q (w 0x2974517859b1482 0x10e00a8a551a9a 0x13ac2448055016d 0x12ac52d86610086) (w 0x29742cd8a4108e2 0x28bc00a8a551a9a 0xb402d8b1a802b 0x237c17b874f14be))) (q (q (w 0x110c40e8825165e 0x55c4ed800d0866 0x23c52e801314a6 0x14142dd847113e6) (w 0xc067400d92ca 0x14ec0628d25001a 0x12ac282814b0a8a 0x4c0ab8a6108e2)) (q (w 0x27cc0478a5d145e 0xc0e8400d802a 0x572016c08f14ba 0x7740898ba5111e) (w 0x25140cf868d01d6 0x23e411486d30daa 0x17403b80831176 0x132426887c10906)))))) (q (q (q (q (w 0x1c54692817d0a76 0x3a415a820514a6 0x276c2db815714c2 0x29540098ae7005a) (w 0x27cc0478a5d001a 0x2e92021ca2f002a 0x1dbc34683e7055e 0x1de43ac84830ed6)) (q (w 0x10c0e880598e2a 0x2954573802d13b6 0x23c5298a5d001a 0x157400a89f30026) (w 0x2972006ca5b145e 0x34520859b011e 0x214564400d93e6 0x7ac2b74015838e))) (q (q (w 0x28bc256800f047a 0x28ba016c00d123e 0xb40f740439df6 0x3448f81410e6e) (w 0x2c4438048805b 0x1ca024c55d0752 0x1ce005855d038e 0x1d44b281d70189)) (q (w 0x296c2b88a61001e 0x27cc02b8a5d0066 0x4fc256858d0016 0x3e517800d123e) (w 0x1f0409d866d05d9 0x1ccc330896503fa 0x29840aa85d10956 0x247c02b8a5d0066)))) (q (q (q (w 0x3c52d89f3001a 0x2594452817480eb 0x133c2488a2e810f 0x1fe006891f00fe) (w 0x71c04280b50f6d 0x294c3c08a5f0152 0x276c5308433015a 0x15c52e8033005a)) (q (w 0x11e403a8a5513e6 0x1fc45d81350aca 0x29e006891f001e 0x17452984830679) (w 0x151459581d30992 0x29c4b28015018a 0x22ec2c681610dee 0x296c387807f026a))) (q (q (w 0x2974019802d13b6 0x27cc006891f00ae 0x1fe03a8a55001e 0x2b5c410802108f9) (w 0x10c04384331296 0x8846d2828500ba 0x814335825314a6 0x276c52d8a610c9e)) (w 0x15c52e8033005a 0x3c4f9800d123e 0x10c07514aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,139101174423673),(2,1491011),(3,123708011634809),(4,8412152194057900466201),(6,1008859099062337561),(7,8265109693165241835584),(8,15101255893),(9,16175112405),(10,58336316175685137761370142),(11,1351806),(12,132499607658585),(13,314471832627739589806016340009),(14,136905372770519),(15,138555176222816),(16,8597191662869125210176),(17,7261984144513478249273217291558953),(19,76171218930241597462020148),(20,17878706158315057114250739619079179246949935655778697582387241),(21,64986515060305552884154408),(22,8265109719553520902208),(23,138546787024920),(24,9335178533707510562868),(25,12953264180),(26,626470505961023880917727109175),(27,16913006713),(28,67708037221178989368574004),(29,26125523844275107789719531484160421034704033202193),(30,8503915432530470034240835445575998605901210401311329686275106099351945234),(32,9335137995816192049345),(33,1008890439170834528),(34,11437526295343385714695),(35,139104932773974),(36,7933059324530891366535),(37,1108003720128438407),(39,72544109497569378330771508),(41,6287839163020111044943508718927876),(42,8560329701575210754183),(43,16711688345),(44,42041277741827094002088004698681827381),(45,5756068781163868618805),(48,89464347790445215167488007),(50,14228070465),(51,9335137974922450829364),(53,139104395731118),(54,9150553451590092824696),(55,79723788034088),(57,7933059324528877953064),(58,8523404686574287003712),(59,9195020328),(60,79723788017704),(62,1108009218089869462),(63,70125962647376291991068736),(64,9195003944),(65,9731907624),(66,10268778536),(67,554662124483786994040810766366),(68,16644571233),(70,132506654990512),(71,2040001),(72,2031856),(75,123153423269953),(76,13208413748962578186278),(77,950363987329343654),(78,14228103233),(79,8560081975006121230376),(80,31133566345106709893292054),(81,8620910540316525224013882622099503),(82,62870636662084321626095751),(85,117658012811350),(88,1139532765945569479),(89,1966144),(90,532378599941109804061609230468),(92,136354475253880),(93,287228385538451353318900047892),(95,1008923972798980192),(96,84931503408416281153953814),(98,1004420928095117408),(99,2576153252886442737705284366835737),(100,139102583791737),(102,7121168376110976065591),(104,108312969494662),(105,7121298999746991915048),(106,117112082473093),(107,9076816018191837995155),(108,36573843362460719882084390),(109,2576153248049226785699225850290196),(110,1085495067438268552),(113,106115288719412),(114,14295392308),(118,138548666638360),(119,138550679904310),(120,132506252222617),(121,1135037413527748797),(122,1085494518219407493),(123,557138004968316745645319979060),(124,125358687879268),(125,72846045619871336033419328),(126,117107988783156),(127,16913170553),(128,1139543210634780829),(129,138555177050236),(130,117108257234996),(131,959370085729984564),(132,11363757335096324431892),(133,117108525670452),(134,117107988668468),(135,5756068780064155664437),(136,139103255052384),(138,125359358943332),(139,136904231551072),(140,84625951183758698876117000),(144,117110337478708),(145,16712122609),(148,136899398729752),(149,963870386418819095),(150,15369724117),(151,138555109081185),(152,76473450484245892672528572),(153,42041724019215490500138700185038430304),(155,2048763556934763688188181169250326),(156,8560118009300698333224),(158,131954281275517),(161,117112150016204),(164,139104395575348),(167,139103321989175),(168,402914429056538945304408870666864053862406),(169,139103321989303),(172,1085473625350602804),(173,123158188253309),(175,2352977409606350870395089460576276),(177,309511608144956658305802092552),(179,8523251547150365376647),(180,8892267488467496304775),(181,132506184351840),(182,1135044010395557953),(183,9335061395032859648096),(184,9187564039926906822809),(185,136901613223976),(187,9335169511116435325048),(188,702640711069343769),(189,14362271799),(190,119861197504711),(191,762647537982216293665072390194),(195,886437914616764106512886702135),(196,846777896961876020),(198,132506252222623),(199,623994626140788643431888617676),(200,2454458795566284514174299197874196),(201,11363757328497979400217),(202,28136727890958083013203434128600138471771566694453),(203,93997819861729392307134505),(205,1139547610292068500),(206,14228660344),(210,1139543212245393596),(211,8892344059559383654452),(212,1040449725718012039),(213,1040453574143393942),(214,132506252460237),(215,95118829191208),(217,1139547610292068540),(218,93091900341310668878880793),(220,86441664302022468498087962),(222,11363739317949035880468),(223,136901614051380),(224,36876517584271886373928979),(225,9335061430222936572062),(226,123158188204128),(227,106115288473640),(228,846777896962129972),(229,828760198978109492),(232,16913268857),(234,846777896961998900),(236,106115557072948),(239,846774597487591476),(241,846777896022474804),(242,103916265185332),(243,123159664599136),(244,106115287646248),(246,90718635196456),(248,12282388532),(249,12550823988),(252,7084382990301290471465),(253,14631420108),(254,9798992004),(255,139100905775156),(257,117112082473012),(258,16175145000),(263,828760199582089268),(264,139100905914420),(265,9076626847213594787892),(266,117112082505780),(267,15101280465),(269,9334921797192131969076),(271,105015575683230),(275,8458074321168365905515481684746257),(276,14295474323),(277,136347495702615),(278,139104999710772),(279,55617081735400891926749224),(280,139104865665144),(281,136903627317300),(282,118211795427380),(283,72240992360238507778736264),(284,1139543212245393585),(285,136354811519096),(288,139104395567156),(289,16980582614),(290,1026915284114505769),(291,9187523500929902125108),(292,136347965464663),(294,1072091741169988442425332670500),(295,17614360255194815450199064448174727207),(296,139102516387892),(298,1040449725718372535),(301,334875071795323466099057817363925722013721),(302,93696436884977388666396697),(303,100617059360808),(304,96218475716648),(305,127005338427432),(306,100616522227752),(307,127005875298344),(308,11437526295343385714710),(310,1112492474402897972),(311,314463369556499307610327195673),(312,1112492474402766900),(314,1035923583015108649),(316,72846340790326953545629736),(317,127557309071495),(318,11437526291494960676886),(320,76473450466227646342152368),(321,136896043286552),(324,123159731503125),(325,968375087236694163),(326,8707912661365283152012),(327,139104395681844),(328,136905372147752),(329,8892375605650248097928),(330,136904768167976),(331,3984960646211910934569),(332,16711606324),(333,299608087904474107049022824473),(334,6789194543930004275240),(335,8560118009300832780328),(336,9150449853405433364521),(338,8560118009300832550952),(339,136905372803112),(340,132503634845736),(341,136903627644980),(342,959370087072161844),(344,2454463747326441646688199405412374),(345,178125984538633),(346,132504104607784),(349,959379431109075078),(350,16712015912),(351,8053940288),(352,136903559659584),(353,1085481872694386728),(354,1135043454063018049),(355,36573843362456871457030164),(356,16107143255),(357,138555109081153),(358,963875881897173078),(359,9150598493086072537208),(360,13872496534515737878569),(361,8892339569705329721440),(362,314466089676486928673389355028),(363,132506789404712),(364,15638257704),(365,136901614297128),(367,106115288719400),(369,132503030849576),(370,130302598029444),(371,105563384741952),(372,123155570786400),(373,51512128628777171925999999482564354079),(375,136905372401704),(376,84628054139608548155506696),(377,76170222711448091618607144),(378,16710811712),(384,1085495067840979080),(397,14362288214),(401,84628054238687739957616648),(406,3456759802610970293228846808983953707041439748),(408,1117009262330716185),(411,6510272577),(424,139101174472756),(429,1387141674136010772),(433,16979435581),(445,106115557081140),(446,959367885968556165),(448,1396149973036613654),(456,9335183037310158078078),(457,855785096552431766),(476,51177732271744540592822693277680771078),(495,2393557084698662332589892580884502),(496,11363757332347545362452),(497,76171219038349435975893189),(515,2150098843603716459575852614696964),(519,74961333834901890245099640),(525,1032478867289171909012273487901),(535,11363757328498918924313),(538,11363649242107862032389),(541,1139543209829195933),(545,11437553313092724842521),(548,16712081591),(553,11400231966485950660616),(568,127008023158934),(582,112713230590085),(587,1139540462526840982),(603,1035945575865442438),(619,2941239),(620,13208364209366676987945),(623,8892199942722308792465),(625,139103322202327),(640,139104395731117),(642,127008492937429),(651,119860593524862),(653,1085494518219407496),(654,10330573015638421454853),(657,136903426236569),(675,139104999022653),(681,132506252222609),(697,8437739917780722073242583626604582),(710,122060220711062),(713,123709488226454),(729,1135043454063018081),(731,14430150861),(739,2576128491667288936085707345477676),(744,127008022667411),(777,2454463750953809558968432324689928),(782,4464598511229095051300),(784,64986884076261718724280470),(793,118211795525765),(795,16712081623),(854,1135037413527748780),(864,131407076245678),(879,132504104681649),(936,126035128804232467466305562),(939,3416421),(943,138555311210682),(972,11437553313091718209561),(974,1787965337157812228),(978,1823994134176776196),(982,3514653),(983,3547445),(985,16107962433),(989,15436906723),(995,132506252222621),(999,3514649),(1000,3547417),(1005,3383583),(1006,3514655),(1007,3547423),(1015,3481897),(1017,3547433),(1020,1783483730447679532),(1022,1819512527466643500),(1023,1842030525603495980),(1033,10367615137968720093204),(1039,3137847),(1042,3547447),(1059,106115691372716),(1063,7933059319581075726472),(1068,76473450290566917829091504),(1069,9335137996365679403184),(1071,139105000104165),(1074,13872496536165005320245),(1076,3514711),(1081,9335137974922451017888),(1099,888879335660382870523494055958),(1100,3481959),(1115,1108003719121903763),(1132,3383679),(1134,8892344059559383851165),(1164,846786653983331404975054176263),(1177,299617156656059775173943246868),(1183,14295400582),(1189,11437445230550093045801),(1214,139104395894989),(1222,16913399929),(1257,15369691349),(1297,1116972980930379896),(1299,1396163716931960851),(1354,3383607),(1362,16846069908),(1370,833231906056503320),(1375,106115691282591),(1377,108203214782563847118823494),(1381,16711614590),(1384,16175079646),(1386,2548021),(1389,1139543212245663940),(1391,127008023134358),(1393,14295908557),(1395,8486529217774857560160),(1398,16712081592),(1403,648587618325569545),(1404,16175079584),(1407,139104396026044),(1408,139104060145843),(1417,118210855846020),(1421,14430150804),(1431,3416373),(1432,139104395829436),(1440,1085495068646211720),(1441,3383655),(1447,131407076188334),(1456,1121512867863363608),(1457,11437553318590417354790),(1460,1044961022799683748),(1465,11363716799950899028004),(1471,89464348029142593159110694),(1473,15101173920),(1476,76171219038349435975893196),(1490,107598678076773038438522948),(1499,16106922049),(1508,9224480046622218576019),(1510,93695551328666361425813529),(1517,139104932765880),(1525,12214804599),(1527,7822122132367738052740),(1536,9150553435095270719608),(1553,389300641935207681905832873525591345864708),(1563,1085497268139466928),(1586,108203214782563847118823462),(1594,139101174472878),(1600,16712007895),(1601,138553766912117),(1622,11437512784544503373843),(1623,14295908485),(1625,16711606425),(1639,9150589481488032718968),(1640,9150553451590092841080),(1641,32038895664264827462058000),(1645,14295474309),(1649,475424894619898524779206213655),(1655,14295908373),(1665,139104060186781),(1668,127008492937426),(1675,139104999710877),(1682,1008926177124515936),(1696,8377402724799867251619418779992086),(1697,1108003719927685270),(1698,2474746160557239841457292339200020),(1700,8818588628804915822788),(1702,2040039),(1707,1035953267077488745),(1719,118211795460249),(1728,11363649242107862130708),(1736,15436030071),(1742,14295441541),(1746,89767428043307229095829545),(1753,869283245211238424),(1761,9150598493085333971064),(1765,107598678076772488547999780),(1767,107598678058758090038738980),(1771,8301899612812734611484),(1788,122609909473438),(1791,1035937327917416615),(1801,132506252320928),(1804,16107151425),(1805,126456051982423),(1824,9335174030108284944436),(1843,1139543212782207150),(1845,1085497268139057319),(1858,84930507212178157044424729),(1859,13872523567109692391477),(1864,139104395575453),(1865,1085495067438088367),(1881,123709756276895),(1907,14905446626656480772125),(1920,8523265057949247438998),(1922,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x262053c1971295 0xa94125838309ae 0x182c05381c7056a 0x5ac01983410ca2) (w 0x276c52d8a610e32 0x247c02b8a5d005a 0x1d452a89f3001a 0x266010807f0936)) (q (w 0x182c0e88adb14a5 0x12f432a80a70c12 0x276c52d8099010a 0x15c52e8033005a) (w 0x29544f9800d123e 0x8403f849b00ea 0x8e409986cc8133 0x296c0e881a50d2e))) (q (q (w 0x2974016802100fe 0x27cc006891f00ae 0xa1402e80868043 0x294c1108da50086) (w 0x5432a82530042 0x26421989650276 0x276c007807514aa 0x29740198a61005a)) (q (w 0x27cc006891f00ae 0x247c02b8a5d03ce 0x372006c9f3001a 0x28ba007cd2502fa) (w 0x90c52f40159ade 0x860068a610f0a 0x8400686370f65 0x843c48a5c8043)))) (q (q (q (w 0x9d2006c00d14c2 0x51c1458397060a 0x452f402186a6 0x10e15e8294805b) (w 0x1fbc44c802305d1 0x20744108b2f0eae 0xd0402b89f316c6 0xec44ed8253037e)) (q (w 0x353452a8043022e 0x15c405f402394c2 0xa9203ac02314ba 0x298203fc26705ae) (w 0x35c0be407580ea 0x16dc58d81fd116e 0x294c52a855d04b6 0x8c48f8d4d0f76))) (q (q (w 0x21e00081d08047 0x70a04cc69703a1 0x31d45178505018a 0x2b9c04686bb03a2) (w 0x27cc043831b0132 0x193c36a850d0da6 0x25c4f982b5012e 0x294c02081d0810f)) (q (w 0x27cc32a865714aa 0x12ac2644041812e 0x744088869715ce 0x10415a86d5010e) (w 0x106327809713e6 0x294c0ca8ad504d1 0x259442f822d0866 0x2b7c6848113018a))))) (q (q (q (q (w 0x4442b1875914c2 0x276c29d85451a4a 0x2b9a043c1d10006 0x7443ac808710be) (w 0x10429d85451a4a 0x10652d809713e6 0x21e3b0870d01f5 0x54204bc3510349)) (q (w 0x9fc30d86170d26 0x77c0f4821900a6 0x184c070803f0436 0x25140e781910a3a) (w 0xd4452b8a0d04a2 0x230c3ab87f30182 0xe14377833f195a 0x3439f88cd104a))) (q (q (w 0x294c517811d0e3e 0x23344128799012e 0x3421980870e7e 0xfe1a8871f0896) (w 0x198436f818714a9 0x3ec3b681310eb6 0x14e1a887610896 0x14c3ac854505a5)) (q (w 0x28ba029c3510eda 0x14c34e80c50072 0x5bc39f88c11686 0x259438f8111001a) (w 0x1640074039807e 0x174102850514aa 0x360426f88f90646 0x1a745298abf018a)))) (q (q (q (w 0xf9c3b986970d3e 0x10ec4a280eb037a 0x110c4b28a2f0aba 0x233441287d10f5e) (w 0x298401c8e870682 0x44452d8041001a 0xe600189da801f 0x54088400f801e)) (q (w 0x334a00ac00f123e 0x101c5bf828500be 0xfd41f583b901ce 0x3c141108d81049a) (w 0xd043d784350fe6 0x15742dd81aa807f 0x28c51781b914aa 0xb1c5b983b90342))) (q (q (w 0xd043878a57141a 0x2d0c3d787df1192 0x233441282eb1182 0x106a029c00d10ca) (w 0x28c77387f90ea6 0x89414f82d714aa 0x1e743d280530432 0x114134824b024e)) (q (w 0x7346d980cd01b2 0xfc15a81c708de 0x294c00a8945086a 0x20943d78b4315fe) (w 0x233446188c11192 0xc4ed834110ca 0x3452b8a0d0e32 0x4442258a5b0082)))))) (q (q (q (q (q (w 0x2984007891f0066 0x1ebc14481bc802b 0x4440068865119a 0x5401c83e70066) (w 0x744020800f123e 0x99413c400d838a 0x2d2007c077040a 0x15740e3808501aa)) (q (w 0xfc4664015947e 0x29b201cc65705a2 0x35bc4a980390026 0x2fac5428a29147e) (w 0x64501803313d2 0x280c0e880c9002a 0xc00687870f26 0x343c387931406))) (q (q (w 0x10ec4b9401583a2 0xfe0f081db12a6 0x88430e839114ed 0x340c3468697022a) (w 0x280c00c8d170202 0x343c381d10f26 0x2fac01c81148083 0x254c001801313d2)) (q (w 0x2a1451480190082 0x1e4c50181d1147e 0x22001c00d0f0e 0x280c001835115fe) (w 0x24bc0e880010f26 0xe0068787002a 0xc4130804b0539 0x43438081f303fa)))) (q (q (q (w 0x41c13681e30392 0xc615a835103d2 0x2fac6c882df1e01 0x1063b781d08073) (w 0x44c4f482df0c41 0x24cc158833f0682 0x44c0af404581d6 0xe638786e50072)) (q (w 0x39ac13186971aad 0x204c0b2404b8c9e 0x27c16f805d13d2 0x114327804b053e) (w 0xf9c63a84110072 0x345c4a980eb0082 0xc415a803f0032 0x32400b8a3f0006))) (q (q (w 0x24bc3c98a0303a2 0x560068787002a 0x14ec7498e670da9 0xc15a85b70a2e) (w 0x28fc00a875b0eb2 0x7443c98a030192 0xc102800d0f0e 0xe00687930166)) (q (w 0x27bc0a7815313ad 0x440018065001b 0x5600180010636 0x5407f4019806e) (w 0xde00a80ec8063 0x7ea01cc01501dd 0x9f201fceb30bb6 0x17454a809f0496))))) (q (q (q (q (w 0xd040da81631022 0x5457c898c8083 0x9bc4a840458006 0x102025ca9312e2) (w 0x4ac4c68205056a 0x12c3c0801712a6 0xe4008831b0b36 0x7dc1038037000e)) (q (w 0x6400180450402 0xa6c1108031002a 0x1e044b9895314da 0x4c18d859b0096) (w 0x1c01c80310022 0x7dc103898d006e 0x5400180450402 0xdec15640418032))) (q (q (w 0x134184808103fa 0x1b4c00b829f0272 0x2cc2a68205056a 0x540f482f30f02) (w 0x4402080190896 0x184a022c0030062 0x181c0e6820915ee 0xe453681250cae)) (q (w 0x1c2cd8c830f02 0xdc2a68013004e 0xc6c38e8045131a 0x10401980310022) (w 0xc2f580150032 0x247c03a8a408007 0x562c3848c800f 0xc0200cc11d05e1)))) (q (q (q (w 0x16a013c205010a 0x15404085690576 0x15742558471099e 0x97c63a40318912) (w 0xe62258088806f 0x10639782a70e85 0x32bc66780b1081d 0x1eec06b40458b6e)) (q (w 0x350c2db89d303f6 0x12e2ae805b021e 0x13601c8637176d 0x8a029c0111461) (w 0x32bc397801113a6 0x1d0a011ca390aba 0x8c02ac72f057a 0x68a011c04d0c6e))) (q (q (w 0x4451c40598316 0x17e3c2801e80b7 0x2974032c0111475 0xbd2011c023009a) (w 0x6a011c0230ae2 0x13638a829706c6 0x159c65782550095 0x12e39b855d1636)) (q (w 0x2792022c55d0089 0x1e0c52e404b8096 0x54c4f24075951e 0x32cc4e84087829e) (w 0x333c2ee8030812f 0x25ba018c50505b2 0x253c07582d5008a 0x2660978a911476))))))) (q (q (q (q (q (q (w 0x1f3c3ee81810079 0x207441183df165e 0x78422185c50866 0x47438a834101d6) (w 0x29f4022896f1522 0xf60098a691442 0x1ca404c8331025e 0xdc2334045929e)) (q (w 0x53421f80378726 0xb7c01b409985be 0xdc2808846806f 0x18cc14e4037856a) (w 0xb7c15a8c7504be 0x28e01b8c0100f2 0x119c423838d045d 0xdc60080790146))) (q (q (w 0x83451d82df056a 0xb7c43982b50132 0x29cc02289e5025e 0xde544892b14ba) (w 0xc601b80311475 0xa7c106806f0055 0xb7c133807f10e6 0xcc2015c2d7056a)) (q (w 0x279439282d5007a 0x2974018896f0056 0x2a44495894f01d6 0x2a442d98a89006e) (w 0x10ec544402b94ba 0xb5454840318056 0x38458d8a3a806f 0x5dc7498e90807b)))) (q (q (q (w 0x25ba022c331040a 0x11401e8031006e 0x2a2415a802b0826 0x2162018c92b14ba) (w 0x104c01889e505be 0xae0158a89056a 0xae01580b9151d 0x2972018c0131475)) (q (w 0x1632015c02b0112 0x25bc0898ccf0162 0x3ac1a082d5026e 0xde2db823b14d2) (w 0x279428280c714e5 0x29a438a8cd1199e 0x12a01ec5b70476 0x12a022c92b023a))) (q (q (w 0x154428d8a730142 0x57402e80691206 0xc940468a7280f3 0x2794748804d02ee) (w 0x29a44ff806d0826 0x12a036ca910476 0x29744958a91006e 0x4bc51d894f0056)) (q (w 0x3d4539403794ba 0x14ec6a180291802 0x27940bb8737094a 0x2a541ad844307ce) (w 0x1f2c3e48b2f0eae 0x29a411087150aba 0x1e454887610476 0x2a4401e896f008a))))) (q (q (q (q (w 0x3ac0f08a890056 0xcc411d8a69129e 0x27fc4958a5d006e 0x297401c8a5d025e) (w 0x28ec036812e8053 0xa4544802b14ba 0xf82014ca5d0072 0xae1fc80eb08a6)) (q (w 0xde2c9807d03f5 0xaa01ec0690231 0x1940144045823a 0x4e40688b408053) (w 0x12e10281fd0102 0x138c42d817d0501 0x213c06a81fc80db 0x21451d855d00e6))) (q (q (w 0xa40ab8ab50052 0x134534407393fe 0x28ec4f28a890026 0x1360398a731522) (w 0x1c4c00d803114d1 0x27940268a8f07f2 0x1cc5398a89129e 0x8451140319522)) (q (w 0x1cdc0a0804906fa 0xa40188a3b0752 0x297401c807313fe 0x157406a8a228043) (w 0x8451d85d10352 0x28ea010c0650052 0x8601480211ade 0x82014c52313ad)))) (q (q (q (w 0x15c4f740218046 0x841158a4c8047 0xc40c68a5c8063 0x134201cc9ff1512) (w 0x11402e809f1bfe 0x2f22022c1cf13ca 0xe3c36084f10ebe 0x3c233829f0096)) (q (w 0xae4170804505be 0x122435680f3056e 0xe44b78d490f76 0x253c0098087151e) (w 0x1b4c61b8a3b0f8e 0xc452e854d056a 0x84544820513fe 0x99c14f40459256))) (q (q (w 0xb8406d89e505be 0x2b442f484eb0d5a 0x30dc022808d1522 0xe44b78205056a) (w 0xfe407580130e26 0x2a2451d87c7129e 0x2a3c4958021149a 0x27fc0188a5d010e)) (q (w 0xf42a98902808b 0x8840c988170f9e 0x29a44a780eb008a 0x2a3c51d80130f8e) (w 0x47c0188a5d010e 0x29344ff803912de 0xe6544892b0042 0xb2c022c0210461)))))) (q (q (q (q (q (w 0x6143a840398072 0x1e144ff40498b92 0x1e1407889fe8097 0x297401c8045151e) (w 0xc65448a910062 0x24ba01cc0211495 0x2802022ca0300ae 0xe2026c92d00ae)) (q (w 0x8c48d40398592 0x15e055891c8047 0x7f2039c047149d 0x2ca03cc08100ee) (w 0x246a01cc0391c32 0x8416040298052 0x1e14039407d8062 0x2944010807d0062))) (q (q (w 0x384c01f40738042 0x23c1218a0080fb 0x56a03fc0310042 0x20603f8031011e) (w 0xc4040808f1405 0x21604780308103 0x25746eb807d0c01 0x1f4c045805880fb)) (q (w 0xac031879d065a 0x2a541fc80eb03ba 0x10bc40b87ad1022 0x7d457c402b8682) (w 0xe1c12c802b11de 0x10c42ab8559152a 0x3514408895d0856 0xfe421780db0176)))) (q (q (q (w 0x27e44f5871301d6 0xae1a0874f0e4e 0x10cc221881f0efd 0x1abc015807d0b9e) (w 0x2b8c4fa8b890c16 0x27443a7854d0026 0x1be43988a0319c6 0x27dc3a187270e96)) (q (w 0x1d84040808513de 0xa9c0398d4d00fe 0x17a015c0310072 0x1bd437c871502fe) (w 0x28bc009812314a6 0x97440e8b2f0f16 0xd0401580390062 0xcdc530405980e6))) (q (q (w 0x16602c80730056 0x18e01880210485 0xaa03ec05913ce 0x1644ed807d0f22) (w 0x1f6121810280b3 0x1fe02c80310042 0x134404f82e3169d 0x57411481788103)) (q (w 0x20402e808300f2 0x2a543e783870496 0x33bc0848811102e 0x2da42a68ae31712) (w 0x1bdc37c8785002e 0xac01c82a70e86 0x1640188d4d1c36 0x1d8403981250682))))) (q (q (q (q (w 0x27403f401780fe 0x17a00bc0170056 0xac2f5805d80c6 0x16400b803113d2) (w 0x1cc416d8744802f 0xc401c82a7002e 0x27bc00989f4802f 0x27dc4e881250142)) (q (w 0xe40188d4d011e 0x2bb2015c01700e6 0x5c015844b03f2 0x5e018803902ae) (w 0x5a015c54b03f5 0x5e01880390892 0x2452006c00d145d 0xc404780170086))) (q (q (w 0x8400b8057066e 0x1d2c39881f88087 0xe404786730246 0x151c00d40598062) (w 0x1d0c38a82970dea 0x11402682e70ce6 0xc401c808f0506 0x8402b8337002e)) (q (w 0x6e00b804300b2 0x10c02c8337012d 0x15c018801b011e 0x11200dc021002e) (w 0xcdc01880170f06 0x6c00b802100ae 0x245402e892e8037 0xe404780170522)))) (q (q (q (w 0x5c402c40438062 0x5c003803915da 0x6c02180310042 0xd404e801e8087) (w 0x28cc011891b0052 0x353400d80070086 0x8400b80390062 0x132413d84b6800f)) (q (w 0x1e0018006802f 0x6e3008b83007d 0x860a68737006d 0x8ca014c3030d81) (w 0x7fc3b84031800e 0x4c5454035800e 0x85438381de8073 0xfe003810b03fe))) (q (q (w 0x8ea01acaa50069 0x42c01a40438006 0x7940d94035800e 0x10c003819b17b6) (w 0x16d402440398072 0x16c52540458aae 0x173c74280188093 0x4b410b40198866)) (q (w 0x10c247866f009e 0xe2021ca5b000e 0x2a546a040398f22 0x4c01c8042809b) (w 0x28ea009c0130166 0x10e00980398006 0x7f2027c01313dd 0x72202cc07100f6)))))))) (q (q (q (q (q (q (q (w 0x1c0e5405b800e 0x17e00381d480bb 0x762031c00701c5 0x1c0f14071800e) (w 0x1ee00380fc80e7 0x43203fc00703c9 0x1c0f84081800e 0x21600381f28107)) (q (w 0x7fa045c00706a1 0x1c101408d800e 0x2660038b60812f 0x56204ec00706f5) (w 0x1c107409f800e 0x28e00382108143 0x22053c0070425 0x1c0c44009800e))) (q (q (w 0x2b6003822c8153 0x91a057c0070481 0x1c12840b1800e 0x2de0038e40816b) (w 0xa3a05cc00704e1 0x1c0a440bb800e 0x3060038298817f 0xaaa062c00701c9)) (q (w 0x1c15640c7800e 0xbe003802e8193 0x8d2033c00700cd 0x1c0df40cb800e) (w 0x33e0038104819b 0x69a068c0070241 0x1c07b40d5800e 0x366003817281af)))) (q (q (q (w 0x7a2019c0070065 0x1c0f640db800e 0x38e00381ae81bb 0x10a003c00701a5) (w 0x90c51d401d803a 0xc3c28013147a 0x4c51f401d803a 0x36c06a401d803a)) (q (w 0x4c001819c8087 0x4c51c801d009e 0x7600f8a8e8027 0xaa00fc00314b9) (w 0x7a015c0c30a82 0x2040fe404f8112 0xad4003407b80f6 0x37403940898116))) (q (q (w 0x1ce06481fd0102 0x38c34f8b0100b5 0x22c06d8089157e 0x1d600180748103) (w 0x1d400180b51475 0x1d64172802a8187 0x1ac05687730616 0x22c039800b00de)) (q (w 0x28ec04482b501b6 0xcc0408067041a 0x13c03a8a8901b6 0x24ac00480030186) (w 0x13c019800314ba 0xb34020802b8026 0x13c02a8a4a809f 0x104520404f8056))))) (q (q (q (q (w 0x23c0278a5b0056 0x2449440418056 0x1cbc02080310246 0x296a027c0130056) (w 0x13e027802b0c6e 0x1cec05580091239 0x13c0208a410056 0x12a40fe402b8026)) (q (w 0xb0c04b80c50286 0xaa013c0271b3a 0x31403c40418492 0x81405f82e3054a) (w 0x15606c82ee809f 0xd401f869f0489 0x91201ac01319b6 0x1fc3b7403f8142))) (q (q (w 0x48c57686f500cf 0x2802035c0cf1252 0x1043c589fd016e 0x33405c874880df) (w 0xb74657824480eb 0x1d2405880750df2 0x1d600980cf019a 0x1d2037c78300dd)) (q (w 0x23c02040758ce6 0x4c07c404180de 0x1e62b8824280df 0x56c020802d0055) (w 0x23c020801e8057 0x4c029401f8056 0xae0098a43003e 0xb603680bb0551)))) (q (q (q (w 0xae015857100dd 0x1e0401540418f0a 0x10404789f48057 0xae009802b14d2) (w 0xc606580311475 0xc449486371255 0x1a018c00300ae 0x82003c071043e)) (q (w 0x1ec49f4021835a 0x126024801e8083 0x74016c2050059 0xb3c56840538bd6) (w 0x163202bc08d1662 0x5f402f80a917de 0x4459882cf01ae 0x7431b805709c6))) (q (q (w 0x225c632405f8bd6 0x29cc36882530d5e 0x16ec16786610d3a 0x28c1938ad100da) (w 0x181c02b820b00be 0xde431b854d0542 0x17ac00e814f0e4a 0x91402d405f803e)) (q (w 0x6c408e805e80b7 0x7c0ab842500a6 0x25bc2ec8ad080a7 0xac029805f8c6e) (w 0x14e00f80030062 0x14c037c0b713fd 0x17ac001801d029e 0x24c5894053803e)))))) (q (q (q (q (q (w 0x1fc03680df051a 0x29c19381990b0a 0x1a7405f80bb092e 0x138c01b8b31035a) (w 0xb3a01bc7370106 0xdc6008ad1002a 0x153430380570416 0x562f5801d0c6e)) (q (w 0x279400a85d90041 0x7c0ab844b0c6e 0x1bc0638086802b 0x740188053002a) (w 0x5600f85eb0006 0xa4a010c0471499 0x6c41058a73017a 0x1b402b86070ca6))) (q (q (w 0x21c2a6802d00be 0x17ac00e864f1902 0x8400a801f02ae 0xac00f85eb003a) (w 0x7a00ac0030062 0x8631b800300ca 0xb02016c06311b9 0xc52680150f0a)) (q (w 0x9a00ac0490042 0x28ec495801f0a9a 0xb9411b40218006 0x2c03b8dc30416) (w 0x2b4457c8c370da6 0x1534102897d0082 0x28ec05f80b505c6 0x7c0ab82c501b6)))) (q (q (q (w 0x8400180db13fe 0x104130804e8043 0x17ac00e8a3b017e 0x843c2801d803e) (w 0x37e456840278006 0x153410286d50d5a 0x1c018c013003e 0x743b0857106f2)) (q (w 0x1e00f8043056a 0x3c018807100e5 0x279415a801f0086 0x9c4ff8a3b000e) (w 0xc010801d0ec2 0x373a003c0150ae2 0x1e9411182850566 0x3e3ff87fd1096))) (q (q (w 0x12a00ec06301a9 0x54000802f0066 0x5a2000c0031256 0x3446e1820b012a) (w 0x25f40208ad115f2 0x2fc05780b50a9a 0x112c15082c51476 0xc0ab8007003e)) (q (w 0x2be400f40218002 0x372c0128c22804f 0x1d5c11387dd174a 0x94c5e685731046) (w 0x19843468a730c16 0x29f436986d10c9e 0x9638881251442 0x118c04280d100b5))))) (q (q (q (q (w 0x4c36f832f08c2 0x15a4070803c805f 0x17a446f855f0fa2 0x94357852d0efe) (w 0x15c40158ad1005e 0x1d3c00081250e46 0x542e78087151e 0x1f1c4a789e50866)) (q (w 0x824481854d000e 0x27fc00f896f004e 0x1a400c80030042 0x5401382091206) (w 0x253c4b789e50002 0x1c01089ff0f8e 0xc51d8003003e 0x640fb801a8033))) (q (q (w 0x7c001802113fe 0x6e01a82c48033 0xc9c04a80590149 0x2bc062800b0416) (w 0x25f40208607017e 0x7c00d82c50a9a 0x2e51d89ff02ae 0x6e009803f00b9)) (q (w 0x29cc6e5821d0075 0x1b4c36886610d1a 0x1f6c46c877f0d5e 0xf43e587c90eae) (w 0x344017801b01c2 0x173c5108a7d0e46 0x1c443a78063023e 0x240c0158087151e)))) (q (q (q (w 0x253c51d809f0412 0x1c041800b005a 0x1534001896f0032 0x8600f80150002) (w 0x1a3c31c824f1585 0x120c1888ba50d5e 0x1145a1856700a2 0x26c1c982270eae)) (q (w 0x182c32987cb0f92 0x274539803d04d6 0x6c233816701c2 0x314068802f03fa) (w 0x18c08f808314fa 0x107c2168711013e 0x2a3c391802b0042 0x27c1048903010e))) (q (q (w 0x2c016894f1476 0x400f8019000e 0x6001801512de 0xb144be8dc315a1) (w 0x7c000801d13fe 0xc51d80190006 0x15a2003c0550003 0x48c37c816d00d6)) (q (w 0x2bb2005c01f0002 0x2c00080198132 0x403a81288017 0x40058023000e) (w 0x6e03385688017 0x48c37a86f902da 0x7600f800115da 0x7c00a857100f9))))))) (q (q (q (q (w 0xa461b40218002 0x139c00b850d07c6 0x843b08017831e 0x542b8854d0ce6) (w 0x7400f80011a9a 0x2464007401d8026 0x10c421586f10b8e 0xe041c3821d0d1e)) (q (w 0x20944348dcf174a 0x227444d87eb1112 0x352426c804d0906 0x1d3c38881c10d5e) (w 0x194c12981251712 0x274457181030c16 0xafc37c806f13ee 0x15343398123011e))) (q (q (w 0x5439185710056 0x14003873b1a9a 0x7c000801d0016 0x19cc00b40058026) (w 0x4c00f8d4d0a9a 0x17ac00e8005001a 0x400a8571003e 0x244000c0010182)) (q (w 0x1403c8014800b 0x1c09e8102800f 0x42258005003e 0x2a42000c0010166) (w 0x15400080058006 0x2b2a003c001151a 0x6451c400b8002 0x1d4002400d8072)))) (q (q (q (w 0x1c000892f151a 0xcdc5014005801a 0x240018a91011e 0x4c0008007000a) (w 0xc4c030800e8013 0xe0436a83470842 0x1a343478a27070e 0x373c30a8825043a)) (q (w 0x120c44e87eb1112 0x1abc6a484d9009a 0x2b8c0818b890e22 0x194c30582530036) (w 0x29dc50186f50df2 0x23c00581230ce6 0x4940018a911a9a 0x2a1400289e902f6))) (q (w 0x2a342a68a6d1452 0x24530801114a2 0x160008013000e 0x1400180c11521) (w 0x8a3f0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h36 h42 h56 h64 h81 h100 h108 h110 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,Z4077,Z819,Z819⟩,Z1529,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨(R u100 Z183 100),Z3760,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1001,Z4158,Z1001,Z1001⟩,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z499,(R Z3914 u56 56),Z499,Z499⟩,(R u85 Z1157 85),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨Z619,(R Z3995 u42 42),Z619,Z619⟩,(R Z1362 u28 28),Z2195,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z898,Z4097,Z898,Z898⟩,Z1558,Z2579⟩,⟨⟨(R Z326 u5 5),Z3811,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1038,(R Z1787 u36 36),Z2795⟩,⟨⟨Z520,Z3932,Z520,Z520⟩,Z1215,(R u101 Z1985 101),(R u57 Z3010 57)⟩,⟨⟨Z677,Z4024,Z677,Z677⟩,Z1422,(R u37 Z2284 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u81 81),Z4124,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1587,Z2639⟩,⟨⟨Z400,Z3858,Z400,Z400⟩,(R u85 Z1073 85),(R u100 Z1851 100),(R Z2858 u127 127)⟩,⟨⟨Z548,(R Z3950 u42 42),Z548,Z548⟩,(R u57 Z1239 57),Z2047,Z3087⟩,⟨⟨Z761,Z4041,Z761,Z761⟩,Z1438,Z2388,Z3390⟩⟩,⟨⟨⟨Z149,Z3691,Z149,Z149⟩,⟨Z968,(R Z4140 u127 127),Z968,Z968⟩,Z1646,(R u100 Z2679 100)⟩,⟨⟨Z459,Z3887,Z459,Z459⟩,(R u85 Z1109 85),(R u37 Z1882 37),(R u57 Z2920 57)⟩,⟨⟨(R Z589 u28 28),(R Z3970 u42 42),(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1312 u28 28),(R u121 Z2100 121),Z3158⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,(R u85 Z1490 85),(R Z2429 u127 127),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z823,Z4083,Z823,Z823⟩,Z1537,Z2488⟩,⟨⟨Z258,Z3775,Z258,Z258⟩,⟨(R Z1015 u28 28),(R Z4162 u56 56),(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u100 Z1749 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,(R u85 Z1168 85),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4003,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1366 u28 28),Z2215,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,(R Z4101 u127 127),Z904,Z904⟩,Z1565,(R Z2588 u122 122)⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,(R u21 Z1044 21),(R u100 Z1798 100),Z2802⟩,⟨⟨Z528,(R Z3936 u56 56),Z528,Z528⟩,Z1219,(R u101 Z1996 101),(R u57 Z3014 57)⟩,⟨⟨Z709,Z4028,Z709,Z709⟩,Z1426,(R u101 Z2316 101),Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z934 u81 81),Z4128,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1605 u127 127),Z2644⟩,⟨⟨Z405,Z3862,Z405,Z405⟩,(R u21 Z1078 21),(R (R u100 Z1865 100) u108 108),Z2898⟩,⟨⟨Z555,Z3954,Z555,Z555⟩,(R u57 Z1251 57),Z2051,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z775,(R Z4046 u56 56),Z775,Z775⟩,Z1442,Z2395,Z3432⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,⟨Z972,Z4145,Z972,Z972⟩,(R Z1655 u128 128),Z2684⟩,⟨⟨Z470,Z3898,Z470,Z470⟩,(R u21 Z1130 21),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z596,Z3974,Z596,Z596⟩,Z1326,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3193⟩,⟨⟨Z805,(R Z4064 u127 127),Z805,Z805⟩,Z1501,(R Z2434 u127 127),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4087,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1541,Z2541⟩,⟨⟨Z284,Z3783,Z284,Z284⟩,⟨Z1028,(R Z4166 u127 127),Z1028,Z1028⟩,(R u100 Z1753 100),Z2771⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,Z1180,(R u101 Z1941 101),(R u57 Z2951 57)⟩,⟨⟨Z648,Z4013,Z648,Z648⟩,Z1387,(R Z2220 u108 108),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R Z4116 u42 42),Z922,Z922⟩,Z1571,Z2594⟩,⟨⟨Z346,Z3823,Z346,Z346⟩,(R u21 Z1050 21),Z1808,Z2823⟩,⟨⟨Z539,Z3940,Z539,Z539⟩,Z1224,Z2009,(R u121 Z3029 121)⟩,⟨⟨Z724,Z4032,Z724,Z724⟩,Z1430,(R Z2325 u110 110),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z944,(R Z4132 u127 127),Z944,Z944⟩,(R Z1627 u28 28),Z2649⟩,⟨⟨(R u1 Z415 1),Z3867,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1083 21),(R (R u100 Z1869 100) u108 108),(R Z2909 u128 128)⟩,⟨⟨Z559,Z3959,Z559,Z559⟩,(R u121 Z1274 121),(R u100 Z2056 100),(R u57 Z3111 57)⟩,⟨⟨Z779,Z4050,Z779,Z779⟩,Z1447,Z2408,Z3439⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3741,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z982,(R Z4150 u56 56),Z982,Z982⟩,Z1659,(R u100 Z2689 100)⟩,⟨⟨(R Z481 u42 42),Z3904,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z603,Z3979,Z603,Z603⟩,(R Z1337 u122 122),Z2170,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z810,Z4069,Z810,Z810⟩,Z1512,(R u64 Z2443 64),Z3514⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z883,Z4092,Z883,Z883⟩,Z1546,Z2564⟩,⟨⟨Z305,Z3789,Z305,Z305⟩,Z1032,Z1763,Z2791⟩,⟨⟨Z516,Z3927,Z516,Z516⟩,Z1199,(R u37 Z1969 37),(R u57 Z3000 57)⟩,⟨⟨(R Z668 u69 69),Z4019,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1391,Z2230,Z3318⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨Z926,(R (R Z4120 u42 42) u56 56),Z926,Z926⟩,Z1580,Z2616⟩,⟨⟨Z363,Z3835,Z363,Z363⟩,(R u85 Z1062 85),(R u100 Z1845 100),Z2838⟩,⟨⟨Z544,Z3945,Z544,Z544⟩,Z1228,(R u100 Z2042 100),(R Z3050 u127 127)⟩,⟨⟨Z748,Z4036,Z748,Z748⟩,Z1434,(R Z2354 u42 42),Z3384⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z956,Z4136,Z956,Z956⟩,Z1638,Z2674⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u57 Z2916 57)⟩,⟨⟨Z567,Z3964,Z567,Z567⟩,Z1305,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨Z783,Z4055,Z783,Z783⟩,Z1470,Z2415,Z3458⟩⟩,⟨⟨⟨Z179,Z3754,Z179,Z179⟩,⟨Z989,(R Z4154 u56 56),Z989,Z989⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2693 100)⟩,⟨⟨Z491,Z3909,Z491,Z491⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨(R Z615 u108 108),Z3985,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1341,Z2191,(R u64 Z3220 64)⟩,⟨⟨Z815,Z4073,Z815,Z815⟩,Z1519,Z2457,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z820,(R Z4078 u127 127),Z820,Z820⟩,Z1530,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u100 Z186 100),Z3762,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1011 u28 28),Z4159,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1712,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z500,Z3915,Z500,Z500⟩,(R u85 Z1159 85),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨Z621,Z3997,Z621,Z621⟩,(R Z1363 u28 28),Z2196,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,Z4098,Z899,Z899⟩,Z1559,Z2580⟩,⟨⟨Z331,Z3813,Z331,Z331⟩,Z1039,(R Z1788 u36 36),Z2796⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,Z1216,(R u101 Z1986 101),(R u57 Z3011 57)⟩,⟨⟨Z692,Z4025,Z692,Z692⟩,Z1423,(R u37 Z2285 37),Z3324⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z931 u81 81),Z4125,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1591,Z2641⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z1854 100),Z2886⟩,⟨⟨Z550,Z3951,Z550,Z550⟩,(R u57 Z1242 57),(R u100 Z2048 100),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1439,Z2389,Z3395⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨Z969,Z4141,Z969,Z969⟩,Z1649,Z2680⟩,⟨⟨Z460,Z3895,Z460,Z460⟩,(R u85 Z1111 85),(R u37 Z1885 37),(R u57 Z2921 57)⟩,⟨⟨(R Z590 u28 28),Z3971,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1313,(R u121 Z2102 121),(R u64 Z3162 64)⟩,⟨⟨Z794,(R Z4061 u56 56),Z794,Z794⟩,(R u85 Z1493 85),(R Z2431 u127 127),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z824,Z4084,Z824,Z824⟩,Z1538,(R u57 Z2490 57)⟩,⟨⟨Z261,Z3776,Z261,Z261⟩,⟨Z1016,(R Z4163 u56 56),Z1016,Z1016⟩,(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,(R u85 Z1169 85),(R u101 Z1935 101),(R u57 Z2947 57)⟩,⟨⟨(R Z644 u5 5),Z4006,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1367,(R Z2217 u108 108),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z4102 u127 127),Z906,Z906⟩,Z1566,(R Z2589 u122 122)⟩,⟨⟨Z335,Z3818,Z335,Z335⟩,(R u21 Z1046 21),(R u100 Z1799 100),Z2803⟩,⟨⟨Z530,Z3937,Z530,Z530⟩,Z1221,(R u101 Z1997 101),(R u57 Z3015 57)⟩,⟨⟨Z718,Z4029,Z718,Z718⟩,Z1427,(R u101 Z2317 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z4129 u56 56),Z936,Z936⟩,Z1606,Z2645⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,(R u21 Z1079 21),(R (R u100 Z1866 100) u108 108),(R Z2906 u128 128)⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,(R u121 Z1265 121),Z2053,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z776,Z4047,Z776,Z776⟩,Z1444,Z2399,Z3433⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3724,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z979,Z4146,Z979,Z979⟩,(R Z1656 u128 128),(R u100 Z2685 100)⟩,⟨⟨Z471,Z3901,Z471,Z471⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z597,Z3976,Z597,Z597⟩,Z1328,(R (R Z2167 u108 108) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z806,Z4065,Z806,Z806⟩,Z1506,Z2435,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4088,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1542,Z2560⟩,⟨⟨Z286,Z3784,Z286,Z286⟩,⟨Z1029,(R Z4167 u127 127),Z1029,Z1029⟩,(R u100 Z1754 100),Z2772⟩,⟨⟨Z512,Z3924,Z512,Z512⟩,Z1182,(R Z1957 u110 110),(R u57 Z2953 57)⟩,⟨⟨Z660,(R Z4015 u127 127),Z660,Z660⟩,Z1388,(R Z2221 u108 108),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R Z4117 u42 42),Z923,Z923⟩,Z1572,Z2604⟩,⟨⟨(R Z348 u69 69),Z3824,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1052 21),Z1809,Z2824⟩,⟨⟨Z541,Z3941,Z541,Z541⟩,Z1225,Z2020,(R u121 Z3039 121)⟩,⟨⟨Z736,(R Z4033 u127 127),Z736,Z736⟩,Z1431,Z2333,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z945,Z4133,Z945,Z945⟩,Z1634,Z2651⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),(R (R u100 Z1870 100) u108 108),(R Z2910 u128 128)⟩,⟨⟨Z560,(R Z3960 u127 127),Z560,Z560⟩,(R u121 Z1277 121),Z2057,(R u57 Z3118 57)⟩,⟨⟨Z780,Z4051,Z780,Z780⟩,(R u21 Z1449 21),Z2409,Z3445⟩⟩,⟨⟨⟨Z175,Z3746,Z175,Z175⟩,⟨(R Z983 u81 81),Z4151,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u37 (R u1 Z1666 1) 37),(R u100 Z2690 100)⟩,⟨⟨(R Z484 u42 42),Z3905,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1141 21),(R u101 Z1896 101),(R u57 Z2929 57)⟩,⟨⟨Z605,(R Z3980 u127 127),Z605,Z605⟩,(R Z1338 u122 122),Z2179,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z811,Z4070,Z811,Z811⟩,Z1513,(R u64 Z2445 64),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4094,Z894,Z894⟩,Z1547,Z2565⟩,⟨⟨Z308,Z3791,Z308,Z308⟩,Z1034,Z1765,Z2792⟩,⟨⟨Z517,(R Z3929 u42 42),Z517,Z517⟩,(R Z1206 u56 56),(R u37 Z1970 37),(R u57 Z3001 57)⟩,⟨⟨(R Z669 u69 69),Z4020,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1392,Z2233,Z3319⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z927,(R Z4121 u42 42),Z927,Z927⟩,Z1582,Z2618⟩,⟨⟨Z375,Z3840,Z375,Z375⟩,(R u85 Z1064 85),(R u100 Z1847 100),Z2839⟩,⟨⟨Z545,Z3946,Z545,Z545⟩,Z1229,(R u100 Z2043 100),Z3052⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,Z1435,Z2382,Z3385⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨Z959,(R Z4137 u56 56),Z959,Z959⟩,Z1640,(R u100 Z2676 100)⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1106 85),(R u37 Z1878 37),(R u57 Z2917 57)⟩,⟨⟨Z574,Z3965,Z574,Z574⟩,(R Z1309 u28 28),(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨Z784,Z4056,Z784,Z784⟩,(R u85 Z1475 85),Z2417,Z3460⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3756,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z990,(R Z4155 u56 56),Z990,Z990⟩,(R u101 (R u65 Z1692 65) 101),Z2700⟩,⟨⟨Z492,Z3910,Z492,Z492⟩,(R u21 Z1145 21),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R Z616 u108 108),Z3987,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1352,Z2192,(R u64 Z3221 64)⟩,⟨⟨Z816,Z4074,Z816,Z816⟩,Z1522,Z2470,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z821,(R Z4081 u42 42),Z821,Z821⟩,Z1533,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u100 Z187 100),Z3763,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1013 u28 28),(R Z4160 u127 127),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1731,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,(R u85 Z1166 85),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,(R Z1364 u28 28),Z2207,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z4099,Z901,Z901⟩,Z1560,Z2583⟩,⟨⟨Z332,Z3814,Z332,Z332⟩,Z1040,(R u100 Z1796 100),Z2797⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1217,(R u101 Z1987 101),(R u57 Z3012 57)⟩,⟨⟨Z694,Z4026,Z694,Z694⟩,Z1424,Z2299,Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z932 u81 81),Z4126,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1596,Z2642⟩,⟨⟨Z403,Z3860,Z403,Z403⟩,Z1076,(R u100 Z1856 100),Z2888⟩,⟨⟨Z551,Z3952,Z551,Z551⟩,(R u57 Z1245 57),(R u100 Z2049 100),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z773,Z4043,Z773,Z773⟩,Z1440,Z2392,Z3399⟩⟩,⟨⟨⟨Z153,Z3718,Z153,Z153⟩,⟨Z970,Z4143,Z970,Z970⟩,Z1653,(R u100 Z2681 100)⟩,⟨⟨Z462,Z3896,Z462,Z462⟩,(R u85 Z1112 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨(R Z591 u28 28),Z3972,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1314 u28 28),(R u121 Z2106 121),(R u64 Z3173 64)⟩,⟨⟨Z795,Z4062,Z795,Z795⟩,Z1496,(R Z2432 u127 127),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z825,Z4085,Z825,Z825⟩,Z1539,(R u121 Z2516 121)⟩,⟨⟨Z262,Z3780,Z262,Z262⟩,⟨Z1018,(R (R Z4164 u56 56) u127 127),Z1018,Z1018⟩,(R u100 Z1751 100),Z2753⟩,⟨⟨Z505,Z3920,Z505,Z505⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u57 Z2948 57)⟩,⟨⟨Z645,(R Z4009 u56 56),Z645,Z645⟩,Z1384,(R Z2218 u108 108),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3604,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,(R Z4114 u42 42),Z920,Z920⟩,Z1569,(R Z2591 u122 122)⟩,⟨⟨Z343,Z3820,Z343,Z343⟩,(R u21 Z1048 21),(R u100 Z1800 100),Z2804⟩,⟨⟨Z531,Z3938,Z531,Z531⟩,Z1222,(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨⟨(R Z720 u110 110),(R Z4030 u56 56),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1428,(R u101 Z2320 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z4130,Z941,Z941⟩,(R u64 Z1610 64),Z2646⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1080 21),(R u100 Z1867 100),(R Z2907 u128 128)⟩,⟨⟨Z557,(R Z3957 u56 56),Z557,Z557⟩,(R u121 Z1268 121),(R u100 Z2054 100),Z3105⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1445,Z2400,Z3436⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,(R Z4147 u127 127),Z980,Z980⟩,(R Z1657 u128 128),Z2686⟩,⟨⟨Z473,Z3902,Z473,Z473⟩,(R u21 Z1132 21),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z599,(R Z3977 u56 56),Z599,Z599⟩,Z1331,(R (R Z2168 u110 110) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z807,Z4066,Z807,Z807⟩,Z1507,(R u64 Z2438 64),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4089,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1544,Z2562⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1030,Z1755,(R Z2777 u56 56)⟩,⟨⟨Z513,Z3925,Z513,Z513⟩,Z1188,Z1958,(R u57 Z2955 57)⟩,⟨⟨(R Z665 u69 69),Z4017,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1389,Z2222,(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R Z4118 u42 42),Z924,Z924⟩,Z1575,Z2610⟩,⟨⟨(R Z349 u69 69),Z3830,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1811,(R Z2829 u56 56)⟩,⟨⟨Z542,Z3943,Z542,Z542⟩,Z1226,Z2026,(R u121 Z3040 121)⟩,⟨⟨Z746,Z4034,Z746,Z746⟩,Z1432,Z2339,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z946,Z4134,Z946,Z946⟩,Z1635,Z2656⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1102,(R u37 Z1873 37),(R Z2911 u128 128)⟩,⟨⟨Z564,Z3961,Z564,Z564⟩,(R Z1282 u81 81),Z2064,(R u57 Z3124 57)⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,(R u21 Z1452 21),Z2412,Z3452⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3752,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z985 u81 81),Z4152,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u37 (R u1 Z1672 1) 37),Z2691⟩,⟨⟨Z488,(R Z3907 u42 42),Z488,Z488⟩,(R u21 Z1142 21),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R Z613 u108 108),Z3981,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1339 u122 122),Z2181,(R u64 Z3215 64)⟩,⟨⟨Z812,Z4071,Z812,Z812⟩,Z1517,(R u64 Z2447 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,(R Z4095 u56 56),Z896,Z896⟩,Z1551,Z2566⟩,⟨⟨Z309,Z3792,Z309,Z309⟩,Z1036,Z1782,Z2793⟩,⟨⟨Z518,Z3930,Z518,Z518⟩,Z1213,(R u37 Z1971 37),(R u57 Z3002 57)⟩,⟨⟨(R Z670 u69 69),Z4021,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1393,Z2242,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z928,(R Z4122 u42 42),Z928,Z928⟩,Z1584,Z2619⟩,⟨⟨Z396,Z3841,Z396,Z396⟩,(R u85 Z1066 85),(R u100 Z1848 100),Z2842⟩,⟨⟨Z546,Z3947,Z546,Z546⟩,Z1231,(R u100 Z2044 100),(R u64 Z3069 64)⟩,⟨⟨Z754,(R Z4039 u42 42),Z754,Z754⟩,Z1436,Z2383,Z3386⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z962,Z4138,Z962,Z962⟩,Z1643,Z2677⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1107 85),(R u37 Z1879 37),(R u57 Z2918 57)⟩,⟨⟨(R Z586 u28 28),Z3966,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1310 u28 28),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨⟨Z788,Z4057,Z788,Z788⟩,(R u85 Z1478 85),Z2421,Z3465⟩⟩,⟨⟨⟨Z181,Z3757,Z181,Z181⟩,⟨Z992,Z4156,Z992,Z992⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z495,Z3912,Z495,Z495⟩,Z1154,(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨(R Z617 u108 108),Z3989,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1355,Z2193,Z3231⟩,⟨⟨Z817,(R Z4075 u56 56),Z817,Z817⟩,Z1526,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z822,(R Z4082 u42 42),Z822,Z822⟩,Z1536,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨Z188,Z3764,Z188,Z188⟩,⟨(R Z1014 u28 28),(R Z4161 u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z502,(R Z3917 u127 127),Z502,Z502⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨Z634,Z4001,Z634,Z634⟩,(R Z1365 u28 28),Z2214,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z903,Z4100,Z903,Z903⟩,Z1563,Z2586⟩,⟨⟨Z333,Z3816,Z333,Z333⟩,Z1041,(R u100 Z1797 100),Z2798⟩,⟨⟨Z524,Z3935,Z524,Z524⟩,Z1218,(R u101 Z1995 101),(R u57 Z3013 57)⟩,⟨⟨Z697,Z4027,Z697,Z697⟩,Z1425,(R u101 Z2313 101),Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z933 u81 81),Z4127,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1603 u127 127),Z2643⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,(R u21 Z1077 21),(R u100 Z1860 100),Z2895⟩,⟨⟨Z554,Z3953,Z554,Z554⟩,(R u57 Z1248 57),(R u100 Z2050 100),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z774,Z4045,Z774,Z774⟩,Z1441,Z2394,Z3417⟩⟩,⟨⟨⟨Z155,Z3721,Z155,Z155⟩,⟨Z971,(R Z4144 u56 56),Z971,Z971⟩,(R Z1654 u128 128),(R u100 Z2683 100)⟩,⟨⟨Z465,Z3897,Z465,Z465⟩,Z1129,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z592,Z3973,Z592,Z592⟩,Z1325,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3183⟩,⟨⟨Z796,Z4063,Z796,Z796⟩,Z1500,(R Z2433 u127 127),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z827,Z4086,Z827,Z827⟩,Z1540,(R Z2537 u81 81)⟩,⟨⟨(R Z270 u5 5),Z3782,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1027,Z4165,Z1027,Z1027⟩,(R u100 Z1752 100),Z2770⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u57 Z2950 57)⟩,⟨⟨Z647,Z4011,Z647,Z647⟩,Z1385,(R Z2219 u108 108),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R Z4115 u42 42),Z921,Z921⟩,Z1570,(R Z2592 u122 122)⟩,⟨⟨Z345,Z3821,Z345,Z345⟩,(R u21 Z1049 21),(R u100 Z1801 100),Z2806⟩,⟨⟨Z532,(R Z3939 u127 127),Z532,Z532⟩,Z1223,(R u101 Z1999 101),(R u121 Z3028 121)⟩,⟨⟨(R Z723 u110 110),Z4031,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1429,(R u101 Z2322 101),Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z943,Z4131,Z943,Z943⟩,(R u64 Z1615 64),Z2647⟩,⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1081 21),(R (R u100 Z1868 100) u108 108),Z2908⟩,⟨⟨Z558,Z3958,Z558,Z558⟩,(R u121 Z1271 121),(R u100 Z2055 100),(R u57 Z3106 57)⟩,⟨⟨Z778,(R Z4049 u127 127),Z778,Z778⟩,Z1446,Z2401,Z3437⟩⟩,⟨⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z981,Z4149,Z981,Z981⟩,(R Z1658 u128 128),(R u100 Z2687 100)⟩,⟨⟨Z476,Z3903,Z476,Z476⟩,(R u21 Z1133 21),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z602,Z3978,Z602,Z602⟩,(R Z1336 u122 122),(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z809,(R Z4068 u42 42),Z809,Z809⟩,Z1511,(R u64 Z2441 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3569,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4091,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1545,Z2563⟩,⟨⟨Z300,Z3787,Z300,Z300⟩,Z1031,Z1758,Z2790⟩,⟨⟨Z515,Z3926,Z515,Z515⟩,Z1194,(R u37 Z1962 37),Z2999⟩,⟨⟨(R Z666 u69 69),Z4018,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1390,Z2229,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z925,(R Z4119 u42 42),Z925,Z925⟩,Z1577,Z2615⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),Z1817,(R Z2830 u56 56)⟩,⟨⟨Z543,Z3944,Z543,Z543⟩,Z1227,(R (R Z2034 u36 36) u56 56),(R u121 Z3041 121)⟩,⟨⟨Z747,Z4035,Z747,Z747⟩,Z1433,Z2344,Z3382⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z954,Z4135,Z954,Z954⟩,Z1637,Z2662⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R u37 Z1874 37),(R u57 Z2914 57)⟩,⟨⟨Z565,Z3963,Z565,Z565⟩,Z1288,(R u57 Z2076 57),Z3129⟩,⟨⟨Z782,(R Z4054 u42 42),Z782,Z782⟩,(R u21 Z1461 21),Z2413,Z3456⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3753,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z988 u81 81),(R Z4153 u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2692 100)⟩,⟨⟨Z489,Z3908,Z489,Z489⟩,(R u21 Z1143 21),(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨⟨(R Z614 u108 108),Z3983,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1340 u122 122),Z2188,(R u64 Z3219 64)⟩,⟨⟨Z813,Z4072,Z813,Z813⟩,Z1518,(R u64 Z2454 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z4096 u56 56),Z897,Z897⟩,Z1553,Z2567⟩,⟨⟨(R Z323 u5 5),Z3810,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1037,Z1785,Z2794⟩,⟨⟨Z519,Z3931,Z519,Z519⟩,Z1214,(R u37 Z1972 37),(R u57 Z3003 57)⟩,⟨⟨Z671,(R Z4023 u42 42),Z671,Z671⟩,Z1421,Z2276,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R (R Z4123 u42 42) u127 127),Z929,Z929⟩,Z1585,Z2632⟩,⟨⟨Z397,Z3854,Z397,Z397⟩,(R u85 Z1068 85),(R u100 Z1850 100),(R Z2853 u127 127)⟩,⟨⟨Z547,Z3948,Z547,Z547⟩,Z1235,Z2045,(R Z3076 u28 28)⟩,⟨⟨Z755,Z4040,Z755,Z755⟩,Z1437,Z2387,Z3388⟩⟩,⟨⟨⟨Z147,Z3690,Z147,Z147⟩,⟨Z967,Z4139,Z967,Z967⟩,Z1644,Z2678⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,(R u85 Z1108 85),(R u37 Z1880 37),(R u57 Z2919 57)⟩,⟨⟨(R Z588 u28 28),Z3967,(R Z588 u28 28),(R Z588 u28 28)⟩,(R Z1311 u28 28),(R u121 Z2096 121),(R Z3155 u127 127)⟩,⟨⟨Z789,Z4058,Z789,Z789⟩,(R u85 Z1481 85),Z2426,Z3467⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3759,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z995,Z4157,Z995,Z995⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z498,Z3913,Z498,Z498⟩,(R u85 Z1156 85),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,Z1358,Z2194,Z3237⟩,⟨⟨Z818,Z4076,Z818,Z818⟩,Z1527,(R (R Z2483 u108 108) u110 110),Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
