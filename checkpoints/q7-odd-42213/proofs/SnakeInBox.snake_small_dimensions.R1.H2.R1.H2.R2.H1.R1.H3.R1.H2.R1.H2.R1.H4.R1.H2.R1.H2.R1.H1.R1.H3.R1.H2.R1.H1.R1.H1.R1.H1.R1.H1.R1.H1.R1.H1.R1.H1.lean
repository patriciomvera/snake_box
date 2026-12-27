import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s801343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 9445602264933595545760) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 6241755205) (lf 206716307046488)) (node (node (lf 1261056275853246472) (lf 125356540198966) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 7010591510958326464662) (lf 991321) (lf 3227907)) (node (lf 35736342732817) (lf 106115557138589) (lf 61029808136231) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 1630279) (lf 140203907735783)) (node (node (lf 82209907356971112272592904) (lf 1245208) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030849681) (lf 6375989319) (lf 8523833435)) (node (node (lf 7969822186296669536392) (lf 139651399532616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 16846119067) (lf 3244303)) (node (lf 29140078370853) (lf 69823350956087) (lf 66527500755045) (lf 3277117))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 90673421238059478307602444) (lf 44535120453641) (lf 13577312605488510992432)) (node (node (lf 1946329107) (lf 139648446742556) (lf 1946329107) (lf 1946329107)) (lf 12282405043) (lf 1712209) (lf 140754267504828)) (node (lf 51131384569883) (lf 4228358203) (lf 140202699612319) (lf 3522845)) (node (lf 125905692565637) (lf 106115691372703) (lf 66528037642281) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 3391859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 8560226109437932765320) (lf 811059)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 14631461010) (lf 9445881521099197104318)) (node (lf 10551960982613844549646) (lf 1548349) (lf 13134568226422340206628) (lf 3375401)) (node (lf 100617059377319) (lf 1581121) (lf 136904835899593) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 1613893) (lf 15906676941)) (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695672361) (lf 6241755149) (lf 206716307046488)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651826838) (lf 136903761928345) (lf 3326211)) (node (lf 10625612834976808796176) (lf 12953559197) (lf 13208364209916567142438) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 6912860231) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 6375989263) (lf 2089211)) (node (node (lf 32437673631771) (lf 2031736) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 6241755165) (lf 3522835)) (node (lf 55528088969221) (lf 34638576148511) (lf 62129454243913) (lf 3277119))) (node (node (node (lf 13356032135) (lf 3260783) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 99135754527527676485877828) (lf 132507192107241)) (node (node (lf 1677893637) (lf 1294366) (lf 1677893637) (lf 1677893637)) (lf 12282388627) (lf 12396716465226540220488) (lf 2089087)) (node (lf 51131384569877) (lf 4228341811) (lf 1859683) (lf 3211553)) (node (lf 1026919682631049348) (lf 140200686117023) (lf 136904835916005) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 647245) (lf 2023603)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 1531274456746983444) (lf 17249067249)) (node (lf 8191210140627843104918) (lf 35738221977645) (lf 130307766132901) (lf 3522857)) (node (lf 127005875314855) (lf 11806208975238779502624) (lf 136905372803241) (lf 3359055)))) (node (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 6778626117) (lf 69826572574823)) (node (node (lf 9961593105864873598982) (lf 1179664) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695639569) (lf 15906480325) (lf 141303956054201)) (node (node (lf 88520954912905) (lf 131954281152576) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 1794139) (lf 3514795)) (node (lf 88521357598865) (lf 12684992669) (lf 9076870068535266394310) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 113812943986823) (lf 131407143362735)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 16040730831) (lf 17249034477)) (node (node (lf 10404369013426501156891) (lf 136354743648356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136902151184537) (lf 121510666272924) (lf 3424537)) (node (lf 10773348927599370608644) (lf 69823216672815) (lf 57731273269289) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 3375473) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 114912455614661) (lf 141303419117745)) (node (node (lf 3556941829) (lf 136350046027806) (lf 3556941829) (lf 3556941829)) (lf 29140480991253) (lf 114912858284177) (lf 1720444884832075870)) (node (lf 8117288054694580748428) (lf 94905178124558541550665754) (lf 15436906723) (lf 3227941)) (node (lf 30239321546759) (lf 105015642808479) (lf 132506789404873) (lf 3375433))) (node (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (lf 12819226767) (lf 1695949) (lf 1126035161941164210)) (node (node (lf 100615985488019) (lf 125356405981236) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711974) (lf 6376071239) (lf 141304358904001)) (node (lf 1318945) (lf 11658630518499585654812) (lf 1062975421309026468) (lf 3260715)) (node (lf 127005875298439) (lf 1441187619047604256) (lf 9150666052579047833768) (lf 3375445)))) (node (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034123428) (lf 125907840344261) (lf 69826438291535)) (node (node (lf 96217938911367) (lf 98966247473176) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 15906480269) (lf 1153058410315055288)) (node (node (lf 119309428007049) (lf 125357748158536) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184567) (lf 8255168603) (lf 3211529)) (node (lf 106113677893785) (lf 35738356244511) (lf 9076870068535266164902) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (lf 3020201997) (lf 1646665) (lf 1974385)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 16040845519) (lf 17248919773)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 9150418326558640242840) (lf 8523604047) (lf 3195163)) (node (lf 99517145063557) (lf 106115691405495) (lf 66527500738633) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 119311039013061) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 1080978823360118984) (lf 14093884496544365527102)) (node (lf 1302559) (lf 12819325083) (lf 55531981545509) (lf 3211559)) (node (lf 56628540137479) (lf 7084410014100092207262) (lf 128108608430249) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 1679437) (lf 17114783975)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 1396149973036711974) (lf 22951952454) (lf 1157564758855909568)) (node (lf 35736342749209) (lf 103916399665309) (lf 61029942616135) (lf 3457325)) (node (lf 1384489) (lf 141300197728441) (lf 62129722466349) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (lf 57727112241161) (lf 9445602264933595480224) (lf 16175177933)) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 7315497029) (lf 25233924200)) (node (node (lf 1261056276323049480) (lf 126456051843126) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 9076653869361651925158) (lf 729113) (lf 3252619)) (node (lf 35736342700049) (lf 12953559221) (lf 13208364209916567371846) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 5302198343) (lf 132507192058063)) (node (node (lf 82209907429028706310520840) (lf 125354526933016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751766697) (lf 7449731143) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 1867876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 9224371956933029675162) (lf 3522833)) (node (lf 55528357437477) (lf 35738356146207) (lf 57731273498697) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 57729259986953) (lf 111225344864161882050265136)) (node (node (lf 3556941843) (lf 98966650126366) (lf 3556941843) (lf 3556941843)) (lf 12550840499) (lf 62127843434569) (lf 140754267373756)) (node (lf 33537319477269) (lf 4094124083) (lf 140202699514015) (lf 3440927)) (node (lf 125906229436549) (lf 140200686117047) (lf 62129453998121) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91277957943850287122137102) (lf 8560262138234951729288) (lf 203417839222834)) (node (node (lf 702645114753925252) (lf 131952670539816) (lf 702645114753925252) (lf 702645114753925252)) (lf 846777897163571364) (lf 5973254165) (lf 9445881518900173848766)) (node (lf 88521357615255) (lf 35738222026805) (lf 13134550210374361710628) (lf 3408169)) (node (lf 96218610196615) (lf 35738356260897) (lf 136904835899561) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 5167980613) (lf 15906676909)) (node (node (lf 17043571204103) (lf 3473791) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446957) (lf 14027432133) (lf 206716307046488)) (node (node (lf 119307817394327) (lf 1572928) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 16644776136) (lf 3350935)) (node (lf 88521357631641) (lf 103915996946589) (lf 131407277777063) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 6912794631) (lf 132507191861423)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 7449731087) (lf 2056411)) (node (node (lf 50029859676187) (lf 2080894) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 1567303803656044572) (lf 3178773)) (node (lf 55528894341157) (lf 69823216705591) (lf 62129454243881) (lf 3326271))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 99135754527523827993837576) (lf 132507192107185)) (node (node (lf 3556974613) (lf 125354929586206) (lf 3556974613) (lf 3556974613)) (lf 837769598330101906) (lf 12396576851988690042896) (lf 69827243663455)) (node (lf 85835946946058649289785356) (lf 4228341787) (lf 6913040483) (lf 3326241)) (node (lf 1368103) (lf 105015911309471) (lf 128108608659657) (lf 3260743))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 745549) (lf 2056419)) (node (node (lf 87421443301511) (lf 105565196386356) (lf 87421443301511) (lf 87421443301511)) (lf 846777897163456660) (lf 186923151458324) (lf 17249067201)) (node (lf 8191210140627843104910) (lf 35738221977629) (lf 1062977070778040516) (lf 3162411)) (node (lf 127004935774343) (lf 1441187619047702576) (lf 132506789159081) (lf 3211601)))) (node (node (node (node (lf 1409359877) (lf 3342685) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 5167947781) (lf 62129856897071)) (node (node (lf 87420906365063) (lf 85772107743256) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 13758931085) (lf 136904835801273)) (node (node (lf 119307817394325) (lf 136352327729216) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297269) (lf 6376104027) (lf 3547567)) (node (lf 106113677910169) (lf 7084401006900703232156) (lf 9076870068535266394278) (lf 3473719))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 127007083520135) (lf 1144046262788341934)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 14966972615) (lf 17249034461)) (node (node (lf 87421711769747) (lf 139653278580836) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 1826911) (lf 3473689)) (node (lf 99517413531813) (lf 69823216672799) (lf 66528037642341) (lf 3440961))) (node (node (node (lf 40134925950983) (lf 3408241) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 119310502125765) (lf 9445818464107210014928)) (node (node (lf 83417800140907063963435012) (lf 139648580960286) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 132505178579145) (lf 1720444884832075838)) (node (lf 8117414157133615939732) (lf 12819341499) (lf 1876069) (lf 3260709)) (node (lf 56628540153895) (lf 140200551833775) (lf 132506789404841) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 1794253) (lf 17114800375)) (node (node (lf 100615985488007) (lf 126455917625396) (lf 100615985488007) (lf 100615985488007)) (lf 170428463505458) (lf 188022797303878) (lf 17249018097)) (node (lf 18144022470681) (lf 106115557187765) (lf 1062977070777794724) (lf 3309867)) (node (lf 819750800968704134) (lf 1441187618913386528) (lf 1941613) (lf 3391829)))) (node (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 125907571875973) (lf 13503521126143398363182)) (node (node (lf 113811198828687) (lf 100065759117336) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 8707854109071898083468) (lf 1121531562716496056)) (node (node (lf 6789122479188201341064) (lf 126457259802696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 12765696389844770185242) (lf 3326217)) (node (lf 106113677861009) (lf 69823350956091) (lf 9076870067985174806694) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 44535120453701) (lf 62129856946257)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 14966972559) (lf 17248919741)) (node (node (lf 981886983818403986) (lf 136355548954736) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433495704) (lf 6375989279) (lf 3244315)) (node (lf 125906229469349) (lf 106115691405471) (lf 66527500738601) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 119310502109321) (lf 9445818463007429755056)) (node (node (lf 86321931657349) (lf 109962437656616) (lf 86321931657349) (lf 86321931657349)) (lf 11363464594523139899412) (lf 941365585509941392) (lf 9445881521099734106334)) (node (lf 52231030448159) (lf 16845889723) (lf 57731139018789) (lf 3227943)) (node (lf 10846928735012546469894) (lf 9371810785588751548590) (lf 136905372803301) (lf 3539273))) (node (node (node (lf 110512261243017) (lf 3277179) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 5436448837) (lf 17114783927)) (node (node (lf 18143619751945) (lf 105565330604086) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091751) (lf 22952001606) (lf 3162371)) (node (lf 35736342749201) (lf 12685107381) (lf 57731273252903) (lf 3457327)) (node (lf 26940786663461) (lf 141300197728433) (lf 1639371844329504812) (lf 3539285))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 9445602264933327044768) (lf 16175177901)) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 5167947789) (lf 25233924184)) (node (node (lf 10330573015638421438472) (lf 131953610063926) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9076653869361651925142) (lf 5973286937) (lf 3260675)) (node (lf 10625473221738958618640) (lf 106115557073053) (lf 13208364209916567371814) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 6912811079) (lf 132507192058031)) (node (node (lf 82209907429036952849072140) (lf 126454038577176) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318390276241) (lf 5302181903) (lf 8255135803)) (node (node (lf 7969822190145161560200) (lf 1884262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184565) (lf 1810525) (lf 3391763)) (node (lf 29139809902597) (lf 69823350956079) (lf 57731273498665) (lf 3211583))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 44535120437257) (lf 13577312605488242360368)) (node (node (lf 29139004497941) (lf 100066161770526) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 62127843418185) (lf 137454792966332)) (node (lf 51129505521685) (lf 4094124059) (lf 139652943790286) (lf 3522847)) (node (lf 810742502202318980) (lf 106115691307167) (lf 66527500509225) (lf 3162439))) (node (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 8560262142083443769480) (lf 2056439)) (node (node (lf 810733704834072708) (lf 136350717116456) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571348) (lf 6241689621) (lf 9408965512754617893054)) (node (lf 7010483411371519295630) (lf 35738222026781) (lf 13134568224772871192612) (lf 3424553)) (node (lf 127005338443943) (lf 35738356162593) (lf 128108474212521) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 6778593349) (lf 1080994217999302828)) (node (node (lf 9961593097067841052678) (lf 3506559) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 35737416572945) (lf 14832771277) (lf 136905775325369)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719541) (lf 14564262040) (lf 3416479)) (node (lf 88521357631633) (lf 12685058221) (lf 128108608413863) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 12027736546106405347334) (lf 140203773452495)) (node (node (lf 3422724115) (lf 92369446043676) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 100949364644900102929432590) (lf 2056379)) (node (node (lf 10404224882845128286226) (lf 126459138850916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288604825) (lf 14832853149) (lf 3375385)) (node (lf 55528894275589) (lf 69823216705567) (lf 66527500755017) (lf 3350935))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 99135754527527676485877768) (lf 132507192074417)) (node (node (lf 1946329093) (lf 126454441230366) (lf 1946329093) (lf 1946329093)) (lf 1482805) (lf 12396716465226540220432) (lf 69827243532351)) (node (lf 121506840682645) (lf 8254906427) (lf 194620404039779) (lf 3178789)) (node (lf 30239724216359) (lf 140200551866551) (lf 128108608659625) (lf 3293511))) (node (node (node (lf 84122371432581) (lf 3424633) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 745551) (lf 2056371)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 186922882859028) (lf 141304358969585)) (node (lf 8191210140627843072142) (lf 35738221912093) (lf 1062977070778040484) (lf 3195179)) (node (lf 127005875364007) (lf 1441187619047702560) (lf 136904835670185) (lf 3293521)))) (node (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (lf 128105521160357) (lf 6778560517) (lf 69826572574799)) (node (node (lf 96217938927759) (lf 86871619387416) (lf 96217938927759) (lf 96217938927759)) (lf 91882494649641645491191824) (lf 15906611405) (lf 1153058410315186392)) (node (node (lf 119307280490633) (lf 139650862661696) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719529) (lf 8255152219) (lf 3383707)) (node (lf 106113677910161) (lf 1564735) (lf 8781695141208057757862) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3424615) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 113263121064070) (lf 1080995317645164718)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 16040714439) (lf 17249034429)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 8523604059) (lf 3490073)) (node (lf 95119098552453) (lf 69823216607263) (lf 62129454227529) (lf 3473729))) (node (node (node (lf 22541666164741) (lf 3441009) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 119311039013063) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 114912724066449) (lf 1720444884831944766)) (node (lf 8117414157133615939724) (lf 12685107379) (lf 57731139264581) (lf 3309861)) (node (lf 56627600613383) (lf 140200551833759) (lf 136904835915977) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 1794255) (lf 16712130791)) (node (node (lf 711652314142883974) (lf 131953475846196) (lf 711652314142883974) (lf 711652314142883974)) (lf 170427993702438) (lf 188022797303878) (lf 17249018049)) (node (lf 35736342749213) (lf 106115557187741) (lf 1892455) (lf 3326251)) (node (lf 1035923583082487942) (lf 106115691421873) (lf 62129722662989) (lf 3424597)))) (node (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 112163609419908) (lf 13503584177088541343790)) (node (node (lf 927837190414786694) (lf 105563317338136) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 1695823) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 131954818023496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 14967087323) (lf 3178765)) (node (lf 725166411895472272) (lf 35738356211759) (lf 1908841) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 57729259987013) (lf 62129856946225)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 16040714383) (lf 15906611389)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 9150449853405299277976) (lf 8523603999) (lf 3277083)) (node (lf 125905424130181) (lf 140200686117051) (lf 57731139051561) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 8560262142083443769540) (lf 1007715)) (node (node (lf 99516339658901) (lf 1376296) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 1080978823360118928) (lf 9445881521099734106302)) (node (lf 10551816850933027127310) (lf 12550824091) (lf 59930162274341) (lf 3309863)) (node (lf 10847144907794660253702) (lf 9371810785588751483038) (lf 132506789388489) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 3309947) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941189333009) (lf 6241787981) (lf 16577781943)) (node (node (lf 10330573015638421438472) (lf 109963377180726) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107859607) (lf 1777753) (lf 3187075)) (node (lf 18143888220177) (lf 12685107357) (lf 61029808365639) (lf 3178801)) (node (lf 22542605918217) (lf 7121298999747529801888) (lf 1639370194458083372) (lf 3359063))))) (node (node (node (node (node (lf 141838207991812) (lf 3539287) (lf 141838207991812) (lf 141838207991812)) (lf 10920940892388331929636) (lf 9445602263833815416992) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 7315628109) (lf 206716307046488)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 9076626847213796245654) (lf 8120901657) (lf 3293443)) (node (lf 10625612834976808796184) (lf 12953559213) (lf 13208337187768711561254) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 4899528711) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 131951596797976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 7449862223) (lf 1702429936633724986)) (node (node (lf 17044376608787) (lf 1966192) (lf 17044376608787) (lf 17044376608787)) (lf 101716973658265) (lf 6241869853) (lf 3490067)) (node (lf 55528894308389) (lf 69823350956063) (lf 66528037642343) (lf 3244351))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 57729259970569) (lf 13577312604388730732592)) (node (node (lf 1946361877) (lf 105563719991326) (lf 1946361877) (lf 1946361877)) (lf 12550856883) (lf 62127843385361) (lf 140753327849660)) (node (lf 51131384602653) (lf 8254890043) (lf 122610177917086) (lf 3178785)) (node (lf 1026915284316102788) (lf 140200686117039) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 8560262142083443753096) (lf 2023651)) (node (node (lf 87421443301523) (lf 139649252048936) (lf 87421443301523) (lf 87421443301523)) (lf 828761849185206420) (lf 186923151458372) (lf 17249067257)) (node (lf 8191075032088930599054) (lf 33539064504349) (lf 13134568226422339960868) (lf 3457321)) (node (lf 100616656707719) (lf 35738221944865) (lf 136905372803273) (lf 3342667)))) (node (node (node (node (lf 9798992004) (lf 3277149) (lf 9798992004) (lf 9798992004)) (lf 97318121824421) (lf 4899512325) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446953) (lf 14832738501) (lf 141303956185305)) (node (node (lf 119309428007063) (lf 126456722931776) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974313) (lf 16644776088) (lf 3449251)) (node (lf 106113677910173) (lf 12685058205) (lf 131407143297191) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 127007486189767) (lf 140203773452463)) (node (node (lf 1234013787435204627) (lf 98966515908636) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 132504104607913) (lf 14027448519) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 131956697071716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184553) (lf 14832738461) (lf 3408153)) (node (lf 10773348923201055662084) (lf 34638307647519) (lf 66527500754985) (lf 3375425))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 22541129293831) (lf 22541129293831)) (lf 12684992653) (lf 99135754527527676485861384) (lf 132507057856689)) (node (node (lf 3557007381) (lf 131951999451166) (lf 3557007381) (lf 3557007381)) (lf 33538661834789) (lf 132505178595529) (lf 69826438225983)) (node (lf 6936696433977169445004) (lf 3959840795) (lf 15504023779) (lf 3195173)) (node (lf 56628003282983) (lf 140200551866527) (lf 136905372803303) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 181425459019852) (lf 1859763)) (node (node (lf 100615582834823) (lf 1474612) (lf 100615582834823) (lf 100615582834823)) (lf 34638307680295) (lf 186923151294484) (lf 141304358969537)) (node (lf 8191210140077751713934) (lf 11658630518499585720348) (lf 1044961022799544484) (lf 3244331)) (node (lf 127005338427527) (lf 11806208975238779502624) (lf 8855486620552901755048) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 11953940561512800755716) (lf 69826572574767)) (node (node (lf 113810124972175) (lf 92369177608216) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 14832738445) (lf 1153058410315186360)) (node (node (lf 119309428072601) (lf 1638472) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719513) (lf 6241869851) (lf 3178761)) (node (lf 88521223381137) (lf 35738356244535) (lf 9076843046387410583718) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 126457663250566) (lf 1144046262788145326)) (node (node (lf 10403111059) (lf 1277980) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 13893165199) (lf 16846266589)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594024) (lf 6376087583) (lf 3522841)) (node (lf 125905692598437) (lf 96114251527134608856825886) (lf 62129454227497) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 119310502125705) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 132505178546321) (lf 1720444884026638398)) (node (lf 8117414157133615890572) (lf 16845873339) (lf 59930162520133) (lf 3326245)) (node (lf 56628540203047) (lf 140200551768223) (lf 136904835915945) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 14631420108) (lf 16712130743)) (node (node (lf 819738705199775878) (lf 136351522422836) (lf 819738705199775878) (lf 819738705199775878)) (lf 170428463505446) (lf 22952001624) (lf 17248952513)) (node (lf 18144022437905) (lf 12953559227) (lf 57731273482279) (lf 3391789)) (node (lf 1035927981531652230) (lf 141300197744817) (lf 62129722662957) (lf 3473749)))) (node (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 125358017388676) (lf 13503584176538181550126)) (node (node (lf 18143082831881) (lf 109961363914776) (lf 18143082831881) (lf 18143082831881)) (lf 132504104607919) (lf 6376005711) (lf 2056315)) (node (node (lf 7969822190145161576596) (lf 136352864600136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 14967070875) (lf 3211535)) (node (lf 1351717) (lf 35738356211743) (lf 62129454243941) (lf 3244349))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 40136939708425) (lf 13577312605488510992464)) (node (node (lf 1677893651) (lf 136349911810076) (lf 1677893651) (lf 1677893651)) (lf 11289668611578937106450) (lf 8781650092566125265038) (lf 140754267504860)) (node (node (lf 51129237069845) (lf 139654620758136) (lf 51129237069845) (lf 51129237069845)) (lf 1531963) (lf 12913288357382577569822) (lf 3326235)) (node (lf 125906229502117) (lf 106115691372719) (lf 66528037642313) (lf 3260741))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 7969930299079227113608) (lf 1007667)) (node (node (lf 99516071190661) (lf 125355600674856) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447589) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 10551960982613844549658) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 3326247)) (node (lf 10847144912193109417990) (lf 9371806279240076607646) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 9887797121271134789636) (lf 3342715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62125695688745) (lf 7315529805) (lf 2039929)) (node (node (lf 1261056276323049492) (lf 1490998) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 105015642742935) (lf 729161) (lf 3195139)) (node (lf 35736342732825) (lf 106115557138605) (lf 56631493189671) (lf 3309875)) (node (lf 57727112241189) (lf 9445602264933595545776) (lf 16175177957) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x250648185a71209 0xc0618086690611 0xbaa184c2c10609 0x8b24a1c0e10372) (w 0x11821dec3bd078e 0x220441449458bb2 0x21a4a3c8531053 0x32c16b44938926)) (q (w 0x22143fe4949856a 0x1e324a6c7d11297 0x2546396894f910a 0x89c1d881cd05e1) (w 0x1c0c3a6876f035e 0x1c37d87010dfa 0x27613a809c92a7 0x2556334866f0b25))) (q (q (w 0x1b4a4abc50301fd 0x252c39649598c22 0xbca4aec4f712b7 0x22243ca86d50cbe) (w 0x2004402870f0e22 0x1c4615a82f28e1f 0x220a4afc4ff09d5 0x84c1724961910a)) (q (w 0x13fc27c421385d2 0x259638784f692c7 0x25a627f89678a7a 0x25ae489833311b1) (w 0x25b647a85ff11e1 0x1a744b7c6f51215 0x199435f49718656 0xc9c19188d892e7)))) (q (q (q (w 0xeec1e2822c92eb 0xf162a585828777 0x24a44bbc509122d 0x1b0a4bdc8a112f3) (w 0x1a724bec6a90dd6 0x22143f8497f8bda 0x199436049818ffa 0x22043d849838d32)) (q (w 0x261e198896a930b 0x25ac4c3832d11c9 0x25ae0c988c891cb 0x1b0a4c3c32d0246) (w 0xe0c4be49898d52 0x13cc4c084ec9317 0x217c331498d8a02 0x1b9c34e485f8e2a))) (q (q (w 0xf5c116498f8bda 0x175437386949323 0x24ac48b89290cea 0x21bc3c24993924a) (w 0x26562d386448f0b 0x261e46e89871215 0x245c46e898f1251 0x2164401498f9256)) (q (w 0xf541804997906e 0x19ec1ea83049333 0x267644087f29337 0x227c45185e11151) (w 0x236418d88fa933f 0xc5c19688d69343 0xc5444e49a19342 0x26864d0889b112e))))) (q (q (q (q (w 0xb624c2c9850f05 0x22a24d1c70d0f06 0x239444b889d065e 0x1fd643787f491cb) (w 0x25d444b83211139 0x269e35486c0934b 0xd7a4d4c8850f5d 0x168449149ab8d5a)) (q (w 0x1ce643c8738935b 0x8b24d7c18b02c9 0x19a417249b18366 0x26d6151822c9367) (w 0x26de476850911ed 0x26e6459832d1159 0x59a4ddc2af080d 0x1e3417849bd8316))) (q (q (w 0x270615a82d8937f 0x1b5c30886f31221 0x27162f986c49387 0x20c44e3c88510a1) (w 0x17b433b869a9393 0x27362ff86c69397 0x23524e7c66d0d81 0x25d64ba88eb065a)) (q (w 0x214a4e8c1bb05c5 0x20643f249d39102 0x2756113846f0ee6 0x1a624ebc6290459) (w 0xb1417249d98cee 0x129625284f293b7 0xffa4eec5ed0d35 0x18a432a49df855e)))) (q (q (q (w 0x1b0a4f1c5ff13c3 0x1c2c3ba49e58706 0x22044354775844e 0x27a634289e78f06) (w 0x19ec18249eb9382 0x27be0f3830093db 0xef41ff49f18782 0x27d61c181b313e7)) (q (w 0x1b0a4fbc6610ac5 0x1ab411649f9871e 0x118c245846493f7 0x27f6121822c88cb) (w 0x1b1a4ffc8810f05 0x1e22500c52f0c06 0xb64501c7f9103a 0xad4503c4ed140b))) (q (q (w 0x20ac42c87f69413 0x28362b184ed1417 0xc02507c38f05c9 0xf341164a1183c2) (w 0x26a64d48882879b 0x1a52509c98507e5 0x20743fc4a158ce6 0x19cc3738696942f)) (q (w 0x286e19486969433 0x232250ec1991215 0x17cc3634a1f8316 0x1ecc437886c9443) (w 0xfc4341c68310db 0x28964ce886a9447 0x28a63428a2789da 0x22144184a2b8a02)))))) (q (q (q (q (q (w 0x28be153821e945b 0x89a518c67b060d 0x19cc34c47738ee6 0x220e4e388829467) (w 0x271e2ec81eb043d 0x4e626f81390a45 0x88226fc2a70441 0x13da291c2a30366)) (q (w 0x283a51ac7150ffa 0x3a40074a0f8582 0xabc10f4a3781de 0x28dc4834a398bd6) (w 0x6641c484069477 0xa3c50982dc947b 0xc4c44d4a13834e 0xcac4744a3f9132))) (q (q (w 0x1d8a51fca3f063e 0x21bc3d94a419102 0x147c2a24a438eca 0x5960b681650966) (w 0x200228fc19f040d 0x291e4448a4590de 0x21bc3ea4a4989e6 0x292e35486da8fab)) (q (w 0x1e46444886f0f21 0x1dbc526c8670e01 0xe341164a4f800e 0x1c543fe84f294a3) (w 0x1d96437876494a7 0x1f82528c37b14a1 0x29362378007149a 0x1f8252ac9b105cd)))) (q (q (q (w 0xb041734a5790ce 0x1fcc44087d294b3 0x2976304856a94b7 0xbc252fc6090ad9) (w 0xe441164a61856a 0x69c2b1437d86fa 0x59c1ac83da94c7 0x1c2c384435982da)) (q (w 0x1c343f984e687b7 0xf2c124822c8e13 0xb0418482e705ca 0x1c3640e88048e17) (w 0x3644ed4a658f2a 0x299e06c8a0e93b7 0x16dc534c1a7040d 0x29b6163822c94d7))) (q (q (w 0x2982537c0e1141d 0x16f42b14a718742 0xee42004a73834e 0x2434206890894eb) (w 0x12bc303847694ef 0x7ca303c6590caa 0x8b2108c2650422 0x299417a4a798d5e)) (q (w 0x29f615a84f514f7 0x1cda3ecc81d0fb1 0xe141dd47378e26 0x29fe0c78407080a) (w 0x22ba540c40d09cd 0x1c0400348af818e 0x1c544df47018e06 0x1c5652087f28e07))))) (q (q (q (q (w 0x26fe135826507fd 0x5a2520c5bd0895 0x1745204a83826a 0x23b420688f09483) (w 0x240420688fc950b 0x7b45368304950f 0x2a2e16082e29513 0x1e5a3b4c7130ed1)) (q (w 0x2a3617887978e26 0x2702547c1e50459 0x1c4c3c54a918196 0x293e52782268f17) (w 0x2962549c1bf1515 0x10242b74a958626 0x89a54cc19f152f 0x16f4497476f8ede))) (q (q (w 0x1f863f0846e9537 0x8b254ec3730459 0x22cc1bcc38b06f2 0x19b41ab8a54953f) (w 0x215e42c885686af 0x295620685b50891 0x24f2550c6e71265 0x1cba551c6e70de6)) (q (w 0x1f4a3c1c7831102 0xa3c5354aa59052 0x2a9e414876294d7 0x1edc323871310b9) (w 0x2aa601582e48e27 0xb62555c24905c9 0x21643eb4aad8196 0x22be06588ae8faf)))) (q (q (q (w 0x13b205dc0bb0595 0xacc17442cb94b6 0x2ac61898a8a955f 0x2a2559c7b307e1) (w 0xc4c18444d989b2 0x2ade305856c956b 0x2ae62b7840909d9 0x1a55dc99d0e5d)) (q (w 0xbda37dc6fd0df6 0x21643b346fd8766 0x13e2399c7330ecf 0x13e24adc95712b6) (w 0x2afe15a8abd94f6 0x2b062758abb01fd 0x18a561c40909cd 0x21bc3984ac58e2e))) (q (q (w 0x3fc563c7b30e63 0x2b2e1cf82f69593 0x1b42566c6a90db9 0x13042334acf8cbe) (w 0x2b4e1e786e495a3 0x159a52ac7d114a9 0x1a6a56ac81d105a 0x22143b04ad78a12)) (q (w 0x19623c6c78d15b3 0xecc4b44adb8de6 0x158450584ea92d3 0x2b7e284843495bb) (w 0x492357c6af15a5 0x2b4e284833300f6 0x2b8617c8a6509f1 0x29a571c32b0d35))))))) (q (q (q (q (q (q (w 0xdfc54e40a78322 0x12cc56f8694953b 0xccc0f94adf8dc6 0x2b7c1358697063e) (w 0x2b3256fc0491256 0x2b9602481f304d6 0x23fc477850314f9 0x1aa436d85331142)) (q (w 0x2b9450d84210396 0x29f633a858d0b1e 0x19d453e82fb1599 0x163433a86970b1e) (w 0x29f633a869485f7 0x24aa572c3130d2d 0x163433a8adf05f6 0x1da410342fb8b1e))) (q (q (w 0x163e56483f28b1b 0x2b4a564c885104d 0x1b9c4954adf8316 0x1b5217dc2fb15cf) (w 0xc12574c53d074e 0x1582575c31f01da 0x2b82576c2d90cc2 0x10bc2864aef8766)) (q (w 0x256e281895a95e3 0x2bce2e1805d0415 0x1b662c1865d0db1 0x1014200829d1539) (w 0x1b042b482e295eb 0x1a64332866915ef 0x182c1de4af98d3a 0x1aa41c186c10802)))) (q (q (q (w 0x19b412182e295f7 0x1b4257ec2470d82 0x4ac4ea4aff8c22 0x220c32241298252) (w 0x220e43788888257 0x19d42e4854f0b2d 0x2c00480f49603 0x296e52d844e8017)) (q (w 0x2aa61608aa91561 0x13aa581c40d09d9 0x8b2582c4f71302 0x15c21bac375070a) (w 0x29dc27643858812 0x16244cb84f894ef 0xb0c0e382e2960f 0x22044194b098456))) (q (q (w 0x11c02483069617 0x2c3e25a8636961b 0x112a588c24b02ad 0x153c2c94b13929a) (w 0x19044378854962b 0x21443224b17906a 0x2c5e58b85849633 0x257c58dc98109f1)) (q (w 0x190258ec42509fe 0x20e42c34b1f928e 0x20164028661103a 0x101420383bf06e9) (w 0x8b41ba8a749643 0x29d659082ab053e 0x201627c880515c1 0x1b02570ca0b0abd))))) (q (q (q (q (w 0x220c41a4b218be6 0x101c15583ba906b 0x216441b48838802 0x2c2e58587f2906f) (w 0x230a418cad91061 0x2b543fc4ad98792 0x20ae42c882a8ff3 0x2b5633a85c90d35)) (q (w 0x1012591c0dd05d5 0xdfc54e83bb04ca 0x101c15483ba964b 0x25413b4b278802) (w 0x2a7459283bb053a 0xb9204acb2706fe 0x2f436182778cda 0xdfe27384ed0a4a))) (q (q (w 0x67c3368b210acd 0x8b2590c2eb05ca 0x101c1dc83bf0556 0x7b41814b258802) (w 0x2cae4a588689653 0x2cb6280868109ee 0xd7a597c3b90459 0xf0c1814b31826a)) (q (w 0x183c2c84b338cf6 0x1a0451284ea966b 0x17142d7891a944b 0x2ce62ff86c0966f) (w 0x1ff259dc4251239 0x103427c85631592 0x27f2564c54b084a 0xfc2cb49fd84ce)))) (q (q (q (w 0xbac16189fc967b 0xb8a59fc40705ca 0x19e42cb4b418cde 0x2d16263844e9687) (w 0x1a5a3c66f05cd 0x16ec49743db87b6 0x10944024b498b82 0x2d2e483892109fe)) (q (w 0xf321eec35307b9 0x70c17343cd87a6 0x139c09f815e969b 0x21bc3f8874309da) (w 0x13dc3fe8801110a 0xc0a09fc4ff081a 0xf4c36e874384de 0xc1a3fec67b0d52))) (q (q (w 0x2006160830904d6 0xfbc437c9a90dad 0x20041164b4f8c22 0x16125a8c6650d5a) (w 0x19f41844b538a96 0xc2440083dc96ab 0x19044e987f287bb 0x2aac17347f389d6)) (q (w 0xb2e165844a93a7 0x2aae29e83a7169d 0x5b23dbc7b90f6d 0x2d3e1e8830104da) (w 0x161a5abc3cd0611 0x2d6e2128b598a96 0x2aaa5aec175027d 0x1c2c1ee4aab82ea)))))) (q (q (q (q (q (w 0xf7616082e51002 0xc22385c67b16ad 0x12fa184c3c30cf6 0x10945834b57812e) (w 0x1ff45284b5f8c22 0x29e436e4b618582 0x2d9605a867096c7 0x1b5a5b3c0450605)) (q (w 0x13fc27b4835906a 0xe1c1bb822c96d3 0x2cd62108b3496d7 0x2db65b582691599) (w 0x11725b7c54f0b21 0x10942794b718812 0x1d163dc874496e7 0x139a5bac0ed023d))) (q (q (w 0x21b41f847f98ff2 0x18a453c4b778d0a 0x1ef25bcc6e30dbe 0x1ef620b846f14ae) (w 0x295e16080ed1335 0x1884357899116f1 0x19ac2b846af8cf2 0xf3c36f49918d7e)) (q (w 0x10025bdca79045a 0x1b8a59fc383167e 0x71a370c6e10cca 0x272371c0270496) (w 0xa4249409d897a 0x124e33b8ab48053 0x2b9205dc35d0175 0xc34184435d8cee)))) (q (q (q (w 0x295e1888a568613 0x271a4f8c0f313e1 0xc8429149c780d6 0x2aa61898aa88a47) (w 0x2d6a55ac67715d5 0xc744e54ae58b46 0x2bae1c68afc9397 0x2c9a544c67d1511)) (q (w 0x14e42524afd832a 0x2c9e1fd8b6c894b 0x2525adc5a916bd 0x1c1c0034095832a) (w 0x1bfe37f80068e0f 0x2ba003c705000d 0x1c9c05747058e4a 0x2be39480ae8e4b))) (q (q (w 0x89a393c76b044d 0x1dc411347298eda 0x1dae3bb8240844f 0x98a120c7790481) (w 0x1dfc15f42638ef6 0x1db63cc8350857f 0x11ba1a8c79b06a1 0x1f7c23747718fba)) (q (w 0x1de63f1846e8eef 0x11ba3bdc7e508dd 0x1fa4256446f8fce 0x146e404851a895b) (w 0x15323bfc8210a99 0x207c2a64799904a 0x1536411854c8f37 0x198a3eec8610cc5))))) (q (q (q (q (w 0x218c33147df90ca 0x1f8e43d86a68cc7 0x1a9a3f2c87f0d4d 0x22143b646a790fa) (w 0x12b644284ac8edb 0x1daa382c8810e09 0x22041a8476b9102 0x1f7644087dc86a3)) (q (w 0x98a120c8590481 0x207439a426390b2 0x1c9640e87248e6b 0x1c8a3a0c7b90e81) (w 0x1ee405747238f72 0x1ee643b87c4815f 0x1dc2393c8770e4d 0x21e43a7477190ee))) (q (q (w 0x1bfe43c86fe8e9f 0x1dda394c8790e51 0x21e43cd477790f2 0x1d4643387508f37) (w 0x1f223adc8670eb5 0x219c3bf47c590ce 0x1d4e42587528eff 0x1efa3e4c84b1091)) (q (w 0x212c3e547bf9096 0x1e42580068f97 0x1de2113c84b044d 0x20643e047799096) (w 0x1f3640c87cc8f83 0x20423f3c8190fd9 0x206438347e99032 0x1dee40c877a8e0f)))) (q (q (q (w 0x1d5a3d5c7ad0f55 0x1eb439f47578f5a 0x1d7e3d6875e8e7f 0x1e8a38dc7ad0e35) (w 0x1eb43a547a38f5a 0x1eb618a89f08e97 0x2c9a3f6ca890601 0xc844fa43f587ea)) (q (w 0x20463758afa9013 0x2bb240cc5a31591 0x1a0c1f9481d834e 0x207e0d385668d07) (w 0x20860d389f705a9 0x208e2e285bb1231 0x209615c82b7149d 0x212616e82d7034a))) (q (q (w 0xb9c4e98023038d 0x27fc41488209097 0x21661cf82f29043 0x21860f4867d0b2d) (w 0x1b0a431c79705e5 0xb9a432c60d04a2 0x27b2433c1bb058a 0x21b41f64877879a)) (q (w 0x21e61b5868290db 0x195243dca270d0d 0x21fe2e9887d8c42 0x292c36f827307b1) (w 0x14dc3bd48818d52 0xa4c51148858a76 0xb040dc82e693e3 0x23d42d988f093eb)))))))) (q (q (q (q (q (q (q (w 0x24cc2d9893c93ef 0x24042d989049447 0x24842dc8932944f 0x16cc2df89189513) (w 0x16842d989349593 0x2bee0f3800e95db 0x23c2432c8650d7d 0x1012593c8ed0b72)) (q (w 0xf1e5b583f5078e 0x100414e82a9165d 0xefc20243f5880e 0xf1e1e38400965f) (w 0xb0c5afc02b05c5 0x99c1168b099612 0x2cfc203840115d6 0xbac371815696db))) (q (q (w 0x2dfe3b4820c96fb 0x14bc5c0c24d0c19 0x2e0624a8b809707 0x19a436086c305c6) (w 0x26742764b858cca 0x1b0c12389fa970f 0x75452749fb8d8e 0x1aa436f4a4f839e)) (q (w 0x2db61c18b6c9713 0xb94015824d038d 0x1b1c361866d05c6 0xb0c58482e49717) (w 0xaa414e822c9613 0x18440e98584853b 0x19b436242a98a96 0x20c174860d171b)))) (q (q (q (w 0x2e3e0ab86e30102 0x2cc25c8c1d316a5 0x21042fe4b938586 0xaf41794b958ef6) (w 0x2e662928a20972f 0x231648383c91189 0x23141e083c311a5 0x234e05f80fe918b)) (q (w 0xba25cdc60f0c89 0x1ab43614b9d833e 0x2e8612181c6973f 0x1b0a5d1c5331495) (w 0x15743234ba5892a 0x2ea632f82f0974f 0x2eae02e840d089d 0x2e225d6c1d105e9))) (q (q (w 0x18442c14baf8dd6 0xc341fe4bb18a96 0xeb436a4bb38782 0x2ed60288102875b) (w 0xd041db82270f51 0x2ee63838754976f 0x96c3694bbb8362 0x1bac4d34bbd84b2)) (q (w 0xba4160833a977f 0x20f42fd4bc185d6 0x2ea45de4bc38ee2 0x1df25d4c25904ae) (w 0xbc25e2c2950e4e 0x8d42fd4bc78756 0x2f1e15d8bc69793 0x2f2e160830d05c9))))) (q (q (q (q (w 0x2aba5e6c3d51711 0x95c17b4aaf833e 0x67c5e04bcf84b2 0x96c12b8b5297a3) (w 0x154064810497a7 0x1584415887097ab 0x160a5ebc54b0d0e 0x2f2a5ecc4a1094e)) (q (w 0x1cdc43a4bdb8706 0x2f7e1ca82f097bb 0x2f8618683831515 0x2f8e47d86f71209) (w 0x2f9624084870acd 0x2f9e3f080bf0e01 0x2fa6174866d0d85 0x2fae1cd86a30da9))) (q (q (w 0x2fb637486eb1221 0x2fb448a86f71279 0x2fbe243855e97db 0x52a5f8c4d708c1) (w 0x17cc35f436586ca 0x2fd6017800e97e7 0x8225fbc605038d 0x1541064bf98036)) (q (w 0x1ccc1064bfb8352 0x1b525ffc10517fb 0x11ec3844c01872a 0x30161d183f09807) (w 0x269a603c6a30da5 0x2622604c38d0c0a 0xa143b949898dd2 0x7b42c94c0b84f6)))) (q (q (q (w 0x1ba46044c0d8c4a 0xfc4521820a981f 0x30463cb82f69487 0x1ba460483cd0dbd) (w 0x72c1044c138d52 0x1cc43d983ec982b 0x2b1e5638104982f 0x1b12437c86f07e1)) (q (w 0xef45b14c198d5a 0x2d8e37882ab053e 0x16945c884a30b0d 0x8b260dc1d30a96) (w 0x1ab42cb859104de 0x1b1c36186050cd6 0x307e35686c0983b 0xc4c5458aa9038d))) (q (q (w 0x30863128598838f 0x822563cac707e1 0x181436047338e66 0x1c02611c22d14a2) (w 0x30965da88d317aa 0xbda613c7971075 0x1d824a8c10312a2 0x183c36b47038e06)) (q (w 0x1bcc1c78a009853 0x30b637389a69857 0xc1a54dc5c31535 0x9cc54e4c2f83ea) (w 0x65457e809515ea 0xaac14f822c812b 0xaae60a8306853f 0x38a54ecc090779)))))) (q (q (q (q (q (w 0x2e043604af5829a 0x1b8c0a74c098cda 0x253c17946e385d2 0x10245684c158f5e) (w 0x119420f846295a3 0x164413781f288cb 0x1cc45594c318b2e 0x290e0e98a428e63)) (q (w 0xb92559c7650a3d 0x9cc31a4b5f96be 0x2e965d28c2c9867 0x1b7261acc2705ed) (w 0x71a61bc62907ae 0x2ca261cc31316c2 0x9345584b2987a2 0x1aa45b08c390d82))) (q (q (w 0x1a5261cc3130dce 0xb8a61dc6730dda 0x19a43608b5f17ee 0x12c431b4bf78cca) (w 0xa061408c04987b 0x20b64168a1709cd 0x30161ce81d705e1 0xc0a61fc19f05cd)) (q (w 0x21ac3424c4183c2 0x3242744c43933a 0xbec2c94c45882a 0xbee33986c90b22) (w 0x1b72623c0dd05c9 0x14045124c498c6a 0x313633d8acc9897 0x19c2627c53d027d)))) (q (q (q (w 0xe9c62744e189c2 0x17fc35f4c4f82ea 0xf0c33d83c698a3 0x2dac14f8b2e878f) (w 0x2d8a592cb2506ee 0x2cf2629c6790c42 0x1bbc5194b3d807a 0x237c2d988e28ddf)) (q (w 0xffc3258bbe9467 0x192e566862916d6 0x2b321e3c6eb078d 0x1bdc5924c558dd6) (w 0x1b60368124964b 0x1a6262bc6f50d31 0x3ac0914c598de6 0x1b5a032c0650322))) (q (q (w 0x16b44704c5b8c22 0x2fdc5c24c5d91b6 0x317e5a3856e97ef 0x318637d87bb082d) (w 0x276336809d0dc9 0x1c22631c6750d2d 0x173c34b4c65881a 0x1fe620687f898cf)) (q (w 0x15b2634c3d11569 0x176c34b4c6b8a9e 0x15aa637c6ed18db 0x1d0a638c5c90a9e) (w 0x364007474384e6 0x31d60f88b0098e7 0xb0433b8b670925 0x31b63798c6c96cf))))) (q (q (q (q (w 0x31de2f3850d0d31 0x192a63cca2d15c9 0x1140fa464b953a 0x2c4022800e98f7) (w 0x1a5a63ec3050606 0x12b263fc6750b92 0x252c30a8423094a 0x12b64cb8582894b)) (q (w 0x25ce2ff897318d9 0x1004370826906e9 0xdd653f818f0792 0x2832640c6731711) (w 0x152c2d18c83881a 0x321e4a584f8990b 0x1912644c3b913f9 0x32245454c8b8982))) (q (q (w 0x32363e8844c9913 0x13b2647c14102bd 0xe2c5494ae195c2 0x324e14986449923) (w 0x32562a5859f0ac1 0x13aa639c0e118e5 0x2cac3424c978a26 0x26ee19089ba9657)) (q (w 0xbcc342894f10d1 0x31606280fe9933 0x279264dc0c712b5 0x280c16b4c9d8dea) (w 0x328631486e0993f 0x328e4a588690d0d 0x18b4652c42f0b21 0x26c0b64ca78cf2)))) (q (q (q (w 0x32a60dd82ea8137 0x188436d4cab864e 0x33c16b4cad8cf2 0xcb40c9811e995f) (w 0x32ce28086869963 0x32d60dd832105d5 0x1b02651cca309f1 0x32de30586a9070e)) (q (w 0x1b1265cc863100d 0xccc4ee4cbb8c12 0x32f63548c3693bb 0x55a65fc7f109d9) (w 0xcac1724cc182e2 0x217c3c082d69987 0x331e19282e4998b 0x33260c880750235))) (q (q (w 0x13ba640c6e71901 0x173c34a4ccb8a4a 0x172453e4ccd8cea 0x112c4a684f8999f) (w 0x334616f856c929b 0x19cc36d8c330dbd 0x277628489dc9867 0x334e033832d043d)) (q (w 0x4ea64cc65f1931 0xff2290c6ad0a42 0x14944be4cd58776 0x153c0f58b4299af) (w 0xad43ee4cd98866 0x33761c08cb499b7 0x1a1a66fc6a918a1 0x17fc60f4ce18b76))))))) (q (q (q (q (q (q (w 0x338e2a7856e983f 0xfaa64fcc9f09d9 0xe841794ce58742 0xd844a44ce7856a) (w 0x33ae2eb869a99d3 0x212a676c28f0c89 0x1a341724cef80f6 0x2aec080468d8cd2)) (q (w 0x33ce192869699e3 0x33d6354838f1671 0x32f267bc4cf0cb1 0x67c2b94cbd8dd2) (w 0x149462184e699f3 0x33ee18f869a9887 0x13e267ec1cb0415 0x7a410e4cff9656))) (q (q (w 0x3bc03481229a03 0x17fc37486be9a07 0x1b9c34c4d058d52 0x157c2928bf29a0f) (w 0x342e16887dc9a13 0xc02686c6f30d2d 0x21ac6594d0f8786 0x344e0f483069a23)) (q (w 0x33ea68ac5cf1a19 0x345e28486770bc2 0x165c2c984b50869 0x6ec06b82e69a33) (w 0x347603d81229a37 0xb92677ccef0241 0x6ec52c4d1f861e 0x1cc10e4a59861e)))) (q (q (q (w 0x32c4ab4d218bb2 0x2e4e1e78b929a47 0xb8a692c2690c6d 0x26d2693c1bb0586) (w 0xa6c10f49b5852e 0x19f41814d2983ca 0x2b5e33a8ad69a57 0x1642696c02d083d)) (q (w 0x7f42254d2f8cf2 0x11ba698cae5084a 0x1662699c4870a26 0x275269ac6210cf2) (w 0x23aa69bc3ab0762 0x31c06588b313f2 0x34ee01781c49a73 0x34f62b6856b0492))) (q (q (w 0x17fc4e686bf0cd6 0xe3c4594d3f8de6 0x350e2a788609a83 0x1b1a5abc4d116ad) (w 0x30626a2c3890dee 0xf6a60cc22d06fa 0x24d26a3c0c301a2 0x31326a4c5ad0b7e)) (q (w 0xd4c1164c4d879a 0x1b0c35f82511a97 0xbac0a684069a9b 0x3160b980c49a9f) (w 0x5ce0158021042d 0x274a6a8c82505ad 0x2cac27b4d5381be 0x47c03b850a9657))))) (q (q (q (q (w 0x17346a14d558236 0x19ac1c486c09a87 0x1d445d681ae9aaf 0x2eb63b9876f0e0e) (w 0x356613a84bd0c69 0x252c17a803909f1 0x356e43a88690f2e 0x2f7607f8bdd0d0d)) (q (w 0x3fa1adc35b16c9 0x9140b94b65982e 0x15c1468ac682e7 0x27b41ca8b76958f) (w 0xc3c06f89f493db 0x6e4010821c982f 0x357e13382189abb 0x35860f380b701e9))) (q (q (w 0x344258ac1ed1629 0x21a46594d11933a 0x29ee53d84f69ac7 0x10026b2c1bf156d) (w 0x19e45664d678326 0x20d42c24d698c42 0x35ae248841c906b 0x15ba6b6c6790dbd)) (q (w 0x7946104d6f88a6 0x33560c98cd49843 0xdce19083731a4d 0x35c607780670235) (w 0xbea67bc62719ed 0xc7434d4d738c42 0x14945614d758cee 0x28861b08a209587)))) (q (q (q (w 0x35de24c82530c19 0x47c08d807b0a15 0x35ee5058a809af3 0x20ea67dc67719f5) (w 0x268c3b14d7d8f16 0x359e1968d669347 0x2cc258ac67d1629 0x1bb46334d7f858e)) (q (w 0x319e2048c708ddb 0x35ca6c0ca0309d5 0xcc462b4d738b9e 0x36161b08b989b07) (w 0x31326c3c02f0839 0x362e3028d898c42 0x1a2a53ac31714e9 0x34b2345c2d513ce))) (q (q (w 0xc4c5b349e7891e 0x32de3758cb696cf 0x341a696c6e91ad1 0x19e43764d078ce6) (w 0x27d618789f48ddb 0x2d4a5acc5a116b1 0x19f45944d698b42 0x25ce37989729653)) (q (w 0x34a267ac6e919e9 0x175456b4d298ba6 0x346e1938d1a95af 0x35c2610c5d31841) (w 0x16ac1544d718636 0x2ec62cf8bb08553 0x2e925ebc5a117ad 0x5ec1404ba58d52)))))) (q (q (q (q (q (w 0xa06375880882f7 0x2eaa404c4ff1031 0x19ec60948198b7a 0x2a763788a9c9757) (w 0x2b1a609c4ff16b5 0xe046a74ac78306 0x129629c84a49a9f 0x1662325c6f10c95)) (q (w 0x31ba2cac5950cce 0xb1468d45998ce6 0x2e462d28b908de3 0x20625d2c6e71749) (w 0x11f460148198a0a 0x31be2808cfe9807 0x129267fc5db1a7d 0xb423244a58986))) (q (q (w 0x16ec4964d1b88c6 0x1ac0074d3f8b5e 0x363e0d98be09b1b 0x2bd6004800d15e9) (w 0x3172531c54b14c5 0x342c2764b37966e 0x1b1c6bb815698bb 0xad43cb82f49a17)) (q (w 0x1c0c1034d7783a6 0x16945e982610e07 0xbd26c8cb9103a6 0x74c15a8761129e) (w 0x120c31e8bc89b27 0x35dc41785630ac2 0x1c9c41e8d93040e 0x36442a581d30b4a)))) (q (q (q (w 0x1c9e5c881a7056a 0x2f0a3efc6a50fbd 0x8d439387df0906 0x20bc2b185610c7a) (w 0x81c5c88c1b1aee 0x18f62a581d30b4a 0x211c3b785f70c39 0x20f63cc885e8fbf)) (q (w 0x139a6bbc1ad05b1 0x296e27f840d14b6 0x364633b831d0d2d 0xd842758a0305b9) (w 0x364e35f86c10a4a 0x3656355852d13f1 0x194a6cbc5e91a19 0x2c2c5724d9988b2))) (q (q (w 0x20ac69885629b37 0x1fc43fb8a2d0fae 0x34c62a584ff1502 0x361a248c4910d8d) (w 0x15ac6cec56d091e 0x36424b9c5ff12e6 0x19ec5e64d9f8bd2 0x25764ae80fe979b)) (q (w 0x1b4438386170ee5 0xb6432f82b9056e 0x28da6d0c5f70aba 0xd0c1784da381be) (w 0x10942c14da58682 0x24945c888dc8b07 0x152c2c14da791fe 0x1aa43758d6c9b53))))) (q (q (q (q (w 0x36b621384f89b57 0x239a623c327188d 0x240724daf8b76 0x10a45264db1801a) (w 0x1ddc40a853e9b67 0x36de21284f89b6b 0x4ea6dcc5f50abd 0x4ee0b6816f0316)) (q (w 0x187a0b7c2bd05e9 0x1cac0694dbb84be 0xc9c6bc40d38df6 0x13cc24f844c8e57) (w 0x8c40d84dbd8846 0x32c05f8bba9b7f 0x82408082310192 0x2eee02e85050416))) (q (q (w 0x2472036c0df00d9 0x2b26564892f0b72 0x24926e0c62f0b29 0x39c0074dc38a96) (w 0x1b9c5254dc581d6 0xf0418a83009b8f 0x1e2c414881c9b93 0x32c343887510d6)) (q (w 0x8d45ca45078a0e 0x347a11ac63f0c8a 0x30541f54d1f8582 0x352a60ac3a1056a) (w 0x5440a98271049e 0x1b5a0a8c169137a 0x17dc4ea412b8256 0x9c62b185610906)))) (q (q (q (w 0x1b4635085350da1 0x1b4a6a5c53709ed 0x1f3c2164c999932 0xdc0648dcb87b6) (w 0x3736469810301fe 0x1bfc064841309d9 0xe421687c70eee 0x37340ad82f7172e)) (q (w 0x1cdc4ce894b09f2 0x21ac43485370f2e 0x37366598b2d10ea 0x373e29a853913a9) (w 0x3746432860b0d7d 0x151a6e9c1790205 0x79c10f4dd58a3a 0x19d44814dd780ce))) (q (q (w 0x367a6eccd750d36 0x1d740ee4ddb8de6 0x2cec49a4ddd8e0e 0x2cee2f485d70bda) (w 0x164a6efc31f15ad 0x37862a781e90b9a 0x378e2f6807b0441 0x298c2b084830bf5)) (q (w 0x20d26f2c1a70a96 0x379e2a586110b3e 0x6ba6f4c6fb0e2d 0x19cc4834bb99772) (w 0x76a6f5cd910d2e 0x371a3adc76f0eb6 0x14e436b4ded8ce6 0x320e2a58c829bdf))))))))) (q (q (q (q (q (q (q (q (w 0x37c633986751271 0x194a6f9c0c712b9 0x11da6fac60309a6 0x37e62978df78a5a) (w 0x16126fdc51d08ed 0x28b417a8dfd8cc2 0x123c2484dff8f2e 0x1b1c35585308923)) (q (w 0x8c10c4e018d82 0x19b435f4023843e 0x19a42ec85929c07 0x9440ab4e058cde) (w 0x2a3c2ca425184a6 0x382628184f69c0f 0xb5416b801b1771 0x13b416985669773))) (q (q (w 0x1a04435899d1052 0x1e622b3c40d0b72 0x382e21284271a8e 0x1a2a706c17912b9) (w 0x2a2a345c5b90356 0x96c30d4e0f861e 0x29b60f08a6c9c23 0xc7433b8301060a)) (q (w 0xc0453688769c27 0x37c1888b4c90ef 0x2d361e686e494db 0x2932657c36b195d) (w 0x19f46894e158816 0x385e33b8c589a27 0x10d270cc67d1bc1 0x171c2c9403f807e)))) (q (q (q (w 0x1f843e2842c9c37 0x33842c688749c3b 0x387e0e98a608b1b 0x2892710c1d305ed) (w 0x1cdc0804e238196 0x389e33085829c4b 0x1c9a714c1d30415 0x387c16a83ab047e)) (q (w 0x28b44a789ff056a 0x1d8c41485610ec2 0x1c9e2d2854b034e 0x31ee1818c7b0609) (w 0xb5a715c727040d 0x108427a4acf959e 0x166e33e859b09eb 0x31ba579c1cb15e5))) (q (q (w 0x67c2b64e2d8842 0x15b469d856a9c5f 0x38ce06d811a9c63 0x13d262ac67918a9) (w 0x7ca71acd2f0a66 0x14a43f04e37808a 0x38e638080d30a4e 0x38ee18d80ed0601)) (q (w 0x10da561cac30d89 0x17dc3ad4e3d808e 0x8dc11f85608eb7 0x26164c283ea9c7f) (w 0x16940e981a71c55 0x1866f480609c57 0x38826f4c42b09f1 0xfc2720c8750f2e))))) (q (q (q (q (w 0x19a41714e4382e2 0x391e52782069c8b 0x74c1d08c1110e9 0x392e1cd83ea9c93) (w 0x2d4a726c5b11a61 0x393e53488319062 0x29c2728c19f0431 0x67c16e4e538396)) (q (w 0x395e0e98c129cab 0x141628280cb170d 0x2a962af8aa50891 0x2bfa72cca2d0551) (w 0xe845214e5b9492 0x26a64d483ea9487 0x161a72ec19f0ae1 0x10542b14e5f949e))) (q (q (w 0x10ac5ac41a98352 0x14e42374e6183aa 0x39961cd8c069cc7 0x399e2fa8c030c8d) (w 0x28aa734c05d089d 0xdc27c4e6b8812 0x39be01c83da9cdb 0x191a1a5c34b0261)) (q (w 0xe6c3b94e7188fa 0x18442c44e73874a 0x8340d08e729ceb 0x39de146805b07d6) (w 0x4726aac0ed1aa9 0x19742c2411d8a16 0x47273cc61115fe 0x1bc719411d809a)))) (q (q (q (w 0x1a2643686889c67 0x117a436c1d10e0d 0x14aa73dc4090982 0x1dca73ec7711016) (w 0x1440804e7f8346 0x3a0e01c820a9d03 0x1912742c42d006e 0x39ca743c4a7093e)) (q (w 0x2f72744c68306da 0x50c1f54e8b82f2 0x14aa746cb770287 0x8dc3414e8f88da) (w 0x82c10380fb0362 0x3a4e63084e69d23 0x2654320847f1a66 0xf6c3aa8e910b02))) (q (q (w 0x13e4743842b0e0e 0x21d43b485011c12 0x21a44a5886b133a 0x215c14780bf0192) (w 0xf6a4caccb310e2 0x144c2734e959bd2 0x3a5e3e1846f082e 0x37ba74cc42b18dd)) (q (w 0xd0c1f54e9b9ce6 0x157a74ec2bf0692 0x1f8420884e71a66 0x382427c84a10a32) (w 0x21ac414899d0a02 0x217c65988691296 0x3a5438387011d3a 0x252c43a87b70a02)))))) (q (q (q (q (q (w 0x2fc0648cb310d2 0x139a74fc54b1d32 0x24aa5f7c41117de 0x128c30e4ea19756) (w 0x2f5c0fd8b5316b2 0x2f4c421884f1792 0x11bc29a8bea8947 0x7ec5a986190ee6)) (q (w 0x210c2518bc917ae 0x9ec1428e950e0e 0x145442f41fb9cc2 0x325c2508e7c8947) (w 0x12044a58e0909f2 0x21ac4ce84ed09d6 0x2d6665988690a02 0x2f725e4cbd909ed))) (q (q (w 0x14045ac8bd382fe 0x2f660c1806296b3 0x252c3808bc90fc1 0x204c2954bc9945a) (w 0x3a8e643886897d7 0x292a752c50f08c5 0x402753c6210cf2 0x3a8447f4ea9809a)) (q (w 0x10847548ea49d43 0x1c6c0314ea981f2 0xa3c0fd4eab88de 0x14042a58bef1d3e) (w 0x21ac414899d059a 0x21a44b08a2d1296 0x2d6405f80c91966 0x13e40288e8283f7)))) (q (q (q (w 0x12847424e8387b6 0x3a0c3e78e0909f2 0x252c43a87690a02 0x2fc0648cb310d2) (w 0x11bc2898b689d3f 0x2a046018a410846 0x3a0c74f8819081a 0x267443a87690a02)) (q (w 0x1f64434894b10d6 0x2fc0648cb310e6 0x3ab67088c069483 0x1dbc757ce730a72) (w 0x213c59685331d42 0x25841ed87010e0e 0x2fc0648cb310d2 0x3ac613d82850c72))) (q (q (w 0x211e4238ead0edd 0x38445f7865d0da5 0x20a44ce884f08de 0x3846434896110d6) (w 0x21143308bef0eed 0x301c351861b06a2 0x384439f8775025e 0x25844358829133a)) (q (w 0xf9c750853510d2 0x40c29984a107ca 0x14470484f91ba6 0x21d439b85011d62) (w 0x31c65988691296 0x9ec1428639017e 0x205c29f43519482 0x300c2898be69483))))) (q (q (q (q (w 0x267440c8a81084e 0x32443987d910d6 0xe3c5e848198942 0x14401c88bd0412) (w 0x206474f8dcb051e 0x140433f84f90942 0x21d43b483e101f2 0x2f465988691296)) (q (w 0x31c59680bf0192 0x23745ac81fb06a2 0xd4620884e683f7 0x2d660e9816f1499) (w 0x103420a8e6d1c3a 0x13b40808c970902 0x21d439b879709d6 0x13e4250886b133a))) (q (q (w 0x21a44a58e090a02 0x68c5eb4bd19966 0xe741d087df0ede 0x39045c88701072e) (w 0x1f7e4348a2d1cc2 0x32425088191b95 0xf941054819817e 0x2ed40e8805105ee)) (q (w 0x32405f87df1032 0x1da439b879717a2 0x140427c84a110ea 0x32cc434894b1c12) (w 0x35020fdc1fb11ba 0x2f6c47f47df8706 0xd261a482be97cf 0x824106825703bd)))) (q (q (q (w 0x2f8401580e29807 0x4f447f8d4197b6 0x1dc4405890b0a56 0x2f2405584f90942) (w 0x7ec07c84eb192e 0x28b47308b2d1296 0x152c5f781a910d2 0x32cc435899d1052)) (q (w 0x2f2c47f4bc98a02 0x2f406387df1216 0x1dc25e4c1fb1792 0x14ac751880b0942) (w 0x13ac2768481192e 0xf6a708c86b133a 0x142164e9f9d02 0x1ddc74f87c709f2))) (q (q (w 0x128427c4ea188de 0x21d439b8ea11d47 0x120464b88691296 0x13b420a840d09d6) (w 0x1404659886b133a 0x3ab601c82089d43 0x13e2758c05109f2 0x21d43b48eb11032)) (q (w 0x2f02759c8691296 0x2f407c867f0fbe 0x3a84759819f018e 0x32cc5968bc903f6) (w 0x3a8405e8be70a02 0xeda3efcb2d1792 0x11bc15d87a51a96 0xbd437f82610d9e))))))) (q (q (q (q (q (q (w 0x39045c88e9517de 0x1e5c2a581d31cc2 0x21ac414899d10ea 0x140427c84a1145a) (w 0x32cc434894b1c12 0x2f065e880bf0192 0x1ca46e787a5076d 0x68c6e6825917de)) (q (w 0xbdc33082bb0416 0x356c0288eb1084e 0x1e5c5e0881903a2 0x20a44ce88750ed2) (w 0x13e42508bd110d6 0x21a44a58e090a02 0x23740fd87df1966 0xd2e1a5872483f7))) (q (q (w 0x2e5c15e817d02ee 0x1cfc38d83db00c6 0x103420a8e6d08de 0x255c0808c970902) (w 0x13e425084eb09da 0x36aa0bbce090a02 0x89415f43c98792 0x72c2cb42258362)) (q (w 0x82c11181de8fbf 0x77e6018dbf0362 0x20661c18bb31191 0x128402e80550f79) (w 0x325c24084f90202 0x7ec28084eb09da 0x21ac4ce88750e6e 0x2cb465988691296)))) (q (q (q (w 0x2f060c788c89767 0x3a0c1ed8dbf1d61 0x16043694bc98eae 0xf941048bd18d46) (w 0x36ae3aa8dbf1816 0x217c11b86cd07d5 0x83474e857f0362 0x372c3aa8dab0416)) (q (w 0x36ae25089610e0e 0xf941478751108d 0x3a14118827b1b7e 0x40c6d5842b1d62) (w 0x1f3c27c84a112c2 0x217a423c94b1792 0x301c1f6857d0686 0xa146058e730d46))) (q (q (w 0x15fc42f457d92c2 0x2ddc7488e9d0d9a 0x1c1c6e587550afa 0x15f6423805101f6) (w 0x1cdc3db853f1216 0x11bc23e8e691036 0x1da406480bf1792 0x128416681fb10ea)) (q (w 0x144c434894b09f2 0x1f645d984e5165a 0x211e2808cb310e6 0x392417b81d11b95) (w 0x11f4734890b0742 0x139443987d90f2e 0x1284289853f108e 0x2f2440d8b2d09f2))))) (q (q (q (q (w 0x252c5d980c9017e 0x32cc43a876910d2 0x14ac28082cd03f6 0x2fc5e48813018e) (w 0x21a44a58bb30192 0x7ec65988750ed2 0x2cb42898501059a 0xfb41a2815c908f)) (q (w 0x9ec605808f0732 0x15fc353885e811f 0x2ddc7488e9d0682 0x372c3aa808f0d06) (w 0x14402b87210e0e 0x242c0bc8dd3184a 0x1edc237847d1cd2 0x21cc3ec87450e6e))) (q (q (w 0x32405f8bc909f2 0x21d43b488691296 0x139428082cd1966 0x1747108dca811f) (w 0x5e46e9839f176a 0x211c29e808f1216 0x128439b87970a26 0x32405f8b2d09f2)) (q (w 0x21d4434894b1766 0x23e28081fb1966 0x1c1c3ac875503bd 0x17421284270dfe) (w 0x57629f846b1d2e 0x14d4237840b0af9 0x13e425087370f6e 0x32405f894b1792)))) (q (q (q (w 0x32cc43488750ed2 0x21ac4ce815d0a02 0x2f2440d84f90942 0x21a44a580c9017e) (w 0x140465988750ed2 0x11bc2058dca82bb 0xe8472482f703a2 0x128443a87970a6a)) (q (w 0x21a44a5850109f2 0x30fc10643419966 0x217c15982bb1816 0x109421387990e0e) (w 0x11ac28c8e9700ba 0xbb419d83410a7e 0x3e433f890b02ba 0x2cb427c84a1017a))) (q (q (w 0x32405f8bc91036 0x1da4434894b1766 0x139c16681fb10ea 0x32cc435899d011e) (w 0x36fc742415d8a02 0x1bec3a9842b1d62 0x2f243e7879d0f42 0x15f62ee8ea4868b)) (q (w 0x24ac2be8bab11f9 0x3e433f89271246 0x139c02684090842 0x372c4ca886b133a) (w 0x21a44a584f900a2 0x17416680bf0192 0x32cc43a87371ba6 0x74c565457d8a02)))))) (q (q (q (q (q (w 0x1740288dcb0afa 0x57429e890b1ba6 0x1cdc3cb81fb011e 0x2fc064853310ea) (w 0x140427c84a11766 0x2cb465988691296 0x356c5578eb0811f 0x21a44a588750ed2)) (q (w 0xbd43678dfc82bb 0x5746e581d305ee 0x1e5c2becbe70706 0x1284289853f145a) (w 0x252c5e4881b09f2 0x32cc43a876910d2 0x2faa353c501059a 0x144c3538e6908fa))) (q (q (w 0x2f443987d909ca 0x32405f8bc9018e 0x21d43b488691296 0x1a9e28082cd1966) (w 0x105c235857d0a7d 0x13e42508a2d0f2e 0x252c5e4881b0f86 0xb3443a876910d2)) (q (w 0x32cc435899d09ce 0x14d4237457d8a02 0x83411c80a28ea7 0x217c15d8773050e) (w 0x2443a9853f0a32 0x1d540c481df039a 0x2eec38f87490eb2 0x40c3cc86ff0e0e)))) (q (q (q (w 0x1094205843b084e 0x1a9c273857d00ba 0x21ac4ce87230e6e 0x13e425080c7017a) (w 0x32405f8bc91036 0x21d43b488691296 0xf8428082cd1966 0x6264c589068147)) (q (w 0x67c30e8289040d 0x19843b982e90b0a 0xbd41d783a90566 0x373438381d31c42) (w 0xe0c5e5818902ba 0x2f244278a2d0f2e 0x140416688750ed2 0x149465988691296))) (q (q (w 0x1c0423e87e082bb 0x13940ae84271cd2 0x32405e88730fb2 0x14046a584f9017e) (w 0x57665988691296 0x8e61048dbf0415 0xe0c1b78b9d0ed5 0x1dcc2c2861d0512)) (q (w 0xebc1d482b30cc2 0x74c710870705ea 0x12145f38dcd0856 0x1e5c20b83450906) (w 0x213c3e184f9145a 0x1da4434894b1792 0x139c1f082cd10ea 0x1404659886b133a))))) (q (q (q (q (w 0xebe205846e868b 0x352c0ae84e7068a 0x21ac4ce80a30a7a 0x13e425080c7017a) (w 0x252c06480bf1792 0x32cc43a876910d2 0x2402051c501059a 0x9841db415d97b6)) (q (w 0x2ecc051808e868b 0x23e46e81fb165a 0x28e00b843f18c1 0x128400b843f0f79) (w 0x325c0fdc4f90202 0x13ac27684811c12 0x15f65278a6a890b 0xb72353ce8916ed))) (q (q (w 0x32c477474986d6 0x1dae2c08c028ea7 0x120464b894b03f5 0x3a1a3d0c4eb09da) (w 0x210c23785fb04fe 0x38fc74f87070ee6 0x2ab416e82b9056e 0x23bc28381a70aae)) (q (w 0x21c442b88290f16 0x13b42408c971d02 0x21ac4ce87a109d6 0x32cc43488750e6e) (w 0x1d4c596808f0a02 0x154080408f811e 0x1cdc280808f0192 0x1daa047ccb310ea)))) (q (q (q (w 0x82423782350ebe 0xda40d582dc8a0f 0x1dae01b8bd88357 0xdc031817d1c21) (w 0x1c6c27c810117ba 0x21d439b853908de 0x13ac24088691296 0x13b42068415192e)) (q (w 0x32cc435899d0196 0x23c46e47a18a02 0x2322423c8a10f9f 0x35c007499594ae) (w 0x2df2557c1f114af 0x22dc50e80dd0702 0x283a5bbc3e10646 0x23fa5d9c0dd0622))) (q (q (w 0x7c1044995932a 0x28c21281d318c2 0x103c2118a4c8147 0xe0c37b89cc976b) (w 0x132a5ddc923124e 0x8342838bc98522 0x2eee5dd88ee8a0f 0x2f2e0c483091255)) (q (w 0x23e447483171a1d 0x262c4954bcb9796 0x153c5a14bd991de 0x2ecc48345cb8b96) (w 0x27e445c4b439182 0x2fae35486e919be 0x24bc48e85cb1269 0x1a7c60083048b97)))))))) (q (q (q (q (q (q (q (w 0xefc1164c018cca 0x30fe1828c258772 0x33429385291499 0x2fe60098bf89a1f) (w 0x352e009801b0419 0x36ae1c78989124d 0x22aa6fec6791249 0x9f43b74b439686)) (q (w 0x6841b482dc84fb 0xeb635183ac9c7f 0x2ed470586a110bd 0x3906061840d0816) (w 0x207416e823f0bf5 0x3614410423f834e 0x300a6c2c4e7103e 0x182741c43f084a))) (q (q (w 0x8f4052c20d014a 0x68416a823d8466 0xec41d5876f0122 0x11a423d8dcb1c3e) (w 0x351c3e18e41082e 0x30c06887010e42 0x6844a947c3856a 0x226a720c1a7056a)) (q (w 0x190a744c89917b6 0x3a4613f820b04be 0x1dc43df8423082d 0x1204295880b101e) (w 0x202e2a6885e8f7f 0x3a76458838911f5 0x9fe144827f0edd 0x9f22fec4870bf9)))) (q (q (q (w 0x17742b9427d850e 0xd8c72342878bfe 0xf0c4854e4786d2 0x95c03082089d3f) (w 0x95e380876f04fa 0x3a864858be711dd 0x2d841724eb1817a 0x3ad618882c11d67)) (q (w 0xa52747c4691d1d 0x3ade26482958142 0x2f2675b8bc90c7d 0x3ade5278257040d) (w 0x12045da854d0945 0x270427584ed034e 0x128e21282b50a02 0x3ae653081fd089d))) (q (q (w 0x3aee10381cd0edd 0x13ac276848118c1 0x3afe0e982f49d7b 0x3a4e2348e8f1d25) (w 0x1454760c3470fc9 0x3440d289c09d87 0xd8c6058eba9d8b 0x3aee15a82d506d2)) (q (w 0x3ae2763c1fd14c1 0x14ac3f2847d069a 0x33c40984e50a2a 0x298412c820a8a2b) (w 0x11bc3528bad039a 0x1454273843f0816 0x145621182b50342 0x139c119843f0419))))) (q (q (q (q (w 0xb541a38ec306e2 0x145606782b50a2a 0x217a1d7c3af09cd 0x1e7c15a8e0b0a2a) (w 0xf6c4098e928a2b 0x1e7e03f8bc88d4b 0x8ce1198da504ad 0x18fc05282010529)) (q (w 0xa561a3885f0aae 0x14945e4cbd91215 0x372c30e8b9097b3 0x217a749c3db109e) (w 0x244275cc2f1069a 0x244266fc90d19be 0x23d2484c909050e 0x3b0e47c88f11a0a))) (q (q (w 0x24522e5cbeb0b95 0x2fb476189e519be 0x24f40cc8a7497d7 0x29d645588c1120e) (w 0x182c33d83cd1711 0x1aa462886bf120a 0x3b0e374892699bf 0x14cc764c92319be)) (q (w 0xadc6054ecb8a4a 0x267476584ea9d9b 0x3b3e2808cb310d6 0x24bc46586e91799) (w 0xdf465d4ed19202 0x12f46ac862f08ee 0x5a40b686e5026e 0x22f433d83d50316)))) (q (q (q (w 0x1ba44538905119e 0x32ee3548ed119be 0x229c48280ed119d 0x3b4465d8cdf0dd2) (w 0xd8472a89909977 0x24aa72ac5ff139a 0x337c4914ecf9d9e 0x102c2138bb49da3)) (q (w 0x292c1a989d69da7 0x15ac124866716f2 0x2ce42ff85dd050e 0x3b4c27c49d78d52) (w 0x3b56061853716f3 0x217c3ac82d11d05 0x382c21385190dfe 0x275c48b84f91da6))) (q (q (w 0x30c068894b0a66 0x3b0c49189270812 0x1da42808ecb09ce 0x21a4435899d10ea) (w 0x24ac5968ecf1966 0x21043f48e8e9d97 0x2f942fd8bc306d6 0x207464b8e3f05ba)) (q (w 0x23222fdc1a709d6 0x3ab2420c8ff179a 0x351c5e1c4f9006e 0x210429d853708de) (w 0x3ab60d385330822 0x3ab4414899d1b09 0x1da443585011d86 0x32cc434894b10ea)))))) (q (q (q (q (q (w 0x267441485fb1b0b 0x32cc43a878b10d6 0x3b2c4958501165a 0x32bc76683ea9d5b) (w 0x39cc407852b06d6 0x1204765c77b0ef2 0x3b3627584ed1c7e 0x11341698e770999)) (q (w 0x1fac76980531786 0x1dec3bb87bd1a8e 0x133606180d108de 0xfac1f6828d0309) (w 0x6160d082d31ce6 0xdf423b83d10135 0x3b40a886c5026e 0x464155409b8316))) (q (q (w 0x133c230845d009a 0x108404d852d08ee 0x199c335866f09f2 0x1774143856b033e) (w 0x232448b80ed0bfe 0x228447f8923116e 0x102423c840b0233 0x33c05e84cd02a3)) (q (w 0x10e408e844e850f 0x7141c88b10823b 0x245c2ee841b0ada 0x26c335811d0232) (w 0x232407685ff0316 0x19fc47f8923116e 0xb3459685330f9e 0x21a44a588750ed2)))) (q (q (q (w 0x139c29288730fb2 0x1404659886b133a 0x39f423c847d1142 0x1da4299828709ce) (w 0x21cc3ec88691296 0x3b3406780bd0a7a 0x3ab459685350a72 0x1edc3c5886b133a)) (q (w 0x14043e78cb310ea 0x2f941a8409b924e 0x30c1ed811988de 0x69c2fd8bc301a2) (w 0x3ab429a85390136 0x1e2c3b48b2d0a02 0x21ac414899d10ea 0x26e65988691296))) (q (q (w 0x2fb408ece551245 0x337c49e42878812 0x13b42928287125e 0xa1e5f6853309d6) (w 0x2e244d3867b1d39 0x248c4628a750bfe 0x275c53a42ab9216 0x3b54491890b122e)) (q (w 0x102406785330556 0x29d448a42ab97da 0x139c2928ed086a3 0xd4429989270556) (w 0x252c1438bed019e 0xaae37b890a850f 0x14942048927023a 0x351208ec4eb09da))))) (q (q (q (q (w 0x248c48588b70bfe 0x11e65bc87bc88bb 0x139c0a880c301a2 0x33c05e845d0a4a) (w 0x14d429c811d124e 0x252c29982870a7a 0x8fc380883e823b 0xb645f284150572)) (q (w 0x5460d384eb09da 0x33c5f68d8506a1 0x252c0d38bc302a2 0x21a43b4809b023a) (w 0x21ac4ce8829165a 0x1f3c65988750f16 0x14e408c42878a02 0x5446a382870a6a))) (q (q (w 0x26c08e81a71786 0x1da459687cf0a02 0x20a44ce88750f16 0x32cc434894b10d6) (w 0x14fc0ad83ea8137 0x39f4765836b10f2 0x38fc2408777102a 0x3a1c27584ed192e)) (q (w 0x120c3234119851e 0x5463de811d88f6 0x14dc0688e871daa 0x39f42438e70850f) (w 0x14dc14384e706a3 0x24aa143c0cf1d0e 0xdf44e2445d9082 0x183c6ac862f0c82)))) (q (q (q (w 0x3b40c586e502da 0x232435483d50cf6 0x228449588ff116e 0x11da266c0cf0c72) (w 0x14bc372816d097a 0xf5433d80ed0316 0x24ac47f88b71192 0x117426686b31142)) (q (w 0x33c14785330a22 0x205408e8776899b 0xa3c74384cd0a7e 0x3a1c2898350899b) (w 0xd4426684e686a3 0x33c147894b050e 0x2e541b483ea899b 0x33b432386cf0906))) (q (q (w 0x2f0a2fdc28f1d0e 0x1dec3a58d47030a 0x17ec23d86b388de 0xd4426684e70a6a) (w 0x3a1c08c80cf050e 0x2cb43e78501051e 0x21d43c587690f6e 0x21a44a5886b133a)) (q (w 0x26c659887110ae 0x19ec1e18bae8233 0x17ee480890d099b 0x24aa167c2cf10bd) (w 0x2e223a5c90b0dd6 0x24ac47f867b1d3e 0x46459685330e96 0x2106029844c907f))))))) (q (q (q (q (q (q (w 0x1fb4182860b1719 0x9b40fa8b6b0cfa 0x3b4180816d0086 0x23244b583170782) (w 0x242c45088ff1246 0x1f3c28084eb0a4a 0x32cc435899d0a66 0x20fc596853d0232)) (q (w 0x14d44a584788087 0x9b606180d10a72 0xc5c4648d551121 0x11e614888ff12d6) (w 0x9b423d84830c8e 0xd42136c0bd0a7a 0x228413684e708f2 0x10c05e80cf1216))) (q (q (w 0x26743e785010cfe 0x21c442b886910d6 0x2cb429e81191966 0xf6a021c09b107e) (w 0xb6420a8d330572 0x69c27584ed103a 0xadc75b41199d46 0x146442f85f704db)) (q (w 0x372c237854b17ae 0x103420884f90942 0x4646a380c301a2 0x1e2c435899d1052) (w 0x21a44a581a71786 0x140465988750ed2 0x2f94289852a88f3 0x204c23c84e7107f)))) (q (q (q (w 0x2f0c08c80cf1a8e 0x140404d8043034e 0x1e2c3b48b2d0f9e 0x21ac414899d10ea) (w 0x10e65988691296 0x153204dc7bf09f1 0x73442f84a70b12 0x2eb43f184a308de)) (q (w 0x1c1c75e83db1c82 0xd9c0a08725000e 0x3b14516879710e6 0xb5c64b8d5b10d2) (w 0x13ac2768481056a 0x684435899d0a02 0x32cc43a878b1382 0x13ac2768c970136))) (q (q (w 0x3b144a5886b133a 0x32cc43488750f16 0x3b1c22641198a02 0x128424f86a5072e) (w 0x146440d853f0fca 0x3afc3cc885f030a 0x1e5c3db88591d76 0x1f64435899d0ed2)) (q (w 0x351c067886910e6 0x1bec3a387010e0e 0xad46ad81190186 0x21d43c58ec50a02) (w 0x74c6e541859966 0x13e423cc2f506cf 0x30c15a853b1daa 0x1624130861c8947))))) (q (q (q (q (w 0x382c2a681d31c3e 0x11ac28c8e9710be 0x213c15a8a2d08da 0x217c1a687e484c3) (w 0x28b453085890f32 0x3b0442f434d856a 0x74c0fe879905aa 0x129c352844d069a)) (q (w 0xad429f84a1093e 0x15bc499434d9036 0xb540cf874b0dc2 0x183c30983b71b4a) (w 0x387c2f88589072a 0x15242a6857503a6 0x217c31c84391c16 0x11ac28c82611d2e))) (q (q (w 0x28b4299834d08da 0x1ea43838d47019e 0x128c20480c3000e 0x1db2130c94b056a) (w 0xb4c4a983ab0d46 0x16221a6c2b50342 0x11360e98e1f0d9e 0xdc411180910479)) (q (w 0x11343cc885f068e 0x102c23d834d05aa 0x14d429c812f08de 0x128c0c382610f86) (w 0x33c15a8a2d1296 0x1bec3ce87471a8e 0x1bfc38f80070e7a 0x14541b3412f8186)))) (q (q (q (w 0xad44a584f905ea 0x88e06187011a8e 0xbcc0e986cd1079 0x3a3c111826185ea) (w 0x19fc0c2812f09ce 0x267439187690f2e 0x21a443987d910d6 0x4646a38813019e)) (q (w 0x21d43c58ec5165a 0x140465982b51ab6 0x243208cc7cf0086 0x8043cf412f9212) (w 0x132411e807f014a 0x29637d877d0e3a 0x6163548dfd0dbd 0x18fc26582910c81))) (q (q (w 0x7346dd8091014a 0x28b415a81a70c7a 0x103420886ff0e3e 0x24637d8747030e) (w 0x2960d3823314d1 0x146442f85570121 0x104442787ef08de 0x24615a840d014a)) (q (w 0x8f403f829506e1 0x24424f84a9094e 0x128c0c380a5039a 0xad44a5840d0822) (w 0x1c746a380cf034e 0x1bec3ce877d0e8e 0x14d4731407f8186 0x20fc273841100fe)))))) (q (q (q (q (q (w 0x351c40980cf034e 0x30c38387011d76 0x4640d389c105aa 0x10c15a8ec51ab6) (w 0x21a459687cf0a02 0x1c8c3c587690f2e 0x21ac414899d10ea 0x10e659887110ae)) (q (w 0x19e42a786211c35 0x19ec1e186de80ff 0x351c751846e8123 0x109c029844a814b) (w 0x61e0e985888233 0x13e46db843f03bd 0x13e2111c41703bf 0x252c0ba853f17a2))) (q (q (w 0x28dc518423392c2 0x23ec44e89150622 0xc5c599423d91d6 0xa540c488e8852b) (w 0x8f44508bcb1476 0x141c5dd890a8313 0x8cc27c87770fd6 0x14944a5852b0296)) (q (w 0x1de44078777102a 0x8243bd875d1806 0xafc1a4834f0686 0x7c20780170032) (w 0x1d743dd82230006 0x252c3bd87710eaa 0x215c43a87410ed2 0x13b42408c9710e2)))) (q (q (q (w 0x32cc435899d09d6 0x14044a58ea30a02 0x88e3aa82248297 0x105c250849f1081) (w 0x2f0c11187c10ef6 0x12040a580050002 0x1f6427584ed192e 0x21ac4398769133a)) (q (w 0x252c2808cb310ea 0x242c5f088ee8297 0x1d2c22e422391fe 0x89629985390a76) (w 0x358c021814b1659 0x8ce09387248297 0xa14605812906c9 0x300c104820d039e))) (q (q (w 0xf6c00f80170032 0x205429f81750466 0x1ddc2378e7d0eba 0xd4200cc4810ef6) (w 0x14cc5a18cbb051e 0x3a8c00c423d8a4a 0x67c74184f88033 0xa5620485ff1322)) (q (w 0xa3614681810d4d 0x302c2c08e73180d 0x83410484f9050a 0x1d7400f80171806) (w 0x1b4032800e857f 0x232444883110322 0x23bc45088ff0a16 0x39f414680430cfe))))) (q (q (q (q (w 0xf6c05587bd0872 0x258429e877b057e 0x21d43b488691296 0x14e423785011966) (w 0x1b624087cf165a 0xafe36586111015 0x6211dc23b0419 0x1d043b4887300da)) (q (w 0x52c434894b10ea 0x13ac2768b2d192e 0x1404659886b133a 0x3a8c6d687bc8033) (w 0xf0c5c4406d8002 0xc5e47c88e911d6 0xc5c16089e511f5 0x62433686690e96))) (q (q (w 0x7c00b82090396 0x14fc11983db0022 0xa5448841898a66 0x32242034295921a) (w 0x35044b5830d0802 0x249a14ac2950706 0x23fc14a83178556 0x10ec27c429591de)) (q (w 0x2ac14a82bf046a 0x21c442b83db0f7a 0x14f409e877b0eba 0x39f43bb88150312) (w 0x252c240806d08de 0x325c275852510d2 0x1404435899d09da 0x32cc43988750ed2)))) (q (q (q (w 0xa564b588a0846b 0x242c47788ff1032 0x7c00b820d04f2 0x20540c4853d046a) (w 0x1b42378e7d0eee 0x1494434894b0902 0x26742768c9709d6 0x21d43b4850110d6)) (q (w 0x1b400c8cb310e6 0x13b464b84eb0902 0x252c0a5886b133a 0x2cb40218cb310d2) (w 0x252c75185010f9e 0x2cb42808cb310d2 0x13e42158e848033 0x343c5e181191b7e))) (q (q (w 0x1d543e380c1019a 0x13943bd87771cfa 0x626764892a8297 0xd4211ac5250a66) (w 0xa3c0a583438a52 0x252c3b4853b046a 0x144c43987d910d2 0x32cc43a887110ae)) (q (w 0x51434142358a02 0xa3c11e83478292 0x14cc47782350312 0x1494659887110ae) (w 0x14ec0368a4c8313 0x1d740ef42358a6e 0x1b43de81df8eaa 0x14dc29d801d110a)))))))))) (q (q (w 0x229c1888eb2847b 0xd2676182c11756 0x240447e89d71209 0x102c4958ec30692) (w 0x102405e8533047a 0xa3c08e823c8693 0x21d43b488ef0692 0x21c442b88691296)) (q (w 0x21ac4ce818909ce 0x228208ec5011966 0x626477892b132a 0x1aa4048411d823a) (w 0x8f647c88e911d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,86871620378757),(12,50779349004309603501285396),(17,8560118009301034123397),(20,108313439240333),(31,113263121064073),(33,756671264831479849),(48,21761550277852453192908804),(50,7969822189595405721735),(54,846781213521977220115259236359),(63,1148550411634647206),(71,756671264831381529),(72,9445881521098123124919),(74,9445602261634590695569),(77,846781213448190243819950931972),(78,631423777164660390964994629766),(81,402911604487672144803172735527578599833606),(82,846779702180226247293826932742),(83,62870636590031125970272392),(87,1950086128187113491),(93,100067639189659),(98,10330573027183696257049),(105,15717068780756244143063044),(140,99135754527523827859398663),(142,171522419611207447940135808172886950346773),(148,23576857594774246954082331),(149,314470926191642825358326612016),(151,59244449449493052279816256),(156,9224371956933029240979),(157,4503234731298638596562915014361230),(159,30528845261952103863279645),(161,96716463925149483609071637),(165,31243255223072213325606564220642591301971290169365),(168,61146779975913097429947747346380357636),(174,8412584591855373287478),(178,76774132205442189797539982),(183,170427993604115),(185,57128534157826009028796549),(187,583981373029937081151914284000925689520148),(189,1441187618040832017),(194,1153061707239112806),(195,108202919607636518030991401),(196,567483243352539160),(212,13134550210374361489413),(213,11363649248705133256724),(227,75264044833085625088704680),(239,36906730172945851847995449158417425002358689021956),(253,56830176142110899200458651301069398036),(264,833265998501306502),(265,6936791021115222950025),(273,90164248887348),(274,52232104443958),(275,220455974060076),(281,15827531612268540362771),(282,6936831701171963546160862456856580),(284,6004316231099598000573751083728900),(285,89464532510091380156342280),(286,77379443620422200676761652),(287,60487095108637490171915278097915912212),(288,128452353101016640017170444),(296,8744747577974843482260),(299,3300651858811399798500765267985686288710811652),(304,8377645419076633698935208963096617),(305,128452426897000134244352014),(310,27038940069580326877654232629610338278855155957764),(312,59152937982236026147248892085931458596),(315,1130506872912519316),(318,1783457341564592145),(319,1783487578738401321),(320,9408708771837568688293),(323,4103802679302064492526482117927154098012151829),(326,8194407953219096700326882106908689),(330,106113676853272),(334,106115355779217),(335,132504104681649),(340,108203546837467422882455593),(341,17248952384),(351,1022660578643487147123047915570),(357,31435318265738591692029960),(359,15237560097918792671269),(381,9408961004756541432034),(384,855785096552431766),(388,1148524020133961878),(395,17247895616),(416,555361926763833740196267346954354012864516),(417,111225344837133136722239536),(418,96114251738804341434695710),(419,36573843384980366816419861),(421,8701851945351879022627333664309267),(424,111225344837133136722001948),(427,75867068878839691840135316),(428,5152281742740121736583994464714894),(429,74357276694911356073320595),(430,1153058409375260853),(435,1582206233910950012504273382850564),(441,1031430430090764457),(442,77380661294719091550183581),(444,103915996954781),(446,12685000861),(447,102768140246987116303286340),(450,1062975421308764229),(470,1720444882952609823),(471,123322977801042947962683465),(477,106115691282591),(478,140200686117036),(482,13208364209916567396422),(483,1148524020201087136),(484,1148544913472233631),(486,140200551833772),(493,224851335888900),(494,628947895979257966596365402260),(506,77378373745326616365760657),(550,59489240672820323180530519413730222121),(558,1153043558853689374),(562,70126110225834137407783044),(567,224306412503116),(572,51509167042899401025075561355404165124),(578,103375702624083794083389460),(584,140751247286460),(585,1121500773102297238),(594,15237582624165078884425),(598,12654961887705280823366),(614,140202632290487),(620,4868288397835182769117675557847176),(623,72846340749789059542712456),(624,9224480046622554079378),(634,188029843783768),(642,1878041181351747609),(653,15495814512753783824410),(655,10921215642752396894246),(656,137999179538578),(657,8560158544446727987336),(678,222108194734179),(691,36573990994974399573499957),(702,402913099869169875388582631721283182804996),(705,13208364209916567371849),(710,299612925305010652931699294244),(711,26598766378493792154230804),(714,1071984270166769830),(716,1148554810352246968),(717,846822926480880854652949348440),(741,42373604986035962391473760983568678940),(765,9408866420359413891126),(766,1639370194458222636),(771,633898146676441616215547707565),(798,7261835529744121302002566739337252),(805,9408947495604309131445),(817,235303676428338),(833,4464580475937112850464),(836,36573843362462369619345440),(837,299612018130963048646834536493),(838,9187591057124946780308),(855,77380661380308377741394079),(857,17176112163815364877373998246383124202785454930905585951113237),(872,210015244632155),(876,7748766872050519959116362566647870),(880,1153061708313116862),(881,4624854909797813294788254985568404),(886,1148554810352263352),(887,1148554808674230456),(888,1031423831812808851),(893,213856219611140),(894,1396185707164516383),(895,216055242866692),(896,218254266122244),(897,257510268550930178411675828260),(898,1878028534149185555),(899,222652312633348),(900,229254349127748),(901,9408668240540769550486),(902,3514711),(903,1544804497485185079),(904,170428463505461),(905,11843318661460032880688),(906,2793769),(909,3350793),(913,3547409),(914,1932071729677631507),(915,89767428043307229095829545),(916,216057927548972),(917,74960079298657999914188948),(920,1265547233580154912),(921,10367538566328553340936),(922,3514649),(923,3547417),(924,3219739),(927,3350811),(929,9076874545743393079471),(930,3547423),(932,11363487112520337170452),(933,17248010304),(935,3219749),(936,3252517),(937,12079800341),(939,3350821),(941,2292182186668719981607575703838726),(943,3350823),(946,3449129),(947,3481897),(948,3547433),(949,5354734420190529641733038620614660),(951,217707194990636),(952,213861052039244),(953,222105241501740),(954,224854020571180),(955,216060075294796),(957,222657145061452),(959,218259904036963),(961,2531609),(962,3449141),(965,3547445),(966,2548009),(968,3137847),(971,3547447),(972,224307217989731),(973,216060880781411),(976,314473343821907615481222987801),(977,3350845),(981,3350847),(982,869295344739147911),(987,3547457),(988,3187015),(990,30226466255621554296102916),(991,30226576990126443101126660),(994,3252551),(996,3285359),(997,3285319),(998,3318087),(999,92367097757721),(1002,3449161),(1003,3481929),(1004,3514697),(1006,229256362475570),(1007,9076843046387410583591),(1008,217709342736460),(1011,3318097),(1012,3318109),(1014,8523251547150365327510),(1017,279807698323500489295457026068),(1018,3449173),(1020,32644834507276465109278756),(1022,9445881484811622039727),(1024,9076626847213997645974),(1026,31435871735614796986769446),(1028,56631627423780),(1032,9408870908021760762016),(1036,7121267470701310509086),(1038,881506399244266231986032812052),(1039,107598382910851808959569961),(1040,126034354072493372836585513),(1041,1026930674324283433),(1042,1955584580685928644612),(1044,3416421),(1045,3481957),(1046,196269000294468),(1048,10957861432924002099238),(1050,314470019275912684102266372134),(1051,3481959),(1055,881518488354874911593370779676),(1059,92369178271848),(1060,762589200042650530363560067078),(1061,68915560935102388437680265),(1067,3481969),(1068,1396151622304153631),(1071,227057339220018),(1072,8560329705973257527465),(1073,238048428613682),(1074,9445858997602831007948),(1075,8449437547607555735699),(1078,14942110420226847948804),(1079,38387453479834795660148768),(1083,77076031591943567811354774),(1085,544992735422611476),(1086,77380661380311127192035504),(1087,77380661380311127124476073),(1088,633902378211913122306214772894),(1089,77380144655277889709932703),(1111,98966515687445),(1129,1261056276323049491),(1138,833231906056503320),(1184,8855473083358559150134),(1185,6936804533563372576901),(1186,69823140833611887920095368),(1187,3023205),(1188,1387141674270367769),(1189,3383639),(1190,3837319124235667931144),(1191,3383607),(1192,26598655675505854201929736),(1194,1071984270166614182),(1195,153933775577108),(1196,14093884496544566927422),(1197,38485054660628),(1198,423386745632137236),(1199,186923151335444),(1200,3383679),(1201,22951829574),(1202,572008835628646455),(1203,572005535348875295),(1204,69823887761439),(1205,106113677860894),(1206,1067452075250319412),(1207,17249017920),(1208,9187523502580310417472),(1209,75264524646615216928915640),(1210,833250047998459944),(1211,136903761535048),(1212,119307280253000),(1213,119305065267224),(1214,140202498072764),(1215,9445854480807251869865),(1216,2810197),(1217,9445854491803374813368),(1218,1391648023146627120),(1219,65287639638491245748486174),(1220,140203907580092),(1221,140202498072757),(1222,544987236656513044),(1223,7969822171451248672808),(1225,972846796798476360),(1227,2941271),(1228,9408668240539762811030),(1229,9408668240540568117398),(1230,3416405),(1231,8596867351469420511256),(1232,833201119059836952),(1233,1337598229742911508),(1234,833265441161150488),(1235,140754603049148),(1236,1724914395572043824),(1237,855787295844221082),(1238,125352446599271),(1239,57429843203460139597349006),(1240,837769048171552933),(1241,1112492474403037332),(1242,106115355779241),(1243,8006697660043565269044),(1244,6825997952931338715164),(1245,77380144655277889508679840),(1246,67101249760377172994998414),(1247,9445602263833815408807),(1248,1387138925356941332),(1249,7748516845037847180157902568030270),(1250,137453718962285),(1251,8523301086745796616327),(1252,3023207),(1253,1121515067961434281),(1254,1153054011127726268),(1255,140753327587507),(1256,8449455563656138211497),(1257,828761849185280148),(1258,3320765255823988736044),(1260,1153058408301527223),(1261,846777897163399315),(1262,1121531560635736217),(1263,77380144655278989490192553),(1264,77380661380311127191584943),(1265,77380661380308927967002799),(1266,1153058958325850293),(1267,125359158239381),(1268,20737630296),(1269,4464508412845046923284),(1270,42372874782151122468157094002677907488),(1271,7010591510957722353799),(1272,36574175475913290428973073),(1273,77380661164111953577509036),(1274,824258248953725061),(1275,8855464075059792781364),(1276,1153058958325751965),(1277,1153042463503818926),(1278,105015844151461),(1279,3416373),(1280,1153054009516851357),(1281,2793781),(1282,1535756613347213332),(1283,3246933230887956152340),(1284,3246933231987669106708),(1285,2924885),(1286,31435797993684394429415444),(1287,828762948898103444),(1288,7010591510958125162646),(1289,279804976653788186213557207060),(1290,1153061709051396312),(1291,3514709),(1292,140204444549304),(1293,9445854497302006636713),(1294,88521223381056),(1295,88521223381022),(1296,140752253198397),(1297,9372026978707803414633),(1298,544992735691210772),(1299,8855464076159304409142),(1300,66526359617556),(1301,8120729620),(1302,3383655),(1303,72846340749789059542728840),(1305,8855464068462723014696),(1306,27716730968),(1307,100615582834820),(1308,72845197092194933510815880),(1309,9371635123209427206198),(1310,9445602261634255134873),(1311,1121498015665127448),(1312,14757962764753532731422),(1313,2576123542324171682469133957726216),(1314,3449175),(1315,3137879),(1316,210562785673286),(1317,1153061708850118878),(1318,3320765255821304053764),(1319,31131979875570177766735876),(1320,12685058222),(1321,227055460089926),(1322,124523528839379409598750790),(1323,815235655193903236),(1324,1031424932129874068),(1325,3837377681476855341064),(1326,1044961022799618244),(1327,1044961022799618212),(1328,1396149973036736550),(1329,107598235332395619655786537),(1330,2810167),(1331,828762948898103443),(1333,89464680070542517336350758),(1334,8449433044008532385925),(1335,828762948898103429),(1336,11437553318590417379366),(1337,107598124629397786098835497),(1339,102767107283366575902031892),(1340,140204578291884),(1341,423386747175845926),(1342,1153058409375654104),(1343,9445602261634255151261),(1344,1531279404817907785),(1345,67102393593621030745907350),(1346,1026930678283411508),(1347,1026930678417629238),(1348,9371972920119112179817),(1349,846777897297813668),(1350,1950092727203282982),(1351,1040433780048076967),(1352,1387138925356941337),(1353,8449455563656272453805),(1354,1121496924677243028),(1355,1044961022799282245),(1356,1044961022798503973),(1357,1080989261941514281),(1358,1148550409084199093),(1359,7084401004151520624668),(1360,1157562008733728868),(1361,141303955308656),(1362,2190757759251544668352068463411268),(1363,2924841),(1364,1121499673590669445),(1365,314470925933212749247080030237),(1366,1387137825643986969),(1367,69822218406319164579029124),(1368,1121499673590669476),(1369,15532901661179784798246),(1370,9187334333253817720985),(1371,1044961022799356068),(1372,102767254987942251570331668),(1373,2793753),(1374,396355253806972966),(1375,396355253806997542),(1376,414379546377396244),(1377,12544911999784931786840),(1378,117268461013918425913802756),(1379,26598766387497142648471569),(1380,1080989268317249641),(1381,1396151622304055327),(1382,1153061708850118846),(1383,945879281988109298831693619220),(1384,8560262138230790037573),(1385,9187383865151929393300),(1386,1121523316177961144),(1387,1121523314298650777),(1388,9408708777335394304030),(1389,9187564047075007660208),(1390,267426484283635825973005680660),(1391,75263048623324056102576276),(1392,32644834507279763644121108),(1393,9187586561773535666329),(1394,1612345298226061350),(1395,17249017982),(1396,1720444884831707167),(1397,1153022671824756909),(1398,1080990362527146085),(1399,38386641715003663019458591),(1400,1040450824827363480),(1401,89466672372950071207338009),(1402,995384038536683655),(1403,633900866575054781101532160178),(1404,77380439965328049079517365),(1405,824251651749724292),(1406,9445602263833815277713),(1407,14093884496544566927454),(1408,1121523316177813670),(1409,1531279404549349396),(1410,51683221241876),(1411,4058752127208102871078),(1412,8412562077158187901096),(1413,2941269),(1414,9076694401758298259591),(1415,1144046262788087982),(1417,103669226351078687398985736),(1418,8781695141208258961583),(1419,279807698323500495343442067494),(1420,15200626083974682902576),(1421,22884843590),(1422,56631023443988),(1423,13171484235866900856880),(1424,7221171701026411524565569530273860),(1425,6936804533563037032601),(1426,1085473625417900192),(1427,8412616116501197168692),(1428,8523224525002509770911),(1429,8120942680),(1430,8121024606),(1431,77378373727311667630825632),(1432,75564874335441879278280861),(1433,9408708773487305965734),(1434,9076843046387409870919),(1435,1035937876733272169),(1436,1153058959735431356),(1437,1121524411662204999),(1438,9076843046387410083975),(1439,9445602261634590703764),(1440,1022420481855627428),(1442,812122821762932697843544236040),(1443,1022418282630906004),(1444,1080989263015518249),(1445,628933992963136264672333250598),(1446,77078245480485829779841196),(1447,67102172214685994126139542),(1448,9261094287951093137558),(1449,13208364209916567396390),(1450,8523251547150365401238),(1451,71939277553794800009076881),(1452,6287802019983819595468743240630276),(1453,4685981958110873985062),(1454,30528845261953755143987229),(1455,846777897163571333),(1456,9445881487560468258997),(1457,9408947495607329104049),(1458,26598766387507588478738452),(1459,1121500773102297223),(1460,22952001609),(1461,12953559214),(1462,77379665039929774037074080),(1463,9076870068535266418886),(1464,8560262142083443769413),(1465,1540287703718494281),(1466,65288783485255803959713940),(1467,68916889154720540321325084),(1468,12617978318767207784466),(1469,77380661402821424854696095),(1470,4624934140076169162931527503552660),(1471,15975348768584749056008),(1472,1080994217999442085),(1473,8855504633851429560477),(1474,77380366227897947212153013),(1475,229254080528404),(1476,1153061708849987774),(1477,77379665161529163200766120),(1479,39881464807687552245538127700252852369),(1480,13208364209366676987945),(1481,77078245219249011094184093),(1482,4021840617514677665836),(1483,170428463505427),(1484,140750105714781),(1485,13577880060690558484528),(1486,846776247694557221),(1487,140752253845691),(1488,1026918033095172228),(1489,1153061708850118751),(1490,140204444328124),(1491,911158024905821670478988050469),(1492,14094708658021262041135),(1493,1148550411030290613),(1494,51509613221243524374070328495995764740),(1495,1148553159809441982),(1496,13208440776058035019846),(1497,100617461932185),(1498,27203635175230170374225926),(1499,38083524784862568542208030),(1500,6247229764068414440926157362839558),(1502,1720444884831576111),(1503,140203571814588),(1504,106113677893662),(1505,103374078517965173001846791),(1506,33852284393686771224117264),(1507,1396185707433091110),(1508,120954735296564),(1510,1153061707239055519),(1511,170427993694255),(1513,36573843362462367404466196),(1514,10330573020586693566469),(1516,69275474198580),(1517,106115154485396),(1518,4464580488579617333268),(1519,1396220891536703526),(1521,1157525167309062198),(1522,13134550210374026240036),(1523,106115019997238),(1524,9445723861023552995476),(1525,75565980860821888033095732),(1526,141295700803648),(1527,107606942200102012205072461),(1528,72846340826363998915141768),(1529,140754267373677),(1530,108312969494662),(1531,77380366173832761182691496),(1532,10920940888539839766533),(1533,89464348029139843910148101),(1534,10367538570177045364744),(1535,2109588490735310581555671108583432),(1536,945862056898437423727169757278),(1538,11437445232199360462895),(1539,1720444884026376251),(1540,77380107919433871459246245),(1541,1819489987478298665),(1542,74357830281905344559374511),(1543,140203907260589),(1544,238048428613670),(1545,572019281995833382),(1546,4685765761687045447728),(1547,824258248953766021),(1548,1062970470016843933),(1549,13208332683068297371689),(1550,633899657944396606092508446908),(1551,1153054011127464123),(1552,9076883578782177681577),(1553,9445858998149767930030),(1554,106115691372716),(1555,2941239),(1556,1720506457818644542),(1557,1121528812125200541),(1558,140204444582076),(1559,4990042270533722211557799604961414),(1560,609136625549358428175966994566),(1561,633902378359608698477062373582),(1562,197366498385958),(1563,77380661420849022000029855),(1564,9408960999255694549160),(1565,1148554810352271576),(1566,1144046262788169902),(1567,74356059178275094828253334),(1568,74355948497810652570968233),(1569,121504155762756),(1570,12544240884268300181509),(1571,6936791021115223023769),(1572,5192928283521803777459651633201326),(1573,66527433555988),(1574,1153061708312797356),(1575,4685927898421127274525),(1576,1153058959735431388),(1577,1148550411634352305),(1578,1148548762366910654),(1579,1121531561642565816),(1580,1121531563320475832),(1581,14093884491596093440062),(1582,1032544755960121347877407989797),(1583,70126147029240945290018964),(1584,30225949719762040749342724),(1585,1153058409375654072),(1586,1878056576125435977),(1587,1121526065091354693),(1588,9187302805307445731481),(1589,1062977070912282788),(1590,1121531563320582328),(1591,991302),(1592,1121526065091354820),(1593,99516339626118),(1594,9187519006128649724039),(1595,77380440041902989660061848),(1596,1860043277731438630),(1597,609136019573626447386241253544),(1598,74355948497810652570755204),(1599,1153058409308528824),(1600,140204444467390),(1601,31435871794171488485277716),(1602,3800484191129942917140),(1603,27716681798),(1605,13577744952702140219440),(1606,124523196739434889154707464),(1607,708130115659372115452030607389),(1608,8449437548707872874653),(1609,111225344864159681416273937),(1610,13134590746619634556964),(1611,1531276106215915540),(1612,115457101791187842367995959),(1613,38485054693401),(1614,1126036810805813429),(1615,3246933234736448290836),(1616,9445881516150320775343),(1617,66527433523270),(1618,74357719601440902302261449),(1619,9408884439714182586569),(1620,8449455563656138137748),(1621,8449455562006065258644),(1622,9445881521099398504670),(1623,1387144422915194909),(1624,65289115463598185789964436),(1625,25233924200),(1626,8449478083853298245780),(1627,140203102052525),(1628,188570405363762),(1630,1148553161084362911),(1631,226505301458964),(1632,8117414155483744403489),(1633,9187325324955051303060),(1634,4501446939737518915604),(1635,9187347846801680384148),(1636,55616823417926319323906193),(1637,186931808337940),(1638,1153058409979633880),(1639,1153058409308528856),(1640,71335183677961894706487477),(1641,70124818773587398310961287),(1642,58337607600936672474423449),(1643,140200686092381),(1644,77077581330140232613699719),(1645,1878068121399910453),(1646,8449478080004202143892),(1648,1693419987123503145),(1649,1044962122512498852),(1650,11806488200064943972400),(1651,1396185707835744309),(1652,1387212592770359321),(1653,9187586561223779877033),(1654,111225344864159681416273961),(1655,4624924240484863793642370216673428),(1656,1535775853122846728),(1657,9445854497302006735029),(1658,1148550411500036253),(1659,77380661380308926490812592),(1660,1062977070777794597),(1661,1121523865061089433),(1662,10921224649951651635208),(1663,9187564042126399799464),(1664,70126220762173494038659208),(1665,65289410679070554162667655),(1666,140203907653852),(1667,140204444418232),(1668,881490688447486558743294615620),(1669,633897844075997771393242734740),(1670,1121531563320606904),(1671,3431445694425239535622),(1672,22885113960),(1673,8523224525002509721750),(1674,1121531563320598712),(1675,1121522214787014809),(1676,74357498236005667636035718),(1677,70126110225834137407889544),(1678,65289410679062857581273238),(1679,846777347407683732),(1680,69822882502617717389164677),(1681,153935184920601),(1682,1144046262788145329),(1683,8449455565305607004329),(1684,8892371076208741654664),(1685,8523251547150365376678),(1686,140203907670206),(1687,9408911461862038323398),(1688,31435871794173687508795433),(1689,1837528577726980174),(1690,9408924972660920205478),(1691,38386715538020300621275180),(1692,77380476818270597389950997),(1693,887308094182588581),(1694,71335183677961894706446504),(1695,1035953266741813289),(1696,7121267470699968266386),(1697,1040457421293019305),(1699,224853684822022),(1700,1080990362527146057),(1701,10920940892388331790341),(1702,1153058958325833902),(1703,633892100386920383311192031389),(1704,762589200042650530362150666244),(1705,6789217068525815013509),(1707,1153051262214217885),(1708,131957436235919),(1709,1697905441721696263),(1710,70124486754712069675851909),(1711,70124745022643199228035236),(1712,55314591999054208163840151),(1714,1044961022799421613),(1715,77378373754336013704224921),(1716,13208413752811003355174),(1717,130305551278212),(1718,9445881521098727342270),(1719,70126147164367077395456164),(1720,6752269527285920596103),(1721,1148554810352263394),(1722,1121523865061089449),(1723,11363649242107861958661),(1724,74960189979122442171498644),(1725,1607840598483206217),(1726,2941237),(1727,75564874335441879613825181),(1728,169880721227796),(1729,1121531561642565785),(1731,112163609419941),(1732,9445881516150924697772),(1733,9445881516151327744183),(1734,905316443633033348),(1735,869295345544569001),(1736,1153058409375260841),(1737,77380476890271016085127188),(1738,140752186679453),(1739,1121531563320213673),(1740,633898146676459638311846748357),(1741,1535784104560762918),(1742,71335183677961896854094021),(1743,1153058409979240617),(1744,4259861581899182231492518598154868792179605508),(1745,824258247880007829),(1747,13208904684757167489125),(1748,13208364209916567396425),(1749,1148538863406522480),(1750,188022394527751),(1751,9371702663459204046949),(1752,98966516703367),(1753,31133160611322574518927364),(1754,4649007398022665568286),(1755,188023401283657),(1756,107598567378292548068548676),(1757,13503584176538181550119),(1758,103375259109585892963590152),(1760,9408884439712303276198),(1761,15435866211),(1762,87421443301508),(1763,1148554810687865054),(1764,7121267464103569645718),(1765,30830486416546749686530052),(1766,2454429084400878858845170304278553),(1767,4685900878472160854060),(1768,9445858997602294005933),(1769,10330573033780765990920),(1770,122610379243678),(1771,70124486763723117422649479),(1772,75264192533139553281425462),(1773,136905372393641),(1774,30829305680793252013326340),(1775,1121523314298642585),(1776,9076870067985376010409),(1777,75263048690887397167366297),(1778,7383678542890939560975766636560425),(1779,38387564200851427920691238),(1780,188023401283591),(1781,77380439978821254500040758),(1782,140204444598494),(1783,1720444884026515518),(1784,136905774579814),(1785,423386745632170009),(1786,9445818464106941358281),(1787,121509860966557),(1788,14832746653),(1789,122610379243724),(1791,130881457479341632779640870),(1792,1153051260670673052),(1793,140753327849651),(1794,8781690621112601616550),(1795,71939646596761015184359593),(1796,22952001561),(1797,3689794711241959579669),(1798,3468384238360812789780),(1799,846777347407683748),(1800,1697909292226805780),(1801,9187334333253415149718),(1802,27203708962205362278154244),(1803,1121528812863422647),(1804,1071983720276615337),(1806,30830929165428868883472390),(1807,11437445230550093045801),(1808,1396172513494884393),(1809,4464580490782398914585),(1810,1950107018840932360),(1811,13208364209916567167027),(1812,89464348038150891925479432),(1813,38387195256937462955900969),(1814,1630329),(1815,1062977070778040357),(1816,71335183677961894102401192),(1817,55616823422432118175875205),(1818,846828064673895681848946450520),(1819,819750800968704151),(1820,230280423279132698003074236420),(1821,7010586999661312336025),(1822,126457663250583),(1823,11363487112520941248532),(1824,51510160846302823079829717666335080452),(1825,1441240395807178800),(1826,1112492474403037348),(1827,402911604487585484466286757983533620412420),(1828,13909417045358889328681),(1829,11806488200064944005168),(1830,3800484193328966434857),(1831,272378244514577812723161440294),(1832,8560118009301034123301),(1833,11437733496661043765301),(1835,4685981958109867204649),(1836,124826276857168574034665513),(1837,38387896287281850478166086),(1838,1062975421309026341),(1839,59485062437019034444343754795411193860),(1840,13208413748962577948679),(1841,1837538473331605580),(1842,1720444884026400827),(1843,1032553218108844285700791181360),(1844,812120101089506725772176728089),(1845,13221437460),(1846,188022394003463),(1847,1842011282874712068),(1849,1819524072808636460),(1850,108203546837467972772610086),(1852,945894393560867997995703713830),(1853,7969898772228406386757),(1854,418884248603820060),(1855,14905424107008606674981),(1856,10330573020586223763463),(1858,6612798422729536300421297610293289),(1859,13577312602189103489072),(1860,7121127840962731999256),(1861,36573843362462367538683924),(1862,792318198395606443504716455957),(1863,191321265004572),(1864,7464659628803211030386869069488136),(1865,32702504234689743690298814987715279128515596828676),(1866,15090976939997728489476),(1867,8276064947743246359656797374578692),(1868,8121016327),(1869,122115601665567491860471852),(1872,81368155865140),(1873,188022864412751),(1874,74961961010689599970934920),(1875,1153061708514517214),(1876,5679688777407067278841613939580948),(1877,1825610005947025941455487165841412),(1879,549959783004711672249920897029740492628012),(1880,35187996393493),(1882,9445881484261731803284),(1883,3300651863962442258184686106010718856999387140),(1884,124833028297921364977139750),(1886,841829453106500179803148173316),(1887,1396172513025081385),(1889,17249067120),(1892,9408839397662943641654),(1897,405364103403053074),(1898,846779702106371713156287553557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801343,get4 s801343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec44e8eb51229 0x4743a5823d17ce 0x77a08ec0bd0a66 0x74205806d0ef6) (w 0x5466a5815103bf 0x544273834706a1 0x19ac2b54151851e 0xd1e333856a847b)) (q (w 0x17fc07685dd07ba 0x249c46489170622 0x14040ef88a11246 0x252c43a8769017a) (w 0x14f43648cb310d2 0x10241f085390a6a 0x30468741df91fe 0x22dc0cf8bc30693))) (q (q (w 0x22841888bb305ce 0x139c47f80bd0582 0x21d43b4850103be 0x21a44a5886b133a) (w 0x23bc08e85391966 0x21d43b4850102a2 0x21a44a5886b133a 0x14d4659887110ae)) (q (w 0x1f3c758811d0a72 0x6600c8043165a 0x74c15e8bb51c39 0x14ec565885909f2) (w 0x8d415e8232823b 0x77e366885e82a3 0xc20780a30859 0x39f43bb81510f8e)))) (q (q (q (w 0x1da429d84f900da 0x21cc434894b10ea 0x13ac2768481192e 0x32cc435899d0a02) (w 0x248c62889268147 0x15aa0a8c6a91d86 0x153c119c5ff0b8e 0x5444998939127a)) (q (w 0x8d41478e86846b 0x36d425084a7030e 0xa3c7578c0a846b 0x7c00b820d050a) (w 0x1dec237884d07b6 0x39245cb853900da 0x1da43cb82350742 0x2584516894b10ea))) (q (q (w 0x1024438885710d2 0x24ac4c5890a846b 0xaf40ef8b96869b 0x24342ff891083bf) (w 0x13e215ec9e50d7e 0xf6c207834f885a 0x14e44a5854d03be 0x7c00b820886cb)) (q (w 0xaf21b8c16f07b6 0x74c1b242bd862e 0x1ddc23787c706e2 0x14e44a5806d0ef6) (w 0x1e5c4778235069a 0x325c43488750ed2 0x13ac27684810a4a 0x32cc435899d0a02))))) (q (q (q (q (w 0x3a34069406d8146 0x23d2051c28f1a96 0x23c447c88f300fe 0x747698dca846b) (w 0xd36009844e862f 0x11f449580d30b96 0x139c292814b0692 0x74c0518235062e)) (q (w 0x2b2c5cb81cb03a2 0x1da43cb87b7073e 0x1f64435899d10ea 0x140427c842110e6) (w 0x52e65988691296 0xef41728669175d 0x242c65b83830646 0xd9649588a11246))) (q (q (w 0x2f4299814b11de 0x14dc29d853d00da 0x128e01b82388297 0x128c27c44a983a2) (w 0x128e3a786ff03a2 0x23ba0e2c60b0389 0x74c21644c98086 0x1eec25483710f72)) (q (w 0x11ac74b84170eae 0x8342f98e5c8a0f 0x24f228ac28f0c8e 0x24cc2a785150466) (w 0x303c35742339272 0x14542e5cec3124e 0x248c46489250a9e 0x10ec6db843f0466)))) (q (q (q (w 0x1e5c29985010a0e 0x21ac4ce88750ed2 0x21c442b88691296 0x8ce00e84091966) (w 0x183c3308bdf0dc1 0x14560e981870b0e 0x2cb4280823309f1 0x32cc434894b0086)) (q (w 0x17c6205842c8467 0x5bc27c81d31b6a 0x205c25187cb000a 0x1404119853f102a) (w 0x1da43cb8043165a 0x32cc434894b10ea 0x252c2808ea3003a 0x52c0368cb310d2))) (q (q (w 0x1f3c59680430032 0xd0c6da42338992 0x24aa1a1c513051e 0x215c250834302a2) (w 0x13e42928cb310e2 0x52c435899d09ce 0x32cc434894b0a02 0x2cb402180190466)) (q (w 0x7441ed41518f9e 0xe845cb834105ee 0x8ce65988750f2e 0xa143944341803a) (w 0x186c06988451a96 0x7440e680a30692 0xbcc17b8c990576 0x5141f642858742)))))) (q (q (q (q (q (w 0xa1427341458292 0xe845cb8e490682 0x1e5c3db85010a72 0x21ac4ce88750ed2) (w 0x1b4659886912c2 0x2cb4021801902a2 0xd9411a41498f9e 0x9fc11d864282a3)) (q (w 0x7346dd876f02a2 0x217c11c82bb0396 0x1c0437d87990e9a 0x109c21d843f07b6) (w 0x211429f85190a0e 0x252c29984a3102a 0x2e5c1ca818482a3 0x1d2c00e853302a2))) (q (q (w 0x29020a8c0bd1256 0x36dc0b780070a0e 0x252c0a881d30856 0x3a8c4a584f9003a) (w 0x8c45e240079296 0xaec3a88bcf04fa 0x356c5e184a91d0a 0x128c3e383171da6)) (q (w 0x252c43a87690f2e 0x1dea0a8c01d10d2 0x77c2a687cd0be2 0x1e5c4348151000a) (w 0x54629c853510ea 0x3a1415d875104fd 0x8d63e38d5b0952 0x1da425183171da6)))) (q (q (q (w 0x74434894b10ea 0x1dec2fc86408477 0x15343bf876f04fe 0x77c0e686cf0756) (w 0x54411d816f172e 0x52c00385390a6a 0x2674438885700da 0x21d43cb876910d6)) (q (w 0x5462808cb310d2 0x614485898b15b1 0x1494495874b0a66 0x1b40a5800709ce) (w 0x1e5c3b4887110ae 0x23c596886910ea 0x64659886b133a 0x7e402181490a02))) (q (q (w 0x1eac74883b6830b 0x11f440d82bb0026 0xbdc17a80d3090e 0x12846878db50a7e) (w 0x74c28a816f1bd2 0x14942898beb030a 0x24ac00386a909ce 0x1e5c29985010e96)) (q (w 0x21ac4ce88750ed2 0x215c4348a2d1296 0x5240a58cb310e2 0x2cb4021801900da) (w 0xd32003c1f9011e 0x1404651414b88fa 0x1a8c15d885e830b 0x1f1c3e687730f36))))) (q (q (q (q (w 0x352c2168bcf0512 0x8d46e5423b8002 0x1da43cb823b0946 0x8d6434894b10ea) (w 0xd2473e814b01a5 0xbbc64c41198232 0x213434f861b10be 0x1f1c3e682bd0f36)) (q (w 0x352c2168209179e 0x258400080130036 0x2f3c118876e8003 0x12a474282bb0ea2) (w 0x372c3e38d5b1786 0x46411a80010946 0x252c43a87690f2e 0x14d443987d910d2))) (q (q (w 0x139c29280070a72 0x1404659886b133a 0x640368149030a 0x7e40478b2d0086) (w 0x8040fe82408003 0x1f341b7842d089e 0x121c23e87a30eea 0x7341d5854d0912)) (q (w 0x2e5c0ef8e7d04c2 0x1406080ad02de 0x1e5c43888690002 0x52443987d910ea) (w 0x14e429a804300da 0x21ac4ce84e7000e 0x61428080191966 0x10c47781f9165a)))) (q (q (q (w 0xaec13f400183f2 0x4e31f8647057e 0x1841008bc704f9 0x54427c401b8e02) (w 0x21a44a585010002 0x23c02180191966 0x60fc8b2d0292 0x11e417886cf030d)) (q (w 0x4bc1c182e90566 0x6c0098207033e 0x11bc23d840b0906 0x2f40a4887110ae) (w 0x102400385390a6a 0x8e4383870106e2 0x28b46f486fb0e9a 0x5bc28088691296))) (q (q (w 0x7400081d30f2e 0x23c596804300da 0x6465988750ed2 0x7e402188ef03f2) (w 0x139c5fc8e388027 0x74c0b78de90026 0x1b400385390002 0x23c0218b2d0a02)) (q (w 0x267443a87690f2e 0x32cc434894b10d6 0x3ae2000c1f90032 0xf2447940078576) (w 0x4e46188eb11f2 0xbac18683231135 0x66445b40198706 0x2b6147864680db))))))) (q (q (q (q (q (q (w 0x22844778b771215 0x4be3a18b4c8233 0x34dc4ea83a91b69 0x1dbc0e6858c8293) (w 0x338443a876904ae 0x10c750414b8e02 0x267427580bd03f2 0x5462808cb310d6)) (q (w 0x8060028b59069d 0xe0c191874b0801 0x242c45082950026 0x128470e85370a6a) (w 0x2e5c27c81d3072a 0x14cc280800502de 0x1c1a282f6800b 0x28b42a58b9103a6))) (q (q (w 0xc8c3a58b6c846b 0x242c00988a1052a 0x154c29981f9046a 0x338443a879710d2) (w 0x14dc3f042358a02 0x10443d382350a76 0x14dc3d282348473 0x3a1412c81490e52)) (q (w 0xaec17b81a30942 0x7445e18e6109f2 0x8e43e287011ab6 0x10540028a2d0ed2) (w 0x267454084e70822 0x1e5c434894b10d6 0x42808ce110ea 0x23c596804302a2)))) (q (q (q (w 0xec46e7414983f2 0x2f0c15d82f70346 0x1f843808d5b03a2 0x140a485350a72) (w 0x2a0427384150822 0x1e5c3b4899d1296 0x338443a886b10d2 0x10c596850102a2)) (q (w 0x1600081f9011e 0x5260fc804317b2 0x88c40c802b1741 0x23bc14a8be711fe) (w 0x23c0a4853d1216 0x154c0fc8b2d0086 0xd2427641518002 0x2fbc0d48b58846b))) (q (q (w 0x1e5c2a58c1b1cc2 0x21ac414899d10ea 0x14046708869145a 0x67c17142398002) (w 0x356c5e1823b8566 0x21a44a588750ed2 0x103410087008483 0x9041a484ed082a)) (q (w 0xc8c29487e10f8a 0x23c02188a10232 0x1428985250aa6 0x21ac4ce88750f2e) (w 0x54467088691296 0x52429c80010a02 0x23bc1c181f9165a 0x1648581f90086))))) (q (q (q (q (w 0x1b1424c82510c19 0x1aa41c781571312 0x2d343a18a508233 0x1aa44e982e50293) (w 0x24ac16083110cf6 0x2284100c8ff02a3 0x2f45968533011e 0x32cc435899d09d6)) (q (w 0x10c477850103f2 0x23c450424183f2 0x644448425783f2 0x22dc425828d0236) (w 0xb045d9831101da 0x9660fc88ff1192 0x14e43bd853d0aa6 0x90429a84e70822))) (q (q (w 0x267428084eb017a 0x40028cb310d6 0x10c4778257165a 0x3bc4f6424183f2) (w 0x249c0078175051e 0x2eac06b80df116e 0x8041608bb30622 0x140447f892b0312)) (q (w 0x2cb429988a1000a 0x23bc0fc808f0086 0x1be20c4c1f90086 0x8b436186c50c0a) (w 0xf441e5852114a2 0x644049816d02ce 0x35c06f8891001e 0x14a43bd8259051a)))) (q (q (q (w 0x23245d980ed116e 0x14941f0867f11fe 0x14cc28082570d92 0x90428980010aa6) (w 0x62459685390a7a 0x7e402188ef000a 0x38740e88aca8313 0x21d43cb82391b6a)) (q (w 0x139c2088a810312 0x14659886b133a 0x2cb425080010a02 0xe5c11388168483) (w 0x2164179853f073a 0x2f945f781a30cc2 0x1e5c00085011cfa 0x21ac414899d10ea))) (q (q (w 0x144c0c480051966 0x33b42e541a3965a 0x13e2113c49f094e 0x32cc434894b0482) (w 0x5bc06942418a02 0xbda12cc1d31cc2 0x2e5c76180a303a2 0x18b452586e5072a)) (q (w 0x11dc12c89250cf2 0x22dc0c581190a5e 0x1aa447780bd0aa6 0x1904730861e8147) (w 0x1dd42f98707109e 0xd841b686c50ee6 0x1847144259851e 0x29444e240619cc2)))))) (q (q (q (q (q (w 0x1b94307862f0c82 0x60403089250cf2 0xe741cb82590d06 0x1aa41478e8d072a) (w 0x3a4c28a40619256 0x294449282551cc2 0x303c4c482598d5e 0x24ac03089271d86)) (q (w 0x9f63838e7e80c3 0x9fe0e98e610b1a 0x15742fb8bc30295 0x19e4372860f0c82) (w 0xe741cb827f124a 0x52e1478e8d072a 0x3b0c6078259134d 0x14c424a814b124e))) (q (q (w 0x28c09e80c100c2 0x11b428885371192 0x23bc49586a90482 0x2cb4299808f0086) (w 0x21d43b487970f6e 0x215c4348a2d1296 0x2a04275818910e2 0x21ac4ce84e7082a)) (q (w 0x14040fc80051966 0x462030c2570002 0x36d2051c0dd0316 0x28c45b8529044e) (w 0x144c29285331192 0x47427640a39256 0x2e5c0e885291a1e 0x14ec1cf8acb0346)))) (q (q (q (w 0x267443a87970a02 0x32cc434894b10d6 0x1842898189000a 0x28c492411d965a) (w 0x8e408e88a111de 0x10c04780610a26 0x215c0008553165a 0x7e40028cb310e2)) (q (w 0x105411940618312 0x140308b2d0002 0xa1427640018312 0x39245cb800109ce) (w 0x62403085390742 0x1e5c3b4899d12c2 0x21d443588690f6e 0x2cb428080051966))) (q (q (w 0x60fc808f0086 0x11ba002c1b90031 0x139c05f84111d2a 0x662808c4509d6) (w 0x3732021c127015d 0x26744a58a810032 0x1404659886b10d2 0x18615a8d5a8033)) (q (w 0xef4200408f9a8e 0x4764c08db68147 0x22da0a5cbc1116d 0x2284063892319ba) (w 0xa8c1de4189817a 0x1b20d1c401080e 0x23fa113c8ef019e 0x18042b942338e22))))) (q (q (q (q (w 0x1c4211cc5df036e 0xf5443b42418f2e 0x19b436f425781da 0x19ec07683d51336) (w 0x332404e816c84b3 0x35c407683d51336 0x11ac29f409d8cf6 0x24447f416d88d2)) (q (w 0x230a048c6eb0d52 0x52c59f88af06ea 0x9fe06380bd0dd6 0x9fc29d85370031) (w 0x228404888ef0642 0x228200cc8470a66 0x312c00c80918196 0xeec4da83fc8033))) (q (q (w 0x6600c892a84ff 0x248a142c8570c81 0x1d4c1c18289996a 0x140451280bd1142) (w 0x26d200cc019108e 0xbac17282810586 0x2a744ef42818706 0xaf600088dc851b)) (q (w 0xef4177c9b50809 0x1bac0d1838706ee 0xa321a0c22705e3 0x85a146c3830dd6) (w 0x6cc29186350b16 0x183436d82290546 0x14c423a828d170a 0x3740d184950222)))) (q (q (q (w 0xe0c4c58281177e 0x44619686eb0d52 0x27ca0d1c0bd1895 0x4441b98cb7136a) (w 0x44619686eb0706 0x444512832d0681 0x642998501057a 0x33540db82208033)) (q (w 0xee44da4341865a 0x2cba1a1c4070802 0xd0c1bb8b6b136a 0x6600c892a868b) (w 0x32821a6cc3716f5 0x19a41728a5107ae 0xd3e3548c0f069a 0x22021b2c54b0ac1))) (q (q (w 0x242a1b7c6690586 0x32c44d40198032 0x58c6b0437591d2 0x8b4163835f0606) (w 0x23a0b1c67b10ee 0x39b41ed408f8a02 0x6ec2f28c5e8753 0xc441878846876f)) (q (w 0x2fc1d48dd28793 0x39bc27c43ed8a02 0x11bc1cf8acb172e 0x19bc2b7443f9b6a) (w 0x1734671446985d2 0x2ee411883ea88d7 0x15fc0ee447985aa 0xbcc17a839d08f7)))))))) (q (q (q (q (q (q (q (w 0xd8c1b487728907 0x128e3a988a08933 0x9542b085f70edd 0xb941738a51033e) (w 0x1f7438082b30576 0x21ac414854b1d32 0x85423144a99966 0x1f74159821305d2)) (q (w 0x32cc435854b0952 0x118c1598212842b 0x24946e585d91ab6 0x3a92264c9170842) (w 0x249c15985eb0426 0x13242a582150fba 0x143c48b88b7071e 0x21ac42385010cfe))) (q (q (w 0x10fc28c84211966 0x1e5c47f84f90942 0x2a04434894b10ea 0x2fc06380bd188a) (w 0x139c208840909d6 0x1404659886b133a 0x15ca109c0191142 0x11a210ac5df0bfe)) (q (w 0x245c0dd838f0bca 0x3b4c234c923116e 0x139c20484eb017a 0x1404659886b133a) (w 0x153415987dc8993 0x109c21282e90e0e 0x22dc23481bb071e 0x140427c85191246)))) (q (q (q (w 0x21a44a584f90992 0x2fc063801d017a 0x2674273840909d6 0x22842808cb310d6) (w 0x522109c8470426 0x312c05e8d1f13a6 0x211c45586a90cf6 0x22da0a4c3c90582)) (q (w 0x13ac05e80c7141e 0x524659886b133a 0x14cc28082130792 0x84e1c78caa8293) (w 0x11a629d8537087d 0x3a8a1a7c34f124d 0x32cc434894b0a02 0xb14075800e8993))) (q (q (w 0x62c62389430e56 0x3702283c327071e 0x274c1bd8a51151e 0x356c2ec82b305ca) (w 0x245c2108dcb124a 0x12a4761834e8a1f 0x141c45b80c10a1e 0xc9c280867f1192)) (q (w 0x13e44958cb3017a 0x32cc434894b0a02 0x132421f85370a32 0x21d443487971296) (w 0x140405e82011966 0x105415e80190a66 0x28940a4840d0822 0x344427342018a02))))) (q (q (q (q (w 0x8062808201069f 0x19a41b783d71711 0x6ec65582e714a2 0x2d1c35d857086df) (w 0xc9c0dd8cab06de 0xaf449583e11246 0x139c20480bd0a66 0x32cc435899d09d6)) (q (w 0x52400c85010402 0x1aa433d812e8403 0x8040d18150825f 0x23d20a4c5330292) (w 0x22620a8c8a70196 0x68e4578893019e 0x80647880cb1145 0x21ac4ce84a309d5))) (q (q (w 0x14040a4836f9966 0x249c75389248953 0x128425383c50a0f 0x141a287cec30a66) (w 0x36d428c87dd0a96 0x21642998ec30a1e 0x774003876e8a0f 0xf14141828b0aae)) (q (w 0x127c2538e870c7e 0x19021e2ca2d0942 0xe741418a6104be 0xb541b183690ede) (w 0x14643ee85570ab2 0x141c15a83c51b6a 0x21a4516878b0002 0x5b4380887110ae)))) (q (q (q (w 0x1c1c3ae808f1036 0x30c273801d00c2 0x1404435899d09d6 0x1e5c47f82b510b2) (w 0x248c00c8cb310ea 0x22da141c14911de 0xa4c02f43c5819e 0x42808e871b7a)) (q (w 0x141e0a488ee893f 0xd32287ca1f116d 0x17fc2ef8239068e 0x8e63548ec3124e) (w 0x14643ee848309f1 0x21ac000849f1b6a 0x21cc3ec88691296 0x206c0b6887110ae))) (q (q (w 0x1e5c15a8859011e 0x1d7437d871710ea 0x140465980610e0e 0x8e446443478186) (w 0x5b463082bd068e 0xad4061881b10b2 0x154c283808f00c2 0x1e5c29988ff0506)) (q (w 0x139c00e840910ea 0x32cc435899d09d6 0x12a407c85010032 0x14041b7401d9256) (w 0x28046fb86c682db 0xf34313837d0c0a 0xf4c7618927116e 0x21ac4ce84eb019e)))))) (q (q (q (q (q (w 0x292c5c488ef1966 0x7433d85011d86 0x232211cc5330292 0x27618d850f013a) (w 0x1a0c208836913a9 0xa4c0bd8399050e 0x5c40cb889113e2 0x21ac4ce88750f6e)) (q (w 0x21c442b88691296 0x33c45b85010d02 0x2e6a141c5370a76 0x8c2ca84c104f2) (w 0xd1e0f485d9128a 0x17940de82790441 0x2942088923050e 0x10841a389250856))) (q (q (w 0x46c07484f9001e 0x245c03d82831ae2 0xc6c04e85371daa 0x2f4299800111ba) (w 0x21a44a5886b133a 0x1404340887110ae 0x139c28380cf0812 0x1a04625886b133a)) (q (w 0x64280816d0472 0x66495801d0292 0x274c00ec12f14a1 0xc0a04ec2c11a3e) (w 0x6cc1e6800f03ce 0xe3c5338a6f1c1e 0xea2097c67b0582 0x255c08188d30192)))) (q (q (q (w 0x5dc24241498a02 0xe438080c902db 0x5240ad8b9705ee 0x1e5c39b899d1296) (w 0x21d4435886910e6 0x428081851966 0x2fc74a861e8293 0x13b43e4825b0192)) (q (w 0x205c40d863f06a2 0x252c42b847d0902 0x21c473e853f133a 0x1a04250886b10d2) (w 0x1b1476181850be6 0x4f41c789f91142 0x6428985250a02 0x13246da41778d52))) (q (q (w 0x144c0bb88b70a52 0x213c30f41778032 0x2b2c1f6825b0b02 0x1d2c761863f06a2) (w 0x1e5c23e8487030a 0x21a44a588750e6e 0x13b4064887110ae 0x1204659886b133a)) (q (w 0x64289853b1cfa 0xd8434442398a02 0x34e43618179073e 0x21ac4ce84ed0472) (w 0x228473e84811966 0x262c35485130a02 0x8e629d80190a4a 0x1f8423781491141))))) (q (q (q (q (w 0x14ec47f82390a52 0x52600c851302ee 0x22dc08cc2130231 0x267427680bd11ba) (w 0x36d42408cb310d6 0x144c29280010a02 0x5de0a4850f0032 0x5da109c72b11b9)) (q (w 0x128463741778992 0x144c0bb85291b6a 0x27c46d541778032 0x28740cb839f1122) (w 0x87a11cc52502e2 0x46212dc2b10bd6 0x149445b80dd0472 0x46647f800111ba))) (q (q (w 0x1ec0dd85e50439 0x3b4c20a89171246 0x13e40e580cd09da 0x252c5658469172e) (w 0x21ac4348797133a 0x2f241cf8cb310ea 0x23fc19381190a52 0x1494000850111ba)) (q (w 0x5dc0a480190a26 0x5260dd846a8233 0x72c0f48b071249 0xf5425084a70606) (w 0x14a433d88c91b6a 0x4bc05e88b71d16 0x14044508bc9013a 0x6428985250a66)))) (q (q (q (w 0x237408c83c90582 0x28dc385409d8002 0x5de0d981b9025f 0x5dc707838d0039) (w 0x14cc00088dd013a 0x7608c83c90582 0x2a7c04ec3cd1881 0x46633d82c10716)) (q (w 0x347c1c5809d06f1 0x7600e88ee813b 0x3a0bbc0ef13dd 0x8b206ac0d501b6) (w 0x86c11cc29b054e 0xd2c5cb421b8bd6 0xb64276801f0e02 0x140403082b5011e))) (q (q (w 0x21d43c5879710e6 0x23e39f886b133a 0x1a1a0b6c50102d9 0x3fa141c5011c22) (w 0x1cdc6da822502fe 0xa0c062868710ea 0x252c276848102da 0x21cc3cb8737133a)) (q (w 0x1a1c43a886b10d2 0x428088a10946 0x7416680190a26 0x18d423a813a844b) (w 0x8ac0f482c91ab2 0x26644cd86e50452 0x3b41ea82570dd2 0x19ec35488c908ba))))))) (q (q (q (q (q (q (w 0xf1a09dc8ff0636 0x282141c90b143a 0x1c8c04584f9006e 0x22e434894b10ea) (w 0x18745a98cad1249 0x1aa44938ec91d86 0x28414983508143 0x1bfc427875903b6)) (q (w 0x22440bd808b1a8e 0x12242928171032e 0xc6c45b828308fa 0x28b443a87b711fe) (w 0x344438885710d2 0x21ac4ce84ed0186 0x14ec73e84810d02 0x14cc00088dd0276))) (q (q (w 0x140400c82250a26 0x32b46e1408b803a 0x249c7648ec317de 0x286414899d0d52) (w 0x2d34040839102ad 0x18fc149860f1122 0x2f404580a106a2 0x21c44ce885709da)) (q (w 0x1494280868110d6 0x11f4243867b0d52 0x4ec29d8e7d0902 0xa0c00c85130a66) (w 0x446e831b116e 0x2752045c22511fe 0x1a2415b82310746 0x1e2c65782dd0d06)))) (q (q (q (w 0xdac067868110ea 0x14a4266890b02ea 0x23fc09d853b0116 0x6428985330a02) (w 0x446e8225003a 0x206c6a384ec8117 0x144c6da853f0902 0x204c047880c8143)) (q (w 0x18428980a11d1e 0x23e435899d0a02 0x242c50e832d05e1 0xad445b808f10b2) (w 0x1f82047c8750f2e 0x1c944b587010a76 0x7c0a0832d05e2 0x270416b84ed1216))) (q (q (w 0x23c0678529195e 0x21ac439878b133a 0x1a1c03082b510ea 0x140411288dd0116) (w 0x7400c85130002 0x235c26688d88033 0x22e23d885e803b 0x30fa047c1bb1c1d)) (q (w 0x28617589b30366 0x4ee1e883cb0459 0x58a00cc0191255 0xf0c1ff82970546) (w 0x2b3425c854682c7 0xf3443b417b9712 0x196c1348a50844b 0x180c2698df50d82))))) (q (q (q (q (w 0x15042a184768463 0xa1e0d98e0e8507 0x12e0f180990095 0x19b40f485431891) (w 0xf544cd899904b2 0x6459640998cf6 0x78e03584608033 0x14042118ed30469)) (q (w 0x7c75e42358a4e 0x24946a1892284b3 0x10e15c80428563 0x85a1a3c4c71925) (w 0x182c044434b8076 0x2932018c0310c12 0xb046894089882a 0x344c3378860869b))) (q (q (w 0x22721c5c5d906df 0x1040b443999d12 0x4d413f404182d6 0x5ac1dd804082d7) (w 0x9fe0b581528083 0xff424b82ad010d 0x5ac1dd827f029e 0x6e445b88c9029f)) (q (w 0xe0c0a582eb0366 0xe8e06388a084ff 0x9fe48580bd04fe 0x1cdc4ce894b02d9) (w 0x21a443983a98f2e 0x32cc1e1c87510d6 0x44508be7078f 0x5c45ee82948797)))) (q (q (q (w 0x2cc4d543ed8a02 0xe0c0dc800f136a 0x1eb41e082c11032 0x88e46488ff0446) (w 0x14f413f83cb07da 0x22841e382bd0032 0xaf429e827f0002 0x3c4007427f8032)) (q (w 0xf4418080f181e6 0x27d468f8a5103c2 0xf1e00083c68797 0x242a1f6c0b302d1) (w 0x22a13fc8ef04fe 0xbcc17a86cd0762 0x23bc190890a8117 0x9fe59682bd04fe))) (q (q (w 0x9de1c1827713c9 0x11a629285f315b9 0xe34528813b1421 0x120e11c821e88f7) (w 0x6e41098dc51191 0x25ac000867f05d6 0xeba109c0190a7a 0x84a1d7c34907b6)) (q (w 0x122605e82138706 0x152c6b481d704e1 0x6ec1168923067e 0x21ac414819f0366) (w 0xbe219fc869145a 0xff410b83950396 0xb8c15982c3136a 0x38740258611067e)))))) (q (q (q (q (q (w 0x14e429a84f90842 0x1e5c019853d1192 0x12e434894b10ea 0x12a155c2ab1105) (w 0x249c3408c4b0a52 0x261c28584390556 0x22dc007806701d6 0x4280867f1192)) (q (w 0x122400c853d12d6 0x84c06f80d701ba 0x25ac10982230706 0x413f8975057a) (w 0x46a025c0190a7a 0xeba109c06701d6 0x242a060c0cd0182 0xa8c1dd404b8096))) (q (q (w 0x88e6b38407019b 0x12e596804b11dd 0xbdc2c0825f03b9 0xd4213fc3a11932) (w 0x186c27382350516 0x1f344278413085a 0x1d7c3bb86ff0e52 0xe40ee87590eba)) (q (w 0xbdc2c0825f0576 0x77627c8c9905e6 0x3a11ac40f1c29 0xf241e542ab81e6) (w 0x6429e88c9057a 0x1bfc3ac827e8577 0x2e5c17b80c90072 0x23fc1d083c7030a)))) (q (q (q (w 0x1e5c00088a10576 0x1a04434896110ea 0x61600c85010096 0x9fe05f80c907b5) (w 0x21ac4ce800103b9 0x215c43489611296 0x2e5c29c853510e2 0x1a0443a87970742)) (q (w 0x229a0eec5010032 0x76c10d8d690c22 0xdec528825503c2 0x38c0dc802116be) (w 0xb0421683db0156 0x38a010c89f1136 0x7a42ec80b11aba 0x843de41db8716))) (q (q (w 0x1f1c3bd875d08de 0x11ec04740218eee 0x105407188a30162 0x10ac452421b8022) (w 0x14d444f802103b6 0x86210889b0a72 0x10344528d431145 0x13e421080211b6e)) (q (w 0x86c516894b0a02 0xf2429e88951136 0x2f4c00c80011136 0x12044348e7d027a) (w 0x13b429c85351896 0x1a04435899d017a 0x6140ee85010032 0x36b2010c2bd0096))))) (q (q (q (q (w 0x38ea0c2c8691296 0x78446481db8276 0xb0468f89d314a2 0x6429e88ff064e) (w 0x4ea10dc2bd0042 0x29440bb8e0f0366 0x3c0bb83d1064e 0x37c47f88c9064e)) (q (w 0x6429e821b01ae 0x12c0ee8021057a 0x152c5f74021965a 0x39f2025c829133a) (w 0x7762148aff0d42 0x3782010c02111dd 0x86e33e8d43161e 0x174c13c8351119d))) (q (q (w 0x2f940cf821d042e 0x23340f48d431196 0x1084026811b01da 0x11f427c8db7089e) (w 0x2f406780a50a1e 0x252c3ec885709da 0x21c40c2899d1052 0x1a04435886910e6)) (q (w 0x14d429e80210a02 0x2c92052c31b0032 0x616485892712d6 0x1404048c09110f5) (w 0x29447f42bb8042 0x296280834f0576 0x2f4067850f0235 0x1ec076887b0577)))) (q (q (q (w 0x8428089171192 0xc6c05280190a7a 0x115c1638482814b 0x17ac0f4838b1a26) (w 0x14040528090857b 0x446e88ff0042 0x4ec541822c8123 0x32bc15c8b78814b)) (q (w 0x21d4434878b1296 0x14d401085010d02 0x2ef41f542f98032 0x1bc1f680e4867f) (w 0x261c658896b0782 0x10e417c850b1216 0x8416680010cfe 0x14f446480ed0a66))) (q (q (w 0x2492072c13d0032 0x7c68983db1d32 0x32bc16e82b30572 0x105a17cc46f06d6) (w 0x3c3088d690022 0x72c0f480b3124a 0x242c1e08dc902d2 0x1e2c51682f9030a)) (q (w 0x1404340887510d2 0x36c43b887bb0032 0x2324076831b1af2 0x84166813d0cfe) (w 0x64c17c890a82d3 0x120473e80e502d2 0x14d4299802109ca 0x1e2c46480ed0a72))))))))) (q (q (q (q (q (q (q (q (w 0x14f418d868110ea 0x35e2072c5010032 0x312c05e80cf0a1e 0xc6c46480ed01ca) (w 0x6429e80210cfe 0x1212072c8ff0122 0x8400085010f42 0x21d439b801909ca)) (q (w 0x21a44a5886b133a 0x24445085010d0e 0x388c450409181ca 0x39401085010122) (w 0x3962408e7c8123 0x23720b4cb6b0801 0x13ca048c0010122 0xdba0c2c4251626))) (q (q (w 0x24459642f98ba6 0x8c0e482188123 0xdbe033800e869f 0x1f743cc85670d15) (w 0x1b341d587291a66 0xbcc3ac875f04ba 0x1404212808b05ea 0x427c8539056a)) (q (w 0x21d43cb886b00c2 0x24434388691296 0xebe00c80210a02 0x1f343ee857f0859) (w 0xbd4179875d0d9a 0x22e27c85390116 0x18415a8001075e 0x1e5c434894b10d6)))) (q (q (q (w 0x64280868710ea 0xebe59680910042 0x14d429c82350115 0x21a44a582b50002) (w 0x139c00c88750f2e 0xebc27580c300c2 0x244343886b133a 0x659680210a02)) (q (w 0x666db899715c9 0x22a2010c5d71a31 0x272045c8bf018e 0x246160893f0cf6) (w 0x28ec46080c71155 0x27605e82ed07ba 0x28da1d7c0bd141d 0x449443c7982e))) (q (q (w 0xe8e1d188b68793 0xf740dc83af146e 0x2f41e48677152a 0x2ec21d7c6c907c2) (w 0x9cc58743cb932e 0xe2c6898e050602 0xebc477438b83d2 0x24fc097808a875f)) (q (w 0x2f416089d313ea 0x19c405c800e825f 0xc0c0f483ed8aa2 0x1aa438583cd16ce) (w 0x2a544e981b9013a 0x2964507812f0cee 0xf8405e80010582 0x244a04ec3af11de))))) (q (q (q (q (w 0xf72097c0bd17b6 0xebe16089d3187e 0xff654a81b9146d 0xe6406383831165) (w 0xb9450783af07fa 0xbb4160812f0cee 0x4be47786c9017a 0xc240638005146d)) (q (w 0x24448988bf0116 0x1605e82ed127e 0x4f41c081191229 0x31c51b889c8117) (w 0xe0c48a88b30e16 0xb944e981b90116 0x2f41608005152a 0x404e812f11de))) (q (q (w 0x4ec1bc8286800b 0xd2c07a408b87a2 0x784181808b04ce 0x22e33b82c106f2) (w 0x1a8430b861504e1 0x2ba41d686d70cba 0x1ffc3868829111a 0x376c29e88a709ee)) (q (w 0x392048c8a3112a 0x13b436b85170956 0x2674446815f02c2 0x201c3ff870d0e8a) (w 0x14f40bc8b051c12 0xe5404888c9013b 0x67c15580f516ce 0x3841c78ab1011e)))) (q (q (q (w 0x4f40028a0f01b2 0xeba08cc3c91766 0x46418381e718e6 0xf2433b82c10d92) (w 0x364170808a8233 0x2d9c1e6892a8117 0x2ac40d982ab01ea 0x4be07080d90116)) (q (w 0x4bc138cafb060d 0x46450780d901c2 0xf2433b82c11766 0x2ba45238e088233) (w 0x19c434f88c90a7a 0xb0452c86770aa2 0x2bc422b8434850f 0x175c34d821f0b2a))) (q (q (w 0x3d405c82870613 0x12ac52642878cee 0x13b436b8017024e 0x223407e815f02c2) (w 0x1c3439b8745133a 0x14a429388070ffe 0x5e404e8b051c12 0xa1c01988c90a7a)) (q (w 0x29444fe80910e86 0xe5417f813b06a6 0x274c1728a590cee 0xff454a819f0582) (w 0xfb200bc0050792 0x2460f081e906ae 0x6e400b8b670606 0xb0452c8a9505ca)))))) (q (q (q (q (q (w 0x3a00bc3c90cee 0x5cc09d409d81be 0x78452840fd85fe 0x2c07e8303024f) (w 0x2c46d180e31552 0xf2433b82c1002e 0x37c52b40178232 0xa1e11a84ec82e7)) (q (w 0x154405a8b510ce1 0x2ac404780e30366 0xebc0b98a511552 0xd34400830703ce) (w 0x19dc16086c9002e 0xd7200bc1190792 0x19c449086b50bda 0xb0449c85511906))) (q (q (w 0x2e418489330cee 0x29444fe800f0e86 0x29641818353079a 0x67c16089d305ca) (w 0x19dc54a81b9146e 0xb9452c86770122 0x24654a81b90582 0x17b449c8c831241)) (q (w 0x27f4499821f0bae 0x79c01d8353079a 0x274c0cf809116ce 0xb0452c8a9505ca) (w 0x276058809c8123 0x27407180fd01e9 0x2aa4007409d8162 0xb04181809d016b)))) (q (q (q (w 0x24409380b10cee 0xf2408c8017000a 0x5c04880b1016a 0x38a04ec0050792) (w 0x2d6058800901de 0xf240028091013a 0xb9200bc0170232 0x2004528409194a2)) (q (w 0xd6c007409d8cee 0x23c0d98551045a 0x24404e8aa91562 0x124c400830703ce) (w 0x19dc00b809d869a 0x1d6a00bc2c10792 0x316c73c8c95076a 0x6cc6128d2b126e))) (q (q (w 0x28e449d82e3033e 0x13b41d6840d123e 0x26744148837111a 0x38243ff88030e1a) (w 0xec599893f0a7a 0x364007803303ce 0x3c445488d117b6 0xb0417681f9146e)) (q (w 0xe0404789311286 0xb0405040b98002 0x39140d98c248143 0x3c0f383070602) (w 0x250c05c80a101b2 0xb0400089130702 0x16544e1890e8143 0x1b5c2f6860f06ba))))) (q (q (q (q (w 0x1c344ce888d14ee 0x231c29e8e090ffe 0x79c0798047072a 0x2e644e800f16ce) (w 0x30945b382ab01e9 0x23c09781b30172 0x36406e808b1562 0x364070827101c2)) (q (w 0x140508677141e 0x3502002c0170582 0x2c405a800f01be 0x22e000891317b6) (w 0x79c1af80b3001d 0x19945088301045a 0x383c0d98c3f184a 0x2f6c045838316be))) (q (q (w 0x22e16080011226 0x2861608383198d 0x2aa4071810718ad 0x242c05080b10706) (w 0x272050c08b0cee 0x284160808b0cee 0x164778017000a 0xaf400bc03f043d)) (q (w 0x2c3c25a822d054e 0x2554430869b04e6 0xb1c33783010bae 0xa1a01fc677060e) (w 0x142468e408b933a 0x2865858bb0813b 0x1a6c059c5ed122d 0x13fc27e83c90cee)))) (q (q (q (w 0x175c6314005800a 0x3860db8ab68173 0x1418e830f11ed 0x1e412d40058002) (w 0x67c05e8a0c81e7 0x164a07ec2e305ca 0x33c427641198c4a 0x4be3ff84f8824f)) (q (w 0x5ce1168a791725 0x79e2768abb12ad 0x39f2138c29b0441 0x30427642878822) (w 0x252c252899d1b5a 0xe841f787af0f62 0xa6e0bf8ac08183 0x4a2153c0bd1581))) (q (q (w 0x57c36b828b0956 0x1d1444683ef02c2 0x13dc403870d0f6e 0x2a02094c1750a7a) (w 0x1c34242411d823a 0x1e3c3ca899d0e6a 0x12942118c8c82bf 0x17fc2ef856c82c3)) (q (w 0xaf61c78b228557 0x8b217fc60b0459 0x29446938b41156e 0xc2610e822104ca) (w 0xd2e0dd807b0bca 0xd5e0bf83a116c9 0x13b46d68def0691 0x2674386888b1502))))))) (q (q (q (q (q (q (w 0x2ec44198839106e 0xd6e1d084250c22 0x311a138c5e904e1 0xd7e1bc822d0586) (w 0x7da1c0c41f08cd 0xb9c1328d1b0092 0x1ec2f68de3043a 0x277433a86690a12)) (q (w 0x11c4257838083ef 0x10341ad438188ca 0x22dc492890b124e 0x209a1adc8ff122e) (w 0x30cc2af853314a6 0x219435f84710be6 0x149408e43998dce 0x10342a584250732))) (q (q (w 0x19b448b89251256 0x175c08ec35b05ce 0xbac1c182bd0bd2 0x87403380208733) (w 0xe64686811d03ca 0xb9c52883830cd2 0x47615e82eb168e 0x101a050c0a109d9)) (q (w 0xb8c08982c3136a 0xe661c18c570dea 0x45410e81eb001d 0xd6c1d6c5d715c6) (w 0x35c15e8d970732 0x9c4528439981be 0x17a4379869d022a 0x19d4722838306b6)))) (q (q (q (w 0x24f2138c2bd0732 0x183c299863b1b8e 0x36a42af84f30892 0x20ac492854b084a) (w 0x1fdc4a58a2d0fae 0x245c20684ed0fe2 0x35c6cb83ad017a 0x19cc495435b81be)) (q (w 0x474138835b0733 0x9c63db885c823b 0x87a08ec11d1245 0x841adc26900ce) (w 0x311c0f2866f0b26 0xdfa1afc38f06be 0x24921bfcb211416 0x30b21d6c19f1012))) (q (q (w 0x158a1d7cba50c1a 0xeb448b43b5905a 0xfb600283c9023a 0xd7e2eb81b306bd) (w 0x252c2528dad1a1d 0x2ac5068563104e 0x1034010800f0a92 0x3040c088908157)) (q (w 0x19c10f82790532 0x10342eb85270156 0x1b4c307859280cf 0x19742a489610157) (w 0x19c54083b50fe2 0xd841bd8a51151e 0x10340dc81b3033e 0xd7c45b8d97124e))))) (q (q (q (q (w 0x242c373892b0742 0x19e2eb86970dea 0x2a3c007835b12a9 0xb9416182c5045a) (w 0x175c0dc81b300ce 0x47447f83ed122e 0xeb2033c0050792 0x19c48b83c90cea)) (q (w 0x19e00283c9023a 0x3c1d081eb0155 0x1a5c37a892b1216 0x1fc44b089250bae) (w 0x2834276865d0a92 0xebc48b840d1906 0x2492055cd9711fe 0x2ac48b86751906))) (q (q (w 0x19c05e80d705c2 0x4740dc81b3033e 0x19e49180050792 0xbac5a386bb0ad9) (w 0x3060dd83088157 0x1be060806f06dd 0xf2403385e30de2 0x2144645846680cf)) (q (w 0x18445068a2d0812 0x24ac493854b1762 0x2f449186f3124a 0x11c10f8cef04f2) (w 0xe0421084370092 0x7dc0cf81b908ca 0x19a433980c10d3a 0x277403d850915ae)))) (q (q (q (w 0xf2400280670bda 0x158c5688644808f 0x87c414885104f2 0x2ec40248833145a) (w 0x11941c08421086e 0x67c0dc854b0c22 0x248c4958925124e 0x25fc06086f303ee)) (q (w 0x245c2f6807b15ae 0x11c27e84ff1a0e 0x13b2023c3c9000a 0x19e20684251636) (w 0x4763fd866110c5 0xbca14cc0391b95 0x1dac27c42e18f1e 0x1cd438680ff0202))) (q (q (w 0x36dc52389588613 0xd7e712880686b7 0x1a72057c131015d 0x79a098c5e90de6) (w 0x33aa1b7c0c702fe 0x18ec49343ad8cea 0x20dc2af84491b52 0x1ffc40188290fae)) (q (w 0x24942a5842509f2 0x10342868131075a 0xf6a1f6c0470792 0x10ac237894f03be) (w 0x2b0428985390e5a 0x5fc4ae895712b6 0x253c4a5843e87df 0x2b0439684290a4e)))))) (q (q (q (q (q (w 0x5fc4ab895d12b6 0xfb61f6891687fb 0x248a209c17f07e1 0xb46b543ed87da) (w 0xb9c016c56f0ada 0x1a6a173c6670cd2 0x178c0dd82e70a1a 0xfb602383c907da)) (q (w 0x201220bc73112ad 0x251221fc42b03b2 0x349461e8471083e 0x271c219859504d2) (w 0x78a0f5c06b03d6 0x286a0f1c431099e 0x2282218c6730dce 0xb0c4d84457808e))) (q (q (w 0x2e5a23dc2e505d6 0xf6e1ed83090f2a 0x24943c7804b08dd 0xcc0f582f304fe) (w 0x14e429a82b31b2e 0x259417289b3001e 0xe841c7894313b6 0x17b447f89230746)) (q (w 0x3a241c0bd0d92 0xe3c4a189db03d6 0xdc01c89508913 0x5fc64d85291c3a) (w 0x19d46cb8489116e 0x125e2f68439124a 0x127e208848715c1 0x39f41b7841507dd)))) (q (q (q (w 0x1b2424b854b093e 0x249224bc9230742 0x96c36981eb0b02 0x1e40e5865f001e) (w 0x13e41c7894313b6 0x22dc44882f705e6 0x60c3cb894b12c2 0x2b043fd87f102fe)) (q (w 0x14e429a849709d6 0x17b447f83a112ca 0x10c449584830d92 0x2f4234425b8bda) (w 0x152c3608c9d033e 0x24943328e451366 0x242c05c86970706 0x1a5a234c92312de))) (q (q (w 0x120e37a8c9d0cca 0x1422b825b08d1 0xf241f685ed008e 0x184c0eb858484b7) (w 0x22dc1ab890a88af 0x2f406c83610706 0x3c162886705c6 0xb160dd88ff1256)) (q (w 0x10c403580731142 0xfb42f6825b0182 0x1602383c9000a 0x141abc5031141) (w 0x34242734005808e 0x1600288ee808f 0xf6c01c879505ed 0x1c6c0bf8c9b0612))))) (q (q (q (q (w 0x1054272846f1cfa 0x3872184c5030822 0x13e433080391b72 0x252c41582f705e6) (w 0x1fec3f887f70f2e 0x24a21edc50309ce 0x1600080050652 0xfb654089811b59)) (q (w 0x476273811d0ac5 0x40a01cc03905ed 0x16414981038e62 0x36b42138b1280b3) (w 0x11bc211894c88d3 0x2dba13fc46904fe 0x60c02c44978c1e 0x129e00288ee80b3))) (q (q (w 0x1c3441b888d0db1 0x14e430c84f31006 0x367c49344a98852 0x286a264c8ff0957) (w 0x141e2f181bb05ce 0x1be37885df00dd 0x2ce2285c40d06dd 0x1474298451594a2)) (q (w 0xb2290c4950a33 0xc22016ccb51682 0x6ec15543098a6a 0x141e19485068a6f) (w 0x1bba29dc5ed0a19 0x14fe495890b0a1a 0x245a2a6c50912fd 0x1e45f8455189fe)))) (q (q (q (w 0xeec23a819d086e 0x181457a89e70a62 0x26cc59c814d092a 0xe0c20383ff0d82) (w 0xabc241850d0cca 0x17a40988d971216 0xbca0cec3290172 0x200c3cb88371c4e)) (q (w 0xeea241cdb7100e 0x155e36084010c16 0x20243ff899d18b9 0x152c20684ff1b6e) (w 0x13b416885628abb 0xb464ce88290fba 0x255425a8239002d 0x7a468982f9058e))) (q (q (w 0x12d60d68a0885f3 0x13e429c80371c39 0x1cbc3ff81011c12 0x35441d2833e806f) (w 0x1e2c16e81ab035a 0x2e1c3d888870ff6 0x3a5473141ad89da 0xfa19fc0371c12)) (q (w 0xb3c3f8403f83d2 0x15ca167c4ed141a 0x157e2f281bd0836 0x159e3db878b08f1) (w 0x12122b8c78510a9 0x1e244a58735142e 0x16064a4857f8f02 0x19dc2a781e90041)))))))) (q (q (q (q (q (w 0x7c00a81268b0b 0x163609d8e128b17 0x160c1ca865d06b5 0x200c0e588370602) (w 0xd6e3088db71826 0xa622e5c6670add 0x13e427b82f50942 0x175c2f6891a8533)) (q (w 0x11a401a8abc8b9b 0x280c6574035884e 0xa8c1fd8040884f 0xfec0b581548083) (w 0x197425644698546 0x8941148098895b 0x56c12040998636 0x13ac5828ac10ff6))) (q (q (w 0x10342bf42258196 0xad40658949193e 0x174e0bc80fe8483 0x36422ecc53309ed) (w 0x299442c45df8bc6 0x32c2c045e992c6 0x17ae3088da88b03 0x15322f8c31d0171)) (q (w 0x178c34b454d8666 0x22ac2f18a148bf3 0x82300c8a30a1a 0x153448c40218cea) (w 0x5c420046139146 0x8dc5db4619872a 0x36ca12ec2f504ba 0x1974574461b8856)))) (q (q (q (w 0x67c414888d0ac6 0x2da468087ff0e1a 0x187629e840d021a 0x72c4ac83951c75) (w 0x25842c185890cba 0x160e3088425145a 0x76c0db82a5042d 0x1844241421780ea)) (q (w 0x394a30fc3a10907 0x13b231dc21f129e 0x267416c8ebd003e 0xfdc6eb464793fe) (w 0x21c234417782ee 0x12ec2a284730a5a 0xfdc020816b135e 0xe241a082a3055a))) (q (q (w 0x3362020c1991c66 0x1c4c1f540878bca 0x11f4365863e82d7 0x139c1b487dd0bfa) (w 0x11e4705884308de 0x36b427c8d47062e 0x253c42b870d0f5e 0x7e417987930f2a)) (q (w 0x14d429c83a1056a 0x129c061899d13fe 0x39f2151c3a10906 0xa8c27684eb0816) (w 0xb8429a8539133a 0xa8e1d084a7056a 0xc5e2128a4918b5 0x13aa1a0c3a112c9))))) (q (w 0x267465784ed050e 0x1044044428793fe 0x13e400f87be8113 0x32bc16c84ed09d6) (w 0x1e544ff899d0e1a 0x7e15a82f30f1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(2,99517144563764),(3,15238406774648604123174),(5,86871620378757),(9,67102024383988087071866910),(11,574466445287720547932240683174),(12,463926292862541862),(13,421971237936866459912162554896454367887364),(14,9408839369072419717160),(15,247615211934937109173467783188),(16,75264155684696198229573766),(17,8560118009301034123397),(20,108313439240333),(22,4706086065038592513243473882980516),(24,4807498111846854990457324042256517),(26,31435318265737491308232711),(27,8437796862720002593416746069336084),(28,1396154921308839943),(31,76775977064510341225193622),(32,23478202560087931081756566494811491764684949880967),(33,15975119075657098887187),(35,7221379695507185025315167980421188),(37,15385052988466640126029),(44,34155401359868758153437201),(48,1697905441721720839),(50,7969822189595405721735),(51,463926292862541844),(54,106113677860892),(55,8892362069009889566873),(63,1148550411634647206),(67,9408879935013365555335),(68,3726647669741376913414),(69,1032469196841926756299633213446),(71,1031427681043259561),(72,828761849185288340),(74,9445602261634590695569),(76,633902377990376540390036807830),(77,846781213448190243819950931972),(78,75263048690883548272599190),(80,314470925933374894228304855060),(81,77380661164111953577476256),(82,549700692219197856098387468438),(83,62870636590031125970272392),(85,77682044230915607592468628),(86,111225344855152482161532969),(87,8782981583766301236882385573937171),(89,136904835407944),(90,824244503850426503),(92,1153058409308160169),(93,100067639189659),(96,8560320675683117637768),(98,10330573027183696257049),(102,869299743322611871),(105,15717068780756244143063044),(106,86321931657350),(112,1044961022799356073),(114,418884248603762716),(120,100615985488004),(121,8892235968219517862033),(126,3813548622131431906525350036439108),(129,26598766387500991408971784),(136,9408839382824167743641),(140,74357830281905344559308966),(142,7220795340956937572555504459636772),(147,396354152281833480),(148,21103786563271171024261435205485846557),(149,314470926191642825358326612016),(151,27918008390),(152,1121528812863422633),(156,9224371956933029240979),(157,105015642783903),(159,30528845261952103863279645),(161,96716463925149483609071637),(162,11806335077677747380245),(164,1040457421158785193),(165,106113676853276),(167,32071438946930506450827577905814601860),(168,1080962876816883733),(174,8412584591855373287478),(175,1400674465599397908),(176,314470925970209831183125651464),(177,42540468498594596359171010448174882968),(178,76774132205442189797539982),(180,9445602264933327028384),(181,279807093712908628154984661040),(182,71286788699943491351552011331432554516),(183,170427993604115),(185,77075957791451526288629917),(187,636371305011495085190262497415),(189,9445881518898831409310),(194,31435871762646291093946376),(195,108202919607636518030991401),(196,7121258456903374897173),(206,77380440019352001879146560),(209,98966516727829),(212,13134550210374361489413),(213,11363649248705133256724),(214,21103969137147671798867957007257862150),(226,8744788114220317450372),(227,75264044833085625088704680),(237,6752283043033477537945),(238,7748194939520871445319630086266908),(239,124833028428547197332021267),(241,72846340853387245947003015),(243,396354152751636500),(245,42207857218949957472717436195311771780),(251,5050884552722491726177110041329817),(253,56830176142110899200458651301069398036),(256,1026919681288339477),(264,833265998501306502),(265,55616823422433217687486599),(266,1085493417432391844),(267,567032155332675969430693552273),(269,76775645023141753464930473),(273,633883637721715633571730022553),(274,3394597256569892888601),(275,869293694934786069),(280,77380476912868189261078709),(281,170436516626485),(282,3320765254175459262470),(284,132503634845865),(285,846777897162530853),(286,1130533264413204676),(287,60487095108637490171915278097915912212),(288,3246955752734719385625),(296,8744747577974843482260),(299,77075810226505036154003609),(300,6896266879848449693634217877061638),(301,68915560935097436339896372),(302,6287858957367055425590093871882270),(304,8377645419076633698935208963096617),(305,128452426897000134244352014),(310,27038940069580326877654232629610338278855155957764),(312,3023169),(315,9445723863772533530772),(318,250081419057316350360830394372),(319,2109593454586017357961199542771720),(320,9408708773487171674260),(321,140202699489439),(322,15680241429891399876656),(323,8458014895814760133204171341316116),(324,7121289988698977501284),(326,9408924951217289207977),(330,106113676853272),(332,6937351638104083572179827328958468),(333,3394597262065840365588),(334,106115355779217),(335,132504104681649),(337,230051983825157293808184467660813602578460),(339,671086927918923801),(340,108203546837467422882455593),(341,1085493419445657764),(344,891813342875533412),(349,55616233081574211612557333),(350,828761848245624985),(351,1022660578643487147123047915570),(354,42207633993587262457517901570793734169),(357,31435318265738591692029960),(359,2474711493702668054280732106203156),(360,1032478868838883080231625195573),(368,228702579777586),(371,74659729681887830950191268),(375,77378373754334915199312032),(376,1148524020200972448),(380,596757225156387524140149842070),(381,9408961004756541432034),(383,130307497345198),(384,855785096552431766),(388,1416234809969399535806182248952545770842947609),(395,38387564200847579227430974),(415,566286685629350283826627757703036148006916),(416,572008835628671031),(417,77378373745326616365834400),(418,9445602261634724995232),(419,111225344864159680946511889),(420,418877648245268486),(421,8449514110451293954201),(422,8523224525002711048342),(423,574473093789347045242760929446),(424,111225344837133136722001948),(427,1245273),(428,5152281742740121736583994464714894),(429,3732416498465690024694163004129353),(430,1153058409375260853),(431,1544783052377587720),(434,13134568226422474448932),(435,1582206233910950012504273382850564),(439,396354154966261785),(440,8296273140182238024193367358095366),(441,1031430430090764457),(442,819754098428919829),(444,103915996954781),(446,12685000861),(447,5192762379606865021731409528291396),(448,70126110225837436143992964),(450,1062975421308764229),(453,628946084029451144145503854742),(460,16712130686),(465,10470227989),(468,8783345636980634400240792974336020),(470,1121523315305283753),(471,9408961005855784272044),(474,31435797993686594795110436),(475,69218419646861845674139796),(477,106115691282591),(478,140200686117036),(481,13909389997371168071700),(482,10469416981),(483,824258248953766039),(484,2031720),(485,12655038453846748471366),(486,140200551833772),(493,1260133678131325015333385981945354528905158681),(494,628947895979257966596365402260),(502,454914145805475847),(503,172880558194176511808024762687912895741956),(506,77378373745326616365760657),(510,20937430239702020023412677609206743044),(521,11806208975237974040601),(523,2398355979149565435924),(531,1535763210618421277),(536,1148554809747873961),(543,3837386686475878719495),(550,59489240672820323180530519413730222121),(555,108203030288100962167349295),(558,1153043558853689374),(562,70126110225834137407783044),(565,1040457421158686884),(567,224306412503116),(572,435612606965040863805064487948814198652934),(573,6936804533563708219540),(578,103375702624083794083389460),(580,42207857218949957472717436196117356701),(584,140751247286460),(585,1121500773102297238),(587,9076843046387611910255),(588,1819489987679658030),(591,31435797993687144550998036),(593,12080840725),(594,15237582624165078884425),(595,11342250036),(596,4685941425714227699774),(597,1153058406086811760),(598,12655020437799038672966),(602,30528623878501374330306565),(612,1153058405146820662),(614,140202632290487),(620,4868288397835182769117675557847176),(623,72846340749789059542712456),(624,9224480046622554079378),(634,188029843783768),(642,1878041181351747609),(643,9445854487954010316969),(645,3726638659793074757657),(647,88520953937948),(650,9445858998152653611182),(652,122610379227292),(653,15495814512753783824410),(655,10921215642752396894246),(656,130307094978716),(657,8560158544446727987336),(667,1085493419445756073),(669,1121524414883897496),(671,9187379369798102138944),(678,1153058407294771353),(680,1638489),(683,633900866427318698925270237343),(686,549495786166624309),(687,1062975419631083653),(691,71946493673769882459112421467768373254),(696,3023157),(702,402913099869169875388582631721283182804996),(703,1391667266344656916),(704,3689745164498159181849),(705,68625107381825543919410542096742670409),(706,75264155698206998051233926),(709,396337109851602949),(710,9187302802008508194966),(711,26598766378493792154230804),(714,1071984270166769830),(716,1148554810352246968),(717,846822926480880854652949348440),(741,1112516666678870180),(742,1121524411662123080),(745,10330573033780765990932),(748,22953058392),(751,1153058409173934249),(756,2693539922473329770527),(757,108203546837467972772864073),(760,1153058409308151977),(764,9445854497301805334697),(765,9408866420359413891126),(768,633900563125844532806663569432),(771,633898146676441616215547707565),(777,77380439960798605022396440),(780,9445602263833814491169),(781,3800434644936837709828),(782,173624113338484269418932996093139161770798152080171039),(783,314470925970277389575180001335),(797,68626101257039462554892436382337654837),(798,7261835529744121302002566739337252),(803,8458012419329628244227709013737478),(805,9408947495604309131445),(817,235303676428338),(838,9187591057124946780308),(857,17176112163815364877373998246383124202785454930905585951113237),(872,210015244632155),(876,7748766872050519959116362566647870),(880,1153061708313116862),(881,4624854909797813294788254985568404),(886,1148554810352263352),(887,1148554808674230456),(893,213856219611140),(894,1396185707164516383),(895,216055242866692),(896,218254266122244),(897,257510268550930178411675828260),(898,1878028534149185555),(899,222652312633348),(900,229254349127748),(902,3514711),(903,1544804497485185079),(904,170428463505461),(906,2793769),(914,1932071729677631507),(915,89767428043307229095829545),(921,10367538566328553340936),(922,3514649),(923,3547417),(924,3219739),(930,3547423),(932,11363487112520337170452),(933,17248010304),(935,3219749),(937,12079800341),(946,3449129),(947,3481897),(948,3547433),(954,224854020571180),(957,222657145061452),(961,2531609),(965,3547445),(966,2548009),(968,3137847),(971,3547447),(987,3547457),(990,30226466255621554296102916),(1002,3449161),(1003,3481929),(1004,3514697),(1007,9076843046387410583591),(1011,3318097),(1012,3318109),(1014,8523251547150365327510),(1017,279807698323500489295457026068),(1018,3449173),(1020,32644834507276465109278756),(1022,9445881484811622039727),(1026,31435871735614796986769446),(1032,9408870908021760762016),(1038,881506399244266231986032812052),(1039,107598382910851808959569961),(1040,126034354072493372836585513),(1041,1026930674324283433),(1042,1955584580685928644612),(1044,3416421),(1045,3481957),(1048,10957861432924002099238),(1050,314470019275912684102266372134),(1051,3481959),(1055,881518488354874911593370779676),(1060,762589200042650530363560067078),(1067,3481969),(1071,227057339220018),(1072,8560329705973257527465),(1073,238048428613682),(1074,9445858997602831007948),(1075,8449437547607555735699),(1078,14942110420226847948804),(1079,38387453479834795660148768),(1086,77380661380311127192035504),(1087,77380661380311127124476073),(1088,633902378211913122306214772894),(1111,98966515687445),(1138,833231906056503320),(1184,8855473083358559150134),(1185,6936804533563372576901),(1186,69823140833611887920095368),(1187,3023205),(1188,1387141674270367769),(1189,3383639),(1191,3383607),(1192,26598655675505854201929736),(1194,1071984270166614182),(1195,153933775577108),(1196,14093884496544566927422),(1197,38485054660628),(1198,423386745632137236),(1199,186923151335444),(1200,3383679),(1201,22951829574),(1202,572008835628646455),(1203,572005535348875295),(1204,69823887761439),(1206,1067452075250319412),(1207,17249017920),(1208,9187523502580310417472),(1209,75264524646615216928915640),(1210,833250047998459944),(1211,136903761535048),(1212,119307280253000),(1213,119305065267224),(1214,140202498072764),(1215,9445854480807251869865),(1217,9445854491803374813368),(1218,1391648023146627120),(1221,140202498072757),(1222,544987236656513044),(1223,7969822171451248672808),(1225,972846796798476360),(1228,9408668240539762811030),(1229,9408668240540568117398),(1230,3416405),(1231,8596867351469420511256),(1232,833201119059836952),(1233,1337598229742911508),(1234,833265441161150488),(1235,140754603049148),(1236,1724914395572043824),(1238,125352446599271),(1241,1112492474403037332),(1242,106115355779241),(1243,8006697660043565269044),(1244,6825997952931338715164),(1245,77380144655277889508679840),(1246,67101249760377172994998414),(1247,9445602263833815408807),(1251,8523301086745796616327),(1252,3023207),(1253,1121515067961434281),(1254,1153054011127726268),(1255,140753327587507),(1256,8449455563656138211497),(1258,3320765255823988736044),(1260,1153058408301527223),(1261,846777897163399315),(1262,1121531560635736217),(1264,77380661380311127191584943),(1265,77380661380308927967002799),(1266,1153058958325850293),(1268,20737630296),(1269,4464508412845046923284),(1275,8855464075059792781364),(1276,1153058958325751965),(1277,1153042463503818926),(1278,105015844151461),(1279,3416373),(1280,1153054009516851357),(1281,2793781),(1282,1535756613347213332),(1283,3246933230887956152340),(1284,3246933231987669106708),(1286,31435797993684394429415444),(1287,828762948898103444),(1288,7010591510958125162646),(1289,279804976653788186213557207060),(1291,3514709),(1292,140204444549304),(1295,88521223381022),(1296,140752253198397),(1297,9372026978707803414633),(1299,8855464076159304409142),(1300,66526359617556),(1301,8120729620),(1302,3383655),(1303,72846340749789059542728840),(1305,8855464068462723014696),(1306,27716730968),(1307,100615582834820),(1310,9445602261634255134873),(1311,1121498015665127448),(1313,2576123542324171682469133957726216),(1314,3449175),(1319,31131979875570177766735876),(1320,12685058222),(1322,124523528839379409598750790),(1323,815235655193903236),(1325,3837377681476855341064),(1326,1044961022799618244),(1327,1044961022799618212),(1328,1396149973036736550),(1329,107598235332395619655786537),(1333,89464680070542517336350758),(1334,8449433044008532385925),(1335,828762948898103429),(1336,11437553318590417379366),(1337,107598124629397786098835497),(1339,102767107283366575902031892),(1341,423386747175845926),(1342,1153058409375654104),(1343,9445602261634255151261),(1344,1531279404817907785),(1346,1026930678283411508),(1347,1026930678417629238),(1348,9371972920119112179817),(1349,846777897297813668),(1350,1950092727203282982),(1351,1040433780048076967),(1352,1387138925356941337),(1353,8449455563656272453805),(1355,1044961022799282245),(1356,1044961022798503973),(1357,1080989261941514281),(1360,1157562008733728868),(1361,141303955308656),(1362,2190757759251544668352068463411268),(1363,2924841),(1364,1121499673590669445),(1365,314470925933212749247080030237),(1366,1387137825643986969),(1367,69822218406319164579029124),(1369,15532901661179784798246),(1370,9187334333253817720985),(1371,1044961022799356068),(1372,102767254987942251570331668),(1374,396355253806972966),(1375,396355253806997542),(1376,414379546377396244),(1377,12544911999784931786840),(1378,117268461013918425913802756),(1379,26598766387497142648471569),(1380,1080989268317249641),(1382,1153061708850118846),(1383,945879281988109298831693619220),(1385,9187383865151929393300),(1386,1121523316177961144),(1387,1121523314298650777),(1389,9187564047075007660208),(1391,75263048623324056102576276),(1393,9187586561773535666329),(1395,17249017982),(1396,1720444884831707167),(1397,1153022671824756909),(1398,1080990362527146085),(1399,38386641715003663019458591),(1400,1040450824827363480),(1401,89466672372950071207338009),(1402,995384038536683655),(1403,633900866575054781101532160178),(1404,77380439965328049079517365),(1406,9445602263833815277713),(1407,14093884496544566927454),(1408,1121523316177813670),(1409,1531279404549349396),(1410,51683221241876),(1412,8412562077158187901096),(1414,9076694401758298259591),(1415,1144046262788087982),(1418,8781695141208258961583),(1419,279807698323500495343442067494),(1420,15200626083974682902576),(1421,22884843590),(1422,56631023443988),(1423,13171484235866900856880),(1424,7221171701026411524565569530273860),(1427,8412616116501197168692),(1428,8523224525002509770911),(1429,8120942680),(1432,75564874335441879278280861),(1434,9076843046387409870919),(1435,1035937876733272169),(1436,1153058959735431356),(1437,1121524411662204999),(1438,9076843046387410083975),(1439,9445602261634590703764),(1442,812122821762932697843544236040),(1444,1080989263015518249),(1445,628933992963136264672333250598),(1447,67102172214685994126139542),(1449,13208364209916567396390),(1450,8523251547150365401238),(1451,71939277553794800009076881),(1453,4685981958110873985062),(1454,30528845261953755143987229),(1455,846777897163571333),(1456,9445881487560468258997),(1457,9408947495607329104049),(1458,26598766387507588478738452),(1460,22952001609),(1461,12953559214),(1462,77379665039929774037074080),(1464,8560262142083443769413),(1465,1540287703718494281),(1466,65288783485255803959713940),(1469,77380661402821424854696095),(1470,4624934140076169162931527503552660),(1471,15975348768584749056008),(1472,1080994217999442085),(1473,8855504633851429560477),(1474,77380366227897947212153013),(1475,229254080528404),(1476,1153061708849987774),(1477,77379665161529163200766120),(1479,39881464807687552245538127700252852369),(1482,4021840617514677665836),(1483,170428463505427),(1484,140750105714781),(1486,846776247694557221),(1487,140752253845691),(1489,1153061708850118751),(1490,140204444328124),(1491,911158024905821670478988050469),(1492,14094708658021262041135),(1494,51509613221243524374070328495995764740),(1496,13208440776058035019846),(1497,100617461932185),(1499,38083524784862568542208030),(1504,106113677893662),(1505,103374078517965173001846791),(1510,1153061707239055519),(1514,10330573020586693566469),(1517,106115154485396),(1521,1157525167309062198),(1522,13134550210374026240036),(1524,9445723861023552995476),(1526,141295700803648),(1529,140754267373677),(1530,108312969494662),(1531,77380366173832761182691496),(1533,89464348029139843910148101),(1534,10367538570177045364744),(1535,2109588490735310581555671108583432),(1536,945862056898437423727169757278),(1538,11437445232199360462895),(1539,1720444884026376251),(1540,77380107919433871459246245),(1542,74357830281905344559374511),(1543,140203907260589),(1544,238048428613670),(1545,572019281995833382),(1546,4685765761687045447728),(1548,1062970470016843933),(1550,633899657944396606092508446908),(1551,1153054011127464123),(1552,9076883578782177681577),(1553,9445858998149767930030),(1554,106115691372716),(1555,2941239),(1556,1720506457818644542),(1557,1121528812125200541),(1558,140204444582076),(1559,4990042270533722211557799604961414),(1560,609136625549358428175966994566),(1561,633902378359608698477062373582),(1562,197366498385958),(1563,77380661420849022000029855),(1564,9408960999255694549160),(1565,1148554810352271576),(1569,121504155762756),(1574,1153061708312797356),(1575,4685927898421127274525),(1576,1153058959735431388),(1577,1148550411634352305),(1578,1148548762366910654),(1579,1121531561642565816),(1580,1121531563320475832),(1581,14093884491596093440062),(1585,1153058409375654072),(1586,1878056576125435977),(1587,1121526065091354693),(1588,9187302805307445731481),(1589,1062977070912282788),(1590,1121531563320582328),(1591,991302),(1592,1121526065091354820),(1594,9187519006128649724039),(1595,77380440041902989660061848),(1596,1860043277731438630),(1597,609136019573626447386241253544),(1598,74355948497810652570755204),(1599,1153058409308528824),(1600,140204444467390),(1601,31435871794171488485277716),(1602,3800484191129942917140),(1603,27716681798),(1607,708130115659372115452030607389),(1608,8449437548707872874653),(1610,13134590746619634556964),(1611,1531276106215915540),(1613,38485054693401),(1615,3246933234736448290836),(1618,74357719601440902302261449),(1619,9408884439714182586569),(1620,8449455563656138137748),(1622,9445881521099398504670),(1623,1387144422915194909),(1627,140203102052525),(1628,188570405363762),(1630,1148553161084362911),(1631,226505301458964),(1632,8117414155483744403489),(1633,9187325324955051303060),(1634,4501446939737518915604),(1635,9187347846801680384148),(1637,186931808337940),(1638,1153058409979633880),(1639,1153058409308528856),(1640,71335183677961894706487477),(1641,70124818773587398310961287),(1643,140200686092381),(1645,1878068121399910453),(1650,11806488200064943972400),(1651,1396185707835744309),(1652,1387212592770359321),(1654,111225344864159681416273961),(1657,9445854497302006735029),(1658,1148550411500036253),(1659,77380661380308926490812592),(1660,1062977070777794597),(1661,1121523865061089433),(1662,10921224649951651635208),(1663,9187564042126399799464),(1664,70126220762173494038659208),(1665,65289410679070554162667655),(1666,140203907653852),(1667,140204444418232),(1669,633897844075997771393242734740),(1670,1121531563320606904),(1674,1121531563320598712),(1675,1121522214787014809),(1680,69822882502617717389164677),(1681,153935184920601),(1682,1144046262788145329),(1684,8892371076208741654664),(1685,8523251547150365376678),(1686,140203907670206),(1687,9408911461862038323398),(1688,31435871794173687508795433),(1689,1837528577726980174),(1690,9408924972660920205478),(1693,887308094182588581),(1694,71335183677961894706446504),(1695,1035953266741813289),(1697,1040457421293019305),(1699,224853684822022),(1700,1080990362527146057),(1701,10920940892388331790341),(1702,1153058958325833902),(1703,633892100386920383311192031389),(1705,6789217068525815013509),(1707,1153051262214217885),(1709,1697905441721696263),(1711,70124745022643199228035236),(1714,1044961022799421613),(1718,9445881521098727342270),(1719,70126147164367077395456164),(1721,1148554810352263394),(1722,1121523865061089449),(1723,11363649242107861958661),(1725,1607840598483206217),(1726,2941237),(1727,75564874335441879613825181),(1728,169880721227796),(1729,1121531561642565785),(1731,112163609419941),(1732,9445881516150924697772),(1733,9445881516151327744183),(1734,905316443633033348),(1735,869295345544569001),(1736,1153058409375260841),(1737,77380476890271016085127188),(1738,140752186679453),(1739,1121531563320213673),(1740,633898146676459638311846748357),(1741,1535784104560762918),(1742,71335183677961896854094021),(1744,4259861581899182231492518598154868792179605508),(1747,13208904684757167489125),(1748,13208364209916567396425),(1750,188022394527751),(1751,9371702663459204046949),(1755,188023401283657),(1763,1148554810687865054),(1765,30830486416546749686530052),(1767,4685900878472160854060),(1768,9445858997602294005933),(1770,122610379243678),(1772,75264192533139553281425462),(1773,136905372393641),(1774,30829305680793252013326340),(1775,1121523314298642585),(1778,7383678542890939560975766636560425),(1779,38387564200851427920691238),(1780,188023401283591),(1781,77380439978821254500040758),(1782,140204444598494),(1783,1720444884026515518),(1784,136905774579814),(1785,423386745632170009),(1786,9445818464106941358281),(1788,14832746653),(1789,122610379243724),(1791,130881457479341632779640870),(1792,1153051260670673052),(1793,140753327849651),(1795,71939646596761015184359593),(1796,22952001561),(1798,3468384238360812789780),(1803,1121528812863422647),(1804,1071983720276615337),(1806,30830929165428868883472390),(1807,11437445230550093045801),(1808,1396172513494884393),(1813,38387195256937462955900969),(1814,1630329),(1815,1062977070778040357),(1816,71335183677961894102401192),(1818,846828064673895681848946450520),(1819,819750800968704151),(1822,126457663250583),(1823,11363487112520941248532),(1824,51510160846302823079829717666335080452),(1825,1441240395807178800),(1826,1112492474403037348),(1827,402911604487585484466286757983533620412420),(1829,11806488200064944005168),(1830,3800484193328966434857),(1831,272378244514577812723161440294),(1832,8560118009301034123301),(1833,11437733496661043765301),(1835,4685981958109867204649),(1836,124826276857168574034665513),(1837,38387896287281850478166086),(1839,59485062437019034444343754795411193860),(1842,1720444884026400827),(1843,1032553218108844285700791181360),(1844,812120101089506725772176728089),(1845,13221437460),(1846,188022394003463),(1849,1819524072808636460),(1850,108203546837467972772610086),(1853,7969898772228406386757),(1854,418884248603820060),(1856,10330573020586223763463),(1866,15090976939997728489476),(1869,122115601665567491860471852),(1876,5679688777407067278841613939580948),(1877,1825610005947025941455487165841412),(1883,3300651863962442258184686106010718856999387140),(1886,841829453106500179803148173316),(1887,1396172513025081385),(1897,405364103403053074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s801343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da1fbc4150969 0x2bc37f44699972 0x35dc03187190e72 0x327c3fd83630f16) (w 0x1054755448389da 0x5fc0c184830822 0xa1c39780ff0202 0xb3c0d644838196)) (q (w 0xae404486610cbe 0x32c0fc84830113 0x39b408042cf894e 0x1c62241c72f0ffe) (w 0x5403181af0e9e 0x5607f81010306 0x13b427580030135 0x1cb44ce86471296))) (q (q (w 0x2ab41b480150e5e 0x56065857f05ae 0x18e27680e509d5 0x3a6a04dc7071ce5) (w 0x39429586150fd2 0xb742658ba6835f 0x39cc1f183e50fce 0x6bc23686a10daa)) (q (w 0x6ac276840d0822 0x1e2c4ce8857111a 0x200c386817f0306 0x2c144ae88070ffe) (w 0x6ae25380cb1c12 0x6bc30a8369159d 0x2234276848101ca 0x1ffc386817f133a)))) (q (q (q (w 0x3824582895d0afe 0x198416d41af8196 0xa1c17043e5941a 0xad429c85350742) (w 0x13b450183e4850f 0x7642158abc85c3 0xc6c07682ba83b3 0x37d4141415982b2)) (q (w 0xf963548cad0c42 0x19e431783d71599 0xddc1dd82ee88db 0x88e0c98223070e) (w 0x7e29a83a1003d 0x32ba177c3a718b5 0x323a1ddc0cf1b02 0x182c4d344b5828e))) (q (q (w 0x6dc33782aa8977 0x3b412b80991336 0x95e1e6817a8133 0x269c361860b0a5a) (w 0x14ae29e8e0c8997 0x26745c3825905b9 0x8f435f425993fe 0x3922a2c6090832)) (q (w 0x1e2c4a445e58942 0x382423483e3100e 0x17f615a80cb12ba 0x5fc65787831a45) (w 0x1aa40b14671856a 0x248a0b1c315068a 0x1a3c2068221036e 0xa940ac812309da))))) (q (q (q (q (w 0xd1c44880750322 0x160c30887f110a2 0xfc2c68917124a 0xc7449580ed13ba) (w 0x6b415840758cee 0x10841f386cb0c22 0x120c27c83510c7e 0x1fdc4ce894b10ae)) (q (w 0x13b423e84870fe2 0x14d429c80e51cfa 0x1d445082cd0946 0x249c495853d1192) (w 0xf244b786e70de6 0x2c7456241ad894e 0x2242c582b10df6 0x7e416b82dd0572))) (q (q (w 0x120c3c585350a72 0x1fec39b8101133a 0x252c27c84211142 0x1d425184eb0fe2) (w 0x1bcc493853d1192 0x24ac25382cd12de 0x2492152c3c90dce 0x10e4212850d075a)) (q (w 0x5432f895887cf 0xf8c1f382cf0562 0x120c27c8421054a 0x1fc44ce894b12c2) (w 0x14e40fc81ad09d6 0xb34251831d0a6a 0x232403a88a10306 0x1bcc493892b0a7a)))) (q (q (q (w 0xf2425386e712de 0x1cbc0728b86835b 0x6b4152c0ff1582 0xb3425185350a72) (w 0x14f446480751142 0x1b9c37989271256 0x6b625383c912de 0xe9414585291b9d)) (q (w 0x2d942c78ac10736 0x22840d6836b02fe 0x129c16680750946 0x2324379892712de) (w 0xf24373892b0a7a 0xa4c02f844e835b 0x1c5c540835108fa 0x26743eb885708de))) (q (q (w 0x1e3c3c98d470df6 0x14e40fc8ce7006a 0x34406182b50a6a 0x129c06782a3081a) (w 0x22dc56f8917006b 0x1bcc49380bd019e 0x1b9c495853d1192 0x129c4b781ad11fe)) (q (w 0x7a02fc3c91142 0x129c02f8287850e 0x24ac4b781ad11fe 0xa1a02fc3c90dce) (w 0x6b447f805f0196 0x1b9c495896f094e 0x1614491405f8792 0xfc1d6861d01de)))))) (q (q (q (q (q (w 0xe9c18b89250bae 0x1d44ee88c9122e 0x1d633b831d1256 0x2bfc3078e191249) (w 0x1a84386888d0da2 0x6ac49181af09ee 0x25bc25380751142 0x1b9c49586f3124e)) (q (w 0x245a03ac05f0792 0xd0447f41ad80f6 0x24ac02f80750517 0x17e1e486e712de) (w 0x87201fc31d007d 0x1fec0cf87971ca6 0x11aa03ac4ed1412 0x2492151c19f0812))) (q (q (w 0x3072158c3330172 0x229433a8c2106fa 0x2cec15888a71126 0x13e46db85250842) (w 0x1e544ce870d09ce 0x23fc0678ce70f1e 0x129c02f80cb0956 0x1e5c67343e78792)) (q (w 0xf9c11a8dad100e 0x23fc29a85390186 0xf24253805f0956 0x1534098891c87cf) (w 0xf9c4bd84a30666 0x17c1e482cd0002 0x39f21f3c4a70196 0x1f4422484e7098a)))) (q (q (q (w 0x85c448444f8fe2 0x17ac46488ff1246 0x72c4288837068e 0x36dc6098c871006) (w 0x10941f386110a7a 0x17c19980b9124a 0x28b422742178792 0x229420685eb084a)) (q (w 0xdd42ef85f11146 0x17c1e482cd042e 0x14e425380cb019e 0x32c01a83e70a6a) (w 0x245a01ac3e7094e 0xf9e25182178a9a 0x17c1e482cd006a 0xe842344035894e))) (q (q (w 0xf2425588ff056a 0x11f601a84a700be 0x109472d84ad09e5 0x17c445244878c22) (w 0x121c15883750957 0x17c1e482cd0682 0x11f401a84a70196 0x17c1e482cd07ce)) (q (w 0xa1c2534035894e 0x11f623483e7806a 0x129c26482b50742 0x23fa256c05f0792) (w 0x5fc07244c99b22 0x1cdc4ce80ff09da 0x36dc58e88070ffe 0x162e6ed892681cb))))) (q (q (q (q (w 0x2e2143c2870bf9 0x153444d45eb8666 0x277448e461d91fa 0x18746ed8677114e) (w 0x22942a6891a8c7f 0xac4255889a8d03 0x10342c18cbe8957 0x23fc2ef89231192)) (q (w 0x228c20680a08b07 0x10942c1889b0bbe 0x17c449240a18956 0x23fc02f83c90b07) (w 0x14e429a80a101ca 0xd402f83c90a7a 0x6ac49640a1895a 0x17c1e485df0be2))) (q (q (w 0x121c25588ff095a 0x12b402f83c90142 0x17c618e89d88143 0x132230ec97b0c3a) (w 0xf2c27c45cd8b9a 0x177c49182cf0856 0x14ac256805f0792 0x23fc29a8539006a)) (q (w 0x2842e680010c3a 0x248a01ac3c900be 0x17c1e485df0356 0x223436841ab895a) (w 0xb3e27b81af0e1a 0x187401a81ab11fd 0x28402f83c90002 0x28615888a0806b)))) (q (q (q (w 0xe8425382b508f9 0x20a40234035806a 0x15743ff869f133a 0x6ae2a5840d1b6e) (w 0x20a4168869f008d 0x177c4914047933a 0x12ac168c1ab11fe 0xb442c188fe8797)) (q (w 0xb4602f83c9094e 0x17c1e480010c39 0x14ec2f842d185a2 0x23fc07c847d9b22) (w 0xb4602f83c905a2 0x371a255c0cf1181 0x13cc6d485330c1e 0x103402387ff1066))) (q (q (w 0x12b621286730a96 0x19cc19985f91245 0xccc2f6889e8a77 0x15764bd86990d2a) (w 0x1574256853b1141 0x4050892b0ce6 0x22ac2f589388143 0x2ec09984e08abb)) (q (w 0x17c05083c88177 0x79a050c4a7006a 0x179427c44e18812 0x1c3427684eb192e) (w 0x1c443c78795133a 0x24ac3398b89072a 0x160e2fe86710a66 0xd416880a10196))))))) (q (q (q (q (q (q (w 0xd602f83c9094e 0x1872050c67711fd 0x11a1e5c0010796 0x129a023c54b081a) (w 0x245a1e5c05f0796 0x7e4472897b12fe 0x10c04545cd8cfe 0x12a440387ff0a4e)) (q (w 0xecc4b18b1d087e 0x22dc11180cf1192 0x242c21284a700be 0x228433f81f911ca) (w 0x10e02f83cb0b9a 0x200c2f988570c85 0x258c26386110d82 0x26d444889270d5a))) (q (q (w 0xab413c8389084a 0x10c4858a3d055e 0x173433f81f911ca 0x2e449288a100be) (w 0x17c33f81f911ca 0x6ac29d892a8087 0x228402182b10b9a 0x29da021c05f094e)) (q (w 0x87420085e30bda 0x72c0268361033e 0xbd408089491522 0x1e5c39b878b133a) (w 0x5c440387ff072a 0x32c4ae84f708d2 0x17b450c408b856a 0x29fc0668400843b)))) (q (q (q (w 0x1e2c67440cd831e 0x13dc29288070d86 0x2bf20c7c0cb160a 0x1e2c448894906c2) (w 0x13ac56087fb02fa 0x77c19f417d8196 0x152c20a894f1296 0x160464f878113fe)) (q (w 0x14a436183611292 0x232445b817d0a4a 0x14d429e82b50196 0x5f41c480cc82fb) (w 0x14f434b86651192 0x186438840b38166 0x9040af895b06c2 0x17c0598067084a))) (q (q (w 0x22c48584a70196 0x19e253805f0086 0x19c29f821d1255 0x2e4492804301f2) (w 0x11f447f406780be 0x10c07c80670117 0x67c55c404380be 0x10c197890a80cf)) (q (w 0x336516863c8087 0x69c39382d90f02 0x694720417d856a 0x18f4613801a843b) (w 0x69c71587270412 0x1ef200dc1d3056a 0x13ac27680030902 0x10a429a899d0c8e))))) (q (q (q (q (w 0xbd455e8a7b0f1e 0x74c15a817d03b2 0x9e451e88b68007 0xbd43c987670416) (w 0x267c1138125009a 0x34406181d90036 0x74c00180bd019e 0x19fc4bd869d11ba)) (q (w 0xe15a82cd0086 0x13ca00dc6651671 0x253c4a58a2d089a 0x9060e98abc824b) (w 0x10c001842511ba 0x10345034003856a 0x31fc49142ad834e 0xad4156833f924a))) (q (q (w 0x218c3fd43cb91ba 0x14941ca84e70853 0xe242e78d0b0802 0x22dc6318553081a) (w 0xb341138925067e 0x128c06780bd056a 0x22e21e5c2cd0796 0xf2a226c8bb18fe)) (q (w 0x13aa1e5c0030086 0x19d44924527940a 0x19fc4bd86990a77 0x22d456b88ba8b9b) (w 0xc1e585cc8bbf 0x1b1c2f9881e8007 0x2af21e5c52509ca 0x164c2c881cb0842)))) (q (q (q (w 0xc19888a089cb 0x175428486948007 0x12f41ac45cd8cea 0x2c022f2c6310972) (w 0x9bc139827502ca 0xc48542758c6e 0x17ae2ea850c8007 0x240a2f8c1a71905)) (q (w 0x17e634b8c630cee 0x224402d84c714b5 0x342c49383f50a4a 0x17242e78389122e) (w 0x22dc47f833f0b9a 0x33c46e806d124a 0x228419885f9017a 0x2d122fec0030086))) (q (q (w 0x176c496461980b6 0x66c1fa461d8b9e 0xb6c1b086191122 0x1fdc330878b0fae) (w 0x69c2768a0d0ff6 0x248c49388ff081a 0x17342e485cf122e 0x17e42fe88dd124a)) (q (w 0x10c00188a10662 0x142433b88fc85b7 0x6122fec69d0d2e 0x16c29e8d57070a) (w 0x22444fe88c90c16 0xfd41dc83c1184a 0x28f4491805b8802 0x237445b81ab0712)))))) (q (q (q (q (q (w 0x2846c1897911fe 0xb3433f80cf044e 0x10c00188a10662 0x28462b418585b6) (w 0x89e198867f12f6 0x22dc1c4805b1479 0x15a4018405b80da 0x380c0078405053a)) (q (w 0x3a40858107058e 0xc04181810d01de 0x149420481cb072a 0x13ac27685890db2) (w 0x1c344ce8837111a 0xc627987ff1006 0x3b41e08b4f02d1 0x14cc29e88c9052a))) (q (q (w 0x184402d813d0062 0x17c449185db124e 0x19dc46e8d830d2e 0x614113842511fe) (w 0x10c450833105b6 0x332001c90b0006 0x158441788270ed2 0xc615a854b034e)) (q (w 0x1a5202dccb70779 0x91c4d3406d8a1a 0x14242008921077a 0x360c1c48a3d0332) (w 0x3361988df10bbe 0x17bc51e864d16c5 0x1a5c2848921116a 0x3342ba83311b06)))) (q (q (q (w 0x28e0cc80a2819b 0x248445a8cb70712 0xcc46c180cd0a12 0x1784297860c819b) (w 0x1a74361864f048e 0x14241c48a3d1306 0x199433989211182 0x207a066c331019a)) (q (w 0x25f42f985251af6 0x1b72083c40d134e 0x4365b583bd0c5e 0x1aa41c383891176) (w 0x28f412383ae82d3 0x238445686ed030b 0x1132113c9a70662 0x89c083861d030a))) (q (q (w 0x11320c2c9a70662 0x61430585530146 0xcc434b8169134e 0x22e43278a3c82d3) (w 0x14745c441858bde 0x32dc0518531077a 0x269c5d2897d030a 0x22da051c3310d2e)) (q (w 0x15d425680a30712 0x33421c892b02d2 0x9020c2c043019e 0x239c4838425056a) (w 0x89e33986771be2 0x10c06780cd030a 0x6162f9881c819b 0x147436d86491865))))) (q (q (q (q (w 0x2e944be853108ea 0x360a120c6a9134e 0xc216dc67f12f2 0x69c6c983858be6) (w 0x142434e85e11266 0x37c44738921120e 0xb6c33286730cee 0x198415643b98662)) (q (w 0x177e0d3844d941a 0x41e08387110bf5 0x1e5c08387110039 0x13ac36f87fb072a) (w 0x14c429285c90a3a 0x1aa45d2897d0482 0x10340d382e0820f 0xb8408688e085c3))) (q (q (w 0x41c1b08387067e 0xcc434b8169027a 0x154c2f741078d52 0x4f451e80a30c9e) (w 0xcc434b89a70482 0x20dc0c388fe8147 0x13cc08588030602 0x9bc1348533080a)) (q (w 0xef436e8b890c1e 0x360c1c386a916d6 0x15d405184250662 0x24ac08388dd0872) (w 0x89c02180cd0772 0x10c45080cd0772 0x253c00340038006 0x1b7425c8b88800f)))) (q (q (q (w 0xc48540cd8d52 0x17842f38b808007 0x26cc3368cf30d82 0xe0c13b82eb198e) (w 0x41e44c889f064a 0x101c1ff819307bd 0x1834114822b048e 0x125434e85e10bce)) (q (w 0x1b0c36088ed136e 0x42e198867f198e 0x42c086c38311dd 0xb6c33286690cee) (w 0x41e00180bd020e 0x179c3f88e5911e9 0x23b44db869d09d6 0x23c446a88e911e6))) (q (q (w 0x19dc33a867f17ee 0x42e33286c30a4a 0x1a720b4c50915f1 0x2be2113c5090bc2) (w 0x42c11388ed12f2 0x2fda085c3310cfe 0x42c47c892102d2 0x228408682db0662)) (q (w 0x41e0018043020e 0x26cc085c50d18ad 0x5a644c83250706 0x9dc1758c091985) (w 0xdfa13bc33111de 0x187447982db881a 0x74c46f42e18b9e 0xb6c0ae88cb15de)))))))) (q (q (q (q (q (q (q (w 0x330c5b682b30326 0x9dc170842511de 0x273a0aec3310d2e 0x9de1758cc30ad2) (w 0xcc434b815d11de 0xb6c13b893282bb 0xcc434b815d11f2 0x26cc477415d821a)) (q (w 0x5a4086815d0662 0x10e4085415d8872 0x143457c410b864a 0xc941c1810b17ee) (w 0x23ba085c4391132 0xb0c57b416996da 0x23bc575822d0d5a 0x1004203826702d2))) (q (q (w 0x360c089810d0d2e 0x34c447941698662 0x2fdc4788a8511aa 0x74c40242e18872) (w 0x2d6a1bfc8e3120a 0x23fc46e83b983a6 0xdfe19f842506fe 0x37c448381d31695)) (q (w 0x10041ca837f11ce 0x2ce44778af90226 0x1b0c29282e10aa6 0x19d433283310872) (w 0x42c08681690cee 0xc021810702ba 0x44c17588ee820f 0xebc123824d080e)))) (q (q (q (w 0x269c05185c90dda 0x28643398d830a12 0x41c450810d0662 0x1362001c0030086) (w 0x44c123825308ea 0x1b0c16d83af0a62 0x1aa419589a7174a 0x11d428e8c328147)) (q (w 0x1b0c13b80dd0a62 0x1724354832b174a 0xe001890a820f 0x9d2085c3b312cd) (w 0x2fd42b5410d8bca 0x294099860b156e 0x18c425e84b9137a 0x44e076854f0b92))) (q (q (w 0x18dc21a826f1601 0xf4458741138226 0x44c0f88c750602 0x25bc001411381da) (w 0x7f42ac88de8007 0x26740808a9109da 0x1c3433187370f16 0x29ec34f88070ffe)) (q (w 0x32c15a818f09ee 0xc9463b8cf282bb 0x7d4058830682d3 0x53457a822901c6) (w 0x2db40e38aa91716 0x1bd41c182c117b6 0x57447f414d8632 0x94e3308a0c83eb))))) (q (q (q (q (w 0x240454385df11f9 0xb86065815d04eb 0x285c01b841109d9 0xdfe548878913fe) (w 0x57c4ff81a71521 0x32c38884b98f1e 0x69c156837e897b 0x982156c2b50196)) (q (w 0x4040d0872d0eea 0x57c2bf805d1522 0xeac1d882ad1232 0x14d406582b5097a) (w 0x27ea13ac0cb04ea 0xd84292840304d2 0x2c14272839502e2 0xad425e895d0b02))) (q (q (w 0x4021bfc0cb11fe 0x201c548873703fa 0xad427b857f14f6 0xd7c27b44038196) (w 0x10840e58b0089b3 0x252c3b384f30412 0xdfa104c7810f0e 0x1bd40fa85530a9e)) (q (w 0x23fc156892283eb 0x35bc580437f8a6a 0xbd454881cb033e 0x23fc15a815f0afe) (w 0x15662a785530196 0x1dd408082610e59 0xbd454881a103fa 0x57c2bf83ab0762)))) (q (q (q (w 0x98606582b5097a 0x7d41bf85590a19 0x15d437a80f90d2a 0x172413a82e083eb) (w 0x15d437a81f50baa 0x103422641f591ba 0x17ac34b4275834e 0x3e40fa83190d32)) (q (w 0x98420141f58dea 0x23fc492817d04c3 0xd7c6db42e18196 0x23740fa82e086bf) (w 0xfd41b082dc83eb 0x201c0b888910f16 0x136427b895d00ae 0xddc14e437f8196))) (q (q (w 0xf040ca83f5080a 0xa445fe8100832b 0x23240ca889100ae 0x248c0d3837f0a7a) (w 0x32c2f385e1124e 0x143437a83190d2e 0x7d418c869901f2 0x23ba0cac8dd0dea)) (q (w 0x52a0fac5d519e6 0x2b043cb80c70dfa 0xaa40b885251076 0x249c4918b6d1716) (w 0x33cc0b481d30bc2 0x23fc49283250706 0x1bd40fa80f911de 0xc9462b414b832a)))))) (q (q (q (q (q (w 0x3e40a588ef0a1a 0x5320a5c8dd032a 0x23bc28681f50bc2 0x1bd418c86970d32) (w 0x3e402181950296 0xe1c69d414b8006 0x53659c856b0ada 0x19d417041698bfe)) (q (w 0x2374001814b0cee 0xe0c5fb41958086 0x23bc148c6f5064a 0x15c3998956853b) (w 0x2542ab889102e2 0x67c582853d1192 0x331c1718525017a 0x74c192838313ca))) (q (q (w 0x25637a892511de 0xb8629e83b308d1 0x19a433280950539 0xc02180a10cea) (w 0x10c46e81950296 0x1e2c415881c812b 0x1432050c7fb0fee 0xc946798af90bc2)) (q (w 0x9341d7414b8dea 0x14cc5c4892a832b 0x10844ad415d82ba 0x24e45db8b0102b6) (w 0x6840e581d3039a 0x14cc54882f51712 0x1604201857f02be 0x12f41ca815d0aa6)))) (q (q (q (w 0x32c04a86f5056a 0x23fa0aec0430006 0x69c1bf429d8632 0x23fc26685331246) (w 0xb8e37a892b053a 0xa7434b85e10a7d 0xc07c815d05c6 0x9020aec0950dea)) (q (w 0x91c29f8d4f03ea 0x192c4d383af049a 0xc941c18cf31716 0x1bd407c892b11de) (w 0x23bc1c1814a83eb 0xc07c804303ea 0xbd2001c15d012a 0xa0a5c2b50972))) (q (q (w 0x10c46e80950732 0x1e2c41481848007 0x149440387ff0d8e 0x2072021cb0509ee) (w 0x20a444684ed1b42 0x154028878b133a 0x136440387ff0e1a 0xb7204ac0cb09ee)) (q (w 0x13dc1b088070f16 0x293a021c1a70086 0x217c2fb8b53056e 0x152c3f880a1145a) (w 0x294425d8b7a82bb 0x139a0c2cb8907ae 0x90629286b918ce 0x242a0a5c0cb0295))))) (q (q (q (q (w 0x9bc31a40038006 0xa763118594848f 0x2401e841f08c1 0xf630283bc8013) (w 0x13b2171cb310459 0x1e2c4ce8a910ab6 0x32c27b88070ffe 0xdfc29a82ac86ff)) (q (w 0x23fa156c8dd11fe 0x23bc46e82ad04c2 0xcc41978cf31142 0x16744b786970632) (w 0x16c447242ad8006 0x169446e43ab92f6 0x23fc13088ee8763 0xab41d583b111ba))) (q (q (w 0xcbc67986950cfe 0x16744b786970632 0x1e0c08042618006 0x52c0d382031522) (w 0xcbc47f81f50196 0x16744b786970632 0x7d62a982610006 0x52c2bf81ff1521)) (q (w 0xc6447f814b8196 0xcc445088dd03ea 0x16744b78697065e 0x25bc67988ef0006) (w 0x7d648580030b3a 0x16944bd88e50d39 0x167433f89250b46 0x1bd40fa86750006)))) (q (q (q (w 0x16ac0b488a683ff 0xcbc19888e51146 0x19942ce867f064a 0x249a101c6f50cce) (w 0x25ec21c85a912e6 0x249449182030d3a 0xc2ce867f03fe 0x1bd40fa86750cce)) (q (w 0x6760ce8b8483ff 0x2372101c53b03e9 0xe0c0ce4261865e 0x2cc495419d8dea) (w 0x1bd41d885a306fe 0x2cc0ce88ee8167 0x169413083b111fe 0x19cc00185530406))) (q (q (w 0x7fc07c81f50cee 0x24040b489048167 0x19dc333866502d3 0x80e19783250dea) (w 0x23c447a896d0299 0x16742d582030296 0x14ec37a86670cca 0x4ba0a6c32f064a)) (q (w 0x1b342bd857719b6 0x63c0af871105ea 0x235c46a80cb056a 0xc94197814d11ce) (w 0x1bd433b86730cca 0x52c0b4412f8a76 0x7e437a859d059a 0xa4459c89268297))))))) (q (q (q (q (q (q (w 0x1bd433288ef0706 0x19942d5814b03f2 0x52e29d86770cce 0x15ec200817112b5) (w 0x1c4417a8361072a 0xad40af857f05ae 0x19dc47f814d8196 0x2cc37a812f0a76)) (q (w 0x5a600181f503fe 0x27420c7c19d11e1 0x23740c788ef0706 0x52c0b480f90cd2) (w 0xc0ff80b3025e 0x1962001c90b03ea 0x188c32940b38c46 0x3446c08d76825f))) (q (q (w 0x9c35c81568297 0x12420b4c56f0ad6 0xbc69d841d070e 0x17fc2e3856b0ada) (w 0xc1e4418f8a9e 0x7d60e88a7a833b 0x7fe0cc80dd167d 0x80e2b584191c01)) (q (w 0x52a130c2b505c1 0x52e068841504a6 0x36e20d80db02d1 0x5a62b581c50add) (w 0x19520e2c0031251 0x314c3108d2d007a 0x153c2ff8202807b 0x106c0e1856e8407)))) (q (q (q (w 0xa46248841c84a7 0x188c23b42ad8386 0x309414b83fe85eb 0x16ec46e43198436) (w 0x133c32d43259246 0x1aac14f841908ee 0x2ce460f832f8ad6 0x1674192854f0bfe)) (q (w 0x236c0c7882286ff 0x714166837f0757 0x17fc192437f833a 0xc921d8c59d0caa) (w 0x80e2ce8a3d0406 0xec614f86250761 0x6741bf837716d6 0x2d24519437f838a))) (q (q (w 0x249c2e088dc8767 0xfd613088fe8793 0xdfc1e44401852a 0xbe21bfc19d038a) (w 0x7a410f807b0212 0xabc203840105f3 0x17fc0e44401865a 0x189410c80230caa)) (q (w 0xe1c1bb8b6b151e 0xcb416682af0802 0xcb411188c88803 0xd0e196834307ea) (w 0xe2c68081bd146d 0x9842d988ff1246 0x1ec1a18295124e 0x245c19686c90b3a))))) (q (q (q (q (w 0x714450837f0802 0x87a14ac19d0b3a 0x2a3c0d68343936a 0xcb414a838706ee) (w 0x22840ce859d06fe 0x307c335832e852b 0x2492197c5ff1672 0x36bc4994295852a)) (q (w 0x16741d5832f007a 0x239c2e0893c86ff 0x2e240668dfa8757 0x25f44d3849500b6) (w 0xecc1d583f58cf2 0x17fc499437f86fe 0x239c31285bb0caa 0x167414f803d16d6))) (q (q (w 0x18bc62a440186ee 0xeac02d8b6b0807 0xdfe1bf84010766 0x248a200c03d1255) (w 0x5ea226c9270b66 0x16c4be8b890a3a 0x125619682230cf2 0x1674200844d1256)) (q (w 0x12ee31785928973 0x1ec2a789210cf2 0x8c10c821f0392 0xddc5b589b5151e) (w 0xdfc19684b9070e 0x27820e4c2cd0b3a 0x2ce41bb8b6b053e 0x34fc2e089350bfe)))) (q (q (q (w 0x249225cc6a90b3a 0x67445082950392 0x16ec45141c9838a 0x167444f8897065e) (w 0x25d42dd88f0852b 0x16ec46a44bd8646 0x80c48b453b91e2 0x12f429d8b09053e)) (q (w 0x15ac15688ec8407 0x153c2ff832f0ada 0x6742ce82950406 0x2352101c1c9038a) (w 0xf2214ac8f50b82 0x80e0e2819d0406 0x17fc14f86250ca9 0xe0c29d829516d6))) (q (q (w 0x6742ce820306ee 0xb92101c1c9038a 0x6e4161800f01ae 0x271c694822107be) (w 0x88c17c891700f6 0x26944dd83ff1142 0x7240ce859d11de 0x80c15781f90d92)) (q (w 0x26d45478218852b 0x153c1b981bb01c2 0x23bc4d2844d05f3 0x71414a81f90b3a) (w 0xa560ce82030392 0x23b4196807b0685 0xddc1c18a8f1132 0x16741018295070e)))))) (q (q (q (q (q (w 0x80e49281c9033a 0x239c19785bb1265 0xa562ce803d1242 0x2e2406681931ba9) (w 0x16c33c898b1022 0xc8c14a83b30756 0x12e4470419386fe 0xe0c0c943239272)) (q (w 0x27da0c9c32306fe 0x269a1b9c8f9092a 0x288c4c581110a42 0x10041b981ff05f2) (w 0x24b2088c32d0b3a 0x23cc1a5828d15da 0x7fe19689391236 0x2a3c476807b043d))) (q (q (w 0xe1c1bb8383136a 0x64c19681ff0222 0x16740e482031142 0xab2088c1c5033a) (w 0x63c2b6856b0706 0x238c46f854f0bfe 0x15aa0c7c59d166e 0xaac2ff81bd0522)) (q (w 0x72649181938a9e 0xc6448241ff8b3a 0x88c07088cf04c2 0x2b24453854f065a) (w 0x7fe364859d03fe 0x23d4564832105f1 0x7262ce81ff0392 0x167401e81931511)))) (q (q (q (w 0x229c24a893c83ff 0x7260e481ff1592 0x66c24684b109b5 0x2734203865b0caa) (w 0x24b4157832d0bfe 0x16740e48d49114a 0x17142df85b9031e 0x334c21a419b8872)) (q (w 0x381c2ff84af1146 0x2dac31286590caa 0xddc1c38a8f055e 0x309407487ec8393) (w 0x7260e489268407 0x98408483011205 0x9cc49c8343080a 0x233432a862904de))) (q (q (w 0xcb41118b6b0bfe 0x229449688f3055e 0xddc1c181c91a92 0x16fc2dc818f0336) (w 0x167408884390b8a 0xf22084c1c5033a 0x1bdc49341118dee 0x23842e089348337)) (q (w 0x714088819c8393 0x6f423541118212 0x3ac02042918836 0x664464814f01aa) (w 0x106130832d0dd6 0x191c16b81410e49 0x267415a80cf09d6 0x21cc3c58041116e))))) (q (q (q (q (w 0x1a146ad887510d6 0x3a020c553056a 0xcb447f81770406 0x38403d82910082) (w 0x113448b859d0a9e 0x1063a588ef0dee 0x2d7c17281eb14ad 0xd0a0a0cac90b3a)) (q (w 0x148c0a082c3151e 0x10417c8ac900f6 0x1bdc0e288a1065a 0x167408881090dd6) (w 0x6b44504041833a 0xddc1fc8a8f043e 0x2494020838707f6 0x4240ce859d0222))) (q (q (w 0x1042df89268083 0x6740e281090dee 0x1d9c41b863c8083 0x42615a81a70f26) (w 0x227c453832f1145 0x238c19788de8223 0x123432d414191b6 0x53e2ff89cd1c02)) (q (w 0x16741578a3d1246 0x504493832d0002 0x66c000859d0222 0x42d785a70b42) (w 0x224a088c041038a 0xcb446e41779372 0x33c4f482d68333 0xd844d082b502ee)))) (q (q (q (w 0xd0c137865482ef 0x19542ff8922833b 0x245c03d834304de 0x167414f88dd035b) (w 0x9844a042038002 0x88c1a188cf03c2 0x80c48e88e300f6 0x42ce837716d6)) (q (w 0xe242ba81771142 0x16842d385af0222 0x5de02081c50002 0x42d781991141) (w 0x278a0ccc041038a 0x22ac4518b6b136a 0x80e1bb8897114e 0x6b446f89e311cd))) (q (q (w 0x16842d7859d053e 0xddc5b589270002 0x66410180010b4e 0x16bc2ce811102ee) (w 0x71400085a10b4e 0x26d40ce41778082 0x23d44b6807b16d6 0x23b444c88d512ea)) (q (w 0x4441c1837702ee 0x16842d385af0b3a 0x66c02081c50002 0x1040e280010b4e) (w 0x7142d680008223 0x2072020c0410222 0x267441484eb1732 0x9a458a411193fe))))))))) (q (q (q (q (q (q (q (q (w 0x6662e8803c82ef 0x34aa0cdc1d11c39 0xb040f48d8f184a 0xef4201419d8642) (w 0xb8a0d6cb6b070e 0x80e33e830b03da 0x1fc2111c5dd065d 0x9a627587fb1bfe)) (q (w 0x364a137cd8f1849 0x5c44ae429f834e 0x88c48042ad868a 0x248a171c8fd120a) (w 0x249c18cc9170446 0x42e085bb065b 0xd0e1bf8322865f 0xddc49283b1124d))) (q (q (w 0x16bc197800116d6 0xcbe00081f90b82 0xc541ff83c11191 0x464492437391fe) (w 0x19bc161822d137e 0x26cc17582e50366 0xab20d9c321017a 0x309463e42ad862a)) (q (w 0x2f6c16082531aca 0x235c2a7867d061a 0x167446d88df0392 0x250417c8a26861b) (w 0x24b21bfc3210b3a 0xc341bf808f033a 0xa542d08322833b 0x23e214ac59d0282)))) (q (q (q (w 0x240a191c8f3007a 0x66648388fd0332 0x88e49982231241 0x241c4a083f5144d) (w 0x288c17c89388763 0x28aa17cc3210b3a 0xef600089eb0ab6 0xdca1e0c75311de)) (q (w 0xcbc1e088dd055e 0x372a1b9cb2b0a7a 0x253c0ef83c18072 0xe543968555082a) (w 0xffc4ab81e712b6 0x6cc4dd832102e2 0x14e42ce88dd055e 0xffa0d9c0010b42))) (q (q (w 0xabc19088ff04de 0xcb41b981b311ba 0x6ce4938b2b065e 0x3fa0efc3c30d09) (w 0x3fe34288750e6e 0x23fc18a834502e2 0xcbc3a981df11ba 0xa2605e828884df)) (q (w 0x26744a588dd02da 0x21a443987970e6e 0xcb6342887510d6 0xdce1bf808f1245) (w 0x16cc137832d0339 0x40d986390b4e 0xce40a6419d865e 0x235400e84cd0b42))))) (q (q (q (q (w 0x407c88e70686 0x6745958533065e 0xe0018041038a 0x249200ec0cb03bd) (w 0x1674493892b007a 0x16cc2d08041033a 0xffa01ec1c50002 0x5361578199062a)) (q (w 0x1c420d9c03d0631 0x57c2c08a9104ba 0x4c12ec2b50afe 0x56c270846a8027) (w 0x24e45488711033e 0x56e00088f91446 0x35b2112ccd70449 0x8944fb88f300b6))) (q (q (w 0x57c009815b0d52 0x10429980010afe 0x23d4112825c82b7 0x6cc0ad85a7127a) (w 0x67459580010ea6 0xf40018041038a 0xffc14b821a8367 0x58c18a8a231272)) (q (w 0x24f20a6c14d0762 0x97617181630446 0xefc49c821b1265 0x169c1d8814d02c6) (w 0xf40d9825d0c72 0x7140ce800101f2 0xeca001c0030082 0xf62d98553052a)))) (q (q (q (w 0x536190828d1255 0xa042928171054d 0x24f40d9c98b05e2 0x16cc01e8321029a) (w 0x35b40e4403d8002 0x1aa431c85a700b6 0x1674473814111be 0xc84146822280b7)) (q (w 0x24f42d382f88283 0xc840a081b3029b 0x14cc000803d00b6 0xcbc595819d0006) (w 0xd3a001c041038a 0x240401ec31503c2 0x8c07888c880b7 0xc5461281e11422))) (q (q (w 0x2cac29e81df11fe 0x26d445780010b3a 0xddc1c38b6b11ba 0x50619783830712) (w 0x154c2ce832313ed 0x285c0b6419d8b42 0x1e244a7894b0e6a 0x289a0d9c9490f02)) (q (w 0xf40ce81b30332 0x154c2d08343136a 0x23ba01ec0010b3a 0xe0c1c488af0366) (w 0x18a4471419986c2 0xd0c46b85a7189a 0x18a4495419d91ce 0x25020e4c5ff0caa)))))) (q (q (q (q (q (w 0xb720d6c907035a 0xb243fe42238afe 0xec111800f11f2 0x87c5088023033e) (w 0xc5461281e10432 0x26d402d81c9035a 0x2dac01e8199033a 0xd8419780010b3a)) (q (w 0xe244578377070e 0x71400181410706 0x170449340038082 0x16e46e803d8002) (w 0x50600085b3124d 0x66607c84a303bd 0x10cc00782c90605 0x350c33e81e9077e))) (q (q (w 0xc5447982910436 0x8041ba88ed0b4e 0x54607c80cb02a2 0x1204595853503f5) (w 0x1cdc4ce894b09d6 0x28ac43a886b10d2 0x16c00081510d0a 0x1040a0803d0332)) (q (w 0xc37586f7038a 0x1bdc0a081c480b7 0x6241d441418006 0x21ac434887311ba) (w 0x54607c868510ea 0xdcc47185a70619 0x16c01e814102a2 0x1bdc0e280010082)))) (q (q (q (w 0x252c242403d8006 0x21ac4348737133a 0x23e4065868510ea 0x2fb41d585b3029a) (w 0x1bdc0e280010082 0xf2001c0030dd6 0xe001805b0706 0x263201ec5bd04e9)) (q (w 0x426c84470886 0x42e2801c80b7 0x19543128b6a803b 0x25b415781418326) (w 0x167459388f511e6 0x240c2ff8140829b 0xab40a0c2af1202 0x24120a8c0010b3a))) (q (q (w 0x63c2d68151055a 0x42df85b90b8a 0x189449241518872 0x2f0432a814f16d6) (w 0xc5449183450bfe 0x14f449382af0282 0x534065801d02a2 0x16e42ce85ad031e)) (q (w 0x71400085c50b7e 0x7600184390082 0x7a40bb8631002d 0x218418a821b1c32) (w 0x1674471854f17c6 0x16fc6a48ac90332 0x1bdc0e280010b8a 0xc21c8041003a))))) (q (q (q (q (w 0x6ec01640178d92 0x10f44ad401d8642 0x26ec0b8828903ce 0x10e40c7801d125e) (w 0x16e42df85c50706 0x238a016c0010b3a 0xb437b8ac9003a 0x42e285bf0b3a)) (q (w 0x10400b8383038a 0x24e200bc0030872 0x56c00981ff044a 0x534065805b0a66) (w 0x16e42e2818f0b5a 0x71400085bf17da 0x1040018439002e 0x5040b189388027))) (q (q (w 0x24f2016c59d03fe 0x4c01683b102c6 0x63c2d6804101f2 0x171400b8bed0b72) (w 0x400184390b7e 0x32c0d94013838a 0x16e0a08904805b 0xc5411181e11ca1)) (q (w 0x2dac4da802d00b6 0x32c009836106ee 0x16b42ce8041029a 0x5c5f685b9031e) (w 0xc21c85bf0b8a 0x24ba009c1c50002 0xc8400e8933051a 0x2fb40c780130706)))) (q (q (q (w 0x17142df85b90b3a 0x10e400b81c50002 0x27aa001c90b0006 0xa72009ca2b0546) (w 0x2a3c25d4017885e 0x297200ec679045a 0x10623b802d8832 0x318a02dc4cf0165)) (q (w 0x30b2059c5cd066a 0x173445041419b16 0x53e29686c2829b 0x5a0a6c14d1251) (w 0x14b4101847705fa 0xb74159836b116e 0x13ac3fd878b155a 0x4ec30185250d6e))) (q (q (w 0x10bc23b41518c0a 0x5443618c1d0d56 0x133c09741518c06 0xdac45b8a0108ee) (w 0x13ac3fd878b05ba 0x1b1c36085250d56 0x69c29588c902a2 0x318c05988ef0946)) (q (w 0xc07c83e10cea 0x504495412f9252 0x50600183e10166 0x234429281791581) (w 0x32c35483e50d86 0x4bc0a088f7127e 0x1432097c003029a 0xf3c116414181f2))))))) (q (q (q (q (q (q (w 0x30b4696846d0c0a 0x29f40a0897a829b 0x247a097c12f123e 0x248a0a0c5cf0ba2) (w 0xa7a097c141025e 0x188417a88f90d56 0x22bc32d865509a6 0x5463028391048a)) (q (w 0x5460a88d891255 0xda0adc4550cb1 0x15d431184770a22 0x9e41f940378c06) (w 0x15c44884d715b6 0x1ec43c48735020a 0x2b6a0b1c2dd13fe 0x22dc26b837d0542))) (q (q (w 0x58c0c1817f1122 0x93c24d416386c2 0x1ab423b839309a6 0xdc1be8d930d56) (w 0x14940b186250c46 0x13b427584090822 0xb743c489ff142e 0x54447784a3034e)) (q (w 0x17341b0800307c2 0xf8453e80b312f6 0x195201bc1410006 0x24a2059c605048a) (w 0xde0978923006e 0x1432097c9790669 0x29f46318151863e 0x247c6318a7d025e)))) (q (q (q (w 0x50400183e1006e 0xdc3798928806f 0x4be3118ca4806f 0x32f40a0cd7f0459) (w 0x14b412b86a907aa 0x1bcc35486c30cee 0x23f20b1cc2d0c0a 0x18143248c4d0062)) (q (w 0x246c4908c2d0be6 0x1bcc2ce85e71232 0x20742d2892482ef 0x1fdc3c5882b1246) (w 0x17cc29284eb0ff6 0x24ac3548c2d0d86 0x19dc34a897b0196 0x63e4bb83348313))) (q (q (w 0x6244958a191876 0xdc00183e102ee 0x147464041778de6 0xcd40b183cd0a62) (w 0x2e9436189b70c0a 0x1aa450c8c3b185a 0x5dc47688f90bce 0x58e379800307c2)) (q (w 0x20ac74a8843047d 0x1fec3fb82b90f16 0x104420a84eb0a4e 0x32c0d3854b141a) (w 0x38fc41241778b4a 0x209c12a878b10be 0x1ab42b0822d105e 0x1b0c2f986050d3e))))) (q (q (q (q (w 0x10540bb85250d8e 0x44450687ff0906 0x24940d385a50a96 0xc37986391246) (w 0x1bcc34a897b0196 0x179c48b41898cee 0x62601b81890327 0xe840ccc1091c3d)) (q (w 0x246448d88fd033b 0x169401888fe835b 0x1bcc36085f3124a 0x1a5c0c786948367) (w 0x19940d98922831f 0x6240d685e7031e 0x1bcc01b800307c2 0x31320b1c8ef02c6))) (q (q (w 0x6261be83910c52 0x20ac0d6c5a506c9 0xb746c987870be6 0x71635481b3834e) (w 0xe4c09e883f0085 0x204c4218de5045e 0x20ac15c81771d2a 0x1e1c20a8cc51296)) (q (w 0x283434f86ad0f02 0x16942a581b305ba 0xc1b083e1034e 0x249449181778196) (w 0x5dc44f41b392f6 0x179c18f89191236 0x19dc0d986950d32 0x58c37980370c72)))) (q (q (q (w 0xcd450c88aa82c7 0xf841cc818e82ef 0x64e0c986f30006 0xc492819d11fd) (w 0xdc0b181931246 0x196a01bc92911de 0x38c42b684590486 0x176c2a78c7102c7)) (q (w 0x153c6388a7d1b3a 0x34f459c41938bb6 0x1bcc2ff86650cce 0x146422e41b38bb6) (w 0x67c2b9848f0312 0x24ac35489a71b26 0xbb42ed86f30bfe 0x176c0b1856a8393))) (q (q (w 0xfa40bf88b682c7 0x95413d83a506fa 0x19ac59c83611092 0x6cc34a85ff02c6) (w 0x245c71f85db0de6 0x25ec2e98e810392 0x1fec3db87370f16 0x1a5467f852509d6)) (q (w 0xc2ed86f30366 0x18ac1be41c9806e 0x133c33586531672 0x68c44f8df902c6) (w 0x17fc18f81c90196 0x6cc34a8c6d19fe 0x58e01b85db0de6 0x30140b783971759)))))) (q (q (q (q (q (w 0x6840d287971c3e 0xad427585270ff6 0x30dc1be41a183a6 0x7262ff86a9134e) (w 0xc1f08163031d 0xdc2ed86f30366 0x90c2b6403791de 0xdc49441639c62)) (q (w 0x1aac29686c4806f 0xde01b88dc83bf 0x19dc34b81510d29 0xae415b8e5e82a3) (w 0x69c3fc41e78cc2 0x108455241fb8b7a 0x195469a84c10be6 0x8b4133826b15b6))) (q (q (w 0x34b42a480b306a6 0x1bcc2e78d730c42 0x1bcc21c815083ff 0x173c0d589248403) (w 0x6ae37985bd0402 0x19ac3568c0d0459 0x6ae0d589228403 0x1b0c2f9852503f5)) (q (w 0x194a101c6a9185a 0x15243118591095e 0x7ec1da84770be6 0x69c2de85250a5a) (w 0x9ac0b24219881a 0x8b425b8119043f 0x1aac356860508ee 0x1b0c3638c1d0cd6)))) (q (q (q (w 0x318c53e810f0432 0x22dc50082030cea 0x1bcc2de8275019e 0x143c0cc89250b9e) (w 0x128c1d082611192 0x1bcc101892b11fe 0xc2de8275019e 0x7fc49242198356)) (q (w 0x1034379892b095a 0x7fe01b85bd0432 0x173c53985490231 0x1e1c492882b0cea) (w 0xdf416a863d0396 0x23fc45b82b514e2 0x20cc3b1878f034e 0x7fc2de83611042))) (q (q (w 0x9d420680cf0432 0xdc0d580030b7a 0x361a0d5c8ef1246 0x19ac2b5856d0922) (w 0x176c2ff86f31672 0x161c6be82d483ff 0x15ac2b98549033e 0x1bcc2ed81508433)) (q (w 0x24ac09287f08447 0x102445b81c909ce 0x17a410c80cf1192 0x109415a81d30342) (w 0x88c49288ff0b62 0x64c29285530006 0x6cc2ed85ff19fe 0x10e40ff83610de6))))) (q (q (q (q (w 0x237401b81ab11de 0x38fc42440379252 0x6ae2e38c6a8327 0x13ac05085b7124d) (w 0x29ac2ea87de8433 0x1b043358927122e 0x1da433a82190be6 0xc21084eb0ff6)) (q (w 0x88e2758b1b1246 0x128a112c97b1325 0x248a11fc9170b9a 0xd843c582dd034e) (w 0x8fc27582230ff6 0x24f42be89388447 0x6b42db89348487 0x90c61685f30ac2))) (q (q (w 0xb7429383630cc2 0x1fdc4158769034e 0x13ac3fd878b1c7e 0x16dc2d28934835b) (w 0x149c15c81ad0296 0xc7c34c41ad834e 0x197c15c815c8487 0x6b40a585270c22)) (q (w 0x248c49285ab034e 0x52e2758003124e 0x161c12a842b1091 0x24b4527837d0b56) (w 0x198415c82b7125e 0xb7416b81a5034e 0x28b471f814b06c2 0x13ac3fd87f10f16)))) (q (q (q (w 0x19dc121414b8006 0x6961c288fe82bb 0x229c482850902b9 0x57447f41ad923a) (w 0x2494251897b033a 0x3341ca81988487 0x17f428485ee8333 0x23fa122c31f02ba)) (q (w 0x24ac0ae86730332 0x249423b84a312f6 0x14bc111814b0196 0x248c01b85250a5a) (w 0x90e06582428333 0x88c0a581991246 0x52e00180370a4a 0x69c10c8a2105b9))) (q (q (w 0x13ac3fd878b1246 0x1b0c354892a8333 0x72c307859a8433 0x214c535864106a2) (w 0x4440c787630ffe 0x245c14785b70baa 0x1b0c2f9866b124e 0xc33a83e10d8e)) (q (w 0x16dc1a880428447 0x1e1c42b8927051e 0x69c111836105ba 0x66449180438006) (w 0x6660a5813d006e 0xd8449281c51255 0x28d442841c58432 0xf5c566860f0c82)))))))) (q (q (q (q (q (w 0x11cc61985330a8e 0x21941be85f308e2 0x1aa433986c30d7e 0x24b4499828f0b56) (w 0x86600181c5125e 0x184408888530c81 0x249c492828f0b6e 0x44600186c70be6)) (q (w 0x16dc5d8835103b9 0x10444938925051e 0x215c50b84eb09da 0x1e1c3c48a2d12c2) (w 0x4441b082dd0f02 0x248c088c003034e 0x4f401b81990432 0x2fcc01841998296))) (q (q (w 0x24d40d686a90b4a 0x69435f4031927a 0x24ac4bd86a902ba 0xc42db89250946) (w 0x52c0cc823f0196 0xa018c923006e 0x8fc01889230486 0x17cc05040318332)) (q (w 0x22f446085b7185a 0x69c16e836106d6 0x28649187fb0f16 0x1fec45b878b0e91) (w 0x5fc450414b89d6 0x249c48b8a130b9a 0x52c292804306d6 0xdc4918003034e)))) (q (q (q (w 0x14940e240438062 0xc05084eb1246 0x23fc12288a08143 0x2494509819d02fe) (w 0x1494088836b124e 0xc05081a70296 0xc401b80431246 0xad40848ebe8087)) (q (w 0x17340ae88bb1162 0x68c45a88b90a12 0xc60188043019e 0x2c5a021cb1f1929) (w 0xc446e40a18396 0x42609d87ec8063 0x44618f80ed0245 0x223c0e5876914d5))) (q (q (w 0x52e3368c01060e 0x10545fd871509d9 0x267424180888333 0x14d429c84eb0a4e) (w 0x214c4148be48113 0x14d404483511cfa 0xa3c04a80030a72 0x249c2db81a70006)) (q (w 0x25638384988113 0x2e5c5e183eb039a 0x252c3b387b114e2 0x1e043c389ff129e) (w 0xad41fb83a105b2 0xae413641a3834e 0x6963b0878105b2 0x258451a8e651b9d))))) (q (q (q (w 0x7540e785f7034a 0x393c02184150822 0x24942a58611141a 0x22840d188ff1bbe) (w 0xa3c0d385b70112 0x2b9c49389171246 0x442044c003027a 0x25ec464889100ee)) (q (w 0x5fc0ba81811142 0x68c50988ff02e2 0x22dc14785b706d6 0x24ac49389171246) (w 0x1b9c00180370112 0x1e3453040778062 0x2261ce81cd14d6 0x126416a8a350f01))) (q (w 0xad40d381f50e0e 0xc7c5ba41118112 0x1d8c3ff8bc28303 0x1da45228bc28347) (w 0xd6c88f1112 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,720960),(2,99517144563764),(3,1860040526133649446),(4,574473094674898860917516460167),(5,86871620378757),(9,571997515388563105374590640148),(10,136127902368358293822924251680589807296518),(11,8892375605649040023718),(12,463926292862541862),(13,1153057310467989692),(14,77077581330138582339649705),(15,314466996629254682063587942420),(16,75264155684696198229573766),(17,8560118009301034123397),(20,108313439240333),(22,1044961022799618249),(24,5192913421589805050478508491997237),(26,92915712589889),(27,1085466477518061656),(28,1396154921308839943),(30,3726638659792269549588),(31,9372067512757542789270),(32,8560320698775345152201),(33,279807698323500495343643394084),(35,1032519367853849179157500076085),(37,15385052988466640126029),(44,34155401359868758153437201),(45,77380144830941916221218992),(47,141298586419288),(48,1697905441721720839),(49,12544191342472704786452),(50,7969822189595405721735),(51,102767254987942246469640212),(54,9445854497302006792344),(55,8892362069009889566873),(58,315812612174597928253548054342887035805716),(59,41376846203904332579763302157018013716),(63,1148550411634647206),(67,9408879935013365555335),(68,34155880939180379420876841),(69,1153058405147148342),(71,1031427681043259561),(72,828761849185288340),(74,19647295310230786880356356),(76,633902377584552682065306575001),(77,38385793133245025526792196),(78,75263048690883548272599190),(80,413506129334491267247867969584),(81,105325098482642544379115012046137506959839653272070061115478573129),(82,549700692219197856098387468438),(83,62870636590031125970272392),(85,77682044230915607592468628),(86,111225344855152482161532969),(87,8782981583766301236882385573937171),(89,9445818464106941227181),(90,824244503850426503),(92,1153058409308160169),(93,5071211535724598421478847825551515),(96,8560320675683117637768),(98,10330573027183696257049),(102,1153061708849864894),(105,15717068780756244143063044),(106,86321931657350),(109,42706155450663319322523432358627188869),(112,1044961022799356073),(114,255042852170707943666003157012),(120,100615985488004),(121,8892235968219517862033),(126,3813548622131431906525350036439108),(127,544983935571140628),(129,26598766387500991408971784),(131,5192928283219350930101361469464729),(132,8523224525002106986646),(133,69824894394399),(134,345768261881412394424427601985958384492694),(136,18777394196591231675486563623275479044),(137,23204115262116088505343272637447340923474888859801),(140,74357830281905344559308966),(142,7220795340956937572555504459636772),(146,8376949634513990107294835675668521),(147,396354152281833480),(148,21103786563271171024261435205485846557),(149,314470926191642825358326612016),(151,74357830281905344559571145),(152,1121528812863422633),(156,9224371956933029240979),(157,105015642783903),(159,30528845261952103863279645),(160,619027450555921858451016507549),(161,96716463925149483609071637),(162,11806335077677747380245),(164,1040457421158785193),(165,2799078390840599363141713286112149810520170537),(166,77380661416342672922607775),(167,1153058958258700445),(168,1153058409375400119),(172,55314591963022661089927189),(173,633898146676441615665926299824),(174,1153058408301519001),(175,1400674465599397908),(176,314470925970209831183125651464),(177,71335183677961894102442152),(178,76774132205442189797539982),(180,70126147164355531113824388),(181,279807093712908628154984661040),(182,71286788699943491351552011331432554516),(183,170427993604115),(185,77075957791451526288629917),(187,5050894453522649119095751531544600),(189,9445881518898831409310),(190,38387195256937462955843604),(192,75263602088697212062343316),(194,77380661402825276366692511),(195,108202919607636518030991401),(196,9445881516148106125469),(199,5192913427031889808248487663697992),(201,762590711458210991978865393670),(202,77078208559975535243395237),(204,257522056795147518862340292613),(205,2069028632356399463574783756935207),(206,38387195256942960648298537),(208,2089335804992519900579206512582676),(209,15348159492068856856583),(210,4594095085477218388014357372970521075489226756),(212,13134550210374361489413),(213,1085497268072390820),(214,14130674383204026449927),(215,2576145824339254523407364216234009),(217,9187591070321837768872),(227,75264044833085625088704680),(228,77380661402831873906040989),(236,463919143822180359),(237,6752283043033477537945),(238,7748194939520871445319630086266908),(239,129757070459037),(241,72846340853387245947003015),(243,7261360160767892008836136314413060),(245,42207857218949957472717436195311771780),(251,5050884552722491726177110041329817),(253,32644723786277426175582249),(255,1121528813735968956),(256,75869172064397314860966060),(257,5192928283217431874165021574864937),(260,51346482229181197847209889170368790536),(264,833265998501306502),(265,55616823422433217687486599),(266,1085493417432391844),(267,1153058405147156552),(269,76775645023141753464930473),(270,6287861431433450082987026082316294),(271,628933690473611622357912436878),(274,567519530592043032),(275,9445854487954077450393),(280,77380476912868189261078709),(281,170436516626485),(282,3320765254175459262470),(284,132503634845865),(285,846777897162530853),(286,1130533264413204676),(287,9445854489052178874389),(288,102768177415220682737557592),(291,1080995317645164711),(296,8744747577974843482260),(297,8560320698774204096645),(300,8458012419329628275754555672772614),(301,68915560935097436339896372),(304,572005534879096863),(305,128452426897000134244352014),(308,272378244514537299568438329364),(312,3023169),(315,5192913423102770196023201657725076),(318,250081419057316350360830394372),(319,2109593454586017357961199542771720),(321,140202699489439),(322,15680241429891399876656),(323,38386641692485665083826196),(325,819724957478748225),(328,1040457421494231173),(332,6937351638104083572179827328958468),(333,3394597262065840365588),(338,27204077919584494312169492),(340,108203546837467422882455593),(341,1085493419445657764),(344,1153058405147156582),(349,55616233081574211612557333),(350,828761848245624985),(351,1022660578643487147123047915570),(354,42207633993587262457517901570793734169),(357,31435318265738591692029960),(359,2576145827361790451387220177100825),(360,92915712589878),(365,5192762379606865021731409528291401),(368,572005534879072287),(371,74659729681887830950191268),(375,115457101755155197461012511),(381,9408961004756541432034),(383,130307497345198),(384,855785096552431766),(388,1416234809969399535806182248952545770842947609),(395,38387564200847579227430974),(402,125355600846953),(415,1153058406153371748),(416,572008835628671031),(419,111225344864159680946511889),(420,418877648245268486),(421,8449514110451293954201),(422,8523224525002711048342),(424,111225344837133136722001948),(427,1245273),(428,5152281742740121736583994464714894),(429,3732416498465690024694163004129353),(430,1153058409375260853),(431,3800425636085228535816),(435,1582206233910950012504273382850564),(439,396354154966261785),(440,8296273140182238024193367358095366),(444,103915996954781),(446,12685000861),(448,70126110225837436143992964),(453,628946084029451144145503854742),(460,16712130686),(465,10470227989),(470,1121523315305283753),(471,9408961005855784272044),(474,31435797993686594795110436),(475,69218419646861845674139796),(476,38387564200844279685767209),(477,3394597262067451183133),(478,4464566977782278955028),(480,6287799540476742182421272497111044),(481,13909389997371168071700),(482,10469416981),(483,824258248953766039),(484,131952670613609),(485,7221171701023459685195565819568149),(486,140200551833772),(493,1260133678131325015333385981945354528905158681),(494,628947895979257966596365402260),(499,51081801820139398812409911),(502,454914145805475847),(503,172880558194176511808024762687912895741956),(510,20937430239702020023412677609206743044),(521,11806208975237974040601),(523,2398355979149565435924),(531,1535763210618421277),(532,187470893735986),(536,1148554809747873961),(543,3837386686475878719495),(550,131956697145449),(551,68457533952727112342582673859970367516),(555,108203030288100962167349295),(562,70126110225834137407783044),(564,423386747645648946),(565,1040457421158686884),(566,1153061707842969759),(567,224306412503116),(572,435612606965040863805064487948814198652934),(573,6936804533563708219540),(574,1153058406086811800),(577,1873545825175633927),(578,103375702624083794083389460),(579,38387564205356127059902537),(580,42207857218949957472717436196117356701),(585,1121500773102297238),(587,9076843046387611910255),(588,1819489987679658030),(591,31435797993687144550998036),(593,12080840725),(594,15237582624165078884425),(595,11342250036),(596,4685941425714227699774),(597,1144000075715223573),(602,86441664509200697687007261),(612,1153058409375146038),(613,5192928283521803727896964444176541),(620,423386745162334216),(623,72846340749789059542712456),(626,609138438975003871652138639410),(634,188029843783768),(642,1878041181351747609),(643,9445854487954010316969),(645,3726638659793074757657),(647,88520953937948),(650,9445858998152653611182),(653,15495814512753783824410),(655,10921215642752396894246),(661,4685869347225643196436),(667,1085493419445756073),(674,9445777926761687392457),(678,1153058407294771353),(680,1638489),(686,77380624522814936037769240),(687,1062975419631083653),(691,71946493673769882459112421467768373254),(696,3023157),(705,5192913390758801985489403883233300),(706,75264155698206998051233926),(709,136901479964784),(710,9187302802008508194966),(711,26598766378493792154230804),(716,1148554810352246968),(741,1112516666678870180),(742,1153058409308299417),(745,10330573033780765990932),(748,22953058392),(754,5152323844489406599036548953661590),(764,9445854489602203369526),(768,633900563125844532806663569432),(771,633898146676441616215547707565),(777,77380439960798605022396440),(780,812122821762932697843544432657),(781,3800434644936837709828),(783,314470925970277389575180001335),(797,68626101257039462554892436382337654837),(799,77380439695054889046949912),(832,77380439969805804411355160),(838,9187591057124946780308),(857,17176112163815364877373998246383124202785454930905585951113237),(872,210015244632155),(880,1153061708313116862),(881,4624854909797813294788254985568404),(887,1148554808674230456),(896,218254266122244),(897,257510268550930178411675828260),(898,1878028534149185555),(899,222652312633348),(900,229254349127748),(902,3514711),(903,1544804497485185079),(904,170428463505461),(923,3547417),(924,3219739),(930,3547423),(946,3449129),(947,3481897),(948,3547433),(957,222657145061452),(965,3547445),(966,2548009),(968,3137847),(971,3547447),(987,3547457),(1002,3449161),(1003,3481929),(1004,3514697),(1017,279807698323500489295457026068),(1018,3449173),(1022,9445881484811622039727),(1026,31435871735614796986769446),(1039,107598382910851808959569961),(1040,126034354072493372836585513),(1044,3416421),(1045,3481957),(1048,10957861432924002099238),(1050,314470019275912684102266372134),(1051,3481959),(1060,762589200042650530363560067078),(1067,3481969),(1072,8560329705973257527465),(1075,8449437547607555735699),(1078,14942110420226847948804),(1079,38387453479834795660148768),(1086,77380661380311127192035504),(1087,77380661380311127124476073),(1088,633902378211913122306214772894),(1184,8855473083358559150134),(1185,6936804533563372576901),(1186,69823140833611887920095368),(1187,3023205),(1189,3383639),(1191,3383607),(1192,26598655675505854201929736),(1194,1071984270166614182),(1195,153933775577108),(1196,14093884496544566927422),(1198,423386745632137236),(1199,186923151335444),(1200,3383679),(1202,572008835628646455),(1204,69823887761439),(1207,17249017920),(1208,9187523502580310417472),(1209,75264524646615216928915640),(1212,119307280253000),(1213,119305065267224),(1215,9445854480807251869865),(1218,1391648023146627120),(1223,7969822171451248672808),(1225,972846796798476360),(1228,9408668240539762811030),(1230,3416405),(1233,1337598229742911508),(1235,140754603049148),(1236,1724914395572043824),(1238,125352446599271),(1241,1112492474403037332),(1246,67101249760377172994998414),(1251,8523301086745796616327),(1252,3023207),(1253,1121515067961434281),(1258,3320765255823988736044),(1261,846777897163399315),(1262,1121531560635736217),(1276,1153058958325751965),(1277,1153042463503818926),(1279,3416373),(1281,2793781),(1284,3246933231987669106708),(1287,828762948898103444),(1291,3514709),(1292,140204444549304),(1295,88521223381022),(1300,66526359617556),(1301,8120729620),(1302,3383655),(1303,72846340749789059542728840),(1306,27716730968),(1310,9445602261634255134873),(1311,1121498015665127448),(1313,2576123542324171682469133957726216),(1314,3449175),(1320,12685058222),(1322,124523528839379409598750790),(1325,3837377681476855341064),(1327,1044961022799618212),(1329,107598235332395619655786537),(1333,89464680070542517336350758),(1334,8449433044008532385925),(1335,828762948898103429),(1336,11437553318590417379366),(1341,423386747175845926),(1342,1153058409375654104),(1344,1531279404817907785),(1349,846777897297813668),(1350,1950092727203282982),(1351,1040433780048076967),(1353,8449455563656272453805),(1355,1044961022799282245),(1356,1044961022798503973),(1357,1080989261941514281),(1360,1157562008733728868),(1361,141303955308656),(1363,2924841),(1364,1121499673590669445),(1365,314470925933212749247080030237),(1367,69822218406319164579029124),(1369,15532901661179784798246),(1370,9187334333253817720985),(1371,1044961022799356068),(1374,396355253806972966),(1375,396355253806997542),(1376,414379546377396244),(1377,12544911999784931786840),(1379,26598766387497142648471569),(1382,1153061708850118846),(1385,9187383865151929393300),(1386,1121523316177961144),(1387,1121523314298650777),(1391,75263048623324056102576276),(1393,9187586561773535666329),(1395,17249017982),(1396,1720444884831707167),(1400,1040450824827363480),(1401,89466672372950071207338009),(1408,1121523316177813670),(1409,1531279404549349396),(1410,51683221241876),(1412,8412562077158187901096),(1414,9076694401758298259591),(1419,279807698323500495343442067494),(1420,15200626083974682902576),(1423,13171484235866900856880),(1424,7221171701026411524565569530273860),(1428,8523224525002509770911),(1429,8120942680),(1434,9076843046387409870919),(1436,1153058959735431356),(1438,9076843046387410083975),(1447,67102172214685994126139542),(1449,13208364209916567396390),(1450,8523251547150365401238),(1451,71939277553794800009076881),(1454,30528845261953755143987229),(1456,9445881487560468258997),(1460,22952001609),(1464,8560262142083443769413),(1465,1540287703718494281),(1470,4624934140076169162931527503552660),(1471,15975348768584749056008),(1473,8855504633851429560477),(1474,77380366227897947212153013),(1475,229254080528404),(1476,1153061708849987774),(1479,39881464807687552245538127700252852369),(1482,4021840617514677665836),(1483,170428463505427),(1486,846776247694557221),(1487,140752253845691),(1489,1153061708850118751),(1490,140204444328124),(1492,14094708658021262041135),(1497,100617461932185),(1505,103374078517965173001846791),(1510,1153061707239055519),(1514,10330573020586693566469),(1522,13134550210374026240036),(1524,9445723861023552995476),(1535,2109588490735310581555671108583432),(1539,1720444884026376251),(1542,74357830281905344559374511),(1543,140203907260589),(1544,238048428613670),(1546,4685765761687045447728),(1548,1062970470016843933),(1551,1153054011127464123),(1552,9076883578782177681577),(1553,9445858998149767930030),(1555,2941239),(1556,1720506457818644542),(1557,1121528812125200541),(1558,140204444582076),(1559,4990042270533722211557799604961414),(1560,609136625549358428175966994566),(1561,633902378359608698477062373582),(1562,197366498385958),(1564,9408960999255694549160),(1565,1148554810352271576),(1569,121504155762756),(1574,1153061708312797356),(1575,4685927898421127274525),(1576,1153058959735431388),(1580,1121531563320475832),(1581,14093884491596093440062),(1585,1153058409375654072),(1586,1878056576125435977),(1588,9187302805307445731481),(1590,1121531563320582328),(1591,991302),(1592,1121526065091354820),(1596,1860043277731438630),(1597,609136019573626447386241253544),(1600,140204444467390),(1602,3800484191129942917140),(1608,8449437548707872874653),(1613,38485054693401),(1615,3246933234736448290836),(1619,9408884439714182586569),(1620,8449455563656138137748),(1622,9445881521099398504670),(1623,1387144422915194909),(1630,1148553161084362911),(1632,8117414155483744403489),(1633,9187325324955051303060),(1637,186931808337940),(1638,1153058409979633880),(1639,1153058409308528856),(1640,71335183677961894706487477),(1650,11806488200064943972400),(1651,1396185707835744309),(1654,111225344864159681416273961),(1658,1148550411500036253),(1659,77380661380308926490812592),(1660,1062977070777794597),(1661,1121523865061089433),(1662,10921224649951651635208),(1665,65289410679070554162667655),(1666,140203907653852),(1667,140204444418232),(1669,633897844075997771393242734740),(1670,1121531563320606904),(1674,1121531563320598712),(1675,1121522214787014809),(1680,69822882502617717389164677),(1682,1144046262788145329),(1684,8892371076208741654664),(1685,8523251547150365376678),(1686,140203907670206),(1687,9408911461862038323398),(1689,1837528577726980174),(1690,9408924972660920205478),(1699,224853684822022),(1700,1080990362527146057),(1701,10920940892388331790341),(1702,1153058958325833902),(1705,6789217068525815013509),(1711,70124745022643199228035236),(1714,1044961022799421613),(1722,1121523865061089449),(1729,1121531561642565785),(1734,905316443633033348),(1737,77380476890271016085127188),(1738,140752186679453),(1739,1121531563320213673),(1740,633898146676459638311846748357),(1741,1535784104560762918),(1747,13208904684757167489125),(1750,188022394527751),(1755,188023401283657),(1763,1148554810687865054),(1765,30830486416546749686530052),(1768,9445858997602294005933),(1772,75264192533139553281425462),(1773,136905372393641),(1774,30829305680793252013326340),(1775,1121523314298642585),(1779,38387564200851427920691238),(1780,188023401283591),(1781,77380439978821254500040758),(1782,140204444598494),(1783,1720444884026515518),(1784,136905774579814),(1785,423386745632170009),(1796,22952001561),(1803,1121528812863422647),(1806,30830929165428868883472390),(1807,11437445230550093045801),(1808,1396172513494884393),(1813,38387195256937462955900969),(1814,1630329),(1815,1062977070778040357),(1816,71335183677961894102401192),(1818,846828064673895681848946450520),(1819,819750800968704151),(1822,126457663250583),(1823,11363487112520941248532),(1825,1441240395807178800),(1826,1112492474403037348),(1827,402911604487585484466286757983533620412420),(1829,11806488200064944005168),(1830,3800484193328966434857),(1831,272378244514577812723161440294),(1835,4685981958109867204649),(1843,1032553218108844285700791181360),(1844,812120101089506725772176728089),(1845,13221437460),(1849,1819524072808636460),(1850,108203546837467972772610086),(1853,7969898772228406386757),(1854,418884248603820060),(1876,5679688777407067278841613939580948),(1883,3300651863962442258184686106010718856999387140),(1886,841829453106500179803148173316),(1897,405364103403053074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s801343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3adc38384991c95 0x1d840ea81cf0bee 0x28d472780430f5e 0x23fc6ef89250c22) (w 0xc14781a70222 0xfaa0e2c9170b6e 0x126420888210f62 0x3446a3870708de)) (q (w 0x1e3453541cf8186 0x2240e781d119ce 0x73e2db828f0742 0x287c0e7818111fd) (w 0x14f429c85351192 0x22dc251897b038a 0x32c05e8003124e 0x248c06180d1019e))) (q (q (w 0xc401b807715ce 0x33e46c9403191ba 0x1de2a28609091e 0xbfa0c0cb870f61) (w 0x91c56641c58d5a 0xf544cc85c90a86 0xc7c0768151179a 0xa0c5e641f58ce6)) (q (w 0x88e50c892a8433 0x176464042438bc2 0x252c2928dd1079a 0x174c0bc872d1582) (w 0xcd403b82191192 0x178449582430d52 0x245c07c800307c2 0x17841cc869482f3)))) (q (q (q (w 0x5e4121c97b122e 0x5020bcc031006e 0x506362860b0276 0x132a0bccae702f1) (w 0x14240bb42458d52 0x1afa0bbc5e10d2a 0xc2123c6090a5e 0x2b9c0bc80cb0486)) (q (w 0xfc45ea809a82f3 0x90e39b87b7051e 0x316c36b84971249 0x13cc210824307c6) (w 0x1fec3f8894b12c2 0x14602884d88487 0x13dc28b87050ffd 0x6be15c8b05035e))) (q (q (w 0x7740b4854f1249 0x3af420484810022 0x1e2450b84eb09da 0xfac27983a50326) (w 0x9643d887ff110e 0x776001828f0aa6 0x93e70f879118b5 0x27fc603821d05a9)) (q (w 0x8764a78961057e 0x3af4204801102d1 0x154c001824309da 0xa12bc8dd00a2) (w 0x28418541af835e 0xf442f985ab0c22 0x504362892501e2 0x15242a785250022))))) (q (q (q (q (w 0x13ac75e866b0cde 0xda445b824304ae 0x144147836106d6 0xc29588c911ba) (w 0x772008c553035e 0x6bc008858f02fe 0x19dc68b88a100a2 0x2374001828f0aa6)) (q (w 0xc14589170bc2 0x1ce415c80ae8023 0x10b402a87c71b96 0xdac2ba84f90202) (w 0x2e52028c73706c6 0x33b4320805588fe 0x24942d586110143 0x252c42b848300a2))) (q (q (w 0x1fec3f887f7133a 0x154c1b5836900c6 0x18a028c003051e 0xfac0bf87b1133a) (w 0xc14780510b1e 0xdac1f182a480a3 0x120c0c940af8006 0x18c3fd899d0f16)) (q (w 0xe94057858f02fe 0xa3c68b88a100a2 0x23fa028c9170006 0x14e429a8051003e) (w 0x249c46e80110a7a 0xa2a008c5530006 0xfc200fc0031a2e 0x1ebc102808d013e)))) (q (q (q (w 0x1e4c4a7876704c6 0x1c8430b81cd14e2 0xa3c38387010932 0x108461840518742) (w 0x249455e854f0cea 0x237401981d903a2 0xb4c028403391fe 0x1ebc10e87b0811b)) (q (w 0xcc383808d07d6 0x9841d0801f0a72 0x345c2f088ff056a 0x23742518917051e) (w 0x4406880c3124e 0xc018855302f2 0x9f41034011806e 0x7e6f484570352))) (q (q (w 0x38fa008c01111dd 0x2a5c28240318f16 0x4145ff872f033e 0x17414785c302fe) (w 0x23601e89228067 0x91c1be814f08ed 0xbec317862d0d52 0x190a04fc5c90a9e)) (q (w 0x31c427985f30876 0x1e1c204894b10ae 0xad46578c9f0f02 0x54445b88ff06d6) (w 0x183c04f85c90872 0x2342e4854f05f6 0x236001828f0b86 0x2b3462683950465)))))) (q (q (q (q (q (w 0xe44410862f0f1e 0x1034101836106fa 0x33c45b86751246 0x2bc04f88b6815f) (w 0x249c2e1808d019e 0x2bc01e408d9256 0x109c4af40af9246 0x353447f8525056a)) (q (w 0xc21c88b702a2 0x371c3178c810d52 0xf142e4809f0cea 0x23429980af013e) (w 0x23649385c31256 0xdf436181c50d8d 0x2be02e835e813f 0x212402981d50415))) (q (q (w 0x27c361825506c2 0x267471f895f0a4a 0x201c3ff87690f16 0x182c1e688fe813f) (w 0xdf42928c2d0342 0x371c64082731a9a 0x109404f84f30a66 0x1aa40018923124a)) (q (w 0x170c147803d0ce6 0x79a04fc003124e 0x20dc71f8caf081e 0x1ffc401878b170e) (w 0x14c46a64105900e 0x30cc139847108ea 0x13cc2998dc71902 0x24942e18425020a)))) (q (q (q (w 0x1aa40018927116e 0x91204fc09f0ce6 0x23fc0fa83d306fa 0x41633983951c3e) (w 0x130c0a7c235089d 0x1afc0ea85f30c86 0x183c288852d0b12 0x4140668acd08ee)) (q (w 0x20dc42b8923048e 0x200c4a58797008e 0x1aa421c88070ffe 0x249c14785c30ce6) (w 0x24946db84250006 0x27c06180cf0946 0x24ac04f80cf116e 0x1392023c8dd011a))) (q (q (w 0xad413088c9021a 0x544087811711fe 0x17242a7833f0a1a 0xf842ba8675199e) (w 0x23649186c90872 0x1e2c42b8e3f0141 0x27e14787fb0fee 0xe4c09d83551569)) (q (w 0x28635f86c30c16 0x2ad41ca89a912b1 0x2284050866d0d3e 0x149409e836b015e) (w 0x232404f895f00c6 0x14f429c853511fe 0x249430884870c3e 0x248c2e1828f011a))))) (q (q (q (q (w 0xf402383e1124e 0x2bcc580408d8006 0xb2c3fd84210ed2 0x28602e85c309da) (w 0x146a057c0e50005 0x11bc39d812d0a6a 0x2ba46a3870106c6 0x1e2c4b081a305aa)) (q (w 0x17d4330865d093a 0x1fec3f8899d0fea 0x2a040fd83b508ee 0x33c292852f0a5a) (w 0x69c2e180c301a2 0x3960018923081a 0x1fc4082c94b16d1 0x130c2528a54825b))) (q (q (w 0xd841e541798846 0x2da20c9c8291042 0x4b454081930ffe 0x64e491840d0b86) (w 0xe4418f80ed0211 0x287c0e78d0b11fe 0x64c29e85351192 0x2f449180e502f2)) (q (w 0x87a0c9c9270006 0x12421a81f3096e 0x232408685930b22 0x43c08b88ff04c2) (w 0x17242a7833f02a2 0x10e41f08553199e 0x43e33a85750d92 0x128c0878193116d)))) (q (q (q (w 0x11c001808d019e 0xc7c076835a821f 0x7640a741178b86 0x45c47f82b5024a) (w 0x14e429a88c9024b 0x249421284870a7a 0x43c25189270b86 0x23406180cf008e)) (q (w 0x62c089404791ba 0x39cc0b5408d863e 0x2ffa087c77b172a 0x67c013802b1982) (w 0x15bc0b486bb0d72 0xcc20488b718e2 0xa3c2e1805d0142 0xf4491854f0b92))) (q (q (w 0x12943688062804f 0x214c428899d12c2 0x1345bf87fa8057 0x10240cf80a909da) (w 0x38c40b181970102 0x17cc4488c710ada 0x33b432083470982 0xa3c2e1813d0056)) (q (w 0xae2a785c90006 0x38fc20586d113a9 0x1e2c5c38961094a 0x214c428839b074a) (w 0x170c322812b10ba 0x82416e4033851e 0x1024222856f033e 0x1b42050c54f0b92))))))) (q (q (q (q (q (q (w 0x13b45c3809f110e 0xc01984c30142 0xb72019c03d0b86 0x17cc0cf86410ae2) (w 0x13b42048c710ade 0xcc29c8535013e 0x170c01588b706d6 0x248c2a785c9051e)) (q (w 0x81a015c003007a 0x1ffc3b4899d00ce 0x70455b4033900e 0x9ac0078359014a) (w 0x143c4de81650266 0x12dc2598049027a 0xcc27c40679192 0x16442c984210396))) (q (q (w 0x9c450802b0c1e 0x170c33a85c90a9e 0xf45738923051e 0xc442e40278006) (w 0xae1478645021e 0x4ec11682c71569 0x190413883ea8063 0xc41178b951ce6)) (q (w 0x131c4488191169e 0x14a41b5877b0056 0x257c031831f01da 0x2324057809f1142) (w 0x14f429c853511fe 0x1844243861f0a66 0x2b9c01e8027124a 0x9e001828f0b86)))) (q (q (q (w 0xae2fa8b1f17c9 0x834279844119d9 0x222c3b48a4510ae 0x39f4368888f1112) (w 0xae14785c30056 0x13145f289470159 0x2322018c5c30bea 0x52c0d680ed15d2)) (q (w 0xd8424c86c50e0e 0x26c1f54033834e 0xcc41087b10346 0x69c14785f30bee) (w 0x207c08288268067 0xc473e86a10066 0x19d418f802b0c2e 0x4b449288ff1502))) (q (q (w 0x170c00184870222 0x10340d380c301a2 0x22dc2a980e502f2 0x2cf403e402b819e) (w 0x55c3358081010a 0x1a3c1be82510d8a 0xaec08f8b4f0212 0xc7c08b80ed124a)) (q (w 0x143c0e788ff0cee 0x14cc29e85351192 0x154c0bc80e50056 0xc45b80bd0872) (w 0x185458c402b819e 0x38c2018c4c3094a 0x13142f98b95045e 0xa3c2e18ced0c82))))) (q (q (q (q (w 0xcc08288508067 0x170c001828f0062 0x82c0298234807b 0x201c4a58769089e) (w 0x164c21081cb09e6 0x33c01e860f0b22 0xc14780310186 0x2c0201ec54f0b86)) (q (w 0x33b4210844119fa 0x1da4522885709e6 0x1b4444788891116 0x19a029c28f0b86) (w 0x2ba447f88c901da 0x1c343cb888d14e2 0x72c2798435100e 0x16442c984210092))) (q (q (w 0xf435080530c1e 0x249433a85c90a9e 0x170c21c83e1090e 0x248c06788b70946) (w 0x33c359403d8006 0x21743b487b70196 0x23fa029c8511296 0x10842c88ce7011a)) (q (w 0x172433a853d1192 0x1314224407d8a9e 0x1f54029840b00fa 0xcc42e88550f2e) (w 0x22dc21c85c90a9e 0xa3c0188923019e 0xf429a853d0b86 0x9c00184a30056)))) (q (q (q (w 0x11c57386e7124e 0x170c21281248067 0x14e46480c3019e 0x19c0768abf11fd) (w 0x108402481cb086a 0xcc30785910b26 0x249433a85c90a9e 0x14f429a88c900a6)) (q (w 0xac4918031007a 0x9c06784a3116e 0x2b9c49385c3051e 0x1b9c001843907c2) (w 0x4447788dd008e 0x1740934027806e 0x20c24d402b881a 0x182420c852f09aa))) (q (q (w 0xde1698e468067 0x24a201ec98505b9 0x261416b4047804e 0x29b2029c2b50742) (w 0xc3c1a640678582 0x5e2e8801680fb 0x272040c5a514c5 0x19f460640838666)) (q (w 0x2362e8812e810b 0xd2a04dc37902e5 0x170c30c409d864e 0x1be193806e813f) (w 0x37ca050c6e90311 0x140c4ae40a58a06 0x2be31685e48153 0x532072c5db12e5)))))) (q (q (q (q (q (w 0x1ba40e441058dce 0x4462d28e4e821f 0x582089c5a9090d 0xc6c04c41178986) (w 0x10e2cf80428133 0x121201bcd4b006d 0xe3c4ed41258a06 0x4ae2068e4c824f)) (q (w 0x502096c4ff07d9 0x19d468a412f86fa 0x50661c892a8267 0xc4c0a085c90445) (w 0xcac56b4141804e 0x2600482108297 0x133c2178cf7002e 0x32b428681050a8e))) (q (q (w 0x1b9c35485cf1876 0x32b4361851d174a 0x34d2082c6e70d52 0x2944135826702b6) (w 0x1884696850d020a 0xcac37385cf1876 0x18b45d18b04820b 0x27e45d2852508ee)) (q (w 0x1aa433a838f1b2a 0xa6c450414d8dce 0xc3618525116e 0x37b20a7c6e70d52) (w 0x29452885330c5e 0x53c45b88a102fe 0x296001832b029a 0xe3c15e81951859)))) (q (q (q (w 0x53e2ea8916829b 0x24ac37380a518c6 0x40602e8100814b 0x143434a85cf124d) (w 0x54637384390cea 0x249a051c1150145 0x544195815b8266 0x248c632872e82a3)) (q (w 0x27e429288a10202 0x22820b0c6e70d52 0xc49188b70a16 0x28c590416182c2) (w 0x53468386e70872 0x2202051c40d0656 0xdec528846d0bb2 0x20ac04f88910146))) (q (q (w 0x1fc43fb894b0fae 0x584491840d1606 0xf840a886390b86 0x28e37386750006) (w 0x333c50c832b0a19 0x24ac37380a30b92 0x50446e80a50872 0x179c68640a3804e)) (q (w 0x4ec0588304814b 0x2aa417281bf01c6 0xb0433b83131516 0x5461b0858e8283) (w 0x2d841e6860b1859 0x1b9c3fe8c7b1872 0x58616086770626 0xb2c3f881fd18f1))))) (q (q (q (q (w 0x24aa0b2cb03190a 0x5ae051802702c2 0x5ce1c780dd1365 0x5e62b68ab30f65) (w 0x396636866701c9 0x9a4299860f1bd9 0xff20c4c1d3160a 0x27e445b836f082a)) (q (w 0x16940c48525093e 0x1b9c35480030a96 0x249c31485148323 0x62429985ab1bda) (w 0x62637386a9160a 0x14cc0c9c1851101 0xdec45b817f0152 0x62429286c313f2))) (q (q (w 0xf8449281911246 0x1b9c35486730006 0x5bc00f418991fe 0x252c51680071056) (w 0x1fc43fb87970ed2 0x1e2a581d30ff6 0x24ac46e81891141 0x7e01380a302d6)) (q (w 0x7c19589791a0d 0x2c0a00fc0271256 0xe7c402416f9b36 0x183c41b81868323) (w 0x2dcc5668803032b 0x614528853307ae 0x28642cc88c9020e 0x248c0c888a10656)))) (q (q (q (w 0x74c21285b102de 0xc47f8189124a 0x237449586e70ce6 0x9c051816b003e) (w 0x1ed420988b6803f 0x81c007876701b2 0xc1c1ca81cb03e2 0xb940cf80f116aa)) (q (w 0x2ca45288a8b1552 0x2324491828f0b6e 0x4cc1608677124e 0x3c408440a38626) (w 0x359448b88c904a6 0x14ac05185c90a9e 0x1a6a051c3130006 0x7c051897b029e))) (q (q (w 0x28e33b80270626 0x67c0e58831040d 0xe3c0788a8b060e 0x30ba06cc2c114de) (w 0x38c0788229001a 0xc4c55482e5038e 0x5fc0a882c10cee 0xa3c30880d9116e)) (q (w 0x249c46489230b56 0x3e433b8313014a 0xc2958925122e 0x3c409d8492801b) (w 0x3661898a6f1922 0x22dc0a0817f02a1 0x249c464828f01b2 0x19dc1898c6d01f2)))))))) (q (q (q (q (q (q (q (w 0xc295800d01b3 0x33b44e48b52801b 0x117c18384c10396 0x3c58680b500d2) (w 0xb9407e80d70812 0x152c2ce82c11552 0x19dc34d85e11246 0x2aac46440b58626)) (q (w 0x38e1b08a5118d2 0x18445d988b7016a 0x245c49388a1051e 0x2494006897b1c2e) (w 0xc18982c10146 0x2ce2006c01f004e 0xa12051c5ff19a2 0x2d62b687b50be6))) (q (q (w 0x10bc00b800900b5 0x36546158477099e 0x2609986f30baa 0x14d44a780391c39) (w 0x2a425084110e5a 0x5fc64d836f12ae 0x372c27c40178742 0x1e5c4a58483172e)) (q (w 0x18c3fd87f1133a 0x16dc29a85390332 0x244938965051e 0xe844918017116e) (w 0x11da01cc0030aea 0x23463886ab0832 0x1bcc63685ff0146 0x16e2a785d50cea)))) (q (q (q (w 0x2c0461880450219 0x175433a842f16ae 0x1140b340a38a9e 0x3c21980931602) (w 0x1aac29681370272 0xcc0c680a308ee 0x22dc0bf84168067 0xa3c44885330066)) (q (w 0x16c4938ac712ca 0x232401c854f04a6 0xe8436483e10baa 0xe600188ff0a56) (w 0xfbc27b85131cf9 0x12c38684eb0352 0x1e3c3ca899d1052 0x152c2d282f70952))) (q (q (w 0xe84492892303a6 0x57c17b40458006 0xc1d0892503a6 0x23fc01c80450aa6) (w 0x52c4504039922e 0xcac284869c808b 0x1bcc2f388a100b7 0x9c00f800d0072)) (q (w 0x1da41b88d328127 0x2c5c27584ed0f2e 0x18446f380071076 0x10fc493828f0552) (w 0xe842a585a50952 0xc492892303a6 0x223c3308a8c800f 0x28e3088c5b106a))))) (q (q (q (q (w 0x1b0c2f985250fe5 0x2d41f540fd8d82 0x199c07e836105be 0x25ec34a869d0cca) (w 0x229c2d5828f0c22 0xc1d0805b114a 0x11404980070bc2 0x7c00688ff0072)) (q (w 0x390c09140b5804e 0x1d9c03480eb0f6a 0x67c06b8207001e 0xfaa07ece451366) (w 0x3f41b086bb02f2 0x249c46485ab051e 0x1424571866704a6 0x24940e988a10656))) (q (q (w 0x1c2f080b50216 0x23fc1d080450126 0x7c00680390006 0x16a003c917004e) (w 0x2372006c6f30bce 0xac4914007800e 0xc29588ff01b2 0x13e476984ec8057)) (q (w 0x26744a7894b172e 0x1364397872d0a6a 0x17401583a10202 0x10340b2402b8006) (w 0xe649284251246 0x394379835d0b3a 0x11647f81330872 0xf741838d53155d)))) (q (q (q (w 0x16e16080ed0212 0x22dc02d8c4f1191 0x2ecc33b86c907c2 0x248c001802b1142) (w 0x164201cca9b0072 0x1ebc307894b09ea 0x14f41d383f110de 0x22dc02d88c902ea)) (q (w 0x14345d98927051e 0xf842e4854f15aa 0x19dc00186c90872 0x2944549405b8072) (w 0x232455a8c690276 0x249c49281130a7a 0xb0401c805b1142 0xac1668a3f008a))) (q (q (w 0xb6c491403991fe 0x3740b98d0d0b3a 0xcac07286f3071e 0x5bc49140458872) (w 0x394099892503a6 0x16e21c88a10656 0xacc49184291605 0xe841c780dd1986)) (q (w 0xac01c80031142 0x47411d82f28127 0xfac1f88361028e 0x1fdc3db87971056) (w 0x22dc2068b030ff6 0x24c493828f1246 0x228419583a11536 0xc015803900b6)))))) (q (q (q (q (q (w 0x3ac59e811a8127 0x70c4648a1f001e 0xcac06e82bd024e 0x2d62a785c90cea) (w 0x252c5cb8bc30469 0x217442887970ed2 0x2e5c6d6823481b3 0x8343b0894f1296)) (q (w 0x67c06c80ad088a 0x10242b5856f0be6 0x1912056c28f0b86 0x1fdc42b864100aa) (w 0xfc41b6814709d2 0x29a02ac18107d6 0x27c2258891009a 0x12dc1328c110fb6))) (q (q (w 0x12421a81f3095e 0x16442c984210396 0x14d405680550c1e 0xc446488b70682) (w 0x2d449385c3051e 0x24c2a985c90a9e 0xe8417684390cea 0xe402d88a112d2)) (q (w 0x2492024c0030056 0x16c02489270772 0x1c46e80390056 0x23fa003c027003e) (w 0x175c111801f863a 0x11f42f688fc8057 0xe600f8ae71bd6 0x184c340859f0069)))) (q (q (q (w 0x12607c80030c7e 0x2a8449c859f00bd 0x12602486e71546 0x28644908d17120d) (w 0x7c01c80490bc6 0x167401a402b8056 0xae01580068073 0x2b9c001858311dd)) (q (w 0x1c19988a10093 0x1c01c82230056 0x18c4692402b8006 0x34ac1638955045a) (w 0x348401181b50276 0x8e0f4838b01e2 0xfc202ac2cf0005 0x2d5c13c88910306))) (q (q (w 0x116c22983950442 0x18cc3378573060a 0x163411480e1036e 0x14b42af847701e2) (w 0x35d433b86b90a5e 0x5202dcddb0046 0xf440f083030566 0x8b200ac67703f2)) (q (w 0x4bc33586ad01c2 0x1edc241805b002a 0x14e403187fb133a 0x4f402a85330a6a) (w 0x24942cf89230c22 0x14ac4648ddb0046 0xd401c86c9122e 0x163200ac58b0006))))) (q (q (q (q (w 0x8840de81b701e2 0x9e4149889100f2 0x22dc0bf836b0b1e 0x24942cf8923002a) (w 0x376c2c580350046 0x23fc48b808b1192 0x14ac07c86c90072 0x5600f88ef0006)) (q (w 0x15647f897b1ae9 0xc0038039002a 0xa1c47740158056 0x228202fc00300b7) (w 0x19426e40638666 0x15ac2578609086e 0x248c204846308ce 0x1ec01a859f00ea))) (q (q (w 0x23244508925124e 0x4c434d8667122e 0xb844bd8063075a 0x17c0018039056a) (w 0x23bc003802b002a 0xae218892a802b 0x15ca02fc0030072 0x3040dd86bb08b6)) (q (w 0x14346ba4065811e 0x954094407991fa 0x2c43a28091096a 0x2c1407a88070a52) (w 0x14f41d381eb09ee 0xfc464800b116e 0x167c49280230912 0x162c25380651246)))) (q (q (q (w 0x22c6ed82c11aea 0x3e402f807911fe 0xe41948431059a 0xc01c80550006) (w 0x52005c007002a 0x1c00180390056 0x3c0f184768047 0x49c4a18d95083e)) (q (w 0x1284184402b871e 0xdbc64d80a91582 0x248c01588b702fe 0x199411883a103f2) (w 0xc19480391b2e 0x365c33385370de6 0x122445b402b8652 0x248c2cf8925002e))) (q (q (w 0xc49382cd094e 0x1ac03982c4802f 0x10c401580170182 0xc17683290072) (w 0x167c4914017922e 0x249c253809d0057 0x4c448b88a1124a 0x8c00b897b075a)) (q (w 0x5416683290016 0x1674036400b800e 0x241c33986e7006a 0x5607c84390006) (w 0x143400180391ae9 0x12407c8439002a 0xccc18e889a802b 0x24f42da8034802f))))))) (q (q (q (q (q (q (w 0x12601c8a188047 0x161202fc0030046 0x1b201fc03f01de 0x10e445586730dce) (w 0x1ae2d1803480cb 0x17c50c86f30aba 0x5400180650666 0xc01c80070016)) (q (w 0x1b9c300405f800e 0x88c21c83331156 0x17c003800b002a 0x5600380030072) (w 0x4c46ec85a91209 0x7c286805f9aea 0x3e421c8003006a 0x7e001803900b6))) (q (q (w 0x17e402dc6f3124d 0xc01c85a30b6a 0x10e4072892680cb 0x16a401f892480db) (w 0x17c286892300da 0x7c00b80650072 0x23fc00186c90872 0xac200bc003006a)) (q (w 0x22842d185b500b6 0x16e0018035003e 0x2c00a801f00c5 0x394491401f800e) (w 0x17e02d8439124e 0x102420e802500e9 0x962a7846b14be 0x36b427985350469)))) (q (q (q (w 0x253c4a584a5172e 0x282416c843d0f02 0x249415a8025033e 0x17c2d4892311de) (w 0xe8401c8439003e 0x5402d8003002e 0xc01a80070016 0x37c46cb4015800e)) (q (w 0xc01a80230b46 0x1a6c08a850c802f 0x6ec28382e70156 0x24ca00fc3290182) (w 0x56c4924017802e 0xd419485a30b6a 0x10e400f89230006 0x2c00a80030072))) (q (q (w 0x268c5354007800e 0x74c15a8927034e 0x5dc47f85e71246 0x1b9c683831f031e) (w 0x89447788a10ce6 0xf8446e892b122e 0x1c28184ff09fa 0x1e044a78ce68017)) (q (w 0x33ec47f82b505b2 0x69c28188a109fa 0x340c06a811e802b 0x8e4648a1f01da) (w 0x258441481a90349 0x962a581a7110e 0xf202dc53d05dd 0x22dc180836b072a))))) (q (q (q (q (w 0x16c464802301da 0x72c0ea85f7004a 0x23fc0888043063e 0x249c0be8611051e) (w 0x16742ea85e7124a 0x245c27e81a7002a 0x5628188a109fe 0x183c2c8842109f5)) (q (w 0x223c3ca870d0dae 0x4dc05d40258f2e 0x2adc0148154807b 0x13bc019819f0a4a) (w 0x27fc4ce853305b2 0xad4364878f004a 0x1bcc33a8d1711fe 0x153c2f08a7d01b6))) (q (q (w 0x1ac471740298812 0xa44ff803d05b2 0x36c0b48ce70f1e 0xe841f088c90a1e) (w 0xd842a78675056a 0xa3c029836b116e 0x23fc46e86f3124e 0x23bc2f08a7d1a2e)) (q (w 0x223c61485908053 0x1c3c27d87970842 0x153c014853d0e22 0xe842f088ef0cea) (w 0x332a014cd1711fe 0x19942e586c30812 0x13c40c3403d8d2a 0x249c2d58611049e)))) (q (q (q (w 0xd840cf803d0de6 0x267441b82d705b2 0x387c3c7879313fe 0xe8415a8029124a) (w 0x248c68b85e111fe 0x245c47788a1002a 0x140c27f84fd11ba 0x1c443c8805a802b)) (q (w 0x1c00a800a8053 0x24ac0be89228017 0x1bbc492822711fe 0x242c2e6833102ba) (w 0x237448b88ef1142 0x13fc27e800b12de 0xaa2005c0070a06 0xe8400ac1d3186a))) (q (q (w 0xbdc6138186807b 0x1a021c0a309e2 0xb04071405f86ae 0x1912031cbb3116e) (w 0x20a442885631cf6 0x72c5a98833145a 0x2c3403480ef060e 0xb940cf80d7001e)) (q (w 0xb040318a8b1552 0x24ac49386110cee 0x152c006832b1a0e 0x23fa032c14b124a) (w 0x341c4958065007a 0x24942d584fd0656 0x34493828f0296 0x10a01ec4ff122e)))))) (q (q (q (q (q (w 0x345c47f81d30742 0x18442d5803d1246 0x52c492800d124e 0x341c49584ff122e) (w 0x2e1201ec4fd0656 0x242c2f086990706 0x3401e897112de 0x13fc27e88dd122e)) (q (w 0x2c02f803d8656 0x3ac06a400b800e 0x10e0c58adf0106 0x18ea014c3a10051) (w 0x32bc029878104f2 0x232402188b706d6 0x1544b782b50052 0x249c2f6897f00f6))) (q (q (w 0x140c48b898f124a 0x13f41998131075a 0x2c0fc805f11de 0x129a021c00709fe) (w 0x249449380c10056 0xca416685ed00f6 0xeb409888a1122e 0x2c02183290057)) (q (w 0x1c27e84ff0a06 0xe7c23440079252 0x8f4362400b856a 0x66a021c5250812) (w 0xbdc27c82a91cce 0x253c4a58a2d10ae 0x16dc3d787b10f6a 0x14e4b285350a72)))) (q (q (q (w 0xe8a02fcb350dad 0x19605e8313141e 0x1a621c8011000e 0x194c6b2862b0459) (w 0x14d427b406d8cd6 0x1e54025870d0c36 0x169440282f70f1e 0x248c004892503a6)) (q (w 0x1b2004c0030742 0x242ff8b39183e 0x30ac6ca8477099e 0x24ac06480bf071e) (w 0x228447f83a311ba 0x12e2f386f309fa 0x1a34036c38f0745 0x2dc3714073814a))) (q (q (w 0xec2cb80f70cde 0x18c405784611c6e 0x2bc41ed84bf0812 0x186a01dc4390aea) (w 0x152c4028b170bea 0xec49281d30c22 0x14bc23b809709a2 0x60c68588910a4a)) (q (w 0x16dc02983f102e2 0xa3c1c784391246 0x42c464892711ba 0x259429a85390a66) (w 0xc1f088a10742 0x254201dcd9509fa 0x15c0c18b010396 0xcc23b889115e2))))) (q (q (q (q (w 0x13f42a78253005a 0xe841f088a111ba 0x6c203ac8ff1256 0x1ebc10383eb046e) (w 0x1e4c4a787550ece 0x16ac21f82f70e0e 0x1d403cc92503a6 0x1a446ca803b0aa6)) (q (w 0x237414782cd0d26 0x23241c7868d124e 0xe844b285330216 0x13f4495800311fe) (w 0x8140e883668077 0x1ebc27c83f101f6 0x1e544a787670e1a 0xacc0cf82f30f26))) (q (q (w 0x14e401d82e505d6 0xe3c14783a112ca 0x24ac49380c9017e 0x228447f83a311ba) (w 0xc00880690096 0x10e400380bd09fa 0x2400d86948077 0xe3c47f86f30bce)) (q (w 0xf6c2178b708013 0x24942ea8439124a 0x14bc23b84d1002a 0x22445c785250a5a) (w 0x14c1f881710306 0xe3c21c89230b6e 0x14e446e8927051e 0xc1d089650a6a)))) (q (q (q (w 0x15c0c181028037 0x153c12980328097 0x12c44880790bc2 0x2324299801b0aa6) (w 0x249c0858965051e 0x32405f83a10012 0xe8c46e892b11fe 0x4403482cd1142)) (q (w 0x1c05e84390076 0x261ab800307c2 0x248c49281d30031 0x245c37981ff199a) (w 0x9fc2628a5a8023 0x248c5c7840d0a4a 0x170c1c7805d017a 0x139a00cc8dd124e))) (q (q (w 0x1f644ce885b06a2 0x9fc2628e690fa6 0x642e4854f015a 0x14d44488925031a) (w 0x170c72b81171192 0x25a44b28059051e 0xe3c1d08011124e 0x24ac47f80c700ba)) (q (w 0x228448b83a311ba 0x24013850d00ca 0x2600383570006 0x2494493828f00c5) (w 0xb0417288dd1256 0x1c05e8003004e 0x377c33b831f18b2 0x16a008c0090a12))))))))) (q (q (q (q (q (q (q (w 0x22dc413802312c2 0x249c47780cf0102 0x24ac491892512de 0x44271803d11ba) (w 0x345c6ef815d18b2 0x14240038677063e 0x5c452140118012 0x66090811f009a)) (q (w 0x1c420d85e108c5 0x5400784211246 0x6407580e7100a 0xa3c2d5810b1192) (w 0x249449383a103a6 0x52c46e892b11fe 0xc013832b001a 0x242848007017a))) (q (q (w 0x67449140158022 0x249419881b31216 0x179c11f869d0d2a 0x237428484390de6) (w 0x13c102401991de 0x14401981d11122 0x14cc29e85391192 0xf842a780db004a)) (q (w 0x5c43c9876706c2 0x23bc4a787af07e2 0xa3c49588ff0742 0x17342ea892711ba) (w 0x21b424c401b8cea 0xda011c08914d6 0x248c00d89250b56 0x1e4c16987670046)))) (q (q (q (w 0x23741478ce7182a 0x22dc49588ef11fe 0x38ac491401b924e 0x28f4113892504f2) (w 0x242c4b78331047e 0x34445b80190036 0x23fc47780cf0186 0x5401e88dd1256)) (q (w 0x2400384390022 0xe9c09f89228023 0x23240ba80670a7a 0x245c49588b7001e) (w 0xf7407480ef01da 0xc01383e11766 0x19dc0088007017a 0xd2200ac009063e))) (q (q (w 0x16c4095843f0952 0x1144928923116e 0x245c195813301ca 0x662a880030742) (w 0x1d8c5cb8d4b01a5 0x149409687090f1e 0x4f41c78a1f16fa 0x103416680f9017a)) (q (w 0x8e0a183f08037 0x26746d683491501 0x8c3d787b11296 0xc491801b116e) (w 0x74c381401b91ba 0x330c0cf89250566 0xcac1c782bd016a 0x249c14785c30742))))) (q (q (q (q (w 0x108427c40258006 0x67c10381cb1602 0x15d42e4833f0156 0x154c49385c30656) (w 0x10940e98e748067 0x28b43b28033124a 0x8c3d787b31296 0xc400d8025116e)) (q (w 0x249c2e1828f0216 0x24ac47f83a10032 0x54195891711ba 0x442a88003004e) (w 0x24a400380bd0012 0x19cc65e809a8013 0x18a46cc4011981e 0x1a5461185730a1a))) (q (q (w 0x16642ed837b05be 0x19cc35485ff1672 0xdec58440158dce 0x269c12682ea8033) (w 0x64a00dca51045a 0x269a011c6e70ce6 0xe3c35489f91706 0x99c28e86e0804b)) (q (w 0x177411886550a62 0x18a467a8c510bfe 0x1ba43548b3914a2 0x1d8428f82e8804f) (w 0xc653d8a350566 0xb9471081051249 0x11a440382b30f2e 0xe546f685331c12)))) (q (q (q (w 0x4423b817b0c4e 0xe8c1c78d951856 0x1b9c33980bd1142 0x644464401191fe) (w 0x24942128cbd03a6 0x4cc48b859d1846 0xcac00686970032 0x19cc46e86a90022)) (q (w 0x30e447f80030dce 0x183c3168da6801b 0x150c3c98ded106e 0xacc1ec839505e6) (w 0xba4114822b019a 0x945d283af08ee 0x2f41d1838f1b2a 0x23fc49186e70ce6))) (q (q (w 0xe545ae40119872 0x37b436e88c90a66 0x22dc2f7862f08da 0x53428489790036) (w 0xcac34b8d070032 0x2f4491800d0022 0x1b9c33986a9000e 0xf8400480471252)) (q (w 0x17241ae400d8006 0x52008c6e702c2 0xbea00ac5990656 0x662a785c90c5a) (w 0x8c10382c31739 0xc43c985330ece 0x24940e985ab05ee 0x11dc06683950032)))))) (q (q (q (q (q (w 0xe8c1c78d95048e 0x1b9c33986a9017a 0x249c14788ff07c2 0x1b7200ac003002a) (w 0x2dcc1eb8803032a 0x8c0c885331192 0x25e41bd8a51084a 0x341c2ce827703a6)) (q (w 0x541958697067e 0x342a9801111fe 0x2f4001804707c2 0x19cc46e86a9000e) (w 0x3600489290dce 0x74c0408aa714d5 0x178447f89271246 0x574477890b0bce))) (q (q (w 0x15446c186951326 0x13fc2718357007a 0x19cc373800d09fa 0x24364892911ba) (w 0x12ac47c4009800e 0x3241e084f8801b 0x128c0034011972e 0x54573854c802b)) (q (w 0x98428740198012 0x19dc067801911fe 0x2f40048ad313ba 0x664778015000e) (w 0xc01c8a191241 0x3942d4893c8037 0x3e42ae8017006a 0x124199801b0006)))) (q (q (q (w 0x5457383330006 0xb4200bc0190012 0x6e00484c90b3a 0x8e001806b0011) (w 0x249c18b85a907cd 0xccc011892301ca 0xc00d83a10012 0xccc05c8917124a)) (q (w 0x5c00c8009002a 0x8e00c89168037 0x248c492803f11fd 0x5400489270b6a) (w 0x1bcc00b86c90032 0x249a012c0230036 0x6c37980250b52 0x8e00482d10046))) (q (q (w 0xdf409a824102a5 0x1e3c0f28a8f133a 0x339c10980e10042 0x22dc49188c90a9e) (w 0x16a42da850f124a 0x1bcc4938261019e 0x2f400483330006 0x245c01a859d000e)) (q (w 0x2400b801b0046 0x23bc00c8003002a 0x154014850e802f 0x263c49285ed15a6) (w 0x85c4b78551124e 0xeb409888ef019e 0xccc00b84fd09fe 0x1c05e801501f2))))) (q (q (q (q (w 0x4c200ac00903f2 0x1c05e832900e6 0x122200bc009002a 0xe8c492838f1952) (w 0x10c41948007017a 0x5c0048039002a 0x106c6c640198006 0x6e1db88670182)) (q (w 0x6c491859f04b5 0xb3400b89270032 0xe400380bd0652 0x245c00480150006) (w 0x1a6c03689b2802f 0x10e42868007017a 0x2400a8329002e 0x16742f1825a802f))) (q (q (w 0x5419482cd002e 0x38f423240178012 0x4840fb81b90702 0x52c03d809d1396) (w 0xe448b83290a12 0x5400380bd0012 0x129a003c0170006 0x1bcc15889230b46)) (q (w 0x6621c801f059a 0x249c49185b50009 0x54166801f0032 0x1c21c80170012) (w 0x1600180090072 0x13f428184ff0055 0x2400a8329000a 0x1e528847a800b)))) (q (q (q (w 0x11e2002c0051251 0x1e3c4a789ff0f5e 0xad46ee849914e2 0x2004c7070742) (w 0x5e0028015864a 0x1674515804309d5 0x1a14435899d0002 0x249200cc0050a02)) (q (w 0x2b0a00fc8dd0b5e 0x35942b582df0402 0x17fc33e854f0356 0x21ac4ce8015003e) (w 0xcec19e859d0d0a 0x19fc280800307c2 0x41e480050002 0x2cc3604015800a))) (q (q (w 0x34b431083cd0c0a 0x28aa010c6a90dd2 0xb423b81df001a 0x239c2e28921011a) (w 0x38c4124856b0812 0x153c00280010b3a 0x102006c5ff0356 0x55a011c54f011a)) (q (w 0x23bc06788b70a1e 0x1494362869f15d2 0x2f44ce896109ce 0x1a14515886b10d2) (w 0x38c4124824b001a 0xc188867d0042 0x10240d580150a02 0x5c2ff854f0ad6))))))) (q (q (q (q (q (q (w 0x5600280010b3a 0x862ff8c430d89 0x195c228848b0839 0x4642c881ef0422) (w 0x1994356822d0c4a 0xcdc6b282df0042 0x15ac204802f002a 0x167433f854f0356)) (q (w 0x4280800307c2 0x5600b85ff000a 0x54002801f0001 0x28ac54c82dc802b) (w 0x42ce80cf06d6 0x140434288750f16 0x400a83c8804b 0x21f40064015800a))) (q (q (w 0x14000859d02c6 0xa600b854f0bfe 0x359452882010041 0x19f42ff856b0812) (w 0xa2015c54f010a 0x82006c00d0dd2 0x38c400682490cca 0x15ac20481ab0a02)) (q (w 0x167400b85ff0a9e 0x245a006c0050002 0x237401380298b8a 0x14000800d1256) (w 0x14000801f002e 0x23740118028801b 0x92401086650d56 0x153c2b584090356)))) (q (q (q (w 0x42ce80170bfe 0x8a013c0050a02 0x22dc1c781df1366 0x5447f83a1028a) (w 0x267427388750f6e 0x28ac05e868510d6 0xac006856b0812 0x17fc2a780271c62)) (q (w 0x42ce8003002e 0x2372006c0050a02 0x14000800d0052 0x360028001003e) (w 0x19f40f68e2d0b2d 0x562a780010b3a 0xe9c29e805f09e5 0x4629c8010802f))) (q (q (w 0x14000800d0791 0x8e4303801c801b 0x32b41e78d2f0a82 0x1aa43748d2d0c42) (w 0x188471a8cac803f 0x167449586a90dd2 0x1a14434894b0002 0x32b2011c0050a02)) (q (w 0x19ac49586e90bb2 0x1a14434894b0046 0x2182011c0050a02 0x9e000859d1c5a) (w 0xa600085a11249 0x8e0118923000a 0x2492014c0291245 0x3aa4637402b935a))))) (q (q (q (q (w 0x19fc0658a2b0812 0x21d439b80010b3a 0x28ba016c5010d0a 0x228403d81db0636) (w 0x7a42ce8917005a 0x23bc49180010b72 0x139c6998564805b 0xb4c237865d0822)) (q (w 0x1b4436b8def0da6 0x37745d4825f19ca 0x1845cb80d11a8e 0x23fc1d08a71077a) (w 0x21d43cb87b70aea 0x25844358829133a 0x248c280868510d2 0x14f427b402f91de))) (q (q (w 0x1a1443488c91296 0x7e4017802d0a02 0x14040018023001a 0xa60028029000a) (w 0x306403082550011 0x139c29288b711fe 0x30c068886b133a 0x28ac0128685004e)) (q (w 0x7e428080031256 0x102407085750aa6 0x153c00f85ff0ad6 0x14000859d001a) (w 0x21fa004c02911de 0x6ac374807f041e 0x34014892b0bfe 0x19f400b88c8803f)))) (q (q (q (w 0x232200bc9611296 0x21a400b88ff04c2 0x42ce85010d0a 0xc004801f11de) (w 0x14014854f0a02 0x2641d180768013 0x269c10c80a1122e 0x24ac2d686a90dd2)) (q (w 0x17fc000859d124a 0x1404004800d0052 0x280c2734017800a 0x15ac0cf840905aa) (w 0x22da00fc5ff0556 0x7c333810f0776 0x269c15a852506c2 0x24ac47f86e91a0a))) (q (q (w 0x17fc000859d002e 0x1404001800d0052 0x1ec26f4017800a 0x2e2445083cd0636) (w 0x14c439b851d018a 0x364c03b87fb033e 0x149445b80cf09d6 0x269c33d80a1122e)) (q (w 0x16b435486e91a0a 0x1674492892b1192 0x3401485ff0002 0x5c00285010012) (w 0x22041a98b88804b 0xd8400f85330cce 0x269c15a800b0a4a 0x23fc46486e91a0a)))))) (q (q (q (q (q (w 0x167400b80251256 0x140400183e10002 0xa42ff800d000a 0x32c092400b91de) (w 0x267443a87370aa6 0x1a14434894b10d6 0x85200bc0050a02 0xd8420482dd033e)) (q (w 0x17fc006801909da 0x21ac4ce88750f16 0x6600285010d0a 0x14f436b857909e5) (w 0x1ec0ac88c9074e 0x16b448b80171142 0x252c0068001124a 0xc342886912c2))) (q (q (w 0x159a00fc0050a02 0xad403081d7012a 0x249447f83a114e2 0x6406180d1003e) (w 0x7e434288750f2e 0x240148553001a 0x1428080030016 0x34a4003400991de)) (q (w 0x3fa005c32700f6 0xf1c45040198306 0x245c07988910032 0xc00089230b72) (w 0x7a418780050a02 0x66004800d00fa 0x2f40038e2d1841 0x34187867d0032)))) (q (q (q (w 0x251200cc0050012 0x271c21989fb0ca2 0x1c06f80d7001e 0xc9c03d8d2914a2) (w 0x13ac0b685251142 0x1e5c39b899d1296 0x21ac43488730812 0x245c3428a2b10ea)) (q (w 0x449188ff0b72 0x1404004800d03f2 0x2caa003c019000a 0x252c43a87970022) (w 0x46280868510d2 0x245c008800b1141 0x248c47f85b90742 0x15d400c8007017a))) (q (q (w 0x8c004800d0002 0xac00285010006 0x28aa003c0050002 0x1bc010838f0746) (w 0xaac33582150812 0x2400285010376 0x8b2003c00d000e 0x1132004ca51173e)) (q (w 0x2e0028001000e 0x34ac33782c70039 0x2282008c1e9079a 0x5e00588ef002e) (w 0x167400a80110435 0x16742a780e10002 0x2c00380050002 0x249a008c00d0636))))) (q (q (q (q (w 0x4400ac9250b4e 0x140038001002e 0x30c06882988023 0x23fc2df8013056a) (w 0x42ba88ef124e 0x21d43cb800b001a 0x4434288691296 0x540028501000e)) (q (w 0x4600380050002 0x440028e6b0291 0xc0a009c00d0016 0x1af400481e11abe) (w 0x6ec2b985cb0d76 0x23c1c6830f0582 0x242048a288013 0x2c006859d0a02))) (q (q (w 0x2600280010022 0x24741e1809d114d 0x1c00681f9000a 0x249200bc0110016) (w 0x250434280170b4e 0x14040098d490012 0x2600380050002 0x19fc37c806d17d1)) (q (w 0x139c29281bb07c2 0x524204886b133a 0x4400580bd0d0a 0x1404001800d000e) (w 0xe8a001c009000a 0x14cc23b800f0272 0x21c65385011656 0x14940dd8a5f0522)))) (q (q (w 0x267427380030d52 0x1a140a4840910d6 0x34008800b0a9e 0x140400480010b3a) (w 0x249c2df8917000a 0xe0028001000e 0xc193801b122d 0x2f400389270b7e)) (q (w 0x14000859d0012 0xe0058011001a 0x1400180150001 0xe) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h28 h42 h43 h48 h58 h59 h62 h64 h112 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u126 := (R (R (R Z4139 u48 48) u62 62) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1655,Z2792⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,Z1190,(R u37 Z1910 37),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z589 u11 11) u28 28),Z4057,(R (R Z589 u11 11) u28 28),(R (R Z589 u11 11) u28 28)⟩,Z1388,(R u43 (R u42 Z2226 42) 43),Z3321⟩,⟨Z791,Z1538,Z2613,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,Z1765,Z2837⟩,⟨⟨Z375,(R (R Z3931 u48 48) u112 112),Z375,Z375⟩,Z1218,(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨⟨Z615,Z4113,Z615,Z615⟩,Z1431,(R u101 Z2322 101),Z3385⟩,⟨Z894,Z1560,Z2649,Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1102,Z1825,(R Z2881 u64 64)⟩,⟨⟨(R u42 Z466 42),Z3960,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u121 Z1265 121),Z2011,(R u126 (R Z3206 u122 122) 126)⟩,⟨Z681,(R u21 Z1449 21),Z2424,Z3458⟩,⟨Z928,Z1585,Z2665,Z3639⟩⟩,⟨⟨⟨Z163,Z3835,Z163,Z163⟩,(R u21 Z1144 21),Z1867,(R u57 Z2927 57)⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,Z1331,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3261⟩,⟨(R Z749 u11 11),Z1500,(R Z2563 u58 58),Z3508⟩,⟨Z967,Z1606,Z2687,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),Z1712,(R u126 Z2796 126)⟩,⟨⟨(R Z297 u69 69),Z3883,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1195,(R u37 Z1914 37),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z596,Z4067,Z596,Z596⟩,Z1392,Z2269,Z3327⟩,⟨(R Z801 u48 48),(R u126 Z1542 126),(R Z2619 u59 59),Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u43 Z1782 43),Z2841⟩,⟨⟨Z405,Z3937,Z405,Z405⟩,Z1222,(R u37 Z1973 37),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z621,(R (R Z4138 u48 48) u112 112),Z621,Z621⟩,Z1435,(R u42 Z2347 42),Z3410⟩,⟨Z899,Z1565,Z2653,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3822,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z1839,Z2886⟩,⟨⟨(R u42 Z474 42),(R (R Z3972 u48 48) u112 112),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u121 Z1277 121),(R Z2032 u48 48),Z3211⟩,⟨Z690,(R u21 Z1458 21),Z2488,Z3470⟩,⟨(R Z934 u81 81),Z1589,Z2675,Z3645⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,(R u85 Z1159 85),(R u37 Z1873 37),(R u121 Z2938 121)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,(R Z1339 u122 122),(R u42 (R Z2139 u41 41) 42),(R u126 Z3292 126)⟩,⟨Z773,Z1511,Z2580,Z3515⟩,⟨Z971,(R Z1627 u28 28),Z2691,Z3680⟩⟩⟩,⟨⟨⟨⟨Z35,Z3747,Z35,Z35⟩,Z1020,(R u42 Z1729 42),Z2811⟩,⟨⟨(R Z326 u5 5),(R (R Z3909 u48 48) u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1201,(R u101 Z1937 101),Z3097⟩,⟨⟨Z602,Z4075,Z602,Z602⟩,Z1423,Z2276,Z3337⟩,⟨Z808,(R u126 Z1546 126),Z2641,Z3575⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,(R u21 Z1077 21),Z1798,Z2851⟩,⟨⟨(R u65 Z434 65),Z3945,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R u101 Z1987 101),(R u126 Z3186 126)⟩,⟨⟨(R Z642 u5 5),Z4145,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1439,(R (R Z2377 u106 106) u112 112),Z3434⟩,⟨(R Z908 u17 17),Z1571,Z2657,Z3615⟩⟩,⟨⟨⟨Z149,Z3826,Z149,Z149⟩,(R u85 Z1111 85),Z1845,Z2905⟩,⟨⟨(R u42 Z479 42),Z3978,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1296,Z2044,(R (R Z3232 u59 59) u64 64)⟩,⟨Z719,Z1470,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3491⟩,⟨Z944,Z1596,Z2679,Z3652⟩⟩,⟨⟨⟨Z182,Z3862,Z182,Z182⟩,(R u85 Z1169 85),(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,(R (R Z1363 u28 28) u59 59),(R u43 Z2175 43),Z3299⟩,⟨Z777,(R Z1524 u62 62),(R Z2592 u122 122),Z3522⟩,⟨Z982,(R (R Z1631 u28 28) u64 64),Z2698,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1037,Z1750,Z2823⟩,⟨⟨Z343,Z3923,Z343,Z343⟩,Z1214,(R u101 Z1941 101),(R Z3101 u122 122)⟩,⟨⟨Z611,Z4106,Z611,Z611⟩,Z1427,(R u37 Z2290 37),Z3352⟩,⟨Z815,Z1556,Z2645,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1082 21),Z1818,Z2859⟩,⟨⟨(R u65 Z447 65),Z3953,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),(R u101 Z1998 101),(R u126 Z3198 126)⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,Z1444,(R u43 Z2399 43),Z3443⟩,⟨Z923,Z1580,Z2661,Z3620⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,(R u21 Z1131 21),Z1855,Z2910⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,(R (R Z1312 u28 28) u58 58),(R Z2058 u112 112),(R Z3237 u59 59)⟩,⟨Z724,(R u85 Z1487 85),Z2551,Z3500⟩,⟨Z956,Z1600,Z2683,Z3658⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,Z1182,Z1905,(R u121 Z3036 121)⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,(R (R Z1367 u11 11) u59 59),(R (R u43 (R (R Z2194 u11 11) u41 41) 43) u59 59),(R Z3315 u112 112)⟩,⟨Z783,Z1532,Z2600,Z3531⟩,⟨Z989,Z1645,Z2769,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,Z1656,(R u126 Z2793 126)⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,Z1191,(R u37 Z1911 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z590 u11 11) u28 28),Z4058,(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,Z1389,(R u43 (R u42 Z2227 42) 43),Z3322⟩,⟨Z794,(R u126 Z1539 126),(R Z2615 u59 59),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u43 Z1770 43),Z2838⟩,⟨⟨Z376,Z3932,Z376,Z376⟩,Z1219,(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨Z616,(R (R Z4133 u48 48) u112 112),Z616,Z616⟩,Z1432,Z2325,Z3399⟩,⟨Z896,Z1561,Z2650,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z1828,Z2882⟩,⟨⟨(R u42 Z469 42),Z3964,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u121 Z1268 121),Z2017,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z683,(R u21 Z1452 21),Z2428,Z3463⟩,⟨Z929,Z1586,Z2666,Z3641⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,Z1154,Z1868,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z507 u106 106),Z4030,(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1336 u122 122),(R u42 Z2132 42),Z3262⟩,⟨Z751,Z1501,(R Z2565 u58 58),Z3509⟩,⟨Z968,Z1609,Z2688,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R u42 Z1723 42),(R u126 Z2797 126)⟩,⟨⟨Z305,Z3884,Z305,Z305⟩,Z1197,(R u101 Z1932 101),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z598,(R (R Z4070 u48 48) u112 112),Z598,Z598⟩,Z1393,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3328⟩,⟨Z804,Z1543,Z2627,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u43 Z1785 43),Z2842⟩,⟨⟨Z406,Z3939,Z406,Z406⟩,Z1223,(R u37 Z1974 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z622,(R (R Z4140 u48 48) u112 112),Z622,Z622⟩,Z1436,(R (R Z2353 u48 48) u62 62),Z3412⟩,⟨Z901,Z1566,Z2654,Z3612⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,(R u85 Z1108 85),Z1842,Z2889⟩,⟨⟨(R u42 Z475 42),Z3973,(R u42 Z475 42),(R u42 Z475 42)⟩,(R Z1282 u81 81),(R Z2033 u48 48),Z3225⟩,⟨Z692,(R u21 Z1461 21),(R u57 Z2490 57),Z3475⟩,⟨Z936,Z1591,Z2676,Z3647⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,(R u85 Z1166 85),(R u37 Z1875 37),(R u121 Z2939 121)⟩,⟨⟨Z543,Z4035,Z543,Z543⟩,(R Z1340 u122 122),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u126 Z3294 126)⟩,⟨Z774,Z1512,(R Z2588 u122 122),Z3517⟩,⟨Z972,(R (R Z1628 u28 28) u64 64),Z2692,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3749,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1029,(R u42 Z1730 42),Z2813⟩,⟨⟨Z331,Z3918,Z331,Z331⟩,Z1202,(R u101 Z1938 101),Z3098⟩,⟨⟨Z604,Z4076,Z604,Z604⟩,Z1424,(R u37 Z2278 37),Z3339⟩,⟨Z809,Z1547,Z2642,Z3577⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,(R u21 Z1078 21),Z1801,(R Z2854 u117 117)⟩,⟨⟨(R u65 Z437 65),Z3946,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R u101 Z1995 101),(R u126 Z3187 126)⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,Z1440,Z2382,Z3436⟩,⟨Z920,Z1572,Z2658,Z3616⟩⟩,⟨⟨⟨Z151,Z3827,Z151,Z151⟩,(R u85 Z1112 85),Z1846,Z2906⟩,⟨⟨Z480,Z3980,Z480,Z480⟩,Z1305,Z2049,(R (R Z3233 u59 59) u64 64)⟩,⟨Z720,(R u85 Z1475 85),Z2541,Z3493⟩,⟨Z945,Z1597,Z2680,Z3653⟩⟩,⟨⟨⟨Z183,Z3863,Z183,Z183⟩,(R u85 Z1170 85),(R u101 Z1891 101),(R u121 Z3026 121)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R u43 (R Z2191 u41 41) 43) u59 59),(R u126 Z3301 126)⟩,⟨Z778,Z1527,(R Z2593 u122 122),Z3524⟩,⟨(R Z983 u81 81),(R (R Z1632 u28 28) u64 64),Z2753,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,Z1754,(R Z2829 u53 53)⟩,⟨⟨Z346,Z3924,Z346,Z346⟩,Z1215,Z1957,(R Z3102 u122 122)⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,Z1428,(R Z2299 u41 41),Z3359⟩,⟨Z820,Z1557,Z2646,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),Z1819,Z2862⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),(R u101 Z1999 101),(R u126 Z3199 126)⟩,⟨⟨(R Z669 u69 69),Z4162,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1445,(R u43 Z2400 43),Z3445⟩,⟨Z924,Z1582,Z2662,Z3632⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,(R u21 Z1133 21),Z1859,Z2911⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,(R Z1313 u58 58),(R Z2059 u112 112),Z3258⟩,⟨Z734,(R u85 Z1488 85),Z2557,Z3501⟩,⟨(R Z957 u17 17),Z1601,Z2684,Z3660⟩⟩,⟨⟨⟨Z187,Z3870,Z187,Z187⟩,Z1187,(R u37 Z1906 37),(R u121 Z3038 121)⟩,⟨⟨Z576,Z4050,Z576,Z576⟩,Z1372,(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3317⟩,⟨Z785,(R u126 Z1533 126),Z2604,Z3540⟩,⟨Z990,Z1647,(R (R Z2777 u53 53) u62 62),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),Z1657,(R u126 Z2794 126)⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,Z1193,(R u37 Z1912 37),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z591 u28 28),Z4061,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1390,(R u42 Z2238 42),Z3323⟩,⟨(R Z799 u48 48),Z1540,(R Z2616 u59 59),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u43 Z1773 43),Z2839⟩,⟨⟨Z377,Z3933,Z377,Z377⟩,Z1220,(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨⟨Z617,(R (R Z4134 u48 48) u112 112),Z617,Z617⟩,Z1433,Z2329,Z3403⟩,⟨Z897,Z1562,Z2651,Z3608⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),Z1831,(R Z2884 u64 64)⟩,⟨⟨Z471,Z3965,Z471,Z471⟩,(R u121 Z1271 121),Z2023,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z684,(R u21 Z1455 21),(R (R Z2429 u107 107) u112 112),Z3467⟩,⟨(R Z930 u81 81),Z1587,Z2667,Z3642⟩⟩,⟨⟨⟨Z172,Z3841,Z172,Z172⟩,(R u85 Z1156 85),Z1869,(R u121 Z2935 121)⟩,⟨⟨(R Z510 u106 106),Z4031,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1337 u122 122),(R u42 Z2135 42),Z3263⟩,⟨Z771,Z1503,(R Z2566 u58 58),Z3510⟩,⟨Z969,Z1614,Z2689,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u42 Z1726 42),(R Z2802 u117 117)⟩,⟨⟨(R Z322 u5 5),Z3885,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1199,(R u101 Z1933 101),Z3088⟩,⟨⟨Z600,Z4071,Z600,Z600⟩,Z1421,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3331⟩,⟨Z805,(R u126 Z1544 126),Z2630,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1788 u33 33),Z2849⟩,⟨⟨(R u1 Z414 1),Z3943,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z1983,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R Z639 u5 5),Z4141,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1437,(R u126 Z2365 126),Z3432⟩,⟨Z903,Z1569,Z2655,Z3613⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,(R u85 Z1109 85),Z1843,Z2892⟩,⟨⟨(R u42 Z477 42),Z3974,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1288,(R Z2035 u48 48),Z3227⟩,⟨Z710,(R u21 Z1462 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3488⟩,⟨Z941,Z1592,Z2677,Z3649⟩⟩,⟨⟨⟨Z178,Z3860,Z178,Z178⟩,(R u85 Z1167 85),(R u37 Z1879 37),(R u121 Z2941 121)⟩,⟨⟨Z544,Z4038,Z544,Z544⟩,Z1341,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3295⟩,⟨Z775,Z1514,(R Z2589 u122 122),Z3519⟩,⟨Z980,(R (R Z1629 u28 28) u64 64),Z2693,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1030,(R u42 Z1732 42),Z2814⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1206,(R u101 Z1939 101),(R Z3099 u122 122)⟩,⟨⟨Z606,Z4078,Z606,Z606⟩,Z1425,(R u37 Z2284 37),Z3341⟩,⟨Z811,Z1553,Z2643,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3787,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R (R Z1813 u97 97) u107 107),(R Z2855 u117 117)⟩,⟨⟨(R u65 Z441 65),Z3949,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u101 Z1996 101),(R u126 Z3188 126)⟩,⟨⟨Z647,Z4150,Z647,Z647⟩,Z1441,(R u43 Z2394 43),Z3437⟩,⟨Z921,Z1573,Z2659,Z3617⟩⟩,⟨⟨⟨Z155,Z3828,Z155,Z155⟩,Z1129,Z1849,Z2907⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,(R (R Z1310 u28 28) u58 58),Z2050,(R (R Z3234 u59 59) u64 64)⟩,⟨Z721,(R u85 Z1478 85),Z2544,Z3495⟩,⟨Z946,Z1598,Z2681,Z3654⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,(R u85 Z1171 85),(R u101 Z1895 101),(R u121 Z3027 121)⟩,⟨⟨(R Z560 u107 107),Z4046,(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u43 (R (R Z2192 u11 11) u41 41) 43),(R u126 Z3303 126)⟩,⟨Z780,Z1529,Z2594,Z3525⟩,⟨(R Z985 u81 81),Z1634,Z2765,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1039,(R (R Z1760 u97 97) u106 106),(R Z2830 u53 53)⟩,⟨⟨(R Z349 u69 69),Z3925,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,Z1958,(R Z3104 u122 122)⟩,⟨⟨Z613,Z4110,Z613,Z613⟩,Z1429,(R u101 Z2304 101),Z3372⟩,⟨(R Z825 u112 112),Z1558,Z2647,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1084 21),Z1821,Z2863⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,(R u57 Z1251 57),(R u101 Z2000 101),(R u126 Z3204 126)⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,Z1446,(R u43 Z2401 43),Z3446⟩,⟨Z925,Z1583,Z2663,Z3635⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,(R u21 Z1140 21),Z1865,(R u57 Z2923 57)⟩,⟨⟨Z497,(R (R Z4025 u48 48) u112 112),Z497,Z497⟩,(R (R Z1314 u28 28) u58 58),(R Z2061 u112 112),Z3259⟩,⟨(R Z745 u11 11),(R u85 Z1490 85),Z2560,Z3505⟩,⟨(R Z959 u17 17),Z1603,Z2685,Z3661⟩⟩,⟨⟨⟨Z190,Z3871,Z190,Z190⟩,Z1188,(R u37 Z1907 37),(R u121 Z3040 121)⟩,⟨⟨(R Z587 u11 11),Z4053,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1375,Z2223,Z3318⟩,⟨Z788,(R u126 Z1536 126),Z2606,Z3545⟩,⟨Z992,Z1653,(R (R Z2778 u53 53) u62 62),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3724,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1011 u28 28),Z1658,Z2795⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u37 Z1913 37),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z595,Z4064,Z595,Z595⟩,Z1391,(R u42 Z2239 42),Z3325⟩,⟨(R Z800 u48 48),(R u126 Z1541 126),(R Z2618 u59 59),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u43 Z1774 43),Z2840⟩,⟨⟨Z404,Z3936,Z404,Z404⟩,Z1221,(R u37 Z1972 37),(R (R Z3129 u53 53) u62 62)⟩,⟨⟨Z619,(R (R Z4137 u48 48) u112 112),Z619,Z619⟩,Z1434,(R u42 Z2336 42),Z3408⟩,⟨Z898,Z1563,Z2652,Z3609⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),Z1834,(R Z2885 u64 64)⟩,⟨⟨(R u42 Z472 42),Z3966,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u121 Z1274 121),Z2030,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z687,(R u21 Z1456 21),(R (R Z2430 u107 107) u112 112),Z3469⟩,⟨(R Z932 u81 81),Z1588,Z2674,Z3644⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,(R u85 Z1157 85),Z1870,(R u121 Z2936 121)⟩,⟨⟨Z539,Z4033,Z539,Z539⟩,(R Z1338 u122 122),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u126 Z3291 126)⟩,⟨Z772,Z1506,(R Z2567 u58 58),Z3512⟩,⟨Z970,Z1620,Z2690,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3746,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1016,(R u42 Z1727 42),Z2806⟩,⟨⟨(R Z323 u5 5),Z3886,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1200,(R u101 Z1936 101),Z3095⟩,⟨⟨Z601,Z4072,Z601,Z601⟩,Z1422,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3333⟩,⟨Z806,(R u126 Z1545 126),Z2639,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z1797,Z2850⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z3944,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,Z1226,(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨⟨(R Z640 u5 5),Z4144,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1438,(R u126 Z2375 126),Z3433⟩,⟨(R Z906 u17 17),Z1570,Z2656,Z3614⟩⟩,⟨⟨⟨Z147,Z3825,Z147,Z147⟩,(R u85 Z1110 85),Z1844,Z2898⟩,⟨⟨(R u42 Z478 42),Z3977,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1293,Z2043,Z3231⟩,⟨Z718,(R u21 Z1464 21),(R u121 Z2516 121),Z3489⟩,⟨Z943,Z1595,Z2678,Z3651⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,(R u85 Z1168 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121)⟩,⟨⟨Z546,(R (R Z4041 u48 48) u112 112),Z546,Z546⟩,Z1352,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3297⟩,⟨Z776,(R Z1523 u62 62),(R Z2591 u122 122),Z3521⟩,⟨Z981,(R Z1630 u64 64),Z2696,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R Z1735 u33 33),Z2815⟩,⟨⟨Z335,Z3922,Z335,Z335⟩,Z1213,(R u101 Z1940 101),(R Z3100 u122 122)⟩,⟨⟨Z610,(R (R Z4105 u48 48) u112 112),Z610,Z610⟩,Z1426,(R u37 Z2285 37),Z3351⟩,⟨Z814,Z1554,Z2644,Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R (R Z1817 u97 97) u107 107),(R Z2856 u117 117)⟩,⟨⟨(R u65 Z443 65),(R (R Z3952 u48 48) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R u101 Z1997 101),(R u126 Z3192 126)⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,Z1442,(R u43 Z2395 43),Z3439⟩,⟨Z922,Z1577,Z2660,Z3619⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,(R u21 Z1130 21),Z1853,Z2908⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),Z2056,(R (R Z3236 u59 59) u64 64)⟩,⟨Z723,(R u85 Z1482 85),Z2547,Z3496⟩,⟨Z954,Z1599,Z2682,Z3656⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,Z1180,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3029 121)⟩,⟨⟨(R Z562 u107 107),Z4047,(R Z562 u107 107),(R Z562 u107 107)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R u43 (R (R Z2193 u11 11) u41 41) 43) u59 59),(R u126 Z3305 126)⟩,⟨Z782,(R u126 Z1530 126),Z2598,Z3528⟩,⟨(R Z988 u81 81),Z1641,Z2766,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1040,(R (R Z1763 u97 97) u106 106),(R Z2832 u53 53)⟩,⟨⟨Z358,Z3928,Z358,Z358⟩,Z1217,(R u37 Z1960 37),Z3105⟩,⟨⟨Z614,Z4111,Z614,Z614⟩,Z1430,(R u101 Z2317 101),Z3384⟩,⟨Z883,Z1559,Z2648,Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z1822,(R Z2880 u64 64)⟩,⟨⟨(R u42 Z463 42),Z3958,(R u42 Z463 42),(R u42 Z463 42)⟩,(R Z1256 u17 17),Z2009,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z678,Z4166,Z678,Z678⟩,Z1447,(R Z2406 u48 48),Z3449⟩,⟨Z927,Z1584,Z2664,Z3637⟩⟩,⟨⟨⟨Z162,Z3833,Z162,Z162⟩,(R u21 Z1142 21),Z1866,(R u57 Z2925 57)⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,Z1325,(R u121 Z2109 121),Z3260⟩,⟨(R Z747 u11 11),Z1496,(R Z2562 u58 58),Z3506⟩,⟨(R Z962 u17 17),Z1605,Z2686,Z3663⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3872,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1189,(R u37 Z1908 37),Z3052⟩,⟨⟨(R (R Z588 u11 11) u28 28),(R (R Z4056 u48 48) u112 112),(R (R Z588 u11 11) u28 28),(R (R Z588 u11 11) u28 28)⟩,Z1384,(R u43 (R u42 Z2225 42) 43),Z3319⟩,⟨Z789,Z1537,Z2610,Z3560⟩,⟨Z993,Z1654,(R u126 Z2790 126),Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
