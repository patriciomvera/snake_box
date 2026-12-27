import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s801348 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118009301034107016) (lf 13758931085) (lf 3309861)) (node (lf 95118293082253) (lf 132503030833297) (lf 1044961022799544484) (lf 3359063)) (node (lf 1253401) (lf 101716973658265) (lf 1639371844329504812) (lf 105563317338136)) (node (lf 864779649611399312) (lf 141300197728433) (lf 2056315) (lf 864779649611399312))) (node (node (lf 11074084997) (lf 11879686309) (lf 7583965201) (lf 3457325)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 8781695141208057757862) (lf 3391845)) (node (lf 119309428072601) (lf 16845873339) (lf 132507192058031) (lf 1277980)) (node (lf 125905424130181) (lf 112713432342661) (lf 137454792966332) (lf 125905424130181))) (node (node (lf 13355786375) (lf 12819243183) (lf 136903761928345) (lf 3211583)) (node (lf 1677893637) (lf 1499191) (lf 62129454227497) (lf 3408241)) (node (lf 121506572230805) (lf 12685107357) (lf 9445818464107210014896) (lf 136351522422836)) (node (lf 10847144907794660253702) (lf 40136939708425) (lf 3514795) (lf 10847144907794660253702))) (node (node (lf 79791760605864921497911300) (lf 26941055115281) (lf 6913040483) (lf 3342663)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 128108608430249) (lf 3187075)) (node (lf 2214830097) (lf 12953575611) (lf 16712130743) (lf 131954818023496)) (node (lf 22542605918217) (lf 8560262142083443753096) (lf 3277079) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 163831125229612) (lf 14027448519) (lf 3309863)) (node (lf 918828891648401540) (lf 7084346957107568115856) (lf 57731273252903) (lf 3539287)) (node (lf 1261025489527685140) (lf 136902151184553) (lf 16175177933) (lf 131951596797976)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 17249034477) (lf 29139809902597))) (node (node (lf 13221666949) (lf 11611185293) (lf 114912724066449) (lf 3309875)) (node (lf 3422724115) (lf 29140480991253) (lf 62129454243941) (lf 3359079)) (node (lf 7969822190145161576596) (lf 1548349) (lf 131957436039342) (lf 109962437656616)) (node (lf 1026919682631073957) (lf 125358017388676) (lf 17248952513) (lf 1026919682631073957))) (node (node (lf 13356032135) (lf 11745419407) (lf 1126020867820241050) (lf 3375425)) (node (lf 3556941829) (lf 1396149973036711974) (lf 66528037642313) (lf 3506545)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 811059) (lf 125356540198966)) (node (lf 127005338443943) (lf 12101532530700077023300) (lf 3326217) (lf 127005338443943))) (node (node (lf 110511187370119) (lf 62125695639569) (lf 1876069) (lf 3457353)) (node (lf 3691192343) (lf 101717107974313) (lf 136904835899593) (lf 3309947)) (node (lf 4362346521) (lf 12819325111) (lf 25233924200) (lf 131956697071716)) (node (lf 10920940892388331929636) (lf 14631420108) (lf 3473689) (lf 10920940892388331929636)))) (node (node (node (lf 1089541) (lf 1417261) (lf 16040714383) (lf 3457321)) (node (lf 13892722831) (lf 3691421747) (lf 13208337187768711561254) (lf 3473761)) (node (lf 119307280507029) (lf 9150449853405433495704) (lf 15906480301) (lf 98966515908636)) (node (lf 55528894275589) (lf 5167980613) (lf 16846135485) (lf 55528894275589))) (node (node (lf 1543577607) (lf 3288719399) (lf 14631461010) (lf 3506485)) (node (lf 14161191059) (lf 1387137825643986964) (lf 66528037642343) (lf 3539303)) (node (lf 155035032059931) (lf 35738221977629) (lf 13577312605488510992464) (lf 136350717116456)) (node (lf 30239724216359) (lf 6912794631) (lf 3195139) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 16040452239) (lf 6241755165) (lf 3506497)) (node (lf 99516339626131) (lf 11437260579116744491030) (lf 132506789404901) (lf 3252619)) (node (lf 10805797015) (lf 12685058221) (lf 2023635) (lf 109964048269376)) (node (lf 127005875364007) (lf 119310502125765) (lf 3391763) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 97318524493969) (lf 59930162274341) (lf 3260747)) (node (lf 10268893331) (lf 106115288719513) (lf 136905372803241) (lf 85771570872336)) (node (lf 10805813393) (lf 35738356260897) (lf 141303956185305) (lf 1966192)) (node (lf 101716705222823) (lf 6241755205) (lf 3277083) (lf 101716705222823)))) (node (node (node (lf 4630683653) (lf 4094009381) (lf 62127843418185) (lf 3244331)) (node (lf 82209907429028706310520840) (lf 3691405331) (lf 127008828350631) (lf 3195235)) (node (lf 119309428007063) (lf 4228341787) (lf 201218144985190) (lf 125354795368476)) (node (lf 99517413531813) (lf 5167947781) (lf 15906611389) (lf 99517413531813))) (node (node (lf 4764917767) (lf 7449468967) (lf 22817570836) (lf 3473719)) (node (lf 1677893651) (lf 846777897163571348) (lf 66527500754985) (lf 3211631)) (node (lf 14698127515) (lf 106115557187741) (lf 13577312605488242360368) (lf 109963242962996)) (node (lf 56627600613383) (lf 127007083520135) (lf 3293443) (lf 56627600613383))) (node (node (lf 40134926016521) (lf 26941189333009) (lf 761889) (lf 3227973)) (node (lf 99516339626117) (lf 105015642742935) (lf 132506789404873) (lf 3449251)) (node (lf 104464343285902) (lf 35738356244535) (lf 1859795) (lf 136352327729216)) (node (lf 1035923583082487942) (lf 119310502109321) (lf 3227925) (lf 1035923583082487942))) (node (node (lf 110511187435657) (lf 106114751766697) (lf 13134568226422339960868) (lf 3391829)) (node (lf 100615582834823) (lf 136901614297241) (lf 1941613) (lf 85772107743256)) (node (lf 12953329809) (lf 1441187619047702560) (lf 1153058410315186360) (lf 12953329809)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 3178789) (lf 8560118009301034123428))))) (node (node (node (node (lf 155653) (lf 385069) (lf 15906611405) (lf 3326245)) (node (lf 112710479126669) (lf 106114751733905) (lf 1062975421309026468) (lf 3408215)) (node (lf 18143619768341) (lf 136901614280873) (lf 1639370194458083372) (lf 109961363914776)) (node (lf 1351717) (lf 7121298999747529801888) (lf 25368158266) (lf 1351717))) (node (node (lf 10000375941) (lf 12685025453) (lf 132505178595529) (lf 3178801)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 9076843046387410583718) (lf 3457381)) (node (lf 119309428007049) (lf 12819325083) (lf 132507191861423) (lf 98967321215016)) (node (lf 125906229502117) (lf 125907571875973) (lf 140753327849660) (lf 125906229502117))) (node (node (lf 10134610055) (lf 11879702671) (lf 16644776136) (lf 3277119)) (node (lf 3556974613) (lf 34638307680295) (lf 66527500738633) (lf 3441009)) (node (lf 121506840682645) (lf 106115557138605) (lf 8892402629997261095088) (lf 1474612)) (node (lf 10847144912193109417990) (lf 44535120453641) (lf 3547567) (lf 10847144912193109417990))) (node (node (lf 79791760605869319544422404) (lf 62125695672361) (lf 194620404039779) (lf 3375433)) (node (lf 1677910035) (lf 9076653869361651826838) (lf 136905372803301) (lf 3195259)) (node (lf 4362346525) (lf 106115691372719) (lf 16577781943) (lf 136352864600136)) (node (lf 57727112241189) (lf 2703436) (lf 3375385) (lf 57727112241189)))) (node (node (node (lf 1204357) (lf 1433773) (lf 16040730831) (lf 3375401)) (node (lf 148437156880390) (lf 8855301943827497320616) (lf 56631493189671) (lf 3318163)) (node (lf 1261021641035644936) (lf 136902151184537) (lf 16175177901) (lf 136349643374616)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 17249034461) (lf 55528894308389))) (node (node (lf 13221798021) (lf 15906218149) (lf 132505178546321) (lf 3375413)) (node (lf 10109040946669330530323) (lf 33538661720085) (lf 66527500755045) (lf 3408231)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 1974385) (lf 125355600674856)) (node (lf 1026915284316102788) (lf 1630279) (lf 141303889133760) (lf 1026915284316102788))) (node (node (lf 1122313) (lf 16040452263) (lf 1810525) (lf 3408193)) (node (lf 83417800140907063963435012) (lf 1396149973036711958) (lf 66528037642281) (lf 3359091)) (node (lf 8117414157133615939724) (lf 12953559213) (lf 203417839222834) (lf 126456051843126)) (node (lf 100616656707719) (lf 12101532526851584983048) (lf 3211535) (lf 100616656707719))) (node (node (lf 110512261111943) (lf 62126769446929) (lf 59930162520133) (lf 3490121)) (node (lf 3691175955) (lf 101717107974297) (lf 136904835899561) (lf 3342715)) (node (lf 4362346513) (lf 12819292335) (lf 3080313) (lf 1867876)) (node (lf 10920940888539839889416) (lf 1679437) (lf 3490073) (lf 10920940888539839889416)))) (node (node (node (lf 1409359877) (lf 3288703013) (lf 1071971074416623758) (lf 3506473)) (node (lf 13892706439) (lf 3959857203) (lf 13208364209916567142438) (lf 3490145)) (node (lf 119307817394327) (lf 4228358203) (lf 1080994217999302828) (lf 100066027552796)) (node (lf 10773348923201055662084) (lf 6778593349) (lf 17248919773) (lf 10773348923201055662084))) (node (node (lf 2617319431) (lf 4228259887) (lf 6241689621) (lf 3522869)) (node (lf 14161207443) (lf 1387141674136010772) (lf 62129454243913) (lf 3178861)) (node (lf 155035032051730) (lf 35738221912093) (lf 13577312605488510992432) (lf 1376296)) (node (lf 56628003282983) (lf 1468229558448218118) (lf 3227907) (lf 56628003282983))) (node (node (lf 40133852209157) (lf 8781505959783715618958) (lf 14832853149) (lf 3522881)) (node (lf 86321931657349) (lf 105015777091751) (lf 136904835916005) (lf 3375481)) (node (lf 87971266216078) (lf 12685058205) (lf 2023603) (lf 125357211287616)) (node (lf 127005338427527) (lf 119311039013063) (lf 3490067) (lf 127005338427527))) (node (node (lf 110511187370117) (lf 132503030849705) (lf 13134568226422340206660) (lf 3293515)) (node (lf 100615582834835) (lf 136902151184567) (lf 132506789159081) (lf 125353990062096)) (node (lf 12953329821) (lf 35738356162593) (lf 141303956054201) (lf 2031736)) (node (lf 97318121824393) (lf 7315497029) (lf 3326235) (lf 97318121824393)))) (node (node (node (lf 4630814725) (lf 7315234853) (lf 7583965261) (lf 3260715)) (node (lf 97317584773261) (lf 11289668611578937106450) (lf 131407143297191) (lf 3309923)) (node (lf 119307817394325) (lf 8254906427) (lf 201218144985134) (lf 126454307012636)) (node (lf 125905692598437) (lf 6778560517) (lf 140754267504860) (lf 125905692598437))) (node (node (lf 4765048839) (lf 4228243471) (lf 186923151294484) (lf 3506487)) (node (lf 1946329107) (lf 828761849185206420) (lf 57731273269289) (lf 3285391)) (node (lf 120407060603027) (lf 12953559227) (lf 13577312604388730732592) (lf 125356405981236)) (node (lf 56628540203047) (lf 113263121064070) (lf 3326211) (lf 56628540203047))) (node (node (lf 40134926082057) (lf 62125695688745) (lf 663585) (lf 3342661)) (node (lf 702645114753925252) (lf 7010591510958326464662) (lf 132506789404841) (lf 3473785)) (node (lf 1318945) (lf 35738356211759) (lf 1859763) (lf 1572928)) (node (lf 1035927981531652230) (lf 8560226109437932765320) (lf 3277077) (lf 1035927981531652230))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 130307766132901) (lf 3473749)) (node (lf 12282159251) (lf 106115288703145) (lf 62129722662989) (lf 92369177608216)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1153058410315055288) (lf 88521223381137)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 3195173) (lf 8560081976655523119240))))) (node (node (node (node (lf 155655) (lf 483373) (lf 14832738445) (lf 3211559)) (node (lf 95118293049477) (lf 132504104607913) (lf 1062977070777794724) (lf 3473751)) (node (lf 13745439023113) (lf 136901614280857) (lf 16175177957) (lf 125354526933016)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 2056411) (lf 29140078370853))) (node (node (lf 11074117765) (lf 15906250925) (lf 114912858284177) (lf 3211569)) (node (lf 7674638256168252833928) (lf 837769598330101906) (lf 9076870068535266164902) (lf 3506533)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 131407143362735) (lf 100066832859176)) (node (lf 125906229436549) (lf 125358017413317) (lf 17249018097) (lf 125906229436549))) (node (node (lf 11208417415) (lf 16040468655) (lf 14564262040) (lf 3326271)) (node (lf 1946329093) (lf 30239992635415) (lf 66527500738601) (lf 3457393)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 9445818464106941382832) (lf 105565330604086)) (node (lf 100617059377319) (lf 44535120437257) (lf 3383707) (lf 100617059377319))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 15504023779) (lf 3408201)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 132506789388489) (lf 3219847)) (node (lf 35736342700049) (lf 12953575607) (lf 2039929) (lf 1638472)) (node (lf 57727112224777) (lf 1695949) (lf 3408153) (lf 57727112224777)))) (node (node (node (lf 1204359) (lf 1532077) (lf 16040714439) (lf 3408169)) (node (lf 9731956871) (lf 8855301943827497320592) (lf 13208364209916567371846) (lf 3375457)) (node (lf 1261025489527685128) (lf 136901614182553) (lf 15906676941) (lf 1245208)) (node (lf 55528088969221) (lf 9445602263833815416992) (lf 17249034429) (lf 55528088969221))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 941365585509941392) (lf 3391797)) (node (lf 10134659219) (lf 1387141674136125476) (lf 57731273498697) (lf 3457383)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 62129856946257) (lf 126455112319016)) (node (lf 1026919682631049348) (lf 6912811079) (lf 3162371) (lf 1026919682631049348))) (node (node (lf 22541666164743) (lf 12819226767) (lf 761933) (lf 3440961)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 62129453998121) (lf 3391859)) (node (lf 8117414155484147122316) (lf 12953559197) (lf 2056439) (lf 131953610063926)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 3522833) (lf 127005875314855))) (node (node (lf 84122371432581) (lf 91882494649641645491191824) (lf 55531981545509) (lf 3162443)) (node (lf 3691175943) (lf 136901614297269) (lf 128108474212521) (lf 3416479)) (node (lf 10625612834976674545680) (lf 864796144299327662) (lf 25233924200) (lf 131956831289446)) (node (lf 10920940892388331929608) (lf 5436448837) (lf 3522841) (lf 10920940892388331929608)))) (node (node (node (lf 4630585349) (lf 4094042157) (lf 1712209) (lf 3522857)) (node (lf 13892968591) (lf 3557187603) (lf 128108608413863) (lf 3514795)) (node (lf 101715094462601) (lf 8254890043) (lf 1957999) (lf 105563585773596)) (node (lf 10773348927599102173188) (lf 4899512325) (lf 17248919741) (lf 10773348927599102173188))) (node (node (lf 4764803079) (lf 7449485359) (lf 22817767492) (lf 3359031)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 62129454243881) (lf 3244397)) (node (lf 10537361555) (lf 11658617006051033448476) (lf 111225344864161882050265136) (lf 100067638165556)) (node (lf 30239321546759) (lf 127007486189767) (lf 3252619) (lf 30239321546759))) (node (node (lf 40134925950981) (lf 1450033) (lf 14832738461) (lf 3547567)) (node (lf 99516339658901) (lf 105015642841255) (lf 128108608659625) (lf 3408249)) (node (lf 104464343318678) (lf 12684992669) (lf 2056419) (lf 126456722931776)) (node (lf 127005875298439) (lf 119310502125705) (lf 3522835) (lf 127005875298439))) (node (node (lf 110512261111941) (lf 106114751783057) (lf 13134568226422340206628) (lf 3342667)) (node (lf 10268893319) (lf 101717107875993) (lf 136904835670185) (lf 131951059927056)) (node (lf 10805780625) (lf 35738221944865) (lf 136904835801273) (lf 10805780625)) (node (lf 101716168335497) (lf 5167947789) (lf 3522845) (lf 101716168335497)))) (node (node (node (lf 9463472261) (lf 7315365933) (lf 7583965257) (lf 3309867)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 9076870068535266394310) (lf 3342691)) (node (lf 119307280490633) (lf 8254873627) (lf 201218077802542) (lf 131951865233436)) (node (lf 99517145063557) (lf 11953940561512800755716) (lf 140754267504828) (lf 99517145063557))) (node (node (lf 10134560903) (lf 7449600047) (lf 581655) (lf 3522871)) (node (lf 3556941843) (lf 846776247694688404) (lf 66528037642341) (lf 3309935)) (node (lf 1286173) (lf 103916399665309) (lf 132507057856689) (lf 126455917625396)) (node (lf 56628540137479) (lf 126457663250566) (lf 3350935) (lf 56628540137479))) (node (node (lf 79790579942186610048679940) (lf 62126769446959) (lf 193520221159456) (lf 3211591)) (node (lf 810733705035423890) (lf 9076653869361651925158) (lf 136904835915977) (lf 3506553)) (node (lf 18143888220177) (lf 1432179870104240174) (lf 1126035161941164210) (lf 125357748158536)) (node (lf 1384489) (lf 8560262138234951729288) (lf 3326229) (lf 1384489))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 1062977070778040516) (lf 3490133)) (node (lf 12282159239) (lf 106115288703129) (lf 62129722662957) (lf 98966247473176)) (node (lf 106113677893785) (lf 1441187618913386528) (lf 1121531562716496056) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 3227941) (lf 8560118005452542083208))))) (node (node (node (node (lf 141838207991812) (lf 483375) (lf 8707854109071898083468) (lf 3227943)) (node (lf 112711552966797) (lf 132503030800529) (lf 1892455) (lf 3490135)) (node (lf 10330320810210796666888) (lf 106115288604825) (lf 132507057823917) (lf 126454038577176)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 2056379) (lf 55528357437477))) (node (node (lf 11074183301) (lf 12684992677) (lf 132505178579145) (lf 3227955)) (node (lf 1543675923) (lf 1482805) (lf 1908841) (lf 3539301)) (node (lf 7969714099905612644488) (lf 9224227824150620029082) (lf 131957436235950) (lf 105564391079976)) (node (lf 810742502202318980) (lf 112163609419908) (lf 17249018049) (lf 810742502202318980))) (node (node (lf 13355901063) (lf 12819226791) (lf 14698569883) (lf 3350935)) (node (lf 3557007381) (lf 34638307581975) (lf 57731139051561) (lf 3482023)) (node (lf 8117288054694580748428) (lf 12953559221) (lf 9445818463007429755056) (lf 109963377180726)) (node (lf 96218610196615) (lf 57729259970569) (lf 3178761) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 15436906723) (lf 3424585)) (node (lf 1677910023) (lf 106115288719541) (lf 132506789388457) (lf 3277179)) (node (lf 2214797329) (lf 12953575599) (lf 25233924200) (lf 126459138850916)) (node (lf 10920688686960707141640) (lf 1794255) (lf 3424537) (lf 10920688686960707141640)))) (node (node (node (lf 9798992004) (lf 12483674284) (lf 13893165199) (lf 3424553)) (node (lf 11745239183) (lf 1466419) (lf 13208364209916567371814) (lf 3408225)) (node (lf 1261025489527668744) (lf 7084382990303170461848) (lf 15906676909) (lf 92369446043676)) (node (lf 55528894341157) (lf 1613893) (lf 16846266557) (lf 55528894341157))) (node (node (lf 1105927) (lf 1433647) (lf 14698569875) (lf 3473717)) (node (lf 10403094675) (lf 1387141674136125460) (lf 57731273498665) (lf 3506535)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 62129856946225) (lf 131952670539816)) (node (lf 1368103) (lf 4899528711) (lf 3187075) (lf 1368103))) (node (node (lf 40134925950983) (lf 16040583343) (lf 761885) (lf 3473729)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 66527500509225) (lf 3539315)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 2023651) (lf 1490998)) (node (lf 127004935774343) (lf 12101532530700077006856) (lf 3358995) (lf 127004935774343))) (node (node (lf 110510650499205) (lf 106114751783081) (lf 57731139018789) (lf 3244363)) (node (lf 10256632912558071889926) (lf 106115288719529) (lf 136905372803273) (lf 3383707)) (node (lf 10805813401) (lf 1581121) (lf 136905775325369) (lf 1884262)) (node (lf 10920940892388331913224) (lf 6241787981) (lf 3162395) (lf 10920940892388331913224)))) (node (node (node (lf 2483200005) (lf 7315267629) (lf 5436448841) (lf 3162411)) (node (lf 927837190414786694) (lf 3959873587) (lf 131407143526599) (lf 3539297)) (node (lf 119307280507017) (lf 4228341811) (lf 62129856897071) (lf 109961632350236)) (node (lf 10773348927599370608644) (lf 6778626117) (lf 17248788669) (lf 10773348927599370608644))) (node (node (lf 2617434119) (lf 4228243495) (lf 22817767444) (lf 3408183)) (node (lf 1220629) (lf 846777897163571364) (lf 66527500755017) (lf 3309933)) (node (lf 12550643867) (lf 106115557187765) (lf 13577312605488510795824) (lf 105565196386356)) (node (lf 56628540153895) (lf 113812943986823) (lf 3260675) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 761937) (lf 3178821)) (node (lf 99516071190661) (lf 100617327796375) (lf 136905372803303) (lf 3424633)) (node (lf 104464343318670) (lf 1564735) (lf 2056371) (lf 131954281152576)) (node (lf 819750800968704134) (lf 119311039013061) (lf 3178773) (lf 819750800968704134))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 13134550210374361710628) (lf 3375445)) (node (lf 12282175639) (lf 136901614297257) (lf 8855486620552901755048) (lf 1179664)) (node (lf 12953329817) (lf 1441187619047702576) (lf 1153058410315186392) (lf 12953329817)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 3178785) (lf 6789194545579406164104)))) (node (node (node (lf 10000343173) (lf 90673421238059478307602444) (lf 62127843385361) (lf 3326251)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 9076870068535266394278) (lf 3375461)) (node (lf 119307817394313) (lf 12819341499) (lf 132507192058063) (lf 136349911810076)) (node (lf 125906229469349) (lf 125907840344261) (lf 140754267373756) (lf 125906229469349))) (node (node (lf 11208302727) (lf 11879702695) (lf 22951804950) (lf 3326269)) (node (lf 1946361877) (lf 846777897163456660) (lf 62129454227529) (lf 3342703)) (node (lf 85837127663781805736280076) (lf 12685107381) (lf 9445818464107210014928) (lf 131953475846196)) (node (lf 10846928735012546469894) (lf 1646665) (lf 3416479) (lf 10846928735012546469894))) (node (node (lf 79791760533807327459983364) (lf 35737416605737) (lf 1859683) (lf 3227975)) (node (lf 1237015) (lf 9076653869361651925142) (lf 136904835915945) (lf 3539321)) (node (lf 2214830105) (lf 106115691405495) (lf 16712130791) (lf 126457259802696)) (node (lf 26940786663461) (lf 8560262142083443769480) (lf 3227927) (lf 26940786663461))) (node (node (lf 86321394720901) (lf 132504104607917) (lf 1062977070778040484) (lf 3539285)) (node (lf 819738705199775878) (lf 136902151184565) (lf 62129722466349) (lf 100065759117336)) (node (lf 106113677861009) (lf 141300197728441) (lf 1153058409375531192) (lf 106113677861009)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 3260709) (lf 8560118009301034123400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd63a584b10e99 0xb6e16d855305c5 0xafa171c29d05bd 0xf6a3bbc0d9033a) (w 0x1bb4350477989c2 0xa4406182ae8d43 0x1df637786808ef7 0x178c3bfc6ef0c69)) (q (w 0xa4408482cb0f03 0xff40a647838186 0x144003414d8802 0x7cc1c14401809a) (w 0x156c24f41f383ea 0x3a408441f58aa6 0x1e1e3be85e28f0b 0x33c3c4c0d7001d))) (q (q (w 0x1d6418687268f17 0x1cfc282873a8eb3 0x1e3e2a6859a8f1b 0x1e4618082fd0e4d) (w 0xd861b08367041d 0x15fa1b3c4610919 0x1bbc33b479389ea 0x15342ce47958d02)) (q (w 0x1bb432547978af6 0x1e6e18587588f33 0x15fc3b284ef0ee1 0x1e7e2d3875a8f3b) (w 0x1d643cd83070e61 0x1d66377868c8e63 0x1b2e2e286cb0a95 0x1a123cdc79f0ee5)))) (q (q (q (w 0x19e23d0c6ad0d8e 0x1e9634787a38dda 0x1c9e39382f50e89 0x1c9c17883070e49) (w 0x1bec17787008e4f 0x1a02393c7270dfe 0x1a5434947598eb2 0x1e9e3cc862c8d27)) (q (w 0x1c2a099c31d0265 0x1cc437d87010612 0x1c2e0cc820e863b 0x1c5a398c5530571) (w 0x83a38fc71f0882 0xc1c38747a984f2 0x5bc0a947ab8e2a 0x1ebe14882b08f5b))) (q (q (w 0x1ec622584f90b41 0x1ece27a85610af9 0x16723dac5050b45 0xc1c39147b78aae) (w 0xada3c8c7910e6e 0x1a2c33947b9833e 0x1eee10483e30c3a 0xae23dec5610af5)) (q (w 0x13d42be47bf8542 0x8242de861e8f83 0x18b437686d48c3f 0xb6a3e1c7af0ad6) (w 0x1f1e1b287c58396 0x167a3e4c54908ed 0x161c10747cb86a6 0x177e36885de8f9b))))) (q (q (q (q (w 0xf7e1ee83f907bd 0x18b21fcc221041d 0x14242d147cf8dda 0x1a5431847d188aa) (w 0x1f5615887d38cfa 0x1f6614887d78872 0x1f6e35186c70cf5 0x11723eec4770872)) (q (w 0xd4c15c47a58f4a 0x1f860e282da8fbf 0x10ea3d3c7a706f9 0x1a5433e47e38f4a) (w 0x1f9e18185788fcb 0x1b5a3f4c4f90b45 0x15a436bc64d0db2 0x1fb63d186d48fd7))) (q (q (w 0x1aa23f7c56b0872 0x112c2cf47f18dde 0x1fd622983e88fe7 0x7fa30ec61d0411) (w 0x11223fbc4e1039e 0x80209dc42f0276 0x1f7a224c2790332 0x3cc00747df853a)) (q (w 0x1fee3a787f981f2 0x5f43fec34d0719 0x99c3d382b28fff 0x1e409347a78316) (w 0x200e066800e9003 0x1bb4306480581a6 0x2026069812e900f 0xdf430786d90c99)))) (q (q (q (w 0x60c0f4480b83d2 0x203e198837c901b 0x16ca333c6d90ccd 0x204600386190da2) (w 0x183a409c351041d 0xcfc409460f8db2 0xaea40ac2b91027 0x1b4433748178e16)) (q (w 0x206e14e82ba9033 0x207633c86ed0cc9 0x143423e481f8792 0x1436286847e9043) (w 0x83a411c2910591 0x1fd2412c34106aa 0xa420347f588aa 0xfa4107800f0a22))) (q (q (w 0x52c09c8137015e 0x209e3fa8825029e 0xfa400785850275 0x1fd4413808300fe) (w 0xc8c1b6413b82e2 0x16ea191c15902a6 0x19e421a45bb8b7a 0x89c10745bd8b7e)) (q (w 0xb8c15d82b906d2 0xa8c2ae4827853a 0x20ae34a86869053 0x3443df482d8c76) (w 0x20be3bb800f0f7f 0x7a2418c0d10fbd 0x83a419c4c10316 0x3643ef48358546)))))) (q (q (q (q (q (w 0x113c0638436906f 0xfa4288820e9073 0x168c2cf85850b0e 0xe1a41dc7f5104a) (w 0x107422e483d86be 0x1514112853e907f 0x8fc0f881d69083 0x211641682cc9087)) (q (w 0x184c423c6950cd5 0x133420e81ed079a 0x170c2f6484984ce 0x1ff60b987fc8bdb) (w 0x1c42425c3930869 0x16cc003484d817e 0x201c33c484f8b6a 0x214633c8436900f))) (q (q (w 0xe26123823f0711 0x552429c4150a7d 0xe4c39d4855826e 0xe4c3a348578e72) (w 0x20d416f48598e92 0xa7415b485b83a2 0xa8c192855c90bb 0x217e0e8820f10b6)) (q (w 0x18f230ac5c30c29 0xa84007463d8b86 0x218e15c877710c3 0xf32432c1c9041d) (w 0x1eba433c41d099a 0x170c31948698186 0x18ce40882088b87 0x206a408c1a310b9)))) (q (q (q (w 0xe3c240486b85da 0x207c21d486d8306 0x1dac25f841d0726 0x82221dc7650ee2) (w 0x19bc1f146198c32 0x21c619b820e90df 0xcf61a7833d041d 0x2182431c30310c6)) (q (w 0x218615f82b9033a 0xc862ab8321102d 0x1a44362c6c70d89 0x21ce22e853b102f) (w 0x21d61c984bf0791 0x20a243bc5a50ee1 0x7c410781d70b0e 0x7c62a28841047e))) (q (q (w 0x199243cc05b1091 0x99c419487b8d42 0x21fe01382b890fb 0xac2440c2270571) (w 0x1b1c33448838186 0x2132442c5e90cd3 0x2214087484d8186 0x221e40e8438910b)) (q (w 0x2172444c28f0579 0x2214433488b85da 0xbb4171488580b6 0x223e287847e911b) (w 0x22460b4815f0e29 0x10d2449c7a30bc9 0x16b40034895889a 0xc0c41745ad8b5e))))) (q (q (q (q (w 0x21462df88508b5f 0x113c21b48978bca 0x130430681e89133 0x1e7c43b85bf04ce) (w 0x184244dc4370cf2 0x22762f486118d8e 0x16cc200810f03ce 0x79e1f1866f0b6a)) (q (w 0x3a43c28787087d 0x16cc2da886e8803 0x14407185b3800e 0x16d60878109009a) (w 0xa44337c845087d 0xd5c446478781d2 0x224c084484581be 0x218c0eb489f886e))) (q (q (w 0x396072810c90c7 0xed437b813b0e41 0x1d9402b8331082a 0x21e4087837d08ba) (w 0x1794325868f04ce 0x7340e885bf0e66 0x100421b874f0cf2 0x1240d783ab10ee)) (q (w 0x16d209dc0c302d2 0x1daa2dac1690bca 0x21e60c1818b0902 0x21e4441829503cd) (w 0x18b433c8439071e 0x1ccc13385b50b7e 0x6bc43b874f039a 0x4ec2268499092a)))) (q (q (q (w 0xeac06181690802 0x79e36c85e68277 0x3a2dac1090c9a 0xbb43908831106e) (w 0x4d407f45bf8092 0x1bdc0b8815702b2 0x17142f1810d00ae 0x1ccc074843f0d02)) (q (w 0x3fe0b483ab0e9e 0x16bc0eb8249048e 0x1242df872106a6 0x1c343cf813b0e86) (w 0x424422837a8b5f 0x1daa2dfc5e30c92 0x222c0c181a31136 0x22341b4820f06a2))) (q (q (w 0x1714340843f01be 0x74439982670b7e 0x100443b874f039a 0xeac2d7844f017e) (w 0x4ec3a18169035e 0x4ee2af870d0f3e 0x16be3a780e90e19 0x16fe1be87990cf1)) (q (w 0x1c842f3c3311072 0x1d0c399883b04ce 0x552316c1690ee2 0x3c06e802d0136) (w 0xfa40d48447085e 0x1424282883b03e2 0x1514420853f0512 0x74417682d30c5a))))))) (q (q (q (q (q (q (w 0x12406f85af039a 0xf4c2bc84990936 0x11141da83d107aa 0x12542af813b0aee) (w 0x1a0421f870d06de 0x20e4390409b8756 0xbb43a1883b01bb 0x157c2bc874f03a2)) (q (w 0x4ec2bb8445076a 0x171433b84950abe 0x92407f41a98136 0x1d0c39087e710c6) (w 0x170431d82cf06ae 0x10fc05b80bf0d0e 0x5a407487850f0e 0x6a402482c10bc6))) (q (q (w 0x157c09d809b0b8a 0xeac0d7870d092a 0x1d0c17f875a8137 0x3fe2bc81af0f0e) (w 0x1d6c2bc82f30e9d 0x5cc1c440ff81fe 0x26c07f41a9869a 0x12542af83ab0276)) (q (w 0x1624414409b8e1a 0x204c43040ff841e 0x205209dc1c90606 0x5620f8c1d7053a) (w 0xb341ab828981be 0x1b842f742d38592 0x2d609a80b48713 0x26c1e9c3050e85)))) (q (q (q (w 0x1bdc0ba80a2885f 0x111e424804b00b2 0x110443b87650e66 0x4ec0f8823f0f3e) (w 0x103c20483ab035e 0x157c2be84410776 0x26c024878b092a 0x15e209dc42f0e86)) (q (w 0x12542af813b07a6 0x1a9423c413b8136 0x21f443b41f18d2a 0x19ac34a86130f3e) (w 0xf4e1c984c70792 0x3fa036c06d013d 0x2c23f888f0862 0x3fe1d283a70056))) (q (q (w 0x2c1d2c4310ab9 0x143c10781a70546 0x10be23e84810b12 0x1c7c38e841d07a5) (w 0x10ea1e9c5650e1e 0xf4e1e980c7089e 0xf4a21dc0591091 0x10ec379450982de)) (q (w 0x14243ae87530ed2 0x47c01682210142 0xf4c3b5402d8236 0xb4042c0850143) (w 0x1024089873310be 0x169c2d2857d081e 0xbe41f280ff085e 0xa9c0e881af0756))))) (q (q (q (q (w 0xeec1f3800b0862 0x126404d813b039a 0xb6024855f092a 0x15742c38085041d) (w 0x74011812505ae 0x56200ec2f9035e 0x162c2ae82d505ae 0x1244128805029e)) (q (w 0x10c4016801d0142 0x16942be840f0016 0xbe41f280ff085e 0xeec1f381af0756) (w 0x7340e8809b0092 0x125424c813b054e 0x4d43d6400b8abe 0x2c3fc800f0142))) (q (q (w 0xa9c2d280ff085e 0x103c1f383e503a2 0x126402483bb0afa 0x6bc1d5813b039a) (w 0x26c17c84950abe 0xbe424a855f0af2 0x11042be400b8136 0x125404d82f9003b)) (q (w 0x182a005c00b0abe 0xb631a80238dde 0xb4a042c5a50a89 0x37c19140a18522) (w 0x18ec34a8687087e 0x3fe3a783ab0142 0x20e4089c16f0e41 0x9ac407411f8cfa)))) (q (q (q (w 0x5d40b786f70e42 0x56c08f86950ca2 0x26c0d781c901fe 0x111a07fc00b0276) (w 0x3fc0eb8733047e 0x169c3cf88770eca 0x2c04d83ab035e 0x1241dd840f0812)) (q (w 0x1dc421d86f681ff 0x48c39980850146 0x210c3b2875b0242 0x15e42bb830d0616) (w 0xeec204840f01fe 0x1241d5855f035e 0x2c04d849b092a 0x1a1c144843e810b))) (q (q (w 0xeac050863b0d2a 0x56c2f381128143 0x1ccc3a782670142 0x924123879f10ee) (w 0x15f42bb830d03ae 0x157c0d780850882 0x4ec04d84950092 0x1e9441c400b8016)) (q (w 0x37c3374085889e 0x1b603f806c8137 0x1104186807d025d 0xb44416843e8143) (w 0x44e182857c81ff 0x15da08fc34310e1 0xbb42bc41218abe 0x4ee30a81e88247)))))) (q (q (q (q (q (w 0x1a7a144c5b506f9 0x5bc05042d18dde 0xbe407b82de8143 0xac42a4847485a7) (w 0x7b444e810e85ab 0x111216bc05b099a 0x16c0f643d3876a 0x9d408f43e7899a)) (q (w 0xada217c38b070e 0x154c218c59d08f6 0x10ee2bf857b0a9a 0x16742ab8221056d) (w 0x11942514447844a 0xf3a24ac55f09a6 0x21fc4454499903a 0xe4c21c449b853a))) (q (q (w 0xce41a4820e8a13 0x41e44b81068673 0xada1a4c7a1087d 0x162e106829f0356) (w 0x14a22d7c6ed0d55 0x119424f45b5881a 0x10dc3ca843e8b83 0x1abc24845c5875a)) (q (w 0x179e34385490d2a 0xe2c1c683630671 0x83c19c883c8bdf 0xce62f7827f04ee) (w 0x3fe21f85e701fd 0x16722f3c7db08e5 0x1b1c35645ef89f2 0x12442d786788c17)))) (q (q (q (w 0x8e01186a88b5f 0x19f2316c0731011 0x1b1c35141f183e2 0x19ae06a82be8c6b) (w 0x47c1b0823f0715 0x9f41b046798686 0x94a13ec387071a 0x19e41b08275011e)) (q (w 0x94e13e8343023e 0x2dc2cf85570571 0x9d621a84390896 0x60c2ab85ef08f1) (w 0xb721a1c2bf0572 0x1df436945ef83a2 0xc9e09b83268cf3 0x19f62b387ed086d))) (q (q (w 0x1a1e26784b90ebd 0x1a02351c5050b39 0xe4c21f847705a2 0xfe2168c461075a) (w 0xafc14f83f98482 0xada340c38d0572 0x107c1e746a98ab6 0x1abe2ad82ba8d5b)) (q (w 0x1da22ddc5bb000d 0x1bda36cc4cb098a 0xaea387c77104d2 0x92c16e471f834a) (w 0xb8c12382e08f0f 0x11842474247853a 0x1e2e44082ba85c7 0x194a3ccc8870795))))) (q (q (q (q (w 0x9240ac46538caa 0xb6a124c36b05b6 0x940a747ed847e 0x203e23084909013) (w 0x91c413481d875a 0x104e0488412904f 0xb72058c0b10ab9 0xcec1074829808a)) (q (w 0x1fb41c5482d8696 0x7c421a47ed86c6 0x15ac36b837a83e3 0xf8c40c86589077) (w 0x15542414819873a 0x1a041c3483d8b36 0x8a40d54681868e 0x15844464841804a))) (q (q (w 0x48e2b081229087 0x1fda3e3c0fd0f8d 0xbec22447f780d6 0x126e176849a8893) (w 0x1b2169c56105a5 0x12b440e406d82f6 0x1ece17b87b2903b 0x216a223c351088d)) (q (w 0x5e413e48458ac6 0x94e0bc825284fb 0x1a2dcc5b9000d 0x16dc00345b18b62) (w 0x16de2e780aa800f 0x2aa2e7c5d10155 0x175405545d18ba6 0x174e30b82088157)))) (q (q (q (w 0x87a104c61b0411 0x189c14d421f8c42 0xa6e314829a8bab 0xf8a30bc66d07c5) (w 0x19cc1f1461b8ce2 0xf8e33a83e28c43 0x118a313c69d08c5 0x1a6c23146298d32)) (q (w 0x19b6366854a88c7 0x160a2a5c6cf0a95 0x1bac2c146718dce 0x19d637185828ce7) (w 0x16da2c1c6e90b05 0x1bb42e745b78dde 0x19b6376866c8b9f 0x17aa10fc6c7043d))) (q (q (w 0x1a542e845eb8d2a 0x17d632a85f48ba3 0x2aa2e6c6550b99 0x1b842e940ab8caa) (w 0x185e37086168ba7 0x16c22fdc6e50bf5 0x1b9431445b18dca 0x195637286748c53)) (q (w 0x17f22ecc6d10bb1 0x1b4430345fd8da2 0x196636886588c0f 0x175232fc6d10cbd) (w 0x1aec2ff45d58da2 0x1e35d80068bff 0x186a104c6bb0411 0x1a2c2dc461b8d76)))))))) (q (q (q (q (q (q (q (w 0x188634586208b73 0x180a322c6470c89 0x191c2f946038c8e 0x172632385c88be7) (w 0x18fa2eec6470bb9 0xbbc3e3463f8c8e 0x19d642282da8c8f 0xb52168c4ad05a1)) (q (w 0x1fac1be42d58316 0x62c3e482ac8d17 0x133c262875c8d2b 0x1e2c01081aa8d33) (w 0x1a8434a469b8576 0x158c25146958f9e 0xa8415d469d839a 0x1b5c1bc46bb833e))) (q (q (w 0xfcc3dd45698ad2 0x1b1e23a8477042e 0x1b363b583930ec9 0x1b3e14e819d0575) (w 0x1b463b584bd0ee1 0x1b5e3b284c30ed5 0x1b8625e84c90eb9 0x1b8e39c84c30e75)) (q (w 0xada372c169107d 0x162c14f86e7804e 0xe1c2238241041e 0x53a2c5c681071a) (w 0xf3a340c2bf1082 0x8ac28946e9883a 0x16742cf82b70806 0x10e2375c54d0aa6)))) (q (q (q (w 0x8943e646ed8f46 0x18ca377c5a30b3e 0x14ca0d9c1b30372 0xd1c2c545338a2a) (w 0x9c11581aa8b17 0x167c2ab82b70572 0x106c1f147c78b46 0x1f3627d83e28f93)) (q (w 0x14ea3f5c1b705c5 0x140a3d8c45d0f62 0x10da281c6210d6e 0xa64165483f88b2) (w 0x19b2070c0e1108b 0x112c3f4446b88d6 0x216e1b2874e8fd3 0xf3a42fc5870b3d))) (q (q (w 0xb32430c05b0726 0x1bc0524863836a 0x106c22e406f80fe 0xd74104864280ff) (w 0xc42438c3130c87 0xc4615f82bd053a 0x1ace30b86b30a01 0x174c3114879842e)) (q (w 0x6423c462384da 0x220610b850090ff 0x221e14e82e70571 0x204a444c1831111) (w 0x8c4167488d8496 0xe424848978466 0x226e1a382bc8073 0x228602880c1021d))))) (q (q (q (q (w 0x15b423a86350db5 0xd1c44348a388c2 0xe601b8038910f 0xd72452c5ed0dbd) (w 0x63443f48a78636 0xb9c1a3885c90ff 0xfc41fb84789153 0x21bc05c884e9157)) (q (w 0xaf42ab859e915b 0x1d6c2d48770915f 0x22ce1fb84729163 0x166a45ac42b07b5) (w 0x142c0d548b789f2 0x39602680e49173 0x7ba45dc01703d5 0x7b245ec18d00a2))) (q (q (w 0x22740f748bf8c22 0xfb42de48c1821e 0x95c12f861c9187 0x14840e8849e918b) (w 0x79c3268378918f 0x23262c385a083cf 0x232e2f48669079d 0x128c24e824b041d)) (q (w 0x167c28585550b0e 0x161c2ce48cd8b46 0x217424d81aa919f 0x1e0416748d185da) (w 0xd4c3e84781821a 0x93c08f48d38b4a 0x5e413e8253085e 0x9fc13b820e823f)))) (q (q (q (w 0x94e0a180da82f3 0x9de1ef83a907b9 0x128c24e824b03ad 0xf7e307880c84ff) (w 0x17ba217c6e70571 0x22e415b45ef86d6 0x15342a9859d085e 0x1b9e20585288c1f)) (q (w 0x10d21e1c3c30219 0xb22406c6a50fca 0xb7245cc35b0376 0x118438d48d5838a) (w 0x1e8c36a856a91af 0x1274005849e91b3 0x237634986dc91b7 0x178600385e101dd))) (q (q (w 0x25a46fc0d50571 0x25e0aa8153049a 0x1cba0a9c5050b35 0x15ea470c72b097a) (w 0x108443948e38b4e 0x3d409648e584d6 0x1cb2032c06502ea 0x1baa396c729096e)) (q (w 0xf4097460f8c1e 0x1abc24048e78252 0x16b432b839c91d3 0x23ae2af85788caf) (w 0x2120f8c39303e1 0x119423f408582c6 0x23be271857891db 0x23c6269846508f9)))))) (q (q (q (q (q (w 0x75c047823f0139 0x1e1e1278786811f 0xa742b088291085 0x23be2d288ee9053) (w 0x762479c7f11039 0x119446d4045808a 0x1aca47ac55f09a6 0x1e3c47748f78436)) (q (w 0x1e84248478f8a0a 0x23ee1c987dc91f3 0x10e247ec461095a 0xd3c40848ff8bce) (w 0x9ae1358538869f 0x15aa408c0e9087d 0x1dfc36946798cf2 0x240614882cb0ad6))) (q (q (w 0xaba481c1690211 0x241e41c89058fa6 0x19c2484c25102b1 0xed424e42098412) (w 0xc040cf82be9217 0x243e06382ae921b 0x24460cf82fb057d 0x1a9a3e0c30d0f81)) (q (w 0x5d4400413b8276 0x244e18282b89003 0x49248ac2ff0571 0x4ba48bc17500ee) (w 0x15da0a8c12b02a2 0x48248cc55f09ae 0xe9c240491b89a6 0x11043e0491d8a1a)))) (q (q (q (w 0x19c18381fe8f83 0x2486227845c923f 0x19b2491c3610705 0x13142b649258522) (w 0x233e28288ce924f 0x10e2494c4650901 0x137c2be4905920a 0x24b613385389257)) (q (w 0x1a6a497c35702a9 0x15bc15c469b80fa 0xbfc2bc456f8aa6 0x151c20585409263) (w 0x24d629185409267 0x24de22588d90869 0x10fa49cc2f90af9 0x7340fe46798cf2))) (q (q (w 0x3e4034812c9277 0x11cc22588b6927b 0x24fe154866c916f 0xb824a0c5a50af1) (w 0x135c4a04943839a 0x15842748938928b 0x10341dd49398882 0xaea4a3c4a3093e)) (q (w 0x4b24a4c19f019e 0x1a6c095494b80fa 0x253618d83768d37 0xde24a7c4570a75) (w 0x67c40d49518636 0x30c3c2481b85d2 0xd64053863292a7 0x255616488b9059a))))) (q (q (q (q (w 0xada4abc2450a51 0x1ea24acc19f053e 0x9cc0ff47a984de 0x157c00e495b8392) (w 0x25761dd84a0803b 0x20741d681e10795 0xfde1fb83e292bf 0x89c4b0c02b034d)) (q (w 0x15544b1c47f08fa 0x169428287b50b36 0x259e1a9871492cb 0x12342488239037d) (w 0x25ae232869c92d3 0x2322209c4250825 0x16ea464c20f104a 0x1db24b6c0bd0192))) (q (q (w 0x83a4b7c4b70992 0x7c0fb4971863e 0x6c2f04027804e 0xabc1598291052a) (w 0x13544b549738866 0x3b4431819292d7 0x187430c85b90bfa 0xabc4b6867290c7)) (q (w 0x1b7c36a85c30cda 0x19e4244848b0ada 0x25d4197820892eb 0x1b5433c848b0cda) (w 0xec21f42098ad6 0x1b4c31e877d059a 0x160a4bac0ed0dbe 0x22942b649778c42)))) (q (q (q (w 0xc9405849798212 0x79e0f381088163 0x1242013c223004d 0xd5c16943258692) (w 0xba406b86ce8693 0x67400f81fc8d9f 0x25ee12081f8803f 0x43a2e0c1d10b81)) (q (w 0x68c447497d80ae 0x26060bb838692ff 0x25724c1c3ff074d 0x248a4aec4a10812) (w 0xcdc4ac492382ee 0xbdc2be433785f6 0x1f422149858ac2 0x1fa4c3c129024a))) (q (q (w 0x170c358407f889a 0x260618389808d63 0xc9a2e0c5630b81 0xe3c47849898546) (w 0x26360b4837c9317 0xf724c7c7d3086d 0xc2c47149918756 0x265601583a69327)) (q (w 0x20a219cc2f10671 0x12ac407482985da 0x236e2af88da901f 0x1e3a2f7c5630bdd) (w 0x136c4ad478f8b4a 0x7626e801c89b7 0x228a4a4c3011291 0x131c43048a38956))))))) (q (q (q (q (q (q (w 0x12842a784a490c3 0x129615089488943 0x230a3f5c4af0fd5 0x138c4b243ef87de) (w 0xf7401482769187 0x256e035800e9293 0x94a454c1991151 0xf8a129c009001a)) (q (w 0x105c027896592da 0xf8a4cbc3c90796 0x1a1c3964999889a 0x1cb649f84388d0f) (w 0xc4c05380390c65 0x7a415882ad0466 0x18542e18823059a 0xc4e0db82910c7a))) (q (q (w 0xc4c0f482150559 0x6dc14886150b86 0x85400982b0842b 0x1aca10ac2910b86) (w 0x11d4297821707e6 0x1fac10a86a708ee 0x6dc25781eb03d2 0x644158421588c2)) (q (w 0x126624c84348627 0xbdc2bc452f8726 0xa042a346338ac2 0x1f4c15942818a16) (w 0x16742258329086e 0x114c3e5459b8b36 0x13c44a047eb8b0a 0x18d44af8476927f)))) (q (q (q (w 0x19dc33d87f10cd2 0x168a4afc4611096 0xff44ca43ff87fe 0x1e3c23e899b88fe) (w 0x25b44cc478f8a0a 0x267e4258439133b 0x12324d0c4f10c65 0x42a246c461075a)) (q (w 0xc0446f49a381d2 0x2696262873291bf 0x23762b388dd08b9 0xb324d3c3ad087d) (w 0x14724d4c0eb0532 0x175c06549ab8472 0xc044c349ad8b5a 0x26c61098196935f))) (q (q (w 0x1b843b484c30ec1 0x3ac07689ac8dc3 0x8e429c49b381d2 0x85c28142398462) (w 0x25c210bc5310a72 0x51c0a4824d045a 0xeca0a3c1550f5a 0x72c0ff422d8cc2)) (q (w 0x16944d0424d80ce 0x16e430481c092e3 0x16e430481be9343 0x127a0dfc0a70072) (w 0x26d623281cd09aa 0x26de27a807d0401 0x15342ab81c505c1 0x83a464c5a11192))))) (q (q (q (q (w 0x155c2c382e1038a 0x16b42e349b98a9a 0x64c2dc86009377 0x26fe319874e937b) (w 0x19b229cc41d0a71 0x118447d497792ee 0x27062af876e91f7 0xde41be83591189)) (q (w 0x271620e88189387 0x7e21fec3fd07fd 0x127a1ffc1ff0042 0x271e2ad855309c2) (w 0x26f24e4c8650941 0x26f615682af002e 0x26b24e5c2e910b9 0x71441a49cd814e))) (q (q (w 0xbdc2b082db05be 0x35c175871e906b 0x243e198890e8e3f 0x250a4e7c3910b65) (w 0x3a416549438ac6 0x158c4da49d18522 0x10602083ba93a7 0x2756437865f0765)) (q (w 0x275e09680ad025d 0x19f24ecc1b71045 0x17b408549db8186 0xb7402282de93bb) (w 0x4ee09d8474808b 0x19e2116c5bb0459 0x27861d589df81be 0x11f24f1c3ab1021)))) (q (q (q (w 0x4924f2c47f12c2 0x201409349e781a6 0x26b4228886e900b 0x3dc16d4451909e) (w 0x11c1de49e985ea 0x86410e847493d7 0x27b615082b68433 0x17a4f7c18903dd)) (q (w 0x3b421f405f9376 0x5a41bd49bb8762 0x27ce2a982b693e3 0x21ca4fac4bb12bd) (w 0x60c0fc49f789f6 0x27ee3be89a693f3 0xaca4fec5b90c11 0x205c29c49ff8306))) (q (q (w 0x120e0c18482902f 0x28060c6839b08ed 0x203e0dc83b1101d 0x280e27d83ef0a75) (w 0x281607180e70b75 0x2042503c38f0fdd 0xc640984a09806a 0x279e03889e68633)) (q (w 0x282e30f807f07c5 0xcbc1958a0d86b6 0xd6c1b88a0a941f 0x282e0c3861c86e3) (w 0xd4508c03b03d9 0x6340f74a138766 0xec421f418d8026 0x285e50285bb142b)))))) (q (q (q (q (q (w 0xec40f680310cf1 0x15b436f86150372 0xe5c45984349433 0x77c28d82e29167) (w 0x59403042e39146 0x103c04683bc82cb 0x21ba046c3db0146 0x38c427843707e2)) (q (w 0xe6c0b4897901ce 0x15b436a87a30872 0x228e50283e2881f 0x16ec21f804d1421) (w 0xfbc4564a11940a 0x211c36a8861075e 0x2372430c0c10dba 0x213c437899907de))) (q (q (w 0xfbe0b480e7140a 0xf8c50dc3970869 0xd450ec5bb1332 0x5a41f7810d087e) (w 0x17b420780c10172 0x1df436a87a30dbe 0x16ca1f7c56d0da6 0x2754207c1b71352)) (q (w 0xfc41c9839b1412 0x18f421b84391346 0x1b543d186df0bda 0x15b4369877d1022) (w 0x304430822c943f 0xd1c4b348618172 0xa6e18b829a92cf 0x7ac0f782310385)))) (q (q (q (w 0x288622c8978862f 0x203c21b85b301c6 0x22cc50086d30fe2 0x1b543d186a108c2) (w 0x280445988ad0ada 0x1a843d18461101e 0x15b436987f10daa 0x289650289989447)) (q (w 0x1e8c21b845912f2 0xe6c4bcc56d0daa 0x15b436a87a30872 0x28a601d81ea944f) (w 0x28ae073804d087e 0x10fc3028105062d 0x185451588610b62 0x304369877d0dbe))) (q (q (w 0x259c18841058172 0x2fc05b81010aca 0xfbc51381050306 0x1d3a082c56d1446) (w 0x2dc0828311910e 0x22cc1f14105944e 0x1a843d18461142e 0x15b4369877d0daa)) (q (w 0x259e50f80b90182 0x7b40c382330c85 0x13451582cf052e 0x259c43081b512ea) (w 0x287c36f86150c7a 0x1b4c3be80e91022 0x4161f781050ada 0x10dc21c839b1449))))) (q (q (q (q (w 0x57418c85d087df 0x16ec03080e10532 0x28241f185f30b92 0x268c1f883930736) (w 0x3a421b84390f0a 0x416082873280c3 0x70a0aec1af0945 0x26c40cb81ed0406)) (q (w 0x11644504203862e 0xfc436f85ed1146 0x1b543d184370872 0x1e8c21b8a210ada) (w 0x22b218bc56d0daa 0xc5c22680e70182 0x218607385b28c87 0x10d443083ed11b9))) (q (q (w 0x15b436a87a30c86 0xc5c08180b90182 0x16ec4d88a2a8207 0x2664301c6031422) (w 0x1df418b80c10172 0x15b436f86150da6 0x1c82321c2a7020a 0x1b2a430c7b506a6)) (q (w 0x180410149678b06 0x18162d885b90c0a 0x117402d83ed0739 0x17b43ad8169021a) (w 0x180c32d86dd0d26 0xc5c06080b90206 0x1b7c30a86d30efa 0x190c21a82a7020a)))) (q (q (q (w 0x190e2b686d50f46 0x18544ba88891455 0x196e369877d0dbe 0x22260f589b103d9) (w 0xa5c247823d06b9 0x6dc16782cd0a92 0x196c2d8822d0c82 0x1b7c31e83470622)) (q (w 0x1b4c3be843f0fe2 0xf8a1aec0b706de 0x266421a835d0722 0x2e408186030c86) (w 0x1e8c3be83170182 0x1b7c36a86d30c2a 0x40e08282a70ada 0x41600a83c10cad))) (q (q (w 0x42c00a83c11031 0x540874317887e 0x17b44bc845906bb 0x1e8c21c84370dbe) (w 0xc5a301c56d0daa 0xc5e21b843907e2 0x21f2081c1030e65 0xe5c44a41b38366)) (q (w 0x190e0b488dc8c83 0x180a081c1030e85 0x40e081865b8186 0x2256197818f0565) (w 0xb8a0b2c03502c9 0x1a02171c26710f2 0xd1617e80d5068a 0x21e606a82eb0fbd))))))))) (q (q (q (q (q (q (q (q (w 0x1d124bcc3950b65 0xb8a38ac71510f2 0x95c31089d50d7a 0x1c8443c874e85c7) (w 0x160c18a894c90f3 0x26c618a86ca929b 0xd16390817d0689 0x2662380c7150e01)) (q (w 0xd1438647158b76 0xd7c1b1820e868b 0x22ee00988ba86bf 0x1862508c8790e19) (w 0xcbc159425984b2 0xe4c3024a1f830a 0x87428046058032 0x14060c582d50566))) (q (q (w 0x118a380c7010e6d 0x259a39bc3ad0c42 0x18624b3c7370c42 0x96212dc26304b6) (w 0x1394242425984c2 0xf0430242618a0a 0xcb41bc4263875a 0x7a40d8861886f3)) (q (w 0x10e41f886568c0b 0x6dc4aa4a21886e 0x289618a86729447 0x289e06481890f5d) (w 0xcbc19588c50c09 0x22a302c291055a 0xc6c365408b8476 0xaba515c2c90477)))) (q (q (q (w 0x25e414a89671362 0x4144f74a2d8e6e 0x9843ab41058cae 0xd3438b47578ea2) (w 0x1d0a130c2610d46 0x5f419c43118622 0x1c34390874f0ee2 0x27be14988c48673)) (q (w 0xac2516c3af1459 0x40c4810513de 0x41651688190006 0x1ed419489ff1079) (w 0x1554241483d8a0a 0xca414a85a10562 0xe3c225897301de 0xc41e6839c81df))) (q (q (w 0xfc421e80ef0002 0x3bc082843e81df 0x21bc31085df0cb2 0x1dac3b8850508ae) (w 0x185421b843907e2 0x1b543d186df0b86 0x1b7442386d30efa 0xebc4bc40ef8ada)) (q (w 0xebc4cb41058722 0x124c268876e8907 0x95c0c1851b090a 0xdc01881ed03d6) (w 0x188421f884f0d7a 0x1dc41c8810510de 0x28642f04257871e 0x2341d58255087e))))) (q (q (q (q (w 0x1bdc03c842b07b6 0x1174232816b0ede 0x206427283ed08fa 0xe3c21982570eca) (w 0x1fc43be86df0c2a 0x15b436e86930da6 0x95e3b8876b0e1a 0x11943b780391429)) (q (w 0x13941d1847d08be 0xbc241800f0eca 0x26640a3896d026a 0x5bc12b84350896) (w 0x1dc4390850501ee 0x2f4386874f0ed6 0x3bc05b80c70192 0x1df436a87a30206))) (q (q (w 0x1b7442386d30fe2 0x22ac35940ef8ada 0x62c21b82d5143e 0x120e01a8a2884af) (w 0x10fc01b803103d5 0x2f450e84838906 0x3bc0c582570192 0x1e8c36f85c30c2a)) (q (w 0x1b4c3be86d50d42 0x20f43b540ef8ada 0x10e4225838f0ee2 0x1d6a12bc8b1086e) (w 0x95c06383398672 0x213c35a42579162 0x22ac1cd82950a02 0x62c21b84390562)))) (q (q (q (w 0x31c45883388a03 0x1df40c584830a02 0x1b4c30a80ef04ae 0x170c36a87a30d42) (w 0x3be081856d0dbe 0x287c1f88503129d 0x95e13384370872 0x1f241f183f30a75)) (q (w 0x14ec1f985028673 0x614155868b08b6 0x185419c896d0906 0x95c13386d30efa) (w 0x1b543d186db0d8a 0x14062b686df0b86 0x25b434582ab0905 0x140421a899908b2))) (q (q (w 0x99c369877d0c2a 0x1e8c36d86c504ae 0x15b436f85c30daa 0x140a280c0ef04af) (w 0x9540f4853b030a 0xd3416d8383035e 0xbc442d817701ee 0x1c343ad874f0e42)) (q (w 0x7b22efc44d08ae 0x49412a81af0096 0x3dc1a6838305b6 0x1c8442d82f102ee) (w 0x2dc386875b0e9e 0x40c41c85df086e 0x1b543d186df0c2a 0x3bc2b686db0d8a)))))) (q (q (q (q (q (w 0xa542dd40ef8a02 0xb54158839b07ee 0xbc60c584370872 0xbc44b6839707c5) (w 0x170c36a87a30d42 0x1b4c3be818b0906 0xfde2b686df0c2a 0xfdc21a88ab10dd)) (q (w 0xbc406480bd109e 0x1854077818b0906 0x1a843d186df0b86 0x15b4369877d0daa) (w 0xbc607585d081df 0x213c51680eb087d 0x10e41f8886f1032 0x1df436a87a3086e))) (q (q (w 0x1b4c36f85c3144e 0xfde2b6829112ea 0x140616681b70459 0x189c365831b0ce5) (w 0xa443f888230926 0xb1c0ef83768ba3 0xecc28c843f0ba2 0x18140c282ab1446)) (q (w 0x185431e865304ae 0x1afc33085b90efa 0x25b44cc84350722 0x1b4c43786d50f46) (w 0x289c1fb80bd109e 0xa444ba86df0b86 0x10f428042578ada 0xb1e3ab87528557)))) (q (q (q (w 0xb1c3b582610ee1 0x60c0ef85351162 0xc6c28e82ad1046 0x16043398207062a) (w 0x1afc14886270d96 0x14ec134816c83bf 0x124c11e851b00fe 0xaac0ef81b713b2)) (q (w 0xe441f683f304ae 0x21bc4cc8435071e 0x16b442786bf0bee 0xfdc06380bd12da) (w 0x1b543d1863d0206 0x1b1436e86930fe2 0x1b7c2e18a270db6 0x15b414889750da6))) (q (q (w 0x266450d416d81de 0x2f44b6884f10de 0x25d40b6818b0f5e 0x170c0778291144e) (w 0x15b436a87a30dbe 0xebc02783ca81df 0x77e0db849282db 0x10fc4d383c10405)) (q (w 0x222401b843e8407 0x206430083af009e 0x1d0a01bc0010c42 0x10dc103c44f1422) (w 0x40c2b686d50f46 0x1824101425781de 0x10fa101c0a70c02 0x80c00c85e104c6))))) (q (q (q (q (w 0x641c880370c42 0x11f2101c0191032 0x58c50842618aaa 0x1df410183ed08ba) (w 0x113c50842038866 0x1d0c3498203086a 0x1b543d186d30dba 0x80e2b686df0c2a)) (q (w 0x80c3a788870eb5 0x40c12b80b70e86 0x3ac422420381de 0x6c00a81ea84af) (w 0x8b200ac9a90b76 0x22220f5c019020a 0x9a60da8263806a 0x3b40da8263087d))) (q (q (w 0x69a131c5fb0b62 0x84c31141a78a1e 0xa5c2fe889704b2 0x25d424182691426) (w 0x98c32e81eb020a 0x1df436f86150c7a 0x96a155c0190da6 0x9a450982970bfa)) (q (w 0x7ac082865d12ea 0x1df436f861504c6 0xb1a12dc0190da6 0xb140f481831136) (w 0xa5c5154269851e 0x96413486ca858f 0x222402f82c70ce6 0x16b42fc884f0b76)))) (q (q (q (w 0x17c13681ee84b3 0xc540cb813f02c2 0x1b2c3398133040a 0x16ec12c81b1058a) (w 0x16b42fc80070be2 0x14ec11a851c800f 0xfcc1fa80070a62 0xf8c21f83ed0722)) (q (w 0x26b42dd81eb0c4e 0x1b6c36285f50c7a 0x1894219838f016e 0x1df400c82630d72) (w 0x15b436f86150da6 0x77408180ef0406 0x10fc12d82aa800f 0x1df4077800701da))) (q (q (w 0x774101856d0da6 0x191445386ca800f 0x4ce32e86610c52 0xe4439b823b12cd) (w 0x10fc0d881330766 0x3ac05489a904ae 0x3bc3a18007000a 0x1b4c3be86df0c7a)) (q (w 0x1e0ee82030ada 0x146c2a4823d0591 0x4ce0db81df0922 0xe4402f816108b9) (w 0x1b7434983e307da 0x222400a89ad0866 0x1df44dd85ad0bf2 0x40c31e89a90da6))))))) (q (q (q (q (q (q (w 0x185400c81b701de 0x774101856d0dbe 0x21843b84007800e 0x4fe10b876b1162) (w 0x5864d488bb0195 0x6dc4d5813f0e85 0x1af42eb8161027f 0x115c22686210c2e)) (q (w 0x1c21a844b089e 0x185431e810301de 0x1b1436a87a30dbe 0x774101856d0db6) (w 0x1af409f8014800f 0x113431080371332 0x10e4225844f08ae 0x18f40778007086e))) (q (q (w 0x1b543d186df0c2a 0x1b6c36286d30efa 0x1e0ee82030ada 0x58c1f183ed08b9) (w 0x4fe00c89ad0b76 0xe4422e83731425 0xdc21f82cf07da 0x197409f80ed036a)) (q (w 0x18f408180ef04c6 0x1b4c3be86df0c2a 0x80c2b686dd0d26 0x64219800703ba) (w 0x18a432a86ca83bf 0xecc1c88966846b 0x10fc1ac82350cba 0x1407580a904ae)))) (q (q (q (w 0x1df436f863d03be 0x774101856d0da6 0xa5c4d841df800e 0x20ec16186ca846b) (w 0x8d611a88c50b06 0x177423189c302c2 0x116422689990c42 0x3bc0ef8435089e)) (q (w 0x18f432986d30206 0x1b543d186df0c2a 0x774101856d000e 0x270c11a801483bf) (w 0x2664310803708c6 0x10dc21c8459089a 0x18f432980ef03be 0x1b543d186df0c2a))) (q (q (w 0x80c2b686d30efa 0x195a01bc00703ba 0x117444483ed078a 0x113c0b185f9086a) (w 0x77e45d89ad0b5a 0x10e4226801507c5 0x26a44dd81df086e 0x1a4c0038037036e)) (q (w 0x18f430a87a30efa 0x1b7c36a86d30dba 0x40c07782030ada 0x3dc092400783ba) (w 0x65a00ac70d0e9e 0x29c2f040378436 0x77e1d9843e832f 0x80e17382fd0dfd))))) (q (q (q (q (w 0x187201bc03703d1 0xc44380421b86b6 0x1e8c21b80b70176 0x40c077856d0daa) (w 0xd1c15f423583ba 0x120c3ad82030306 0x8d4437884f0e86 0x40c077839b072e)) (q (w 0x1b7c30a800703ba 0x10dc05b86d30efa 0x10d42b686d50f46 0x80e2b686d50f46) (w 0x14075840f03bd 0x284c119861c83bf 0x10fc14b82cf030e 0x25d40da8483101e))) (q (q (w 0x197c0ef884f01da 0x185431e886f0c42 0x1b4c3f8877d0dbe 0xe6c1cb8187924e) (w 0x1e8c0efc84b086a 0x1c10189270daa 0x1d0c1a2875a8407 0x11a408180ef089e)) (q (w 0x1c0ee82030896 0x22cc500840e8407 0x1b7c31e8461101e 0x1fc436a86a10f46) (w 0x8ce00389270da6 0x2754230894d0cd9 0x4fc21f80a905c6 0x254211ac621032e)))) (q (q (q (w 0xde211dc583065a 0x8ec36585d50536 0x120c065846d02c6 0x18842ec8235000a) (w 0x10d41cd839710de 0x40c07784371096 0x1b7c30a8653000e 0x1fc43be86d50f46)) (q (w 0x15b436e86930da6 0x40c103820303ba 0x1a103c1dd01de 0x15b436a87a303be) (w 0xe4c0c341df840e 0x113410380070736 0x220443f423583be 0x87419a418d831a))) (q (q (w 0x95c0f0835908f2 0x6340c380cb079e 0x10e40b089ab125a 0x1adc35e89c3046a) (w 0x266431085dd0c7e 0x113c22b8459089a 0x3bc103823303be 0x18f432980070206)) (q (w 0x1a843d186df0c2a 0x1b1436e88470daa 0x774101856d0db6 0xbac07b869a800f) (w 0x282a077c74f053a 0x40c37d41618b72 0x276c3864103800e 0xa444ba41878e86)))))) (q (q (q (q (q (w 0x269a0efc96d031b 0x1fc4e242038f2a 0x159c36e869311ba 0x67c27388e8840f) (w 0x26f41098338843b 0xa440c682ad12da 0x1b1436f85c3000e 0x8ce05e85670db6)) (q (w 0x139c0cd85070909 0x8ee3d48382846b 0xa7c0b9825986c2 0xafc15c87210332) (w 0x96e17d80b7017e 0x1c340c383470c06 0x1ea41c542698206 0xa6e05b867c84db))) (q (q (w 0xa8407a819d001d 0xaae15c89af057e 0xc1c2b283470536 0xa6e0bb80070e66) (w 0x21bc00a818d109d 0x10d43b2839700fa 0x40436a87a31096 0xb1605e80c9016e)) (q (w 0x216c00a81f313d1 0x5dc18381010e9e 0x248c0cd820083e7 0x22c04c42e3860e) (w 0x95414182cb0dee 0x49417183ed01be 0x18c3b2807d09da 0x171c2e5839107ea)))) (q (q (q (w 0x25b42d685b107c6 0x10d40f98291031a 0x18f42e687a30ed6 0x15b436f86d5058a) (w 0x32405e8721069a 0xc1c08080b7018e 0x1d0c0bb80070e66 0x18e134867d0536)) (q (w 0x1d6a045c46108e9 0x3b444b406380c6 0xd6c12b883b109e 0x7ce01c89688133) (w 0x1de03b84f31169 0x1d72134c5830cd9 0xe5c1c886f300ee 0xd421f4077871e))) (q (q (w 0x2e4502810d0b76 0x13b4474429b82d2 0xd6410442c5833e 0x240416681eb06b6) (w 0x7ae14880bd087e 0x1b1419c83750465 0x8262b381df0db6 0x40e17582e90205)) (q (w 0x190c14d83ed07c5 0x1b4c3be86df0bda 0x1b543d184350032 0xb3a119c67d0ace) (w 0x175c01d85d306b6 0x24a2173c0cb135a 0x84c1bb42eb89aa 0x70217ec2ad137a))))) (q (q (q (q (w 0xb2c166835b0916 0xcbc30e4311887a 0x1c3218dc32b062b 0x1212119c0630466) (w 0x9a2196c4e70a0a 0x95c21f831106b2 0x32c4d980050152 0x1a2c10986c6800b)) (q (w 0x152414b87bb0432 0x2ec04c813f12ea 0x1c392800502c6 0x1a8436f863d054e) (w 0x1b7434986d30efa 0x1764310867d0032 0x10d41cb886f0c0e 0x18c2b386d50f46))) (q (q (w 0x1a2a109c2330202 0xaec19481830d8e 0xa3c2a482970572 0x2ec04c813f12ea) (w 0xa9c003800502c6 0x1a8436f863d016e 0x1b7434986d30efa 0x1764310867d0032)) (q (w 0x10d41cb886f0c0e 0x18c2b386d50f46 0xc043a782330202 0x1cca04cc2330426) (w 0xebc21f4213800e 0xfb407688190433 0x58c05d88dd027e 0x1c4c0b1820684d3)))) (q (q (q (w 0x243410e83530e9a 0x81e180838f0e92 0x2432188c9671031 0xcd63b4871d06a6) (w 0x14ec19a821d00ed 0xfcc22e816b06e6 0x95c1ac831107da 0x1b7c31e80b70152)) (q (w 0x1b6c36286dd0d26 0x10fc1d58301071e 0x10d400c82a71366 0x1df433e86d50f46) (w 0x87a03bc5670da6 0xb9c22e832906e6 0xfcc1fa81950572 0xa3c14b82cf07da))) (q (q (w 0x25d401d88190bfe 0x32c09f81050bb6 0x1c4d9843f00ee 0x2dc36d8101054e) (w 0x1b4c3be86df0c7a 0x10d400c86dd0d26 0x19f42b386d50f46 0x84c10382690602)) (q (w 0x1a4c21a80190132 0x1b7405b87a30efa 0x159c33e86d50da6 0x8cc08082a700c6) (w 0x7141b589e880ef 0x2dc15c88130e66 0x40c14e80070cfa 0x1cfa03bc23300ee)))))))) (q (q (q (q (q (q (q (w 0x1bf204cc7090186 0x2a642686f9018e 0x37c08c8991087d 0x181c0ef80048197) (w 0x21bc31083e30bb2 0x1df436f863d0daa 0x20e438c40058da6 0x1b41db800e8207)) (q (w 0xfa4212809107b6 0xfa209fc1350272 0x1eb422981958122 0x1f4276813f028e) (w 0x86209fc7610dea 0x125c23e420781da 0x14141ed808d0a86 0x1bdc09f842b050e))) (q (q (w 0x5ac104807d09da 0x37c3b5845d0eca 0xfac1cb83ed0722 0x1b4c3be800503d6) (w 0xe3c05b86dd0d26 0x1ccc08084350032 0x1d3c0b7818d000e 0x1c8411986df0c7a)) (q (w 0x1e8c21b8743018e 0x18c03b856d0daa 0x5bc0ba86f0800b 0x23619787ba80c7) (w 0x261a09fc2550401 0x5d617a80f702de 0x10dc05b80c70e42 0x1d0c2b686d50f46)))) (q (q (q (w 0x1dc0028733030e 0x22b2002c0070aca 0x1de060810d1412 0x7fa0c3c0c10535) (w 0xbaa0f5c28709e6 0x1dc3014209833e 0x17b40748459089a 0x15b4369877d0dbe)) (q (w 0x61e0c3860280ef 0x83a109c0f90f89 0xbc210cc27304f6 0x6c42782570632) (w 0xa440ef82b10872 0x170c31e86dd031a 0x17cc36a87a30dbe 0x1840748316843b))) (q (q (w 0xabc195897680c3 0xe6c230884f052a 0x272a10fc7a30872 0xda41074233833e) (w 0x25ac3b7426986d6 0x1c84418800e84e7 0xd1c217844f0c8e 0x1d6c3a182ef053a)) (q (w 0x1ccc002865b0e9e 0x266214bc70d000e 0x1df436f85ed030e 0xa5c002856d0da6) (w 0x4dc11d41878e1a 0x3dc3908155069a 0xbd4227885b02ee 0x1dc211dc75b0e9e))))) (q (q (q (q (w 0x1eec126825d09e6 0xdec195832f04aa 0x4b41ab84430ad2 0x33400780670426) (w 0x5d40b7865301a6 0x21e439086df0e86 0x1164226856701ee 0x1d3c17a8565089e)) (q (w 0x1c39981870476 0x207c21c40cd800a 0x1403b870c82eb 0x3541554077819a) (w 0x8743a1830106a6 0x159c390886f02de 0x1594227844d1332 0x3340038733000a))) (q (q (w 0x3240cb400580ee 0x11b451286ca800f 0xac415783130b76 0x6644e540778872) (w 0x51e09a8146819b 0x1dc0c3c01b1441 0xab203bc4390562 0x9aa0c7c32f031e)) (q (w 0xd6c4114197883e 0x1c82109c51d1356 0x1f7c390421d889e 0x1b3211dc0b7017e) (w 0xeac1df83ad04e6 0x9ae14e8942849b 0x1a72139c6cf0ff5 0xa5e27089430ab6)))) (q (q (q (w 0x26a412b82370381 0x55c02181548383 0x4de09b82588087 0x10e09b83610085) (w 0x2220a4c1370291 0x5141c184050506 0x4de09b83610292 0x17b43d1877d00c1)) (q (w 0x1b5436986dd0c7a 0x8640ff41498dbe 0x19c07a812482af 0x51e0788146846f) (w 0xe3412bc27906c1 0x19c0fb42599302 0xe544e741f7838e 0x2e406085ba8507))) (q (q (w 0xaae13489e88537 0x1a843d184611165 0x29411481ac859f 0x26d2037c1fb00de) (w 0x7ee2b1896b0b6a 0x250c1ea82a302ad 0x55e27981cd052e 0x8a61348855041d)) (q (w 0x6b61ff81ad03f1 0x1e2c19e826911a9 0xb9e14e85610572 0xbc64d387a11039) (w 0x1dca188c4df128d 0x143a182e785ce 0x1c8405f870c8633 0xb0441387fb066b)))))) (q (q (q (q (q (w 0x1584435819d016e 0x1d0c05b80050ee6 0x16d218cc0b70632 0x250c4e382db049e) (w 0xb9a14bc1cd052e 0x2cc00742e7800a 0x33219cc4670aba 0x3361b58269067a)) (q (w 0xb721a2c0050ee5 0xa7419e81c5019a 0x3f400743698ac2 0x3a1b9c0d901a2) (w 0x3641b982e10396 0x158414e82e701a2 0xf541dd40d9868a 0x15f40ff84a107a6))) (q (q (w 0xc8419c42e789be 0x9a2190c1c5039a 0x48a013c2d9004e 0x15743b2858d09ea) (w 0xa743b7846711f6 0x2cc173876b0ac2 0x204c1fc800f0f0e 0xae440d82dd063e)) (q (w 0x6743fc8183053a 0x1584190856110d6 0x67414e82b91036 0x23ec3b240b390d6) (w 0x7fc26f84f50ede 0xf418f83f90ed6 0x60c05988290396 0xa7440d886b0572)))) (q (q (q (w 0x2ce0568788807b 0x2b4059802701b5 0x2ce24d800e804f 0x158414e82dd004e) (w 0x7144094027815a 0xc6401e802705b3 0x2b4059834501b2 0x9e18c8345007a)) (q (w 0x2b400480f901b5 0xd1418c803d004e 0x91c409402781b2 0x2c4007403d8ac2) (w 0x8cc0cc8467041e 0x205401e849b1116 0x210c12382e10396 0xd142b0802704d6))) (q (q (w 0xd1c48a4027853a 0x55c02081fe807b 0x16d4206820f04f6 0x7d434e857d049e) (w 0xa8c2ad82db09be 0x252a020c56105c2 0x9c3a140b18882 0x2ce1b48232804f)) (q (w 0x7a06cc4df11d5 0x44405980db05b2 0x206c119857d015a 0x7e2b0876b09d6) (w 0x91c3b588130465 0x223a00fc561003e 0xba43a040b38336 0x9e002802705ee))))) (q (q (q (q (w 0x3a088c07b03d5 0x148424f415781ea 0x7ae02583ca8397 0x9ee21c88930f09) (w 0x5a440883c308b9 0x23e440842d981d2 0x212c20e87a485b7 0x566121815885cf)) (q (w 0x212a18cc4fb0b65 0x20ac18b42038406 0x18dc31d87a30bd6 0x1414273847e863f) (w 0xce61a9866a8643 0x83a1b4c50f041d 0x204c4ac86a9111e 0xdce0fe8201047e))) (q (q (w 0xdd60cf807d09da 0x16ea1bcc0eb0505 0x26ca1c1c3e31376 0x10e423b89a7002e) (w 0x198c3d186a10efa 0x11841d683c90cca 0x83c14f88de802f 0xea41f043b3867a)) (q (w 0x252402481da876f 0x26dc0fe82bb047e 0x154c220807d09ea 0xeda1e0c7c10abe) (w 0xede13b83e50812 0xf0e227816305cd 0xf163b6871b0eaa 0x1c4c3a283c30e99)))) (q (q (q (w 0x105c47b43cf8e8e 0xf2423b84730a5a 0x1fc43348635091a 0x87442586770cf6) (w 0xe4c1e28461075a 0x137c1f9c76507d7 0xafc1a3833909e2 0x7f4033831087eb)) (q (w 0xfd44a083f30392 0xaec40983470aa6 0xfce19c82bf0d5e 0x46c14f87a90719) (w 0xd1c47185a7056e 0xf24296877087eb 0x11841d6848d08e6 0x1fc43348635078a))) (q (q (w 0xe4c21c86770cf6 0x3a1e2c0b70eca 0x44c08e81fd039e 0x24fc1fa83c509be) (w 0xf1606b80cf0672 0x204c1f5821903ed 0x1d940078347067e 0x35c1e2855f13e6)) (q (w 0x7de19c83f3019e 0xeb44d383790791 0x7dc3b5433f840e 0x11dc43d887483ef) (w 0x7fa1e2c461075a 0x127c188824500ce 0xecc46f81c90ab6 0x169c1e783b386a6))))))) (q (q (q (q (q (q (w 0xf143a584df0af2 0x1d1c42c874d083a 0x1f6c13a43c5927e 0x4c22842758686) (w 0x211c3f283cb1096 0x11dc07580ed0d4a 0x11841d688fb05a2 0x4043b780138726)) (q (w 0x203423b43438306 0xf141a18764879f 0xd140fb81830332 0x6641d94343804e) (w 0xf0c39043b389be 0xfae3cd8877078b 0xecc26f8579000a 0xd140fb83430eca))) (q (q (w 0x1fc40df881c8687 0xb4423b80c50d3e 0x1d2c389846111f6 0x4c4e043b38726) (w 0x40401381dd0766 0xd4c1a2855f0306 0x1d943988813045e 0x4e1a281f70686)) (q (w 0x1dbc26f83eb0af1 0xd0e3b2800511f6 0xd0c3b288fb1381 0x60c00980b701aa) (w 0x4e3b5834503ee 0xafc357859508fd 0xd0e0cf837283ef 0xd0c0388067001d)))) (q (q (q (w 0x4c27584a500cf 0x10543d84013868a 0x1e8c1f086c50d1e 0x1f7421b838f0cf6) (w 0x21dc3908461089e 0xad40ad876b0ede 0x4b412a80b701aa 0x12402381ff0d36)) (q (w 0x67413b83b7077a 0xd0c2bf83c10306 0x110400e854d0aa6 0x4c27a87c100fa) (w 0x214a009c345004e 0xeb424683c90a2a 0xee01d822c808f 0x2042024c6370595))) (q (q (w 0x20ac084810b02ca 0x1a22085c0e90bd6 0xd4c13a412d93ba 0x13c42d2857e82cb) (w 0xad62af892a84ab 0x1e8c21c829b1331 0x80c1788683037a 0xeb438680e91022)) (q (w 0x1d3c22282b50ede 0x4c1a280270726 0x260a101c76b0eca 0xa6240847f0052) (w 0xdce2a785530576 0x67c1b984450af9 0x4c1a2820309d6 0xec40de80fe8407))))) (q (q (q (q (w 0xf941d4877881ff 0x128412289570dce 0x1ac0e787f70772 0xece009870c839f) (w 0xae415f829f0e15 0x38219ec33d07cb 0x3862dd810b0c76 0x23e2085c77d0705)) (q (w 0xe0e50b83b1037a 0x30405c8999115a 0x13ec43743eb889a 0x9c437b899911ca) (w 0x7fc43b829b109e 0x71c3f3802f00d6 0x1efc19e8731001e 0x30439083530eee))) (q (q (w 0x1dac05b80bf0172 0x4c20e3c16909ea 0x38414c85b706b2 0x1efc007802f109e) (w 0x17cc2e483530eee 0xe6c4cc872110de 0x9ec2f1844f089a 0x5a40e38903113e)) (q (w 0x7743b5874f01d2 0xd841c240e1877e 0x1bac4f982850332 0x1d6c3cd83470af2) (w 0x9c00283b301c2 0x3861a2820309ea 0x71e28b81bb091d 0x1c82138c6bb001d)))) (q (q (q (w 0x79a068c00f01a2 0xca43a780e9125e 0xa8405780ad056e 0x34409e80db0302) (w 0x2be05b836f02d2 0x1d6c007834713d9 0x1ec3868271015e 0x67c1a1806b00ea)) (q (w 0x9c10184f501c2 0x1272009c013068a 0xc441dd81c90a52 0x179c21a40278abe) (w 0x386230838281a3 0x10d2009c0130e85 0xc0c3b94181916e 0x432009c0050026))) (q (q (w 0x1df44f141c99196 0x4e009874283cf 0x13ac0cf83730fcd 0x129427380668407) (w 0x59606a816480cf 0xa648886a90051 0x1112101c3030405 0x11043c9427189ea)) (q (w 0x167428583608533 0xa142a68347070a 0xa86181893f0eb6 0x16741c3850f06c1) (w 0x1a0c3d1872c856f 0x11841c989a705a2 0x10e4154847685a3 0xaa63d186a10cda)))))) (q (q (w 0x14a20c8c1910fb1 0x1a742f7849f076a 0x10241de4383839a 0x1021d9c3dd07c2) (w 0x170c17e4041839a 0x1f9418b42fd8ca6 0x18ac318877d0bd6 0xc421f9c77b077b)) (q (w 0xc462b08465039a 0x20d21fac5c30a95 0x3a41f943f784d2 0xfe62a7848087e7) (w 0xb32202c0f1001d 0x1dc43f0076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,991336),(3,1992487063936565420038),(5,136904701436071),(9,11342250036),(10,6789122476438481977368),(11,2109625644956195265548483427729436),(14,1121523314298650777),(15,9187307311656254906468),(17,2941225),(19,5050914272654343869432142002200710),(20,4706086065038592513243473882980516),(22,2548009),(27,49187358577548517910310562427864137732),(28,13208337187768711176199),(29,6937351638103493199805524299890692),(30,1121502422235496596),(32,9187518981388631351446),(33,477901681466855204862767112327),(34,609136019573626447386241253544),(35,487338852971504678199287790699076693598276),(36,1873531533537984534),(47,21761550277852453192908804),(48,8702000573723570721588716492759060),(49,88520953921552),(50,972878684850626695),(51,8892362069009889566873),(54,7674552683927042113669),(55,2587196815112189280746581713070509742911266952),(59,8377477058624798623868476197060614),(63,193521630421024),(66,43984827621405),(69,13134568226422474448932),(70,2804197866718628323374),(71,450660955346235410771977764998),(75,7600779218981177393286),(76,1080962876816883733),(77,680082030331314214),(80,9187383865151728066708),(84,98966516727829),(85,15975105562108967944211),(87,250478065662237044483669147826918741516313),(88,75263048690883548272599190),(89,1044961022799356073),(90,7748434238013413949587),(101,846821111985211681396432756872),(102,860288146289795229),(104,3984965149814424305732),(108,1153058409308160169),(110,22818291765),(112,8295763050555270907582919980670980),(114,10330424401798990340103),(119,68916741616796746657202230),(127,3837386672181757526023),(129,1531349228101337141),(130,40136939708434),(131,3394345038496005259272),(133,15237474517430841786372),(136,8892235968219517862033),(137,9187586561773535666329),(143,1153027619828441233),(144,1153058409375654104),(145,1153058409375260853),(150,1544748417559986184),(153,7424248373700523266678784516349993),(155,3914970574576477838235788184289412),(157,267426484283635801780595769380),(159,8560118005452407636017),(163,8117288054694513639571),(164,1697887298773000212),(166,7564052382712138514580),(168,7969822187396382490760),(169,1153058959735431388),(171,84122774159492),(172,855781247724814486),(174,9076843046387410583591),(176,250081419057316350360830394372),(178,633880917380245477634362613828),(182,12101532526851450544135),(186,3837283095438648967188),(188,132504104681649),(192,881516076111716922035542966340),(195,841829452516190867991543562246),(198,207261633257479),(199,11363649248705133297709),(200,3726548577904117317637),(202,119860458823823),(203,111225344864159680946511889),(211,8744788114220317450372),(212,1153027619224346781),(214,574473093789347045242760929446),(217,402913099869169875388582631721283182804996),(223,487301631484059925331918020952225086611460),(224,93702598165046503502143494),(227,108203030288100962167349295),(228,257515709381282286892631638024),(229,74357830281905344559308966),(231,4868352778878508021562031410831492),(239,1842179509227790357),(243,227062506250265),(245,12101681162681919782980),(248,3984965149814021496868),(249,7261830578286269596025549368918039),(250,1071984270166614182),(251,77682044230915607592468628),(253,8855477612800871088297),(257,9445854487954010316969),(259,188021387747335),(260,1040457421158785193),(265,110628149976019907501285429),(266,886454532439467932373360123940),(267,111225344864159682758574156),(268,132503634845865),(269,14905261980171605827628),(270,1278045),(271,69294062159503587354503188313677135878),(276,6752292051881597051030),(278,3763460089243790000132),(281,1031427681043259561),(282,1085493417432424617),(283,6789163015433339699335),(284,13577312602188096593959),(285,828762948897021973),(291,9076626847213997645974),(292,828762948495474838),(294,824251645440876613),(297,995384038536683655),(298,1121528812863422633),(299,106115691323561),(300,77378373745326615426236569),(301,7121289988698976493589),(304,1130533264413204676),(305,65305262609910380145536156206505279492),(308,12819292332),(309,8523224525002711048342),(310,77378373754334915199312032),(312,1121524414883897496),(313,6752323575429251391542),(314,633882126416853640348072452164),(315,70126110225834137407783044),(317,306275013378646036),(318,1153027620096901265),(319,609136625549358428175966994566),(320,9445818460806795600017),(321,40136805072902),(324,19647258394216945212899348),(331,72544072477964496748748950),(332,9445854472559773687961),(333,224851805773830),(336,9445854494549804916800),(340,126035018168808969754673205),(341,824253301151547545),(346,1121523315305283753),(347,77380476858803552114901152),(354,69218419646861845674139796),(355,15238406774648604123174),(359,1878058226131181645),(360,4501469480276986339350),(361,1121500773102272665),(362,881506399244266231986032812052),(363,279796513545776008663348224020),(364,871613161145075816903024762905),(365,31435871780650792790573081),(369,574473396352879371023644041352),(371,508962289404682272),(373,1040457421158686884),(376,463926291855622166),(382,71946493673769882459112421467768373254),(392,75264155698206998051233926),(393,11363649242107861958661),(394,14905261979072094183470),(395,103375702624083789855506452),(396,4169455108544287260676),(397,1819489987679658030),(398,833231906056503320),(399,1400674461371514900),(400,1085493419445657764),(401,7084369475104899514510),(402,3837386691973973590038),(403,9224227824150620029085),(406,1085493417432391844),(410,10470227989),(411,1031430430090764457),(412,828761848245624985),(414,6789217066326523355284),(415,103375259109594139367907383),(417,8560320675683117637768),(418,2031720),(420,1121496924475826239),(423,8449437548707872874653),(430,10330487447245501399045),(431,106115691372716),(432,12953575596),(435,13208364209916567396422),(436,130307497345198),(440,871543942209672316700932366380),(441,74659729681887830950191268),(442,8449514110451293954201),(444,328800709640380422),(449,40878629223165041526026652841133097129),(452,3186971),(466,9224480046622554079378),(473,70126184012810432111771782),(475,70126110225837436143992964),(478,1391667262116773908),(480,5050884552722491726177110041329817),(481,508962288129548317),(482,702623671055360065),(487,3837377684776195489828),(489,1040450824827363480),(495,15532901661179784798246),(497,3342412),(498,6936804533563708219540),(499,89464679944432381115809817),(501,31435871780663437174186005),(503,1531279400321081364),(505,3689619060959679291412),(506,169882734575666),(507,1121496924073304214),(508,1112516666678870180),(510,140751247286460),(511,8560118009301034123397),(512,315282212633387028),(514,84122774061188),(519,93695551391716756208795652),(521,1071970524258156689),(535,846777897163571333),(536,633900866575054781101532160178),(541,77380439965328049079517365),(547,1153022671824756909),(548,8560158544446727987336),(565,15385134056558467522610),(577,12618906069084391374855),(586,1121523316177813670),(588,3837337142482669436936),(589,1121499673590669445),(592,1071984270166769830),(621,8892371076208741654664),(641,59930095222828),(644,186923755315220),(646,1044961022799618212),(663,3837377681476855341064),(665,13577880060690827116592),(668,13577312605488242303024),(677,237502699683890),(695,9187591057124946780308),(705,27112988730),(709,77379665039929774037074080),(717,9445858995392062193684),(726,213856219611140),(727,12581147889262586806310),(729,41782649864196),(732,222652312633348),(733,224851335888900),(734,27985150020),(735,1535763211088166944),(736,8781695141208258961583),(737,3547445),(738,463921344053166100),(743,15384809751750262292499),(752,1992356458997280194564),(757,3514649),(758,3547417),(761,3350811),(766,3252517),(771,3252519),(773,3481959),(775,77380366173832761182691496),(776,3481897),(778,3547433),(780,217707194990636),(781,3285068),(783,224854020571180),(784,3317836),(787,224307217989731),(790,65289410679057909577621637),(793,1153058409375260841),(794,3481957),(798,3547447),(800,22817841229),(809,3547457),(811,30225949719762040749342724),(812,3252549),(815,3252551),(819,3449161),(820,3481929),(822,229256362475570),(823,315282213841453078),(824,26844553274),(825,27381424186),(826,8523251547150365327510),(828,8120746006),(832,4624934140076169162931527503552660),(835,1035937876733272169),(841,3514721),(842,126034354072493372836585513),(844,1026930674324283433),(846,8560329705973257527465),(848,3416421),(849,1153058959735431356),(854,99136086640974748669059080),(855,1022418282630906004),(856,2941237),(861,8449437547607555735699),(866,3481969),(869,227057339220018),(870,15302459461),(872,131956697145449),(875,125357748330601),(876,1080989263015518249),(880,1080989268317249641),(881,8412616116501197168692),(882,12987016785231851560985),(883,131957436063918),(884,12101573076290862874632),(885,77380366227897947212153013),(886,27984953364),(887,1153042463503818926),(903,131951059410985),(906,51128498700292),(911,8449433044008532385925),(915,833201119059836952),(920,1112492474403037332),(940,2892119),(954,8855473083358559150134),(955,6936804533563372576901),(957,1387141674270367769),(958,3383639),(959,3383607),(960,18740379517029239962648584),(961,2287643992258695602198),(962,1261038134381191188),(966,1067452075250319412),(967,75264524646615216928915640),(968,833250047998459944),(971,9445854491803374813368),(972,3837251568591855321096),(974,9445854480806110429256),(975,17249017920),(977,3416405),(979,279804976653788186213557207060),(980,106115355779241),(981,6825997952931338715164),(982,707149814161391758),(983,1387138925356941332),(984,7464798319496271834376093533863968),(985,1121515067961434281),(986,1153054011127726268),(987,140753327587507),(988,8449455563656138211497),(989,41785334546476),(990,1153058408301527223),(991,846777897163399315),(992,1121531560635736217),(993,544965795038658580),(995,77379665161529163200766120),(996,27381342289),(997,1153058958325751965),(998,224307956260965),(999,3416373),(1000,1153054009516851357),(1001,2793781),(1002,1535756613347213332),(1003,306273915075067924),(1004,306275014788022292),(1006,3837377684774584614932),(1008,7010591510958125162646),(1009,414375150746861588),(1010,3514709),(1011,9445854497302006636713),(1012,140750105714781),(1013,140752186679453),(1014,77378373727311667563593878),(1015,8120729620),(1016,3383655),(1017,140754267111517),(1018,14832746653),(1021,84122774044726),(1022,1153027619828400285),(1023,9445602261634255134873),(1024,7969898747490334834833),(1025,707149264137011332),(1026,65287897924442826694787206),(1027,2793769),(1028,66497856797758229383905413),(1029,257511175429753319072905592864),(1032,188021186420761),(1033,12685058222),(1035,13023910283276955754544),(1036,450401749011308548),(1037,1031424932129874068),(1038,1612345298226061350),(1040,1044961022799618244),(1041,1396149973036736550),(1042,12685000861),(1043,9076626847213997441172),(1044,1121500773102297223),(1046,12953559214),(1047,6936804533563372576902),(1049,89464680070535919931039782),(1051,828762948898103429),(1052,22817447965),(1053,544971293200875552),(1055,22817284116),(1056,125355601207437),(1059,3514697),(1060,34154847944035746575597576),(1061,186923755470921),(1062,98966515687445),(1063,218254266122244),(1064,27985149972),(1067,1026930678283411508),(1069,12953575478),(1070,846777897297813668),(1071,140752253845691),(1072,9445818459158333530140),(1073,51509613221243524374070328495995764740),(1074,1040433780048076967),(1075,12101573059248231096328),(1076,1387138925356941337),(1078,1044961022798503973),(1079,3244108),(1080,288265014862004268),(1081,34156139369258139599110176),(1082,12101573074642065236038),(1083,17249017968),(1086,89464680070542517336350758),(1089,1387137825643986969),(1090,34154847944022551831978004),(1091,106115154485396),(1094,131404324577447),(1096,105563585519641),(1098,11363649248705133256724),(1100,22817251348),(1102,2433305),(1103,414348759582031892),(1104,1261030437799796741),(1105,41783119765508),(1106,3088665),(1108,869295345544569001),(1111,9445723861023552995476),(1112,17247895616),(1116,11437445232199360462895),(1118,89464348029139843910148101),(1119,15680200863405396246536),(1120,257506036793989633953746812936),(1121,9187564042126399799464),(1122,1819489987478298665),(1123,74357830281905344559374511),(1124,4787193416905382535332504395817110),(1126,633899657944396606092508446908),(1127,1153054011127464123),(1128,75264044833085625088704680),(1129,1121528812125200541),(1131,1035913682980986908),(1132,2793593),(1133,1121527164670107874),(1136,8855464068462723014696),(1137,1121531561642565816),(1138,34156139369258138592346129),(1139,7969822190145161560199),(1141,1153058409375654072),(1142,1062977070912282788),(1143,1121531563320582328),(1144,1121526065091354820),(1145,1860043277731438630),(1146,136905171460325),(1149,3837386693623442341908),(1150,463926291855605780),(1151,3984965149814424109076),(1153,1261043631469543444),(1154,306277763567206420),(1155,270245118056046612),(1156,1076464776291549334),(1157,74357719601440902302261449),(1158,8449455562006065258644),(1159,1387144422915194909),(1161,9187325324955051303060),(1162,9187347846801680384148),(1163,6789163011584847675537),(1164,1153058409979633880),(1165,1153058409308528856),(1166,8560320698774136848516),(1167,70124818773587398310961287),(1168,193519415459869),(1170,1878068121399910453),(1174,111225344864159681416273961),(1176,9445854497302006735029),(1177,9445818463007429746864),(1178,77380144848956864486310063),(1179,14832050244),(1180,1121522214787014809),(1181,70126220762173494038659208),(1182,65289410679070554162667655),(1183,1121531563320213673),(1184,1121531563320606904),(1186,1121531563320598712),(1193,1261038135790534681),(1194,51509674085803495879067913687473897476),(1197,905316443633033348),(1198,589329584920792349826102902918),(1199,31435871794173687508795433),(1200,887308094182588581),(1201,71335183677961894706446504),(1202,41784998797318),(1205,1040457421293019305),(1206,224853684822022),(1207,1080990362527146057),(1208,136905372393641),(1213,70124745022643199228035236),(1214,10330361346455935025169),(1215,1044961022799421613),(1218,1121523865061089449),(1220,9224227824150620070045),(1221,1121526065091354693),(1222,1441187618913386521),(1223,20737392660),(1224,8560262138234817019975),(1225,1121531561642565785),(1226,112163609419941),(1227,812120100536059364814830772245),(1228,3342429),(1229,71335183677961896854094021),(1230,51130847633414),(1231,12544240873821597769734),(1232,30829305680793252013326340),(1233,1261038133911388168),(1234,92367097765989),(1235,188023401160726),(1236,170427993604115),(1241,2029376050683380408324),(1244,9261094287950489133206),(1245,188023401013255),(1246,6247229764068414440926157362839558),(1247,1153058409375146038),(1248,16712130662),(1249,122113313990051685577596960),(1252,71939646596761015184359593),(1254,15717068780757343856017412),(1255,328800707157213188),(1256,1396149973036736537),(1257,1071983720276615337),(1258,459408948266065926),(1259,7969822190145161552008),(1260,11437445230550093045801),(1263,10134429766),(1264,13355901049),(1266,71335183677961894102401192),(1267,55616823422432118175875205),(1269,126457663250583),(1272,1441187619047604249),(1273,1112492474403037348),(1274,3800484193328966434857),(1275,279805884676462600526424834080),(1276,8560118009301034123301),(1277,227056063946774),(1278,162179173105668),(1280,13134550210374361489413),(1281,126044094007427280969244720),(1282,224851805790212),(1283,13221437460),(1284,1540261310808268807),(1286,871543942209672315051463508000),(1287,871543942209672316700731023392),(1288,99509426421784),(1289,807226369962101595873919500329),(1291,15090976939993500631044),(1295,11363487112520941248532),(1296,102762384340328391255310340),(1298,27381424189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801348,get4 s801348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2392206c1af0b5d 0xe4003441582d6 0x1df43f88439087e 0x21d433286630f46) (w 0x11841c9841d075a 0x20e43e9890e8073 0xeb40ba44178522 0x10e220fc393083a)) (q (w 0x117c1c782e1081a 0x103623f84850ab6 0x76a212c16f13cd 0x76e10081fd047e) (w 0xb2c15783590119 0x1a240dd863d0b86 0xeb414889a70cde 0x1df4334833e811b))) (q (q (w 0x7f6315862f0377 0x6ee33b81bb0cf5 0x10e13c83810085 0x214213cc42108b9) (w 0x13ac319433f8896 0xfce06183f28887 0x11a228c2f701b1 0xc3414c404789e2)) (q (w 0x119e275857888c7 0x7fa236c60710dd 0xf560e6869d07aa 0x11ce38284630eb9) (w 0xf3223bc3b10b65 0x155405940338066 0x10e21e6c5a11192 0x1e8c1588a210036)))) (q (q (q (w 0x10c171401b8f9e 0xaba021c17d069a 0xd6419580ff12da 0x19b41f1861b0ce2) (w 0x4c14887cf059e 0x160c23540ff88c2 0xcac310853b086a 0xddc501845b08b2)) (q (w 0x1b1432487a306f6 0xa4416586390efe 0xd6c32087ba85c7 0x1e8c0c782e306b2) (w 0x122171c2910f9e 0x126009829101fe 0x1f3c167821f10dd 0x113440c40ff8026))) (q (q (w 0x10e421b8003043f 0x17e21bbc7a30036 0xcac0c981310712 0xc07585cf065e) (w 0x1f3c00d82af0562 0x10d200dc4170522 0x2f41c4c283133a 0x19bc334803288d7)) (q (w 0xce10383af0d0a 0x18f43628213032d 0x19fc33d81bb00ba 0x11ac35f85c70932) (w 0x25b42d68283133a 0x107414881dd0066 0x17600980c9017a 0x3ac21e828302e9))))) (q (q (q (q (w 0xcbc0c940eb81da 0x14c20bac2af0562 0x118431b86c10426 0x13ec1cb80d10b7a) (w 0x1afc4cc87c907c6 0x6461cd81908327 0x99433d86c50a75 0xf8c30c843509fe)) (q (w 0x25b442789990f92 0xb2a0cbc0c9017a 0xcac31e868f06e2 0x241433f87a3065e) (w 0x87a103c2910872 0xcac0cb42138002 0xa4416482fd0472 0x1b1433f863d0f92))) (q (q (w 0x25b44cc84350cf6 0xd641ad8196843f 0x14c4514197843e 0x19a41e483cb0832) (w 0x38c14184390cf6 0x87e03f85b280a7 0x11c43dd825d0a75 0x225415788830656)) (q (w 0xe540ba42658186 0x1e8c21c87cf06ee 0x6f41d8866e82eb 0x4c4055854a837b) (w 0x6f41ac884f0b06 0x4c14884610092 0x2ae1ac821a8093 0xd2c19d836104d9)))) (q (q (q (w 0x24d2098c17704b2 0x86e1a088250432 0x86c46782191265 0x83a10cc4e70a0a) (w 0xb942ad82a30396 0xaca0e5c56304d2 0x1f3c3d186ed030e 0x86e1be864b030f)) (q (w 0x1f3c30f832f0ef5 0x17944cc835906b6 0x5a44818783113e 0x57c44f425981d2) (w 0x143c206415f889e 0x11541d3426d8336 0x10941aa8485079a 0x1c84275819b0a1e))) (q (q (w 0x107401c80850ed6 0x1041fb87650ede 0x1e7c38680f70f82 0x1d3c2b082f710ee) (w 0x20942aa87b08073 0x1dbc117825d0706 0xa541498a170f76 0x9941cd8895051e)) (q (w 0x158417b88770b4a 0x115c226815f0e42 0x1b143e7889f1332 0x13d42f686970bd2) (w 0x1df421f824d0eca 0x17943d184390bc6 0x30c3cf81690212 0xd143a780130072)))))) (q (q (q (q (q (w 0x145c149831484cb 0x43b78077030e 0x85c1ce896b0006 0xeac12682650ed6) (w 0x188421c843f0cb2 0x1e8c3be86c510de 0x17a422684570f9e 0x42444f85e50bc6)) (q (w 0x5a4061874f10ee 0xd143cf80130072 0x7cc03f846c8003 0x3fc230868f0d56) (w 0x5a4061887703ba 0x4c01c80e70f3e 0x37c020876f087a 0xd143a782f70002))) (q (q (w 0xc136876a8007 0x14c3b7876509ea 0x39c21e804107ee 0xbdc43b800101be) (w 0xe4061874f0ac2 0x65a000c013068a 0x3b44b682830326 0x2f4050876500ba)) (q (w 0x1c8443b81dd016e 0x4c3cf8001082e 0x2702001c3450e1a 0x21bc31087c10092) (w 0x64c1cb86cd0be6 0x1c3420b84690322 0x1e7c0018877040e 0xe600983450002)))) (q (q (q (w 0x181c0e081750c6d 0xf8c04685bb0bfa 0xe541c8803310de 0x81c14881dd083a) (w 0xd14000879f10ee 0x275c0ab40338026 0x110403e862d0162 0xca024c16f061a)) (q (w 0x1243b280030072 0x420b87210e1a 0x3ac1a280130f3e 0xc0248765083a) (w 0x105c39088770e1a 0xd14009879f0002 0xce06182588007 0x4c3cf80010006))) (q (q (w 0xbdc0204001868a 0xe61c782ea8007 0x1bfa020c30d01b1 0x1d82029c74708c6) (w 0x25c42b087090f82 0x118c3af407780a6 0xbdc3de408d8e0e 0x1e8c35081808143)) (q (w 0x269c16886830b02 0x602058c4610726 0x1e8c35082a90b02 0xd9c28b81be81b3) (w 0x2c406c86ab103a 0x3241d6839308c2 0x3fe228876e81d7 0x3fc37f80410e95))))) (q (q (q (q (w 0xbdc26f874a81ff 0x404222857b0aee 0x3fe1df89c101fe 0x3ae0ee80eb0ee1) (w 0x1dc20bac4430ed5 0x25c40ba80eb083e 0x1d3a075c74f01fe 0x4a07fc4450142)) (q (w 0x3ae000834501d6 0x14c31984f50ec9 0x14e0758001068a 0x28631982710141) (w 0xd14029874f0202 0x31c39040538002 0x1c34020876e81d7 0x5d61a280010083))) (q (q (w 0x118443a80d90cc9 0x1dc43b586cd083a 0x6063b2893f08ce 0x37c33281eb0249) (w 0x11841c980b101b2 0x37c48b40b1875a 0x1dc420a805d0dee 0x1674351844b09f2)) (q (w 0xeb40c0854d0b3e 0x1d9405b80b10ed6 0x105c390816f08c6 0x14c0ba870d061a) (w 0x17600983450002 0x1fd20cbc45507d1 0xe9a0a9c1530432 0xfe428681db00e2)))) (q (q (q (w 0x10740fe82ad0306 0x17419481530ee2 0x8dc058876b09d6 0x5bc24382c1016e) (w 0x153414884170e42 0x1d941d681810a9e 0x5d4386830d08c6 0x4c1a2800100a6)) (q (w 0x1aac27c804680bb 0x36447f87710cca 0x11e230841f0726 0x7f421c886d0561) (w 0x54c3b8841d0376 0x174023876b09d6 0xeb40c0854d0a9e 0x1c8418684630eca))) (q (q (w 0x420b82910e1a 0x5d40098053068a 0x11e00980530066 0x14e230839301b1) (w 0x1d6a02ec1310ea1 0x77418e80010262 0x17206cc70d0aca 0x54e386805d8532)) (q (w 0x5cc3fe8257070d 0x1c843ad834d02eb 0x60606180e902be 0x6044df84f501fd) (w 0xc243ad40ff8202 0x4c00080d901fe 0x3fe3f8821481b3 0x1f5a0dec0ed0379))))))) (q (q (q (q (q (q (w 0x10da0dfc18b0726 0x11042bb41c18faa 0xc8a0edc55f09ba 0x24220f5c5250822) (w 0x23ea0f9c529049e 0x15843a541fd8316 0x1ab210bc57911d6 0x15843a3421980b2)) (q (w 0x9362bf85790882 0x1a9c34f861501fd 0x3fe230818b08ea 0x264c12bc4410ec9) (w 0x13a422a851284b3 0x15fc2cf853d044a 0x11041a687ff0f2e 0x9642a687650e42))) (q (q (w 0xc6423c42658616 0x19ec2978635009e 0x1dc4425818b083a 0x134c26b876b0d9a) (w 0x273c21a426d877e 0x216c14881bb037a 0x1dac4778771083a 0x112c136876f0162)) (q (w 0x5f41c382410dde 0x1ccc390834d0ffe 0x99405e80c9016e 0x2c61858579018e) (w 0x2c2132c05910cd 0xd841c340b181b2 0x1ffc0be859d044a 0x2c42a68721069a)))) (q (q (q (w 0x3fa058c30b018e 0x62c2cd826d89f2 0x11042bf84e90ed6 0x270439987650e9e) (w 0xc2c12c854d0ac2 0x1f742a481be84e3 0x1dac366818b037f 0x216a149c3bf09a6)) (q (w 0x1bbc22584370376 0x1ffc0be83870482 0x99413e86f68533 0x1c8441c867b0cd2) (w 0x99620e83ad0532 0x1d3c06f81770fd9 0x20e422781bb0b8a 0x9941a6882d0e42))) (q (q (w 0x1dac4778771083a 0x1ccc149876f03fa 0x2c4185857904e2 0x5641c5426581b2) (w 0xadc1a5882d06c2 0x1dac33780df02ee 0xeb40fe8291036e 0x15844e087330e9e)) (q (w 0x2c413882650a9a 0x2c606c870d0616 0x1d6a0acc77f058d 0xd1c3a140b18162) (w 0x7f6220843a82ef 0x99622084e90afd 0x1d0c3b281fd0c1d 0x1c340bb82590616))))) (q (q (q (q (w 0x238a0fec0b101b2 0xd1c3988259888a 0x9d2138c6fd05fe 0x11ec3db42758726) (w 0x9d43b582bf1226 0x5dc18585790e86 0xc2c398874284eb 0xefc138817704ea)) (q (w 0xbfc1df825884e3 0x183c222843a84b3 0x1bf417f834704b2 0x162c3a14259877e) (w 0x161c14f843084eb 0x9d43a18447041e 0x15e41c3838d0482 0xc2c4c9811b02ee))) (q (q (w 0x1c8c4af873c8483 0xefc307873b10ae 0x10ec08d82b684eb 0x167c22582750e86) (w 0x9042af854d0616 0x7f4138825902ee 0x2c63ad80b101b2 0x46e06387d51071)) (q (w 0x2c20f5c1eb03e5 0x57c38840b18f3e 0x59e0b3897c83e7 0x36c0ec80ad05c1) (w 0x1f1c0a182530416 0x221c2c588d10936 0xbcc2d38347053a 0x7f62a487dc8287)))) (q (q (q (w 0xc7c3e7818b10d1 0xe4c0df42418c6e 0x4b44d341bf8316 0x11fc1a58960825b) (w 0x1414129c6a308fa 0xbfc1a3860e84b3 0x20fc4a942718b4e 0x21a431885eb0fca)) (q (w 0x9d6061876b0316 0x19ec2e1863505a9 0x57c390427d8cfe 0x11406f81a90527) (w 0x155c42d82dd05be 0x9f43b540458186 0x167422584f9086e 0x235c23a41a98b3e))) (q (q (w 0x18bc13e86351072 0x62c2cd82b309f2 0x6a4194834d0ed6 0x15e422284dd008a) (w 0x9d43a782f30af6 0x2c406185a70202 0x614438404581b2 0xb2c1f988690362)) (q (w 0xa4418f83bd059a 0x1d3c0d4c0c301d2 0x13a422241b188d2 0xbcc2bd85790533) (w 0x40402281b10553 0x36439980b10b4e 0x155c01e8742808b 0x11417f8742807b)))))) (q (q (q (q (q (w 0x8ac15f87428363 0x15e422284ef0a26 0x167420181b10af6 0x169c05881010b3e) (w 0xf602280b7007a 0xf41a683471099 0x5cc149403d8162 0x169c3a182ff0b16)) (q (w 0x3a402280d9007a 0xa6421d403d8162 0x1d0c2d382ff1262 0x40401e817702e7) (w 0x1d3a01ec0450162 0x15ec22284dd0286 0x4043a182ff1262 0xaa439a41438b4e))) (q (q (w 0xf40a18173068e 0x169c058810101b2 0x11a40d4403d808a 0x22740f4404584ea) (w 0x47c37b870f02ce 0x24543518183016e 0xbfc1a3827113e6 0x1d3c0db80450e86)) (q (w 0x154c2b089c10e66 0x2c406c803d0a9a 0x904166403d8b4e 0x1d6a058c0e90522) (w 0x262c21a403d807a 0x2c206cc44b0b26 0x147c25040b18186 0xbcc022874e823f)))) (q (q (q (w 0x169c2bc830b0e1a 0xc24399803d094e 0xf425385a70af2 0x129c2d389310e86) (w 0x83a022c75b007a 0x78c4344143864e 0x30c07480b1077a 0x1bec22087288163)) (q (w 0xc742bf815302e7 0x12b425784a70aca 0x1142d3803d1382 0x12d412c870882a7) (w 0xc24185831d0e0a 0x1534253856505fe 0x25820bbc5a70a9e 0x11f423f834b068e))) (q (q (w 0x1c1438485050d46 0x6a62d3854f0a9a 0x11043b0878f0eb9 0x77425a84bb0352) (w 0x129c2d3857f0a9e 0x12cc3c7872e8353 0x1bec0b9872b0882 0x12cc3b84173894e)) (q (w 0x1dac3c7805d0363 0x6a40b9870d0882 0x129c4e081770afe 0x169c022854f007a) (w 0xa84375405d82a6 0x5ce4e0804482a7 0x1d3a0bbc3090e65 0x54a0c0c5610302))))) (q (q (q (q (w 0x1d0c0a9c5a7068e 0x11a42d387330302 0x1740b984af02ee 0x1d320b9c03d008a) (w 0x15340bbc74904b2 0xbfc2d385610a9e 0x1e3412941a98612 0x6a4058873b0e7e)) (q (w 0x153c2a684a7096a 0xc2417f89c10b4e 0x5da0d4c3090e66 0x169c25382a70162) (w 0x1a8c3b840b183ba 0x15343a1834704e2 0x12d405881dd0b4e 0x27042b0854f0a9a))) (q (q (w 0xe1c0ad84008163 0xb3419483570912 0xc7c1de82af13a2 0x5de06180e90522) (w 0x15840bb81810e49 0x2c42d381a91382 0xf4022805d02e6 0x54e0a9873a82ef)) (q (w 0x54c3a183470f71 0x2c40bb85530e66 0xf402e81730352 0x151201ec75b008a) (w 0xf41a240458a3e 0x3244c7831280bb 0xf601e87728163 0x11f40128593029d)))) (q (q (q (w 0xd2c1fe40258902 0x11fc0158961074e 0x119428284d108fa 0xe6c0fe80b0829f) (w 0x34c01240b18192 0x69c24040258746 0x694240415388fa 0xff41d341738746)) (q (w 0x151a0c0c1a502ef 0x5e41cf83e90846 0x1a620d3c47d0b0a 0x20e20d4c729029e) (w 0x1b6447041e391b2 0x8ae3d481fe83fb 0x1a8c4678555034d 0x26943b541a78a0a))) (q (q (w 0x6a4129c1a70483 0x132c3b841a9894e 0x6a60d482598e66 0x13142a085050ed5) (w 0x5e441687330a42 0x6a412c833b094e 0x6a6183813082f3 0x2cc3d4886503f1)) (q (w 0x9c62328337033e 0x94e25382530ec9 0x1dbc0bc834704b2 0xf402e870d0352) (w 0x11f41a381808533 0x1194282814f08fe 0x129c343872f0e56 0x6840bb847c829f)))))))) (q (q (q (q (q (q (q (w 0x5de23283210a0a 0x1dc40c0c4a70dae 0xfec205842c8543 0xe342a3854102fe) (w 0xa1418385050f6a 0xa844b787070ece 0x1324261814f094e 0xeea0bfc3bf099e)) (q (w 0x14142048705123e 0x14842a285411392 0xd2c4328285105a 0x3cc33a42a18676) (w 0xa4408d40f386be 0x3c0c180f30e9a 0x1ea41ff81f9123e 0x1c2438e873f060e))) (q (q (w 0xcec1a588650542 0x1c1a079c347069a 0x53c0bf80f30352 0xefc26784c90986) (w 0xf402e84a70532 0x1742d4825881e7 0xbaa08dc0f3007a 0x200a0bfc3a30342)) (q (w 0x5f418381370086 0x1194059817f00fa 0x4de0f187208087 0x1d943a186d10086) (w 0x3a021c5a9094e 0x10bc15c81cf019e 0x8aa0bec6e1094e 0x11240be829f10ca)))) (q (q (q (w 0x10c13886e100fa 0x16a401e870d060e 0x174253811b01e6 0x1c3403e87648087) (w 0xcec1bf886503fe 0x1dbc021834b0702 0x3cc02e84a70236 0x10c26488b08087)) (q (w 0x10e02e803d01e6 0x18e4308860b0429 0xe8c4c8405d8316 0x1c240d3870481e7) (w 0x69c395411b8e06 0x46c0d487290e5e 0x12ac4588005094e 0xf400284b90962))) (q (q (w 0xa44483411b8086 0x1eac37c417d818e 0x8ac125854082ff 0x1c9c0be817e8353) (w 0x12e408d834d0652 0x5f6021803d000a 0x1425c81310e65 0x10c01e817d0e1a)) (q (w 0x20b43d481a88263 0x1e4439f878d00fa 0x4c439c86fd0e46 0x129c08d83470676) (w 0x1425584b10972 0x1cfa098c043007a 0x4c42d4871d03c6 0xd1c01e80050962))))) (q (q (q (q (w 0x46e021811b069a 0x46c01e84b70009 0x1fa416a40438086 0x1f3c3d186a1086e) (w 0x4c6048809e8237 0x158c17281d10285 0x5f627281a68287 0x1c520bfc8a906bd)) (q (w 0x11840c587dd0736 0x62c2cd41a7896a 0x77412987708353 0x1dba0ffc0050996) (w 0x7fc1a3817982f2 0x7fe00281dd0972 0x1b7c32b85ed06b9 0x39c071856b0fde))) (q (q (w 0x92e255876e8457 0x5f63b5817d0ec9 0x129c36882710edd 0x11bc3f7427185f6) (w 0x15aa14cc0050f86 0x7fc39942a18292 0x30c15042a9807a 0xf402181ff0e86)) (q (w 0x1d3c1778384856f 0x1d3c1b282c7850a 0x1425e82b70ee2 0x1dc2164c2a9007a) (w 0x9bc0fd42cb82fa 0xbbc368876f070a 0x1daa137c2c70e9e 0x9bc1b1876f03f6)))) (q (q (q (w 0xb2c29584b10e9e 0xf400282c9056e 0x94c0fe42a98552 0x96c14941fd88d2) (w 0x5d607482fb02ea 0x5d4137817f0e9d 0x5d600284ab03fa 0x5fe3b884b104e1)) (q (w 0x140ba873302fa 0x10c01e81ff0552 0xbbc0e281ac82eb 0x17ac3f2806082fb) (w 0x18ac318877f0efa 0x1d0c3a781ad8ef6 0x12ac0bc87a902fa 0x5e600284a708d2))) (q (q (w 0x213407481ad03e5 0x5f61948347069a 0x1f8406f83bd0565 0x1d0c0f9c35f05de) (w 0xbbc0e281f90306 0x5f439987a90e9e 0x14253882d02f2 0xcec1a5832903fe)) (q (w 0x5d41a3834d109a 0xc5a0bac043007a 0x1df4177829701be 0x1b4c3a785ed0f46) (w 0x15ac15086df0daa 0x5fc3b787430186 0x1d9425884cb097a 0x1402188b104b2)))))) (q (q (q (q (q (w 0x5d60ba85a9007a 0x20b20bcc4c7037d 0x5de0bb85410a42 0x1cfc39e878d050a) (w 0x5da0bec4a70dc6 0xa143a4874b0a0a 0xbec0cf802882ef 0x1dc40c0876e8053)) (q (w 0x22c4261814f096e 0x5d41df84c9099e 0x6b20bfc03d000a 0x5dc3a641818186) (w 0x7cc0e289f882ef 0x1ea40c0817705de 0xca41a5833b105a 0x10c0be80c302fe))) (q (q (w 0x130c0a784b7094e 0xefc26484cf1162 0x10e01e800502ea 0x10c1a380290ed5) (w 0x130c25388b1029e 0xf400284cf0992 0xfa2014c175077e 0xed408f403d8a3e)) (q (w 0xa6014875a8087 0x11208fc39f1041 0x2cc4dc40458846 0xc3c475414f8aaa) (w 0x76c386417583b6 0x83a0bec77302ef 0x15542c388db0a42 0x9a40a1417f8a16)))) (q (q (q (w 0xacc14783310e42 0x19fc06f85c31106 0x62c0618437113e 0x1d0c225802902d2) (w 0x50e285817f0b3e 0x17b414081670ded 0xf433f820f084e 0x30c46d84370a42)) (q (w 0x112c2aa85850b0e 0x50c2d1859d0e86 0x1dcc014836f02ea 0x1d8a0a1c76502fa) (w 0x1daa0bec4d709b2 0xf6a0a1c17d0286 0x1bdc21581cb0016 0x10e402580df071e))) (q (q (w 0x1f940b3810f0212 0x30c15986310bd6 0x1d0c01481690316 0x1d0c2c281a88017) (w 0x151c2a08427007a 0x142c1aa8223109a 0x5d438683290016 0x5f4014836f03b6)) (q (w 0x2e0a1876b0ee6 0x1d920a1c2f90889 0x16943b9400b8016 0x147c485400b8016) (w 0xe5c451810882eb 0x46c3ee85e50736 0x5a40c584af08c2 0x1c343b5876f0186))))) (q (q (q (q (w 0x2624107417d8052 0x15e417c817c8303 0x16720d4c5a50ac2 0x11042bb854d04da) (w 0x1dbc0be874f095e 0x16940d487650ed6 0x6a6277876482fb 0x5f63a1800b02fa)) (q (w 0x6b62cd80c30e19 0x17ac3f283ef0211 0x30c0b482b30c62 0xa4194818b0e1a) (w 0x16942bc82f90ed6 0x22a0dfc1a90ac2 0x13e431a808b895e 0x62c159859b0c5e))) (q (q (w 0x6fe0df817c83e7 0x7a20fcc2750e9d 0x2554317825f0c22 0x17406481bd055a) (w 0x1d3c0f98291036e 0xa42d285770a9a 0xca412b84af0316 0x1dbc0fc870d0ed6)) (q (w 0x5f400581bf0352 0x18aa005c7730e86 0x1f6415883970216 0x151a0bec2910322) (w 0x279423f83d70442 0x138c23288f10323 0x1414222876f0353 0x85c17c85610aee)))) (q (q (q (w 0x6fe2d284e30582 0x23c409081a91335 0x1a8a090c4e308ca 0x14142a6854f12c6) (w 0x27920d4c4e30b4a 0x1bdc2aa842b0502 0x138c2d285050b3a 0xf5c28a853e83e7)) (q (w 0x7942a48485091e 0x6b4157818303c2 0x43c0f983290b22 0xa4282816902ce) (w 0x1fc433f85c30bda 0x230c22584370cee 0x138c2d28577088a 0x1c340d488ef05f2))) (q (q (w 0x59e0d488ef05f2 0x646271819108f9 0x59e0058167037d 0x14fc35185231049) (w 0x1fd40c884230aaa 0x59c06180a90e06 0x23bc461850505f2 0x138c2d281a90aee)) (q (w 0xd6443141678016 0x18f44ec88b91352 0x70433f81850312 0x6160db8291086e) (w 0xdbc0b38257061d 0x6a42bb88ef0052 0x1d0c00584e30b4a 0x114c2d0400b8ee6))))))) (q (q (q (q (q (q (w 0x2c39941678b0a 0x15e40a185768017 0x5e43b541438ac2 0xeb433289968323) (w 0x1dac3b786cd00a6 0x62c0f84053877e 0x13e40bf87f3098e 0xf446d417f8b4a)) (q (w 0x1c842aa85850fa2 0x16943b5817f0b3a 0x14a0bfc191018e 0x16940bf876b098e) (w 0x5b44cf417f8322 0x152415641ad8fca 0x19fc4cc85c3079e 0x19940b6899f0b76))) (q (q (w 0x131c0c583930d2a 0xca43b580bd0192 0x135c02941bf8322 0x6440df817f094e) (w 0x5fe00587430b4a 0x62c3a782150edd 0x11fc1fe89948323 0x1694351855508fa)) (q (w 0x17820dfc4e30a0a 0xe3c14a829102da 0x170c3348485055e 0x19fc33d81830312) (w 0x12ec21b859b0b8a 0x124435882ac8313 0x11f4242845f0306 0x18f43f8813283cb)))) (q (q (q (w 0xe3c21a867f0cee 0x6f44b686bf03ca 0x14ac3a78291036e 0xca4271844b0a0a) (w 0x1dbc25d83ad0312 0x14140a184450202 0x169427185770896 0xefc0df85910652)) (q (w 0x6a428288c30242 0x2c0bf87430b4a 0x211c0d6400b8e66 0x1dca090c393098e) (w 0x1344476400b8016 0x1dac260827c8267 0xed40ae417f8ee2 0xfa42aa887d09ba))) (q (q (w 0x16743b8876b0eca 0x18542af817f09f2 0x57621b80290cfe 0x30c0bbc1770ec9) (w 0x99c4c687048313 0x62c3ae876903b6 0xca432985c30566 0x62421b815d0cfe)) (q (w 0x6cc3b7415d8052 0x62c159832b0ee2 0x19fc2e18a1f0c2a 0x12bc3b641a9886e) (w 0xa540d480b10982 0x15ea058c18b0382 0x2c43b541a985f2 0x8c24841ad8052))))) (q (q (q (q (w 0x21bc42781b91066 0x8e1338461095e 0x25520d4c5610351 0x6dc07f81b389fa) (w 0x6a43a7829100ba 0x1c3422080230762 0x30c05e80c90eca 0x62c23083cf072e)) (q (w 0xa43b78771095e 0x13da0f2c76b0047 0xbe40d4824d0882 0x5740f281ac83e3) (w 0x2c225845308aa 0x236c360853282bb 0x99c26084dd0236 0x13e42aa87710eca))) (q (q (w 0x1e9a08dc5a30b3e 0xca43b8817702d2 0x2c3b580290236 0xa540d341ad82ba) (w 0x4ec34f81b90d96 0x99c25a84610116 0x13e42c087710ede 0x62c01485a30b3e)) (q (w 0x7c40b4870c8117 0x1dc40c887a70582 0x18bc308862b0fe2 0x22c194818b0566) (w 0x1dac045c0290162 0x2c60ae800b035a 0x130407f81f10e9d 0x13e43b8876f0e1a)))) (q (q (q (w 0x5ac02f41918b46 0x1a0c1be848303de 0x10cc34a864b0c1a 0xca40c580bd0046) (w 0x1dc4260802904ce 0x30c0c880c30192 0x2c0ae80b10312 0xcc439040238ed6)) (q (w 0x19fc2e1818b0566 0xcc40b1837c80bf 0x17c3b4871904ce 0x1c7202fc67f0ca6) (w 0x76c37c40b19072 0x20e43d3871702d2 0x10dc225811b0652 0x40c014805f0162))) (q (q (w 0x8c005802900be 0x40c225808a8163 0x2c4014805f086e 0x6ca045c0230016) (w 0x1740db80ff037a 0x6a438d87130522 0x1c6422084c103b6 0x324054871d0e2e)) (q (w 0x2c011808b018e 0x38c0c340238052 0x8e01187328117 0x227c0bf8a050f99) (w 0x5a44608051086e 0x2a60c584c104ce 0x52c04e81390329 0x5c42898081044a)))))) (q (q (q (q (q (w 0x27c121828a813b 0x10a40418511014a 0x4c2041c171013a 0x1b9c10785290102) (w 0x10a41f4408182e2 0x94412285250146 0x15542c388db0102 0x5c404181670b42)) (q (w 0xfd4441408189ba 0x160423081a7052a 0x20c04085a10ede 0x15c37b80a90896) (w 0x2304194804b009a 0x1d941b781690f4e 0x62c260802904ce 0x32c1dc880480af))) (q (q (w 0x18440f7804b07ba 0x18ac317816f0efa 0xa443ec82b1071e 0x7426e82f90e9e) (w 0x200c09440818882 0xbe407b862d127a 0x5f2041c16f0882 0x62c02e81b71352)) (q (w 0x20e041874e80bb 0x1c34040876f00ba 0x99c260818b00ae 0xa443b876b0eca) (w 0x22f4403843880af 0x16e418d405d8736 0x15c02f80dc8103 0x15e01180290016)))) (q (q (q (w 0x6d4171860d10f9 0x99c0c9896d01da 0x20c02fc4c10052 0x1dac39087650e1a) (w 0x15c06180c710ee 0x1eea011c7330046 0x161c287820f045e 0xcbc195859f0b46)) (q (w 0x38c234821b0652 0x87a02bc02901ce 0x38c2f6868f1142 0x227c33f87a301ce) (w 0x161c1b44083886e 0xc6c2cf85a3045e 0x188402b82890652 0x99c041844b089a))) (q (q (w 0x270a02bc02902d2 0x167c310864b0652 0x112c226845906ee 0xa440c281bd0a9a) (w 0x24e4220874f0aee 0xa40bb870d0ede 0x15c3b284e908d2 0x15e011800b0ee2)) (q (w 0xa2407380e30435 0x143c1348180813b 0x8f429b40a38b42 0x19ec32986c513e2) (w 0x11f41c784390cfe 0x8bc05185550b12 0x113422b861f0a06 0x20c39089990896))))) (q (q (q (q (w 0xca4197832b0662 0x5a4019874f013a 0xa443b826708d2 0xdea04ec76509d2) (w 0x296325868f141a 0xddc21b82130871 0x283c1be40a98f46 0x13e429b40b186f6)) (q (w 0x119447a847f0a2a 0x6140e0876f0306 0x1b04058845908b6 0xa44054864b0d1e) (w 0x27438689390e9e 0x21dc3b2826709d2 0x8c234802900ae 0x1a405a800e80af))) (q (q (w 0x2760b7812700e6 0x2a633780f3001d 0x37c078811501ea 0xa442a88553013a) (w 0x1dbc3a78577036e 0x13a449c82650882 0x1d94386872102ee 0x8c06380c3016e)) (q (w 0x8341b640b180ae 0x55422a80950112 0x51c3d68097028a 0x1cc034800f026a) (w 0x1a60b78801024e 0x941d184650765 0x3c407a8115001e 0x2a2012c16f00d2)))) (q (q (q (w 0x37c07a8115036e 0x1564232809d0ede 0xd040a389e5054a 0x942cb859506aa) (w 0x4a2012c16f0e9e 0x9431688e7080a 0x11043a7829102de 0x1c3439084e91272)) (q (w 0x30c06380b10eca 0xa41b78057016e 0x23d2011c7330046 0x5840f4402583d6) (w 0x15e4dd81c71402 0x70a011c0230e85 0x7bc11c804f13fa 0x48430986c910fa))) (q (q (w 0x3243b5818b00be 0x99c20e84cd017a 0x4640f5405f8052 0x11140a188eb02de) (w 0x1c8448d84d311ea 0xdbc0bc876b00d3 0x1dc420e8085077e 0x1a402f40738052)) (q (w 0x107404283bf06de 0x1cc24380290ee2 0x1ce0b4888480d3 0x24c00a81410f59) (w 0xb841f481d9007e 0x168c0b3855708aa 0x924114850f0b3a 0xb042b082f901ee))))))))) (q (q (q (q (q (q (q (q (w 0x10e2044c70d02de 0x6ec0de866f06f2 0x24e1d68291036e 0x3dc04482491049) (w 0x24c044c74f05f2 0xeb4039870d02de 0x1334390876f0ed6 0xa40bc841d010a)) (q (w 0x6ec0de8388812b 0x22404bc0bd0522 0x1c843b7870d02de 0x1a404a80c300a6) (w 0x1dc4266841d010a 0x1dba029c7330052 0xeac1d681af092a 0x99c0b4807305ae))) (q (q (w 0x1654069880880d3 0x23c40a9848102de 0x1e8c21c80d9071e 0x23d428a892d0d82) (w 0x21dc01484d308ca 0x14ec1c8850280e7 0x22633486c50792 0x28c1bd85570691)) (q (w 0x19ec21b844b08b2 0x8a410880890c9e 0xbe407b8249104a 0xeb4049816f0e9e) (w 0x1a438680730ede 0x99c26681790ed6 0x21dc20e80850e42 0x5b44b240738052)))) (q (q (q (w 0x219a049c433089a 0x10d41418105009e 0x1b0c3d186670126 0x13e05e84cd0d82) (w 0x17e24388f500bd 0x6e4331800713f5 0x54025884910ce 0x25c0b7874f05f2)) (q (w 0x145402f876f075a 0x30c386804f0a72 0x2143908073016e 0x21dc2668267083a) (w 0xa8c16940078052 0x14a00ac269041e 0x2c3a18733000e 0x58c2df40078046))) (q (q (w 0x1c7a005c8390662 0xba4135404f853a 0x10e26c804280a7 0x5d202fc563118d) (w 0xc041ba407389b2 0x24e2668218810b 0xf52033c30100cd 0x138c3c7409589c2)) (q (w 0x2761a987be812f 0x28a054c39313e9 0x157c4a240a3904a 0xb8205ac7710163) (w 0x157c00781d501fa 0xbb404e8837053a 0x22442278082818f 0x1d94390801d0e1a))))) (q (q (q (q (w 0x2d4014836f018e 0x1dc2065c73305da 0xbb4058876b078a 0x205c22e40d3818e) (w 0x23d4227841d0a2a 0x1c84266826702c6 0x34c269812310ee 0xa40658733018e)) (q (w 0x112c44f40c7800e 0x3a41da8169119a 0x234c0bb87eb07d2 0x157c014877110ee) (w 0x32e1a9876509ba 0x1844437865f1425 0x100413d85e9072e 0x130413381691206))) (q (q (w 0xc1400e40d381d2 0x57c0658720803b 0x7438680e901a6 0xa43b5874f0eca) (w 0xe6413d40cb890e 0xbc4d489d5045a 0x1dfc24a827f035e 0x1e1420085e30756)) (q (w 0x1d9400e870d02d2 0x157c24380290e9e 0x1ccc065846509a6 0x34e02d89a28197) (w 0x15c40fa80f5011d 0x4bc48981251082 0xd4c0b280d50672 0x1bdc03185150e42)))) (q (q (q (w 0x24c29c83c30096 0x2c43b882670dd2 0x1b14069870d060a 0x19fc33d85ed0cd2) (w 0x1dac36684c70872 0xa43a780cb077e 0x1dc413383e680c7 0x12740d7888d037e)) (q (w 0x184440883ab092a 0x34c2f185e90efa 0x119426983bf0abe 0x6940ab81ea811f) (w 0x2c404e833902de 0x2482049c8f5060a 0x1a4c049872102c6 0x133428a892d0d92))) (q (q (w 0x2c43b8841d11ea 0x18c047870d060a 0x32c014836f0e9e 0x18e00380c70e66) (w 0x27c2047c4ef1281 0x17ac414865106ae 0x20dc04e8109001e 0x113c4cc8721140a)) (q (w 0x17417681690106 0x1760148267095e 0x108400780650ded 0x3bc22e80d7019e) (w 0x113c21b87a30d1e 0x1c34508844102c6 0xb043b5877100ba 0xbb42b0808f0e66)))))) (q (q (q (q (q (w 0x9a4414405d8052 0x20dc1a7809d001e 0x2b416f408385da 0xae40d180db04d2) (w 0x1584176885d0936 0x37c12340ad853a 0x2b419488130512 0x99c38681690106)) (q (w 0x23c02e87711272 0xa43b787330eca 0x23ca02ec56105da 0x23f43cc867703c2) (w 0xefc3b586cd0a12 0x1c32041c4bb075a 0xbb4477877100d2 0x68c00a40698ac2))) (q (q (w 0x1fec123881310ba 0x1740418069009e 0xbb42b0876f0e66 0x18c00380290582) (w 0xec41cd840e802b 0x100413d82cf0efe 0x240c0b485e50bc6 0x13e01480e9095e)) (q (w 0x168202ec8770f39 0x7a427c860d067e 0x244c0c185570276 0xc141a980d50672) (w 0xdf419980a480d3 0x19dc3d1865302b2 0x58c22784370cfe 0x17413380690e42)))) (q (q (q (w 0x13c3868441060a 0x6dc3b58461095e 0x2182027c7650052 0x5a444f815f0896) (w 0x42a034c77110ee 0x26a40f6807f00a2 0x17b43bf86110d2e 0x5a448185e30bd2)) (q (w 0x99c25a80e9036e 0x13c01480e900d2 0xd4c06a873080a3 0x1a4c13c86f680d3) (w 0x7a4007861300ca 0x27cc3988183019e 0x11fc1ef864c80cb 0x194194859506fa))) (q (q (w 0x1a43908163089e 0x153c25a826702e6 0xc14132811300ba 0x13a4028870d0882) (w 0xa40db8765009e 0x16c074812c809f 0x23bc2a7809680a3 0x494147809a80bb)) (q (w 0xd4c06a817b1226 0x22643904065860a 0x12c02c86f700ca 0x6dc20e88490376) (w 0x1743b884bb075a 0xa4028870d060a 0x1d3c02783bf0106 0x15a027c76f0e66))))) (q (q (q (q (w 0x1fc40ac86351352 0x19ec31e86150efa 0x11840db867f0cee 0x113c3e5871680a3) (w 0x1a4c49040578896 0x18c00a804e80b3 0x9141074015800e 0x15fa027c5470a7e)) (q (w 0x13a031c3050882 0x13e2aa842312fe 0x18e2d284ef00c5 0x27c2032c2f70e9d) (w 0xb741ab87bb04ba 0xacc441832b051e 0x227c226889508de 0x10e42f586510f9e))) (q (q (w 0x5a408485e50f46 0x7ec122809480d3 0x1a43b589d308ca 0x40e680df0e1a) (w 0x1d943a780030882 0x23ac05a82b50e86 0x157c26f80650162 0x16944df40698052)) (q (w 0x13d43a3408389e2 0x1bda04ac9bf0142 0xfa43f184130842 0x112c22a838f07a2) (w 0x149c051848502ce 0x53c105819b0a1e 0x25e27a898507ee 0x443d188190871)))) (q (q (q (w 0x227c00785e5089a 0x37c07d80fd0212 0xfdc1aa80968023 0xf6409f800a812f) (w 0x143c04b84850e42 0x1dac00883f70336 0x13d44c281690952 0x1d3c3b7870d0002)) (q (w 0x25443b87430eca 0x19404180690052 0x23425480468017 0x404014807708e6) (w 0x1dbc25480008023 0x600888770ed6 0x43b289390e9d 0x11a000c0690016))) (q (q (w 0x400a400b894e 0xa401987428003 0x1d943e0870c8023 0x12438640658abe) (w 0x105c39080498eca 0x5400087430022 0x2cc10740018052 0x1a605185550b0e)) (q (w 0x12c13481991275 0x334390844f020e 0x73414b82dd01be 0xa740b484a90ede) (w 0x4c3b8801f0ac2 0xa9c3b280830e9e 0x7e014800b0606 0x1d3c38685610f81))))))) (q (q (q (q (q (q (w 0x54000801f0eca 0x1c8422587ca803f 0x1f9c2a6815f113e 0xd4c417407790ee) (w 0x2754017815f0e42 0x2bc15d408d8606 0xa3c03d806b00ea 0x1dac1668343033e)) (q (w 0x1fc04684a90912 0x17b43bf869700ee 0x5a448184010bc6 0x7c160810101d2) (w 0xc0c3b282a70026 0x54014800b0002 0x1dc4254876a803f 0x1c343b78063010a))) (q (q (w 0x1d94009801f00ca 0x600a8001054e 0x1114014800b1309 0x4408083bf0e9e) (w 0x1dc425f80468023 0xc42032c029003f 0x12cc3b7800301f2 0x1dc43b5870d008e)) (q (w 0x194001c3bf0e9e 0x11a035c0290106 0x1942d28041095a 0x5400080110052) (w 0x1d6186870c80cb 0x3c0d08039040d 0x9406f80f501e2 0x1dbc20b872102de)))) (q (q (q (w 0x1c3402e87710966 0x11c03a87430ed6 0xb041df802906de 0x54000801100d6) (w 0x270449f401180ca 0xa4023801f095a 0x15f408e8444803f 0x67c101837303ee)) (q (w 0x1daa01cc3030686 0xefc01c8065803e 0x2c035c3030073 0x5400080110052) (w 0x1d94274876a8003 0xe3c13085a08023 0x43b940158896 0x11411f81d68003))) (q (q (w 0x1c32022c4d90086 0x403ac2ed0476 0xfa203bc3bf0046 0xf6a004c009008a) (w 0xf4c0218045007e 0x2621180090752 0x2fc06089b30e9d 0xaf427c87b6807f)) (q (w 0xe3c1d4802b01a2 0x17a446288be808b 0x12c3c0810d06b2 0xec42dc804507b6) (w 0x11841f582db0756 0x1dbc3b581b7095e 0x2401f874f0e66 0x234c3f583e90846))))) (q (q (q (q (w 0x169415380b706a6 0xa40b480c109de 0x2fc39040098172 0x1414467804e808b) (w 0x1fac00483e90d46 0x1694022835311a6 0xcd2004c70d09de 0x23c2b7804f86a6)) (q (w 0x7b4161837a80f7 0x1df430886510076 0x178c2f485eb0efe 0xf8a01dc0e9021a) (w 0x2364cc87c913ee 0xa6c070804d0075 0x5a406084c1011a 0xa401dc2670172))) (q (q (w 0x161c14f83a4809b 0x149413f820f001a 0x25fc08f83e907a6 0x2dc2b7846511ea) (w 0x1343b587eb0aea 0xd4c39987710ae6 0x243a783bf008a 0xb6c2a4866e801b)) (q (w 0x185401b408d81d2 0x1134300869710e6 0x11dc2dc807f0836 0x6dc25a808d0762) (w 0x134006876f006f 0x2e40b480c1077e 0x1dc43998267054e 0x3601480090e9e)))) (q (q (q (w 0x1ccc1df804d0ed5 0x1252026c74f0ee2 0x7a2046c3b903a6 0x12d4016c2cd005a) (w 0x3c046876f036e 0x1340d181a5041e 0xafc147829f0306 0x99c00687bf0572)) (q (w 0x1d3c07487330ee2 0x2405b804506a6 0x8c03b870d0052 0xf82004c3bf0002) (w 0x142c0d580210056 0x108c351859d057a 0x15dc1f4854d0aa6 0x169427788d30fd6))) (q (q (w 0x360228353016e 0xf8c408875900fd 0x2e4060829b045a 0x9fc0f385e28043) (w 0x1194010802f01ca 0xdc399876f1382 0x99c01d876b0022 0x343a787330ee2)) (q (w 0xa406081690172 0x1dc38682a7077e 0x41df80090046 0x1dbc0db82f08013) (w 0x1d3c39987650ed6 0x16940df8919007e 0x36153804506a6 0x17b421986970dc9)))))) (q (q (q (q (q (w 0x16c20e810d0392 0x1ccc3b28771099a 0x5a4006874f01d2 0x111403a870d0052) (w 0x260008009000e 0x2dc00380f7104d 0x242b082f90002 0x184c2108058801b)) (q (w 0x5bc0f686f70e42 0x4a4025807902b6 0xb2010c0df0256 0xce44898183051e) (w 0xc92011c30506a6 0x14421a839708ee 0xae25a81b708c2 0x1cc40c183291015))) (q (q (w 0x44132811303ee 0x58c227802b0ed6 0x8c39080c50176 0x99c0db84b50042) (w 0x1ccc3b8874f0ede 0xa422083bf016e 0x1c00e8063060a 0x4600680090002)) (q (w 0x12ec05481650439 0x1743b786cd0ed6 0x1d9418285a50162 0x1a04225852e8043) (w 0x27341a9816f00aa 0x2dc3b583c30e42 0x107415380290202 0x2122015c733099a)))) (q (q (q (w 0x1dbc02a83ad036e 0x40409e8093139a 0x1d3c07682a706de 0x1a4427f8088805b) (w 0x1174439886f087a 0x3140b1844f109e 0xac234802d0e42 0x1d3c18280a701da)) (q (w 0x1ccc13384cd083a 0x257404f402b8052 0x24407a85710a2a 0x1bdc09281510a72) (w 0xfa40b5804b0d82 0x1154173852f0b7a 0x1a040a2844b08a6 0x21040d7855b02de))) (q (q (w 0x594011876f1226 0x1c8400b83530672 0xa9c366876b0786 0x1d94266841d060a) (w 0x1ccc010877104ce 0x24c3b740178052 0xa41b78023036e 0x1ae428e40238e9e)) (q (w 0x269c131853906b6 0x18543be86c506f6 0x1a5c34686910ca6 0x2ec0b1844f08ba) (w 0x11a40118721018a 0x1334133802b002e 0x1d3c0108771083a 0xa405b87330eca))))) (q (q (q (q (w 0x44003800d054e 0x1e3b980010012 0x1d0a004c0eb0e85 0x36000870d0186) (w 0x40400080490011 0x46003800d077e 0x20c3b2801f0005 0xe014830d0202)) (q (w 0x194023805d0361 0x1d9401481010082 0xa341004017861a 0x149420581a100da) (w 0x9c0598411001e 0x23d415a811701e2 0x1dbc012823708ca 0x11c27584b302de))) (q (q (w 0x169443b800900ca 0xc1608765002e 0x341868001016e 0x44014836f000e) (w 0x1c3411d874e8007 0xc0c03d8254801b 0x1c0018001016e 0x1dac254876e8023)) (q (w 0xafc007819f039e 0xd4c04e80130eee 0x405b83350ee2 0x1c0018303054e) (w 0xd0c1d1895a8027 0x4a00bc2c50d76 0x1c014800b0022 0xc0c01c80118eca)))) (q (q (q (w 0x192009c0070006 0xc0c008801309d6 0x9da008c0070006 0xf040ce83b713d6) (w 0x1f404287b30256 0x1d941818441003a 0x405b80070016 0x1ac00880290006)) (q (w 0x1c00580070006 0xf92000c7730052 0x5421b40039026 0x1e8c00284a70fde) (w 0x1e000856b0daa 0x2e39984b90edd 0x4600082410009 0xfa40b380090fdd))) (q (q (w 0x133c3b28073023e 0x89c23e838f0e66 0x400284a713ca 0x4e282813308ca) (w 0x15342c2807307d1 0x141449b85a0802b 0x4c113854d003b 0x11f41c7813313ca)) (q (w 0x129c008850508ca 0x52009c001000a 0xd4c3b2801d023e 0x113c3998721099e) (w 0x15ac36a87a3086a 0x119423e838f0026 0x14140008005094e 0x4002800b0022)))))))) (q (q (q (q (w 0x153c2ad82de8017 0xeac4ef86748023 0x7442e084a3049e 0x119400284a70ac6) (w 0x1400582588027 0x2dc0a6400b8002 0x3c1c781350872 0x115404384070742)) (q (w 0xf2007c50b084e 0x72c285800f02ce 0x19e439080df104a 0x1d0c1d583b903c6) (w 0x1a7402f849f0dae 0x1b543d18005094e 0x7342b180010ad6 0x30c481400f8016))) (q (q (w 0xaac0e5870d01be 0x65c2d04015839a 0x54285835502ce 0x129c01481370e86) (w 0x1d0c0058001000a 0x400286d70086 0x3c2aa800b039a 0x42b586df0bda)) (q (w 0xa1c215806e801f 0x8c441d816b0dee 0x2ac41181af1342 0x1c342dc816f00fa) (w 0x2405e80c9031e 0xa640c682910066 0x1dac36b87430e9e 0x18f40ee8005094e)))) (q (q (q (w 0xa42b586df0b86 0x3c243800b0002 0x72c4f0869c8013 0x3e00284a7039a) (w 0x2400ac24b0ed5 0x2492004c001000a 0x77c1568627144a 0x1b543a785c30522)) (q (w 0x15ac3f7800f0dbe 0x60c0598469090e 0x141423e838f0266 0x14253800b08ca) (w 0x3e00487430002 0x1c3403481c50555 0x10d4061844b0e42 0x2cc23e838f0fde))) (q (q (w 0x2c2828005094e 0x15ac36a87a303c6 0xf1c045401f8002 0x43c08483290062) (w 0x30c0b487ef000e 0x17b436a8469000a 0x4014856b0dbe 0x3dc17a8010800f)) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,120),(1,828761848916811924),(2,991336),(3,129757740441625),(4,16175104180),(5,168),(6,828761847439474709),(7,16175128756),(8,1022421581300048025),(9,69823915520293542309494905),(10,126459139006569),(11,70126147051758943426912404),(13,8458012414493666720361010245566470),(14,9224457530271670935620),(15,1085493419445772341),(20,64),(39,103915996774421),(41,1040432131384615062),(43,9445858975609443295304),(48,8702000573723570721588716492759060),(51,1085493416425758873),(64,19647295310230786880356356),(66,1031434827734524057),(76,1080962876816883733),(89,1044961022799356073),(136,8892235968219517862033),(164,1697887298773000212),(198,207261633257479),(239,1842179509227790357),(241,8120606749),(251,77682044230915607592468628),(253,8855477612800871088297),(260,1040457421158785193),(271,12987016752242811256836),(277,299611715456781768225842192404),(278,3763460089243790000132),(281,1031427681043259561),(282,1085493417432424617),(308,12819292332),(313,6752323575429251391542),(332,544991083940454420),(364,871613161145075816903024762905),(373,1040457421158686884),(395,103375702624083789855506452),(397,1819489987679658030),(400,1085493419445657764),(406,1085493417432391844),(410,10470227989),(414,6789217066326523355284),(417,8560320675683117637768),(430,10330487447245501399045),(508,1112516666678870180),(621,8892371076208741654664),(732,222652312633348),(737,3547445),(758,3547417),(787,224307217989731),(798,3547447),(811,30225949719762040749342724),(825,27381424186),(828,8120746006),(841,3514721),(855,1022418282630906004),(872,131956697145449),(875,125357748330601),(954,8855473083358559150134),(958,3383639),(977,3416405),(983,1387138925356941332),(993,544965795038658580),(1015,8120729620),(1032,188021186420761),(1033,12685058222),(1036,450401749011308548),(1037,1031424932129874068),(1042,12685000861),(1071,140752253845691),(1106,3088665),(1111,9445723861023552995476),(1116,11437445232199360462895),(1158,8449455562006065258644),(1166,8560320698774136848516),(1170,1878068121399910453),(1205,1040457421293019305),(1207,1080990362527146057),(1213,70124745022643199228035236),(1228,3342429),(1246,6247229764068414440926157362839558),(1257,1071983720276615337),(1283,13221437460),(1284,1540261310808268807),(1291,15090976939993500631044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s801348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8d4412838f0039 0x44134836b0e42 0x7c2aa80070e1a 0x4005850503c6) (w 0x77c4cc40078012 0x1e8c3f784350e9e 0x46000856b0daa 0xab405e80c90101)) (q (w 0xa443e1818d1172 0x170c31e876f0e9e 0xe3c19681830dbe 0x24005856b0022) (w 0x1c0008029001e 0x229408440078e86 0xb0413940098ad6 0x1c340068008801f))) (q (q (w 0x44437b816b001e 0x14c0e680df0dae 0x2600a82e90582 0x1c8426d80d50679) (w 0x1c34227830100fa 0x1e8c3be8061086e 0x1b4c36e863d0bda 0x1d3c2b586df0daa)) (q (w 0x240ee80050dae 0x14014800b000e 0x2824116400d8002 0x5a40748811021a) (w 0x1b7c2f680b90182 0x3e2b586d30efa 0xc0403e84db0005 0x1d3c261800f0e1a)))) (q (q (q (w 0x1c004876b0dae 0x400280290016 0xe00680b7090e 0x3c1f684ab0cad) (w 0xb64086845d006a 0x2e40b480e91022 0x1df436f85ed000a 0x6436e86930da6)) (q (w 0x1b543d18437086a 0xc00a40098ad6 0x1fba001c001000a 0x19c00e8353066a) (w 0xc842aa832d071e 0xc0038001033e 0x217c10740038016 0x1b4400240079026))) (q (q (w 0x6a006c0010006 0x15ac14c86d5031a 0xb9412781fa8023 0x564e981cd0ac6) (w 0x5414782b10e85 0x37c2e182eb0306 0x1fbc33c86df071e 0xeac00080030ad6)) (q (w 0x56006800b12d6 0x143b784b10ee1 0xc5c0b4822a8033 0x1df436f85ed0e0e) (w 0x1e8c21b83f10da6 0x6e3f7856b0daa 0x1c2440c816906b9 0x544b7801b0962))))) (q (q (q (q (w 0x342348003000a 0x10dc1f886df0bda 0x1fbc2b586d50f46 0x87a00ac0010052) (w 0x1c340b480e70182 0x25ac1d58679014e 0x1b74349800d0016 0x26400080290ad6)) (q (w 0x30c383401d8006 0x264258801d0e7a 0xc0008005002a 0x1cfc258873c802b) (w 0x2cc00981fa803b 0x400284a708ca 0x2c17a800d0006 0x400180150032))) (q (q (w 0x170c3d7874e8027 0xbac0c1856b0dbe 0x43f7838f0016 0x560098743001a) (w 0x66102832b1379 0x77c31389250ce6 0x2f43a78291031a 0x34234800b03ba)) (q (w 0x15ac36a86df0b86 0x121c00080290026 0x249200ac743002a 0x60c240867308be) (w 0xc6c21a82ad071e 0x1425388b91332 0x11a414880190f46 0x4405e80c90b72)))) (q (q (q (w 0x189c3398924803f 0x2f40ef8019003e 0x170c31e84690022 0xa440c686d50dbe) (w 0x25bc00e87750ad6 0xa40028013002a 0xc00581dd0002 0x281c1044011801a)) (q (w 0x2c00680110002 0x7144bd82dc8027 0xfe42ca8599000e 0xba414e819f090a) (w 0x129c503823306a2 0x14008800d0016 0x21438440078002 0x2c0ee87610292))) (q (q (w 0x56008800d0006 0x12c43af80850035 0x1c3ba856b002a 0x14014801312de) (w 0x4423480030002 0x22ba003c00b001a 0xdbc2b285ab009e 0x1e8c21a844b033e)) (q (w 0x15ac104838f0daa 0xc008800d016e 0x1c00080290016 0x5c2c780568027) (w 0x4c180890d03ee 0x1e8c21a87710992 0x2dc001856b0daa 0x129c232847f000e)))))) (q (q (w 0xe3c0cf8001000a 0x34008800b0412 0x30450b89988027 0x1db438480090172) (w 0x12c400787068013 0x26002896f0012 0x1abc00b80711239 0x1df400483010686)) (q (w 0x4c3ba856b0da6 0xa400380b71036 0xc0008005094e 0x2c0068011033e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h112 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3980 u15 15) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u126 := (R (R (R Z4167 u62 62) u63 63) u127 127)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1041,(R u101 Z1938 101),Z3495⟩,⟨Z287,Z1224,(R Z2591 u122 122),Z3716⟩,⟨Z565,Z1434,(R (R Z2777 u53 53) u62 62),Z3925⟩,⟨(R Z829 u112 112),Z1647,Z3105,(R Z829 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R u48 Z2031 48),Z3531⟩,⟨Z402,(R u121 Z1271 121),Z2643,Z3776⟩,⟨Z610,(R u85 Z1482 85),Z2839,(R (R Z3960 u63 63) u127 127)⟩,⟨Z925,Z1751,(R u126 (R Z3209 u122 122) 126),Z925⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),Z2269,Z3608⟩,⟨(R u42 Z474 42),Z1341,Z2660,Z3827⟩,⟨Z704,(R u126 Z1536 126),Z2907,Z4047⟩,⟨(R Z959 u17 17),Z1822,Z3337,(R Z959 u17 17)⟩⟩,⟨⟨Z164,Z1194,(R u57 Z2490 57),Z3651⟩,⟨Z515,Z1391,Z2683,Z3866⟩,⟨(R u48 Z792 48),(R u79 Z1582 79),(R u121 Z3029 121),Z4110⟩,⟨Z992,Z1870,Z3427,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),Z3505⟩,⟨(R Z296 u69 69),Z1229,Z2604,Z3724⟩,⟨(R (R Z588 u28 28) u44 44),Z1438,(R u126 Z2793 126),Z3936⟩,⟨Z897,Z1656,(R u126 Z3186 126),Z897⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),Z2050,Z3560⟩,⟨(R u1 Z414 1),Z1296,Z2648,Z3784⟩,⟨Z614,Z1500,(R (R Z2856 u117 117) u127 127),Z4022⟩,⟨(R Z931 u81 81),(R (R Z1763 u97 97) u106 106),(R u126 Z3305 126),(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R Z2325 u111 111),Z3614⟩,⟨(R u42 Z479 42),(R (R Z1363 u28 28) u59 59),Z2664,Z3831⟩,⟨Z720,Z1540,(R u57 Z2927 57),Z4057⟩,⟨Z969,(R Z1839 u44 44),Z3359,Z969⟩⟩,⟨⟨Z176,Z1201,Z2541,Z3656⟩,⟨(R u43 Z522 43),Z1422,Z2687,Z3871⟩,⟨(R u48 Z796 48),(R u79 Z1591 79),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4144⟩,⟨(R Z1011 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3436,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨Z35,Z1076,(R u101 Z2000 101),Z3512⟩,⟨(R u79 Z335 79),(R u57 Z1239 57),(R Z2618 u59 59),Z3761⟩,⟨Z595,Z1445,(R u126 Z2799 126),Z3944⟩,⟨Z903,(R u42 Z1723 42),(R u126 Z3194 126),Z903⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),(R (R (R Z2112 u97 97) u106 106) u107 107),Z3569⟩,⟨(R u65 Z441 65),(R (R Z1312 u28 28) u58 58),Z2652,Z3792⟩,⟨(R (R (R Z642 u5 5) u15 15) u45 45),Z1512,(R Z2880 u64 64),Z4031⟩,⟨Z941,(R u43 Z1785 43),Z3319,Z941⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u42 Z2347 42),Z3618⟩,⟨Z491,(R Z1367 u59 59),Z2674,Z3854⟩,⟨(R u79 Z751 79),(R u126 Z1544 126),(R u121 Z2937 121),Z4067⟩,⟨Z980,Z1846,Z3403,Z980⟩⟩,⟨⟨Z181,Z1214,Z2560,Z3666⟩,⟨(R u79 Z539 79),Z1426,Z2691,Z3896⟩,⟨(R u79 Z805 79),Z1609,Z3095,(R (R Z4164 u63 63) u127 127)⟩,⟨Z1020,(R u37 Z1910 37),Z3446,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1081 21),Z2023,Z3521⟩,⟨Z376,(R u57 Z1251 57),Z2636,Z3767⟩,⟨Z601,(R u21 Z1461 21),(R (R (R Z2827 u39 39) u53 53) u63 63),Z3953⟩,⟨Z920,(R u42 Z1730 42),(R u126 Z3204 126),Z920⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3577⟩,⟨(R u42 Z463 42),(R Z1337 u122 122),Z2656,Z3820⟩,⟨(R u79 Z648 79),Z1529,(R Z2884 u64 64),Z4038⟩,⟨Z946,Z1801,Z3325,Z946⟩⟩,⟨⟨Z160,Z1188,(R u48 (R u47 Z2439 47) 48),Z3635⟩,⟨Z502,Z1384,Z2679,Z3861⟩,⟨(R (R u79 Z775 79) u111 111),Z1554,(R u121 Z2942 121),Z4076⟩,⟨(R Z985 u81 81),Z1859,Z3415,(R Z985 u81 81)⟩⟩,⟨⟨Z185,Z1219,(R Z2567 u58 58),Z3708⟩,⟨Z546,Z1430,Z2753,Z3918⟩,⟨(R u79 Z811 79),(R (R Z1629 u28 28) u64 64),(R Z3100 u122 122),(R u79 Z811 79)⟩,⟨Z1037,(R u101 Z1932 101),Z3488,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u101 Z1939 101),Z3496⟩,⟨Z288,Z1225,(R Z2592 u122 122),Z3718⟩,⟨Z566,Z1435,(R (R Z2778 u53 53) u62 62),Z3928⟩,⟨Z883,Z1653,(R (R (R (R Z3129 u45 45) u53 53) u62 62) u63 63),Z883⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1104 85),Z2043,Z3545⟩,⟨Z404,(R u121 Z1274 121),Z2644,Z3780⟩,⟨Z611,(R u85 Z1487 85),Z2842,Z4017⟩,⟨Z927,Z1754,(R u126 (R Z3210 u122 122) 126),Z927⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1158 85),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3610⟩,⟨(R u42 Z475 42),Z1352,Z2661,Z3828⟩,⟨Z710,Z1537,Z2908,(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z962 u17 17),Z1825,Z3339,(R Z962 u17 17)⟩⟩,⟨⟨Z165,Z1195,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3652⟩,⟨(R u43 Z516 43),Z1392,Z2684,Z3867⟩,⟨(R u48 Z793 48),Z1584,(R u121 Z3040 121),Z4111⟩,⟨Z993,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3432,Z993⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u101 Z1987 101),Z3508⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),Z1230,Z2610,Z3756⟩,⟨(R (R Z589 u28 28) u44 44),Z1439,(R u126 Z2794 126),Z3937⟩,⟨Z898,Z1657,(R u126 Z3187 126),Z898⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2056,Z3563⟩,⟨(R Z429 u41 41),Z1305,Z2649,Z3786⟩,⟨Z615,Z1501,Z2859,Z4026⟩,⟨(R Z932 u81 81),Z1765,(R (R Z3315 u112 112) u127 127),(R Z932 u81 81)⟩⟩,⟨⟨Z141,(R u85 Z1168 85),Z2329,Z3615⟩,⟨Z480,(R (R Z1364 u28 28) u59 59),Z2665,Z3833⟩,⟨Z721,(R u126 Z1541 126),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4058⟩,⟨Z970,(R Z1842 u44 44),Z3384,Z970⟩⟩,⟨⟨Z177,Z1202,Z2547,Z3658⟩,⟨(R u43 Z528 43),Z1423,Z2688,Z3872⟩,⟨(R u48 Z797 48),(R u79 Z1596 79),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4147 u63 63) u127 127)⟩,⟨(R Z1013 u28 28),Z1905,Z3437,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1077 21),(R Z2009 u111 111),Z3514⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),(R Z2619 u59 59),Z3762⟩,⟨Z598,(R u21 Z1449 21),(R Z2802 u117 117),Z3945⟩,⟨(R Z906 u17 17),(R u42 Z1726 42),(R u126 Z3198 126),(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),(R u42 Z2135 42),Z3570⟩,⟨(R u65 Z447 65),(R (R Z1314 u28 28) u58 58),Z2653,Z3810⟩,⟨(R (R (R Z644 u5 5) u15 15) u45 45),Z1514,(R Z2881 u64 64),(R (R Z4033 u63 63) u127 127)⟩,⟨Z943,(R (R Z1788 u33 33) u39 39),Z3321,Z943⟩⟩,⟨⟨Z156,Z1180,(R u126 Z2365 126),Z3619⟩,⟨Z496,Z1372,Z2675,Z3858⟩,⟨(R (R u79 Z772 79) u111 111),(R u126 Z1545 126),(R u121 Z2938 121),Z4071⟩,⟨Z981,Z1849,Z3408,Z981⟩⟩,⟨⟨Z182,Z1215,(R Z2562 u58 58),Z3668⟩,⟨Z541,Z1427,Z2692,Z3910⟩,⟨(R u79 Z806 79),Z1614,Z3097,(R (R Z4166 u63 63) u127 127)⟩,⟨Z1021,(R u37 Z1911 37),Z3449,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1083 21),(R u48 Z2025 48),Z3522⟩,⟨Z393,(R Z1256 u17 17),Z2639,Z3773⟩,⟨Z604,(R u21 Z1462 21),(R (R (R Z2830 u39 39) u53 53) u63 63),Z3954⟩,⟨Z922,(R u42 Z1732 42),(R u126 (R Z3205 u122 122) 126),Z922⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3578⟩,⟨(R u42 Z466 42),(R Z1338 u122 122),Z2657,Z3823⟩,⟨Z651,(R u126 Z1530 126),(R Z2885 u64 64),Z4042⟩,⟨Z954,(R (R Z1813 u97 97) u107 107),Z3327,Z954⟩⟩,⟨⟨Z161,Z1189,(R u48 (R u47 Z2444 47) 48),Z3641⟩,⟨(R Z507 u106 106),Z1388,Z2680,Z3862⟩,⟨Z777,Z1558,(R u121 Z2943 121),(R (R Z4078 u63 63) u127 127)⟩,⟨(R Z988 u81 81),Z1867,Z3417,(R Z988 u81 81)⟩⟩,⟨⟨Z186,Z1221,Z2580,Z3712⟩,⟨(R u79 Z550 79),Z1431,Z2765,Z3922⟩,⟨Z814,(R (R Z1631 u28 28) u64 64),(R Z3101 u122 122),Z814⟩,⟨Z1038,(R u101 Z1933 101),Z3489,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1046 21),(R u101 Z1940 101),Z3500⟩,⟨Z290,Z1226,(R Z2593 u122 122),Z3721⟩,⟨Z567,Z1436,(R u126 Z2790 126),Z3932⟩,⟨Z894,Z1654,(R u126 (R u121 Z3137 121) 126),Z894⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),Z2044,Z3546⟩,⟨Z405,(R Z1282 u81 81),Z2645,Z3782⟩,⟨Z612,(R u85 Z1488 85),Z2851,Z4018⟩,⟨Z929,(R (R Z1759 u97 97) u106 106),(R u126 Z3301 126),Z929⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3612⟩,⟨(R u42 Z477 42),Z1355,Z2662,Z3829⟩,⟨Z718,Z1538,Z2910,Z4050⟩,⟨Z967,Z1831,Z3341,Z967⟩⟩,⟨⟨Z172,Z1197,(R u121 Z2516 121),Z3653⟩,⟨Z520,Z1393,Z2685,Z3868⟩,⟨Z794,(R u79 Z1585 79),Z3052,(R (R Z4113 u63 63) u127 127)⟩,⟨Z1005,(R u101 Z1889 101),Z3433,Z1005⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R u101 Z1996 101),Z3509⟩,⟨(R u79 Z331 79),Z1232,(R Z2615 u59 59),Z3758⟩,⟨(R (R Z590 u28 28) u44 44),Z1440,(R u126 Z2796 126),(R (R Z3939 u63 63) u127 127)⟩,⟨Z899,Z1658,(R u126 Z3188 126),Z899⟩⟩,⟨⟨Z87,(R u85 Z1110 85),(R Z2059 u112 112),Z3564⟩,⟨(R u65 Z434 65),(R (R Z1310 u28 28) u58 58),Z2650,Z3789⟩,⟨Z616,Z1503,Z2862,Z4027⟩,⟨(R Z934 u81 81),(R u43 Z1773 43),Z3317,(R Z934 u81 81)⟩⟩,⟨⟨Z149,(R u85 Z1169 85),(R u48 (R u42 Z2340 42) 48),Z3616⟩,⟨Z486,(R (R Z1365 u28 28) u59 59),Z2666,Z3835⟩,⟨Z722,(R u126 Z1542 126),(R u121 Z2935 121),Z4061⟩,⟨Z971,(R Z1843 u44 44),Z3399,Z971⟩⟩,⟨⟨Z178,Z1206,Z2551,Z3661⟩,⟨(R u43 Z532 43),Z1424,Z2689,Z3875⟩,⟨(R Z798 u15 15),(R Z1601 u127 127),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4150⟩,⟨(R Z1014 u28 28),(R u37 Z1906 37),Z3439,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1078 21),Z2011,Z3515⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),Z2630,Z3763⟩,⟨Z599,(R u21 Z1456 21),Z2806,Z3946⟩,⟨(R Z907 u17 17),(R u42 Z1727 42),(R u126 Z3199 126),(R Z907 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3572⟩,⟨Z455,Z1331,Z2654,Z3813⟩,⟨(R u79 Z645 79),(R Z1525 u62 62),Z2882,Z4034⟩,⟨Z944,Z1797,Z3322,Z944⟩⟩,⟨⟨Z157,Z1182,(R u126 Z2375 126),Z3620⟩,⟨Z497,Z1378,Z2677,Z3859⟩,⟨(R (R u79 Z773 79) u111 111),(R u126 Z1546 126),(R u121 Z2939 121),Z4072⟩,⟨Z982,Z1853,Z3410,Z982⟩⟩,⟨⟨Z183,Z1216,(R Z2563 u58 58),Z3670⟩,⟨(R u79 Z543 79),Z1428,Z2693,Z3914⟩,⟨(R u79 Z808 79),Z1620,Z3098,(R u79 Z808 79)⟩,⟨Z1023,(R u37 Z1912 37),Z3458,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1085 21),(R u48 Z2028 48),Z3524⟩,⟨Z400,(R u121 Z1265 121),Z2641,Z3774⟩,⟨Z606,(R u21 Z1467 21),(R (R (R Z2832 u39 39) u53 53) u63 63),Z3957⟩,⟨Z923,(R Z1735 u33 33),(R u126 (R Z3206 u122 122) 126),Z923⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R u47 (R u43 Z2188 43) 47),Z3579⟩,⟨(R u42 Z469 42),(R Z1339 u122 122),Z2658,Z3824⟩,⟨Z671,Z1532,Z2898,Z4043⟩,⟨Z956,(R (R Z1817 u97 97) u107 107),Z3328,Z956⟩⟩,⟨⟨Z162,Z1191,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3644⟩,⟨(R Z508 u106 106),Z1389,Z2681,Z3863⟩,⟨Z788,(R (R Z1577 u15 15) u63 63),(R (R u121 Z2945 121) u122 122),Z4106⟩,⟨Z989,Z1868,Z3420,Z989⟩⟩,⟨⟨Z187,Z1222,(R Z2588 u122 122),Z3713⟩,⟨(R u79 Z555 79),Z1432,Z2766,Z3923⟩,⟨Z815,(R (R Z1632 u28 28) u64 64),(R Z3102 u122 122),Z815⟩,⟨Z1039,(R u101 Z1936 101),Z3491,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1050 21),Z1957,Z3501⟩,⟨Z293,Z1227,Z2594,Z3722⟩,⟨(R Z587 u44 44),Z1437,Z2792,Z3933⟩,⟨Z896,Z1655,(R u126 (R u121 Z3138 121) 126),Z896⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),Z2049,Z3557⟩,⟨(R u1 Z408 1),Z1288,Z2647,Z3783⟩,⟨Z613,Z1496,(R (R Z2854 u117 117) u127 127),Z4019⟩,⟨(R Z930 u81 81),(R (R Z1760 u97 97) u106 106),(R u126 Z3303 126),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R u101 Z2320 101),Z3613⟩,⟨(R u42 Z478 42),Z1358,Z2663,Z3830⟩,⟨Z719,(R u126 Z1539 126),Z2911,Z4053⟩,⟨Z968,Z1834,Z3351,Z968⟩⟩,⟨⟨Z175,Z1200,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3654⟩,⟨(R u43 Z521 43),Z1421,Z2686,Z3870⟩,⟨(R u48 Z795 48),(R u79 Z1587 79),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4141⟩,⟨(R Z1010 u28 28),(R u101 Z1895 101),Z3434,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z3510⟩,⟨(R u79 Z334 79),Z1235,(R Z2616 u59 59),Z3759⟩,⟨(R (R Z591 u28 28) u44 44),Z1441,(R u126 Z2797 126),Z3943⟩,⟨Z901,Z1712,(R u126 Z3193 126),Z901⟩⟩,⟨⟨Z88,Z1129,(R u121 Z2109 121),Z3568⟩,⟨(R u65 Z437 65),(R (R Z1311 u28 28) u58 58),Z2651,Z3791⟩,⟨Z617,Z1511,Z2863,Z4030⟩,⟨Z936,(R u43 Z1774 43),Z3318,Z936⟩⟩,⟨⟨Z151,(R u85 Z1170 85),(R u48 (R u42 Z2342 42) 48),Z3617⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),Z2667,Z3841⟩,⟨Z723,Z1543,(R u121 Z2936 121),(R (R Z4064 u63 63) u127 127)⟩,⟨Z972,(R Z1844 u44 44),Z3401,Z972⟩⟩,⟨⟨Z180,Z1213,Z2557,Z3665⟩,⟨(R Z533 u15 15),Z1425,Z2690,Z3881⟩,⟨(R u79 Z804 79),Z1606,Z3088,(R (R Z4153 u63 63) u127 127)⟩,⟨(R Z1015 u28 28),(R u37 Z1907 37),Z3441,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1080 21),(R u48 Z2022 48),Z3517⟩,⟨(R Z349 u69 69),(R u57 Z1248 57),Z2632,Z3764⟩,⟨Z600,(R u21 Z1458 21),Z2813,Z3949⟩,⟨(R Z908 u17 17),(R u42 Z1729 42),(R u126 Z3200 126),(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3574⟩,⟨Z459,(R Z1336 u122 122),Z2655,Z3816⟩,⟨(R u79 Z647 79),Z1527,(R Z2883 u64 64),Z4035⟩,⟨Z945,Z1798,Z3323,Z945⟩⟩,⟨⟨Z158,Z1187,(R u48 (R u47 Z2437 47) 48),Z3632⟩,⟨Z499,Z1381,Z2678,Z3860⟩,⟨(R (R u79 Z774 79) u111 111),Z1553,(R u121 Z2941 121),Z4075⟩,⟨(R Z983 u81 81),Z1855,Z3412,(R Z983 u81 81)⟩⟩,⟨⟨Z184,Z1217,(R Z2565 u58 58),Z3707⟩,⟨(R u79 Z544 79),Z1429,Z2696,(R (R Z3917 u63 63) u127 127)⟩,⟨(R u79 Z809 79),(R (R Z1628 u28 28) u64 64),(R Z3099 u122 122),(R u79 Z809 79)⟩,⟨Z1036,(R u37 Z1913 37),Z3469,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1102,Z2030,Z3525⟩,⟨Z401,(R u121 Z1268 121),Z2642,Z3775⟩,⟨Z609,(R u85 Z1475 85),Z2838,Z3958⟩,⟨Z924,Z1750,(R u126 (R Z3207 u122 122) 126),Z924⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3604⟩,⟨(R u42 Z472 42),(R Z1340 u122 122),Z2659,Z3825⟩,⟨Z695,(R u126 Z1533 126),Z2906,Z4046⟩,⟨(R Z957 u17 17),Z1818,Z3331,(R Z957 u17 17)⟩⟩,⟨⟨Z163,Z1193,Z2488,Z3645⟩,⟨Z512,Z1390,Z2682,Z3864⟩,⟨(R u48 Z790 48),Z1580,(R u121 Z3027 121),Z4107⟩,⟨Z990,Z1869,Z3425,Z990⟩⟩,⟨⟨Z284,Z1223,(R Z2589 u122 122),Z3715⟩,⟨(R Z562 u107 107),Z1433,Z2769,Z3924⟩,⟨Z820,Z1645,(R Z3104 u122 122),Z820⟩,⟨Z1040,(R u101 Z1937 101),Z3493,Z1040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
