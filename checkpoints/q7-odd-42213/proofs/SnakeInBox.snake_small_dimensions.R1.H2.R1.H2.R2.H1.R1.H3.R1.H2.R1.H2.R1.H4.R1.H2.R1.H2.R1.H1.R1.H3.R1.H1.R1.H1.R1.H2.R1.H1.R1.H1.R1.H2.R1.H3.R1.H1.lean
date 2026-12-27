import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 11745435815) (lf 1794255) (lf 68726792233005)) (node (node (lf 927828394321764486) (lf 98966515908636) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452239) (lf 14698586323) (lf 1728691)) (node (node (lf 5972893705) (lf 125356405981236) (lf 5972893705) (lf 5972893705)) (lf 12685107355) (lf 123709890863261) (lf 1153060608667254972)) (node (node (lf 18144022470681) (lf 139653278580836) (lf 18144022470681) (lf 18144022470681)) (lf 106115691421857) (lf 15504023779) (lf 3440925))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 15906513101) (lf 13503584176538449985582)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 103367511432038939215151174) (lf 16712130791)) (node (node (lf 102815008792731) (lf 136352327729216) (lf 102815008792731) (lf 102815008792731)) (lf 68723570745373) (lf 69825498701903) (lf 9408965512754617893054)) (node (lf 53330676293657) (lf 581699) (lf 61029942616135) (lf 3227961))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 14966989007) (lf 17248919785)) (node (node (lf 99516339626131) (lf 548899) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 66526426882073) (lf 17181909238)) (node (node (lf 85835946946058649289785356) (lf 16912449603) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905971869) (lf 140202699612375) (lf 17249067257)) (node (lf 123708011454621) (lf 56630687948871) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 123709085573265) (lf 974899)) (node (node (lf 118207768879251) (lf 14228455464) (lf 118207768879251) (lf 118207768879251)) (lf 1107989973884518550) (lf 53332555816989) (lf 70926889492573)) (node (node (lf 86441664234464075638292494) (lf 14362173526) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12953575583) (lf 106390194929471084095537184) (lf 3227907)) (node (lf 55528088969221) (lf 13356277897) (lf 136904835899561) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 1187857) (lf 14228357148) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 14698569875) (lf 8121131061)) (node (node (lf 88520954912905) (lf 136351522422836) (lf 88520954912905) (lf 88520954912905)) (lf 9224227824150620029082) (lf 139103053717661) (lf 115457138711704186634747966)) (node (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744801) (lf 107598678076773038304280612) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 128104984289447) (lf 15906611405) (lf 17114718415)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 103367511432038939215052822) (lf 17114783959)) (node (node (lf 120409073885339) (lf 1736899) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 69825364451359) (lf 70927023841345)) (node (lf 106113677910173) (lf 1630403) (lf 108203214782563297027211302) (lf 3375425))) (node (node (node (lf 11342520455) (lf 98965710602256) (lf 11342520455) (lf 11342520455)) (lf 1925295) (lf 13893165199) (lf 17248886993)) (node (node (lf 117108525703317) (lf 15033172003) (lf 117108525703317) (lf 117108525703317)) (lf 99517749035156) (lf 104576584825608357357961242) (lf 8523849851)) (node (node (lf 121506840682651) (lf 14363033686) (lf 121506840682651) (lf 121506840682651)) (lf 9298010295745849426076) (lf 122609976598687) (lf 141304358772929)) (node (lf 123708011454609) (lf 14430101703) (lf 15638257893) (lf 3211601))) (node (node (node (lf 17043571204103) (lf 117657945423896) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488437388) (lf 14027432081) (lf 811091)) (node (node (lf 10268893319) (lf 126455112319016) (lf 10268893319) (lf 10268893319)) (lf 3557105689) (lf 68725987057693) (lf 114852675792889672658288700)) (node (node (lf 105014166282395) (lf 139652339056726) (lf 105014166282395) (lf 105014166282395)) (lf 140200686117023) (lf 123710025212113) (lf 3375365)) (node (lf 88253503491431971867082756) (lf 127557309087940) (lf 16712016041) (lf 3539297)))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 15503515783) (lf 7315529805) (lf 15906480301)) (node (node (lf 114909770817673) (lf 126454307012636) (lf 114909770817673) (lf 114909770817673)) (lf 97318524493969) (lf 121510330671253) (lf 2023543)) (node (node (lf 84122707067016) (lf 13087801408) (lf 84122707067016) (lf 84122707067016)) (lf 68723570860061) (lf 9298167940976811278492) (lf 115457101795695841518534718)) (node (node (lf 53330676293663) (lf 16912449643) (lf 53330676293663) (lf 53330676293663)) (lf 869299194305052832) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 5436465223) (lf 140203773452463)) (node (node (lf 1220629) (lf 10604077086) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1108007568553951430) (lf 2023639)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 140202833862875) (lf 70926889590881)) (node (lf 123705863954585) (lf 55530505150469) (lf 9076870068535266394310) (lf 3178821))) (node (node (node (lf 11342651529) (lf 123154966773776) (lf 11342651529) (lf 11342651529)) (lf 4094009381) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 954848893111279762) (lf 1925155) (lf 954848893111279762) (lf 954848893111279762)) (lf 16577454247) (lf 14832853147) (lf 8523833403)) (node (node (lf 6936696433977169445004) (lf 1736811) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 8265145767599913156766) (lf 17249050849)) (node (lf 8265006124671624741008) (lf 14430036103) (lf 15638257833) (lf 3424599))) (node (node (node (lf 96216999387271) (lf 10201423896) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 1843409) (lf 2023651)) (node (node (lf 118208171532435) (lf 138549740404776) (lf 118208171532435) (lf 118208171532435)) (lf 8120705065) (lf 123709890977949) (lf 141304224768221)) (node (node (lf 122608365609119) (lf 15772418144) (lf 122608365609119) (lf 122608365609119)) (lf 12819226783) (lf 141302345474209) (lf 3408145)) (node (lf 125906229502117) (lf 127557309087880) (lf 1007723) (lf 3457381)))) (node (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 7315628109) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 990909030104334484) (lf 8523800679)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311917) (lf 53332690034719) (lf 9445881521099734106302)) (node (node (lf 53328528777233) (lf 138555109113976) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231053472) (lf 1044961022799544484) (lf 3522861))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (lf 1044931881915957384) (lf 6375989319) (lf 16040960177)) (node (node (lf 10182836931262867980292) (lf 139648580960286) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 1108007568553853078) (lf 8121032793)) (node (node (lf 1286173) (lf 1597547) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 123710025162911) (lf 141304359002361)) (node (lf 106113677893785) (lf 15369674949) (lf 9076870068535266164902) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 86871619387416) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 15101206735) (lf 1007733)) (node (node (lf 47830836387863) (lf 98967321215016) (lf 47830836387863) (lf 47830836387863)) (lf 135252682358950) (lf 16846119067) (lf 17114816731)) (node (node (lf 8117414155484147122316) (lf 17047388286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575611) (lf 9371950412022486253726) (lf 17249018049)) (node (lf 811043) (lf 127008023044231) (lf 16712016101) (lf 3440987))) (node (node (node (lf 96217938911367) (lf 139648178307096) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 1728595) (lf 2056403)) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 123709890928845) (lf 1153060609606910172)) (node (node (lf 8191210140627843104910) (lf 15301697636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 3408153)) (node (lf 125356406571173) (lf 1679555) (lf 2056427) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 1925327) (lf 13429720636300764741676)) (node (node (lf 927837190414786694) (lf 105563585773596) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 84628054144109948558278664) (lf 126455917625396) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16845873339) (lf 139103322218653) (lf 2089087)) (node (node (lf 18144022470673) (lf 15435915366) (lf 18144022470673) (lf 18144022470673)) (lf 141300197744829) (lf 1053968771944571074) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 92919941079177) (lf 14832738501) (lf 17114718439)) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 103366625961301253300994070) (lf 16712130775)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (lf 95507501207548606221221916) (lf 69825498701855) (lf 2105473)) (node (lf 53330676293649) (lf 680003) (lf 108203214782563847118798918) (lf 3178813))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 16040730831) (lf 17248919761)) (node (node (lf 117108525670547) (lf 1597475) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 66526963769369) (lf 16712122600)) (node (node (lf 85837127537679366701088780) (lf 16913031292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100905906333) (lf 122610245099679) (lf 141304358969537)) (node (lf 106113677861009) (lf 56630687883271) (lf 66527500754985) (lf 3293515))) (node (node (node (lf 112160656195725) (lf 10201096216) (lf 112160656195725) (lf 112160656195725)) (lf 15906218149) (lf 14027448465) (lf 1007715)) (node (node (lf 87421443301511) (lf 117659019165736) (lf 87421443301511) (lf 87421443301511)) (lf 4362510377) (lf 68725718605853) (lf 68726792364093)) (node (node (lf 86441664369572614550798358) (lf 15772336214) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114341567) (lf 106390194929471084095471648) (lf 3252619)) (node (lf 55528894341157) (lf 14027382921) (lf 15638241449) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 1679437) (lf 15906676909)) (node (node (lf 82208726765350394861289480) (lf 117658213859356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416572945) (lf 8043744303020015894674) (lf 8389566565)) (node (node (lf 720660063086346376) (lf 138550545711156) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 139103053652125) (lf 115457138711704186634616894)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 106115557105825) (lf 107598678058756990325784612) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 14832738445) (lf 17114718383)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (lf 12953460881) (lf 122609976631495) (lf 2089207)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 69825364418639) (lf 70927023808609)) (node (lf 123705863954589) (lf 1728707) (lf 131407277777063) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 105562780467216) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 16040845519) (lf 17248690353)) (node (node (lf 117110136316053) (lf 15301640227) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 14967087323) (lf 8389615707)) (node (node (lf 103914654638229) (lf 15034122336) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 140202699579551) (lf 17249050873)) (node (lf 7084274890716363292816) (lf 15503843527) (lf 128108608659625) (lf 3293521))) (node (node (node (lf 25840603766799) (lf 123155503644696) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 15101206733) (lf 679987)) (node (node (lf 118207768879239) (lf 11275165736) (lf 118207768879239) (lf 118207768879239)) (lf 8120606761) (lf 68725718491165) (lf 114852675792889672121417788)) (node (node (lf 122606352326811) (lf 125359358771296) (lf 122606352326811) (lf 122606352326811)) (lf 12819325087) (lf 141302345490653) (lf 3416479)) (node (lf 99517413531813) (lf 114362498449544) (lf 893035) (lf 3375461)))) (node (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 1035923583082487942) (lf 5436448781) (lf 139104127590605)) (node (node (lf 114910844690577) (lf 10469859356) (lf 114910844690577) (lf 114910844690577)) (lf 11879702697) (lf 120960574963908) (lf 8523817079)) (node (node (lf 87971199107208) (lf 14228652096) (lf 87971199107208) (lf 87971199107208)) (lf 35738221977629) (lf 1826911) (lf 141304358985919)) (node (node (lf 35736342732825) (lf 16913358972) (lf 35736342732825) (lf 35736342732825)) (lf 1153027620231151792) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 15771877406) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 999917328870719638) (lf 2039929)) (node (node (lf 981886983952629915) (lf 15301640259) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 123710025195679) (lf 70926889590849)) (node (lf 106113677910161) (lf 1459208065340948484) (lf 9076870068535266394278) (lf 3342661))) (node (node (node (lf 756688309946753158) (lf 15771762704) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315234853) (lf 53331750412305) (lf 1153052362329948336)) (node (node (lf 954862087519248530) (lf 16643981347) (lf 954862087519248530) (lf 954862087519248530)) (lf 16577454231) (lf 14967070931) (lf 17114833147)) (node (node (lf 8117288054694580748428) (lf 1925332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 9371954918371161194654) (lf 17249050817)) (node (lf 303139) (lf 15503777927) (lf 16712016103) (lf 3473751))) (node (node (node (lf 113809185431687) (lf 15771828248) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 15101206673) (lf 2023635)) (node (node (lf 14429642899) (lf 139649252048936) (lf 14429642899) (lf 14429642899)) (lf 8120705049) (lf 139103053766869) (lf 141304224653501)) (node (node (lf 7010483411371519295630) (lf 136354475212896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325167) (lf 1153045214564942032) (lf 3522833)) (node (lf 98967590600869) (lf 127557309071496) (lf 1941739) (lf 3539301)))) (node (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 3288670245) (lf 7315496973) (lf 69826438291535)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 120960574849172) (lf 8523800663)) (node (node (lf 50029859676187) (lf 126456722931776) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 53332690001999) (lf 9445881521099733975230)) (node (node (lf 53330676293661) (lf 139654620758136) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620096835744) (lf 1062975421309026468) (lf 3211569))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (lf 1044931881915941000) (lf 7449731143) (lf 17248936145)) (node (node (lf 86321931657363) (lf 11274616867) (lf 86321931657363) (lf 86321931657363)) (lf 4094074931) (lf 9076798001593970114710) (lf 113643749955258445950943320)) (node (node (lf 33537319477275) (lf 1925315) (lf 33537319477275) (lf 33537319477275)) (lf 139101174472861) (lf 140202833862863) (lf 17249067261)) (node (lf 123705863938201) (lf 125908377247941) (lf 9076870067985174806694) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 10200834072) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 1712335) (lf 958547)) (node (node (lf 47830433718279) (lf 105564391079976) (lf 47830433718279) (lf 47830433718279)) (lf 135252682358934) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405471) (lf 1843297) (lf 141303956119745)) (node (lf 1351717) (lf 8486466157489704943750) (lf 1908965) (lf 3490139))) (node (node (node (lf 113810124955783) (lf 86871887822876) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 6107619411) (lf 2056371)) (node (node (lf 14429642887) (lf 14228553780) (lf 14429642887) (lf 14429642887)) (lf 4228358203) (lf 139103322218709) (lf 1153060609606910140)) (node (node (lf 8191210140627843072142) (lf 15772450916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1581121) (lf 1153045214564843680) (lf 3522841)) (node (lf 1368103) (lf 1794253) (lf 1941613) (lf 3457383))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 927837191354318991) (lf 10469531676) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450033) (lf 14698602707) (lf 8389599349)) (node (node (lf 88520954929301) (lf 12080472116) (lf 88520954929301) (lf 88520954929301)) (lf 12819325083) (lf 139103053717709) (lf 69826438225983)) (node (node (lf 35736342749213) (lf 15772467302) (lf 35736342749213) (lf 35736342749213)) (lf 106115691323553) (lf 1876069) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 128104447402149) (lf 15906480325) (lf 16040911055)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 103367511432038939215151126) (lf 2040055)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 69825364451415) (lf 70927023841401)) (node (lf 88521357631641) (lf 811075) (lf 108203214782563847118798886) (lf 3211583))) (node (node (node (lf 92919001325703) (lf 9663963152) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 14966972615) (lf 17248919729)) (node (node (lf 117110136283283) (lf 1736739) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173668) (lf 1794139) (lf 17181909224)) (node (node (lf 85837127663781805736280084) (lf 17046683715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084401006900703232156) (lf 140202699612319) (lf 17249067233)) (node (lf 123705863905425) (lf 12027664488512300269574) (lf 66527500738601) (lf 3342667))) (node (node (node (lf 112161730035853) (lf 13087473688) (lf 112161730035853) (lf 112161730035853)) (lf 15906349229) (lf 15101206733) (lf 1007699)) (node (node (lf 10671562903) (lf 123156577386536) (lf 10671562903) (lf 10671562903)) (lf 4362510361) (lf 68725987057741) (lf 114852675792889672658419804)) (node (node (lf 86441664369572614550765582) (lf 136353804124246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 106390194929471083827036192) (lf 3326211)) (node (lf 55528357404677) (lf 15637995657) (lf 2040041) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 5436448837) (lf 16980484301)) (node (node (lf 82209907429036952849072140) (lf 123155772080156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11215908654132681343016) (lf 121510330785941) (lf 8389566517)) (node (node (lf 720660063086346376) (lf 139650057355316) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311931) (lf 9298167940976811344076) (lf 115457138711704186097745982)) (node (node (lf 35736342749201) (lf 16643981419) (lf 35736342749201) (lf 35736342749201)) (lf 141300197728433) (lf 107598678076773038304034852) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (lf 128104984289445) (lf 15906480269) (lf 16040714415)) (node (node (lf 14161207443) (lf 125354929586206) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 135804653068487) (lf 16577781975)) (node (node (lf 120409073901723) (lf 14362894422) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 69825364418591) (lf 70927023808577)) (node (lf 88521357598865) (lf 1859779) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 10268844169) (lf 13087408144) (lf 10268844169) (lf 10268844169)) (lf 128655344124076) (lf 16040714383) (lf 1153052362330144976)) (node (node (lf 117110136348821) (lf 15435874339) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 14832853203) (lf 8389615675)) (node (node (lf 121506840682645) (lf 15302557796) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956091) (lf 140202699514015) (lf 141304224751841)) (node (lf 8264866511433774596240) (lf 13893165191) (lf 16712016103) (lf 3359063))) (node (node (node (lf 43432789811215) (lf 125354526933016) (lf 43432789811215) (lf 43432789811215)) (lf 4228243495) (lf 123709085556881) (lf 111830139851395718072385586)) (node (node (lf 14429659287) (lf 15771959336) (lf 14429659287) (lf 14429659287)) (lf 8120606745) (lf 123709890978005) (lf 114852565098911132447113276)) (node (node (lf 122606352326807) (lf 126458870415456) (lf 122606352326807) (lf 122606352326807)) (lf 17114325179) (lf 123710025212065) (lf 3547567)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 909419) (lf 3391845)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408249) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 6241755205) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 15771861020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 120960574963860) (lf 8121147495)) (node (node (lf 87971199090824) (lf 117660629778496) (lf 87971199090824) (lf 87971199090824)) (lf 68723839311925) (lf 53332690034775) (lf 141304358756543)) (node (node (lf 53328528777241) (lf 17046683755) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620231151776) (lf 1062977070778040516) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 7449747535) (lf 16040960233)) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (lf 1532083) (lf 1108007568553951382) (lf 8121131113)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 123710025162959) (lf 70926889394241)) (node (lf 123705863954577) (lf 14295867589) (lf 8781695141208057757862) (lf 3162439))) (node (node (node (lf 1155085) (lf 136349106503696) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 53331750395921) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 16577257623) (lf 16846151899) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 16644735096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216607263) (lf 9371954918371161129118) (lf 141304224555201)) (node (lf 319523) (lf 127008023109831) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 96217938927759) (lf 136349643374616) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 1712273) (lf 2023603)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (lf 8120508441) (lf 121510733455517) (lf 141304224522429)) (node (node (lf 8191075032088930599054) (lf 138553498501216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17114325151) (lf 1013431976714698912) (lf 3227925)) (node (lf 125355869667493) (lf 12175328519692063703106) (lf 1958123) (lf 3359079)))) (node (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 14027432133) (lf 69826438291503)) (node (node (lf 7674638256168252850312) (lf 92369580261406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 1761367) (lf 7986798679)) (node (node (lf 10404369013426366930962) (lf 12885778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810925) (lf 69825498701911) (lf 9445881521099197104318)) (node (node (lf 35736342700049) (lf 139654889193596) (lf 35736342700049) (lf 35736342700049)) (lf 1597507) (lf 1062977070777794724) (lf 3391797))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 7449862223) (lf 17248936113)) (node (node (lf 99516071190675) (lf 12080021539) (lf 99516071190675) (lf 99516071190675)) (lf 3557072917) (lf 66526963769431) (lf 140754200477928)) (node (node (lf 51131384569883) (lf 16643981379) (lf 51131384569883) (lf 51131384569883)) (lf 103915996946589) (lf 123710025097375) (lf 141304359002337)) (node (lf 106113677893777) (lf 1026937276964839618) (lf 1908841) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14027448465) (lf 1007735)) (node (node (lf 87421443301523) (lf 11274838056) (lf 87421443301523) (lf 87421443301523)) (lf 135251876954262) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 106390194929471084095537232) (lf 17248821441)) (node (lf 55528357437477) (lf 14027382981) (lf 15638241449) (lf 3318163))) (node (node (node (lf 113811198697607) (lf 10469269532) (lf 113811198697607) (lf 113811198697607)) (lf 16040452263) (lf 5839151123) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819341499) (lf 123709890928797) (lf 1153060609606779068)) (node (node (lf 8191210140077751713934) (lf 136354743648356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 96718788228421268288176160) (lf 1153045214430625952) (lf 3277083)) (node (lf 56628003282983) (lf 1925325) (lf 68726792429645) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766215) (lf 1925339) (lf 16980484325)) (node (node (lf 927837191354310790) (lf 13087506460) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 14430134419) (lf 8121131109)) (node (node (lf 88520954929289) (lf 15772057652) (lf 88520954929289) (lf 88520954929289)) (lf 16845889723) (lf 121510330736797) (lf 115457138711704186634747998)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (lf 141300197744817) (lf 107598678076773038304280644) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 13758931085) (lf 16040911023)) (node (node (lf 14161191059) (lf 14228373534) (lf 14161191059) (lf 14161191059)) (lf 12953460905) (lf 103367511405016791359471638) (lf 17114783975)) (node (node (lf 120407060603027) (lf 1736771) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 52232909938719) (lf 70927023841377)) (node (lf 88521357631633) (lf 1614019) (lf 108203214755541699262988326) (lf 3309887))) (node (node (node (lf 10268778631) (lf 92368640737296) (lf 10268778631) (lf 10268778631)) (lf 1532079) (lf 16040714439) (lf 15906513073)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 103366241173652) (lf 6376104027) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 17047249022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401632412) (lf 140202699579599) (lf 17249067201)) (node (lf 123708011454617) (lf 12027736546106338197510) (lf 15638257893) (lf 3178833))) (node (node (node (lf 1171471) (lf 14228324376) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 1712333) (lf 1007667)) (node (node (lf 118208171548823) (lf 125355600674856) (lf 118208171548823) (lf 118208171548823)) (lf 8120705077) (lf 53332555702301) (lf 114852675792889672658419772)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (lf 140200686117039) (lf 106390194929469984315408416) (lf 3350935)) (node (lf 55528894275589) (lf 14027366537) (lf 1908905) (lf 3514795)))) (node (node (node (node (lf 13020315782) (lf 3391859) (lf 13020315782) (lf 13020315782)) (lf 15503581351) (lf 6241787981) (lf 16980484269)) (node (node (lf 114910844559501) (lf 125354795368476) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783081) (lf 117112149942421) (lf 7852564533)) (node (node (lf 87971199107220) (lf 12885450816) (lf 87971199107220) (lf 87971199107220)) (lf 68723570860085) (lf 8265136760400524181660) (lf 115457138711701987074490430)) (node (node (lf 53328528793617) (lf 16644923512) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728417) (lf 125909316706469) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 1695823) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 126454441230366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 122609976533143) (lf 2023655)) (node (node (lf 837756402579759250) (lf 15033172035) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 123710025195735) (lf 70927023611969)) (node (lf 106113677910169) (lf 1613893) (lf 127008828350631) (lf 3547567))) (node (node (node (lf 11342585993) (lf 14228258832) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 8781650092566125265038) (lf 1153052362330144944)) (node (node (lf 810733705035423890) (lf 876579) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819161239) (lf 16846135515) (lf 8523833435)) (node (node (lf 121508719763613) (lf 15436775526) (lf 121508719763613) (lf 121508719763613)) (lf 69823350956079) (lf 9371954918371161194702) (lf 141304224751809)) (node (lf 8265006124671624773776) (lf 15503909063) (lf 1908967) (lf 3408215))) (node (node (node (lf 87420906365063) (lf 126454038577176) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 14027432081) (lf 2056439)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 4362412057) (lf 139103322218715) (lf 114852675792886373586534460)) (node (node (lf 105014166282383) (lf 15033262176) (lf 105014166282383) (lf 105014166282383)) (lf 140200551866527) (lf 123709890896033) (lf 3383707)) (node (lf 125906229469349) (lf 127556637982856) (lf 876643) (lf 3424613)))) (node (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 2751782949) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460911) (lf 117112082825364) (lf 8121147479)) (node (node (lf 17044376608787) (lf 123158187999296) (lf 17044376608787) (lf 17044376608787)) (lf 35738221912093) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 35736342732817) (lf 17047576702) (lf 35736342732817) (lf 35736342732817)) (lf 9445602264933595480224) (lf 1062977070778040484) (lf 3326251))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 5436465167) (lf 16040960209)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 1466515) (lf 1108003719927611542) (lf 8658034793)) (node (node (lf 981886983952621714) (lf 1925187) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 140202833862871) (lf 70926620958785)) (node (lf 123708011454623) (lf 15369609413) (lf 9076843046387410583718) (lf 3227975))) (node (node (node (lf 15944059559941) (lf 85772107743256) (lf 15944059559941) (lf 15944059559941)) (lf 90673421238059478307602444) (lf 1513254010252525584) (lf 1153051262549885104)) (node (node (lf 47830433718291) (lf 17046683683) (lf 47830433718291) (lf 47830433718291)) (lf 104465551376534) (lf 14967070875) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 16913170556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11732417495893935505438) (lf 9371954918370892693662) (lf 17249018081)) (node (lf 417827) (lf 127007486173319) (lf 15638257833) (lf 3539287))) (node (node (node (lf 113810124972175) (lf 138548666662936) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 15101206673) (lf 2056419)) (node (node (lf 118208171532423) (lf 12080144436) (lf 118208171532423) (lf 118208171532423)) (lf 1405158271601672216) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551768223) (lf 1153045214564941984) (lf 3375385)) (node (lf 125356406538405) (lf 1695949) (lf 1925347) (lf 3408231)))) (node (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (lf 89464347790445215167578120) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 98966650126366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 48934106488855) (lf 17114800375)) (node (node (lf 87421711769747) (lf 15772155968) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 53332690001951) (lf 9445881518900173848766)) (node (lf 53328528744465) (lf 565315) (lf 1892455) (lf 3522869))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 14027448519) (lf 16040730801)) (node (node (lf 117108257235091) (lf 12885426211) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025196665124454420) (lf 53332287348761) (lf 140754200477928)) (node (node (lf 51131384602653) (lf 16644595832) (lf 51131384602653) (lf 51131384602653)) (lf 139100905971885) (lf 140202833862815) (lf 141304359002305)) (node (lf 123705863938193) (lf 1630279) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 15101206735) (lf 974931)) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (lf 135252682260630) (lf 68725987057755) (lf 2072701)) (node (node (lf 34636696870927) (lf 126458199326806) (lf 34636696870927) (lf 34636696870927)) (lf 12953575599) (lf 106389051217826615441096736) (lf 9482770506747171569856)) (node (lf 55528894308389) (lf 15637995717) (lf 16712016101) (lf 3375457))) (node (node (node (lf 113811198828687) (lf 92369446043676) (lf 113811198828687) (lf 113811198828687)) (lf 16040583343) (lf 14430150867) (lf 1859763)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 139103322218701) (lf 1139548160517701820)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 106115691421873) (lf 6913040483) (lf 3375389)) (node (lf 10846892702916925472774) (lf 1695939) (lf 68726792429613) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267e1e0851b0941 0x26864a484bd1295 0xc4c37f8509112d 0xfc00749a38616) (w 0xb5c33a82de934b 0xb7e15782da85af 0x9324d3c6c90e15 0x1c2a1aec35d06ce)) (q (w 0x3a4d4c65f0cca 0x1d242be49ab808e 0x26be41487ec935b 0x128e254865f0945) (w 0xb1a254c51f097e 0x151c258465f8666 0x20d43e649b18d52 0x26d641488269367))) (q (q (w 0x158437289b78fc2 0x26ee2fe84e51373 0x26f633a867f0b65 0x102403280730131) (w 0x19cc33c8716937f 0x4be051812e9383 0x54c0ad8301026d 0x198433584a49387)) (q (w 0x271633c84948cd7 0x1b4c37c49c78df2 0x272e35484b49393 0x20ca4e6c0bd001d) (w 0x1c2c41289cf906a 0x1b2434d852d0dd2 0x47c060815093a3 0x12cc33984b893a7)))) (q (q (q (w 0x275629a83c90967 0x2402254c0d90951 0x44a4ebc90b0c0e 0xd9412649d98362) (w 0x6bc089435b86b6 0x27762bf85a293b7 0x277e41988351025 0x2786369873f0df9)) (q (w 0x24824f1c0cb0929 0x27964b988b5036e 0x1bf24f3c5e50d89 0xcd44f049e98da6) (w 0x27b641a87de93d7 0x203433649ef9066 0x1a84361476f8ede 0x15924f8c5d3101b))) (q (q (w 0x1c2a4f9c737097a 0x202c3e949f58e5a 0x188c38c47d38ff6 0xb5a4fbc6d306c6) (w 0x17a436249f986ea 0x27f61ba817293f7 0x27fe355837505b5 0x1f32500c5e30b29)) (q (w 0x280e25089ed93da 0xb6a3f2c7e70fc9 0xf3c25b4a058d62 0x28263328706940f) (w 0x1bea505c3b50925 0x25ec1264a0d8da6 0x27a2507c1eb03de 0x16fc4b54a118e7a))))) (q (q (q (q (w 0x220406588889427 0x285e14d824c942b 0xe6a50cc3b50935 0x11c42be4a1b854e) (w 0x1860308156943b 0x287e47080cb11b1 0x17a4510c6a50d85 0x242406589549447)) (q (w 0x289e3038700944b 0x442514c67b0df5 0x98c1264a2b8196 0x24340658958945b) (w 0x1e543ee87c2945f 0x28ce11f83f51463 0xb7251ac6a30d81 0xacc1634a37840e))) (q (q (w 0x3a51dc0c51473 0x17a43614a3d818a 0x29061538392947f 0xb32521c3d1001d) (w 0xcd437e4a4583d6 0x6bc1b48398948f 0x8fc3b387969493 0x292e23f84948f2f)) (q (w 0xd8c526c6ab05b5 0x29460198236949f 0xd84529c20705ad 0x295e15b82da94ab) (w 0x266a52cc3410df9 0x1b5c1264a5b8d36 0x297e0d2810c94bb 0x298606380c911f5)))) (q (q (q (w 0x142424a4a15942a 0x299615782c694c7 0x299e1f7841d07e1 0x1e72534c2590499) (w 0x24fc007479d9052 0x142c306870094d7 0x29b6061849a8a17 0x3a537c3b50a0e)) (q (w 0xd041634a71856e 0x29d610082d694e7 0x23d253bc36d0499 0x290a53cc8ff038e) (w 0x6e448b4a438752 0x11642044a7b8376 0x29fe40c881694fb 0x1fac540c8350fe9))) (q (q (w 0x2a16367870a9507 0x2a1e339868105b9 0xb72544c6d509b5 0x1e5411f4a8b8d56) (w 0x2a3634f86c08f2b 0x2a3e0d8853f0af5 0x2a462eb820b0471 0xb72549c4470c65)) (q (w 0x82435783d314e2 0x132c211840894e3 0x15ec2be8445152b 0x122409384da952f) (w 0xa6c0f5823a9533 0x2a7615383989537 0x2a7e307829f0cad 0x2a860dc80c70229)))))) (q (q (q (q (q (w 0xb72452c8a5001d 0xabc5394aa38d62 0x2a1c0b480ae94e7 0x3a552c2b705ae) (w 0x8e2553c0e901be 0x2aae2f38aa9854e 0xe6a556c947154d 0x20aa557c1b90676)) (q (w 0x16b44064ab19032 0x2ace27486e88b5b 0x286255ac4cf0d05 0x1340894ab78a0e) (w 0x125c54a84949573 0x1bc63788682952b 0x216255dc3b90b31 0x20643e84abd8322))) (q (q (w 0x1c5a560c839157f 0xd5411f4ac38da6 0x20443b04ac586a6 0x1a0a563c0070f26) (w 0xcfc1264ac98dba 0xc1c36e4acb865a 0x2b3615b868305b6 0x1ba2567c67b0e41)) (q (w 0x1ba23b5c76b104e 0xabc1644ad1936e 0x1a6c28e84a095a7 0x48c27b84da95ab) (w 0x2b5e309859489ef 0x93256cc05f012d 0x1c2a197c32f0686 0x148c2b2834393de)))) (q (q (q (w 0x1d9c3b24adb86a2 0x1d9e15980ae8ecb 0xb1c1b5825f0499 0x2b7615782df0592) (w 0x28e23eac7e70fa9 0xad41264a398182 0x2b864db856695bf 0x1582571c3590729)) (q (w 0x18442044a039406 0xea432a864f087e 0x2b46568856095cb 0x2b9e32a825d0c99) (w 0x185a574c9ed0ac1 0x932575c64d15ce 0x2b9c1264aed8db6 0x1dee3b6877a95df))) (q (q (w 0x1d863b18761000d 0x1d8e13c82730725 0x193c32a84210c2d 0x2bce090817695e3) (w 0x1b9257ac30b0dd1 0x2b7c16d4af7882e 0xabc1624af9841e 0x2bf6102824c95f7)) (q (w 0x8fa3b6c76d0f3d 0x7c457d479f958e 0x2bfe3c9823e958f 0x9323dfc7bf07e9) (w 0xcac1264b01864a 0x48c26d432b867a 0x2c1636c85451607 0x165a583c25f058d))))) (q (q (q (q (w 0x199c3854b098c2a 0x2c361b083909617 0x1c62587c1950ac1 0x3542514b1186c6) (w 0x2c561a582de9627 0x1c62576c5f915d9 0x27b42b24b178da6 0xa9404d4b198946)) (q (w 0x238c28e88f29637 0x120c15b8682963b 0x47e08f80ae963f 0x82446d4b218186) (w 0x2c960c38ad09647 0x12d2593c68d063e 0x9ec0414b2988fe 0x2cb602881149657))) (q (q (w 0x3941ba8acf13fd 0x2c061988b00959f 0x97c1a34b2f858e 0x122e056848a9663) (w 0x1c2a599c47f092d 0x193a59ac52d06a2 0x21a59bc6550842 0x2840074b3984f6)) (q (w 0x83c1578b01058e 0x7d259dc0330752 0xb141cd8b3d84b2 0x279a59fc1c10666) (w 0x1794361475b8eb6 0x3425a1c6a51683 0x2bec05081f1167e 0xabc580824d058e)))) (q (q (q (w 0x24ec2458682967f 0x122e2fc84070bee 0x1bec33d82590589 0x1d404e4b4584ba) (w 0x3bc07a800e968f 0x24fc1b082d71693 0x215423980989697 0x59401b803d00ce)) (q (w 0x20643bb87850206 0x19e3e687d1106a 0x18643c2c4710ca5 0x19944d487110e46) (w 0x215423983ea8f9b 0x162c01b803d075e 0x20d43bb87eb0206 0x129432d87cd1066))) (q (q (w 0x14b406c869d00ce 0x1e12033c5c10afe 0x28ca3c2c6190eba 0x105c3e6c1190236) (w 0x162c2c4816303fa 0x1e343f58787043e 0x20cc41e88350f5e 0x2664364868b0e22)) (q (w 0x10bc225857309f6 0x24f44c7898d0c66 0x17042bf899b11a6 0x11c44be8653130e) (w 0x19c08087850eba 0x7c4130852d12fa 0x266c127826304b2 0xd641af8363049a))))))) (q (q (q (q (q (q (w 0x261c34e898f0696 0x2c457d81db01b2 0xb1c06688970302 0xbd41748909055e) (w 0x4063ae839280cf 0xfac27c84ed14f9 0x7d43e8c3b90926 0x19cc53ec10104b2)) (q (w 0x19c16b82d90046 0x85457d82c7147a 0x22d4157893f131e 0xbd417489091696) (w 0x8c51e8496969b 0xfaa3e8c7d10772 0x28c45624b4f88e2 0x28c602d805907ea))) (q (q (w 0x28c40a0815f0115 0x20a440c87710f02 0x85c2c587ed0fde 0x168c2d287110782) (w 0x14b434e87f51066 0x1d82045c5c10afe 0x2b140a28793022e 0x20e438387110dc2)) (q (w 0x7842d287f91032 0x162c2c3821703ba 0x22c41a877f0fd6 0x2154204803d098a) (w 0x194c3c280990c5a 0x185c032875d052e 0xa45a783af076a 0x2c451e80170046)))) (q (q (q (w 0x24f449f898f131a 0x604174890911a6 0x1a2c2bf86c9112e 0x14b44be85c108e2) (w 0xbd44c3869d1332 0x22e0fa82c8802f 0x1aac4cd87d1002e 0xd7c16b82d90ce6)) (q (w 0xcd41998b010662 0x22d44aa8b4d0616 0x24fc4c782151696 0xba448482af1242) (w 0x29aa00bc2f51686 0x60607d814181e6 0x259435881e185ba 0x2d0c48482af002e))) (q (q (w 0x78200bc2f505d2 0x20e20f0c2af0d5e 0x11c41f846e19032 0x3f401187618b9e) (w 0x7841b080ff0142 0xabc35782d905ba 0xd7c58082c71242 0x242415786af05b2)) (q (w 0x1afa0f0c98f1242 0x1dc635085cd0eae 0x1dfe120824306f1 0x1fba3c0c05d02b5) (w 0x1fd637387939562 0xba400b877103c1 0x1d5c51a401785ea 0x1dc63ad891503c3))))) (q (q (q (q (w 0x83413c814105b5 0xabc4c782c71602 0x14bc25841418d62 0x11642328409090a) (w 0x121c25b4a3187d6 0x182562c6b101e6 0x9340e080618a02 0xd6406881370812)) (q (w 0x2c0424784850a72 0x12dc25982df13aa 0x94017820d1462 0x24fc4c78ac514d6) (w 0x14040ab4a318d62 0x34409b84090382 0x12cc23f84850a6a 0x55e3588ac5096e))) (q (q (w 0x242407f8a310281 0x194c2d586568283 0xd8c29b871a8b57 0x5044b24a318d62) (w 0xbd417487711242 0x84451e4141802e 0x22d4163893f00ce 0x9e458082af06c2)) (q (w 0xbd44c782e91212 0x29aa033c2f512aa 0x15ac24a87718906 0x7d424187d08ad7) (w 0xb2412f821514d6 0x24fc51e82c7131e 0xb6c0178955055e 0x13b424a4b4d855e)))) (q (q (q (w 0x5ea5a8c2470266 0x2d440db83990ad6 0xb1c1998a6b015e 0x84c51e827304f6) (w 0x2bea2b5c93f042a 0x941068b0114fa 0x24fc4c782150ad6 0x1d741ca456b855e)) (q (w 0xb1c06881c116a3 0xabc004820d1602 0x1abc2b5895496a7 0x19c5a6867305aa) (w 0xbd417489211212 0x2c0200bc141002e 0x229a033c3351326 0xcdc126414181b2))) (q (q (w 0x1d5c4f3456b864e 0x5e5a18016969b 0xb125aac5df0d85 0x2d5e12182b103ea) (w 0x1c7c222853707b5 0xb64017827d041e 0x1aac3a4836305be 0x1d6c4c7899b049a)) (q (w 0xbd41578331064a 0x1d6c4844b598752 0xbd41748b5916b7 0xba45ad4b59802e) (w 0x2cec1094b5d85ea 0xe4c16c802f04e6 0x1aac3a4836305be 0xabc3ad898f1336)))))) (q (q (q (q (q (w 0x5c17a821516ba 0x28f41634b3b96b2 0xc401982dc96b3 0xb1c0508a6a96bb) (w 0x18745194b5f855e 0x2c045af4b618c36 0x263c16c82dd06be 0xbd43ad82af16ba)) (q (w 0x85451e808a96c7 0x854109824112aa 0x161417a875b055e 0x2c045ac89548117) (w 0x2d744c783a9041e 0x1dc424b4b59855e 0x25543b8ca3d0772 0xea45ac808b12fa))) (q (q (w 0xbd43ad82af16ba 0x2552045c01716c6 0x20e43884b59947a 0x1fe44cc88190d92) (w 0x17043ae85a30df6 0x9644be87850afe 0x2c0457d81f104c6 0xd641af852d049a)) (q (w 0x2d2c16b88b50696 0x2d625b1c75b131e 0x1dc40fa4b598752 0x2d964aa87718592) (w 0xcc109824116b2 0xea41df821516c6 0x25943ad8987055e 0xcc45b24b638eb6)))) (q (q (q (w 0x2d8c0188b5f16b2 0x19bc34886af0d62 0x854157875b0116 0x5c59d83a905ea) (w 0x5e17a82e916b6 0x5c045cb4d1241 0x9e4109401785ea 0x1a0454382db1677)) (q (w 0x2d6e268813496b3 0x2cea5b1c0250225 0x12dc16e82db16ba 0x32c4894b3b81da) (w 0x1b125b3c10f16cb 0xa5c1cc4b698eae 0xe6c1af856a96d7 0x15ac5714b6d8732))) (q (q (w 0x2db41518297049a 0x2dc6232857c96df 0x20643f74b7389fe 0x1c4437087f88fdf) (w 0x1c4640587fa8dc3 0x15ea3fdc45f0af5 0x84a5bac45f0a6a 0xb6416d827301d2)) (q (w 0x1a4035879e96ef 0x58c0b28119022e 0xefc2dd41178306 0x202c3f841198c32) (w 0xb1c17e8b308f3f 0x2f44d247f18592 0x202e0e28113021e 0xb1a598c2730731))))) (q (q (q (q (w 0xa8c1264b798cf6 0xe541cd835906be 0x2df610782d896f7 0x1aec3748ab1102d) (w 0x205e34286c90e4a 0x2ac62968b4910b1 0x16925a4c9b31025 0x1fac3fc858b042e)) (q (w 0x20cc41c88351032 0xa5c14186190e0e 0x14b41dc886d0afe 0xebc07a802910b2) (w 0x219424a8493147a 0x1a4c34282eb10be 0x21a433987250d92 0x1abc43785c30d62))) (q (q (w 0x185a10bc35f05ae 0xa5c32a86530bb6 0x2dfe43986190eba 0x20dc5bf8ab10e0d) (w 0x1024413882908b2 0x137427c84ed0dd2 0x1a144398865042e 0x21dc39286c90d26)) (q (w 0xd7c16b86b110d2 0x209e1dc81f4842f 0x2dfe1648ab1892e 0x219c10b820d147a) (w 0xabc43282150ce6 0x7d210bc2eb10be 0x11c432a8b818bb6 0x2b40074b838eba)))) (q (q (q (w 0x2e0c1644b85892a 0x169a5c1c865147a 0x219a5c3c57f077e 0x8341398b839706) (w 0x85410b82d904fa 0xd7c198830b055e 0x217c19a88731602 0x219a10bc87505d6)) (q (w 0x14dc07e80a1152a 0x1c7c33c853b0a7e 0xb6413e820d0e32 0x21e4355874905be) (w 0x2194580835f042e 0xbac42f82af10e6 0x277c35d421790ea 0x2a563ae876293bf))) (q (q (w 0x2d2635d8b490949 0x21cc43287d110cd 0x7d45c5c0311713 0xb1c0508afb001e) (w 0x2a5416c82d70ce6 0x219410a824106be 0x2a56175885f055e 0x1bf427d850301a1)) (q (w 0x932281c0090eaa 0x4841844b8d86b2 0xd645c582d6971f 0x2e2e43981f1049a) (w 0x7f424f87cd02c5 0x10bc30c85a50b46 0x13b42b784090ca6 0x17f41d7849309f2)))))))) (q (q (q (q (q (q (q (w 0x1fe42c4858b0d76 0x20643f588130f0e 0x20f441c88350f5e 0x2164296870b1066) (w 0xe4c0bf81b70696 0x964131875d0736 0x21b40fa857f049e 0x219c06688571716)) (q (w 0x21dc34286c90e4a 0xb1c43481db0a06 0x19bc33986b115f6 0x21c44318865042a) (w 0x217c157885b10e6 0x170c3498a9505d6 0x162c1d783ea83fb 0x20cc41a84710fd6))) (q (q (w 0x170c3498725134e 0x2cfa5c5c57f0d0e 0x21dc3aa870109f6 0x98c4368b8b167f) (w 0x85457d81db03e2 0x21cc12682eb10be 0x2164434852d152a 0xd841ac80fb0046)) (q (w 0xb6416e8b5d0696 0xbac42f82af03fa 0x15c1d8801483fb 0x1ac08b87cd0076) (w 0x58c0b2883f00da 0x21c4431817f0392 0x1d741cd401590b6 0x219c0668857002a)))) (q (q (q (w 0x20d43d787690f0e 0x1c944d38833107a 0xee058852d0d26 0x964131886d167e) (w 0x2bec16381db03e2 0x21641268869049e 0xd841ac80d501f6 0x1abc16c82dd0696)) (q (w 0x21cc10a81fd10de 0x2a54175885f055e 0x1aac1b182d880af 0x1c944ef89a680d7) (w 0x28f4433406d8d26 0xabc43282c7022f 0xec605082c683fb 0x1ac43c805703f9))) (q (q (w 0x15e175885f055e 0x14b44348b2910cd 0x15c16782d10a26 0xd8c43c836110b2) (w 0x29c5ae800e83fb 0x162a25cc4b50972 0x2d3c2bf8b3f875e 0x28f4108803310de)) (q (w 0x21b4343886510ce 0x16bc5664b8b90ea 0x14bc2558213001e 0x21a40ab84b916ba) (w 0x87c01b8b8a82af 0x20cc41a878d0fd6 0x1a4c0fd8725134e 0x76c15782c710f2))))) (q (q (q (q (w 0x2bec0f8886d0b8a 0x87e43a8873049a 0x1d5438084fb10cd 0x2bec131821f10ee) (w 0xd640fe8873049a 0xbac42f834b06c6 0x21d410b8057152a 0x87e3a48a3083fb)) (q (w 0x12ae35780a105bd 0x2d4a25cc213001e 0xcc16f867314fa 0xb1c25c802f004a) (w 0x2a5402b81fd15f6 0xbac42f82af042e 0x2194439886110ea 0x5e5a68017042a))) (q (q (w 0x2d4202bc02f16c5 0x83458041fd838e 0x32c4948953139a 0x1014564421783fa) (w 0x2a9c25cc3ab075a 0x16be16a82af0492 0x2c043c6c93b154d 0x16be19283350b5e)) (q (w 0x1c62518c1c7021d 0x9cc5808aed0bea 0xb542d787490732 0x16be5188331038e) (w 0x16ba518c75d0731 0x27320fec1fd042e 0x181c37d421796c6 0x17cc37d89928b5f)))) (q (q (q (w 0xe6c12c824d0bf2 0x85a53ec06715f6 0xe6c12c824d1276 0x2a560e38a6515f6) (w 0x2c0449d8217021d 0xd643ae81c7152a 0x7f60fe8279059e 0x29a210bc929154d)) (q (w 0x9c2db4a6984ea 0x1b7c3aa8a7c952b 0x44a53ec35f06b2 0x71c08780bd1356) (w 0x71c08780cb1252 0xb4c49d84b89593 0xd6453e8ac9154e 0x12e60e382af00d6))) (q (q (w 0x24a453ec0cb092d 0xb645538673074e 0x12e615784b905ae 0x1a9c2dd86770e31) (w 0x2b3633f82c49593 0x19525a8c47f14f9 0x1a5a9c5db08e2 0x1643e640078eca)) (q (w 0x1d960c18145028e 0x12ca5b1c52f0965 0x28940874b918a6e 0x2e5614b8b009727) (w 0x2e5e1af8b3105b1 0x27320fec1fd0971 0x84416e44b99252 0x2e6e4f3898e9733)))))) (q (q (q (q (q (w 0x37c4e689a50229 0x2c024d2c80b01d2 0x27361cd839906be 0x7d25cec0cb12a5) (w 0x1d40bd45918b22 0x2e8634d8b34973f 0x9e45d1c2fd06f1 0x1ac407682dd05be)) (q (w 0x20d44198ba112ca 0x1ca41a8837d0f52 0xabc49087030d92 0x188c10947a9916a) (w 0x1aac38c82d90c56 0x2e9e49f8aa6974b 0xae45d38a250221 0xd1c12f82c89753))) (q (q (w 0x41c08482df05fa 0x1ea44cd86ab1752 0x6c40bf86df055e 0x24840dd88970636) (w 0xd444e84ba983fa 0xdcc53b4bab8e52 0xae451282c694ef 0x2e4a5d4cba9055e)) (q (w 0x2ea65d482b9174e 0xb625c2c4fb1709 0xdcc38c8bad84fa 0x25525d7c6ab0da6) (w 0x24fc08280e9170a 0xb7c13c82dc970b 0x842274bb1855e 0x2bc316800f004e)))) (q (q (q (w 0x15bc2b681330812 0x181c37c84ff09de 0x44416481f50043 0x289412681bb0362) (w 0x2e145d8866f0ce6 0x85419f832d049a 0xabc49f898f0572 0x1bea5c2cba91332)) (q (w 0x1dfc30782df0cde 0x1b5c5d8824c9767 0x181c37d8bb58cde 0xabc1628bb303ea) (w 0x2ece4c782150e06 0xb7c37d836d1459 0x266c35586d3175e 0xb1c16281051766))) (q (q (w 0xabc4c781b1170a 0x28b65d4899903fa 0xae45168aa71725 0x7144d24a2d927e) (w 0x24fc516828b10aa 0x16924d2c1fd1242 0x1abc5be4a2d8afe 0x2e4e4888aa6970b)) (q (w 0x2ea60fe89a505e2 0x2e8a5d9c6af05bd 0x825dbc2df1762 0x9345d8866f0ce6) (w 0x6c448f8911065a 0x85408881f50376 0xabc16382c904be 0x2ee633980ae8043))))) (q (q (q (q (w 0xd1c17e830105be 0xb2412f81bb0042 0x4444d582af058e 0xbc45d48b651222) (w 0xb22010c9a503fa 0x845b34b07960e 0x7f44d282f11752 0x1254489402193ce)) (q (w 0xabc1638bb70ce6 0x43c0d885710e06 0x24924d2cb651726 0x26624d2c9a50e8a) (w 0xb1c18587a90ea2 0x43c0d8817f055e 0x1ea43a2899a8f53 0x202c42a828b144a))) (q (q (w 0x24fc4d282b9174e 0x840fe89a505e2 0xa2e06584b883fb 0x860fe87570041) (w 0x1eb20fec5710229 0x20f41be84b98f5e 0x1ea613982d68ae3 0x169a3d6ca7705bd)) (q (w 0x2b04252480b8afe 0x2ec456e8bb6934b 0x1eb2560c2af058e 0x98c38047ad8d56) (w 0x284068824d09f6 0xb140e0835906be 0xcd44e68393058e 0x2e0a56ec2af0eaa)))) (q (q (q (w 0xabc16c802f04fa 0x2ac44334b6586be 0x2c045b28ab18ce6 0xabc58382c9058e) (w 0x2d96142821510e6 0xd7c16c802f022d 0x21cc15788651602 0x7c401d886c822f)) (q (w 0xd641af824d049e 0xb6442c88690696 0x3c01780f501f6 0xabc4328117058a) (w 0x21cc56e887701aa 0x2c04080403b8142 0x1fdc51686190506 0xebc2c587ed1052))) (q (q (w 0x2e244368b4f0afe 0x28f401480310046 0xb54169886f10ce 0x1a1443286730d5e) (w 0x21cc56e88770d26 0x14dc38f403b8076 0x6dc58080fd04fa 0x1ac4e68393005e)) (q (w 0x21e43a483630d56 0xa145b280a10076 0x84a01dc2af10e6 0xb7406885ab0012) (w 0x1c0433784fb0ade 0xd7c12682630df6 0xb141c981c106b2 0x1d5419a89cd058e))))))) (q (q (q (q (q (q (w 0xabc4398285042a 0x2c045588bb0822f 0x21cc58382c9058e 0x945c547ed855e) (w 0x20d443387eb147a 0x1acc29689a71066 0x55c392869310ca 0x934162826103e2)) (q (w 0xd841ac8b0110b2 0xb7c16e8bb10696 0x1c0c157887310ca 0x28f20abc8770fda) (w 0xd7c16b8867041a 0x21cc4328b011563 0x2ac64328ab096cb 0x2dea080c2850201))) (q (q (w 0x127c00a8b678eba 0x1fe406685a710ae 0x206443387690f0e 0x20e42bf88350f5e) (w 0x1b44368833107a 0x14b412781f1134e 0xd841ac8859049a 0xb1455881010696)) (q (w 0x1ac4437886916ca 0x1fb405881570d5e 0x21cc10a86930e4a 0x45c43b8685055e) (w 0x1aac16f40158076 0x5443c811786c6 0x86c17a88610076 0x8400b8219043a)))) (q (q (q (w 0x2b2a01dc08b002b 0x1c62045c2af175e 0x28f43b8415795da 0x854017849f92aa) (w 0x162a3b4c93f055e 0x1a2c2bf87719506 0x18644be83af145a 0x8c14187d1169e)) (q (w 0x2dfc51e80290062 0x19cc357898712aa 0x2c041af876905b2 0xabc4c7893f1332) (w 0x1a6c10a8331066a 0x3ec079800e8fa3 0x1d6c49f87d112ca 0x5401d821d0436))) (q (q (w 0x8400b82850432 0x1e143708a2c8437 0x1b843b089868dc3 0x7c44be8785850a) (w 0xd7c296824d04c6 0xb6445a834b06b2 0xbc07a80310046 0xabc34d82c516be)) (q (w 0x263c56e89990d92 0x3ec5af47d1850a 0x40416987d112ca 0x86410e821b0eb6) (w 0xec00a8021002e 0xe4c19887688437 0x266c3a4836300d6 0xec10d875b055e))))) (q (q (q (q (w 0x540108017050a 0x9401580948437 0x83449f849e85a7 0xcc4580835f05ae) (w 0x127e4c782af042a 0x1e1424786c70d05 0x8442c1897d169e 0x255451e802516ba)) (q (w 0xb1c162826303e2 0x24fc157869b0a5a 0x9341b088b50696 0x263c080835f06b2) (w 0x12dc5ae8a3c891f 0x25944aa847f058e 0x24fc15782dd091e 0x266436486e0891f))) (q (q (w 0x25f44aa8a3d0a06 0x259413181f10a5a 0x1ac416382c5130e 0x123c33786910d5e) (w 0xd641af88b5049a 0x127c080834b06c2 0x24fc4c782af050a 0xec3ad81171336)) (q (w 0x5c10c821d0436 0xe6200ac0150042 0x21d200bc1b706b6 0x84178803b969a) (w 0x34200ac01505de 0xbc16c40218012 0x86640c87f88203 0x2a9a10dc4fb0929)))) (q (q (q (w 0x2fc4d5421d91f2 0x8740878113091f 0x156c53c88fb11f2 0x127e175801505e2) (w 0x140e19c83290499 0xd22036c68500d9 0x2c5a370c241048e 0x1c623b4c50304ee)) (q (w 0x127c5d347858cf6 0xd7c3d483988fa3 0x44c24789548f53 0x71c3e8893f021e) (w 0x5448482e31242 0xd8416b448f893e 0x1b242b88b34893f 0x1e1a2b8c69b06a2))) (q (q (w 0x279c24747878f5e 0x2422247c48f0eae 0x21d23e8c85f05ea 0x1f443f6c2eb05d2) (w 0x1fe61df84b68fa3 0x217c177875b11e9 0x206600a848f0fa2 0xb8c174875b10c1)) (q (w 0x5424787d11032 0x123e34b8a5a802b 0x2cd23b0c3d30ec1 0x18ac57648198d92) (w 0x27fa419c71f0e36 0x2dea41ac2af01ca 0xe6a49fc9cd172a 0x1c6a4d5c3310546)))))) (q (q (q (q (q (w 0x2736576824d06de 0x1c7638e866f0e3d 0x7d238fc52d134d 0xac59c4a3d84c2) (w 0x2a0e0158b2a94b7 0x18ca36ec5f90db9 0xea41ed46338bea 0x160e1d6858287b7)) (q (w 0x185a1dec3a70779 0x17d454946178be6 0x2a9e35282de9527 0x1b0a558c6a50d7d) (w 0x31c32f4add8d46 0x18162f586048cbf 0xb1a301c5eb0c05 0x7540ff4b2b8cea))) (q (q (w 0xf161d083c483ff 0x7a21e3c3a1078d 0x17b431041e983a6 0xece1cf83b28c43) (w 0x295230fc5ed0c3d 0x1245484a5581ea 0x267e34e899e9523 0x2a924fac69313e9)) (q (w 0x1a6c40c4aa581de 0x2cd619f8b449033 0x1c7a40bc693102d 0xe9c54b471f8d36) (w 0x2be63578af8952f 0x2d62572c24515c9 0x1a2c4dd4b398ce6 0x29c61d48a709377)))) (q (q (q (w 0x2c9a56dc72f15b5 0xe343b44b2789d2 0x2d162f68b608ed3 0x8fa4dfc00b137d) (w 0x1e4411f478f8f1e 0x95e3cc8256847f 0xfd23c8c7bb07e9 0x1f041fa47998f7a)) (q (w 0x1ef63e183f48f77 0x13221fac7c507e9 0x1f6426447c18fb6 0x20a4407866c8993) (w 0x1f063f387c08cdb 0x1dca3c1c7af0f05 0x1ebc12b47738f5e 0x1ebe41087b484af))) (q (q (w 0x1e423c7c8210f1d 0x208c11f47919042 0x1e664118798847f 0x1e223bac8110ee9) (w 0x20443c547899022 0x1e8640887a08f17 0x1eea3dac8110f6d 0x1f743e547b7900a)) (q (w 0x1ef63ee87bc8f77 0x3a3e1c93b001d 0xeac00743ff87fe 0xe9e1d3800e8757) (w 0x3a3e2c8c3001d 0xe7400747cb9272 0xea61d4800e873b 0x3a1d6c3ad001d))))) (q (q (q (q (w 0x101400743f987f2 0x1f6646f800e880b 0x3a3edc929001d 0x250c00747dd9222) (w 0x20164a3800e8fcf 0x3a407c92d001d 0x24c4007481190ca 0x208e47c800e9043)) (q (w 0x3a414c84d001d 0x34204400f910e 0x2e0058408801b 0xb5a204c7291031) (w 0x64456d481995f2 0x1da61bf8768909b 0xeaa432c6b11675 0x270431488878016))) (q (q (w 0x14ec44348c38906 0x12042f9860d1186 0x13ec24a89c70906 0x125424183aa910f) (w 0xfca46fc4fb1187 0x11c447cc5db0772 0x24a658381f49223 0x34535492d8592)) (q (w 0xe9a498c98f0016 0x16da49cc0e901be 0x250e104893b8d5e 0x251e298853b0015) (w 0x7e24e0c2650df9 0x175c548823704b2 0xd1c163420b8416 0x2b6e33d86db160e)))) (q (q (q (w 0x2be60f782b30591 0x1f6259dca771499 0x179c1f84b4f817e 0x1a1c4a64b5988e2) (w 0x1744311864e96bf 0x24e41d483ee96c3 0x26725b2c0df01d2 0x22025c1c7330e5a)) (q (w 0xeaa5c4c3150636 0x25fa5c5ca87040e 0xe9a5cac6850d0e 0x126c4f18ba98906) (w 0x1a1c34489009777 0xb641b68a68977b 0x17444de8239046e 0x2efe10486ab0c46))) (q (q (w 0x2f0631185d11379 0x2f0e07480df0fb1 0x188c5e2c2090b65 0x1da41b38398978f) (w 0xa845c647698a06 0x2f261cd8395052a 0x12625e5c35f0731 0x1da41ca4bcd875e)) (q (w 0x2f3e16982dc8ed3 0x2cd413a8b570499 0x56a5e8c39b072a 0x162a5e9c2cd147a) (w 0x97452e4bd583b6 0x1c6a52ec7010dfa 0xcd45e84bd78da6 0xb1413181f497a3))))))))) (q (q (q (q (q (q (q (q (w 0x2f6638086fd0cf6 0xa5615082950499 0x2a12150c34b0721 0xac45c74a858a2e) (w 0x150c24284f697b7 0xd8416d44f78daa 0x2f7635882af01f2 0x145c2b04bdf916a)) (q (w 0x2f8e3548bd697c3 0x2f961b083631171 0x1bf25f3c5411261 0xda45f14be98dae) (w 0x2f825f5c73f0a96 0x109c0324be189c2 0x2fb61e683ea884f 0x14245f7c0cd0929))) (q (q (w 0x2fce21486fc97e3 0x282a4d8c3c91361 0x150c4984bf58a0a 0x343ee4bf78a92) (w 0x2c4024bf98016 0x1cfc5eb4bfb932e 0x2ffe1b4839697fb 0x256037805d0129)) (q (w 0x232a600c3530e15 0x300e0e981d90b12 0xc8a602c0fb1009 0x1b343744c078f46) (w 0x3dc53546cd8622 0x1cfc50640f781e2 0x1e443ff86049813 0x1d1c5ff4c0b8bd6)))) (q (q (q (w 0x115c3c887c697ff 0x1ab41e784b08f8f 0xecc00387b2981b 0x2b0a3d9c39f0026) (w 0xdd45eb4c0f8e76 0x304e2f785889823 0xd8c1c983311065 0x742d34c158e8e)) (q (w 0x10e421e85a2803b 0x305e19a8a64887b 0x195200dc01b0039 0x15fc2c3401d8c46) (w 0x306e19a8afa9833 0x243c4a289f71269 0xd8c1c94c1d9282 0xb2c33d86fc983f))) (q (q (w 0x17c42f687069843 0xd3436889f49847 0x1cec3a98924984b 0x248c3a3899c984f) (w 0x11d43284c27984e 0x30ae1e785b09853 0x1c1a405c6951015 0x30b62908565086a)) (q (w 0x2fba609c5eb1825 0x183c0fa4c2f88fe 0x30ce31187209863 0x28b261ac47f140d) (w 0x1ac416f4c378d2a 0x30ee1a5870a9873 0x16325fcc91f17f1 0x1cc4491458d83b6))))) (q (q (q (q (w 0x108c2884c3d8e6e 0x18a45614c3f892e 0x1c46388881a9883 0x206e19f860f1419) (w 0xea24f4c73b13d1 0xa8c1cb4c43801a 0x1d1c1b481a91066 0x31161ef8496872f)) (q (w 0x20063de88010c05 0x16ca404c8090c3d 0x206a623c627041e 0xa8c4194c498e76) (w 0x1d1c3558363182a 0x34005880e982b 0xd7c1c94c4b92c6 0x313e1b08392989b))) (q (q (w 0x12d2628c0870131 0x2dfa629c6b10302 0xacc0628c55960e 0xf4407d84b698af) (w 0xed41f54c598d62 0x8c498846718b7 0x26c425884b70a82 0x31761e8847f0d52)) (q (w 0x1cec40d8a770e35 0x19743864c5f8da6 0x1b5c37f470d8e1e 0x3dc5fb84b28e1f) (w 0x1d1c1ae883298c3 0xa5c1ae815698c7 0x29920abc7470546 0x161a632c333019a)))) (q (q (q (w 0x17f420686e50f26 0x11fc606440d8d16 0x303631c86fa8f27 0xfc2633c34b0725) (w 0x119c4984c69879e 0xc0c5ab4c6b88b6 0x31be36b86fa98db 0x16e2638c1f515f5)) (q (w 0x183c37d4c738c4e 0x31de1268acb18eb 0x1c9c63cc6c915a1 0x1dfc6384c7b8a46) (w 0xe9a5dbcaa7176e 0xddc4194c718016 0x148428b87be98fb 0x265c0068bfa98ff))) (q (q (w 0x32061318afa97f7 0x932641c4dd0ac1 0x265a642c2a3052e 0x321e2fa85f90e2e) (w 0xe4a40dc81b06b9 0x1b1c38c4c89990a 0x3340074c8b95a2 0xf241e88c42991b)) (q (w 0x323e06283a89887 0x324653383bd07dd 0x160a646c0c51919 0x31424b45838bee) (w 0x32564e787089927 0xf441ef8c930751 0x1f942b04c9788fe 0x326e01183ea9933)))))) (q (q (q (q (q (w 0x32761e880fb0965 0x27be2b089ef0e0d 0x2baa64fc6c90e0d 0x18ac38c4ca18c52) (w 0x183428289c89947 0xa6403a809a994b 0x18ac1bb8718994f 0x2df61b88b7c9953)) (q (w 0x32ae066832b058d 0x1af2640cc810df5 0x322a35ec69f0e82 0x2c04631862b0a26) (w 0x322e1c9830b0662 0xb12644cb571911 0x19bc33a86fb1862 0x10f621e85649863))) (q (q (w 0x168a00fc01f0789 0x10f4656c4350862 0x27403787dc887b 0x32c602087dc995f) (w 0x12c2659c20105b1 0x94c0f44cb58a82 0x2f1e2e88bc683d3 0x1f8c32e8a7f0d75)) (q (w 0x16ca65bc56115a2 0x1b9a2d6c5b10b5a 0x2841d44cb9862a 0x32f605481369977) (w 0x32fe25f851f15a1 0x1c4e38983070db9 0x23ca660c51f1139 0x147c29188e30d52)))) (q (q (q (w 0x33163f2881c9987 0x331e2f287590d89 0x1fea664ca1f058d 0x1d3436047fb8a7a) (w 0x333622283da9997 0x2382667c3cf1589 0x43c0898047169e 0x1aac58b4cd19786)) (q (w 0x33565a688ee99a7 0x23b459d8a1f160d 0x335e46c8bc3055e 0x2eac47084dd13c5) (w 0xc6c33986b111c6 0x336e50f8ac099b3 0x1a1466b88f319b2 0x236c5a688ef11da))) (q (q (w 0x22740dd887f038e 0x335e46c8bc30362 0x23645e188ed19b5 0x236266cc1c70e06) (w 0x1d4437c4cc99992 0x287c5bf88e099b7 0x33643398cc9067e 0x335c47888d9055e)) (q (w 0x1b4c0458c80943f 0x287c479873d1676 0xabc5e18cd711e2 0x2d3447782e711b2) (w 0x23b466881c711b6 0x287e3528cca8117 0xe52640c6070df1 0x3941b087a90a06))))) (q (q (q (q (w 0xd8c35587688f53 0x140c6428bca8ed3 0xb7a5bdcb7b0652 0x332615787f11786) (w 0x43a5ccc6af1731 0x188c0ab4cd181da 0x9454a41578d4e 0x335e3048656952b)) (q (w 0x44a66cc76d057d 0x337e0718cdd808e 0x3372670c7431519 0x43a671cb4f1786) (w 0x338e6718ce59786 0x4424dbc9b70ac5 0x2f0c673c2dd004a 0x33ae33284a499d3))) (q (q (w 0x27b62b089ed0949 0x161a676c47f18b1 0x239c37c857f0bf6 0x23c41d783b90ea6) (w 0x158426e84e90926 0x205440e89af0fca 0x23a439584bd0d76 0x1abc66188f311c6)) (q (w 0x19cc34886ab0d62 0x78c6054cc38cde 0x1f942c58587087a 0x204c40e89af1502) (w 0x12f42bf86bb102a 0x238c47388e90d2e 0x237462c83b90b9e 0x2d3c1d785bd0d12)))) (q (q (q (w 0x13a427084950926 0x139e0bf84dd09ce 0x23a447989f711e1 0x197434a8693164e) (w 0x15843f18a7f0d76 0x2d3c62249f78d12 0x238c0768c59096e 0x3b425a4c45897a)) (q (w 0x144c28f88e319df 0x311427389f699e3 0x21fc2de8cc319e2 0x22740bf86890372) (w 0x140c37d44e7835e 0xd8c58b862b0c6a 0x1cc447988f10da6 0x1bf2679c8ed0e56))) (q (q (w 0x13a416d88f10702 0x12942b080d509ba 0x20744d98cf58fca 0x12f428f86bb1026) (w 0x11e423f88e30d2e 0x33cc27386790d02 0x6bc44e85bd1986 0x5fc34481b910fe)) (q (w 0x13a418f8cb689cf 0x1d4c4784cf38d12 0x330c6228cf119e6 0x311639186890b7a) (w 0x1a5c25e851f1691 0x11fc16d88e301aa 0xe24622868108f2 0x16f466184e70e46))))))) (q (q (q (q (q (q (w 0x6e443f868902fe 0x33d2273c1af113a 0x23c2622c17f0faa 0x934479871f18ea) (w 0xe0413c835906c6 0x23b416d8a870696 0x20ec34086790ce6 0x2f0c16d8389188a)) (q (w 0x19e433981b910fe 0x12f434b84790d02 0x227423f88e30a3e 0xbc5d24c45835e) (w 0x23cc1b1806b149a 0x1a0462287230e56 0x18e46044c458cf2 0x2c5c31585030726))) (q (q (w 0x330c67bc36319eb 0x1cc435b88f311e2 0x33e647687230e56 0x316416d82b70fb1) (w 0x33ee25e88e301da 0x125c0ed80b1057d 0x16fc47383b90b3a 0x1bbc31185fb11d2)) (q (w 0x1b1c3b689b50e32 0x33cc3f487e10cce 0xc7c67d856115a2 0x33c467a88f109d2) (w 0x33c634488ed0d56 0x33f629186c9164d 0x2d3c1f7803305ad 0x33fe24b8109020a)))) (q (q (q (w 0xadc47482110fb1 0x239c16d82d70b7e 0x340667f83b91786 0x186422882b515dd) (w 0x159416d82d7041a 0x1f940828b4f0e0e 0x204c40e8495139e 0x34044fb86bb09ba)) (q (w 0x148c349868911da 0x311467888f319f6 0x6bc44e817f09ce 0xb5a577c1b910fe) (w 0x2d3c2818d03841a 0x23b424a86fd020a 0x137468089f6969f 0x23c457786c7169e))) (q (q (w 0x23cc2918cfb19fa 0x21fc2738c4519e2 0x6bc44e817f0372 0x239c1dc8cfe93ef) (w 0x1abc66188e90b7e 0x22740dc887f02fe 0x1a244fb8aef835e 0x20da4fbcc4509ce)) (q (w 0xc7c4d386c90ed6 0x183c32b476b89d2 0x1b1c63a4b4f88a2 0x158c3ef89cf0e16) (w 0x1a24349876b11e2 0x1374307870098eb 0x1dac4788b4f18ea 0x93447986930a46))))) (q (q (q (q (w 0xe141af835906c6 0x23b44fb834b0702 0x6bc44e8cf909ce 0xb9c46d81b910fe) (w 0x5fc5a188ef0d12 0x27de04588e519c6 0x1d1c4798cfb19f9 0xe24577875311e2)) (q (w 0x139c6228cf913ee 0x6e40d7887f113a 0x23bc173868911b6 0x2394671817f1686) (w 0x199456844e78116 0x1da639f876893ef 0x2dea577c73f162d 0x1d3c3604b4f8ea6))) (q (q (w 0x31d63a586c0988b 0x330e0768a87096d 0x2382671c0470755 0xacc32f44e789ce) (w 0x2a8408780230fb2 0x1f62678c0c70372 0x17646184cf98046 0x23cc39388f1066a)) (q (w 0x1c8c36286c119c2 0x30243038c8899f7 0x23cc47883351036 0x33ec477872b0e62) (w 0xe5267dc8ed0e46 0x1aea67fc9ab06ba 0x26d453f86e50cba 0x3152680c7e10fc6)))) (q (q (q (w 0x32c682c6730cea 0x341e27388d911c2 0x23b45658bc31761 0x342627388d91a0e) (w 0x29f4131859303e9 0xb3433d86810df6 0x23840658d09058e 0x262684c4e711b2)) (q (w 0xa43a981cf08ba 0x11c088811501c6 0xee451e81f504b2 0xe9c27985050016) (w 0xacc53e89e317e2 0x23b416382cd0d02 0x236447080cb0116 0xe9a5f8cd0909ce))) (q (q (w 0x126c340848319d2 0x2fc437a8ce993c6 0x23840658d071a12 0x44237ac4e711b2) (w 0x53c6644bf181d6 0x1b0c67285910936 0xabc58382c9058e 0x2f0c3d645918196)) (q (w 0xabc58385910ebe 0x2384065808b11da 0x164637a84e711b2 0xe3c0878cf90229) (w 0x32c3408483058e 0x1a0c2c781f49993 0x4522c7c2c9160e 0x163a672c10f0046)))))) (q (q (q (q (q (w 0x144426780cb055e 0x1bd46788a7d0846 0x164466489e30116 0x163e27388d911c2) (w 0x1646568866513d9 0x23840658d050b1d 0x33a22c7c4e711b2 0x238468380cb09ba)) (q (w 0x442664c4e711b2 0x315c3ec80471786 0x139c46c88e10196 0x5fc66089ec9787) (w 0x44408a80d501c6 0x1a5c25e87d9008e 0x11e4241847f11c6 0x23bc3988cc91786))) (q (q (w 0x23c42c78d070d82 0x236447080cb0dea 0x139e04588e509ce 0x15722c7cae10ddd) (w 0x1a5c28f86bb198a 0x182c0f885968deb 0x2f0e2e686be95c3 0x1292660c8130d75)) (q (w 0x176435f4cc99366 0x269a678c74119d3 0x2d0c4774d058d36 0x139c42e82f31a0f) (w 0x2eb613f8bac9a13 0x27b432d8665197d 0x238c44e84bf0d3a 0x32fe06a80f301de)))) (q (q (q (w 0x126a685c47f096d 0x3143ec4d0d904e 0x2a9a688c8e11a1f 0x344e15786a50202) (w 0x21343ef86651991 0x1afa426c69b0aca 0x2a344774cc98bca 0x139c42e88d905da)) (q (w 0x236c67d8723151b 0x2640e64cfb9a12 0xbb463288d89a2b 0x1b0268bc4e710ba) (w 0x338447747438e86 0x13a4470887f1a2e 0x84a68ccd0911b6 0x1a7c5a04d1b805e))) (q (q (w 0x23bc68b88e09a3b 0x347e68488db1a3a 0x236c1b188ed1911 0x23ba644c5851a12) (w 0x2bc434f85bd0d76 0x197414b862b1916 0x2c0419886e906ce 0x1b7c4768c890616)) (q (w 0x1f844da868b0b0a 0x15843a387e314fe 0x217468f887f032a 0x236c67d8d1909ce) (w 0x236c3a38a8d1a12 0x1a7c6784a8d9a12 0x21fa546ca8d11ce 0x322627488e11a2e))))) (q (q (q (q (w 0x1f641078cbf11d1 0x29940ca830b1602 0x23b468b8d0f10fe 0x139c42e82ed11b2) (w 0x342446d8c89005e 0x45c157806b11c2 0x2a3447782ed11b2 0x342446d84e710ba)) (q (w 0x1aa43a14a8d99f6 0x12fc26188e311de 0x33d23a1c4e710ba 0x1cfc645c3630d56) (w 0x23b43a18a8d11e2 0x1f623a1cd0911b6 0xb6c16c80a1005e 0x32fe1a18560951b))) (q (q (w 0x1c0437d84dd0d8e 0x2274126818b04c6 0xd2c1b0835f06b2 0x16bc6184cf191da) (w 0x130c6788a8d0cde 0x1d0c479872b0d26 0x342446d8c1b182e 0x217417688d9055e)) (q (w 0x342446d875309ce 0x20ec0c58c9899e3 0xd2c1b089a7113a 0xe4415588469933) (w 0x158467dc17f033e 0x322464c883b0fca 0x1a4c3958cf111e2 0x236c3a188f30986)))) (q (q (q (w 0x345e273885d1a12 0x23c46448c9919f5 0x130c349872b19e2 0x236c3a188f311de) (w 0x33ee273885d1a12 0x114c30185bf0c3d 0x16145ab445588aa 0x2c40af81429a33)) (q (w 0x180c20d8a65011a 0x321442384551a32 0xbb446c88ed0556 0x23613884e710ba) (w 0xe4432884750399 0x4e4146808d0287 0xd5c19185bd02ba 0x200c3d187ff0d76))) (q (q (w 0x1dcc53f879b0f4a 0x1f8c11f878f0f06 0x17ec12a82fb0fd2 0x33ec4dc8ad10ac2) (w 0x269c38382710c32 0x1a146448c991a2e 0x22ec67888f10d92 0x342446d855b11d6)) (q (w 0x1cac34984c305da 0x2174477874311e6 0x654568408d89ce 0x21fc36486851912) (w 0xc2c19a833311e2 0x130c39588d9011a 0x139c42e88ef05da 0x1d0c4798d0911b6)))))))) (q (q (q (q (q (q (q (w 0x342466388da811b 0x94c605408d811a 0xa3612e839282bf 0xc8e25187d30b45) (w 0x23ba20dc47f0925 0x217446d82f31a3a 0x2eb4576445589ce 0x180e53b871d0e36)) (q (w 0xabc3528b5d0965 0x227407c8ac11a22 0x11544798b1d0a46 0xbcc46c88ef0d4a) (w 0x217447688db05ca 0x1156046851309ce 0x23458e8a350eb2 0x1d0c67084548e87))) (q (q (w 0xb6c34084b48e87 0x2f7444e477381f2 0x1e6e4798b1d0a46 0x1e8e1578a8d14c9) (w 0xbb446c8c150f35 0x144c22a874311de 0x236273885d011a 0x19e4050849511c1)) (q (w 0x15b429b871901fa 0x180c5d6820d036e 0x45c355806b172e 0xcc404688e50e92) (w 0x2c04273835f055e 0x2d4c473445591da 0x83c13988e90b7e 0x2344728bad05b2)))) (q (q (q (w 0xb0c55d88e68e87 0x1abc4748b7f0b7e 0x23843a186710ce6 0xcc418588170b7a) (w 0xd7c157833511e2 0x115447988ed1602 0x1f4e1dc84928e87 0x1c1c1a982531689)) (q (w 0x14b438f858b0b0e 0x204c44e89af139e 0xb5c35d80f5102a 0xebc106857f0b7e) (w 0x1f4c24987d911ce 0x1abc47188e918ae 0x237445d86730d62 0x23b4580835f0d0a))) (q (q (w 0x23cc36486930e4a 0x138c27584dd08aa 0xcd4478874311c2 0xb2222ac33310fe) (w 0xb641068d0f1a1a 0x1d0c26e88e108aa 0x2c041af82af0662 0x234472875d11da)) (q (w 0x3cc07d87d888ab 0x115426088e31872 0x2c04273885d06be 0x1e8a22acd0711da) (w 0x1d0e22a83630d56 0x84a3ecc35914d1 0x1f6457d484784e6 0x23b41ca839b0fb3))))) (q (q (q (q (w 0x13ec38048e988aa 0x2c762388656951b 0x2d742584b538b7a 0x14b447186b108fe) (w 0x33b44714b7f8a26 0x2d4c5bf806d0982 0x1d6c4778a8d11e2 0xd64687824d04c6)) (q (w 0xabc57d8a6506be 0x2174476834b070a 0x1d0c479845509ce 0x23a40db889d11c2) (w 0xb5a3a1c08d11ca 0x9341f5876319f2 0x4c40058309079a 0x209c27684f90ade))) (q (q (w 0x19bc33981f50fa6 0x1e8c12c8d0f018a 0x23b41578afb14ca 0x23a40db81c111c2) (w 0x1d0c1c9808d11ca 0x4f40b1445588aa 0x23943ae8454827b 0x1d6c4774163811a)) (q (w 0x21740b188d905da 0x58e04688e509ce 0x342a22ac33d158d 0xbcc66a474381f6) (w 0x234472816311b6 0x27b2046c4e710ba 0x137c28a816388f6 0x1e8e238857a89cf)))) (q (q (q (w 0x23a61c98c4d1719 0xe9a5a9c5810d05 0x1c725bfc2c70566 0x61c4f64b8d8c56) (w 0x11c42b94b978a3e 0x32661dc89329913 0x16c266ac4770af1 0x188c38b4cf18796)) (q (w 0x14ec38e4cf98d4e 0x13ec4934cfb8c52 0x341ce4d079282 0x341e3428d069a13) (w 0x34360dc81af0261 0x442687c26303e5 0x1ab45034d1180a2 0x345e19d86fc940f))) (q (q (w 0x1c7268cc3b9092d 0x24d268fc6290a9a 0xce437d4d21940e 0x12d422284b69a47) (w 0x349e35184b49a4b 0x6b60d6804b0215 0x34a624a8423092d 0x168a61fcc3f0929)) (q (w 0xc425a4d2b8c32 0x1a8c23f8d2d8962 0x34c601784b69a5f 0x1652699c01511b9) (w 0x32c47b4d358772 0x34e602282389a6f 0x298a69dc47f17e9 0x34fe23f8d3d8192)))))) (q (q (q (q (q (w 0x1bf26a0c45b07e5 0x5fc2b04d438cf2 0x62c2b04d4589ba 0x35261e983ee9a8f) (w 0x195a6a5c0cb124d 0xee424d4d4d854e 0x121c0574d4f8196 0x354607080bd0566)) (q (w 0x34226a9c4830929 0x181c6374d098016 0x342649b8d0898df 0x34626aac2750ca5) (w 0x1d545234d578906 0x14c436c84da9ab3 0x1104221871c9ab7 0x1ab41e785b89abb))) (q (q (w 0x358605f839c9abf 0x2b726b1c487140d 0x1444964d658bca 0x35a63a589e69acf) (w 0x19526b5c0c91495 0x110c3274d6d88b6 0xfa26b8c6571adf 0xf2422d85db0772)) (q (w 0x35d6316864e9ae7 0xffa6bbc3cb07e1 0xf441ce4d79808e 0x35f6022839c9af7) (w 0x15826bfca2b11ed 0x35743294d818a3e 0x361623f89b09b07 0x106a6c3c0cb1495)))) (q (q (q (w 0x35e41f74d898772 0x24dc6218d09158a 0x281c02888649af3 0x2fc4934d8b81da) (w 0x135c1ce82b7015e 0x35e424284b518b2 0xfca6bcc0ed0d62 0x35e66bc8d8d88ce)) (q (w 0xe7415b84871b15 0x12d26bccd79008e 0x19f42ca4d8b890a 0x251467b89409b1f) (w 0x1cdc3958731121e 0xe7267bc9370e46 0xb6c16b82b7004a 0x35f405e8af89b23))) (q (q (w 0xbc417388dd11ee 0x35f615b82dc95f3 0x343e2cc8d0f0b29 0x11c41f94d938cfa) (w 0x7bc6a582c89b2b 0x23dc15782f111ba 0x36444ed4d4b85ce 0x228c5f286ab01ca)) (q (w 0x24ac28e851f128a 0x37c1ce4d919af2 0x280a6ccc0231b2f 0x19cc26e817f19ee) (w 0xe8424b849b021e 0x24ac25e86970746 0x11c1ce4a039af2 0x36645018d9b817e))))) (q (q (q (q (w 0x24bc6a5890f1b22 0x1aac4a24a03924e 0xfca67bc72b19ee 0x36660bf856508a2) (w 0x44c05f80e90739 0x280c67b8d99022a 0x12844d987df124e 0x12f46a5890f1b22)) (q (w 0x1a5c1d183a1125e 0x365a501cd791256 0x34dc4934cf781d2 0x4440e3890f05ce) (w 0x34de5018cf70226 0x280c00a80510115 0x82411b408b9a6e 0xa9c15a8b769407))) (q (q (w 0xd8c1cc8157190a 0x250439289450d56 0x2dde391893716f6 0x337269bc0bf1aad) (w 0x288449e4cdd81d2 0x3a4673408b8116 0x22e2ed808a99cf 0x2dda6a5c0bf1af5)) (q (w 0x1cec37c4b77838e 0x18826abc6d30c0e 0x1ce43604d7984de 0x228c3118ace9af7) (w 0x144c28e851f128a 0x1cac60e4acf8d5e 0x1abc39187310e6e 0x33dc16e4c1d926a)))) (q (q (q (w 0xa7c149824d056a 0x237410480510472 0x307435d85bd0b8a 0x2b3c25089b31026) (w 0x24dc1d089350d5e 0x12f434386970746 0x7ec4fc88a2959f 0x202c4a2851f01aa)) (q (w 0x2a0456a84a1094e 0x1a5c1d183a11366 0x2512253c5bf097a 0x1cac4a0890f1916) (w 0x1aec39187310e6e 0x2b3c2df84a71026 0x24dc34b8687097a 0x1afe3a586be894f))) (q (q (w 0x129c4fccb431279 0x125a045c08b1266 0x24ac23f8c591ac2 0xd8c16b408b8116) (w 0x30762df8d20959f 0x171449a820911b9 0x1c4435d4cf78b7e 0x22e04589268e23)) (q (w 0x34860458b4d125d 0x34ca6c8c05107e5 0x34ce045892f00a2 0x4540748d61124d) (w 0xb9c4874d978226 0x34cc6cb8d99838e 0x348449e808b125e 0x348610482dc8117))))))) (q (q (q (q (q (w 0xe72699c0cb0591 0x29f4241867319ce 0x23dc15789270196 0x27444a0408b8116) (w 0x86c49584dd1a0e 0x19cc358835113c6 0x243c56088a30e5a 0x1eb40e381b1128a)) (q (w 0xb1c1858939021e 0x22c49b80cb160e 0xe76493821b855e 0x1ac401280271985) (w 0x365e6cc8cdc9a0f 0x365c6b08d99021d 0xe7447b89271272 0x3584088439d8116))) (q (q (w 0x11fc25b8c5907c2 0x24ac49386b101da 0x22c1ce892f097a 0x365e1fd8554873b) (w 0x35fa1cec39d13f1 0x23724fcc2e715f2 0xb9c171893d1446 0x129c10d892e95f3)) (q (w 0x288c358893d1256 0x2c1c3d681f51582 0x23dc15780cb1a66 0x161449b890f15f2) (w 0x44c0228d608437 0x33ca57cc1c7021e 0x295444288a3030e 0x32c6b080c911ee)))) (q (q (q (w 0x30742898d11073a 0x24ac358847f096a 0x24f457c892f094e 0x1ac45944af99446) (w 0x32dc4958513183b 0x1a2c1ce85c5094e 0x13a40bf8af911ba 0x71c49781b9110a)) (q (w 0x1d6436048858436 0x43c6cd81128d83 0x86c663893d110a 0x22161f081108437) (w 0x221406582eb11ed 0x12dc0458af911ba 0x2992442c47f0d62 0xc5418d88f7142a))) (q (q (w 0x71c5b34af98616 0x22144954b67926e 0x331c497893d094e 0xc2c57c890f16ce) (w 0x2ddc497421b8436 0x129e663893d0e62 0x243c39989e71279 0x326410d8723094e)) (q (w 0x1a1c5ea421b8116 0x23dc49982af1a66 0xe941cf82e713f2 0x251c53b8832873f) (w 0x336c6b084250c1e 0x1aac36984fb110e 0x1cb439b8945125e 0xe9604589370e46))))) (q (q (q (q (w 0x20544a286930d75 0x32c58387ad0d0e 0x23dc49989af055e 0xe9417389f9073e) (w 0x86c4a0839d126e 0xe960658c16873f 0x34a422284f31a11 0x11fc25a84b7092a)) (q (w 0x129e10d89410d62 0x228c0e387550f51 0x128456a852d125e 0xe741d189370742) (w 0x2ddc395892e8f53 0x12dc6a584a6910b 0x1ea449586b108fe 0x221435d88131366))) (q (q (w 0x23dc344839d0d26 0x25041cf890f074a 0xa34506439d8436 0xad413e8503049a) (w 0x2bbc39f82db05ae 0xe744a286ab06c6 0x250449b839f121e 0x35a449e428d8436)) (q (w 0x86e10d8941051a 0x237433f8a710b6d 0x16fc2e282dd126a 0x24f41dc893319ee) (w 0x86c2de808b0d86 0x24d42df8c98851b 0xa3435286af127a 0x22c49c821b0116)))) (q (q (q (w 0x86e2e686be8117 0x442146c6a516a9 0x22c493439d9ace 0xe7e29d8c408117) (w 0x49e2448127015d 0x129e355837505c1 0xef23d4c1ef15a5 0x3282442c3e9084a)) (q (w 0x23763a283f708be 0x254c005800d0fb5 0x24d61b78bda9267 0x2506280805f02a5) (w 0x27e60f782b10589 0x8e250bc28f142d 0xb6257cc2050526 0x9c1ed4b678d5e))) (w 0x2dde1f483f3088e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(5,1053962173398220935),(6,1053962173398220947),(7,85771705958428),(10,1843241),(11,77379886544978794094362783),(13,108203214755541699262603271),(14,9445881511203122577584),(15,1468220762757849127),(16,954848893111279751),(29,123705259655192),(43,91819959591047),(48,68009641365164960433545370),(51,869298644079460476),(53,140200686010534),(54,38388007003775639510253630),(69,1253443),(70,1376296),(74,435807185773826451725500874887),(123,1117010915759415416),(128,1107989973884395655),(139,140200686035094),(140,9076838540034976899143),(143,63475173286816934754680979),(147,8080475631340185878675),(151,837756402579759253),(158,5801001907481576369783034735730710),(160,954849988259815447),(161,323988030240682755757852083229603596042392),(171,1148546563343655089),(175,37480722203628425615786021),(177,21270041497080665636306441369171525654),(192,136353871487096),(214,6235715653377287422097),(240,16711950551),(244,10773389459995748507652),(254,9482639885309171630216),(255,1324083581899038726),(261,8523422681736242331783),(267,14228332695),(268,3449191),(269,139104933036263),(270,98966315393076),(271,1148555359034204353),(287,14499618255385133416482),(299,130870204740245898366582796),(325,99516071190662),(326,2040037),(330,1053948428160475281),(336,869298093987987519),(361,6494006103054195196039),(363,12752044182),(367,135252682383510),(401,19608344260406572436277187413438677014),(405,1053946228801650845),(407,1139539361270186141),(417,106692426519498125117997118),(429,1053948428495978655),(430,1148546560793501868),(459,77078097798422107753013405),(462,8412530547010913353876),(463,9445881522749001441487),(466,1139527816666587289),(467,13221642374),(468,13355860102),(469,14161166470),(470,15234908294),(472,846776247694581907),(473,178125984538628),(478,125358554316997),(482,1468220762757849094),(483,1468229558850871302),(493,1035945575865442438),(506,15053020595190753755202),(508,13758513286),(511,13892731014),(514,14698037382),(516,14093884498192089227295),(518,2596457951153310035264938969800781),(525,120960709206212),(531,108313439338637),(542,487342838059039030530517150028707184369696),(554,125906229502109),(581,9076856547839504171159),(583,139654620700759),(591,106114013454486),(593,12617996333166656798742),(595,1148515772655722646),(596,12618009843414641926169),(597,1040435979675148435),(601,122060220711062),(604,3547457),(612,126941712488478997090025498),(627,2596457949944125916191783693582358),(635,1139531116677685405),(641,1139539361538744494),(645,1153060606586618013),(693,1053948428361777309),(696,2596462903819534190048024063115295),(705,15436906723),(710,107600485893723258083909700),(711,21270183520993844115684454984462073888),(712,1427417853497886287820331148575534319357132822),(725,9445795942258902958247),(726,9187586565073144701154),(727,1153060609606852796),(769,77380661402828025145737388),(770,1639378441399271468),(779,1135037413527748780),(783,1648378493358686254),(784,1648386740299874350),(793,1144045712428351662),(815,869294245831483545),(821,12617996333166656643094),(822,126035018231867610875183154),(862,17114800360),(863,139104933036264),(864,16712122561),(870,114852675792886372512522269),(878,1144052860663316666),(880,1135011022027219100),(888,77682819070750989487849650),(890,21270102391354220583183144566752149535),(902,14093889002892771967038),(903,1139540462862303419),(904,108505815221896271958442072),(905,1157563659545428159),(910,1153061708313116862),(911,115457138711705833821421599),(929,1108003720128938119),(941,16711950529),(944,127008693616775),(945,1153027620096827559),(946,25942836127355921462632720756362311845709443399697),(947,7748447747163028619411),(948,1148557008905445536),(949,21270224108098995141709980496512327709),(950,3547445),(951,124826092412252981700476978),(952,108505372423467962206814244),(953,1108007568553787551),(954,3252501),(957,3547417),(959,1144019871287582878),(960,66497856833787026402869393),(961,3547421),(962,9445881518900173586611),(963,3547423),(964,3252517),(965,3252519),(966,15771836567),(967,14352044302795457003554),(968,14352044320389790793794),(969,127008492937429),(970,14905446625006743552034),(971,15089914065743839068194),(972,14499618272979467206722),(973,76773910803985302521897000),(974,3416373),(975,3481957),(976,3252537),(977,140752589668512),(980,125906229469332),(982,1148546559988039830),(983,3187015),(985,2804215866271247515654),(986,3252551),(987,14794766178158820032578),(989,3318097),(990,14942340130748496445506),(991,14610298737421724516418),(992,129661795582611912733114394),(993,15771779206),(994,9798991907),(995,32039854998555396720312336),(997,9798991979),(998,17613853160286055090968586459025743899),(1000,136351522684969),(1001,125908847075538),(1002,3514711),(1004,8633945526240131063985),(1005,14228275334),(1006,105562915258432),(1010,3514721),(1011,138548264091772),(1014,136349642825769),(1015,3449189),(1016,76169411045732989051043988),(1018,107901352330105554903859260),(1020,1108003719927218247),(1021,1153045213557817503),(1024,269902968788186869195566759980),(1026,139647775719550),(1028,1837529677708247086),(1029,108203325436006141721624614),(1030,16712007911),(1031,117657543163990),(1032,83572682702872),(1035,38388007003775639376035900),(1036,1053969319149797526),(1037,77380661434353220591280309),(1040,123155101302880),(1041,98965845491764),(1043,959375034069352613),(1044,80274013601808),(1049,9445881518899099844780),(1050,140199880548505),(1059,1035925232349929606),(1062,174245675325580069713905954871085455630358),(1074,8486470663286946070681),(1090,8744801651410431770822),(1091,9445881522747592056980),(1106,86871217586206),(1121,120960574455942),(1134,77078319213415630957715663),(1135,1139534415078260870),(1140,9445786914167585112236),(1148,125908377272456),(1160,125909182619784),(1172,8412530547011920109716),(1174,1026920232789541012),(1176,1117012568181407864),(1177,119860996194508),(1178,77078245219249011094184093),(1180,13221699735),(1181,1044962122311188646),(1183,1153050160420790432),(1184,68009641239055374371422353),(1185,1044962122311188649),(1187,9408893443614701092999),(1231,103366958043227526810714191),(1232,1008923978503233625),(1233,5132068674705623946038599567777845),(1234,115759001083088888255889430),(1235,115457138711705835902058558),(1236,14093889002891698135102),(1237,1153027619627049120),(1238,9408852908468268966048),(1239,3416421),(1240,140202162667727),(1241,3383639),(1242,3416445),(1243,115154907121677145612091424),(1244,21270183535851542844599138460688384032),(1245,2596457951153199336783898911285280),(1246,1071984270166614182),(1247,38884340957047103400135936313234882695),(1248,9445872513899875238061),(1249,544759509646406076895413289100),(1250,138003474981012),(1251,9445872506202152935572),(1252,1153061709319864540),(1253,1148539965200285846),(1254,633902378211967181993612247199),(1255,3383679),(1256,2596462903820604222816333502840863),(1257,56826191963905616159858828),(1258,123709488226454),(1259,1067452076055625780),(1260,1013397337601654920),(1261,869282149525799048),(1262,108203214782563847118823494),(1263,115759370139584047006679128),(1264,1148557007965921468),(1265,990909030104211609),(1266,9150310206077084893214),(1267,2097401),(1268,140204712886460),(1269,1148557007965921461),(1270,21270041497080665636292930020198055958),(1271,21270224100671354684636769964616515616),(1272,2040039),(1273,871546361242042792560269205536),(1274,115457101795697489711996990),(1275,21270183520990519459000050312175648800),(1276,1031427681311695017),(1277,17181909161),(1278,9408560140953761005710),(1279,140199679221910),(1280,1062975421309026473),(1281,1044962118485704840),(1282,118210252128406),(1283,127008023134358),(1284,115457138711701987074490451),(1285,120960574963917),(1286,1153061709319864508),(1287,6863004042621361627236),(1288,1148557008301686972),(1289,8412724170455587283040),(1290,84122639171612),(1291,1053948428160475305),(1292,120960574922900),(1293,1153027620096778400),(1294,140752589652128),(1295,16980582625),(1296,2040040),(1297,2039977),(1298,1116976830227611700),(1299,1153060608197492924),(1300,1153060608666992819),(1301,959366236701114504),(1302,108203214782563847118823462),(1303,1143998427991883828),(1304,1013416031782568096),(1305,2150158270771006118241827568320546),(1306,17181909207),(1307,1107983376210641031),(1308,103366241001619),(1309,117110606307475),(1310,125355601207437),(1311,16712122537),(1312,1153027620231151785),(1313,14430036114),(1314,846776247359185044),(1315,9445872513898734166197),(1316,9445881489758954447001),(1317,120960709206164),(1318,140200484683926),(1319,140200686010518),(1320,8560185559446818193543),(1321,104464947265671),(1322,106114214781063),(1323,135252682129555),(1324,9445872513898734067869),(1325,113260906135695),(1326,77380587561800835915980974),(1327,5866771764703841648776),(1328,86321931657268),(1329,1139527817807241364),(1330,12617949332),(1331,127557107761288),(1332,1053947328648847525),(1333,136349240836216),(1334,990909029164490899),(1335,117111746961555),(1336,127006949056662),(1337,139100368904340),(1338,104465350074518),(1339,140203437580460),(1340,6641553030194527731764),(1341,725165861937872960),(1342,959382182505652377),(1343,3449209),(1344,3383655),(1345,113260906021007),(1346,115457138711701986202050622),(1347,14161330326),(1348,9335052421375286984858),(1349,140199679279254),(1350,9445872506202488479932),(1351,9445881507353287975065),(1352,127005405552775),(1353,1144045712428294318),(1354,9076843046387410083975),(1355,77379886544987041975279776),(1356,9224371956933029240979),(1357,8560158544446727987336),(1358,1153027620230996128),(1359,9445872504002324045993),(1360,869294244422164616),(1361,118209446723734),(1362,747686059501060243),(1363,136901949825174),(1364,1044941227764793480),(1365,106114214838408),(1366,139648245620862),(1367,9445872482559699689625),(1368,17181909224),(1369,940873120095352198417036574749),(1370,9076816019291618558130),(1371,117111746961556),(1372,87971199107217),(1373,1044961022799683748),(1374,5829855727766254919704),(1375,3449175),(1376,76775866397561095762133140),(1377,9445881522749001547998),(1378,14430027923),(1379,125906699329709),(1380,77380661366797577248817318),(1381,1139539361270243502),(1382,124807187701924),(1383,140200685912214),(1384,21270183535851542438757256940415844384),(1385,12148048020),(1386,103367843486943064869191750),(1387,9335097462319832735940),(1388,62871706505693199774892168),(1389,77078319289954831235776660),(1390,16712007895),(1391,128654874362028),(1392,1044961022799421613),(1393,1153027620096925856),(1394,77380034150470326601253037),(1395,1153052362061512877),(1396,103670111835338168452448288),(1397,633901471222454571343560704204),(1398,140204578291884),(1399,9408979023553499766974),(1400,633901471222454571343560442028),(1401,67102393593621030745907350),(1402,114854926309179113775988828),(1403,940873120095352198416701169733),(1404,1044962118888398984),(1405,12617949348),(1406,8634116660276118233255),(1407,14610298719827390726178),(1408,1053948428361834670),(1409,75566055071195379098968221),(1410,9408830389920510238877),(1411,99517749108884),(1412,9335097462319832473764),(1413,115457138711701986000486451),(1414,869298093987987615),(1415,871548476862227120910640586777),(1416,9445881521099734106305),(1417,12618253041644019048518),(1418,135252078149695),(1419,9445881522749001547966),(1420,2596388618048038957796489825615894),(1421,7674624745369370738828),(1422,1153051262550024368),(1423,1126035161941188755),(1424,64383048328718116948459667),(1425,1040437078246555688),(1426,174245343525695835658299448855886597185565),(1427,2596457951153051749317209468690461),(1428,1108007568553975958),(1429,135802303979668),(1430,92919471218836),(1431,8633945520741901779092),(1432,9445602264932722991264),(1433,118211795779732),(1434,1153060604975915181),(1435,1153052362061488304),(1436,1035943924047462534),(1437,1148546559786713238),(1438,125356205211813),(1439,107601666485341776270606372),(1440,2040054),(1441,249),(1442,2576140873485644109582156943425570),(1443,62870636662092569238446216),(1444,21270102396309607776046933785061244950),(1445,1116998821601337464),(1446,2040033),(1447,139103925969056),(1448,968391031027835033),(1449,9224480049372071608498),(1450,16712122597),(1451,1026924081684324520),(1452,123708347064456),(1453,995397782700515474),(1454,135253286338695),(1455,125358553636981),(1456,9445881513402145570985),(1457,1013430327111630998),(1458,127553617715336),(1459,127006345150630),(1460,16712007905),(1461,1153027620231045280),(1462,9445786914166779674781),(1463,1153050160420618397),(1464,1153045214430601376),(1465,1153060607928934560),(1466,1153045214095073440),(1467,8818588628804915822788),(1468,138001327235220),(1469,1153060608532816032),(1470,1108012513872961695),(1471,887312492832915590),(1472,128104648736933),(1473,1144052852475240513),(1474,127006345150639),(1475,108206203191132585085149222),(1476,810733703222796349),(1477,116009819357330),(1478,1153061707239112879),(1479,75564874335441879278280861),(1480,1148541614467629206),(1481,105563385159744),(1482,138553766912117),(1483,21270041497080061025804663764105273366),(1484,127005539614855),(1485,17181794424),(1486,129204764221589),(1487,67102393539577835217404049),(1488,115457138711704184554004511),(1489,9371810785588952809630),(1490,77380661420818231446536326),(1491,136349710737528),(1492,117112149942406),(1493,314474553190408551085539557407),(1494,135255970693295),(1495,1153061709319389359),(1496,135252078354582),(1497,127006345175190),(1498,9335183033458511675542),(1499,5152348607824438893447452923510934),(1500,9113493297818653327507),(1501,8117526758668903809158),(1502,125356406153333),(1503,1148546563343458440),(1504,1148544910586355878),(1505,140754200477927),(1506,9076870068535266394281),(1507,1148553160413692073),(1508,9445786914167584981137),(1509,1153027619291521184),(1510,990909030103941189),(1511,609120303021354518607889006727),(1512,633901773306308479369782558880),(1513,564567155771003225575670390932),(1515,9445881522749001416894),(1516,77380587534779238151790760),(1518,118210453479583),(1519,9150553440594842026014),(1520,871548477969045275582340005917),(1521,9445881522747390746814),(1522,106115690905630),(1523,77078171589914098054824056),(1524,1153060607593251003),(1525,1148557007630377119),(1526,936862535100989575),(1527,990909030104211613),(1528,968358042457407623),(1529,9445872513899875115196),(1530,139102516822221),(1531,9150589481488032718968),(1532,981897982156210240),(1533,1144034165945630846),(1534,9408979023552426025150),(1535,9408708775685859311775),(1536,945824880326280696910781571103),(1537,13135108664975164244003),(1538,1144032512986726526),(1539,117268165960611931365933084),(1540,1148557009039663292),(1541,37480722203628425615786028),(1542,9445872513900009193649),(1543,1148557009711120606),(1544,9445881522749001416863),(1545,13134604256868827963428),(1546,140202632290485),(1547,139101174407316),(1548,107598678076773038438522948),(1549,139101174407332),(1550,122060220833942),(1551,1153061705292939440),(1552,77380587498732848476881044),(1553,14093889002893308944478),(1554,14093884495993535733819),(1555,141295700901952),(1556,1071986469256954001),(1557,9076870068535266394327),(1558,63477776523861256272513163484692340768),(1559,990910129817165981),(1560,77380587620352029118341288),(1561,9408965512754148131006),(1562,1108012516356300950),(1563,108203325463028289376133158),(1564,118210252152982),(1565,115459463005963822713192542),(1566,1135012667871666273),(1567,76170591758968490734878868),(1569,1053962174002200775),(1570,139104933036225),(1571,1108013067185963183),(1572,140204712566957),(1573,981902380337037398),(1574,1153027620096835759),(1575,1153027620096835743),(1576,4219251282054889266484086431613062),(1577,1117014767808692344),(1578,7859258830839765860500),(1579,959382181498912915),(1580,14430126215),(1581,959381083598143624),(1582,9408956488511254487160),(1583,9408979023553231569077),(1584,9150553446643297149048),(1585,9408947491757964665004),(1586,117110941851805),(1587,1153027620096835647),(1588,1044962121573073032),(1589,136354073288824),(1590,1130528863346401448),(1591,1153060608197230779),(1592,8634058124478226407570),(1593,9076843046385531347110),(1594,16980582646),(1595,77380587633866126401118382),(1596,21270224108098389977810386484313161760),(1597,2576175539736011340464119670374431),(1598,77380661402821424921804959),(1599,119688342092277903713206338),(1600,1153060609606852828),(1601,106393626163482031922282528),(1602,128655813984433),(1603,1153056760309465214),(1604,140752589668572),(1605,1153061709319848129),(1606,959366236432547868),(1607,959376134184804486),(1608,1044960472104222856),(1609,959382182505652371),(1610,124826313813717562738720830),(1611,1049456924973129909),(1613,936857587298787463),(1614,14899929223),(1615,115457138711705835902189662),(1617,9445881521099733713071),(1618,1153061709319676109),(1619,7674633752569565028492),(1620,9445881521099733590175),(1621,8634035592734449189021),(1622,108203214755541699263078479),(1623,4219216619733272771506475107418176),(1624,7084310912915574169664),(1625,1107989973884592297),(1626,9408947483511157833926),(1627,174245343505413428170378652231382816227360),(1628,940873120095352198417774813237),(1629,109411541622918),(1630,981886983952621719),(1631,21270224100671354205007912149505785888),(1632,124524082331790108523298904),(1633,1108003719122043033),(1634,3088737),(1635,2040001),(1636,17181909238),(1637,139104933036257),(1638,1035950524204638342),(1639,15503909011),(1640,118208238657684),(1641,1153061709319880894),(1642,9445746397716004733073),(1643,9445777926760882086064),(1644,130870499888153826834022420),(1645,1139548160517742812),(1646,10738671751),(1647,87971601784967),(1648,17114800321),(1649,116008745582729),(1650,87971199090823),(1651,1107983375136882823),(1652,140754200477925),(1653,103367696007569365969592342),(1654,14430150791),(1655,1108007568553951385),(1656,9076870068535266394319),(1658,77380661434359820412526782),(1660,1153061709118496990),(1661,1153061707440578750),(1662,316951038063953030823784210461),(1663,77380661348762287347245216),(1664,7160007540522493214503690683777112),(1665,104465349918855),(1666,115457138711705834291388478),(1667,118207768764551),(1669,1108003720128938134),(1670,8043649699386536173714),(1671,8560320698773868544168),(1672,92919001432212),(1673,136901949825159),(1674,37222603058978762911321896711393214600),(1675,9445872513898734166173),(1676,125908377288852),(1677,1035923583082487959),(1678,2089209),(1679,1153061706232479903),(1680,1108012513872912534),(1681,9445872513899807908013),(1682,1108003719927685270),(1683,1121518367436062870),(1684,117112082899092),(1685,108207678930658481849253958),(1686,1108007568553951367),(1687,1121518367436087431),(1688,9076766473646993891463),(1689,959366238378950809),(1690,1062977070778040533),(1691,125908376821907),(1692,8560081976655523029127),(1693,139102651064525),(1694,1139527817807241369),(1695,1139528917520195737),(1696,127557241962632),(1697,1153060607593439420),(1698,106393626312117862257115224),(1699,871548476862227120910640603161),(1700,1044962120297414791),(1702,9445795942808658911401),(1703,1031445275242569881),(1704,968373436022988947),(1705,120960574455955),(1706,9445804952206936891567),(1707,140204712960220),(1708,9335178524913699397813),(1709,9408852908469007302810),(1710,1153061706366836926),(1711,1071984270166909094),(1713,127008022642835),(1714,2040023),(1716,2072825),(1717,990910129816969369),(1718,1153052362061504688),(1719,9445795942808726134960),(1720,1153051262549876912),(1721,125908511531215),(1722,9445795942808591663279),(1723,1044962121103302792),(1724,1648386740299874343),(1725,140204713124086),(1726,135251071516819),(1728,871548476862218111512295505951),(1729,77380661366800326631866544),(1730,140202162692303),(1731,990910129817165977),(1732,125908847091925),(1733,1108007568822427798),(1734,127557107744904),(1735,1062977070777917636),(1736,1044949475913965721),(1737,8560320690527531335848),(1738,127558449922184),(1739,9371954918370355814558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c25eac4910779 0x1ab461a4bdb8d4e 0x188c35385b8986b 0x8ec13982369883) (w 0x169c13781fe9933 0x16044a14ca18b46 0x68c0c8884299e7 0x2af60d08abc99ef)) (q (w 0x342619d87530e01 0x1c3e126832f0e1d 0x21cc005800d1021 0x120c06287669a97) (w 0x334e53b8cd28ecf 0x1be413282fd0499 0x12f42b04d618dfa 0x3940404d678e6e))) (q (q (w 0x20654182d70052 0x32d635484851969 0x2ace364831f1565 0x1bea679c5cb19e5) (w 0x282a6bfc6770676 0x1ea44654d9989f2 0x366e2e185bf1176 0x3676274831b15a1)) (q (w 0x367e16380a10f89 0x368607480df0f89 0x23126d1c0c51189 0xd7c6594da58196) (w 0x36a629185609b4f 0x23142f380cb18a9 0x20543368479055e 0x1b242de87250d76)))) (q (q (q (w 0x234c342869303b2 0x12da62ac1d71686 0x32c1ce4dab81da 0x231c46280ed0bb6) (w 0x234c1578c55097a 0x5445d4c559686 0x315662a88c90bce 0x186c3c8847b0789)) (q (w 0x1ebc46685a50b4e 0x17f41d987b10b9e 0x2a044658c030b16 0x204c2ed89af0cda) (w 0x40eb81d5102a 0x23040ec81d3000a 0x1a4c34285bd119e 0x1d0c3e240018d92))) (q (q (w 0x231c3588c97158a 0x16f400086bb0982 0x234c39286930d0a 0x2d0c62a885b118a) (w 0x1607d8a368003 0x2c1c1128a7705b1 0x1aac15788d10592 0xf1617988be8767)) (q (w 0x216c3e2820700d6 0xabc1d980cb018a 0x446b8b4311a6 0x1ebe17a885a8767) (w 0x1ec65a188d30196 0x2c1c3d68a770201 0x1aac15788d10f62 0xb245838b808203))))) (q (q (q (q (w 0xabc08087c5018a 0xecc45d800111ae 0x1d1c38c4001918a 0xece17888be8203) (w 0x2d0c46988c5074a 0x179c45d800111aa 0x179c45d82f510b6 0xe72000cb4311a6)) (q (w 0x36943d487b1855e 0x2f43e248cf9b42 0x2e066d187c4946f 0x315615782dd040e) (w 0x8e416187d90789 0xb3c3e28023046e 0x45a188d311a2 0x1f6605088cf10b6))) (q (q (w 0x1f6416c802f0f89 0x1f661578c550142 0x8e417982a7117d 0x28416a87c50046) (w 0x233c42d87d90002 0x159262acb4311a6 0x2114464851d033e 0x1944228847508e2)) (q (w 0x16942fd8619054e 0x26bc54087e51806 0x1aec40a8813103a 0x1a1c26081d903aa) (w 0x23a264bc8cb0b7e 0x7bc64b8723054e 0x234c46882c303d6 0x233c42d80011686)))) (q (q (q (w 0x231c35588d70d22 0x1f6435788cd0d62 0x23a61af8a748fb3 0x23443ec82c51602) (w 0x8ca3eccc55055e 0x1f641e24c5584ea 0x233c42d8b4311a6 0x233c179885a878b)) (q (w 0x3f23eccb4311a6 0x1f126d1c2070152 0x145d88dad81e6 0x2cba6d7c2af0d62) (w 0x22fc1e282af11a2 0x1c9464b4b2f8fb2 0x231c34888cd11ae 0x36bc16c8b6700d6))) (q (q (w 0x2354597835f0402 0x1ea43ec88bf182e 0xabc467885b078a 0xf160008b4311a6) (w 0x205c26e88270931 0xe9c24b47d98982 0x1f6442d80e901be 0xf1460b88d5118a)) (q (w 0x1aac46b82c90ce6 0xb1c18586b1118e 0x1abc4668d9b055e 0xb5c1d98b4311a6) (w 0x234c12083c51176 0xbd445d47d99686 0x233e5a188d3078a 0x19cc4628d190f61)))))) (q (q (q (q (q (w 0xb54467885b0f63 0x1f641af83b2965f 0x22ec5a188d3165e 0x144c25243b3878a) (w 0x2ec46d0885a8fb3 0x3ec6d643b38766 0x2d0c46984c1118e 0xece46783b2965f)) (q (w 0x22fc1af8da105ad 0x234c17a82f110b6 0x233e1e288bb1686 0xecc467820d1701) (w 0xb741088a368767 0x22fc6d08b0114ca 0x1abc17a82f110b6 0xabc46885c3119a))) (q (q (w 0xf1445d8b4311a6 0x3a46cf48cf8766 0x2c0417a885b055e 0x2d0c46982f1117e) (w 0xecc46883c51176 0x216c6d287b09703 0xf1445d8b8105ea 0x23123d8cb4311a6)) (q (w 0x148c03688d5074a 0xb7c1a583611136 0x2e0408b88d70f62 0xbc442d88c9117e) (w 0x2d0c46982f5002a 0x1ec646783c51176 0x71623b81c50139 0x2332504ca090949)))) (q (q (q (w 0x7541df83cf1016 0xfcc1f883af0ee2 0x75634381d903a6 0x216c46280ed1455) (w 0x11cc46484c30ee3 0x45a188d303aa 0x1343d741d5919e 0x22ec5a188d303aa)) (q (w 0x316402941d5878a 0x233e1e288c508fe 0xb743e28ccf0425 0xabc46780ed008e) (w 0xece35883b3078a 0x28dc0658b5d1921 0x415780ed0222 0x7541d987af0d62))) (q (q (w 0x22ec5a188d31196 0x15a41f941d5878a 0x11fc59483b90fa6 0x130c59788c9118a) (w 0x1ac40008b4311a6 0x2312000c77103aa 0x121c56283e11926 0x41d980430f8a)) (q (w 0x7562b6810e8003 0x19cc2418ce70f89 0x34cc583882714fa 0x130442d88c50196) (w 0x234c1578001118e 0x63d883c51686 0xe521d9c6c511a5 0x11fc68c43c5835e))))) (q (q (q (q (w 0x188c3538b168ad3 0x1ebe2c08c2a8ee3 0x22ea3d8c1eb0465 0x1a8c3604827947e) (w 0x1b2428e87068d83 0x14406a8a2a919f 0x28de353871a9457 0x2cb2102c20518e5)) (q (w 0x315a597c1c70196 0x188c5784b818906 0xc944fc4c2b8e8e 0x2c041ae8b6a98af) (w 0x21f25b5ccff1356 0x2c406482bf063e 0x22f434681d303ae 0x36840874c738002))) (q (q (w 0x233440688d2992f 0x20362de85c10b8a 0x22fc43e81b9192d 0x445e8315063e) (w 0x333e462879d18e6 0x16f439186b70765 0xfcc2b788c88767 0x234c1d785e70e62)) (q (w 0x1c8c1d989fb0b16 0x2cb424a84dd0dd2 0x26d44d781d900a2 0x1a346398d191196) (w 0x1e740e98001117a 0x125c4068b3e8767 0x232c66783b31176 0x1a340ec81d31a32)))) (q (q (q (w 0x31cc4d78001117a 0x2a721d9c8c50f3a 0x235c0e3880d86c6 0x1c8c39887251192) (w 0x19b423c83b2999f 0x76400088bd0d1a 0xee424c41d783ae 0x2d0c17688d28767)) (q (w 0x75c42d8001117a 0x19b60c58d8083af 0x339e00082e71179 0x22f267fc6291ad9) (w 0x209e413800105c6 0x22fc3648ce111ad 0x1b2446b869f104e 0xadc10387c4904f))) (q (q (w 0x36841b18a4d05ae 0xbb445d885b149b 0x235c00088bd05d6 0x234c67388bf0d92) (w 0x226a0ebc1d7104e 0xd8c1b088d70e3e 0x33f443e48278696 0x6bc0dc88c91136)) (q (w 0x339e00088bd038e 0xbb442d80c9192d 0x211264bc001117a 0x6640728c73035a) (w 0x20c4568889b0eda 0x21f455984e919fa 0xc2c464851d192e 0x339c1cc83910eba))))))) (q (q (q (q (q (q (w 0x1ae435b868d0d92 0x22ec15382ed10b6 0x22f417388bf05d6 0x293446b46b98002) (w 0x22fc42d88270d72 0x1adc17382ed1176 0x231400088bd05d6 0x28c235cc1d7106e)) (q (w 0x1aec25e88c9038e 0x216c1538ccf104e 0xb9c17688bb117e 0x445e868d05d6) (w 0x1ae40eb8837102a 0x75c5a188d283af 0x1ae615a82d883af 0x2abc0dc8ae3142d))) (q (q (w 0x22ec45f833b11a2 0x445e82eb05ce 0x21163158502904f 0x235a148c291168d) (w 0x1cdc45f872b1916 0x71c5bd4a3191a2 0x2fc3e24a4d91a2 0x2e2c279849295c7)) (q (w 0x10fc1ed80e90016 0x34dc2f183ef07e6 0x23442cf80510772 0x75c46a88c5093a) (w 0xbb442d82eb1176 0x445e8b4311a6 0x34dc1e987c4968f 0x363c5fa4b7b99e6)))) (q (q (q (w 0x2d1c1dd86130bc6 0x23544628b7b119a 0x216c17588bb03ae 0x22f45a188d305da) (w 0x1d5452646138002 0x41c6be87c4949b 0x1abc10482391a72 0x302a3e2c2a70ba2)) (q (w 0x10f42b0841709c2 0x2a043f28c030b16 0x2054409881d135e 0x1f1446685bf0d76) (w 0x184c44d88cb0a3e 0x28c40bf81af10fa 0x12f43a98b4f104e 0x22fc42d8a4d1192))) (q (q (w 0xbac17382ed1176 0x23545a188d30d12 0x7640e988d103ae 0x445e88c1047a) (w 0x1a443a08bc283a7 0x1a6c46b869d119a 0x74e0e9869711a6 0x18ca0ebc0e11ac5)) (q (w 0x76632786570886 0x8f6306846b0cad 0x44220bc33b0a15 0x22ec0288c5915c6) (w 0x231c23f80ed05d6 0x234c176885b03a6 0x231400088bd1686 0x22e04588628003))))) (q (q (q (q (w 0x349a0e9c42317a9 0x1cec3b8450b88fe 0x1a7e34f8d7a8c27 0x202a20bc753082d) (w 0x16fc61b47718b7e 0x16b635085ac8f8b 0x2df2405c6a7178d 0x1ac43a148278d5e)) (q (w 0x1635880048e87 0x250242dc5d115f1 0x17441024863837e 0x21f63698ada840b) (w 0x33f244dc6b11985 0x100c46e48bb8e4e 0x22fe3468ab2917b 0x221a460c727119d))) (q (q (w 0x32c5dd48878e8a 0x231e3558c5e918b 0x3402206c40f0819 0x1ca42b848c98d0a) (w 0x1ca63a38b6a8ae3 0x1daa40dc7471035 0x69c657476b8e4e 0x180e35586029197)) (q (w 0x30ca466c69b1411 0x1a1465b48cf8d4e 0x213628e884c91a3 0x155a469c73f19e9) (w 0x16e22a9c5530802 0x2322abc5b50ce2 0x1c9c45f45b585e2 0x22fe34d88c08b73)))) (q (q (q (w 0x1daa105c0490415 0x1cc4468476b8d1a 0x2136397884c9183 0x29aa468c6a5176d) (w 0x306a46ac8ef0092 0x1a3c2c548d783d6 0x31c246ec57f03be 0x2de452c4941801a)) (q (w 0x282628480cd0682 0x3352518c73d1585 0xa9432b4a4d8e8a 0x11cc2be4a598c1e) (w 0x2ace3558c1088e7 0x2b6e34b869d130d 0x2b8e17a83a510d9 0x28de369873f146d))) (q (q (w 0x1b4c57cc6ab0d05 0x183c19f8700968f 0x35e06b84a496d7 0x11c427e81c10af9) (w 0x81c11b457d8eba 0x17144794b7b808a 0x1aec662856696fb 0x34e00480d2976f)) (q (w 0x4d25ddcc8f0929 0x5f60bd817d034a 0x2f0e07080bd021d 0x24a606589291a65) (w 0x10141d385110931 0x147c4b44bc787f2 0x147445c4bd58a46 0x8c25eacbd51152)))))) (q (q (q (q (q (w 0x8ac08a4c038406 0x14411c4c118716 0x30460658c111867 0x30de126827d15e1) (w 0x11450b8c030499 0xacc61f8bc7080e 0xcd419283330d02 0x32c16682c90662)) (q (w 0x2f1e1d58bc6942f 0x120c61f8407186d 0xcd4192838f178e 0x89411081eb03de) (w 0x44401781151542 0x29940658a170446 0x1145554aa18196 0x1a041598497074e))) (q (q (w 0x2f1e55080cb058e 0x2aaa5a4c4bd1691 0x2a845e38c11045e 0x66443d422f942e) (w 0x63c4204a179086 0x15e250bca17030e 0x1aa550c46b0a02 0x9c2594bc78412)) (q (w 0x14943834c038046 0x14b44664c118d9e 0x149c2524c3781b2 0x1ee41e3452781b2) (w 0x159420785608f73 0x1f3600087cc881f 0x2d123b2c0010ec9 0x40034b458002)))) (q (q (q (w 0x1e560008794800f 0x2bfa3cbc0010f2d 0x43c74aff8002 0x8fe000823e8f1f) (w 0x1eca519c0011465 0x132c2a840018002 0x317e22886568f67 0x31d2330c6611615)) (q (w 0xa2422b4b0b8d46 0xa263cc8a330f92 0x8ec303860f03f1 0xe9a3e4c5e70ca2) (w 0x120424a8493017e 0x8e4635820709e6 0x1f2602885e70f92 0x31c602282070471))) (q (q (w 0x21d44cc87c912a9 0x1c3414289a70c32 0x288c397852306a2 0x6443ce87ab06fa) (w 0x2323d5c3510e5e 0x31ce17187c99446 0x27ea2f4c5e90119 0x78c5a24c758e96)) (q (w 0x325e2f3808c9917 0x2ec5354caf85c6 0x32de0888113039e 0x574028855b16ca) (w 0x2240ed887516f6 0x12c154823a9987 0x21d46578cc310aa 0x1eac15f81db18e6))))) (q (q (q (q (w 0xb9c17282e3011a 0x196433082b906f6 0xd4439785230e16 0x1445d381108cc3) (w 0xb9c43a80b10f57 0x232330c2e50cc2 0x132c2aa4caf85c6 0x333e25b84451987)) (q (w 0x32ba3d7c5c90f5d 0xea2330cc730cc2 0x226c16e83d9056e 0x261c43a820901da) (w 0x26f416e489b92ca 0x32bc51f889a99ab 0x1a6434d869105ca 0x16ca330c6610d26))) (q (q (w 0x226e2c082090b96 0x225c4aa80c90f55 0x1eaa51fc8750b72 0xfcc1d38955017e) (w 0x32da3d5c051087e 0xfbc22e83a701be 0x1442ad87ab07e2 0x154c05184da8f57)) (q (w 0x1b5424484dd0222 0x25042b180df158a 0xfbc5338451074e 0x25522b1c55b07e2) (w 0x3b40888a6b017e 0x8243d5856307b6 0x28fc4cc80510472 0x263c397870306f6)))) (q (q (q (w 0x574142887518e2 0x1f9441b89b50a46 0x31cc657837d1076 0x20f425c82e505ce) (w 0x1cbc0c883510cc2 0x9322b1ccaf0bce 0x19ec36b82dd0402 0x96432846618cde)) (q (w 0x2c41047ab84c6 0xfd251fc971001a 0x290442e43f5800e 0x132c2258d4a94cf) (w 0x27ac2148c6315de 0x21cc40d83351812 0x299c10a8c311892 0xcd439f88731036))) (q (q (w 0xcd4369873f0b5e 0x1ac407984b494cf 0x5ac0ad4c73890e 0x1b54287416b82b2) (w 0x2bba65bc6fb0e02 0x2a444084845908a 0x33d633d86f899cf 0x262a3e8c7d10119)) (q (w 0x155a67ec6930d2a 0x3b416d4d0195fa 0x3072693c6810ce6 0x91c1a24c1d81da) (w 0x1a6c5424d398482 0x2cec1008ade9ac7 0x29dc3904adf85ae 0x34863578d209adb)))))))) (q (q (q (q (q (q (q (w 0x35ee33b867f0611 0x17146cdc2a711d9 0x17d4238864c9b3f 0x1abc44d4da18be6) (w 0x17cc2e48d349137 0x2f546824da58bee 0xd2c1b18361132e 0x1aec40989cf093a)) (q (w 0x36b63448697097a 0x36be2f985f90df5 0x2f126d8cda512f5 0x1a0453e4bc58d5e) (w 0x32c67282c716fe 0x1efc3da83c69b67 0x36d607682dc878f 0x23b26dbcb9d058d))) (q (q (w 0x36cc4a94db9802a 0x366a1bfc37f070a 0xdfc4838d9b85d6 0x36ce05f895286ff) (w 0x36ee08980a10229 0x2e6a6dec2eb11d9 0x352a1bfc38706fe 0xbd44764dbf85ea)) (q (w 0x101c1bf8d4b1b83 0xdfe15383fd0806 0x34d62fb85f31a69 0x2d126e1cda112e1) (w 0x14a638489a70a52 0xdfe1c3837f1735 0x2e6e2ed8d3512a5 0x36ec08980eb0f85)))) (q (q (q (w 0x371e3518b549b8b 0x27225cdcb9b12f5 0x1aac38c4dc989f6 0x372e2fc85f506fe) (w 0x372a6e6c21305b1 0x155460e4dcb8e8e 0x156c2038403035e 0x3840874dcf92a6)) (q (w 0x371402387c3017e 0x36fc6e589531b9e 0x100c2038c4b11da 0x544b84dbf87fa) (w 0xb6a6dfc8ed1b7e 0x312a6e2c2d91a36 0xff420184070d82 0x3732360cdbf131e))) (q (q (w 0x9243528d13055e 0xb62689c59f06fe 0x346e15782df1a36 0x1304439892912a5) (w 0x13a450e89709b7f 0xccc40b889509ba 0x264c185838d0716 0x36fc0fa8c1b058a)) (q (w 0x914689898f055e 0x23b45cd85c10b0a 0xe363608dcb132e 0xe34360cdbd120d) (w 0xe34663898e871b 0x11fc3588682871b 0x2e6e15785f70bf2 0xe32597cb2f045d))))) (q (q (q (q (w 0x174c362438d854e 0x174e2e985ac9a27 0xe344c285f70bea 0x36fe35387189b7b) (w 0x1abc2d982091b81 0x17d42fb8dbd131e 0x101c6a5838d130a 0x1ee26e5c3fd0806)) (q (w 0x1c943724007800e 0x173c4c247b98d92 0x372e6e58dcd871a 0x2c4e17083bf1625) (w 0x1aea6d2cda512a5 0x36e26cfc6871b3e 0x265c3958971054e 0x17d42fc87231b7e))) (q (q (w 0x36e61c6898506fe 0x26146cf8da512f5 0x369634b8db9071a 0x36942e9c5d3131d) (w 0xe344c285f70bea 0x367c3d7897a9b4b 0x101c62586ad0bea 0xe344c283fd0806)) (q (w 0x1ebe6d28dbd131e 0x1ebc3498101132d 0x17d42fc8dbd131e 0x369462586ad06fe) (w 0x26141fe8403080e 0x17d42e98db9071a 0x4061c689850bee 0x264c12480671b5d)))) (q (q (q (w 0x174e0f9859680cf 0x26142d68d9b131d 0x37342fa85f7071a 0x14b439089968f5f) (w 0x295a6cdc4a30a26 0x2bba52bc7c30f1a 0xefc6cd4aef8d4e 0x258c4598dcd0b62)) (q (w 0xb7c06a80ed01ca 0x17dc2fa85f90d5e 0x372c1c6898506fe 0x241c08088131366) (w 0x2f43e141018f5e 0xbc015817c86ff 0x54046417d8012 0xf946dd83a88f5f))) (q (q (w 0x367e05f810e9b37 0x71c6cd875d1b41 0x27c44c74d9b9b96 0x26146cd8971097a) (w 0x4060808963071a 0x4026cdc0bf0751 0xf4c1c68985079e 0x2612080c38d130a)) (q (w 0x16c26d0c38d0d5e 0x17dc2fa8da10b9e 0x406080838d130a 0x19c3aa850f0dfd) (w 0x101c1fe85f91326 0x2fc08840678be6 0x17d42d6438d81c2 0x3b408943fd8bee)))))) (q (q (q (q (q (w 0x16b605183a88a1f 0xff46d0c5b5131d 0x24a21fec101123e 0x173c1fe4929855e) (w 0x17cc2fc86f887fb 0x25ec50785969b4b 0x17dc2f9824b0492 0x17dc2fa8bc4941f)) (q (w 0xff61fe85cf178b 0x283a4ecc0e513b1 0xb9c35d89070d0e 0x36e615488529b5f) (w 0xbcc4838db710e5 0x19d4080891f05ce 0x8ac1644db78616 0x241c07280c70216))) (q (q (w 0xb9c459889510e6 0x5fc0c68197033a 0xa146dc8db706fa 0x12e433a8101123e) (w 0x39416b4db7903e 0x36f617988729b73 0xd2c1a888b31b72 0x36de080891f1b6e)) (q (w 0x36bc48385bf141d 0x1a54080891f05ce 0x12626e5c3fd130a 0x1aac4cb4499967e) (w 0xf6a6dbcdcb1b6e 0xb9c48f4dcb8062 0xb726e7c1011b9b 0xbcc43982af0f1a)))) (q (q (q (w 0x241c6db8101123e 0xabc16c4db79b9e 0x94412a85889b9f 0x247c0288dbc84a3) (w 0xbcc48f4dd18202 0x2fc43e14dd38202 0x254c5f8c38d0196 0x4446e58b589bab)) (q (w 0x12f44b889530196 0x374c4398dd512c6 0x36dc1fe84031ba2 0x372e17389069b6f) (w 0x36de080891f1b6e 0x16fc69acd3512f5 0x1c8c39b8dc29ba3 0x36de080891f1b6e))) (q (q (w 0x263a6e1c2711465 0x16d46db8dd59442 0x40448f8a21131e 0x1a1c69a89529b6f) (w 0x375e2da891e9a6b 0x21cc1578d3312a5 0xb9c179822d120e 0x37662f28db6845b)) (q (w 0x263c6db822d0b69 0x8b6080891f1bb2 0x372a6dbc1011bad 0x2fc6080891f17e2) (w 0x25c45ac803307b5 0xff42018963097a 0x375e1168db7044e 0x89c6eb8bf112a5))))) (q (q (q (q (w 0x8b46e988731b6e 0x374e29b8c1c97e3 0x89e01282270425 0x36ba698c0331a61) (w 0x40448f85b50452 0xff44c28695045a 0x8842cb4dd797e2 0x8b42fb85f30452)) (q (w 0x376635587168443 0x1c8c3998dc91325 0xefc5ac4dc98be6 0x375c4098a810ee2) (w 0x7ec080891f1b92 0x8a46e88249044e 0x25ec1fe8985045a 0xdf26e4cdb70442))) (q (q (w 0x302c38e86e30696 0x94c26384190a26 0x162c2c38bb70aca 0xfc41d784510c96) (w 0xa1449b85f507de 0x15fc69a8bf1044e 0x20544d7881f0972 0x28b421d881d0fca)) (q (w 0x2a043b883bf0d2a 0x374439b8dd71026 0x36dc110897b0452 0x8b40fd83fd130a) (w 0x37244b888530346 0x265c1248101123e 0xdf2371cdb70552 0x1c145a28c0b061a)))) (q (q (q (w 0x159412984c70832 0x11442c58587176e 0x68c1f783f1075e 0x9241138285126e) (w 0x12e42bf8d3517e2 0x1f9440a89af103e 0x1dc41df861b103a 0x2a0451682a910a6)) (q (w 0x247c3968dd71026 0x8a46e886950202 0x8844bd822d03f6 0x36dc1fe89850dc6) (w 0x94c5ac897084a7 0x204c5408771077e 0x25ec371872d1bae 0x36dc11482211ba2))) (q (q (w 0x89c0fd8101123e 0xff44c28249045a 0x17946ea810192a6 0x1b9a080c101131e) (w 0x137c5a242218d92 0x8b627488948453 0x1442129c51d0ab9 0xc3624984970192)) (q (w 0x2c421fec0c9021d 0x10662fa85f90d56 0x179c6e044c78e8e 0x17cc2fa864f0dc7) (w 0x21cc5a1898f0202 0x225461789628e0b 0x1374274851d12a6 0x214c0cf8bb70aca))))))) (q (q (q (q (q (q (w 0x1a14261869308ea 0x24de2288b43131e 0x2d0c4c78bc51b81 0x1aec66289369623) (w 0x263c34284c30d26 0x283c47649379686 0x263c49b85c30b7e 0x17d408086511686)) (q (w 0xbb448349378be6 0x263c5888985126e 0x1c8c26389971686 0x1d4c4c9875d12e2) (w 0x7a42c344c7923e 0x8b440b41e98b16 0x2d0c4c7830b0666 0x148430d8706845b))) (q (q (w 0x1c1437184c6926f 0x131e4398b43131e 0x120c15b80ef1641 0x263c6de84c68dc7) (w 0x2ca44a944c79686 0x21ce27d8da48e0b 0x154220cc7490831 0x17e438c8c8706ea)) (q (w 0x1aac20384030bea 0x13a45874a0f932e 0x17e439e8dd8961f 0xd343ca4b118bea) (w 0xd841cc434f869e 0xdfc0d682128f2b 0x5ec357817d1506 0x92c12482df05ae)))) (q (q (q (w 0x131c07284070806 0x2a0e5ce84c6835b 0x1143e18db3098d 0x1672590c113021e) (w 0xdfa1f2c3e507c2 0x131c0878113008a 0x1f0c5dc8a56973b 0x6ec02283790266)) (q (w 0x9245ce81110362 0xabc26384070496 0x2fc63c684c69773 0x2fc43818a831771) (w 0x2a0c5964bb98f5e 0x1ebc5dc84c7038e 0x1ebc3c68b209773 0x241c173891f038e))) (q (q (w 0x131c5a1898f1772 0x122c0ea4b2192e2 0x131c15786ab1622 0x21cc2fc85f30df2) (w 0x88c16641d58e7a 0xdfc0ea8111068e 0x2e7416e81bb040e 0xabc263824b048a)) (q (w 0x131c3d7878d0d56 0x1274590899712e2 0x2c844cb89710832 0x7546e6890683ab) (w 0x25c420c8b43131e 0x254a0eacb21132e 0x7544b184c71ba6 0x7564b88b21132e))))) (q (q (q (q (w 0xcd41d2865f00cd 0x19e15784c70dbe 0x11d44f981a310a5 0x7545a1898f08a2) (w 0x17cc2fa85e70ca2 0x1f940ea851d0202 0x1d4c4c94419903a 0x1d4c327448b8ca6)) (q (w 0x197e6d689930bce 0x84c11284191b5d 0x6bc35782c9123e 0xabc0d682df06fe) (w 0x1cac25e86970492 0x5f45a1898f132e 0x153c26380e505ae 0x127420181d50ab6))) (q (q (w 0x30a20bec24b080e 0x6bc0bd80810bce 0xbac17388ed123e 0x17cc2fa817d120e) (w 0x100c2ad854f0202 0x2d0c4c7849d080e 0x5f626380e503aa 0x1a1c6d785dd12f5)) (q (w 0x247c2da84190d76 0x12f434b817d06c2 0x265c5a1898f0e56 0x8b4532417d83aa) (w 0x12f403389931506 0x19e0ea8b43131e 0x1f0c5398133015d 0x19cc4c9820706fe)))) (q (q (q (w 0x2fc416f806d05ae 0x247c1bc85b506a2 0x92c12482af00ce 0x263c25e84c7080e) (w 0x7544cb851d1686 0x2cb2033c17d1166 0x1d4c1a489530192 0x92c12283990722)) (q (w 0xb9c48f84c70202 0x19c48382eb11da 0x122a0becb43131e 0x159444a84510b72) (w 0x17d40be817f0372 0x147426381010be6 0x20544da82e7123e 0x1a2435d881d0fca))) (q (q (w 0x12f434b8067120e 0x263c0ea89970e56 0x23b448f865f1686 0x19c48382eb05ce) (w 0x1cac08085f30bea 0x7544cb8b43131e 0x247c5a18da080cf 0x2e2c24189528203)) (q (w 0x17dc2fc878d0d06 0xabc26380670d56 0x263c48f8dcb0202 0x156c50787471686) (w 0x19c38181d5093a 0x9b413885a480cf 0x258c5cd89528203 0x247c6e5817d80ce)))))) (q (q (q (q (q (w 0x1b020d6cb43131e 0x5f65a1898f02fa 0x131c16b820714ad 0x155438242258d62) (w 0x100c112836306c2 0x1ac40ea855b080e 0x6b40be806712c6 0x19c4b184c701da)) (q (w 0x5f60dc83fc80cf 0x36c208fc2b7023d 0x254c6e889850b8a 0x19c2de8b43131e) (w 0x37445e28984835b 0x23b403385bd12a6 0x19e5a1898f035a 0x5ec015827b0425))) (q (q (w 0x14fc0d584a706ea 0x75629f8a4c835b 0xdd4112c7450e39 0x9162ff86e6845b) (w 0x305a124c725193d 0xda451b424b81a2 0x1abc355898a84db 0xcdc419437985ba)) (q (w 0x20d4455437f872e 0xff623883e8872f 0x11c3f344038b9e 0x10660638a72880f) (w 0x217c43b8a6710f1 0x129e0338bb48917 0xb6a263c2110b6d 0x17ce33786c71876)))) (q (q (q (w 0xb6c1ac835f0499 0x17ec2c645f580ce 0x2a2a2c6c7011842 0x1b4460045f7855e) (w 0x197e1b083948bf3 0x1b0639687251245 0x1c2a382cc1710bd 0xb82368c6d105f6)) (q (w 0x19c669478d8d56 0x214e0338a768f87 0x21ce30385db0b39 0x188c3c6802b0425) (w 0x1c6c38e867b0c56 0x3941ba817b0d56 0x1d443a98916912b 0x1aac1b18bfc9167))) (q (q (w 0x241e55988a091db 0x247e35583630e35 0x26524a9c0e91041 0x1d4447f4963918e) (w 0x25ee07487e692e3 0x21aa4b1c06712c5 0x1b4c48f4397872e 0x263e48688f5130b)) (q (w 0x263a4c9c6770b29 0x263e48688f50e7e 0x7ca4cbc5c70b29 0x16044cb46158c2a) (w 0xd76033835c932f 0x26fa126c0670499 0x19c54b49bf80ce 0xd6e033835a941f))))) (q (q (q (q (w 0x2bc240cc0671031 0x19c1974a3780ce 0xcae033832a865f 0x15aa52bc0671601) (w 0x19c575456b80ce 0x29ce0338b6c94cf 0x29a249fc067127d 0x19c00b4a6980ce)) (q (w 0x140e0338502802f 0x273253bc0671595 0x19c56049cd80ce 0x1eb603387ac9507) (w 0x2efa54bc0671675 0x19c5e84ac180ce 0x2bae0338bc89597 0xa5252ec06714b9))) (q (q (w 0x19c005429580ce 0x36033800c8017 0x231a4a3c067128d 0x19c63b48c780ce) (w 0x2c060338c6295e3 0x234a588c0671955 0x19c64248d380ce 0x1ca603387289643)) (q (w 0x55a40dc0671035 0x19c5a7415780ce 0x1da603387689677 0x310a5a7c06716dd) (w 0x19c3014b6d80ce 0x2dbe0338d608c07 0x2502387c0670e1d 0x19c615494180ce)))) (q (q (q (w 0x2e760338d6c9737 0x2bf25dac0671a01 0x19c4224afd80ce 0x2b7e0338ade908b) (w 0x240a033c0670cc1 0x227c47a890d04da 0x198606f895284db 0x2ee644c833314c9)) (q (w 0x25da5dfc75d127d 0xb5a1cbc8ff072e 0x20d444c4bc581ea 0x1e3c6034bc990f6) (w 0x2f465d68b9c8f1f 0x2f1a5f8c98f1215 0x175c1f44bc7855e 0x1e56153879497fb))) (q (q (w 0x3652600c5d11881 0x295a603c0510bce 0x2c4114c0b8402 0xa6c1ae4c21801a) (w 0x165a614c3950736 0x30ae2ee81ed0c16 0x167261dc5dd0465 0x31062ee81ed0c16)) (q (w 0x2a72621c81b1481 0x1cfc614833906ba 0xcd439f8c429853 0x140c1538bca9887) (w 0xddc5c64bcb9436 0x368a631ca77171b 0xad418482d902ce 0x59e3558adf049a))))))))) (q (q (q (q (q (q (q (q (w 0x27a00dc01b1941 0x1445ac4c7788ea 0x321e3158a76990b 0x1672420c19d1081) (w 0x162a650c5dd0c0e 0x1aac5e84cab8afe 0x179c58e4bd18da6 0x1cec63189e8998b)) (q (w 0xaa42f3823893d3 0x7ac33087ac98c7 0x32ce4298cb299a7 0xdcc429832b1489) (w 0x2a2e1038a8a948b 0x932529c0e914a5 0x932680c293053e 0x56c0aa805d0242))) (q (q (w 0x7bc57d4121865e 0xdc41b5824c82ab 0x358624588609a6b 0xe4c147829b02cd) (w 0x112c2a8416786c6 0x2b7a58bcbd7162e 0x179c1f74adf90a6 0x15142a68bf89adb)) (q (w 0x34005800e9b43 0x23fc3d4896a9b47 0x215c06088109b4b 0x2a2e1578a8a9b5b) (w 0xb126d7c2b71045 0xabc3d68cd3067e 0xb2405089529b63 0x334e1578cd31b62)))) (q (q (q (w 0x36c623885e70ca9 0x34826d9c5030725 0xa7c3274db7856e 0x9326dec5d10c46) (w 0xabc6904dc186b2 0x348433f89429b93 0x17ec2c44dcb8bae 0x8245b34dcd83b6)) (q (w 0x374e05088229ba3 0x127c18482010499 0x2ddc6d8449f86b6 0x1f726eac2a70bce) (w 0xdc416b80f501de 0x375e5328a770402 0x291a5e2c2071789 0x40a5bcc33516f2))) (q (q (w 0x9326ecc03702fe 0x8040518ddb8612 0x19c5e282d70fba 0xabc57d81eb1a6a) (w 0x34d453a40679bae 0x19e033833f14ee 0x28e3aa81b70f29 0xf141cd829b06b5)) (q (w 0x37761038aaa878b 0x8c26e0c35f1b81 0x7e26efc203008a 0x378611882390bba) (w 0x378e07780f51041 0x36e26f2c0ef1021 0xdc453a4de79a6a 0x29dc13a82309bd3))))) (q (q (q (q (w 0x37b6128837c9bd7 0x9326f7c75d169d 0x264a579cd3515e6 0x264e64085dd0c0e) (w 0x7ec10487c510dd 0x37ce0fc82329be3 0x29a2538ca711b95 0x1cac4354dcb86d6)) (q (w 0x15926fac6bb05da 0xa3c2b54df788a2 0x43a6fcca1b14e6 0x29aa6fdc0e50362) (w 0x2a0a6fec0f501de 0x37fe1578b070bea 0x9c43c7c2550f1d 0x380e6d38a569c03))) (q (q (w 0x27ea6f5c2c31bd5 0x3a40684e058eae 0x29dc3f840d18142 0xd2c38f4e07858e) (w 0xabc7014e0985b2 0x382e0f68b089c07 0x29aa631c04f18c5 0x16ca706c0dd01c6)) (q (w 0x2bb449a4e0f8c4e 0x179c64c4935849a 0xa4c10182389933 0x384e29e89309c23) (w 0x24c270ac62d0ca5 0x10404a4e178a8a 0x38663a88c80812b 0x386e30385dd0b2d)))) (q (q (q (w 0x2942584cb090499 0x29460288c850bce 0x2c2270ec3fb0ab1 0x9cc53b89f9159a) (w 0x178c4fcc2370476 0x2012584c1ef00a2 0xcac1664e1f808a 0x7bc4fc4e21818e)) (q (w 0xac40f5824c93f3 0x252711c2c7059a 0x62c4f64095853a 0x1d363a689fa9c4b) (w 0x36c2712c51f1c49 0x340412689310c5a 0x1c0436b86d50c1a 0x179c2388a9f0dfa))) (q (q (w 0x31f44e64e278ea2 0x37e60e08df898fb 0x38a630483b70b39 0x385a70dc5811c35) (w 0xdbc6804e178a9a 0xcdc3158a369c57 0x13fc61043378ad6 0x10fc1ed4e2d89de)) (q (w 0xc8a717c3ef07e6 0xc8e34d852b0782 0x115a718c6710b31 0x197456844578346) (w 0x38ce5ae83a88cbb 0x38d607780f50fcd 0x38de10489bd16cd 0xa82501c5cb1405)))))) (q (q (q (q (q (w 0xaf42c442a18616 0x38e667f83da857b 0x11c46428a0f180d 0x38f61b882e09c77) (w 0x317a71fc4670cad 0xf041fa4c5f8bf6 0xd6c54e43f58786 0xf160d783c50672)) (q (w 0x2abc19d828f14b9 0x4f609f813c953b 0xa9c3078dc10725 0x2f2c3698166827f) (w 0x38e071880482cf 0x2f5a557c32f0df9 0x390636987190896 0xb72721c2e90119))) (q (q (w 0xca414a4e458142 0xd840d98aeb0732 0xb643b18dc4852b 0x392631285569c8f) (w 0xa42725c60f06b9 0x183c1ad4291809e 0x1952726c6fb0726 0x132c4984e4f8c4a)) (q (w 0x165430a85989ca3 0x184c725864e8c2b 0x29aa729c1570c46 0x35c44a04e55808e) (w 0x165436a8b21076e 0x23942e2896a9caf 0x396e175808c9cb3 0x395a619c2091865)))) (q (q (q (w 0x181c2d78c6f0cee 0x2df65be89809caf 0x16ca577c63115dd 0x171443646318c62) (w 0x24042e288d89cbb 0x386e0f78e1a9cbf 0x39866e080df1031 0x398e1b186ab11a5)) (q (w 0x16e0a3805b0ec9 0x2d9a3b2c5cf1ca5 0xabc10488d71b82 0xce41ae8aee9ca7) (w 0x176c72b4aef8a06 0xd8c5d78d1a9caf 0x37025d7c2af0d56 0x395c4b54e6591ae))) (q (q (w 0x37ce1008df29ccf 0x2c82051c0a3113d 0xf2c7244e6998de 0xbfc17e8b669c93) (w 0x183c6de4e6b9a02 0x93457e86309b7b 0xedc56b46318d4e 0x2bf622d8e4e95af)) (q (w 0x932727c60d0cad 0x311c3808e6d8c1e 0x39be37e86770dae 0x33c266ac6af19a9) (w 0x394438d4cf18c4a 0x18343e188530c52 0x1b4c50686fd0c1e 0x2232728c6ab0e76))))) (q (q (q (q (w 0x311c1264e718326 0x15ca739c6770dae 0x206273ac4590a7a 0x19dc2e94e779a6a) (w 0x6fc04e45d38df2 0x1abc1078e3c9cf3 0x89e13982269c7b 0x38a2665c6a31995)) (q (w 0x173c7244e298bb6 0x620a80009c93 0x23721cfc73d073d 0x1a6c60848dd8b82) (w 0x8f63a8823c9823 0x1ee2124c6930491 0x6d40ea47b98d0a 0x311e3578c4683ab))) (q (q (w 0x19b2678c5cf19e1 0x11ec293466d897e 0x2e763558b9c8a4f 0x24da003c3a1000d) (w 0xcac49a49378d32 0x37be0e08dee926b 0x32e2406c7471019 0x6444264cb98d1a)) (q (w 0xf1e1d083c6909b 0x2f426ebcc171bad 0xe841fa4bd18482 0x4fe3a9813e87eb) (w 0x17ca5a4c6971691 0xda41bf45f38cf6 0x37d63448df486ff 0x38920b3c73f02cd)))) (q (q (q (w 0x1d1c19b4e25897e 0xb1c3408494866f 0xd061a080cd0a12 0xdfa04ac1a70129) (w 0x1a4c6fa437f8e8e 0x389606c8e249beb 0x86a19bc33b066d 0x13bc2b9421b8d42)) (q (w 0x29dc37f46a18a66 0x1c0436b8e6c9cf7 0x39f61978e6d8dfa 0x39fe22d862d0ca9) (w 0x2602740c21b1205 0x14cc70945df8bbe 0x33fc715871c9c27 0x11c1f84e2b8c52))) (q (q (w 0x34d45cf8af29d07 0x394464387c295e7 0x28325cfcc490e76 0x48c0bb4bf397e6) (w 0x4540e983ea82ef 0x66c0d08856990f 0x3a1e1968b569d0b 0xa420d5c1ab0af1)) (q (w 0x34411429188ea 0x15e629d8531128e 0x8e2715ce171c55 0xcb453b8d010402) (w 0x29dc7114e8994ca 0x22742e288ac9d17 0x23942e1896c9d1b 0x21742e1886e9d1f))))))) (q (q (q (q (q (q (w 0x217672e885c9d23 0x397662488530c25 0x3a4e47985c31315 0x3a56338867f05b5) (w 0x214a74bc3d30751 0x36f639d86131b7a 0x3a664c085bf1315 0x3a6e48085bf1205)) (q (w 0x1c32509ca1312d9 0x19fc30c82e10696 0xefc06a85b70aae 0x26cc4e78ad5094a) (w 0x217a2dbc51d0d5e 0x24e45384e9d85e6 0x3a860728e949d3f 0x2012751c5a10941))) (q (q (w 0x16fc4374ea581ea 0x216c7454ea790da 0x2fa41264ea980a2 0x344524be994ee) (w 0x2c00683ac9d57 0x19fc15a86309d5b 0x18c6104885316ce 0xb6274ec2e71d39)) (q (w 0x1bdc5f4820118aa 0x7bc2ce8e310de6 0x31560aa833f055e 0x3abe061848314c5) (w 0x9b2758c3631c81 0x9b6289851d0a3e 0x21e2759ca1f11fd 0x3ad6289851d11da)))) (q (q (q (w 0x20fc19d819910ad 0x5fc1b08295072a 0x20fc19d8aea852b 0x21640c3818f10ae) (w 0x278214ac17f052a 0x189c32a439595de 0x3ade10d87d095d7 0x39bc281838b15d5)) (q (w 0x1abc2388a1d0b9e 0x272275cc75509f6 0x370a4e0c6d31382 0x1dc0bd4dc38876) (w 0x24ca29ec53d1d77 0x2aea75ec4ef09fe 0x125275fc5810b92 0x1b542408b1f019e))) (q (q (w 0x17562ea8ab09d83 0x2ac6119826303f1 0x3b0e27985051261 0x233213ac2750499) (w 0x155c4d989cf0c32 0x2c642b283bf0fbe 0x31d44904ec58a3a 0xb9474089089d8f)) (q (w 0x3a0675b859f1d8e 0x19e436a8bf51261 0x3b2617289209d8f 0x19fc15b8e971285) (w 0x17563a785d49d97 0x195a3a7c2091695 0x11445a5c2a7027e 0x12740b3899b1d8a))))) (q (q (q (q (w 0x2aa2766c5d50412 0x3b3419d81cd009e 0x1d3c4b982091796 0x62c2e887530baa) (w 0x12fc3a788b501b2 0x255475c85d512e6 0x175675b8e810baa 0x23d2740c2e71225)) (q (w 0x3b362ea8e9d05da 0x18642ab89bd1625 0x19944d487070696 0x26cc357851d0b6e) (w 0xea44a145b7939e 0x1b3c2644943875a 0x23ea264c52508f6 0x59a367c2ed1d72))) (q (q (w 0x37645554aef95de 0xc46d74b139676 0x382c6e082d716ce 0x3766104858119e6) (w 0x2c4c767c0d514e1 0x24342db87770412 0x1b3c57782ed11fe 0x12741048ecd0ba2)) (q (w 0x175426086971d6e 0x2fd433c8cda8bab 0x14b467546cf8c1a 0x3a744304b139742) (w 0x3ae44354ba18baa 0x2d9a675c867097a 0x18641a585bb0cfe 0x128c46689a9077e)))) (q (q (q (w 0x1abc4d989cf094a 0xb6454f8dc0919b 0x339c76282b708a2 0x21ac3a982a7052a) (w 0x1abc43385d71d72 0x127457788790412 0xa9c673429599d6 0xa5406a82dd056e)) (q (w 0x175410486af1742 0x31d443a4aef9d6e 0x175675b85d515de 0x19e42418d17019d) (w 0x1d5427d87d30936 0x30c4114aef8772 0x31d60618a6a9743 0x3872557c509155d))) (q (q (w 0xeec4a04ceb87ee 0x345e1768ec88777 0x387634d82090b6d 0x3bc4a14eb78ba2) (w 0x1bf433c8a629d93 0x255444b833b0a12 0x175405a80b105da 0x3b3668b87531a2e)) (q (w 0x2424768ce9d11e9 0x28c47f4ed39d9a 0x28e1bd826d0a5a 0x37da136c18b113d) (w 0x2ac475b86570fbe 0x3ae46ec817f11fe 0x174415380a31796 0x1d4c47d859f0412)))))) (q (q (q (q (q (w 0x24242608ed30fa2 0xe8c56a40a39d9a 0x86c05143a18742 0xe8e17689728147) (w 0x19b256ac2ed12a9 0x86c7664dd989ba 0xfdc1fd85509bef 0x1ce639c8d129d73)) (q (w 0x1534689c5051841 0x33e46548b6f0a8a 0x1a9c369873b0c26 0x37dc051890d11f6) (w 0x175405888869953 0x37dc051890d11f6 0x24241ca8ed09d9b 0xe560518df7121a))) (q (q (w 0x5942548019000d 0x2cc21787871366 0x15443f487df08fa 0x13cc3368e251102) (w 0xd2c1ca84dd0a12 0x147c39d861319f2 0x36476688ff0316 0x242434b8ca9113e)) (q (w 0x23ec2ea859f093a 0x28c6fb890d0da6 0xe562798d12800f 0x37dc00387391219) (w 0x3b3c14a40078146 0x21d43e88e9d10c2 0x2182003c21b000e 0x46425040a385ce)))) (q (q (q (w 0x86e06f8db68233 0xf5c2dd844d0069 0x26a408c870c852b 0xf5e05f88208233) (w 0x2a226c06f012d 0x28722eac41d0886 0x30ca309c75109f6 0x17441048e6f1cd6)) (q (w 0x1ce6357875109f6 0x20623cbc7971011 0x140c37e48099b82 0x2bf442d8ec31d8e) (w 0x21d447782a700a2 0x38ac76148199242 0x7e411d485b8a0a 0x33fc7618d571382))) (q (q (w 0x1c72619c0510bce 0x18e630686391c2e 0xdbc31c885b1391 0xa4c6808aaf039e) (w 0x179c3698c330552 0x1445d381128c73 0x3b0a31cccaf0c72 0x1b54635485b9cfe)) (q (w 0x140c09f8b4b0df6 0xa9c02882390402 0x248443a88ef0bce 0x395c19c85d29393) (w 0x2c84281885b0c0e 0x216e2ed8e570652 0x29ac59c80bf0929 0xe046814b39974e))))) (q (q (q (q (w 0x19ec2fa4c338a06 0x1c0437e860f0cde 0x2cec5d38b391866 0x1bdc1c58e149673) (w 0x183c6e04ca98a06 0xb5a681c3930cae 0x343400480df0426 0xe1436b82b50612)) (q (w 0x344e59d82971642 0x3ac202cc05904ad 0x1c8c4f342578d56 0x2bc412081f49b6f) (w 0xb341638e870cf6 0x385e11783351cae 0xee42ed8d8f1a31 0x12042494d8f8c0e))) (q (q (w 0xd8c4224e2b89e6 0x39463558e511cd7 0x21d2737c4410ca5 0xae42ad8d170c72) (w 0x18e63918e511242 0x392e6048e4b0725 0x270437e812d0689 0x2fe433984f309b6)) (q (w 0x2e345578d1f0e36 0x4b63698ca51b42 0x1f0a1a2c2a71c95 0xce42818aaf8c56) (w 0xd1672d83451ca3 0x3a1e2fd83af1831 0x13cc37b8d830aa1 0x42464c45518e3a)))) (q (q (q (w 0x15446ab849503f2 0x140c422862b0ce6 0x30a472583810672 0x24e456f4551854e) (w 0x21162798e2b1382 0x2b0c37b825b1cdd 0x2c5c3148b6f10a6 0x30a635586d317f2)) (q (w 0x236e42282eb11b5 0xdcc3078c291419 0x218446d8b1710a6 0x32942ad849d05da) (w 0x4b246dc3450d56 0xae41a288db06ea 0x1c8c31c8737025b 0x236e0288aaa8c73))) (q (q (w 0x120426d812f0929 0x11040bd412f8daa 0x1bdc316807f0ca6 0x135c09a4c299d86) (w 0xe9c03c817b02e6 0x1e62498495017e 0x27220b9cc630399 0x2f2c100817301fe)) (q (w 0x140c1bd855b042a 0xae43e841738676 0x3b0c22d8ca89393 0x5cc4e48b3b1672) (w 0x116c2f38a9e82e7 0x1c041c98ec31b82 0x113a59cc2a7027e 0x18b403e83cd18d6)))))))) (q (q (q (q (q (q (q (w 0x1b542498931074e 0x3abc73e86fd0cf2 0x297203ec509082e 0x113e14b8d1309e6) (w 0x18c134885b03ed 0x370430787010a0a 0x2cec0e1844f0726 0x5cc59c807d1392)) (q (w 0xae42ad849d0aa6 0xd846fe8a7480c7 0x6bc59d41738a06 0x113c0b989c8889f) (w 0x5cc59c87d082e7 0xae43918063089e 0x4bc49840638c72 0x2ed459b86f7087e))) (q (q (w 0x5ce2e8864f0caa 0x19fc04084490b75 0x2cec5b382830386 0x27243578dc1041e) (w 0x156c24e855302e6 0xca4590833b0672 0x2722040c5030c4e 0x4d40bc41738e9e)) (q (w 0x1fc32980dd0882 0x13cc76186f71852 0x31ac240807880ff 0x189c2e786551c1a) (w 0xd6c0b981af00fe 0x140c59086270102 0x1e619d83390652 0x2d2c0e680910471)))) (q (q (q (w 0xa9c2ad82091796 0x3fc40c407f8ba2 0xdec10a85d100fe 0x156c24e855300fa) (w 0x19dc678407d80f2 0x183c38086fb1d86 0x1fe35783931b82 0xad42798d0d0611)) (q (w 0xe147308a5d0dae 0x1fc15182971642 0x1e403e89c91676 0x1d3c22789c880f3) (w 0x18e4391806300f2 0x19cc34082d880c7 0x1f61d3849700f3 0x294c53a80df020a))) (q (q (w 0x21e45e58dc10402 0x1fe19c850305da 0x2062f3845b1695 0x1c04279850517f6) (w 0xbb443c4091827e 0x396c03f809081bb 0x37203fc72b0e46 0x1fc0314091878a)) (q (w 0x1cbc49040638c72 0x1cac492407f9336 0x18c03fc07f0e6e 0x13c11c40638c72) (w 0x1262141c201039a 0x2c5a224c4790cd2 0x13cc30786ab06ba 0x127472889e11812))))) (q (q (q (q (w 0x18e639184998ab6 0x3994340c2f511e5 0x73443c82ab0726 0x282419a893f074a) (w 0x156c3918639121a 0x2fa231cc72b00c6 0x1f0c58b862b09e6 0x1fc62486ab10a6)) (q (w 0x1c8c24e863911ea 0x18e639b80630ab6 0x308412685451719 0x347c19a83390652) (w 0x310c5d746f786d2 0x1bdc4f084f31842 0xda465287651a3e 0x1bee0f582c48def))) (q (q (w 0x2904726835b0cf6 0x7d21adc335054e 0x306c6278b351cd2 0x24343a7c33506b6) (w 0x1cac03187230dee 0xdbc68f48198c72 0x2e342798af117f2 0x1b4c6528da113d2)) (q (w 0x18e440c88f500fe 0xdbe03187230e6e 0x242231ccc311c81 0x179c7084819973e) (w 0xdbc031881890b7 0x156c0658e169033 0x1cc021809893d3 0x2dac1308ec308c6)))) (q (q (q (w 0x29ac15583931b82 0x306c49f80c5039a 0x27a419a8a09182e 0x1044df40738ab6) (w 0x2064039807e937f 0x1c8c031836f1212 0x20643a7807e80e7 0x18c1b7890900e6)) (q (w 0x96c32940638e46 0x18a039c4410c1e 0x1b541dd40639b6e 0x239203fcc811326) (w 0xdbe47f897305d6 0x184a40cc00d019d 0x116c3294993838e 0x19e424949e98c5a))) (q (q (w 0x1ebc031836e95e3 0x181c2ed85d286df 0x27a451f45d38672 0x2c842e984f30a0a) (w 0x399c30383290a06 0x112c32945d38b0a 0x166e0f9859a93d3 0xca42818b211c29)) (q (w 0x1f0c0398ac28653 0x33e2039c6290d56 0xa1c02c4b178a62 0x13cc31c8a3e80b3) (w 0x329419a89eb1036 0x18e61788916850f 0xa1e4b988e5050e 0x21aa59ac1f51835)))))) (q (q (q (q (q (w 0x1cb448b82f5074a 0xdbc391828712ee 0xa1e03188e512e6 0x399a59cc0cb058d) (w 0x18e45c6c585066a 0x18c4b988e5050e 0x1632143c72306de 0x291c33c8335179a)) (q (w 0xa1e3d7828686df 0xa6402180710131 0x109c5fa8e130396 0x1c623884fb0926) (w 0x322214cc65b0891 0x1c627d8a1d00e2 0x109e1e2849d0aa1 0x28fc224c5e71cfd))) (q (q (w 0x154c4e3812f0c1a 0xa9c24e8247084e 0x39b2097ca9d078a 0x7e46ef44278a06) (w 0x904153812f07ae 0xbb4435412f884e 0x25cc47f812f0aa3 0x118c4df8820825f)) (q (w 0x73430680c5147e 0x286c3808b790daa 0xcd4117835b148e 0x109c120812f1412) (w 0xa9c224412f854e 0x112628284f3147e 0x28fc22485030101 0x347a224c50509e6)))) (q (q (q (w 0x18c224455386d2 0xa1c391812f0e46 0xb9c47f458d80c6 0x18e64bb8cd3122e) (w 0x25cc48b82f310d5 0x163448b872d0c72 0x16360318973050e 0x18e62798505147d)) (q (w 0x35d412649bf80fe 0x19dc36b8e0b1a02 0x140a4e3c5dd0c0e 0x340254ec2a71aea) (w 0x19343278d5d05fa 0x245c39689770c52 0x26fc4e385af153a 0x25cc2c686070bba))) (q (q (w 0x18e14380630e46 0x1b5466d86351561 0x16362ac827d09f6 0x90415385e71be5) (w 0x2a7627d8635884e 0x2de614380630e46 0xa9c5bc83351899 0x18c39184fb084e)) (q (w 0x251c6cd4b79850e 0x14c45eb4b9f910e 0x270435588531a96 0x2ebe27d8879194a) (w 0x7e439c8b7b07b5 0x11c42f38c85153e 0x23d239cc49d175e 0x20625d7c2ed05e6))))) (q (q (q (q (w 0x284444385310296 0x1ce240cc4fb194a 0x21e2508c723175e 0x249424089e305e6) (w 0x36c411e862b17f6 0x2dac5f482930bce 0x1c8c5088bb589f6 0x2fc52883a89423)) (q (w 0x15640fc8481092a 0x2182528c1b1190a 0x2a7c5288bcd975e 0x11c450e85e71912) (w 0x2f5e38184fb093a 0x1a844f18c630395 0x8f413e8bf90902 0x11c450e85e71b62))) (q (q (w 0x28245b58be90526 0x1c8c508872d17ae 0xcbc0e54a1189f6 0xa4c1548a5d065f) (w 0x112c2228db1190a 0x2f5e50e8c891cea 0x2f5c5084bfb89f6 0x3142508c4fb0e46)) (q (w 0x72c00482a9009e 0x11c45288d39019e 0x1c45354bd78296 0x2f5c5f489e3018a) (w 0x14c424a814b00ca 0x18344988e130902 0x32247638a9f19b6 0x11c450e8e270bce)))) (q (q (q (w 0x284427d8723093a 0x1c6143806316f2 0x321414982a9065d 0x39d422584451b62) (w 0x1c450e8e271912 0xa1c3918b791422 0x1fa038c06309f6 0x1c4640814b938e)) (q (w 0x1c8c143806309f6 0x1c6176890c80c7 0x15ca143c0a1019d 0x804281432f88ca) (w 0x1c8c4f38062938f 0x21bc4c9891a80c7 0x284631986529327 0x2cea5bcc00b0755))) (q (q (w 0x14c44194bd7838e 0x1834132893310a6 0x3af436986fd19b6 0x2fa21cfc6ab073e) (w 0xb40bd483396d6 0x1cac7318958805b 0x25520bdc0631296 0x5ee031817b1ad2)) (q (w 0x1cbc4aa869f12b1 0x252c0bd89130e6e 0x1cbe3d7817b80c6 0x18c0bd8723073d) (w 0x2fa60e38e3a873f 0x340a604c2ed10cd 0x11c460488fb066a 0x244c5f482a70bce))))))) (q (q (q (q (q (w 0x1cbc1cf89590e5a 0xe7e031872302f6 0x2552614c2ed11f5 0x5ec031839f0e9a) (w 0x1bdc24c40638e5e 0xe7e0e18b3a82f7 0x2dac45c8dd90915 0x1f9459a874f074a)) (q (w 0x2df448686bb103a 0x1a5c03186df124a 0xdbc6a28aca8933 0x61c42b436f8196) (w 0x23d237bc5610cda 0x1a1c72d849902f6 0x18ac3d988328e5f 0x214c3e18da11c82))) (q (q (w 0x31240bd86ab118e 0x1cbc15c8499194a 0x2cea24cc687093a 0xdbc42c472f82fe) (w 0xd941cc474d913e 0xd960d78427052e 0x28cc2fd81dd00b1 0x114c18586f917c2)) (q (w 0x21241c985f31102 0x9ac14b835f0372 0x17e42138b3b073e 0x3fc1b7874d043a) (w 0x13742b2840f1846 0x158426e83650ac2 0x1f4419a8bd880b3 0x1cbc2b084dd00b2)))) (q (q (q (w 0x23d4494886080b3 0xe8472d82f500b2 0x273c3f284990a3a 0x204c40e89af1366) (w 0x171435d881f102a 0x1acc0318687011a 0x4b40bd40598d2e 0x396c571890086cb)) (q (w 0x16602c88e71232 0x396c43583a511fd 0x239448b82f506df 0x6446c0405980b2) (w 0x114e2e78afc8743 0xdba02cc5b500b1 0xdbe02c84bd0982 0xdbc24cc5b5122d))) (q (q (w 0x2fe202cc059097a 0xae40bd8a0d00e6 0x31340f8824c80e7 0xcd46378e691836) (w 0x1ce3038073124a 0x5ee19a83291841 0x166c3e889390be9 0x129a194c339066a)) (q (w 0x23d44308b6b1726 0x33d433786770652 0xca63038c81144e 0xcd41b7c45b1841) (w 0x5ee72d860702f6 0xd0a2cdc0731219 0x5fc1c985610696 0x166c28e8b3b1642))))) (q (q (q (q (w 0x16bc6378a0d0d8e 0x181c34b806302f6 0x141427984dd097a 0x396c04682f50652) (w 0x19cc68c417b8d66 0x2e4c06587031506 0x5ec47a886100e6 0xbd419484f30a0a)) (q (w 0x1643598e5b011a 0x2e342e940738b6a 0x1cc24c807300b2 0x215c0cc883e80b3) (w 0x1aac4298e4080e7 0x1de03b817882f7 0x37fa194caf10df9 0x15721a1c0cb01ca))) (q (q (w 0x187a22bcd6708ae 0x126a24cc70704e2 0x13846b3459b8192 0x84401a45d38a2a) (w 0x32c6c789288c3f 0x23d404682f510c2 0x16d42ad80590ea6 0x1d4c1a247079cb6)) (q (w 0x1d361aa870c868b 0x23d23a7c0bf1009 0x2fe4096817b1892 0x24946138ca5108a) (w 0x322a096c7070dbe 0x12844ee858b08f6 0x246c1df83af0afe 0x179c75b83f107e6)))) (q (q (q (w 0x3fc045891900a2 0x2a044d98815135e 0x1594228840f1026 0xb9c0bdc81d0fca) (w 0x1a5c40989cf0bf2 0x3a223e1c689097a 0x1442f388458196 0x24e408848c791ea)) (q (w 0x3532506c49b11cf 0xee46c84acb8ea6 0x2bc62288ae38bba 0x2ef4343822f1231) (w 0x2edc3448c2095fb 0x1fc26e84f30a0a 0x2b2c32784510886 0x181c2ee8753054e))) (q (q (w 0x1440fc8c9880ff 0x110e3a984270482 0x158426e82b90e0e 0x1a2435d881d0fca) (w 0x18c25e8697166b 0x2e343e1812c971b 0x1a5c34486bb0e0e 0x15945788063097a)) (q (w 0x1a2435d881d0fca 0x1c1c25e869700c6 0x156c11784428f87 0x231c031856109ba) (w 0x2bf435d881d0fca 0x12f42ad869700c6 0x4438e0e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,418872699906048006),(2,118209446748295),(3,9335092931777203798103),(5,119860593524871),(6,119860593524883),(7,85771705958428),(10,1843241),(11,9445746381770133438623),(13,7261830582517546880698291272876055),(14,9445881511203122577584),(15,1468220762757849127),(16,954848893111279751),(22,67102725648525156399890567),(29,123705259655192),(43,91819959591047),(44,77380587516760990008942679),(45,3166850113202627106908418604445470220431294481),(48,68009641365164960433545370),(49,16979599447),(51,76471642455594051726131264),(53,140200686010534),(54,38388007003775639510253630),(56,1144013269855313945),(57,5756068777312087449624),(59,67103020796430335752749201),(60,14161526950),(62,7859168750598867796102),(63,23112548365572782043735545303967419422227229769760),(64,9445872490257422188713),(69,548888),(70,1376296),(72,5192925808546463896743648928145461),(74,6383334645262242160775),(81,864774699459452952),(104,954848893044170887),(105,954862087519248519),(107,846786653651262990050518048787),(110,1143997876692525109),(113,9371662145907978289278),(123,1117010915759415416),(128,108203214755541699262930991),(139,140200686035094),(140,34897165353580491001487520691349085308468526243902),(143,7748348669620493910163),(144,626464157218668824716580651153),(147,8080475631340185878675),(150,5131977050214692801964597123407936),(151,348491185593009834622468004637185164443735),(158,708130115659372115451963482134),(159,1139541010806177961),(160,954849988259815447),(161,323988030240682755757852083229603596042392),(165,77380587638366979531382953),(170,125906699329705),(171,140203236270257),(175,37480722203628425615786021),(177,21270041497080665636306441369171525654),(179,77078356016810342667853976),(181,67405731857672160349945996),(185,74961924081151212103073845),(187,67103463518288104782012566),(189,1270581290091905556107538604649439544657550316435765815186033964654624),(190,959372834039341206),(192,136353871487096),(213,77379554490089513994674333),(214,631418941572008347648717463702),(226,8301827550826086908040),(233,125359158239381),(234,1148541614802854033),(235,127008022667411),(236,77380624464302782478155950),(240,16711950551),(244,59156568563266547544185103954687098884),(254,9482639885309171630216),(255,1324083581899038726),(258,1108012515215138985),(261,1040456870329131143),(267,14228332695),(268,3449191),(269,127004935659667),(270,98966315393076),(271,1148555359034204353),(272,114852675801898521180602428),(274,1148548761964495038),(275,126455716831369),(276,21104030009139818081447655068085469228),(278,1148548761964495007),(279,8265100717857529208985),(286,1139538264174731440),(287,1769972931565568044),(290,940873120095352198417305010221),(292,14093884498194371297374),(293,76472380379406792505098386),(294,12483674284),(296,107598678058756990325727277),(297,871548477969045276132096270416),(299,1153061709319626945),(310,6641539488606366998553),(314,105015844151468),(321,4706073678383980573385257452273816),(323,810733705035440277),(324,17614096561584327188230061121174118446),(325,99516071190662),(326,2040037),(328,788222854261104785),(330,609136323133350497794323972231),(332,881479806750249125659288428580),(336,869291495843684413),(350,881448370804924729788666912789),(361,6494006103054195196039),(363,12752044182),(367,135252682383510),(390,623989487689469876103349305497),(401,2576138397908276708162469263695894),(404,9445872497405590012092),(405,103915996954781),(407,1153045214564942029),(411,77077581316609641717039261),(416,139102516584605),(417,9372053992062921728153),(418,1148557006153392181),(423,14905541226988472623148),(429,9445872482560035332255),(430,140200686117036),(434,5192928284427280445332645497987136),(439,981899631423553588),(444,801732003204415590),(447,9408947485158948462749),(454,968391028141875336),(458,9335047913926496256052),(459,8264708851354975846424),(462,8412530547010913353876),(463,139101174177937),(464,871548476862218111512295776287),(465,1117015859333079065),(466,1139527816666587289),(467,13221642374),(468,13355860102),(469,14161166470),(470,15234908294),(472,846776247694581907),(473,1031445275242807444),(477,1031444175731146949),(478,125358554316997),(482,9445872482559229943961),(483,32040297760945562395926534),(491,8265100695865148883040),(493,1035945575865442438),(498,1062975419496824969),(506,262474421489161483201370275844),(508,13758513286),(510,127558449938628),(511,13892731014),(513,127008694124740),(514,14698037382),(515,1134991228535906428),(516,14093884498192089227295),(518,316950433490394291414177030221),(519,106390194929471083827011616),(523,139101979811997),(524,139100368904345),(525,120960709206212),(531,1153060607593291950),(542,487342838059039030530517150028707184369696),(545,2821354640526554619338615938234465794333769760),(548,633901772937342083694121525344),(550,62870046294216368882516103),(551,139101174227097),(553,140752992198832),(554,125906229502109),(555,3925388515712633758514657782762701783212589121),(569,1153045214430232721),(581,7121127828872801714200),(583,139654620700759),(588,63478060477595707395899101495392059455),(591,5071080302594163100262791006863510),(593,12617996333166656798742),(595,1139548706582134934),(596,12618009843414641926169),(597,1040435979675148435),(601,122060220711062),(604,3547457),(611,9076843046387410583687),(612,15495837029652341907482),(627,2596457949944125916191783693582358),(635,1139531116677685405),(641,139101174472878),(645,1121518367436087446),(647,118208238657672),(659,103367511418528140332621849),(660,34894779011852227190011069044398328064087014342687),(670,68009715161141307633746065),(680,1008889887535661109),(681,1153061706232504479),(683,1071984270166769830),(689,4685909879624235917343),(692,125908511531156),(693,106115557081245),(696,314474552120375782775898505247),(700,9408852910117267865652),(702,123709353894045),(705,15436906723),(710,190088477591498983741049150878794394419573535186165918),(711,21270183520993844115684454984462073888),(712,1427417853497886287820331148575534319357132822),(717,990909029164490905),(725,9445795942258902958247),(726,109411810058374),(727,1153060609606852796),(730,11275280449),(731,68626101373402802420495594263434428503),(732,14020097521897922011165),(745,871546361242029281760380190749),(746,1076480171736342663),(751,1144051210187161700),(756,16712015912),(761,115461676714332409752895582),(762,1107991623152009366),(763,140199880605846),(764,115457138711701986000461855),(769,1153061707239014572),(770,1639378441399271468),(777,139103322153120),(778,76473118411324069168709800),(779,1135037413527748780),(783,8523287557252934860935),(784,1648386740299874350),(792,1148545463831855273),(793,1144045712428351662),(794,77380587534779238487326889),(796,9335061429123894853728),(814,21270183528423902203044975291021099040),(815,1153027620096704671),(816,123155571204192),(821,12617996333166656643094),(822,106390194929469984247898137),(832,1144006672785547289),(847,17114833145),(848,9445872500154771832991),(860,135252682432678),(862,17114800360),(863,139104933036264),(864,1135012667871715449),(870,114852675792886372512522269),(871,1139534415548555469),(872,115457138711701986000478267),(878,1144052860663316666),(880,1135011022027219100),(881,117108659953811),(888,77682819070750989487849650),(890,21270102391354220583183144566752149535),(891,58489196246806929216428657374527152159),(893,846776247694762153),(898,9334921779597931872280),(899,9335011860384760733783),(902,14093889002892771967038),(903,9335115471767049961629),(904,108505815221896271958442072),(905,1157563659545428159),(910,1153061708313116862),(911,115457138711705833821421599),(916,140200686035104),(919,16980123681),(924,348491185187354211584136222470311917576216),(929,118211795796103),(934,115457138711697587953852447),(935,9371905340287721980030),(941,16711950529),(944,127008693616775),(945,1153027620096827559),(946,1153061709319823553),(947,959366236768223379),(948,140204712665248),(949,314474553264218049226603929629),(950,3547445),(951,124826092412252981700476978),(952,13208413748962578186278),(953,1108007568553787551),(954,3252501),(957,3547417),(959,1144019871287582878),(960,66497856833787026402869393),(961,3547421),(962,9445881518900173586611),(963,3547423),(964,3252517),(965,3252519),(966,1148522370530853014),(967,269902967459890680502558244892),(968,14352044320389790793794),(969,127008492937429),(970,1153027618821636255),(971,33551602663459632861003820),(972,14499618272979467206722),(973,76773910803985302521897000),(974,3416373),(975,3481957),(976,3252537),(977,140752589668512),(980,125906229469332),(981,1071984268623061157),(982,140199880654998),(983,1843368),(984,8560104498502420471974),(985,8265145769249180598430),(986,3252551),(987,14794766178158820032578),(988,14020097521899533074524),(989,3318097),(990,14942340130748496445506),(991,14610298737421724516418),(992,129661795582611912733114394),(993,2821334213614680315444545168926643391700402207),(994,13208413752811003355174),(995,32039854998555396720312336),(996,2039848),(997,9798991979),(998,2150128559605231334346751075393563),(1000,136351522816152),(1001,125908847075538),(1002,3514711),(1004,103371385356380809277882390),(1005,14228275334),(1006,105562915258432),(1010,3514721),(1011,138548264091772),(1014,136349642825769),(1015,3449189),(1016,76169411045732989051043988),(1018,107901352330105554903859260),(1020,1108003719927218247),(1021,1153045213557817503),(1024,269902968788186869195566759980),(1026,139647775719550),(1028,127006546428054),(1029,140203236540585),(1030,140200685936800),(1031,117657543163990),(1032,83572682702872),(1035,38388007003775639376035900),(1036,42540468506031909292842911324951552152),(1037,1148557006153965749),(1040,123155101302880),(1041,98965845491764),(1043,127005539819679),(1044,80274013601808),(1049,1153060607593193646),(1050,140199880548505),(1056,5756032705080064180249),(1058,76473118339241734306996360),(1059,1035925232349929606),(1062,314466089676631058707153936406),(1065,17114325164),(1069,96218609942663),(1070,8412471985919958523928),(1073,8301958157414907936913),(1074,8486470663286946070681),(1081,139103590449316),(1086,9408969986663605567636),(1090,8744801651410431770822),(1091,1148557008301629588),(1098,77380661294705346044223641),(1101,130857387729065),(1106,86871217586206),(1113,141304223498304),(1117,38388006895680449608409117),(1118,9408974512256620175567),(1119,14093884498193632993367),(1120,2535600813381616266739538607964192),(1121,120960574455942),(1122,990909028157825158),(1124,874024357973937155575280009304),(1125,4219216619733235869011128433573952),(1126,68626080930049508829505361863328325654),(1127,1148555359436914878),(1128,628948804001824278571969134742),(1129,1148557009710751934),(1130,1116972981131608104),(1131,1139516820744937641),(1133,106114214838425),(1134,13134545706772720951337),(1135,1139534415078260870),(1139,108312164204680),(1140,106114617516182),(1142,140204712902849),(1148,125908377272456),(1155,77380661434346623453364254),(1160,125909182619784),(1167,1153061709118423233),(1172,1026937825176912025),(1174,1026920232789541012),(1176,1117012568181407864),(1177,119860996194508),(1178,9408654724793481027741),(1179,115457138711704185628008527),(1180,13221699735),(1181,1044962122311188646),(1183,140750441848992),(1184,119860593524933),(1185,1044962118485557382),(1187,1148541615004549255),(1193,1008890439305150560),(1201,1139532763663155307),(1208,1157564204535513140),(1213,1134991228871524476),(1218,1153061709319749825),(1223,9335052399378812108852),(1225,76473044606326222686257176),(1227,129757876101316),(1231,103366958043227526810714191),(1232,1008923978503233625),(1233,5132068674705623946038599567777845),(1234,115759001083088888255889430),(1235,115457138711705835902058558),(1236,14093889002891698135102),(1237,1153027619627049120),(1238,9408852908468268966048),(1239,3416421),(1240,140202162667727),(1241,3383639),(1242,3416445),(1243,115154907121677145612091424),(1244,21270183535851542844599138460688384032),(1245,2596457951153199336783898911285280),(1246,1071984270166614182),(1247,633901773121823035230971568224),(1248,1153061709319733421),(1249,544759509646406076895413289100),(1250,138003474981012),(1251,1139516821281775783),(1252,136350717378613),(1253,1148539965200285846),(1254,77380661402821424854696095),(1255,3383679),(1256,2596462903820604222816333502840863),(1257,56826191963905616159858828),(1258,123709488226454),(1259,1067452076055625780),(1260,123705729687688),(1261,869282149525799048),(1262,108203214782563847118823494),(1263,115759370139584047006679128),(1264,1148557007965921468),(1265,990909030104211609),(1266,9150310206077084893214),(1267,2097401),(1268,9445795937860856701104),(1269,1148557007965921461),(1270,21270041497080665636292930020198055958),(1271,21270224100671354684636769964616515616),(1272,2040039),(1273,871546361242042792560269205536),(1274,115457101795697489711996990),(1275,21270183520990519459000050312175648800),(1276,9335097462316812542088),(1277,17181909161),(1278,9408560140953761005710),(1279,140199679221910),(1280,1062975421309026473),(1281,1040457419346706568),(1282,118210252128406),(1283,127008023134358),(1284,1153060607123431581),(1285,120960574963917),(1286,990909026278736008),(1287,9445746390018014355616),(1288,633902075611559374769184178350),(1289,8486529217774857560160),(1290,84122639171612),(1291,711654512695975969),(1292,120960574922900),(1293,1153027620096778400),(1294,140752589652128),(1295,16980582625),(1296,2040040),(1297,2039977),(1298,1116976830227611700),(1299,1153060608197492924),(1300,1153060608666992819),(1301,959366237774880791),(1302,108203214782563847118823462),(1303,1143998427991883828),(1304,9408979023553500029150),(1305,262470492037476332793191841836),(1306,17181909207),(1307,77380550686333686760472748),(1308,103366241001619),(1309,117110606307475),(1310,125355601207437),(1311,1008926177124515936),(1312,1153027620231151785),(1313,14430036114),(1314,9408699764637844086932),(1315,9445872513898734166197),(1316,9445881489758954447001),(1317,120960709206164),(1318,9408852909568585629841),(1319,140200686010518),(1320,23203881083871903239408768961330814966572581658777),(1321,104464947290247),(1322,106114214781063),(1323,106115557138606),(1324,9445872504002324045969),(1325,113260906135695),(1326,9445872497403912134830),(1327,5866771764703841648776),(1328,86321931657268),(1329,1139527817807241364),(1330,12617949332),(1331,77380550686333686760734924),(1332,105015844151461),(1333,136349240836216),(1334,990909029164490899),(1335,117111746961555),(1336,15503532182),(1337,1153027619291398301),(1338,104465350074518),(1339,139100905971886),(1340,6641553030194527731764),(1341,725165861937872960),(1342,959382182505652377),(1343,3449209),(1344,3383655),(1345,9372053980518049562772),(1346,115457138711701986202050622),(1347,14161330326),(1348,9335052421375286984858),(1349,1148517422124417159),(1350,9445872506202488479932),(1351,9445881507353287975065),(1352,127005405552775),(1353,1144045712428294318),(1354,9076843046387410083975),(1355,140199679328406),(1356,9224371956933029240979),(1357,8560158544446727987336),(1358,633901773084934050682307510441),(1359,9445872504002324045993),(1360,9445746397714998100125),(1361,118209446723734),(1362,747686059501060243),(1363,136901949825174),(1364,1044941227764793480),(1365,106114214838408),(1366,139648245620862),(1367,1153061709319364780),(1368,71637415128336662732808358),(1369,1153061709319749791),(1370,9076816019291618558130),(1371,117111746961556),(1372,87971199107217),(1373,1044961022799683748),(1374,711652310518341665),(1375,3449175),(1376,140203236073608),(1377,9445881522749001547998),(1378,14430027923),(1379,125906699329709),(1380,77380661366797577248817318),(1381,9335115478366401601705),(1382,124807187701924),(1383,140200685912214),(1384,21270183535851542438757256940415844384),(1385,12148048020),(1386,136353669357593),(1387,1139538264443338957),(1388,62871706505693199774892168),(1389,136354877857879),(1390,16712007895),(1391,140199276650646),(1392,1044961022799421613),(1393,1031441426616230041),(1394,77380034150470326601253037),(1395,1153052362061512877),(1396,103670111835338168452448288),(1397,9445777927860393476271),(1398,140204578291884),(1399,76473007712838081375010968),(1400,1031441423998853201),(1401,67101729389236637372956817),(1402,114854926309179113775988828),(1403,940873120095352198416701169733),(1404,1148555359101272242),(1405,12617949348),(1407,1783483730447679532),(1408,1148553159809441964),(1409,75566055071195379098968221),(1410,9408830389920510238877),(1411,99517749108884),(1412,1139536611954204825),(1413,16980582615),(1414,869298093987987615),(1415,871548477895258300936769216537),(1416,959366238379032733),(1417,63477573699765219608099857934579916822),(1418,135252078149695),(1419,9445881521098727366875),(1420,2596388618048038957796489825615894),(1421,7674624745369370738828),(1422,1153051262550024368),(1423,1126035161941188755),(1424,12953534641),(1425,1040437078246555688),(1426,174245343525695835658299448855886597185565),(1427,2596457951153051749317209468690461),(1428,1108007568553975958),(1429,135802303979668),(1430,92919471218836),(1431,959372835650085017),(1432,9445602264932722991264),(1433,118211795779732),(1434,1551056116669807762095088578559103014511168233753819914272),(1435,1153052362061488304),(1436,959370086871089305),(1437,16980123808),(1438,125356205211813),(1439,107601666485341776270606372),(1440,2040054),(1441,249),(1442,314470321470415540720478142508),(1443,1148557008368713906),(1444,2596448045819607004784198146474006),(1445,77380587552787039927107753),(1446,2040033),(1447,140750441676957),(1448,968391031027835033),(1449,9224480049372071608498),(1450,16712122597),(1451,1026924081684324520),(1452,123708347064456),(1453,995397782700515474),(1454,135253286338695),(1455,125358553636981),(1456,9445881513402145570985),(1457,1013430327111630998),(1458,127553617715336),(1459,127006345150630),(1460,16712007905),(1461,1153060607593193645),(1462,119861197504711),(1463,9445872513898734149806),(1464,1153045214430601376),(1465,1153060607928934560),(1466,1153045214095073440),(1467,8818588628804915822788),(1468,981900731069595794),(1469,1044928033289609351),(1470,9371972902526926135401),(1471,887312492832915590),(1472,117110136438931),(1473,1144052852475240513),(1474,127006345150639),(1475,108206203191132585085149222),(1476,810733703222796349),(1477,116009819357330),(1479,75564874335441879278280861),(1480,1148541614467629206),(1482,138553766912117),(1483,21270041497080061025804663764105273366),(1484,127005539614855),(1485,631425590922509368908993396908),(1486,1148555359906676908),(1487,631425892895673818491735564441),(1488,7859123709654858776628),(1489,9371810785588952809630),(1490,77380661420818231446536326),(1491,136349710737528),(1492,117112149942406),(1493,314474553190408551085539557407),(1494,135255970693295),(1495,105565196853273),(1496,135252078354582),(1497,127006345175190),(1498,42540427871884432384778036305640538233),(1499,21270102396309607776060446783033704480),(1500,9371815283688270184476),(1501,8117526774614909689990),(1502,125356406153333),(1503,123708011618464),(1504,1148544910586355878),(1505,968373436425642131),(1506,104464947339399),(1507,1148544911525978281),(1508,6678424000345822969884),(1509,1153060605781156000),(1510,864790094703173696),(1511,609120303021354518607889006727),(1512,1148557008100016303),(1513,564567155771003225575670390932),(1514,1144031963700273247),(1515,139103321989273),(1516,77380587534779238151790760),(1517,9408911461862038323398),(1518,118210453479583),(1519,9150553440594842026014),(1520,871548477969045275582340005917),(1521,9445881522747390746814),(1522,106115690905630),(1523,77078171589914098054824056),(1524,1153045212618367129),(1525,1148557007630377119),(1526,936862535100989575),(1527,990909030104211613),(1528,8191165085937522180148),(1529,9445881522749269713084),(1530,139102516822221),(1531,9150589481488032718968),(1532,981897982156210240),(1533,77380587521264592254140585),(1534,1040445876421034153),(1535,9408708775685859311775),(1536,1148544911861424294),(1537,122060220211335),(1538,1144032512986726526),(1539,123708212846745),(1540,116558434082869),(1541,869298644079419559),(1542,9445872513900009193649),(1543,1148557009711120606),(1544,14093889002892771942487),(1545,13134604256868827963428),(1546,140202632290485),(1547,139101174407316),(1548,107598678076773038438522948),(1549,139101174407332),(1550,122060220833945),(1551,1153061705292939440),(1552,981897982156111924),(1553,14093889002893308944478),(1554,14093884495993535733819),(1555,141295700901952),(1556,116560313131033),(1557,125909249401001),(1558,63477776523861256272513163484692340768),(1559,990910129817165981),(1560,77380587620352029118341288),(1561,9334921799939770204295),(1562,127008023158934),(1563,7748727258272121498163080170037273),(1564,118210252152982),(1565,1031421083033845924),(1566,1135012667871666273),(1567,76170591758968490734878868),(1568,125907236135081),(1570,139104933036225),(1571,127558852821167),(1573,981902380337037398),(1574,1153027620096835759),(1575,1153027620096835743),(1577,1117014767808692344),(1578,9335097462317819273385),(1579,1031430430090764457),(1580,14430126215),(1581,959381083598143624),(1582,9408956488511254487160),(1583,1153049059767722065),(1584,9150553446643297149048),(1585,11342758033),(1586,117110941851805),(1587,1153027620096835647),(1588,1044962121573073032),(1589,136354073288824),(1590,1130528863346401448),(1592,1044931881915850887),(1593,14899929235),(1594,9150544413602230616184),(1595,792721505079361672),(1596,21270224108098389977810386484313161760),(1597,2576175539736011340464119670374431),(1598,9445881518899099697311),(1599,119688342092277903713206338),(1600,1153060609606852828),(1601,106393626163482031922282528),(1602,123708347064473),(1603,68916926115772027462951048),(1604,140752589668572),(1606,959366236432547868),(1607,959376134184804486),(1608,1044960472104222856),(1609,959382182505652371),(1610,124826313813717562738720830),(1611,1908776),(1613,936857587298787463),(1614,14899929223),(1615,115457138711705835902189662),(1616,1139536612960837796),(1617,9445881521099733713071),(1618,1153061709319676109),(1619,7674633752569565028492),(1621,107598678058758090038738980),(1622,108203214755541699263078479),(1623,11274821685),(1624,7084310912915574169664),(1625,9408947460968484798633),(1626,140202431144134),(1627,633901773380077451713015414940),(1628,114852675792889672121196597),(1629,109411541622918),(1630,981886983952621719),(1631,21270224100671354205007912149505785888),(1632,124524082331790108523298904),(1633,9371954918371362455710),(1634,1153051262079860905),(1635,2040001),(1636,17181909238),(1637,139104932864215),(1638,1035950524204638342),(1639,5152341173534926836467689682354326),(1640,118208238657684),(1642,1071984270166507670),(1643,9445777926760882086064),(1644,130870499888153826834022420),(1646,10738671751),(1647,87971601784967),(1648,17114800321),(1649,116008745582729),(1650,87971199090823),(1651,8523188488507164344344),(1652,140754200477925),(1653,1144036915261579422),(1654,14430150791),(1655,1108007568553951385),(1657,127008962560169),(1658,1153060608667254963),(1659,711647912471830561),(1660,1153061709118496990),(1661,1153061707440578750),(1662,139653412757623),(1663,1153061707910340784),(1664,12483698857),(1666,115457138711705834291388478),(1667,118207768764551),(1668,1139540462862344349),(1669,1108003720128938134),(1671,8560320698773868544168),(1672,92919001432212),(1674,37222603058978762911321896711393214600),(1675,136352327180313),(1676,125908377288852),(1677,9076834016645147377832),(1678,2089209),(1680,127005539770518),(1681,9445872513899807908013),(1682,1108003719927685270),(1683,118211661512857),(1684,117112082899092),(1685,108207678930658481849253958),(1686,1108007568553951367),(1687,1121518367436087431),(1688,1108003719927357575),(1689,959366238378950809),(1690,12819202207),(1691,125908376821907),(1693,139102651064525),(1694,1139527817807241369),(1695,1139528917520195737),(1696,127557241962632),(1697,1153060607593439420),(1699,871548476862227120910640603161),(1700,1044962120297414791),(1701,981897982155882520),(1703,1031445275242569881),(1704,968373436022988947),(1705,120960574455955),(1706,9445804952206936891567),(1707,140204712960220),(1708,9335178524913699397813),(1709,9408852908469007302810),(1711,1071984270166909094),(1712,5608377720134768689176),(1713,115457138711690440927273022),(1714,2040023),(1715,871546361242042795309518037024),(1716,2072825),(1717,990910129816969369),(1718,108864805871752),(1719,9445795942808726134960),(1720,1153051262549876912),(1721,125908511531215),(1723,1044962121103302792),(1724,1648386740299874343),(1725,1022421581635739802),(1726,135251071516819),(1727,9445872506202622533789),(1730,140202162692303),(1731,990910129817165977),(1732,125908847091925),(1733,1108007568822427798),(1734,127557107744904),(1735,139103590588564),(1737,8560320690527531335848),(1738,127558449922184),(1739,9371954918370355814558),(1740,123709354033357),(1741,959376132305756294),(1742,21270183535851542438757254739848855581),(1743,959354691829022867),(1745,981897982155915292),(1746,8264902534729476866100),(1747,1107991623152033961),(1748,871548477969045276132095819807),(1749,1108003719927611545),(1750,6678405983748827086872),(1751,98968060084276),(1752,1153052361591488681),(1753,9445872482560639369390),(1754,1108003717779865753),(1756,104464746012825),(1757,87971199082632),(1758,140204712976553),(1759,9445881521099197178046),(1760,12953575596),(1761,2251609936497299083896645445173292),(1762,9076834016644946051240),(1763,16711983319),(1764,127005741097110),(1765,105015240073375),(1766,107603142445550652047007842),(1767,135252682383526),(1768,127006345150633),(1769,810730956054904884),(1770,633894821650741259777816928425),(1771,9334867745748991246400),(1773,75564874335436931207626906),(1774,106114214592647),(1776,6641620594639198535816),(1777,123155973857376),(1778,716155913770156056),(1779,94569141362841),(1780,96218610131094),(1781,626455393059973521956687487112),(1782,3969968228038110670021325696417984933622292512),(1783,15101075613),(1784,886416151406108129200591118360),(1785,70126110063690805383889065),(1786,930998614996886608045738229813),(1787,626467481985997647987178119193),(1788,1153045212618367133),(1789,123705729687700),(1790,136350113390712),(1791,1144049557430255764),(1792,2251617368972795316747496375877660),(1793,1107991623890280617),(1794,16711950505),(1795,58035486812987758201766036),(1796,7748489588897590377457149887045663),(1798,1116980129031184504),(1799,9076843046387410395302),(1801,9150598493085333971064),(1804,1139548160047980764),(1805,1139537714687156393),(1806,8377209640308069960310094444560471),(1807,9371707181903916376190),(1808,815247201072816281),(1809,846776247426293908),(1810,316948316947818711234459721753),(1812,15369609380),(1813,139102919499972),(1814,9335065932723052249140),(1815,8560325195776425787526),(1816,1112516666678870180),(1817,135253286338706),(1818,138549136646268),(1819,1071984270166704297),(1820,633902377695440329134866563206),(1822,1040429382202810518),(1823,1153051262549860528),(1825,11274723353),(1826,1107983376009306259),(1827,633899657538392573543294845096),(1828,15503843494),(1831,9445872504002324308144),(1833,1139537712271237289),(1834,1116976830026424440),(1835,1153060608197271740),(1836,8412724196295184293984),(1837,11275280437),(1838,140204712976565),(1839,8412526037911579992116),(1842,1139516821416091817),(1844,9445872502352050094257),(1845,1148557009710751933),(1848,8264843959344669401113),(1849,9335183040059004477612),(1850,1153045214430617759),(1851,127005137035414),(1852,68009751991577410062631048),(1853,9335178530961013252270),(1854,1153060607593136285),(1855,1153049061848645807),(1856,116561118437429),(1857,1044949476048052359),(1858,702645111263600673),(1859,107603142589665840122880101),(1860,9335097435927727997064),(1861,1139510223205376148),(1862,8412471989218493407262),(1863,8486511172590022500448),(1864,8486258962214796730392),(1865,9371981909726180876393),(1866,15235268758),(1867,15503777938),(1868,9371981942711529709673),(1869,8486529193585601749044),(1870,98966248038465),(1871,127006814838937),(1872,124807321739417),(1873,6936876271849708409218719309029458),(1874,1144001726661148798),(1875,8486529178192438960152),(1876,9335092932328100667540),(1877,8043708269821393158174),(1878,124809201172684),(1879,139102516387987),(1881,1139547607002775604),(1882,76471679218438223237406744),(1883,1022608294151382879393146404951),(1884,1008928926440464542),(1885,67103020796430335752716433),(1886,1139534415615656142),(1887,127008962683044),(1888,5132058764535627386378313981460632),(1889,9335169515514951745656),(1890,315820421328206128783049918330541667778582),(1891,9335183041157240832120),(1892,8560329674634558627974),(1893,127558852436137),(1896,864790094703173684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308406a8b8b17e9 0x27e41df843f1632 0x178c2288e2b07de 0x231e57183b91a6e) (w 0x12f403180510886 0x1a5c59a84438e0e 0x31c24fcc063097a 0x2fc17c83a91a02)) (q (w 0x179c088817b07e2 0x22840728051025a 0x11443e1870713f2 0x1aec40e87e50aca) (w 0x12f434b84430d12 0x1f942b28af100c6 0x110c34486bb103a 0x1c1c25e869700c6))) (q (q (w 0x2ef451584a4825b 0x161a0bdc6970cb6 0x124c1d7858b02be 0x174c2bf843d02bf) (w 0x2fc50a89031716 0x240410e8a0d14e2 0x26bc17380ff0116 0x1aec40e87e5102a)) (q (w 0x110e0288697097a 0x11e42c3c0d51691 0x110c06589e30222 0x20743f2840f00a2) (w 0x26cc540817b0d76 0x12f434b80630dbe 0x2832221c12d0e0e 0x1aec5de80cb00a2)))) (q (q (q (w 0x1a5c03184431026 0x1aea221c707097a 0x1f8c4d98a7f02f6 0x110c26e8d670fbe) (w 0x1c1c25e869700c6 0x144463417b825a 0x18c09682e702f6 0x2292096c707097a)) (q (w 0x39466e800f030e 0x2cb40898dbb0192 0x1c1c096817f00a2 0x227c0658e8a825b) (w 0x1cec1a2890682f7 0x2282221c51f0a26 0x1cfc1e247c391da 0x5ec1578bd0878b))) (q (q (w 0x19f456b417b913e 0x276c6dd80e2918f 0x1f72071c051035e 0x1aac5298ea1163e) (w 0x1b4c3e183c506ea 0x4b4289851f05ce 0xdd452943c58e0e 0x1f0e06580bf1046)) (q (w 0x1443e180e50221 0x144c38383c502f6 0x28ba0bdc12d0a3e 0x394492811105ce) (w 0x5ec5ea805101c6 0x1c1c24e812d0a3a 0x4b63a9835a81c7 0x1b7c4928c270121))))) (q (q (q (q (w 0xd146b040918e0e 0x5ee43086df0e06 0x179c2138a9f1be5 0x137403f8753054e) (w 0x1f942b2856108a2 0xae46fa8345903a 0x12f42ad869700c6 0x5ec43c88611d6a)) (q (w 0x2aaa0bdc0e30e0e 0x81c16b835b8046 0x1c1473280c51022 0x38c383886110be) (w 0xf14397817a878b 0xfb20bdc0e310c2 0x5ea1e2c5e30772 0x161c5c5470585ce))) (q (q (w 0x1a1c58f8b4708f2 0x1c1c031886d0b06 0x161e07186ab0da6 0xabc19f8cb314ed) (w 0x214c5b347c38d56 0x161c0f58209120f 0x1c1c3e1815515f6 0x3144084587855e)) (q (w 0x29d41038e8b13f3 0x2f146f24a2b85ae 0x28ac06a8b1310b2 0x28ae4e789b300c6) (w 0xa245a2831706f9 0x12e43f28565081e 0x187435d881f103a 0x26a43868659133e)))) (q (q (q (w 0x28ac1a589f51ac6 0x18c4d989cf184a 0x21c404584bd0d2e 0x1c1c1a0885702f6) (w 0x1c1442f858710f2 0xee4650431781c6 0x1aec343886d03de 0x1a5c03183171026)) (q (w 0x1c1c382885f097a 0x26944fa431781c6 0xd2c35d86590cb6 0x8245b3881301aa) (w 0xc5c4378eb71b92 0x5ec25e869700c6 0x161c43c82af0e0e 0xc5e071870510be))) (q (q (w 0x147c42c873b1565 0xc5c28e88790a26 0x3a740bd431781c6 0x66c42b834101c6) (w 0x5ee071817b062e 0xd1435d431785da 0x1a5c031807f177a 0xc5c47a8707097a)) (q (w 0x2f5203fc17b05e6 0x1b7c5f884430122 0x1fc28e8513093a 0x2d1a03fc17b05e6) (w 0x55437e848d0b06 0x1cec15787c3058e 0x1fc38380918da6 0x1d4c52043178b3e)))))) (q (q (q (q (q (w 0x22821a2c3351cca 0x19e06a80d900ce 0xfd401b80b30205 0x26cc2f384a30472) (w 0x207c409847d0ef6 0x12f434b86bb1692 0x24640f78c3a8167 0x340410080b30d0e)) (q (w 0x19c031832d14ee 0x191437f437d868a 0xa4c6808a5d0dae 0x1f7434382070166) (w 0x29940aa80c51232 0x220c5f0806706fa 0xd040bd8345124a 0x1374207870700fe))) (q (q (w 0x2ce03184bd0ac2 0x1294033c34500cd 0x26cc53f86bb0cb6 0x18c05987df0fc6) (w 0x5ec38384bd0d2e 0x2472059c31700fe 0x1fc38380b3068a 0x2012059c17b05e6)) (q (w 0x24946eb8a55018a 0x2aea18bc09117aa 0xbcc18b437d8bc6 0x1fc2cf80b30a3a) (w 0x2ce0bd849d0e0e 0x242221c0ef1d49 0xd1448d40919cba 0x196c4d2870a891b)))) (q (q (q (w 0x233440986bb0cb2 0x394c5b389250696 0x244033848d0412 0x5ec25e869700c6) (w 0x1fc15787070166 0x2c8c0f5890680cf 0x1f0c0b38afb1236 0x19a048c2af042a)) (q (w 0x2492033c17b05e6 0xbcc18b80911ca6 0x1c1c24e80670a3a 0x2cc03f817b01c6) (w 0x1fe0bf829080cf 0x232c04a86430e1d 0x39f406187dd1962 0x1424154807f0242))) (q (q (w 0x1cbc44188a11096 0x6540d0817f0e0e 0x5ec033819f0316 0x1fe39d836480cf) (w 0x34dc1dc8e9707dd 0x10742ca409180a2 0x32c75440b38842 0x246c2df891881c7)) (q (w 0x2c4638bf48243 0x38ac1f7843f07b6 0x59e1dc805115c6 0x4fc04086330c9d) (w 0x1d4c03f82010a06 0x4840288aab054e 0x59c38380670b7a 0x19c2de8707093a))))) (q (q (q (q (w 0xd141768e9a80ff 0x19c38381211d4e 0x271c72b408180fe 0x4fe3a98dc105b2) (w 0x5ee23d8ea31821 0x19c433f813f1799 0xee46208c550b2a 0x1c1c03f80810c0e)) (q (w 0x1f7203fc0670b7a 0x86c07188db0416 0xa4c57540818412 0x31424a40e39066) (w 0x2a4407e813f8906 0x191473d42919b92 0x1dfc73982910526 0xabc16c83451b7a))) (q (q (w 0x3b22148c6af0412 0x1374071829101ea 0x3b143ef84510ac2 0x3540ca851d1c3a) (w 0x37244418861124a 0x2040038341068a 0x16f425e8063093a 0x1fc6de820900ce)) (q (w 0x3a7c00340818e0e 0x181c2c08e1b0b2a 0x18c03f80810523 0x1fe03385bd0e0e) (w 0x31c45bd829f03f1 0x1fc1738e9a8103 0x1c1c028884500ce 0x3a9a18bc0670b7a)))) (q (q (q (w 0x1fc033831705e6 0x12740b38e9c862f 0xc5c03f80670b7a 0x80411943658e0e) (w 0x5541968a771a02 0x1c1c18b836503de 0x73a18bc0670b7a 0x82c4a1432d9bce)) (q (w 0x16f403180070436 0xd96383831700ce 0x37ac739863d1819 0x1dfc2ab82391d12) (w 0x250c07a80310046 0x2d9c6e48dbd0d5e 0x125a20ec209055e 0x3a24745820507c2))) (q (q (w 0x1abc20e8483018a 0xdec03385bd06ca 0xa44383831700fe 0x16f43838063062e) (w 0x1ebc02c406780ce 0x1662da80671166 0x6dc36a8e7f0ab1 0x1fe52389eb052e)) (q (w 0x120474183cd0ab1 0x278c0d888df110e 0x322450e84710196 0x1b3a102c75109f6) (w 0x1a846a5429189f6 0xd962408b04862f 0x10761f9802707d1 0xb82246ca2f10f1))))))) (q (q (q (q (q (q (w 0x1124097458781ea 0x19c48b86b31166 0x2e7c528412f80b2 0x32141028a9f088a) (w 0x179c23882911912 0x22cc27d849d0c26 0x1fc54e444980ce 0x109c2f38a1d1912)) (q (w 0x1274459844910c2 0x4bc27d805900ce 0x109c40c858c8c7b 0x16415384fb093a) (w 0x20ca2c6c44b036e 0x28746d8858d00fe 0x127415385e71912 0x22cc31e80ff00b2))) (q (q (w 0x1fe09784fb00ce 0x36c432b8e8716ed 0xbb447a88330526 0x20544d785e708e2) (w 0x246409086870d76 0x22cc09784fb00fe 0x19c34b8063093a 0x1fe31e84c100b2)) (q (w 0x179c506808107ad 0x1244473408180a2 0x163631c845b07e6 0x163404080cb1419) (w 0x21ac03385e700a2 0x1ce2040c06700b2 0xc5a2c6c75117f6 0xa4614884711cea)))) (q (q (q (w 0x16343a88bfb1769 0x32246668c84862f 0xf341028a508b1b 0x3224642858d153e) (w 0x1d4427d85e708e2 0x16424e82058c26 0x13ec148458d8e06 0x80463142918ea2)) (q (w 0x3a741a088330396 0xc5c2c68a1d0522 0x1fc1bd80590ea2 0x387a040c08109f6) (w 0xbcc04041cb817e 0xf0c251407f80fe 0x11f406b408181b6 0x13ec0a58e1881af))) (q (q (w 0x52e2f1816681b7 0x164033849d10d6 0x1d4406d416780fe 0x1fc02c81670523) (w 0x2b2c6b789be82cf 0x177430388b3054e 0xa441798067122e 0x1fe02c807f02ce)) (q (w 0x1fc033899312d9 0x25b418b805882cf 0x59c1bd807f00ce 0x1c0c102886e82cf) (w 0x164033896d02ce 0x21bc0a5807f093a 0x52e03f849d00b2 0x1bec1538c4d0499))))) (q (q (q (q (w 0xcd46ac867b0dae 0x1643aa82ed1206 0x1fc033896d09f6 0xbcc48d40598296) (w 0x1660a5807f00b2 0x372203fc5b5025d 0x21ac47f821b12a6 0x4bc03f82f305ce)) (q (w 0x1ebc033c05900ce 0x18c224800680ff 0x4be03f806700b2 0x19c07f8703062d) (w 0x111454f8a508297 0x184c6448471190a 0x175c0a584fb0ea2 0x1c03f812f06f6))) (q (q (w 0x19c02c8063093a 0x52e1088586825f 0x175c3a8847101c5 0x4bc03384fb00b2) (w 0x1abc6e7406780fe 0x181c2ca407f8412 0x1642c085c90772 0x1d4c490405980ce)) (q (w 0x285408a40678e96 0x4be0768a0681c7 0x24744758bc71209 0x59e17982f505da) (w 0x311c2d88ae50499 0x36fc33b86d90db6 0xd8c3a3862302ae 0x824567891c840b)))) (q (q (q (w 0x2472148ce5b05ce 0x241408b8dc90b6a 0x59c43880ed0522 0xa462b5839282cf) (w 0x25844ca81671305 0x25842e68adc82cf 0x59e0b3898d1306 0x332218bc47f12a1)) (q (w 0x1ac4261898d0e82 0x20b465c434192c2 0x17ac0ef8c130f3e 0x32721e1c68b0be2) (w 0x2ec455382130e2a 0x24741e189050bee 0x170451a8ce10e46 0xa344bc8a2311d6))) (q (q (w 0x2644076859f0d62 0xadc3e543c38d3e 0xe343e5444585b6 0x247417888eb00a2) (w 0x11fc62c844506c6 0x3b41e1898d12a2 0x2584358834110e2 0x25421a0c167132a)) (q (w 0x112629b8445983a 0x1f2a2c3c2ed1209 0x25bc29b8c73193a 0xd064ca89610682) (w 0x2b322c6c2f31239 0x1eb40f88683067e 0x25e4369847f055e 0x1a1c4c88951120a)))))) (q (q (q (q (q (w 0x173635886850d12 0x234a2c6c1170b19 0x184e4ca891d06c6 0x161e4ca858d0b0d) (w 0x163607980fb0f95 0x28d22c3c58712c2 0x161c4c689950e82 0x343e5458792c2)) (q (w 0x2c3e5463d8016 0x31cc6c58b6f09fe 0x14dc5f186d30d62 0x1cf45f1844706e6) (w 0x2e4429b86b11462 0x1a8623f84b089ff 0x2dba2c3c58710e1 0x1b3e36982d706e6))) (q (q (w 0x7ec3e28d5712f1 0x2472367c5ed0d9e 0x1c160bf81910ed2 0x1b3a383c2e71209) (w 0x207454087e51906 0x2c244bc46cf9026 0xb9c2da85bf120a 0x1a542e686cf0d76)) (q (w 0x144c0768a35131a 0x1cec2a588b10e0a 0xb9c4b189048d9f 0x265435886130d9e) (w 0x263435886130e6e 0x25ba309c9950d3e 0x3b44ca861309fe 0x25446c3870689ff)))) (q (q (q (w 0x17ac0c889b909ba 0x1f2a2f8c7310be2 0xb5c69382b71a62 0x17c448e8363149e) (w 0x1114289854b1162 0x264407686b10b9a 0x2632222c44912de 0x161c27f84450786)) (q (w 0x25844ca81670682 0xd0662c87ca82cf 0x194a1e1c7231469 0x14bc31e4445975a) (w 0x11265b987a316ea 0x33d4281838b0889 0x14bc31e860d0e02 0x111635885350ada))) (q (q (w 0x11142b984fb12a1 0x24744b784710892 0x1c94396872b1322 0xf0e39183c3131a) (w 0xb72222c47f1415 0x20e410c85a903f6 0xadc63985131846 0x260c34c858d0f96)) (q (w 0x17b41df83cf07a2 0xd02224c6b10bde 0xf0c18b8449158a 0x2b420b3c96102ce) (w 0x6542748317863e 0x80415382908683 0x119c31987aa8523 0x12821e1c24107ee))))) (q (q (q (q (w 0x112665684330cd2 0x2e3a27fc75d0f29 0x2c822c3c66f0cea 0x26ac32f8017064a) (w 0x163613c8b30802f 0x16a648980591229 0x1a277c4ef1911 0x624421400780c6)) (q (w 0x14bc27745cd833a 0x183c19c870089df 0x17be298891e8673 0x23ec75980591211) (w 0x1d541a286348be3 0x164c194461389f6 0x1d5460d8335151a 0x1eba194caef09f6))) (q (q (w 0xca619485938c26 0x2b52309c3450f5d 0x156c30985f1143e 0x12c2194c32910ce) (w 0x1d5406d45f18792 0x255206dc5930f5e 0x17d22c9cccb1852 0xabc46b824b01e6)) (q (w 0x219c3588df90b26 0xca43d780db1292 0x29d428140db8eaa 0x111c329424b8702) (w 0xe0629a85f08653 0xe0464e8c730755 0x36a2c9c5350d62 0x17144ae40db97ae)))) (q (q (q (w 0x36aa2f8c8e312ca 0x1c9c4cc46138d62 0x1964377463580c6 0x134c2aa463d8dd6) (w 0xd92269c4b3096e 0x178c2ce436589ea 0xf545ed459d8772 0x3cc1d343d58c5e)) (q (w 0xa9404f462f81f6 0x130c4aa409f88ea 0x197e02688488cb3 0xd1a34fc3611409) (w 0x3cc05743478256 0x12c2243c487056e 0x158a367c3a90756 0xc542b143138626))) (q (q (w 0x1bae15a8b20862b 0x13fa377c0a101f9 0x2dec4a144ff836e 0x1644a547058436) (w 0x24c064832c8e0f 0x337408881ed070a 0xc45298b7b18e2 0x2b8c1f78e2f0066)) (q (w 0x1442f183b90122 0x380c37d8dc08123 0x388a049cc39055e 0x1504610432d94ae) (w 0x16447d43858a8e 0x1764687470d91fa 0x1b4c39d85ae8e1f 0x1c5621c8a328b5f)))))))) (q (q (q (q (q (q (q (w 0x168a397c4f916e1 0x126a00fc5a5003e 0x13f461745a389fa 0x7e3da801e8e73) (w 0x2be239ece0302a9 0x1bc44f34755855e 0x8c2378c6a5055e 0xbc0354769840e)) (q (w 0x203a3cac2af022e 0x3a4545479f817a 0x37c074880e8f47 0x44406589488f6b) (w 0xb9c47e87b500a2 0x1f0e2da82f310d2 0x396a3e2c0430899 0x19945cb80d51a22))) (q (q (w 0x1cc445c8bd5164e 0x12f4359848f093a 0xb9c49247cb89d2 0x1aea3e5c7cb035e) (w 0x2cac5a048198b8a 0x20b4160892c905b 0x34643398b548583 0x25645178a230582)) (q (w 0x288c4cd42c1921a 0x96413181d8905b 0x331c49248458482 0x20b4479887905de) (w 0x364a160c99b0582 0x177c362484b8772 0xae40fb87590b0a 0x212e4258d188bbf)))) (q (q (q (w 0x2492443c5431b15 0x177e4cd85df195e 0x72e08981cb021d 0x32415f831f1131) (w 0x20b42ef48b38162 0xad412642c18582 0x316440245df8bea 0x256423f8d37105b)) (q (w 0x24340f788f2918f 0x21e4465c2ed05ea 0x3012463c2c1118e 0x24a443c48d781e6) (w 0x231c47981f705ea 0x12da473c9590582 0x2012475c3c90d62 0x12d41e88675015e))) (q (q (w 0x125426584d10966 0x11fc1da88eb1282 0x23ae30b8cc48ceb 0x243233ac62f0ce9) (w 0x201464780bf01ba 0x11fc35684b707b2 0x2d8c4a040dd8cea 0x25dc1da83d113aa)) (q (w 0x123406284c3100a 0x25641608675121a 0x20b605f882c8d5b 0x11fc35682ed10f2) (w 0x1ab64ac82c10cea 0x1c0415688b31339 0x2014131825f000a 0x12346c380bf03f2))))) (q (q (q (q (w 0x260434381db10f2 0x231c47386750922 0x24a33ac9590582 0xbb4492890d0d62) (w 0x1aec391867505e6 0x1fcc4d7876d102a 0x33f474c857f0b16 0x76c35680dd1316)) (q (w 0x239c1d789810d0e 0x18bc4ac82c1118e 0x90454987aa81bb 0x1ab63988bb68ceb) (w 0x126a3f9c1c70395 0x6bc2aa84cb105a 0xb9c49287f30396 0x3074076890d1a4a))) (q (q (w 0x1fce358847f16a2 0x249448688d70125 0x1fcc43c82f305da 0x256447380dd0d62) (w 0x81c40240938582 0x380c16c80dd9476 0x2f5446047f3855e 0x185c2f38656905b)) (q (w 0x25dc24a84230ade 0x1aec3918731127e 0xebc2c589af102a 0x284196828f1926) (w 0x1644ce86850d2e 0x262c2bf8e9912d2 0x1fcc339898100fe 0xd6c40244239b82)))) (q (q (q (w 0x37043f982d50846 0xbb4479890d03d6 0x13040ed82f51196 0x160449d435b92d2) (w 0x28405481508847 0x4de26881368adf 0xb044ac809306b5 0x2df40f8880886b7)) (q (w 0x295c06e47f39d26 0x7ac6e08a7505ae 0x25641ad80710d02 0x120c64940718582) (w 0x1c4179892481bb 0x2ab468840718582 0xb042da82e7091a 0x1fa21adc07110f2))) (q (q (w 0x1584058866719b2 0xc7c27487cb164e 0x5f40e5889902fe 0x1644ce87310d0a) (w 0x76c556851f097a 0x199e117890d12ee 0x36e4111874f0215 0x2f9452a81af01ca)) (q (w 0x72a333c6671172 0x256433381c7155a 0x249404989690582 0x72e038887906b6) (w 0xc2c27481871059 0x243453287f31772 0x12f402c899d1cb6 0x21e2333c8b912d2)))))) (q (q (q (q (q (w 0x1232340c071021e 0x23cc03882c105d6 0x2ab4340448d8396 0x1a06246807110f2) (w 0x1a040d78aad0ccd 0x25640498977091a 0x249403888790582 0x72c3d781cb06b6)) (q (w 0x24e2978d8a80e3 0x20120e5c2a70465 0x31640978865056e 0xe3440242c188fe) (w 0x11fc62c82c100a2 0x130c25e887912d2 0xb064ac8b431336 0x168a1adc4f50929))) (q (q (w 0x2941d4448d8192 0x33945d484948b47 0x199e0dd84fd091a 0x38fa00ec7450039) (w 0x177432b46818c22 0x11c411474f8c12 0xfdc20085108f97 0x1c9c28e8c788fe7)) (q (w 0x110420f8c20905b 0x38441148b38996 0x9fc12648c181d6 0x232e6b4890a918f) (w 0x393a46bc4631841 0x11ac61048e788de 0x3cc411445f88be 0x994463446b81f6)))) (q (q (q (w 0x11c417e86570caa 0x1ebc15383990736 0xc2c633813c918f 0x1e1c4da86e70dca) (w 0x1864124883d106e 0xa9c6628db10bf6 0x220444f852d01b2 0x71c0e081b710be)) (q (w 0x1a1436487af118e 0x1274386890b0e4a 0x7e209ec75b1212 0x8e411b83b90536) (w 0x208c018802f07de 0x14453c81131b76 0x156c1bd84c110be 0x4f63ae813c918f))) (q (q (w 0x1ac4479c0f91651 0x18ac3408aec920f 0x2c8467f86551842 0xdfa36dc6db0db2) (w 0x1bac1c9493f8a96 0x250668e89088dd7 0x24224a1c47f11f5 0xd843b94953998e)) (q (w 0x1dce2898523113e 0x28da4b0c30b1059 0x119c66b46278c4e 0xa5c2818e6892c7) (w 0x260626a868292f3 0x260e05080a5096a 0xfa24c9c609132d 0x267e3c983cf1166))))) (q (q (q (q (w 0x22cc0248dd30965 0x208a4d2c3e907de 0x26941e889a998e6 0x26ae1dc85691b12) (w 0x38a411185a305b9 0x12bc2568c2107e6 0xf444d584cb1166 0x170c6b988d9134a)) (q (w 0x15a46c4899f1206 0x2ff24cfc5bd0772 0x11fc50383cf0c5e 0x82c0798404934b) (w 0x269423384411842 0x3a6c72f8793140e 0x7ca220c47f133e 0x16044cb85990c16))) (q (q (w 0xe144e545998b8e 0x3e435884ba8b8f 0x26960d188f4933f 0x23ea4d5c6b119dd) (w 0x271e22d89bf872a 0x3a6c72f80511581 0x13b422c8c209397 0x27ae47d8459883e)) (q (w 0x16042ca86371135 0x366c6b6489b8772 0x27d62408051092e 0x1f7c4058e1d1219) (w 0x220442481990ace 0x12f439884dd09ea 0x824555480b91fe 0x2d9442f8baf140b)))) (q (q (q (w 0xf9c24883a7015e 0x202c33f84d10902 0x27ac23a889b0416 0x16f447d844111fa) (w 0xf9e22889c71216 0x2ebc70e82051219 0x19c41f389f510be 0x16f444d820b1016)) (q (w 0x21240cc85670fbe 0x137427a888108ea 0x271c485873108a2 0x23f44f588ff097a) (w 0x16621f3c8fb0882 0x23ec1f38e5f0772 0x12463558b0087cf 0x165458c80d51d29))) (q (q (w 0x1ee445f85fb0b42 0x3704248890d0a3a 0x170c46c8c410b7a 0x1f7c4e787e1136a) (w 0xee425e87310ace 0x124622088fd11fe 0x124447a80911d39 0x11d446c88490332)) (q (w 0xf9c4818e9b0b86 0x137422884f51102 0x23fc4e3890b1166 0xdbc47d844113d6) (w 0x1d1c67c43e7883e 0x16663c988fa8923 0x66c47a47b99166 0x13d426788810922))))))) (q (q (q (q (q (q (w 0xdfc4d288488fc3 0x1f84610851108c6 0x157428e890d0d4e 0x2edc44f881d0fca) (w 0x1a5c37a88fb0d76 0x137422887b911fa 0xf9c342841f1166 0x242c23888ff0e62)) (q (w 0x166447e47b9938e 0x11c447f87b9097a 0x107c1b745999166 0x125c05f840486df) (w 0xdbc23f83d107ba 0xdbc46084b286df 0x12f442f88fd11f6 0x23fa1b7c8b30986))) (q (q (w 0x23ec1b783dd88b2 0x23fc0c786ac86df 0x114423a84711092 0x1ee6073889f0d0a) (w 0x107c5b684cd1355 0x1ee425944cd9166 0x242c45984dd099a 0x240c34a83e7138e)) (q (w 0x1ab2266c36f0b32 0x11c442488ff033e 0x1144266885f08ea 0x271c485868509ba) (w 0x1664481869507ce 0xd9446b44cd86de 0x66c44f88491102 0x11445db86f50346)))) (q (q (q (w 0x1a54342841f09ba 0x23ec1b785991206 0x1ccc1f384cd11fa 0xe621b2c9c71216) (w 0xda43a3871d0c7e 0xd940bf889f11ea 0x23fc3988bb70dea 0x22cc26e845108b2)) (q (w 0x1a544e3890b0d0a 0x23ec1b785991206 0xd961f384cd11fa 0x20743f2825307b9) (w 0xd9448687250d76 0xdbc26688fd11f6 0xf9c2cc89030d2a 0x11444e3890b0d0a))) (q (q (w 0x279c484425389ba 0x1a8c350436584a6 0xf76305899686df 0x94c48486491441) (w 0x13740af436586ca 0x15942b0840f086a 0x11fc2208881030e 0x2ef448088f71a7e)) (q (w 0x30820afc90b0e1a 0x13ba1f3c5430a92 0x242438688ff12e2 0x23ea22cc6df1196) (w 0x232c484870d0882 0x1d4c4bc44cd8dbe 0x36246b9839489df 0x1b7c46589090e1a))))) (q (q (q (q (w 0x34ec2e3439591f6 0x232c484870d08fe 0x34ec47d45498dbe 0x292c05f88228b33) (w 0x18fe1fb8d968b8f 0x2db2324c6a9181d 0x1c3427b86a18b32 0x13de36f88cb1212)) (q (w 0x25c42388e2d0ae5 0x16b454446f591fe 0x23ec2e3885e8f73 0x232c484870d0986) (w 0x1ee45b645c78dbe 0xf4447d847f1a76 0x1b7c46589090e1a 0x1ee452588fa8f73))) (q (q (w 0x1b7c46589090e1a 0x1c341e48513137e 0x1f8636f88cb1212 0xf441e489bf0b8d) (w 0x1b7c46589090e1a 0x1cdc38889dc8b8f 0x2fac32488f50c32 0xe545de8901099a)) (q (w 0xf3c4818695077e 0x1c341e486f50b8e 0x1c4636f88cb1212 0x23ec26e87b91495) (w 0x20743f287b98ac2 0x1c44486872b0d76 0x133437a81990b8e 0x1a541e48395177a)))) (q (q (q (w 0x242438683cf1206 0xf9a388c6df1196 0x22043f087110b32 0x232c484870d09ee) (w 0x3b0227bc8490dbe 0x232c48488fb02be 0x240c2bf85830dbe 0x5820afc4c51202)) (q (w 0x6c0018069023a 0x23d2001c5a703fe 0x17ec68480698b6a 0xc10a81dd0b12) (w 0x1df43c5815f0272 0x18745a287b70f7e 0x277421e85f9081e 0x26bc54089cf0fca))) (q (q (w 0x2054409881d0f0e 0x1aec26284cb103e 0x171c0c7872b0aaa 0x133448288f70ab6) (w 0x1a541e483bf177a 0x24041e789030afe 0x13dc44f8849072a 0x242438684ad0a26)) (q (w 0xe38186df1196 0x1c3400184590d41 0xe36f88cb1212 0xc486854911f5) (w 0x232c484870d095e 0xa246f640038dbe 0x103c2b28a85168a 0x243429183510bf2)))))) (q (q (q (q (q (w 0x169c30c826f0c92 0x273c3f289dd087a 0x207425c89af1502 0x1aec40f88151026) (w 0x133448288f70e6e 0x15fc34a83bf177a 0xe5448083cf1206 0xc37a818f0b8e)) (q (w 0x232c484870d0792 0x212427b889f0dbe 0x243429187b8823b 0x1f944ee86190c92) (w 0x1aec409881d1502 0xe545de8901099a 0xf3c4818695077e 0xc37a818f0b8e))) (q (q (w 0x232c484870d0792 0x212427b889f0dbe 0x586395898e82bf 0xc37a811d02be) (w 0x232c484870d0792 0x1cdc0b040038dbe 0x242438683c90dea 0x23ea08ec6df1196)) (q (w 0x57e1ef8b6d1c56 0xaac32986550c1a 0x186400184750ea6 0x1aec4098a8113ba) (w 0x1bd42e38bbd023a 0xefc1ca89010792 0xf3c48184cd0d2a 0x1b7c46589090e1a)))) (q (q (q (w 0x7762da890882c3 0x58447a86df1196 0x19446e6823482c3 0x5842f382a9009e) (w 0x27742d3861903f6 0x205440989af1502 0x1bd42e3811d0d76 0xf241df8bbd099a)) (q (w 0xf3c481857f0d2a 0x1b7c46589090e1a 0xc23a83951202 0x17ec3918656823b) (w 0x26bc4098c190d76 0x7ec3b887f71502 0x179c23a869518c6 0x8f45b641618552))) (q (q (w 0x5842e388ff08b2 0xaa402783f3075e 0x2ef448084cd0bce 0xf3c48183bf072a) (w 0x2424386800308ea 0x23fa0b0c6df1196 0x1a20ffc1610f5e 0x1b7c46589090556)) (q (w 0x330211ac1610006 0x27744868a810e56 0x19544738619070a 0xe545de8901099a) (w 0xf3c4818695077e 0x1b7c46589090e1a 0x171c08e800308ea 0x1a2001c1ff046a))))) (q (q (q (q (w 0x232c48480030ea6 0x1c340af81610dbe 0x166436f88cb1212 0x1b7c46589090e1a) (w 0x2b1462c88228007 0x232c484870d0006 0x151c32440038dbe 0x250c00140698c52)) (q (w 0x1b7c46589090e1a 0x47624c870a8007 0x273c3728e010491 0x205440982fb136a) (w 0x1b2435d806d102e 0xd2c71b415f8d26 0x273c12489a70c32 0x42a0b0c6930fbe))) (q (q (w 0xc48541ff942a 0x15ec1b28576846b 0x9be3548b00847b 0xb5c486834b00d9) (w 0xa264a980fb159e 0x1ac415b80f305b9 0xecc2c589008557 0x30c0008011070b)) (q (w 0xfd401c88230206 0x81c10489030102 0x1374251890511f6 0x2e400983848003) (w 0x76c41181030186 0x2aac11980370092 0x1efc2f387750002 0x1584207843109ba)))) (q (q (q (w 0x26cc3f284a30aca 0x19a423e877b135e 0x204c40e88fb08f2 0x1aec5a4881f102a) (w 0x1a5c153890511ee 0x37bc47f813912a6 0xe2432b400181b2 0xecc74d8ab11ba2)) (q (w 0x208c15b84830186 0x158422884dd0092 0x23fc0bf89530aca 0x16f415382391bde) (w 0x24341b181d08023 0x3a6c6e88e1d0436 0x120c06183b3154a 0x110447e85bd056e))) (q (q (w 0x3b42009c8230ab6 0x1241dc8aab0b36 0x2041058e9a8103 0xf341e240138026) (w 0x18a448640818092 0x16841538651186e 0x108c4dc89030bf6 0x147c71283bf0cca)) (q (w 0x2ebc0d4889f0952 0x1a5c2de817f0d0a 0x2b8c42f40b98e62 0x2e622088fd0172) (w 0x308405c8e491d35 0x1374129850709ea 0x1f7c4d989cf0026 0x130c33688fb0e62))))))))) (q (q (q (q (q (q (q (q (w 0x23ec1dc8a6c8027 0xaac47e801309ba 0x4e001890b1046 0x148c0b0801111f5) (w 0x3a6c3578205121a 0x23fc26181a9113e 0x2aaa008c5bd0382 0x22400880130092)) (q (w 0x6a444f81c111fe 0x26e2008c0031216 0xecc2ca84dd0bf6 0x17d405088fb0772) (w 0x19bc33c86c70a46 0x1d1c1848d7b121a 0x93415b8291024a 0x242c0f688231b82))) (q (q (w 0x8042b582070006 0x19dc6e08dda8027 0xecc1be8c410292 0x15ac1dc84830186) (w 0x4c41188fb056e 0x81c10082091d36 0x6a444f817f0022 0x16f40e088ff0986)) (q (w 0x1f4435a86b70023 0x4e42f8baf0d66 0x1a1439884e70001 0x1a5c28f80d91216) (w 0x2e626188fd0e1a 0x281c41182b710c9 0x230423f8ced00a2 0x14dc3a4823c824b)))) (q (q (q (w 0x33b41c6882283a3 0x285452f4125824a 0x32ec285421b9102 0x1942129c36f1a5e) (w 0x2ef415389d70bba 0x1f445d786850d0e 0x15843f18a7f0d76 0x308444f844b0316)) (q (w 0x130c3958d2907ce 0x1104092885f08fe 0x144c6b289090d26 0xa46265836509ba) (w 0x14d41b2c4f91841 0x1254265829111fe 0x33b44d4429188fe 0x6540af42918522))) (q (q (w 0xdf62918d4686df 0x22041c2cced1741 0xdba1efc4e9072b 0x20743f285610342) (w 0x1a4c26186850d76 0xc641ab436f8e56 0x327c13886d11466 0x1ef43d386c90e16)) (q (w 0x144c1ef836e8633 0x11fc48286b1096a 0x23fc092885f0522 0x8d46b289090882) (w 0xa1a1efc47f1b32 0xa441ef8385024a 0xf7e274836e870b 0x1dcc2208905046a))))) (q (q (q (q (w 0x359448486b1175e 0x8d21f3c12510be 0x22045d082070512 0x2ebc358877307ce) (w 0x130c14884410fa2 0x3594484812510be 0xf9e27a8b028513 0x136a211c009019d)) (q (w 0x14d4610443d8b5a 0xa1c4ea444b8a5e 0x23fc14881251842 0x116609c83850512) (w 0x217c2b9875d175d 0x49427683850896 0x242414488ff08b2 0xa2447f84711aca))) (q (q (w 0xe42144c291072a 0x329c2b542918ad6 0x6cc5d0805f02d6 0x6ce342822082d7) (w 0xa2448686a9127d 0xa240e8890c8443 0x62c110889e83a3 0x217c0bf81d111fe)) (q (w 0x23fc0ca8881024a 0x49442f817f03a2 0x2204274823483a3 0x14dc3a48c888443) (w 0x12521c2c289121a 0x88423f8ced1742 0x88626e838511fe 0x2b0a1cac73b1949)))) (q (q (q (w 0x1b4c38d8b6f04fe 0xd9222cc73b0897 0x1a3418b436589da 0xc5e36484e90e4e) (w 0x187a23cc62f1869 0x112a23ec04707a6 0x1a429b86a91d7a 0x25644a580631292)) (q (w 0x1ccc396873712ae 0x39c4ed44998e46 0x10c621884488973 0x25345af85bf0d75) (w 0xbf412d82748893 0x9d634a844884b7 0x3672224c4690f89 0x19a400d44698336))) (q (q (w 0x2a044d984a30942 0x6fc27e84728037 0x1abc1e984c688e7 0x12262448ab48943) (w 0x2eca17ec2fd14c9 0xbf605382fd015a 0xc0c18384ab14c9 0x160435782fd0d06)) (q (w 0x99416242fd855e 0x83c12681f10b2e 0x83e17e82af0b02 0x1abc10782af1c89) (w 0x165c13282ca8607 0x2eb412641f183e2 0x83c2d9830303e2 0xabc2c086af05fa)))))) (q (q (q (q (q (w 0x8445ae893a83e3 0x1f6c15785810d5e 0x8441d4420f83e2 0x7c42c085b30b62) (w 0x18dc1f442cb8d5e 0x12841dc83a90b2a 0x7c42c0820f0596 0x1abc1ec84c683e3)) (q (w 0xb2e2368e78841f 0x215a0f8c5c903e1 0x1abc0a542fd8636 0x370452b8ac68297) (w 0x21d42da88608607 0xf660c4887a860f 0x2e62250c0e91731 0x2a5c54144ab81f6))) (q (q (w 0x22aa263c2af160e 0x1652266c851031a 0x13d421143bb8776 0x13de24084970926) (w 0x29a2285c0bf07fd 0xb5c11c852f856a 0x175c38280511a42 0xd0e41a83428a6b)) (q (w 0x11f466e816f05ad 0x27f42a7416f8422 0x20c09a840302ea 0x1341d48405074e) (w 0x44c05f80c90a16 0x9040b78c35021e 0xf72041ce770486 0x173c1f7416f8772)))) (q (q (q (w 0x36320bac3a9074e 0x82429a43dd876a 0x14d617d878e88fb 0x1a543b88d7913b9) (w 0x6fe0df8a4c8a93 0x1b1c3318d2b0e41 0x34141388c9e8a9f 0x13b427c89308ae7)) (q (w 0x95e39f82568aef 0x18e22a9c7470aa5 0x1a94622458b89f6 0x166607687b48b2f) (w 0x2e8229cc539120d 0x32c4fc459b819a 0x171e19886fa8b5b 0xcba0dac1b50a79))) (q (q (w 0x1d745f4432f89f2 0x175e36c85ee8a7b 0x258a2f7c0f90d3d 0x12041f3461d8bb6) (w 0x6ce39281b287cf 0x1d92181c35f0605 0x1d4c72b461f8e7e 0x19260318df68c73)) (q (w 0x24a2213c753084d 0x1aac10246699a9e 0x1a7e3438818840b 0x1e5a29ac5eb0a69) (w 0x186c19145eb8bda 0x69e0d38af28647 0x5a350c2411be5 0x1a7421840178eba))))) (q (q (q (q (w 0x11a639a84688863 0x2c4a35ac7531695 0x147c37b46b78d36 0xd0634683408da3) (w 0x5ea2dbc69b0b6d 0x60c02d417b8d3a 0x60e34d88cc80b7 0x22b218ccc230631)) (q (w 0x25fa37ac8af0b7e 0x1ec237bc9890b7e 0x82403f8dc1054e 0x1c16238801c8df7) (w 0x195a388c2b71ba1 0x11c43ae82a71562 0x3742390c7af0b7a 0xedc4c9473b9b82))) (q (q (w 0x1d1436c8b168e7f 0x49e15b81268ecb 0x6ae27885330355 0x5ea35cc8530d71) (w 0xa7c58e417b8a4a 0x2e0c49247738c16 0x760ab801c8eeb 0x19dc57682730b65)) (q (w 0x13a44e842738d4e 0x1d1454745b38e4e 0xea41d586128efb 0x1e3e6e082d88c27) (w 0x2d1413884350bd5 0x1cc403682490aba 0x112602f84488f2f 0x253a3d3c0c31aa5)))) (q (q (q (w 0x10ec12447b180b2 0x10cc12444398872 0x30ac12647b5886a 0x1ee674a8a750f6f) (w 0x1ede33f82b50f6d 0x1f1616d82b50f71 0x1f8602680cb0229 0x224418584e91649)) (q (w 0x253c1578c651672 0x12f44c486c90d0a 0x262c28e87b10e56 0x3652405c96d022e) (w 0x13c426d4819941e 0x13b43e941238246 0x7bc0e544db8902 0x2e5448585dd09e3))) (q (q (w 0x137414c481f8d12 0xccc4d787e50da2 0x299440a881d12ae 0x22dc05086bb1692) (w 0x38d43f3897f0dee 0x236c11984f103b6 0x14742f38aab0092 0x1fc3c786b112ce)) (q (w 0x35440f82a7055e 0x309c349872305ae 0x171c3ae897506f6 0x236c43b84c3055e) (w 0x242a14cc75d12ea 0x236c43b829905da 0x1b4637087628533 0x1bde36c85450e35))))))) (q (q (q (q (q (q (w 0x23c23b1c0df12f5 0x278a40fc87705ea 0x101a432c48109da 0x32c0888d111702) (w 0x2a8a203c9570ec6 0x176c6434763855e 0x23f40f8895e9137 0x85417585c30be2)) (q (w 0x82455445f18d66 0x3a7404889ca9167 0xc48586850d76 0x283245bc8fd0d2e) (w 0x23ec26e84e9142a 0x236402880031216 0x294c6d789fe9183 0xe8444f837501ca))) (q (q (w 0x230445b881d0fca 0x1cc42ad88fb11b2 0x12f424e80031216 0x20c1138a48916f) (w 0x1d1c0d789db159e 0x11c43be408381ca 0x23d417888b6844f 0x23ec09288fd0106)) (q (w 0x20e11388ff1282 0x293c113c2f111e9 0x208c46c821d056e 0x1df64a08051008e) (w 0x185a465c0c90229 0x1eba133c267085a 0x9440d9442d8bce 0x9464da89af0bfe)))) (q (q (q (w 0x158440b813b02bd 0x1f9453f84df0992 0x4ee28e84bd103a 0x217c47d812511f9) (w 0x2d82264c4c3097a 0x1a543e88903054e 0x29fc2fd86bb0e8e 0x1a1435987e31192)) (q (w 0x9b42b048c992a6 0x23ca136c5130a96 0x2336144890d0d52 0x1ef440385491001) (w 0x1ba437282550822 0x110414488f7120a 0xd8c2a745498d0a 0x233444f85190a92))) (q (q (w 0x205440989b51502 0x240c1df86950d76 0x159c21987930962 0x884264826d0ac2) (w 0x49442f844108fe 0x744144890d0d52 0x23244a987310d0a 0x88409284c90e62)) (q (w 0xa2448689530882 0x15e411e41d1846a 0x1eba110c7450e5e 0x23ec136c3b5180e) (w 0x10ce298853b1842 0x110647d877d1221 0x2ae228cc7451911 0x2eb46e245498386))))) (q (q (q (q (w 0x15e62238a668a9f 0x14323bec28911f5 0x208a286c3f70802 0x20065a187d1178a) (w 0x13a4440889f0dc6 0x2326003890b11f6 0x30b43de88070239 0x204c40e89cf0fca)) (q (w 0x2a5407e411d8a3a 0x22cc33f82b705ae 0x1f442de8dd10412 0x23240ae811d0d76) (w 0x1a4c357859f0696 0x1b2434284c1093a 0x242417988f50e4a 0x137c48288f71686))) (q (q (w 0x3fc003890b09ca 0x10dc00c83c6823b 0x6606c81650952 0x6444f83611191) (w 0x1e1c55f87e50aca 0x1c2c41e88391076 0x167c26f84e5023a 0x1c9436484c10d26)) (q (w 0x242c17988f50a3a 0x2d0c48480ff000e 0x5843e84019920a 0x641b785610b7a) (w 0x242c39284c1120a 0x2d0c48480ff000e 0x1c443e840198a3a 0x227c1b08b431002)))) (q (q (q (w 0xbcc47a80190316 0x24345a1890901fe 0x1d740db8a1c8033 0x8446d782da823b) (w 0xd2c357816185ae 0x341421c84a301aa 0x130440989b3139e 0x3fc003890b0e4a)) (q (w 0x5965a189090a56 0x1c840f68ecb0e75 0x1ebc5d782090396 0x1a4c0b286bb0b7a) (w 0x242c39286850982 0x2d0c48480ff000e 0x1cec70787b682cb 0x72c39081ed0b02))) (q (q (w 0x1a4c35786bb175e 0x2d0c48487250d0a 0x2e221e3c2090ba2 0x17f461081b307ce) (w 0x23d41a787bd0816 0x2404289889f09fe 0x304461b8709049e 0x189412687b70492)) (q (w 0xad44de8e0f0c32 0x23dc482867b0cfe 0x1c9436486930d5e 0x26d410485d102ca) (w 0x204c4e789b3102a 0x1c48588fb078e 0x2d0c48484c101fe 0x2d0c5d7890882cb)))))) (q (q (q (q (q (w 0x13fc704889e8493 0x204c4e781650492 0x13043578209078e 0x3fc003890b0e4a) (w 0x2c6a0b2cb431212 0x5943d743c780ba 0x66486801911fe 0x640b2c77d11f9)) (q (w 0x5447f4019921a 0x5be0b788fa87cf 0x397c036834b02c1 0x854357880902de) (w 0xf9c47e851d0992 0x23ec092870d1216 0x217c4868b431212 0x6442f821d0032))) (q (q (w 0x5865a18909044e 0x236400c847d10bd 0x6442f821d02c2 0x1c0c5e083788033) (w 0x58610480190b3e 0x8cc501825d07c9 0x33cc2e5863103da 0x1ac5d7416f8412)) (q (w 0x874411885f056e 0x24240b0816f0416 0x58610480191686 0x5860b08b4303b9) (w 0x23d40b7c5cf0409 0x8d200cc01902c2 0x5865a189090e66 0x208c5bd867503f1)))) (q (q (q (w 0x179c6428ae3017e 0x2d0c48485b51a22 0x3a7423888fb0032 0x7765a189090e06) (w 0x16d2105c7cb0435 0x28545a189091a22 0xbcc28e885f08d2 0x1b2434288fd0992)) (q (w 0x23ec144870d1216 0x23fa10dcb431212 0x9220eec21b03ba 0x8740ee421b86f6) (w 0x7765a189091d3a 0x23ec44086e30415 0x2434041889e8417 0x2302113c85f03ba))) (q (q (w 0x20743f283a105e2 0x1a1426486950d76 0x2d0c484870d1216 0x8d647d812511fa) (w 0x89c11a85c3116d 0x242442f812511fa 0x58400c89031686 0x86c0ee890d11f6)) (q (w 0x179c2da416191fe 0x110428c8365117a 0x86e5a1890911f6 0x89e5a18e9d1211) (w 0x5840ee84331219 0x774486821b044e 0x89c092870d02c2 0x4965a1890911f6))))) (q (q (q (q (w 0x13942ae84110dc9 0x61c32f80e282c3 0x158442f817f031e 0x2d0c48484c90cda) (w 0x8740be40e38a3e 0x23ec440812511ea 0x1274386890b09d2 0x38e0718b431212)) (q (w 0x81c100842f010d 0x13c63187c7013a 0xeca044c4510112 0x8c2cd80fd0906) (w 0x15ac3dc82011556 0x31046e08391064e 0x21240008e9b0772 0x23dc48282a70112))) (q (q (w 0x217c0ae812511ea 0x1c3448586850032 0x1f445a18909093a 0x1a5447d84e7081e) (w 0x13240c5856509ba 0x147c00c890301b2 0x217c33684e91102 0x1274386890b01c6)) (q (w 0x2e2000cb431212 0x40de88490022 0x62c33684e91102 0x23d4071885f0fa2) (w 0x1c344858685024a 0x65a18909093a 0x2d0c48480130399 0x24447d40119092)))) (q (q (q (w 0x236474d849d0ab6 0x242400c89030b86 0x13c1e240139686 0x2034486408988ea) (w 0x168404488bf0022 0x217c25488fb077e 0x170c74d88d90026 0x26cc4e78a7f0d76)) (q (w 0x1a1400087df0fc6 0x1a5424e870d1216 0x49447a80191206 0x2d0c48484c90ab6) (w 0x1b6c48f400182ba 0x74447d40118e8e 0x405cc8fd0113 0x23d2000c12511ea))) (q (q (w 0x2432071c1250112 0x38c47e851d0022 0x159c22885610a26 0x242c27484c902fe) (w 0x227c0d488810006 0x1f9409288f50002 0x465a18909103a 0x2d0c00885e70fa1)) (q (w 0x23d4000889f035e 0x3941054011824a 0x208c52a87d081c7 0x1b8c5a1812511ea) (w 0x13a407188fb1102 0x5aa071c0031216 0x38c44f416b8892 0x2bd45ff40e38002)))))))) (q (q (q (q (q (q (w 0x2c0448f82a30d8e 0x147448686ab0e8e 0x227c09288f50a26 0x4440a89b50002) (w 0x2424001890b0d0a 0x217a0c7c0e31686 0xdfc44a8881032a 0x23d43558747101a)) (q (w 0x5ec09d41d1824a 0x1b240b086e90632 0x1a5447b89050f6a 0x409280191206) (w 0x273c4d98815136a 0xc48586851026 0x132440e87e50aba 0x5aa0bdcb431212))) (q (q (w 0x67c44088490a0e 0x23ec041885f032a 0x154c0e886f71842 0x5ec48686ab0e8e) (w 0x63c2b0855d08a2 0x2d0c48484c901c6 0x23d4000889f06c2 0x4440e87e5024a)) (q (w 0x20e69389aa8023 0x49447a80110171 0x26e02f809a8023 0xd8435880f90f89) (w 0x23a43db82da8173 0x654009885e81c7 0x15ac44084e915a2 0x30ac095849f0616)))) (q (q (q (w 0x23a416d866f0f72 0x208c15b80ef1d2a 0x1b2405c88fd0a3a 0x236452a8e9b06c2) (w 0x242c34286bb0b86 0x4434a84c90006 0x2d0c48480191206 0x49447a8001113e)) (q (w 0x1bdc30e8c208027 0x243435587470aa6 0x3a6c46c8013054e 0x242c34286bb0b86) (w 0x227c1b080110006 0x240c34a84c90002 0x23d45a189090032 0x346447d4001824a))) (q (q (w 0xa1c01780fd015a 0x14f407182d908d6 0xe4c37087b709fe 0xa9c2de87731b82) (w 0x23d406d875d1bf2 0x170c46c8e9b024a 0x2d0c48480191206 0x23f409e890c8007)) (q (w 0x16f400186b10d56 0x4f2001c12511ea 0x23d4355890d085a 0x23fc35888fd024a) (w 0x19943ec40118002 0x17ec13286e71602 0x26cc42f865701b2 0x71c22f830b136a))))) (q (q (q (q (w 0x175c60f88151026 0x231c48686bb101a 0xa9c44f85e7027a 0x64481869509fe) (w 0x242406d890b0d0a 0x4409288f50eba 0x447f800311f6 0x447f87af1686)) (q (w 0x23ea008c1650007 0x1c743148c21065e 0xc47e853706c6 0x1d74008890d0bae) (w 0x447f812511ea 0xd9423289ac8003 0x1d2411e853b1842 0x243411088fa8007))) (q (q (w 0x242406d890b0e4a 0x49447a80011686 0x18a41b288fa8023 0xd8c008856d0e3a) (w 0x242c3918725121a 0x409288f501b6 0x3222008cb431212 0x4e00880010e46)) (q (w 0x2e61da85e716ed 0x194c38c861115d9 0x4c29d8c210172 0x307c37088fb070a) (w 0xd8c3558019054e 0x1c9448685d708be 0x406d890b0e46 0x7040088b431212)))) (q (q (q (w 0x463d7812511ea 0x175c008800311f5 0x36c4858725121a 0x49447a8b431212) (w 0x1c32001c0010e46 0x23fc398890b0112 0x49447a80010006 0x2c82000cb431212)) (q (w 0xa9c19a84ef16ae 0x465138bd88007 0x71c009c22f1291 0x236a044ca1b0033) (w 0x22452b80190b1a 0x643ae80128033 0x6668c89a08027 0x32c00c85f1102d))) (q (q (w 0x200cc6731292 0xbb4434408994ae 0x270455784268173 0x256c39589690e46) (w 0x14144a4412581b6 0x95c47684cb1896 0x256c3958969024a 0x173c00e412581b6)) (q (w 0x11c46ea401d88e2 0x33fc62584250257 0x1ebc1538cc50bce 0x25a439185d70b3e) (w 0x259c398895b0e4a 0x744af413d824a 0x1cc44b4895b027a 0x49609289670e4a)))))) (q (q (q (w 0x49609287c31229 0x2bda09ec3350001 0x28ec3f34165882a 0x3664475416b94ae) (w 0xa642788399039a 0x318c63285e7054e 0x38d43c78673080e 0xabc2e38dc105ae)) (q (w 0x81c0b5417b80b2 0x5ee02c817b0402 0x207a0c7c0c50fcd 0x331c4cc419f880e) (w 0x13a44ab419f833e 0x188c11641c19112 0x77602c894c83a3 0x2f9a105c673098d))) (q (w 0x21f4000421b8a8e 0x8861578d32843b 0xe3c163810505bd 0x1a944f382af0712) (w 0x44f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,139101174407345),(2,118209446748295),(3,1139537711398584407),(5,119860593524871),(6,119860593524883),(7,85771705958428),(8,9445872497403912167592),(9,7896075757792915562582),(10,1843241),(11,1013416031178457247),(12,22564485266549606837662186508564339318671228239913),(13,68627358603005040672876071147077681192),(14,140203236532417),(15,8053003013385211921342655961415758),(16,954848893111279751),(22,67102725648525156399890567),(29,123705259655192),(43,91819959591047),(44,139102516093015),(45,386578382959305066761281567924922548912145),(48,68009641365164960433545370),(49,16979599447),(51,141304223694912),(52,140204712845519),(53,140200686010534),(54,38388007003775639510253630),(56,17047003262),(57,5756068777312087449624),(59,67103020796430335752749201),(60,14161526950),(62,7859168750598867796102),(63,127006345175209),(64,8449568166842706763911),(65,122060220645529),(68,106115557081140),(69,548888),(70,1376296),(72,8449617709737545375897),(73,1108009218089869462),(74,6383334645262242160775),(77,62871706577752443885592718),(79,779210706197250184),(81,864774699459452952),(89,1044961022799651021),(92,963853891261874229),(104,954848893044170887),(105,954862087519248519),(107,103367511432038939214684179),(109,16980385985),(110,117111143178387),(113,9076829514695391387798),(123,1117010915759415416),(128,108203214755541699262930991),(139,140200686035094),(140,34897165353580491001487520691349085308468526243902),(142,123709823656095),(143,7748348669620493910163),(144,8486529200182671515712),(145,75566165760667020611018909),(146,117656402206806),(147,986374640124461203),(149,77379738971037750632390825),(150,1139516820744904863),(151,127008023134361),(155,995397782834733202),(157,34438059750186320007785057078093199682030616969268),(158,139101174472756),(159,120960574726291),(160,954849988259815447),(161,323988030240682755757852083229603596042392),(165,1040435979473903751),(170,125906699329705),(171,140203236270257),(175,11693429366128620427126433511567533167798162718748),(176,63145469524914422841368397206182887501),(177,21270041497080665636306441369171525654),(178,114852675792889672658165829),(179,876630),(181,76170185817991283838337148),(183,17114652865),(185,74961924081151212103073845),(186,127003392016518),(187,67103463518288104782012566),(189,64382421152935905049124951),(190,959372834039341206),(192,136353871487096),(193,8377207144781434183276034200887318),(199,9298118379386046562428),(207,1135013221117526140),(211,8191129075284660371601),(213,9445746396065931976861),(214,631418941572008347648717463702),(217,14020097521899533074492),(218,8301967182756440096913),(223,9408852909568585605265),(224,1135023664799686749),(226,8301827550826086908040),(229,1044941227764793508),(232,1148544913673797791),(233,125359158239381),(234,1148541614802854033),(235,127008022667411),(236,77380624464302782478155950),(238,1139536058171293783),(240,16711950551),(244,59156568563266547544185103954687098884),(248,15504023733),(254,9482639885309171630216),(255,5903647236802543517724),(258,140203303690433),(261,950365086639374484),(263,1044962122311327879),(267,14228332695),(268,3449191),(269,9408956492909435781240),(270,9408969986661927780404),(271,1148555359034204353),(272,117110136406169),(274,1148548761964495038),(275,1121502422235357337),(276,21104030009139818081447655068085469228),(279,8265100717857529208985),(287,1769972931565568044),(290,940873120095352198417305010221),(293,9334921799940307165334),(294,12483674284),(296,8458079279276121550873565743300653),(297,1121518367436087445),(301,12819341489),(307,138554371768461),(310,123709353992345),(311,1148539965200146604),(313,77078282337941882249027756),(314,113647439713906251845656664),(321,4706073678383980573385257452273816),(323,810733705035440277),(325,99516071190662),(326,2040037),(328,7121298993149788815517),(330,609136323133350497794323972231),(336,869291495843684413),(341,14429765779),(350,881448370804924729788666912789),(352,139646433239129),(357,68009641311112967805321352),(361,6494006103054195196039),(363,12752044182),(367,135252682383510),(382,5756068766864579731480),(385,125907034955957),(387,1116998271979683864),(390,623989487689469876103349305497),(393,4685909879623765975069),(394,4686035998006323879967),(395,314474552489441284032781615133),(401,314468205850267250514920595478),(404,9445795929614452318384),(405,103915996954781),(406,869294245563146388),(407,1153045214564884685),(411,77077581316609641717039261),(412,1153060607593291949),(416,2596457951153051749317209468674073),(417,1108002618469507225),(418,139101174407337),(419,623979815212817127169307402387),(423,14905541226988472623148),(429,986405430476644500),(430,140200686117036),(439,21104030033899525819792412865741619225),(444,801732003204415590),(446,871548477969045276132095811609),(448,1108009217821393103),(454,968391028141875336),(458,140204712829133),(459,8264708851354975846424),(462,8412530547010913353876),(463,139101174177937),(465,1117015859333079065),(466,1139527816666587289),(467,13221642374),(468,13355860102),(469,14161166470),(470,15234908294),(472,846776247694581907),(473,1031445275242807444),(477,71335183677961896652873934),(478,125358554316997),(481,9371990951015598104741),(483,7674624745370176069774),(490,9408884439714182652111),(491,8265100695865148883040),(492,5829873724570430832665),(493,1035945575865442438),(494,127557644689544),(495,21104030033899525819792412863057076249),(498,1062975419496824969),(506,262474421489161483201370275844),(508,13758513286),(510,127558449938628),(511,13892731014),(513,127008694124740),(514,14698037382),(515,138550613057660),(516,14093884498192089227295),(518,316950433490394291414177030221),(519,106390194929471083827011616),(523,139101979811997),(524,139100368904345),(525,120960709206212),(526,127557309071495),(529,810733705035423879),(531,139102986444974),(534,1908961),(536,886468435123296014099766976591),(542,619037123143232545581431955590),(545,139648648274046),(546,120960709206221),(549,9445881522749001416924),(550,62870046294216368882516103),(551,139101174227097),(553,140752992198832),(554,125906229502109),(555,3925388515712633758514657782762701783212589121),(556,1148557009710989532),(564,309521886338924840862033125405),(569,1153045213960446097),(572,127008023158981),(579,118207835963539),(580,9076816019291618295955),(581,7121127828872801714200),(582,1013427027301343385),(583,139654620700759),(584,1148555359436914881),(588,116556890579009),(592,127005539639431),(593,12617996333166656798742),(595,1139548706582134934),(596,12618009843414641926169),(597,127008022872199),(601,122060220711062),(604,968380033428299912),(611,1107991073597341844),(614,8264852992934283845665),(617,628947897159989211547749826710),(621,125909182669013),(627,2596457949944125916191783693582358),(632,8560320680630919962790),(635,8080633278769633886343),(639,123708011520159),(641,139101174472878),(645,959380530352267398),(646,1135030266232471759),(647,118208238657672),(652,140202833854684),(659,103367511418528140332621849),(660,34894779011852227190011069044398328064087014342687),(663,105015374389413),(666,32945590051500394952376348),(668,123709488275615),(670,123708011520153),(676,106113140965521),(679,9076874571032630280360),(680,1008889887535661109),(681,140201625657503),(683,1071984270166769830),(689,4685909879624235917343),(692,125908511531156),(693,106115557081245),(695,6936696433976968110220),(696,314474552120375782775898505247),(697,945824880326294207709663911983),(699,9150598491986426708088),(700,633901471001066607665733009607),(702,123709353894045),(705,15436906723),(707,9113547359708362563741),(709,1139532216055480416),(711,21270183520993844115684454984462073888),(712,1427417853497886287820331148575534319357132822),(713,15101255887),(715,16980582593),(716,10268893270),(718,1062975420436390052),(721,109413420671110),(724,1139528366354800704),(725,9445795942258902958247),(726,959366236432547864),(727,140204712960188),(729,2576175539736011317931827882352669),(731,8377209640307959279845652187250775),(732,14020097521897922011165),(739,869294245831614633),(742,711647910324084761),(745,871546361242029281760380190749),(746,1076480171736342663),(751,1107991622883573910),(756,16712015912),(757,4095636594410358423596),(759,118210453455007),(760,963836847757901865),(761,115461676714332409752895582),(762,1107991623152009366),(763,140199880605846),(764,115457138711701986000461855),(769,1153061707239014572),(770,1639378441399271468),(777,118207768838278),(778,76473118411324069168709800),(779,1135037413527748780),(782,140752857964720),(783,140204712976577),(784,1648386740299874350),(787,633901471001080129457650786476),(791,14430019735),(793,1144045712428351662),(794,9150166094738910617687),(796,139103590424764),(798,14020102025498287898684),(799,1144037465621373086),(804,76473081297118850762317849),(812,1117009262330716185),(814,21270183528423902203044975291021099040),(816,123155571204192),(819,1013427024684064916),(820,990909028157948057),(821,12617996333166656643094),(832,1153049061714428077),(847,113643749955258444944179241),(848,8560316169884131516585),(854,20771641897890264323721519135428575264),(858,9335097450772745912489),(859,7748727258272121399083337135677462),(860,1148553157460459686),(862,17114800360),(863,139104933036264),(864,1135012667871715449),(870,114852675792886372512522269),(871,1108007568553427078),(872,77380550483643112669634716),(878,1144052860663316666),(880,1135011022027219100),(881,117108659953811),(885,1153027620231151795),(887,7895918115861831000198),(888,9335174021863895089333),(890,8486529181490973843486),(891,9445881518898898518175),(893,1044962120096456873),(898,1148545463832289456),(899,1139533859148005463),(903,9187509997279993299112),(905,1157563659545428159),(906,2150170653798176453410861072367660),(910,1153061708313116862),(911,115457138711705833821421599),(916,140200686035104),(919,1153045213960839328),(924,1013428127954018461),(925,1040437628741451945),(926,1108011415368016041),(927,15504023757),(929,118211795796103),(934,115457138711697587953852447),(935,9445764404416926318761),(938,1148555359101272245),(941,16711950529),(944,127008693616775),(945,118209648050326),(946,140203236532443),(947,959366236768223379),(948,792726454156722311),(949,314474553264218049226603929629),(950,3547445),(951,124826092412252981700476978),(952,13208413748962578186278),(954,9372081002112323928185),(957,3547417),(959,1144019871287582878),(960,66497856833787026402869393),(961,3547421),(962,9445881518900173586611),(964,3252517),(965,3252519),(966,1148522370530853014),(967,1107991623152009382),(968,14352044320389790793794),(969,127008492937429),(970,140200686035079),(971,2341916595716227707821982196874970546871308372211944341548),(972,14499618272979467206722),(973,76773910803985302521897000),(974,3416373),(975,7896021699202881994838),(976,3252537),(977,1148517422124441735),(979,120960574529683),(980,125906229469332),(981,1071984268623061157),(982,140199880654998),(983,1843368),(984,1139537157682937943),(985,8265145769249180598430),(988,1031428780756115606),(989,3318097),(991,14610298737421724516418),(992,129661795582611912733114394),(993,117655865049153),(995,32039854998555396720312336),(996,2039848),(998,2150128559605231334346751075393563),(1001,125908847075538),(1002,3514711),(1005,14228275334),(1006,105562915258432),(1008,959366237170901137),(1010,3514721),(1011,138548264091772),(1014,136349642825769),(1015,3449189),(1016,76169411045732989051043988),(1017,1135030266232430748),(1018,107901352330105554903859260),(1020,1108003719927218247),(1021,1153045213557817503),(1026,139647775719550),(1028,127006546428054),(1029,38219848616467114023033058275093045279),(1031,117657543163990),(1032,83572682702872),(1035,38388007003775639376035900),(1036,77379812758010747136770184),(1037,1148557006153965749),(1040,123155101302880),(1043,127005539819679),(1044,80274013601808),(1046,2576175539736011340464121482543136),(1049,1153060607593193646),(1050,140199880548505),(1056,5756032705080064180249),(1058,9445877007603427811493),(1059,1035925232349929606),(1061,8560320691625969123476),(1062,314466089676631058707153936406),(1065,17114325164),(1069,96218609942663),(1070,8412471985919958523928),(1073,8301958157414907936913),(1074,1013430326977274009),(1081,139103590449316),(1090,8744801651410431770822),(1091,1108005919286091926),(1101,70428083390290313931333768),(1106,86871217586206),(1113,1044962120096358536),(1117,38388006895680449608409117),(1118,9408974512256620175567),(1119,14093884498193632993367),(1121,120960574455942),(1122,990909028157825158),(1125,959354692097482888),(1127,1148555359436914878),(1128,628948804001824278571969134742),(1129,1148557009710751934),(1130,1116972981131608104),(1133,106114214838425),(1134,13134545706772720951337),(1135,1139534415078260870),(1140,106114617516182),(1148,125908377272456),(1160,125909182619784),(1172,1026937825176912025),(1174,1026920232789541012),(1176,1117012568181407864),(1177,119860996194508),(1178,9408654724793481027741),(1179,115457138711704185628008527),(1180,13221699735),(1181,1044962122311188646),(1187,1148541615004549255),(1200,3833689889643356141197864492261408),(1216,9076816020391130185906),(1217,74357276821027540949966995),(1218,1153061709319749825),(1231,999917328870719647),(1232,1008923978503233625),(1233,5132068674705623946038599567777845),(1235,115457138711705835902058558),(1237,122060220809369),(1239,3416421),(1240,140202162667727),(1241,3383639),(1242,3416445),(1243,115154907121677145612091424),(1244,21270183535851542844599138460688384032),(1245,2596457951153199336783898911285280),(1246,1071984270166614182),(1249,544759509646406076895413289100),(1250,138003474981012),(1252,136350717378613),(1254,77380661402821424854696095),(1255,3383679),(1257,56826191963905616159858828),(1260,123705729687688),(1261,869282149525799048),(1262,108203214782563847118823494),(1263,115759370139584047006679128),(1264,1148557007965921468),(1265,990909030104211609),(1266,9150310206077084893214),(1267,2097401),(1268,9445795937860856701104),(1270,21270041497080665636292930020198055958),(1271,21270224100671354684636769964616515616),(1272,2040039),(1273,871546361242042792560269205536),(1275,21270183520990519459000050312175648800),(1277,17181909161),(1279,140199679221910),(1280,1062975421309026473),(1282,127006546403464),(1283,127008023134358),(1284,1153060607123431581),(1285,120960574963917),(1286,990909026278736008),(1288,633902075611559374769184178350),(1289,8486529217774857560160),(1290,84122639171612),(1291,711654512695975969),(1292,120960574922900),(1294,140752589652128),(1295,16980582625),(1296,2040040),(1297,2039977),(1298,1116976830227611700),(1300,1153060608666992819),(1302,108203214782563847118823462),(1305,262470492037476332793191841836),(1307,77380550686333686760472748),(1308,103366241001619),(1309,117110606307475),(1310,125355601207437),(1311,1008926177124515936),(1312,1153027620231151785),(1313,14430036114),(1314,9408699764637844086932),(1316,9445881489758954447001),(1317,120960709206164),(1319,140200686010518),(1322,106114214781063),(1323,106115557138606),(1324,9445872504002324045969),(1325,113260906135695),(1328,86321931657268),(1329,1139527817807241364),(1330,12617949332),(1332,105015844151461),(1333,136349240836216),(1335,117111746961555),(1336,15503532182),(1337,1153027619291398301),(1338,104465350074518),(1339,139100905971886),(1341,725165861937872960),(1342,959382182505652377),(1343,3449209),(1344,3383655),(1347,14161330326),(1348,9335052421375286984858),(1355,140199679328406),(1356,9224371956933029240979),(1357,8560158544446727987336),(1360,9445746397714998100125),(1363,136901949825174),(1364,1044941227764793480),(1365,106114214838408),(1368,71637415128336662732808358),(1371,117111746961556),(1373,1044961022799683748),(1374,711652310518341665),(1378,14430027923),(1380,77380661366797577248817318),(1383,140200685912214),(1384,21270183535851542438757256940415844384),(1385,12148048020),(1388,62871706505693199774892168),(1389,136354877857879),(1390,16712007895),(1391,140199276650646),(1392,1044961022799421613),(1395,1153052362061512877),(1396,103670111835338168452448288),(1398,140204578291884),(1405,12617949348),(1407,1783483730447679532),(1411,99517749108884),(1413,16980582615),(1414,869298093987987615),(1415,871548477895258300936769216537),(1416,959366238379032733),(1418,135252078149695),(1422,1153051262550024368),(1423,1126035161941188755),(1424,12953534641),(1425,1040437078246555688),(1428,1108007568553975958),(1431,959372835650085017),(1433,118211795779732),(1435,1153052362061488304),(1436,959370086871089305),(1437,16980123808),(1438,125356205211813),(1439,107601666485341776270606372),(1440,2040054),(1441,249),(1442,314470321470415540720478142508),(1446,2040033),(1447,140750441676957),(1449,9224480049372071608498),(1450,16712122597),(1452,123708347064456),(1453,995397782700515474),(1458,127553617715336),(1459,127006345150630),(1460,16712007905),(1461,1153060607593193645),(1462,119861197504711),(1467,8818588628804915822788),(1468,981900731069595794),(1471,887312492832915590),(1472,117110136438931),(1474,127006345150639),(1475,108206203191132585085149222),(1477,116009819357330),(1479,75564874335441879278280861),(1483,21270041497080061025804663764105273366),(1485,631425590922509368908993396908),(1486,1148555359906676908),(1489,9371810785588952809630),(1490,77380661420818231446536326),(1491,136349710737528),(1493,314474553190408551085539557407),(1496,135252078354582),(1497,127006345175190),(1499,21270102396309607776060446783033704480),(1501,8117526774614909689990),(1503,123708011618464),(1505,968373436425642131),(1506,104464947339399),(1508,6678424000345822969884),(1509,1153060605781156000),(1511,609120303021354518607889006727),(1513,564567155771003225575670390932),(1514,1144031963700273247),(1518,118210453479583),(1519,9150553440594842026014),(1521,9445881522747390746814),(1525,1148557007630377119),(1526,936862535100989575),(1527,990909030104211613),(1529,9445881522749269713084),(1530,139102516822221),(1531,9150589481488032718968),(1532,981897982156210240),(1536,1148544911861424294),(1537,122060220211335),(1540,116558434082869),(1541,869298644079419559),(1546,140202632290485),(1547,139101174407316),(1548,107598678076773038438522948),(1549,139101174407332),(1551,1153061705292939440),(1560,77380587620352029118341288),(1561,9334921799939770204295),(1562,127008023158934),(1564,118210252152982),(1566,1135012667871666273),(1567,76170591758968490734878868),(1568,125907236135081),(1574,1153027620096835759),(1575,1153027620096835743),(1577,1117014767808692344),(1579,1031430430090764457),(1580,14430126215),(1581,959381083598143624),(1582,9408956488511254487160),(1583,1153049059767722065),(1584,9150553446643297149048),(1585,11342758033),(1586,117110941851805),(1588,1044962121573073032),(1589,136354073288824),(1590,1130528863346401448),(1593,14899929235),(1594,9150544413602230616184),(1595,792721505079361672),(1597,2576175539736011340464119670374431),(1598,9445881518899099697311),(1599,119688342092277903713206338),(1600,1153060609606852828),(1604,140752589668572),(1606,959366236432547868),(1607,959376134184804486),(1608,1044960472104222856),(1610,124826313813717562738720830),(1611,1908776),(1613,936857587298787463),(1614,14899929223),(1615,115457138711705835902189662),(1617,9445881521099733713071),(1619,7674633752569565028492),(1621,107598678058758090038738980),(1622,108203214755541699263078479),(1623,11274821685),(1626,140202431144134),(1627,633901773380077451713015414940),(1630,981886983952621719),(1631,21270224100671354205007912149505785888),(1632,124524082331790108523298904),(1633,9371954918371362455710),(1634,1153051262079860905),(1635,2040001),(1636,17181909238),(1638,1035950524204638342),(1639,5152341173534926836467689682354326),(1640,118208238657684),(1642,1071984270166507670),(1644,130870499888153826834022420),(1646,10738671751),(1647,87971601784967),(1649,116008745582729),(1650,87971199090823),(1651,8523188488507164344344),(1652,140754200477925),(1653,1144036915261579422),(1659,711647912471830561),(1661,1153061707440578750),(1662,139653412757623),(1663,1153061707910340784),(1666,115457138711705834291388478),(1667,118207768764551),(1669,1108003720128938134),(1672,92919001432212),(1674,37222603058978762911321896711393214600),(1675,136352327180313),(1676,125908377288852),(1677,9076834016645147377832),(1678,2089209),(1680,127005539770518),(1681,9445872513899807908013),(1682,1108003719927685270),(1684,117112082899092),(1686,1108007568553951367),(1689,959366238378950809),(1690,12819202207),(1691,125908376821907),(1693,139102651064525),(1694,1139527817807241369),(1696,127557241962632),(1697,1153060607593439420),(1700,1044962120297414791),(1701,981897982155882520),(1703,1031445275242569881),(1704,968373436022988947),(1706,9445804952206936891567),(1707,140204712960220),(1709,9408852908469007302810),(1711,1071984270166909094),(1714,2040023),(1716,2072825),(1717,990910129816969369),(1718,108864805871752),(1720,1153051262549876912),(1721,125908511531215),(1723,1044962121103302792),(1726,135251071516819),(1727,9445872506202622533789),(1730,140202162692303),(1732,125908847091925),(1733,1108007568822427798),(1735,139103590588564),(1737,8560320690527531335848),(1738,127558449922184),(1741,959376132305756294),(1743,959354691829022867),(1745,981897982155915292),(1746,8264902534729476866100),(1747,1107991623152033961),(1748,871548477969045276132095819807),(1750,6678405983748827086872),(1752,1153052361591488681),(1753,9445872482560639369390),(1754,1108003717779865753),(1757,87971199082632),(1760,12953575596),(1761,2251609936497299083896645445173292),(1763,16711983319),(1765,105015240073375),(1774,106114214592647),(1776,6641620594639198535816),(1777,123155973857376),(1778,716155913770156056),(1780,96218610131094),(1783,15101075613),(1784,886416151406108129200591118360),(1788,1153045212618367133),(1789,123705729687700),(1790,136350113390712),(1791,1144049557430255764),(1793,1107991623890280617),(1794,16711950505),(1795,58035486812987758201766036),(1798,1116980129031184504),(1801,9150598493085333971064),(1808,815247201072816281),(1812,15369609380),(1813,139102919499972),(1815,8560325195776425787526),(1816,1112516666678870180),(1817,135253286338706),(1820,633902377695440329134866563206),(1822,1040429382202810518),(1825,11274723353),(1827,633899657538392573543294845096),(1828,15503843494),(1834,1116976830026424440),(1836,8412724196295184293984),(1837,11275280437),(1845,1148557009710751933),(1848,8264843959344669401113),(1854,1153060607593136285),(1855,1153049061848645807),(1856,116561118437429),(1857,1044949476048052359),(1858,702645111263600673),(1862,8412471989218493407262),(1863,8486511172590022500448),(1864,8486258962214796730392),(1865,9371981909726180876393),(1866,15235268758),(1875,8486529178192438960152),(1877,8043708269821393158174),(1878,124809201172684),(1879,139102516387987),(1884,1008928926440464542),(1885,67103020796430335752716433),(1887,127008962683044),(1889,9335169515514951745656),(1891,9335183041157240832120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b619a80030735 0x704416865b13d9 0x255c393830b0666 0x199465f41c18a3a) (w 0x48a11ac51d13da 0x2a6452141238a66 0x362a11ec6d90a82 0x2862124c6a90a82)) (q (w 0xf341f4425789f2 0xd7457683088513 0x302c2784299849a 0x295c1c582828633) (w 0x941f542838666 0x1b442ef43278066 0x37043588c3905ae 0xdfe3758e4686cb))) (q (q (w 0x6ce43c89b50365 0x153a1c2c4290c2d 0x14dc10f871d0cf6 0x257a10fc6b106c6) (w 0x1a021c7c6970d2a 0x13044a4439b8546 0xf161e584028743 0xb5a1f3c2af1259)) (q (w 0x4aa201c0250046 0x171c37d86170772 0x33142f380db055e 0x352a205c75d054e) (w 0x136c1f48b770796 0x6cc3fb44118772 0x21b41328df1183e 0xc7c20886171562)))) (q (q (q (w 0x4176887710ae 0x14f423880db0816 0x36c430c85e71bf2 0x1ebc1538cc50bf6) (w 0x5044a441b38eba 0x1c2441e877b0206 0x25641a586c90e4a 0x307c52080370162)) (q (w 0x98c1328a9b059a 0x36c4ab84ff054e 0x2efc0bf83a10eba 0x1ee20a0c6fb071e) (w 0x1cf462b84f105aa 0x40a08dc10c2e 0x18640d9886705da 0x179c29e8db1198a))) (q (q (w 0x1d7406d87af054e 0x18bc1d483e88283 0xfa20d9c0fb01e6 0x2db4005800d074e) (w 0x1ac42c981b30126 0x2b140498b6c8743 0xe82049c6b101e6 0x5060a08471085a)) (q (w 0xd7c59086111421 0xe861fb83591b82 0x37e41cd81b306c9 0x11c43ae80db0bce) (w 0x194c10f86328367 0xa8c34086110b9e 0x36c6f783650482 0x6cc1fb84710eba))))) (q (q (q (q (w 0x87e07983f88367 0x1eba0d9c1b301f6 0x253c2e7839b0e76 0x1d7415b80a104ae) (w 0x102e50287ae86cb 0x8c2058c5b129d 0x11c41b283f90062 0x15643ca80fc86cb)) (q (w 0x4740e380a1050e 0xcbc27c872f04ae 0xfec1fb875d0afa 0xcbe5ac87ae84af) (w 0xcba205cc150001 0x3312197c0310046 0xa9c2f3874f110a 0x167c19783db0f5e))) (q (q (w 0xfdc238875d06ca 0x2b7c319425784ae 0x29c44748db10736 0xfdc3ae82a70bce) (w 0x5040d982570f5e 0x138c1288a328283 0xc8c1a9881509d6 0xd8c3a3839884af)) (q (w 0xd966328000865f 0x1d4c1a283350021 0x57415381428023 0x1e9417a8357011a) (w 0x9c41b7823f0b7a 0xc8418885fb0696 0x32fc30c85ed0616 0xdec4f78ad11372)))) (q (q (q (w 0x130c07f872b0d26 0x65409c86c90d0a 0xc6618c81548287 0x2d1463f8a81003d) (w 0x103419083111026 0x16fc5db88170d76 0x24ac4af895d0afe 0x1b24342872b0d26)) (q (w 0x7e29085170a3a 0x2f7461c80f31149 0x32521cdc2af000a 0xc44409834b168a) (w 0x15fc1cd840d0642 0x22b45db88170d76 0x2f7437a88a3115e 0x179c37d8319003e))) (q (q (w 0x1a14261872b0d26 0x145c29181950d92 0x1e6a00fc51d02ce 0x50c00f839b85ea) (w 0x7e38180010282 0x222a0a1c7030735 0xe6e5ee8b0d0666 0x2f540028c731149)) (q (w 0x222a208c513055e 0x10445ee839b0352 0x148c28e8143054e 0x6a458641438e06) (w 0x16fc1b7439b8666 0x10464488893111e 0x26e465f82710a69 0x1b240c58c7b13de)))))) (q (q (q (q (q (w 0x1bd4458815e882b 0x1bec18c84110736 0x105400082a70bce 0x1a4c39584c30d0a) (w 0x7c4457442586f6 0x22c41b78e8d0b86 0x346a214c001113a 0xe6c14b8b210b0e)) (q (w 0x57a217c3610666 0x224443f85c31126 0x41bd81f1085e 0x10bc208415f8d0a) (w 0x1054214815f0002 0x130c1bd86930d0a 0x31b45c744118e56 0xd84157839b1642))) (q (q (w 0x223c2e2836e8867 0x295c219889310fe 0x10a40af8411104e 0x7c0a18415084a) (w 0x1a4c00082af06f6 0x7e34284c30e56 0x13a40a1c2f510fd 0xccc219415f803e)) (q (w 0x23a20afc00102be 0x3234007832d01de 0xa9c52a839b1112 0x7c42178142865b) (w 0x7c274832d02be 0xbd447041438002 0xd54519415f82aa 0x2054036825106a6)))) (q (q (q (w 0x15fc13a85bf0646 0x23842f386fb129e 0x3640af894d05ea 0x254434284c30e56) (w 0x1b2191c523124e 0x1f6c2df80f3162a 0x179c37d8005129e 0xabc17a894d11c2)) (q (w 0x31944a486b10986 0x229c291832302be 0xeaa0afcc650666 0x3234191c495027e) (w 0x3772196c4dd09d2 0xbd443f836f8092 0x50c0af8889065a 0x7c27284e909be))) (q (q (w 0x5ec0cf401f8002 0x255a0a1c96712ae 0xabc0028da702d6 0x7c0cf81430d62) (w 0x101c43b401f8002 0x217437d8ea682bf 0x2f7442c416b8b7a 0x3194433417b90d2)) (q (w 0x5ea0cfc00110ae 0x1e5a0bdc5230a3a 0x26d44e787e502c2 0x2054409881d0276) (w 0x205c35d83210622 0x1a143958693097a 0x204209dc4e90d92 0x30e407d832d81e6))))) (q (q (q (q (w 0xc0c748813b10d2 0xdec2ed81f10632 0x5ec0cf88710116 0x3cc6ff439b8002) (w 0x11fc62c88110b5a 0x4ec43486b110ce 0x67c0bd839b02d6 0x1c0c000837b10e2)) (q (w 0x75c109413b8116 0x5ae14586131a22 0x3274193863f0779 0x3b416e8bb102d6) (w 0x134a0bdc2af0d62 0x5ac0bd83d108b6 0x1ac407682dd1762 0x31c087416b855e))) (q (q (w 0x5aa063c17f142e 0xb7c52b83031672 0x1ac40768bdd1762 0x202a0b5c703055e) (w 0xbdc1ab85f10b86 0x8fc35d87a10f4a 0x9545d98a7f15fe 0xbec3f185ed04e2)) (q (w 0x27bc4dc8ad10696 0x41bd8cbf0ac2 0x1b24342872b0d26 0x37fc00c83e682f7) (w 0x238c59c80cb0616 0x5ec25e89a10026 0x4ec0b58703055e 0x19a444440138002)))) (q (q (q (w 0x44408780510372 0x4c26e84e9142a 0x5ac5ea8549018e 0x4e38180010276) (w 0x6603682a1102d 0x6bc0878cdd0515 0x504000813b0026 0x179c0288b648027)) (q (w 0x5ee2748888818f 0x20b40e084dd0cd1 0xc2c3428693097a 0x414532880f033f) (w 0x3a406a816b02fe 0x1f8410b41c181be 0xccc407819f142e 0x39406f80e901aa))) (q (q (w 0xabc59c8216833f 0x4c06381c1033e 0x7c0af813b02d6 0x252a009c0010282) (w 0x32c68c401f9252 0xc0c16f86731296 0x2cbc4a5401f803e 0x37c410401f803e)) (q (w 0x7e330801e818f 0x252a09dc2f511c9 0x2841638e031702 0x1e3c01782af1042) (w 0x284410416b855e 0x2a6c0f58049059a 0xec20cfc3310bce 0x396403641c1855e))))))) (q (q (q (q (q (q (w 0x1304296834b0606 0x3ec017895b05b2 0xabc6f188ab1042 0x5ac198819f0382) (w 0x2aac09d416b90d6 0x704410819f8046 0x13741d941c185aa 0x956747892d102e)) (q (w 0x6435d825700d9 0x36941418a130afe 0x28412a85e70632 0x22ac296819f1042) (w 0x24bc34982af1bc6 0x25b406a868512de 0x9ac1928b210982 0xccc446894b14ae))) (q (q (w 0x21ac392830b0002 0x1abc16a895b0382 0x40b586730d62 0x23a409d401990d6) (w 0xdbc09d416b94ae 0x5ac4a58a3b1042 0x25d400f886b0032 0x4e00081410026)) (q (w 0xe4c5208157108d 0x3ae407988208033 0x195432985db0c2e 0x30fc4a5401f88ea) (w 0x135400f81cd020a 0xe2c3158ba50cf2 0xccc1988a571c06 0x1e54035816d0032)))) (q (q (q (w 0x1d1c3948c15022e 0xabc4bb86ab06c6 0x26840bd8ad0803f 0x3b43428731187e) (w 0x4ee0bf8407020a 0x176c30b821f1d71 0x73423a86550ca6 0x19e436384d50276)) (q (w 0x45c5d2851302da 0xabc3a38729182a 0xcc46e083330616 0x83410083251642) (w 0x8fa08bca5704fa 0x188440187990c02 0x1b2c2d285a70876 0x18f437486cd0cc6))) (q (q (w 0x205440989b51502 0x1a1439886bb09d2 0xb0444c898b19fa 0x26544a28e93133a) (w 0x9ac5c28201022e 0xabc0fd8a571b82 0xcc4199830b003e 0xabc0358442822f)) (q (w 0x2e5c0c389f68277 0x25a409d8bd51172 0xb5c34886b101aa 0x1e3c342873109d2) (w 0x267416088991b82 0xccc198811700d6 0x7e00f82af0616 0x50400f807115f5))))) (q (q (q (q (w 0x1e5400c806a822f 0x7c08b83630e8e 0x415781410026 0x1a042e783a08027) (w 0x18ca00cc36308ce 0xfac2e7804307fe 0x38cc23a865314b2 0x32dc1d28a3b039a)) (q (w 0x7d41b1860f0032 0x313c0a681d31862 0x4431c8393189a 0x306c60b822d0006) (w 0x4c3a98345066a 0x4e0a08001055e 0x35fc0e640199cb6 0x82402883e31276))) (q (q (w 0x1ad40ec84751166 0x183c00c85e71796 0x1d4c0a08dc11642 0x140c1af836106b2) (w 0x290400c401f86be 0x257a00fc753003e 0x1c1c4ad41178f62 0x55e14b83928277)) (q (w 0x24ca0b5c1dd12b9 0xa1c6c780ef080a 0x318c024861d039a 0x2aa473f86a111b6) (w 0x179c5e5824b0402 0xcec28182970032 0x4c15c8141003e 0x139411440198ea6)))) (q (q (q (w 0x8fc3d28356803f 0x5de2a2817682db 0x21aa0bdcb4d12e9 0x2ba4251419f85ca) (w 0x7661b98b848383 0x215a10fc35f1709 0x147c27488590352 0x8a60bf85650ace)) (q (w 0x542116c199062d 0x11c440c423f826e 0x956195815a8497 0xfc212bc2650c2d) (w 0x9961f785570baa 0x2135c48106b5 0xddc0bc4283858e 0x942ab407580ea))) (q (q (w 0x8c017826482f3 0x1454270816284cb 0xa5e663891282c7 0x2102150c4fd0f4d) (w 0x10f424a42c18326 0x2163c6d509e6 0x32455b42d58666 0xc0e2a68eba85ef)) (q (w 0x1c1218cc5cf1abd 0x1ce400043258b9e 0xcce0668000864f 0xcd63158d550e31) (w 0x21a2c54b18f9 0xacc0004357954e 0x33606682548567 0x9564c8805912a1)))))) (q (q (q (q (q (w 0x24ca19cc7530671 0x3ac61a435b9542 0xcf619e800081d7 0x20f5c1eb0001) (w 0xb2400042c5858a 0xb7e16f80008593 0x2198c3310001 0xb3400040cb8196)) (q (w 0xdbe4e98000859b 0x2067c2b9019d 0x2f400040c18182 0x3160628000817b) (w 0xd22157c2af0001 0xac400043498572 0x7be0f780008563 0x7da0f9c2b903e5))) (q (q (w 0xae40fc41f78572 0xb0e161800083f3 0x219fc33f0001 0x2bec000437793c6) (w 0xcae19580008717 0x21cdcad30001 0x29f400043a1906a 0xec65838000874b)) (q (w 0x21d9c7f10001 0x1eb400043bd94ee 0x101e5d8800087cf 0x2208c2b90dc1) (w 0x2314000441597be 0x10a64968000884b 0x2217cc170001 0x2f7400044339836)))) (q (q (q (w 0x10e65888000886f 0x221dc8d10001 0x206c000443d97a6 0x110e6a780008883) (w 0x2224c4550001 0x3544000445596fe 0xa2e145800088bf 0x2232cd330001)) (q (w 0x1d9c000439d873a 0x11f615c8d9288d7 0x224fc7a90001 0x2eec00044a396d6) (w 0x8be11780008993 0x226acbc30001 0x323c00044e19412 0x34e15c80d289c7))) (q (q (w 0x2253c4a70001 0x17dc00044198832 0x13ae6ff800089cb 0x2277cbb30001) (w 0xae46f044f19b5a 0x144e49a800089ff 0x228ace070001 0x55400045179472)) (q (w 0x14865df800082ab 0x2295ca450001 0x388400045339792 0x14f615c86148a6b) (w 0x19222a2cb390001 0x171c00045498572 0x153e15c8ab08a9b 0x203fc07f0001))))) (q (q (q (q (w 0x20cc000412d825a 0x5e00b80008aaf 0x1a2aec2b90e1d 0xae414340078572) (w 0x4fe09f8000850f 0x22b6c7550001 0x374000457d8f46 0x160651d800081bb)) (q (w 0x22c3c6f10001 0x131c000458d8f2a 0xd0e1a18000898f 0x13da2c9cae10001) (w 0x16b400044f78572 0x108e15c84228b37 0x20f8c1f10001 0x1d8c00045a190ca))) (q (q (w 0x88611080008b4b 0x2113c2270001 0x1e7c000415f82be 0x50e0a180008b5b) (w 0x2105c20b0001 0xc8c000418f831e 0xe00180008647 0x212a008c0110001)) (q (w 0x2fbc00042b98572 0x606680008b6b 0x43c08980470b59 0x287444d83f0819b) (w 0x16b60e384710eba 0x25922e1c14112b5 0x170e4ad85c30eb6 0x327a2e2c00b1d55)))) (q (q (q (w 0x171e392869313be 0x172e19587810a25 0x4ca2eac52b00fd 0x26dc2dc413389a2) (w 0x22d2268c72709d2 0x26cc06a8dfd0d6e 0x30c1fc45d7939e 0x31640a08a6a8be3)) (q (w 0x24a2fbc75b08fe 0x21d20d9c5f70366 0x111404945f79a2e 0xbcc3098810888b) (w 0x31643ee81e114d6 0x6ce22281b308fe 0x14a2222cc9b1a15 0x13e404945298d92))) (q (q (w 0x1ac41c040938366 0x10b41f4438188fe 0xe0400583a9074e 0x13b427c809308e2) (w 0x14fc1ad40938366 0x1c5a0d5c7450356 0x6ce35486d90a82 0x2fe21adc3e50961)) (q (w 0x244a1c0c4f909da 0x1c9c6d443e58126 0x8fc0ad4601830e 0x18242ed859482b7) (w 0x98c0f9423f876e 0xede3388e310b2a 0x24520abc74702ad 0x288c4b24609998e)))))))) (q (q (q (q (q (q (q (w 0x188668e89648c2b 0x18544b28caf0c11 0x17642cc843a8c4b 0x57430a82270d86) (w 0x259435286250c42 0x32bc1a18948844f 0x1a940d789150c2a 0x89e11388a912ca)) (q (w 0x3322ecc615195d 0x18242ec82270b32 0x29041bf40cd92ca 0xdfe1ae871c844f) (w 0x346200bc1b7002d 0x32c08841b78192 0x34dc67188f88bb3 0x188620f85108c2b))) (q (q (w 0xfbc210843f16f1 0x19f41dc85e31402 0x185469b8ce30902 0xee42ed847c8843) (w 0x116c5bc44218842 0x18542108443083e 0x2fb2210cd370902 0x17246a4444388ba)) (q (w 0xfa402383a888bb 0x1442ae45c987e6 0xea453583ad07de 0x10841dc83a51a6e) (w 0x192c27f455d8bb6 0x1b0a27fcc4113f6 0x17241d284ff076e 0xfbc01984211a6e)))) (q (q (q (w 0x13fe1dc85db008e 0x147c2688acf1335 0x21540cc88b5039e 0x24820ccc89712e6) (w 0x44c0cc89db195e 0x13fc0488999019a 0x13cc1e880310066 0x1574023800b07de)) (q (w 0x107c22881b7074a 0x116c23a84710fa6 0x34dc21085db0b92 0x11c404840338772) (w 0xfbc1e88d370b92 0x396c1dc80470bb6 0xee421083a50066 0x1444028853c8067))) (q (q (w 0xea420283ad07de 0x172420f84710066 0xe940db87d30bb6 0xce1dc8d370842) (w 0x144475686070775 0xc7c039858e8123 0x215a0ccc68905da 0xbb443b41b785da)) (q (w 0x6660db8199074b 0x1cac61e837f00e1 0x154405c84bd0332 0x20b4355899a836f) (w 0x12fc0ca868d063e 0x26644b9889712ca 0x190c4fd81b710ea 0x2aec34185fb0c6e))))) (q (q (q (q (w 0x11442ed80331402 0xee4620847508e2 0x215428e822c836f 0x33244cd8999112e) (w 0x11d431b86430e2e 0x167411182dc8777 0x21d21ddc3bb0447 0xcc1dd84bf1446)) (q (w 0x108636189648777 0x10841dd8a2312e5 0x88a1ddc4710bb6 0xcc39881990bf6) (w 0x2e401983a5097a 0x6dc33883bb0aa2 0x14c14380a50966 0x13cc2678d19019e))) (q (q (w 0x116c04884810996 0x114420f847108ea 0xcc1dc83ef07d2 0x2d4a052c4dd0bb6) (w 0x133c68c85a30d5e 0xf6c39f85110902 0x29424e80590fe6 0x31cc06741998ab6)) (q (w 0x181c28880b90996 0x19cc2ca823f1a32 0x176c01983b90ce2 0xa1c07141b78ab6) (w 0x27244308c411b82 0x1acc01983b905ce 0x38ac04840e385da 0x35cc2ed83b91a76)))) (q (q (q (w 0x2e407185688447 0x2e60198199036e 0x38e05c80330aa1 0x14a095c75d0255) (w 0x3334095857b0392 0x244423880330772 0x1b043ba40538eba 0xf1402980a28257)) (q (w 0x13e41d482ed001a 0xcc1dc80e309b6 0x8ac0f940a3814a 0x28c049855081c7) (w 0xea2051c0330172 0x17d449040b998e6 0x1c0c1e182e51b8e 0x2a5a0ccce290bb6))) (q (q (w 0x6640388e431882 0x1444714823f0cfe 0xee404982230996 0x12bc2568b5510ea) (w 0x29401983cf0172 0x1cfc1ed40b98146 0x14c68b419987ee 0x294029c3db0fe6)) (q (w 0x28c01988750172 0x1c43538b52836f 0x65468c882d0b46 0x25cc24084cf097e) (w 0x6dc1e585770122 0x176c4cc868d063e 0x21d4052819909ba 0x28c4b288970066)))))) (q (q (q (q (q (w 0x38c32841998172 0x31ac2238e2f0f56 0x38ac3038ec30a92 0x2942ed83b90332) (w 0x28c4b2803310ea 0x21cc02940e38172 0xee443a80e31d7e 0x2e405180a50066)) (q (w 0x1d5c1db8cc880a7 0x28e2ed83b91c0a 0x1fcc303874b0c99 0xf6c1f184470146) (w 0x2e402989f11c5e 0x14e2ed83b9014a 0x12411f89110a21 0x34646c782b90cfa))) (q (q (w 0xee4029842309ee 0x33a029c5db0066 0x14c249849b0906 0x2a029c0330772) (w 0xeac11f80491a82 0x1e9c33e848108fa 0x14c2ed83b90926 0xeac22d80808147)) (q (w 0xee42418b7908fa 0x116c14440818bb6 0xbb453540a58016 0xfa42ca864313ce) (w 0x30c1d48811075a 0x29401980811a32 0x14c051850709ea 0xffa029c3b90bb6)))) (q (q (q (w 0x34641358b79014a 0x3742ed8333156e 0x242040c3b900a6 0xeac1f4849308e2) (w 0x176c1d483f907fe 0x2041dc805301ba 0x294233841c8123 0x176c1dc80910147)) (q (w 0x29617a808c8123 0x374338867f1c65 0x1ab205cc3b900a6 0x3a4403984bd0d0a) (w 0xe3c434886b10ee 0x25d4392897680e7 0x1cac398899c81c7 0x29403940e381c6))) (q (q (w 0x8c01282dc80e7 0x19c433f80b907de 0x14c06e8091080a 0x248205cc3b90bb6) (w 0x18d439a807106fe 0x248462788b48333 0x1dec08182ef01b2 0x12fc0cc85670fd2)) (q (w 0xfba01ec875007a 0xf20ccc3d11806 0x21544778965032a 0x225c43a899912e6) (w 0xf4c0bc845c807b 0x279c0cc803d00e6 0xb0c32386370c86 0x2aec2ca859303de))))) (q (q (q (q (w 0x107422884750172 0x124c05884dd0996 0x120471584051a32 0x374040809109b6) (w 0x176c01983b900a6 0x120c2408b78807b 0x1ce052830680a7 0xb22040c7471945)) (q (w 0x214c38c4091818a 0x10e02184428173 0x17e20bcc74519f5 0x1ec01a41998a46) (w 0x6de0a0896480f7 0xddc24d89390415 0xabc1ce41c98196 0x145c53541f38196))) (q (q (w 0x2f146f482238656 0x160c2b6422b9bfa 0x204424f821d0906 0x1fc16c82070b36) (w 0xb72144c6ab055e 0xa7c10387690046 0xecc429859b03d6 0xa2635582af0512)) (q (w 0x131c15cc59b10cd 0xb9c35882af000a 0xdfe43086b300e6 0x81c119825b05ad) (w 0x7bc2ee88670b36 0xe761738155093e 0xb5c12d85e70465 0x219c2cd82c3040e)))) (q (q (q (w 0x218417386b300e6 0x2eac26e85b48587 0x21dc1d98d3510b2 0x219c15783b100b2) (w 0x11aa1d2c86105ce 0x81c12688110602 0x21e41d282d714ea 0x131c1d886730d56)) (q (w 0x21b4343830b0586 0x1acc039839d10ce 0xb9c1bf8869055e 0x2cfc24942c390c2) (w 0x102426e8837135e 0xc6c69a88591756 0x81c42b887905ae 0x166c1998b8b152e))) (q (q (w 0xa0c2c081db03d6 0x16443b82c30716 0x3a9c343857f10ce 0xdfc434839d10da) (w 0x1acc0398d2110de 0xb0e43082e7055e 0xd442d98b5910d5 0x215c144885910f2)) (q (w 0x21dc07a80310046 0x1cc02c859b0666 0xb0c43082e70d66 0xb9c19982fd0d0e) (w 0xbf602c887710c2 0x21b415788670506 0xb9c359807302aa 0x14196435190c2))))))) (q (q (q (q (q (q (w 0x1cc1a887c3065b 0x218417382af0d66 0x1440843518586 0x16410087c30556) (w 0x1617382af077a 0xabc355852b05b1 0x2eac26e832286ff 0x1a1c1bf832390f2)) (q (w 0xa24191439d90da 0x1443b86870616 0xcb443482fd06a2 0x3bc42c82af10da) (w 0x1cc17388671022 0xc8e16188610d66 0xc8c21c82010739 0xc2c40880ef10b2))) (q (q (w 0xbf41a8800510ee 0xabc161832d10d2 0x2184359807305ce 0x10e2191c86d10ce) (w 0x12521cec2af10b6 0x21e403c8bab09ba 0x21641ce82890766 0xc8c07a82070046)) (q (w 0x21dc196886905fa 0x21b43438867000a 0xb9c15786b300e6 0xd4418582c310c2) (w 0x81c0118236800b 0x127c0f785dd0572 0x1acc03982c3000a 0x219a002c86105ce)))) (q (q (q (w 0x165c43a407380b2 0x153203cc3630032 0x153c32b4289855e 0x16f475384510412) (w 0x1f9425e806d0452 0x29cc39289a71076 0xae6349876b10ae 0x3a9c10482ab19cd)) (q (w 0xbf615588108587 0x82425b8b8710dd 0x316417e81fb059e 0x21a4358847f0586) (w 0x370415382890572 0x269c41c821910da 0x21640a0886b0a46 0x21dc392834b06c2))) (q (q (w 0xd8c43c869300f2 0x11fc62c88108513 0x272443480890b02 0xa24046869f097a) (w 0x148c4d3883914fe 0x1a4c392814110d6 0x21e41af834b10ea 0x21dc1b0885906c6)) (q (w 0xa264f3886d00f2 0x339c0e582610add 0x1dac104885714e2 0x4c2de885d1d4e) (w 0x21dc34584bd0d76 0x21e434d872310ea 0x50443541cb90da 0x1d6443a81cb0573))))) (q (q (q (q (w 0x14b438f883914fe 0x72e391887710f2 0x7ec16787f90b4d 0x269c41c821905fa) (w 0x24c62c886b0a46 0x21a423f86b10e46 0x1d6443a8ea70d26 0xe0c1c383890396)) (q (w 0x21dc144834b1b82 0x21e41b0885900f2 0x21b4437857f06c6 0xc6431d83e88587) (w 0x11e41e782cf0b9e 0x21a423f82c3140e 0xe0c1c383890396 0xd8c6e0834b0512))) (q (q (w 0xf403c836110b2 0x554046407990ce 0x72e03c800482ab 0xa264ab87331225) (w 0xb3211dc23b0119 0xa0404242c385aa 0xd601a82950b76 0x2552042c1ef0119)) (q (w 0x3b420341ef807a 0xa5615883088503 0xbf625e851d00d9 0x32fa184c67b0505) (w 0x255218cc6c90e4e 0x10a2191c0131686 0xabc191822f0066 0x8bc0e38520845f)))) (q (q (q (w 0xc8e0d78cde845f 0x331c11780131449 0x116022808c845f 0x1342196c2af0941) (w 0x32433343518a46 0xc7c274863c8707 0xe3462c8612870f 0x8de11b808c873b)) (q (w 0xe9628284f30015 0x5d21dbcaab0119 0xea46b6417583ae 0x19dc24843b9874e) (w 0x7321ddc54707aa 0xf0e1cc82db01da 0x11fc69d82c716d9 0xa8c13442c787a2))) (q (q (w 0x3b0c76386fc84d3 0xf2e3078d22878b 0xabc16c82010655 0x3a406f88a487ab) (w 0x14cc53084c707c7 0xfde35587030742 0xabc4ff80f51bc9 0x6441fb8abd083b)) (q (w 0x26a1fbc37b0336 0x14ec6a5809b88da 0x9f413d82250a62 0xabc17088470426) (w 0x84c16e44218d56 0x1aac157842106e6 0x9645e7442190ae 0x214c19e805d0716)))))) (q (q (q (q (q (w 0xb4a211c6ab055e 0x2a152c05d054a 0x4a40bc847715b2 0xa94576824d052a) (w 0x94015820d0656 0xabc210842305c2 0x2a094c8570d56 0xb2c04e846104d6)) (q (w 0x9dc26c8b9c813b 0x54c4e189470482 0x24047846d0002 0x6fa047c33309fa) (w 0x23c04b805f128e 0x23e27e8333013a 0x215c014802310ce 0x6140c6883f0252))) (q (q (w 0xfdc435841d10b2 0x15bc0ad409782fe 0x276121833d00ba 0x4a640882a110cd) (w 0x215c1fb809710d6 0x25e20e8859030a 0x93440880a90529 0xf54100809d0612)) (q (w 0x13c4295837f05be 0x1da20a9c8570d56 0xb64429829d03d6 0x25c0a982070082) (w 0x21640c2818d107e 0x1aac0bf82af083a 0x22240c288a6812f 0x9040f584650a6a)))) (q (q (q (w 0x6144524153855e 0xaa452d81c482b7 0x37c025882107fe 0x54c42983e705b2) (w 0xe841fb86ab055e 0x22920a9c0970afa 0x131a0e2c829031a 0x71406f80bd0d56)) (q (w 0x7162be83a106f6 0x8360cb81851085 0x54e04b81530389 0x101c27280570425) (w 0x5fc0c283e30d56 0x15e0a980970742 0x3c49c848d042d 0x15c0e2c0df01d2))) (q (q (w 0x3a406f8821012e 0x7fa13bc3f7012e 0x101c2728213004a 0x25c0a9805704ee) (w 0xb7a02bc6ab02fe 0x1aac43d809786ea 0x54e02b81930312 0x14c429d809b0b89)) (q (w 0xdcc13d827d044a 0xabc0d68213108e 0x600088a68137 0x14c429d85c50a02) (w 0x214c02e837302fe 0x229a0ffc5cd0312 0x7fc0df822589fa 0x17340bf809b0f1a))))) (q (q (q (q (w 0x6241578153035a 0x894000409b80ae 0x6b4429837300ba 0x23c4534001855e) (w 0xb84012802b011f 0x6b42e6809b0002 0x624355817f055e 0x2292000c15300ae)) (q (w 0xb7429582070182 0x54c00082df13fe 0x15c0c486ab055e 0x404b88aa8003) (w 0x15c0c481a10d56 0xae6f188aa8003 0x75423b84fd0355 0x3bc1ba882902f2))) (q (q (w 0x624000802b01ea 0x5fc02b819d0342 0x14ec2308574812f 0x2b44318d5b0b8a) (w 0x26e45286ef0152 0x26c0148023011d 0xc9c4534029844a 0xac04b85cd0052)) (q (w 0x3fc0d081890002 0x2732014c17f00ae 0x23e29f86ab0e8a 0x13b46d1813500ed) (w 0x1de121888909f2 0x1d61238b5b00e9 0x14fc03a8077011d 0x21ec07781d506ea)))) (q (q (q (w 0x401580290582 0x15c0d081890326 0x14fc0e8400182fe 0x2e2015c0010053) (w 0x5441848cbd0486 0x76429a832b147a 0x7c435582af14c2 0x32f4030894680af)) (q (w 0x214c1b68717067a 0xc42dd8ac90cee 0x1d1402b80fd005e 0x1aac0bf86230eca) (w 0x3002017c02b0002 0x82435582af1c66 0xb32017c001005e 0x764195856f147a))) (q (q (w 0x2842ea81f1055e 0xbe000817f005e 0xc60c9818510b1 0x15e01883d910ad) (w 0xbc02b81850389 0x128406f88a50056 0x4157802f00ae 0x1d14301402f8056)) (q (w 0x13c441f809d055e 0x14dc0bf8189031a 0x3b402b803101f6 0x3ec452802b005e) (w 0xae015802f01e6 0x2af4455818910d5 0xc607680f9005f 0xbc030c1a11bc5))))))))) (q (q (q (q (q (q (q (q (w 0xdd403f83070056 0x44f8837b005e 0xdb409b40758056 0x28f43d98151119e) (w 0x14d4184843d0a1a 0x7642ea832b0872 0xe8406f841914c2 0x7c40bf82af00ea)) (q (w 0xc601580310002 0x1d60cd819110f5 0x1d41cb81851119 0xac38180ff0742) (w 0x39c443540758062 0xc403a80779d0a 0xa403b402b8056 0x229a018c00100ae))) (q (q (w 0x6242e6874508e6 0x4a2014c0010052 0x21d40e582e10422 0x27c435582af0052) (w 0xa601880010056 0x172c6a5850710cd 0x13c40d1883f0606 0x5fc0bb813910d6)) (q (w 0xdbc4104057805e 0x6740d0885100ba 0x38f4289832b00ae 0xa401783750296) (w 0xac0bf82af0062 0x298426340298002 0x56c00740318d56 0x131c02bc0bd001f)))) (q (q (q (w 0xa41d084a10062 0xabc35580010056 0x37c007400186f6 0x3e0bf810f19ca) (w 0x44c01f820d1111 0x3c065805701a2 0x5fc66e400f82fe 0xa41458dfa8053)) (q (w 0xec469a400f801e 0x43a014c2af0806 0x7140bf800f14c2 0x2292007c00f0272) (w 0x1332015c8210322 0x37c015403199ee 0xae00780e501d2 0x82c014811f1041))) (q (q (w 0x13aa014ca610216 0x134085403f8d4a 0x22340cb8851009b 0xdec0bf802b0052) (w 0x32c4a54029801e 0xa600788ab0052 0x43a02bc19b1429 0xac014805702fe)) (q (w 0x2234530804c8053 0x5740c281910062 0x5fc007802b0052 0x96012844c801f) (w 0xdec014c2f30009 0x684428402b801e 0x68c4354031907e 0x29a4169404d833a))))) (q (q (q (q (w 0xcac02e88210716 0x101c69a836b0182 0x1a941ab803f05ba 0xe2a02bc2af12e6) (w 0x17404a82d3167a 0x34d4278832b0892 0xd5c01f82dd080e 0x15c0d088750d4a)) (q (w 0x4e4000817f055e 0x134018802f0056 0x1844084031801e 0xbc01880f501de) (w 0x2d346fe402f801e 0x22d40c488748063 0xac0178031169a 0x3c01d4031801e))) (q (q (w 0x213a01dc02f0056 0x67442a803f0666 0xfe018802b0002 0x3c01f8b4310e9) (w 0x28f4012403f8056 0x381467482130876 0xcac1c584770eae 0x27c435282dd080e)) (q (w 0x40bf837b055e 0x601f8031005e 0x100c709805f0899 0x1bc1e38d35034e) (w 0x17c498402588ee 0x19cc1098123194e 0xb5c0da822b0cde 0x9423b82df09de)))) (q (q (q (w 0x1341b88222809b 0x62400088b5004a 0xbc018803f0076 0x21d2000c17f0056) (w 0xac5a188970326 0x252a000c00f0002 0x1b4c5f9400f9a16 0xae02883b8804b)) (q (w 0x234a017c2f314d5 0x29ac02c880f0d52 0x1b4c1e5835d198e 0x2cca018c7e70ea6) (w 0xee07f83a7019e 0x1b3a01fc12d0149 0xec01f85550d62 0xc406d840507fe))) (q (q (w 0xc63f38059101e 0x1d4c01882ed09c1 0x331c49840318fce 0xfe420283ff0062) (w 0xae0158e5a8063 0x352c1178cc714d6 0xfe420283ff0062 0x1646b489308063)) (q (w 0x10141ff8613101e 0x124a01dc7e707f2 0xeac1d383ad0b0e 0xfe43f380591262) (w 0x1f7417283ff080a 0xfe01d88110062 0xec4088b0b005d 0x203c3f380310fba)))))) (q (q (q (q (q (w 0xfe42028933007e 0x8bc245402f87fe 0xee39586348063 0x20201fc36702ad) (w 0x1a6c2b9404d86ce 0x176157878e80af 0x180202fc6a90689 0x1aac05c406189d2)) (q (w 0x1d634285c680df 0x94203bc0a71305 0x8bc0e4407f8d0e 0x23e01981f28103) (w 0x8d204ac2ed07bd 0x1a7400d40978d36 0x26e14d808c8037 0x23204ec29f0119))) (q (q (w 0xa3c04640a583d6 0x2b6153808c814f 0x23205cc5e10119 0x174404640c18bba) (w 0x3be149808c81a3 0x232025c04b0119 0x144046404f809e 0x106020808c80a3)) (q (w 0x232024c0490119 0x80c04640fd8402 0x42e104808c81ff 0x23208fc1ed0119) (w 0x8cc0464123840e 0x4b6118808c8253 0x84a046c2390119 0x8540fa4135842a)))) (q (q (q (w 0x4e610a81f6826f 0x2320a5c6990a51 0x4c3ee4151815a 0x1c20a9c2f305da) (w 0x48c3ee41578d56 0x14464b83ee82b7 0x6e46e0829082ef 0x6163e48a6a82f3)) (q (w 0xb620c4c363044d 0x15120c6c6ab0f0a 0xeac24b4191855e 0x1f6c1d3802b0196) (w 0x64e2f48b688057 0x1b143ab830d0fb5 0xeac01786df074e 0xac535840507f2))) (q (q (w 0xae0158a6b0bca 0xeb431183a90b61 0xb943ee4197900a 0x2b720ceca6b198e) (w 0x204417481a38bd2 0x42c16b41a78056 0x6b607e856a8357 0x3e41b082d70722)) (q (w 0x1a9c0688196836b 0x2044176819c832f 0x4d40c2419d8056 0x1c4c36e82d9048e) (w 0x1d041d584050d06 0xeb415786a513ce 0x29ac4f8802f0dbe 0x20440a9802f833a))))) (q (q (q (q (w 0x65c40241538056 0x22f41ed83fc830b 0xbcc0a18922832f 0x325c11d41bf85da) (w 0xaac0a941c5815a 0x746028808c8393 0x31a20eac051046d 0x1ac46da41d988e2)) (q (w 0x7b6091815283d7 0x7d604e80ef0499 0x7de0288c9707e1 0x11fc5318c5918e9) (w 0x1ae085806a83ff 0x54a100c3330585 0x80e6dd811301d2 0x54a103c0df1b3d))) (q (q (w 0x21da104c2030806 0x19fc08c407380e6 0x35416b82dd0696 0x26cc357810b0306) (w 0x1a4c66080d5939e 0x60e02281528233 0xb5a105c0450739 0x2452106c12301f6)) (q (w 0x252a109c2e70b86 0x37441042158066 0x11fc62c82ed0447 0x1304261895b1296) (w 0xadc4c08b6c844b 0x12d44108d0b0b06 0x1ac41da862f08f2 0x894113c47f18b2)))) (q (q (q (w 0x252c260895b007a 0x9ac51f42258986 0x8f2115c333156e 0x8aa118ccb509ea) (w 0x252c4ad8d8505da 0x14410142338982 0xb9c1758a7b046b 0x29ec08a422b8456)) (q (w 0x37c0a9423985ce 0x8e2128c0e9047b 0x8e617580c900a2 0xf3422a814f0849) (w 0x325c0fb83f3022a 0x45622d80c900a2 0x8840c8825f026d 0x8ac0198115029f))) (q (q (w 0x252c119886b0472 0x8ae6638916822b 0x45608a8d1d12e5 0x1b645278105187d) (w 0x245a119c6790cf6 0xbac4b98cc705c6 0x347417889728473 0x9de11c822f122e)) (q (w 0x1af213dc2e70bb1 0x854509427d8bd2 0xa4e091808c851f 0x325c0288b6504f5) (w 0x9ec13e897284f7 0x43c02581ce852b 0x9dc14a404b8222 0x48c56741cf9296))))))) (q (q (q (q (q (q (w 0x97c60f429581d2 0x2b464b823b03f2 0xa6e01980510e8e 0x25cc13b822f1342) (w 0xa760e78917198e 0x70c1a482ff0785 0xe4c1cc8e6b04be 0x14464b823b06c6)) (q (w 0x2b452486a9045e 0x245c13b81150e8e 0x21aa08ac29d039e 0x34744b98115044a) (w 0x25cc0098916822b 0x89c11141c38456 0x245c66383a2839f 0xe2432941c38386))) (q (q (w 0x18cc15184670c22 0xd7c6e08b6d0226 0x20c6c58c7319c6 0xf3c07686b11356) (w 0x366c24d40838792 0x252c1e88033044e 0x20c1e481af1986 0x45448b81c310d6)) (q (w 0x33441eb894a8107 0x70c43583d10106 0x21ac07686b1001e 0x341c1ce400f8386) (w 0x11fc105408388fe 0x8bc17580508417 0x21ac48b8cc712e6 0x26c0fc42238386)))) (q (q (q (w 0x344085808d046e 0x48c1eb8110844b 0x325c0a8822796ca 0x3c4d082230457) (w 0x70c4358cc712e6 0x331c4b982eb122e 0x245c0e1886b045e 0x4bc0858a86801f)) (q (w 0xad40fa412f81da 0x3a0e1c1eb011a 0x48c0f5422385ce 0x32c05e89a11042) (w 0x94408841eb855e 0x3c11182f103d6 0x2e605c8a2083d7 0x7ae0f58b4312e5))) (q (q (w 0x88e7198743005d 0x11fc62c803d039d 0x2d0c1798972839f 0xa76435800f04ef) (w 0x9c68541eb83d6 0xf5c0cf80dc853f 0x67e0078b331042 0x67a14fc023053d)) (q (w 0x20840788d0b07c2 0x3c60f586a3053e 0x106c12980a1199d 0x286351847f1666) (w 0x3cc35183e11a15 0xa7c41080f10142 0x2860f581150d46 0x25cc00782e7039d))))) (q (q (q (q (w 0x9e409a40a18142 0x3cc15580f185b6 0x2844a54115856e 0x3e177800e8143) (w 0x25ac007821510d5 0xadc07882dc833f 0x27c4023882101be 0x3c43581eb0d4a)) (q (w 0x2684175814e81e3 0x21ac05080f112e6 0x3e0cf8585001e 0x7ac00780510539) (w 0xb74297808c801f 0x3f412640a185ae 0x2a5c42982b505ae 0x53e04e823a81e3))) (q (q (w 0x67e07480df005d 0x39401982eb03e5 0x273c20488ab1296 0x1a5c39286bb1026) (w 0x4ec4ba800f0d0a 0x73e24e8b4312e6 0x2d0c4b9827b1295 0x89c04641cf839e)) (q (w 0x252c028822a83d7 0x8bc17581cf122e 0x2d0c4b981cf122e 0x167c5a18973051e) (w 0x7ce042839a839f 0xabc19680c705b9 0x73c4b6810b0d5e 0x14b42de8118818f)))) (q (q (q (w 0xd8404d88ab011a 0x3c33082d71012 0x25b408587250d0a 0x73c06382e7122e) (w 0x25cc24e813b12ea 0x37c6be40c79686 0x42c063804502a6 0x31e0e7896d0d5e)) (q (w 0x1a7c4b582eb03e1 0xd0c4a54119801e 0x8bc48b84091156 0x46440989cf0d5e) (w 0x1c940e7896d018e 0x1a5c24e813b12ea 0x31c1758b4312e6 0x232063cb4312e6))) (q (q (w 0x8ba08cc10b01a2 0x325c5b241cf8472 0xa541eb80510222 0x85615b8a4e83e3) (w 0x31c4bb81f11295 0xa5415b815283e3 0x73c0f8422780d6 0x7c606f8214839f)) (q (w 0x252c0288c9703d5 0x3c4091823c83d7 0x1ae210ac0c712ee 0x85406389770d56) (w 0xbc40f5809d03ea 0x2d0c4b981cf122e 0x31c13b886a818f 0x7ae2f486be839f)))))) (q (q (q (q (q (w 0x12410ac0a1046d 0x40438a422b8246 0x2d1438489dd193e 0x40636486990afe) (w 0x1a342ff81e30b11 0xc742ff87f503c7 0x150451f42398d1a 0x94e21f8328847b)) (q (w 0x4ec3588e6b0031 0x118c4f484ba84ef 0x162c4f0425384a6 0x4ec13b801900d2) (w 0x1aa473542779296 0xbac14a882084f3 0x4c2a8822f03e2 0x22407e805c84f7))) (q (q (w 0x9ec071405d8662 0x107c19a427784ee 0x183401286f9077a 0x8f4225427b8da6) (w 0x1aa403483950b16 0x25dc4ba813b1296 0x9dc48b87330e5a 0x13cc489423d8e46)) (q (w 0x16bc13c8d5704ef 0xa561ca8912851f 0x1a4147829d97f2 0xa72147c5af04f2) (w 0x116213bc06904ee 0x9dc14a8bf90a82 0x9213bc0690d52 0x3022012c27704f2)))) (q (q (q (w 0xce4279824901c2 0x15045f1826f0882 0x54c13b8025001a 0x1cdc031812500d2) (w 0x195a012c723047a 0x9a41518139192e 0x4c420f842b0532 0x9ec20b87011452)) (q (w 0x2fac14783fb0c1a 0x9e435486d3009a 0x2c2a08984809b 0x940048069009a) (w 0x8f439b8063024a 0x150400540098e46 0x1aa41ca83a50896 0x94004891300d2))) (q (q (w 0x1cdc3918063024a 0x2941ae4009847a 0x1361b1820c804b 0x12464b812302a1) (w 0x1632098cc3d01c3 0x4c60988c3d05d6 0x4c209cc2eb0061 0x4e2098c23d0012)) (q (w 0x30f4398872b05ea 0x4a209cc23d0012 0x3f40c64249814a 0x94166418d8c56) (w 0x150461f40258726 0x9416a833104de 0xbb40c7814308fe 0x4c4398872312ae))))) (q (q (q (q (w 0x2461e8139015a 0x104401f4025847a 0xe4c1b18c3c807f 0x30f409c80ad0e46) (w 0x8ea098c009047a 0x30f40568c9700a2 0x97c01e81f8831f 0x4e443b8131031e)) (q (w 0x1cc439580250062 0x255c004823d187a 0x2611e87310012 0x1cdc492801901c5) (w 0x2611e872b0012 0x1264012c0db1225 0x18c09280930012 0x38e14480318012))) (q (q (w 0x49607180930011 0x57a098c42d1179 0xc439982f305ce 0x146409883808273) (w 0x38c01e812b0272 0x65a098c0090062 0xed4216803d0146 0x4c429d853117f2)) (q (w 0x2407181250272 0x1ba051c0310256 0x173c1928ae704e6 0x188c004872308e2) (w 0xc6018812b0146 0x2e006800b02a5 0x3702006c2070411 0x1741c9838b014a)))) (q (q (q (w 0x504004406f815a 0x8bc43340098062 0x116022819c8063 0x28e12e82630475) (w 0x112050c1ed0141 0x2941c540e3856e 0x4ae1768004824b 0x4c609180fb0b49)) (q (w 0x256a092c33f0249 0x28411d4139818e 0x6240c6856a8143 0x6ec11a418d86c6) (w 0x65e10b80f0831f 0x174a0a7c0a5029d 0x2940cb419b8336 0xb3c12d812c832f))) (q (q (w 0x3a414582c8825b 0x53c157819701e2 0xa464b8e8100a2 0xd6c11d414f9226) (w 0x1214137811f0c16 0x33fc30e800b0a82 0x1aa43a38c97015a 0x1bdc340800a832f)) (q (w 0x1d1c67f836900be 0x3b4050405f8d52 0x286355805103e2 0x3840f883a702ed) (w 0x264133865682ef 0x21c0e68475009e 0x2b467f805f032e 0x16b202fc747192e)))))))) (q (q (q (q (q (q (w 0x325c02881c70496 0x2841ed8176810f 0x33fc07082ed10ce 0x53c3a38c97015a) (w 0x46204cc14f0026 0x37c1b6804503ea 0x42c4de8cd516ce 0x2a050c62301a2)) (q (w 0x188c3a381b30776 0x5de0248184829f 0x188c0688b37029d 0x4aa0a7c0ad0e8e) (w 0x26406882050142 0x214c0fa82488143 0xabc0858b6706da 0x264050818581a2))) (q (q (w 0x65e12081348143 0x21b20d9c0ed05bd 0x2820ddc919045e 0xbd4018420985e2) (w 0x284104891305d6 0x12dc1c68a428063 0x28623f80ed00a2 0x1164104c4f30015)) (q (w 0x1a6354839500d2 0x8c45218a6f16d9 0xacc2448c3e846b 0x290c27182350992) (w 0xf469684b10b06 0x1a6034847f0d52 0x1aa46968c730339 0x12ea0cec03108fe)))) (q (q (q (w 0x8f623f84c709c6 0x4c411e80f302a5 0x1aa4018819d0816 0xc43c98068847b) (w 0x5411e4069833a 0x284095406980d2 0xf720cec6a90062 0xc411ecc9700a2)) (q (w 0x1a42a385410016 0x8d40e6832e8493 0x119c1ee83e9009e 0x2b41248c97076a) (w 0x152c29b8031033a 0x1a42a385410016 0x17c4143419d85d6 0xfa4132841f092a))) (q (q (w 0xed423f83cf186a 0x290c2228152846b 0x124c06e83330c42 0x67469d83b51a52) (w 0x14dc018847f0d52 0x1a42a385410016 0x3761b0820c80d3 0x42c0e182ab0089)) (q (w 0x47c11d419d81a2 0x92607e8502823f 0x28ca125c1b90721 0x5b212ecb450e9a) (w 0x2cc005426584e2 0x195c32786770c5a 0x11641ca821a8167 0x7fc4aa421b8d52))))) (q (q (q (q (w 0x7fc35181ea83ff 0x2fdc1638c6083d7 0x266c18988b51a76 0x13744aa88970436) (w 0x160c03b41eb83d6 0x68c0f540778016 0x31d455b893083d7 0x11fc62e89b10462)) (q (w 0x225c4aa899b03ff 0x86e0f5899909d2 0x22d462c86e3005d 0x13a444b821b062a) (w 0x7ac4cc895508fe 0xad416d41eb8346 0x7aa10dcd35049a 0xed403b41eb85c6))) (q (q (w 0xa1c0678d251b12 0x27c423f841b1496 0xb8c0d140778d46 0x68e0498954819f) (w 0x33e06781eb12e6 0x1dc3d38c59034d 0x33c14b847f09ba 0x320430380b280ef)) (q (w 0x69e03b87ec8167 0x2ca0f5c0a71899 0x2b464080c10daa 0x722059c067084e) (w 0x109c6e080fd041a 0x248426e81a70672 0x23520d3c077019e 0x83608582250556)))) (q (q (q (w 0x5420dac1a90369 0x267a013c123004e 0x3dc0a98361005a 0x13a444b81a908fe) (w 0xb6067892112aa 0x11fc0168a0b17ed 0x25cc0d3899912aa 0x225c371807709ba)) (q (w 0x69c4cc895509d2 0x2ca2016c07712e6 0x1dc35889550302 0x49e0938b6c81ef) (w 0x12dc62c8c751486 0x1ac407b863f0302 0x11fc2748897005a 0x69c4cc870312aa))) (q (q (w 0x225a016c07712e6 0x26644aa84e903fe 0xb44cd8973034e 0x331c0d1802d80ee) (w 0xb6067802d07ca 0x1de046825903f1 0x125405f8083005d 0xb426e895508fe)) (q (w 0x12d426b893081ef 0x35ac48941a79a4a 0x13a4585892283ff 0x331c06789171106) (w 0x331c26e81ff01ee 0x2d34067802d01ee 0x29c10d402d81ee 0x1ac40da80f90136)))))) (q (q (q (q (q (w 0x2fdc2a182348137 0x3b0a053c79301a2 0x2cc06086071ae2 0x2ce1bd8067015a) (w 0x33e16b82490725 0x3b0a07bc0f906c2 0x370419c860f04a6 0x19c35880ad019e)) (q (w 0x25540c0847f06f6 0xdec03380f7039a 0x36ca07bcb3b015a 0x54452c80fd1b82) (w 0x2b464b8475009e 0x17bc15b802e809f 0xfc02f40dd81ba 0x266c197804d007f))) (q (q (w 0x2b406e88b51176 0x225c4b980f71332 0x342c15b8a42809b 0x17e35880f90bde) (w 0x46c209805b0f8d 0xd540a28147126e 0x13443b58783139e 0x1a642918831104a)) (q (w 0xc7c39385b90d92 0x266c01f832e80b7 0x38402f88b500b6 0x3dc4cc804d0cb2) (w 0x24f44c6802d130e 0x2d44b98195015a 0x255201fc875112e 0x722026c03f014e)))) (q (q (q (w 0x46459d81cd0082 0xfc02680ad0216 0xafc15684aa8083 0x42c09481db0392) (w 0xc7c2dc88310eda 0x266c02089990d1a 0x2d401f814f01a2 0x2b44b98875112e)) (q (w 0x54c09182dc807f 0x52451484870302 0x370419c860f029a 0x19c3588b3b0726) (w 0xfc056837b0676 0x141c27a800a8083 0x1d1c0a7818c809b 0x31ac328405f8d62))) (q (q (w 0x27bc12e8619098a 0x26ec4c38699126e 0x24f44c6897d041a 0x31ec18e830f015a) (w 0x1a3439389b90bf6 0x325c291802d0d92 0xdf43ef89cf03de 0x62c02f899b0e4e)) (q (w 0xb6016809b116a 0x29e23f863f18a5 0xbc0d380c3090d 0x38423f80a70302) (w 0x26c02f802d0cb2 0xfc02089990d62 0x1fb42fb897310ea 0x61c1a8402d8346))))) (q (q (q (q (w 0x82c1c68152805f 0x47a01fc05112aa 0x3b0c19c40418182 0xfe01f802c80bf) (w 0x1ac4041811514d5 0xfe01f802d12aa 0x25540eb80eb14d5 0x112016c02d007e)) (q (w 0xfe089810f0176 0x20e22d83c903ed 0x26e2fa819705b9 0x16da016cd650059) (w 0x15c0b640a7897e 0x26cc4e785271a0a 0x5dc11240578a4a 0x1ae381806b056e))) (q (q (w 0x2ee0568067019d 0x2ea067c1a90521 0x2ee49083611bfa 0x31ac49883b507d1) (w 0x154c35586f707b6 0x2664274882d1336 0x25941c9830b0176 0x2b464b8361005a)) (q (w 0x25f4347892101c2 0xc5a05dc897007a 0x1d4c4cd89990a3a 0x225c0ca80bb0e8e) (w 0x259443a84bf1242 0x1b8c0a940bb805a 0x255449080e10176 0x2ee49081730fda)))) (q (q (w 0x1d7408e87fb0aed 0x2ec4b989e512aa 0x39f205dc92102ba 0x19c19d850903d6) (w 0x2cec02781cc81bb 0x26644aa806701ba 0xd8c4cd404f9242 0x1c8c01d80dd8726)) (q (w 0x157c3918c5e81ef 0xc7c27483410dda 0xc2c06e410f8d1a 0x79c30c82bf117e) (w 0x103c22883f50caa 0xb44b2898d0aca 0xcdc4cd40dd8d1a 0x8ac03b01ee))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4362502177),(1,139101174374452),(2,105563317805080),(3,1139537709519003701),(4,1056889),(5,14631420108),(6,117110740353177),(7,15033172057),(8,139102986444852),(9,12953002036),(10,1843241),(11,123708011438132),(12,139654956851321),(13,8377363106487111451338147499655208),(14,140203236532417),(15,2576175538225075449395465035399212),(16,954848893111279751),(18,139103322144832),(19,1044944527910035496),(20,105563317805121),(21,10268852358),(22,14429388853),(23,38388006895676051561898013),(24,17114497145),(25,15369674905),(26,40878446666613352337753491002952319111),(29,1116963634611494999),(30,1876181),(31,5903665252851259973672),(32,1031421083302035496),(33,113812608000135),(34,689131016530862120),(36,9195020328),(37,554655171869065638311988723752),(38,121510330744989),(39,614085965161302778197102297128),(40,10268778536),(41,117112150016204),(43,37726438434180851512871355805901953182856991047705),(44,139102516093015),(45,1416267478904515311246736586069832860958957588),(46,1107991623889223720),(47,76473708635065838518771832),(48,106390158162085375241347101),(49,16979599447),(51,141304223694912),(52,17114521721),(53,9408879934463071920168),(54,38388007003775639510253630),(55,1153056757489500200),(56,17047003262),(57,684615321202122776),(58,38388007003778938716274776),(59,70126110000634360668528680),(60,106115691118616),(61,62569216823395208158838919),(62,7859168750598867796102),(63,1032480380771010924905849700397),(64,120960574496820),(65,118211392774184),(66,125905154768936),(67,1153045212618235944),(68,106115557081140),(69,548888),(70,1044931881714384936),(71,117108257243188),(72,959364588171845684),(73,15101255893),(74,2576175541247500710423878523133977),(75,2596462895357238023783992711708694),(76,1148544363044741160),(77,74357424277866195322978345),(78,11879686184),(79,779210706197250184),(80,1108003720128569384),(81,1067480666646577192),(82,95118829191208),(83,8377209640307959279845652187242521),(86,12953460776),(89,76473708707127280846962728),(92,16711983144),(93,9150301216471626809397),(94,84122639949876),(96,15638241320),(98,117107988783156),(99,123155570753623),(101,117108257234996),(102,117658012811350),(103,7121298993149788807325),(104,15638257704),(105,954848892909838389),(106,8377207133296601962916512975740968),(107,103367511432038939214684179),(109,16980385985),(110,47499711987269563734211196237355234934108312719051003774890736525417456956401333303410706),(112,12953116712),(113,806228455133192232),(117,1040449725718012039),(119,11879702568),(120,140199276494888),(123,614076597093113498383407652951),(126,11745419304),(127,96218475716648),(128,285879038762283172226437646647798217747787434057744428),(133,15503515688),(135,34714589133575167751151874452607172947463612112921),(138,41210773952919434326447235856482443351),(139,1139537163924217958),(140,127005405282344),(144,8486529200182671515712),(145,11208286248),(146,139099831173160),(147,64987289972171039214567571),(148,1044931881714614312),(149,105563317805109),(150,7047507506656709771304),(151,127008022667304),(152,118206560108584),(153,995397782834741403),(154,1035923583015108649),(155,125355869642793),(156,123159664861280),(157,1139533865389334624),(158,139101174472756),(159,120960574447668),(160,15101075577),(161,9298122889581065871412),(165,519972726879302066632230407426301267116063),(168,1044941227563221032),(169,1196166),(170,125906698272808),(171,16577241214),(173,864782947474473000),(175,138546787024920),(176,63145469524914422841368397206182887501),(177,2596440612436493993450895095078934),(178,114852675792889672658165829),(179,876630),(181,1139536064412590180),(183,17114652865),(186,1040449721691340934),(188,7121235941655359758489),(189,138555176222816),(190,959372834039341206),(192,136353871487096),(193,84122438541352),(194,140203235115048),(196,9445881518899636740284),(199,123705595469864),(200,117110606078004),(201,16711950376),(204,115457138711701986201788447),(205,106389936675052402558640157),(206,1040449721690660904),(207,10268893304),(213,127006344921128),(214,869298643139797032),(217,1108003718585065524),(219,1117016417008885846),(221,1026875694917255192),(223,1135024762164027417),(224,2596388618048186536256527420096534),(225,8560257615390850482216),(226,106113879048232),(228,14429765766),(229,105013561991192),(231,123151745474625),(232,1044931881714524200),(233,125359158239381),(234,1044926384022167592),(236,1044962122244219016),(238,1139536058171293783),(240,16711950551),(241,107599010100150317097590829),(244,59156568563266547544185103954687098884),(246,11208376360),(248,140200685805715),(249,125904013918248),(250,12483698728),(251,114362498097192),(252,125355869642805),(254,9482639885309171630216),(256,959372834509135924),(257,10738671752),(258,140203303690433),(259,117108727029907),(260,1139532216055480524),(263,1044962122311327879),(265,963836847153922101),(266,9076843010648181899304),(267,14228332695),(268,3449191),(270,9408969986661927780404),(271,127006546477231),(272,117108995465268),(273,9076766475294918983800),(274,8523422688880852639784),(275,1148544911525748776),(276,479149643515923986301965296052444880044056),(277,1108013061749399592),(278,314474552489441284032781590545),(279,12953264180),(281,5172638446579336071300935136280729),(283,1044926384022028328),(284,316950433490394291414176800813),(285,1044931881580167208),(286,117111746928680),(287,15369781453),(290,940873120095352198417305010221),(293,7121298999746992775321),(294,12483674284),(296,1253527),(298,68177841971287),(299,1135037413527748797),(301,12819341489),(302,34894779011849069888095872348997663481071233499167),(306,33551602492314600683700254),(309,120410818715796),(310,123709353992345),(314,113647439713906251845656664),(318,17114800168),(320,1108003717578432564),(321,103366039601204),(325,84122639843380),(326,2040037),(329,1044931879701110824),(333,9408798850425641410600),(336,123709353599123),(343,1466420),(344,12550823988),(345,12013690932),(348,869278299087175704),(350,881448370804924729788666912789),(354,103366039732276),(356,97867541938228),(358,103365100077108),(362,106115556941876),(363,12752044182),(367,135252682129460),(379,117111746961561),(382,38388007003775639711572030),(393,4685909879623765975069),(394,4686035998006323879967),(395,314474552489441284032781615133),(396,2576175540340474259280834415018016),(401,106113543643271),(407,140200685994144),(408,106115557072948),(409,117108525670452),(411,77077581316609641717039261),(412,139102986444973),(416,2596457951153051749317209468674073),(419,623979815212817127169307402387),(423,14905541226988472623148),(434,117110941655092),(443,990909030103982132),(444,801732003204415590),(449,123709353599129),(450,1135037413527888044),(451,114852675792881974801506333),(453,12617809972),(455,126458199482487),(463,139101174177937),(466,1139532216055480455),(472,97868145918004),(473,76169411045731338307141684),(475,106114013265960),(478,139100905914420),(482,77380587624847383616520312),(493,1035945575865442438),(494,127557644689544),(498,123709488103488),(506,262474421489161483201370275844),(513,12751806599),(516,14093884498192089227295),(518,316950433490394291414177030221),(519,106390194929471083827011616),(522,9150553440590747828254),(524,139098758258740),(535,139101174136884),(536,886468435123296014099766976591),(537,139101174267956),(539,118210453299252),(540,959364588843016244),(551,139101174227097),(553,140752992198832),(555,3925388515712633758514657782762701783212589121),(559,968358592548855860),(564,309521886338924840862033125405),(565,959351393092788276),(583,139654620700759),(592,127005539639431),(593,1153060607593127988),(595,1139548705977974836),(596,12618009843414641926169),(597,127008022872199),(604,968380033428299912),(611,1107991071516950580),(617,628947897159989211547749826710),(618,968361891083739188),(627,2596457949944125916191783693582358),(629,1144049555349864500),(645,959380530352267398),(647,118208238657672),(650,58035486799474759088373812),(651,103364630306868),(659,103367511418528140332621849),(668,123709488275615),(683,1153060607593136180),(689,4685909879624235917343),(693,106115557081245),(696,314474552120375782775898505247),(699,9150598491986426708088),(700,633901471001066607665733009607),(704,117110606028852),(705,15436906723),(710,140200685658164),(712,1427417853497886287820331148575534319357132822),(716,10268893270),(717,959348643239198744),(720,1013430326977044532),(721,109413420671110),(722,118208641286196),(724,1139528366354800704),(725,9445795942258902958247),(731,8377209640307959279845652187250775),(732,14020097521897922011165),(747,8377249230209298062664815017123905),(751,1107991622883573910),(757,4095636594410358423596),(759,118210453455007),(761,115461676714332409752895582),(770,1639378441399271468),(772,136903559659584),(779,1135037413527748780),(783,140204712976577),(787,633901471001080129457650786476),(793,1144045712428351662),(812,1117009262330716185),(814,21270183528423902203044975291021099040),(821,12617996333166656643094),(870,114852675792886372512522269),(878,1144052860663316666),(881,117108659953811),(944,127008693616775),(949,314474553264218049226603929629),(951,124826092412252981700476978),(952,13208413748962578186278),(957,3547417),(959,1144019871287582878),(961,3547421),(964,3252517),(965,3252519),(968,14352044320389790793794),(974,3416373),(985,8265145769249180598430),(989,3318097),(991,14610298737421724516418),(992,129661795582611912733114394),(993,117655865049153),(996,2039848),(998,2150128559605231334346751075393563),(1002,3514711),(1010,3514721),(1014,136349642825769),(1015,3449189),(1017,1135030266232430748),(1028,127006546428054),(1035,38388007003775639376035900),(1046,2576175539736011340464121482543136),(1058,9445877007603427811493),(1062,314466089676631058707153936406),(1065,17114325164),(1091,1108005919286091926),(1117,38388006895680449608409117),(1119,14093884498193632993367),(1121,120960574455942),(1125,959354692097482888),(1130,1116972981131608104),(1134,13134545706772720951337),(1135,1139534415078260870),(1176,1117012568181407864),(1200,3833689889643356141197864492261408),(1233,5132068674705623946038599567777845),(1239,3416421),(1241,3383639),(1242,3416445),(1245,2596457951153199336783898911285280),(1250,138003474981012),(1255,3383679),(1260,123705729687688),(1261,869282149525799048),(1271,21270224100671354684636769964616515616),(1273,871546361242042792560269205536),(1286,990909026278736008),(1295,16980582625),(1298,1116976830227611700),(1302,108203214782563847118823462),(1307,77380550686333686760472748),(1319,140200686010518),(1325,113260906135695),(1333,136349240836216),(1335,117111746961555),(1344,3383655),(1347,14161330326),(1348,9335052421375286984858),(1378,14430027923),(1383,140200685912214),(1389,136354877857879),(1415,871548477895258300936769216537),(1422,1153051262550024368),(1423,1126035161941188755),(1425,1040437078246555688),(1437,16980123808),(1440,2040054),(1441,249),(1442,314470321470415540720478142508),(1446,2040033),(1447,140750441676957),(1458,127553617715336),(1459,127006345150630),(1462,119861197504711),(1467,8818588628804915822788),(1485,631425590922509368908993396908),(1489,9371810785588952809630),(1491,136349710737528),(1493,314474553190408551085539557407),(1526,936862535100989575),(1530,139102516822221),(1548,107598678076773038438522948),(1561,9334921799939770204295),(1575,1153027620096835743),(1580,14430126215),(1589,136354073288824),(1595,792721505079361672),(1597,2576175539736011340464119670374431),(1604,140752589668572),(1608,1044960472104222856),(1611,1908776),(1615,115457138711705835902189662),(1621,107598678058758090038738980),(1622,108203214755541699263078479),(1627,633901773380077451713015414940),(1635,2040001),(1644,130870499888153826834022420),(1653,1144036915261579422),(1663,1153061707910340784),(1669,1108003720128938134),(1674,37222603058978762911321896711393214600),(1678,2089209),(1690,12819202207),(1694,1139527817807241369),(1697,1153060607593439420),(1714,2040023),(1723,1044962121103302792),(1738,127558449922184),(1743,959354691829022867),(1760,12953575596),(1761,2251609936497299083896645445173292),(1765,105015240073375),(1789,123705729687700),(1790,136350113390712),(1798,1116980129031184504),(1813,139102919499972),(1820,633902377695440329134866563206),(1828,15503843494),(1834,1116976830026424440),(1845,1148557009710751933),(1856,116561118437429),(1857,1044949476048052359),(1866,15235268758),(1875,8486529178192438960152),(1879,139102516387987),(1889,9335169515514951745656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xafc0cc831d04b9 0x24f406e87471336 0xfd40f383c10d1a 0x25944c6851f081e) (w 0x103c1fa80b7005a 0x19940878897022a 0x19ac29380d7094a 0x26cc4e787e90952)) (q (w 0x1ddc3bd879d136a 0x12fc06c898d0ef2 0x22d428f88750316 0x2b6c4c380ad192e) (w 0x156c027892112ca 0x3764be802d0176 0xdc11d825f03f1 0x2d41a0810301ee))) (q (q (w 0x62c25f80d9112e 0x259445a851f10ea 0x13c49080ad192e 0xf401680bb0ab6) (w 0x6f4130809e81ef 0xe411d885503f2 0xfd405b8103006e 0x199407b81151376)) (q (w 0x12a429380d7094a 0x62c25f80d9131a 0x325c45a851f10ea 0x259456d8987015a) (w 0x2ec2ad804f1242 0xf406e897d005a 0x54452d8d148073 0x33fc197805508a2)))) (q (q (q (w 0x51c2af8723006e 0x13a458781031336 0x225c05a8317063e 0x21d40c584bf01b2) (w 0x325c4b288b50a3e 0x156c0278921015a 0x91201bc02d0176 0x22fc0cc8b45063a)) (q (w 0x62202ac68d0d92 0x266c3a386ab066e 0x454273840f00aa 0x26d43ef883b006e) (w 0x1f3c4d987d50f06 0x25f406e80390fae 0x12fc06c893d007a 0x22d428f88750316))) (q (q (w 0x2b6c4c380ad192e 0x156c027892112ca 0xde4aa802d0176 0x3704054826102b1) (w 0xb74061804d0ad6 0x255444b821f16ce 0x266c46a88bb056e 0x81408c8e490252)) (q (w 0x1c4cc86af0216 0x248464b80ad006e 0x21d40168965097e 0x1e3f680bb116a) (w 0x18cc20086dd163d 0x4a40a9836305a2 0x90c13180e10726 0xed430b82570482))))) (q (q (q (q (w 0xf406d8b770b06 0x2b432a8b1d12aa 0x1c4b9875d08e2 0xde0168c971242) (w 0x185c131810b0251 0x15dc644855907f6 0x2c7401b801d08a6 0x1d7405d8c97015a)) (q (w 0x36c0168955007a 0x1fb4490800712e6 0x1ea003c87505ca 0x38344ed401d879a) (w 0x84433f8034806f 0x2fc53584a107a6 0xd63578a0d174e 0x8ec08c884503f1))) (q (q (w 0x19c3818051192e 0x24840598007015a 0x17c0fc403992aa 0x14464b8cff0476) (w 0x2b405980391336 0x19c4aa8921000e 0x74c22d8bec8073 0x54c61986fd078a)) (q (w 0x2e9c08885f3017e 0xf434d8063139e 0xf341e2404d9676 0x44405f81531866) (w 0x38ac63583eb174e 0x1343f588dd075e 0x255401e897d12ca 0x261c0038b3b005a)))) (q (q (q (w 0xd6409a82d6809b 0x2bc24a8133048e 0x41c53582b70906 0x255402680470212) (w 0x1c59d81b9089e 0x3b0c22d8d76809b 0xce201ac5cf006a 0x120c05782430266)) (q (w 0x41c5358809056e 0x13401a80470212 0x113c59d839f0372 0x255400389650a3a) (w 0x39ac0c44035805a 0xd44cd861f0d56 0x24844cc80670072 0x1fcc2858a0c806b))) (q (q (w 0x7dc112802707b6 0xbc4aa8451007a 0x14436f855b112e 0xb44cd8c97000e) (w 0x6e44658954804f 0x14401b88b5004e 0x19742c84027800e 0x2e6c051864e806f)) (q (w 0xe63a380ad0c46 0x9c4aa829b000d 0x5f2013c0351242 0x2d3a026c897174e) (w 0x33643fe404f8372 0x7ec5068a2d0162 0x293c5678047055a 0x18a43d98ba714d6)))))) (q (q (q (q (q (w 0x170438c871b0c32 0x344be823303be 0x2b6c4c38955007a 0xd8c355802d12ca) (w 0x29aa006c00703e2 0x6bc1918e0d1b3e 0x1f3423d87c0808f 0x2a044e78cad0202)) (q (w 0x2094417835506a6 0xbc2dc876b081a 0x15fc11c851f09d2 0x24f42e0804d0d92) (w 0x22d401e897d131a 0x123c0038955008e 0xb44b2899b0076 0x93c5d3880880bf))) (q (q (w 0x273c64f84350bd6 0x1dac412835506a6 0x22d428f802f0b72 0x259401d8007008e) (w 0x17c0268987005a 0x1c4aa899b091e 0x32026c02d12ca 0x1c4aa8047009e)) (q (w 0x9c026816f0e8e 0x156c01a86df0d1a 0x3954101400d9242 0x225c0dc8955040e) (w 0x24840068035063e 0x38c10a400d800e 0x1abc068810b05ba 0xae05f802a804f)))) (q (q (q (w 0x1b8c0648e550219 0xd60d280e512aa 0x24c2023c6411d05 0x26641d28bf51512) (w 0xd2c0b881690ed6 0x48c00e82d7150e 0x44408980bf14d6 0x255428e848f00a2)) (q (w 0x22d4072802d12ca 0x1c4cd800d0626 0x11a00ec00d05c6 0x29ac4d183cd18d6) (w 0x350c13589c500a6 0xc2c2848d3d1d5e 0x22d418a85631332 0x225c01a82f70192))) (q (q (w 0x1c4cd8955003a 0x8ac015401d801a 0x14464b8ba70222 0xb8c003801d0d56) (w 0x21a006c955001a 0x37c022401d8eba 0xb5c3bf81f8806b 0xf4015812303aa)) (q (w 0x44400e89d912aa 0x344b9800700a2 0x27471c4045992e 0x1d1435580f10456) (w 0x325c0168027008a 0x25cc003847103ee 0x1e0038ba7001a 0x1a016c4fb12a9))))) (q (q (q (q (w 0x1e0068973002a 0x54a006c04902a5 0x12fc007404581ea 0x11e01e886c801f) (w 0x2622003cb43000d 0x36c48a404d822e 0x960128956809f 0x259a02fc0fd05b1)) (q (w 0xc44ac404f809e 0x83c33f84aa80c7 0x19e08580d10392 0x245c59180d1014d) (w 0x1a448a407b9236 0xd2c0a54087924a 0x27e2828208813b 0x59a027c04f12b5))) (q (q (w 0x16401240a384aa 0x232027c13b009e 0x1b8c067800d01fa 0xbb400340a786c2) (w 0x2b1407981268153 0x146c2188564815f 0x256c0db89148163 0x243c08089188167)) (q (w 0x2401e81410242 0x17f460c40b58b3e 0xf9448a40b782ca 0x50448c40bb8282) (w 0x2a404988668193 0x35e1738006819f 0x221c00683dd16d9 0x3e435882b71a16)))) (q (q (q (w 0x2a44338c970bde 0x37605480d710c2 0x15fc02d85fb0579 0x18644378ea70ca2) (w 0x273c3f78c9f00ce 0x61c412882b08a2 0x242dc84e9005e 0x1a4c438808b0d12)) (q (w 0x35c43080ad192e 0x21ac06e88590a46 0x1c0348879019e 0xbe054803d008e) (w 0x54c0618a6f015d 0x11fc017885718b2 0x21a405488670152 0x64430402f8152))) (q (q (w 0x21dc003806901ae 0xbe0548869005e 0x16e006876102a5 0xe1a033c10b0b6d) (w 0x114442b86570bf6 0x2be0c48229066e 0x42c00680ab05b1 0x2ae11281ab0d5e)) (q (w 0x1c05482b90255 0x4ac0558ea68187 0x2ae00380a90396 0x2a4055803d10cd) (w 0x1ac03388788157 0x1aec4098c970256 0x12f434b86890012 0x2ac433803d0186))))))) (q (q (q (q (q (q (w 0x19e054802f000e 0x137c02a80a710b1 0x16e440b816110ae 0x325c045851d0d92) (w 0x11c039812b015a 0x273c40a89b510ce 0x1aec40e87e51026 0x1a5c34480090156)) (q (w 0xbc00380c3097a 0x156054806710de 0x1aac3a380af065d 0x1cc09580ad192e) (w 0x26d40548867007a 0x1aec40e87e5102a 0x1a5c34480090156 0xbc00380c3097a))) (q (q (w 0x11ec080406b80ce 0x58415d830f0ede 0x21e428e86c900aa 0x21bc2bf81e300d6) (w 0x2a044e787e500ce 0x207402389af136a 0x1aec43388151026 0x22c34480090156)) (q (w 0x2a4039869710e2 0xbc00380c3097a 0x1a017c00705d6 0x1440ec40478426) (w 0x156023802f01a2 0x7606b801d1235 0x25b202ac02f00aa 0xbc0238055033a)))) (q (q (q (w 0xbc2cc803e808f 0x156097802e807f 0x31c01380df00b5 0xd40a84067805e) (w 0x9e068810b004e 0x31c00e8067008d 0x5d200ec02f008e 0x8ea01ac05101d6)) (q (w 0xe6056803900e2 0x3a4082885300f9 0x80c10a825901be 0x2c8c353808d046e) (w 0xe40688051124a 0x35c019805101a2 0xe60038059005e 0x21c113805512d1))) (q (q (w 0x35c01780070072 0x1445b282148073 0x1abc40986bb0b7a 0x1a240048b2301aa) (w 0x147400384bd0d26 0x35c2cf801d0072 0x144112401d805e 0x7401780398066)) (q (w 0xe401a8914803b 0x7601780d7003a 0x7401ace81000d 0xfa00ec02f004e) (w 0x442013c02f0372 0x1dc0ea402b8056 0x2d9408880bf02b6 0xbc0288033192e))))) (q (q (q (q (w 0xb5a019c00705ce 0xaa01cc24b035a 0x14464b80e116ca 0x2562015c02f0066) (w 0x1c00e802b0132 0xd601580348067 0xb5c11b8dcb0119 0xac00e894e807f)) (q (w 0x85c01c8888808f 0xd2c40a89b50b72 0xe3c00482fd0d76 0x1a24056802b003a) (w 0xcc003802f097a 0x31dc4274039806a 0xc5c116806502fe 0x5e474a8889047e))) (q (q (w 0x253402082171b82 0x54407e80390b7e 0x2b40158051192e 0x1c01784bd0a3a) (w 0xce01a80470066 0xcc09c81410069 0x255a019c007005e 0x26401a80330032)) (q (w 0x66003801d0056 0x6600c802b1291 0x177c16d83891089 0x8ec26980fd0b46) (w 0x2b464b80830386 0x44428784b90d62 0x44406980ed00a2 0x7403480510142)))) (q (q (q (w 0xbc07686b1000e 0xd400c849d004e 0x71c028850e803b 0x7401a8019005e) (w 0x13aa003c00705d6 0xacc048401981da 0x9e0038200803b 0x6200ec0070039)) (q (w 0x6600386b10196 0x4a411b825b0805 0x1c162402b8246 0xce00382c8805f) (w 0xcc201ac0070505 0x1c1664039800e 0x11e00383328083 0x31202ac0070179))) (q (q (w 0x1c1574065800e 0x1a600382b080cf 0xdda035c0070279 0x1c5124077800e) (w 0x20e003838a80fb 0xec2043c0070111 0x1c1d94089800e 0x26600383bc8123)) (q (w 0x872050c0070829 0x1c16f40a7800e 0x2ae003842e8153 0x10e2057c0070865) (w 0x1c22f40bd800e 0x30e003846a817f 0x1352062c0070945 0x1c25340c7800e)))))) (q (q (q (q (q (w 0x34e0038418819f 0x145206ac00709d5 0x1c28b40d7800e 0x37e003855681bb) (w 0x1602071c007027d 0x1c2c640e5800e 0x3ae00384c681d3 0x166a076c00703d1)) (q (w 0x1c2d240f1800e 0x3de003822081eb 0x50a080c00702bd 0x1c0094103800e) (w 0xe00380028027 0xd92008c0070021 0x1c2d04105800e 0x426003828a820f))) (q (q (w 0x32a086c007086d 0x1c16a40cb800e 0x5e0038016821f 0x8ba042c0070109) (w 0x1c0004115800e 0x20600380808003 0x292047c007011d 0x1c14040a5800e)) (q (w 0x46e0038154822f 0x64208ec00703e5 0x1c092411f800e 0x1be003806e824b) (w 0x172093c0070261 0x1c0dd405d800e 0x4be00381848257 0x2662003c0070365)))) (q (q (q (w 0x18c4aa413182f6 0x424060802a80c7 0x46c042803d10ce 0x2e44aa402b823a) (w 0xae015803d05e6 0x2b404380fd0251 0x21401e89130182 0x2554178802b0236)) (q (w 0x2552015cb43007a 0x4c489408585e6 0xf44aa802b007a 0x34046402b851a) (w 0x32441e88108807b 0xac0288c970222 0x2e60728152810f 0x30638180190051))) (q (q (w 0x2fc178812702a5 0x45c3bf824d060a 0xa43588703000e 0x44603281528213) (w 0xa407c82f1010d 0x3aa043c1090182 0x49c0c0815300ca 0x255400c887505de)) (q (w 0x21e38186b1010e 0x3f409180990171 0x49469a82d70183 0x21c3e1896481f3) (w 0x19407980ea810f 0x3ce358812702a6 0x6407982f510c1 0x21c4898921122a))))) (q (q (q (q (w 0x29412640198e06 0x15405f8041060a 0x3fc1db404182a6 0x17405c40558092) (w 0x2fe3588127010f 0x93406e805502a5 0xd40348027014a 0x62013c10f008e)) (q (w 0x19406a40558026 0x19c35882230302 0x25944b987030cb2 0x6408a805510ea) (w 0x2fe05f895480d3 0x261a06ac10512a9 0x3ec25580a9013a 0x2763588067127a))) (q (q (w 0x273c04e80b912a9 0x1f7c18583210622 0x225c274806118f6 0x62c29189bb01aa) (w 0x1a2c39380690142 0x25cc4be89990d92 0x45402a887512ca 0x2592030c02b0032)) (q (w 0x1a602a8019017e 0x2ac59d814d0021 0x19c0728222813b 0x11bc2d540a18d62) (w 0x2840108cb70136 0x4543a98b3b039a 0x964055810d0d62 0x1ac033813704c6)))) (q (q (q (w 0x27401580f5015e 0x259403080690302 0x1f2400cc01900aa 0x1566b280188043) (w 0x33443482ef0c11 0x15401080190d66 0x14c1e681528033 0x8f40fb807701c6)) (q (w 0x2e2bc800a8043 0x14411e8c6b07e2 0x1812029c02b192e 0x3b46558c1903ca) (w 0x6c1df83ed075e 0x11443c4878b0ffe 0x325c02887bf0f22 0x2c40cd840f13e6))) (q (q (w 0x26bc4d98a810fca 0x15fc40a8813103a 0x12f428e85bf04ea 0x77434380010146) (w 0xac02c80d31112 0x1abc10b82dc8037 0x6c02680558216 0x1cc2d4805900ce)) (q (w 0x6e080808b093a 0x34c0cf80f90095 0x6c43a895500fa 0x6e00c803b0202) (w 0x3bc025cc9703a1 0x19c05e804d81fa 0x7c3dd845680c3 0x1fc3f28161069e)))))))) (q (q (q (q (q (q (q (w 0xd342f6861b136a 0x1b403a8815103a 0x1a6c2df857f0d76 0x1a1425e86c90a3a) (w 0x21b4030894c803f 0x11a4045801f111e 0x1b2425e86850a3a 0x2445b3401f8056)) (q (w 0x18444880670216 0x147423486df0196 0x18636484bd0d0a 0x1840338055129d) (w 0x19c0e582d880ab 0x154437810b0d5e 0x2d94047401f803e 0x21844898c9700a2))) (q (q (w 0x30c0f6401f803e 0x2f406b830105ae 0x2240cf804d049a 0x255403380cb023e) (w 0xec00d801f10ea 0xdc416b401b8032 0x1640df401f81fa 0xbcc4894055893a)) (q (w 0x1914046405580aa 0x37c05c86ff0092 0x2e2030cc970132 0x194432a80490de6) (w 0x184077827f011a 0x33c4aa82d7192e 0x25c22884dd024a 0x22d41a580d9109a)))) (q (q (q (w 0x3c01d80f905ae 0x255406089210342 0x1b5c03040698032 0x38c0064061849a) (w 0x325c03080ef011a 0x1f7c2b084dd00c3 0xec28e80690bae 0x49449081a1001e)) (q (w 0x266400c89550182 0x15600c801b00aa 0x2f404480ef146d 0x325c4418619008e) (w 0x14742df809500ea 0x247448c80670dbe 0x3bc31340698056 0x220c02380bd0112))) (q (q (w 0x1ec06887df161e 0x3c28e80691236 0xac03386df0032 0x6c01d82f31226) (w 0x15436f875f0032 0x12446140698e06 0x3bc07e8c97011a 0xd4185882d09ba)) (q (w 0x19c00c8047017a 0x684234889712aa 0x1a44be89210d16 0x6c00780550d92) (w 0x1f2401580190a3a 0x15604481368037 0x1f4034c06701ee 0x164491407790ea))))) (q (q (q (q (w 0xbc4489407b9242 0xbc403b407d92aa 0x32c03440778056 0xac00d807710c2) (w 0xbbc17a892080d3 0x6c03e801b00d2 0x1cc43a401b9686 0x1ce081899880d3)) (q (w 0x73404f81d30085 0x440558c4f0172 0x1ac3a98b3b0006 0x45400981051332) (w 0x370a001c02b0036 0x27bc0e082fb0642 0x58c01b89bb0632 0x147434d819509d2))) (q (q (w 0x21d2008c68b0d92 0x2e201bc1150026 0x3840ca84e912c2 0x4c4be88970d16) (w 0x3c0158037004e 0xc00c801b006e 0x9e00d803705ea 0x36417d832104c9)) (q (w 0x4441689ef0632 0x41444b819509d2 0x24f44c6897d0d16 0x1b2401b800f004e) (w 0xdec28e869b0006 0xac00c803b0036 0xc00989548007 0xe00d8cc70036)))) (q (q (q (w 0xac4be816b12fd 0xc0e78916801f 0x4c4b940118032 0x4466380110006) (w 0xac049894c8007 0x46015895d0006 0x4424e8a1f001d 0x3e015800312fe)) (q (w 0xc6c26e8bab1159 0xe0c44780811bf6 0x1a14095886d0196 0x44001894d001e) (w 0x11400f400f8056 0x4603380bd0dc6 0xc00782f30191 0x2d344be400f8056))) (q (q (w 0x3e0158003001e 0x16fc3438009016d 0x31c0c181128033 0x248200dc1b101ce) (w 0x244a00fc11503c2 0x44446f402781e6 0xee150805a806f 0x2552021c0650121)) (q (w 0x2e8c02040458a72 0x49c3588007022e 0x1060028874800f 0x54381837b000e) (w 0x7c43a40658006 0x1e08a8006803f 0x1d74056805d0725 0x1ac4003800500f2)))))) (q (q (q (q (q (w 0x543818065003e 0xbcc05d40078006 0x3cc4aa401f8006 0x1ba02ec003002a) (w 0x7c358805d0eba 0x1e0018015000e 0x5400d8029004d 0x1c0228003002e)) (q (w 0x1f0c05940078006 0xc2ad800712ca 0x1ea003c003169a 0x156c012804f00e6) (w 0x56c01e401b893a 0x1b340fa84dd01c6 0x2d200fcc9705f2 0x1a6c001801f00ae))) (q (q (w 0x130400786870012 0x24744e78a81000e 0xdc07f8060803f 0x963a880c501be) (w 0xc6c01a8047112d 0x12401f40278616 0xd1c06140378246 0x2e408881530112)) (q (w 0x185c6758c88807b 0x11c464b8657070a 0xfe01580030e06 0x38401f80390171) (w 0x2b400180170eba 0xac02a8032802f 0x8402c802c8067 0xe623880690202)))) (q (q (q (w 0xfe43a810700a5 0x9b4005c00b03ed 0xdec01f8029020e 0xac00a8c9708e2) (w 0x1440fe80208053 0x104010c4710196 0x5401c86df0052 0xb4012402986f6)) (q (w 0x37f401b803c804b 0xa4a016c0670022 0xa140718153001a 0x22d45d5857109ba) (w 0x26643458027005a 0x540078c97004a 0xbcc000806706f6 0x9600180070052))) (q (q (w 0x37c04c81d30069 0x9e01581010ea2 0x4640fd8771129d 0x20e414282190096) (w 0x3c45384090ae2 0x7dc1df8001000e 0x5402889d908e2 0x9c18d89550006)) (q (w 0x1444448d95009a 0xc00a8c97031e 0xdec020802500ce 0x540c98025010a) (w 0x8400540018006 0x325c238810704da 0x36c098400b8056 0x6e2ad801b00f6))))) (q (q (q (q (w 0xc00b800b10c1 0x6c36f8015093a 0x2e00180070002 0x1fc02b80191689) (w 0x204c1a989af136a 0x1aec03a806d102a 0x1b2434d857f0b7e 0x1304004800f0d16)) (q (w 0x1c296891d121e 0xec0218b668043 0x960338b2300b6 0x4400c801f1105) (w 0x22844d789b500fe 0x15fc01088151026 0x94090891b0d76 0x5434d849d002e))) (q (q (w 0x1b2436f80010006 0x1304004800f0d16 0x2482004c02b000e 0x1b7c0058009002e) (w 0x54003849d0036 0xa003c0010006 0x1c48989550282 0x60018b4d0002)) (q (w 0xe0a980a7163d 0x3f409180bd01e2 0x72c43c86ab05b2 0x3aa003c00100ce) (w 0x32c07b825102ae 0x18c003c001000e 0xac2cf858306f6 0xdcc02f40098002)))) (q (q (q (w 0xa005c6ab00ce 0x22001c6ab0222 0x4b4041400985e6 0xb640118853014a) (w 0x2f4001812305ba 0xe00586ab00ce 0x160c004899b00c6 0xac000837b0b3e)) (q (w 0x262c00380308013 0x1e01580010b06 0xde45b382510395 0x403380070216) (w 0x1e1bd800905e6 0xbc0a980230259 0x261a005c067003a 0x24003899b025e))) (q (q (w 0x712003c7c90002 0x2494038801d001a 0x40318001000e 0x214c052800a8013) (w 0x1aac0858b6705ba 0x3a4043400b80ce 0x1aac00585830006 0x4015800900c6)) (q (w 0xc13e89248007 0xa003c001000e 0x3da001c007198e 0x443c895900e2) (w 0x468e8062800f 0x19c06580328013 0x2600180070012 0x2443a80130009))))))) (q (q (w 0x1600386ab1682 0x266a003c2f50005 0x400280071686 0xc17a8004800f) (w 0xc17780048013 0x3a40888032800b 0xc0338d1d1242 0xe0038009000a)) (q (w 0xc0318d1d12b1 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h66 h81 h91 h100 h108 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z967 91),(R u101 Z1895 101),Z2773⟩,⟨⟨(R Z348 u69 69),Z3944,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u28 Z585 28),Z4042,(R u28 Z585 28),(R u28 Z585 28)⟩,(R u85 Z1481 85),Z2370,(R Z3210 u122 122)⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,Z1635,(R u121 Z2516 121),Z3454⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,(R u101 Z1934 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z434 65),Z3966,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2191,(R u121 Z3027 121)⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,Z1520,Z2390,Z3263⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2600,Z3583⟩⟩,⟨⟨⟨Z173,Z3896,Z173,Z173⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u120 Z2896 120)⟩,⟨⟨Z491,Z3989,Z491,Z491⟩,Z1319,Z2233,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z692,Z4099,Z692,Z692⟩,Z1545,Z2420,(R u120 Z3295 120)⟩,⟨Z819,Z1782,Z2651,Z3666⟩⟩,⟨⟨⟨Z293,Z3925,Z293,Z293⟩,(R u85 Z1108 85),Z2046,(R u57 Z2922 57)⟩,⟨⟨Z542,(R Z4023 u42 42),Z542,Z542⟩,(R u91 Z1393 91),Z2333,Z3172⟩,⟨⟨Z746,Z4127,Z746,Z746⟩,(R u91 Z1585 91),Z2458,Z3321⟩,⟨Z899,(R u100 Z1848 100),Z2688,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z971 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨Z353,(R Z3950 u42 42),Z353,Z353⟩,Z1196,(R u121 Z2109 121),(R u57 Z2950 57)⟩,⟨⟨Z602,Z4047,Z602,Z602⟩,Z1496,Z2374,Z3233⟩,⟨⟨Z783,Z4152,Z783,Z783⟩,Z1642,Z2563,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1022,(R u101 Z1939 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1227 120),Z2195,(R u121 Z3037 121)⟩,⟨⟨Z654,(R Z4082 u42 42),Z654,Z654⟩,Z1530,Z2398,Z3268⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),Z2620,Z3614⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3901,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u120 Z2902 120)⟩,⟨⟨Z498,Z3999,Z498,Z498⟩,(R (R Z1338 u92 92) u122 122),Z2299,(R u57 Z3106 57)⟩,⟨⟨Z701,(R Z4114 u42 42),Z701,Z701⟩,Z1551,Z2426,Z3300⟩,⟨Z823,(R u100 Z1796 100),(R u100 Z2676 100),Z3690⟩⟩,⟨⟨⟨Z305,Z3930,Z305,Z305⟩,Z1128,(R u100 Z2050 100),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z546 91),Z4027,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u28 Z1408 28),Z2345,Z3181⟩,⟨⟨Z753,Z4132,Z753,Z753⟩,Z1589,Z2463,Z3329⟩,⟨Z904,(R (R u100 Z1865 100) u108 108),(R u100 Z2693 100),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z982 91),(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨Z397,Z3954,Z397,Z397⟩,Z1214,Z2161,Z2999⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4066,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1510,Z2379,Z3237⟩,⟨⟨Z787,Z4158,Z787,Z787⟩,(R Z1653 u92 92),Z2583,Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u37 Z1959 37),Z2850⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u121 Z1268 121),(R Z2217 u108 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z666 u69 69),Z4086,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,Z2411,Z3276⟩,⟨Z810,Z1731,Z2641,Z3632⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3909,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1081 21),Z2011,(R u120 Z2908 120)⟩,⟨⟨(R Z507 u66 66),Z4006,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u91 Z1385 91),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨⟨Z718,(R Z4118 u42 42),Z718,Z718⟩,Z1563,Z2430,(R u120 Z3304 120)⟩,⟨Z828,(R u100 Z1800 100),(R u120 Z2680 120),Z3719⟩⟩,⟨⟨⟨Z332,Z3934,Z332,Z332⟩,(R u21 Z1144 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2936 121)⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,(R u28 Z1412 28),Z2359,Z3187⟩,⟨⟨Z760,Z4136,Z760,Z760⟩,(R u91 Z1596 91),Z2477,Z3393⟩,⟨Z927,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u28 Z994 28),(R u37 Z1913 37),Z2806⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u120 Z1218 120),(R Z2168 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,Z1515,Z2386,Z3259⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,(R Z1657 u92 92),(R Z2591 u122 122),Z3534⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,(R Z1040 u92 92),(R u37 Z1969 37),(R u120 Z2889 120)⟩,⟨⟨(R Z484 u42 42),Z3980,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1288,(R Z2221 u108 108),(R u28 Z3072 28)⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,Z1541,Z2415,Z3291⟩,⟨Z815,(R u100 Z1752 100),Z2645,Z3651⟩⟩,⟨⟨⟨Z261,Z3919,Z261,Z261⟩,(R u85 Z1103 85),(R u100 Z2042 100),(R u57 Z2915 57)⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,(R (R u91 Z1389 91) u92 92),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨Z722,(R Z4123 u42 42),Z722,Z722⟩,(R u91 Z1580 91),Z2434,(R u120 Z3308 120)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R u120 Z2684 120),Z3737⟩⟩,⟨⟨⟨Z343,Z3939,Z343,Z343⟩,(R u85 Z1166 85),Z2064,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z557 91),Z4037,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1447,Z2366,(R Z3205 u122 122)⟩,⟨⟨Z774,Z4142,Z774,Z774⟩,Z1603,Z2485,Z3433⟩,⟨(R (R Z934 u66 66) u81 81),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u101 Z1896 101),(R Z2776 u56 56)⟩,⟨⟨(R Z349 u69 69),Z3946,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,(R u85 Z1482 85),Z2371,Z3211⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,Z1636,(R Z2537 u81 81),Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1018,(R u101 Z1936 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z437 65),Z3967,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),Z2192,(R u121 Z3028 121)⟩,⟨⟨Z648,Z4077,Z648,Z648⟩,Z1521,Z2392,Z3264⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),Z2615,Z3598⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3897,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u120 Z2899 120)⟩,⟨⟨Z492,Z3990,Z492,Z492⟩,Z1331,Z2242,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z693,Z4100,Z693,Z693⟩,Z1546,Z2421,Z3297⟩,⟨Z820,Z1785,Z2656,Z3668⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3926,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u85 Z1109 85),(R u120 Z2047 120),(R u57 Z2923 57)⟩,⟨⟨Z543,Z4024,Z543,Z543⟩,(R u28 Z1405 28),Z2339,Z3178⟩,⟨⟨Z747,Z4128,Z747,Z747⟩,(R u91 Z1586 91),Z2459,Z3322⟩,⟨Z901,(R u100 Z1851 100),(R u100 Z2689 100),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z1905,(R u120 Z2792 120)⟩,⟨⟨Z374,Z3951,Z374,Z374⟩,Z1199,Z2112,(R u57 Z2951 57)⟩,⟨⟨(R Z612 u92 92),Z4048,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1500,Z2375,Z3234⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1646,Z2565,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R u101 Z1940 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z446 65),Z3972,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1228 120),Z2207,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z656,Z4083,Z656,Z656⟩,Z1532,Z2399,Z3270⟩,⟨Z807,(R u101 (R u65 Z1703 65) 101),Z2627,Z3615⟩⟩,⟨⟨⟨Z184,Z3903,Z184,Z184⟩,(R u85 Z1073 85),(R u101 Z1998 101),(R u120 Z2905 120)⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,(R Z1339 u122 122),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨Z709,(R Z4115 u42 42),Z709,Z709⟩,Z1553,Z2427,(R u120 Z3301 120)⟩,⟨Z824,(R u100 Z1797 100),Z2677,Z3694⟩⟩,⟨⟨⟨Z308,Z3931,Z308,Z308⟩,Z1129,(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4028,Z547,Z547⟩,(R u28 Z1409 28),Z2349,Z3182⟩,⟨⟨Z754,Z4133,Z754,Z754⟩,(R u91 Z1591 91),Z2464,Z3331⟩,⟨Z920,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z985 u81 81),(R u37 Z1909 37),Z2796⟩,⟨⟨Z399,Z3955,Z399,Z399⟩,(R u120 Z1215 120),(R (R Z2164 u108 108) u122 122),(R u57 Z3000 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4068 u42 42),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1512,Z2382,Z3241⟩,⟨⟨Z789,Z4159,Z789,Z789⟩,(R Z1654 u92 92),Z2586,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),Z2858⟩,⟨⟨Z470,Z3976,Z470,Z470⟩,(R u121 Z1271 121),(R Z2218 u108 108),Z3052⟩,⟨⟨(R Z668 u69 69),Z4087,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2412,Z3277⟩,⟨Z811,(R (R Z1734 u36 36) u42 42),Z2642,Z3641⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3913,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u21 Z1083 21),Z2020,(R u120 Z2909 120)⟩,⟨⟨(R Z510 u66 66),Z4011,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u91 Z1386 91),(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨⟨Z719,(R Z4119 u42 42),Z719,Z719⟩,Z1569,Z2431,(R u120 Z3305 120)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R u100 Z2681 100),Z3721⟩⟩,⟨⟨⟨Z333,Z3935,Z333,Z333⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u121 Z2937 121)⟩,⟨⟨(R u91 Z554 91),Z4033,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u28 Z1413 28),Z2361,Z3199⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,(R u91 Z1597 91),(R Z2482 u108 108),Z3399⟩,⟨(R (R Z930 u66 66) u81 81),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1000 28),(R u37 Z1915 37),Z2823⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,Z1219,(R (R Z2169 u108 108) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1516,Z2387,Z3260⟩,⟨⟨Z793,Z4166,Z793,Z793⟩,(R Z1658 u92 92),(R Z2592 u122 122),Z3546⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,(R Z1041 u92 92),(R u37 Z1970 37),(R u120 Z2893 120)⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,(R u28 Z1289 28),Z2222,Z3073⟩,⟨⟨Z674,Z4094,Z674,Z674⟩,Z1542,Z2416,(R u120 Z3292 120)⟩,⟨Z816,Z1755,Z2646,Z3661⟩⟩,⟨⟨⟨Z262,Z3920,Z262,Z262⟩,(R u85 Z1104 85),(R u120 (R u100 Z2043 100) 120),(R u57 Z2917 57)⟩,⟨⟨Z521,Z4019,Z521,Z521⟩,(R (R u91 Z1390 91) u92 92),Z2325,(R u121 Z3144 121)⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,Z1582,Z2435,Z3309⟩,⟨Z883,Z1817,(R u120 (R u100 Z2685 100) 120),Z3739⟩⟩,⟨⟨⟨Z344,Z3940,Z344,Z344⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨(R u91 Z558 91),(R Z4039 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u21 Z1449 21),Z2367,(R Z3206 u122 122)⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1606,(R Z2486 u108 108),Z3439⟩,⟨Z936,(R u101 Z1891 101),Z2753,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R u101 Z1898 101),(R Z2777 u56 56)⟩,⟨⟨(R Z350 u69 69),Z3947,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1182,(R u121 Z2102 121),(R u57 Z2947 57)⟩,⟨⟨Z592,Z4044,Z592,Z592⟩,(R u85 Z1487 85),Z2372,Z3231⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,Z1640,Z2541,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1019,(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z440 65),Z3968,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),Z2193,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z650,Z4078,Z650,Z650⟩,Z1527,Z2394,Z3265⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),Z2616,Z3608⟩⟩,⟨⟨⟨Z175,Z3898,Z175,Z175⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u120 Z2900 120)⟩,⟨⟨Z495,(R Z3995 u42 42),Z495,Z495⟩,(R (R Z1336 u92 92) u122 122),Z2276,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,Z1547,Z2424,(R u120 Z3298 120)⟩,⟨Z821,(R Z1787 u36 36),Z2662,Z3670⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3927,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u85 Z1111 85),(R u100 Z2048 100),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z544 91),Z4025,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u28 Z1406 28),Z2343,Z3179⟩,⟨⟨Z749,Z4130,Z749,Z749⟩,Z1587,Z2460,Z3327⟩,⟨Z902,(R u100 Z1854 100),(R u120 (R u100 Z2690 100) 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z979 91),(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨Z377,Z3952,Z377,Z377⟩,(R Z1204 u56 56),Z2150,(R u57 Z2953 57)⟩,⟨⟨(R Z613 u108 108),Z4049,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1504,Z2376,Z3235⟩,⟨⟨Z785,Z4156,Z785,Z785⟩,Z1647,Z2567,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1028,(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z447 65),Z3973,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2213,(R u121 Z3039 121)⟩,⟨⟨Z660,Z4084,Z660,Z660⟩,Z1533,Z2401,Z3271⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),Z2630,Z3619⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3905,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),(R u120 Z2906 120)⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨Z710,(R Z4116 u42 42),Z710,Z710⟩,Z1557,Z2428,Z3302⟩,⟨Z825,(R u100 Z1798 100),(R u120 Z2678 120),Z3716⟩⟩,⟨⟨⟨Z309,Z3932,Z309,Z309⟩,(R u21 Z1140 21),Z2052,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z548 91),Z4029,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u28 Z1410 28),Z2356,Z3183⟩,⟨⟨Z757,Z4134,Z757,Z757⟩,(R u91 Z1592 91),Z2465,Z3339⟩,⟨Z922,(R u100 Z1867 100),(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩⟩,⟨⟨⟨⟨Z61,Z3859,Z61,Z61⟩,Z989,(R u37 Z1910 37),Z2797⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,Z1216,(R (R Z2166 u108 108) u122 122),(R u57 Z3001 57)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4069,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1513,Z2383,Z3247⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,(R Z1655 u92 92),(R Z2588 u122 122),Z3524⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z1038,(R u37 Z1961 37),(R u120 Z2886 120)⟩,⟨⟨Z471,Z3978,Z471,Z471⟩,(R u121 (R u91 Z1274 91) 121),(R Z2219 u108 108),(R u28 Z3067 28)⟩,⟨⟨(R Z669 u69 69),Z4089,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2413,Z3280⟩,⟨Z812,(R u100 Z1749 100),Z2643,Z3642⟩⟩,⟨⟨⟨Z247,Z3915,Z247,Z247⟩,(R u21 Z1085 21),Z2026,(R u120 Z2910 120)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R u91 Z1387 91),(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨⟨Z720,(R Z4121 u42 42),Z720,Z720⟩,Z1573,Z2432,Z3306⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2682,Z3722⟩⟩,⟨⟨⟨Z334,Z3937,Z334,Z334⟩,(R u85 Z1157 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2938 121)⟩,⟨⟨(R u91 Z555 91),Z4035,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u28 Z1414 28),Z2362,Z3200⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,(R u91 Z1598 91),(R Z2483 u108 108),Z3415⟩,⟨(R (R Z932 u66 66) u81 81),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1007 28),(R u101 Z1932 101),Z2824⟩,⟨⟨Z404,Z3963,Z404,Z404⟩,Z1220,Z2170,(R u57 Z3013 57)⟩,⟨⟨(R Z643 u5 5),Z4073,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1518,Z2388,Z3261⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1659,(R Z2593 u122 122),Z3564⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,(R u21 Z1045 21),(R u37 Z1972 37),(R u120 Z2894 120)⟩,⟨⟨Z488,Z3983,Z488,Z488⟩,(R u28 Z1302 28),Z2229,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,Z1543,Z2417,Z3293⟩,⟨Z817,(R Z1763 u66 66),Z2647,Z3663⟩⟩,⟨⟨⟨Z287,Z3922,Z287,Z287⟩,(R u85 Z1106 85),(R u100 Z2044 100),(R u57 Z2919 57)⟩,⟨⟨Z539,Z4020,Z539,Z539⟩,(R (R u91 Z1391 91) u92 92),Z2329,Z3155⟩,⟨⟨Z724,Z4125,Z724,Z724⟩,Z1583,Z2456,(R u120 Z3310 120)⟩,⟨Z896,(R u100 Z1845 100),(R u120 Z2686 120),Z3756⟩⟩,⟨⟨⟨Z345,Z3941,Z345,Z345⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z560,Z4040,Z560,Z560⟩,(R u85 Z1475 85),Z2368,(R Z3207 u122 122)⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1630,(R Z2487 u108 108),Z3446⟩,⟨Z943,(R u101 Z1892 101),Z2770,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z970 91),(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨⟨(R Z352 u69 69),Z3948,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R u121 Z2106 121),(R u57 Z2948 57)⟩,⟨⟨Z596,Z4045,Z596,Z596⟩,(R u85 Z1488 85),Z2373,Z3232⟩,⟨⟨Z781,Z4151,Z781,Z781⟩,Z1641,Z2562,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z441 65),(R Z3970 u42 42),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1226 120),Z2194,(R u121 Z3036 121)⟩,⟨⟨Z651,(R Z4081 u42 42),Z651,Z651⟩,Z1529,Z2395,Z3267⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),Z2618,Z3611⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3900,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u120 Z2901 120)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2278 37),Z3105⟩,⟨⟨Z697,Z4102,Z697,Z697⟩,Z1550,Z2425,(R u120 Z3299 120)⟩,⟨Z822,(R Z1788 u36 36),(R u120 Z2674 120),Z3689⟩⟩,⟨⟨⟨Z300,(R Z3929 u42 42),Z300,Z300⟩,(R u85 Z1112 85),(R u120 (R u100 Z2049 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z545,Z4026,Z545,Z545⟩,(R u28 Z1407 28),Z2344,Z3180⟩,⟨⟨Z751,Z4131,Z751,Z751⟩,Z1588,Z2461,Z3328⟩,⟨Z903,(R u100 Z1857 100),(R u120 (R u100 Z2692 100) 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3835,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u91 Z980 91),(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨Z395,Z3953,Z395,Z395⟩,Z1213,Z2152,(R u57 Z2955 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4065,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1507,Z2377,Z3236⟩,⟨⟨Z786,Z4157,Z786,Z786⟩,Z1648,Z2577,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,Z1958,Z2849⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,(R u121 (R u91 Z1265 91) 121),Z2214,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z665 u69 69),Z4085,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2409,Z3274⟩,⟨Z809,Z1712,Z2636,Z3620⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3907 u42 42),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1076,Z2009,(R u120 Z2907 120)⟩,⟨⟨(R Z506 u66 66),Z4005,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u91 Z1384 91),(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨⟨Z713,(R Z4117 u42 42),Z713,Z713⟩,Z1562,Z2429,Z3303⟩,⟨Z827,(R u100 Z1799 100),(R u120 (R u100 Z2679 100) 120),Z3718⟩⟩,⟨⟨⟨Z331,Z3933,Z331,Z331⟩,(R u21 Z1142 21),(R u120 Z2053 120),(R u121 Z2935 121)⟩,⟨⟨(R u91 Z550 91),Z4031,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u28 Z1411 28),Z2358,Z3184⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1595,Z2476,Z3341⟩,⟨Z924,(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3778⟩⟩⟩,⟨⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R u28 Z991 28),(R u37 Z1911 37),Z2804⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u120 Z1217 120),(R (R Z2167 u108 108) u122 122),(R u57 Z3002 57)⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1514,Z2385,Z3258⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,Z1656,(R Z2589 u122 122),Z3525⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R Z1039 u92 92),(R u37 Z1962 37),(R u120 Z2888 120)⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R u121 (R u91 Z1277 91) 121),(R Z2220 u108 108),(R u28 Z3070 28)⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2414,Z3283⟩,⟨Z813,(R u100 Z1750 100),Z2644,Z3645⟩⟩,⟨⟨⟨Z258,Z3918,Z258,Z258⟩,Z1102,(R (R Z2034 u36 36) u56 56),(R u120 Z2911 120)⟩,⟨⟨Z516,Z4015,Z516,Z516⟩,(R (R u91 Z1388 91) u92 92),(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨Z721,(R Z4122 u42 42),Z721,Z721⟩,(R Z1574 u27 27),Z2433,(R u120 Z3307 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1810,(R u100 Z2683 100),Z3724⟩⟩,⟨⟨⟨Z335,Z3938,Z335,Z335⟩,(R u85 Z1159 85),(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,(R u28 (R Z1415 u27 27) 28),Z2365,Z3204⟩,⟨⟨Z773,Z4140,Z773,Z773⟩,Z1599,(R Z2484 u108 108),Z3432⟩,⟨(R (R Z933 u66 66) u81 81),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1012,(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨⟨Z405,Z3964,Z405,Z405⟩,(R u120 Z1221 120),Z2179,(R u121 Z3026 121)⟩,⟨⟨Z645,Z4074,Z645,Z645⟩,Z1519,Z2389,Z3262⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2594,Z3570⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u120 Z2895 120)⟩,⟨⟨Z489,Z3987,Z489,Z489⟩,Z1313,Z2230,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z687,Z4098,Z687,Z687⟩,Z1544,Z2418,Z3294⟩,⟨Z818,Z1765,Z2649,Z3665⟩⟩,⟨⟨⟨Z288,Z3923,Z288,Z288⟩,(R u85 Z1107 85),(R u120 Z2045 120),(R u57 Z2921 57)⟩,⟨⟨(R u91 Z541 91),Z4021,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u91 Z1392 91) u92 92),Z2332,Z3158⟩,⟨⟨Z738,Z4126,Z738,Z738⟩,(R u91 Z1584 91),Z2457,Z3313⟩,⟨Z898,(R u100 Z1847 100),(R u100 Z2687 100),Z3758⟩⟩,⟨⟨⟨Z346,Z3943,Z346,Z346⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,(R u85 Z1478 85),Z2369,(R Z3209 u122 122)⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1634,(R u57 Z2490 57),Z3451⟩,⟨(R Z957 u27 27),(R u101 Z1894 101),Z2771,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
