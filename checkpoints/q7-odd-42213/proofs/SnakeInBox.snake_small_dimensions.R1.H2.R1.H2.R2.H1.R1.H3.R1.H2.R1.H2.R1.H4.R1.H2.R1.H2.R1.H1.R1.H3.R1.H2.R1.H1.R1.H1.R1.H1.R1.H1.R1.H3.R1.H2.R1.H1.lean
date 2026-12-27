import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 56627600613383) (lf 16644595832) (lf 56627600613383) (lf 56627600613383)) (lf 1614019) (lf 66528037642341)) (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 7315529805) (lf 62129856700463)) (node (node (lf 204807) (lf 98966247473176) (lf 204807) (lf 204807)) (lf 3557187603) (lf 6241689621) (lf 1153058409375531192)) (node (node (lf 35736342749213) (lf 1925155) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 1144037465621381278) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6912811079) (lf 136905372803303)) (node (node (lf 112710479126669) (lf 3211625) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 6376005711) (lf 8855513644349823500462)) (node (node (lf 119309428007049) (lf 10940022812) (lf 119309428007049) (lf 119309428007049)) (lf 104465954168998) (lf 136354006106264) (lf 69826438225983)) (node (node (lf 53330676293649) (lf 123156577386536) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 123709890896033) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3539273) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 16107044971) (lf 101716705222821) (lf 101716705222821)) (lf 12101532530700077023300) (lf 9150666052579048063176)) (node (node (lf 18143082831881) (lf 3391859) (lf 18143082831881) (lf 18143082831881)) (lf 35737416605737) (lf 8781650092566125265038) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 92369580261406) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 139103322218715) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751483038) (lf 13134568226422340206660) (lf 3375389))) (node (node (node (lf 22541666164741) (lf 3539285) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 647245) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 3473791) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 123709085573321) (lf 203417839222834)) (node (node (lf 8117414157133615939732) (lf 11275624488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 55528894308389) (lf 13087801408) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744817) (lf 130857454854342) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 125357748158536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6778593349) (lf 66527500738601)) (node (node (lf 110512261177481) (lf 3342691) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 253959) (lf 109961363914776) (lf 253959) (lf 253959)) (lf 29140480991253) (lf 22817570836) (lf 13946306040904549089338)) (node (node (lf 35736342749201) (lf 16107462768) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211759) (lf 70925010313297) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 26940786647049) (lf 15301697636) (lf 26940786647049) (lf 26940786647049)) (lf 12027736546106405347334) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 5302181903) (lf 62129856946257)) (node (node (lf 972878684850651272) (lf 105563585773596) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107974297) (lf 12765696389844770185242) (lf 14093889002892771967038)) (node (node (lf 88521357631633) (lf 15771959336) (lf 88521357631633) (lf 88521357631633)) (lf 106115691307167) (lf 8302034753247350751392) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 2064491) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077006856) (lf 9150666052578913616040)) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 120409073901723) (lf 13087522846) (lf 120409073901723) (lf 120409073901723)) (lf 9150418326558640242840) (lf 123709890863261) (lf 70926621089889)) (node (node (lf 123708011454609) (lf 105565330604086) (lf 123708011454609) (lf 123708011454609)) (lf 70922862583869) (lf 1062977070777794724) (lf 3178785))) (node (node (node (lf 40134926016521) (lf 3473751) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 1695949) (lf 139104396091565)) (node (node (lf 1946329093) (lf 85771570872336) (lf 1946329093) (lf 1946329093)) (lf 106114751733905) (lf 123709085573265) (lf 2072805)) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 6375989279) (lf 141304224751841)) (node (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 141300197728441) (lf 130857387475110) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 131954818023496) (lf 100616656707719) (lf 100616656707719)) (lf 11953940561512800755716) (lf 62129453998121)) (node (node (lf 15944059559941) (lf 3506533) (lf 15944059559941) (lf 15944059559941)) (lf 1433647) (lf 15906513101) (lf 132507192058063)) (node (node (lf 1253401) (lf 10201423896) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 22952001606) (lf 16980484317)) (node (node (lf 35736342732825) (lf 2064547) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 12987084341976450695200) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 16913301604) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 927851487757353094) (lf 132506789388457)) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 14966989007) (lf 62129454063665)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184567) (lf 122060556427418) (lf 140754603065566)) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866551) (lf 9445746396616225063072) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 16913399920) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119311039013001) (lf 1007723)) (node (node (lf 172051) (lf 3277179) (lf 172051) (lf 172051)) (lf 62126769446929) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 85837127537679366701088780) (lf 126454441230366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8254890043) (lf 1826911) (lf 14167680482237615964224)) (node (node (lf 417827) (lf 125356540198966) (lf 417827) (lf 417827)) (lf 11806492703664705601568) (lf 13208364209916567371846) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 99516071190675) (lf 125353990062096) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 132506252353741) (lf 8590925928)) (node (node (lf 122606218076303) (lf 13422362659) (lf 122606218076303) (lf 122606218076303)) (lf 106115557138605) (lf 140202833862863) (lf 141304224555201)) (node (node (lf 6641602578041397330052) (lf 16913006656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197695665) (lf 57731273498697) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3326271) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 125359358771296) (lf 127005875364007) (lf 127005875364007)) (lf 918844288368394372) (lf 108807751488355205353373736)) (node (node (lf 9887797112474236461060) (lf 3424615) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 15906480269) (lf 132507191861423)) (node (node (lf 119307817394325) (lf 16912678936) (lf 119307817394325) (lf 119307817394325)) (lf 4228309031) (lf 136903761928345) (lf 1153060608667254972)) (node (node (lf 53330676293661) (lf 100066832859176) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672815) (lf 141302345490641) (lf 3522821))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 131956831289446) (lf 97318121824393) (lf 97318121824393)) (lf 40136939708425) (lf 136905372803273)) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 16040714439) (lf 111225898279995991998988336)) (node (node (lf 87421711769747) (lf 16912711708) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 6510321741) (lf 140203706269886)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 59930162520101) (lf 3522841))) (node (node (node (lf 40134925950983) (lf 3391829) (lf 40134925950983) (lf 40134925950983)) (node (lf 1433773) (lf 17047715966) (lf 1433773) (lf 1433773)) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 62127843385361) (lf 9445818463007429755056)) (node (node (lf 121506572230805) (lf 136350046027806) (lf 121506572230805) (lf 121506572230805)) (lf 12819325083) (lf 6510338127) (lf 141304359002305)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 106115691421873) (lf 131407277777095) (lf 3227943))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (lf 90673421238059478307602444) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 810731505810817156) (lf 86871619387416) (lf 810731505810817156) (lf 810731505810817156)) (lf 8855301943827497287824) (lf 132505178546321) (lf 17249018073)) (node (node (lf 999903581619609742) (lf 15301640227) (lf 999903581619609742) (lf 999903581619609742)) (lf 139101174472861) (lf 140202699514015) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 15302418532) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 62129454243881) (lf 3522863))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3506485) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 56628540203047) (lf 2064579) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 62129454227529)) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 5436448781) (lf 69826438291535)) (node (node (lf 450585) (lf 100065759117336) (lf 450585) (lf 450585)) (lf 3959873587) (lf 22817767492) (lf 8523833435)) (node (node (lf 53328528793629) (lf 1335403) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244535) (lf 1144036915530023070) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 16913268832) (lf 1384489) (lf 1384489)) (lf 4899528711) (lf 132506789404873)) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 828750302635262088) (lf 92369446043676) (lf 828750302635262088) (lf 828750302635262088)) (lf 12752191671) (lf 1794139) (lf 14093889002893577404510)) (node (node (lf 87045020344130017658339344) (lf 125355600674856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 141302345441489) (lf 3293449))) (node (node (node (lf 122887) (lf 3162443) (lf 122887) (lf 122887)) (node (lf 101716705222793) (lf 16108052592) (lf 101716705222793) (lf 101716705222793)) (lf 12101424440460528091144) (lf 9150666052579048063144)) (node (node (lf 26939175837705) (lf 3424627) (lf 26939175837705) (lf 26939175837705)) (lf 26941055115281) (lf 1712209) (lf 132507192074449)) (node (node (lf 120409073885339) (lf 98966650126366) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 123709890977949) (lf 70927023743073)) (node (node (lf 106113677861009) (lf 136351522422836) (lf 106113677861009) (lf 106113677861009)) (lf 1581121) (lf 13134568226422340206628) (lf 3440925))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 745549) (lf 132507057823949)) (node (node (lf 1677893637) (lf 3506559) (lf 1677893637) (lf 1677893637)) (lf 106114751766673) (lf 132505178595529) (lf 2072825)) (node (node (lf 8117414157133615939724) (lf 12080021539) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977629) (lf 8523604059) (lf 141304358904001)) (node (node (lf 55528088969221) (lf 109964048269376) (lf 55528088969221) (lf 55528088969221)) (lf 141300197744801) (lf 130857454854310) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4899512325) (lf 57731139051561)) (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 100344827939109294114897932) (lf 110621361578709332567638062)) (node (node (lf 450591) (lf 123155503644696) (lf 450591) (lf 450591)) (lf 33538661720085) (lf 186923151294484) (lf 17249050861)) (node (node (lf 53328528793617) (lf 16643981347) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211743) (lf 53332555735073) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 10920688686960707141640) (lf 15772450916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 7449862223) (lf 62129856946225)) (node (node (lf 972878685320454280) (lf 109961632350236) (lf 972878685320454280) (lf 972878685320454280)) (lf 136901614297269) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 9445746397716005191840) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 2064619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119311039013063) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 53331750412305) (lf 132507057856689)) (node (node (lf 981886983818403986) (lf 109961766567966) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405299277976) (lf 139103322218653) (lf 70926621089857)) (node (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (lf 70922862567457) (lf 1892455) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 1679555) (lf 139104127590605)) (node (node (lf 3557007381) (lf 86871082516496) (lf 3557007381) (lf 3557007381)) (lf 132504104607913) (lf 123709085556937) (lf 2072757)) (node (node (lf 2214846491) (lf 12885426211) (lf 2214846491) (lf 2214846491)) (lf 106115557187741) (lf 8523603999) (lf 141304224751809)) (node (node (lf 88255274378863047984037892) (lf 15772155968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728433) (lf 1908841) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (lf 125907840344261) (lf 66527500509225)) (node (node (lf 24740957921293) (lf 3539301) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 14832738501) (lf 132507192058031)) (node (node (lf 2214797321) (lf 15771828248) (lf 2214797321) (lf 2214797321)) (lf 11363464594523139899412) (lf 136904298930377) (lf 16980484285)) (node (node (lf 53328528777241) (lf 17046683683) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 12987084341976450596896) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 139653278580836) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1035941177349128326) (lf 136904835899593)) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 16040730831) (lf 111225898279995991999184976)) (node (node (lf 50029859676187) (lf 15771861020) (lf 50029859676187) (lf 50029859676187)) (lf 101717107875993) (lf 1810525) (lf 140754603065534)) (node (node (lf 123705863954585) (lf 100067638165556) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 6913040483) (lf 3424537))) (node (node (node (lf 891803995215036551) (lf 3244369) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 385069) (lf 139654083887216) (lf 385069) (lf 385069)) (lf 128107132035209) (lf 1941739)) (node (node (lf 10403094675) (lf 3309947) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 53331750395921) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 10604077086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8254906427) (lf 6510338139) (lf 141304359002361)) (node (node (lf 811043) (lf 126456051843126) (lf 811043) (lf 811043)) (lf 96718788228421268288176160) (lf 13208364209916567371814) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3178845) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 136349106503696) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320616) (lf 123709085556881) (lf 1048697)) (node (node (lf 855771900802187406) (lf 13423108168) (lf 855771900802187406) (lf 855771900802187406)) (lf 139101174472885) (lf 123710025097375) (lf 141303956250849)) (node (node (lf 8412526037914533249156) (lf 139650862661696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197695649) (lf 57731273498665) (lf 3326251)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 126458870415456) (lf 127005875298439) (lf 127005875298439)) (lf 1026932878448541828) (lf 132506789404901)) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 8707854109071898083468) (lf 140203773452495)) (node (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973036711974) (lf 136354476007624) (lf 2089087)) (node (node (lf 35736342700049) (lf 105564391079976) (lf 35736342700049) (lf 35736342700049)) (lf 96111964126363120197550110) (lf 123710025113761) (lf 3547567))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 136354877866086) (lf 128104984289447) (lf 128104984289447)) (lf 57729796874311) (lf 136905372803241)) (node (node (lf 927837190414786694) (lf 3506545) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 13893165199) (lf 111225898279995991730552880)) (node (node (lf 102815008792731) (lf 139648446742556) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 6510321693) (lf 2105473)) (node (node (lf 88521223381137) (lf 125356405981236) (lf 88521223381137) (lf 88521223381137)) (lf 140200551768223) (lf 55531981545509) (lf 3244315))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 13745036271621) (lf 13745036271621)) (lf 1417379) (lf 8560262138234951729288) (lf 62129722662957)) (node (node (lf 3556941843) (lf 3383707) (lf 3556941843) (lf 3556941843)) (lf 132504104607919) (lf 62128917192721) (lf 1007715)) (node (node (lf 103914386186381) (lf 16912728094) (lf 103914386186381) (lf 103914386186381)) (lf 104466222637210) (lf 8523620447) (lf 141304358969585)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 131407277777063) (lf 3309863))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 1679437) (lf 62129856897071)) (node (node (lf 810733704834072708) (lf 10200834072) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827363070096) (lf 132506252353681) (lf 17249018041)) (node (node (lf 999903581552459918) (lf 15302156388) (lf 999903581552459918) (lf 999903581552459918)) (lf 139100905906333) (lf 1144037465621479630) (lf 9482770506746634698944)) (node (node (lf 56628003282983) (lf 15436636262) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 66527500755017) (lf 3375413))))) (node (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 17047249022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 62129454227497)) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 6241755205) (lf 69826438291503)) (node (node (lf 253971) (lf 105563317338136) (lf 253971) (lf 253971)) (lf 1482805) (lf 186923151294484) (lf 8523833403)) (node (node (lf 35736342749209) (lf 1925283) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 1843297) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 139653010145376) (lf 22542605918217) (lf 22542605918217)) (lf 6912860231) (lf 132506789404841)) (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 6375989319) (lf 9372022478413690945710)) (node (node (lf 972865490711117960) (lf 98966515908636) (lf 972865490711117960) (lf 972865490711117960)) (lf 12349530278) (lf 6376104027) (lf 14093889002893577404478)) (node (node (lf 87046200935750735069642768) (lf 126455112319016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372703) (lf 141302345375905) (lf 3326217))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 128105521160329) (lf 16643981419) (lf 128105521160329) (lf 128105521160329)) (lf 12101532526851584983048) (lf 8855486620552901755048)) (node (node (lf 44531361882121) (lf 3539315) (lf 44531361882121) (lf 44531361882121)) (lf 62125695672361) (lf 53331750412361) (lf 141303419363537)) (node (node (lf 102815008776339) (lf 100066161770526) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 139103053766813) (lf 70927023743041)) (node (node (lf 123705863905425) (lf 16912908340) (lf 123705863905425) (lf 123705863905425)) (lf 35738356260913) (lf 13134550210374361710628) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 745551) (lf 132507057823917)) (node (node (lf 3556974613) (lf 3539327) (lf 3556974613) (lf 3556974613)) (lf 132504104607917) (lf 114912858284177) (lf 2040037)) (node (node (lf 8117414155484147122316) (lf 12080930868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33538661785629) (lf 6376087583) (lf 141304358772929)) (node (node (lf 55528894341157) (lf 123158187999296) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171377) (lf 1071984270166769830) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 13422649416) (lf 100617059377319) (lf 100617059377319)) (lf 6778626117) (lf 66528037642313)) (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218125) (lf 14027432133) (lf 110621361574202983892762670)) (node (node (lf 450567) (lf 125354526933016) (lf 450567) (lf 450567)) (lf 1387141674136125476) (lf 186923151294484) (lf 17249050845)) (node (node (lf 53330676293663) (lf 16644333688) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 12987084341976450695248) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929636) (lf 131956697071716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127007083520135) (lf 136905372803301)) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 100949364644900102929432590) (lf 62129856913489)) (node (node (lf 7969822190145161560200) (lf 123155772080156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 14832853147) (lf 141304358887615)) (node (node (lf 123705863954589) (lf 136350717116456) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 9445746397716005126304) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 17047576702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906183) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 53331750395977) (lf 141303419117745)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 139103053652125) (lf 70926620958785)) (node (node (lf 303139) (lf 109963377180726) (lf 303139) (lf 303139)) (lf 11806208975238779502624) (lf 61029808365639) (lf 3244321))) (node (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 1794253) (lf 139104127590573)) (node (node (lf 3556941829) (lf 92368640737296) (lf 3556941829) (lf 3556941829)) (lf 132503030800529) (lf 132505178579145) (lf 1876149)) (node (node (lf 86441664369572614550798350) (lf 12886237248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472891) (lf 140202833862875) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 131954281152576) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728417) (lf 62129454243941) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 16913072200) (lf 127004935774343) (lf 127004935774343)) (lf 112713432342661) (lf 108807751456828358694338600)) (node (node (lf 42333143965709) (lf 3359079) (lf 42333143965709) (lf 42333143965709)) (lf 4228259887) (lf 15906480325) (lf 140203907735759)) (node (node (lf 1261025489527668744) (lf 131951596797976) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136010772) (lf 123709622395033) (lf 16980353213)) (node (node (lf 35736342732817) (lf 17046986878) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705591) (lf 12987084341976316379168) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 15435915366) (lf 97318121824421) (lf 97318121824421)) (lf 1646665) (lf 136904835899561)) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 14027448463) (lf 111225898279995991999184944)) (node (node (lf 10404368998033204142098) (lf 131951865233436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 6510321755) (lf 140754602934462)) (node (node (lf 106113677910161) (lf 105565196386356) (lf 106113677910161) (lf 106113677910161)) (lf 105015642808479) (lf 13060772241828668530722) (lf 3473689))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 876591) (lf 16913465464) (lf 876591) (lf 876591)) (lf 8560262142083443769540) (lf 1958123)) (node (node (lf 10335977619) (lf 3342715) (lf 10335977619) (lf 10335977619)) (lf 97318524493969) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 85837127663781805736230924) (lf 15771877406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 141304359002353)) (node (node (lf 1351843) (lf 12214689846) (lf 1351843) (lf 1351843)) (lf 11806492703664705503264) (lf 13208337187768711561254) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3293533) (lf 110510650499207) (lf 110510650499207)) (lf 4094009357) (lf 1925327) (lf 1957999)) (node (node (lf 99516339658901) (lf 16912613392) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 132506252353737) (lf 991336)) (node (node (lf 999887088878043278) (lf 15033172003) (lf 999887088878043278) (lf 999887088878043278)) (lf 106115557073053) (lf 140202833862815) (lf 141303956250817)) (node (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7121298999747529801888) (lf 66528037642343) (lf 3457325)))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 15772418144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 136904835916005)) (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 1695823) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 86871887822876) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 123159866572952) (lf 70927023726687)) (node (node (lf 53328528744465) (lf 13087604776) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405495) (lf 141302345474265) (lf 3383707))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 101716168335497) (lf 16913317990) (lf 101716168335497) (lf 101716168335497)) (lf 44535120453641) (lf 132506789159081)) (node (node (lf 927837191354310790) (lf 3539313) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622097) (lf 16040845519) (lf 111225898279994892218925104)) (node (node (lf 120407194837147) (lf 10603487262) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 6241755165) (lf 70927023808625)) (node (node (lf 106113677893785) (lf 126455917625396) (lf 106113677893785) (lf 106113677893785)) (lf 7084410014100092207262) (lf 57731139018789) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 3473749) (lf 22541129293829) (lf 22541129293829)) (lf 1532077) (lf 8560262142083443769480) (lf 13429734148749316948012)) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 101553310987325458780586000) (lf 1007667)) (node (node (lf 121506840682637) (lf 139648580960286) (lf 121506840682637) (lf 121506840682637)) (lf 1548349) (lf 6510338079) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 16912924726) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389105) (lf 128108608413863) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 5436448837) (lf 69826572574799)) (node (node (lf 204819) (lf 10939990040) (lf 204819) (lf 204819)) (lf 3691421747) (lf 8265082710607389065360) (lf 16712016057)) (node (node (lf 1318945) (lf 15435874339) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 1008928926708908190) (lf 9482770504547611443392)) (node (node (lf 30239321546759) (lf 1925315) (lf 30239321546759) (lf 30239321546759)) (lf 9445602264933327044768) (lf 66527500754985) (lf 3391797))))) (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5167980613) (lf 66527500738633)) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 7315497029) (lf 69826438094895)) (node (node (lf 450579) (lf 13087473688) (lf 450579) (lf 450579)) (lf 33538661834789) (lf 22817767444) (lf 8255135803)) (node (node (lf 53328528793625) (lf 16107044899) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 70925010329693) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (lf 6912794631) (lf 136904835915977)) (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 7449731143) (lf 1974385)) (node (node (lf 972878685320454292) (lf 100066027552796) (lf 972878685320454292) (lf 972878685320454292)) (lf 12752183462) (lf 8255152219) (lf 14093889002893577273406)) (node (node (lf 88521357631641) (lf 11275165736) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 9445746397716005191888) (lf 3178765))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 16644923512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077023240) (lf 9150666052579047833768)) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (lf 35737416605713) (lf 62127843434569) (lf 141303419363505)) (node (node (lf 120407194820755) (lf 105563719991326) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594024) (lf 139103322218701) (lf 70927023611969)) (node (node (lf 123708011454617) (lf 139650057355316) (lf 123708011454617) (lf 123708011454617)) (lf 35738356260897) (lf 13134568226422339960868) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 1486246157188972620) (lf 139104396091597)) (node (node (lf 29139004465157) (lf 3211649) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 132506252353743) (lf 2039989)) (node (node (lf 8117414157133615890572) (lf 12214255651) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11658630518499585654812) (lf 8523604047) (lf 141304224751857)) (node (node (lf 55528357404677) (lf 125357211287616) (lf 55528357404677) (lf 55528357404677)) (lf 106115557171361) (lf 127558852591782) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 15772221512) (lf 127005338443943) (lf 127005338443943)) (lf 6778560517) (lf 66528037642281)) (node (node (lf 7379454313395251101828) (lf 3457381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 14832771277) (lf 140203907735783)) (node (node (lf 10256632915856673882118) (lf 126454038577176) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 1387141674136125460) (lf 778311) (lf 17249050813)) (node (node (lf 18143888220177) (lf 2064419) (lf 18143888220177) (lf 18143888220177)) (lf 35738356146207) (lf 12986944728738600452128) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 136354743648356) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127007486173319) (lf 132506789388489)) (node (node (lf 9961593097067841052678) (lf 3342703) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 16040583343) (lf 14027448519) (lf 62129856913457)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 14967070875) (lf 141304358756543)) (node (node (lf 88521357598865) (lf 16912810024) (lf 88521357598865) (lf 88521357598865)) (lf 105015911309471) (lf 9445746397715736690848) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 136355548954736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119310502125705) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 3244411) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 51129237069845) (lf 125354929586206) (lf 51129237069845) (lf 51129237069845)) (lf 4228358203) (lf 1135028616763637916) (lf 70926084087873)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (lf 11806492703664705601584) (lf 61029808136231) (lf 3326241))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 1925325) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 109960827043856) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 114912724066449) (lf 2039929)) (node (node (lf 105014032031887) (lf 1597603) (lf 105014032031887) (lf 105014032031887)) (lf 139100906021021) (lf 123710025195679) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 136352327729216) (lf 125906229469349) (lf 125906229469349)) (lf 106115288670369) (lf 66527500755045) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3309887) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360903) (lf 139651399532616) (lf 100617059360903) (lf 100617059360903)) (lf 125907571875973) (lf 108807751488355205487591464)) (node (node (lf 9887652997286160605188) (lf 3408231) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 7449485359) (lf 13758931085) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 136904298930329) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 98967321215016) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705567) (lf 141302345490649) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 15772467302) (lf 128104447402149) (lf 128104447402149)) (lf 57729259987013) (lf 128108474212521)) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 14966972615) (lf 111225344864161882050265136)) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614297241) (lf 6241869853) (lf 1153061708313116862)) (node (node (lf 123705863954577) (lf 109963242962996) (lf 123705863954577) (lf 123705863954577)) (lf 140200551833775) (lf 1876069) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3375445) (lf 22541666164743) (lf 22541666164743)) (node (lf 10994736881380318609442) (lf 139654620758136) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 53331750363153) (lf 9445818464106941382832)) (node (node (lf 86322065875085) (lf 131951999451166) (lf 86322065875085) (lf 86322065875085)) (lf 12819341499) (lf 53332690034719) (lf 141304359002337)) (node (node (lf 1368227) (lf 15772074038) (lf 1368227) (lf 1368227)) (lf 11806492703664571285536) (lf 13208364209916567142438) (lf 3211559))) (node (node (node (lf 92919001325703) (lf 3342685) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 1794243) (lf 69826572574823)) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827497320592) (lf 123709085524113) (lf 8590925928)) (node (node (lf 999903581619609754) (lf 15033720928) (lf 999903581619609754) (lf 999903581619609754)) (lf 139101174472877) (lf 140202699612319) (lf 141303956119745)) (node (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (lf 9445602264933595545776) (lf 62129454243913) (lf 3457327)))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 131956428636256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5302198343) (lf 128108608659625)) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 5436465223) (lf 131407143362735)) (node (node (lf 119309428007061) (lf 10469269532) (lf 119309428007061) (lf 119309428007061)) (lf 104465954168998) (lf 136354476007576) (lf 70927023595583)) (node (node (lf 53330676293657) (lf 109962437656616) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 141302345474257) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 139653412798566) (lf 128105521160359) (lf 128105521160359)) (lf 57729796874309) (lf 136904835670185)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 16040714383) (lf 132507192107241)) (node (node (lf 102814874558611) (lf 10940039198) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 12839366271999406604316) (lf 70927023808609)) (node (node (lf 123705863938201) (lf 15772057652) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751548590) (lf 59930162274341) (lf 3326235))) (node (node (node (lf 40133315338245) (lf 3490133) (lf 40133315338245) (lf 40133315338245)) (lf 1925293) (lf 8560262142083443753096) (lf 13429720636300764741676)) (node (node (lf 1946361877) (lf 3441023) (lf 1946361877) (lf 1946361877)) (lf 97318390276241) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 11274616867) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 69825498701903) (lf 141304358969537)) (node (node (lf 29139809902597) (lf 139650191573046) (lf 29139809902597) (lf 29139809902597)) (lf 141300197744825) (lf 131407143297191) (lf 3375401))) (node (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (lf 11879686285) (lf 6241787981) (lf 69826572574767)) (node (node (lf 253977) (lf 92369177608216) (lf 253977) (lf 253977)) (lf 3959857203) (lf 8855378520966094717072) (lf 141303956054201)) (node (node (lf 18144022470673) (lf 15436374118) (lf 18144022470673) (lf 18144022470673)) (lf 9298010295745849426076) (lf 1144037465621479582) (lf 9482761497348356702400)) (node (node (lf 56628540153895) (lf 16107724912) (lf 56628540153895) (lf 56628540153895)) (lf 9445602263833815416992) (lf 57731273269289) (lf 3424565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1442384c6510e11 0x15642884a5b8842 0x17d44ec4a5d884a 0x4340014a5f93a6) (w 0x232443f4a61820e 0x99a532c7b314c7 0x1162533c3a10756 0x20c00b4a698c56)) (q (w 0x235c4464a6b80f2 0xc3a537c8b314db 0x29ce17e8a7181ca 0x20dc53ac8db10c5) (w 0x29e646d880694ef 0x59624b849302c9 0x29ee39982ab064d 0xdbc1bd8267076e))) (q (q (w 0x7e418d4a7d8e32 0x1fbc0f582570732 0x1e1c3c187890fa2 0x1c923e8c0030f02) (w 0x236253fc7450cee 0xc741104a8191b6 0xd144cd4a83854e 0x19844dd4a8593de)) (q (w 0x2952543c9c1138a 0x2792544c6e70dd6 0x27c2545c76b0ed2 0x2a2e5458a230eee) (w 0x288c4f881b912b5 0x2a3e0d9812a951b 0x2a4619d83391335 0xe7e1cf83a904cd)))) (q (q (q (w 0x17421d4c1b10255 0x145c5034a938b66 0x14545094a958a32 0x242a54aca951442) (w 0x2a5448b89090a26 0x2a6637189c4952f 0x236c42b4a9b9386 0x27ba54fc863153b)) (q (w 0x2a8651089590372 0x207a551ca9f0a21 0xd0c5424aa591ae 0x1d7c3a989f0954f) (w 0x29643b589f29553 0xcfc4d6476b9552 0x2532542ca85154e 0x21ea553c1c70362))) (q (q (w 0x2ab646c8aab91b6 0x2a7c2844aaf8b26 0x1b82559c5111563 0x1ffa45fc79d117e) (w 0x1d644f747ff9192 0x2ad63b58a5514ae 0x2ade44d88b910d1 0x2ae618d8a790ff5)) (q (w 0xe9c55dc68f0e65 0x2afe31f8700957b 0x2162560c3b90645 0x2b1643e8ac391ae) (w 0x2722282c58f0a0a 0x2662563c99b0666 0x2b1e563832f067e 0x240c47f832d1209))))) (q (q (q (q (w 0x2aac4314ac7958e 0x1442564c58f1557 0x84c2f34acb9556 0x220e4428882959b) (w 0xf4c567c593104a 0x2b4e55287fc95a3 0x23fc4828341122d 0x232442d4a85950a)) (q (w 0x142e0aa850b0f86 0x27923e1cac50b1d 0x1c9a42dc9e30a2a 0x8540294ad5871a) (w 0x2b6646d881c95af 0x43a56dc5ef1431 0x69c0b9410f8f5a 0x20843ff83148f5b))) (q (q (w 0x18e438047ff879a 0x2b7e16e826695bb 0x24a6494833f1245 0x2b864a3833f1281) (w 0xc6a571c1a702e9 0x13d42d84ae5900e 0x2ba617e831095cf 0x2254575c8db1161)) (q (w 0x2a663738a9895db 0x265a577c6610e31 0x2a4654889b5067e 0x119c3f888791091) (w 0x1b8c4e14af184ae 0x12a42884af38dd6 0x198434b86d095eb 0x6c41d683fc95ef)))) (q (q (q (w 0x95c3c887f295f3 0xbf455c8ae88fe7 0x2bee108831e9573 0x1b7c2e24afd874a) (w 0x116c246845c95ff 0x2c0613d8266891b 0x5a581c8d70ff9 0x276a500c98d1402)) (q (w 0x1c62582c333068a 0x200a583c54d0cce 0xc44584c85f110a 0xbf4586c5091617) (w 0x223c45c885c961f 0x2c4e2e285091623 0x243258acac50b29 0xc7a58bc9150c02))) (q (q (w 0xec41334b19841a 0x2b6656c88d89637 0x143258ecad307ad 0x221442f450d962a) (w 0x6fc0d3894c90bf 0x7540eb824c963f 0x2c8e32b87189643 0x1c9a592c8db1129)) (q (w 0x6c40914b278e06 0x2cae33086d09653 0x95a596c745149d 0x14cc2d847f18fe2) (w 0x6cc2ba85ae965f 0x2bae57588d89663 0x93a296c52d0b55 0x1b3a599c62b042a)))))) (q (q (q (q (q (w 0x9ec17b4b35892a 0x2cde109832485ef 0x12dc295849308f1 0xbda59cc5af0b62) (w 0xc7c127824d076e 0x2cee31582f78426 0x174259ec1410a61 0x94259fc79d112a)) (q (w 0xbac1fe4b4185c2 0x19a417086d89687 0x24fc4a48016968b 0x94414386d09293) (w 0xbac1274b478c7a 0xde41ff4b498c7a 0x2c7418a4b4b837a 0x49258ec1e1059a))) (q (q (w 0x1540964b4d810e 0xe3418d4b4f82fa 0xa9c15083f496a3 0x3cc077801696a7) (w 0x2d5e46b87e096ab 0x2d6e1168b598ffa 0x7841668605061a 0x2d7e06b812896bb)) (q (w 0x29aa5b0c0f30259 0x29ae095812701de 0x2d8e3f188c91041 0x5cc25b852f0af5) (w 0x21ac2884b6582f2 0x219a3cbc80f0f2e 0x144446f8b679192 0x2dae1c983d496d3)))) (q (q (q (w 0x232441d4b6d831a 0x111c5b8c87f16df 0x23244054b738b26 0x1c9c18d880b91be) (w 0x2dde463878696eb 0x211a5bcc0030fde 0x2dde233800316ee 0x211a5bdc2fd0619)) (q (w 0x156c2884b7d918e 0x2e06371891896ff 0x2e0e42c88d71071 0xbf418d4b858882) (w 0x2e2605080ca970f 0xdbe1b7837b04cd 0x1e3a5c5c1e10b89 0x2164281478f8f22))) (q (q (w 0x220c2c647918f26 0x2e3e442886a971b 0x7841164b91901e 0x2e1a5cac6051727) (w 0x3ac2834b97871a 0x182c2e24b998a76 0xe741fc4b9b83c2 0x2b2e5658590973b)) (q (w 0xf425cfcac50b21 0x2e8e1878ba195a6 0x2e9636b82810d9d 0x19ca5d3caab0b21) (w 0x20fa5d4c6cf174a 0x2eb63f38bab910a 0x184426a8231088e 0x1e6c3dc4baf859a))))) (q (q (q (q (w 0xff41ba839e8f73 0x164a5d8c1ab07fe 0x10242814bb389b6 0x37e06f8924976b) (w 0x1e263c487870005 0x452492c79d15c9 0x2a7c5bf4ae58f62 0x2d5c42c4bb78a0e)) (q (w 0x2ee642c850696af 0x19ca5ddc4c30d9d 0x2ef636886d70922 0x22ba5dfc13b02ed) (w 0x298c3f14bc18fe6 0x1fa25e1c59514c7 0x1e6c40847e98f36 0x83e10782669023))) (q (q (w 0x2f1626a8611088d 0x4ec0b14bc780d6 0x2f2e0728ae89793 0x95a402c79b1009) (w 0x1fbc12b4b7996f2 0x2f3642384668fdf 0x22da1b4c36904cd 0x2f3e44088b79172)) (q (w 0x11025e8c5950d7a 0x29425e9c4090c06 0x294a5eac7530eb6 0x1d9e5ea8a590ece) (w 0x2f5e3fe88d70f61 0x14225ecc2cd1729 0x1e6c45e4bdb90b2 0xc423cdc8270d7a)))) (q (q (q (w 0x22e441e4bdd81ca 0x37a5efc7b5107b 0x27c14740df81ca 0x2f7e5ef811497c3) (w 0x2f125f1cb830a11 0xc8a5efc06b17be 0x1b74393432b8656 0x2f9e56187b097cb)) (q (w 0x14e42814be98a12 0x1e0c3c0800297d7 0x2a640f08a3097db 0xe941fa4bef8dca) (w 0x2fce3c98bb897e3 0x1fea5fac53b0a0d 0x22e43f24bf794ea 0x29625fcc7b50fcb))) (q (q (w 0x14445bf85510e72 0x2f225fdc5df083a 0x1b3c13386730932 0x13e422f86ff174a) (w 0x10442db8bd914a2 0x6a43c087831056 0xc50a88f512b6 0x3f407f835d1272)) (q (w 0x154035805700ca 0x14cc29c84050042 0x2f6c08a83151732 0x1f7c3fd88571772) (w 0x21943ce87930f5e 0x27c40cf8bfb10c6 0x864198831d135e 0x75c08189dd0426))))))) (q (q (q (q (q (q (w 0x292c2ef85dd03ee 0x2fea37fc0e5131e 0x256c5bf8a590772 0x107408189dd01fe) (w 0x1e0e29d85908f03 0x27c42ad87470e4d 0xe041dc83a514b2 0x1b7407f832312b6)) (q (w 0x1e543fd88df17ba 0x1e4e43188670f3a 0x1e023cac3a70e65 0x26bc5f786ff0f26) (w 0x2a6408189dd0426 0x20145ee46ff9702 0x7340e88bdc8f03 0x1e7620e8bb68f27))) (q (q (w 0x20843d9c8c90f65 0x156c5d38b7e90cf 0xf5c55288589703 0x2e9e20e8b7e954b) (w 0x1bfa5dcc0ff1289 0xe1c5e046ff8dc6 0x1c8c393829b0d12 0x2f26261845e9783)) (q (w 0xc8a5fdc3b90e71 0x38408a4bfd8df6 0x784305822e81c3 0x300609c816097ff) (w 0x266a601caab0b25 0x2eda602c9c90426 0x2942603c0eb0a76 0x171c26a86570d9e)))) (q (q (q (w 0x236c41b888b0882 0x10243058b7f10c6 0x26bc5188a5917de 0x1b8c3728731142a) (w 0x35c5a74c098df2 0x1f9c5ed859317fe 0x232444288d710fe 0x110441d883f1072)) (q (w 0x1d9a43fc60b0812 0x21942208b7f09aa 0x156c3b54b4f9072 0x135402c887f175e) (w 0x22943c3865d0006 0x211c13b88cb118e 0x1b7c233830d1086 0x36c07685350a72))) (q (q (w 0x2f6c2818b9b0b8e 0x235c3fe8859111a 0x2fbc204860b169e 0x292450a89af1462) (w 0x1be437186e5131e 0x100c218849d0e76 0x107454c821300a2 0x1ff637f833703ee)) (q (w 0x10c425b84af1811 0x100c20e87fd0e02 0x84c2ef85dd00a2 0x256a3fec6ff066e) (w 0xee441083d5031a 0x1f8c39c88c90702 0xf0c1668bd90ef6 0x1f8e353873b0b0a))))) (q (q (q (q (w 0x24e447a81bb14d5 0x215c5ca8b99059e 0x2dfc43188db0fbe 0x75c0fb87e30ed6) (w 0x2daa3b5c519066e 0x69c47a895b0596 0x24e4535817d0376 0x236c40e88571732)) (q (w 0x1dd45bf89f110c6 0x75c3b58a510ece 0x1dae39d8519066e 0x160429d81a71271) (w 0x5f42c2871b1702 0x296439783228fc7 0x24e442b8b9890ff 0x1f8c4318a6b11b6))) (q (q (w 0x28c43b5887f16fe 0x1b8c372873b135e 0x75c21585190e02 0x2a642ef8403083a) (w 0x177437f83370426 0x236c3ef476b8ffa 0x5823fec8070fc7 0x2c545cc487f827a)) (q (w 0x2d944ad488d8a76 0xaa415387330216 0x277402881d7043a 0x231c3c38a6094d7) (w 0x14e40768467108e 0x215c28185090a6a 0x29645bf886311b6 0x102424e84b70e62)))) (q (q (q (w 0x1c0428c8a150862 0x100c20e8a6b068a 0x16142ef85dd00a2 0x28c4524898f0dfe) (w 0x1dac4ee8a990dca 0x6f44f847878dc6 0x203c5cc8b971272 0x21ac46d888510ae)) (q (w 0x1c02423cb7f10c6 0x10c410e8519068a 0x1cc439984b7054e 0x7dc3c3884714b2) (w 0x144201841d03ae 0x2a6437f85df0bba 0x1e1e371876b13ba 0xe04442880f0635))) (q (q (w 0x12dc2208739107e 0x10c4204860309aa 0x20fe201841d142a 0x5f40458b550259) (w 0x2e642c989af1272 0x1f7c42b887b17b2 0x7dc288886311b6 0x144201841d03ae)) (q (w 0x2d545cc893890d7 0x22c46d812910ae 0xa9c18d821d100e 0x100c0eb81f70702) (w 0x201e4ee82fd00a2 0x21c530c1af0255 0x154443584db11ea 0x256c41f88070e72)))))) (q (q (q (q (q (w 0x7dc5548bd50216 0x277439d82fd00a2 0x24e45aa8126900f 0x218c46d88571732) (w 0x201c52c8b7f108e 0x28c43c386fb0df2 0x1dac37186e513ba 0x10740eb81f71532)) (q (w 0x1bfc2ef80510806 0x1bfe06b81268df3 0xc323b5c0d302e9 0x2aac2c647879742) (w 0x20fe15480ba900f 0xf5a423c08b0259 0xdc41b4486b8596 0x29ae57586b486d3))) (q (q (w 0x10c2554c6e314b1 0x1c0428c8731096e 0xd1410e4aab8806 0x1ccc1538aab066e) (w 0x2aae02881d71552 0x2d3e21885131445 0x24645aac10313b9 0x1cca5b5c6e316cb)) (q (w 0xc762ef8b6b063a 0x1b8c39884b7169d 0x144201831d0e02 0x2aa437c85df0bba) (w 0xc762ee85df1556 0x1be4512876914b1 0x195c35a45dd863a 0x2aa63f4822c8ed3)))) (q (q (q (w 0x288a555c8db1115 0xc742ee87530eba 0xe4c393431d8df2 0xcdc19145dd8ad6) (w 0xc4436f85c28ea7 0x1b5c24886d0969f 0x2e8615480bc96d7 0x18441188bf90229)) (q (w 0x1b6c3954baf80d6 0xb641b44bdb8ba2 0x332604c3fd07f2 0x19dc3914c0b816a) (w 0x4c40998af0981b 0x303e55588d88263 0x237a608caeb0d75 0x9741e04c139192))) (q (q (w 0x2e0c22443c184b2 0x305e2048508982b 0x306636a85db0db1 0x99a60dc56b14ad) (w 0x225a60ec36b06ea 0x1441924c1f91ae 0x308e25c86a29843 0x3096341868515e1)) (q (w 0x1112576caed0ba1 0x232445a4c2794ee 0x30ae44c86b51853 0x174a616c8b10d75) (w 0x12c0954c2b9856 0x30c653786b4985f 0xff41ff83a31839 0x99c60e8b9c9867))))) (q (q (q (q (w 0x30d661982e505b6 0x30de2a384eb0b61 0x290a61cc1330a51 0x170261dca0f0c72) (w 0x236c3e04b119622 0x4cc61c815310de 0x226660988988f83 0xe7a46cca9d11b1)) (q (w 0x2a761fc83ff05ca 0x216244dc8b91135 0x1f8c44a4859983e 0x225620e85e88fc7) (w 0x256a609c1f70cea 0xc9260fca590ad6 0x22e44474c3983ee 0x4ac0168126911f))) (q (q (w 0x1dcc3108700805b 0x20ee614883a987b 0xe7c614c2a107f9 0xe7a61fc37106d2) (w 0x31061fc83ff05c6 0xe7c16c80b50565 0x31041b88369187e 0xe8c17282668567)) (q (w 0xdc61fc83ff073a 0xc8261fc41d0bcd 0xe741334c438432 0x311e09d835a988b) (w 0x582624c3a70641 0x17f45054c4b8276 0x1f8c2eb4c4d8c26 0x218e5558862989f)))) (q (q (q (w 0x179a555c2a31601 0x13642244b01809a 0x314e152873298a3 0x4c23c7c78f0005) (w 0x5fc0a981550126 0x4c603484488127 0x5fe30786091459 0x255a62ac21b0649)) (q (w 0x2c6a62bc9d90216 0xaac1904b1b876e 0x316e1db873318b3 0xf4c62ecad90e51) (w 0x111a1e9c7450cee 0x136433b86bb1076 0x317e2d985d29077 0xf4a630cbe30889))) (q (q (w 0xc7a1e9c56b0726 0x209a631c1f70702 0xaa40bc48279052 0xc7a154c3b5063e) (w 0x2c6c1914c658542 0x10842d985d498cf 0x31ae1d3832298d3 0x31b647a82cf14a1)) (q (w 0x31be27a862308b9 0x326025804f0191 0x31c60dc839f07f9 0x99a639c8990e51) (w 0xdfa63ac37706da 0x31d21bfc25904c2 0x31941fe4c5398a6 0x144c56e4c658746)))))))) (q (q (q (q (q (q (q (w 0x31be2168c6e95bb 0x10442338b7d1059 0x1d043a58a52905b 0x31de3a58a5096fb) (w 0x256c63cc10b13b9 0x99c1d9873498f7 0x254408589d298fb 0x28542048a3098ff)) (q (w 0x2e860278ba09903 0x1a92027c04f107d 0x100c21946a58caa 0x1a8632a86a08867) (w 0x106a218c4030861 0x100420c441b8802 0x8760eb821c8833 0x87a110c1d70441))) (q (q (w 0x1954351421f83ae 0x19c632986708d47 0x7c2339c6530ce5 0x7540f941f183aa) (w 0x7d60ea81f483e7 0x2fba41fc1d71505 0x7545554a838dc6 0x2fbe32a8c229557)) (q (w 0x197a56ec77315b9 0x192c32e465f8c96 0x8260e782088cbb 0x82a102c1cf0409) (w 0x73c103420b839e 0x1a2e326868a840f 0x1a22346c64d0d19 0x193c2da46898c9a)))) (q (q (q (w 0x7ae0e681ea8b6b 0x31a2599c07b1665 0xb845a34c238be2 0x10062008b38968f) (w 0x2bd259cc1b51881 0xfac6294af58ace 0x1f062b287c09883 0xaca612c64d1849)) (q (w 0x17dc41d42b3836a 0x1f460e687d09077 0xa3c6c78d0005 0x1e2c00147858f0a) (w 0xa63cc80288007 0x95a3c5c7eb04ad 0x1fd413c42578fda 0x1e663fb829e84f3))) (q (q (w 0xd5214fc7f9053d 0x210c23343559026 0x1fb642284668fd7 0x119a3fac84908cd) (w 0x213424544679096 0x12b642784ac8917 0x14a23fbc86f0a51 0x22242da452990e2)) (q (w 0x1fe646086e08b6b 0x1b82409c8c30dc1 0x234438446e1918a 0x211646a87089087) (w 0x1c22424c8d30e11 0x236c3e34709919e 0x12b646d84ac8f8f 0xd523fbc8db0fed))))) (q (q (q (q (w 0x235c294435591ae 0x1fe646b87f88a53 0x1e6213cc8b904f1 0x22e424547999172) (w 0x204e46488128917 0x1f123dbc8850f6d 0x20a401447c59052 0xa7e414829e8053)) (q (w 0x1faa3c5c8cb0f15 0x23343c247eb9196 0x95e46682568f0b 0x1f4a3f6c8cd0fd9) (w 0x231c3ec47d3918e 0x20a646388328fb3 0x1e8a001c8ad0005 0x21e443a47a390f2))) (q (q (w 0x1e3643c878c9067 0x20623fac8790fe9 0x206c3df48199036 0x1f7640d87dc8f7f) (w 0x1ea23d2c81b0f49 0x206c3e747a99036 0x206e4fe80168f9f 0x5a238c471002d)) (q (w 0x11ac00b44038806 0x11de23b801688d7 0x5a425c99d002d 0x27d400b484d93f2) (w 0x21be4f08016909f 0x5a438ca03002d 0x27fc00b4875940a 0x22164e5801690f3)))) (q (q (q (w 0x5a444c9fb002d 0x27dc00b48ad920e 0x5600a8478802f 0x11e245cc96f08f1) (w 0x4423c400b8016 0x11e64c288b88023 0x2bf240dc9851035 0x74c2da48b9865a)) (q (w 0x16d64b0884a83a7 0x213a425c97b1099 0x25b4437484d92e6 0x21be4c88870909f) (w 0x21e2438c99510e9 0x25a444248759312 0x22164bf888890f3 0x5a444c8fd1159))) (q (q (w 0xf64620401792ee 0x23060f08b4e915b 0xc32461c1e10b8d 0x31ba462c1e115fe) (w 0xd8c49c48c780f2 0x184c3048a089193 0xc0417f8b789197 0xc5418781df119b)) (q (w 0x2c0c53688c4919f 0x4400a8a00918b 0x117a468ca470016 0x105e31784f5082e) (w 0x2a0c50a80690465 0x15c400848d38dc6 0x9ec0fa48d58ada 0x8543158b33049a)))))) (q (q (q (q (q (w 0x236e3a086f291af 0x241e27a863d08b9 0x25be312868f0da1 0x1bc24c2c10b13b1) (w 0x18044dd499d8e96 0x180452949cb9382 0x18044ec49e19466 0x181c51949f593a2)) (q (w 0x181c4a549f7942e 0x183450449f9929e 0x181c4e649fb8c02 0x1d0452c49fd93a2) (w 0x28c43008a5093ff 0x17bc3008a389407 0x28c43038a14940b 0x103c048850a95fb))) (q (q (w 0xc841d88aaa95ff 0x84c312824f049a 0x2cce10985e28763 0x31063188b4f8d1e) (w 0x314e400888f0b85 0x22b4634c3ab07f9 0xb8c62248ad98ea 0x31161ff83f905b2)) (q (w 0xb64637c3a307f9 0xfe2641cc4518ea 0x135422448ad915a 0x321e2688bd0990b) (w 0x2de2644cac30a11 0x8b2645c1fb0402 0xb641334c8d83ee 0x7fc2e942d985c6)))) (q (q (q (w 0x2c9a647c5b30cee 0x13442334b278aaa 0x7fc62f4c918992 0x155e2ab85909927) (w 0x325633a85510e61 0x325e325864d0d69 0x263452382d911e5 0x1fd4453865e85b3)) (q (w 0x2c9c55685909933 0xc8a556c5350aaa 0x18145174c9b874a 0x14d42814c9d8c1e) (w 0x32862998b22993f 0x328e4ef83ad1289 0x328c1d283a712b9 0x155e29a85569947))) (q (q (w 0x1644652cbf310f9 0x32a602a8232994f 0x213a655c67718bd 0x213e0058011002a) (w 0x2934005801110e1 0x27403f80ce90e3 0x32b63ac8734813b 0x1742657c3ad07f5)) (q (w 0x1652658c5b30cee 0xe5c393459589a2 0xa5414b8724872f 0xa5414b87289967) (w 0x1fac452865c996b 0x32e61378cb78c96 0x2142657c763195d 0xc6a428c4df0fd6))))) (q (q (q (q (w 0x9bc32e4cbb872a 0x32ee1818cba997b 0x1cc265fc3b90e69 0x193c2e14cc18d1e) (w 0x331602385d49987 0xa5e14b829318bd 0x38e03080e30229 0x129625284ab0ba1)) (q (w 0x1b5a662c0451989 0x16cc2e04cc78d1e 0x119423184de9993 0x27243b789d89997) (w 0x12242e34ccd93ba 0x19a41cf4ccf890a 0x32e62448cb899a3 0x334e328864d0e45))) (q (q (w 0x33563aa875913d9 0x33544f9876f14a5 0x27c43b18a5899ab 0x170266accd514a2) (w 0x1bac4c74cd78912 0x164c251872299b3 0x192c6614cdb8abe 0x3376011822e9987)) (q (w 0x2c00a80111095 0x1ce4347877e99bf 0x2fe4119477f8e6a 0x27ac4274bf9822a) (w 0x11f623e8790909f 0xf52670c74d13e1 0x1ea442a4ce3871e 0x26e241809b09be)))) (q (q (q (w 0x1cc2241c7050e49 0x7dc19347258d2a 0xfec66886d88f53 0xadc16087f099a3) (w 0x339e10c85e299cb 0x2dc42244ce98d26 0x2d8c1184b718b26 0x33ae58d873496c7)) (q (w 0x2bc41c387050e4d 0x219e433811499db 0x234262ecc5d07a9 0x38a677c54d0a8a) (w 0x299c3994cf18f72 0x3342679c76305ca 0x1dbc17784f9036a 0x324c25385d499a3))) (q (q (w 0x33d60ff85b30be6 0x33de27184ed11a1 0x3302433c86707a9 0x204444f4cf98eb6) (w 0x157c2aa8bcc99f7 0x249649287de8aab 0x21c6526801510e1 0xc9267ec8e50e51)) (q (w 0xabc1b44cff843e 0x6d459c82b31812 0xb9416d82668567 0xda626b8b7085b7) (w 0x302632a87311499 0x340608a8a650b25 0x19ca681c87d0b1d 0x4443a4d05850e))))))) (q (q (q (q (q (q (w 0x116a43aca43002a 0x872246c48d0836 0x341e2f385e10556 0x342622e803108a9) (w 0x2942685c41b08a9 0x343e4f88d0d8e9e 0x2faa688c2af0d41 0x106c22b4d139586)) (q (w 0x345e1dd87329a2b 0xed46214d198d2e 0x15841c98c5c9887 0x338e15e8ce29a37) (w 0x164a68ec0b711a1 0x217c28144a5894a 0x80c18d4d1f9122 0x127c2e84d218712))) (q (q (w 0x12962528d238946 0x178a5a7c625169d 0x349638d85e1063a 0x1c02693c4b70861) (w 0x6643c14d298eea 0x15cc27085ae9a57 0x5d415680ba9a5b 0x11cc2b78d2f82ee)) (q (w 0x34ce35087329a63 0x144269ac4b70865 0x340474d378aa2 0xa0417a4d3981f6) (w 0x22b61d388ac85eb 0x31ba17ac2f50e31 0xdc41b68c7505b6 0x34f647187289a77)))) (q (q (q (w 0x33ca69fc5330b55 0x108441d4cf38d1e 0x44005808e9077 0x2c026a0c4fb09e2) (w 0x198c36c4b018096 0xc9402581289a87 0x268c30089aa9a8b 0x22b63ac88ac9a8f)) (q (w 0x14415585df043d 0x35263ac87328bbf 0x34ea6a5cac31731 0x29d452d4d3b8ede) (w 0xb4426d8bd09a9b 0x1ce0398a6097a3 0x2692530c6770e51 0x11626a7c99f0bf6))) (q (q (w 0x20ac2084d518986 0x1c14578482b97da 0x1ca439384a70cfe 0x354e53a8a810a22) (w 0x3326aac37507e9 0xfe26abc0b50986 0x10243c84d59875a 0x35760cc888c9ab7)) (q (w 0x357e2f086f90bc5 0x296c33b8b8f1a79 0x6342ae85929ac3 0x296c54f8bb49ac7) (w 0x3cc03e8122953f 0x35961578c5880fb 0x1a826b3c19f194d 0x8646244d69897a))))) (q (q (q (q (w 0x35b60fb831e9ad7 0x32da6b7c61d1abd 0x4043c7427384e6 0x12b26b8c46701fa) (w 0x29d433e841f15ea 0x2bd628e8700895b 0x2c4a6b9cab70ba1 0x4bc0a94d758812)) (q (w 0x111e41b84469aef 0x14226bcc4f50db1 0x7246414d7b9622 0x320e16886ba8393) (w 0x35f62d985ed0b85 0xc6a6bfc4f50b5d 0x2d826c0c1cf03a2 0x19d46b74b618102))) (q (q (w 0x156c3a38d2a9b07 0x3616584830e9a57 0x5e26c3c0eb1732 0x2dfa6c4c7370562) (w 0x13ec2d64d8b94ea 0x10ac2f04d8d8eda 0x16a26c8c69b1b1f 0x12d40bc4d938986)) (q (w 0x365e075830e9b2b 0x2d2a6ccc3790e31 0x15e439b4d9b85d6 0x31404d4d9d8d2a) (w 0x3166848d0a8137 0x492554caa91125 0x342e07981670056 0xd0c28b81c7024d)))) (q (q (q (w 0x2d360d78b4c9b3f 0x368645f87fb061d 0x368e0d780850245 0xd0c6d2c1bd024d) (w 0x36a616583d49b4f 0x145c1a187770e01 0x36b61c083fc9b57 0xf526d7c1b70b5d)) (q (w 0xbb41254db1831a 0x36d60df85aa9b67 0x93a6dbc1ad0b55 0xfd26dcc077067e) (w 0x34dc2d54dbb873e 0x36f617e87f89a6f 0x14b26dfc2fd061d 0xa9c1fe452d8a5e))) (q (q (w 0x20c20b4dc18492 0x370e2b985a8882f 0x34ba6e2cd850a11 0x49402484b5018e) (w 0x15d46d7404982ea 0x36be16686ba896b 0x33f235cc8b70d71 0x2abc3944cfd9022)) (q (w 0x372605080ce9b8f 0x34626e5c4e30dad 0x1e40924dcd8eaa 0x37462ae85909b9f) (w 0x374e10983330649 0x9326eac4f508bd 0x1e40954dd78426 0x376e3b08cc09bb3)))))) (q (q (q (q (q (w 0x37762a884c30b59 0x34ea3d1c7a30fb5 0xdc0944ddf865e 0x12e42184de18062) (w 0x37962f38de38bc6 0x14546f3c08b0255 0x1c962b887249bd3 0x7c26f5c7d90415)) (q (w 0xee419341f1850a 0x342424a841a9bdb 0x2c6c399449588aa 0x37be17087611a13) (w 0x2de256bc0b115ad 0xc6c690838301a2 0x37ce2128b7e9be3 0x1b4256fc2d315bd))) (q (q (w 0x1c641b7869305ae 0x37de01b841a9beb 0x14ec5cc8183173d 0x108411284449bf3) (w 0x1d0c5d942259846 0x175414c82049767 0xcd455f4dfb8ba2 0xde43b787189bfb)) (q (w 0x36c076878e9bff 0x4400a88889c03 0x42444c9130016 0x28e2701c4e109d6) (w 0x99a702c5fb0c1a 0x2c43a4e0786ae 0x233418748759486 0x49c043851a919b)))) (q (q (q (w 0x187c5664e098246 0x1fc4086878c9c17 0xac425f86a09c1b 0x12fe24f84288563) (w 0x1c9a424c7f51091 0x219a409c81311be 0x1712433c0650596 0x8441924e0f8812)) (q (w 0x384e30389709c23 0x33270ac41d00a5 0xc8a70bc4fb038a 0x19408a4e198702) (w 0x38760d883f89c37 0x1ca270fc74d0de5 0xe046c04e218ab6 0x389628785929c47))) (q (q (w 0x36ea639cc730ba5 0x63c08a4dbb8362 0x2d0e1d38b429c4f 0x2b32714c0770245) (w 0x1a546e54de39bc6 0x34963478d249b97 0x264a715c5170e01 0x1d3439f896b157a)) (q (w 0x37bc36b4abd8e76 0x37be4c081cb0d1e 0x3fc69d81b91279 0x37bc4c9874112d6) (w 0x261c55e897509ea 0x17bc300897112fa 0x263c4c081cb0c0e 0x1bcc39d810312ce))))) (q (q (q (q (w 0x25e249ec6f50bd6 0x38be4c78e2d8dd2 0x25ac3a08def1325 0x17ac39d893d065a) (w 0x25f455e897509ea 0x40c4b386f30bde 0x18044c3860712e2 0x18244af493d8dea)) (q (w 0x24f637a8e2f127a 0x259a4c9c6091c59 0x264c37a4abd9c46 0xf245c34def931e) (w 0xcfc199896b12ce 0x73e66c8963039e 0xf244b581bd07f1 0xf261ae873b0702))) (q (q (w 0x2d2c0de8b9d15bd 0x261a5cec9810396 0x2e643a4891f1b36 0xcfc39d8cd912c6) (w 0x2e7455e83f89c47 0x2b9a55ec33f06f2 0x25c44c38ae78a2a 0x38bc30386011c5b)) (q (w 0x247c07585070a66 0x388c4ba81c7157a 0x263c39d8cd912c6 0x22c28a8dd4957b) (w 0x1014717860712e2 0x37d2717c5eb0a12 0x181c4be89790cc2 0x152c57389710bf6)))) (q (q (q (w 0x38bc075891f037e 0x1d2c3a6898712ea 0x1bd42f58abd12d6 0x72c39d8def12be) (w 0x258c53c898f1302 0x24f649e88fb19b2 0x152c28380eb123d 0x25c666c89630a66)) (q (w 0x2c8a4bec35d0625 0xa343384abd86ba 0x59c37484998932 0x14544234def8e32) (w 0x48c045851a908f 0x1bcc4c54e2f824e 0x165629c85949c63 0x24f64c5893d1c61))) (q (q (w 0x388e711899312bd 0x38b630786131c59 0x2d2c1fc835915bd 0x584716895f067e) (w 0x6f4711897512e2 0x72e39d89810396 0x6fc4bc8ae71c25 0x261c4ba86e912e2)) (q (w 0x25c639d874b0e9a 0x25c406b81cb12d5 0x23ec075835d123e 0x1e4c188830d0dea) (w 0x74449e87fb0de6 0x33644b1898f039a 0x384c4bc41cb9316 0x25d437481bf108e))))))))) (q (q (q (q (q (q (q (q (w 0x259c5ce896b0e9a 0x257c0e783c91b02 0x3ac1ae891f1326 0xc3437a88fb01ae) (w 0x7340e887930622 0x1bcc39d8cd912c6 0x72c4308811100a 0x263c371898f1316)) (q (w 0x73619f8e1c8397 0x302a0e7c69718e9 0x22c09241d185aa 0x12c625885b08793) (w 0x2dfa3c9c7030ff1 0x188469248fb893e 0x24f65848506923f 0x1b4436c84b30d49))) (q (q (w 0x258e02a8b5e92bf 0x259e33384f10db1 0x37da4b5c379160d 0x1d5455d49718926) (w 0x25ae3b7896a92eb 0x105a463c515118d 0x17e464744178a2a 0x26062f68cb092f3)) (q (w 0x235a4c3c18919c5 0x192c64c48d7800a 0x262e2738d408c97 0x37024c7c18d1a35) (w 0x1dc40e4499385a6 0x219e0cd88668393 0x12b2074c0e915fd 0x18946fa44ad8ace)))) (q (q (q (w 0xbe412c82fa95ff 0x15fc239858085f3 0x15fe2f98c9285f7 0x11f203dc07b11ad) (w 0x13d44c5447d88fe 0x235e3a3898e8b03 0x1232256c4c70959 0x289a4c5c45b006e)) (q (w 0x23ca4c7c5fd0c12 0x58a5afc9ad0112 0x119a24bc493092e 0x2e2a5cec5350a72) (w 0x31346a74b8b8b66 0x174464a85109817 0x313644b88650842 0x1c6424cc49902cd))) (q (q (w 0x3446628b78991f 0xc441868295069e 0x1fa44028b87045a 0x72c0ff82fd1022) (w 0x8b4136830c852b 0xbf43f48805052a 0x2494116429583fe 0x7fc2f982970536)) (q (w 0x3443c642978afe 0xc442e28025198a 0xbf43f08b0314da 0x72c2f981e10b66) (w 0xa5400e8310924b 0x32f214ac2fd100a 0x17142e184870d56 0x8bc11682951126))))) (q (q (q (q (w 0x1fc43c588a5124a 0xa5c2d981ff0be6 0x15fc32681e105fa 0x1c1c37042978396) (w 0x1b842438cb68dc3 0x170c355826f052e 0x33d414a88930b8a 0x8bc116857f0c9a)) (q (w 0xa562d981ff0be6 0x140a2bfc1e90621 0x1b8620486ab982a 0x1cc2415c1cb1055) (w 0xb9c36c49258eae 0x7fc6114b798cd2 0x223c11285c4982b 0x215c42e8b25107a))) (q (q (w 0x16c2112c5b3176a 0x38045ce4c9389ee 0x32560e58bb50a12 0x16ac2d684f50a41) (w 0x16cc21085d09933 0x286439f8a329963 0x337e5158cde99b3 0x338e1bc854b191d)) (q (w 0x33d603b82110499 0x3ea68dc6091361 0x2dda07dc00d000a 0x72c28880fd084a) (w 0x5ec0d3814a96ef 0xa64346414b82f2 0xcee19d8e2e82f7 0x34962ae855b12b9)))) (q (q (q (w 0x27ec51686071421 0x350634e873893f7 0x24726a7c74914a1 0x23a2475c8eb032e) (w 0x23a647581830316 0x16b2258c4b10b55 0xc7a475c4f10a92 0x1aea6c0c3a5065a)) (q (w 0x16b26e0c2930532 0x31226fac4e10ae2 0x23026fbc32d0426 0x9bc3254e1394da) (w 0x381a70ec6b30d76 0x57c0b082ad0512 0x1ca20afc17715c6 0x196c57842899822))) (q (q (w 0x72c2e285c3090e 0x1403a8d149823 0x1c0c2b1872280eb 0x381e0db81749a2b) (w 0x2bc2711c8350851 0x38b60e585630ace 0x32fa538c2ff14e1 0x11fc2c84e318eae)) (q (w 0x72c5e04e338b26 0x24e0e580929783 0x233a612c1cb1849 0x72c64548cf8396) (w 0x2fb60e58bec9917 0x1e12001c1cb0005 0x72c3c747858396 0x1e260e587888f1f)))))) (q (q (q (q (q (w 0x1fc23c6c1cb0f19 0x72c3f947f18396 0x1fbe0e587ee8fe7 0x95a3c5c1cb0f15) (w 0x72c67642578396 0x2bc60e58af099db 0x354a672c1cb19c9 0x72c6b84d538396)) (q (w 0x37c60e58df09ae3 0x3802466c1cb1199 0x72c7064e018396 0x383626186d88397) (w 0x93a71ac0ef1401 0x7d271bc0770422 0x362c43d4e398782 0x38f65ce8ca69c77))) (q (q (w 0x280271fcd4d10f5 0x2e8a720c0ef01e6 0x1d1c2b08be5031a 0x1f6c1034e438726) (w 0xccc4ee4e458f1a 0x10c3c74e479232 0x39c0a780d902da 0x4dc021816c81b3)) (q (w 0x1efc06c80db1c02 0x164c71984a308ce 0x20743e3864d0b22 0x1ca40c688251106) (w 0x15843938705164e 0x6341e883930e8e 0x10e72183930e8e 0x22aa06cc78d0fe1)))) (q (q (q (w 0x129c21186890f12 0x2bc2073ca5b16fe 0x2e8a0a7c851058e 0x187c2f1456181ca) (w 0x10844c0461f8426 0x285426b88f48f7f 0x38ce70084669157 0x13545274e438a12)) (q (w 0x392631b86311426 0x91c52781f71955 0x18ac045863d1476 0x209c1e84cab8bd6) (w 0x1d1c1c9804311ca 0x121c32e4043831a 0x7842d98b8b0b86 0x19dc2f68c729c97))) (q (q (w 0x2fb43cf4e4d8b66 0x784038c0711c9f 0x1f52728c3110afe 0x7c3eac1eb0f1a) (w 0x3945ee8e510452 0x6ec042812a803f 0x39463728a308453 0x394e3f787d90409)) (q (w 0x24dc48b822911e5 0x39562b387288453 0x1aea72bc4d50511 0x149c4244e5989aa) (w 0x212656187f90a0e 0x396e2a98535194d 0x540058011002d 0x13b43674017943a))))) (q (q (q (q (w 0x1e3c2334e5d8cce 0x344023849f1cbf 0x14442c68025081a 0x2d9c44185070a06) (w 0x237446f88e31586 0xe0c67240258ab6 0x131420f84409cc3 0x399608588f89cc7)) (q (w 0x399e27a86610db1 0x1cfc48c89151216 0xc42734c73b0e7a 0x1d3437b4e6b83c2) (w 0x73e0e78d488def 0x39b6127802f0491 0x39be146828b02cd 0x1794107c1d7041d))) (q (q (w 0xc3c01187d49ce3 0xa041fd4e73861a 0xc2c2e34e758516 0x108c70081d29cef) (w 0x1e140874e798842 0x964130837c821f 0x15642a98bcc86fb 0x39f619a83229cf7)) (q (w 0x27c26cbc3631b2d 0x101c72f4e7f8e96 0xc401b812c9d03 0x1b8c52540378832) (w 0x3a1637a8a469d07 0x182452182eb1351 0x3a0c5238e850c02 0x195427a86ce9d0f)))) (q (q (q (w 0x1ba45254e898ca6 0x3a1e7438e8b9456 0x28aa026c04d0861 0x186c2f14e8d8b92) (w 0x3a460f082329d1f 0x10a2749c6eb1495 0x4aa414cbcd1052 0x3a0c5234bcd80aa)) (q (w 0x3a5e0ff8b869d2b 0x292a74cc10d1cbd 0x2e3445d4e9b8ede 0xe5413b82969d3b) (w 0x2c0c17e8e97061a 0x170c3ef8b2514f2 0x16cc0f087e114da 0x2aa42e14e9f8be6))) (q (q (w 0x3a8608189d69553 0x1102751ce9f0459 0x9c18a4ea58842 0x2d641864ea7905a) (w 0x3aa60f082fd0466 0x1bca755c73d0de5 0x10742f24ead8e7e 0x3a167418e849d5f)) (q (w 0x3a12711c78f1c45 0x3cc0914eb18bd6 0x3ad620e85109d67 0x97c311862b05e5) (w 0x1b3a75bce8704c6 0x357c50e877309f6 0x292a75cc6530caa 0x13ec3678ebb8eda))))))) (q (q (q (q (q (q (w 0xbc417986530caa 0x3af6743826304be 0x291c75e8e1f1439 0x97c17882f31d72) (w 0x3ae61318e8713d6 0x157439c83b912a9 0x100a75ec6550aa2 0x6ec09280f301de)) (q (w 0x3b062f586f49d7f 0xbcc75c8621148e 0x3ae61318e8704be 0xef61de85751439) (w 0x3022599c6551665 0x27ac379873b0e82 0x290a604ce951d0e 0x18a43128a47133a))) (q (q (w 0x3ae474389eb0bd6 0x195402885e3133b 0x1792761c4750862 0x17824cec655133a) (w 0x3ae432a899d0476 0x3b1646d8e94933b 0xc74763c6f3148d 0x3a1c4f5899d1d8a)) (q (w 0x1d341de87329d93 0xc745238ec90e76 0x98c32a8ec5149a 0x302474389eb04ca) (w 0x26747618eb71666 0x3b0c75b85e31d72 0x2a3a132c655133a 0x292a18ec08b0a2a)))) (q (q (q (w 0xe0419343bd8eae 0x292e2fd86f4933b 0x28745218e89141e 0x1bcc39d874d0e96) (w 0x99451b8e8713d6 0x2b4c1e74c099d2a 0x7fc0f08ea295a7 0x21c22e4e898be6)) (q (w 0xbfc1808c8a9d2b 0x3ade2048b8a9d47 0x1b3a75cc1df0465 0x393c0374ec38ec2) (w 0x3b160cf83d49c9f 0x27ac74186f7148d 0x1bde60485eb1d0e 0x1bc660485eb0de1))) (q (q (w 0x368a40dc0ef1035 0x1cbc5714ec981de 0x32c091815702e6 0x1f4c3f74ecb8162) (w 0x1bdc1de8a1c8fa7 0x1bde7608c08877b 0x17045e986a91961 0x21a4536883d1136)) (q (w 0x1084204851110ca 0x28ac5078a430b66 0x17ac31a863f0c76 0x3ada760c265146e) (w 0x1b9c4df851110c6 0x18b461d8a2b0842 0x3b044d482f30d4e 0x1bdc52387310aa2))))) (q (q (q (q (w 0x98c32a825f077a 0x17ac1328a371d0e 0x322c116425f9812 0x9961c983ce84c7) (w 0x3a0c52387410de1 0x97c5268e8713d6 0x12c11c821e84bf 0xbce33d8af08473)) (q (w 0x317a1dec30b07ad 0x2dda378cb930fc6 0x218e28486f7881e 0x942515c1f7172d) (w 0x156c2c64c0983b2 0x3222743c4d51877 0x19645784ec181ca 0x2da46064ecd8cb6))) (q (q (w 0xc32767c42116d3 0x2b641e74ed183c2 0x3b560728c169da7 0x3a8476bc6550f29) (w 0x3ac675886d09d43 0x11242e280551811 0x3b663c588a49813 0x7760ee82c10465)) (q (w 0x78e0f1840f0b89 0x291c76dc73b0de5 0x209c1e64edd9d06 0x195476e8eb09dbf) (w 0x3ac6521825f0ca6 0x1af2241c3870905 0x144223ec65908fa 0x13dc2d44edd893e)))) (q (q (q (w 0x1fbc0fe87889dc3 0x3f4080878e9dc7 0x3b9e10983269dcb 0x27aa763ce831d8d) (w 0x1cf43a58a4d1d42 0x3a0c5238ec70e76 0xc7a39eceb11226 0xcb41fe49138426)) (q (w 0x156c75e8a4c9d43 0x16ac27b85209d63 0x11fc35e4ebd8b5a 0xe441c387f09d8f) (w 0x3a861d28ea09dd3 0x3662600c0ef1801 0x3a2a6ccc7710a96 0x3a147418a470c02))) (q (q (w 0x290c75d86d09d17 0x97c32986551d16 0x287674285eb143a 0x174a07ac0f50675) (w 0xcee33b8c0d0db6 0x290a0e5c1070395 0x18f43684e8b9d36 0x3bae1998ac09d77)) (q (w 0x1e22759c0811d65 0x2932776c107021a 0x291c39d873f1dae 0x1e32526ca1d1d06) (w 0x1e0c4994ed783fa 0x287439e817d037a 0x3bc626184569ddf 0x206e39e80f31035)))))) (q (q (q (q (q (w 0x291a779c1a11b51 0x3bd650e8e831c3e 0x183c5218e9b0da1 0x17ac12f86530caa) (w 0x3a6e7418a471d0a 0x161439e8e8301e9 0x1cec6d640f5943a 0x7dc0ec86f31572)) (q (w 0x38dc6dc825113ae 0x97c06b881b00ee 0x3a142f58e83148e 0x38bc39e81bd067e) (w 0x16140de80f5137e 0x26a419f8a1d1d06 0x3bd44f5873d1d36 0x25547458ea081eb))) (q (q (w 0x28dc6fc8eef0bea 0x275c5268b331d62 0x17ac12f81d915d2 0x3ac74d89a91d0a) (w 0x2b0c43e8861100a 0x3a0c52389bf1732 0x3a3240dca1d1266 0x22c50780370c0e)) (q (w 0x206c1288117023a 0x291c12f865308de 0xcfc74285eb1d06 0xde39e8e9b1352) (w 0x275c2ae8a4d0f05 0x5f40d88ae912aa 0x97c128812303b2 0x26a419f8e850bd6)))) (q (q (q (w 0x2014075873d1d36 0x2e64561887d10c2 0xdc50e8933137e 0x3bd44f580f51d26) (w 0x18343698a42806f 0x2140458a0f09fa 0x195474d89a9006e 0x97c329847508de)) (q (w 0x161439e8e83148e 0x27ac74285eb143a 0x21cc29f40379dea 0x128435d40f58fd6) (w 0x15d471841178956 0x11be232853e84bf 0x11d6083810d0f1d 0x12862068cd70a05))) (q (q (w 0x1162255c6eb1461 0x2c4219465389ee 0x12ee22c80cd0976 0x116c22c84f50a3d) (w 0x14fc23284288cab 0x3b940c8883510ee 0x195402a81150202 0x144232ac111083a)) (q (w 0x1034281473d897e 0x1fae5ce84670f07 0x8bc11982930415 0x21ce7728b9c9037) (w 0x1dc42a58c99191d 0x7dc2f349338382 0x26a637489d092ab 0x26fe01084391055))))) (q (q (q (q (w 0x27c24ebc0210229 0xc524f5c9e70dd2 0x28760f08a0f86c6 0x26ea499c3791265) (w 0x79418a4a378dd2 0xf1c5f24a4386c2 0x29363b28734948f 0x268a40cc8190735)) (q (w 0x1db45734b338dd2 0x188c27a845499af 0x10a42e688be9b5b 0x2a0423285271a2a) (w 0x198431786d88b9b 0x22262b688889c63 0x8ba194c3290649 0x10840ff882b004e))) (q (q (w 0x107c72f4e83937e 0xcbc6244e858816 0x3a361978c6a9d17 0x3a4e21281fb15e1) (w 0xe6a74dc351117d 0x318c530439b83f6 0x1e3c5ce4c638676 0x3bbe10d85e69d63)) (q (w 0xe741d181d704cd 0x3bd601b8323064a 0x8ca66ec01d19b9 0x22fa00ec01d0046) (w 0x1aca011c6510c9e 0x1fba327c49f094e 0xd8418a42b98572 0x1ba4486465183b6)))) (q (q (q (w 0xe5e38283969def 0x129c77cc70308cd 0x279a77dc7290e4e 0x1fcc77d4efd8dd2) (w 0x39e438188be9dff 0x36c20484071d0a 0x13d431784549cf3 0x9dc32e4f018a2a)) (q (w 0x3c0e0f088c1062a 0x28b2782c3a507f1 0xdc4e8897b1bbe 0xbf40ed87d09bbf) (w 0x3c1e3748a188fa3 0x27c23e8c1e10fa1 0xd3c3934f098e82 0x9b4116434f8e0a))) (q (q (w 0x9b61c6831906ce 0x17821b3c49f0b25 0x253a30dc61b0d1e 0x274450c8a3304be) (w 0x3c360df8ae69e17 0x1ccc68483a712d9 0x25b458d4f0f806e 0x1fba788c037074e)) (q (w 0x197a15dc2c50576 0x3c441934f138912 0xae616182b89e23 0xb0e50c854b125d) (w 0x98e1b0835f04c5 0xae41498e4f045d 0x1fba78ac7890fde 0x11ba1c2c385071e)))))))) (q (q (q (q (q (q (q (w 0x3c54116446f88c2 0x1c1c45f4f159916 0xb3c72747078fde 0x1424242882a9e2f) (w 0xd444224f198a0e 0xd4c45f45278a4e 0xc641e743538636 0x3c6e3748a32908b)) (q (w 0x279e4f38ddf1219 0x3a1251bc6eb146d 0x38026efc4070846 0x14546bf4f1d8212) (w 0x3c362a58f0c9e3f 0x8ba48ec1b31239 0x1dfc51e4f21807a 0x3c860228f208eff))) (q (q (w 0x28a2791c6e91411 0x6b464c4a298dd2 0x3c9e3748a2c9e4b 0x1af2794c55d12b5) (w 0x12247634f2b890e 0xcc0f84ec781ea 0x45c2928ec68067 0x32447958466822f)) (q (w 0x3b1e243864a83e3 0x22fa656c3a71959 0xd9418a4f2b860e 0xbfc78a436583b6) (w 0x3a5c39085d69e5b 0xb3c0d145d783fe 0x333c292853e8e43 0x3a3e3478e8e8a4b)))) (q (q (q (w 0x1112797c3a70e69 0x2452798c42300b2 0x2492799c90b1932 0x1a6c43a4f358d3a) (w 0x299a43ac9250d1e 0xdc1334a67806e 0x29f601b8a7c84cf 0xe7a200c0370801)) (q (w 0xdc5d8439f806e 0x2ef601b8bbc9763 0x30721b7c03706dd 0xdc5d44c1d806e) (w 0x30ce01b8c329753 0x2aaa54ec0371539 0xdc58d4aab806e 0xdc601b83709637))) (q (q (w 0x31c259cc0371671 0xdc63a4c71806e 0x31f601b8c7c98eb 0xec2633c03718cd) (w 0xdc00543b1806e 0x311601b8c448017 0x52008c0370021 0xdc46a4015806e)) (q (w 0x334601b8cd091ab 0xaca2c0c0370b01 0xdc16d42b3806e 0x33ce01b8cf285b7) (w 0x22b269dc0371a75 0xdc61a48ad806e 0x33ae01b8cea986b 0x34220e4c0370391))))) (q (q (q (q (w 0xdc56f4d09806e 0x2bfe01b8afe95bf 0x57a701c0371c05 0xdc6dd415f806e) (w 0x39c601b8e709b77 0x73a107c037041d 0x32ec15c4037806e 0x73e3c48e4f044e)) (q (w 0x3a6a113c30306a5 0x34408743038606 0x2624747897e81a3 0xd4e0eb897b132a) (w 0x2a9c48581b911f1 0x32ee16686bc954f 0x21e274dc3890fe1 0x5443c4e8b9d16))) (q (q (w 0x5443748798016 0x1384701800b1e6f 0x444424f3989d6 0x151c43a800b002a) (w 0x1db478f48758a82 0x257450b8a530366 0x3cee0818918910b 0x271279ec2eb1d41)) (q (w 0xe9c5264f3f81ca 0x3d060868e00949b 0x3756045863d1ba9 0x3d0e28a808b0251) (w 0x299a79fcf3f1231 0x3d161fc83ff05ba 0x9244b780770441 0x299c0f6866504a2)))) (q (q (q (w 0xcfc4dd89650c62 0xeac1d382eb0ec6 0x7b433285c88443 0x75c74546318c62) (w 0x260098009001e 0x3e20c808104a1 0x35c4dc893301bd 0x3a2e56f83f49267)) (q (w 0x16d27a3c36d15bd 0xff27a4c00b002a 0x3d365338f4b95be 0x1d647a2837706da) (w 0x25ea7a8c1c71e9f 0xe7456f4f538dd2 0x31ba7aac3ff07f2 0x3d541b68c7515be))) (q (q (w 0x346668c8c7c98df 0x99a7abc5b30b85 0x1b046474f598776 0x16b438c86e9124a) (w 0x1b0459b86a09eb7 0x3d762d687190966 0x3cda7afcac112b5 0xf2279bc00b0022)) (q (w 0x9ac1e743c98a2a 0x1fc2135c30d1ce6 0x1a82739c35f06c2 0x22c4834f618426) (w 0x14546ea49078a2a 0x3d8e2d985c49bab 0x3622158c2b102f1 0x10ac5344d898776)))))) (q (q (q (q (q (w 0xeec6a04a6989ca 0x3d6c6c4836e9a83 0x1b6168806c9ecb 0x24b263ecd8918f9) (w 0xc8248ecb1f123a 0xdbc38c492d9636 0x3d9e42c8cb0963f 0x3da6008800b0b69)) (q (w 0x3d7a194c2110651 0xca44374f6b81fe 0x3d32194c0f101ee 0x1d947a2836b06ea) (w 0x1d5c1b78f5a86d7 0x3d365618c4c8ecb 0xedc492836f1eb9 0xede19987570e6a))) (q (q (w 0x3d6e16b82e104cd 0x22b27aec63d0496 0xd7c4244f6d8012 0x16cc3c48301061e) (w 0x21265618509081e 0x25127b7ce010a11 0x14547704f718372 0x27247a789dc9dc3)) (q (w 0x32b44cd4f7392d2 0x27c27bac9af1332 0xebc1334a4d949a 0x3d1c7504f77876a) (w 0x3a2e09d8e8a9d43 0x28fa5c2cb850a11 0x40c48d4f47966e 0x3dee6fb86a09ef3)))) (q (q (q (w 0x319a6aac2dd1aa9 0x3df61d383f705ba 0x4542c980551de1 0x3dfe07680d09de3) (w 0x1cc27c0c4db0b19 0x12e621984b70972 0x1cd439984bd0af9 0x3e0e3348a7c8afb)) (q (w 0x1b063608697163d 0x213e2bb8579109d 0x3e0a58fc13d02bd 0x2d43d64f838eaa) (w 0x5840af836f0e5e 0x1ea462f472f834e 0x59c16a836e8f5b 0xb5627780a1019e))) (q (q (w 0x19a412882830e31 0x3e163aa863d05c2 0x5a7c3c13902bd 0x1b5a00bc5770af2) (w 0x1cc27c4c4f50c7a 0x18ac2cd84e10d42 0x2b022cdc45b08ae 0x9c78c4f8b865a)) (q (w 0xd840f2830c9f1b 0x3e461af87f09f1f 0x3d92641c4d91905 0x2cdc4f44f658a96) (w 0x1d9679a87649f27 0xdfc2b88f7b0e65 0x3d141d38b43149a 0x267b980091eda))))) (q (q (q (q (w 0x1d5c2a58e6f14f9 0x1d5c2ba8f6486ff 0x5ec1c48b86949b 0xb84368417b8d1a) (w 0x1d92312c6250d1e 0x320c0d2468d8a96 0x1d960088f48834b 0x4447238de91429)) (q (w 0x21e600888789687 0x320e59b86e9144d 0x1f5601383610fa9 0x397a1cec39d04cd) (w 0x319463a4e6f881e 0x3d2605a80ca9e6b 0x99a7b2c49d0d45 0x273a625c36f1896))) (q (q (w 0x1ba44994f719ee2 0x3a847aa49339202 0x1e3a750c7710372 0xb741cf4f73820e) (w 0x31c20e6c1cd07fe 0xb761bb836d15be 0xe727bdc771039a 0x42c4d9439d8746)) (q (w 0x81e14c82068747 0x373a7cac5151bb1 0x152c7c34dcf8a2a 0x102c7404f978366) (w 0x275e0c889d69d03 0x256c51181b31685 0x3e660e987929687 0x29b456185b30941)))) (q (q (q (w 0x303438180f49f37 0xa140fa4f9d884a 0x187a7cfc09d019e 0x35c27d0ce0b17de) (w 0x14227d1c40b080e 0x36027d2cac31efe 0x139c2d64fa783ae 0x1de461a4fa98eda)) (q (w 0x3ddc5df82669f57 0x3a2e60e8e8a9f5b 0x3ebe3bc876d13e1 0xc8a659ccb3079d) (w 0x19fc35a4fb19eee 0x3ed624280f49f67 0x1084613cc270a21 0x3ee659b8a3c9f6f))) (q (q (w 0xdbc4b382a51cb9 0x2a347d78f3c9f77 0x3cf62c28a5112b6 0x3ebe73681f50491) (w 0x2844495876f1b35 0x2aaa495c9e3142a 0x2bec67a8e37075e 0x3ef60df83c89b37)) (q (w 0x3efe5c382070e51 0x1024740878f1f31 0xe6477d4f998816 0x9c43c787890fde) (w 0xc3c242834f004e 0x9c617e85090622 0x121401385bb1055 0x26822ddc5090622))))))) (q (q (q (q (q (q (w 0x1caa7e0c9ab15ce 0x3072103cb87040e 0x3d546198fc385a6 0x319a7e2c1bd1867) (w 0x6cc093437f86fe 0x37963148de49f8f 0x2a6e37a8a891535 0x49a7e4c513157d)) (q (w 0x28927e5c1bf0a2e 0x2f3c35d4d259a4a 0x3d367a68bb4979f 0x3296695853b1949) (w 0x142a695ce111401 0x142e29e840d012a 0xcea7e6ce810a11 0x21a45c7889b11c6))) (q (q (w 0x3f46026824e9f9f 0x2bc26f3c5191bcd 0x3d9c2844fd384d2 0x125e24b841a9ecf) (w 0x23427eac6930bc5 0x23ac2738fd78a86 0x317a7ecc5af0b56 0xb5c1284fdb9132)) (q (w 0x13ec2d84fdd8c7a 0x3f862b988d09fbf 0x3ea27f1c40d01e9 0x51c6984fe58ae6) (w 0x2ed426a8b14828f 0x3fa616f80cc9fcf 0x135c58a4feb84ce 0x15dc4684b15976a)))) (q (q (q (w 0x3fbe7cd887c9fdb 0x38a409180811401 0x12b420f84469fe3 0x3fce2368582888f) (w 0x13d42d3841b096e 0x3fd63b68dd5120e 0x37547fa85470835 0x18ac216898a9feb)) (q (w 0x3fe60838e809fef 0x3fee31d87730e01 0x21ba74cca5d1d31 0x39ea7fec08100ee) (w 0x106c22f4fff8f12 0x12362468469095e 0x1102800c0771bc9 0x154c7fc46a98d52))) (q (q (w 0x108452d8a5d0882 0x347c2e24ff9821a 0x400e5628bb49a3f 0x2ed4802cac51d0d) (w 0x38ee71d8e86a00f 0x32c21e9c2d107a5 0x19d45dd5009956e 0x2eee2108cb10882)) (q (w 0x16a2805c40d1a3d 0xb243f84e039c06 0x403e53a8e98a01b 0x11643ee841d1bf5) (w 0x129420284c3173a 0x226c43d85090b26 0x21944348a751586 0x32dc7748d52894b))))) (q (q (q (q (w 0x2c4c6bd885703ce 0x2ddc3fa840f0a12 0x156c29c84a51be6 0x79e2d9819f1cb6) (w 0x9ec6f2800503e9 0x52252c24d049e 0x140a6fdc5430a92 0x398c5ce4b119622)) (q (w 0x404e36d8c10a023 0x12b480ac8371cc5 0x40666e08e44a02f 0x36ca80dc13d11a1) (w 0x36ce11188f316be 0x142280ec5e51475 0x3abc51d501f8042 0x152c6db4eaf8cea))) (q (q (w 0x226c4718bda9b6f 0x1a0c2888869171e 0x3d32341c4250ace 0x145c7fd4bdb8b66) (w 0x3fc56089589e9b 0x40861758a4e9ff7 0x16cc5dd86571621 0x20f442b8b250812)) (q (w 0x1002811cbb510ba 0x375448381c709ea 0x3f5e2a48fd6a04b 0x409e33184130b91) (w 0x3fb2814c5511981 0xecc7ad4fed8af2 0x40b628c8abea057 0x1fe428483090b89)))) (q (q (q (w 0x2c3a184cac314da 0xe44659502f83d2 0xc5452181e9119a 0x207c46e8861100a) (w 0x2952659c5091912 0xafc7d950318dea 0x10240808cb29f67 0x3ac7e58938a067)) (q (w 0x4004252503581ae 0x262c20e8b68a003 0x18fc0458f430ad6 0x3d9a5a1ca151686) (w 0x28f433b8b430812 0x16144ee90351ba6 0x39125a1c51714b2 0xf3c0228293081e))) (q (q (w 0x2d440838a7f0a12 0x29e4540885f103e 0xc3c3fd88031606 0x42c4ad8fc701ae) (w 0x88c5a182fd071a 0x116a5a1c51714b2 0xc740458c1f1d6a 0x14242028c810c7e)) (q (w 0x1fec4018a7510be 0x1b7428b9035061e 0x3ff25a1ca9b1686 0x145c0958fcb01de) (w 0x2a6c5a188c9037e 0x178c21586a29687 0x3d9e1098acd1886 0x116c22f84af0865)))))) (q (q (q (q (q (w 0x3fc4ad5037880a 0x7dc7ed8a7ea073 0x19dc5fe83250702 0x29fe31f8f67147a) (w 0x294439d9033142a 0x39481c8a590ee6 0x35c27edc75d1536 0x3d9c51e8981084a)) (q (w 0x1284640840f0c7e 0x2c94447885f0a12 0xc3c3fd88011006 0x3f6c36e86db0e06) (w 0x2a6c072903914b2 0x1dcc5288b431232 0x3d9e818875d0e76 0x215a7edc6750bc9))) (q (q (w 0x3cae2848b131e56 0x29643b98a7f14a1 0x3ecc3f74a7f8eba 0xc442bf85b90f12) (w 0x217436f8805116e 0x3cac07e810110c2 0x296453f8c810a12 0x2d0c48c80e52072)) (q (w 0x1d7439d877314a2 0x3d9c1af83612062 0x3d428345b99536 0x317c44b8ac31f36) (w 0xe0433b81f70d06 0x2cdc5fe8a3d064a 0x3d9c1b185b90e06 0x24640728a590b0a)))) (q (q (q (w 0x1d743b98a511686 0x2d5454d90310e76 0x294439d8b431232 0x16e6818875d0ee6) (w 0x16e419a834516c9 0x24622dcca312062 0x3e1c7f84a7f868a 0x165c7c34b43931a)) (q (w 0x26340938ff10b3a 0x35c0728917035a 0x209c402826a8b3b 0x37961098de484d7) (w 0x394a73ecf771cf9 0x1b948184e538722 0x3ef449b45b98b72 0x28027b3c0d701d6))) (q (q (w 0x3cc0ac813d1c06 0x28ea0acc0d30366 0x380e0fb82131846 0x3e925e8c1a117a1) (w 0x296c7db8865007a 0x285201eca310812 0x69c01e8f879bce 0xd14088804312b6)) (q (w 0x402452d403d8ab6 0x3bc61084029f4b 0x22c094898b01e6 0x30947d28a150a32) (w 0x24e401e836106be 0x264429d85390a6a 0x156c18b83451462 0x3e960758ca4807b))))) (q (q (q (q (w 0x4a406b879d1315 0x2a7c50a85190116 0x156c59b8a3d007a 0x2a6c3bd8a590c76) (w 0x28c42dc8a230786 0x3dfa3ced031068a 0x22042848cc51ac6 0x20dc41e8ac3164a)) (q (w 0x13542108bd31072 0x117a7f8c5b30812 0x10cc24684af1bc2 0x22c094898b1842) (w 0x3fc450a863f0a32 0x1e745ea8b37147a 0x288c39d8a9b062e 0xd140888a310b72))) (q (q (w 0x6845b9448da062 0x22ac47a8055083e 0x38046d18123173a 0x1e7621a8a9b01ae) (w 0x1e3c5b9cefb16fd 0x215c0f488e314ea 0x1e742848b0f10be 0x41c1c6855b0a72)) (q (w 0x3e9449c81a7021a 0x33b26d1c4091536 0x398c2c68299099a 0x2d447c78729164e) (w 0x2014540883d10fa 0x215c42e8ac31022 0x10246d18bb510c2 0xe342ad8a9b05fa)))) (q (q (q (w 0x24e40d38f8716a3 0x1cec52c8fa518f6 0xd1451885b91446 0x2a6c24689dd2062) (w 0x2e645848d9699db 0x3ffc3ce4da385fa 0x1e7629c8a9b01da 0x7a441e878f2021)) (q (w 0x1e742848b0f10ba 0x31ec083810d034e 0x2a6c4ee8da31272 0x2b5c437479d8812) (w 0x3fe4764841d147a 0x20f475988f50882 0x6844ad805514ea 0x1aac42b885d02fa))) (q (q (w 0x1e745da8fe70216 0x368c49c840909aa 0x31ea56bca9b13ba 0x22c6f0c12b034e) (w 0x24e456b8a150a32 0x27746768bd51b46 0x288c39d8a9b091a 0x40c41a28a310b72)) (q (w 0x10245588a5a891b 0x2b0c53a88629563 0x15408a87b10f5e 0x396c111853903ce) (w 0x2a6c072855b0202 0x218e65381e7833e 0x156c51e8ab1142a 0x1dec52c8b370c76)))))))))) (q (q (q (q (q (q (w 0x39451883c30e76 0x123448c819f1536 0xcd418b85b91446 0x10845c245b9a062) (w 0x3d7a5c2c40909aa 0x3dac2dc4bd58aba 0x123448c9031066a 0x1236246891916aa)) (q (w 0x3aca2dcca770881 0x1b942464ced834e 0x19f4578448da062 0xe946aa8e7c9ebf) (w 0x2a2c52a4d558682 0x296a7c3c48d0dea 0x27c2403c4d5100e 0x10464a4fe7891a))) (q (q (w 0x28c480b8c850882 0x20f44328ac31902 0x3fe626a843510d2 0x108452d86db1ae5) (w 0x19dc2ad90099d9e 0x379c1f18bfca023 0x2cdc51e9011142a 0x1dd452883410e76)) (q (w 0x197c3828ed887c7 0x1acc391826f196a 0x3a1c33a85391cb2 0x21ec47185b71ade) (w 0x29d45c78ff9116e 0x28f426a855b10d2 0x17c0d1426fa022 0x20f443e8c850b26)))) (q (q (q (w 0x1e3c284885d1586 0x2e7474287cf1c02 0x135429d85390a6a 0x3e64281405f883e) (w 0x17c2c6887d1586 0x434083810b083e 0x1354808826f0a22 0x24e202fc2fd0ab6)) (q (w 0xea40de895b1bf2 0x285428c808b1bce 0x156c1f189dd00be 0x1bd455a8a511232) (w 0x3e1c246873b1536 0x40c47f387750682 0xf8e0d58d5484df 0x2e3c44d88e318c5))) (q (q (w 0x64c5cf47cf90d2 0x40e20c9cb990a76 0x64c49c899107c6 0x9bc37a8ab50ab6) (w 0x12347c390311fce 0x9bc5aa8a9b0e76 0xf8e1f0832084df 0x13d448384011ba9)) (q (w 0x12361d98bbe8803 0x16b409e84e711a1 0x6fc475898d02be 0x1cf639e858c91d7) (w 0x3e841dac3b5064d 0x135c3e14b9f8426 0x70c49b88f31732 0x40923e1c17d037a))))) (q (q (q (q (w 0x284c48b8a21152e 0xf661ec8734977f 0x16c265ac1971119 0x15cc4688fd709e2) (w 0x23426aacfd90ade 0xd147a64e858ada 0x35fe2898d7e9db3 0x35ea7a6c335166d)) (q (w 0x28f42d98bbb0cae 0x2174592883d1e9a 0x2854640850910ae 0xcd472886e51f92) (w 0x3941378b550c76 0x2a6c8188ed91232 0x31344c08a589777 0x142442b8ac3164a))) (q (q (w 0x28542108c81206a 0x18a451e85b31f92 0x145c38086351462 0x2a6c5288919068a) (w 0x3e1e5dd903104de 0x84c6f28b010949 0x32c2252c629066a 0x1b942524de58cee)) (q (w 0x32c43548d7a894b 0x129451e85b30842 0x215c42e8b25107a 0x28c46408a150a12) (w 0x1aa619a86e51f92 0x3e1c0728a5116aa 0x9bc54d83051776 0xee43a94bbba062)))) (q (q (q (w 0x3e1e1a2902c9963 0x2a7c528863b0079 0x288c2ad87472022 0x28c450a89f11776) (w 0x3e1c2528a3d0dca 0x2a6c182826f2062 0x32546a69014807b 0x256c561855d0212)) (q (w 0x2eec5118ac1189a 0x16cc6408a15068a 0xc147c384a5147a 0x40c43728a311536) (w 0x246401e8a5904de 0x18ec3ce9022807b 0xd144f88bbb1446 0x40c448c8f87142a))) (q (q (w 0x29423cec03d04de 0x288c3ce8ad795ae 0x28541a289f11776 0x9bc81889191f0e) (w 0x16e452d479d807a 0x29645ed85870b12 0x288c210879d0e8e 0x285420489f11776)) (q (w 0x9bc81889191f0e 0x256c1a28b508b0f 0x288c01e89dd0216 0x24647c38a151776) (w 0x16264f8826f2062 0x162452c891f15ad 0xd144f88bbb1446 0x40c448c8f87142a)))))) (q (q (q (q (w 0x161c51e803d04de 0x343448f8a58807b 0x161c51e803d0e8e 0x40c44f88bbb1446) (w 0x294201ed0311ca2 0x2bd451e863b170a 0x40c4ee8335094a 0x40c41378305086a)) (q (w 0x3940888bbb1446 0x218a2c3ca9b007a 0x67c54d80e50ab6 0x2b0452c87470b13) (w 0x2eec51180ff12b6 0xcd418b89f1007a 0x40c42c38a150c7e 0x2aac1d790388f3b))) (q (q (w 0xc842278dd7049e 0x1e7451e8213159a 0xf413783351bfa 0x40c42c38a150c7e) (w 0x40c4728803d16aa 0x161e7e18bb0807b 0x3d121b5c1c106d5 0x154630479d983a)) (q (w 0x71c6cf812b01ae 0x30741ff48638a2e 0x6f43ce4aab837a 0xeac16983fc8f3b) (w 0x11445a342d38f3a 0x35a2228c6d7177a 0x31247978795041a 0x2b5e7068c088f3b)))) (q (q (w 0x2bd60ea81d70491 0x84c566844f049d 0x1e766fb879c889f 0x7dc36c8d050491) (w 0x16cc2e9846909c6 0x16dc6358a3f0d4a 0x113c6b2867505d6 0x3942838857164a)) (w 0x2d462db82eb08a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(4,2854842510814631461469910633432724168346435638),(5,119860593524869),(7,4706024168036775800163521241841817),(8,119860593524871),(10,119860593524883),(11,9408848406517640323168),(14,10920940892388331790341),(15,419239840173649769038165437473756383617030),(17,27716837426),(18,948300760404779390520894652506),(20,130868728892618215167950853),(22,972878685320454277),(25,98967322140813),(27,77078356138407532741238946),(30,1135012670555897960),(33,4685909879624235917343),(36,549710667148427718203127570580),(38,113263121064073),(39,113260906021007),(47,23021427404984613674417496081554114875672773435416),(54,5354835929459772017678329004998660),(56,21762140573662811898560516),(57,7969822189595405721735),(58,564565947583156974830799167623),(61,69823878703367138647023751),(62,6789122481387425898629),(73,386578382959305069783596116961495485677585),(77,277323052425788736680180654084),(78,62871559003799854209179781),(98,70126110225837986101665990),(100,6494006103054195196039),(104,1992383481145001558020),(108,32038674249289996760563716),(111,98966515687445),(112,10330415389651463372805),(113,1261030437799796741),(115,56827072963156937399292809464787386372),(116,30528771416412520993398789),(122,32040076413534073967443996),(125,98966516703367),(135,1992383481144800231428),(139,61147084234341886817460284950250389532),(152,99135754491495030840434705),(163,68010157747890537280700550),(165,549711270910478344306996428942),(167,152464114477142015958780081212151097073710),(172,337597497026182189376624355941850241212536),(175,4503239674595355770091976782979220),(178,7564052382712138514580),(189,7424129475846127265390361259204661),(191,1080989263015518249),(201,4722803383714103664665),(210,33617749140162704968700664472626629965293275021336),(228,76472859994754360032903313),(229,3910970982644469563396),(230,5192774760216294470220711923540121),(231,3456788386828373837507289138230258900228161540),(232,62870599741582824055120008),(233,224307217989731),(238,89464348029149190027550728),(241,13134550210374361489413),(243,173621372487620156655162234939331699656288887107928089),(245,10773348923201055662084),(248,555401969899205914259044824114445813325872),(249,1026919682362613892),(250,1026919682631049348),(258,10846928735012546469894),(259,4259864331906035996931539528247902600201306118),(260,10847144912192706764806),(261,10847144912193109417990),(263,1040433780048076967),(270,819750800968704134),(271,1035923583082487942),(272,5172611194367829774781917111812148),(274,31435871794173687508795433),(275,15238406774648604123174),(276,614083548268970799760117268496),(284,1035925232752582793),(299,1769972931565568044),(303,1148557008301383839),(305,3300654586388159897199520426408292892664807428),(306,96718788507646094452588575),(307,102266259734690),(309,589390329183399888683369474849117122478086),(310,430166095800033789939768870539885099122716),(311,1157563654041583720),(312,285877396580009604290185408178834670973199220893433862),(313,4132561614353581309989),(316,128452353101016640017170444),(324,2596462900193605457090606491222064),(330,7261835529744121302002566739337252),(331,886396201694690895436865437737),(335,130870278536229392593764366),(340,8191183131675536392351),(344,72544367756494956485935263),(345,77378373727310567179542673),(348,14610298719827592028177),(349,14610330271413866733609),(353,9335079443514820132892),(361,5192928266292323131893085883310233),(362,344402313252265481938918461655029602459784),(364,9150454357554480742416),(365,1085473625552068770),(366,5192923324203904678766434235728031),(377,2292187139941694766760776815820844),(378,5192923328738372621993826374189200),(379,42374010718423070628588277027338059912),(380,1080969475564830864),(381,139653010940062),(385,1860040526267899959),(388,126035018168808969754673205),(398,8301940157860812152985),(404,9297983271398567780501),(405,136901949841589),(413,7748766872353378643851472991404070),(423,14093889002891697954875),(425,734156016010969188),(426,126035017979635242799349786),(434,11363433064927097757716),(435,106390194929471083222982688),(436,2596405950115504615703200405790728),(437,77077322904561673680732317),(439,1139514621251829917),(440,633898145016036472505312231584),(446,864795044384989340),(447,5172640914599920939915467216363668),(450,14610298723676822274079),(459,14093889002891697938463),(461,6450061288954461647977677280567326),(462,869299743725289634),(463,869299742987010207),(465,100067638149151),(468,7969862735736350122120),(472,77077913371508819166044296),(474,100617059352735),(475,347130055658815803393863585041862202990745),(478,792320313167186490822284804117),(480,1144019871287582878),(484,8301940149613870915732),(489,314470925933212749246006288401),(492,9445881505703014146225),(497,9482495749782144164006),(512,633898146196754203357199204505),(513,896305396087570564),(523,8892362091551219982469),(524,112163609419908),(525,125358017388676),(536,113263121064070),(537,126457663250566),(547,38387564205343481669427208),(551,574474001701291445070431912105),(552,348491019297558255501354711452405118402729),(563,1837526928123871308),(565,923326993851793540),(567,1567305453124837404),(568,932334193106534532),(570,27447975940),(571,986377388634980484),(572,119860593524899),(574,1032553218662287141958863921200),(577,14093889002892771729467),(581,128452353245149422426816524),(582,9408839379524223492253),(586,71637415128356456089854150),(587,68916040581963605934817412),(588,594282856124500891624589729940),(592,13135613061535890161741),(594,9187518990184724463785),(597,15302303844),(598,1860056472676327497),(600,9445746396616225054880),(602,77380661308242536426627217),(604,1153061707776057478),(605,38552277347015212295478140490153599112),(607,12027736547755672788998),(642,29319919527915765629190164),(645,30528218014090309706874897),(646,38689205310393583990472724),(658,7221399456603135280277596391374876),(659,1837537925454864445),(660,15385134048311526514714),(662,9445746396066468855963),(682,14610393321811267543116),(683,12987084341976248877087),(688,316932297389292598356305248281),(702,9445881506804203503774),(703,11363649242107861958661),(704,8892344073304956797065),(707,633883637758609121719283343517),(708,21194015196242694904194608757242639118197447901209),(714,12987084350772744921120),(717,2854842513307583069908455193471538873542910088),(718,42706479959300762533138992950764019733),(730,756685010740740136),(732,12654934852911363571780),(733,56498437048157087273283575257208340486),(742,68628007664878109266551626004615806982),(747,59489240672820323180530519413730222121),(750,14093889002893577035807),(751,131404995559591),(781,1148550411634647238),(783,1071983720276615337),(786,77380661380311127124451497),(792,1085493417432424617),(805,4021840617514677665836),(807,111225898279994892218916935),(808,11363487112520941248532),(809,70125999477814051338330248),(810,14062228303201507921507421541137067526523872731951284214726660),(814,1639371844329504812),(815,1639370194458083372),(824,1080994217999302828),(825,1135037413527748780),(833,572014334193557566),(836,13503521126143398363182),(837,13503584177088541343790),(838,5172640916414822477991840629104788),(848,1080995317645164718),(849,1144046262788145326),(850,1144045712428351662),(852,42540407648899576547660432254075469844),(853,3837337142482669436936),(860,128453091209504457738551344),(864,5192928284428313670220789434302621),(880,3837377681476855341064),(888,272378244514577812723161440294),(891,56826647010269317581829547861433589766),(892,1121523314164293729),(895,972878685320454165),(899,1022658160017017101776014655532),(900,1783494729926393914),(912,5841613759645180657457954581348376),(914,1153061708514468047),(919,349852647469084756942318556027249721770129),(926,58492969205796342282920799863919149062),(937,136901949841561),(946,981897982156013608),(947,141303955308656),(948,111229919737759704493654064),(949,8191075032088595030158),(959,631425591512773650771705577574),(960,1950087779065298969),(961,186923755470925),(962,216055242866692),(963,316932297389292598356305281056),(964,218254266122244),(965,1751958533056086060),(966,222652312633348),(967,224851335888900),(968,27985150020),(969,1878070870179274802),(970,1153061708312879287),(971,20871626822),(972,128452426897000134244352014),(973,97021019899522999416127536),(974,77380661375783884843049129),(977,2416905),(978,3350793),(980,12752183335),(982,108205871442476532694311013),(985,3449113),(987,3514649),(988,3547417),(991,13208440776058035019849),(992,302085178237061578533451833364),(993,41209982773048835322558027309007839285),(994,3547421),(995,3383583),(999,6957322111300059161226506520027230),(1000,421971238626475815890386589443662727397380),(1001,1319612968828518444),(1002,2028411815737883735100150828384262),(1004,3252519),(1006,3350823),(1009,2941225),(1010,3481897),(1012,3547433),(1013,123322977864099390663901262),(1014,1769972933713313868),(1015,1783483730447679532),(1016,1819512527466643500),(1017,1842030525603495980),(1018,1824016129241759820),(1019,15237560095721850101786),(1020,229256362475570),(1022,2548009),(1023,160950945671151468505186172948),(1026,3547445),(1027,38689795655752886191358025),(1029,3137847),(1032,3547447),(1033,38690312250155892734410802),(1036,123615026522595933922115614),(1037,6004321182859828938078344638955526),(1043,3547457),(1044,262474119257666047147497807878),(1045,30225949719762040749342724),(1046,262473514794756239832910438404),(1049,3318109),(1053,316951037621258186405846327304),(1054,3481929),(1055,1035932930072174726),(1057,1801509128435875898),(1058,96718788228420168441004071),(1059,68009493773195773224362132),(1060,38094813540107379172097394368045831145912103239686),(1061,1026900988382969956),(1062,900800198816596040),(1063,9408843892471847182400),(1064,277330608654923736974124187664),(1068,2941269),(1069,8006751703237483102272),(1071,3514709),(1073,5050877122664404244019475462537284),(1075,38688024583643434395533329),(1077,96718788228420167501348881),(1079,138548264091780),(1080,1144034165945630846),(1081,3911146643922805268484),(1082,631425892895669319290288210022),(1084,981897982156128310),(1087,66499000599473590939918484),(1089,3514721),(1090,5152358504997671086913338638663710),(1092,77077323039681759478480920),(1094,4722803376017522294813),(1095,3481957),(1098,130857387212871),(1100,3137895),(1101,3481959),(1109,1135017066924613713),(1110,77078355922229802355146912),(1115,3481969),(1116,869295344739147911),(1119,227057339220018),(1120,881506399244266231986032812052),(1121,107598382910851808959569961),(1122,126034354072493372836585513),(1123,8892371098750474723463),(1124,1134992872366907445),(1125,1026930674324283433),(1126,6247244619348885847475056300572676),(1127,6247244619348885847475057709973510),(1128,1117012568181407864),(1129,89469698030808369585266705),(1130,1148541615004549255),(1131,4685968444011913281567),(1132,3137877),(1133,8523817025),(1140,711654512695975969),(1141,348490354683528173579786881487005587505272),(1149,1540300898059296847),(1155,8892344063958369771673),(1161,1040435979876753577),(1166,725163659088871452),(1167,140204444623079),(1170,1148557009174143198),(1172,6825997952931338715164),(1173,495231632537542992135985823772),(1174,9408668240540165521570),(1177,5132063715085862408430877877370901),(1182,20737392660),(1188,711649014467035166),(1194,127558852591655),(1199,633902075796053850299794063534),(1201,972878684849610761),(1203,77380587593332632860598448),(1205,1139543210634780829),(1207,77380661380311127124476073),(1208,125359158239381),(1210,1148557009375518910),(1212,108203546837467422882455593),(1214,11364045558875070693396),(1216,13208440776058035019846),(1218,131953610063903),(1219,11806492703663698731025),(1221,70126110225834137407889544),(1223,1035953266741813289),(1225,633895424932924320242417828000),(1230,12282282047),(1236,139100435546166),(1247,30225949715258441121996806),(1253,8855464075059792781364),(1259,84627353316456134523125765),(1264,9372026978707803414633),(1267,626466574553583014687113920536),(1269,12885721152),(1274,8855464076159304409142),(1275,9371972920119112179817),(1276,8412616104406569263134),(1277,1080989268317249641),(1278,8412616117600708796470),(1279,1144052852475240513),(1280,1116972980930379896),(1281,1135039062794510441),(1282,1080990362527146085),(1287,11363487112520337170452),(1294,93091014645392451370721300),(1300,16979419236),(1301,11437733496661043765301),(1307,16979361844),(1313,11363649248705133256724),(1315,945824880326154566981942403105),(1317,8121016393),(1318,631425892895399069774387585172),(1325,188023401332809),(1326,188023401357391),(1327,8855473083358559150134),(1328,115457138711699237825658942),(1329,2892073),(1330,2892057),(1331,1148524020670759074),(1332,69823103940122639177228424),(1333,115759370103550851404333104),(1334,3416421),(1335,3023205),(1336,1387141674538803225),(1337,1387141674270367769),(1338,3383639),(1339,2810185),(1340,3383607),(1341,1153061705091571887),(1342,633902378470230605125892980893),(1343,1135044007711547416),(1344,3383679),(1345,16710443045),(1346,833231906056503320),(1347,1067452075250319412),(1348,1482872),(1349,141303955062848),(1350,1134995623226376222),(1351,8302007711854551572616),(1352,833250047998459944),(1353,13208364209916567396422),(1354,977365239832772680),(1355,977347096280104984),(1356,2039860),(1357,852020),(1358,633898145016036472503902929055),(1359,463926293265350729),(1360,9150310206077084893214),(1361,22884892742),(1362,12581255954760372453408),(1363,869283245211238424),(1364,267426484283635801780595769380),(1365,633883637574105654933947916441),(1366,4722938493354742628384),(1367,14130782474546442797088),(1368,463926293265195028),(1369,51681744683028),(1370,141295700869184),(1371,2941271),(1372,2287643992259098345492),(1373,1153061708514517182),(1374,1153060607592603709),(1375,9445854480807251869865),(1376,140200082071711),(1377,3416405),(1378,2892117),(1379,833201119059836952),(1380,12654903335411828523040),(1381,4722803383716721246240),(1382,1044962120432017577),(1383,11843386209406458396704),(1384,2596388618047743710802222395031584),(1385,11400664334043095466032),(1386,115457138711704185023766583),(1387,266420790077967077047208614461482521132759274534543428),(1388,3137857),(1389,8412724170455587283040),(1390,1121528813467541688),(1391,869296994543542434),(1392,6826006960130593456158),(1393,8191070527389791625358),(1394,1873515038850056200),(1395,77380144799410671112683673),(1396,1387138925356941332),(1397,3137905),(1398,13614192579538177507398),(1399,9445872508951536042172),(1400,32039854985043497118449708),(1401,16979525684),(1402,1044936280432255139),(1403,633902378470253129724186722479),(1404,77380661164109754017243289),(1405,855785096552456327),(1406,1135032463845695593),(1407,5192923329041194566386265514852509),(1408,127558852092039),(1409,3416373),(1410,833258850064728118),(1411,9445872508949925167261),(1412,2793781),(1413,1535756613347213332),(1414,306273915075067924),(1415,306275014788022292),(1416,3984965149814424305732),(1417,3837377684774584614932),(1418,38689352906870769209049105),(1419,8855464059666629992472),(1420,855785096552505513),(1421,1148522920622260386),(1422,2596428234244067602451461721817108),(1423,4503239691822622491081436701073556),(1424,1044936279962443912),(1425,1153060607593250925),(1426,3383655),(1427,14093889002891899527230),(1428,7121271962204766371976),(1429,77380587593335931865440432),(1430,9150665995397530320961),(1431,9445746394416664543325),(1432,77380661308242536426627225),(1433,139099496022056),(1434,77380144857964063808397509),(1435,127005942538409),(1436,77378373745326614956466321),(1437,42374010715938123606370406758729515144),(1438,999920078253432979),(1439,15237506058024618049606),(1440,72846340749789059542712456),(1441,337596998525039712991984757408127377375352),(1442,77380587593332631719485609),(1443,633898146676301985933656662152),(1444,72845197092194933510815880),(1445,77380587377133459179020441),(1446,7969898750789071044753),(1447,1148550411634270377),(1448,12857049289935919247485466062770560836990162409376494934990873),(1449,7121289990348647751840),(1450,16912924697),(1451,2793769),(1452,2531625),(1453,11400556238304780271652),(1454,279804976653788186214161260582),(1455,9150490359409638965264),(1456,65288783422205409042309253),(1457,11843278096073809510408),(1458,16912924824),(1459,3449175),(1460,38690312250164139675861062),(1461,9445818464106941358256),(1462,96718788507663686974177311),(1463,3449161),(1464,2596405950115504647231148992495624),(1465,67798376512288981639574313704230584382),(1466,316951037953259041289128001574),(1467,6936846558870508033936546781511684),(1468,77380587593332631719485585),(1469,1387141674270367780),(1470,1144046255405473857),(1471,188025011970118),(1472,4722938493354809802784),(1473,2793801),(1474,34155991790806899238707220),(1475,1396149973036736550),(1476,62871706505693199774892168),(1477,107598235332395619655786537),(1478,15827882929327721644112),(1479,3514711),(1480,2810167),(1481,89464348029142593159110694),(1482,89464680070535919931039782),(1483,11437553318590417379366),(1484,186923486715933),(1485,107598124629397786098835497),(1486,1837526928593756238),(1487,76775645023141753464889503),(1488,113260906135695),(1489,316932297389292598356305248276),(1490,9445818464106941382829),(1491,188029844054113),(1492,633901471333153050184327495884),(1493,3514697),(1494,2695465),(1495,279796513545776008663348224020),(1497,106390158108042180115562513),(1498,186923755470921),(1499,572010485164589076),(1500,100066161770521),(1501,1135030812497756264),(1503,5192910949639215013315020124127256),(1504,519972726879294641713184756069170202288172),(1505,10957942493868265701408),(1506,99136086609449551411879944),(1507,99136086609449551411879961),(1508,8560262138234817019985),(1509,1387138925356941337),(1510,972878685320454153),(1511,106692426456441132325404720),(1512,316946806196426611263359426577),(1513,12101573074642065236038),(1514,9408974485865320161375),(1515,2531609),(1516,89464680070542517336350758),(1517,77380660763244851926630473),(1518,1387137825643986969),(1519,279803768023161506162335227924),(1520,71333560125763489279221905),(1521,22079373332),(1522,14093889002891697963059),(1523,2793753),(1524,18858147860),(1525,186923486912580),(1526,213856219611140),(1527,1144046262788087982),(1528,58337607600940521033564319),(1529,27985149972),(1530,186923486519316),(1531,2810165),(1532,257506036793989633953746812936),(1533,1148548761762848927),(1534,141303955833015),(1535,89464237222577360865640456),(1536,66497856775239681491280019),(1537,12655042948649678667808),(1538,8523260544995784310824),(1539,572010483688054813),(1541,1035937876733272169),(1542,115457138711704186299146334),(1543,3137893),(1544,484580867991049773952791543767837090103332),(1545,127001042673703),(1546,13208332683067894718505),(1547,186923755315220),(1548,77380144848956314797605031),(1549,1144050652847792159),(1550,869298643609600157),(1551,139654889455711),(1552,109413756493959),(1553,1612345298226061350),(1554,38387490413869084560539692),(1555,3837346145833432154120),(1556,77378373754333815083688096),(1557,2596428236965737314760591606677542),(1558,124524082295756912652320816),(1559,7969822193993922060423),(1560,107901352276055761768742960),(1561,633883637574137177382560465053),(1562,633898145016018457555637633181),(1563,77380587521266241387438240),(1564,12349530151),(1565,12987084358469326438480),(1566,9187564043226247266488),(1567,127558852329543),(1568,9408924972111030050985),(1569,1040432681274695839),(1570,633883637721715641268445642897),(1571,855787295844065437),(1572,1148524020201087142),(1573,5131994375935777747448446611333268),(1574,125737731121362259957006409),(1575,10957861432924001845286),(1576,99136086640974748669059080),(1577,11400574283493642354724),(1578,127005942538375),(1579,131953610440816),(1580,1076464776895717551),(1581,1153061704688918703),(1582,316951037510537185169835950112),(1583,13208364209916567396390),(1585,63477898356985087765374372843675770974),(1586,9445602261634725044384),(1587,1148519072331563170),(1588,77380661164109754017374368),(1589,140200686059703),(1590,1135039057156775977),(1591,633901771793477301443631530144),(1592,633893309312739995191319216287),(1593,2596462899286689726949350430982182),(1594,1139516821281816738),(1595,1135039056150732865),(1596,16912924703),(1597,16912924830),(1598,77380661294707545201705119),(1599,126456052301926),(1600,138553767559237),(1601,9334881264245125464164),(1602,99136086640987943144554504),(1603,2596428236361126799469441228079136),(1604,27984953364),(1605,262474420308376188456381071364),(1606,10921224649951651635236),(1607,5192923328738667914020240177209492),(1608,15053052129185513554001),(1609,77379554481080115246923921),(1610,6896281739058852409700938039074822),(1611,13577380161132121882672),(1612,633900262407274883261901570200),(1613,106115221610655),(1614,1117018059497611305),(1615,186923487027268),(1616,1153060605445120093),(1617,869299739899117598),(1618,572010483352313876),(1619,4722803383716720934932),(1620,10921089541962830520356),(1621,3992170989362809710471791451314379272255111269),(1622,1148557008100139191),(1623,77077913200374231879385247),(1624,1148554806459359385),(1625,174245675832670024294448434512366391164934),(1626,4722803376017522270225),(1627,4132561614353581309996),(1628,4132561616003654074417),(1629,911162558709718157057434591273),(1630,1639371844329504817),(1631,1153061707239055519),(1632,1153061708514517214),(1633,1603340298196131876),(1634,1612345848116297735),(1635,77380661380308928101482672),(1636,13134568226422474448964),(1637,12396716470724299653136),(1638,1157525167309062198),(1639,13134550210374026240036),(1640,5132046386947922168615372374401169),(1641,1720445434923409502),(1642,141295700803648),(1643,76473450434699699231654041),(1644,9371972933313453039716),(1645,945892580209095124489345818656),(1646,10920940888539839766533),(1647,1026940575633997924),(1648,1135012667871666273),(1649,5192923328738667936540987093131412),(1650,14905446628855839596585),(1651,1071984270166646959),(1652,1085495069048758447),(1653,9445881505702342918306),(1654,6789163014883852361861),(1655,9335169515514481582200),(1656,1950081180787482629),(1657,9408924972108614082722),(1658,70124486763719268796407943),(1659,9150670547930928717944),(1660,1148554810352263390),(1661,2941239),(1662,11474451344426015637566),(1663,8486331036854822174854),(1664,316941969976531196553111699464),(1665,15348127970173423058976),(1667,8560329690579020873862),(1668,9445881514498435940514),(1669,66498889919009148548358277),(1671,1135039060378656865),(1672,1080995317645164735),(1673,229254684581956),(1674,1720445434923434075),(1675,1153061708312731807),(1676,77380661380303426583543967),(1677,9371702663459204046949),(1678,74961444515344891086233720),(1679,3837377684776195489828),(1680,11437445232199360462895),(1681,13208337187768711651407),(1682,1144037461258649695),(1683,122608969900166),(1684,9187564043775398912184),(1685,74960190042177784287101048),(1686,77379554463060768935116959),(1687,67102983767833649421090950),(1688,68010157747890537750462598),(1689,77380661375804227284615342),(1690,126458804101254),(1691,103372603323447410662047814),(1692,495230423574843420504071676036),(1693,76473450290564718738555040),(1694,15790989457674050715710),(1695,9445746397715736297565),(1696,1148544913472086175),(1697,77380144830940816776732848),(1698,7969822202789545279623),(1699,8855464068462723014696),(1700,1148557009173881022),(1701,229254684385309),(1702,227056064118857),(1703,1135039056150732897),(1704,8560194582591139020881),(1705,68623991745296475396497139308222201900),(1706,5192910949640395816626914482954360),(1707,53199193144132843315724369),(1708,77380661164111953577377951),(1709,229254953140297),(1710,4722803376018327773213),(1711,1121527164670107745),(1712,38690312209626244867235902),(1713,12987084341975510949919),(1714,131403989049519),(1715,38689205319407380113596436),(1717,9408879915221015519407),(1718,104465954168871),(1719,1121527164602982497),(1720,3911115110478942248964),(1721,12654961887705280823366),(1722,3837377684774920159252),(1723,85839452097665674579779604),(1724,77380144848956865694474416),(1725,3984965149814424109076),(1726,13134590746619634556964),(1727,77380440019376194692128928),(1728,869295344739205279),(1729,1121523316177100897),(1730,1535760461839351828),(1731,436882152760950813),(1732,9445881505701805949087),(1733,227057674756166),(1734,76473450434700800018350225),(1735,1071984270166843593),(1736,1148545463832142025),(1737,8302034753247350358097),(1738,8191295734861366821023),(1739,1387144422915194909),(1740,1139540463197888669),(1741,70124486763719268460863623),(1742,9445881516149314142367),(1744,4501446939737518915604),(1745,436884901674262557),(1746,7969862735736215904404),(1747,9187451432340278157460),(1748,96718788228421267012976657),(1749,1121523865665151129),(1750,72846304040972138493558980),(1751,911162558709727164256689332265),(1752,96718788372538105765691423),(1753,5030634338929663708397150567071760),(1754,77379554490089514531528857),(1755,77380587521269540660175005),(1756,70124818773587398310961287),(1757,477901681466873220910678270105),(1758,1878068121399910453),(1759,1387141674270367764),(1760,111225898279992691584786471),(1761,68010194893607205894095007),(1762,306277763567206420),(1763,316951037510550711912844738592),(1764,62871706577752443885592712),(1765,77380661380308926490812592),(1766,1148557009375060127),(1767,8301940144665598787719),(1768,12987084341976315985951),(1769,127005875314841),(1770,8892344063958235553945),(1771,70126220762173494038659208),(1772,7969898764533436194951),(1773,1148550411634614494),(1774,9445746396612466040913),(1775,3911115107729827995666),(1776,76170296457923878064431240),(1777,70126220834231088076603526),(1778,108203546837467972772864073),(1779,9187383873398870638745),(1780,8301940157860812161177),(1781,14647174191377277050886),(1782,140200014823583),(1783,633901773527633376707089768596),(1784,421967749342156982835704534049042907316228),(1785,1540300898462081103),(1786,77380661308244735383117984),(1788,4722803383714103681053),(1789,1013431426018943123),(1791,9335137998564367016093),(1792,224853684822022),(1793,886440028281417914968601043017),(1794,1080990362527146057),(1795,8302034719708084838542),(1796,74961665786202333346168977),(1797,1040457421293019305),(1798,9445818463007429492817),(1799,13134550210374361751588),(1800,101167352062087),(1801,1032535084037082625523725967380),(1802,747675612596985927),(1803,72846082459332233862955144),(1804,12349530175),(1805,10330361346455935025169),(1806,61147084234343095743297911228283338828),(1807,8120967233),(1808,14093889002892771991614),(1809,30830486416546749686530052),(1810,12987084341975510999072),(1811,10330307299411780313096),(1812,6789163015433339699335),(1813,9445854489604955504793),(1814,38387305910391852656607276),(1815,74961665786207281618296980),(1816,77380587593330982452273328),(1817,32039854985043496782700550),(1818,74959193782878819228614776),(1819,70124486763723117422649479),(1820,628942455813101224312129699972),(1821,38690312209622946198134854),(1822,1010197761594244616923837104148),(1823,194070715285577),(1824,9150292209824074612856),(1825,841831266569043630429194067974),(1826,30829305680793252013326340),(1827,1135008822264774680),(1828,74961998030262588937085009),(1829,7383678542890939560975766636560425),(1830,316951037621258201802096492582),(1831,21761550277852453192908804),(1832,16913473636),(1833,21103644529454774388236772759101038598),(1834,14093889002892771844158),(1835,21270224078386015904499766872292966448),(1836,911162558709727164257830248496),(1837,576514084724539412),(1838,77380587593335931865243849),(1839,32039854985043494433767428),(1840,122105418783589787157012521),(1841,12101532540046328537156),(1842,86871619592216),(1843,633901773564580930594388123824),(1844,4706086065340196616688798272528408),(1845,11363649242107862130708),(1846,8560118009301034123397),(1847,262473817026211143490002370566),(1848,71939646596761015184359593),(1849,14905446628856040955950),(1850,9445800424966601416864),(1851,881445952805698018997334089749),(1852,68623971410881299545259902030397480966),(1853,1783483733065326668),(1854,9187302802008508219551),(1855,1135012667871666289),(1856,32039854985041848588976134),(1857,402911604487672144803172735527578599833606),(1858,77078171598925695356076152),(1859,106390195064589518612693065),(1860,38387195256937462955900969),(1861,32071479511750318217087240864049373339),(1862,140200686051481),(1863,1148550411634647206),(1864,89464348029142593159110664),(1865,2150190460838805019490860472279079),(1866,70125667467947571359719569),(1867,11437445230550093045801),(1868,6936846558870618714400991052185604),(1869,122105418783589787358388268),(1870,13614273640482575450192),(1871,89767428043307229095829545),(1872,626465669077027717390013841567),(1873,262474420123940274566078980100),(1874,12101532543344930529348),(1875,419245490346004150271289614525277229457428),(1876,257522055762161382530610438152),(1877,8523817073),(1878,8523817057),(1879,74961960853020726354821191),(1880,32040113307015620289675268),(1881,6789163015433608175749),(1882,22952861790),(1883,107598235332395619991330857),(1884,89464347812967061796225029),(1885,77380144857966262361653417),(1886,633900261816965561000775581841),(1887,534850247008262335703626612870),(1888,229252738228249),(1889,77077913403062607148753104),(1890,96718788372538105765691417),(1891,4021840617514677608492),(1892,55616823417928518548480145),(1893,349852646556287192490701929761965796819079),(1894,279807396018245097444260397102),(1895,38690312250164139675861065),(1896,11363649245956354228265),(1897,14130782456952109105200),(1898,1531279403542552601),(1899,14942110420226847948804),(1900,1121528813467279513),(1901,2105465),(1902,188022797246543),(1903,15975173135897138167840),(1904,68010268698594047796912273),(1905,2150079035656061487387155575750660),(1906,27447730180),(1907,127006345191593),(1908,14905541226988472623148),(1909,1148518521636118681),(1910,26642669572),(1911,1044962120432017543),(1912,3925312307085574264795925594679528632835317780),(1913,96718788372538105765634065),(1914,106115221610668),(1915,139098422280216),(1916,15053115188926749458508),(1917,8276168943170207741596599920943166),(1918,139101106634816),(1919,519972726879255022190654491360937594175532),(1920,72846230253987597116801177),(1921,60487095108637490171915278097915912212),(1922,77378373745326616365760671),(1923,139103254118496),(1924,1135012667871715449),(1925,76472970373431441928667166),(1926,77380587593328782958895257),(1927,9445881514498435940416),(1928,1148518521837502528),(1929,1639370194458222636),(1930,27038962371691806019827908198121344988148683292676),(1931,2292090563389149884055163708162052),(1932,102762384340328391255310340),(1933,139654956302436),(1934,224853684903957),(1935,77380144799411770624311449),(1936,1333122667058069511),(1937,139101643505736),(1938,5192910949640395843681497596010648),(1939,139104327958628),(1940,138549069095007),(1941,302088805383626460474229825556),(1942,221503179748899274914328829243059228672316329710108676),(1944,12101532526851450544135),(1945,5192910943897813453810708473708568),(1946,633901771793499819992463720608),(1947,138553096519884),(1948,1135030815786934473),(1949,16912678967),(1950,623989788998452445540180819998),(1951,138550545940501),(1952,224853819301909),(1953,8301940157860812103828),(1954,633902376256405123706484179104),(1955,9371774752392544764006),(1956,62870599701049876713406600),(1957,633883637795511625312764182688),(1958,136904701305001),(1959,77078355922229801415622816),(1960,631425892895538694557646733465),(1961,16979877988),(1962,633883637721715641268915421344),(1963,13134568226422474448932),(1964,9408699767386824523935),(1965,1085469776657326242),(1966,596747854320938922644857962632),(1967,2576145827664243249198765936328748),(1968,72544367648387123878633639),(1969,13134550211474074664996),(1970,1144046262787883087),(1971,614086268979254249330001223701),(1972,8043708269822064345128),(1973,1148556455794106393),(1974,631425891714906540893229228086),(1975,1842159169135091718),(1976,7121262956101197283358),(1977,224853818916868),(1978,9408839369072419717160),(1979,860288145685758111),(1980,139648178307127),(1981,5132006761079010997804750182015129),(1982,633902376256405123707423760546),(1983,1992487067235167412230),(1984,106390195001530327535157265),(1985,631425893485956101556804010141),(1986,5172640919436952465024179795992712),(1987,1153058407294771353),(1988,77380144857960215047700649),(1989,1148524020133863583),(1990,841829452516190867991543562246),(1991,11363649248705133297709),(1992,122105418783588687511142444),(1993,7084378487252560166976),(1994,8301940157860208124039),(1995,5132006769842911488232822955737235),(1996,69288585408782522452176451848590475270),(1997,1878058226131181645),(1998,4259616578594999148371789269534631863773618204),(1999,37887217118773965873809306924312830088),(2000,76775645023141753464930473),(2001,3911115110478741282841),(2002,572010483352510493),(2003,869295344739180703),(2004,76473450434700800018735264),(2005,596755108134178590791965081757),(2006,549700692219197857197966221469),(2007,574473093789347045242760929446),(2008,828762948294164639),(2009,911162559226249511320072757295),(2010,32040076413534073967386652),(2011,3837386689775151906824),(2012,1135008273449427046),(2013,42540427911504256740588207183569895581),(2014,8301940149613669589140),(2015,4259864331906056291720543572772129296443834374),(2016,5192841612906834458155394917990440),(2018,633883637574137177382560440473),(2019,8302007711854551572628),(2020,9445854485755054194857),(2021,9187491959789122166932),(2022,841831266569043628776705114118),(2023,849265557261980495376026419238),(2024,574466445287720547932240683174),(2025,52289952813443190748561454),(2026,1085495069048692902),(2029,1044962120431878255),(2030,72845197051657589062140040),(2031,77380144799410672119316625),(2032,74961702855362755492569208),(2033,262473817247639634066113339420),(2034,76473450434699699634307231),(2036,62870525954606528277364872),(2037,4219201763848670492047683966058632),(2038,9408956492908697215096),(2039,1589827849979469901),(2040,174243349318586600186775020125132002074648),(2041,1144036914724708510),(2042,345768926515665459991283141704777471303812),(2043,571997214891462477152714293383),(2045,9408956471466810867737),(2046,1135000025098764425),(2047,32040113316021720032788484),(2048,41376927459830768032759462162523799705),(2049,194070581051465),(2050,103065649060649288382251081),(2051,38690312209625145557090377),(2052,316951037621289728649359769673),(2053,3837377684776195563556),(2054,122105677222655503525879854),(2055,8376897640729887314501245893492740),(2056,38690312209626795227226185),(2057,484582529668026324990156553190806934372388),(2059,38387564205352827518263364),(2060,500916914047723784443424059446009968771076),(2061,74961001793487122862399608),(2062,74962182511230070920511590),(2063,186918318972933),(2064,9150454352606141546608),(2065,633898146454504163350233710665),(2067,8892375604549394178212),(2068,1153061708514517087),(2069,77077913191360984840945823),(2071,3726548577904117317637),(2072,16913465448),(2075,70126184012810428085223493),(2076,16912728089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218a3cec3410f39 0x18d451e8c810842 0x28541a08dab0c52 0x301c7e2893890c7) (w 0xc142528a3d0842 0x3e1c50a89910682 0x1545948c7a9763 0x10245588fb701ae)) (q (w 0x1b6c56b4b29942a 0xe041cf872b0516 0x31ec0d881cd07fa 0x2174540883d111e) (w 0x2aac49c8b9910ae 0x28f46af86750d26 0xd0431d82eb1652 0x288c5d8855b1322))) (q (q (w 0x3e1c50a840910c6 0x17e3a1805e95af 0x17c5288ad71ca1 0x218c5118bb113ba) (w 0x2a6c48c8f87142a 0x40c401e83c304de 0x1aa407f8f3c80bf 0x3941828b550786)) (q (w 0x17c818803d04de 0x2e1451846a99536 0x18a431a8a51147a 0x10d428e87010c76) (w 0xe9481c451d9446 0x1b64339828b07ee 0x3594352846909c6 0x16dc1758451089e)))) (q (q (q (w 0x30cc0d5903888a3 0x29443a181931272 0x156c38d899108a2 0x28c41a08abf0c7e) (w 0x285408189dd0dca 0x3943548a230a3a 0x9bc54d805f0222 0x17e818803d0682)) (q (w 0xd7407582fd1b89 0x32047a289390012 0xc1437281c706d6 0x3e1c4c883410786) (w 0x24e429d8bda8013 0xc142528a3d1f8a 0x3e1c50a89910682 0xb4a1b5c0091446))) (q (q (w 0x408c51e42d3837a 0x1412228c63b123e 0xf6447a8551032e 0xc4c0ec825105d2) (w 0xf6629d80eb06ba 0x5f40d88f290b1d 0x15431483d91e8a 0x13545c28c85147a)) (q (w 0x277417e845114a2 0x3e1c50a840906d6 0x2184402853b01d6 0x2b0c43e885d107a) (w 0x264416989391732 0x260048a230682 0xfdc29d8c1d1271 0x1e541758b511aca))))) (q (q (q (q (w 0x24644c883a70f3a 0x2afc3728a310012 0x2d541a08a590c7e 0x2eec511851d142a) (w 0x28c4004891901ca 0xd0402f8a590dca 0x40c41378a9b007a 0x109c2128e5e8013)) (q (w 0x3ac2ce8936807b 0x9be59b8a3a80bf 0x142442b8b251bca 0x293c52b840900be) (w 0x226453043418dea 0xe4c137836b9bca 0x293c1a089590ad6 0x1dc43b68a5713de))) (q (q (w 0x2454d8a210eae 0xd0637a8a130e76 0x102455889631f6d 0x1bd4509826f0ab6) (w 0x28ea1ecc5850a36 0x2cdc228c6f51fe2 0x295c55a8755149e 0x2a6c18b834107b2)) (q (w 0x284c48b873b0012 0x6941ea43418dea 0xafc33f87c9034b 0x41c0868e4517da) (w 0x209c40888b7172e 0x7a4430885d06c6 0x102458785091b8a 0xf66085838d05fa)))) (q (q (q (w 0x2a6c085805f12b1 0x379202fc6f51442 0x14241ec8857164a 0x295c4f78a4f00be) (w 0x28843ab87710eda 0x1cec0048a9b0446 0xda202fc4090dea 0x8a402a83698342)) (q (w 0x24dc4ac81a70256 0x1bd448b8fa50216 0x352c49b42298ab6 0x14765f18c848a0b) (w 0xea4717805501ae 0x1c9a1d4c5850362 0x42c4ac459d8db6 0x1dbc52783a90ce7))) (q (q (w 0x245c39d822913de 0x38d2114c4090dea 0x2d840958e2f00ee 0x42c49b8959034e) (w 0x146c1148ab51b46 0xd044ed805f0b0a 0x284c48b80091536 0x1f5c7df405f8dea)) (q (w 0xd063748a2e8453 0x1aa637a83a98012 0x17e37a805f0751 0x24dc479836307a5) (w 0x5f40df81c51476 0xc744ac8de9166e 0xf4e37a8a4f1536 0x276c085831d12b1)))))) (q (q (q (q (q (w 0x1dc43b689ef07a6 0x28023cac0090dea 0x38bc75980ef1b36 0x38e467a479d834e) (w 0x1f260778a0115f6 0x218e3ce8e2f1d66 0x116409f81650835 0x94450086cd1eb6)) (q (w 0x18f4045898d19ea 0x309429c900a827f 0xf0418f81f718e6 0x16dc38d81d903ea) (w 0x14e461241658b66 0x7dc20e8c731596 0x1bd40b2824d027e 0x18f42ad85b70116))) (q (q (w 0x4fe2d9873b155a 0x2e742338fef0b21 0x46409f80190f1e 0x156c59b8a3b0d06) (w 0xd741c9818d155a 0x218c082810906be 0x1e744ac804306c2 0x24dc3be863d0e76)) (q (w 0x1e541e18a211f4a 0x2a6c182871b0b6e 0x3cc3e441198dea 0xc143ce81190252) (w 0x3e9449b85b70116 0x18f437a8a9b1442 0x1e5438d83c30efa 0x116409d84968233)))) (q (q (q (w 0xdbc3668f5b00a2 0x18f47ee8251049a 0x93c53c8a2a827f 0x7d418882e10ff6) (w 0x3bc500813f03b2 0x69c7178eb301ae 0x276c17e810b12b2 0x1df449b863d0232)) (q (w 0x2a6c18283c31f4a 0x1c6c045898d0012 0x1bd43ca8a210b6e 0x225c3ce85048233) (w 0x19dc1fa85d30476 0x28ec0fb8c750b66 0xe9459b8d811632 0x293c510898d0362))) (q (q (w 0x103c758413f8dea 0x7645618b130a0e 0xf84530824711ba 0x41457d82110702) (w 0x1f3c500810914ba 0x28ec06b80ef0b66 0x6f459b8eb31c5e 0x4fc4ac8df9126e)) (q (w 0x156c045873b1536 0x1dbc52787951442 0x1bd4004811913de 0x15fc3818e98827f) (w 0x20147cd87f916ce 0x298447288dd11be 0x41c2d982fd0ab6 0x22c426d86ba82cb))))) (q (q (q (q (w 0xad41748b2511e6 0xe0418c83f518be 0x1ec51d867702ca 0xde475980ef1402) (w 0x1bd40048a9b060a 0x94211dc0d70b6e 0x31d46dd82851956 0x23cc17480cf03a2)) (q (w 0x16442c681970986 0x215c5618b2510fa 0x8ec49b8b990a76 0x2454d81b11c5e) (w 0x28842ad808b131a 0x8ec71740cf8dea 0x25646fc8937037a 0x293c09f89db019e))) (q (q (w 0x156c08c89ef0ede 0x2a6c37a87951442 0x2aca067c73b0012 0x142208cc41d080a) (w 0x2b0c1888f19004e 0x173c80e413f9606 0x1ca40fb841d0cea 0x3acc71a423b96fe)) (q (w 0xd02126c1bd1c5e 0x33e37a8009019e 0x34aa142cac114ad 0x37e449b8e2f01de) (w 0x2a6c14289590aba 0x36c224bc6f51442 0x38646b18887104e 0x6ec47984db05a2)))) (q (q (q (w 0x15746fc8937092e 0x2a6c510828512b2 0x209c4c344978dea 0x358c1af88870fe2) (w 0xe1426d82d115a2 0x6ec3c4878d11e6 0x647598109020a 0x37e40c68937092e)) (q (w 0x2a6c14289590aba 0x293c4c68c6704d2 0x295c3ab8a210eaa 0x33c00486f5156a) (w 0x212473d45058e76 0x156454d8b031f36 0x68416883d48ba7 0x2c422580528d9b))) (q (q (w 0x7dc36688f31d96 0x69c095873b170e 0x99c2068fd28897 0x5e476680b91af6) (w 0x348422583810706 0x16cc2e9881f1012 0x280401d807b1476 0x38bc24680d701de)) (q (w 0x154c4ac81a719da 0xc142a8855d0ab2 0x1d54527808b131a 0x368c49b82fd0b6e) (w 0x1d5c510850513b6 0x240678ab514ae 0x149a2e9c6f51536 0xc3c2bf85071ee6))))))) (q (q (q (q (q (q (w 0xbf45818ac30ff2 0xf23cac5b31536 0x35ec20687c9881e 0x3612424c5b31d9a) (w 0x14d472d8507078e 0x41c22583831092 0x34842888a5d12b2 0x207c40488650216)) (q (w 0xec03d8a3b0f2a 0x3acc06b80ef1402 0x293c04583051c5e 0xbf42db873b0eaa) (w 0x14144ed8da3126e 0x2ad452b87571442 0x1bd454d8009019e 0x69c339444b8ba6))) (q (q (w 0x276c6d189370896 0x288455a8a9b0a0a 0x240678a570eae 0x41c09f40cf8dea) (w 0x33c1d4444b85fa 0x1bd448b805f0dea 0x33e3cd83ce80bf 0xb4447980b70199)) (q (w 0x4f446880cf056a 0x4940af830b0b46 0x11ec244847f199e 0x2ed428480f501ae) (w 0x1cec4c68ac314da 0x5342048a210366 0x3804267846682bf 0x379428783d917a6)))) (q (q (q (w 0x57c41c8897021a 0x2a6c2a885670ac6 0x2c140858959071a 0x1d5c52b876d149e) (w 0x245c02f8223150a 0x2884004854b0e76 0x19fc0d245058dea 0x391441388b7057e)) (q (w 0x2b545ba88e511c2 0x6963c487cd071a 0x2b0c0af846f1769 0x23747df415f829a) (w 0x1c0c0af85a39012 0x21dc2cb87d7034a 0x3b470081250f0a 0x43408383d901ae))) (q (q (w 0x2a6c17e850506d6 0x42c4ac81b3071a 0x295c3b68a4f160a 0x17c1118a850eae) (w 0x152c0a6873b122e 0x53637a8a210012 0xa240268fdb1475 0x13642a885731076)) (q (w 0x28044798f9705a2 0x46c03b8085047a 0x53402a82450102 0xe343b68a4f131a) (w 0x42c4ac8223150a 0x24510875714ae 0x17c39d8917160a 0x3712026c6f51426))))) (q (q (q (q (w 0x13449b80eb06c6 0xbf41118a850812 0x2a6c48b805f160a 0x3702026c6f51426) (w 0x3efc72288e1116e 0x1e143eb838d172e 0x112403686bc8103 0x204406883d116e)) (q (w 0x119c281848908fe 0x380456182fd1f32 0x1b60768bed0f3e 0x131c20f87970101) (w 0x41c086822300da 0x1c0c2d18a9b01da 0x3b43c281a50fae 0x42c54d82fd0446))) (q (q (w 0xe346b08107021a 0x1bd4026834080db 0x14dc283404d8012 0x2141b488f2829b) (w 0x1e14114415f80aa 0x215c0f488111502 0x2ac42848b0f10c2 0x10240af812501ae)) (q (w 0x42c4ac81a70446 0xe3437a8da3126e 0xd04083810d0ab6 0x146c509873b0012) (w 0x245c582804d0b0a 0x2a6c111805f150a 0x43464a41a58dea 0x143c5e943698812)))) (q (q (q (w 0x15641b4885d107a 0x4921b4ca9b09aa 0x35c1b4815f82be 0x24dc0858959034e) (w 0x102437a8a9b1b46 0x16340838eb086d3 0x4347318bd30a1e 0x2b0c0f4883d10fa)) (q (w 0xda42848b0f10ba 0xda626a8a9b0812 0x295c3aa8a4f0682 0x1342c2851b034a) (w 0x2a1439d80091426 0x245c02f8b050446 0x3f8c283404d8dea 0x2c0c5618d970a12))) (q (q (w 0x56475f8d2e834b 0x39ba1b5c1b3131a 0xd8c6e283d9881a 0x262c215836b126e) (w 0x260451d862b1fee 0x41c022850f0792 0x6944048897172e 0x6cc04582fd0b6e)) (q (w 0x158c2b385511442 0x13ac13f80a8808b 0x3cc77085a902c6 0x24dc125854b02b2) (w 0x2c3c1ae836303b2 0x6cc04582fd1b8a 0x1af41b08ec684ff 0x13dc47982d1079e)))))) (q (q (q (q (q (w 0x9fc202845f0986 0x20244598b9703ee 0x41c1e4813f103e 0x1145178637021a) (w 0x15442b385631ece 0x10d454d82fd0012 0x42c4ac81b30116 0x9fe37a8a21071a)) (q (w 0x2a043c28a610451 0x218442b81e91022 0x8a61c68509161e 0x28ec040862b1791) (w 0x1e4c46e436b8446 0x16cc3418a6108ce 0x262c5c78eb488ff 0x28ec1b5862b101e))) (q (q (w 0x1034207878f08fe 0x88c2db8229080a 0x43454d82fd0dea 0x3aba114c38d020e) (w 0x1444530872903ee 0x202443288dd172e 0x8a4517813f0c6e 0x4340838f670792)) (q (w 0x42c4ac81b304fe 0x1db452b8a4f071a 0x245108a970eae 0xbf41118a850e76) (w 0x10d454d805f160a 0x1bd448b804d0116 0x22cc0bd86b28453 0x2c443c885b31012)))) (q (q (q (w 0x32442338659081a 0x40ba0bdc8af173a 0x38043c7827f881e 0x434083817b06d7) (w 0x88c542873b1536 0x156448b805f160a 0x295c3aa8a4f0aa6 0x1bd400482290ab6)) (q (w 0x141658f88d08913 0xea637a84890751 0x3efc42b85cf1b15 0x122601285030e52) (w 0x29b432e8e77079d 0x23741298293104e 0x1a0c7df8e4511ca 0x2e5c2448539173a))) (q (q (w 0x3804454838d0446 0x3b408687850fae 0x3bea2cbca9b01b6 0x23942818b7f0a72) (w 0x203c4088ac3171e 0x236464f45a39012 0xe342d18597164e 0x165e54d810d1c02)) (q (w 0x3bec7df8b9116fd 0x88c23380250d06 0xbb47cf45d39536 0x6840fb88f31b66) (w 0x1c0c5568cf716ea 0x103428085d30a46 0x38043c287d70b2e 0x18f452b838d021a))))) (q (q (q (q (w 0x241828a4f0eaa 0x69c026808b0e76 0x24dc17e810b12b2 0x245c58282291b46) (w 0x1bd4111805f150a 0x2a6c07680db0752 0x2b3c36646b38b6e 0xb5480d46cd8342)) (q (w 0x69c045898d0e5e 0x80c383479199de 0xc6c7c7873d0b66 0x20444028a7510fa) (w 0xbf443088571586 0x1b3626d86cc8407 0x2dc24681d11fd5 0x23cc3c8857909ca))) (q (q (w 0x22c39d898d0d9a 0x1c1e0858959034e 0x14446be84bf0d79 0x200453a888f116e) (w 0x79432d82c90ff6 0x1e2441a87ef1f1e 0xe0c1c4810d1c02 0x1acc353877d0e0e)) (q (w 0xbf419f873b0012 0x24dc2c2804d086a 0x245c58282291b46 0x1bd4111805f150a) (w 0x3b406d80d70752 0x173c7df44bf9536 0x29d45408b7f0e52 0x21ec4088b970d67)))) (q (q (q (w 0x12fc1a0473d910e 0x1aca25fc6f50012 0x20443c28b970fae 0x2c3c430885703d2) (w 0x41c086838d0a12 0x7640d08db28f2f 0x1a1c149831118ba 0x7dc3598e450ff6)) (q (w 0x18f417e8223172e 0xa4e3c287d7071a 0x2e3c472827116fd 0x203c4088b031586) (w 0x174c34182931012 0x1e3c206838d08ce 0x1e5c20787850fae 0x1bd408682231536))) (q (q (w 0x80c2834271820e 0x20d413885350527 0x1e5c207878f0f12 0xe3421a8a9b0446) (w 0x2e5a138c107021a 0x202443288dd0476 0xe3408682710896 0x243aa863d14ae)) (q (w 0x8a402684350e76 0x2a1448b8b051536 0xea437a822300be 0x7dc70a423b897e) (w 0x2194359c31b0a22 0x3fdc51d87951012 0x3bc0798a010162 0x1c1c08688f3023e)))))))) (q (q (q (q (q (q (q (w 0x22c39d80090d9a 0x25646d18937009a 0x2c1454d82fd0216 0x12fc1d48223150a) (w 0x8ec3be871b149e 0x1bd448b805f067e 0x1e6e2db82290b0a 0x2c3c1b081e901b1)) (q (w 0xf5a06cc2fd1b8a 0x9e440f80990342 0x196c16488011606 0x1fbc1b08a4303ca) (w 0x103c5f687890f4e 0x368c08380d9081a 0xe2408680999536 0x2a1439d879b0706))) (q (q (w 0x293c25f8b050446 0x1bd448b805f0476 0x2c435940d98452 0x112c500880910ca) (w 0x43447980ef01e6 0x10d439d86cd0e0e 0x25646d189370116 0x164a058c2fd0216)) (q (w 0x1fcc72d82799922 0x1e42359c361078e 0x164c0d088f309ca 0x116c22c811f0986) (w 0x10743598dc5080a 0x1cec432887d0a22 0x25646d189370116 0xe241c182fd0216)))) (q (q (q (w 0x1f4c0f54791960a 0xc3c188800106c2 0xe243c88b030896 0x28bc31b80b10706) (w 0x8ec527877d01b2 0x8a42c283a9097e 0x2c1417e804d086a 0x245c02f833f150a)) (q (w 0x1bd40048a9b0446 0x1dc42ad8a208003 0x32ca026c9ef156a 0x17e36f86dd1e56) (w 0x3eca058c30107b2 0x1e2423387ef0cb2 0xd7c402857f0f1e 0x14246e2886106c2))) (q (q (w 0x22cc07e80d987b2 0x2a6c07280b1034a 0x13439d81eb8202 0x159c3b68a4f0002) (w 0x28843ab8a570ac6 0x141a114c6f50012 0x364a11dc5091f6a 0x24dc220854b035a)) (q (w 0x371442e8363107a 0x10d474085210a12 0x39408886f50012 0xb7c5f043a99536) (w 0x13dc0e88fad0cda 0x263411188f316be 0x1e3477441d1835a 0x4541ea805b05bf))))) (q (q (q (q (w 0x7640e8819b05a2 0xd84402893717ba 0x3714430835d06c6 0x2f720e8c0e50a12) (w 0xf66072830f0faa 0x141c78c89d71f69 0x7441ec880310be 0x284c09f881f0f62)) (q (w 0x39439d82230752 0x293c54d804d0aa2 0x25642b185670eda 0x28843ab8a570ad6) (w 0x3f41148a2f0012 0x408189db0a1e 0x18c6b841d18dea 0x20f42208445099e))) (q (q (w 0x3f4740850910ba 0x3ed40138a0e80c7 0x2b0c28485071e32 0x174444f8897100a) (w 0x18c5cf8a3b0cee 0x143c4ed81d10dbe 0x134072810301fa 0x1db45278a9b0002)) (q (w 0x15ac4ac85630ace 0x24510875714ae 0x40437a8229145e 0x103c43940278002) (w 0x28ea031c5090a0e 0x2a4c0e8cded0426 0x19d40318857164a 0x143c4ed83b90e72)))) (q (q (q (w 0x2a6c2a880e50206 0x15744ac80010ab2 0x1bd4013855b14ae 0x8a615f86bc804f) (w 0x362013c0270d51 0x36605881a51166 0x3ba440f82c907ad 0x6446cb8ba31606)) (q (w 0x1e3443b853f06c6 0x1424283840f1dca 0x69608080fd01ca 0x3b7472a83c50d75) (w 0x29d454088b7061e 0x218442b885d100a 0x36433e8461034a 0x2a6c07280fd0202))) (q (q (w 0x82415f829e834b 0x2ddc3f88ee90952 0x2d9c3eb8a430a22 0x237c3c2878d100a) (w 0x17c391840f11ca 0x19f40d286dd05fe 0x39411180d908c2 0x40407e81031536)) (q (w 0x16ec774881281b3 0x1e3420485071486 0x14420d2c509081e 0x6943fd8a750b9a) (w 0x10242078ee5106a 0x3f407285090a0e 0x1c9a0d2c7030202 0x2a04521857f05be)))))) (q (q (q (q (q (w 0x6944308857100a 0x1c0c08080fd01ca 0xa240cd84dc834b 0x3ba415f867f18ba) (w 0x196c62942098fe2 0x21541048a4303ca 0x10242078ee50f1a 0x69436f82ff00be)) (q (w 0x40406c846508c6 0x36654d80e501fa 0x28ec5308e530675 0x2a04288841d1c16) (w 0xd7c42b8a75164a 0xf64187850906c2 0x28bc54d80e50446 0x27bc3b68a4f01b2))) (q (q (w 0x28843ab8a570ee2 0x3f439d80270012 0x408189db0202 0x64407041a58dea) (w 0x8262428fb5105a 0x26fc10484251475 0x10746ef84851c16 0x217c28885090a0e)) (q (w 0x1fec4018a750f6e 0x82214fca2f01ca 0x14242838f190042 0x239446e87b91586) (w 0x3b3c5b48c0d084a 0x69436e8b9f1476 0x3f408089db053e 0x39407f89590206)))) (q (q (q (w 0x293c06c8a2f1536 0x295c3b889ef0eda 0x9c0048a210eae 0x69637a873b0002) (w 0x19d451d861f13b5 0x1c0c68a8c0d15aa 0x18dc5af86528413 0x66c76788f31426)) (q (w 0x26fc70581151476 0x3f4080841d13b6 0x142428884050206 0x237c3dc8ac316ce) (w 0x1c0c10488e511ba 0x36451781a508c6 0x1db452b89ef149e 0x88c51087570ee2))) (q (q (w 0x39439d86f50012 0x6960138a9b0002 0x21f42bf88730b21 0x18c4308ac3100a) (w 0x3172104c19f01ca 0x1fc46d98687057a 0x2f74774835f03b2 0x18f40728a43061e)) (q (w 0x2dfc20e8ef0853f 0x200c53a87b71106 0x28ec109829f0ff6 0x284c3c6863d03ce) (w 0x141c2028409081e 0x4442c2851f0a12 0x3f452b810313b6 0x243aa82090202))))) (q (q (q (q (w 0x9c0d280e5033e 0x2a6c37a873b0002 0xa7e1b38b7e83cf 0x215c5618a7510fa) (w 0x295c39d820903ce 0x9c00487550dea 0x2a6c00081a5033e 0x170c18383d083cf)) (q (w 0x237432e882714da 0x3ddc5f2826911ca 0x28ec10983270702 0x3b9431e88a90b12) (w 0x1024206840f1426 0x4040f386df00be 0x1d5452b80ff12b2 0x1cec4c68009149e))) (q (q (w 0x6940cf810313b6 0x2a6c00080e5004e 0x8a43f841e78dea 0x14243c6835f0b7e) (w 0x290c2bf830f17ba 0x22044028ac3116e 0x13242c9888710fa 0x3f40cf80e50412)) (q (w 0x19645bb42298202 0x2c4c6bd886503d2 0x284c81b80e50612 0x8441098a3b1562) (w 0x2b04193823f047a 0xee411486dd0dbe 0x1df408080ff12b2 0x396c4ed81e70d4e)))) (q (q (q (w 0x1bd41e1819f0206 0x9c54d80e50e76 0x4440d285850a3e 0xf8c12741e78002) (w 0x2b7c745835a847b 0xe940d583f51632 0x3fc4ed8959065a 0x79c4f783790206)) (q (w 0x64c49b898d0012 0x9c39d8001034a 0x2fc2000c6f51536 0x61c479895905d2) (w 0x9e196817d033a 0x130c21e845d1425 0x2dfc2c98055083a 0x1ee453a887d022a))) (q (q (w 0x147c43088571586 0x300a0c3c1110b0a 0x26fc77285111922 0x69608080fd0042) (w 0x130c72484551425 0x14442c9841d1bbe 0x1ebc3dc8a75110e 0x161428f81a5022a)) (q (w 0x101407e8a2f0222 0x41a041e7890a 0x2562000c6f50012 0xedc52b856b1686) (w 0x152c2a8898d0666 0x1b7c189423f837e 0x34fc28342df9626 0x2562183c85f152e))))))) (q (q (q (q (q (q (w 0x71c7bd8f4f1836 0x263411189ef150a 0x1d1480c4309922e 0x295c5278b971bca) (w 0x23ac4088b251176 0x210441b8bab149a 0x434085844112b2 0x10242d689db0986)) (q (w 0x284c2a581bf047e 0x3ac0768f67126e 0x263411180d701b6 0x8fe28785510dea) (w 0xea62848b0905bd 0x119c3c7840f03d2 0x15942b48109020a 0x23cc4ac83630a16))) (q (q (w 0x6fc0e281b3126e 0xc921ecc6f502fa 0x142442b8b251c06 0xf8e6f48a130812) (w 0x2884184823f0666 0x1102225c6f5122e 0x36dc2d68a970986 0xd8c41e89370a96)) (q (w 0x28842848dc510ba 0x34b42a088d08953 0x284c54b8c370b56 0x25642548409097f) (w 0x112c4ed82fd0216 0xc24287823f07b2 0x40048a9b1442 0x8fe2a886f5122e)))) (q (q (q (w 0x27bc54281b11e9d 0xc2648b898d0446 0xf665498d210d15 0x295c5278cc11476) (w 0x112c3a7817a8897 0x218442b8811164a 0x2e74233840d0a06 0x41c1b582fd115e)) (q (w 0x276c184850f021a 0x154c4ac8a57197e 0x8fc2ae855b0ab2 0x40048a9b0aa2) (w 0x3edc51d417b8dea 0xf4a11fc055166e 0x2a5c61b43099baa 0x323a1b5ca211426))) (q (q (w 0x2d2c2a5837905d6 0x71c06b80eb126e 0xccc11f812287a7 0x3ac3a2806c847f) (w 0x1e4c432406d9536 0x1084341851108ce 0x199c57f8a3b0b66 0x23ac2b788d108f6)) (q (w 0x38040368a4f1fca 0x42c1c6810d12b2 0x295c11f89db05fa 0x35c0bd8001131a) (w 0x24dc0df80090a96 0x3d9c509840901d6 0x1bd454d89171442 0x276c582837e80db))))) (q (q (q (q (w 0x263452689590216 0x2a141e9423f837e 0x24dc11f806d13de 0x2a6c11180d701d6) (w 0x16dc48b80010012 0x9ba036c6f51442 0x215c53a85110842 0x3bea1bfc4090a12)) (q (w 0x10743c78907165a 0x2a0416f851103d2 0x218442b880514ea 0x1bd452b8a9b0a12) (w 0xf4c202830887a7 0x24dc47983630a16 0x7141c98109020a 0x37a44ac817d037e))) (q (q (w 0xccc1bf8a13063a 0xc2637a8a571536 0x34846bd86db040d 0x1c643f887d70cae) (w 0x204454087850f1a 0x7940f4835d06be 0x2c3c6e2886110ae 0x81e1c682fd0a12)) (q (w 0xf4e696856f11a1 0x284c54b836b1b6e 0x6cc2a582070812 0x2cb2103ca21122e) (w 0x1e3c2888efb1baa 0x103c53a8a811426 0x1fec2028409081a 0x24dc1b18d971b8a)))) (q (q (q (w 0x4340838959040e 0x276c17e810b071a 0x2a6c1118a570612 0x5ec48b80010012) (w 0x81e03686f51442 0x15c42b6866f11a1 0x152c0df83b714fa 0xc264c6833318ce)) (q (w 0x245c199806d07c5 0x54a1dbc6f51442 0x144401e81330a6e 0x7a419282131476) (w 0x20143e28a7505be 0x2a6c284886110ae 0x2cec25c42df8dea 0x3d0c6ea859b01f6))) (q (q (w 0x10245098a970116 0x23cc28582df080a 0xd8c0c083b7038a 0x9640828309126e) (w 0xccc12f8c6712b2 0x44c68a9b060a 0x1bd4510817b122e 0x2410383c300da)) (q (w 0x24942ed864085bf 0x19a41408251048e 0x145408e8267050e 0x36dc246811f0e32) (w 0x26342a5823f06de 0x4760d985751b12 0x37144018409060d 0x47449b83631b2e)))))) (q (q (q (q (q (w 0x42c4ac81b30aea 0x81c16f89db05fa 0x245c00080091536 0x1b437a8a210b6e) (w 0x47608589da80db 0x8fe637820792b2 0x27bc54281c71ef6 0x241118a2100da)) (q (w 0x1bd448b8001131a 0x1124020844080db 0xb7e7008b9c848f 0x4dc40e87c702d9) (w 0x1eec0568987026f 0x2ab43c687890fe2 0xe4c084836106be 0x69c47989590086))) (q (q (w 0x24dc3a3817d0376 0x3b406d8a571f4a 0x238c6658b8c815b 0x174c5568b270342) (w 0x165c204840d0a02 0x380442a838d0e8e 0x36c076878d0fb6 0x3e6c46e416d9536)) (q (w 0x202183ca6108fe 0x14d42808c910b46 0x3b406d87470446 0xc2654d8e01071a) (w 0x234216ac54d05a9 0x103453485d30a46 0x2e5a1dbc6f5080a 0x140c2d182030912)))) (q (q (q (w 0x28ec18482d5076e 0x49428d8435060e 0x5b436688f3010a 0x1e343c488350fb6) (w 0xbf41c6810d1c02 0x3b40568e2f160a 0x2411180d701b6 0x24dc3a38585131a)) (q (w 0x1bd454d8a571f4a 0x218c13889da82db 0xf0c2db83050c7a 0x1dc095851b0e8e) (w 0x3acc71780ef1402 0x2a6c52b8fa5126e 0x812183c5850dea 0x1c643ee86571f66))) (q (q (w 0x22dc2838533173a 0x2374470836f1586 0x14c5308e4d055a 0x1f3c226838114ba) (w 0xc5c4318afb0422 0x44c680090446 0x28ec01d87470786 0x1dc095851b00f6)) (q (w 0x161471780ef1402 0x295c7d289371d66 0x293c2db8a9b060a 0x59201dc6f5060e) (w 0x293c01d89db071a 0x146c03d8a3b060e 0x3bc50080770256 0x16dc1828e2f1d66))))) (q (q (q (q (w 0x3e9449b87470b0a 0xee37a8a9b14ae 0x19f472a880b0101 0x88c29a8b9d1922) (w 0x1e3c1c687471536 0x141c10185d28103 0x9c452781650102 0x1e3c50987db1062)) (q (w 0x103c3c687890f0a 0x4340838409081a 0x88c5828797071a 0x1bd452b87471536) (w 0x3094639408182da 0xc9451d81f70b66 0x329c4ed85391ba6 0xe4c085836106be))) (q (q (w 0x69c72d89590086 0x5b4040803b02fa 0x295c7d28747126e 0x57a01dc6f51536) (w 0x1614509851b0812 0x3e3c32e85c08103 0x16cc80787fb1116 0x39747f6415f85fa)) (q (w 0x5b6660868f02cb 0x14e429a850102bd 0x57e54d80ed01b6 0x21f432e84810b19) (w 0x2c4468f8ac303ca 0x226c69142058a06 0x297443d88690b1a 0x1632138c467201e)))) (q (q (q (w 0x29d40d0887b1996 0x116420e85111596 0x1034138852319ee 0x16cc0af8205080a) (w 0x293c31e816d1476 0x36c00086f50012 0x22a442a8a9b01da 0x35cc52e42ad886a)) (q (w 0x14d45ce803d0cf2 0xc6410143078a72 0x1964408900f1be2 0x2c4443088570cb6) (w 0x20d43c482fd0a06 0x43470085b3060e 0x3fa2184c0db01da 0x234463e80b709ca))) (q (q (w 0xede4c682d51fda 0x196c1f1c3831d35 0xedc4798bd10d9a 0xc2420682710a46) (w 0x400485b3060e 0x1e34075893701ae 0xab421a80ed01b6 0x256454d810d1c02)) (q (w 0x345a138c6f50216 0x1a6c39843098d3a 0x15342a28fed11a2 0xc241b783b7991e) (w 0x1a9c1388a3b0897 0x24040808b055a 0xec2db8001131a 0x42c4ac80eb126e))))))))) (q (q (q (q (q (q (q (w 0x38bc582810d1c02 0x2a6c37a858501ae 0x1a3c5b58fec8103 0x90c7db8a3b1982) (w 0x10240928055048a 0x38bc37a8a130a36 0x7dc1a68f5c848b 0x20446908df10fe2)) (q (w 0x347c43081d903ca 0x36c3c682fd0a06 0x3d720f2c5b301da 0x170c0fb834d03b2) (w 0x1fe432e8df11086 0x21b44328f8f1022 0x403c52e87fb1116 0x22a400182fd08ce))) (q (q (w 0x226c1ec42718b66 0x144443688691022 0x148c67b8459083a 0x1014206827108ca) (w 0x5b451d815f03ca 0x293c122808b0c7a 0x22a445780810e9e 0x42c08689591c02)) (q (w 0x26347178b0505fa 0x1c6c2c280010dea 0x36c06b80090076 0x284a040ca9b01da) (w 0x234458a86951d76 0xb8458385330a8a 0xdec4c68f830cd2 0x57c3668a4e82bf)))) (q (q (q (w 0x1b420afc0eb126e 0xa3c34a8325046e 0x2c1c0ae854511a2 0x293c7c1866905c2) (w 0xdec1c2815f0e9e 0x2c143c48c6704d2 0x2564085810913b6 0x5f40dd81a711e6)) (q (w 0x3ac07689370102 0x26340048a9b01b6 0x20601d80010dea 0x33dc6ae8545126d) (w 0x18f47c28b450986 0x28ec5588a130116 0x57633482e112de 0x37e449b8eb3092d))) (q (q (w 0x5745278eeb12b2 0x2a6c4ed8b0518ce 0x437a898d0012 0x3fb20aec71b0b0a) (w 0x28ec1ae8cc1160e 0x57e2048ab11b8a 0x16340d0840d09bd 0x29745ce8591040a)) (q (w 0x16cc3ca886510fa 0x284c31e816d1476 0x40048a4f02be 0x368c49b82fd0e36) (w 0xda20f2c6f51536 0x161437a8a130a36 0x2641c18202840b 0x141c2c68d211922))))) (q (q (q (q (w 0x1e54183880910fa 0x1e3c3c482fd0b66 0x2a6c13f87851062 0x33b403d8e348133) (w 0x3fdc50042039c5e 0x22c08f80ef01e6 0xc241b78203076e 0x81421a80991476)) (q (w 0x229c42981e50d4e 0x9fc3c687890f1e 0x4340838959126e 0xc140ae810b1b46) (w 0x1bd44c680091536 0x1c6c2c285b70002 0x317a04cc0810076 0x19d40fb850710b2))) (q (q (w 0x3e145a3824f0a66 0x2ac4509808b0c7a 0x19a417086251476 0x26344ed8b0518ce) (w 0x290c7c8415d8dea 0x141c4308805061e 0x21946908a5d173a 0x5b451d87951012)) (q (w 0x1e3c0af8a130c7a 0x9fc4ac89370f1a 0x42c6d1810d020e 0x2454d815d05fa) (w 0xec38d80010dea 0x195c53e415d8102 0x22dc28386bd0a66 0x164c43e88811586)))) (q (q (q (w 0x6ec47982d109b6 0x3bac4ac8df9126e 0x5f4527874f131a 0x25640d3893683cb) (w 0x7944ed810b1b46 0x574527874f0132 0x2a6c37a803b0102 0x28ea01dc0010012)) (q (w 0x7dc109867518be 0xbac5a4863d0dae 0x22c26184db149e 0x2c9443e8a130b1e) (w 0x23cc42b8ac30f86 0x5f40e18b990a76 0x276c7e28c6f126e 0x3d2a040c6f5131a))) (q (q (w 0x7341bb836d073e 0x42c4ac80998362 0x27bc542808102bb 0x88c0bd806d0076) (w 0x44c680091536 0x12fa01dc6f5122e 0x1b651089170366 0x2a5c036836b07a5)) (q (w 0x288448b81b31426 0x3ac49e8d9680db 0x206299854b126e 0x1bd4004803b0681) (w 0x35c0568e2e8077 0x293c3a281ea815b 0x15442b385631932 0x152c01d81110002)))))) (q (q (q (q (q (w 0x1bd451081ad0012 0x23447dd8b0682f7 0x3264290856f0c7a 0x152c4c68fe51aaa) (w 0x1d1406c41e5835a 0x5ec0f28a4f01b3 0x4004825f14ae 0x1bd4510803b0222)) (q (w 0x7ae07f895882f7 0x5ee37a803b02f6 0x3ba43f982bd0799 0x2c0c4128a4314e2) (w 0xd8c07287b10f6e 0x16c77242058322 0x119c3fa8205022a 0x6441b180e50a16))) (q (q (w 0x8162b1856700b7 0x2dc3e28d771c0d 0x151c28388d110c2 0x6dc75e85330a82) (w 0x4442a8820511e6 0x24dc0c8836301ca 0x8167bb8ee6816f 0x18f472e8b450d4a)) (q (w 0x16c438c852106fa 0x15bc46884f10cce 0x97c4c68c991fca 0x5dc5a28f76846f) (w 0x54c290812f0c7a 0x15cc27387c50b5e 0x151c28388d110c2 0x263411b85330a82)))) (q (q (q (w 0x19c5724237926e 0x64407284091d82 0x8340a48266848b 0x9c67bb83270a62) (w 0x259c16b8ee70d49 0x9c2156c63d1cba 0x97c15688d10ade 0x13d431e8b451eee)) (q (w 0x3ba41e64271931a 0x45452181550186 0x209c3dc88050f8a 0x141c07488610f1a) (w 0x30e0c8836301ca 0x14dc138849d00b5 0x91450980c30a66 0x293c11b81b711e6))) (q (q (w 0x2dc06c80fd0202 0x24182825f14ae 0xf0c07281110002 0x64454d83631442) (w 0xec37a817b126e 0x36601d86f503d6 0x2174104883d1cc5 0x1d1c204850900be)) (q (w 0x17e072855b0202 0x19f42648aaf0e45 0x396c11486dd0162 0x67c2ad81010e8e) (w 0x3ddc19340e981ca 0x14cc3348afe82f7 0x141c51d821302f6 0x293c31e81870b12))))) (q (q (q (q (w 0x1d1c02f8a1301d2 0x44c680090ab6 0x3640cf8a9b01ca 0x17e01d86f513b6) (w 0x199c6f6820d1ec1 0x15e47f6854d14fa 0x295c65f83b90e66 0x44c6800900be)) (q (w 0x26a02fc6f513b6 0x163c3a7849f087a 0x154400d81930a22 0x32fc08a8a4302aa) (w 0x20143e28a7510fa 0x215c5618a570f72 0x2e6429d8fa510c2 0x402f893706c6))) (q (q (w 0x3640cf8a9b01ca 0x7ac01d86f513b6 0xc5200dc6f50076 0x2c0c5618c891f1a) (w 0x1bd400d834080bf 0x32fc52b401b8012 0x142204dc5510ab6 0x40c00d40d983ce)) (q (w 0x32b452b401b8076 0x7aa074c5510ad6 0x2634004832d1d42 0x1bd400d89ef0076) (w 0x8a608189da83cf 0x1bd401d8a2103ce 0x157404d895883cf 0x1a6434984328137)))) (q (q (q (w 0x1b5c3308c75092a 0xbac31e86d907ee 0x136c26b8a4f1426 0x2b0c43e858f0986) (w 0x23cc49b8b990a76 0x22e41d281b50356 0x26341968c6f02fa 0xe741fb42458136)) (q (w 0x9c619682eb0cd2 0x7aa156c32d1ef9 0x4442c2851f048a 0x79c16bc229048b) (w 0x401d801b13de 0x60048a9b0dea 0x3f3201dc2df0a05 0x21f443d8ac3095a))) (q (q (w 0x79e72d84d50b26 0x21b4c3910d65 0x16ba004c0090dc6 0x19dc80443b78a2e) (w 0x20f41238c94879b 0x102443288691586 0xf4e3c781d2848f 0x1d1c2ad84090f2d)) (q (w 0x2e74149846687b3 0x1e3c3c4840d1062 0x156c13f87970f0a 0x41c086838d0e8e) (w 0x960128efa8527 0x14442ca85570079 0x11362ae886510fa 0x24ea23dc8971525))))))) (q (q (q (q (q (q (w 0x1d0c808447f81d6 0x12561cf83f88913 0xff436b82af18e9 0x16340be84c307fe) (w 0x2c9414a4497994e 0x78474f83110ff6 0x14e428344a985fa 0x37144018e8310be)) (q (w 0x1f4225cc2fd061e 0xad411684bf83be 0xe5425c835d07ee 0x219474b8b7f0702) (w 0x43409f88090fc2 0x12a40ff82fd020e 0xa5467d81ce8973 0x7847448e9f045e))) (q (q (w 0x144226ec1ff05fa 0x29e453a8b250bae 0x7842048b0c89cb 0x204418184be8a17) (w 0x141a181c86110ae 0x217c5cc45219616 0xf4c18145659006 0x2014187831103be)) (q (w 0x8ca181c2fd10c2 0x195c46143d394c6 0x15a629985010e32 0xe5425f826d0619) (w 0x20443f488051d2e 0x217c80f426d85fa 0x8b41178803039e 0x3a5c1ca84bf0622)))) (q (q (q (w 0xbf409f88090fc2 0x318a0e7c4a903fe 0x2da225fcb251502 0x162636e8301007a) (w 0x14cc2cbd0030b19 0x2e7443e8e868b37 0x108c64a8e011586 0x135480b824716fe)) (q (w 0x4c2123c4090e86 0x4014283413189ae 0x4cc3fb45a38e86 0x4ce082803d0e06) (w 0x16ee58986df0a15 0xea620481e10751 0x16fe1fe817d0b1d 0x12f639984bd0e69))) (q (q (w 0x1d0c5bf8d150079 0x146431987008b83 0x17363a190068b87 0x17022e8c6eb1379) (w 0x2e622e9c677020e 0x168a2ebc0eb1616 0x174a2edc0eb0a76 0x3e6c5c788e103c6)) (q (w 0x225c44e889b14da 0xae22e9c5b312f2 0x206c11982ff0fb2 0x1ed458187e517ba) (w 0x19408a81010f62 0x3c0a15cc0e5033a 0x386a31bcb0314da 0x2ecc532863d833a))))) (q (q (q (q (w 0x2064648419d833a 0x34542c681fb0e0a 0x21f419d8c0d14c2 0x215c5618b251502) (w 0x190633b855b0a0e 0xaea329c6df1625 0x19b640d82330fb2 0x16ee0f084090b75)) (q (w 0x2174402888f1181 0xd94467466f90c2 0x404430880506cb 0x69608981a48d17) (w 0x196c62f82ff1915 0x215c3378b25117e 0xbfc1cd46998b66 0x2a0445f8c5f0e56))) (q (q (w 0x23021cdc5b3164a 0x1fec4458315157a 0x1a6428385330736 0x7842d98b13081e) (w 0x2fdc5bb439b8cee 0xe6c36e870317ba 0x103c3c68817081a 0x3940f085b31626)) (q (w 0x12560dc84948737 0xc5234cc41b08b1 0x19a453345658aca 0x1aa662382668d4b) (w 0x1b5a39cc5bd0a11 0x1a4436747938d22 0x1c444688cf70f2b 0x311c16d47118a8a)))) (q (q (q (w 0x37fc334839f07f6 0x25ac08589590e22 0x175c49b8379037a 0xce44e182fd131a) (w 0x341a3cdc32f13b6 0x231c78f88d1096e 0x71c57385470a82 0x1e7e197879b1442)) (q (w 0x12742228b831929 0x2c046838431083a 0x146c086812500aa 0x102419789db0b0a) (w 0x3ac49b81bd01ae 0x44d68a130b76 0x1f1e37a83391386 0x42c4ac8fe52035))) (q (q (w 0x28842a587d182c2 0xde40de896b0f8e 0x16ec06b80eb126e 0xcbc4ed879f1426) (w 0x245c19c89c303c2 0x1f1e37a8001135a 0x223c1198cbd1185 0x218442e84cd0fd2)) (q (w 0x107c5ce8c950dc2 0x380402a88a9184e 0x156c28d810d024a 0x35c20481e10b0a) (w 0x44d68a130b76 0xe7c33947d38dea 0x3664365866907f6 0x19ca365c379131a)))))) (q (q (q (q (q (w 0x295c4ba87d5875a 0x6f43658a210fa6 0x284c2dd80eb126e 0x26b435387c70c46) (w 0x276c19c89c30002 0x1b8c37a8917065e 0x1403c86988d97 0x10ac2f08d070966)) (q (w 0x1a662a2854d11a2 0x3bc4c5842d1401 0x1f1e08d80f3023e 0xcbc3e38699191d) (w 0xde437a80010b6e 0x1540924699837a 0x35c64785330dc2 0x284c28d85bb09aa))) (q (q (w 0x24dc1bc81bd0d32 0x276c17e85850bae 0x270c0f085b7065e 0x293c00089ad0672) (w 0x1b433946998dea 0x1a6419789db0fa7 0x24da3ebc6f5122e 0x16ec06b80eb19c6)) (q (w 0x1a6451081c70fae 0xce44e18001135a 0x1a662db86f5122e 0x29d40d1887b1f01) (w 0x1e142888acb0f96 0x1f2e3a1855b1c46 0x15fe076893d0afd 0x1f2c52b83ad0979)))) (q (q (q (w 0x42c086810712b2 0x15342bf88d1093a 0x175c49b85330a8a 0x78419789db05fa) (w 0x1bd448b83391386 0x5bc02947d78dc6 0x2e1c08581f712b2 0xa3473a81630702)) (q (w 0x101422b84910ce2 0x1fec216850914f2 0x195c1888a010cde 0x46c079811f01de) (w 0x1f5c647871901ae 0x175c49b8379037a 0xcbc4ed82fd1476 0xce44e181e10b6e))) (q (q (w 0x1b8c37a8a4f122e 0x192421a87d3086a 0x276c51d86cb0d32 0x26b448b85b7065e) (w 0x46e37186f50002 0x47e08681070f95 0x15342bf88d1093a 0x175c49b85330a8a)) (q (w 0x124637181e105fa 0x3b47008b9d023d 0x14242078e22823f 0x200c53a885f16fe) (w 0x175c08f83110ff6 0x99a08fc1e105fa 0x294235814b0172 0x4f4468857b014e))))) (q (q (q (w 0x5840b3813b0272 0x103c0e5414b931a 0x14241ca8399058a 0x22dc42f8e550d76) (w 0x1fec40088031502 0x13240a580d70622 0x41c08f849d0cfa 0x256448b8491021a)) (q (w 0x28842eb89370216 0x44d681e105fa 0x16ea0a5c6e30dea 0x293c510814b048e) (w 0x1d641ef83f307d2 0x1cec3b78771156a 0x270c00089ad0236 0x245c19789db0672))) (w 0x1bd41a086e30dea 0x11b8dc6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136350784110696),(1,220453289377796),(4,11342266472),(5,119860593524869),(7,4706024168036775800163521241841817),(8,119860593524871),(10,119860593524883),(11,9408848406517640323168),(13,1116985623434821697),(14,10920940892388331790341),(15,419239840173649769038165437473756383617030),(17,27716837426),(18,4549526266175755259963314190006883096478670910),(19,5030515483387044213317892521074713),(20,130868728892618215167950853),(22,972878685320454277),(25,98967322140813),(27,77078356138407532741238946),(29,841831266827298043062074384390),(30,32040334654432609967423492),(33,4685909879624235917343),(34,102032130617966412993196308917414822694268221646265350433764974612),(36,549710667148427718203127570580),(38,9482766000939929952320),(39,113260906021007),(45,21103644618594618203985858790114402321),(47,1032472218566098906725455380486),(49,102762605831904000188030996),(54,633901773822506524921481986072),(56,21762140573662811898560516),(57,7969822189595405721735),(58,564565947583156974830799167623),(61,69823878703367138647023751),(62,6789122481387425898629),(64,626472621581248720769795924018),(73,386578382959305069783596116961495485677585),(76,633901771793477293746580349081),(77,9445849959060246110303),(78,62871559003799854209179781),(86,23204104089956278056923032417536600249666965512213),(88,1427420573762736282637732098022587838486446086),(91,191585055368475087366784374924166375921665331683565593),(97,172881056715532060157757553035812383367174),(98,70126110225837986101665990),(100,6494006103054195196039),(103,2596428236361126722893403149271088),(104,1992383481145001558020),(108,2084379526648049031450975439091178517987629188336507363348),(111,98966515687445),(112,10330415389651463372805),(113,1261030437799796741),(115,56827072963156937399292809464787386372),(116,76473708544981196688056351),(122,32040076413534073967443996),(125,98966516703367),(135,1992383481144800231428),(139,61147084234341886817460284950250389532),(140,109414628179988),(141,626455997374971570971122073624),(142,136351656640543),(143,6378228130465274098301562755284436389217624435656815999598598),(152,99135754568056224505733137),(153,562167573798013889229298356855355478351876),(155,436969416320105756062311413913323630116878),(159,1032472218566067379878796345350),(163,68010157747890537280700550),(165,856082396095014526879752081857032266083467252368488775762891258634264),(166,186923083866132),(167,152464114477142015958780081212151097073710),(172,337597497026182189376624355941850241212536),(174,42540427928823628751047123324042674231),(175,191585238111962936328380312877849216501680088770035732),(178,348491518001470351609864899653397734744184),(182,42540468506038861280474064234474627192),(189,824253300950188191),(191,1080989263015518249),(195,464186359253865375641170006504946643705876),(201,4722803383714103664665),(206,314470925711982414304855097361),(210,174243349359143990544806225179547663540233),(228,76472859994754360032903313),(230,5192774760216294470220711923540121),(231,1416241617112322259069099393603873705920970758),(232,77078171409744821037760614),(233,224307217989731),(238,89464348029149190027550728),(241,13134550210374361489413),(242,42540427928838137373515511269323636856),(243,174245675650128336653616847787446493134854),(245,136350046027801),(248,555401969899205914259044824114445813325872),(249,1026919682362613892),(250,1026919682631049348),(257,22655851425074166612127765281942204239030521110648),(258,8523220015354964361375),(259,136351656951928),(260,21269798118069848898637524026247233561),(261,10847144912193109417990),(263,1040433780048076967),(270,819750800968704134),(271,1035923583082487942),(272,5172611194367829774781917111812148),(274,31435871794173687508795433),(275,15238406774648604123174),(276,136351656640537),(283,105324998042885544043287209207311115864139665930593586699751915540),(284,1035925232752582793),(285,102762605809382153760505876),(286,636371305011495085190262603912),(287,42540427928823628751047123324512747640),(290,42540427928823628714153612083120742425),(291,2576145826153012237255326409596949),(294,5030592237180674074921714878300280),(299,1769972931565568044),(303,1148557008301383839),(305,3300654586388159897199520426408292892664807428),(306,96718788507646094452588575),(307,102266259734690),(309,589390329183399888683369474849117122478086),(310,4828541473497312602386487311539774822086230022),(311,9150413823508030095462),(312,5192923329041231288720035847413922),(313,4132561614353581309989),(316,8276094666767334109947692581601312),(319,454893802491117573),(322,9150413823507359055992),(324,2596462900193605457090606491222064),(329,172881056715544443487860459006988764119060),(330,7261835529744121302002566739337252),(331,886396201694690895436865437737),(335,871613155537423257678364925984),(340,8191183131675536392351),(342,77380661164111953510342818),(344,72544367756494956485935263),(345,77378373727310567179542673),(348,17614380567318001547529838183042981905),(349,14610330271413866733609),(353,9335079443514820132892),(361,633902376256387101061167685785),(362,42040993758369691959087138203828887688),(363,5192923331155228051443370238058521),(364,9150454357554480742416),(365,1085473625552068770),(366,5192923324203904678766434235728031),(367,32040113307015622638608390),(377,2292187139941694766760776815820844),(378,5192923328738372621993826374189200),(379,42374010718423070628588277027338059912),(380,1080969475564830864),(381,139653010940062),(385,464166252124781137683791465915660848218118),(387,67792919959790646357133350031054749700),(388,1153061707842969759),(398,8301940157860812152985),(404,9297983271398567780501),(405,136901949841589),(413,7748766872353378643851472991404070),(416,139104864895076),(423,14093889002891697954875),(425,734156016010969188),(426,126035017979635242799349786),(434,6247244619348885847473407637225478),(435,106390194929471083222982688),(436,32154463441854790051814932748680292923054045437972),(437,5192923331155670732768742554009624),(439,1139514621251829917),(440,633898145016036472505312231584),(446,864795044384989340),(447,5030493198954663072433766698393620),(450,14610298723676822274079),(459,14093889002891697938463),(461,105324997301061910421993114367412893898938759757627799820902219782),(462,869299743725289634),(463,869299742987010207),(465,100067638149151),(468,31435797881079009575772180),(472,77077913371508819166044296),(474,100617059352735),(475,77380439947316950446899353),(478,792320313167186490822284804117),(480,1144019871287582878),(484,8301940149613870915732),(486,38690312209626795227201609),(489,13023869716791220797448),(492,2576116112870842433710565523521556),(497,14905446628856175190060),(512,633898146196754203357199204505),(513,896305396087570564),(523,8892362091551219982469),(524,112163609419908),(525,125358017388676),(536,113263121064070),(537,126457663250566),(547,38387564205343481669427208),(549,23386869886714225605918862633835342931855701868664),(550,69122452209051382017994108125363453956),(551,574474001701291445070431912105),(552,2765605485665304635302739102967568433259388952),(563,1837526928123871308),(565,923326993851793540),(567,1567305453124837404),(568,932334193106534532),(570,27447975940),(571,986377388634980484),(572,119860593524899),(573,15348186522466875383878),(574,1032553218662287141958863921200),(575,1144000075715223573),(577,14093889002892771729467),(580,4685981958661636628553),(581,128452353245149422426816524),(582,9408839379524223492253),(584,1551050870791554235836181079426540171751366192998130106392),(586,633893309312758013987875209375),(587,263421057933894280344394604763028163081172617622421524),(588,594282856124500891624589729940),(592,13135613061535890161741),(594,9187518990184724463785),(596,38387195256937462955843604),(597,15302303844),(598,1860056472676327497),(600,9445746396616225054880),(602,77380661308242536426627217),(604,23386178469675030594828850817467169640245455298580),(605,38552277347015212295478140490153599112),(606,140754602811582),(607,8377090783555676090902814110048350),(622,11601851327384144534526031304542786851197755113476),(626,1022576859681883548122777821225),(642,2765594611917571628498026719225630418546098296),(645,3726571094802541387796),(646,38689205310393583990472724),(654,34155991763769906365104136),(656,414360306131959828),(658,7221399456603135280277596391374876),(659,1837537925454864445),(660,15385134048311526514714),(662,9445746396066468855963),(682,14610393321811267543116),(683,12987084341976248877087),(688,316932297389292598356305248281),(690,3578938595416769536020),(692,59155838735741774401149933373771554837),(702,9445881506804203503774),(703,454914143456477189),(704,8892344073304956797065),(707,633883637758609121719283343517),(708,174245675650128338467005653794775391166468),(714,12987084350772744921120),(715,38689352906871869996138569),(717,66797874355108026534985801),(718,14093889002892033769534),(721,4685981954812607537172),(730,756685010740740136),(732,12654934852911363571780),(733,3837377671029682675732),(735,58491224589297119165179028137680011344),(736,520008283728159604687614890761018690125828),(737,9445854487954077450393),(742,4685981957011966492745),(744,139103656788020),(745,2576145826153012246264726298222633),(747,436878304268812317),(749,4685981954811332304925),(750,14093889002893577035807),(751,131404995559591),(781,1148550411634647238),(783,1071983720276615337),(786,77380661380311127124451497),(792,1085493417432424617),(795,8458666058925106650508426190594068),(798,10330613552982870097937),(800,11693429349792574269032945548314002582440151072788),(805,4021840617514677665836),(807,111225898279994892218916935),(808,11363487112520941248532),(809,3837377668280769347604),(810,14062228303201507921507421541137067526523872731951284214726660),(814,1639371844329504812),(815,1639370194458083372),(822,402913099930024543022337191212044221743110),(823,103064911087296948547690516),(825,136350046027831),(833,572014334193557566),(836,13503521126143398363182),(837,6916564136269390971463666929704980),(838,5172640916414822477991840629104788),(848,1080995317645164718),(849,1144046262788145326),(850,77078356138431722198392994),(852,57430913191187504625344669),(853,3837337142482669436936),(857,32154463422797814247196944155455789787317411364884),(860,128453091209504457738551344),(864,5192928284428313670220789434302621),(870,38689795628729637213290513),(880,3837377681476855341064),(888,272378244514577812723161440294),(891,56826647010269317581829547861433589766),(892,1121523314164293729),(895,972878685320454165),(899,12907284502746430467211327397316503613014484938601670189236279),(900,1783494729926393914),(904,348491185593042023481746928158058982121592),(912,5841613759645180657457954581348376),(914,1153061708514468047),(919,349852647469084756942318556027249721770129),(924,1531281604444725268),(926,3936481720874378046881184708746229945922289670),(937,136901949841561),(946,981897982156013608),(947,141303955308656),(948,111229919737759704493654064),(949,8191075032088595030158),(959,631425591512773650771705577574),(960,1950087779065298969),(961,186923755470925),(962,216055242866692),(963,316932297389292598356305281056),(964,218254266122244),(965,1751958533056086060),(966,222652312633348),(967,224851335888900),(968,11485372114259802260143343173561759304689811081837290498541396397123870740),(969,77380144830941916288377008),(970,77380144848956866097184975),(971,174245675406717137581436034436176095281172),(972,128452426897000134244352014),(973,23386847579162216500121355039141952232615804936228),(974,41210773943013194187378537464266432632),(975,23386847579162216500121355039141952240864356925476),(977,2416905),(978,3350793),(980,12752183335),(982,108205871442476532694311013),(985,3449113),(987,3514649),(988,3547417),(991,13208440776058035019849),(992,302085178237061578533451833364),(993,41209982773048835322558027309007839285),(994,3547421),(995,41210773960357653585544465381577629816),(996,262474421895003363621862940690),(999,6957322111300059161226506520027230),(1000,2821381867769666858296715765237266887348256823),(1001,633901773822330871340264251416),(1002,9408956476415150063671),(1009,2941225),(1010,3481897),(1012,3547433),(1013,123322977864099390663901262),(1014,1769972933713313868),(1015,1783483730447679532),(1016,1819512527466643500),(1017,1842030525603495980),(1018,1824016129241759820),(1022,2548009),(1023,160950945671151468505186172948),(1026,3547445),(1027,38689795655752886191358025),(1032,3547447),(1037,6004321182859828938078344638955526),(1043,3547457),(1044,262474119257666047147497807878),(1045,30225949719762040749342724),(1046,262473514794756239832910438404),(1049,3318109),(1054,3481929),(1055,1035932930072174726),(1058,96718788228420168441004071),(1059,68009493773195773224362132),(1061,1026900988382969956),(1062,900800198816596040),(1063,9408843892471847182400),(1064,277330608654923736974124187664),(1069,8006751703237483102272),(1071,3514709),(1075,38688024583643434395533329),(1077,96718788228420167501348881),(1079,138548264091780),(1080,1144034165945630846),(1081,3911146643922805268484),(1082,631425892895669319290288210022),(1084,981897982156128310),(1087,66499000599473590939918484),(1089,3514721),(1090,5152358504997671086913338638663710),(1092,77077323039681759478480920),(1094,4722803376017522294813),(1095,3481957),(1098,130857387212871),(1101,3481959),(1109,1135017066924613713),(1110,77078355922229802355146912),(1115,3481969),(1120,881506399244266231986032812052),(1121,107598382910851808959569961),(1122,126034354072493372836585513),(1123,8892371098750474723463),(1124,1134992872366907445),(1125,1026930674324283433),(1126,6247244619348885847475056300572676),(1127,6247244619348885847475057709973510),(1128,1117012568181407864),(1129,89469698030808369585266705),(1130,1148541615004549255),(1131,4685968444011913281567),(1133,8523817025),(1140,711654512695975969),(1141,348490354683528173579786881487005587505272),(1149,1540300898059296847),(1155,8892344063958369771673),(1161,1040435979876753577),(1166,725163659088871452),(1167,140204444623079),(1172,6825997952931338715164),(1173,495231632537542992135985823772),(1174,9408668240540165521570),(1177,5132063715085862408430877877370901),(1182,20737392660),(1188,711649014467035166),(1194,127558852591655),(1199,633902075796053850299794063534),(1203,77380587593332632860598448),(1205,1139543210634780829),(1208,125359158239381),(1210,1148557009375518910),(1214,11364045558875070693396),(1216,13208440776058035019846),(1218,131953610063903),(1221,70126110225834137407889544),(1223,1035953266741813289),(1225,633895424932924320242417828000),(1230,12282282047),(1236,139100435546166),(1247,30225949715258441121996806),(1253,8855464075059792781364),(1264,9372026978707803414633),(1267,626466574553583014687113920536),(1269,12885721152),(1274,8855464076159304409142),(1275,9371972920119112179817),(1276,8412616104406569263134),(1277,1080989268317249641),(1278,8412616117600708796470),(1279,1144052852475240513),(1280,1116972980930379896),(1281,1135039062794510441),(1282,1080990362527146085),(1294,93091014645392451370721300),(1300,16979419236),(1307,16979361844),(1313,11363649248705133256724),(1315,945824880326154566981942403105),(1317,8121016393),(1318,631425892895399069774387585172),(1325,188023401332809),(1326,188023401357391),(1327,8855473083358559150134),(1328,115457138711699237825658942),(1329,2892073),(1331,1148524020670759074),(1333,115759370103550851404333104),(1334,3416421),(1335,3023205),(1337,1387141674270367769),(1338,3383639),(1339,2810185),(1340,3383607),(1341,1153061705091571887),(1342,633902378470230605125892980893),(1343,1135044007711547416),(1344,3383679),(1345,16710443045),(1346,833231906056503320),(1347,1067452075250319412),(1348,1482872),(1349,141303955062848),(1350,1134995623226376222),(1351,8302007711854551572616),(1352,833250047998459944),(1354,977365239832772680),(1355,977347096280104984),(1356,2039860),(1358,633898145016036472503902929055),(1359,463926293265350729),(1360,9150310206077084893214),(1361,22884892742),(1362,12581255954760372453408),(1363,869283245211238424),(1364,267426484283635801780595769380),(1365,633883637574105654933947916441),(1366,4722938493354742628384),(1369,51681744683028),(1370,141295700869184),(1371,2941271),(1372,2287643992259098345492),(1373,1153061708514517182),(1376,140200082071711),(1377,3416405),(1378,2892117),(1379,833201119059836952),(1380,12654903335411828523040),(1382,1044962120432017577),(1385,11400664334043095466032),(1388,3137857),(1389,8412724170455587283040),(1390,1121528813467541688),(1391,869296994543542434),(1392,6826006960130593456158),(1393,8191070527389791625358),(1395,77380144799410671112683673),(1396,1387138925356941332),(1397,3137905),(1398,13614192579538177507398),(1399,9445872508951536042172),(1400,32039854985043497118449708),(1401,16979525684),(1402,1044936280432255139),(1403,633902378470253129724186722479),(1404,77380661164109754017243289),(1406,1135032463845695593),(1407,5192923329041194566386265514852509),(1409,3416373),(1410,833258850064728118),(1411,9445872508949925167261),(1414,306273915075067924),(1415,306275014788022292),(1417,3837377684774584614932),(1419,8855464059666629992472),(1420,855785096552505513),(1421,1148522920622260386),(1422,2596428234244067602451461721817108),(1424,1044936279962443912),(1425,1153060607593250925),(1426,3383655),(1427,14093889002891899527230),(1429,77380587593335931865440432),(1431,9445746394416664543325),(1432,77380661308242536426627225),(1433,139099496022056),(1434,77380144857964063808397509),(1435,127005942538409),(1436,77378373745326614956466321),(1438,999920078253432979),(1439,15237506058024618049606),(1440,72846340749789059542712456),(1442,77380587593332631719485609),(1443,633898146676301985933656662152),(1444,72845197092194933510815880),(1445,77380587377133459179020441),(1446,7969898750789071044753),(1447,1148550411634270377),(1449,7121289990348647751840),(1450,16912924697),(1451,2793769),(1452,2531625),(1453,11400556238304780271652),(1454,279804976653788186214161260582),(1457,11843278096073809510408),(1458,16912924824),(1459,3449175),(1462,96718788507663686974177311),(1463,3449161),(1464,2596405950115504647231148992495624),(1465,67798376512288981639574313704230584382),(1466,316951037953259041289128001574),(1467,6936846558870508033936546781511684),(1468,77380587593332631719485585),(1469,1387141674270367780),(1470,1144046255405473857),(1471,188025011970118),(1472,4722938493354809802784),(1475,1396149973036736550),(1476,62871706505693199774892168),(1477,107598235332395619655786537),(1479,3514711),(1480,2810167),(1481,89464348029142593159110694),(1482,89464680070535919931039782),(1483,11437553318590417379366),(1484,186923486715933),(1485,107598124629397786098835497),(1486,1837526928593756238),(1488,113260906135695),(1489,316932297389292598356305248276),(1490,9445818464106941382829),(1491,188029844054113),(1492,633901471333153050184327495884),(1493,3514697),(1494,2695465),(1495,279796513545776008663348224020),(1498,186923755470921),(1499,572010485164589076),(1500,100066161770521),(1503,5192910949639215013315020124127256),(1504,519972726879294641713184756069170202288172),(1505,10957942493868265701408),(1506,99136086609449551411879944),(1507,99136086609449551411879961),(1509,1387138925356941337),(1510,972878685320454153),(1511,106692426456441132325404720),(1514,9408974485865320161375),(1515,2531609),(1516,89464680070542517336350758),(1518,1387137825643986969),(1519,279803768023161506162335227924),(1522,14093889002891697963059),(1523,2793753),(1524,18858147860),(1525,186923486912580),(1526,213856219611140),(1527,1144046262788087982),(1529,27985149972),(1530,186923486519316),(1531,2810165),(1532,257506036793989633953746812936),(1533,1148548761762848927),(1534,141303955833015),(1535,89464237222577360865640456),(1536,66497856775239681491280019),(1538,8523260544995784310824),(1539,572010483688054813),(1541,1035937876733272169),(1543,3137893),(1544,484580867991049773952791543767837090103332),(1545,127001042673703),(1546,13208332683067894718505),(1547,186923755315220),(1548,77380144848956314797605031),(1551,139654889455711),(1552,109413756493959),(1553,1612345298226061350),(1554,38387490413869084560539692),(1556,77378373754333815083688096),(1557,2596428236965737314760591606677542),(1558,124524082295756912652320816),(1559,7969822193993922060423),(1560,107901352276055761768742960),(1562,633898145016018457555637633181),(1564,12349530151),(1565,12987084358469326438480),(1566,9187564043226247266488),(1567,127558852329543),(1568,9408924972111030050985),(1569,1040432681274695839),(1570,633883637721715641268445642897),(1571,855787295844065437),(1572,1148524020201087142),(1573,5131994375935777747448446611333268),(1574,125737731121362259957006409),(1575,10957861432924001845286),(1576,99136086640974748669059080),(1578,127005942538375),(1579,131953610440816),(1580,1076464776895717551),(1581,1153061704688918703),(1582,316951037510537185169835950112),(1583,13208364209916567396390),(1586,9445602261634725044384),(1587,1148519072331563170),(1588,77380661164109754017374368),(1589,140200686059703),(1590,1135039057156775977),(1591,633901771793477301443631530144),(1592,633893309312739995191319216287),(1594,1139516821281816738),(1595,1135039056150732865),(1596,16912924703),(1597,16912924830),(1599,126456052301926),(1600,138553767559237),(1601,9334881264245125464164),(1603,2596428236361126799469441228079136),(1604,27984953364),(1605,262474420308376188456381071364),(1606,10921224649951651635236),(1607,5192923328738667914020240177209492),(1608,15053052129185513554001),(1609,77379554481080115246923921),(1610,6896281739058852409700938039074822),(1611,13577380161132121882672),(1612,633900262407274883261901570200),(1613,106115221610655),(1614,1117018059497611305),(1616,1153060605445120093),(1617,869299739899117598),(1618,572010483352313876),(1619,4722803383716720934932),(1620,10921089541962830520356),(1622,1148557008100139191),(1623,77077913200374231879385247),(1624,1148554806459359385),(1625,174245675832670024294448434512366391164934),(1626,4722803376017522270225),(1627,4132561614353581309996),(1628,4132561616003654074417),(1629,911162558709718157057434591273),(1630,1639371844329504817),(1631,1153061707239055519),(1632,1153061708514517214),(1633,1603340298196131876),(1634,1612345848116297735),(1635,77380661380308928101482672),(1636,13134568226422474448964),(1638,1157525167309062198),(1639,13134550210374026240036),(1640,5132046386947922168615372374401169),(1641,1720445434923409502),(1642,141295700803648),(1643,76473450434699699231654041),(1644,9371972933313453039716),(1645,945892580209095124489345818656),(1646,10920940888539839766533),(1647,1026940575633997924),(1648,1135012667871666273),(1650,14905446628855839596585),(1651,1071984270166646959),(1652,1085495069048758447),(1653,9445881505702342918306),(1654,6789163014883852361861),(1655,9335169515514481582200),(1656,1950081180787482629),(1657,9408924972108614082722),(1658,70124486763719268796407943),(1659,9150670547930928717944),(1660,1148554810352263390),(1661,2941239),(1662,11474451344426015637566),(1663,8486331036854822174854),(1664,316941969976531196553111699464),(1665,15348127970173423058976),(1668,9445881514498435940514),(1669,66498889919009148548358277),(1671,1135039060378656865),(1672,1080995317645164735),(1673,229254684581956),(1674,1720445434923434075),(1676,77380661380303426583543967),(1677,9371702663459204046949),(1678,74961444515344891086233720),(1679,3837377684776195489828),(1680,11437445232199360462895),(1681,13208337187768711651407),(1682,1144037461258649695),(1683,122608969900166),(1684,9187564043775398912184),(1686,77379554463060768935116959),(1688,68010157747890537750462598),(1689,77380661375804227284615342),(1690,126458804101254),(1691,103372603323447410662047814),(1692,495230423574843420504071676036),(1693,76473450290564718738555040),(1694,15790989457674050715710),(1696,1148544913472086175),(1697,77380144830940816776732848),(1698,7969822202789545279623),(1699,8855464068462723014696),(1700,1148557009173881022),(1702,227056064118857),(1703,1135039056150732897),(1704,8560194582591139020881),(1705,68623991745296475396497139308222201900),(1707,53199193144132843315724369),(1708,77380661164111953577377951),(1709,229254953140297),(1711,1121527164670107745),(1713,12987084341975510949919),(1715,38689205319407380113596436),(1717,9408879915221015519407),(1718,104465954168871),(1719,1121527164602982497),(1720,3911115110478942248964),(1722,3837377684774920159252),(1724,77380144848956865694474416),(1726,13134590746619634556964),(1727,77380440019376194692128928),(1729,1121523316177100897),(1731,436882152760950813),(1734,76473450434700800018350225),(1735,1071984270166843593),(1736,1148545463832142025),(1737,8302034753247350358097),(1738,8191295734861366821023),(1739,1387144422915194909),(1740,1139540463197888669),(1742,9445881516149314142367),(1744,4501446939737518915604),(1745,436884901674262557),(1746,7969862735736215904404),(1747,9187451432340278157460),(1748,96718788228421267012976657),(1750,72846304040972138493558980),(1751,911162558709727164256689332265),(1754,77379554490089514531528857),(1756,70124818773587398310961287),(1758,1878068121399910453),(1759,1387141674270367764),(1760,111225898279992691584786471),(1761,68010194893607205894095007),(1762,306277763567206420),(1763,316951037510550711912844738592),(1764,62871706577752443885592712),(1765,77380661380308926490812592),(1766,1148557009375060127),(1767,8301940144665598787719),(1768,12987084341976315985951),(1769,127005875314841),(1770,8892344063958235553945),(1771,70126220762173494038659208),(1772,7969898764533436194951),(1773,1148550411634614494),(1774,9445746396612466040913),(1775,3911115107729827995666),(1776,76170296457923878064431240),(1777,70126220834231088076603526),(1779,9187383873398870638745),(1780,8301940157860812161177),(1781,14647174191377277050886),(1782,140200014823583),(1783,633901773527633376707089768596),(1784,421967749342156982835704534049042907316228),(1785,1540300898462081103),(1786,77380661308244735383117984),(1788,4722803383714103681053),(1789,1013431426018943123),(1792,224853684822022),(1794,1080990362527146057),(1796,74961665786202333346168977),(1798,9445818463007429492817),(1799,13134550210374361751588),(1800,101167352062087),(1801,1032535084037082625523725967380),(1803,72846082459332233862955144),(1804,12349530175),(1805,10330361346455935025169),(1806,61147084234343095743297911228283338828),(1807,8120967233),(1808,14093889002892771991614),(1809,30830486416546749686530052),(1810,12987084341975510999072),(1811,10330307299411780313096),(1812,6789163015433339699335),(1813,9445854489604955504793),(1814,38387305910391852656607276),(1815,74961665786207281618296980),(1816,77380587593330982452273328),(1817,32039854985043496782700550),(1819,70124486763723117422649479),(1821,38690312209622946198134854),(1822,1010197761594244616923837104148),(1823,194070715285577),(1824,9150292209824074612856),(1825,841831266569043630429194067974),(1826,30829305680793252013326340),(1827,1135008822264774680),(1829,7383678542890939560975766636560425),(1830,316951037621258201802096492582),(1831,21761550277852453192908804),(1832,16913473636),(1834,14093889002892771844158),(1835,21270224078386015904499766872292966448),(1836,911162558709727164257830248496),(1837,576514084724539412),(1838,77380587593335931865243849),(1840,122105418783589787157012521),(1841,12101532540046328537156),(1842,86871619592216),(1843,633901773564580930594388123824),(1844,4706086065340196616688798272528408),(1845,11363649242107862130708),(1846,8560118009301034123397),(1848,71939646596761015184359593),(1849,14905446628856040955950),(1852,68623971410881299545259902030397480966),(1853,1783483733065326668),(1854,9187302802008508219551),(1855,1135012667871666289),(1856,32039854985041848588976134),(1858,77078171598925695356076152),(1859,106390195064589518612693065),(1860,38387195256937462955900969),(1862,140200686051481),(1863,1148550411634647206),(1864,89464348029142593159110664),(1865,2150190460838805019490860472279079),(1866,70125667467947571359719569),(1867,11437445230550093045801),(1870,13614273640482575450192),(1871,89767428043307229095829545),(1872,626465669077027717390013841567),(1873,262474420123940274566078980100),(1874,12101532543344930529348),(1875,419245490346004150271289614525277229457428),(1876,257522055762161382530610438152),(1877,8523817073),(1878,8523817057),(1881,6789163015433608175749),(1882,22952861790),(1883,107598235332395619991330857),(1884,89464347812967061796225029),(1886,633900261816965561000775581841),(1889,77077913403062607148753104),(1890,96718788372538105765691417),(1892,55616823417928518548480145),(1896,11363649245956354228265),(1897,14130782456952109105200),(1898,1531279403542552601),(1899,14942110420226847948804),(1900,1121528813467279513),(1901,2105465),(1902,188022797246543),(1903,15975173135897138167840),(1904,68010268698594047796912273),(1905,2150079035656061487387155575750660),(1906,27447730180),(1907,127006345191593),(1908,14905541226988472623148),(1910,26642669572),(1911,1044962120432017543),(1913,96718788372538105765634065),(1914,106115221610668),(1915,139098422280216),(1916,15053115188926749458508),(1917,8276168943170207741596599920943166),(1918,139101106634816),(1919,519972726879255022190654491360937594175532),(1920,72846230253987597116801177),(1921,60487095108637490171915278097915912212),(1922,77378373745326616365760671),(1923,139103254118496),(1924,1135012667871715449),(1925,76472970373431441928667166),(1926,77380587593328782958895257),(1927,9445881514498435940416),(1928,1148518521837502528),(1929,1639370194458222636),(1930,27038962371691806019827908198121344988148683292676),(1931,2292090563389149884055163708162052),(1932,102762384340328391255310340),(1933,139654956302436),(1934,224853684903957),(1935,77380144799411770624311449),(1936,1333122667058069511),(1937,139101643505736),(1938,5192910949640395843681497596010648),(1939,139104327958628),(1942,221503179748899274914328829243059228672316329710108676),(1944,12101532526851450544135),(1945,5192910943897813453810708473708568),(1946,633901771793499819992463720608),(1947,138553096519884),(1948,1135030815786934473),(1949,16912678967),(1950,623989788998452445540180819998),(1951,138550545940501),(1952,224853819301909),(1953,8301940157860812103828),(1955,9371774752392544764006),(1956,62870599701049876713406600),(1958,136904701305001),(1959,77078355922229801415622816),(1960,631425892895538694557646733465),(1961,16979877988),(1962,633883637721715641268915421344),(1963,13134568226422474448932),(1964,9408699767386824523935),(1967,2576145827664243249198765936328748),(1969,13134550211474074664996),(1970,1144046262787883087),(1972,8043708269822064345128),(1973,1148556455794106393),(1974,631425891714906540893229228086),(1975,1842159169135091718),(1976,7121262956101197283358),(1978,9408839369072419717160),(1979,860288145685758111),(1980,139648178307127),(1983,1992487067235167412230),(1985,631425893485956101556804010141),(1986,5172640919436952465024179795992712),(1987,1153058407294771353),(1988,77380144857960215047700649),(1989,1148524020133863583),(1991,11363649248705133297709),(1993,7084378487252560166976),(1994,8301940157860208124039),(1996,69288585408782522452176451848590475270),(1997,1878058226131181645),(1998,4259616578594999148371789269534631863773618204),(2000,76775645023141753464930473),(2001,3911115110478741282841),(2002,572010483352510493),(2003,869295344739180703),(2004,76473450434700800018735264),(2005,596755108134178590791965081757),(2006,549700692219197857197966221469),(2007,574473093789347045242760929446),(2008,828762948294164639),(2012,1135008273449427046),(2014,8301940149613669589140),(2016,5192841612906834458155394917990440),(2018,633883637574137177382560440473),(2019,8302007711854551572628),(2020,9445854485755054194857),(2021,9187491959789122166932),(2023,849265557261980495376026419238),(2024,574466445287720547932240683174),(2026,1085495069048692902),(2031,77380144799410672119316625),(2032,74961702855362755492569208),(2034,76473450434699699634307231),(2038,9408956492908697215096),(2041,1144036914724708510),(2042,345768926515665459991283141704777471303812),(2045,9408956471466810867737),(2046,1135000025098764425),(2047,32040113316021720032788484),(2048,41376927459830768032759462162523799705),(2054,122105677222655503525879854),(2055,8376897640729887314501245893492740),(2057,484582529668026324990156553190806934372388),(2059,38387564205352827518263364),(2064,9150454352606141546608),(2067,8892375604549394178212),(2068,1153061708514517087),(2069,77077913191360984840945823),(2076,16912728089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c14084910e31 0x42c4ac8a9d073e 0x6f41fc8b4b131a 0x175c49b8379122e) (w 0x72e37181e105fa 0xfe40e587d514ad 0x175c49b8379037a 0x1b8c37a891705fa)) (q (w 0x6c478242c583c2 0x2b0c3c18d5287d3 0x1c6443e887b0a66 0x9a41408aad0b26) (w 0xe743a1818b09b6 0xfe452788f30702 0x6f45a58d3b188a 0xfa44ac809b131a))) (q (q (w 0x24402e80288923 0x127c4798e23081e 0x41469d858f0386 0x2b0c0238a4f10fa) (w 0x14ec603874310c2 0x37e40c180eb1732 0xfa42488959126e 0xa604d81e1131a)) (q (w 0xddc02ec39d0645 0xbd2014c98d0052 0x31d42be83f70a56 0x35ac0d881c312ea) (w 0x295c7b68cad074e 0x245c16289db0052 0x44d68a3b131a 0x161408d86e30dea)))) (q (q (q (w 0xb1610d8a008123 0x24637a809115e5 0x175c06b8da5126d 0x146c37a82fd0a16) (w 0xbd60f08585086a 0x176c3e18d3b149d 0x263424889370a76 0x14ec49b450b8136)) (q (w 0xea22bdc7c3037a 0x293c285824706ba 0x15ec4568d3b14ae 0x263417a89db0136) (w 0xbd637a8001135a 0xbd4285c6eb1385 0x1b8c37a89170122 0x32a409540918236))) (q (q (w 0x3ac28388610fd2 0x366438c89370a66 0xfe41ff839d0502 0x72447982cf03c2) (w 0x71c4c68d3b149e 0x276c79a81c98dea 0x2a5c03689590216 0x245c51081c7131a)) (q (w 0xd6416d42f58dea 0x152c1fc8c8f02c2 0x3ac49b83791696 0x270c17a85bb01ae) (w 0x24451081c70dd6 0x26b44c689170b6e 0x46c37186f50002 0xbd60d889588123))))) (q (q (q (q (w 0x1b8c37a80910681 0xc4406b8e088123 0x2394167880511e6 0x52c1c08e550512) (w 0x24dc33e84c906f2 0x78408385d7023e 0x293c3ac873b0236 0x4343b88a210ede)) (q (w 0x25640d8804d05fa 0x2ad400089ad0216 0x1b8c37a89170122 0x47e37a86e30682) (w 0x1034264867f15e1 0x16341cb8b270e52 0x2b0c43d88e30a06 0x52e4328a75171e))) (q (q (w 0x3b420786530afd 0x19fc33e901286b3 0x19c61cb87290e4e 0x388c23084650049) (w 0x19c2012c0ed1c02 0x2174540888f164e 0x36c012446590ae 0x52c283810916fe)) (q (w 0x3cc0f9828e8297 0xb3c4798e09013e 0x132432782890cae 0x4245bf88290cfa) (w 0x22c433888df16ce 0x14e429a8d531116 0xe7413484650296 0x24dc191838107c2)))) (q (q (q (w 0x263464d89591bf2 0x16dc1828a210e76 0x1bd400089ad03c2 0x24dc6fc89588297) (w 0xc8a167c1bd0362 0x52c1a043db87b6 0x47c4ed82cf07b6 0x13439d811b122e)) (q (w 0x1dc4510876f149e 0x1bd43718091156a 0x147208fc6f515e6 0xd041238409179a) (w 0x13408d89170af6 0x2ad4510876f149e 0x47c21a851b0dea 0x2bcc37180910ee2))) (q (q (w 0x7843cf40918dea 0x284c51d86e9145e 0x2a143718917067e 0x1ab468a88288237) (w 0x47e2c684d11dba 0x293c0a5c6e91939 0x2442f5811b048f 0x91a08dc6e3150a)) (q (w 0x244542811b0ede 0x5744d6411b8dc6 0x1b8c4c689170396 0x22c109824e8397) (w 0x276c01489ad05d6 0x245c04885eb0396 0x46c3718a131476 0x276a014c6e30682)))))) (q (q (q (q (q (w 0x18140e589ad18de 0x156c3a182cf131a 0x293c1a086e3122e 0x1b8c08d80910052) (w 0x72e2c282028053 0x29d4540887d023d 0x301c42b8ac3008e 0x19ca08fc55b1732)) (q (w 0x16dc4ed82cf0396 0x156c30289ad060a 0x284c51d811f126e 0x14ec1268936823f) (w 0x26b403d8585023e 0xc142db8a130c0a 0x84c11e407b9476 0x18144d6808b00f6))) (q (q (w 0x1cec5098a3b0bd6 0xa41a0876f149e 0x1b8c04889170236 0x1ee197811c8053) (w 0x71c4c68d3b0239 0x1dc4036895900f6 0x26b208dc9171442 0x293c6f4811f8296)) (q (w 0x1b44ac807b0236 0xa45108771038e 0x1b8c50989170122 0x7843cd8a4e8053) (w 0x245c2f58a85193a 0x1ee37186e9145e 0x1a3c4ba86a50da1 0x136c681414b99e6)))) (q (q (q (w 0x23cc0e5c55d1586 0x70c4ac8b990a76 0x3d3c04c893702fa 0x26b448b807b05a6) (w 0x26340a58a4f193a 0x1ee37186e90bd6 0x2a147a781c71441 0x293c64e89ad00f6)) (q (w 0x2ad452b86e90296 0x2442f58a130052 0x1b8c51d898d122e 0x1ee30583408053) (w 0x1ec4d6423d950a 0x1ec04c823e80f7 0x8fe4c6855b0af6 0x34ec4ed815d00f5))) (q (q (w 0x245c0e3823d131a 0x180c1a0407b8dc6 0x1ec1edca4f02bb 0x245c11e823f1442) (w 0x1dc126407b8dc6 0x26b454289370256 0x146c16786110bb6 0x1dc40268a4f1442)) (q (w 0x245c03d873b0ede 0x293a03bc4350dc6 0x1ba40a58a2f0c06 0xa403b8ab514ae) (w 0x28ec4c680910bd6 0x1e450040298dc6 0xa60148af280ef 0x1ee47f86091ded))))) (q (q (q (q (w 0x1a4c1cf8c7507f5 0x2a9c27a8f89168a 0x42c47c8ead1216 0xbac11188fd158e) (w 0x240c1cf8e64847b 0xffc69d83fd06ee 0x130c5a2423f91fa 0x9c40858902849b)) (q (w 0x35e47c4869318ea 0x8fc756890b154e 0x8f647e82eb047a 0xf8648a86011ded) (w 0x243c484807b047a 0x1ee04880290bd6 0xf8211ec39d0641 0x243c03d891b0296))) (q (q (w 0xa404885eb11fa 0x248c2a589a080f7 0x35e2161c2c30c12 0x28641f0c39f0cd2) (w 0xf844d04465929e 0xfec232860915c2 0x34b466f43e18bd6 0x52428a8ae70a8e)) (q (w 0x3da2232c94f1432 0x145457385471a5a 0x2b844d081450292 0xb6c1ad84650c12) (w 0x1ba408583e107ba 0x1504696847887c3 0x24fc28a8ae70a8e 0x42c55383e112ee)))) (q (q (q (w 0x21e4330879487c3 0x13d42a3854113a2 0x273c30481c715ce 0xcbc2f583e1158e) (w 0x267c37488ca87c3 0x1ec75683e088cb 0xf86048802908ca 0x11e64d086091431)) (q (w 0x1b5c36884f50cc2 0x1c5c6bc44d18bd6 0x1a4c63a897715ce 0xf9c1f28ead09a2) (w 0x119403d85eb07c2 0x253a1f0c0910052 0x71c24a89e70216 0x42c4cc464f9432))) (q (q (w 0x71c24a8d3b1282 0x1ba432786091342 0x11e224ac6a705ca 0x193e1ff81c70dd2) (w 0x2584338c6091ea5 0x3ab424a864e8d33 0xa434c83e100f6 0x3ab426843e18122)) (q (w 0x31d424ac2db0d26 0x119434c83e106da 0x351a1f0c0290122 0x42c4e7417f82fe) (w 0x1ba40bf464f954e 0xa404883e10d4b 0x249c6fc894487c3 0x2cdc756864e8d5b))))))) (q (q (q (q (q (q (w 0xcfc17583ff038e 0x1b4433081f48c9f 0x83c34982491cda 0x193c1bb836d18ea) (w 0xcfc18282eb15ea 0x1b2e37489f48c9f 0x180438bc6e9129d 0x22c590809912ae)) (q (w 0x1b2a3acc33f0bd6 0x2c847aa87590216 0x1d6619f85eb0116 0x2a9c0858b37139d) (w 0x1d6619f8759038e 0x252c7aa810b1399 0x25cc5038099038e 0x193c19f8ead0eb2))) (q (q (w 0x17ac014807b07c2 0x2b7c12747598122 0x1ba44fd47839642 0x83c3c1808b0f2b) (w 0x193c3ac837706da 0x2442f583e1067e 0x263a1f0c07b0052 0x1d664d2864f8dd2)) (q (w 0x24c450d873f1bf1 0x274c6378fc5038e 0x2644a8856b0216 0xf844bf8759067e) (w 0xf8603d80290122 0x52c3cdcd1b1465 0x17ac34c879f8dd2 0x1a746a446998d4a)))) (q (q (q (w 0x257408589de8f87 0x2bd40a58099166e 0x315a3e5c33f05d6 0x15746fc47d5966e) (w 0x1d244a7892f0faf 0x28623eac7d50c02 0x1f543ecca1f0c02 0x27841698f4f038e)) (q (w 0x1f2c374833f0132 0x22c59047cb8bd6 0x1a742f147d592e6 0xcfc3ea87ca8d3b) (w 0x319a3e5c5eb0d32 0x31fc2c78a39049a 0x2b0c6fc887d0e92 0x286c29d8b990aba))) (q (q (w 0x24c40be81c712a2 0xcfc1698f4f0132 0x28fc4bf864f134a 0x17ac03d83e10f96) (w 0x265a03dc0290122 0x1bac169c9bb0c12 0x1ec01480910dd2 0x250c59b83a287c3)) (q (w 0x1bac480833f0132 0x2bd21d1c3e100f6 0xe8c3a4c8fd067e 0xf8404885eb05d6) (w 0x1bac37489ca8747 0x23f419f87d487c3 0xa41d183e08f97 0x1ec2e8809100f6))))) (q (q (q (q (w 0xe8e2f5879e80f7 0x28621f0c6990eb1 0x15ac0858cd90d5a 0xffc4fc81c7166e) (w 0x243419f80991696 0x17ac17587490dd2 0x174651b87950e36 0x17ac0a586e913ed)) (q (w 0x17441a987950d5b 0x123c25984fc8ba3 0x1b6436881c70386 0xcfc3308aef07fe) (w 0x38144878a2705d6 0x181c59985eb0ba2 0x13f621a86130c1a 0x12bc4868db90861))) (q (q (w 0x1b5c3688e710cc2 0xbac3a48c750d26 0x17461b68377041e 0x2644ab805d1309) (w 0x174448a8989067e 0xc7c4e945d186ee 0x1b4415582af0216 0x26463a866112a2)) (q (w 0x25fc51382eb067e 0x13f42e88e05121e 0x184c30686071666 0x2442f5807b086a) (w 0x3ab450f407b8052 0x1ec76d80288123 0x1ee3048a288053 0x2d24109810b13a9)))) (q (q (q (w 0xcfc04c89530116 0x180451444fd9306 0x269c27e85d19482 0x1bd451a891100f6) (w 0xa450686e3148a 0x1ec3b785d080f7 0xa43718a450dea 0x1ec3038a2880f7)) (q (w 0x1b8c0148a450dea 0x337406d84dc8053 0x3a7c0ff84a9021a 0xce419789c313b6) (w 0x291400089ad122e 0xad474489da80f7 0x12465228b4b0922 0x10341f4813312b1))) (q (q (w 0x2c4c42b89db081e 0x2e64603853b0952 0x156c248893701d6 0x26b448b81e10236) (w 0x1ec2d98a450002 0x1ee3748a2f15e6 0x32bc7f6848d05b5 0x4ce4c6810b12b2)) (q (w 0x20343f2889b0529 0x4ca27ec2fd03c2 0x1b42eb893712d6 0xbf408589590362) (w 0xcbc4e189db03c2 0x44d689170672 0x295c3748a2f148a 0xbd41fc413380f6)))))) (q (q (q (q (q (w 0x13f474b83810216 0x31ac4ed850b05eb 0x28bc03d8a570266 0x44d689170dd2) (w 0x239419d407b948a 0x2fb440a826d113e 0x41c0e780eb01da 0x2c9411382968267)) (q (w 0x2e4c55487df0cb6 0x25640d883fb056a 0x13f474b83810216 0xce44e185b303c2) (w 0xd0419789db03fe 0x291400089ad122e 0xd02113c07b149e 0x44d6891705ea))) (q (q (w 0x24da136c227148a 0xa5e24887431bf2 0xa5c5108a970391 0x293c5228001135a) (w 0xfa44ac80e900f6 0x9b44ed8917044e 0xa9435040e98682 0xe9c1fb84bd1a92)) (q (w 0x9b44ed80e914ae 0x2bcc113807b0b96 0x3a62f9834080f7 0x276c2c782711c19) (w 0x2e64561810b10fa 0x263404c89590aba 0x24dc29d83ff02fa 0x2efc57982eb1696)))) (q (q (q (w 0x17b41a041c9922e 0x2a140e48a4f044f 0x1ec2f580e9135a 0x4ca03dc6e30052) (w 0x270c4ed81ff021a 0x26b448b8339065e 0xd02099ca450002 0x291400089ad0ba6)) (q (w 0x10746a886ba8393 0x2d4c5bf82b50472 0xe9418f87cf07ea 0x12fc45886770b96) (w 0x1c0c0b585288473 0xc1c23388dd0b22 0x1f3c3c785c11be6 0x8e44ac8109020a))) (q (q (w 0x2e2c0f184a1080a 0x172c3218a2f0b66 0x291400089ad0cee 0x222c43d8857059e) (w 0x276c3748a4f097e 0x288450989170392 0x1dbc52781330ee2 0x2a0419d41338e76)) (q (w 0x4cc579416b964a 0x2ad40268a4f044e 0xa4371807b0ede 0x37e425589ba80f7) (w 0x1ba44978a1919b2 0xffc0e387170ad6 0xcfc04c82eb1696 0x2ae2099cf270e36))))) (q (q (q (q (w 0x94407581f703b2 0x22c11089d10f06 0x24bc37583a70742 0xe043748a331412) (w 0xcfc1758b4b07ee 0x2ccc3e581331e4e 0x4ce37a85eb1dee 0x17bc099876f1e4d)) (q (w 0x1ec37a85fd0bea 0x2e643e9407b8052 0xbf4187880310be 0x245c19789db0267) (w 0x134c04941c981d6 0x6c42c788f312b2 0x276c69d817d0386 0x109425c87c510fa))) (q (q (w 0x2e6460388611586 0x245c08d855b0a76 0x26b40e480eb131a 0x73a0f1ca450002) (w 0x31920e7c10d020e 0x1d0c6fc42218362 0x28840e38c648473 0x8844ac856b0472)) (q (w 0x78c52781cf13b6 0x72414880eb122e 0x73e5228001135a 0x3c3a099c0eb0265) (w 0x299c09989db18b2 0xa40e481cf14ae 0x263463a837706ba 0xdcc4e18379126e)))) (q (q (q (w 0x722099c6e300f6 0x270c1bc893706ba 0x726371807b06e6 0xabc261887d0b7d) (w 0x2e6436886d91586 0x46c330855b0a76 0x17cc5278a2f05b6 0x46e2f5898d0bf2)) (q (w 0x25643c1820d0239 0x73e4d680990116 0x284c4c689170236 0xb6c57b411b8bd6) (w 0x17e42f98a4f145e 0x295c0e785eb131a 0x4cc2f581c90236 0x284c48b836d0052))) (q (q (w 0xde449b898d18ea 0x1b8c03d83731386 0x16340438d568237 0x2b0c0cb887d11e6) (w 0x14ec5cc8959194e 0xfb45278a210472 0x1dc455a804d07d6 0x3ac08d873b0ede)) (q (w 0x284c49b89c318ea 0xde43718917131a 0x23da08dc07b06e6 0x39a448641339252) (w 0x3f044cf41c99212 0x1bcc29981c9067e 0xc3c401885f0a0e 0xbf409980eb1d5a)))))))) (q (q (q (q (q (q (q (w 0xd741f383e5158e 0x242c261888c8393 0x8fc6bc86d902fa 0x23dc56f86611cd2) (w 0x242447f8915121a 0x73e37a85eb11fa 0x78e3c182ab0da1 0x2b7c0458c750cc2)) (q (w 0x24d4490892b125e 0x8861bc836d1246 0x14ec5cc8ac5092d 0x1bd42f5873f0ab6) (w 0x399c4d0423981d6 0x286211fc99f1346 0xaac7c486d10cc2 0x2732136c08b0f06))) (q (q (w 0x252c0e3810b18de 0x8fc04c826d140e 0x1bd42f582db0472 0x8340858a5e8473) (w 0x22c04c878312ae 0x31d411c8a111356 0x8e637a85eb06da 0x8e414bc7d512c1)) (q (w 0x172c0e481cf0442 0x17ac03d837906da 0x1bd42f785f50bfa 0x26aa0e4c0290236) (w 0x1544799833f047e 0x239c3f684250a22 0x14cc29e85370ea2 0x8c42f85070de6)))) (q (q (q (w 0xc3c3fd880314ea 0x4cc17e80eb1b0e 0x1b8c1f383e5158e 0x17ac03d837906ba) (w 0x1bd42f785f50bfa 0x8e0e480290236 0x243463a8adf15ed 0x23f447f89151236)) (q (w 0x2bdc4d8413386da 0x19844e841cf9346 0x8340ec86d115d2 0x8e63c182510556) (w 0x252c0aa80950125 0x22c47488ef141a 0x29d452e8239010a 0x218442b88050f8a))) (q (q (w 0x17bc2f5853b1732 0x24e14880eb0dea 0x9b45038f51142d 0xb6c0e780990126) (w 0x1bd42f785fd0bd6 0x1e0c1068c568127 0x28444d5808b0132 0xdb41ae8c750126)) (q (w 0x17d42fe85eb06f2 0x4cc11082970dea 0x17ac03d81c90046 0x1bd42f785f50bfa) (w 0x78a011c0290236 0x2a1c0458c7515be 0x25944cb8a911382 0xdb401189b71202))))) (q (q (q (q (w 0x17f42f5807b06e6 0x46c37a85ef0bea 0x24466a40238052 0x17d4011876f0ee2) (w 0x8e014811b0dea 0x222c03dceb70681 0x108419789db09ca 0x2a7410340918bfe)) (q (w 0x15ea049c98d06e2 0x2660e38a210ab6 0x26341cf839d040d 0x10142e48a2e8237) (w 0x136429986ab0dc2 0xa0416c871900d2 0x191c08d825d04f6 0xfe41ff8093149e))) (q (q (w 0x10d42e580910132 0x3132048c5ff0446 0x17fc2d98eb714da 0x25642ae857a8127) (w 0x2660e381b11442 0x24452b80930681 0xffc2fb90208123 0x2444d68a850002)) (q (w 0x291401180290132 0x24657986e3122e 0x3ac2ff83a90681 0xabc59540939386) (w 0x17dc1fe8a2f149e 0x456f85eb0be2 0x26404989ad150a 0xdcc63a89371386)))) (q (q (q (w 0x2441ae836d06f2 0x245c52280230052 0x1222048c6e3131a 0x293c51080938bee) (w 0x2443b78771156a 0x292c01180290dc6 0x24da011c0290046 0x1f9c09d87b71c4e)) (q (w 0x19407f823312b2 0xb6c17788f306b6 0xa64c682b507ba 0x7aa048c3a503d5) (w 0xae447940998356 0x3fc4ac8aa1036a 0x784014809107f6 0x39452286e9145e))) (q (q (w 0x88c1828349062e 0x46e37180230222 0x6744ac8c4705b1 0x64a099c55b01fe) (w 0x23020aac55b0e86 0x2b0c53685071942 0x1ea45c941ab9606 0x88c1a482b507ba)) (q (w 0xc1407281ab0fc2 0x55449b41c98222 0xe941fd80991542 0xd240e480ff12b2) (w 0x8c0888223060a 0x46e371811b149e 0x2a820e4c2a519cd 0x26449b80ff02aa)))))) (q (q (q (q (q (w 0x1b8c08d8340839f 0x8ac0fb817a8237 0x63c08a87b50fca 0x3fc4ac813b126e) (w 0xbbc479835b00ca 0xad41ee82e505b6 0x88c182834901ca 0x1ba451781e10222)) (q (w 0x1ee431e41e3931a 0x6d45cc88f310c2 0x24dc07f89591542 0xfea04cc0e50132) (w 0xc141a481e30122 0x26412381110446 0x46e37180230236 0x19447982e31e21))) (q (q (w 0xad45c9823303ee 0x44411183050692 0x6d44ac41e383c2 0x45403280ff11e6) (w 0x1f840f183fb02fa 0x293c64e81ab0f62 0x1ba41d38a2f12ea 0x28ec1a4811b14ae)) (q (w 0x1b8c182822301ca 0x276a08dc0230222 0x2641fc81030122 0x52e311814a8123) (w 0x1b8c011811b0121 0x78e19682288237 0x91463780ff1541 0x26340f1810313b6)))) (q (q (q (w 0x26b4103c0230dc6 0x46e371811b0443 0x15042a38d1d0199 0x1944798ebd09ee) (w 0x2bca066c11100aa 0x864193411b8236 0x31d451d83490473 0x3fc4ac839f0446)) (q (w 0x26341bb811106e6 0x29cc62189da847f 0x63c08a87b11606 0x8fc1fe82d900ca) (w 0x26407f8959073e 0xdb41bb835d1476 0x24dc06f898d18ea 0x46c1b989c306f2))) (q (q (w 0x1f0a11fc0230dc6 0x91663a837714ce 0x78c081823d13b5 0xdb411f89ad041e) (w 0x2634011811b06ee 0x1aa208dc6e31476 0x7ca11ec3270432 0x27c1478167006a)) (q (w 0x1c34374870b047a 0x67449b895911e6 0xd24072819301fe 0x28ec4c681111386) (w 0x1b8c510804d0e76 0xfcc3758223156a 0x293c01183f107be 0x46c37187710ede))))) (q (q (q (q (w 0xe9409983f4833b 0x3fc49b89590452 0x270c0728193039e 0x293c026873b0046) (w 0x1b8c3b88a210ede 0x46c0ce86eb156a 0x40c59b89da8267 0x1b8c01189ad03c6)) (q (w 0x24dc0aa89c2833b 0x674099837906e6 0x1dc455a8a4f1442 0x8c51d811b0ede) (w 0x784517411b8dc6 0x270c07280290dd2 0x293c1cd83408053 0x25641d283fb0052))) (q (q (w 0x291408080fd01fe 0x2441a483170132 0x8c08882231386 0x6ac23d41338dc6) (w 0x293c33b850f0682 0x25641d283fb0052 0x2441a481330ad6 0x44407482230132)) (q (w 0x8c37189c301ca 0x6ac44b87ac8053 0x352433a80e5145e 0x295c11486e9074e) (w 0x3a401189c30052 0x3a82014c6eb0dc6 0x81c5794091865a 0xa63718029135a)))) (q (q (q (w 0x2c4c207878f060d 0xd042fc85b303c2 0x40c320810101fa 0x293c39d8a450bf2) (w 0x39407f8ab50ede 0x1dc451080231386 0x3a6371811b0052 0x329c72d818701b1)) (q (w 0x17b408189db004e 0x3a44d680010bd6 0x291401189c301ca 0x293c0268ab50e76) (w 0xa43b88a210ede 0xa637586e30236 0x2dda06cc68b1731 0x200c53a885f029a))) (q (q (w 0xc54207840d0ff6 0x3a62d981e11626 0xd02099c4f51c61 0xd744e1810101d2) (w 0xde449b80df148a 0xb6c09940e986e6 0x17e42f98a4f145e 0x1edc7134133931a)) (q (w 0x2d440180cd11e6 0x31940bc836507ca 0xe7c07485510202 0xddc04c80ff12b2) (w 0x2884099810313b6 0x263463a829101b2 0xde406f89371386 0x8c522835d06e6))))))) (q (q (q (q (q (q (w 0x284c08d802906da 0xb5c51040998dc6 0x3fc0f1895905ba 0x26341b989c30046) (w 0xcb458c40cd8dc6 0x26406689ac81b3 0x288204cc6e30052 0x1cec3b8804d0326)) (q (w 0xdcc49b89c30132 0x8c371802906f2 0x4545f38f188053 0x24bc425818f0032) (w 0x5140bd823d0436 0xb6c172806506b6 0xe9466883fb11e2 0x3c9c37487170372))) (q (q (w 0x183c30485eb0c9e 0x33611184648133 0x1a6475680991e0d 0x3fc4d480cd0c9e) (w 0x394081810101fa 0x1bd433886090446 0x88c37482d28133 0x26637a80990dd6)) (q (w 0x134206fc1031351 0x1d6479382db0d26 0x19c430786090446 0x1bd42fe8ead019a) (w 0x2641b68c7507c2 0x1bd411185fd0ce2 0x33608189b28133 0x1442074c52f06b5)))) (q (q (q (w 0x215c24e8a751c46 0x14cc2a385070eca 0x3f9433387648237 0x16d400c811b0e32) (w 0x5140a4817b0436 0xfec16d82e506b6 0x3fc4a081b9074a 0x26944cc810101fa)) (q (w 0x2ccc4d085ef0206 0x6607280990dea 0xfec27a8b45073d 0xbac7b889cf128a) (w 0x35e41d2894c8237 0x46c196827107ee 0x40c17585eb01fe 0xcb459b41338dea))) (q (q (w 0x40c0998a0b13fa 0x37a099c6f50b6e 0x1bd42f58d7904e2 0x3c8c0a2cf0705d6) (w 0x4442641338266 0x139c0a6c0150016 0x198457786d90a82 0x3c1c0a289671412)) (q (w 0x6417581330bde 0x255a00cc6f50bd6 0x516048813381fe 0x5140aac10313b1) (w 0x26400c89ab143e 0x35e413880cc8033 0x26dc4e089b905d6 0x17ac7568019132e))))) (q (q (q (q (w 0x6637580990dea 0xcb4066c10312d1 0x2624175814595ea 0x1bd42f5801912c2) (w 0x1d6200cceab0132 0x258459983a30bde 0x27340a589d28327 0x3fc651414b93be)) (q (w 0x40c0a5832d07ee 0x67617586f50bde 0x67478d82ad01bd 0x17ac0c982eb028a) (w 0xab40aa40df8dea 0x37c4d5898914a6 0xab41968f4681bf 0x1a9c1f081030d96))) (q (q (w 0x3d4c37a80df0bea 0x1bd400c80df0c02 0x39449940198132 0x1e6471640df8222) (w 0x9d404a871f0e3a 0x1bcc0fb80ab02a6 0x1794260812f02a2 0x10ac348835b0f8a)) (q (w 0x1d941a6886110ba 0xad416d8507031e 0x14cc2a382c30a82 0xe942d688ed07f6) (w 0x250427a81b919a2 0x267c4d289a11332 0x154437a85eb134e 0x273204ac55b0ad6)))) (q (q (q (w 0x16844a640ab8236 0xfdc38c86d9074a 0x2ac196827106e2 0x17bc081809505d6) (w 0x26437a85eb0b6e 0x15442ad80df0ad6 0x1ba466f40958032 0x15041cf8b4509ce)) (q (w 0x259c0dc8c9907f6 0x2ccc783871705d6 0x2ac37580948157 0x26437a85eb0222) (w 0x642ad856b0aa2 0x255c0488154812b 0x26404a89ab143e 0x3aac00c855b0ad6))) (q (q (w 0x40c7d389688123 0x25842b58095927e 0x24600c80990122 0x2644d881031ee9) (w 0xa404880190aa2 0x8a055c6e30046 0xcb41fb40df8206 0x27d208dc2eb0296)) (q (w 0x3492097ca53055a 0x9c41d28a171af2 0xbac0a5811b055a 0x17bc30080df025e) (w 0x6437a85eb0b6e 0x1b8c01180290122 0xab478d411b8156 0x24408d80df1352)))))) (q (q (q (q (q (w 0x2ac37180230052 0x25fc66089888157 0x33208dc5ef0c02 0x15440558995195a) (w 0x8c01480910032 0x12544d240198dc6 0x17bc2db899f02fe 0x274c3498f888123)) (q (w 0x3eba055c9fd139e 0x2aa066c32d041a 0x3342f781031d5a 0x2ae37a85eb0b6e) (w 0x2ac097c10313e9 0x1bd42f585b7019a 0x24637a809115be 0x1ba4055c0cd13a1))) (q (q (w 0xe7458c41458206 0x2f5c18a4151865a 0x2ccc56f814482a7 0x1bd42f58c750122) (w 0x2461b9836d06ee 0x2444b080ff0129 0x52c4fa40918132 0xf8456f80cd0206)) (q (w 0x1bd42f585b70bde 0x3c3c34b89aa812b 0x26c41f089990bea 0xabc06c89de819b) (w 0x36633086d10d2e 0x5444ef824514bd 0x33456f80ab01b2 0x17ac63a80950206)))) (q (q (q (w 0xdb41bb80990dea 0xa400c809106e6 0xcb462440958046 0x26544b0810312d2) (w 0x64048809503ae 0x6601480230132 0xa2048c32d1225 0x6600c873b0de6)) (q (w 0xa651685f5144d 0xd0404ac60b0b75 0x2ae4e180e50133 0x88437180230032) (w 0x320a066c6e31386 0x2ccc2fd89a9065a 0x40c37a86070c26 0x33600c8023019a))) (q (q (w 0x184428e84471f45 0x168c29a84d500d6 0x276c01381e681b3 0x26b4081810101fa) (w 0x176c49b837901b2 0x1345278a2101ca 0x8c3718a451386 0x1dc43b7873b0032)) (q (w 0x1a7c7e84027819a 0x3e8430f82130392 0x26ac6668acd065a 0x38144fd81030bd6) (w 0x9c37a86130c1a 0x10d401180cd0ede 0x9e375871b0032 0xdc51d85f7149d))))) (q (q (q (q (w 0x8a415683a7048a 0x291405589ad0002 0x2ad452b86eb131a 0x9c00c80230dc6) (w 0x26a41568a3e806f 0xab4529404d8d5a 0xd4c06f804d0d96 0x33543038b330bf6)) (q (w 0x10d43068613004e 0x13601b86f50032 0x31d408181511351 0xd4c011804d06ee) (w 0x9c3038b330bf6 0x1bd400c860d0c26 0x182477e4019806e 0x216c0d984008047))) (q (q (w 0x266c75689e313ca 0x251c48286f50046 0x6437189ef0216 0x27b43008efc804f) (w 0x27bc37a8027006f 0x3e4a013c0190dc6 0x266c77e86f50bde 0x8c0138ac71392)) (q (w 0x6437189ef0dea 0x1b744ce872a804f 0x2e3c40288e317ba 0x2acc28885bd10da) (w 0x178c2f38675083a 0x17bc4f480e50bd6 0x27bc08189c90dea 0x251a026c6e30032)))) (q (q (q (w 0x2d14026856b02f6 0x301475689e509ea 0x17bc4f481031392 0x266c4da85eb12da) (w 0x1b8c4f786f50046 0x3bf4013801913c6 0x27bc37a80370032 0x3bf2013c0190dc6)) (q (w 0x1bd4013804d8c0e 0x9e00c86e313de 0x201464485bd0629 0xec2055c86d10ca) (w 0x251c08589c9158e 0x33043478e5d109e 0x22c01389f30bd6 0x278c011899b120a))) (q (q (w 0x1b8c4f786f5009a 0x17bc4f5404d8032 0x27bc37a804d13d2 0x1892026c0190dc6) (w 0x272478780cd8cd2 0x17bc4f4868f0206 0x9c4f980231336 0x6437189ef0dea)) (q (w 0x8e00c89eb009a 0x9e133820f0d39 0x27bc37a8023006d 0x1e4a011c6e30032) (w 0x1bac011403789c6 0x1b8c37989ee8047 0x6600c80230e76 0x8f2011c6691a11))))))))) (q (q (q (q (q (q (q (w 0xd3c3f8404d9eee 0x2e5c1868f8f03f2 0x2e3c408880511c6 0x14840128b7f10da) (w 0x1d1c0f0857f0f1a 0xbf42ad810d071a 0x188c5094025820e 0xd9c03140d98c42)) (q (w 0x217c4418b7f19a6 0x1fec4018a751502 0x156c0f080e5062a 0x2da06fc19f0e8e) (w 0x195428885511e4a 0x5b452b80df1442 0x1014207840d0a66 0x3fc284850712b2))) (q (q (w 0x200c53a87b710be 0x44407283150ff6 0x6452280d90b96 0x9f4368414583c2) (w 0x342408e414b8cd2 0x1a3c0b689590296 0x21c70b411d931a 0xb2c01b88f3017a)) (q (w 0x3ac0c087ff056a 0x256449b837d0726 0x28840368f0d118e 0x270c1ae80d90786) (w 0x8640bd4037922e 0x1a1c62e40bd86de 0x1e346728ee90fe2 0x3f40318509081e)))) (q (q (q (w 0xd841af81870202 0x291407280df033e 0xa7409b414b8ab6 0x1fc43de88d716da) (w 0x4243c6800319ca 0x6341b0835f155a 0x3e942ad83930086 0x2342001c0db01da)) (q (w 0x5840b3813d014e 0x2dca0a8ccef026f 0x1e3c3fd8a751502 0x41c17e827f0622) (w 0x1da0aac55b071a 0x58409181390106 0x14e40d3815501ae 0x874011871880ef))) (q (q (w 0x10b446882a70a56 0x36442f08e5d0bc6 0x33043478975023a 0x14c2011c98d0eaa) (w 0x1a446c7411d8286 0xd6c1d782fa82ff 0x19a41338143023a 0x2c1c38888d10e32)) (q (w 0x642c28fa5126e 0x1b8c52b898d15e6 0x4720c7cce902fe 0x3fc13389590ade) (w 0x245c38c88d10cd2 0x2634786854b160e 0x10746d641938dc6 0x14242b584050a22))))) (q (q (q (q (w 0x1b453a885f12b2 0x5143fd8803152e 0x24dc0758363062a 0x33a40c78a210326) (w 0x295c57981e10032 0x3643718a1302fe 0x234406b887e831f 0x14e458381a702aa)) (q (w 0x9408689370a66 0x245c03687471f4a 0x276c085810312b2 0x6452285cb031e) (w 0x5fc52b8af303c2 0x63e06c86e31426 0x1a4c7ea82a10da1 0xdc7d2893706de))) (q (q (w 0x63c1ae8713028a 0x284c4c680d90032 0x1b8c52b8af303c2 0x1f1c62a8e40806f) (w 0x26340d3804d026e 0x21c0dd8dc8828b 0x1b1c46b82cb11e6 0x6ec5c4418f8cea)) (q (w 0x1b4c5d082f1010e 0x33dc468818f0bc6 0x26341e18267023a 0x27208ec95902fe) (w 0x2cf447984770376 0x63c46b88d10596 0x263433a86c50d8e 0x238c5f28310831f)))) (q (q (q (w 0x14444368b8f100a 0x86c0c785e1083a 0xc08e83c1064e 0x5144ac82fb0726) (w 0x78452283c319d2 0x3e9449b855b02fe 0x295c510814b122e 0x256208ec73b145e)) (q (w 0x42c012810d00ee 0x245c08e89db068e 0x28847d2814b126e 0x1db4386870f0e16) (w 0x8c52b80370e76 0x29145098a2f03c2 0x172c06c86e315e6 0x359a011c0190786))) (q (q (w 0x22a4781402581ca 0x2174402888f1dca 0x1034207850710c2 0x3940f085b31626) (w 0x13f474b40378be6 0x1a5c6844077871a 0x3d5a06cc36f06f6 0xf45bf411d8be6)) (q (w 0x1f94790810e828b 0x3684400840f0602 0x78402183151626 0x1ffa0a5c01901be) (w 0x2b645f2418f8702 0x245c1a58ffa8327 0x32fa0cec0190786 0x4144ac81c99fda)))))) (q (q (q (q (q (w 0xd7c49b8f15160e 0x1d54522836306c2 0x4746508506839f 0x2004401888f10be) (w 0x103c79081cf062a 0x640d58b130fc2 0x1d542d985f303c2 0x1f845368e4a83c7)) (q (w 0x42470081cf1152 0x3b42f981e10d4e 0x24dc58381c912b2 0x641b0875501d6) (w 0x148c67b41cf83c6 0x1014206845908ce 0x14445ce841d1a3e 0x79e2d98a4514ba))) (q (q (w 0x1b6405f869705e1 0x130c69184df0d9e 0x392c2c7865704d2 0x226c43d8569023a) (w 0x21a453a8a6d1f36 0x17cc0f086a710ca 0x22a442a87550b66 0x81e62d8cfe817f)) (q (w 0x35422a814119ed 0x81c20d8a010242 0x79c20e808300f2 0x42470080bf0a22) (w 0x17cc0f08a130786 0x7244ac818d01ae 0x78c0758937160e 0x28bc51d809b0222)))) (q (q (q (w 0x3b7a05fc0190eaa 0x392c36a8893056a 0xe0458d82690cd2 0x1a9c468857d0d2a) (w 0x1d540e485f3131a 0x3e0c35f8d088243 0x4820a0c7550e32 0x22a40a0854519ee)) (q (w 0x25644c681091c02 0x3ac49b8b070392 0x6340e780bf0eaa 0x24dc58381c912b2) (w 0x67408881e301d6 0x28ec4e180191426 0x1d542c28a2f0046 0x3ac2b240bf8dc6))) (q (q (w 0x2fc1ae80d9126e 0x270c51781e1131a 0x78a05fc7550dc6 0x245c786893701d6) (w 0x2564509875501fe 0x48652b8a2104be 0x154428881050079 0x141c54b85370b4e)) (q (w 0x200c53a885f01fe 0x103c20687150ff6 0x24dc0758b13062a 0x2564090835d01b2) (w 0x2fc51084f504be 0x26345228a570eaa 0x17cc4e181e11426 0x28bc0118a3b0b66))))) (q (q (q (q (w 0x219437b40bf8dc6 0x2c4c72d81010a72 0x3940cf80250356 0x16cc2f981e10032) (w 0x223c65b811c8243 0xc4429088010a6a 0xd841af8f150602 0x784589840d081e)) (q (w 0x4720a0c5f30b66 0x148444785331646 0x52c18a86dd1002 0x225c6628a5d0282) (w 0x7840d587e110ca 0x1d1c09085b30be6 0x2dfa0a5c55b0032 0x3440238cc5156e))) (q (q (w 0xe076800301a3 0x156c3a381210296 0x17cc52286a70032 0x2aa2090c3170b66) (w 0xc043c68c8b19ca 0xc543288bdd06be 0x195c08e8893100a 0x103c01b85330e32)) (q (w 0x78479085b31626 0x17cc00c81ab0fc2 0x14dc38187c0806f 0x6042888105007a) (w 0x256449b856b06c6 0xdc48b806d1e1a 0x2c4c432840f081a 0x284c52286a70356)))) (q (q (q (w 0x16cc2f981e10032 0x3c3449b40379442 0xf607280eb122e 0x284c0908a21006e) (w 0x1e3467286f0806f 0x40407e8c251916 0x37c72d836106be 0x2c4c206840f033e)) (q (w 0x4862f985b303c2 0x23042838535196d 0x1f845818ac314da 0x2dfc52e80470282) (w 0x16cc0f08b13081a 0x50600c83610be6 0x2294662830117d9 0x201431b889b0622))) (q (q (w 0x784436886510d2 0x1ba0a5c5b30be6 0x7741eb819d8342 0x2e7465b8cb90f4a) (w 0x3684290811d0e06 0xc043f2888f103e 0xc5408788011606 0x29740a080470086)) (q (w 0x1034207814b16fe 0x17cc2d981e11626 0xa090c0190242 0x1db4510812101ca) (w 0x291435380190e76 0x342001c5b30be6 0x48402180df01da 0x291435380190e8e))))))) (q (q (q (q (q (q (w 0x3461ae85b30be6 0x9a41168f771ad9 0x3b944548e4b197a 0xd2c4ac85f303c2) (w 0x1a9c1e1811101fe 0x10342078019131a 0x4742f985b31626 0x1ffa06fc9c303c2)) (q (w 0x7141c988f30596 0x1b466b895902fa 0x141c29980df122e 0x200c3f2888f10be) (w 0x6450983151002 0x344510835d03c2 0xc5c05f8003006e 0x270c51780231476))) (q (q (w 0x344510803d0dc6 0xc5c05f8003006e 0x28ec5178a131386 0x403a001c0230dc6) (w 0x148420687fb0a6a 0xbf413f8b0f0622 0xb045ad8f8e806f 0x1b401b80ed1be2)) (q (w 0x42c52b89590eaa 0x13f40868107172e 0x276c08182fd03fe 0x28ec0f085f30006) (w 0x1b8c52289c3145e 0xe37480190046 0x8241878bf714b9 0x1b8c4d6402381ca)))) (q (q (q (w 0x7dc5ff40038006 0x2fe1d98f58807b 0x325205ec37b0179 0x2eac42f8e631e62) (w 0x1102068c4090c16 0x2e4c26681f7112a 0x1e344548ce50cba 0x20f43488f211c02)) (q (w 0x2ed42a2885d11a2 0x1a9c58385690e32 0x3ac49b80db01da 0x3adc51d87e7012a) (w 0x3e3c30585c70cae 0x1b7c186835f06ba 0x200c20488911736 0x640f08a4501a2))) (q (q (w 0x39c53b8e6281bf 0x156c3918bc10d0e 0x37c39d875514ae 0x3adc36f86db1f1e) (w 0x238c40188911736 0x182c52286a701a2 0x25406d80ed0812 0x15ac75a40d18032)) (q (w 0x295c4ac88650bca 0x2f446282190d26 0x26341ae836f01b2 0x12dc2f040bd8eda) (w 0x50c46886911f52 0x5843348ce904ce 0x263405e8b070e32 0x1a2205ec54b0eda))))) (q (q (q (q (w 0x15443958511083e 0x33946c68ee90e0a 0x1a45c988f30582 0x22bc3ed881b0416) (w 0x23747988e010f1a 0x295c3f0883910ca 0xdbc06c88c50522 0x263452286a706ba)) (q (w 0x3b420481e10c16 0x6fc2a5876d01b6 0x3ac49b80d11442 0x6404a80e5122e) (w 0xd3467240df862e 0x7dc10c8b9304ce 0x3c8420e878d0bd2 0x15443f48a750a22))) (q (q (w 0x230c2d688931116 0x195c33486c90d7e 0x291405e80df0e32 0x10240f0860b131a) (w 0x1db406d80ed01ae 0x34451081bf0a96 0x39448b80eb126e 0x2f62e58019012a)) (q (w 0x11bc344838d0e55 0x22bc36d8a570a4a 0x2e6c5da830910ee 0x223c42f89591c02) (w 0x2004401810b1e62 0xc34148883911ba 0x26341ae836f118a 0x24dc20481e10c16)))) (q (q (q (w 0x172c00c809501d6 0x2c1c3e840df85fa 0x1a9c05e89db01be 0x6fc2a5876d01ae) (w 0x3ac49b80d11442 0x2f604a80e5122e 0x2eac2888ddd0881 0x3adc445889114ea)) (q (w 0x6fc05e8a3b0842 0x344510876d0a96 0x3940758917126e 0xd043058409012a) (w 0xc37189c3135a 0x25632888ce8007 0x2a042ad8a47194d 0x393a05ec50710ae))) (q (q (w 0x1fa45ec8233007e 0x14445c0886d0342 0x1814166855b03c2 0x3440238e2281a3) (w 0xc5405e852081bf 0x1d1c2838861100a 0x2e543f185d4817b 0x48645986b481cf)) (q (w 0x76c0238805119d 0x141c05e8bb710c2 0x50e3f48f208283 0x3a7435d414b9c02) (w 0xb3406f84c90cfa 0x37e2ad87450c0a 0x1c640d586570241 0x3f402f41218c0a)))))) (q (q (q (q (q (w 0x6ae1eb8101103e 0x35f20e7c3630322 0x41c01b41dd9862 0x303c661403783c2) (w 0x19f441441e399a6 0x22dc5bf8f210d76 0x1fec4008a750fca 0xd846a9881c83cf)) (q (w 0x156c0218b6d0726 0xc542c581e6840f 0x18140f082cd163a 0x37cc1c38c1083cf) (w 0x200453a8d53111e 0x196c2c483110ff6 0x1bc40ee840f03f6 0xb342d986771626))) (q (q (w 0x14e42ad860503c6 0x8260f080bd0a6a 0x2fe2106c3370255 0x290a107c0650336) (w 0x4040584221900a 0x8fe2b185670a42 0x3d44598a6d199d 0x159c2b1823f022e)) (q (w 0x1e34739423f8032 0x41c79083cf03f2 0x29e43f2881f172e 0xc443fd88011606) (w 0x78417e827f071a 0xc441808f2c848b 0x2e1a123c7df0ff6 0xe240fc8bd90ffa)))) (q (q (q (w 0x2c0c40f884484db 0x1e34739830d16ba 0xbf40f082cd021a 0x36c076827184da) (w 0x3947bf42758032 0xa5e3f08f208503 0x3d7a0a1c14311c9 0x50c391829d8cfe)) (q (w 0x17141b0835f0db6 0xa0414b8a6d118a 0x140429c8535040e 0x7840f18271059a) (w 0x3b406d855b0c0a 0x109c46b8f7e840f 0x81c06f80d10cee 0x3b42ad81e304e2))) (q (q (w 0xb340f080e501b6 0x88477440d18c0a 0x19f42c98c5d110e 0x3b943c68b9d1922) (w 0x3f40808e5b004a 0xe1c1b440df833e 0x209c43e8ec507ae 0x103c28488611586)) (q (w 0xefa06fc19f01be 0x233a0f1c0a904ba 0x8861e786510722 0x8042138fcf0a21) (w 0x3c4c35c425d8bf2 0x329c4528c911102 0x1e2c3f986b31cb6 0xd842ad8391078e))))) (q (q (q (q (w 0x2fca150c01906be 0xa2462e88dd0b16 0xb342fc867714c2 0x1fcc33e8e3c854b) (w 0x1422156c2a1078e 0x1ebc42b8115034a 0xd845d141a59cb6 0xae65408d5317ca)) (q (w 0xd841e28f5f0541 0xa8600c8391070e 0xb2443e87f304f1 0xe4415081ab00be) (w 0x3f40d282b9070e 0x9472d85390202 0x6962ad8019033e 0xe1c2ad83610559))) (q (q (w 0x192a0d5c0190722 0x9e66d786b50902 0x8ac05780c107a9 0x29e43f28799103a) (w 0x19fc0fc8b97101a 0x1e343c48e730f56 0x3402057c38d059a 0x1942060c19f00d6)) (q (w 0xc241b7422b900a 0x2e4452d42a1991e 0x296c28085b8855b 0xae626a88070842) (w 0x16c2160c19f17bd 0x34ca161c517037e 0x194413c42cf897a 0x218442e8805116e)))) (q (q (q (w 0x8641da4279859a 0x178410d843085a7 0x8ea16bc6a30bc6 0x8ee2b3856304f2) (w 0x3dfa103c2070b99 0x2db42818e7905fa 0x21ec21188271586 0x3a1c71d888710fa)) (q (w 0xe1477d42d981ca 0x1e247bf865b0cb2 0xa5c28888c31c02 0x2b0c53a8a81111e) (w 0x784308885710ba 0x39407682710812 0x398c71942dd81b6 0x140429c85351e62))) (q (q (w 0x377c02c8bc485e3 0x16342ac85531d02 0x2dbc44182f10a06 0x22cc45a88bb1586) (w 0xbd606d84d50c22 0x1fd43258ee9019d 0x33c11588bc819f 0x52a067c2cd0d76)) (q (w 0x192c233884103b6 0x14e429a82f10cfa 0xbd416c8daf0d7a 0x81c26a82cd0c22) (w 0x2bac64b414b8032 0x18442ad814b19a6 0xa5c019059a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136350784110696),(1,1139543208956854392),(4,11342266472),(5,119860593524869),(7,4706024168036775800163521241841817),(8,119860593524871),(10,119860593524883),(11,9408848406517640323168),(12,2072640),(13,1116985623434821697),(14,10920940892388331790341),(15,419239840173649769038165437473756383617030),(17,174242186223802925812540881238290111807513),(18,38689205319407380113825817),(19,77077581330116591167545506),(20,8855473108647326589028),(22,972878685320454277),(25,98967322140813),(27,262474421895034877273174253588),(29,841831266827298043062074384390),(30,89466672318906876014436360),(33,4685909879624235917343),(34,102032130617966412993196308917414822694268221646265350433764974612),(36,549710667148427718203127570580),(38,69822402882769850312417437),(39,113260906021007),(45,21103644618594618203985858790114402321),(46,869295895434592418),(47,1032472218566098906725455380486),(49,102762605831904000188030996),(54,633901773822506524921481986072),(56,21762140573662811898560516),(57,7969822189595405721735),(58,564565947583156974830799167623),(59,38387195256942960648298537),(61,7221164291517701576460010533593129),(62,6789122481387425898629),(64,626472621581248720769795924018),(72,1040437629546848425),(73,572019281996030025),(74,6247244620860301407936673015300102),(76,76473708216157946253746196),(77,9445849959060246110303),(78,62871559003799854209179781),(85,12654939368054990479380),(86,23204104089956278056923032417536600249666965512213),(87,784732759928838259434750631305274658620477423454427070468),(88,1427420573762736282637732098022587838486446086),(91,191585055368475087366784374924166375921665331683565593),(94,38386973855481679352987668),(95,1148522919883980959),(96,2596388618047743746832667406180372),(97,172881056715532060157757553035812383367174),(98,70126110225837986101665990),(100,6494006103054195196039),(102,77380661434357071431966889),(103,6428530769337408708962333206747181953966322389572711170252820),(104,21270224078383295563038610989770940437),(108,633902378470253106081599602845),(111,1427420574925851343770857000634402870294421524),(112,10330415389651463372805),(113,1261030437799796741),(115,18777455066106893564101090817742282790),(116,1004423126179086523),(122,32040076413534073967443996),(125,98966516703367),(135,1992383481144800231428),(139,61147084234341886817460284950250389532),(140,109414628179988),(141,77380661294702594647466085),(142,13134568225872583925796),(143,9335169486371651723369),(144,2854839787724827045879076163096160030253457428),(151,8855464076159304409113),(152,99135754568056224505733137),(153,131951999451161),(155,41210530509533317509903960959219826808),(159,1032472218566067379878796345350),(160,21103644608691701872974759992064548884),(161,1724935834639302663),(162,6936898553259184457545288593326084),(163,68010157747890537280700550),(165,5131766580761493848423462993207317),(166,981897982156275784),(167,152464114477142015958780081212151097073710),(168,42041865914367792177240710894931050616),(169,1265544484197007380),(170,1427420573762675425501169108699240681699442694),(172,337597497026182189376624355941850241212536),(174,9335169459982902829129),(175,191585238111962936328380312877849216501680088770035732),(178,348491518001470351609864899653397734744184),(181,1022577162761933733861903810598),(182,42540468506038861280474064234474627192),(189,824253300950188191),(191,1085495069048955081),(195,464186359253865375641170006504946643705876),(199,472912742265432008751646507028),(201,11843386225899132665907),(206,5354796317494725334120294602817540),(210,344387025548068109831766208908506901454868),(213,2821218513289773955741828783337960539997732884),(228,77380661411818729108660344),(229,103065095523207539039920145),(230,5192774760216294470220711923540121),(231,2596396039038333958830305851940884),(232,77078171409744821037760614),(233,224307217989731),(238,2596428236965737314760591808004132),(241,5152237176899039540323917461823620),(242,42540427928838137373515511269323636856),(243,6428530769337043288947426197153707055788824174421680824066068),(245,136350046027801),(248,555401969899205914259044824114445813325872),(249,1026919682362613892),(250,1026919682631049348),(257,22655851425074166612127765281942204239030521110648),(258,8523220015354964361375),(260,21270224078383900173634960884718968852),(261,10847144912193109417990),(262,9187451426842921345160),(263,257511174986999933356833144849),(270,819750800968704134),(271,1035923583082487942),(272,3568538480911170359873955116662210063923052550),(274,31435871794173687508795433),(275,9335169459982902829159),(276,136351656640537),(283,105324998042885544043287209207311115864139665930593586699751915540),(284,127006345191599),(285,95792573233506213262115913731886648325019380471791636),(286,571985729063077406904667070621),(287,1550981279929513025427059068798750501037917049926686285844),(290,174245675508146518875753840703823617007636),(291,37634849242340852176792243834921543077905337204740),(294,77380587593332629370642513),(299,1769972931565568044),(302,38690312209626244866973703),(303,1148557008301383839),(305,3300654586388159897199520426408292892664807428),(306,96718788507646094452588575),(307,102266259734690),(309,589390329183399888683369474849117122478086),(310,34155880939180379420876841),(311,9150413823508030095462),(312,21269940107317682708989163370713333764),(313,4132561614353581309989),(314,5131766576529995243359731852845077),(316,3802451299698911529165226239413172310919946260),(319,454893802491117573),(320,243223518949580806),(322,9150413823507359055992),(324,2596462900193605457090606491222064),(329,172881056715544443487860459006988764119060),(330,7261835529744121302002566739337252),(331,1873554622342529031),(334,314470926228545318505708732460),(335,871613155537423257678364925984),(336,2854842515467882836349360501344000707807912084),(338,21270224078383900026047497496764424212),(340,8191183131675536392351),(342,170980971102281),(344,72544367756494956485935263),(345,77378373727310567179542673),(348,316946806048848155074189926421),(349,14610330271413866733609),(352,279803768023161519357078741012),(353,77380439947315850935247001),(354,74961924036119613473325176),(359,9445881515601101832366),(361,127005875363999),(362,42040993758369691959087138203828887688),(363,628946084066479752377512943790),(365,1085473625552068770),(366,3802451302025121373969702508153965856594141205),(367,32040113307015622638608390),(377,2292187139941694766760776815820844),(378,7484526090553588994533110097190933),(379,42374010718423070628588277027338059912),(380,1080969475564830864),(385,464166252124781137683791465915660848218118),(388,1153061707842969759),(398,8301940157860812152985),(404,9297983271398567780501),(405,136901949841589),(416,139104864895076),(426,126035017979635242799349786),(428,3837377681475043098629),(437,5192923331155670732768742554009624),(439,1139514621251829917),(447,5030493198954663072433766698393620),(450,14610298723676822274079),(459,14093889002891697938463),(462,869299743725289634),(463,869299742987010207),(475,77380439947316950446899353),(478,792320313167186490822284804117),(484,8301940149613870915732),(486,38690312209626795227201609),(489,13023869716791220797448),(492,2576116112870842433710565523521556),(493,9335169525954070257737),(497,14905446628856175190060),(512,633898146196754203357199204505),(513,896305396087570564),(523,8892362091551219982469),(524,112163609419908),(525,125358017388676),(536,113263121064070),(537,126457663250566),(549,23386869886714225605918862633835342931855701868664),(550,69122452209051382017994108125363453956),(551,574474001701291445070431912105),(552,2765605485665304635302739102967568433259388952),(563,1837526928123871308),(565,923326993851793540),(568,932334193106534532),(570,27447975940),(571,986377388634980484),(572,8412724196295184293984),(574,1032553218662287141958863921200),(575,1144000075715223573),(577,14093889002892771729467),(581,128452353245149422426816524),(582,9408839379524223492253),(588,594282856124500891624589729940),(594,9187518990184724463785),(596,38387195256937462955843604),(598,1860056472676327497),(600,9445746396616225054880),(602,77380661308242536426627217),(605,38552277347015212295478140490153599112),(606,140754602811582),(607,8377090783555676090902814110048350),(622,11601851327384144534526031304542786851197755113476),(638,11474338740137988890665),(642,2765594611917571628498026719225630418546098296),(645,139104864895028),(646,38689205310393583990472724),(656,414360306131959828),(659,1837537925454864445),(662,9445746396066468855963),(682,14610393321811267543116),(683,12987084341976248877087),(688,316932297389292598356305248281),(702,9445881506804203503774),(704,8892344073304956797065),(707,633883637758609121719283343517),(714,12987084350772744921120),(715,38689352906871869996138569),(717,66797874355108026534985801),(718,14093889002892033769534),(737,9445854487954077450393),(750,14093889002893577035807),(751,131404995559591),(781,1148550411634647238),(783,1071983720276615337),(792,1085493417432424617),(805,4021840617514677665836),(808,11363487112520941248532),(809,3837377668280769347604),(814,1639371844329504812),(815,1639370194458083372),(822,402913099930024543022337191212044221743110),(823,103064911087296948547690516),(825,136350046027831),(833,572014334193557566),(836,13503521126143398363182),(838,5172640916414822477991840629104788),(849,1144046262788145326),(850,1139542658395349097),(857,32154463422797814247196944155455789787317411364884),(864,5192928284428313670220789434302621),(870,38689795628729637213290513),(880,3837377681476855341064),(888,272378244514577812723161440294),(892,1121523314164293729),(895,972878685320454165),(899,12907284502746430467211327397316503613014484938601670189236279),(900,1783494729926393914),(912,5841613759645180657457954581348376),(914,1153061708514468047),(919,349852647469084756942318556027249721770129),(924,1531281604444725268),(926,3936481720874378046881184708746229945922289670),(937,136901949841561),(946,981897982156013608),(947,141303955308656),(948,111229919737759704493654064),(949,8191075032088595030158),(959,631425591512773650771705577574),(960,1950087779065298969),(961,70124818818631641123307656),(962,216055242866692),(963,316932297389292598356305281056),(964,218254266122244),(965,1751958533056086060),(966,222652312633348),(967,224851335888900),(968,11485372114259802260143343173561759304689811081837290498541396397123870740),(971,174245675406717137581436034436176095281172),(973,9371972902526926135401),(974,41210773943013194187378537464266432632),(977,2416905),(978,3350793),(985,3449113),(988,3547417),(991,13208440776058035019849),(995,41210773960357653585544465381577629816),(996,262474421895003363621862940690),(1003,576514082174394397),(1004,8855464099249048592480),(1010,3481897),(1012,3547433),(1013,123322977864099390663901262),(1015,1783483730447679532),(1016,1819512527466643500),(1018,1824016129241759820),(1023,160950945671151468505186172948),(1026,3547445),(1027,38689795655752886191358025),(1032,3547447),(1043,3547457),(1044,262474119257666047147497807878),(1045,30225949719762040749342724),(1046,262473514794756239832910438404),(1049,3318109),(1054,3481929),(1055,1035932930072174726),(1058,96718788228420168441004071),(1059,68009493773195773224362132),(1064,277330608654923736974124187664),(1071,3514709),(1075,38688024583643434395533329),(1077,96718788228420167501348881),(1079,138548264091780),(1080,1144034165945630846),(1081,3911146643922805268484),(1082,631425892895669319290288210022),(1084,981897982156128310),(1089,3514721),(1090,5152358504997671086913338638663710),(1092,77077323039681759478480920),(1094,4722803376017522294813),(1095,3481957),(1101,3481959),(1109,1135017066924613713),(1115,3481969),(1121,107598382910851808959569961),(1122,126034354072493372836585513),(1123,8892371098750474723463),(1124,1134992872366907445),(1125,1026930674324283433),(1126,6247244619348885847475056300572676),(1128,1117012568181407864),(1129,89469698030808369585266705),(1130,1148541615004549255),(1133,8523817025),(1141,348490354683528173579786881487005587505272),(1149,1540300898059296847),(1155,8892344063958369771673),(1161,1040435979876753577),(1166,725163659088871452),(1167,140204444623079),(1174,9408668240540165521570),(1182,20737392660),(1188,711649014467035166),(1194,127558852591655),(1199,633902075796053850299794063534),(1208,125359158239381),(1210,1148557009375518910),(1214,11364045558875070693396),(1216,13208440776058035019846),(1221,70126110225834137407889544),(1223,1035953266741813289),(1225,633895424932924320242417828000),(1247,30225949715258441121996806),(1264,9372026978707803414633),(1275,9371972920119112179817),(1277,1080989268317249641),(1279,1144052852475240513),(1280,1116972980930379896),(1281,1135039062794510441),(1282,1080990362527146085),(1294,93091014645392451370721300),(1313,11363649248705133256724),(1318,631425892895399069774387585172),(1325,188023401332809),(1326,188023401357391),(1328,115457138711699237825658942),(1329,2892073),(1333,115759370103550851404333104),(1334,3416421),(1335,3023205),(1338,3383639),(1340,3383607),(1341,1153061705091571887),(1342,633902378470230605125892980893),(1343,1135044007711547416),(1344,3383679),(1345,16710443045),(1348,1482872),(1349,141303955062848),(1350,1134995623226376222),(1351,8302007711854551572616),(1354,977365239832772680),(1355,977347096280104984),(1356,2039860),(1358,633898145016036472503902929055),(1359,463926293265350729),(1361,22884892742),(1362,12581255954760372453408),(1364,267426484283635801780595769380),(1365,633883637574105654933947916441),(1366,4722938493354742628384),(1370,141295700869184),(1373,1153061708514517182),(1376,140200082071711),(1377,3416405),(1380,12654903335411828523040),(1382,1044962120432017577),(1385,11400664334043095466032),(1389,8412724170455587283040),(1390,1121528813467541688),(1393,8191070527389791625358),(1395,77380144799410671112683673),(1396,1387138925356941332),(1398,13614192579538177507398),(1400,32039854985043497118449708),(1404,77380661164109754017243289),(1406,1135032463845695593),(1407,5192923329041194566386265514852509),(1409,3416373),(1410,833258850064728118),(1411,9445872508949925167261),(1414,306273915075067924),(1415,306275014788022292),(1417,3837377684774584614932),(1419,8855464059666629992472),(1421,1148522920622260386),(1422,2596428234244067602451461721817108),(1426,3383655),(1431,9445746394416664543325),(1432,77380661308242536426627225),(1434,77380144857964063808397509),(1435,127005942538409),(1436,77378373745326614956466321),(1438,999920078253432979),(1439,15237506058024618049606),(1440,72846340749789059542712456),(1442,77380587593332631719485609),(1443,633898146676301985933656662152),(1446,7969898750789071044753),(1447,1148550411634270377),(1450,16912924697),(1451,2793769),(1452,2531625),(1457,11843278096073809510408),(1458,16912924824),(1459,3449175),(1463,3449161),(1464,2596405950115504647231148992495624),(1466,316951037953259041289128001574),(1467,6936846558870508033936546781511684),(1468,77380587593332631719485585),(1469,1387141674270367780),(1470,1144046255405473857),(1471,188025011970118),(1475,1396149973036736550),(1477,107598235332395619655786537),(1479,3514711),(1481,89464348029142593159110694),(1482,89464680070535919931039782),(1483,11437553318590417379366),(1484,186923486715933),(1485,107598124629397786098835497),(1486,1837526928593756238),(1489,316932297389292598356305248276),(1490,9445818464106941382829),(1491,188029844054113),(1492,633901471333153050184327495884),(1493,3514697),(1494,2695465),(1495,279796513545776008663348224020),(1498,186923755470921),(1500,100066161770521),(1505,10957942493868265701408),(1507,99136086609449551411879961),(1509,1387138925356941337),(1511,106692426456441132325404720),(1514,9408974485865320161375),(1516,89464680070542517336350758),(1518,1387137825643986969),(1522,14093889002891697963059),(1524,18858147860),(1525,186923486912580),(1526,213856219611140),(1527,1144046262788087982),(1530,186923486519316),(1532,257506036793989633953746812936),(1533,1148548761762848927),(1534,141303955833015),(1535,89464237222577360865640456),(1536,66497856775239681491280019),(1541,1035937876733272169),(1545,127001042673703),(1546,13208332683067894718505),(1547,186923755315220),(1548,77380144848956314797605031),(1551,139654889455711),(1552,109413756493959),(1553,1612345298226061350),(1554,38387490413869084560539692),(1556,77378373754333815083688096),(1557,2596428236965737314760591606677542),(1558,124524082295756912652320816),(1559,7969822193993922060423),(1560,107901352276055761768742960),(1562,633898145016018457555637633181),(1564,12349530151),(1565,12987084358469326438480),(1566,9187564043226247266488),(1567,127558852329543),(1568,9408924972111030050985),(1570,633883637721715641268445642897),(1572,1148524020201087142),(1573,5131994375935777747448446611333268),(1575,10957861432924001845286),(1576,99136086640974748669059080),(1578,127005942538375),(1579,131953610440816),(1581,1153061704688918703),(1582,316951037510537185169835950112),(1583,13208364209916567396390),(1587,1148519072331563170),(1588,77380661164109754017374368),(1590,1135039057156775977),(1592,633893309312739995191319216287),(1595,1135039056150732865),(1596,16912924703),(1597,16912924830),(1599,126456052301926),(1600,138553767559237),(1603,2596428236361126799469441228079136),(1604,27984953364),(1605,262474420308376188456381071364),(1606,10921224649951651635236),(1607,5192923328738667914020240177209492),(1608,15053052129185513554001),(1609,77379554481080115246923921),(1611,13577380161132121882672),(1613,106115221610655),(1618,572010483352313876),(1619,4722803383716720934932),(1624,1148554806459359385),(1625,174245675832670024294448434512366391164934),(1626,4722803376017522270225),(1629,911162558709718157057434591273),(1632,1153061708514517214),(1635,77380661380308928101482672),(1636,13134568226422474448964),(1639,13134550210374026240036),(1641,1720445434923409502),(1643,76473450434699699231654041),(1645,945892580209095124489345818656),(1647,1026940575633997924),(1648,1135012667871666273),(1650,14905446628855839596585),(1652,1085495069048758447),(1653,9445881505702342918306),(1654,6789163014883852361861),(1655,9335169515514481582200),(1656,1950081180787482629),(1658,70124486763719268796407943),(1660,1148554810352263390),(1661,2941239),(1662,11474451344426015637566),(1668,9445881514498435940514),(1669,66498889919009148548358277),(1671,1135039060378656865),(1672,1080995317645164735),(1673,229254684581956),(1674,1720445434923434075),(1676,77380661380303426583543967),(1680,11437445232199360462895),(1683,122608969900166),(1684,9187564043775398912184),(1686,77379554463060768935116959),(1688,68010157747890537750462598),(1690,126458804101254),(1691,103372603323447410662047814),(1692,495230423574843420504071676036),(1694,15790989457674050715710),(1696,1148544913472086175),(1697,77380144830940816776732848),(1698,7969822202789545279623),(1702,227056064118857),(1703,1135039056150732897),(1708,77380661164111953577377951),(1709,229254953140297),(1711,1121527164670107745),(1713,12987084341975510949919),(1719,1121527164602982497),(1720,3911115110478942248964),(1722,3837377684774920159252),(1724,77380144848956865694474416),(1727,77380440019376194692128928),(1729,1121523316177100897),(1734,76473450434700800018350225),(1736,1148545463832142025),(1737,8302034753247350358097),(1738,8191295734861366821023),(1739,1387144422915194909),(1742,9445881516149314142367),(1745,436884901674262557),(1747,9187451432340278157460),(1748,96718788228421267012976657),(1751,911162558709727164256689332265),(1754,77379554490089514531528857),(1756,70124818773587398310961287),(1758,1878068121399910453),(1759,1387141674270367764),(1760,111225898279992691584786471),(1761,68010194893607205894095007),(1762,306277763567206420),(1763,316951037510550711912844738592),(1765,77380661380308926490812592),(1766,1148557009375060127),(1767,8301940144665598787719),(1768,12987084341976315985951),(1769,127005875314841),(1770,8892344063958235553945),(1771,70126220762173494038659208),(1772,7969898764533436194951),(1773,1148550411634614494),(1775,3911115107729827995666),(1776,76170296457923878064431240),(1777,70126220834231088076603526),(1779,9187383873398870638745),(1780,8301940157860812161177),(1781,14647174191377277050886),(1782,140200014823583),(1783,633901773527633376707089768596),(1785,1540300898462081103),(1786,77380661308244735383117984),(1788,4722803383714103681053),(1789,1013431426018943123),(1792,224853684822022),(1799,13134550210374361751588),(1800,101167352062087),(1801,1032535084037082625523725967380),(1804,12349530175),(1805,10330361346455935025169),(1806,61147084234343095743297911228283338828),(1807,8120967233),(1808,14093889002892771991614),(1809,30830486416546749686530052),(1810,12987084341975510999072),(1811,10330307299411780313096),(1812,6789163015433339699335),(1813,9445854489604955504793),(1814,38387305910391852656607276),(1815,74961665786207281618296980),(1819,70124486763723117422649479),(1823,194070715285577),(1824,9150292209824074612856),(1825,841831266569043630429194067974),(1826,30829305680793252013326340),(1827,1135008822264774680),(1830,316951037621258201802096492582),(1831,21761550277852453192908804),(1832,16913473636),(1835,21270224078386015904499766872292966448),(1836,911162558709727164257830248496),(1837,576514084724539412),(1838,77380587593335931865243849),(1840,122105418783589787157012521),(1841,12101532540046328537156),(1845,11363649242107862130708),(1846,8560118009301034123397),(1848,71939646596761015184359593),(1849,14905446628856040955950),(1853,1783483733065326668),(1854,9187302802008508219551),(1855,1135012667871666289),(1858,77078171598925695356076152),(1859,106390195064589518612693065),(1862,140200686051481),(1863,1148550411634647206),(1864,89464348029142593159110664),(1865,2150190460838805019490860472279079),(1866,70125667467947571359719569),(1867,11437445230550093045801),(1871,89767428043307229095829545),(1873,262474420123940274566078980100),(1874,12101532543344930529348),(1875,419245490346004150271289614525277229457428),(1876,257522055762161382530610438152),(1878,8523817057),(1881,6789163015433608175749),(1882,22952861790),(1883,107598235332395619991330857),(1884,89464347812967061796225029),(1889,77077913403062607148753104),(1892,55616823417928518548480145),(1896,11363649245956354228265),(1897,14130782456952109105200),(1898,1531279403542552601),(1899,14942110420226847948804),(1900,1121528813467279513),(1904,68010268698594047796912273),(1905,2150079035656061487387155575750660),(1906,27447730180),(1907,127006345191593),(1908,14905541226988472623148),(1910,26642669572),(1911,1044962120432017543),(1913,96718788372538105765634065),(1914,106115221610668),(1916,15053115188926749458508),(1917,8276168943170207741596599920943166),(1919,519972726879255022190654491360937594175532),(1920,72846230253987597116801177),(1924,1135012667871715449),(1925,76472970373431441928667166),(1926,77380587593328782958895257),(1931,2292090563389149884055163708162052),(1932,102762384340328391255310340),(1934,224853684903957),(1935,77380144799411770624311449),(1944,12101532526851450544135),(1947,138553096519884),(1948,1135030815786934473),(1949,16912678967),(1950,623989788998452445540180819998),(1951,138550545940501),(1952,224853819301909),(1953,8301940157860812103828),(1956,62870599701049876713406600),(1958,136904701305001),(1969,13134550211474074664996),(1970,1144046262787883087),(1973,1148556455794106393),(1975,1842159169135091718),(1979,860288145685758111),(1980,139648178307127),(1983,1992487067235167412230),(1986,5172640919436952465024179795992712),(1987,1153058407294771353),(1989,1148524020133863583),(1991,11363649248705133297709),(1994,8301940157860208124039),(1996,69288585408782522452176451848590475270),(1997,1878058226131181645),(1998,4259616578594999148371789269534631863773618204),(2000,76775645023141753464930473),(2002,572010483352510493),(2005,596755108134178590791965081757),(2006,549700692219197857197966221469),(2008,828762948294164639),(2012,1135008273449427046),(2014,8301940149613669589140),(2019,8302007711854551572628),(2020,9445854485755054194857),(2021,9187491959789122166932),(2031,77380144799410672119316625),(2032,74961702855362755492569208),(2034,76473450434699699634307231),(2038,9408956492908697215096),(2041,1144036914724708510),(2042,345768926515665459991283141704777471303812),(2045,9408956471466810867737),(2046,1135000025098764425),(2047,32040113316021720032788484),(2048,41376927459830768032759462162523799705),(2054,122105677222655503525879854),(2059,38387564205352827518263364),(2067,8892375604549394178212),(2068,1153061708514517087),(2069,77077913191360984840945823),(2076,16912728089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81e32c8c31199d 0x8cc288843d1b5d 0x23843f48b67116e 0x3d468a88e511be) (w 0x81e1668611040e 0x133c6678a6f1975 0x30b2115c6110cb2 0xb6626384ad0cfa)) (q (w 0x293a178c2bf1ce5 0x47e3718003023e 0x2e641b181991549 0x40c7fd89da85f7) (w 0xc1e1e181110696 0x23447f6869b17f5 0x43a19cc5450a9a 0x14845618301052e))) (q (q (w 0x43e0f0850706b2 0x4dc09c80a308e1 0x86c720816102ce 0x69c4c68327047a) (w 0x13bc0508f488677 0x3fb41a4c8f3010e 0xdbc58e8d410342 0x69c3a7898d06ba)) (q (w 0xee419c833a869b 0x9fc08382708677 0x245c1a6833b13b6 0x284c5228a2f060e) (w 0xb343a782fb126e 0x270c4d68003149e 0xcee37486e30032 0x208c1ea838f0d65)))) (q (q (q (w 0x1d3c3f387e51106 0xd361af818d0aba 0xd3e1c78deb0709 0x1424180840f1c9d) (w 0x207c5818ac30622 0xd4e3a786cd07aa 0xfc1a9838b069d 0x3fc1a68bd90466)) (q (w 0xb340f08b1d06c2 0xd042ae874f031a 0x29142e5833b12b2 0x270c4d68003149e) (w 0xcee08f86e30032 0x91a179c67905e5 0x1bc41008e93167e 0x2c741b0835f05e6))) (q (q (w 0x103c3a782cd1cb6 0x7842d98b13081a 0x36bc7498aec869b 0xd841af82f30de2) (w 0x36ba1a9c5b3059a 0x22dc2888bd90b9e 0x1fec4008a750fca 0x14d42c58353062a)) (q (w 0x103401b874f021e 0x43e0f085b31626 0x1544158c2b117f5 0x245c0d3834d021e) (w 0x24dc0b483b9060e 0x293c166874f05f6 0x28ec522803713b6 0xd3201bc9c3135a))))) (q (q (q (q (w 0xdc4ac818d01fe 0x270c52789ad148a 0x297475340379476 0x207c53a8b031912) (w 0x43e72d83d7103a 0x126a158c3b90561 0xdc1a040a18142 0x64001811f0676)) (q (w 0x97c11440378dc6 0x47e510875700da 0x16ac1b58df51d09 0x3fc48b8a97037e) (w 0x28843ab8a130a96 0x295c08f89590453 0x117c2ec845685f7 0x1ccc2b688d109d6))) (q (q (w 0xc1e3ab8735097a 0x10141838181031d 0x3fc2848055152e 0x200c3f2885f0466) (w 0x24dc1b183151002 0xb340f0860505f6 0x25645108a130032 0x26b41a08a57023e)) (q (w 0x295c01b8003149e 0xb3a0c7c6e31386 0x1ffc4ed838114f6 0x8a449b83630216) (w 0x28843ab8019059a 0x784527811f12b2 0x23cc2a58c928453 0x6040c48a97126e)))) (q (q (q (w 0x2884509817d030a 0x60411483408303 0x1d5c08f8959031e 0xc4e180371442) (w 0x1b8c52b89ad0032 0x37b405182c4806f 0x5840b38139047a 0x6061dc8339131a)) (q (w 0x6041b782191bd9 0xd3a0c7c98d034e 0x2f641198361007e 0x209c3f483d707aa) (w 0xfe30281e1059a 0x358c2ab8f1d1921 0x63c4ac803f110e 0x39448b80d7148a))) (q (q (w 0x643a780eb126e 0x63e4ed8a4f0b96 0x56c7f684ef0195 0xdbc3978d41016a) (w 0x21c19c81810542 0x6840c688f312b2 0x9d44ed818f02fa 0x295c4c68a450b6e)) (q (w 0x24dc072891701ae 0x293c00c874f01d6 0x270c4d680030682 0x85c6f640b58dc6) (w 0x4e4052826708d6 0x5840b381510276 0x1642052ccef131a 0x209446288830a02)))))) (q (q (q (q (q (w 0xd220adc3d7103e 0xd741b7815b0342 0x15442bc8fed014a 0xb344c681a70562) (w 0x24dc072891701ae 0x28ec2fc874f01d6 0x298c2c840a5949e 0x2e2c645850117b2)) (q (w 0x56c536836106be 0x25642ae818d089a 0x291413a89db014a 0x36c0768a57059a) (w 0x28ec2fc80190e9e 0xc2c13140a5949e 0x2d4052834082b7 0xdc50989ad0006))) (q (q (w 0x3a12052c6e31386 0x152c2d584b106d6 0x288454b8757037e 0x3ac48b8937014a) (w 0x270c52b803701ca 0xa7409040378dc6 0x79c1ae836106be 0x2f429985390a6a)) (q (w 0x643a282cd03c2 0x293c52285cb0682 0xf0c38d85850efa 0x37cc70e40a58032) (w 0x43c53a88b70b16 0x14e429a87fb1002 0xe440d58141012a 0x19dc104825d054a)))) (q (q (q (w 0x156c0528a3b0bf2 0x293c3a282cd148a 0x5bc06540a58032 0x4e407c807f0646) (w 0xdec04f816702c6 0x6dc27b854b1f62 0xd8c0c88b1c80ff 0x83c479807f126e)) (q (w 0x26341e189170696 0x7840528a211426 0xb34302824513b6 0xdc3a289ad148a) (w 0x644e18003149e 0xa340b1407f8dc6 0x2e42cc8fad02b2 0x86c202805308ae))) (q (q (w 0x39042848079085a 0x263432b84990cde 0x6cc52786050b6e 0x5c406582f8816b) (w 0x39040b1828f00f2 0x15bc4688151014e 0x152c0d985990ae6 0x5440ab8530814f)) (q (w 0x13ac270828f11a2 0x29c77085a905f2 0x152c0d9898d009a 0x270c68581f3016a) (w 0x152c0d985b7135a 0x288450983c30e1e 0x181412289db152a 0x293c3a28a45059a))))) (q (q (q (q (w 0x29403f811100da 0x270c4d68019006e 0x82a036c0030dc6 0x103c1c8806f0f46) (w 0x2f641198509079e 0x1f9442f881f052e 0x65440088031606 0x24dc1b18b1d062a)) (q (w 0x172c03f811100da 0xb34302824503c2 0xdc3a289ad148a 0x1b8c4e18003149e) (w 0x11f477f406d8032 0x239440f867f0a22 0xf5462e886d117a 0x18143a282cd007e))) (q (q (w 0xd7c1b083930ad6 0x1d40598ff2807f 0x3904216821b00a6 0x13dc7708087024a) (w 0x291401f818911e6 0x276c2db85cb0e36 0xc5201fc1bf12b2 0x152c01f405395a6)) (q (w 0x2a5c0298363126e 0x256407f8393122e 0x784302824500da 0x1d1450982cd148a) (w 0xdc0528a21149e 0xc4e189ad0032 0x1b637183410dc6 0xc52037c1931745)))) (q (q (q (w 0x3f43fd878d1ce6 0x7ec1008745097e 0x103c16686770de2 0x7842fc85b31626) (w 0x6441c3856080eb 0x8fc71680b106c6 0xd2c03a85670ac6 0x9144ed83c3122e)) (q (w 0x1bc40fd8201148a 0x7840ee86590cb6 0x6416686770e8a 0x293c4d685f91386) (w 0x3a4a03ac0030dc6 0x2a044c08d150906 0x1d40888247164a 0x80432d8659081e))) (q (q (w 0x16cc37881dd1626 0x1d141668a4503c2 0x17e44e18019014a 0x1b451d8677135a) (w 0xdc00186e3149e 0x643a2823a80eb 0x3c640308eb880ff 0x40425f87df10ae)) (q (w 0x73c4ed807f01fa 0xf0c48b834b0206 0x2943a282cd148a 0x26b42fc89c30032) (w 0x293c0368a3b0cee 0x1d401b80030dc6 0x34542128278814f 0x215c53a8a810a22))))))) (q (q (q (q (q (q (w 0x2c633b85f90e8a 0x14fc32f8a6b1a29 0x3ba43c58833114a 0x8c2059c7450722) (w 0x229402a878b03f6 0x1ad420e865f08ae 0x1fa45b388b70a22 0x239446f88e10986)) (q (w 0x12140598a610512 0x2c42848507080a 0xd8c1b0835f00fe 0x17e400c8745059a) (w 0x3e7428840b38cee 0x88205aca751502 0x121405a881d0ff6 0x97405885090a0e))) (q (q (w 0x643a282cd00fe 0x20b203fc6770bf2 0x14e341805303be 0x65422b808711e5) (w 0x36bc1eb841d0986 0x29d445b881f0a22 0x2543fd88011606 0x121429b80530722)) (q (w 0x2c42848507080a 0x284c1668a4504ba 0x19dc2fc80190e8a 0x14cc6c980ce80a7) (w 0x6cc2848507090a 0x159c2b1895904f2 0x1fc02985510ad6 0x1d40538a950166)))) (q (q (q (w 0x1b451d85f90cee 0x26b452280a51442 0xdc3a28a131386 0x6400186e3149e) (w 0x14c068834080a7 0x293c01b8745135a 0x1b8c00c89c30006 0x373c6858a0080db)) (q (w 0xd740b0803f0272 0x1d145228271037e 0x245c06d80ed01ae 0xd04075893701ca) (w 0x640018a4f135a 0x152c54b80371426 0x24dc072806d1442 0x1b8c4e1805301d6))) (q (q (w 0x14440238f7e807f 0x15411987df14ea 0x39406b8169024a 0x2f941864075862e) (w 0x207440f8a811606 0x1d44ac8393079e 0x141203ac0e5122e 0x16a44ac84eb09c2)) (q (w 0x1d403fc5510ad6 0x245c0df80d7131a 0x1d6075893701ca 0x2561e18347024d) (w 0xb340f0860500e9 0xfc04a83410e8a 0x293c01b8a13135a 0x2a5c06b80190006))))) (q (q (q (q (w 0x1b451081bf0a96 0x3ac49b80e5122e 0xfe37189c300a6 0x22f42a88d931b5d) (w 0x322c3ef87e902d6 0xb341b0835f02b6 0x29633b85f90e8a 0x1e347748ed314c1)) (q (w 0x1fc3a282cd04ba 0x29404a807503b6 0x6fc01f8a3b0bf2 0x1b45108a970a96) (w 0x3b406d8917126e 0x14c06b80e501d6 0x291450980370e8a 0x293c16689c3131a))) (q (q (w 0x1b8c4d680190006 0x270c04c89ac806f 0xc3a01fc6e3006e 0x207c5408b0317ca) (w 0xc3a029c3cf103a 0x1b617e838d15a6 0x63a03ac1a70301 0x323a03fc019031a)) (q (w 0x1d5c2a58095837e 0x1d44ac807f1442 0x39448b80d70b6e 0x1d618b80eb126e) (w 0x6203fc35d0682 0x36c0768a4504e2 0xc52789ad0682 0x1b8c4ed89c3007e)))) (q (q (q (w 0x152c0df8dee8133 0x293c39d874f1442 0x26b403f8098814b 0x24dc1ae8a57014a) (w 0x270c072891701d6 0xc371803f01ae 0x29b403d407f8032 0x1fc51d815b0fc2)) (q (w 0xdc30882cd148a 0x3b40018a4f135a 0x270c00c803f01b6 0x10bc2f3407b8dc6) (w 0xb5c0518a010436 0x263409c82d3009a 0x17740a1878c809b 0x3d433f87031ce6))) (q (q (w 0xb745da822b040e 0x28bc02689590ad6 0x3b421a8a450c92 0xb6438d830b01b6) (w 0x5840b382cd0c22 0xd740728917037e 0x1d140a58a210a96 0x35c00c89ad149e)) (q (w 0x1fe37480eb126e 0xb64085810d015d 0x28e3a282cd0c22 0x19dc0ad8c8b189d) (w 0x276c03f8a3b0842 0xd841af807b0146 0x641668a450616 0x293c4d680370c22)))))) (q (q (q (q (q (w 0xfc06d80ed0006 0x8e203dc6e31386 0x1d41bd836f1636 0x24dc4d6898d145e) (w 0x49a03ac6e901d6 0x146c0858959034e 0x1d404c407f886a 0xc4e1803f14ae)) (q (w 0x15d433940998dc6 0x1d3c51081bf0d1a 0x263403a89db0132 0x35c00c8003149e) (w 0x3ac49b80e5122e 0x1b8c52b89c3007e 0x14cc3ab809480eb 0x102422882251442))) (q (q (w 0x293c3088019145e 0x256204aca3b122e 0x15442ae867517f6 0x291415c82f51cb2) (w 0x1ba404a40998c22 0x22dc3b48a7c812b 0x19d42a88a5b10d2 0xdec58d8d090e6a)) (q (w 0x28843ab854b012a 0x64166898d0132 0x39406b8a4f0c22 0xc5c51d80eb126e) (w 0x3adc3358a2e812b 0x23444328a6d14fa 0x12f42a8856d14b6 0xdec2a58b1b0e6a)))) (q (q (q (w 0x1cec3a780a51442 0x18444c68019012a 0x39448b80d7149e 0x25651d80eb126e) (w 0x69c526851b024d 0x276c1a3810b12b2 0xf0c52b8075012a 0x644d6898d0006)) (q (w 0x245c06b8037086a 0xfc075893701ca 0x99203ac6e31386 0x1344628959103e) (w 0xb343248a2f0812 0x1c6c4d68611086a 0x5840b38a4f0e8a 0x1fc2026c1bf0a96))) (q (q (w 0x1e3433f830d03b6 0x4241cb872917ca 0x207440f8a811606 0xb342b58393079e) (w 0x1ba402640958e8a 0x2541698958809b 0x6452280ed01b6 0x35c4c6804d06de)) (q (w 0x24dc3a2814b1442 0x293c072891701d6 0x3bea026c019135a 0x11142248117099e) (w 0x2dbc45b80550a06 0x38047cc8a811586 0x207c41088230246 0xe341e7810d103a))))) (q (q (q (q (w 0x1344ed834705fa 0x35c52283c30b96 0x184416c807b01b6 0x52c51081bf059a) (w 0xdc0018a4f0e8a 0x24dc00c8075135a 0xfc072891701d6 0x409a026c6e31386)) (q (w 0xccc67a40958c5e 0x28e3ab87248133 0x3c32052c3331c6d 0xccc18e40a78eda) (w 0x2c61a28de6815f 0x5fa059c7731afd 0x182c75b40b58c46 0x32e3a18e86817b))) (q (q (w 0x3eaa067c33318cd 0x340a340d18382 0x3d628a8400801b 0x362009c01300b9) (w 0xf0c79e40d98eaa 0x43e3aa86c081f3 0x113a090c1b10399 0x193417941418c56)) (q (w 0x51e3a18e568287 0xf320a5c5f30de1 0x22416a41578bee 0x5be0f0829482b3) (w 0x3fd208bcc97022d 0x740ad41718a2a 0x10602089be803b 0x482009c32f0025)))) (q (q (q (w 0x334c77d4121867e 0x5fe64b81f082b7 0x34b20c0c5190e01 0x360c0a3418f8366) (w 0x56c28841938ab6 0x41c53a8a810f1e 0xe341e7881d021a 0x1c8c36e801e8357)) (q (w 0x1ee44028a81022a 0x1abc2c9888710f6 0x37c16882c90d62 0x40407e8747034a) (w 0x7e2ad8019033e 0x2ddc36e840f1965 0x14e472d80ab0046 0x67c0808747004a))) (q (q (w 0x11840aa40238ab6 0x156c14987970b7a 0xc42012c10d0e8e 0x2014561813f0e72) (w 0x45206fc86d10ca 0x38aa033c19b00ce 0x1504438413f868a 0x2c943f2816e82ab)) (q (w 0x69618887fb1002 0x37c77488e317c9 0xe4469e41c1971e 0x1d1c5bf8257171e) (w 0x107445086750ab6 0x2b3430b85e314ae 0x29142e58213169e 0x73635385eb0446)))))))) (q (q (q (q (q (q (q (w 0x103c52e878d0381 0x142407e810100c6 0x17ac2ad8747030e 0x18e0cf8a450036) (w 0x295c3aa8b070391 0x24dc0e68a3b00c6 0xd741b1836106be 0x291408189db0036)) (q (w 0x295a031c6e30032 0x61e5a78acd174e 0x107436c824308b9 0x144427686671ff6) (w 0x295c3aa809b0392 0x2ac0c38a3b0046 0x10d400d85eb00c6 0x64522810313b6))) (q (q (w 0x8e37186e9145e 0x7c2f681d114ad 0x10d400d8023149e 0x64522810313b6) (w 0x7ac37186e9145e 0x1b8c48b8a210a3e 0x30c29b805a803f 0x109411b81b711e6)) (q (w 0x2ac28880fd0202 0x276c00d83c3016e 0x64451d8a450206 0x25640f2893706c6) (w 0x6401f876d01fe 0xd0437189c3122e 0x1b8c4e1803f003e 0x16e08f81ea8047)))) (q (q (q (w 0x84c07f817b12b1 0x245c08189db131a 0x16c52b40638dc6 0x1db45a280630046) (w 0x6400d85eb09ea 0x7c2c28435148a 0x1b8c4e18917007e 0x16e2b78fe08047)) (q (w 0x2b342f182d317dd 0x47c08189db0426 0x6c2f68a3b0bd6 0x1b8c5278a450032) (w 0x8c3748a2f03d6 0x270c21a801f0b0a 0x7e3718917007e 0x23cc27d8b7902f5))) (q (q (w 0x1ee4109876d00ce 0x180c4308a3b149e 0x17ac4c68c170be2 0x291448b80190036) (w 0x61c4ac8a210dc6 0x28ec5278a7501fe 0x305c2f8860310ae 0x40c4ed86e9145e)) (q (w 0x6c2f5801f1426 0x291448b8019007e 0x3e94142401f8dc6 0x270c510879d126e) (w 0x291400c801b0bd6 0x7c01f83330dc6 0x18e2f8826e8047 0x2bc50983410666))))) (q (q (q (q (w 0xfc00d801f0046 0x8e3718a450032 0x1fc2033c75502d9 0x1e441c48b031486) (w 0x33bc15087070706 0x26342888429093a 0x19c52785cb034e 0x1f1c111802514ae)) (q (w 0x368c49b85eb0b6e 0x6c21a80df003e 0x1e3417e8a45007e 0x43408387851062) (w 0x6401189db04fe 0x122a04dc6e31386 0x9a442e81a1012e 0x196413385070a1a))) (q (q (w 0x12345ce8c91081a 0x15642a98e7b1a82 0x1e243d3809b0aa2 0x4340838bed0f1e) (w 0x368c49b81a7131a 0x293c3a7827f003e 0x10d40128a5700ce 0x8c4ed89c30446)) (q (w 0x291401f801b0bd6 0x69c10180190dc6 0x24dc01f85b7003e 0x8c4ed8a211b46) (w 0x19e37189c30032 0x293c3aa902902bd 0x284c1ec860314ae 0xfc00d822300ce)))) (q (q (q (w 0x368c49b82fd148a 0x6401189db1442 0x1cda033c6e31386 0x25e34a8dcb2056) (w 0x1cc4677810f1689 0x2c1c7f680971a32 0x295c3aa8dcd06de 0x17c45278a13004a)) (q (w 0x26340338a3b0bda 0xfc00d85eb0446 0x28846d18937148a 0x270c00c802313b6) (w 0x9637183410dc6 0xf2406f8eb51315 0x293c022810d020e 0x10d4045851519ae))) (q (q (w 0x291401f801b0bd6 0x20400f81b30b0a 0x16dc4e182fd004a 0x1b8c01189db0032) (w 0x3cc0548162808b 0x19a44758d8d027a 0x2c1c38c805b11a2 0xd8c3b68fe5126e)) (q (w 0x180c6e28a4f06ba 0x6c0228a130812 0x7c0d98a45007e 0xbf400c80250102) (w 0x1b8c4e1802313b6 0x28ec6608a4e8047 0x1d5c2ba85f10c06 0x6c0118a57023e)))))) (q (q (q (q (q (w 0x1b8c5228019007e 0x1b8c1a080250b0a 0x14243e48b7e8047 0x237446f8ac316ce) (w 0x2cdc51d8c250e52 0x396c1c98a45020a 0x14e4021835f06c2 0x1d1c2b5818d194e)) (q (w 0x644e18a2114ae 0x1b8c4ed802312b2 0x9601f801f160a 0x10e48381191ba9) (w 0x11652785ed04dd 0x941bf8a130086 0x6c00f89db160a 0x295c2b58a45007e))) (q (q (w 0x64371802312b2 0x8c4ac810b0682 0x1a5467740258dc6 0x19e3aa8b471f0a) (w 0x33ac13380e90af9 0x36462d80671636 0x163a040c755131a 0x2b0c43e8c67049a)) (q (w 0x20449b853b1732 0x17ac4e1898d0116 0x6342ae8a450036 0x8c4ac80191442) (w 0x7c58286e313b6 0x2060128755007e 0x20404dc0631425 0x276c52280190036)))) (q (q (q (w 0xfc00f8b050dc6 0x7c4ed8b05008a 0x291400c803f0036 0x256408583410dc6) (w 0x319a022c6e30046 0x26c3ab84f5168a 0x17ac4c686e9145e 0xc1a040cb0513b6)) (q (w 0x9ec58d81f50072 0x28ec1098dd7049e 0x17ac4c685b70bda 0x2c1404585150682) (w 0xe60408a4f13b6 0x293c01c815d1425 0x94022810b0102 0x7c011801b12b2))) (q (q (w 0x643718a45007e 0x4f40bb401b8dd6 0x4b44b88456803f 0x9603783d08047) (w 0x39ca01cc04b08b1 0xfe1368bd91dae 0x1efa022c47f138d 0x293c51d88c5112e)) (q (w 0xc026860b0812 0x26b401b807b00ea 0x1712001c6e31386 0x1f7c5368a810b3a) (w 0xc51740378fc2 0xe37486eb0dc6 0x6ac40f840d1a25 0xe343a3855b079e))))) (q (q (q (q (w 0x1a1467e8d20809b 0x1c141aa406f871a 0xf443f78135103e 0x1d1c0d082c7155a) (w 0x106c25d40758f76 0x6a40448159013a 0x3d942f2407b89f2 0x2dfc0fb841d1c46)) (q (w 0x237c4088b67170e 0xa4433f872911ca 0x9aa040c55b0e36 0x298403788e51ce6) (w 0x135c39e85928137 0x4343c240a98342 0x411186171142 0x2c1407680db148a))) (q (q (w 0x6c07289170006 0x1cda055c6a70dc6 0x1d5434b83bb02ca 0x25c0a88d18815f) (w 0x2bc1b78b071fda 0x23ca057c98d0eaa 0x13415a807500f6 0x3b406d898d145e)) (q (w 0x69c0578a57071a 0x24dc17e810b12b2 0x291400085eb01d6 0xc582801901ae) (w 0x1b8c00d80e5122e 0x1d42db861880eb 0x1d1c2ad806f1ce6 0x1e3445180af14ae)))) (q (q (q (w 0x172c0868e010f12 0x88c06b86a70156 0x284c52280010bd6 0x25640d380ed01b6) (w 0x2c1400c82fd0216 0x245c07589370006 0x1be371801b01ca 0x9a03ac98d0895)) (q (w 0x36440b081370276 0x1ba403a870d0e1e 0x42f5898d01ae 0x25640d38a450006) (w 0x245c07589370216 0x1b8c00d89c301ca 0x9c1138a3a804f 0x2c145228001004f))) (q (q (w 0x270c07289170006 0x1d63718a4f0036 0x2dd402687052019 0x20472286151ce6) (w 0x1d3c17e85eb0b96 0x4343c6838d0ab6 0x28ec2f6809a809b 0x38043c688a3009a)) (q (w 0x295c2ad838d021a 0x1bc527874f00ea 0x641118b0505fa 0x288452280030002) (w 0x245c07680db1426 0x1b8c00d89c301ca 0x19c4c680ce809b 0x69c05740678116))))))) (q (q (q (q (q (q (w 0x19c4ed810b12b2 0xc00085eb01ae 0x245c0758937148a 0x19e371801b01ca) (w 0x39448b8a450159 0x1be5108a570ab6 0x284c001801900ce 0x134371801b1386)) (q (w 0x6ec17b8a3a80cf 0x1ba45178e2f0bda 0x17ac00c83c301ae 0x3ac49b8a450002) (w 0x6c07289170116 0x1d63718a4f0006 0x403a802713b5 0x293c4e18a450006))) (q (q (w 0x134033806f0dc6 0xc00c801b1386 0x9e37586e31426 0x2143ed80a911e5) (w 0xe3408681250f1a 0x13611187470ab6 0xc247f6836f160d 0x28bc2f88a3b1982)) (q (w 0x13452b87550dd2 0x2c140858959034e 0x400c898d01ae 0x146c5108a450006) (w 0x3b406d8027086a 0x39448b80eb126e 0x28ba026c6e30036 0x134031c6e900c6)))) (q (q (q (w 0x9c52280030002 0x1fc4ed40678dc6 0x24dc48b804d00ce 0x6c06b80eb01ca) (w 0x1b8c28580270dc6 0xc000802707b6 0x284a013c6e3148a 0x3ac49b80d71f7a)) (q (w 0x39448b8003004e 0x2bfa026c6e30036 0x17c402d8a3b0cce 0x1db43748a2f11d6) (w 0x25641ed854b131a 0x291400080d70216 0x2c1401380eb126e 0x6c07289170006))) (q (q (w 0x284a026c04d0dc6 0x16e0df884700c6 0x312c13086931ce1 0x17c451d8aff0cd2) (w 0x3f947148a2f0862 0x152c2f5898d0dd2 0x1db40df88471426 0x402d89db0ce6)) (q (w 0x3ac49b804d148a 0x245c06b8003004e 0x16e371801b01ca 0x211c02d83db1425) (w 0x3ac49b81bf009a 0x401380e5122e 0x6c06b8003148a 0x637586e31386))))) (q (q (q (q (w 0x2692001c8cb133d 0x6e4c789a30bde 0x232c00186071345 0x181c30989a2804f) (w 0x16e2708dc2809b 0x18e0008e1f0031 0x15b466f86090ec9 0x397403184790146)) (q (w 0x17ac3aa868f1982 0x1bd402680030036 0x236c00c40038002 0x1bd4001879b0002) (w 0x1bd435286e90002 0x33458d40038002 0x246a00dc75512ea 0x271c02280e5014e))) (q (q (w 0x1363798000808b 0x397408580171299 0x330400d8a07139e 0x286451286070d1e) (w 0x1cec37a85eb12ee 0x64001804d0e9a 0x265410240178002 0x17ac00184f5168a)) (q (w 0x6e39d80010dea 0x3de2033c0431ef1 0x277c0338551110a 0x1a9c00181690036) (w 0x6e00086f50c0e 0x10e02180ff1235 0x169c215841502a9 0x14544838dd502e2)))) (q (q (q (w 0x10c2a880ff1236 0x13d4022801b12ba 0x1cec37a8a3313ee 0x5c0008003009a) (w 0x5408589488037 0x15d443c88d50016 0x199c36740438ada 0x28c5a7804309e2)) (q (w 0x5c00d868f1982 0x1bd42f5804d0e76 0x28fa00bc0030002 0x274200dca330bde) (w 0x2b6c50d40438216 0x6437a804d0e9a 0x243a022c0170002 0x13d45a280ff019e))) (q (q (w 0x17bc4bf8a0b12a2 0x437a85eb0c0e 0x2432026c7550006 0x13d45a280ff019e) (w 0x25ec78585fb1412 0x17ac18b804d144e 0x1bd400d87550006 0x253a026c5850002)) (q (w 0x40c48740438086 0x25c43a85ad0366 0x46c4e98a0b09ea 0x1bd42f586070bde) (w 0x1d5435380030002 0x3d2033c57504be 0x40c486806f8366 0x289c4e885fb1412)))))) (q (q (q (q (q (w 0x1d54001825f00ce 0x437a80170036 0x5c026401b808a 0x31fa022c01b008a) (w 0x10c00086f50bde 0x236c00b801b008a 0x5e37480010032 0x5a00dc08b1681)) (q (w 0x17bc50540178dd6 0x17ec51340438c0e 0xa2021c0431412 0x18040994029940a) (w 0x3fc78540458dea 0x1f644f0825f008a 0x1bd458b831700c6 0x6446d8001002e))) (q (q (w 0x5c58b812f0002 0x1f62022c0010dea 0x7d401a8e1f1e86 0x375c127827b0032) (w 0x84c4fd808b0bd6 0x11419980170052 0x1bac00180010dea 0x63c43a85aa8007)) (q (w 0x315c28a81b30aea 0x1bcc39d8b7d0e96 0xa42e58e1f0fb2 0x5c001804513f6) (w 0x600080190dea 0x2001c2af1f41 0x6fc07d40018dd2 0x10cc7a18de9002f)))) (q (q (q (w 0xc540f488cc8033 0x2c0c70940299486 0x1365e78592808b 0xc42031c35f19c9) (w 0xf52033c66d05fe 0x1d677483d105e2 0x19e40287e900cd 0x378a03dc2a304cd)) (q (w 0xb24774407f8426 0xe001861e8103 0xf5a014ce730051 0x39ca040c3d10102) (w 0x1d603a808104a6 0x52040c3bd0465 0x40c5dc4097967a 0x209c3f480808137))) (q (q (w 0x221c7128bc68103 0x67c16680811082 0x206308806b09aa 0x28e1cc81f9170d) (w 0x35c1198b590629 0x29e095812700aa 0x452054cad31da1 0x2ae1b180dd02a6)) (q (w 0x2b65928c391845 0x2ae0c881e10155 0x3d2057c2ed049d 0xadc1ea40b7838e) (w 0x3360c68dd08187 0x1fd2061c3910185 0xa6c34440d99a2a 0x11c41440df8e46))))) (q (q (q (q (w 0x1e243e640478a22 0x20416040e98346 0x1a41e985928103 0x3d60d082cb09ae) (w 0x2e4c2208c131cb1 0x13543f088391166 0x1c141ca8726820b 0xe9c3b18aba821f)) (q (w 0x7843058d748233 0x47e1988c9a8237 0x34a2096c6270bc1 0x7e4771412f8662) (w 0x288c3b98a508267 0x15cc6ca85a8826b 0x5460758ba2826f 0x54e1168ea30619))) (q (q (w 0x179c3488c210861 0x102c58641558bc6 0xa9c614415983be 0x57e2048cc882bb) (w 0x157c3a1867d0e51 0x5962fb8ea482c3 0x1d8430d8d270e6d 0x5c630e85e082db)) (q (w 0x14630d80511d1d 0x2142068c32f01a1 0x30f20bdc2bd057e 0x1dd461a41878a2e) (w 0x30ba0d1c337037a 0xa9c10f8d45002e 0x145c76c8323064a 0x1b9c2524017866e)))) (q (q (q (w 0x70667c8a588357 0x26420e4c6390301 0x1d6c0e441cd8002 0x3a5c67d8c14839f) (w 0xd0c3ba81c883a3 0x67c1668bf883b7 0x7963a2806c83bb 0x1a8a0cdc19b1c35)) (q (w 0x79e2f385e10556 0x1ac5ff8b571da9 0x7a6000886e80d7 0x1c8a0f5c3331c21) (w 0x1fc42aa867d0e0a 0x1e3c3c68789173a 0x10ac06241f18a72 0x68443541f38c4e))) (q (q (w 0x9ec143895e83eb 0x452c420384b2 0xff4141839e840b 0x6d60da8b3905d2) (w 0x81e3b9862d0e01 0x14a06ac0ef01a9 0x14e49c88c901d6 0x331a0c4c1891b51)) (q (w 0x12cc0f942098ec2 0x4b609681e708d2 0x136166819f0099 0x3f2a0f3c0f30249) (w 0xabc133420b81de 0x3ba426480d8842f 0x196432d86bb11c2 0x317c61588b11136))))))))) (q (q (q (q (q (q (q (q (w 0x156c3a3816b1c9a 0x36ba06cc5b30cee 0xa2c10b416b89aa 0x85e1ab86d90dae) (w 0x8660de8c691555 0x88628986270e01 0x350a112c3ab0e65 0x144218422789da)) (q (w 0x13dc25a42298c36 0x57c7cd82728457 0x2faa0afca6d1c1e 0x37c3934231880e) (w 0x8de1c68ef281bf 0x8e619f81b11c5d 0x23ea11dca7f135d 0x8f62ad859314ea))) (q (q (w 0x1ee1ab827d00f5 0x4ec193804f02e5 0x2141a280ae809f 0x14643739000815f) (w 0x15bc79b413b8c52 0x3bba02dc05b02e7 0x15ac62e423f885a 0x39fc63b89ec8487)) (q (w 0x5ac511424594aa 0x5ae52889af142a 0x389a019c0330935 0x1d1c10240dd81ba) (w 0x63e28a818e848f 0x89a05bc779016d 0x18ec05742278c5e 0x3e600080f8815f)))) (q (q (q (w 0x85a0dac1d50369 0xbf40b7407b80f6 0x7ce23481f282df 0x1d2107c2cb041d) (w 0x1440b640758e8a 0x5ee12a817a82db 0x1320acc0ed02b1 0x5ec0a7404d8e9e)) (q (w 0x4163028104829f 0x5ee50a85fb1479 0x28c210bc0011231 0x18c2126ca3d0bde) (w 0x274a007c1ed001e 0x4aa127c9cd0bf6 0x71c28a808b067e 0x26bc3078a5084a7))) (q (q (w 0x1bd4000825304ab 0x29442fa8a3c84a7 0x9660008b5484af 0x94c12ec00116c9) (w 0x84c001832084a7 0x412b86f48007 0x84c624800284bf 0x280c129825f065a)) (q (w 0x412a86f50002 0x91437940038dea 0xe37780010006 0x376c6c8856d1e6d) (w 0x3c24379424593fe 0x412fc0b704a7 0x448c82618006 0x376c6c8888884c7))))) (q (q (q (q (w 0x15b46ed42659236 0x27cc12286f284d7 0x7a4215801504d6 0x2dc4838417118e) (w 0x404a826304ca 0x7a637a85eb0006 0x2464000826114b1 0x8d474742458002)) (q (w 0x7a412282638412 0x1bd400184f50bd6 0x94c1ce809083d3 0x98c52c800104b2) (w 0x17ac00081d503da 0x7a400184f50dea 0xbac19682488123 0x46208a5883ab))) (q (q (w 0x9ac0818878848b 0x17ac12282051b22 0x24404a81e90dea 0x9640f442458006) (w 0x84c0ea825283d3 0x4048824503d2 0x24600186f50bd6 0x3cfc07580d11271)) (q (w 0x252068c9c51322 0xc9a019c6630066 0x35e417281d5873a 0x7a433281d483d3) (w 0x3c2400089910bd6 0x1bd400086f30e76 0x13c4ad41d58006 0x19406e893901fe)))) (q (q (q (w 0xc8c19783ef1232 0xe743d8800111ea 0xbc046404f83ae 0x101478084590b92) (w 0xb6c0278ac30a12 0x3442ef82e505de 0x1cec78486cf1832 0x1bd42f5823f09ea)) (q (w 0x7540eb8003016a 0x1bb44e28091135e 0x11da017c6f30002 0x5da009c4170026) (w 0x2a344ad856f0292 0xe74009891901fe 0x99c3798f090e82 0xbc33186651e6e))) (q (q (w 0x8fc67480010b0a 0xc05a86f50bd6 0x3c7a009c1d503ae 0x16a2017c779038e) (w 0x14cc573404f80b6 0x16e28485031e7e 0x23608681070605 0x3cfc0c78173005d)) (q (w 0x3c240dc805b011a 0x101420986f30e76 0x256c52485b70006 0xbe00089c50216) (w 0x34b42d88dfb10dd 0x231c48e89390e76 0x3ac3798515082e 0x13d42c2808d1e7e)))))) (q (q (q (q (q (w 0x26bc2e585b70006 0x42c4ad8a490122 0x44e2801313ba 0x37ec019804e80b7) (w 0x3c0449c886f0856 0x145420b88c7123a 0x13d42c28f3f01d6 0x13a046c95b138a)) (q (w 0x40c48c85150366 0x23428385330066 0x42c4ad802f00b6 0x13d400089af13ba) (w 0x4c04885cb0006 0x100c30d40138dda 0x21c400a80110016 0x29643478ec28023))) (q (q (w 0x405a80110cc6 0xc27a86f50bd6 0x296200ac013039a 0x4c001801504d6) (w 0x17f451e40138002 0x85c1308015935e 0x96400980010dea 0x1bc63d402f840a)) (q (w 0x26bc79d80338002 0x1bd40008a3d0bfa 0xbc00187610026 0x52017c00113ba) (w 0x2c6c3328d7905c2 0x1d842b68735039a 0x1bb400c8906802b 0x24642fe89af1c8e)))) (q (q (q (w 0x437a8317147a 0xbc23980130006 0x27c407f80f88033 0x1bca02dc0010d4e) (w 0x26bc037c05b13fe 0x1bd40008a3d0bfa 0x6401780130006 0x17ac000802f002a)) (q (w 0x5600980030dea 0x3cdc209863119d5 0x664c887310d2a 0x18c412082351259) (w 0x3cdc2098095044e 0x26443b080190ae2 0x97c03789188033 0x54001801914b2))) (q (q (w 0x4c51e85fd135e 0x153a00ac0010dea 0x98412e401988d2 0x4c51e85fd135e) (w 0xbe00080150dea 0x296479d87610065 0x26bc00a89dd005e 0x1bd40008a3d0bfa)) (q (w 0x2c6a009c0130006 0x93437a4015839a 0x26ba017c0130002 0x2ea2019ca310c12) (w 0x27fc4f9406f966a 0x3754037868f011b 0x13d42f58033016e 0x2dc019406f8e76))))) (q (q (q (q (w 0x1bcc48c806f1e12 0x4c00186f50002 0x82452c406f805e 0x1bd42f5800105d6) (w 0x246017800309ea 0x15d43998b1b0135 0x2343478ddb174a 0x40e680330122)) (q (w 0xc27a86f50bd6 0x1cec037802f0026 0xcc02d8b54805f 0x1bd4000802f0e82) (w 0x1bcc03780130006 0x443038cde8007 0x2e9427384f1029a 0x1c6c2f5868f04d6))) (q (q (w 0x1cd2008c25b0ec2 0x15b41258251107e 0x1064002800b0062 0x7b436c84e709e2) (w 0x10c17086650c62 0x1d842f580111816 0x3b9c0b68026800b 0x17ec50a400b8d1e)) (q (w 0x54005817a8023 0x1bd400180050002 0x400886f48017 0x460008a3d0006) (w 0x15c4008822915f9 0x4637a80030002 0x256a009c93d15d1 0x93c00080158216)))) (q (q (q (w 0x2fc0088ddb0016 0x1bd400181cd000a 0x1600887610e6a 0x2e50a860d14a1) (w 0xc37a8001000a 0x1bd4000800a800b 0x2cdc19682528017 0x410289dd0002)) (q (w 0xbac6dc8f3a8023 0x2c00086f31e12 0x4437a85eb042a 0x452c8003000a) (w 0x184c4d74011800a 0xc0088027942a 0x37a008c6f50002 0xbe45784670ac6))) (q (q (w 0xc0008afd0de9 0xbe77c802e8063 0x31c403d84f1001d 0x2464090833f07fa) (w 0x42c4ad8a8d0206 0x1cec4ff8f0905d6 0x9c03f89dd0de6 0x44018899114b2)) (q (w 0x1bd42f580010b0a 0x5ec00180050016 0xe37a80010006 0x36d2005c7731fbd) (w 0x61c00b400f8a86 0xe4c1214011866e 0x9e0cf819c802f 0xc619b8ac114b1))))))) (q (q (q (q (q (q (w 0x1437a85fd0efd 0x29641dc803114aa 0x69c00f4005935e 0xc65248008803f) (w 0x10e1a18d9713e1 0x35c02dc93d061d 0x14b400780491192 0x123c39884b31e6e)) (q (w 0x15d459885ab0a66 0x1260d9851705fa 0x3ce427b852d1a61 0x14dc6ef8d3680df) (w 0x285428385090a66 0x3ec6e7407b9492 0x217c083807b00de 0x365c3fd880314ea))) (q (q (w 0xbf418281b301d6 0x7fc5ec406f9272 0x28c44d78a3d1d3e 0x1ee319863f0c4e) (w 0xc203fc11f12b5 0x1d140a8408d8bd6 0x6fc4f889391192 0x24617e817d038e)) (q (w 0xe0439d8e4d0269 0xc94191870103ee 0x4d47e44095866a 0x16142f885ed142a) (w 0x180c004409b8012 0x1b945188a49026a 0x8ec19a8b54816b 0x2d450a40b7935e)))) (q (q (q (w 0x3d3404a8a3c816b 0x2d418e8c7b183e 0x145c09f875d14b2 0x1b94518808d0b0a) (w 0x3d3404d8a3c811b 0x23448c810313ba 0x29243728a31016e 0x182c748408d935e)) (q (w 0x26e3778a88812b 0x230c01f8ccf0cb9 0x23146ad87e51f1e 0x20244068b0314da) (w 0x78430582fd1492 0x107422240b58812 0x1bf441c80550bce 0x7dc4628127024a))) (q (q (w 0x2d40518b971ce6 0x36c700878d1152 0x102451e8b0d01ae 0x394430581e103a2) (w 0x4344ad81590366 0x26c4e282fd0216 0x23452481031232 0x145c79d40b5871a)) (q (w 0x1244ad40b5816a 0x29643ae8a990216 0x2852024cf3b016a 0x1bc024800f1e72) (w 0x145c59885751532 0x1f9464683208093 0x1ffc40089dd0702 0xb2c4648a1d0216))))) (q (q (q (q (w 0x24e447a89f101d6 0x5f40df81c5038e 0x46c36f8b0c80df 0x320449c80eb016f) (w 0x3cdc313800f142a 0x12cc361848f1a22 0x1c0454c83b70b56 0x1b94518808d1506)) (q (w 0x2fe28b87350e62 0x2fc0d9806f12b5 0x1c045418a310bd6 0x145c54c808d0dca) (w 0x3460ca87fe817f 0x2a0c51885eb00dd 0x277419b86e50e02 0x2340d9895b0216))) (q (q (w 0x294206ec5171532 0x29c4ee82cd0022 0xc1404688c90216 0x3a3463c40df8a2e) (w 0x2a0c54c80df13e2 0x37438085eb011a 0x2d5c04a40df8a2e 0x13cc50a8c6d182e)) (q (w 0x152416184530b02 0x15c42b68f3701be 0x2fc51880d700aa 0x1b9438081270256) (w 0x145c54c808d0446 0x247c52840dd81ba 0x37419b8c7881bf 0x277402489f081bb)))) (q (q (q (w 0x15d405f83370686 0x342024c0dd12b6 0x117c04388f50596 0x3a5c51e86271506) (w 0x3ac02187fb14f2 0x152424989391192 0x23479c8f370b62 0xcf44e282fd0a2e)) (q (w 0x27c419b89dd071a 0x10e0248a590686 0x294463680eb03c9 0x2cc49c88c909ee) (w 0x10c2b7800f0b5e 0x27740248a59011a 0x27141a189f1066e 0x6cc28b8d2d067a))) (q (q (w 0x277405a89f08087 0x2c3a05fc3370686 0x1b9454c8a831902 0x234c5d68c5081a3) (w 0x184403486e51902 0x13cc5288c6d11ea 0x37650a808d09e2 0x14cc03486e11ca1)) (q (w 0x3cdc27484b111ea 0x2fc38080dd0bd6 0x145c0468f39142a 0x130c0d9804914b2) (w 0x81c3708a3081bb 0x23447a84ff00d2 0x16a07cca150986 0x27141ae82fd01d6)))))) (q (q (q (q (q (w 0x17ac07c82b31672 0x2fc05a870113e2 0x12452c8991142a 0x3c49c846d08e6) (w 0x3742b785ab0a66 0x2a3a02dc1b30a2e 0x16c021870108a6 0x31c05d405b8a2e)) (q (w 0xaa40ba80fb0177 0xcdc3738fc7041a 0x3c296805b13ba 0x145c06e84730ade) (w 0x2324053400f8366 0x2a645418c6d13e2 0x2343738011023e 0x15bc2b98f370a92))) (q (q (w 0x6cc00785b1076e 0x4628b87010bd6 0x88451884a91479 0x12452c808d0b86) (w 0x2a3c0168d3880b7 0x2714075805b024e 0x152449c808d0446 0xedc2b785731e6e)) (q (w 0x145c0d9800f0b62 0x1bbc544801113ba 0x10c05f8a148023 0x19a021c04914b2) (w 0x18845288a8301a2 0x144402a8a3d0846 0x215c53a8a8f14b6 0x2924075850710c2)))) (q (q (q (w 0x24e42998551011a 0x10c38085eb0a92 0x15bc2b98f37142a 0x6cc00785b1076e) (w 0x8a02dca990a2e 0x170c11080871a6a 0x10c008807300b6 0x6cc00783b70b62)) (q (w 0x21c095400f8a2e 0x4aa008c517038a 0x1d1400b40238a2e 0x8c0be81c713e2) (w 0x294433b800f12b6 0x88451e804914b2 0x23456e801118da 0x14ac00c85828023))) (q (q (w 0x1bc28b83b70b62 0x21bc54c820b1506 0x44041845300f2 0x12404685c31462) (w 0x1c042f5800f12b6 0x320405b40118a2e 0x2343728a831462 0x1bfa008c011142a)) (q (w 0x2a0c0088a3100de 0x256c0468a990dca 0x145c38085eb001e 0x5e63682328023) (w 0xcdc4ee800f0029 0x3154437400f8022 0x55c105802d147a 0x145c50a80bf18f6))))) (q (q (q (q (w 0x4d43ae8a590e76 0x4600785a50b0a 0x25c00cc02d10dd 0x42c4ee83371f2a) (w 0x167c28b801109d6 0x15ac0b485a50b32 0x46007875d14b2 0x35c0b88c171461)) (q (w 0x207c0938a3d1586 0x28540c480bf02ae 0x12bc25984e111ea 0x169428b801109d2) (w 0x1d7452c856b00a6 0x2a2c09a82cd0e76 0x460468585001e 0x145c19b8f950031))) (q (q (w 0x58c05c81e28033 0x4f400f835d15c6 0x373c06b80fb00da 0x341828a5910de) (w 0x1bec016401f93ba 0x13dc0068019003e 0x1cec28b8f3909d6 0x4d416687770eba)) (q (w 0x167c04685851516 0x3600785a50b32 0x21bc04780c70ed5 0x8e0258324803f) (w 0x49c01689dd003e 0x285405f80b50256 0x296428b8223001a 0x2342c28a8b0eba)))) (q (q (q (w 0x256c00785a50b32 0x30bc05d400d8022 0xaa418f8179026e 0x27744ad8337041a) (w 0x145c1c0838d0726 0x1d7452c85851516 0x3c2d285990b3e 0x440068a988023)) (q (w 0x4660f8052801b 0x7e47a841d1d29 0x21ba021c08303cd 0x49422e80ef085a) (w 0x30044ad40498086 0x1e44378dfb0216 0xd7446480430092 0x145c51881f30152))) (q (q (w 0x3404682cd0e76 0x1ec1c6809105fa 0x1d7452c80b5142a 0x161400781351516) (w 0x1dc728400d8dca 0x2a2c046800d147a 0x3c3ae8a590b0a 0x10e19b8324801b)) (q (w 0x23240be820b0031 0xb3439d83cf07aa 0x2f643f28823066e 0x28c4046804303ee) (w 0x3c09a8a8b0dca 0x6619b8e190b0a 0x8e19b80230255 0x23240fb8b63079d)))))))) (q (q (q (q (w 0x8c43780ef064a 0x4ac093802d00aa 0x28543088337059a 0x6fc0d980108047) (w 0xcdc00c8e190046 0x1cec28b800d13ba 0x4d4166875d14b2 0x2342c2800f1516)) (q (w 0x124c062400d9532 0x3479d400f88aa 0x218436f87808023 0x3940f08ed50236) (w 0x23450a8a990033 0x8e518800d1232 0x8a021c7e90129 0x2cbc28340238dca))) (q (q (w 0x1ec449c8ac3035a 0x234032819b0156 0x271409789f109ea 0x1b9451886e71e7e) (w 0x277452885130c72 0x8c2c281350022 0x2a8a024c00d1232 0x3c2a88507083a)) (q (w 0x6dc00580b30a66 0x3cfc27a804911ea 0x18e4372800d0dce 0x40e4011851314a2) (w 0x2c32005c00d1232 0x45c288400f8ca6 0x22f418a85070796 0x1fa45818ac314ea)))) (q (q (q (w 0x8cc5fc87e10fbe 0x115402a841d0156 0x784007840508be 0x13a024c2cd0c0a) (w 0x141c32b85330142 0x10142898ac3008a 0x2c30281e1001e 0x11601184f7011a)) (q (w 0x1143f081130465 0x6440c2893912b6 0x83c47a82cd02fa 0x246400581e10c0a) (w 0x8aa022c08d001a 0x3fc52c895b0eba 0x2464524881f00ea 0x2c0118513001a))) (w 0x9f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,1843321),(2,623988882267194245874279719038),(4,11342266472),(5,138555177050224),(6,138555177050265),(7,3837377668280903565332),(8,138555177050167),(9,414361405844914196),(10,16912728119),(11,732936674438666575282570559496),(12,454903698095939609),(13,596757224049510816075285299353),(14,402911936814960924951113333301793565876242),(15,623991905467299606117497757712),(17,138555177050312),(18,2596462894449547417784606192304148),(19,653661659850430338636724617220),(20,8194856082979735400377705763602438),(22,972878685320454277),(23,8276168943170207768624796499820620),(24,16912818280),(25,1135032461698211945),(27,6024192603321835323709759666241572),(28,70125372288515545213755527),(29,841831266827298043062074384390),(30,89466672318906876014436360),(31,402913099930017104199648332469714251038724),(32,3689691127350883926025),(33,130869946544378410569113608),(34,623997043733592401684631658516),(35,846783027168979074589110403144),(36,2587180481558576909793700154051064728912076820),(38,2292184663456931943279525198372889),(39,8438482726842351611284155504435232),(40,1148550411634647175),(46,869295895434592418),(47,1032472218566098906725455380486),(49,122105418783588687511167017),(53,3726571094801937383449),(56,21762140573662811898560516),(62,6789122481387425898629),(63,1135044008248533022),(64,2596428233035436975784606048788505),(70,138555177050152),(73,572019281996030025),(76,8560113501852780404871),(77,2039989),(78,62871559003799854209179781),(81,11437553313092724973609),(82,8560113505701406646407),(86,15237839367827752788041),(87,9187564009137426866321),(88,1121506819476553881),(94,13134545706773056495657),(96,2596388618047743746832667406180372),(97,96718788507646093580116000),(100,6494006103054195196039),(101,12987079847173117673545),(102,12987084341976316256287),(103,9408663730893022838937),(106,86321998798995),(108,21103786607845476321400637835710955558),(111,1148556460156575856),(112,10330415389651463372805),(113,1261030437799796741),(115,18777455066106893564101090817742282790),(116,1298155927744276515104901705023492),(122,2596405950115504615701551742484497),(130,566268242611248126894133696822549330395177),(135,14093889002891697938487),(140,1148550411634352311),(142,13134568225872583925796),(143,136902151168159),(144,77378373745318368619258009),(150,5152348606011197913644326050144454),(151,9187564043775398912183),(152,99135754568056224505733137),(153,262460819782225059435908317188),(157,616563963442894801631710593177),(160,69823472874997517238272169),(161,34156250045217882449068076),(162,6936898553259184457545288593326084),(163,2576145827361938038853907807453232),(165,33249260523574189116170278),(167,18611342099260499994968271632342663217),(169,3434717672510530924719940274876205802505666564),(170,72846340961473086442889382),(172,328791913211961349),(173,1010274529195581993108338434110),(174,9445602261634188107936),(175,8458042134727418286144568374706249),(176,14093884491595690663998),(178,12101573075741576863812),(181,61149599567605176456857215262928994369),(183,108209781791927237838544937),(189,1135033563357323369),(191,67798092028711659381631302289832058928),(192,9445854489603344892057),(201,41376907172438875636908445297187209264),(209,75264524470949538398707865),(210,255046175499114172394724687892),(213,1121523314231533737),(218,77378373727303970311102609),(224,9298280541963484381310),(228,9445854494551147217049),(229,103065095523207539039920145),(231,9408961006403728113817),(233,224307217989731),(237,1121528811856863385),(238,2292169806059659504054935750869000),(245,100616656593031),(248,4259616578594999148369975769908545753712738308),(250,96718788372538105631416337),(257,77380624486820780614983845),(263,31434469571377318393446417),(268,633902376256387104909458383001),(270,819750800968704134),(271,1035923583082487942),(274,1153061708312879279),(280,186923486912585),(283,792320315454780923692930375697),(284,74961665826739678197522580),(285,1135044007710490648),(286,124834577959568931614744608),(291,139646634565697),(294,1135033565236371561),(298,1135039058767978601),(299,1135039062928728169),(310,34155880939180379420876841),(320,243223518949580806),(331,1873554622342529031),(335,871613155537423257678364925984),(342,170980971102281),(349,14610330271413866733609),(352,279803768023161519357078741012),(367,32040113307015622638608390),(404,9297983271398567780501),(405,136901949841589),(497,14905446628856175190060),(563,1837526928123871308),(570,27447975940),(598,1860056472676327497),(622,11601851327384144534526031304542786851197755113476),(638,11474338740137988890665),(659,1837537925454864445),(707,633883637758609121719283343517),(714,12987084350772744921120),(715,38689352906871869996138569),(717,66797874355108026534985801),(751,131404995559591),(805,4021840617514677665836),(808,11363487112520941248532),(892,1121523314164293729),(900,1783494729926393914),(912,5841613759645180657457954581348376),(937,136901949841561),(947,141303955308656),(961,70124818818631641123307656),(962,216055242866692),(963,316932297389292598356305281056),(964,218254266122244),(966,222652312633348),(967,224851335888900),(978,3350793),(985,3449113),(988,3547417),(1003,576514082174394397),(1010,3481897),(1012,3547433),(1013,123322977864099390663901262),(1018,1824016129241759820),(1026,3547445),(1027,38689795655752886191358025),(1032,3547447),(1043,3547457),(1045,30225949719762040749342724),(1046,262473514794756239832910438404),(1054,3481929),(1058,96718788228420168441004071),(1071,3514709),(1075,38688024583643434395533329),(1079,138548264091780),(1081,3911146643922805268484),(1089,3514721),(1094,4722803376017522294813),(1095,3481957),(1109,1135017066924613713),(1115,3481969),(1122,126034354072493372836585513),(1161,1040435979876753577),(1167,140204444623079),(1194,127558852591655),(1214,11364045558875070693396),(1221,70126110225834137407889544),(1225,633895424932924320242417828000),(1313,11363649248705133256724),(1325,188023401332809),(1326,188023401357391),(1334,3416421),(1338,3383639),(1340,3383607),(1344,3383679),(1345,16710443045),(1348,1482872),(1356,2039860),(1358,633898145016036472503902929055),(1359,463926293265350729),(1364,267426484283635801780595769380),(1365,633883637574105654933947916441),(1370,141295700869184),(1376,140200082071711),(1377,3416405),(1380,12654903335411828523040),(1400,32039854985043497118449708),(1404,77380661164109754017243289),(1409,3416373),(1414,306273915075067924),(1422,2596428234244067602451461721817108),(1426,3383655),(1446,7969898750789071044753),(1450,16912924697),(1459,3449175),(1464,2596405950115504647231148992495624),(1469,1387141674270367780),(1471,188025011970118),(1479,3514711),(1482,89464680070535919931039782),(1483,11437553318590417379366),(1484,186923486715933),(1485,107598124629397786098835497),(1486,1837526928593756238),(1491,188029844054113),(1493,3514697),(1495,279796513545776008663348224020),(1498,186923755470921),(1505,10957942493868265701408),(1507,99136086609449551411879961),(1509,1387138925356941337),(1514,9408974485865320161375),(1516,89464680070542517336350758),(1518,1387137825643986969),(1524,18858147860),(1530,186923486519316),(1532,257506036793989633953746812936),(1534,141303955833015),(1547,186923755315220),(1552,109413756493959),(1554,38387490413869084560539692),(1565,12987084358469326438480),(1567,127558852329543),(1570,633883637721715641268445642897),(1582,316951037510537185169835950112),(1587,1148519072331563170),(1590,1135039057156775977),(1597,16912924830),(1600,138553767559237),(1603,2596428236361126799469441228079136),(1608,15053052129185513554001),(1618,572010483352313876),(1619,4722803383716720934932),(1624,1148554806459359385),(1626,4722803376017522270225),(1629,911162558709718157057434591273),(1645,945892580209095124489345818656),(1648,1135012667871666273),(1654,6789163014883852361861),(1656,1950081180787482629),(1671,1135039060378656865),(1698,7969822202789545279623),(1702,227056064118857),(1703,1135039056150732897),(1708,77380661164111953577377951),(1711,1121527164670107745),(1713,12987084341975510949919),(1719,1121527164602982497),(1720,3911115110478942248964),(1742,9445881516149314142367),(1747,9187451432340278157460),(1751,911162558709727164256689332265),(1756,70124818773587398310961287),(1758,1878068121399910453),(1759,1387141674270367764),(1760,111225898279992691584786471),(1763,316951037510550711912844738592),(1769,127005875314841),(1772,7969898764533436194951),(1776,76170296457923878064431240),(1788,4722803383714103681053),(1792,224853684822022),(1807,8120967233),(1808,14093889002892771991614),(1823,194070715285577),(1825,841831266569043630429194067974),(1831,21761550277852453192908804),(1832,16913473636),(1837,576514084724539412),(1840,122105418783589787157012521),(1841,12101532540046328537156),(1845,11363649242107862130708),(1846,8560118009301034123397),(1849,14905446628856040955950),(1853,1783483733065326668),(1854,9187302802008508219551),(1862,140200686051481),(1863,1148550411634647206),(1867,11437445230550093045801),(1873,262474420123940274566078980100),(1876,257522055762161382530610438152),(1878,8523817057),(1881,6789163015433608175749),(1892,55616823417928518548480145),(1906,27447730180),(1910,26642669572),(1913,96718788372538105765634065),(1914,106115221610668),(1931,2292090563389149884055163708162052),(1932,102762384340328391255310340),(1944,12101532526851450544135),(1947,138553096519884),(1949,16912678967),(1951,138550545940501),(1952,224853819301909),(1958,136904701305001),(1969,13134550211474074664996),(1973,1148556455794106393),(1975,1842159169135091718),(1979,860288145685758111),(1987,1153058407294771353),(1989,1148524020133863583),(2012,1135008273449427046),(2046,1135000025098764425),(2047,32040113316021720032788484),(2059,38387564205352827518263364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa4751867b0295 0x1e340278b031486 0x3c2078a490602 0x13dc0248627147a) (w 0x1614289820f11ea 0x1145fc80570046 0x7840058605059a 0x8e046800d1232)) (q (w 0x1e345ee8b03009d 0x2fe402b802301fa 0xb3410788f5008a 0x3448c800f081e) (w 0x234005860503c2 0x8e07f807e8017 0x2464005804593e2 0x394400889dd001a))) (q (q (w 0x3479f400b9532 0x2e3778a890016 0x358c52c8cb112b5 0x2c51184d50126) (w 0x461c08752801b 0x126109814102a9 0x3ee452885ed1ca1 0x8c48c404f866a)) (q (w 0x17c450a81db00a7 0xbac5188049147a 0x17ac02786e5025e 0x3dac48c4049866a) (w 0x28c42f88a15039e 0x53a027c3350dca 0x31746e388f50996 0xd7c1288c250112)))) (q (q (q (w 0x3ddc01282690406 0x14e4191895b0702 0x67c72d8ca701fe 0x3e1c48c8f3f0ab6) (w 0x28c454c85f1142a 0x264452486e50dce 0x1d1c31d86a7066a 0x13c52c800b1446)) (q (w 0x2d9c52e405b947a 0x371c710814f11be 0x28f42f88c2518ba 0x1cec52480091e9a) (w 0x2c5118a590ab6 0x58c069886e80cb 0xb9c04e81670192 0x285427c81a9013e))) (q (q (w 0x26bc433806b11ea 0x9a41ae835f00ca 0x24e42998539004a 0x28c41c08f7703ee) (w 0xc946528e5b194e 0x1b9454c8bfd0df6 0x156c39d86a71322 0x1dd44f8819f14b2)) (q (w 0x3fc4ad800b1446 0x103c5f480e0804b 0x221c11e406580c2 0xa7a033c7af0f72) (w 0x1ae2ad886d110e 0x1c41958e6b1389 0x1bcc0108a551e32 0x388436e83810a12))))) (q (q (q (q (w 0x2dfc5c788e319b6 0x128c26584c510ae 0x156c2c9823d093e 0x26ba036c06b100a) (w 0xcac7a689c51cd6 0x1424379804114aa 0x371c39183810dba 0x297424f84a7147a)) (q (w 0x2b0c53a8a8116fe 0x2014036887d10f6 0x2952020c55b00d6 0x2952001c00b0006) (w 0x2e0018a231d5a 0x26ba035c6f314a9 0x46451e85fd1f16 0x40c07f89dd12b6))) (q (q (w 0x29640358ce11a9e 0x1bd40018a230016 0x3ab452c400b94aa 0x1ae52a80031446) (w 0x2952036ce1f13e1 0x1be0018a231c3e 0x1c6175833f07f9 0x1bcc39d821919c1)) (q (w 0x1cec09040739322 0x36fc379835d18f6 0x93203ac9dd1322 0x21bc128821503de) (w 0x271407b80f11ffa 0x1d606b85eb00ea 0x76407880131389 0x36e4736824910de)))) (q (q (q (w 0x201470f89f100ea 0x24e429d8bf510c2 0x17ac0018a2300e6 0x2c48c8a550dea) (w 0x4e4ee80d700d6 0xc5118d4f0de5 0xbac036407394aa 0x29540018a2300e6)) (q (w 0x9ec63340138026 0x26444378099014a 0x95c17080ce80e7 0x1cc01a8dd304a2) (w 0x1ce2f589911ffa 0x24e44ad8ce10fad 0x1cc0778ac11d1a 0x288c0098329138a))) (q (q (w 0x246452a86f50006 0x1b2009c06b0016 0x288c0098073867e 0x2c48c8a550006) (w 0x1d64aa8a3c8027 0x295400180731445 0x27c2039c00b1232 0x6c12b406f80de)) (q (w 0x6e2f58dd302f6 0x6c0f68dd30499 0x31ea00dc991019e 0x1cc037801b0472) (w 0x295437a80030026 0x2e035800b1232 0x1d8c08c82250439 0x144747806d0d1e)))))) (q (q (q (q (q (w 0x95401985fd147a 0x1bd4035800b135e 0x2e0018a2314aa 0x40407180fd1055) (w 0x208456187b30a12 0x1b940054013903e 0xce3478d5e8037 0x6c518860501bd)) (q (w 0x3942028c9af0016 0x14451e806b8be6 0x512028c9af0016 0x1b63d8886501c6) (w 0xd7c578806701c5 0x2b0c02f86511e32 0x4c061806d1606 0x396c07e85390202))) (q (q (w 0x156c3a3819f194e 0x2c03589ae8027 0x1ae00d8a3080bf 0x1b7454080110e4d) (w 0x1b62848b0d10ae 0x3f403380410229 0x1060018a230202 0x11c7728cf110d9)) (q (w 0x396c29c804108ce 0x156c524819f194e 0x11e0018a230e8e 0x237c22a8b67174d) (w 0x440368729080a 0x2a6454186c50cea 0x146419b87011abe 0x156c00580471232)))) (q (q (q (w 0xc5118747147a 0x7c5bf4067942a 0x237c4138b671de6 0x19d4008872911ca) (w 0xcdc3808d5f0d8a 0x1d1c2ad800b0a32 0x3cfa00fc0031446 0x19c00f806d9512)) (q (w 0x29642f589af0dde 0x17c51e800b00a2 0x18143058a51142a 0x17e4ee89af00d6) (w 0x76c518860514a1 0x182c728406f8dca 0x1de3028e5080e7 0x1cc50a806f00a5))) (q (q (w 0x2c4ee805f13e2 0x76c79d405f935e 0x26bc3058a1500be 0x56c5bf406f8016) (w 0x103453a8a810f1e 0x39ac58687fb081e 0x28a039c1e10ab6 0x1e1c40e8e7314f2)) (q (w 0x1e3447a81a1046e 0x1cc06b80ed169a 0x1b9c4e282fd03c2 0x256c28c810d020e) (w 0x40c1c6810b1232 0x285403789f10e8e 0x26bc0058a490c16 0xc511805114b2))))) (q (q (q (q (w 0x29440058e5100be 0x1464d7800b00ee 0x38042cb90171739 0x285464084d5161a) (w 0x288c3a1855b1492 0x1aea02fca310006 0x22c42c98daf0e42 0x196c554406f90f6)) (q (w 0x7c415d83190db6 0x28c08781610e46 0x1f340378a791502 0x42c07680db0f12) (w 0x7842ad810d0e86 0x19f429a8c910a76 0x3bb415d406f973a 0x2a0445b810f0d76))) (q (q (w 0x2c343fd8801081e 0x2e7433e806f1cd6 0x1d0c2ad82fd1922 0x11d2037c53503c2) (w 0x1ce7008b0d081e 0x1de0f082fd021a 0x29d45bf841d0259 0x1e6313871b0d4e)) (q (w 0x36c01f84db01d1 0x2e6461d859101da 0x215c43d8e6b061a 0x1bc03c87df0ff6) (w 0x78402f851900ee 0x2924088801b1462 0x42c51e80510016 0x288c2ad810d0e86)))) (q (q (q (w 0x3cec17e89af0006 0x2a0c005405f938a 0x9dc35b406f935e 0x8b4208813309aa) (w 0x1c2415d850308c6 0x36f433a83510a4e 0x292451881d31ade 0x1de4178ac3147a)) (q (w 0x6f41fc83ad0029 0xfc4f88ab50686 0x36c49c878900ee 0x2e641ae8e0101da) (w 0x2b0c45b830d0622 0x219443487e9100a 0x2c3778a4910da 0x246417e810d00a2))) (q (q (w 0xc51189af0206 0x356200aca5900de 0x1de4f88ab50686 0x1bbc524835d007e) (w 0x154754403f94b2 0xd0c10c8123056a 0x21145ec40798ebe 0x1e44f88d0f059a)) (q (w 0xfc5bd8b03103e 0x69c52c86a71322 0x1dc1368e72807f 0x1f84581830d06ba) (w 0x24e43c681a7007e 0x292406b80eb01da 0xfe52c82fd0dde 0x1f9402a8087002d))))))) (q (q (q (q (q (q (w 0x2004313851908b6 0x2c3418884051902 0x1a9c17e85b7007e 0x41c20e8c7b00d6) (w 0x246403780150a22 0xc511810d0206 0x28f418b8051135e 0x43401f40158016)) (q (w 0x2f2c735891901b6 0x256c17e80510016 0x7840018a230aba 0x26bc00a801b1462) (w 0x2ed416f8c16802f 0x1fac17e807280ef 0x200c581885f052e 0x6c51881e1002e))) (q (q (w 0x17c00a85590aa6 0x26bc0018a231492 0xfa00ac9c500a2 0x246452480ed09ba) (w 0x41c0818c7b034a 0x26bc18b80510016 0xc51182fd021a 0x8bc0108f18802f)) (q (w 0x200c3f2885f020e 0x7fc58683111002 0x8b2010c2fd021a 0x343c0d084db1786) (w 0x369c47a8c6d13e2 0xc5118c7b169a 0x14643538051135e 0x3c5c116403f8016)))) (q (q (q (w 0x2e7401f405f845e 0x17c3ef8a7514ba 0x3b406d8e011272 0x35c79f80e501d6) (w 0x292450a80170042 0x26bc0ff831700a2 0x288c4e28015021a 0x8c473d40178006)) (q (w 0x1f843ef8ac31a9a 0x2ad41a18af8807f 0x8b415a82cd13e2 0x41c63d8789007e) (w 0x24c0ac891914b2 0x1bbc52480170206 0x7fc18b80510016 0xbf400a810d135e))) (q (q (w 0x1bc0018a23138a 0x5e03189f0802b 0x26bc00584fd1ca1 0xd0c54e403f938a) (w 0xd841f1405f8eea 0x29241ae805f13e2 0x39844f840639322 0x8b402a81230686)) (q (w 0x2dec40087e5045e 0x24e43c681a700c6 0x292406b80eb01da 0x101c7ff8d4c80c7) (w 0x5bc01040738816 0x200459287e500e6 0x18c58683110ff6 0x3a5c0818c7b1232))))) (q (q (q (q (w 0x1440058a49007e 0x7fc00a8a51062e 0x271417e810d135e 0x41c03780031446) (w 0x15442ad81c08043 0xfe00580031446 0x1be53a8c3f0a21 0x188417e83110ff6)) (q (w 0x1ce51e803f0016 0xfc005862100dd 0x39cc02f89f080df 0x1bc3fd830d06ba) (w 0x26445248c7b034e 0x7dc17e83170016 0x3ac07689390f1a 0x7f40fc80731e7e))) (q (q (w 0x271451e810703ee 0xd7402f801680df 0x2c0c3f2830d045a 0xc6c0d38809101a) (w 0x3b403189390f1a 0xbf44c88a4901d6 0x285428c845a802f 0x144411780550872)) (q (w 0x200437c8a750fca 0xc4403984050ff6 0x1bc63d8017161a 0x188418b8051020e) (w 0x246417e810d0016 0x8451e803f0206 0x26bc4e2801514a2 0x2c54180031446)))) (q (q (q (w 0x2c3778a89135e 0x5e26a8596802b 0x24e2010c09b0015 0x72c5cc403f994a) (w 0x24e44ad88f50a76 0x5f40de81b10386 0x277202fc0031446 0x2a031c0151d1a)) (q (w 0x246400a89dd0046 0x2a64005402380c6 0x8e01189f080c7 0x544ee80450015) (w 0x285400b8e5080df 0x369c0b385190a66 0xdd4064886f01de 0x37e449c807d013e))) (q (q (w 0x3bd4192895b05c6 0x27740058331023e 0x29643a1855b002a 0x5e0018a2314a2) (w 0x369c0918519011d 0x59a003c00701de 0x1b941ba8a310b36 0x14640158a1500ba)) (q (w 0x2644079802d0246 0x1d0c2ad800b0662 0x21ba015c0031446 0x62c5b84007800e) (w 0xe940c9895b1902 0x28f410d831f0702 0x26bc50a809300d2 0x2774005833100a2)))))) (q (q (q (q (q (w 0x136c3a1855b002a 0x3762016c0031446 0x2c198802d0a32 0x1a016c01513ba) (w 0x277400583310056 0x288c47a84db002a 0x32d449c40078006 0x31b426d802d000e)) (q (w 0x1d0c4d7801711ea 0xc5118a5114b2 0x1bc48c806300be 0x1e4f88a510046) (w 0x1b7c0e1897d1889 0x4c45cd80eb11ea 0x20f44478a991506 0x2ed4430885d100a))) (q (q (w 0x285464089390a76 0x288c4c881db0346 0x1dd402889af0006 0xcc400386e51462) (w 0x27c4005801513ba 0x544ee89f100a6 0xee439940078016 0x8e2bb8734802f)) (q (w 0xc9c2ef8039043d 0x26bc0f0800f080a 0x8c79b8e5109da 0x367401980170d2e) (w 0x5e31c875b0772 0x14e4032804110e5 0x91c0338ca70026 0x3fc4ad801714b2)))) (q (q (q (w 0x292448c8f3f033e 0x277402880031446 0x1c0318305002a 0x2c31c8435135e) (w 0x12c4c58d448027 0xc94153821f1842 0x1464372833717fa 0x7243b3801f0047)) (q (w 0x544ee8013066e 0x18e44d780070d4e 0x3cfc00b40138016 0x156c4ad8a59000a) (w 0x288c00985510aba 0x544ee80510006 0x18c18283c30016 0xdc01e4013800e))) (q (q (w 0x48c02a8011064a 0x35c07589390376 0x78407a800f11ea 0xcdc50a8a311902) (w 0x18c009801b0e8e 0x26bc028801513ba 0x288c2ad80070016 0x2b444540178006)) (q (w 0x1b9451e8a31017a 0xcdc00b8a59123e 0x2c00a89dd135e 0x5e0098a1500c6) (w 0x5c48c80191ca1 0x28544d780630016 0x10c42040138026 0x41200bcf3100b2))))) (q (q (q (q (w 0x5aa00cc4091586 0x22ec5ca8e730532 0x20e45d587e9118a 0x6403b8e631082) (w 0x3b406d80170f1a 0x10d42048645001e 0xf0c68780511492 0x294416680031446)) (q (w 0x28c40f080070026 0x7d4727401f935e 0xa5c119802b803a 0x224c53688270fd2) (w 0x3d8c07280ed01b6 0xaa007c1e1001e 0x396a015c0e501b6 0x1e140bf87a1004e))) (q (q (w 0x9c58e402d8f1e 0x2e743fa87a51ce6 0x200c42f85070a6a 0xac01683010622) (w 0x2e541198a5d03f6 0x207c3f088651166 0x3c207840d03c2 0x50c0a54027859a)) (q (w 0x141c17f8ea30a6a 0x196c5618b031cd6 0xae0f08a6d023a 0xa0200ec01d02a5) (w 0x743f38883019a 0x196c01580db0a02 0x9c5818a6d023a 0x3c207840d03c2)))) (q (q (q (w 0x109c073400f859a 0x28f42d9800f0402 0x28c400f8a150c4e 0x54028800b1492) (w 0xc51183c31a1e 0x1c0098a51059a 0x144ad401d935e 0xc51185510aba)) (q (w 0x1c1e1801513ba 0x19e4328864a800b 0x5940b58cbb0a02 0x14e4402883d116e) (w 0x201c43688690a6a 0x20448c800514b6 0x28f450a842109aa 0x742db861d0c66))) (q (q (w 0x294402889af0016 0x1c1e180131a1e 0x246200fc0031446 0x20f443d8bc7001a) (w 0x26bc005886914ea 0x343c528801513ba 0x288c00383c30026 0x296a006c4210006)) (q (w 0xc511800d17aa 0x2a62006c01513ba 0x285200fc00b003e 0x18743198a3d0126) (w 0x288c00f8063003a 0x4c528800b0006 0x3c10080d8803b 0x2924049801b1462)))))))) (q (q (q (q (q (q (w 0xb345118d0f00a2 0x1b9c4e289af14a2 0xc00980070786 0x11a00fc00b002a) (w 0x277437389191e7e 0x26bc003800b002a 0xcdc0c04027803e 0x27740058a15004e)) (q (w 0x1c6c3bd801d002a 0xc00980070786 0x4433a8146804f 0x3cfc06040119abe) (w 0x9c26a80111232 0x156c373801f147a 0x544ee80510016 0xc51183c31a1e))) (q (q (w 0x26bc0098a51059a 0x1d2008c01d000e 0xb045d7841d0842 0x740098a51059a) (w 0xc5118007033e 0x1bbc48c806d135e 0x3704739401f8016 0x1fa446288bb172a)) (q (w 0x398c42088391756 0x6400b80770f1a 0x394426a82cd0812 0xf0c68780511492) (w 0xc5118007135e 0x3b4005801314a2 0x5e01089c501b6 0x21a4280883d02c9)))) (q (q (q (w 0x5c51e8a5b100e 0x1c1e18d0f000a 0xc51184d50022 0x1600f801314a2) (w 0xcdc008800d14b1 0x2c00a89dd003e 0x394400c8c16801b 0x26bc16683c31a1e)) (q (w 0x29440018a23000e 0x28f4002800b0026 0x1c02002c063001a 0x2c19b85190046) (w 0x285400e801513ba 0x15c5fc400d800a 0x67c16681e1001e 0x29742ca882c801f))) (q (q (w 0x2b0c53a88870a12 0x77c3d887af0f72 0x67c72d81dd022a 0x662ca8d70802f) (w 0x2b0c53a887d14ba 0x3f478c401f90ae 0x40400b8061003e 0x3cfc0cf8e5b001e)) (q (w 0x292451e800d1232 0xf0c687801500a2 0x4c52880031446 0x1c0318305000a) (w 0x1e34014400d935e 0x6c4028a3101fa 0x1342c98681110e 0x14452485590992))))) (q (q (q (q (w 0xf0c0098d0f14a2 0xc5118007033e 0x18402b806301ca 0x3f43c7400f935e) (w 0x121c643401788ce 0x39472d80170a72 0x2b0c43e8018802f 0x18400780170a12)) (q (w 0xb340288a4900ae 0x39472d89af14a2 0x67c1e180131a1e 0x18c0018a23000e) (w 0x3c54181dc801f 0x2c0018a2301ca 0x18c0098a5100a2 0xc8a003c9af000e))) (q (q (w 0x14643808d5f0e5a 0x340038919066e 0x4452c8005142a 0x288c00a89dd003a) (w 0xc4002c00b0006 0x28543018e50800f 0x3e48c8f87001b 0x12b421b803b0a11)) (q (w 0x144408680b1142a 0x21f443d8ac314ea 0x277455a855b0b26 0x29241e1804900be) (w 0x2c37780031446 0x2a008c73b000a 0x3782006c007001a 0x28f46af872d1226)))) (q (q (q (w 0x14643728a310bda 0x443bd800d0116 0xc511888d1272 0x1a9c111823b1232) (w 0x1c007873b0bd6 0x256a008c00b000a 0x6ec0d789390fae 0x285405880031446)) (q (w 0x4426d84d511ea 0x288c003800f0e76 0x2c00289190006 0x8ec28c812a801f) (w 0x4648c80850446 0x288c06b80ef007d 0x246409180138006 0x2c00282230476))) (q (q (w 0x94401a8122802b 0x214111823b05da 0x14528863b1232 0xab45cb40178016) (w 0x84410a89dd147a 0x285400a801710de 0x21405781f70022 0x1dd44f88919000a)) (q (w 0x3c3b3855b14a2 0x460018a230016 0x107c21b8f6f005d 0x2a041188b7f14b6) (w 0x21f443d8ac314ea 0x562ad84d70b26 0x292408680b1142a 0x1400580031446)))))) (q (q (q (q (q (w 0x28f471f8592802f 0x2c47a68a151156 0x1400580031446 0x4447a801713ba) (w 0x1cec3b380090ab6 0x24640018a231492 0x46007800b000a 0x20dc4328e6302bd)) (q (w 0x2b452d85f10a6a 0x320451e85b3153e 0x288c37281ab1462 0x285400580050006) (w 0x2dfc21d858e802f 0x215c5618a7510fa 0x2b245bf40198ab6 0x642818437087e))) (q (q (w 0x140422140198ab6 0x7643c1831300aa 0xd741ab899302ba 0xbac03883ff1556) (w 0x26442c9874713e2 0x21b4402853b1272 0x29d443d8869107a 0x119c7a085088037)) (q (w 0x292400d84c5087e 0x6429c85350c76 0x5c4ee82fd000e 0x440e48a150ab6) (w 0x2c00282230476 0x288c48c800f14a2 0x6e4328ac30006 0x108c20f84371c85)))) (q (q (q (w 0x29244328ac30036 0x1c00c85390a6a 0x8ec00881c9142a 0x294400580050446) (w 0xc5118919001e 0x21bc09c80d48037 0x3acc372813b042a 0x6c52d8c7b147a)) (q (w 0x1c00c853b1272 0xc511855b002e 0x72450a863b0e02 0x14111823b0022) (w 0x24640078a510016 0x28f42f88008802f 0x1b9448f801b9462 0x72450a801714b2))) (q (q (w 0x8ec48c8a490022 0x294400580050446 0x6c50a4011801e 0x29240e786e5123e) (w 0x14111823b1232 0x5e0078a510016 0x256c3a381090029 0x6ec0d389f111ea)) (q (w 0x6429d8939037a 0xc5118a49142a 0x31ec0f5886e802b 0x329449c81a701e6) (w 0x288c09480d70026 0x88c11d89190006 0x14644f8800b000a 0x1c00a808b03b6))))) (q (q (q (q (w 0x2944008801714b2 0x2464002800b001e 0x460be80b0801f 0x28f464084d502c9) (w 0x18ec314863514a2 0x1400580031446 0x32c5284013942a 0x9440da8ab50eea)) (q (w 0x21f404282e90026 0x2b0c4ad88f5107a 0x60c0cb89f110ba 0x1bbc29d81991732) (w 0x8ec0078011142a 0x2c00289190446 0x482009c0031446 0x3452840158b0e))) (q (q (w 0x2c00289190022 0x854676886e801b 0x8ec0c6895b1d92 0x2464002800b0446) (w 0xc51181a111ea 0x5e0098939001e 0x204473e8b9713b9 0x296c518886d03da)) (q (w 0x156c00b8a3d0be2 0x24640088a151322 0x292400280090016 0x288c007818d12b6) (w 0x28f200bc1f70006 0x1b9448f8a310be2 0xbb4128801714b2 0x68447a8085015e)))) (q (q (q (w 0x4450a8a490012 0x1448c82230476 0x340018a230016 0x2bc47a4011801e) (w 0x2aac4ad815d0316 0x27c43ba82eb002a 0x288c4c8800d0022 0x88c11d89190006)) (q (w 0x3c0be800b000a 0x1a001c0131272 0x28f2001c0030bd6 0x40c2f689dd1e9a) (w 0x2924528806b0012 0x1e00180050016 0x36027891f1479 0x3d34170802500b5))) (q (w 0x3407f895b1cfa 0x2924004810313ba 0x394002800b1322 0x2c02280070006) (w 0x2a640018b550006 0x10016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h44 h58 h59 h62 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z946,Z4098,Z946,Z946⟩,(R u101 (R u65 Z1692 65) 101),Z2658⟩,⟨⟨Z181,Z3761,Z181,Z181⟩,(R u85 Z1106 85),(R u37 Z1908 37),Z2816⟩,⟨⟨(R u43 (R u11 Z521 11) 43),Z3923,(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,(R u57 Z1245 57),(R u42 Z2135 42),(R Z3103 u123 123)⟩,⟨⟨Z780,Z4006,Z780,Z780⟩,Z1553,(R Z2433 u107 107),Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z4138,Z988,Z988⟩,(R u43 Z1773 43),Z2678⟩,⟨⟨Z288,Z3794,Z288,Z288⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2855⟩,⟨⟨Z611,Z3942,Z611,Z611⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2273 u106 106) u107 107),Z3231⟩,⟨⟨Z797,Z4025,Z797,Z797⟩,Z1583,Z2476,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3660,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,Z4154,Z1026,Z1026⟩,(R Z1839 u44 44),Z2694⟩,⟨⟨Z358,Z3835,Z358,Z358⟩,Z1193,Z2009,Z2888⟩,⟨⟨Z651,Z3963,Z651,Z651⟩,Z1438,Z2358,Z3271⟩,⟨⟨Z819,Z4046,Z819,Z819⟩,Z1603,(R Z2562 u58 58),Z3451⟩⟩,⟨⟨⟨Z155,Z3715,Z155,Z155⟩,(R u85 Z1066 85),(R u37 Z1873 37),Z2790⟩,⟨⟨Z473,Z3884,Z473,Z473⟩,Z1221,Z2042,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z720,Z3982,Z720,Z720⟩,Z1511,Z2392,Z3298⟩,⟨⟨Z898,Z4066,Z898,Z898⟩,Z1641,(R (R Z2641 u113 113) u123 123),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z4106,Z960,Z960⟩,(R u42 Z1726 42),Z2662⟩,⟨⟨Z186,Z3774,Z186,Z186⟩,(R u85 Z1110 85),(R u37 Z1913 37),Z2829⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z3928,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,Z1296,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R Z3129 u62 62)⟩,⟨⟨Z785,Z4010,Z785,Z785⟩,Z1558,Z2449,Z3322⟩⟩,⟨⟨⟨Z61,Z3620,Z61,Z61⟩,⟨Z1001,Z4142,Z1001,Z1001⟩,(R Z1788 u33 33),Z2682⟩,⟨⟨(R Z296 u69 69),Z3817,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1971 37),Z2862⟩,⟨⟨(R Z615 u75 75),Z3946,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1423,(R Z2299 u41 41),(R Z3236 u59 59)⟩,⟨⟨Z805,Z4029,Z805,Z805⟩,Z1587,Z2483,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,(R Z4158 u62 62),Z1037,Z1037⟩,(R Z1844 u44 44),Z2699⟩,⟨⟨Z400,Z3861,Z400,Z400⟩,Z1197,Z2019,Z2897⟩,⟨⟨Z660,Z3968,Z660,Z660⟩,Z1444,Z2370,Z3281⟩,⟨⟨Z823,Z4050,Z823,Z823⟩,Z1610,(R Z2590 u113 113),Z3469⟩⟩,⟨⟨⟨Z160,Z3721,Z160,Z160⟩,Z1076,(R u101 Z1889 101),Z2794⟩,⟨⟨(R u42 Z477 42),Z3896,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1225,Z2046,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z724,Z3986,Z724,Z724⟩,Z1527,(R u43 Z2400 43),Z3302⟩,⟨⟨Z903,Z4072,Z903,Z903⟩,Z1645,(R (R Z2646 u113 113) u123 123),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4110,Z970,Z970⟩,(R Z1735 u33 33),Z2666⟩,⟨⟨Z258,Z3782,Z258,Z258⟩,Z1129,(R u101 Z1934 101),Z2838⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,(R (R Z1312 u28 28) u58 58),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R u122 Z3201 122)⟩,⟨⟨Z789,(R Z4014 u62 62),Z789,Z789⟩,Z1562,(R Z2458 u44 44),Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1014 u28 28),(R Z4146 u62 62),(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1813 u107 107),Z2686⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2878⟩,⟨⟨Z621,Z3954,Z621,Z621⟩,Z1427,(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z809,Z4033,Z809,Z809⟩,Z1592,Z2487,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,(R Z4163 u62 62),Z1041,Z1041⟩,Z1862,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3870,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1202,Z2025,Z2907⟩,⟨⟨Z693,Z3974,Z693,Z693⟩,(R u21 Z1456 21),Z2382,(R Z3288 u62 62)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4057,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1629 u28 28),(R Z2615 u59 59),Z3488⟩⟩,⟨⟨⟨Z164,Z3735,Z164,Z164⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2802⟩,⟨⟨Z488,Z3910,Z488,Z488⟩,Z1229,Z2051,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨Z765,Z3993,Z765,Z765⟩,Z1537,Z2416,Z3306⟩,⟨⟨Z930,(R Z4077 u62 62),Z930,Z930⟩,Z1650,Z2650,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3612,Z35,Z35⟩,⟨Z980,Z4133,Z980,Z980⟩,(R Z1760 u106 106),Z2673⟩,⟨⟨(R Z269 u5 5),Z3787,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z2842⟩,⟨⟨Z604,(R Z3938 u62 62),Z604,Z604⟩,(R u11 Z1358 11),Z2269,(R Z3208 u125 125)⟩,⟨⟨Z793,Z4018,Z793,Z793⟩,Z1571,Z2469,Z3338⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,Z4150,Z1021,Z1021⟩,Z1822,Z2690⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,Z1188,(R u101 Z1996 101),Z2883⟩,⟨⟨Z645,(R Z3959 u62 62),Z645,Z645⟩,Z1432,(R u42 Z2340 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z813,Z4041,Z813,Z813⟩,Z1598,Z2548,Z3439⟩⟩,⟨⟨⟨Z151,Z3708,Z151,Z151⟩,⟨(R u85 Z1060 85),(R Z4167 u62 62),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1867,Z2765⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,Z1216,Z2030,Z2911⟩,⟨⟨Z704,Z3978,Z704,Z704⟩,(R u85 Z1487 85),(R u43 Z2387 43),Z3294⟩,⟨⟨Z883,Z4061,Z883,Z883⟩,Z1634,Z2626,Z3501⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,Z1102,(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨(R Z509 u106 106),Z3919,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1233,Z2056,(R u122 Z3090 122)⟩,⟨⟨(R Z775 u75 75),Z4001,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1542,Z2428,Z3310⟩,⟨⟨Z941,Z4088,Z941,Z941⟩,Z1655,Z2654,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3569,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z954,(R Z4100 u62 62),Z954,Z954⟩,(R u101 (R u65 Z1698 65) 101),Z2659⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,(R u85 Z1107 85),(R u37 Z1909 37),Z2823⟩,⟨⟨(R u43 (R u11 Z522 11) 43),Z3924,(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,(R u57 Z1248 57),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z781,Z4007,Z781,Z781⟩,Z1554,(R Z2434 u107 107),Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z4139 u62 62),Z989,Z989⟩,(R u43 Z1774 43),Z2679⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z2856⟩,⟨⟨(R Z612 u75 75),Z3943,(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R (R Z1390 u75 75) u89 89) u123 123),Z2276,(R Z3232 u59 59)⟩,⟨⟨Z798,Z4026,Z798,Z798⟩,Z1584,Z2478,Z3357⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3661,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,(R Z1840 u44 44),Z2695⟩,⟨⟨Z365,Z3837,Z365,Z365⟩,Z1194,Z2011,Z2891⟩,⟨⟨Z654,Z3964,Z654,Z654⟩,Z1439,Z2359,Z3272⟩,⟨⟨Z820,Z4047,Z820,Z820⟩,Z1606,(R Z2563 u58 58),Z3454⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,(R u85 Z1068 85),(R u37 Z1875 37),Z2791⟩,⟨⟨(R u42 Z474 42),Z3885,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1222,Z2043,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z721,Z3983,Z721,Z721⟩,Z1512,(R u43 Z2394 43),Z3299⟩,⟨⟨Z899,Z4067,Z899,Z899⟩,Z1642,(R (R Z2642 u113 113) u123 123),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z4107,Z962,Z962⟩,(R u42 Z1727 42),Z2663⟩,⟨⟨Z187,Z3775,Z187,Z187⟩,(R u85 Z1111 85),Z1931,Z2830⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z3931,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,Z1305,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u122 Z3195 122)⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,Z1559,Z2450,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u28 28),Z4143,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1797,Z2683⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2863⟩,⟨⟨(R Z616 u75 75),Z3949,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1424,(R u101 Z2304 101),(R Z3237 u59 59)⟩,⟨⟨Z806,Z4030,Z806,Z806⟩,Z1588,Z2484,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z4159 u62 62),Z1038,Z1038⟩,Z1849,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,Z3866,Z401,Z401⟩,Z1199,Z2020,Z2898⟩,⟨⟨(R Z669 u69 69),Z3969,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1446,Z2371,Z3282⟩,⟨⟨Z830,Z4052,Z830,Z830⟩,Z1622,Z2594,Z3470⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2796⟩,⟨⟨(R u42 Z478 42),Z3897,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1226,Z2048,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u11 Z725 11),Z3987,(R u11 Z725 11),(R u11 Z725 11)⟩,Z1529,(R u43 Z2401 43),Z3303⟩,⟨⟨Z906,Z4074,Z906,Z906⟩,Z1647,Z2647,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4111,Z971,Z971⟩,Z1750,Z2667⟩,⟨⟨Z261,Z3783,Z261,Z261⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2839⟩,⟨⟨(R u11 Z570 11),Z3935,(R u11 Z570 11),(R u11 Z570 11)⟩,(R Z1313 u58 58),Z2266,(R u122 Z3202 122)⟩,⟨⟨Z790,Z4015,Z790,Z790⟩,Z1563,(R Z2460 u44 44),Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1015 u28 28),Z4147,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z1817 u107 107),Z2687⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,Z1180,(R u101 Z1987 101),Z2880⟩,⟨⟨Z622,Z3956,Z622,Z622⟩,Z1428,Z2329,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z810,Z4034,Z810,Z810⟩,Z1595,(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3691,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u21 Z1044 21),Z4164,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1863,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3871,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2026,Z2908⟩,⟨⟨Z694,Z3975,Z694,Z694⟩,(R u21 Z1462 21),(R u43 Z2383 43),Z3291⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4058,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1630,(R Z2616 u59 59),Z3491⟩⟩,⟨⟨⟨Z172,Z3742,Z172,Z172⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2804⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,Z1230,Z2052,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R Z771 u75 75),Z3994,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1539,Z2417,Z3307⟩,⟨⟨Z933,Z4078,Z933,Z933⟩,Z1651,Z2651,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z4134,Z982,Z982⟩,(R Z1763 u106 106),Z2674⟩,⟨⟨(R Z270 u5 5),Z3789,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),Z1957,Z2849⟩,⟨⟨Z605,Z3939,Z605,Z605⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2270 u106 106) u107 107),Z3211⟩,⟨⟨Z794,Z4019,Z794,Z794⟩,Z1574,Z2470,Z3339⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,Z1824,Z2691⟩,⟨⟨(R Z349 u69 69),Z3831,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,(R u101 Z1997 101),Z2884⟩,⟨⟨Z647,Z3960,Z647,Z647⟩,Z1434,(R u42 Z2342 42),Z3264⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,Z1599,Z2551,Z3445⟩⟩,⟨⟨⟨Z152,Z3710,Z152,Z152⟩,(R u85 Z1061 85),Z1868,Z2766⟩,⟨⟨(R u42 Z469 42),Z3881,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1217,Z2031,(R u57 Z2923 57)⟩,⟨⟨Z705,(R Z3979 u62 62),Z705,Z705⟩,(R (R Z1496 u89 89) u125 125),(R u43 Z2388 43),Z3295⟩,⟨⟨Z894,Z4062,Z894,Z894⟩,Z1636,Z2627,Z3505⟩⟩,⟨⟨⟨Z177,Z3758,Z177,Z177⟩,(R u85 Z1103 85),Z1905,Z2813⟩,⟨⟨(R Z510 u106 106),Z3920,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1234,Z2057,(R u122 Z3091 122)⟩,⟨⟨(R Z776 u75 75),Z4002,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1546,(R Z2429 u107 107),Z3314⟩,⟨⟨Z943,Z4090,Z943,Z943⟩,Z1656,Z2655,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4102,Z957,Z957⟩,Z1712,Z2660⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,(R u85 Z1108 85),(R u37 Z1910 37),Z2824⟩,⟨⟨(R u43 (R u11 Z525 11) 43),Z3925,(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,Z1288,(R (R u42 (R Z2139 u41 41) 42) u44 44),(R u57 Z3118 57)⟩,⟨⟨Z783,Z4008,Z783,Z783⟩,Z1556,Z2435,Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,Z4140,Z992,Z992⟩,(R u43 Z1782 43),Z2680⟩,⟨⟨Z291,Z3810,Z291,Z291⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2858⟩,⟨⟨(R Z613 u75 75),Z3944,(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R (R Z1391 u75 75) u89 89) u123 123),(R u37 Z2278 37),(R Z3233 u59 59)⟩,⟨⟨Z799,Z4027,Z799,Z799⟩,Z1585,Z2481,Z3359⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3663,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,(R Z1842 u44 44),Z2696⟩,⟨⟨Z366,Z3841,Z366,Z366⟩,Z1195,Z2016,Z2893⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,Z1440,Z2365,Z3273⟩,⟨⟨Z821,(R Z4048 u62 62),Z821,Z821⟩,Z1608,(R Z2565 u58 58),Z3458⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,(R u85 Z1073 85),(R u37 Z1879 37),Z2792⟩,⟨⟨(R u42 Z475 42),Z3886,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1223,Z2044,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z722,Z3984,Z722,Z722⟩,Z1517,(R u43 Z2395 43),Z3300⟩,⟨⟨Z901,Z4070,Z901,Z901⟩,Z1643,(R Z2643 u113 113),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z4108,Z967,Z967⟩,(R u42 Z1729 42),Z2664⟩,⟨⟨Z188,Z3776,Z188,Z188⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2832⟩,⟨⟨(R u43 (R u11 Z532 11) 43),Z3932,(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u122 Z3196 122)⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,Z1560,(R Z2456 u44 44),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u28 28),Z4144,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1801,Z2684⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,(R u85 Z1169 85),Z1983,Z2865⟩,⟨⟨Z617,Z3952,Z617,Z617⟩,Z1425,(R u101 Z2311 101),Z3246⟩,⟨⟨Z807,Z4031,Z807,Z807⟩,Z1589,Z2485,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,Z1852,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,Z1200,Z2022,Z2905⟩,⟨⟨Z671,Z3972,Z671,Z671⟩,Z1447,Z2375,Z3283⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4053,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1627 u28 28),Z2606,Z3471⟩⟩,⟨⟨⟨Z162,Z3724,Z162,Z162⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2797⟩,⟨⟨(R u42 Z479 42),Z3900,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1227,Z2049,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z748,Z3988,Z748,Z748⟩,Z1530,Z2411,Z3304⟩,⟨⟨Z922,Z4075,Z922,Z922⟩,Z1648,Z2648,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R Z4112 u62 62),Z972,Z972⟩,Z1751,Z2671⟩,⟨⟨Z262,Z3784,Z262,Z262⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2840⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3936,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),Z2267,(R u122 Z3203 122)⟩,⟨⟨Z791,Z4016,Z791,Z791⟩,Z1566,(R Z2461 u44 44),Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,Z4148,Z1016,Z1016⟩,Z1818,Z2688⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,Z1182,(R u101 Z1988 101),Z2881⟩,⟨⟨(R Z640 u5 5),Z3957,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1429,(R u42 Z2330 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z811,Z4035,Z811,Z811⟩,Z1596,(R Z2511 u33 33),Z3436⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u21 Z1052 21),(R Z4165 u62 62),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1865,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z3872,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,Z1214,Z2028,Z2909⟩,⟨⟨Z697,Z3976,Z697,Z697⟩,Z1470,Z2385,Z3292⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4059,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1631 u28 28),(R Z2618 u59 59),Z3495⟩⟩,⟨⟨⟨Z174,Z3747,Z174,Z174⟩,(R u21 Z1084 21),(R u101 Z1896 101),Z2806⟩,⟨⟨Z497,(R Z3916 u62 62),Z497,Z497⟩,Z1231,Z2054,(R (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R Z772 u75 75),Z3999,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1540,Z2418,Z3308⟩,⟨⟨Z934,Z4080,Z934,Z934⟩,Z1653,Z2652,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,Z4136,Z983,Z983⟩,Z1765,Z2675⟩,⟨⟨Z284,Z3791,Z284,Z284⟩,(R u21 Z1145 21),Z1958,Z2850⟩,⟨⟨Z606,Z3940,Z606,Z606⟩,Z1372,(R (R Z2271 u106 106) u107 107),Z3219⟩,⟨⟨Z795,Z4021,Z795,Z795⟩,Z1580,Z2473,Z3341⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3656,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1023,(R Z4152 u62 62),Z1023,Z1023⟩,Z1825,Z2692⟩,⟨⟨(R Z352 u69 69),Z3832,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1190,(R u101 Z1998 101),Z2885⟩,⟨⟨Z648,Z3961,Z648,Z648⟩,Z1436,(R u42 Z2347 42),Z3269⟩,⟨⟨Z815,Z4043,Z815,Z815⟩,Z1600,Z2557,Z3446⟩⟩,⟨⟨⟨Z153,Z3712,Z153,Z153⟩,(R u85 Z1062 85),Z1869,(R Z2777 u62 62)⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,Z1219,Z2033,(R u57 Z2925 57)⟩,⟨⟨Z712,Z3980,Z712,Z712⟩,Z1500,(R u43 Z2389 43),Z3296⟩,⟨⟨Z896,(R Z4063 u62 62),Z896,Z896⟩,Z1637,Z2630,Z3506⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2814⟩,⟨⟨(R u43 (R u11 Z516 11) 43),Z3921,(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,(R u57 Z1239 57),Z2059,(R u122 Z3093 122)⟩,⟨⟨Z777,Z4003,Z777,Z777⟩,Z1547,(R Z2430 u107 107),Z3315⟩,⟨⟨Z944,Z4094,Z944,Z944⟩,Z1657,Z2656,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z4105,Z959,Z959⟩,(R u42 Z1723 42),Z2661⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2826⟩,⟨⟨(R u43 (R u11 Z528 11) 43),Z3927,(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,Z1293,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z784,Z4009,Z784,Z784⟩,Z1557,Z2438,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,Z4141,Z995,Z995⟩,(R u43 Z1785 43),Z2681⟩,⟨⟨Z293,Z3816,Z293,Z293⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2859⟩,⟨⟨(R Z614 u75 75),Z3945,(R Z614 u75 75),(R Z614 u75 75)⟩,(R (R (R Z1393 u75 75) u89 89) u123 123),(R u37 Z2284 37),(R Z3234 u59 59)⟩,⟨⟨Z804,Z4028,Z804,Z804⟩,Z1586,Z2482,Z3372⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3665,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1036,Z4157,Z1036,Z1036⟩,(R Z1843 u44 44),Z2698⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,Z1196,Z2017,Z2894⟩,⟨⟨Z657,Z3966,Z657,Z657⟩,Z1442,Z2369,Z3274⟩,⟨⟨Z822,Z4049,Z822,Z822⟩,Z1609,(R Z2567 u58 58),Z3460⟩⟩,⟨⟨⟨Z159,Z3719,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2793⟩,⟨⟨Z476,Z3888,Z476,Z476⟩,Z1224,Z2045,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z723,Z3985,Z723,Z723⟩,(R Z1524 u62 62),(R u43 Z2399 43),Z3301⟩,⟨⟨Z902,Z4071,Z902,Z902⟩,Z1644,(R (R Z2644 u113 113) u123 123),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4109,Z969,Z969⟩,(R u42 Z1732 42),Z2665⟩,⟨⟨Z190,Z3780,Z190,Z190⟩,Z1128,(R u101 Z1933 101),Z2837⟩,⟨⟨(R u11 Z533 11),Z3933,(R u11 Z533 11),(R u11 Z533 11)⟩,(R (R Z1311 u28 28) u58 58),(R u43 (R u11 Z2188 11) 43),(R u122 Z3197 122)⟩,⟨⟨Z788,(R Z4013 u62 62),Z788,Z788⟩,Z1561,(R Z2457 u44 44),Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1013 u28 28),Z4145,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1810,Z2685⟩,⟨⟨(R Z322 u5 5),Z3825,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2866⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,Z1426,(R u101 Z2317 101),Z3247⟩,⟨⟨Z808,(R Z4032 u62 62),Z808,Z808⟩,Z1591,Z2486,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,Z4162,Z1040,Z1040⟩,Z1853,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z3869,Z405,Z405⟩,Z1201,Z2023,Z2906⟩,⟨⟨Z678,Z3973,Z678,Z678⟩,(R u21 Z1449 21),(R Z2380 u106 106),Z3284⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4056,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1628 u28 28),Z2613,Z3475⟩⟩,⟨⟨⟨Z163,Z3733,Z163,Z163⟩,(R u21 Z1080 21),(R u101 Z1892 101),Z2799⟩,⟨⟨Z486,Z3906,Z486,Z486⟩,Z1228,Z2050,Z3052⟩,⟨⟨Z764,Z3992,Z764,Z764⟩,Z1536,Z2412,Z3305⟩,⟨⟨Z924,Z4076,Z924,Z924⟩,Z1649,Z2649,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3611,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4113,Z979,Z979⟩,Z1754,Z2672⟩,⟨⟨(R Z268 u5 5),Z3786,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2841⟩,⟨⟨Z602,Z3937,Z602,Z602⟩,Z1341,Z2268,Z3204⟩,⟨⟨Z792,Z4017,Z792,Z792⟩,Z1569,Z2467,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,Z4149,Z1019,Z1019⟩,Z1821,Z2689⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,Z1187,(R u101 Z1995 101),Z2882⟩,⟨⟨(R Z643 u5 5),Z3958,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1430,(R u42 Z2336 42),(R Z3261 u125 125)⟩,⟨⟨Z812,Z4038,Z812,Z812⟩,Z1597,Z2541,Z3437⟩⟩,⟨⟨⟨Z149,Z3707,Z149,Z149⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4166,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1866,Z2753⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,Z1215,Z2029,Z2910⟩,⟨⟨Z702,Z3977,Z702,Z702⟩,(R u85 Z1475 85),Z2386,Z3293⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4060,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1632 u28 28),(R Z2619 u59 59),Z3500⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2811⟩,⟨⟨Z499,Z3918,Z499,Z499⟩,Z1232,Z2055,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u188 188)⟩,⟨⟨(R Z773 u75 75),Z4000,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1541,Z2424,Z3309⟩,⟨⟨Z936,Z4086,Z936,Z936⟩,Z1654,Z2653,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z4137,Z985,Z985⟩,(R u43 Z1770 43),Z2677⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,Z1154,(R u37 Z1959 37),Z2851⟩,⟨⟨Z607,Z3941,Z607,Z607⟩,(R (R Z1388 u75 75) u89 89),(R (R Z2272 u106 106) u107 107),Z3221⟩,⟨⟨Z796,Z4022,Z796,Z796⟩,Z1582,Z2475,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,Z4153,Z1024,Z1024⟩,Z1830,Z2693⟩,⟨⟨Z353,Z3833,Z353,Z353⟩,Z1191,(R u101 Z2000 101),Z2886⟩,⟨⟨Z650,Z3962,Z650,Z650⟩,Z1437,(R Z2353 u62 62),Z3270⟩,⟨⟨Z816,Z4045,Z816,Z816⟩,Z1601,Z2560,Z3449⟩⟩,⟨⟨⟨Z154,Z3713,Z154,Z154⟩,(R u85 Z1064 85),Z1870,(R Z2778 u62 62)⟩,⟨⟨(R u42 Z472 42),Z3883,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1220,Z2034,(R u57 Z2927 57)⟩,⟨⟨Z719,Z3981,Z719,Z719⟩,Z1501,Z2390,Z3297⟩,⟨⟨Z897,Z4064,Z897,Z897⟩,Z1639,Z2639,Z3508⟩⟩,⟨⟨⟨Z180,Z3760,Z180,Z180⟩,(R u85 Z1105 85),(R u37 Z1907 37),Z2815⟩,⟨⟨(R u43 (R u11 Z519 11) 43),Z3922,(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,(R u57 Z1242 57),Z2060,Z3097⟩,⟨⟨Z779,Z4004,Z779,Z779⟩,Z1551,(R Z2431 u107 107),Z3316⟩,⟨⟨Z945,Z4096,Z945,Z945⟩,Z1658,Z2657,Z3566⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
