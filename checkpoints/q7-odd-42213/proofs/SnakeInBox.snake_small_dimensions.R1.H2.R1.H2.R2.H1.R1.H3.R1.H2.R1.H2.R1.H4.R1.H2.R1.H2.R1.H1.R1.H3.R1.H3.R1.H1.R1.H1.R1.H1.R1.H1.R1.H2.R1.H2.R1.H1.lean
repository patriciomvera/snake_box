import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953475846196) (lf 286725) (lf 286725)) (lf 16174686381) (lf 9076798002144061571222) (lf 17249050873)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 139652943790286) (lf 3162431)) (node (lf 119859250946194) (lf 98531217785703672605851654) (lf 139104396091597) (lf 3449251)) (node (lf 31338833174537) (lf 14966972615) (lf 16980549813) (lf 15435874334))) (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 11363464596172608782356) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 10182836931262867980292) (lf 1925220) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307647519) (lf 7449927751) (lf 3244363)) (node (lf 303139) (lf 5436416071) (lf 140203907735727) (lf 3506559)) (node (lf 1433773) (lf 62128917192721) (lf 1153058410315284696) (lf 13422362659))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 11437233557518980268054) (lf 68725987057749) (lf 3309861)) (node (node (lf 47832447049751) (lf 16913358972) (lf 47832447049751) (lf 47832447049751)) (lf 17248542897) (lf 7584145449) (lf 3440987)) (node (lf 95119098552453) (lf 1925325) (lf 132507057660081) (lf 17046683664)) (node (lf 90673421238059478307602444) (lf 14430134419) (lf 1711436586065690716) (lf 16107462768))) (node (node (node (lf 15944059559941) (lf 136352864600136) (lf 15944059559941) (lf 15944059559941)) (lf 1405189058262892584) (lf 53332690034719) (lf 3424565)) (node (lf 14563860617) (lf 1613893) (lf 893035) (lf 3260781)) (node (lf 100616656707719) (lf 14832738501) (lf 2007219) (lf 16107044892)) (node (lf 7449600047) (lf 9003002018649834291348) (lf 141304358887647) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 3959873587) (lf 119311441764553) (lf 3187075)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 12685107381) (lf 193520556818524) (lf 3309887)) (node (lf 33537050976269) (lf 127008023060679) (lf 1135037413930401964) (lf 3187075)) (node (lf 97318121824421) (lf 14966972559) (lf 16712130775) (lf 16643981342))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 103915996881045) (lf 14832853147) (lf 3277077)) (node (node (lf 117110136283283) (lf 17046683748) (lf 117110136283283) (lf 117110136283283)) (lf 11732412989545260630046) (lf 1108016365720846534) (lf 3293521)) (node (lf 1351843) (lf 972891882211819716) (lf 8855513644349823500462) (lf 12080021520)) (node (lf 1433763) (lf 114912791199944) (lf 2056315) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 855784546461073558) (lf 68725987057693) (lf 3309863)) (node (node (lf 12282159251) (lf 138554572243056) (lf 12282159251) (lf 12282159251)) (lf 2105533) (lf 8121098341) (lf 3375457)) (node (lf 810740302977712260) (lf 1794243) (lf 9445818464107209818288) (lf 11274616860)) (node (lf 12684992677) (lf 1531274456545771540) (lf 139104127525053) (lf 16912769148))) (node (node (node (lf 13691617421) (lf 14227865684) (lf 13691617421) (lf 13691617421)) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3408183)) (node (lf 1777801) (lf 55531042086981) (lf 1941739) (lf 3244399)) (node (lf 127005875364007) (lf 1695823) (lf 2023603) (lf 286750)) (node (lf 16040468655) (lf 1540278906820018198) (lf 9445881521099734106334) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 14564384969) (lf 3260675)) (node (node (lf 1220629) (lf 876640) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 1859683) (lf 3195205)) (node (lf 10478164998020038557708) (lf 118211393151111) (lf 69826572574767) (lf 3416479)) (node (lf 92919873962120) (lf 62127843434569) (lf 17114783927) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 786499) (lf 13221666949) (lf 13221666949)) (lf 1098981675319574676) (lf 14698569883) (lf 3440925)) (node (node (lf 117110136283269) (lf 136354877866086) (lf 117110136283269) (lf 117110136283269)) (lf 12819292335) (lf 1108016365720617126) (lf 3490133)) (node (lf 1351717) (lf 972891882211819656) (lf 7584211053) (lf 14227767312)) (node (lf 1925307) (lf 6107603027) (lf 8523833435) (lf 819235))) (node (node (node (lf 11342520455) (lf 116561655005256) (lf 11342520455) (lf 11342520455)) (lf 1107989974220062870) (lf 139103053717709) (lf 3244331)) (node (node (lf 14429905047) (lf 139654889193596) (lf 14429905047) (lf 14429905047)) (lf 565315) (lf 8120999977) (lf 3514795)) (node (lf 30239321546759) (lf 5436448837) (lf 1007667) (lf 1597468)) (node (lf 1433647) (lf 121510599237781) (lf 9445872513899808129212) (lf 100066832859176))) (node (node (node (lf 13825597574) (lf 15772319828) (lf 13825597574) (lf 13825597574)) (lf 16845856923) (lf 69825364418639) (lf 3227961)) (node (lf 32437673631771) (lf 918844288368394372) (lf 1941613) (lf 3359091)) (node (lf 8486322024707362447522) (lf 6375989319) (lf 1859795) (lf 12214255646)) (node (lf 16040452239) (lf 122610110881943) (lf 9445881518900173848766) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 12214689846) (lf 1597587) (lf 1597587)) (lf 33538661834773) (lf 16711885013) (lf 3416479)) (node (node (lf 29139004465157) (lf 16912449632) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 7315693605) (lf 3260743)) (node (lf 10551960982613777399830) (lf 8486430125394151096454) (lf 140203907735783) (lf 3359103)) (node (lf 368675) (lf 62128917192781) (lf 2039929) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 1499191) (lf 53332555817045) (lf 3440927)) (node (node (lf 47830836371475) (lf 16108052592) (lf 47830836371475) (lf 47830836371475)) (lf 140200551833775) (lf 6913040457) (lf 3424599)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 132507192107217) (lf 15435874320)) (node (lf 7315267629) (lf 14430150867) (lf 16980598971) (lf 1925155))) (node (node (node (lf 13490004101) (lf 126457259802696) (lf 13490004101) (lf 13490004101)) (lf 66524279136297) (lf 138553297895628) (lf 3440941)) (node (lf 1237141) (lf 1614019) (lf 7583899689) (lf 3391845)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 2023669) (lf 786460)) (node (lf 4228243495) (lf 8117540287063797563540) (lf 1720444884832075870) (lf 116559507521576))) (node (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 140202699612375) (lf 3178813)) (node (lf 12483518610) (lf 56630687899719) (lf 68726792429645) (lf 3252619)) (node (lf 1384489) (lf 100949364644900102929432590) (lf 16980582645) (lf 14227767326)) (node (lf 132503030849705) (lf 118211661586583) (lf 141304358969585) (lf 117659824472116))))) (node (node (node (node (node (lf 155655) (lf 136351522422836) (lf 155655) (lf 155655)) (lf 16174686377) (lf 9076770979996205891734) (lf 17249050865)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 139652943757518) (lf 3211583)) (node (lf 33537051025429) (lf 118211393167559) (lf 139104396091565) (lf 3473785)) (node (lf 2751766537) (lf 16040714439) (lf 16443416757) (lf 876574))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 11363446580124630417428) (lf 14967087323) (lf 3522833)) (node (node (lf 10182981046450943836164) (lf 16107044964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 69823216672815) (lf 7449927719) (lf 3293515)) (node (lf 319523) (lf 5436416069) (lf 140203773452495) (lf 3539327)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 136905708437720) (lf 13423108168))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 11437260579666835849238) (lf 53332555767837) (lf 3326245)) (node (node (lf 47832446984199) (lf 17046683755) (lf 47832446984199) (lf 47832446984199)) (lf 2105535) (lf 8121016393) (lf 3490139)) (node (lf 99517145063557) (lf 1695939) (lf 1153054011731837136) (lf 245788)) (node (lf 11879686309) (lf 1744981) (lf 1711436586065690684) (lf 16643981347))) (node (node (node (lf 24740957921293) (lf 138551887888456) (lf 24740957921293) (lf 24740957921293)) (lf 4228358203) (lf 53332690001999) (lf 3506485)) (node (lf 1220745) (lf 46734412161093) (lf 909419) (lf 3309933)) (node (lf 127005875314855) (lf 15906480325) (lf 2056439) (lf 16643981340)) (node (lf 91277957943850287122137102) (lf 1761367) (lf 141304358887615) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 3691405331) (lf 136903762043093) (lf 3195139)) (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (lf 16980091067) (lf 1585320401457348688) (lf 3350935)) (node (lf 51131384569877) (lf 118210990497927) (lf 1957999) (lf 3219847)) (node (lf 92919941079177) (lf 16040714383) (lf 16712130743) (lf 16912449566))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 134702859460773) (lf 14967070931) (lf 3211543)) (node (node (lf 12147925125) (lf 15435915366) (lf 12147925125) (lf 12147925125)) (lf 11732696719070832476190) (lf 1108016365720846502) (lf 3375445)) (node (lf 1368227) (lf 7969930299079227113608) (lf 9372026984762365821102) (lf 12214255632)) (node (lf 1532079) (lf 131955422773452) (lf 8523849851) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 1107989974220161190) (lf 68725718556749) (lf 3522857)) (node (node (lf 14429642899) (lf 139654083887216) (lf 14429642899) (lf 14429642899)) (lf 2105521) (lf 7584129097) (lf 3408225)) (node (lf 810742502000967812) (lf 1925339) (lf 1153054011731607728) (lf 12080021532)) (node (lf 15906218149) (lf 1531270608053633044) (lf 9445872513900345131228) (lf 17046683683))) (node (node (node (lf 17043571204103) (lf 14227898452) (lf 17043571204103) (lf 17043571204103)) (lf 12819341499) (lf 53332689936415) (lf 3506487)) (node (lf 118757323341960) (lf 97926681079912863791333380) (lf 1958123) (lf 3285391)) (node (lf 127005338427527) (lf 5436465223) (lf 2056419) (lf 1335326)) (node (lf 12819226791) (lf 1540282755446259734) (lf 9445881521099734106302) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 12214599734) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 16711885015) (lf 3293443)) (node (node (lf 29139004465171) (lf 1925216) (lf 29139004465171) (lf 29139004465171)) (lf 16980091053) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 34636696870935) (lf 127007486173319) (lf 69826438291535) (lf 3441021)) (node (lf 96768366002312) (lf 62128917192783) (lf 16577781975) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 1597536) (lf 13221798021) (lf 13221798021)) (lf 1098977826827436180) (lf 16846119067) (lf 3490077)) (node (node (lf 954862087049461892) (lf 138553901154406) (lf 954862087049461892) (lf 954862087049461892)) (lf 17114325175) (lf 9076870067985174806694) (lf 3539285)) (node (lf 29140078370853) (lf 972891882211803272) (lf 62129856946257) (lf 14362001424)) (node (lf 1053944579064430754) (lf 5704933395) (lf 8523833403) (lf 1335396))) (node (node (node (lf 13490004103) (lf 117661166649416) (lf 13490004103) (lf 13490004103)) (lf 9076653868811560468630) (lf 121510666338508) (lf 3260715)) (node (lf 118209782145171) (lf 581699) (lf 6778593321) (lf 3539297)) (node (lf 56628540153895) (lf 6241787981) (lf 811091) (lf 13422362652)) (node (lf 3288719399) (lf 119311307415701) (lf 9335178535360133824700) (lf 11274838056))) (node (node (node (lf 13825851535) (lf 131955623329876) (lf 13825851535) (lf 13825851535)) (lf 9224227824150620029082) (lf 69825364418591) (lf 3309881)) (node (lf 50029859676187) (lf 954875284410613892) (lf 68727060930661) (lf 3391859)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 1859763) (lf 548894)) (node (lf 8781505959783715618958) (lf 135804250415303) (lf 9408965512754617893054) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 15772074038) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538930286613) (lf 16711885001) (lf 3449251)) (node (node (lf 46731190509573) (lf 17046683744) (lf 46731190509573) (lf 46731190509573)) (lf 34638576148511) (lf 59930162274341) (lf 3342663)) (node (lf 10551960982613777399822) (lf 8486466157489704943750) (lf 132507192058063) (lf 3383707)) (node (lf 483373) (lf 53331750395921) (lf 25233924152) (lf 1597475))) (node (node (node (lf 4764917767) (lf 15436636262) (lf 4764917767) (lf 4764917767)) (lf 34638307680279) (lf 53332555816989) (lf 3490079)) (node (node (lf 47832446984211) (lf 16643981419) (lf 47832446984211) (lf 47832446984211)) (lf 1144019321196298414) (lf 6913040425) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 132507192107185) (lf 16107044880)) (node (lf 4094009381) (lf 14698586323) (lf 17114816731) (lf 1335403))) (node (node (node (lf 110512261111941) (lf 13422649416) (lf 110512261111941) (lf 110512261111941)) (lf 66524279119913) (lf 1826911) (lf 3457327)) (node (lf 14563860629) (lf 1630403) (lf 8120770601) (lf 3424613)) (node (lf 100617059377319) (lf 14027432133) (lf 2056437) (lf 819228)) (node (lf 3154436111) (lf 9003002018649834406036) (lf 1720444884832075838) (lf 117659019165736))) (node (node (node (lf 1543675923) (lf 14362083414) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 140202699579599) (lf 3244349)) (node (lf 14631002258) (lf 47833655336967) (lf 68726792429613) (lf 3375481)) (node (lf 2751782949) (lf 14027448519) (lf 16712114389) (lf 14362001438)) (node (lf 16174686383) (lf 122609976533143) (lf 17249067257) (lf 12080382004))))) (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 1466419) (lf 9076798002144061472918) (lf 17249018097)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 11658617006051033448476) (lf 1585320401457348688) (lf 3244351)) (node (lf 51129237069845) (lf 127007486189767) (lf 132507057627309) (lf 3506553)) (node (lf 3825606697) (lf 13893165199) (lf 17114800375) (lf 1925150))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (lf 11363464594523139899412) (lf 14832853203) (lf 3178773)) (node (node (lf 12147925139) (lf 16643981412) (lf 12147925139) (lf 12147925139)) (lf 69823216672799) (lf 6912794663) (lf 3342667)) (node (lf 417827) (lf 119310502125705) (lf 140203773452463) (lf 229392)) (node (lf 1532077) (lf 132505178595529) (lf 140754200477912) (lf 14227767331))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 11437260579116744491030) (lf 68725987057741) (lf 3211559)) (node (node (lf 10256632915856606773254) (lf 17047576702) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1548465) (lf 8121016361) (lf 3293535)) (node (lf 99517413499013) (lf 1794255) (lf 1153054011731837104) (lf 286748)) (node (lf 12685025453) (lf 1531274456545771588) (lf 1711436586065559612) (lf 16644333688))) (node (node (node (lf 42333143965709) (lf 139651399532616) (lf 42333143965709) (lf 42333143965709)) (lf 4094124083) (lf 69825498701911) (lf 3522869)) (node (lf 1777813) (lf 55531042054213) (lf 876643) (lf 3342701)) (node (lf 127004935774343) (lf 15906611405) (lf 2023651) (lf 16912449564)) (node (lf 11879702695) (lf 1540282755446358086) (lf 141304358756543) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 12282405043) (lf 14564384981) (lf 3227907)) (node (node (lf 14161240211) (lf 819296) (lf 14161240211) (lf 14161240211)) (lf 139100906021045) (lf 193520556818512) (lf 3547567)) (node (lf 10478164998020038606868) (lf 127007083520135) (lf 69826572574823) (lf 3375485)) (node (lf 792726454291169416) (lf 1712209) (lf 17114783975) (lf 17046683678))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 846776247694688404) (lf 16846151899) (lf 3277079)) (node (node (lf 14295408773) (lf 15772467302) (lf 14295408773) (lf 14295408773)) (lf 12819325111) (lf 1071983720075411622) (lf 3391829)) (node (lf 1466531) (lf 936859236700815496) (lf 9372022478413690945710) (lf 548880)) (node (lf 1925295) (lf 1728595) (lf 8389615707) (lf 786467))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 1107989974220161174) (lf 68725718556701) (lf 3162411)) (node (node (lf 12282159239) (lf 138555109113976) (lf 12282159239) (lf 12282159239)) (lf 140750240579760) (lf 7584129065) (lf 3440993)) (node (lf 1368103) (lf 1053962173398220994) (lf 1153054011597390000) (lf 12214255644)) (node (lf 15906349229) (lf 12544200348022960848916) (lf 9445872513900345131196) (lf 17046986878))) (node (node (node (lf 25840603766799) (lf 126458065109076) (lf 25840603766799) (lf 25840603766799)) (lf 12685107355) (lf 69825498701855) (lf 3522871)) (node (lf 1269787) (lf 117111747322053) (lf 1925347) (lf 3342703)) (node (lf 127005875298439) (lf 6376005711) (lf 2056403) (lf 11274616862)) (node (lf 16040452263) (lf 12617996332616565440534) (lf 9445881521099733975230) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 12214632502) (lf 1597575) (lf 1597575)) (lf 12282388627) (lf 136903762026697) (lf 3326211)) (node (node (lf 46731190509587) (lf 16107044960) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 1053968771877191842) (lf 3293509)) (node (lf 52228882915351) (lf 127008023044231) (lf 69826438291503) (lf 3506557)) (node (lf 96768365985928) (lf 53331750412305) (lf 16577781943) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 819267) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3522845)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 17114325167) (lf 7584145509) (lf 3359063)) (node (lf 55528357437477) (lf 647245) (lf 7584211025) (lf 786448)) (node (lf 1417261) (lf 6107619411) (lf 17114833147) (lf 15435874339))) (node (node (node (lf 110512261111943) (lf 13422559304) (lf 110512261111943) (lf 110512261111943)) (lf 31339772813353) (lf 138553297944788) (lf 3309867)) (node (lf 118209782145159) (lf 680003) (lf 8121098313) (lf 3228003)) (node (lf 56628540203047) (lf 7315529805) (lf 679987) (lf 14227767324)) (node (lf 4228259887) (lf 121510330671253) (lf 9445872510601273245884) (lf 13087604776))) (node (node (node (lf 10035244958226898321416) (lf 136353669906516) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1548349) (lf 69825364353055) (lf 3326265)) (node (lf 10404224882845128286226) (lf 1630279) (lf 68727060930637) (lf 3424627)) (node (lf 8486322021408760414342) (lf 5302181903) (lf 1728691) (lf 1597470)) (node (lf 26941055115281) (lf 119311441649815) (lf 141304359002353) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 33538661720085) (lf 1117012018962530504) (lf 3514795)) (node (node (lf 46732801187861) (lf 15435874404) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 13134568224772871192612) (lf 3162443)) (node (lf 10551960982613777367054) (lf 1646665) (lf 132507192058031) (lf 3408255)) (node (lf 483363) (lf 62128917192777) (lf 1153058410315284696) (lf 1335363))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 11437260579666835947558) (lf 68725718605909) (lf 3522847)) (node (node (lf 30238650327047) (lf 16644923512) (lf 30238650327047) (lf 30238650327047)) (lf 1564861) (lf 8121098343) (lf 3539287)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 141303419363537) (lf 16643981328)) (node (lf 7315234853) (lf 14295916691) (lf 17114816699) (lf 1925283))) (node (node (node (lf 13490266249) (lf 15772221512) (lf 13490266249) (lf 13490266249)) (lf 1405154423445291048) (lf 53332690034775) (lf 3375413)) (node (lf 1237129) (lf 1728707) (lf 13282196226605658472488) (lf 3228009)) (node (lf 96218610196615) (lf 14832771277) (lf 2007267) (lf 15435874332)) (node (lf 7449468967) (lf 9002984002601856041108) (lf 1720444884831944766) (lf 11275075624))) (node (node (node (lf 1812111379) (lf 14362116182) (lf 1812111379) (lf 1812111379)) (lf 33538661785629) (lf 122610177982670) (lf 3277117)) (node (lf 14631256219) (lf 56630687948871) (lf 110016824881924623630630988) (lf 3408249)) (node (lf 31339370061863) (lf 14966989007) (lf 16712114357) (lf 786462)) (node (lf 11879686313) (lf 9076798002144061571270) (lf 17249067249) (lf 12080414772))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691421747) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 11658900734477227884572) (lf 1585320401457348688) (lf 3277119)) (node (lf 51131384569883) (lf 113812943986823) (lf 1080994218401956012) (lf 3539321)) (node (lf 89462576903014139050622984) (lf 16040845519) (lf 16712130791) (lf 16107044894))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 103915996995749) (lf 16846135515) (lf 3227925)) (node (node (lf 14295408787) (lf 16912449636) (lf 14295408787) (lf 14295408787)) (lf 69823216607263) (lf 131407143297191) (lf 3359055)) (node (lf 811043) (lf 114912455598217) (lf 140203773255855) (lf 11274616848)) (node (lf 1925293) (lf 132505178579145) (lf 140754200461528) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 105015642742935) (lf 53332555702301) (lf 3227943)) (node (node (lf 10256777031044682629126) (lf 136355548954736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 17248526513) (lf 6912811049) (lf 3318163)) (node (lf 774711505958748292) (lf 1925327) (lf 1085498367919390896) (lf 1335324)) (node (lf 15906250925) (lf 12544200348022960848916) (lf 1711436585126035516) (lf 16912449571))) (node (node (node (lf 13691363460) (lf 117661971955796) (lf 13691363460) (lf 13691363460)) (lf 4228341787) (lf 53332690001951) (lf 3359031)) (node (lf 14563844233) (lf 46734143692805) (lf 1007723) (lf 3211631)) (node (lf 100617059360903) (lf 14832738445) (lf 2023635) (lf 17046683676)) (node (lf 12819243183) (lf 1540282755446358038) (lf 140204578824415) (lf 131952670539816)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (lf 12550840499) (lf 136903762043081) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 15435874400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058221) (lf 193520556802128) (lf 3178821)) (node (lf 10478164998020038606860) (lf 127008023109831) (lf 69826572574799) (lf 3391869)) (node (lf 96768366002340) (lf 53331750412361) (lf 17114783959) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 1098981675319574692) (lf 14967070875) (lf 3293467)) (node (node (lf 14295670933) (lf 131956831289446) (lf 14295670933) (lf 14295670933)) (lf 17114325179) (lf 1108012517094375590) (lf 3424597)) (node (lf 1859747) (lf 972888033719779464) (lf 1974385) (lf 13422362640)) (node (lf 1532067) (lf 5839167571) (lf 8389615675) (lf 1335392))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1107986125593821334) (lf 139103053766869) (lf 3195179)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (lf 1597507) (lf 8121000009) (lf 3490145)) (node (lf 30239724216359) (lf 1679437) (lf 1007699) (lf 548892)) (node (lf 8707709976289488437388) (lf 1531274456545656852) (lf 9445872513900345000124) (lf 98967321215016))) (node (node (node (lf 43432789811215) (lf 14227955796) (lf 43432789811215) (lf 43432789811215)) (lf 12819325083) (lf 69825364451415) (lf 3211577)) (node (lf 17044376608787) (lf 117111478853765) (lf 2056427) (lf 3482023)) (node (lf 6715398561535624495238) (lf 7449747535) (lf 2056371) (lf 12080021534)) (node (lf 16040583343) (lf 122610110881991) (lf 9445881521099197104318) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 14564368585) (lf 3350935)) (node (node (lf 46732801122323) (lf 16643981408) (lf 46732801122323) (lf 46732801122323)) (lf 1135011022429913260) (lf 7315693637) (lf 3227975)) (node (lf 52231030431767) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 3539325)) (node (lf 385069) (lf 53331750395977) (lf 16577650871) (lf 12214255651))) (node (node (node (lf 1105927) (lf 1597540) (lf 1105927) (lf 1105927)) (lf 1098981675319459988) (lf 1810525) (lf 3359007)) (node (node (lf 30238650327059) (lf 16107044971) (lf 30238650327059) (lf 30238650327059)) (lf 140200551866551) (lf 8121016421) (lf 3408215)) (node (lf 29139809902597) (lf 745549) (lf 7584194641) (lf 819216)) (node (lf 4094042157) (lf 5839151123) (lf 16980599003) (lf 15436374118))) (node (node (node (lf 11342520453) (lf 13422592072) (lf 11342520453) (lf 11342520453)) (lf 66524279136309) (lf 138553297944780) (lf 3326251)) (node (lf 963870385950048390) (lf 811075) (lf 8121098281) (lf 3342691)) (node (lf 56628540137479) (lf 7315497029) (lf 1666398938913718322) (lf 14362001436)) (node (lf 7449485359) (lf 9003002018649834406084) (lf 2089087) (lf 109962437656616))) (node (node (node (lf 10035389090457605734408) (lf 138552693194836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 33539064504349) (lf 105785658223678075989245982) (lf 3359035)) (node (lf 120409073868947) (lf 47834058006599) (lf 68727060930605) (lf 3506547)) (node (lf 8486322024707295297670) (lf 7449731087) (lf 9224480056518695862450) (lf 13422362654)) (node (lf 11879702697) (lf 122609976631447) (lf 17249067261) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 11363464596172608782372) (lf 1794139) (lf 3547567)) (node (node (lf 46732801122309) (lf 876644) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705567) (lf 1892455) (lf 3195211)) (node (lf 1335331) (lf 4899528773) (lf 140203907735759) (lf 3441023)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 140754200477940) (lf 1597603))) (node (node (node (lf 10134560903) (lf 1925315) (lf 10134560903) (lf 10134560903)) (lf 11437260579666835947542) (lf 53332555767885) (lf 3227941)) (node (node (lf 47830836371463) (lf 16912449643) (lf 47830836371463) (lf 47830836371463)) (lf 1564849) (lf 7584145481) (lf 3391835)) (node (lf 99517413531813) (lf 1794253) (lf 132507191877809) (lf 16912449552)) (node (lf 7315365933) (lf 14698602707) (lf 2072701) (lf 16107044899))) (node (node (node (lf 900812293645844612) (lf 131954818023496) (lf 900812293645844612) (lf 900812293645844612)) (lf 1405189058262908968) (lf 69825498701915) (lf 3391797)) (node (lf 1777815) (lf 1859779) (lf 1925227) (lf 3178861)) (node (lf 127005338443943) (lf 15906513101) (lf 2007251) (lf 876572)) (node (lf 4228243471) (lf 9003002017000365523092) (lf 1720444884026638398) (lf 11275108392))) (node (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 68723570810925) (lf 139652943790294) (lf 3326269)) (node (lf 119859250946194) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 3288670247) (lf 16040730831) (lf 16980549845) (lf 819230)) (node (lf 132503030833321) (lf 8191327264458147414166) (lf 141304224751857) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf92469c2f907c9 0x94217ec2fd08c6 0x8da124c2490ad2 0x932116c22d0ac2) (w 0x16ac2ee4237841a 0xf9a46ac2a504a3 0x153c1e248d7875e 0xad40d948d98b82)) (q (w 0x153c2ee48db855e 0x1b6638886d891bb 0x17462ea855b0ba1 0x17562c7847b07f9) (w 0x199a46fc71b0d69 0x11b446a46678e36 0x238e388870e91c3 0x239e2e088e58d96))) (q (q (w 0x13e422288e98912 0x23b62b984aa91d7 0x15b42f448ef8ad2 0xc417848f18ace) (w 0xeec2bf83d707b6 0x23d604180f891e7 0x23de2ee8551047d 0x186c30e871f0cd6)) (q (w 0xf9a47cc6b90d76 0x157c1ec48fb8aaa 0x15b41ed43d987c2 0x23f6103823e87c3) (w 0x16d42e548ff8182 0xebc1e449018afe 0x24162c784009207 0x241e05280ab0035)))) (q (q (q (w 0x1c34484c71b0e31 0x24362e285dd1217 0xfa2487c5ab08e6 0x159c20249118182) (w 0x156411843ff87fe 0x244e17783dc880b 0x160446649158162 0x10543fb49178afa)) (q (w 0x214248cc8030fea 0x21d248dc4190836 0x247648d8861082e 0x247e44b841b10a9) (w 0x24863fa84170fed 0x248e2da85f70b9d 0x1aaa492c0af07b5 0x18c2493c6b50e36))) (q (q (w 0x2342494c6610e02 0x1692495c5fb0c02 0x1a7a2d3c5a70ab2 0x1bac370492d8e16) (w 0xa442c089228dc3 0x24c638d86c8925f 0x24d624689338e32 0xebc1f289270795)) (q (w 0x18843788556926f 0x215420b88688de3 0x2154208887a9273 0x24f6185804e9277) (w 0x24ac46685f7119d 0x8f4333865c927f 0x250e38886ac9283 0x121c1e389458d96))))) (q (q (q (q (w 0x1b2424343c7875e 0x24c649886b4928f 0x95c1114949890e 0x44449482249297) (w 0x253649883e49253 0x1b3a4a7c309095d 0x254e24589518da2 0x1b2c24549558e42)) (q (w 0x2566184840292af 0x17624adc7010d5d 0x257e1f2895d8a9e 0xf3c4b0c945090d) (w 0x259617683d692c7 0x24924b3c5b50b99 0x22840d949258b06 0xffa4b4c129027e))) (q (q (w 0x12dc446496b8616 0x31631580c492db 0x18ae3a580af0ea9 0x200a4b7c1fd0365) (w 0x21e24b8c7f50836 0x25ce3d3887111b6 0x25d60ef81db0479 0x222a4a5c2071295)) (q (w 0x1f3a4bbc5850b12 0x1fd24bcc7d9015e 0x20124bdc851015e 0x168a4bec57d0af2) (w 0x2bc43a497f8b16 0x15bc2e649819006 0x187431949838ac2 0x15e42bf88748c67)))) (q (q (q (w 0x201c0578878930b 0x20040578872930f 0x166c30e87049313 0x1b1c351498b8d9e) (w 0x26360cf83390caa 0x263e2c085791005 0x16824c8c161049d 0xddc4af49938b16)) (q (w 0x80c166437586ea 0x257e185801a86ef 0x173a4cac5210a89 0xa6412649978afe) (w 0x266e14885ce9333 0x185c32b499d8b02 0x25044a54657833e 0x23741e6494184ae))) (q (q (w 0x26862af8402933f 0x268e32f87110df9 0x269e4a589a58b36 0x25024d4c3b907b5) (w 0x16441264941840e 0x26b60b082489357 0xb324d3c257134d 0x26be148813f11b6)) (q (w 0x93a4d8c5b90365 0x83411849b38ac2 0xcbc1ad8330936b 0x26de0e181b286b7) (w 0x6a32fc7110cbd 0x198a423c7c5108e 0x88c4dcc6b10da2 0x104420d88869377)))))) (q (q (q (q (q (w 0x21842098852937b 0x251424749bd937a 0x27061858402937f 0x9224e1c42f0901) (w 0xadc0d949c582b6 0x27264df83ce938f 0x257a4e5c6d10d61 0x80c0ca495f85b6)) (q (w 0x4a40958190939b 0x274638086fe939f 0xf2c4e9c9430df9 0x16c42ee49d58b36) (w 0x159c2ba824e93af 0x276e2ba822e93b3 0x16824eec655033d 0x5940c949df8b0a))) (q (q (w 0x278e0ff819493c3 0x27960fe813f0329 0x1c644f3c8dd07cd 0x1b244f4c6210d6a) (w 0x7dc0c949eb891a 0x83c06b81b30092 0x2264f289cf0112 0x1dd63b587750035)) (q (w 0x93a4f6c4490221 0x4b43cc89ef8b2e 0x11944f549f18256 0x27ce101819293d7) (w 0x27d6187830510a5 0x17124fbc7010e25 0x23843bd49f98892 0x168a4fdc1631022)))) (q (q (q (w 0x10dc2e249fd8af6 0x280648585c293ff 0x21ca486c5ab1219 0x1104435860509e6) (w 0x21e2501c5c50b86 0x2440754a058bf6 0xa043aa4a07816a 0xce449686e69413)) (q (w 0x1c0435c492d8a2e 0x17a2506c71f1417 0xa9c0cf4a0f8b6a 0x1be43064a11853e) (w 0x6ca509c0070ca2 0x1212146c28d052a 0x1c3c2e248e791ce 0x23942e24a158c32))) (q (q (w 0x87a50cc48f142f 0x1be43504a1b840e 0x287e1068232943b 0x8f2510c46507c9) (w 0x24cc2ee4a23840e 0x185630b8614944b 0x15da30bc211011d 0x11b44aa4a278426)) (q (w 0x14cc2ec495591c2 0x1c3438f84850b82 0x1ae4310861b0d92 0x1aea310c3e50d6a) (w 0x28ae3358a298da2 0x1702516c2130365 0x2741e44a2f8b56 0x16ac2e24a318886))))) (q (q (q (q (w 0x28d6472848e9467 0x12224a6c94d0911 0x13cc40e4a37928a 0xebc1f24a39902a) (w 0x28f61ce848e9477 0x15141bd85050699 0x122251fc2db0a96 0x71c2a14a17942e)) (q (w 0x24c42444a418a96 0x156c1f785e89487 0x1422522c59f0b4e 0x6ca520c5431482) (w 0x28ac1204a478b7a 0x29261d0848c9457 0xf12525c3091019 0xe342474a4d85ca))) (q (q (w 0x29462be859e949f 0xf3c529c95b0e25 0x17142a783c894ab 0x186c30e87130d62) (w 0x1a330c6610cc6 0xf22306c60f0c1a 0x1c4c2aa861b0d5e 0x183e33085c50442)) (q (w 0xebc1e489271441 0x7ac0f282cc8c37 0x152c1af850894af 0x13cc42f4a598a8a) (w 0x195c3764a5b90ae 0x297e1ab85c094bb 0x4ac0b48a2d0499 0x298e106822e94c3)))) (q (q (q (w 0x19b2325c61f0c95 0x57c0d94a658c3e 0x181427987e694cf 0x187c3324a698fbe) (w 0x1996509819e8c3f 0x1fd430284cb1001 0x29ae33082209427 0x219446584cb1151)) (q (w 0x29be30285fb14db 0xf22328c651033d 0x29ce2e08a7194a6 0x29d61e4854f0b81) (w 0x29de2a8855514e5 0xce253cc4d31145 0xa240d946a18d42 0x29f62a785c494f7))) (q (q (w 0x1864356870f078a 0x2a06017823094ff 0x1cba541c1c90461 0x1772542c39d0742) (w 0x181c0034a878aa2 0x110c24446078c12 0x2a2651583e88c13 0x291a545c2b30bd5)) (q (w 0x116c2444a4789de 0x2a3e1098272951b 0x2a462328a431441 0x2882549c5b50bd5) (w 0x22144658a95875e 0x2a66221874c952f 0x221254dc43707b5 0x10542d14a9d873a))))))) (q (q (q (q (q (q (w 0x243e152890e953f 0x170230ec61d0e29 0x93230cc6190e1e 0x116c2004aa18ac2) (w 0x15442e24aa3816a 0x27d2553c221154b 0x12324fac30f153a 0x2aa61f58a9d9262)) (q (w 0x11943f64aab88ca 0x8542bb4aad8fb6 0x10642d14aaf877a 0x1232558c97d0b0e) (w 0x2a7454a4ab38d92 0xe7443b892b08ca 0x232255ac2f510c6 0x18044448ab50c0a))) (q (q (w 0x161c2d184130836 0x161c2cf8ab112fa 0x110c3a44ab192fa 0x2ade300859e956b) (w 0x2a8255cc4430c35 0x27455c4abb8586 0x27f620c89fc9573 0x1c6c3558a310ec9)) (q (w 0x168a55eca950d6a 0x161c55b4abf8826 0x2b0620d85a2956f 0x119454a839d1539) (w 0x104c20d888910c6 0x27f42d188c910ee 0x28c254ec2f50c0a 0x26fe1d78443137e)))) (q (q (q (w 0x2adc2c38a9d1255 0x2af254ec5870b3e 0x106c2d34abd875e 0x17a41c083171587) (w 0x161c4448abd11a2 0x129c02682db05ea 0x15ec43b855b1562 0x169a562ca9d0af2)) (q (w 0x2b165628ac78826 0x218c30284cb1191 0x2b141848579114e 0x2af44684ac9953a) (w 0x2b1456488890bf6 0x2a742bc857b10ee 0x1e3254ec2f51562 0xebc1f48a950182))) (q (q (w 0x2af630288ca9563 0x17142e385ab09e6 0x1c3435583c90436 0x110455886b50e36) (w 0x2745354ab1875e 0x2a443c64ac58502 0xbd40a68a890182 0x2a261d78441040e)) (q (w 0x86c38d870d1405 0x16ac54a861b0d6a 0xbd45448ab11152 0x27ea544c4410af6) (w 0x170438787110e3a 0x1f6c302888509e6 0x16ac43e844104aa 0x2b143ab49fb953a))))) (q (q (q (q (w 0x1104544888b13f6 0x9124fdc207153a 0xa94060872314ca 0x21e4232877911aa) (w 0x2a740a689fb10ce 0x280a4fdc2070af6 0x1c6438d870d1412 0x16ac2bd846d11aa)) (q (w 0x280e2bd88790ef2 0x282630284cb1195 0x1c6438d86c90911 0x2a2623688e10e33) (w 0x1ddc30284cb0f0d 0x11045378a890efe 0x2a744fd83091406 0x20441ce8a4a93f7))) (q (q (w 0x1adc3658a95090a 0x20742e0870f0e22 0xbd423686051472 0x208c3b885ab0882) (w 0x15ec54e89fb101e 0x280e330822493f7 0x119c51cca4307d5 0x2aec05a80d11116)) (q (w 0xbd443c878d0882 0x11b451c4a438af6 0x221427988e89473 0xbd451c887d0c0a) (w 0x34405a846d0b56 0x110422487549473 0x285a51cca3914df 0x161c55d4a898502)))) (q (q (q (w 0x161c521857b1472 0x290e27985c09473 0x13cc3308a770449 0x1d0c3c38281013a) (w 0x4e4220877f0c0a 0x28e43bc876d0efe 0x2a742bd89fb02c6 0x168c209877a93f7)) (q (w 0x27ec2c384651473 0x2ac6560831694ef 0x155c28b812714b9 0x9e410c836f03c2) (w 0x94427081bf0a66 0x17042e284850bb2 0x1c34364871f0dee 0x1aec38d87010da2))) (q (q (w 0x2a5430d86b50d72 0x1aee22085ab075e 0x161c24f8a771472 0x28e654e89fb05ea) (w 0x28e42c389fd0ef1 0x29761dc84009473 0x1aea53bc58713f9 0xd1c5584abb88ca)) (q (w 0x161c5604ab185b6 0x204435d880e9593 0x18144fa89549597 0x91406088670882) (w 0xa94391868d0cda 0x27f4565820711aa 0x127c0a68ac9062e 0x13416d82f50b0e)))))) (q (q (q (q (q (w 0x28e423689fb153a 0x16ac54487548cdb 0x2982565c46d0d76 0xa6450880b5036a) (w 0x1c8435a825107d6 0x1b3c36486d10e36 0x18141ce88728d9f 0x2b2a508c46d091a)) (q (w 0x1a8c1da8339088a 0x195435a86c71442 0x284436486cf0e36 0x21bc41487a510a2) (w 0x2a7417a849f0d76 0x27f45588a3908da 0x168c20d831706d2 0xb6c4fd85870cda))) (q (q (w 0x13644424655809a 0x214c3ed86050d77 0x58c2d1841b0caa 0x2afc4fd85870cda) (w 0x1d9a32ac9fb0b0e 0x1814465839d137e 0x104c20d888b10ca 0x19544fe85a310f2)) (q (w 0xf9232ac58713f6 0xe743c3466d8a9e 0x19562fd86548d9f 0x1ff24dfc57d0b45) (w 0xc2420989bf1426 0x18824fdc6550b0e 0x201c40085ab08ca 0x11041d785fb0c0a)))) (q (q (q (w 0x2a7417a87f90fee 0x161c4fe89fb0caa 0x219452d8a2e8c43 0x1c343648485073a) (w 0x28ea32ac52f0882 0x195632a871b0d6a 0x195423284670f19 0x19564df841b05ea)) (q (w 0xebc32a8a911579 0x1dea32ac44105ea 0x284e4088a1192aa 0x8c4517c28f14f5) (w 0x27d4509820d02d2 0x241c32a888b0c0a 0xc5c1a3857d0256 0x161c31089bf0836))) (q (q (w 0x110402689fb05b6 0x1de232ac5fb153a 0x203c55589f58182 0x241c17a8231041a) (w 0xb2416d804d0256 0x21443028873073a 0x27f432a8867140a 0x18844df841b0afa)) (q (w 0x285a310c9fb0b0e 0x132c43e46558892 0x2a5c54a8907937a 0x171438787110d6e) (w 0x29b422082f50b56 0x16ac22488e68e1f 0x1d54232839d09e6 0x2144435887910e6))))) (q (q (q (q (w 0xebc54848e790ce 0x110414087f9100e 0x1d9c55d875693f7 0x239c38789fb0e96) (w 0xe041bd85e91482 0x106c18b83470676 0x167c2d2855b0826 0x166424f8a5113fa)) (q (w 0x13416d82f50b0e 0x188454e85bf094e 0x17a41c083168c43 0x1694522855b0836) (w 0x13444d82db0b3e 0x169631084a70b0e 0xf72387c6211135 0x113456249fb8772))) (q (q (w 0x16942fd870e9427 0x1c3e2bd8a9e8b4b 0x11344818a530b89 0x151251cc281013a) (w 0x168a520c54b06be 0x240a522c57b0816 0x14342ec4a7b889a 0x2a7622683c8952f)) (q (w 0x2a7e07880f31319 0x2a061068a8114c5 0x165c06983c10805 0x235c49383c89557) (w 0xa444608a2e9563 0x2b160488230957b 0x1712348c70b0d21 0x51c1174a7194e2)))) (q (q (q (w 0x93a565c1a5041e 0x14aa566c04b009a 0x14544c64acf8706 0x7ac0b94ad18a26) (w 0x15d44ec824d15a7 0x9345668ad295ab 0x2b4e0688403049e 0xbe4481892707d1)) (q (w 0x11cc46a4ad7875e 0x1b6e38086da95b3 0x2b4c56dc0d113e1 0x208c12a880695a7) (w 0x2b7e0368a9e95bb 0x3bc035806d0cc9 0x1ae08c811d01e2 0x170a077c7210bbd))) (q (q (w 0x249c1e2466589e6 0x142c17a84b295c3 0x173c2b7823095c7 0xf2c21b809115cb) (w 0x5a41254ae7878a 0x17144fb86fe95d3 0x27de15681b28dff 0x92a575ca0d11ad)) (q (w 0x8b2576c5910566 0x2162014c0290056 0x5ba577c4db098a 0x91e0f582470092) (w 0x2bc643683af10fd 0x2b624dbc1e7136d 0x2bae060847315d6 0x2bce0488a9d0ec5)))))))) (q (q (q (q (q (q (q (w 0x17aa57ac0af07b9 0x2bde2c684b30ad6 0x2be62ae85730465 0x2bee2c183b915e9) (w 0x1a57ec1e90bd5 0x18c54f46158c2a 0x12aa57fc10d0222 0x15645454b018b1a)) (q (w 0x13444514a8b8ab6 0x93a582c4d71607 0x15f44c94b0782da 0x207406087869327) (w 0x2c2e57587889613 0x92c290851902e5 0x432586c5910bd6 0x1adc31883e5022a))) (q (q (w 0x1ab435787110e02 0x18c615c89c6822b 0x462356c44d0b89 0x18e41e583c5020a) (w 0x1ae438d87010d56 0xebc17283e70d6a 0xf2e0f6824a820b 0x83411b81eb049d)) (q (w 0x1abe2ca8ae88c73 0x8ca35ac595046d 0x2406b46b99506 0x18c411b49c78016) (w 0x2ba650683e69507 0x1742541c5911505 0x164411b4b0f8396 0x291c2f54b118566)))) (q (q (q (w 0x2c560a382329627 0x2b6a58bc0490495 0xa2c0d94adb8472 0x27454e4b198526) (w 0x6840d582969637 0xa5e2b785ea8357 0xf72558c3af1561 0x16ac51c4b1d805a)) (q (w 0x1ac430e85c6963f 0x18f6346863c8c3b 0x207a358ca0104a1 0x176a500c25b04aa) (w 0x14845234b218b56 0x1a4a591c5f10bda 0x28761758339143a 0x2c9626d84d710bd))) (q (q (w 0x2c9e3c580c11041 0x17be2f785630be1 0x17c63c080c1102d 0x2ca6106821101ad) (w 0x91a595c47304a1 0x4ac0ba42478256 0x5c6095817082eb 0xc6a296c4eb0a59)) (q (w 0x13ac294431b85b6 0xc6616d83188a53 0xc5a24ac2df0929 0xb64179431785b6) (w 0xbc616c82f085e7 0x5da0b7c12b02dd 0x4ac0b941778256 0x14ae275852a82e7))))) (q (q (q (q (w 0x1422283c4e90a0d 0x4a40a3450989d2 0x5260948148828f 0x8da0a5c1290295) (w 0x15f450f4b2d8b16 0x2cbe2c58a50943f 0x2bea522c5891489 0x4a44db4afb881a)) (q (w 0x2b3e2758ace936f 0x13fa27ec4e109f9 0x15a420244ff89c2 0x5660918158880b) (w 0xc02175c2d105d5 0x138c28b430185a6 0x124e27284928a2f 0x4f209dc1210275))) (q (q (w 0x1544f0413d8242 0x2a862c58aa089cb 0x298257ac58315e9 0x69c51f4a618b2a) (w 0x2b2e0d78aca947f 0x23ca56ac56715a9 0x11c41ba48f38692 0x2a262248a8886eb)) (q (w 0x26ba568c4e315a1 0x8e456949af8252 0x2b9e2c08ae695a7 0x1a309c613000d) (w 0x1844003460b8c16 0x1846326819e800f 0x67a326c64f033d 0x19640e0419f8ca6)))) (q (q (q (w 0x78e32d81e28383 0xce2134c67704d1 0x1a7c19c464f8d3a 0x196635183388ca7) (w 0xde219cc6a50671 0x1afc21043798d4e 0x19de36184208cb7 0x124a210c6c10841)) (q (w 0x1b5c249469d8daa 0x1a7e37985568927 0x155a351c6f50aad 0x1c6c31b45578dee) (w 0x9a638d82688c6f 0x196a1bcc71b06f1 0x1c4434f465b8e22 0x78e37781e28d3f))) (q (q (w 0x18ea351c7010d45 0x1b4433b463b8da2 0x18d634686348cef 0x1a02311c68d0c45) (w 0x1c2430846818e12 0x193e384864e8c23 0x1932305c70b0c15 0x1c2c329464d8e16)) (q (w 0x189e37c86268ca7 0x191a31fc6f90c7d 0x1be433846478df2 0x1a3637c86928ce3) (w 0x1b72349c6f90d2d 0x1be434e46978df2 0x1a6637586988d3b 0x67a003c6eb000d)))))) (q (q (q (q (q (w 0x1b1c317419f8dd6 0x1a5636386948c5f 0x1b12352c6c70d51 0x1b1c30946a78d8e) (w 0x196636386588c27 0x19fa321c68b0c85 0x1a2c33a467f8d16 0x1a2e41f801a8ceb)) (q (w 0x6a1a1c3430035 0xb6400d42dd85ba 0x1aa63cd801a85b3 0x6a167c2cf0035) (w 0xb7c00d42db85b6 0xcf619e801a85bf 0x6a1a4c3490035 0x20dc00d46bf8faa))) (q (q (w 0x1b0e413801a8d83 0x6a362c82b0035 0x213c00d46c79096 0x1b56421801a8da3) (w 0x6a36bc82f0035 0x20ec00d46dd9016 0x1bbe419801a8dd7 0x6a379c7f30035)) (q (w 0x641a6401b8ea2 0x1bd63cf834c8033 0xd32007c00f0699 0x1ef437a4015802a) (w 0x1a2e3de868a869b 0x1aa224ac12f0929 0x1e7416746a9823e 0xb7e09782de859f)))) (q (q (q (w 0x124a37ac57d1501 0x49c34e4493824e 0x1afe3c886be8d3b 0x1b0a360c7b30d81) (w 0x1e9c36246c38f46 0x1b1e3e486c68d8b 0x1b52368c7cd0da1 0x1eac36b46d58f82)) (q (w 0x1b763cc86dc8daf 0x1bba375c7b70dd5 0x1e5437946ef8f5e 0x6e3a3801a8de7) (w 0x23ca37bca610491 0x165c56946f9867e 0x22610680888e03 0x1c2626d84d110ad))) (q (q (w 0x8cc35c802b028d 0x5400c88468e17 0xb62388c8bd001e 0x211a38dc0cd0192) (w 0x12ba3a8c0cd0192 0x8fa3cdc1630b2a 0x1ef6391879f94ca 0xa0458d811515ad)) (q (w 0x113417c83af013a 0x1f560e685ce822b 0x41c2e047f38a0e 0x18f447181190cca) (w 0xa9456c87230e3a 0x199627985ab08e6 0x202e0c881c30295 0x23fa413c16509ca))))) (q (q (q (q (w 0x26aa415c2a504ae 0x3344d5482f8c62 0x20ce2ad8561161a 0x20de05380ad0d7d) (w 0x183241dc5190a89 0xf9c1f583b705f6 0x1c6c16d832e907f 0x8ca421c0c9019a)) (q (w 0x1ff2425c20d0286 0x23ce400884f8992 0x298645484c91195 0x2a0640a84c91039) (w 0x2b4e43284cf1151 0x2cc63bf84cf0eed 0x2cce26484d510ad 0x2cd640a84cf1019))) (q (q (w 0x21ac59bc4cf10a1 0x229c26488c89673 0x21ac26488729677 0x12dc26488ae967b) (w 0xd8c3f985ca967f 0x133c3fe47f387ae 0x133c4314b418fea 0xadc4db4b43914e)) (q (w 0x23bc0c981910496 0x2d160b185910a32 0x1bc08c8adf0239 0x32435f4adf823a) (w 0x3243794b47819a 0x58c2554b49819a 0x2d36017822e9697 0x141a565cacb041e)))) (q (q (q (w 0x2d461b28b4f8396 0x15a42e685cf045e 0x71c4d84b538ac6 0x29aa4d8c5d10b9e) (w 0x1682307c60f0aa2 0x29ae2c4857b0816 0x51a5aac5b50bd9 0x8bc118802f0396)) (q (w 0x2d5e2e885cf0ade 0x2b2e1078acb0461 0x275a5acc2a50ef1 0xe6419c49d788be) (w 0x15b420143938726 0x2d76230848896b7 0xce25afc357079d 0x123c246843f08d2))) (q (q (w 0x1c644eb43938726 0x8fa5b0c43908be 0x13344524b638416 0x12225b3c4d716cb) (w 0x2dae21c8b6988be 0x2d725b6c58f16a9 0xd942834b5d8872 0x242446e83c896df)) (q (w 0x122436586c91286 0x2dce23c871096e3 0x163c5498b6d070e 0x2dde2dc85ce96eb) (w 0x2da21c9cb6b0725 0x11b42ef4b698876 0xd942e74b6b854a 0x2dd62da896716ea))))))) (q (q (q (q (q (q (w 0x1c425bcc3030ba9 0x259c2e78365089e 0x11444b24b7b8b6a 0x2df62a8823c92cb) (w 0x9025bfc0b50801 0x543684b8182a2 0x2d525c1c8c5001e 0xa7c2ee4b858bee)) (q (w 0x299448488f6970f 0x22fa5c4c6d30d92 0x2e2e27084e70b86 0x1a1a33cc6790509) (w 0x2e3613182ab033e 0xf6a5c7c4e70b81 0x16bc2e24b918812 0x24525cac27b1727))) (q (q (w 0x75c2ed49158b06 0xb441e241d783aa 0x17dc4b345db85aa 0x2db25ccc503172f) (w 0x180c5cb850311b6 0x74c5be81d69737 0xc241fe41d383aa 0x10025bec59303af)) (q (w 0x20725cec3b90812 0x208c40d87991736 0x2e6e2fa8b6c8f33 0xacc166828f1645) (w 0x13845c74b9f8bfa 0x6de0db85c6971f 0x26d25d0c2910ec9 0x152a5d1c5810522)))) (q (q (q (w 0xa444b34ba58a32 0xa445314ba78b02 0x6436e4a638b02 0xd9423d800f002a) (w 0x248c4b387990846 0x208c40d85810522 0x180c40e47999042 0x180c4204ba99042)) (q (w 0xee45c84bab9092 0x139c27185d89723 0x17dc30188ca975b 0x23242fe88d0975f) (w 0x14642f74baf975e 0x2ece2c188769763 0x14645dac3090951 0x2ee601982d8976f))) (q (q (w 0x1b025ddc503028d 0x2ef60078019002a 0x25620dbc1b9036d 0x2eca0dcc3b90812) (w 0x165c11b4bb38b02 0xa443e48abc977f 0x163c28c84b0957b 0x2f0e14c85dc9783)) (q (w 0x145a5dcc1291771 0xd8422b4bc58dd2 0x140c4b34bc787ba 0xa562c082951793) (w 0x23625e5c01905b5 0x145a46cc35106aa 0x5a42554bcd8dda 0x17d414a4bcf8a3a))))) (q (q (q (q (w 0x2e7c1008b2297a3 0x2e7e2fe85910566 0x6400780150dad 0xac41664bd39106) (w 0x101c2b884a897ab 0x17ca5ebc3090a32 0x2f5c25482470ad6 0xc242c985191782)) (q (w 0x2a435c8b14848f 0x2f0648a85830422 0x165c18580d50805 0xe9c176832a97af) (w 0x100c23c803f0e22 0xee42c78b7907fa 0xec41e24bd98616 0x2f7631d811c97b7))) (q (q (w 0x2f7e2fe88db1645 0x8040fd88db1625 0x14645204b138bfa 0x2f862fe85191626) (w 0x2df620483b916f9 0xb325f1c2a313b9 0xc241984be58532 0xe941d3871097cf)) (q (w 0xf741b082f097d3 0x2c0548beb87b6 0xf1424b85c097db 0x9425f7c94311c6) (w 0x11b443c47198e32 0x11b44684bf18ef2 0x140c2e64bf38f16 0x2fde0d9828d17eb)))) (q (q (q (w 0x11b45fcc5ab142d 0xd8400782f097f7 0x19625fec3db07ba 0x2e0a22fc46908be) (w 0xf6a5c1c8c50032 0x29e25ffc3b90816 0x7ec0d94c0189b2 0x17a44624c038402)) (q (w 0x4a41174c0589de 0x13ac6024c07825a 0x302614a88da980b 0xb32605c56f0465) (w 0x14942f74c0d9806 0x303e1478a2f11b6 0x2f2a608c4411041 0x24525e5c3030616))) (q (q (w 0xbcc1974c138772 0x5ba60bc35b182b 0x306625784a903da 0xeaa60dcb890919) (w 0xcc260ec33106b6 0x13b424a4c1f86fa 0xcc40168328892b 0x308e17983289843)) (q (w 0x8e41fc89f115a9 0x12244a283c887f3 0x2d365a6823093e3 0x283c294c1ef0a51) (w 0x3541ff4c2596da 0xf0416e4c278616 0x122449985d89853 0x30b62d585d89857)))))) (q (q (q (q (q (w 0x2402617c5210bd5 0x3032280c50108a2 0x2eec1174c0d9596 0x158c2b485cd169a) (w 0x30ce1bf852a9863 0x20a261ac5190fc1 0xd8c1784c378bb6 0xbac34a86e29873)) (q (w 0x6fc012869589fe 0x11ac24646e38792 0x30f60ad824a9877 0xff261fc4f10b8d) (w 0x14642544c4188f2 0x2ede2c78bb69887 0x175c25485a50955 0x21c08045a58b0a))) (q (q (w 0x162420985a0988b 0x116419f8454988f 0x3126233876c88b3 0x1fb2625c4b70fbd) (w 0x119c23687db0b1e 0x313e4a88704989b 0x18142d34c518912 0x31561cf848c98a7)) (q (w 0x51a332c0c10cc9 0x16545834c578066 0x163428c8b12960f 0x316600786be9627) (w 0x277a62dc61f0449 0xe7c39349df8bf6 0x317e26787de98bb 0x1fb2630c58b13f9)))) (q (q (q (w 0x16ac5444c6393be 0x169c30087eb18cb 0x1d242bd89df0fda 0x23942454c678fba) (w 0xe84635c5c518d3 0x1f9c2d5828118db 0x1fb43a487270fd6 0x31be4ef86010c0a)) (q (w 0x31c6127804101d5 0x31ce3a484490fd5 0x318a63ac0cb0d7d 0x15ec3ee876d08da) (w 0x122449883e698c7 0x31e630085a098ef 0x1fac63dc6010b4d 0x318e6318c6698fb))) (q (q (w 0x1f6c633c0d10801 0x173a63fc45b08ce 0x112412687eb057a 0xf9c24480b5086e) (w 0x1f9a640ca2912a2 0x32163ef8c838992 0x32262e68c878a06 0x6cc3f68b2b0fd6)) (q (w 0xaf40f582ad0566 0x1f9412689d90532 0x157c2b685670f22 0xe7c3eb4b2b8aea) (w 0x1b241ec848d05de 0xf9c63b88df086e 0x322e05a80d9168e 0xb0c64087211655))))) (q (q (q (q (w 0x1c9c3a48c8b049a 0x15d42af856d0ace 0xee43ed8467075a 0x14ec5cb4b2b8eda) (w 0x2a4c2908b19059a 0x312e62587e08a77 0x285c2d485eb0a32 0x14ec3f584490502)) (q (w 0x1f942c8883318fe 0x11b463248338f22 0xcbc02682489903 0xf7407180d9106e) (w 0x1f840b686be9917 0x93412484b7042a 0x322c1778b470fbe 0x323662f87d69917))) (q (q (w 0x922647cb2b1916 0x32043f54c9182ce 0x20cc3f68c8f0afe 0x20ce3a4876d1656) (w 0x1f5a647c5951895 0x322e6458c9389aa 0x20ce64788331909 0x243622482811219)) (q (w 0xe843f385030a99 0x16a46444c95871a 0x122c36489090bba 0x1742644c90d0fd6) (w 0x32546448437190e 0x11b448687eb0afe 0xab415981b30fda 0xa6415e82bf0562)))) (q (q (q (w 0x1db43c887e51066 0x95c3e887490e4e 0x20ce3ee8c630fd2 0x15fc3018c8b0fcd) (w 0x1f7a643c2c3191e 0x1b2c47185c709e6 0xa0422483a10916 0x17f464087ec9913)) (q (w 0x321c3f58c890fce 0x2cac4198c8f18fe 0x1f443a487270eda 0x1f7463187e904ae) (w 0x2c6c2a78a889067 0x153c50b4b2b8e92 0x250c58d828118c7 0x321e22084890d96))) (q (q (w 0x122436589431655 0xeb463f4b2b8882 0x1d243b68b1b189a 0xffc12383f89913) (w 0x1f6c63f80d1184e 0x32042338c4d0fda 0xfe622d87490eda 0x1f9a645cc490fb5)) (q (w 0xe7c1d087d707f2 0x32244a186cb091e 0x1f643ee84411656 0x2e143f643f99066) (w 0x116c3b68c4d08da 0x7b425381729657 0x17dc5494c4d809a 0x19456887e0991f))))))))) (q (q (q (q (q (q (q (q (w 0xa4c08886f700c6 0x1f4c3c787e504ea 0x1f5c18487e0992b 0x180c3f384d5097a) (w 0x108c14f8c950b9e 0x1fb424088dd1856 0x15bc2b08c4d191e 0x93412484010702)) (q (w 0x1f6c2cb80d10806 0x153c1d683af0762 0x18d44a189091462 0x182436986cb0d92) (w 0x1d243b6809d0886 0xfe43f587dd1656 0xfe639388330fb2 0x31da595c5fb0b4d))) (q (q (w 0x3443ed8c95875e 0x1db41268c7f016a 0x162c2d0855f0ac2 0x29a455688e898ff) (w 0x16ac2208aa101a2 0x2ab464a4a698fda 0x250c6444c978fb6 0x1f4c1c986cb18de)) (q (w 0x29a430287e70fc6 0x2cac22087ed18fe 0x31be2bc8c7894d3 0x162c33a8a690fd6) (w 0x1f741fc87e904be 0xfe611c88330fb2 0x1d2404e844316e1 0xacc3f6876d08da)))) (q (q (q (w 0x1f643ee83f90532 0x17fc2d043f99066 0x27642014a698af2 0x17e42d34c7981a2) (w 0x250c518874898ff 0x30423383e70d6e 0x1f743ed83af0eda 0xfe43e888330fb2)) (q (w 0x2424470876c9913 0x110414085c50e1a 0x17ec3f685ab0fb2 0x162463787eb0b4e) (w 0x95c3f48c890e92 0x1f7441983f90fa2 0x20ce2338c7687f3 0x1f6c3b68c89875e))) (q (q (w 0x2aa264cc0b501a2 0xe0418c4c9b85f2 0x303264fc401193b 0xa442fb8c851812) (w 0x32863c887e50b02 0x23d421a855f13b5 0x14240d281cb045a 0x5221ac33f0b76)) (q (w 0x15bc35f85e90a3e 0x8bc05580a50ad2 0x236c0e58505045a 0x276e3c887e5181a) (w 0x141400c801518b1 0x156c2f48bdf0a3e 0x1f9421a89db0ab2 0x2f8428444358f22))))) (q (q (q (q (w 0x8b43f081cb0b1a 0x250c1e48091096e 0x182447486cb0a9e 0x1e443f2843508b6) (w 0x13c43ef87eb0886 0x2c4c25b87e0886b 0x1f943c887df059a 0x12dc61a854493b7)) (q (w 0x1f7c21a89db057e 0x7ec2908a58886b 0x1f9421a8a2f051e 0x320c21ac7dd0f22) (w 0x235a4edc7df0f9e 0x30446b4c3588ce 0x13242fe87e698b3 0x1f643a487df13b6))) (q (q (w 0xfe43e78ca108b2 0x1f5c26187e093b7 0x3286236876c9907 0x9d41488a330fd5) (w 0x2ac01480ea9467 0xa6411b87d09947 0x1db43f5825111c2 0x84411885590b02)) (q (w 0x28cc65186bf014a 0x1b2c36488e31212 0x328e2218ca10c12 0x329607580531919) (w 0x2efc3e882a50ed9 0x250c1e483af0fb6 0x18245b886cb0532 0x110c6518ca50122)))) (q (q (q (w 0x1f82651c7ed1942 0x2d340a684a311de 0x142c2a88581048a 0x23845b585dd0fd6) (w 0x299447189091466 0x182436986cb0d92 0x1afc3b6846d054a 0x1f4464b80cf0196)) (q (w 0x1fb465180b51932 0x1d243ec844313b6 0x128e3ee83f90f9e 0x194422f85111855) (w 0x17142e0828309ea 0xe4c36588e3172a 0x1e3c1c9c5ab0886 0x1f9a22fc7e30fa6))) (q (q (w 0x277c3f6845f18a6 0x2d4a22fc7d90afa 0x117c63e49db9862 0x98433986750ce2) (w 0x1f743a484a30fd2 0x1f3a130c3f90f9e 0x315a22fc3f90522 0x15d42e68af50396)) (q (w 0x117c118822d0ade 0x1f3c1308583015e 0xe844f5445f87f2 0x1fb43f38727054a) (w 0x1db43ed85f70c06 0x14c07580b5019e 0x128e01987dd05e2 0x128a519c4d50fcd)))))) (q (q (q (q (q (w 0x24943e88bb908a2 0x15d4108820d15ea 0x160c0578231045a 0x117c1fc87cf04c2) (w 0x117e1fc87cf0522 0x2bc2ba82c90461 0x1ae40a344a38b06 0x1fb262bc2331863)) (q (w 0x13cc56c87e70bfa 0x153c36488e91212 0x1db42338c770912 0x3ac05a80cf0fb6) (w 0x31f63ef82f100a6 0x1f4264bc2c90459 0x84410686bf18fa 0x11242c180af18ae))) (q (q (w 0xd843ee87eb0e92 0x128c492845f15ea 0x31f61fc87cf04c2 0x31f464bc033192d) (w 0x98405784a315ea 0x31da251c3f90f9e 0x2c5263eca170a9e 0x2bd411986b90066)) (q (w 0x2bc3c885670ad2 0xfe43e782610b06 0x303e22d8c0e962b 0x168462fcc5f0fd1) (w 0x9842518b150b06 0x303a64cc3f90f9e 0x1f3c25187910fca 0x11243a44c0f87f2)))) (q (q (q (w 0x117c3f587dd1947 0x18f44758ade994b 0x122463b86d30a9e 0x1c9c14c87db08ce) (w 0xb3405a80cf0eda 0x6d40e180eb0e92 0x2ee43ef814700a6 0x15d41088af5122a)) (q (w 0x1f4c3c78231045a 0x160c25180af0fc6 0x1f741fc87cf04c2 0x1f5c652845f0fd6) (w 0x17b43f64ca79932 0x2fec2118427057a 0x24941b0876d08ae 0x128c58a87dd15ea))) (q (q (w 0x1fac1fc87cf04c2 0x329c13a8ca508be 0x2bd617781468947 0x3ac05a8c4918ed) (w 0xc6c1954b1580a6 0xcec1ae8aad181e 0x3ac05a845718ee 0xf6458a86bf0056)) (q (w 0x8cc35c87db15ea 0xeb41dd83bd0772 0x1f5c65384a30aea 0x160c22f8ca51932) (w 0xfe43e78261015e 0x16ac5f742618fba 0x117e55a87d887f3 0x128e3ee8261082e))))) (q (q (q (q (w 0x2c56303868f05d5 0x182a51aca350b8d 0x19bc1e283c9004a 0x2fc365825d1286) (w 0x31dc24480c10172 0x1f4c3c7876d08ce 0x1f6c20b87d9075e 0x1f7413082170822)) (q (w 0x31243ee40b98946 0x1044251c7db017f 0x1b2c4a18a3097df 0x1f745f784890e92) (w 0x1f6420887db075e 0x2e455a87cf082e 0x9843ee84170fb2 0x1f3c0728ba28173))) (q (q (w 0x237436589431462 0xe7424686c91212 0x1fb414c876d08da 0x13543f44bef8566) (w 0x1f6464cc419181f 0x32843f64bef97de 0x2e8c06d8236994b 0x116c5aa8aac994f)) (q (w 0x28c44a186cb090a 0x1f6c1d78ca70f9e 0x1fa420986010b16 0x32643ec84431926) (w 0xe74130874917de 0x2fbe3ee80b90fae 0x12142fd845b0bd9 0x16a42d586cb0fda)))) (q (q (q (w 0x112458d8a391286 0x37c11b4c93875e 0x1f6c2c58c930f9e 0x324e20c87d90826) (w 0x324c15983930fd9 0x1f6433986750ce2 0x1e3c2cc841904be 0x8e413087e30fa6)) (q (w 0x1fac05c87d7073a 0x1f5c60787dd17de 0xb943ef43938172 0x12143658943078a) (w 0x1d22339c3af0882 0x2b8446943938726 0xa644864ae185ca 0x19ce62e867297df))) (q (q (w 0x1fac649c5790b3d 0x1f6c3ec8c8b0ce6 0x104c2c584190c0a 0x1f5c1c987e718be) (w 0xe4e3ee82610172 0x10d2339c5830461 0x1f3c14a874908b2 0x1f643f48bdf04ae)) (q (w 0x1f9420684130b1e 0xe4c3e882610f22 0x116c3ee8c8b0bfa 0x128c2098c0e852b) (w 0x1f5c13082950fce 0xa563ee8ca50172 0x2ac221ac5870b3d 0x27455844a38182))))))) (q (q (q (q (q (q (w 0x1f6c3ec80c10886 0x95c3f484130832 0xe4c3e882610fba 0x303e3b68749052a) (w 0xa443f5844912a9 0xe4c3e88c0f0f9e 0x1c9c1cf876d0e92 0x322e3ee80b90fae)) (q (w 0x135427889950fcd 0x31643ec49958b8e 0x1fa420984190fb6 0x104c3ed4995932a) (w 0x238c46f89949933 0x112424386cb0d92 0x1f3c1488a2f0fd6 0xe7c64587ed181e))) (q (q (w 0xb143a487270eda 0x1e443f282750592 0xa5405c87d70fba 0x265613083930fa2) (w 0x1b2406088df11ad 0x1f6c3ec84870eda 0x1f4414a84130832 0x1f5c62e82610726)) (q (w 0x1f5c62f87dd0172 0xcc61c42618172 0x15bc2ba85d307be 0x1f644bc822d0462) (w 0x1fac55a8581042e 0x1f7413084371946 0x1f3a05cc9950172 0x12aa05cc0b9181e)))) (q (q (q (w 0x3ba130c4a90c42 0x3be469850d1452 0xf2a14ac5f90b3d 0xee4201439383de) (w 0x2c405486be8797 0x162c58b8b2c8163 0x17fc2cf4979841a 0x2ad6604853a932b)) (q (w 0x2bb258bc2f907d5 0xa5e0b48525052e 0x1222607c04902e5 0x10dc2d48c39944a) (w 0x143c2ec4c5f8b9a 0x32960e382cc9917 0x143c17b837506f1 0x168a1bac90911be))) (q (q (w 0x3b40864ca7881e 0x32ae2fd85ec9953 0x924656c1e502e5 0x32c617283ce995f) (w 0x32ce09181250479 0x20d465ac4c91081 0x32e62648834996f 0x166a590c2991641)) (q (w 0x199c37d49d393a6 0xf5c01883da9977 0x46265fc57b197b 0x11b4391863d054a) (w 0x2124595884d11c2 0x2d43b9883118de 0x3b440484130802 0x33062c4842f0862))))) (q (q (q (q (w 0x2ee2661c4410bb5 0x331611682310422 0x1dca663c083059d 0x332e1f48cc98182) (w 0x332a666c2d505a6 0x330c3558ccf91be 0x21242cf857b1052 0x20b416a82d31926)) (q (w 0x2132668c8091982 0x237c5108cd38bf6 0xb541698cc30d56 0xf6c65f8cc699ab) (w 0x10a421884190af6 0x3366300884899af 0x20a44168cd119aa 0x33464188cc119ae))) (q (q (w 0x1d3a4cdc6011335 0x21244cd87f11572 0x288435b89431986 0x213466b88291062) (w 0x20b466885590b0a 0x10cc16a82d31982 0x26e4110499b8852 0x330604e8a311373)) (q (w 0xf6c2068ccb1059 0x187c46f82210122 0xb4c2cd87070df6 0x332e12b820705aa) (w 0x2882668c0ad198d 0x20a266ac6fb11be 0x9d43a78cc11996 0x332e12b820705aa)))) (q (q (q (w 0x10342cd8cd51059 0xb541698cd107b6 0x250c518874e99ab 0x3354414859b0dfa) (w 0x95c6658923109a 0x2124214843105aa 0x2d3e5a7822c9997 0x29466ac0ab059d)) (q (w 0x173c2e98603169e 0xcfc66587f10522 0x2d3e42484290866 0x275616882d513a9) (w 0x95c4ea809d0e9d 0x15fc2c088290fe2 0x330a4eac849169e 0x16ac4264b4f93a6))) (q (q (w 0x1bf4420869f0bfa 0xb5c16a859b1972 0x75a665c20704ae 0x209441c882d0822) (w 0x213426784b7152a 0x1aac42088df0bfa 0x20a441a8cc31972 0xb4c66587f10b06)) (q (w 0x2c8416641d78ab2 0x2964115884d0a16 0x1744f2819517be 0x242410184cf104a) (w 0x1aac12c80b91082 0x20d46618b4f1972 0x20f43ce85831052 0x20e2590c5590b7e)))))) (q (q (q (q (q (w 0x17a428c8ccb896e 0x210434f85ab109a 0xb542cd8cb90dfa 0x95c66bc83505ae) (w 0x75c59087f1040e 0x333c37d41d78ab2 0xf6c206859b105a 0x95c5a7882919a2)) (q (w 0x27540eb82d505a6 0x10cc218842f0852 0x10ce267882483af 0x2c8641a8925082e) (w 0x50c0d980f7059d 0x27cc0ca89e502be 0x12dc412883900ba 0x96405c8203099e))) (q (q (w 0x21045908829169e 0x20f43ce88351972 0x1fc4218842913aa 0x30441940f783ae) (w 0x275637d859a83af 0x133c41a4b218de2 0x211407b88309973 0x244207bc8091336)) (q (w 0x12a2488c2d505a6 0x1634291899b860a 0x1f4c2688834999f 0x163428c85e899b7) (w 0x2ed62c98bb499bb 0x337e48889270bb5 0x338600c800f059d 0x882671ccdf0ee5)))) (q (q (q (w 0xa2c1184ce5813a 0x20c22a80fd0b02 0x95c2cd44558116 0x176c4a186fd19cf) (w 0x1fc2674c829086e 0x250c37e845519ce 0x115641484370bb6 0x336a07fc26d01fd)) (q (w 0x3fe07f822d0286 0xb3c67487f10156 0x13443e9445588aa 0x334407f82ce8bb7) (w 0x9b613680fc81ff 0x160c07f808b0462 0x75c416408b99a2 0x10dc16a840d1062))) (q (q (w 0x11b4482884c81ff 0x1c144a8848908b6 0x119c4a64ce98b36 0x20c46748ceb905a) (w 0x10dc16a82d301fe 0x95c043808d0ee6 0x115404580fb0fe2 0x100a07fc80901ee)) (q (w 0x333441644558b26 0x1bec46f840d19d3 0x33be221874e99db 0x30de4148c371062) (w 0x33b637e894319da 0x333637d88df1999 0x33c6075808701f5 0x1f4c679c05d01d5))))) (q (q (q (q (w 0x20d416784d1010e 0xf6465c882505de 0x33c2676cced19a2 0x164c4ac4cf180ba) (w 0x250c6768c3692b3 0x166c07f88090dfa 0x33560418cd481ff 0x33b63b9844119bd)) (q (w 0x33c4208882d1062 0x20d404588290866 0x50c167408b99aa 0x10ce118822d0422) (w 0x22c42485810522 0x2e412b87f119aa 0x3dc40480ff04b2 0x3fe184832e8117))) (q (q (w 0x1732611cc211845 0x1e7c35e4cd58526 0x1aac46f8a948f3f 0xb4c20983c5105a) (w 0x1bc267ac2d105aa 0x33de16b82d50b52 0x169a67cc0f701f5 0xe042014cfb8832)) (q (w 0x180467d4cfd8802 0x34061b2845319ff 0x340e16a82d307d1 0x34162c4840b0801) (w 0x18042e78d010b99 0x19741104d018af2 0x100c1c084809a0f 0x18046494d098802)))) (q (q (q (w 0x311a685c5631927 0x31ba686c6010af2 0x342c6804d0f8832 0x342e2c3859c9a03) (w 0x211407b826d1a01 0xd841ee426d8116 0x2f1c1ed4d0187b6 0x2f1c04680fa978f)) (q (w 0x33462bd8cd10832 0x3342688c30f0ba9 0x9b4045884501ee 0x344e209890499a3) (w 0x2d346634d1588f6 0x1fc413a857d0462 0x1c5410282070b8a 0x330c35589cb0de2))) (q (q (w 0x16ac22082d705aa 0x33e2663cd15109a 0x20c44048cc7010e 0x9b44248cd11052) (w 0x3ea043c08b108a 0x9bc6554cc78782 0x21c07b8cc69957 0x2346894087905a)) (q (w 0x32ae1388caa811b 0x32aa2cec5fb0b39 0x31140464cab8b12 0x23844268cab0202) (w 0x1aac484882d0ee6 0x20a442488311986 0x12042098b2a811b 0x8c2046c82d011a)))))))) (q (q (q (q (q (q (q (w 0x21c04641018afa 0x22c42280f71012 0x20d2043c26d19a2 0x33b4043408b8972) (w 0x20244188cd11052 0x17b2043c26d1092 0x155a046c27104de 0x16ac16b82d5040e)) (q (w 0xff4025840081ef 0x9be21780fa84db 0x51a138c3630a0d 0xc441ff4363834a) (w 0xee4205826c8623 0x157c2d14c458b12 0x32ae2c4841304da 0x3ea31dc63b0cd5))) (q (q (w 0x21c655842f0022 0x5ac1c3852a9957 0x520b5c4af0952 0x100c1ff837d077e) (w 0x1624207833106b6 0x100a663c0410092 0x23407c4cd18092 0x161c04380110bf6)) (q (w 0x28ec4938cc2811b 0x15ec2bc88291092 0x116c2ce80f985a6 0x32ac4168831011a) (w 0x3e42d1408d8b0e 0x2134418858708ca 0x212455d88308b3b 0x15ec2bc87f11052)))) (q (q (q (w 0x2342ce4ced8afa 0x33b2046ccab105a 0x20b424f843505a6 0x146426588408b3b) (w 0x33b62ae85a5106a 0x106c4128cf98b3e 0x16762ce884d0b0e 0x2104689c4cb1069)) (q (w 0x234655859d0c0a 0x167420d88248b3b 0x14a42f6408d811a 0x22c41245298bd2) (w 0x167604688391586 0x119454b85ab19b1 0x21345108a0d1a2b 0xb4c30288410bf6))) (q (q (w 0x33241f64a0d85aa 0xb4c68a871f1416 0x1672664c46505aa 0x23441c8831141a) (w 0x64a046ccab105a 0x24dc414459d80a2 0x2836666859a926f 0x2592655c46d0ee5)) (q (w 0xee420489658afe 0x32ee65d859a9a2b 0xffa68bc551047e 0xc2c208826f84de) (w 0x33c00884d5104a 0x44185826e9a33 0x81c12b8b2084df 0x9ba590c2d705aa))))) (q (q (q (q (w 0x250c61b426f819e 0x32e44124c378dfa 0x9be206826f1a37 0x59441c84b71069) (w 0x1f4c02882030326 0x30dc68ec59b04b2 0x21c1378d191082 0x21e404808d108a)) (q (w 0x20b43b98cef19bd 0x10c421483da84df 0x160c68d841719e2 0x95c05c87f1015e) (w 0x237c37d859b04b2 0x9bc41487731222 0x2344228087105a 0x18ec11f40879012))) (q (q (w 0x2bc49b408d8232 0x81c11041198122 0x21e043883084df 0x29410883c1011d) (w 0xef41ed44318196 0x20f400a8ce08c77 0xc4606783109223 0x24de1be837f0bdd)) (q (w 0x30de2c983090961 0x20e2670c57d0b41 0x20942cf8587097e 0x119c3b94cef9586) (w 0x33bc563882d01f2 0x344c4124cef9062 0x330c414841519e3 0xb4c1f286b71286)))) (q (q (q (w 0x2134418846505aa 0x33bc30088490bf6 0x161c66488389a33 0x119407c8d190b46) (w 0x33bc41885fb109a 0x3dc6694cc99012 0x15f466187f11396 0x202452285a31052)) (q (w 0x20b42c48cef1062 0x20b4678840f1992 0xf044ac40f79992 0x306466384ae9987) (w 0x177a663c3090b12 0x3dc66c4935926a 0x181456140f799de 0x334e07b88411993))) (q (q (w 0x336607b8c531081 0x33b4045c08b1071 0x167c07c8465109a 0x20b43028cd3104a) (w 0x20c407b88410826 0x161c04540f799b2 0x22e669882501ee 0x19ea07bc3a50a95)) (q (w 0x105c60940f98c4e 0x3366264884499a7 0x33be41a8ced8116 0x22c42283031a35) (w 0x22c267884499e3 0xcc402e85da9a33 0x33c468c8825074a 0x20d404588451082)))))) (q (q (q (q (q (w 0x113c488840d19de 0xc1419845db88a2 0x211450688089223 0x176c4168a0d8116) (w 0x7dc0ae81928bb7 0x4fc02881b319df 0x8c41168433041e 0x1f4c3f880af0522)) (q (w 0x1e742ed825904ae 0x20240458845107a 0x33c21945db8afe 0xcaa678c29101d6) (w 0x33c1ff805306fa 0x33c06582ce9a3f 0x23c18582ce9a43 0x348e0438d210806))) (q (q (w 0x349604584b71089 0x81c22d85fd19ad 0x349441c858d0b52 0x16ac42684c91082) (w 0x202404588451642 0x254421b88310912 0x22c422859b0e0a 0x20c2590c5db1092)) (q (w 0x2c8441a4cd78912 0x34844b582ce9643 0x1cb41cf8825122a 0x21c1dc8431091e) (w 0x254466b845b1062 0x22c422859b0e0a 0x335e1de86168e5b 0x1bec46f872d19d1)))) (q (q (q (w 0x202404588450b36 0x1cb420b8d1a8e5b 0x211421b8b210fe2 0x15c167472d8116) (w 0x3044164b2180a2 0x2bc075840d0ee6 0x211440482570fe2 0x2c82674c0b50116)) (q (w 0x21c05a8ce919ae 0x1fc405782590fa6 0x22c422880904ae 0x1b24233848899af) (w 0x20b468188df0ee6 0x33a641880870862 0x50c5178cef059d 0x20f43ce82330462))) (q (q (w 0xf8c0444cef9642 0xc641fe4d03907a 0x340422b83450846 0x634517815f0aea) (w 0x2ee46628c13058a 0x103457d80cf1a42 0x33bc2b48d03105a 0x2bc2ed883d0f3a)) (q (w 0x335c6748b210b06 0x1f4c21b82570fe2 0x22c422872d04b2 0x33ac3b945db9012) (w 0x2c842ed80eb081a 0x1fc40578cd719d2 0x1cb412c82570fa6 0x211441882d505a6))))) (q (q (q (q (w 0x176e21b88090116 0x20b2396c9370a91 0x279446d8b6d19c6 0x2094229805d0846) (w 0x17dc5cb8cb906ca 0x9643e9883d0f3a 0x95c3f882910b02 0xf144a186fd0b36)) (q (w 0x20a416882d5086e 0x22c42288090bb6 0x1b2c65584889827 0xb5421b83c51286) (w 0x20c42ed882905a2 0x32da609cc13109a 0x304c22c4cab9a3a 0x337c41644598bb6))) (q (q (w 0x1bf465545db9052 0x20a416783c51286 0xb5405780a50156 0x22c422880905a2) (w 0x10c42c185da9827 0x80c27282cf0866 0x1dcc42088251072 0x20d426484cf096e)) (q (w 0x1124609822d0286 0x20c404388090e9e 0x176e424808b108a 0x174609c15f13e5) (w 0x12dc42088251072 0x28bc41a84c9099e 0x211441e879d0bb6 0x22c4228cdb0116)))) (q (q (q (w 0xbbc2b08d228bb7 0xee422c83d907b6 0x166c666882c8f3b 0x2d3c414840d196f) (w 0x20242ed87f104ae 0x22c42288311092 0x22c65c8844999b 0x34844e082ce9973)) (q (w 0x33343ce80ad014e 0x20a41dc8cb9104a 0x176c3f88257169e 0x211441888491012) (w 0x349441a479d8116 0x32dc3ce85931072 0x21142ed87f104ae 0x4622edc8090116))) (q (q (w 0x213423282d105a6 0x95c3f885db125e 0x116404588451012 0x32ac21941199062) (w 0x288446f86fb0232 0x24bc1488581109a 0x96412b87d30fe2 0x202416a82d3141a)) (q (w 0x211441885db08b2 0x15040ca41198116 0x209402e841117ce 0x4c426484cf1082) (w 0x12dc24e87d31072 0xb5c16886d909a2 0x22c4228119105a 0x2d4120443389e2))))))) (q (q (q (q (q (q (w 0x12c42b8814d12b2 0x209420883090952 0x202412b8207099e 0x20b42c9808b108a) (w 0x1dca36cc6690232 0x142c28c884d16d6 0x10cc38e88310db2 0x33b44208ccb1012)) (q (w 0x341a219c08b108a 0xf6c2e5809119ee 0x20a42bf840d0772 0x174413a874f1982) (w 0x20c416a852f1756 0x20b42ed85bf08b2 0x202412b82070232 0x32d4219808b108a))) (q (q (w 0x26a2219c08b108a 0x33c236cc0af081a 0x10c426887d31642 0x1fc42ed8581010e) (w 0x211408c882d0866 0xc2c60b474f8116 0x1d3c05582cf0ee7 0x2c8468c88250822)) (q (w 0x10c436c84d10fa6 0x20d421987f10b02 0x11640458845010e 0x21e08c882d0bb6) (w 0x1002045cc1f07fd 0x8541274119877e 0x10ce0b18190859f 0x92222cc0cd18e1)))) (q (q (q (w 0x17ec2cf45db8586 0x1e762fd8ace8e9f 0x1584130879b0726 0x169c41c87d30aba) (w 0x106c25a84cd0b46 0x14bc41a8d13104a 0x20d466c80870b16 0x202602e89f28fe3)) (q (w 0x134441287d302c6 0x21040438839099e 0x10642d0482d896e 0x332441249a98af6) (w 0x15e44ca49c18972 0x21342fc8cf8932b 0x2654424844119ea 0x20a4629841b104a))) (q (q (w 0x162c4e0883913fa 0x1fc4420882d108a 0x9223f8c835010e 0x58c12748258566) (w 0x2bc2c182329053 0x21262af8958905b 0x31e23f8c7f11061 0x20c62cb80410086)) (q (w 0x2972426c33f0901 0x2bc5d149c18b2e 0x29766528966941b 0x1b12590c8fb0481) (w 0x21c400a800f0032 0x29405586c4969f 0x100418a8c289757 0x14aa60fc59307fe))))) (q (q (q (q (w 0x7dc4b74c2983d2 0x31c62ca824a92df 0xf5601883d505e5 0x28de2218a371461) (w 0x6e2652c58d0951 0x165451341b98b26 0x14642c684b0944f 0xa74151898c9957)) (q (w 0x11042d588e8996b 0x32e62d58c2a996f 0x27c30a4cc18882 0x110453f4ccb812e) (w 0xef4054861694ff 0x130c26a88ae8153 0x11602280708c2f 0x31062c783bf1881))) (q (q (w 0x27e62d5828113f1 0x9fc10f81bd0b8d 0xfa20dec8e30cbe 0x299446f8241007a) (w 0x333606187070df6 0x251a66bc36b0601 0xebc23284410de2 0x1e843d487a5073a)) (q (w 0x49420d84130832 0x1ec24a3c5ab024e 0x3946374cd9896e 0x15f410682310b16) (w 0x47c3dc82b1051a 0x168406d8ba299b7 0x15f466d8b2d0c02 0xac461e40db8b16)))) (q (q (q (w 0x30f623684888b43 0x1efa66dc5fb165d 0x168c2cf89470c0a 0x36c3e3858b0afa) (w 0x36e3d68cdb0f96 0x1e8266dc0d10805 0x3544c84cdf8822 0x33406486a89323)) (q (w 0x36c66c87c299c7 0x28ba674c5950f6a 0x15c116819102b6 0x47c67180ab0286) (w 0x28bc1164ceb8f72 0x33ac31c87b9023e 0x4fc4fb4ced99d2 0x18e43dc811f19da))) (q (q (w 0x27de6748ceb046e 0x33b605280ab0d51 0x33ac127816113ee 0x1ed24fbc20d19d2) (w 0x105c48a4cd999b2 0x33ae26887b099d3 0x36c3e189f70f1e 0x5a4158824a81b7)) (q (w 0x1a4c37449f78b2a 0x33ae67587c299df 0x1aa24aec95d07cd 0x133c3d84cf1801e) (w 0x33de2ba823299eb 0x3c00a80190d51 0x1e8425c87b099f3 0x169c2c3841b0f6a)))))) (q (q (q (q (q (w 0x16345494d0394a2 0x80c6064d078a32 0x1ee408f8291059a 0x83c1184c0d8b02) (w 0x304c4f28ced0366 0x1ee408f805d09ca 0x33d43d04d138406 0x1e3c1488d131a33)) (q (w 0x1e5c2c0859b04b2 0x346e68187c301b6 0x340c68eccf50f85 0x964689878e9a43) (w 0x1e8460682991966 0x1c1c53282911a42 0x340c3e185811a36 0x1f0c66c80db0f2e))) (q (q (w 0x166c3e14c0d9a06 0x348626487b09a37 0x1efc6818d238f86 0xa943b44c0d981a) (w 0x63a659ccb31a07 0x348c3df4d25827e 0x303660686030c02 0x33c2693c57d188d)) (q (w 0x15f455f4cf1802a 0xebc34f4abf8b12 0x277a694c127024a 0x3043b44d2b8836) (w 0x119454b4d2d8482 0x161c3e587b50b56 0x11942ec4a978b0a 0x2942698c5ab1a5f)))) (q (q (q (w 0x251c2d14d338bf6 0x1eb460687c70afa 0x1ed425a87b0928f 0x34ca4a3c9470b0e) (w 0x251c3e58d338b0a 0x251c66487be928f 0x34a435b8a3a9a6b 0x119417c84190f4a)) (q (w 0x161c3e587b50b56 0x18142cf85a70b0a 0x1efc2be8c0d0f8e 0x1eb469a87a1128e) (w 0x240a4a3cabf0f52 0x251c68e49038882 0x34a618487a11a3b 0x11e423d835b001d))) (q (q (w 0x1b2448488d50f96 0x1e943a287ad0c12 0x1da4354805919a6 0xff406780cb08b6) (w 0x34743d0841112b2 0x36c3cb87b91a52 0x334e2c98c0d0f8e 0xffc1ad83870029)) (q (w 0x8c467680cf00a6 0x12a425781ed145e 0x157c2c987b9023e 0x334c1df85710aea) (w 0x1f0c68c83090822 0x2d42034cd3928e 0x344c6098a2e99db 0x344e3dc811f00ba))))) (q (q (w 0x166c3838a651a59 0x36c3cb81250246 0x334c3d489470f86 0x2f061de8bc09a33) (w 0x34a62fe851914b1 0x34a43e58aeb0ed1 0x344c10185830f4a 0x1ea460687c70f72)) (w 0x1e8402e89e519a6 0x346412c878f1a3a 0x251c3e180db0f2e 0x1b7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(20,103366240837765),(34,13825663119),(53,3189150858733221330172583010611119795462086660),(67,1491011),(68,70730056469169304595783816),(69,65289927291497307614396552),(70,232751467802138580158089740310),(84,959366236768223379),(88,7859128219301800099880),(92,11274756136),(95,92365352788008),(98,14462490564662384541702),(109,132506654777379),(119,314470925933343368481962795070),(123,9445818464105263603888),(124,2597141),(127,8523368657784315347080),(128,1121499673456427156),(130,2048756128993477216217928327995414),(138,309516142871316460355549650973),(140,9076798003793396162710),(157,10773348923201055662084),(158,10773348927599370608644),(163,94569275629700),(164,98967322140804),(165,98967590576260),(172,10847144907794660253702),(181,628947897750357090497287733383),(183,819750800968704134),(184,1035927981531660455),(185,1035923583082487942),(186,1035927981128999046),(187,1035927981531652230),(207,14794766160564486242338),(213,138551150149807),(219,1711436584051941421),(220,1040449725718405270),(222,126035128795205474451865645),(224,126941195826498353548787724),(233,115463853326510728799461423),(235,3579082729299630284831),(241,128452426897000134244352014),(278,103366241058964),(283,1107989974220185750),(291,77077913371529712034717864),(292,104465886920854),(296,1720444885033271358),(304,9187586565073077551201),(308,124826092160020613624643610),(310,9076798002144061571207),(311,11363464596172743024660),(312,131957301747884),(326,9335106447525834768546),(330,1148554810687914225),(331,77380661402826373730853039),(359,1107986124788383891),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(373,11953940561512800755716),(376,112163609419908),(377,116561924366468),(382,12618036870511105556559),(384,12027736546106405347334),(392,999917878962151559),(395,963883583378350214),(396,1035941177416278150),(397,1035945575865442438),(412,15053020595190753755202),(414,923326993851793540),(417,932334193106534532),(420,986377388634980484),(422,119860593524899),(429,972890232944377992),(433,102815612838020),(442,1022576860013884418400430186569),(443,1153054008510218409),(444,124825649582289029129879566),(457,1108016912255041711),(483,240188780772717486580787871764),(485,9076770979996407218326),(490,121509726691477),(492,990910679573102740),(496,9261364524272049627284),(508,126035202730825298622455890),(511,999917878962077846),(514,135802303979668),(528,126941712488478997090025498),(536,118209647952019),(537,1040432130579267720),(538,140754200461543),(554,8523368657784919343254),(556,9076770962401871954055),(559,954855486489600040),(585,1837524729771876418),(586,1884387),(593,28413151353713248679747604),(626,1040442026653720711),(638,13429788193594314358860),(639,13429734148748914294828),(640,9445881522748665798861),(643,131957301805228),(644,138554371571884),(651,13503521126143398363182),(660,633902378359595187678180262094),(661,1144046262788145326),(662,1144045712428351662),(669,5192928284428498160191071216713890),(683,1927607717301207090),(718,96768366002311),(720,1107986125593895081),(722,1148554810150936802),(723,17181909208),(744,1153060608667254972),(746,9408812373322977894598),(749,141299526451350),(759,1153061708313116862),(760,1035927976699158551),(771,14351864145614343290884),(772,1585320401457291293),(773,14499438098204019703812),(774,14647012050793696116740),(775,37782326446705681700921364),(776,14352044302795457003554),(777,14942159955973048942596),(778,15089733908562725355524),(779,131956831363145),(780,1878069772278399068),(781,38386973855493776128655380),(782,1535796199658586172),(783,3547445),(784,1121523314164293729),(785,3547409),(787,3252501),(789,81919253839900),(791,3318043),(792,9408893424920318804130),(793,3514653),(794,3547421),(795,3383583),(796,1107986125795221654),(797,9003002018649833898131),(798,3547423),(799,3252517),(801,3350821),(803,3252519),(805,3547433),(806,14499618255385133416482),(807,14352044320389790793794),(808,14610298719827390726178),(809,14499618272979467206722),(810,4612235510914549776413),(811,15089914065743839068194),(812,14942340130748496445506),(813,126035018123768025208995866),(815,3416373),(816,11400650838089163833364),(818,314474553079768619039257255965),(819,3383607),(822,1540298698834763846),(824,3252537),(825,959370086871089300),(826,3350841),(827,129661795582611912733114394),(828,14314948152665208881180),(831,3350845),(832,3187007),(837,129202415255684),(838,3252549),(840,3219781),(841,3252551),(842,277331515718200808123054522372),(843,3252585),(844,3285319),(846,1787985133870800962),(847,1878068121400131634),(848,14610298737421724516418),(849,1896082519909613618),(850,3318097),(851,3318111),(852,80273342496803),(854,14020088513048594579485),(855,1040435979809603759),(856,38388007008281438160666684),(858,1040435979809628310),(860,1098977826827509908),(861,1080981564085051433),(863,756685010740740136),(864,80273342496868),(865,900800198816596040),(866,954843394345042004),(867,1134987379439861884),(871,1080917242319282206),(872,1143994578694602878),(874,1080944183911415920),(875,963850593599782998),(876,1098999269787607221),(877,3449189),(878,819735405523927094),(880,3285357),(881,462802630415447561746729438637236268081213),(885,1035908187637710950),(887,80273342496864),(888,1860053722890649650),(889,810728206269186100),(890,1121499673590669445),(891,8634116662475879710870),(892,9335043413626075128008),(895,1697925787183448124),(896,69521204589670400959856808),(900,13422764073),(901,9002826357370625622153),(903,136905708183753),(904,1117012568181407864),(908,4686035998008270356542),(909,887309742778802308),(918,633902378027517763353822347440),(935,140204444664052),(936,1116993323036344440),(953,65289927314015301590376580),(954,80273342496798),(972,633890286592349050706877874230),(973,1040455772025577641),(974,9482747982151360766126),(975,12654745688531666354198),(990,14130485214428430483478),(1002,77380587633871627382128813),(1016,67),(1017,42540427933790804778730343865813475538),(1028,132504641413286),(1029,6641625096589356892292),(1042,140200014823574),(1043,69822882484603316866179204),(1044,9076838516396282683542),(1045,93696437038111870624899103),(1046,117110136520868),(1047,77077654900915705845399702),(1048,972895729294057607),(1049,3579082729299630088214),(1051,959359089606967336),(1053,9445881516151260635312),(1055,8052963392049551181626759792738308),(1057,65289410674555409059086468),(1059,1116972980930379896),(1060,9039945046393288728726),(1061,9002835366219214913669),(1062,139652943691981),(1063,98964167598132),(1129,12618036868861838114889),(1130,14093884498192558907423),(1131,1540282755446382614),(1132,114860497212360430753292365),(1133,1148546560659128482),(1134,1720444882952806462),(1135,3383639),(1136,14093884498192760234015),(1137,3416445),(1138,3121505),(1139,628946083402311394027480293460),(1140,4612235516962065334364),(1141,4612235513113774637133),(1142,1108016365720461478),(1143,130857387319462),(1144,1153061708313116883),(1145,131953475919924),(1146,12483518613),(1147,945879886450947030959788580886),(1148,103670074928321627548999702),(1149,1540282755446104086),(1150,11437260579666835972118),(1151,93694961032856553415680031),(1152,9445881522748330311893),(1153,12544348973408069525524),(1154,9408839395470833500310),(1155,977398774937559126),(1156,3383679),(1157,3137917),(1158,38388006895683748747452445),(1159,38388006873161902185701407),(1160,8523368653936427344008),(1161,73752444949314405024301189),(1162,7969952822025367494789),(1163,134702322122872),(1164,8006697641899207491636),(1165,136903760969800),(1166,119305065365576),(1167,119305065463880),(1168,977380080823631924),(1169,1148557009576755388),(1170,990910679573217461),(1171,2810197),(1172,227799103071384261606796066828),(1173,141303955308668),(1174,2271904730338006202848682145497134),(1175,140204712886453),(1176,2892119),(1177,3137889),(1178,4685968444013859700798),(1179,1153061706366836926),(1180,119303454752840),(1181,119303454769224),(1182,64987179143083960426365063),(1183,141295700902008),(1184,36572293687334791633207316),(1185,3416405),(1186,2892117),(1187,16711589923),(1188,1544788004811014224),(1189,11363739315200122454036),(1190,3579091739247999860806),(1191,9076838540038265970854),(1192,3514721),(1193,1932097572764876880),(1194,38388006895682650443800607),(1195,1873550777609060432),(1196,8523368657784919367830),(1197,3449173),(1198,115465033918161135642271766),(1199,7933005284632488460420),(1200,1535780805556273232),(1201,29319919527918515213860884),(1202,9335025395928628043977),(1203,9445881522748867313852),(1204,6863004042621361627236),(1205,8191327264457543041159),(1206,8121016416),(1207,1053944579265732770),(1208,977380083239551028),(1209,954868135906754644),(1210,11437233557518980341775),(1211,136905774579798),(1212,1121500773102297223),(1213,900801844728102964),(1214,136905640345652),(1215,136905573990583),(1216,1116974629257904180),(1217,1153060608666992819),(1218,139104663568468),(1219,1143996227424780340),(1220,1080945831702069300),(1221,23690420280),(1222,2150158270771006118241827568320546),(1223,139104663568436),(1224,9076766458802244755591),(1225,1153058408301519029),(1226,139104933036273),(1227,9445872513898734330044),(1228,1107986125593690175),(1229,9076870067985174880457),(1230,1153060609606779061),(1231,7748722306208515335563014614532116),(1232,9076901584935490994326),(1233,3088693),(1234,20737630264),(1235,544965795038658580),(1236,140754200477909),(1237,1148522370866495638),(1238,855784545856962695),(1239,633902378470221576485691793573),(1240,5192923329947815094563755007525026),(1241,1108020210789826710),(1242,1098981675453816980),(1243,1053947328648847525),(1244,12580949705037439189012),(1245,12580931688989460824084),(1246,119305065381960),(1247,136905708208309),(1248,8191327264458348617878),(1249,139652943691931),(1250,855784546259771542),(1251,117659959222405),(1252,3579082728199984545812),(1253,3514709),(1254,132502493888648),(1255,11342733448),(1256,3449209),(1257,22885113912),(1258,27649843256),(1259,1720444883154198590),(1260,116010759012502),(1261,77380587620360825211363496),(1262,14905446625006743552034),(1263,140204444647640),(1264,1040428282288341127),(1265,1085462629294833800),(1266,99517413531784),(1267,115465033918152339079282710),(1268,15237582613719651172374),(1269,4685909891720206073878),(1270,85838345315539249942134796),(1271,968374537145335958),(1272,3579091739247865643028),(1273,132502493905032),(1274,954810955395948567),(1275,127005875388591),(1276,14020097521897922011165),(1277,9002984003701568995476),(1278,16712122581),(1279,1711489362825265212),(1280,1116992766971650089),(1281,309512818251412942844479176724),(1282,1157562007659987028),(1283,118756382793749),(1284,9482770505089715839049),(1285,3449175),(1286,139102516601013),(1287,9445881522749001547998),(1288,529876724821038440307671826487),(1289,4612068855185597153309),(1290,1878069772278267964),(1291,4612235510914550038588),(1292,4612235510914415722556),(1293,11363464596172743024676),(1294,2150183033198643116711202311913476),(1295,1121496924677243028),(1296,12618144956902162448454),(1297,11437260579666835972134),(1298,1589840495638200382),(1299,75566866777478066511241399),(1300,3514711),(1301,12654718666383810674710),(1302,8633900483645847994530),(1303,1053946228801650850),(1304,12544222866021097578525),(1305,1080956277666422824),(1306,4612172460519632535612),(1307,3579091735399373381661),(1308,4612235505416387600413),(1309,1540282755446382662),(1310,1585329197751697481),(1311,77380144857956366622785709),(1312,1153054011731583152),(1313,14020088513050473963612),(1314,16711868629),(1315,1148555905367113890),(1316,1585329197751713809),(1317,8523364145387318870070),(1318,12544240884268099321929),(1319,193528073035868),(1320,140754200477877),(1321,3121493),(1322,1715922041267847188),(1323,140750106255527),(1324,77380550699847784580120748),(1325,1080973870121197640),(1326,77380661434358717948068013),(1327,14020088513049064480837),(1328,139654083887225),(1329,139100503318692),(1330,3547447),(1331,70730683680981960566825122),(1332,1139547611433148632),(1333,140754200223957),(1334,139654084493438),(1335,116556621946973),(1336,37783433282889047305846804),(1337,37783433354950489835978772),(1338,114860497212369227316109332),(1339,16711999701),(1340,131948912123945),(1341,12544348967910376710164),(1342,1711436584052219964),(1343,15385147560759206117436),(1344,131953610137654),(1345,77077654900917355112841366),(1346,109958746873937),(1347,1720444882952634419),(1348,4612235510914549719069),(1349,1153061708783009975),(1350,193529012559964),(1351,9224227824150620070042),(1352,4685909894469455069254),(1353,9445881522749001547966),(1354,12618144956902162473030),(1355,945861454759556125183913418787),(1356,819708464737198134),(1357,9002984002601855647837),(1358,12544348966810663755796),(1359,17613853160286055090968586459025743899),(1360,1121531010141839510),(1361,9076770979996205047831),(1362,1711436584052031539),(1363,940927521757099717952000139284),(1364,3579091736498750930966),(1365,972895730301067411),(1366,9371909852130196578344),(1367,75566940623001156706558099),(1368,3468402264857574031380),(1369,226505905651792),(1370,5192928284428498160191071216640162),(1371,139104933019879),(1372,38386973832974677473402909),(1373,314474552673922235021151223861),(1374,103915996954748),(1375,16711868597),(1376,136905708437705),(1377,17181909193),(1378,1098981675319574549),(1379,17181909207),(1380,136905574113481),(1381,1098981675722252456),(1382,1107994922022486151),(1383,1144046262788087982),(1384,2576140873485644109582156943425570),(1385,139651399532665),(1386,69521019978091384634785926),(1387,31133234447846165530722324),(1388,14093884498192089145375),(1389,14429905059),(1390,9371765743541136334889),(1391,3189150858733424164177580376735060671508693009),(1392,255046176938135870873455444041),(1393,9076838540034976899143),(1394,77380587606836832189718676),(1395,841876607301413200737071677508),(1396,1724930340168548374),(1397,4686035992510107934751),(1398,140200014921894),(1399,126457259958313),(1400,1035945576267300947),(1401,102767844923409111796326482),(1402,7859218307238809895077),(1403,77380661366797577248817318),(1404,124806717800596),(1405,118211795779765),(1406,77380661420849018577494191),(1407,25942836127355921462632720756362311845709443399697),(1408,1148548762367180966),(1409,131949516423209),(1410,16107118633),(1411,1040432131183132807),(1412,1080963973643952151),(1413,74958086852117661016039479),(1414,42540468498609103542788855944636022918),(1415,9445872497403912102053),(1416,140200014946454),(1417,9408924973760431661218),(1418,2028429149014349121198275170451460),(1419,12618036868861838041110),(1420,1139539361270186146),(1421,12544348966810663952413),(1422,73752444949314401467441285),(1423,4686035992510107918365),(1424,846844682090599971607034511382),(1425,633902378211998707192077582498),(1426,131954818097193),(1427,1135007169977704471),(1428,963869838073323654),(1429,17114800344),(1430,1121500773102297238),(1431,140754199961781),(1432,13422764062),(1433,13422764145),(1434,109963377582134),(1435,954873080286322772),(1436,116561655308372),(1437,138554572243065),(1438,131955623403604),(1439,131956831363173),(1440,109963243364404),(1441,138551887888505),(1442,77077913385045456571408520),(1443,824251100920053800),(1444,824257697989820468),(1445,9076870067985174683817),(1446,1098981675319574661),(1447,981901280825409620),(1448,131957301944485),(1449,77380587620360828701081781),(1450,9445881522749001416894),(1451,77380587606836832189718696),(1452,954832945628569655),(1453,9261373529272213880982),(1454,1585320401255964703),(1455,12544276913065118244884),(1456,572010485097603134),(1457,11437260579666835718163),(1458,136347495833641),(1459,16643924009),(1460,1585336894333083677),(1461,14093884489946423025695),(1462,9445881522747390746814),(1463,131957301944492),(1464,38386973864503724162400276),(1465,77078171589914098054824056),(1466,5192928284428571947153069450952824),(1467,9445872510600199241915),(1468,9408812373322977894601),(1469,5192928284428571947151971013066872),(1470,1040453574143418569),(1471,9076798002144061571095),(1472,93693817303195486557224967),(1473,1144034165945630846),(1474,1148557009710989502),(1475,14093884496543291498527),(1476,106692389477358200485765142),(1477,208924121587772),(1478,311992928758700115104102629406),(1479,208915598762076),(1480,9003002018100078518420),(1481,1711436584052031547),(1482,1711436584052023325),(1483,1148557009576886460),(1484,9408979022454189424813),(1485,9408979020803647135934),(1486,9076798001594171465878),(1487,9408924967160140701858),(1488,103915996545052),(1489,139100503318676),(1490,9445881516150924902576),(1491,1153061709319864501),(1492,1157525168114761782),(1493,954862636805177428),(1494,210015244607582),(1495,141295700902000),(1496,9445881516150925017278),(1497,134702322122836),(1498,1071983720075550921),(1499,9408924972110828986569),(1500,108312969494662),(1501,9335137999110632939652),(1502,1053962173398220900),(1503,968378385771700374),(1504,65289853477488417882521747),(1505,1720480069539807326),(1506,14610325770565971460142),(1507,76171329628733088586154132),(1508,77380661434358721370620077),(1509,579421832775745762476176982148),(1510,15053047628335000698926),(1511,9076883578784056795311),(1512,1148557009375109293),(1513,981902380337037398),(1514,1153024870982221999),(1515,7969961829224622252167),(1516,5172628540036412100335180708896888),(1517,1531274456948449348),(1518,15827729787694709129230),(1519,77078097884013042943230114),(1520,77078097884013043547480226),(1521,1000293939048353528887267131426),(1522,140750106263615),(1523,8523368657784785150088),(1524,9150670547930928717944),(1525,73752444949314404957192324),(1526,73752444949314404957462675),(1527,57730893922596551362256925),(1528,1144030860094988372),(1529,1144052852139499615),(1530,77380587633871627650302125),(1531,42540427933790804815610302520303665314),(1532,4686035998008270356540),(1533,4686035998008135876639),(1534,4949487365123820263231097828606100),(1535,9187577547977144311956),(1536,16106725417),(1537,1085496165540438178),(1538,1153056760309465214),(1539,134153036538019),(1540,633902378470253130821148254370),(1541,1130537659036631188),(1543,1035923583082487959),(1544,9297978721614351212598),(1545,1085494515534733448),(1546,65289816597522066474860676),(1547,7969948313477736104068),(1548,74357461319984127709347974),(1549,314466089897960452498068529174),(1550,8855410046163284967560),(1551,69823657410009289765077124),(1552,972891882211819653),(1553,7969948317326429987014),(1554,5192928284428498142170624588177614),(1555,8191327264457543311495),(1556,1144046262788145329),(1557,4686022494356415168604),(1558,1720444885033402462),(1559,77380661420849022000152751),(1560,73751153519580166237618308),(1561,1144046262788169902),(1562,12618009843415648559126),(1563,1071983719337238694),(1564,4686022487209388245054),(1565,1585320400517718047),(1566,1585336894333091871),(1567,1711498158918041660),(1568,1148538315999994054),(1569,9408947495606859612358),(1570,1121518367436087431),(1571,140754200461527),(1572,756658070088245288),(1573,126455112474664),(1574,131404995559591),(1575,3088737),(1576,207264452165724),(1577,16712081624),(1578,1585320401457192977),(1579,9002826357370625622148),(1580,12617996332616766644255),(1581,15975150612950527803412),(1582,756658069148606504),(1583,42540427918933105754469548990692835390),(1584,16711852215),(1585,4612122919274464043068),(1586,4686035998008270037021),(1587,9076798002144061571255),(1588,1715924790651093072),(1589,37783433305411993916276796),(1590,309521886228244376420044210193),(1591,139104933036248),(1592,1040435979809603750),(1593,1134999471584419880),(1594,7932856639454627004456),(1595,3579091739247999860758),(1596,9076770979995400462502),(1597,16980582616),(1598,37782510954696409709248534),(1599,140204444623064),(1600,4686035998005518393373),(1601,1035937876733272104),(1602,131952670613544),(1603,4612122919273994035229),(1604,3579082729299831414806),(1605,14093884496544566853711),(1606,109962438058024),(1607,1148557009711120574),(1608,855784546259615879),(1609,16980582646),(1610,3579091739247999885334),(1611,1157533418277470341),(1612,1121515615501860904),(1613,31133418946813199999639574),(1614,1035950523265114246),(1615,4990042280206309504225034221305990),(1616,756674562896945192),(1617,756673463385301032),(1618,1148548762367180998),(1619,1121531563521794249),(1620,10478448742390829391892),(1621,1148550411634393254),(1622,1035925232349929606),(1623,69520245214845237038596230),(1624,12544240884268099248148),(1625,1396185707231764515),(1626,21103644591356310488466181658901839906),(1627,4686036004055785652309),(1628,4686036005155297280092),(1629,20871847992),(1630,9003002018649834406021),(1631,9187469459386929922181),(1632,4686036005155297280085),(1633,8523368657784314970259),(1634,9002898420463094104198),(1635,616564870247980526487073112232),(1636,16712081609),(1637,123615801299355078483943430),(1638,113944468601473584639393799),(1639,1148544913740783817),(1640,74356907868128918665224327),(1642,9445872513900345131181),(1643,12027736547755672788998),(1644,15436029987),(1645,9076770979996205891767),(1646,9445881521099398504670),(1647,119311440609315),(1648,1153058410315055285),(1649,100615448461347),(1650,93090424327065744601137181),(1651,206716306645045),(1652,959382182841196677),(1653,16643334179),(1654,9076798001593970114583),(1655,3006791),(1656,8634058124478225989667),(1657,972888031773245588),(1658,8120770595),(1659,1098994319703179412),(1660,1053962173398220835),(1661,17181909205),(1662,9076770979996205965462),(1663,16980582613),(1664,9002984002601856114836),(1665,69823216672803),(1666,9187478466036428849302),(1667,9445881522748665946302),(1668,76775866325516698145931414),(1669,1153058410180960472),(1670,16980582615),(1671,139104933036245),(1672,9408879927867479834831),(1674,1139528917520589001),(1675,4538444011776080535574),(1677,206724829478947),(1679,65289927291497307614773383),(1680,8121098275),(1681,16643924003),(1682,815248301188522150),(1683,140754200223925),(1684,77078319244941928061862060),(1685,140204444647625),(1687,14093884496544365551703),(1688,14093884498193632993367),(1689,17114800309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c606cd210f7d 0x65206dc9470f86 0x13143c74cd380ba 0x1f0c06d8cd89a27) (w 0xa043a240db928e 0x4940488225128f 0x346606d87930242 0x13443da8a770f85)) (q (w 0x251c3c94d1d8976 0x95c3cb4d2181b6 0xbbc2bd8ce30f86 0x36c3c983d907b6) (w 0x3ac4ff8d2d882e 0x105c68c88e300ba 0x48406d8793043e 0x1e3a69ac1250cbe))) (q (q (w 0x1ec46908d351a3a 0xf6a68ec7a50f42 0x238c2bd841913fe 0x13fa4ffc65f1a32) (w 0x18a437084d5099e 0xd643d684490146 0x27fc3e185c30b8a 0x4840028001044a)) (q (w 0x238c32f87a50332 0x1e4c34f83ad1a3a 0xd66092812701b6 0x170e2558383062d) (w 0x36c3c9894706b1 0x18a64a3821e86b3 0x18143d68a970f7d 0x1eb421b88328dc3)))) (q (q (q (w 0x3ac05a8d2d0ed2 0x494314841700ba 0x153c06d87930242 0x3de28f80f6928f) (w 0x27fe2a5851919b1 0x3dc4ff83a719e1 0xeec3dc82030bfa 0x251a1ddcc0d077a)) (q (w 0x16ac3e583bb1a32 0x15ec20a89de8777 0x1f2c1dd87c3128f 0x251c67543bb8b56) (w 0x16ac3e583bb0f1e 0x16142bd874e8777 0xeec3d08cf50f86 0x6521ddc5ab0f96))) (q (q (w 0x1aa40d980570282 0x84c0b0815b12de 0x47c4d58249042a 0xcba3a7c2b30f72) (w 0xd624a3c0f70636 0xd6632f87a50776 0x166a1ddc2410f2d 0x1d124ffc3590dfa)) (q (w 0x1e4c3d687691902 0x2d144a34a9781b6 0x37c06e87a105de 0x1d3c67a80cd19c6) (w 0x80c54b87cb0bfa 0x96c12b878f0f2e 0x36c3c987b913fe 0x251e60687a507c6))))) (q (q (q (q (w 0x10644fe86e10b4d 0xd6438e89470f86 0x14642d243598f4a 0x1d142338c868dc3) (w 0x36c3c987ad0ed2 0x2742268a02928f 0x1e4c09081250502 0x251c1ac49ff81b6)) (q (w 0x1c1c30f821e86b3 0x166c4d18222928f 0x36c3c98121024a 0x1eb451887449347) (w 0x280e06d8793075e 0x18225a2c09d0e89 0x1d143d6876908ce 0x280e50189430d96))) (q (q (w 0x18045018cfb0f49 0x2c62606c3590f8e 0x303468d4cd98a42 0xa1c07c80a299c7) (w 0x6740cc80050002 0x122423387688003 0xd6450180010216 0x187c4a8821f0446)) (q (w 0x49467187070e0a 0x1eb406d87930242 0x166068d228003 0x15c06e82cf0d51) (w 0x16540b181930b3a 0x12dc3da40f98406 0x1efc3d880f90217 0x95c3c78797000a)))) (q (q (q (w 0x30343e1800104b6 0x1692000c0db0f26 0x17e428c859f0aba 0x456387a8800b) (w 0x158438041998c0a 0x29143d4419d8abe 0xb8419743598002 0x1ed424e805d0612)) (q (w 0x12d436d878f0f42 0x170438984cd0996 0x1ec43e584f30b56 0x1f1c3d685fb0882) (w 0x4842098c6f0b4e 0x43d48589024e 0xd643d281990f7e 0x4945a28222824f))) (q (q (w 0x1e9406d87930242 0x1ee467c41998afe 0x16960938d1a86b3 0xeee05a80d10775) (w 0x66432f86fd0b49 0x93c0b1810a8333 0x95c3c7879701a2 0x15843d8819904b6)) (q (w 0x1ea406d87930ab2 0x42e09387c30002 0x1ed20ccc0cb1985 0x48c1dd45a5897a) (w 0xeee00087a9024a 0x14aa3d6c1271a45 0x92418788ef0562 0x165c0b18c79049e)))))) (q (q (q (q (q (w 0x1eb43df47b181a2 0x15341bf852c8f5b 0x6cc2818a038a8a 0x1ee408f82b1055a) (w 0x9240ad8b18981b 0x3e4606cc0d059a 0x1e5c068874f0406 0x47c12d82570f1e)) (q (w 0x1ea406d87930f72 0x31e609387c30002 0x47c101874f1819 0x1eb43da8d130f72) (w 0x33aa3a7c1270f86 0x330e3c78c0d824e 0x3e63d6874f01f2 0xa646838d030f95))) (q (q (w 0x100c1c080188e9f 0x340422786a9183e 0x14402b83b907b6 0x24404e80eb0f4a) (w 0x1e3c3a2874f1282 0x47c0918593181a 0x36c3c981210f72 0x49c3e180010f52)) (q (w 0x3e43cb87ad0216 0x17426187a08e9f 0x49c3e1809101d6 0x14ea3c7c74f0f6a) (w 0x1da415287cb0b1e 0x48c3c789410532 0x1e4c09087b9023e 0x1f0c00087a901b6)))) (q (q (q (w 0x1e5c3d6810b024e 0x1d3c3da8d1301f2 0x244a07cc1270f86 0x32ec1dd410b8772) (w 0x1f0c3d68c7901f2 0x110c24740f9824e 0xeee26a87be8247 0x43d484110f42)) (q (w 0x1d3e07c81270f86 0x1d3c63c8b451345 0x1ea407c840d0f4a 0x1e4c09387c30002) (w 0x10444ac40f981b6 0x3e607c87c68e9f 0x2b45e34769952e 0x85423c804d0d52))) (q (q (w 0x93448284030ac2 0x163c15980d10492 0x43d4840d0772 0x95c4a3859a8d53) (w 0x27fc3d286a90f2e 0x48409287450502 0x36c3c981270f86 0x1da43e580f90b7e)) (q (w 0x1aa64ff874481f3 0x180c09383bb0f85 0x1aa43e343bb81f2 0x1ea420687a50776) (w 0x43d48cdf0002 0x1efc3d885a48777 0x1ea454b87c70c06 0x175c1dd80f90002))))) (q (q (q (q (w 0x32ca2d2c1270f86 0x16943cb82570cce 0x36c3c981270f86 0x16943cb825713aa) (w 0x49c3e180db0f26 0x1aa615989aa8b4b 0x15d42d287cb01a2 0x1f1a3b4c0010f52)) (q (w 0x1d143d289ff0bee 0xcf402b80eb015a 0x9241ac821502c2 0x179423c847b1356) (w 0x47c3b480d1120a 0xeec07c80010f52 0x3e2000c5a50f96 0x3e62d287cb0bee))) (q (q (w 0x36c3c982571349 0x49c3e180010f2e 0x1e5c12b8628823f 0x1e4c09281210002) (w 0x49c3e1811f01b6 0x666180f90f8e 0x124a06dc2d70d39 0xd841ea40f985ae)) (q (w 0x4862bd8bfe823f 0x341a092c3b91a09 0x2bc5d541278bea 0xd662c186d885af) (w 0x662002c58d0009 0x161c13041998822 0xeee2c38ca684c3 0x1be21eac5971321)))) (q (q (q (w 0x160c5f64493889e 0x179600b8bc08b4b 0x209a314c5f7135d 0x15645a9469d8012) (w 0x1be62bf8b7a8db3 0x2f823a2cba90f31 0x10245ec47698b1a 0x1e4e2c78c248f1f)) (q (w 0x2d5a3cbc55913b5 0xc464b47998b02 0x1e962fe8c088f43 0x2fda14bc595052d) (w 0x11c41ba47a98b02 0x1eb62fe8ab486eb 0x120a29dc5f70a75 0x12c223fc47f068a))) (q (q (w 0x1692241c4ad0aca 0x15434e44ad877a 0x16961a087688963 0x236214bc2b9052d) (w 0x119407742b98896 0xdd61c8837481df 0x305a1c8c5810f59 0x2272018c32f0062)) (q (w 0x211a34ec4c509a2 0x298a3b4c7e900aa 0x2bbc64147ad827e 0x194456880da8f63) (w 0x17640df81e104c6 0x1c845c785c104a2 0x28a4471869f0cb6 0x2ec03e88d70d6e))))))) (q (q (q (q (q (q (w 0xebc11c80870416 0x98c328407d8002 0x9442ec81bf03c2 0x238c3908b8f0b82) (w 0x30c1f486b71452 0x1894313860705f6 0x36e0008239010e 0x9440df826317c5)) (q (w 0x238c3908b8f0b82 0x1ed600086b71452 0x2eb42e081bf0ca1 0x1a7c378871d0e1a) (w 0x411d82630546 0x28408186768f73 0x1a7c5c782190672 0x177438e872111c6))) (q (q (w 0xbdc17c80f90f72 0x184c30a87b507ca 0x8e404380c30c1a 0x3d2050c00101b6) (w 0x143c32c84210206 0xa8c30886df09fe 0x9442ec81bf04c6 0x1c843178b8f0b82)) (q (w 0x28a450587b511c6 0x1f405088d70d6e 0x2bac1d78239010e 0x417182e705ca) (w 0x185407c86f080fb 0xbec17c80bb0476 0x24241f283e704a2 0x411c808711be)))) (q (q (q (w 0x171403e83c88143 0xb9c050870d0d56 0x145a03ec3af05ca 0x195c37680f909e6) (w 0x98c15181bf0aae 0x171417b82f90476 0x9442ec8bad0b82 0x242438a83e507ce)) (q (w 0xf1435589cb11be 0x1f600083af00fa 0x28604f809b0509 0x167a06dc0011629) (w 0x237c59040f58b16 0x294c54e40f98cce 0x8662a885550b8a 0x8ee1ce84f31469))) (q (q (w 0xac385805105b9 0x2052210c1290aea 0x18be12c8557941a 0x64234fc8a11779) (w 0x1b42376c05102c2 0x270a378c0cf0196 0x1ed620184010702 0x2ca3dcc4d10fd9)) (q (w 0xfa23dfc0110012 0x10f41e247c385f2 0x430a80db0672 0x2ec10582408f8f) (w 0x112c52f83c48f97 0x20b2225c8e31286 0x209e05785831862 0x15c46cc2c50329))))) (q (q (q (q (w 0x244e0578143045a 0xf7a4a3c1ed0319 0xd2416c899188ae 0xbc41ef49a3867a) (w 0x11b4233888a934b 0x1dec232878c9357 0x112448749ab9356 0x270e2248a34935f)) (q (w 0x2ccc45184cf10bd 0x268c02888d893ab 0x8cc09685750422 0xa4448980af0b06) (w 0x217426788bc91b3 0x106420b88a113b7 0x28a60ae859c93ff 0x28a44d14a5f85ba))) (q (q (w 0xa442c18a5f1453 0x244c4ff896f145e 0x2bc46c81290512 0xcfc21489a491b3) (w 0x23641de80a901fa 0x105c48980af0b06 0x268a054c0df0512 0x4a405785830842)) (q (w 0x236617889908843 0x1c9639284490e7d 0x7dc4c8c0e90325 0x1b0c30b8846934b) (w 0x106420b815d02be 0x160c05782310422 0x26960548913134a 0x26940d989db12d1)))) (q (q (q (w 0x8c41078c07082e 0x2bc054822d027e 0x23624d2c4190b06 0xd041a584e90b9a) (w 0x8c42ba856f1226 0x115a46cc583015e 0xbc41ef88d90c06 0x105c48983410696)) (q (w 0x2bc05482310aea 0x1d8a46cc9a50b06 0x180c51449db8892 0x6cc10885751226) (w 0x80c46c8231041e 0x2bc116813f134a 0x27fe0548583180e 0x6cc4ff8a571321))) (q (q (w 0x4fc4d2820311b2 0x8c4603822d041e 0x2a605785830152 0x30423982a513cd) (w 0x2646267888c91b3 0x5740c649a590aa 0x64c2ce842093ff 0x12b2210c2911226)) (q (w 0xb140c9842100ba 0xc6c60e44218152 0x25bc4ff81b29453 0x2f1c4d1834b00a2) (w 0xa2409685750422 0x8b4119828f0522 0x2a448980af0b06 0x268e16e89a293ff)))))) (q (q (q (q (q (w 0x7b40af8a591451 0x2f1c1a583450366 0x268c1de84ad0196 0x160c14882890592) (w 0x62409f81291226 0x27fc0c580eb0092 0x2ca20c4c0a9015e 0x6241188cc515f6)) (q (w 0x160c0c580eb0092 0x6264ff80a9015e 0x33c5e3834b0111 0xf7416c805101d6) (w 0x8c410880a90aea 0x2bc4ff81291226 0xb2c2ce40898b06 0x27cc28380890b9a))) (q (q (w 0x34041ee82d900a2 0x8c42b785750422 0x2a448980af0b06 0x6244ff813f0252) (w 0x2264ff81890842 0x2a61d0839f10bd 0x626242893111ad 0x153c64544218882)) (q (w 0x1bfe37f859a9227 0x24c601f804307fd 0x11be2d8846f0bb1 0xf7a2d8c69b0601) (w 0x12221efc55d0ae2 0x29a21a9c48d06a6 0x403549a38b12 0x27fe0008a9e80d7)))) (q (q (q (w 0x181a514c00115fd 0x400346078002 0x182e000860a800f 0x183230ac0010c29) (w 0x4309460d8002 0x277600089dc8c27 0x195a52fc00115bd 0x432846578002)) (q (w 0x184600086108ca3 0x67a326c0010c99 0x441f419f8002 0x2636000898c907f) (w 0x32d2534c0011719 0x46654a978002 0x2a7e211847c8003 0x221a55ac38d0a99))) (q (q (w 0x64a568c419081a 0x205a56fc05102c2 0x2bfe4bf85a30b0e 0x56258ac41310cd) (w 0x205a324c6130c92 0x1202590c815096e 0x184c4ee4b298846 0x16645688b14968b)) (q (w 0x2d4e477824e962b 0x4ee09d86130c81 0x2d5e2c285871169 0x6400780150ddd) (w 0x185419c4b7b9126 0x165c0698400971b 0x16dc2294ba98782 0x88a5d5c5cd0ba2))))) (q (q (q (q (w 0x336464742238272 0x2ef61ae832a975b 0x2f060c9802b031d 0x120c533c12b14cd) (w 0x159c068824c97b3 0x3444e04be18aea 0x884011813a9383 0x182c062413b843e)) (q (w 0x59418a84ae818b 0x1174350460b8b26 0x56c516445d88c6 0x2a9a516c249105e) (w 0x238c32f844d013a 0x20a62ca8828954f 0xbbc056841707b1 0x15ac2b9827297c7))) (q (q (w 0x22e410187e497db 0x2ffe26484d117ef 0x228218bc043062d 0x16545a54bff97fe) (w 0x1a8434983009697 0x3026068824e8d27 0x131425b89690fc9 0x1f20d8c1b1035a)) (q (w 0x301203ec5ab08ca 0x25a61a5834708fa 0x25a2602c5790b99 0xebc07788c50b0a) (w 0x21c442e8b7b1106 0xd0420c841b0826 0x3be14c834b068e 0x25a625e84c517ed)))) (q (q (q (w 0x30125fbc55f080d 0x22f2602c4e909de 0x11946604c0d92d2 0x13dc4c64c259106) (w 0x17ec2c285ea9863 0x320e053868a98f3 0x322e45084bb0fc9 0x932602c6011809)) (q (w 0x92264bc24b181e 0x303c1254cb381a2 0x209a607c20d046e 0x31e46064cb599d2) (w 0x32ee27784eb057e 0x25a445e82c51809 0x309443849699182 0x217420a840f16f6))) (q (q (w 0xd1c1a085a7097e 0x2314606850d0696 0x322c10188b91976 0x17aa4b4c2cb12d2) (w 0x18542d84c058b1a 0x30361308b7a8b63 0x13a427785790b95 0x2ffc60688bc984b)) (q (w 0xd2c1a3834109d6 0x25a64b488ad09da 0xf9a5ffcbb510b9 0x16346474c8b8176) (w 0x5be024816e991f 0x9d455e85ab0d59 0x32ee162822c8d5b 0x330e06580a701d5)))))))) (q (q (q (q (q (q (q (w 0x2d2a413c20d104d 0x8f25a5c4ed09d6 0x1bec5328909150e 0x2b46414ccb8e0e) (w 0x3366106824a9907 0x230266fc4b71141 0x15841254c25984a 0x185630a869a99c7)) (q (w 0x309621b84411849 0x33ae2d6843d0b81 0x33c62ac8569045d 0xc62668c04d19a1) (w 0x11042444cf5809a 0x31e454888c499f3 0x3bc61283af05f2 0x224c438888310ba))) (q (q (w 0x1064209841b115a 0xd1c1a084ef181a 0x151445c84ed0696 0x169c27484eb12d2) (w 0x22b425a88a081df 0x13b4275889304c2 0x3be07786051172 0xe74277c4650909)) (q (w 0x309622b83d6981b 0x29323dec8fb0f79 0x87a529c5c114a6 0x11c18c4c798272) (w 0x11a428985d8808f 0x2e462bf8b908a27 0x244e1b5891307c9 0x340e32881510c19)))) (q (q (q (w 0x13ac25e8bb51159 0x341607788bd09da 0x19160ac864d0c89 0xf62225c3af0895) (w 0x345c37f4d07805a 0x345e26788a09a27 0x3aa68cc0c30c19 0x10446794d1b815a)) (q (w 0xec1b987c69a3b 0x2884698807b004a 0x237c48483c50792 0x1b2c36489430896) (w 0x110423284850842 0x17f446088c50b56 0x151c2a2838d0c06 0x135c26884db1172))) (q (q (w 0x20f427484df09d6 0x3bc45e889312d2 0x2bac3c24421875e 0x17f440d88c1118a) (w 0x22b42a28b4b0c06 0x228426484b71172 0x22f44b484e909d6 0x108621087e501de)) (q (w 0x151c45c44df9106 0x151e42e83a909aa 0x131426d8bff1159 0x3bc45e84ed09d6) (w 0x12045d481768f0b 0x6c42fe80b30f7e 0x6544568545005e 0x104468e88b90326))))) (q (q (q (q (w 0x13ac682805d176a 0x13a41a58347035a 0x3bc45e896909da 0x21720d8c7850fca) (w 0x137c0d8834b9a2e 0x6c607788bd0786 0x5dc1a5cbb50695 0x32c3f2868b1782)) (q (w 0x220c3c280d1019e 0x6b427581b10842 0x3bc45e896909da 0x22f426888a0835b) (w 0x35c07541b181de 0x6540a58c830016 0x69c20b805d09ca 0x337c4568b4b12d2))) (q (q (w 0x1f9404480ef117a 0x151c0d688710362 0x13a41a3834109d6 0xd2c07788bd12d2) (w 0x3bc45e8cdf115a 0x335a06bc4eb09da 0xdcc61640ef8c2a 0xf920d3c47107ca)) (q (w 0x16b437f41ad99ae 0x1a0c15541b1887a 0x20545d188a68683 0xa1c0cf867c868f) (w 0xa1e02986c6833f 0xbde17382f71719 0xd2e349836b0919 0x158c2d48bc30499)))) (q (q (q (w 0xac409581b28843 0x35c126824f055a 0x137e2d98b8688e3 0x1822274c5510b81) (w 0x2af411644eb92a2 0xb8c17d82f689db 0x16441598b8485c7 0x4b4095824a85ef)) (q (w 0x16ce28c8c048a8f 0x18562c882b30bd9 0x1b1a33ec4730ef9 0x2ec5b1468b819a) (w 0x9417185b08f0b 0x1f1e06b88da85c7 0x18a20d9c0d70365 0x35c37b462981ae))) (q (q (w 0x1f9606b8a588def 0x26da40dc0d7145d 0x35c318483d81ae 0x217606b8b188c63) (w 0x2a0a146c0d70519 0x35c417487181ae 0x3e06b800e905f 0x52441c0d71361)) (q (w 0x35c00c401581ae 0x1ea606b87a88033 0x2f7a449c0d717f9 0x35c1c848a181ae) (w 0x14ee06b853a8723 0x1e92456c0d71805 0x35c58947a581ae 0x22f606b8bca9173)))))) (q (q (q (q (q (w 0x25ba460c0d7198d 0x35c69448c581ae 0x25a606b8bd891b7 0x2eb24b7c0d714cd) (w 0x35c51649b181ae 0x22fe5c788be81af 0x3163f8807b0189 0x1bca4dbc81b0459)) (q (w 0x2bb436e4a2d801e 0x19e63088678945f 0x296600780190db9 0x2252533c5211035) (w 0x250c5264a838bfa 0x299e53382cc957b 0x20ea3e1c9270f85 0x54516492789e2))) (q (q (w 0xb242f64a2d8032 0x2c6604e87609627 0x34009812b145d 0x2312517c017025a) (w 0x8b41188629041e 0x18a62c08291180e 0x1afa5a5c7a506ed 0x2d2a5b1c00f0032)) (q (w 0x16041488c070bee 0x2d2c4f285069697 0x18a45cb836501c6 0x18a62c08291125e) (w 0x2e1e2e28551043d 0x6ca4d6c0cd1359 0x3125c6c1f903fe 0xe0c2f440c5813e)))) (q (q (q (w 0x2a4c1c3847c975b 0x18c406b4bc396aa 0x2f2e1d0872a81af 0x208232dc5ad0cb5) (w 0x854414468b8d16 0x2d8e00a8b6297b3 0x6ca52cc01514b1 0x8344144bdf855a)) (q (w 0x20a42b9879a97fb 0x300e304874897ff 0x1f2c3c281d902b1 0x16041488ae482b3) (w 0x2b965c681928f0b 0x6325efc2b117bd 0x2b9a0aec15d00a2 0x84c5724c839286))) (q (q (w 0x58c5ff8829064a 0x4b441487b695cb 0x2f040a5818e998f 0x34161d2852c99bf) (w 0x1f1268bc09d0e99 0x34860948795143e 0x1e222e1c5c3095d 0x7bc5674d2388ce)) (q (w 0x2ffc41488ef0492 0x1d442384d2982c6 0x83435c84709a5b 0x34d60df86788d73) (w 0x34de10685a11035 0x2b9418bc3170325 0x2b3c1c181b303fe 0x23bc3cd85a303de))))) (q (q (q (q (w 0x93c10985730492 0x30461a4ae58b16 0x34e60fc8194986b 0x17f41018a670bdd) (w 0x34ee0eb878894cf 0x1d8a69ec051108d 0x1f0c5264d3f8886 0x3043c447c3875e)) (q (w 0x350e18680309a83 0x277a03ec44100f9 0x1443634d4581ca 0xb2c0c94d4780ae) (w 0x352e0eb87769a93 0x352a4a2c9451499 0x35363a988550886 0x20326a7c1d70f01))) (q (q (w 0x75c3bf4d4d9a9a 0x354e2ff85a69aa3 0xcb26aac5870b45 0x30a4619833b05e6) (w 0x1394186848303d2 0x6ca0f4c05502ca 0x8c4116820f027e 0x35662fd88b49aaf)) (q (w 0x64a27ac4f51861 0xe8439e480b9016 0x356e07284049863 0x2b9a6aec42308a5) (w 0xa4443088a505ca 0xa562c282949abf 0x354c4ca82911ab5 0xa4464186b69ac3)))) (q (q (q (w 0x217c45188d305ca 0xebc5618d61115e 0x1f92641c57d086a 0x2e3418b47e58a42) (w 0x2ffc10988ef0706 0xc6a5c6c1631052 0x358e197833306f6 0x170a6b2c50b0905)) (q (w 0x178c4774d6782c6 0x35a60b188290492 0x2b82566cacd05b5 0xbd430d4ae1875e) (w 0x7940bb4d6b8062 0x29a20f2c1950322 0x28dc3b14d6d83b2 0xe744a488d29adf))) (q (q (w 0x34c42998a729ae3 0x121422083af0b56 0x1aac4a189090d96 0x14ce22083af0792) (w 0x14ca539c2c31541 0x6b4242453388ca 0x2a866408762835b 0x207a4b0c9610791)) (q (w 0xe9c2a64d739a76 0x359e2c58d669aeb 0x35de06480cd0d85 0x35e640b80051045) (w 0x18726bdc1d70f0d 0x32043a9461d8502 0x35fe04e87529afb 0x3606094812b031d))))))) (q (q (q (q (q (q (w 0x64a2e1c5870b85 0x360e0b1879b064a 0x1d6a6c2caeb0eed 0x242c5214d87813a) (w 0x55e0ab8b449217 0x35ba5a2c2f51ac9 0x28c43b14d65875e 0x35be46b86b71286)) (q (w 0xb064d682c115bd 0x35ba3cfc79f11ad 0x119c25149ad875e 0x67e0dd819e8947) (w 0x80c2818bdf0599 0x362656188549adf 0x21626c5cac31019 0x2743b34d8d9586))) (q (q (w 0x250c51887529b1f 0x30423383e70d6e 0x36461d78ac30eee 0x11940608ae916d5) (w 0x28ae51583e695d3 0x2d524a2c9450909 0x2d562da85eb070e 0x26ee04e89bb1461)) (q (w 0x364e23982a50f3d 0x325e1258a57192d 0x1f1a6cac50b04c1 0x140c3184d978a06) (w 0x4143ae4d99824e 0x21643c085f1054a 0x205c23285a70836 0x18042c5858716ae)))) (q (q (q (w 0x366e20d87d6820b 0x63c5e082930295 0x28ac14c814d059a 0x362a3cfc3af0f3e) (w 0x180408284b91b22 0x1b62515cc930b16 0x28ac4b882911ac2 0x166408284b90b4e)) (q (w 0x169a082c6011926 0x41444784b9123e 0x180464985870b32 0x25c62c3889c820b) (w 0x11946418ab90ff9 0x22a43ad84bf05f2 0x169c20d858510ae 0x4143008c9312e2))) (q (q (w 0x259a082c105111a 0x152a4b8c1271b2e 0x3046c94a2b8a36 0xb340f7854a9907) (w 0xe8446388ad0f52 0x8c4243856f071a 0x2ac446f80910d92 0xa443e280c111ae)) (q (w 0xe7c0c44c9388ce 0x81c64141898182 0x3586288898c9907 0x20cc40f80b50d69) (w 0x1d8c3c4844303ae 0x11bc3494d8b8586 0x12141cc89130a6a 0x11940828d648733))))) (q (q (q (q (w 0x2424365839888df 0x1aac4a1803b11be 0x2745188ab91562 0xe662218465075e) (w 0x11be082846f112d 0x14640938d970a89 0xe844ab4ab99172 0x1cf44abc4671286)) (q (w 0x1d8c3c48a310886 0x1f1455c88c7075e 0x24fc4678897020a 0x41445885bf08de) (w 0x229426588c688df 0x3940718d6a9acb 0x324c40f8ba30122 0x110c14883c31596))) (q (q (w 0x324e39e87890ec6 0x2f7c6b5c1d7103d 0x1e244f282cd1b23 0x110c649805d0406) (w 0x1f143b18291075e 0x35aa649c861112e 0x325405a878917fa 0x11942218b670fd2)) (q (w 0x231c44b8763075e 0x1744f24bfd9926 0xd943f485071927 0xe444b388c716ce) (w 0x2ff4467858d125e 0x141e43082910f8a 0x141c44b83af1b15 0x11bc401898f1162)))) (q (q (q (w 0x134c4524507820a 0x1cf41cf8486931f 0x110c6af89430d96 0xf8c3b188971356) (w 0x22925fec31d075e 0x2ae45fe4d5f8996 0x141c6af88c70c06 0x1f14458846f1006)) (q (w 0x95c641446f820a 0x6b4000869a8a0f 0xd2a000c3af0792 0xec000843f0872) (w 0x237c4a88a2111ae 0x1bf437d87051286 0x61d784650b36 0x22320d6c9d31461))) (q (q (w 0x2e21a5c7dd09a2 0x13443d9443984b6 0x41a5443f8f22 0x1a6e23784390fe2) (w 0x1f5a5fecb051909 0x141c4094c83964a 0x135c3ee4c858efa 0x135c3b04d6b912a)) (q (w 0x28dc3a64d8b8e92 0x17406e8b8c9b27 0x36766c081630326 0x119400082571b25) (w 0xf8c6ce8c85075e 0x31c2642c2030fe2 0x231415f8d9f8426 0x273c6c981630326)))))) (q (q (q (q (q (w 0x27526d0c465075e 0x412b8da100ba 0x3686264888c8003 0x60008da3912a) (w 0x11bc34d8c850fe2 0x273c46281928d37 0x1d7451b888e990b 0xebc34d878108e6)) (q (w 0x1ee63dc88a88d37 0x232a6d2c43f1572 0x2ff26d3c7ed09ae 0x14946474da59b4a) (w 0x95c103879e991f 0x226c41180c108ce 0x360455c8d9d0f1a 0x1e7e10b83e30406))) (q (q (w 0x2c241f282f517fd 0x1aac55888df016a 0x2742218a3108ce 0x36a61d787610f0e) (w 0x1d6c6d5c467146d 0xebc6d484c90efe 0x273a3cfc79f1b46 0x36a63d189cf80ba)) (q (w 0x36926d6c5250955 0x36ac447479f8f3e 0x1a6c3cf875d0f02 0x1f3a34dc46f075e) (w 0xb8a3cfc7fd09a2 0x177c5b08ae706e6 0xec03d89431212 0x2a444f886cb0d92)))) (q (q (q (w 0xebc2328c770912 0xb3414c834b05c7 0x2b2c3cc88ad086e 0x1fc421f879f0b02) (w 0x1f3a5b0c69b08de 0x2e8a6d5c80109ae 0x27c45848daf8122 0x36c623283af18ee)) (q (w 0x1ec01d89130b61 0x288446b8485004a 0x24244a88ae70792 0x1bec382894311be) (w 0x135c05c859b0dfa 0xebc23284431b62 0x2d846d58d6b1b16 0x244e34d846f0fe2))) (q (q (w 0x11bc48982910f3d 0x75c3f749138d36 0x1d2c3fd8d9d0886 0x80c1d783e30ede) (w 0x38c6a1801a96c3 0x1d4c05580a501ca 0xb8c21b84430f0a 0x2941184d6b8786)) (q (w 0xaec0a1820f0dde 0x1742728c13032a 0xa646ce8d6b10aa 0xf8c5b08581059a) (w 0x80c2eb869b0fe2 0x36bc40e4b619226 0x1d8422181d713e2 0xd1a6b5c3af0f0e))))) (q (q (q (q (w 0x75c4f883478122 0x13243bf875b0886 0x16fc1d784651ad6 0x2d844798da31b5f) (w 0x32125b0c69b08de 0xa444b787f500ba 0x244c5b082930516 0x2f9417149138d36)) (q (w 0x223c6d784430406 0xa443ae869d0fc2 0x11bc3f889130ffe 0x1a743f049138d36) (w 0x2b125f2cda516c3 0x3040d98ab1041e 0x279460984670886 0x1742c0889b1046))) (q (q (w 0x201c3b3878d1b3a 0xf8c1018ab910ca 0x23cc3148a60958b 0x2cfc44e4629958a) (w 0x22d43ff8b4b158b 0x1fd402e81929b4b 0xa2c14888c512de 0x36a46d286290526)) (q (w 0x11bc34d891317ca 0x141c6c9888c8c53 0x80c5988d9d08e6 0x141e4ea83af07c6) (w 0x1d6c14c844305c5 0x80c3fe82cd111a 0xb8e28389d50fe2 0x1ecc4ea8ab915a5)))) (q (q (q (w 0x133c3ef889d05c6 0xc5a171c31d09b6 0x14742a5896906f6 0x25bc1018d8110ba) (w 0x1bda18bc28b0526 0x2252283cbdf0192 0x207412b82071376 0x167436a81310a0e)) (q (w 0x20044628bc1031e 0x25bc18b87c10ec2 0xa2c14983af07c6 0x1f7c171889d0522) (w 0xc7426d84d5099e 0x1d82171c46f0c52 0x180c1d78895035a 0x6b43a443178872))) (q (q (w 0x10e418b84d70fba 0xec07741ad875e 0x235c242807b0136 0x237c4a883c91442) (w 0x1bf437d87051286 0x3be2218465075e 0x369c44a84651ad5 0x1d2218bc6030bee)) (q (w 0x2e43ee859b01de 0x3bc26b831681df 0x17dc6d381ad1b56 0xb8c23787f10c06) (w 0x6b61cc875281df 0x34a2000c6030001 0x75c41987ef016a 0x1fec3a584430ede))))))))) (q (q (q (q (q (q (q (q (w 0x17dc30183af0002 0x1e344d58c588003 0x4530431787c6 0x1b02000c5f70c06) (w 0x7a405286d50992 0x7a64ea8b4d0462 0x83c1ccc96f1909 0x275402e89e503d2)) (q (w 0x1fc41e180010b02 0xb8c2fb860308de 0x6b43fa400181de 0x17442f885510ca) (w 0xa2c148896f0326 0x2b140008293058e 0x180c23787f101de 0x2752000c2e30bee))) (q (q (w 0x180c00080ef863a 0x227a000c46f05c6 0x2ba444841ad89a2 0x2ae40b188c31032) (w 0x1e0c02e84e313e6 0x132444f41e98f76 0x1f8c0f482c7916e 0x22ec45583af035a)) (q (w 0x6b6000885b020a 0x22ec0d68603058d 0xe620d6c001020a 0x133c44f41e980ba) (w 0x41400088bb035a 0x6b61d781d68003 0x1d8c1d784431a75 0x2292163c81f112e)))) (q (q (q (w 0x35bc55a42e38976 0x304365881f090e 0xebc51889ad1286 0x110c3e2878908ce) (w 0x36421ccc2030ec6 0x1f141d7880313ca 0xb343b183990886 0x218402e88970406)) (q (w 0x12d445243998f12 0xe64314c8c708df 0x41400082e30fd2 0xe6430186288733) (w 0x1ff21ccc001020a 0x28dc0eb89f1068e 0x11cc3ad888d0886 0xd1e2df83af0efe))) (q (q (w 0x18a60a681311281 0x20546428195013a 0xacc157805d0ffa 0x22a442b875b0f4a) (w 0x228c10182cd0532 0xd1e3ef8da9068e 0x12dc1a386031145 0x41cc84c5097a)) (q (w 0x207c22184a2868f 0x1e24642815b112e 0x417187e900ba 0x1f1442e88610516) (w 0xa444018763013a 0x1e42171c105068e 0x252c40a43999b52 0x32140ca815b0262))))) (q (q (q (q (w 0x4440328a288d37 0x174397885b0eee 0x18d446f82fd0d36 0x28c435986ab0c3e) (w 0x27425b83af0886 0x22b43ef888d03a2 0x2ac2088c4b7098a 0x56c23382fd9612)) (q (w 0x225464287870886 0x44442f87e700ba 0x1314145827510ba 0x1d6c1cc809d097a) (w 0x12dc26283470fe2 0xa443fe800105c6 0x417184b7068e 0xa2e25c88a48223))) (q (q (w 0x130c08281110002 0x323a000c0010222 0x41642e82930f8e 0x1b0a088c7ad17bd) (w 0xb8e00c800f002a 0xd1e45184bd1139 0x36b2137c25704dd 0x1a6e2c681b312de)) (q (w 0x350a3d6c3a51455 0x140c0d947bb80aa 0x22ae2ca8b529033 0x13a489c51b1335) (w 0x4cc10f496980a6 0x266e20689c092df 0x2f3a4d6c40d1985 0xb4406d49bb8b2a)))) (q (q (q (w 0x16c616985b081b7 0x141a4e0c5fd1571 0x11b45244507802e 0x28866038d5693cb) (w 0x287210cc44d0431 0xb4c34942d185a2 0x13d627084f485a7 0x1082349c6031add)) (q (w 0xc0ac44218ade 0x5661408aa68007 0x173250ec5871329 0x16e440c4a2b8396) (w 0x16c240cc5cf0ba2 0x145a2d8c50f0a1a 0x31ba524ccd719de 0x2743fa4aa78b16))) (q (q (w 0x363c4034ab58ea6 0x17fe2ff8d0a958b 0x2882574c4b90ff9 0x13443bf4b53851a) (w 0x1a746254bcf8eda 0x312e262888e97cb 0x1c246464c598fba 0x1fb426288b4991b)) (q (w 0x2c945198c82991f 0x1f4426888149467 0x15942b9824c964b 0x22a425b88b48acb) (w 0x1ff425b87fe9907 0x25b64b6888e9987 0x15324f1c05d13c5 0x12841f24a4f949e)))))) (q (q (q (q (q (w 0x304c2c08b529a53 0x2ddc0d94b5380ba 0x1eda5bbc581051a 0x216269dc7b3096e) (w 0x22726a1c4cf096e 0x350e6a188570986 0x4bc3e685191601 0x133c6d44b018256)) (q (w 0x3c16f4d578f66 0xd1a6b5c0150032 0x84c34d4347967e 0x58c3188c710ae6) (w 0x200425e87fe8d37 0x364602e885e9adf 0x364e42f84bd10b1 0x36763e784d30ff9))) (q (q (w 0x2d8a6d2c5b70b95 0x2d526d3c44f08a2 0x4144914dab8566 0x16d43ea89009b5b) (w 0x4ac12747d58afe 0x331c5724daf825a 0x2b960b1849f1ad2 0x12e6b3804b0f35)) (q (w 0x331e22784510e21 0x29620f3c1e70365 0x1c4252cc44f08a2 0x25962b685b712ca) (w 0x359e10186930a99 0x36c616f82db0f35 0x36ce13b827d13b9 0xa64259857318e1)))) (q (q (q (w 0x257446e82f50a16 0x237c48483e707d6 0xf41f54db58b2a 0x36d201ec0c30482) (w 0x2f126dbc169016a 0xfac4ae883f06e6 0xf9c0f088dc907f 0x3d241fc83f12ba)) (q (w 0x133442b495d95ca 0x20fa572cc0110be 0x11f241fc8df1212 0x28a5e2c33b067e) (w 0x18963f886070c4a 0xf921dbc3b71915 0x3245ec43e595c6 0x12cc1c5804e95c7))) (q (q (w 0xf942ef43138626 0x2b4377438b91ba 0x15c69e43e5814e 0x2e060618b8097b3) (w 0x2f32645c2571025 0x2f7c37b4bcd8cae 0x21746db86f69a7b 0x31e26dbc2bd0526)) (q (w 0x334c3f44db9840e 0x1644159853a9b77 0x36fe05383da9b7b 0x324642e82bd1921) (w 0x32d26d5c5911b55 0x8d265ac5670ad2 0x29c36a4235828e 0x370e0a980f89b83))))) (q (q (q (q (w 0x19124b8c10512e1 0x12941f54dc58542 0x95c32e88df01f2 0x371e2278922894b) (w 0x365e5cb8d970599 0x65449b83270751 0x4c42a5856707ba 0x87c290853b0122)) (q (w 0x9d442e82bd04de 0x14042bf82031b2e 0x2f94193c257040e 0x129623380c1094a) (w 0x129429dc4b70efd 0xe242ce8070894b 0x14840a685ef03e6 0x197442e82bd01f2))) (q (q (w 0x15fc10183271b2e 0x1e042338b6104ae 0xc9e11c84a50be2 0x4ac0948203031d) (w 0xc9e193843f0713 0x10fe13a809104dd 0x12965e189b11b8d 0x113c2e4872d08f9)) (q (w 0x38c69c459d8bde 0x167465e83db0296 0x21744d885210ace 0x80c6cb82bd0526) (w 0x13143e8459d8afe 0xf8c5178dbd0b3a 0x12922e4c2170afe 0x205c3db85910566)))) (q (q (q (w 0xc9c2bf83e30b92 0x175c5808970864f 0x159c2ba824a894b 0x17c61d28d668b93) (w 0x350a396c0c11b85 0xe7c42c4937882e 0x105c4ea47398e72 0x24de2bf8937094a)) (q (w 0x330a5b0c4c310c9 0x359e2bf84a50522 0x51c27684c70f9d 0x15a413980fb0016) (w 0x80c0fd88ad1786 0xf8c2df8d970f8e 0x365e5cb85030b6a 0x4a40d484ed0f29))) (q (q (w 0x2f0c20287fe89db 0x16fc27687c71b2e 0x2e5c28183e3094a 0x365e202892089db) (w 0x2e5c2818b4b0469 0x8d6096800d0f2a 0x2f0c00084ed1b2d 0x2e5c28182350f8e)) (q (w 0x248c22783d107c6 0x1f3a1e8c57f1ace 0xf8c3fe84d10b3a 0x13b45a5879689db) (w 0x248c22787c71786 0xf8c6b38b970a06 0x134405844ed8afe 0x1e543d982351696))))))) (q (q (q (q (q (q (w 0x359c2bf84ed0026 0x4fc117423587a2 0x6840d282ba87a3 0xa4c3e389b089db) (w 0x26c612a80b88b3b 0x169a5e1c4191aa5 0x16544894415882a 0x206642e88189acf)) (q (w 0x1746cbc3a50661 0x25b442a8939060a 0x2dea6dec88d099e 0x364a6e1c44f08a2) (w 0xd3416e46178c2e 0x364e47f8778869b 0x123a193c937064d 0x1dfa49bc397088e))) (q (q (w 0x1bec46f890911b2 0x8d619382349b8f 0x1e443f68ab99572 0x372e46c876c9b93) (w 0x324456a8dbf0d7d 0x2f8c1668b471b6e 0x206415881fb082e 0x10dc3e887910afe)) (q (w 0x37246e584650912 0x237c484870512a2 0x134405c859b0df6 0x296440c4ad5991a) (w 0x209e5f1882694b3 0x2ae63d98ab91151 0x702648cdc70b35 0x7d403186df09fa)))) (q (q (q (w 0x2da44c6864f0266 0x1d6c26f839504ea 0x16fc3bf8737059a 0xd4c41a889f0a5e) (w 0x324440a82b1091a 0x10dc40c81d103f6 0x11943d9857f0912 0x254437d890913a2)) (q (w 0x1f7c21c859b0e0a 0x1ef44f341339572 0x70615280c111f2 0x155c23281f58efe) (w 0x2ae409987fd0c5e 0x4ce1a58ad50fbe 0x12221a9caaf0d7d 0x13f621b84df9316))) (q (q (w 0xb3424482991449 0x4ce0998bfc8aaf 0x1892317cc490911 0x301c3ca464f876e) (w 0x11ce23981c08f7b 0x180c09948358efa 0x78428b413397fa 0x180c3f348f98bb2)) (q (w 0x2abe46e88d2944b 0x10dc2a5851d1031 0x180c2468489071a 0x320c30183269573) (w 0x2b560ad8808864f 0x1b42603c0ad1b81 0x1c6c0754c49814e 0x2243b7471b87b2))))) (q (q (q (q (w 0x237c4848aae9923 0x33ce20b8cf2955f 0xdda05dc0bb1a31 0x44614881110c06) (w 0x127c2fb8235068d 0x201c19388ca9a33 0x330a193c4bd093e 0x36de24f81c104ae)) (q (w 0x1dfa6e0c49f1641 0xc9c25b8dc11b6e 0x34641934db79a32 0x8d2193cdb708ca) (w 0x8d62fb857f094a 0x1f046d6825709f9 0x12964578801103a 0x23cc24482571315))) (q (q (w 0xd1c6d68a81086e 0x36a227ec2350afe 0x15fc25284fd09aa 0x129611a83270266) (w 0x1e1c27ec4c90efd 0x129611a84a508ce 0x1e0445a82570381 0x208a68cc8170ffe)) (q (w 0x32426d6c80719ce 0x324609988d919ce 0x29626dbc31d1669 0x203402e87ad1826) (w 0x27446d68c911b6e 0x1b2436688df1212 0x36044d58d191572 0x15fc1f182030c06)))) (q (q (q (w 0x7043c34a598266 0x200440e88cb04ae 0x70619384a514b2 0x1324479825703e9) (w 0x29640e08a611502 0x21920e0c327094a 0x26ac0e041f589aa 0x36fa0e0c3e3094a)) (q (w 0x13544064327877a 0x22409944a5903a 0x133c3ad41c18382 0x7d60fa88ca94b3) (w 0x2ae63a984d50ec1 0x1a4c2f8852d0a89 0x180c11a815b10ba 0x34ec02e89f30406))) (q (q (w 0x8d60e081331a86 0x3346d882031781 0x355c5718163171a 0x8d41f181631012) (w 0x22d211ac1330382 0x130c3fa452d96c2 0x8d41a345f18ffe 0x32141568d9e8d27)) (q (w 0x2e360b1805d16c3 0x1a4c0e0813313aa 0x10c1944133846a 0xbfc30941c18666) (w 0x4cc4b6423593ba 0xe941d3800e85ff 0xf9431d86ee8d27 0x18ee1568a8e87cb)))))) (q (q (q (q (q (w 0x2dec29e85391b49 0x5941ad83310906 0x370c5f183e5061a 0x15fc6de893900ba) (w 0x133c42a8da30696 0xbfc0998001111a 0xa345878b768267 0x58c2ca8cd8851b)) (q (w 0xf9603d862485ff 0x1bba29cc4d51129 0x12ec458453d80a2 0x1fa249cc8a50c4b) (w 0x3443a74a8f931e 0x12a451f81b28e9f 0x15ac2dd85bd1376 0x17f428c88b9180a))) (q (q (w 0x26844bf4a3f8566 0x9224d0c5970826 0x16468d4b0f99ea 0x2f062af83fc96ef) (w 0x32da642cc2105b1 0x9cc4564c9189e6 0x53c6814cd9859a 0x13fe1ab84fe9a07)) (q (w 0x44668b0b103d 0x2744dc8b1a9617 0x2c6e13683189373 0x346628182930ba1) (w 0x34ee3fb80010ff1 0x1b12671c55919c5 0x21f26abc1330002 0x1f6c4438d8189a2)))) (q (q (q (w 0x336e2cb8cda9b3f 0x2d3e5e98001169d 0x2f026d2c57107f9 0x158c5ad4bc18ab2) (w 0x100c215848096b7 0xc3c652442b87fe 0x109422b45238a46 0x10962c183d907ba)) (q (w 0x2bba4b7c27f12dd 0x15d46804aef8906 0x15d41fe4dad8ac2 0xb741fe4db78ad2) (w 0x44074dbd85b6 0xb240804dbf9022 0x25e26e0c993041a 0x264c6e082d70586))) (q (q (w 0x37c07286b892f3 0x162c2be89791b83 0x167e502859e92f3 0x167a6e1ca050b4d) (w 0x37c354459f8b16 0x21e46e1859f0ac2 0x2ade2bc8ab68b3f 0x1f626e1c0df12fd)) (q (w 0x2b3c3cd8dc7899a 0x1584130886b0726 0x175c2c58dc30aba 0x30b26e1c59f0a5e) (w 0xa6448485651b2a 0x1d544fc890d0e1a 0x11946e189790fee 0x2adc43b4d958b3e))))) (q (q (q (q (w 0x18844d94d959b2a 0x2c544d0c9a10b46 0x162c6e18d9510ce 0x314c43949b390d2) (w 0x2fbc3aa4d959366 0x181407a8561049a 0x21dc4bc87f70b16 0x365458a8465143a)) (q (w 0x26cc43988690b3e 0x22b22cfcd9501be 0x12e443549798426 0x21442cf886d1367) (w 0x16b427a4b159992 0x11245ca85c517df 0x2fbe2d78bee9b2b 0x2c5443984b510d5))) (q (q (w 0x36c22cfc59f10da 0x58c0c886ed00ae 0x15c29e4b1595c6 0x409988688a7b) (w 0x288640d8a209b63 0xc24095812f095d 0x32126e1c7ab0b26 0x664208832919a2)) (q (w 0x34ea642c3090b26 0x2b0a6e4c7f90266 0xe745544dcb8bf2 0x4b44164dcd85f2) (w 0x32742014dcf8252 0xee42cb80d11336 0x13141cc4c9d881a 0xecc1e443998986)))) (q (q (q (w 0x12ec3d94dd1812e 0x4c00680170d7e 0x1b0c08a801a9ba7 0x43e48dd3139e) (w 0x456009800d002e 0x31fc3e0823b0d81 0x110464082810da2 0x31bc3e487af0036)) (q (w 0x4c00689cf0d86 0x1b5c2098589002e 0x5c006876b022a 0x12ec360401b8026) (w 0x3400b801b0d7e 0x32043a3401b8026 0x1f3430087af0f92 0x1b1420c857b13be))) (q (q (w 0x33ec00b8013001a 0x3400b801b0d8a 0x1f0200dc76b0026 0x3400d8847097a) (w 0x1afa08ac013002e 0x4ac08a8809098a 0x5c006801b108e 0xc6420341158026)) (q (w 0x17b42f7856d0a3e 0x130c3614dd38b1e 0x3400d8847022a 0x1ef200dc013002e) (w 0x4563ca82910b02 0x1c4c4ad8cb10f65 0x1f2422681a90d5a 0x1daa356c7a70122)))))))) (q (q (q (q (q (q (q (w 0x349c3d58ad70182 0x1ab43688a2f0bf6 0x1ef4009800d002e 0x20b43d38747089a) (w 0x15f411980910f92 0x4b408a83990f8a 0x6e094801b0f2a 0x332435f84c10f81)) (q (w 0x1f1400d87a3139e 0x4c00680170732 0x4b62fd8ac28037 0xe666ab8adb0dad) (w 0x1b02356c01b0dd5 0x4c00680170996 0x1dae20683fc8e8f 0x4c00680170d59))) (q (q (w 0x1ece12b88fc8d5b 0x12bc255879d0b4d 0x4ac00d87b70b0e 0x1afa097c1a9025e) (w 0x6c3db81e909ae 0x1d1c3d181af0346 0x4c00b800d108e 0x250c4718a748347)) (q (w 0x4520d4c59b0dfa 0x106c09741af842e 0x14bc3a387a30346 0x12a40f6852a825f) (w 0x132434f41a3895e 0x1d1e2208484895f 0xca23cec5fb14d5 0x15bc12643ab8756)))) (q (q (q (w 0x18562c282b30c2a 0xb6c16c852f0755 0xcf41a1834905c6 0x12bc42343ab825e) (w 0x4bc1a1833d0692 0xcf41a482e30836 0x132c1d5812f0686 0xd2419e83430d3e)) (q (w 0x106461243ab825e 0x136446344af8af6 0x1ef605683dc8d3f 0x834588804915d9) (w 0x32406686d691fb 0x19ce0578672939f 0x29c2182c3051845 0x198411285510aaa))) (q (q (w 0x238c5528c788cc3 0x238c5c34a2f8cbe 0xa044dc465f8cbe 0x41d788d11373) (w 0x10e46798ad294e3 0x20cc4e880b50b36 0x2a24244854f0d9a 0x11241f1878d1356)) (q (w 0x2a9622088d094eb 0x10142d14b878002 0x33ea612c4190af6 0x30966128c798592) (w 0x261e4038879130e 0x6840e181cb1405 0x261e4c388ce9407 0x5222b3c56713f9))))) (q (q (q (q (w 0x159c1ee4149842e 0x15ec0a480ad0066 0x37322b3c8cf0832 0xa043b34dd588ce) (w 0x52a6ebc091044a 0x1240bb8dd98342 0x33ec52289c71a92 0x31842bd84191aaa)) (q (w 0x11244a986629a93 0x291449f89ab1bae 0x1d041d088cf19f6 0x81c6a480eb0ece) (w 0x85c0988c611046 0x233c2b3889b0832 0x181467d49539196 0x254e46789531a93))) (q (q (w 0x26ac1cf80c11935 0x1d04432882312ee 0x17463089fd148a 0x355445a878d12a6) (w 0x159c44d857b0832 0x159e43c8987119e 0x254e23882130365 0x164c254838707f9)) (q (w 0x261e3dc856692ef 0xcec19f84810801 0x34745f582f10ab2 0xcc37880330772) (w 0xc546244c9b881a 0xf4c1dc85930806 0x261c64d80331906 0xcc37888790ace)))) (q (q (q (w 0x108c04083de87a7 0x62c5c186d1129e 0xe941d3802b007e 0xc245be8329065e) (w 0x320c20485930372 0x261c1e98ad314c2 0x340a01fc56710f2 0xdb41d143d384f2)) (q (w 0x1b4a1b6c48f0912 0x1224048855118b6 0xa042248a751512 0x119c09988d10ece) (w 0x224403889b0262 0x222c2b388790f1a 0x1ef201fc987007e 0x1744e643a385de))) (q (q (w 0x159e20789a287bf 0xbe017808505b5 0x110415c898b091d 0x14162828d74810b) (w 0x115a378c0cb0805 0x2fe23dec33b068a 0xc0c007494f88ca 0xdfc18248bd917a)) (q (w 0xc1625481a30676 0x108c1be835d1459 0x112431583da930f 0x23524d1c3c3086e) (w 0x1bca485c5ab1216 0x242a516c0cf0196 0x2e242454a6188da 0x2e0e18d8bbc94eb)))))) (q (q (q (q (q (w 0x2ef64be8601188d 0x2ef469d4bf9900a 0x31ea5dec8050786 0x2ef440285991232) (w 0x12fc5e188009233 0x34ec48c8a770ffe 0x1fe248cc80507c6 0x355248cc91917f2)) (q (w 0x15743704bbd8826 0x1b2c5274bc39a16 0xf14529894309e2 0x1fe2527c2e50b56) (w 0x1fdc52783af0826 0x80c21a857b0ffa 0x246422486050b4e 0x293c57487fe949f))) (q (q (w 0x1ff2527c74b0ff6 0x290c3fe4ae98996 0x20025fcc6cb11c6 0x293e4018a4f15d2) (w 0x200400284b90ffd 0x293c40387fd15d2 0x11b46604a4f9006 0x311e224874a95d3)) (q (w 0xeea527ca4f1b39 0x2f8c3fb48499092 0x11b448584370882 0x28b4068876f0fde) (w 0x212425a87fe9217 0x106c48c87fd1216 0x1ff63fa8cc91002 0x11241d08bf90915)))) (q (q (q (w 0x24642d5874b0e52 0x20043fe87f908ca 0x27c2394c7f51992 0x1fea3fec441075e) (w 0x1ca64018a4f0e52 0x17ec5278ac30fe9 0x1ca64018729100e 0x31aa424c5a9142d)) (q (w 0x824681490b8882 0x25e64bc82cc949f 0x161c130855d0b45 0x31260d08cde97f3) (w 0x5e462dc79f0e51 0x2f9e02e8be698d7 0x2f9c4c38be31459 0x330c3cf8b7d12b2))) (q (q (w 0x261e20683b91682 0x319a3b5c3b90ed5 0x2f9e2088a2d8b2e 0x115a633c5fd19b9) (w 0x340c1204c9b86ba 0x1daa66fc5550766 0x23c42ea4d0b8b26 0xff21bdc37f06f6)) (q (w 0xdfe2c4840b0772 0x122a69dc1c30d35 0x2ee44e64d758742 0x104402e8199065e) (w 0x24644018dc90612 0x23cc3cf84b10b7e 0x16fc48c88031986 0x367601282d08f3f))))) (q (q (q (q (w 0x174e2e982c90b95 0x9a26ebcbb9065d 0x29c37942098412 0x1bce19d884c84d3) (w 0x1212426c8f90bb9 0x1ca247cc469071e 0x110c0d64ddb8be2 0xc7420889210ff2)) (q (w 0x17f46b74ddb9bb6 0x237c48488d9100e 0x1ca423384890d92 0x37744c387f89bbb) (w 0x1e7c40284490e52 0x1dbc6ed80eb0166 0x5940b087ef0ff6 0x44004804900a2))) (q (q (w 0x1ca40b285f10e96 0x34744c380b29bb7 0x59400480110be2 0x35ba024c7290092) (w 0x9d4122829906ee 0x153c3698a1714ca 0x112441984890aaa 0x372423380c1100a)) (q (w 0x5940a680490ff2 0x1fec39481610fde 0x1263a5876f1bb6 0x2ce02880091015) (w 0x163c45040498092 0x17c42ce8bc88be3 0x11523a5c6030b1e 0x34c1274455862a)))) (q (q (q (w 0x2c725e4c597042a 0x2b46834b1d815a 0x35be54689049a0f 0xb6a4c3c9870e51) (w 0xdfc62281250102 0x49637982f08103 0x2ec21bfc5bb0a51 0x17d428045298bfa)) (q (w 0x32fc04081208a03 0x30ea040c3b90816 0xfcc2f94121871e 0x2b441ed438f87de) (w 0xfce0f7852a87df 0x14ae02e8309182d 0x10440cc83091bad 0x33406486c49763))) (q (q (w 0x311625b886a9877 0x71613581c503cd 0x29442ae80b30b85 0x106c2098587086a) (w 0x79e1d586d48167 0x2c1a135c12f0f81 0x43ed43ab819a 0x27410c45c38fb2)) (q (w 0x284c3ab42199426 0x1b5643387f91112 0x1fa434fc69f10c1 0x44434a139466) (w 0x10f432d4a3390ea 0x84c41e465b8762 0x20a41248193107b 0x2dda6ebcb1500ba))))))) (q (q (q (q (q (q (w 0xb641974b77882e 0xe9c1994ddb85b6 0x58c6eb4ddd85da 0x34d61318d349baf) (w 0x175c00d8b010f6d 0x1f023dbc12f0f82 0x1f1a097c12f1602 0xc6420147b78f6e)) (q (w 0x9440f08c2c8f83 0x17fe2bc85fe9603 0x9aa6d5c5f71b55 0x3444e743898712) (w 0x17e62fc8bc2939f 0x2712017c129005d 0xa3c1e849c58562 0x4460d7811087a3))) (q (q (w 0x1bc20d7c1290519 0x17ec30a428d8782 0xdee23d837a8c2b 0x2062378c5f712e1) (w 0x164451f48198c06 0x25de187897692e3 0x34d210cc2810431 0x138c5e64a3f89c2)) (q (w 0x2f360958c849787 0xc12254c5950951 0xb5466f43058b0e 0x218c26188b285ab) (w 0x14ee29d8780990b 0x337e45984b7114d 0xab45ef88c51a49 0x34961c4816305fe)))) (q (q (q (w 0x34d669282b31905 0x20346efc4c3102d 0x232425e88b29bc3 0xf245c78d9c9bc7) (w 0x1b8c5ed4b8f878a 0xcdc21e81b119d6 0x1bf44718943075e 0x34a461641b18b36)) (q (w 0x6c424b8bda866f 0x238c4a1843d19d6 0x2e3a0d8c59b0dfa 0x13443f543f987f2) (w 0x250c1fc443d914e 0x130c3ae43f991c6 0x135446444978ea6 0x2e3e4e983c48dc7))) (q (q (w 0x1faa5edc00f03cd 0x1bfa694c86309b6 0x336c36e4d9d8882 0x329a66dc2db05ba) (w 0x2942653c5890afa 0x196c27a4de58c0a 0x1b2c51f82630206 0x143c2888c39129e)) (q (w 0x330422087fd19f2 0x21aa081c5ab196e 0x4d424e44f58002 0x13bc1cb835109ba) (w 0x1ba43298697088a 0x2f0c28b84fb0dce 0x1c544a887130db6 0x1c344848b011a62))))) (q (q (q (q (w 0x4d61da855308ca 0x92a24ec6651139 0x16ac52144dd97be 0x17f43db837689f7) (w 0x457588988a23 0x10e410c45538efa 0x32c06786ee8ca7 0x994131823e8ccb)) (q (w 0x1a5e055822c84cb 0x1b6e000813310d9 0x1952374c597102d 0x834339875d04ea) (w 0x6fc1318bc28cab 0x2fec61c81e106e6 0x11940818cc111d2 0x2532081c4410b56))) (q (q (w 0x21b4220810315e2 0x1b6c45985ab0caa 0x119410b883907c6 0x40e4478b11116a) (w 0x19563f581330fb1 0x337a41ccb1b1781 0x33244314a439a4a 0x379e239878a9637)) (q (w 0x1e2c59384431065 0x22641d78de98eca 0x28dc52188049bd7 0xebc6f5843d0eca) (w 0x226446688d108ca 0x2b7c0e180d69487 0x1f24363868b0dda 0x85435440d78472)))) (q (q (q (w 0x278c6f141c38192 0x1a2e3e48b15190a 0x50406b8ae319bd 0x1a6c66f40d78d16) (w 0xebc6f487c901ae 0x10f452188cd1132 0x106c2fc40d7919a 0x133426988c910c6)) (q (w 0x17e63f580d7114e 0x17e445984bb114d 0x134c45345f98fd6 0x1fac2698b1a8d17) (w 0x1a6e46488a701ae 0x1fac34d84cd114d 0x1bb622187648d37 0x28c2143c059050d))) (q (q (w 0x1e2c39f844312ae 0x1f2644c83af0eca 0x2a544abc321090d 0x1aac4a188df0d96) (w 0x252454a49e388ca 0x278c1e2831f0646 0x2b5a191c465075e 0x1d945938443013a)) (q (w 0x158406f88b30d52 0xa5463f800510c6 0x232406b88991b96 0x1bb419149498f92) (w 0x2344664889910c6 0x35c3e488c91292 0x218c25c88a68f93 0x18142c388b31586)))))) (q (q (q (w 0x1f2406b89191bca 0x218c26588a69233 0x12d445349499192 0x252456488b313c7) (w 0x35c4be89191192 0x22443b40d78f92 0x2ecc38547c981ae 0x34a248cc0eb01ae)) (q (w 0x84458e86c700a6 0x21dc07589190aea 0x34a248cc0d71766 0x35c43b8919082e) (w 0x309446649198f92 0x35c43b89191293 0x1f2421e89489233 0x2e923e4c0d710ee))) (q (w 0x32c36349498bfa 0x1794143497d819e 0xa1e05780eb19e6 0x2f1c02f84231261) (w 0xd6457d83b9005a 0x3ac2c189191112 0x16c287015e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,767611684168205080676144578579),(2,140204444623079),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335399),(20,103366240837765),(22,76170296588527718240534652),(23,896314743211597958),(24,7969948313477736210568),(30,846844682090599971607034609671),(31,139649050722388),(34,13825663119),(35,1035941177416278159),(36,98967389003828),(37,616563963369094323335022846103),(53,389300641935207681905832873525591345864708),(62,38388006895679902000422967),(64,9187478468785342161058),(66,940937193163787259717503000632),(67,1491011),(68,14295670953),(69,65289927291497307614396552),(70,232751467802138580158089740310),(80,95508275970799701485330437),(84,1080973868241920017),(88,7859128219301800099880),(89,9445854489054662697126),(92,11274756136),(93,14647106643980540108804),(95,92365352788008),(98,25691666153878105062809606),(107,138546787311701),(109,30225949719762040749342724),(119,16107118665),(122,140754200461495),(123,9445881516149314232496),(124,124825059254940277282226198),(127,8523368657784315347080),(128,1121499673456427156),(129,569507733105919256892602507295),(130,1148557008704086178),(133,73752444958323253546483845),(136,1139543209158287529),(138,16979877940),(140,9076798003793396162710),(143,14832672917),(144,1585320400450560031),(145,1585320400853270557),(146,1144036914321989764),(147,1148557009375518910),(150,17114800329),(151,15503483006),(153,139102516093015),(154,285109649460620137157370575221541526500172255698894906),(157,419244492735331102007930362238493387800582),(158,10773348927599370608644),(163,94569275629700),(164,92370050777141),(165,98967590576260),(171,17614360195764928077432756408097587204),(172,15385147554160190070813),(174,792729753027379335),(181,628947897750357090497287733383),(183,819750800968704151),(184,1035927981531660455),(185,1035923583082487942),(186,1035927981128999046),(187,1035927981531652230),(196,1967626492090101650065965082468369),(204,127008023060627),(206,9039940542793661210792),(207,37480611392548597034950684),(209,76775866424604137023455430),(211,115465033918169381509677135),(212,37783396461462342416662548),(213,138551150149807),(214,3579082729299831611423),(215,9445872497403442348197),(216,309521583959868959168806846520),(217,102266259734690),(219,1711436584051941421),(220,1040449725718405270),(222,126035128795205474451865645),(224,972891882211803271),(225,17114259603),(226,105016045478050),(233,115463853326510728799461423),(235,3579082729299630284831),(241,128452426897000134244352014),(242,8486322021958314688646),(243,131951194325124),(244,1040442027324833961),(250,1144046260170244217),(260,124826092160020613624684570),(268,562996686424023069),(273,93091014604860055328464916),(278,103366241058964),(282,17614360247762339142214889415664353284),(283,1107989974220185750),(285,37783101282034714921214012),(291,77077913371529712034717864),(292,104465886920854),(296,1720444885033271358),(304,1121527164602957921),(306,11437256077716543168534),(308,7859123705255805616180),(309,1966243),(310,9076798002144061571207),(311,11363739317949035880468),(312,131957301747884),(323,76170296588538714229227644),(325,136347495751753),(326,1108004270018969747),(330,140204444647665),(331,1153061707843035311),(348,14021056788617746849869),(352,141299526475911),(355,1116992771199787093),(359,1107986124788383891),(360,262473514794756239832910438404),(361,262474119257666047147497807878),(362,421967748977118176718304515290640926556164),(363,99515802632276),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(369,981897982156275784),(373,11953940561512800755716),(376,112163609419908),(377,116561924366468),(379,140204712902839),(382,594266229114269059038315192340),(383,1040435979809628329),(384,12027736546106405347334),(386,5152348606011160997631583155986630),(392,999917878962151559),(393,609136323133350497794323972231),(395,103372529090547124091396151),(396,1035941177416278150),(397,1035945575865442438),(401,4685909894469455093833),(403,1098999269854716051),(411,945889557857643582124173484114),(412,15053020595190753755202),(414,923326993851793540),(416,14462814841979846115358),(417,932334193106534532),(419,16108011641),(420,986377388634980484),(421,11275280480),(422,65894242622850078675615876),(425,41543364945224170678379288856768839720),(428,120960709206197),(429,972890232944377992),(433,102815612838020),(438,871611341558262914637089013776),(442,15237582624165011775561),(443,1153054008510218409),(444,124825649582289029129879566),(445,9445881502405955821775),(447,633902378211994207992644591822),(452,1384611),(453,63477573991950504935607605853692813374),(455,77078245444445487419154622),(456,9408979023553700995234),(457,1108016912255041711),(460,76471310333123285599944825),(465,9002984002601856082053),(469,127005875388551),(475,1540282755446136851),(477,1121530463137751241),(483,240188780772717486580787871764),(485,9076770979996407218326),(488,1098977826827509929),(489,170158797070203461017491916287379673071620),(490,968374537145360519),(492,990910679573102740),(495,132504641413284),(496,9261364524272049627284),(498,3099179117818564100100),(503,73752592523266991143714902),(505,1144046262788145343),(508,69288585455821222073247773835083219016),(511,999917878962077846),(514,135802303979668),(522,140754200207561),(528,14094442976435948740702),(530,76170296588540364503556244),(533,76775866316508948531298454),(536,118209647952019),(537,1040432130579267720),(538,140754200461543),(540,92367097372725),(542,138549740404857),(543,11364045611656393711669),(549,15385147574503235821645),(554,8523368657784918950023),(556,9076770962401871954055),(558,119687567288493311217205314),(559,954855486489600040),(567,136347495833703),(568,1107986125593870486),(569,572004985190408223),(575,17047478486),(577,130857387475110),(585,1139531116745236680),(586,1884387),(587,126457259958300),(590,4665268683392963970630506680410141),(593,29319845718424220560777236),(594,1080973873946501174),(596,1071983720075411639),(598,972894630923640979),(599,76171514096172176212852932),(600,1040442026922156167),(622,9076622340864987152546),(623,544988887534764088),(626,1040442026653720711),(628,1711436585126035507),(629,1932097572764819485),(630,139650796011693),(631,12987079838376689066064),(634,139102448812119),(637,14020097521898996146268),(638,8121098270),(639,13429734148748914237484),(640,1148557009375371469),(642,9445818445962918887597),(643,127005875339411),(644,138554371571884),(648,1148550408748499113),(649,14093884496543895789647),(651,13503521126143398363182),(657,1148544913740849359),(660,1148550411634589886),(661,69823436044575158973046916),(662,1144040762612105337),(665,38388006967742993730805780),(668,131949516292169),(669,15436029982),(670,92918531563616),(675,135252682399907),(681,572009935073353783),(683,633882126121462526494720639068),(690,124807321936022),(691,1139547611097391305),(718,9408979023553701060770),(719,136903426236500),(720,1107986125593895081),(722,1148550411634450594),(723,17181909208),(728,314470926228392185669124931588),(729,9445881521099398504638),(737,1139528367697362984),(740,116011228913830),(744,1153060608667254972),(745,1139548161054703836),(746,9408812373322977894598),(749,141299526451350),(754,7969952817076222886035),(759,1153061708313116862),(760,9408924967162288111778),(764,9408974477065267634261),(767,1139547611097522392),(771,1751936540138848260),(772,1585320401457291293),(773,1040455773166313607),(774,1787965337157812228),(775,37782326446705681700921364),(776,1751958533056086060),(777,1823994134176776196),(778,1148554809076801686),(779,131956832010361),(780,1878069772278399068),(781,38386973855493776128655380),(782,12581242467603137863709),(783,3547445),(784,1121523314164293729),(785,3547409),(786,1117019159478968361),(787,3252501),(788,50478740939424735659728916),(789,81919253839900),(791,12987264485961411256360),(792,1148522920622260386),(793,3514653),(794,3547421),(795,3383583),(796,1107986125795221654),(797,1126003273486491802),(798,3547423),(799,3252517),(801,3350821),(802,262474118076930293647676858374),(803,3252519),(804,252559716987521837668862312452),(805,3547433),(806,1769972931565568044),(807,6936816843473492813817582807203844),(808,1783483730447679532),(809,6198669025245988823069),(810,6198664521646495924264),(811,1842030525603495980),(812,14942340130748496445506),(813,15385147559110341468186),(815,126035128795207673676472356),(816,37782326446705681499455508),(818,118207634505824),(819,3383607),(822,1540298698834763846),(824,3252537),(825,117110606307506),(826,3350841),(827,129661795582611912733114394),(828,32038784983802034472189980),(830,69825431593047),(831,3350845),(832,3187007),(837,138546787196969),(838,3252549),(840,3219781),(841,1085487370991116421),(842,277331515718200808123054522372),(843,103366241058949),(844,3285319),(845,1134999473396310101),(846,15436029993),(847,1117024662405972009),(848,14610298737421724516418),(849,1896082519909613618),(850,3318097),(851,3318111),(852,140200014921878),(854,1884323),(855,1040435979809603759),(856,38388007008281438160666684),(858,1040435979809628310),(860,9076897063191639670932),(861,1080981564085051433),(863,756685010740740136),(864,80273342496868),(865,900800198816596040),(866,954843394345042004),(867,1134987379439861884),(871,1080917242319282206),(872,1143994578694602878),(874,76170222797047268515446834),(875,963850593599782998),(876,9445872512250808860853),(877,1139537157682937943),(878,819735405523927094),(880,1148554810352263394),(881,1135039055815188553),(884,1112515566226948150),(885,1035908187637710950),(886,1134975282328608853),(887,80273342496864),(888,9408979022454189777058),(889,17047478477),(890,1121499673590669445),(891,1040435979809554582),(892,633902378470284644474674446456),(895,4612235524108555092024),(896,69521204589670400959856808),(900,13422764073),(901,9002826357370625622153),(903,136905708183753),(904,1117012568181407864),(908,4686035998008270356542),(909,544758907138963734133501657220),(914,138544975421456),(916,12080578612),(918,1022569605757958913582919131167),(924,1035937872303890513),(930,64986478234349958526271542),(931,12987070831177568526416),(933,77078356151944722050113698),(935,1040449725517078711),(936,1116993323036344440),(948,74960817064825511073480744),(949,1108007568553976006),(953,65289927314015301590376580),(954,80273342496798),(962,1153060607593193620),(967,631424382328659081766752018552),(969,633902378470248625024578281678),(971,9445872512247319142568),(972,9445872497403912167592),(973,1040455772025577641),(974,140204444410069),(975,139101711269940),(976,141300466098309),(978,9408979020801566482594),(980,633901773896662832675353378978),(982,9445818460256972906672),(984,126457260343417),(985,11437526295343385714710),(986,76775866316508948799381654),(987,17114325164),(988,139649252049017),(989,69823436031058310629335175),(990,16913244367),(991,116560313360519),(992,4990042280206309504228332823298182),(993,31133566511758590756855830),(995,140200551743650),(996,1135006621832806487),(997,11437373169657520111635),(1002,9445881522747256512685),(1010,77380661429853468113625260),(1016,67),(1017,42540427933790804778730343865813475538),(1022,4612122919274128515092),(1028,132504641413286),(1029,810740852800422020),(1036,9335151512112028041378),(1037,103915996954786),(1042,140200014823574),(1043,8117526769666033623208),(1044,1040432131183288470),(1045,93696437038111870624899103),(1046,117110136520868),(1047,9408663734191759048854),(1048,972895729294057607),(1049,3579082729299630088214),(1050,572009935073116215),(1051,959359089606967336),(1052,4990079422638986715731360080314568),(1053,9445881516151260635312),(1054,860288146155643045),(1055,68623971425745345577507974570825662468),(1057,65289410674555409059086468),(1059,1116972980930379896),(1060,9260828528288239157308),(1061,9002835366219214913669),(1062,945896811412547764048678862926),(1063,98964167598132),(1070,139100905914530),(1080,9408663735841026490518),(1089,633901773675207329297907171490),(1097,604180633598387393466497302676),(1104,9408947495606255190178),(1109,1071983717189468310),(1110,132503634845858),(1116,1148550411634221218),(1118,8043748802220925706402),(1119,208924121587804),(1120,75264155684704446714396840),(1122,102266461036706),(1129,12618036868861838114889),(1130,14093884498192558907423),(1131,1540282755446382614),(1132,14094852773211485429791),(1133,9408974517204623425708),(1134,1720444882952806462),(1135,3383639),(1136,14093884498192760234015),(1137,3416445),(1138,3121505),(1139,628946083402311394027480293460),(1140,4612235516962065334364),(1141,4612235513113774637133),(1142,1108016365720461478),(1143,130857387319462),(1144,1153061708313116883),(1145,131953475919924),(1146,12483518613),(1147,945879886450947030959788580886),(1148,12987079838376689000521),(1149,1540282755446104086),(1150,140200014946439),(1151,93694961032856553415680031),(1152,9445881522748330311893),(1153,12544348973408069525524),(1154,9408839395470833500310),(1155,977398774937559126),(1156,3383679),(1157,37783433305411993446514748),(1158,38388006895683748747452445),(1159,38388006873161902185701407),(1160,8523368653936427344008),(1161,9076883578784056991945),(1162,7969952822025367494789),(1163,134702322122872),(1165,136903760969800),(1166,119305065365576),(1167,119305065463880),(1168,977380080823631924),(1169,1148557009576755388),(1170,990910679573217461),(1171,9445881516150924640365),(1172,227799103071384261606796066828),(1173,141303955308668),(1174,2271904730338006202848682145497134),(1175,140204712886453),(1176,999917878961578119),(1177,3137889),(1178,4685968444013859700798),(1179,1585320400316342301),(1180,136354877866025),(1181,119303454769224),(1182,64987179143083960426365063),(1183,141295700902008),(1184,36572293687334791633207316),(1185,3416405),(1186,250093207855174734044971270217),(1187,8818336396986193051784),(1188,1148550411634475184),(1189,11363739315200122454036),(1190,3579091739247999860806),(1191,4686035998008136097852),(1192,3514721),(1193,9076622338665963864214),(1194,38388006895682650443800607),(1195,12986944728738600394823),(1196,8523368657784919367830),(1197,3449173),(1198,75264635322567810335711382),(1199,7933005284632488460420),(1200,29319919527918515348176916),(1201,29319919527918515213860884),(1202,626473529124141192270933729400),(1203,9445881522748867313852),(1204,7416482921626991706247),(1205,8191327264457543041159),(1206,15436030048),(1207,93091900048575593386975273),(1208,1148550411634270370),(1209,954868135906754644),(1210,11437233557518980341775),(1211,8523413694331284504783),(1212,77380144641767090760868002),(1213,900801844728102964),(1214,1135025313731870844),(1215,136905573990583),(1216,1116974629257904180),(1217,1153060608666992819),(1218,139104663568468),(1219,118211795648564),(1220,1080945831702069300),(1221,23690420280),(1222,262470492037476332793191841836),(1223,136347495505961),(1224,8120959049),(1225,1153058408301519029),(1226,139104933036273),(1227,9445872513898734330044),(1228,1107986125593690175),(1229,122060220833975),(1230,1153060609606779061),(1231,7748722306208515335563014614532116),(1232,616568497025394334377115304033),(1233,604180029024783564174210605108),(1234,13422764128),(1235,544965795038658580),(1236,140754200477909),(1237,139652338819167),(1238,118211795378312),(1239,314474552489409743442361442333),(1240,92362802389045),(1241,116555145445449),(1242,1098981675453816980),(1243,815247201072857236),(1244,37782068178775651660480541),(1245,1085494518957400239),(1246,119305065381960),(1247,136905708208309),(1248,1148557009375518882),(1249,4612172460518827065373),(1250,100617059377302),(1251,117659959222405),(1252,3579082728199984545812),(1253,3514709),(1254,132502493888648),(1255,100615448461398),(1256,3449209),(1257,22885113912),(1258,16107765881),(1259,1720444883154198590),(1260,116010759012502),(1261,1116961435118477405),(1262,1819512527466643500),(1263,140204444647640),(1264,1040428282288341127),(1265,138546787524711),(1266,12987079847173117173777),(1267,115465033918152339079282710),(1268,15237582613719651172374),(1269,4685909891720206073878),(1270,85838345315539249942134796),(1271,968374537145335958),(1272,3579091739247865643028),(1273,132502493905032),(1274,954810955395948567),(1275,127005875388591),(1276,14020097521897922011165),(1277,9002984003701568995476),(1278,16712122581),(1279,2150128559605231334346751075393563),(1280,1116992766971650089),(1281,9445877012551230136485),(1282,1157562007659987028),(1283,118756382793749),(1284,9482770505089715839049),(1285,3449175),(1286,139102516601013),(1287,9445881522749001547998),(1288,529876724821038440307671826487),(1289,136355549610152),(1290,1878069772278267964),(1291,4612235510914550038588),(1292,4612235510914415722556),(1293,11363464596172743024676),(1294,139104932995303),(1295,1121496924677243028),(1296,9002826355171669590164),(1297,11437260579666835972134),(1298,1157564203730337832),(1299,75566866777478066511241399),(1300,3166850113202627131669033295454382120826470417),(1301,77380587633871624093409445),(1302,999917878962176183),(1303,1032479775422526773471734046761),(1304,12544222866021097578525),(1305,1139547059529613432),(1306,4612172460519632535612),(1307,3579091735399373381661),(1308,4612235505416387600413),(1309,1540282755446382662),(1310,1585329197751697481),(1311,4021673968383801278492),(1312,1153054011731583152),(1314,16711868629),(1315,1148555905367113890),(1316,2271904729128305565936462770585606),(1317,8523364145387318870070),(1318,12544240884268099321929),(1319,2150098842696874520912291057254404),(1320,140754200477877),(1321,309521886043794948981476966473),(1322,1715922041267847188),(1323,140750106255527),(1324,8120770588),(1325,1080973870121197640),(1326,77380661434358717948068013),(1327,389300641935232441916208542080267184160785),(1328,314474553079768624539298619423),(1329,139100503318692),(1330,3547447),(1331,77077913330979720920375458),(1332,38085074311364760144543774),(1333,140754200223957),(1334,139654084493438),(1335,116556621946973),(1336,628911624330407346051429580829),(1337,1157562009875046550),(1338,2576106208444534829790038315163670),(1339,16711999701),(1340,131948912123945),(1341,12544348967910376710164),(1342,1711436584052219964),(1343,15385147560759206117436),(1344,131953610137654),(1345,141304357847136),(1346,109958746873937),(1347,1720444882952634419),(1348,4612235510914549719069),(1349,1153061708783009975),(1350,193529012559964),(1351,136350717116489),(1352,4685909894469455069254),(1353,9445881522749001547966),(1354,12618144956902162473030),(1355,2576128490155799620174094440783916),(1356,819708464737198134),(1357,9002984002601855647837),(1358,12544348966810663755796),(1359,122610379309262),(1360,74958086852117661686865951),(1361,9076770979996205047831),(1362,9372080965826292457557),(1363,139104932790455),(1364,3579091736498750930966),(1365,972895730301067411),(1366,9371909852130196578344),(1367,124826276812127629019258942),(1368,3468402264857574031380),(1369,226505905651792),(1370,900818887225442325),(1371,16980582631),(1372,131954818097180),(1373,314474552673922235021151223861),(1374,15385039471619370270793),(1375,16711868597),(1376,136905708437705),(1377,17181909193),(1378,1144013269855019029),(1379,17181909207),(1380,136905574113481),(1381,1098981675722252456),(1382,74356280534697629862477956),(1383,1144046262788087982),(1384,119311306784854),(1385,139651399532665),(1386,1085478023397236905),(1387,31133234447846165530722324),(1388,14093884498192089145375),(1389,14429905059),(1390,9371765743541136334889),(1392,31133566520768538924982345),(1393,127005875314835),(1394,16107765801),(1395,841876607301413200737071677508),(1396,4686036005155297206303),(1397,4686035992510107934751),(1398,140200014921894),(1399,8781551007874012880937),(1400,1035945576267300947),(1401,102767844923409111796326482),(1402,7859218307238809895077),(1403,77380661366797577248817318),(1404,124806717800596),(1405,118211795779765),(1406,77380661420849018577494191),(1407,1121530462130192438),(1408,1720444885033271343),(1409,131949516423209),(1410,16107118633),(1411,1040432131183132807),(1412,1080963973643952151),(1413,9150404785519161172053),(1414,42540468498609103542788855944636022918),(1415,69520835587228885514117270),(1416,140200014946454),(1417,9408965512753543889085),(1418,1040432130579267746),(1419,12618036868861838041110),(1420,1080925488924762133),(1422,9002984002601855557765),(1423,4686035992510107918365),(1424,126456051998774),(1425,633902378211998707192077582498),(1426,100066833408054),(1427,1135007169977704471),(1428,139652943814862),(1429,17114800344),(1430,1121500773102297238),(1431,140754199961781),(1432,13422764062),(1433,13422764145),(1434,109963377582134),(1435,954873080286322772),(1436,116561655308372),(1437,138554572243065),(1438,131955623403604),(1439,131956831363173),(1440,109963243364404),(1441,138551887888505),(1442,127004733988935),(1443,824251100920053800),(1444,824257697989820468),(1445,1148557009375109289),(1446,1098981675319574661),(1447,9335034403677772824780),(1448,131957301944485),(1449,626470506182335285602792259732),(1450,9445881522749001294014),(1451,136905774579814),(1452,954832945628569655),(1453,1130522268155822230),(1454,1585320401255964703),(1455,12544276913065118244884),(1456,1040432130579284104),(1457,981897982156013608),(1458,136347495833641),(1459,16643924009),(1460,1585336894333083677),(1461,14093884489946423025695),(1462,9445881522747390746814),(1463,131957301944492),(1464,38386973864503724162400276),(1465,77078171589914098054824056),(1466,5192928284428571947153069450952824),(1467,117111478468741),(1468,9408812373322977894601),(1469,119860593524832),(1470,1040453574143418569),(1471,9076798002144061571095),(1472,93694961005834405560000519),(1473,38219787826193520468763713548881821830),(1474,1148557009710989502),(1475,9371513496330056687701),(1476,106692389477358200485765142),(1477,208924121587772),(1478,127007083389097),(1479,4464526443738177241144),(1480,9335043411426850447508),(1481,1711436584052031547),(1482,1711436584052023325),(1483,1148557009576886460),(1484,9408979022454189424813),(1485,9408979020803647135934),(1486,9076798001594171465878),(1487,9408924967160140701858),(1488,103915996545052),(1489,139100503318676),(1491,1153061709319864501),(1492,999917878961954963),(1493,77380587606845629893542076),(1494,77380661420849020725223623),(1495,141295700902000),(1496,8523364146485690171526),(1498,1071983720075550921),(1499,9408924972110828986569),(1500,108312969494662),(1501,9335137999110632939652),(1502,136905574113495),(1503,968378385771700374),(1504,1103503968993730758),(1505,33854018585804027250196524),(1506,14967029965),(1507,76171329628733088586154132),(1508,118209782268051),(1509,819717261098623030),(1510,8523364151436378710183),(1511,11275280414),(1512,1148557009375109293),(1513,981902380337037398),(1514,1153024870982221999),(1515,7969961829224622252167),(1516,1116985626119446648),(1517,8855419053362740609158),(1518,15827729787694709129230),(1519,105015642783906),(1520,118211661512887),(1521,120960574890117),(1522,15436415097),(1523,999917328870744247),(1524,9150670547930928717944),(1525,73752444949314404957192324),(1526,1022421581635739802),(1527,37783470270965980770877486),(1528,1144030860094988372),(1529,1144052852139499615),(1530,77380587633871627650302125),(1531,9076901588234025877654),(1532,1121527164602876001),(1533,4686035998008135876639),(1534,16107503737),(1535,1040440377856041110),(1536,16106725417),(1537,12987264485961545457704),(1538,9445881521099197178046),(1539,1080981018557595760),(1540,1108003718115508390),(1541,1130537659036631188),(1542,106390158108042179981795401),(1543,74357424264358147300638888),(1544,9297978721614351212598),(1545,1085494515534733448),(1546,65289816597522066474860676),(1547,7969948313477736104068),(1548,74357461319984127709347974),(1549,314466089897960452498068529174),(1550,8855410046163284967560),(1551,69823657410009289765077124),(1552,972891882211819653),(1553,7969948317326429987014),(1555,8191327264457543311495),(1556,1144046262788145329),(1557,4686022494356415168604),(1558,1720444885033402462),(1559,77380661420849022000152751),(1560,1116958685869645905),(1561,1144046262788169902),(1562,12618009843415648755743),(1563,1071983719337238694),(1564,4686022487209388245054),(1565,954863736451006548),(1566,1585336894333091871),(1567,1711498158918041660),(1568,1148538315999994054),(1569,9408947495606859612358),(1570,116556353560660),(1571,810716658913746996),(1572,810744701695369382),(1573,126451958153257),(1574,131404995559591),(1575,3088737),(1576,207264452165724),(1577,16712081624),(1578,1585320401457192977),(1579,9002826357370625622148),(1580,126455112474720),(1581,12080971828),(1582,756658069148606504),(1583,42540427918933105754469548990692835390),(1584,16711852215),(1585,4612122919274464043068),(1586,4686035998008270037021),(1587,1148555360108077278),(1588,1715924790651093072),(1589,12080021545),(1590,309521886228244376420044210193),(1591,139104933036248),(1592,1040435979809603750),(1593,1134999471584419880),(1594,7932856639454627004456),(1595,3579091739247999860758),(1596,16711852221),(1597,16980582616),(1598,37782510954696409709248534),(1600,4686035998005518393373),(1601,139653412798585),(1602,1135033563357347961),(1603,4612122919273994035229),(1604,3579082729299831414806),(1605,819721659077828661),(1606,13423149177),(1607,1144040760464621689),(1608,38388006967745193425223765),(1609,110513066713257),(1610,3579091739247999885334),(1611,633899657538379061644565561512),(1612,1121515615501860904),(1613,138553297944785),(1614,8486470664937690030214),(1615,4990042280206309504225034221305990),(1616,756674562896945192),(1617,756673463385301032),(1618,1148548762367180998),(1619,136903627710645),(1620,10478448742390829391892),(1621,1148550411634393254),(1622,1035925232349929606),(1623,69520245214845237038596230),(1624,12544240884268099248148),(1625,118210252169382),(1626,1112506219439235240),(1627,4686036004055785652309),(1628,4686036005155297280092),(1629,99517681926292),(1630,9003002018649834406021),(1631,9187469459386929922181),(1632,4686036005155297280085),(1633,126455917781044),(1634,9002898420463094104198),(1635,9335169515514951745656),(1636,16712081609),(1637,113945944395045975534002214),(1638,113944468601473584639393799),(1639,1148544913740783817),(1640,9076770979996205637767),(1641,110512731136164),(1642,9445872513900345131181),(1643,12027736547755672788998),(1644,633900866870027045895014727834),(1645,65289927088805083517845558),(1646,9445881521099398504670),(1647,138553901154425),(1648,1153058410315055285),(1649,134702926586022),(1650,93090424327065744601137181),(1651,206716306645045),(1652,959382182841196677),(1653,1711436585126027349),(1654,9076798001593970114583),(1655,3006791),(1656,135802303979684),(1657,959377232891134100),(1658,1035941177416278183),(1659,1098994319703179412),(1660,1585335794821480533),(1661,17181909205),(1662,9076770979996205965462),(1663,16980582613),(1664,9002984002601856114836),(1665,2150098843603716459575852614696964),(1666,76775681952659249403863214),(1667,990910679572619397),(1668,76775866325516698145931414),(1669,1040453574143418566),(1670,16980582615),(1671,139104933036245),(1672,9408879927867479834831),(1673,309521583221868576985877766166),(1674,1139528917520589001),(1675,819701865049923605),(1676,1153060609002799277),(1677,972894627567829125),(1678,968384432145875092),(1679,65289927291497307614773383),(1680,824248351939559476),(1681,1116958684795887703),(1682,127005875413161),(1683,140754200223925),(1685,140204444647625),(1686,74962477438447873818656888),(1687,14093884496544365551703),(1688,14093884498193632993367),(1689,17114800309),(1690,7047480494406002262137),(1691,9076649365212134449314),(1692,1085463728806461576),(1693,77077544220450713630974114),(1694,1040432130780577942),(1695,1116958684795871317),(1696,1116958684124471319),(1697,15436677241),(1698,140204444647573),(1699,1135000024628928636),(1700,16712081621),(1701,60449870063460758365732919),(1702,7379517332450462810184),(1703,69516998200531961523093559),(1704,3689785714489139281975),(1705,139104932995288),(1706,136905574113496),(1707,9334710100518767632471),(1708,1157562008867946598),(1709,135804250194101),(1710,122610379292876),(1711,136347495833673),(1712,21103786620225480697445307646606786604),(1713,69521204585161854402232454),(1714,136355548954697),(1715,8892371099300633583799),(1716,9482774998797564321942),(1717,124809201172684),(1718,38085074311364760010285086),(1719,871586864647869975360069967964),(1720,279805582297442758076450619465),(1721,74960115971435126881706066),(1722,12987016787982040137745),(1723,900820540922560584),(1724,9187564016281567674422),(1725,72539681684450008650891319),(1726,60450977016729465528950815),(1727,900766659550552085),(1728,117655865049129),(1729,69823804988457783896965289),(1730,60450977016723968843382839),(1731,54981286076437),(1732,140754199248968),(1733,131952670613532),(1734,1153058409240379464),(1735,1143983580289343509),(1736,1080956828496298056),(1737,767586900635487151066496557109),(1738,63140865380791356107833936900438474781),(1739,8892303534860459884680),(1740,77078356138431724748464290),(1741,1121515615501746216),(1742,37783433413500033770684472),(1743,136353804517462),(1744,8121098336),(1745,16107118688),(1746,9076820523440800456902),(1747,9335047913926496157736),(1748,11342733384),(1749,140204712779959),(1750,972894631259168916),(1751,135252212474006),(1752,139096341872727),(1753,14905446626656480772125),(1754,1022608294668062850242652594198),(1755,999917878962077875),(1756,93091014622876103441031209),(1757,9150490380853069152296),(1758,609133602681357510002217107588),(1759,1139528367697477686),(1760,1108019663315853493),(1761,127007083225174),(1762,17614339905927684190041041413173665798),(1763,954855487563407444),(1764,1139528365549494324),(1766,34155954870293305093595158),(1767,14295670947),(1768,1531274456545533971),(1769,42540468476322859470383818767812706438),(1770,34155954870289455863029782),(1771,8523301086195570983062),(1772,98967791902852),(1773,65289410579971019784634500),(1774,8892303538159263228040),(1775,1035927977974112310),(1776,1035937877672796214),(1778,136905708413109),(1779,9297731038477849919543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2568d4701d5 0x2222016c287005a 0x1a2c43142878f92 0x222457d897d05de) (w 0xb405787eb0f92 0x1034143402d8112 0x2b32016c0af005a 0xa1e10680ab014a)) (q (w 0x30840ca853f1769 0xc240f244ad83ca 0xc2c01841e5895a 0x104405580a50d8e) (w 0x21dc06b888900ba 0x32ec0ca4031805a 0xc468e897d0286 0x21dc06b888900ba))) (q (q (w 0x156c6054031805a 0x14fe2af8cf6895b 0x1f26200842f01f9 0x2332018c0311685) (w 0x22240188919957e 0xc6016887701ae 0x23da4bec20d13dd 0x246444448f7854a)) (q (w 0xb6016887701ae 0xc601680310879 0x297221ec9ab0911 0x58c5b049198526) (w 0xe3e626838e93df 0x1ca2521c3a1091d 0x156c2f447298b32 0x20e62af883894bb)))) (q (q (q (w 0x285256fc46b1319 0xc7c51d4a158a9e 0x1b244a188df078a 0xc7e1d784850d96) (w 0x1f3c5a4805713dd 0x375c5a04a3b98d6 0x1e5463587cf1476 0x289a3e7c7291006)) (q (w 0x1702513c1b3148e 0xd56222848506aa 0x9a66798b7704d1 0x1ca440187cf1985) (w 0x28b42b7838e8f9f 0x2f843548825080e 0xe3e159859701a2 0x299450588fb0489))) (q (q (w 0xa9438fc7230e3e 0x53405a876f11c2 0x80c272880904d2 0x1e7c40287cf0fde) (w 0x1fec4c387f908ca 0xbbc6ec426998b6 0x20240ca8d6302ee 0x24843e782030092)) (q (w 0x248602e83c3063a 0x23cc4c38c5b04d2 0x30e2134c7291006 0x1dbc4c3c2a508da) (w 0x11042d587cf0fde 0x20143fd82690fee 0x2d0440142698f3e 0x9a6134879f8e52))))) (q (q (q (q (w 0x2004394884f1005 0x213e1b584849003 0x37244028c470ff5 0x282e394880307c6) (w 0x153c3ff892711d1 0x30423388330986 0x1fbc10185fd0ede 0x9a44038c5b0f9e)) (q (w 0x200c1f18dc9100a 0x1ffe50587fb0e52 0x1fdc278883b1241 0x20cc2a783af11d2) (w 0x201c62d82030bfa 0xf8c6e4880504d2 0x1fd450587291006 0x1f3c3f780c10ffe))) (q (q (w 0x20043fd876f08ce 0x1f3e2208c508edf 0x1fbe3948cc31005 0x2ec40ca88b911e5) (w 0x1e5402e80490fde 0x1fe4134880718b6 0x1e7c39488030ede 0x9a610189488093)) (q (w 0x11a1bfc34506fd 0x26ac3044047870a 0x9f41b78a96870b 0x242413788dd0bb2) (w 0xd4438386fb0c3e 0xf3c2a783b10b36 0x272c04e8a3104ae 0xd462218951090a)))) (q (q (q (w 0xdbe43d84eb0ead 0x13ae10880a50201 0xa442c08acb1159 0x26f407545d98406) (w 0x134417289c70052 0x2374573887d028e 0x8b44a1890909da 0x24436586c91746)) (q (w 0x222c14c8b710912 0xb343d2887b1356 0x1eac30182910bb2 0x33ec6cf47298fb6) (w 0x10dc301872910ce 0x1ca614886030f32 0x1dbe4ca8d5b1aa5 0x1744f981eb1441))) (q (q (w 0x133c5b888530122 0x21f4221876f110e 0x26ac394808910ce 0x1d5c14c87a51116) (w 0x180c2ec887b059a 0x1ca63d585810522 0x1e5644589ab0e31 0x4fc11680e30329)) (q (w 0x80c3d587950f8e 0xc443d84490532 0x1e561bb87570e52 0xdbc2a28715187d) (w 0x222c533852108b6 0x224224886717f6 0x80c43d82bd0ef6 0x1eac40d875704ea)))))) (q (q (q (q (q (w 0xdbe39480310f2a 0xa94326866f04b9 0x30e40df827b03c2 0x32dc660898b142e) (w 0x222c2d58881070a 0x1d5c4d5877b0882 0x221c2fe8179042e 0xc404488670c0a)) (q (w 0x9ee1b7887b0e52 0x1221b7c81b0091 0x16ec2f643858522 0x11045d0466f8b1a) (w 0x110c43b47298eaa 0x13d2394c7290892 0x4cc42944f58266 0x11ec5b9479590c2))) (q (q (w 0x1e9606784548f3f 0x20b23f7c20b149d 0x75c3a147f5841a 0x110410389b11372) (w 0x153c50c47f7875e 0x1b2c4a182811462 0x21923fcc441091e 0x1dda3fdc8cb1992)) (q (w 0x1dda3ffc7871992 0x37c35c480188ce 0x246c0488ab50afa 0x370235cc41b0b16) (w 0xa52401c58b0afa 0x235c05a86a90ac2 0x1244fc87fb1002 0x272c46f87151006)))) (q (q (q (w 0x1d4c35c83c90d56 0x110420d885f075e 0x247c4de800101ae 0x1ffa14ac91b0b32) (w 0x110420d8ab50946 0x246c48f800101ae 0x18145288599137a 0x1fea251c41b10be)) (q (w 0x106c25185851b0a 0x16644de800101ae 0xa5440644a39236 0x217a14ac41b0946) (w 0x2caa251c29518a6 0x18840c94585852a 0x2b242ae83050596 0x2432310ccc914ee))) (q (q (w 0x1ffc3b0846d054a 0x169c30088c9112a 0x332414a85850ff6 0x128c664881d0946) (w 0x297c14185c48d73 0xa9423685ab0fe2 0x18f422489550736 0x238438e88e30e46)) (q (w 0x2c2455f88849003 0x1cec3ff87611002 0x12463d88c9112a 0x22dc14a881d0d72) (w 0x16143fd84a31992 0x40406c82368d73 0x264c10682c30592 0x320444a48018b16))))) (q (q (q (q (w 0x200402487611192 0x2a9c2c287fb0ffe 0x128c66482950d72 0x315c05281e6852b) (w 0x222406b88768947 0x1ae623c837e8b0b 0x1ac23fdc4410791 0x13fc1e746b18b56)) (q (w 0x1ffe0f5817689ff 0x1ff2401c55d1181 0x34142a247fd88ca 0x1ca44a748058a9a) (w 0x1ca61f1858504ea 0x119463b854f1871 0x5540e981e2900f 0x74e15189750a2a))) (q (q (w 0x78e099800110e5 0x99451881d9033d 0x2d41d68241047e 0x67e10383ff07fa) (w 0xd1a132c1b9068d 0x33c0f382ef01fe 0x104413280dd0196 0x14561ab869481ff)) (q (w 0x6f432f85c70936 0x1bf404f8b8f11c6 0x36742cd860f0a9e 0x183e10382570882) (w 0x33cc05a88330f0d 0x1bfc2a78a2f0fce 0x20b6464859b0dfa 0x20b4460c4490ec1)))) (q (q (q (w 0x187c11080911146 0x3fc442859b0e0e 0x95c42f860f10e6 0xa5446388c9040e) (w 0x9c24d869481ff 0x250c4d381a9079e 0x126e12b859b0dfa 0x232407f82810ec1)) (q (w 0xc24546819e81ff 0x110c20888b70b26 0x9040ec8156833f 0x55e10382570f66) (w 0x163c22d83511195 0x210445b840307fe 0x250c51883ad0e0a 0x1a5612b859b0dfa))) (q (q (w 0x1c0c0e985131319 0x1bec484870714ca 0x74c6b788ca83a7 0x67c4578157016a) (w 0xeb41d983b1004e 0x9dc51883cf0a9e 0x9bc0dd87610886 0x22dc1a78b19134e)) (q (w 0x10442df82071082 0x187c53281e3110a 0x254437e89430e0e 0xd3e12b859b0e0a) (w 0x144e2c785f70d71 0x232c0e982e91145 0x2d434a88bd0a26 0x67c01388af02ae))))))) (q (q (q (q (q (q (w 0xecc1d881bb04ee 0x269c13783cf0a9e 0x9ac04e84431462 0x16fc1038841116e) (w 0x29940f188850822 0x1bf44a187070c3e 0x95c2cd870512a2 0x79a0abc34f0ec2)) (q (w 0x33c0658c070216 0x21cc2bf82650822 0x42e0f1888502ae 0x55e2c784790231) (w 0xa54463810b01fd 0xca207fc89510be 0x11046bd410b860e 0x22541d781e31192))) (q (q (w 0x67e14a88c7110a 0xd544d1884f05a5 0xf42a783ad076a 0xf9c1f588fb0e5a) (w 0x22dc3c38b0908ce 0x105c02485830472 0x238c3838a6510be 0x254437d88df0dfa)) (q (w 0x232412c859b0e0a 0x21cc04487e703c6 0xa544638885033e 0x67e44a80ff0092) (w 0x6ee2c18cc513f5 0x34720e9c08506d9 0x79c132c0a50196 0x6540a18c170616)))) (q (q (q (w 0x217c6c884110112 0xb4e07f8049033e 0x104406c842f0231 0x156c139808301f6) (w 0x83c1168cf1045e 0x46629583468107 0x50c46384110112 0xafc16288c50106)) (q (w 0xa5442f826b05a6 0x20e0cf80ff0092 0x21cc07fc44309bd 0x24bc5a8822c833f) (w 0x1f9a169c291172e 0xa544638083160a 0x1f9c6928b3e8107 0x12446388a309a2))) (q (q (w 0xc1e041881d052a 0x166c37e8a2f1145 0xca646482810892 0x116c236838f1195) (w 0x2f5c10a81e6869f 0xee40dc8b770e02 0xd3c0cf841101a2 0x1d8419481e3110a)) (q (w 0xa5446387e70872 0x2254041881d10be 0x27bc1a3419f860e 0xa540cf88c700ba) (w 0x20e041881d10be 0x67e5fe8d25068d 0xcaa041c0830f0d 0x325a020c04d0082))))) (q (q (q (q (w 0xc24610404d92f2 0xca615f8cae860f 0x218c0248b150ca5 0x1e8c149828f0392) (w 0x16ac5d18030869f 0x2dc461c8091156a 0xa64159886508da 0x1d4c22182cd0eee)) (q (w 0xd541a78d4286ab 0x1dda1a7c7530402 0x2d406888531912 0x15c16d43558886) (w 0x2b8c4f78bff0582 0x1e8c69e834f191a 0x20c3a983551a86 0x2fd443142c190aa))) (q (q (w 0x158414c82bd121a 0x5b458382490ade 0x1e8c6bb86c31a7a 0xd3e3bb846d0ea6) (w 0xee40688b1d01d5 0x2b42bf8795081a 0xd54640886286ab 0xd3c0b685da86ab)) (q (w 0x1ddc1aa8d770d86 0x25c4432434f8ea6 0x1aba1a7c7a3069e 0x19cc1aac81b057a) (w 0x2434431436d841a 0x219414c87951356 0x17c354824d135a 0x4410a80c915c6)))) (q (q (q (w 0xdb4024834f0016 0x20c14a85950ea6 0xb0442888550f46 0x1ea402442c19a86) (w 0xdb60888048869f 0x34741d8c19902e5 0xece20882d719b6 0x309c02086f305e5)) (q (w 0x2b6c20882390766 0x165c068824f0c72 0x51434b4041841a 0xc2c1d2842a828b) (w 0x104411c83b30082 0x344127863915b6 0x36f2020c20d0b2e 0x30e422d8ba9184e))) (q (q (w 0x19cc0a280410882 0x8dc4a9881b0532 0x3442088adb0c72 0x16ac2eb820d0b2e) (w 0x360426281028083 0x19c4341825d0552 0x2744328864d0b36 0x138c0f081bf0d6a)) (q (w 0x285c14c82630d9a 0x30e42448c2b11d2 0x40e2d580490472 0x1d5211bc0490082) (w 0x18ac075805d104e 0x8dc21b84410892 0x175c02480411356 0x105c5378102846f)))))) (q (q (q (q (q (w 0x1042eb89ab046e 0x40e04182c10092 0x6540a180df1085 0x8de1018da900ba) (w 0xebc43584d10fb1 0x19cc5378d9f18ee 0x9762eb89ab041a 0x209a154cd810fb5)) (q (w 0x9d44a78729086e 0x2d4020825d0552 0xa540188103046e 0x10602482c10106) (w 0x40e1a58d2512d9 0x40a11bc3b119b5 0x32b2020c0490082 0x40e16683771172))) (q (q (w 0x206c69b829718b1 0x2a0c47e8aed0206 0x1ebc44d85910566 0x29bc50b425d841a) (w 0xc406c80df178e 0x116c2b685a9085a 0x2e7c5888b0d1516 0x2f7c13a820d0bfa)) (q (w 0x7b40b3815b051e 0x56c647812b1036 0x4ac40d8bdf0d5e 0x4ae147825d041a) (w 0x1e341d8cc631065 0x165c05a888b1356 0x2f7c26e84490492 0x2bb43e688d10ece)))) (q (q (q (w 0x83413a828f0256 0x34d43dc412b84ba 0x320c17f87b884bb 0x151c081425d84ba) (w 0xacc2fe88fd15da 0x104095825d0b22 0x106024820d0106 0x140c2828a0d1755)) (q (w 0x298c2ec8b4d028e 0x180c2c081110522 0x1241068041022a 0x2f4a020c2c10106) (w 0x15341d284811336 0x16dc15688ad0a0a 0x2f7c28181330b9a 0x22b42828bab0c06))) (q (q (w 0x180c5ef8503055a 0x10443a787008207 0x10f2088cdb110f6 0x35745f3859b189e) (w 0x2f7c2828111086e 0xb0430182ad115a 0x15fc02084390106 0xb04081855f0ac2)) (q (w 0x180c5ef85030ba2 0x2e3440241038106 0x2f7c45685030206 0xab404186030582) (w 0x4c1cc41038562 0x40a088c017001a 0x40e158811110ba 0x21ea095c6db10fd))))) (q (q (q (q (w 0x32419442ad9b62 0x206421480fb0022 0x22b42ac85630c76 0x40c1bb82cd009a) (w 0x219a17fc0830c06 0xfac21e87570886 0x1c1417a88df12a2 0x15042cd8c230df6)) (q (w 0xab45f185d11356 0x374421833f0852 0x3ec05a80d101be 0x22b428386f70c76) (w 0xddc21c82cd0402 0x22b416643298c06 0x10417f83290b72 0x20c16086030206))) (q (q (w 0x7cc022825285ff 0x14740b487ad0ae6 0xb32022c5951376 0x180c17f816983f6) (w 0x112129c1030106 0x21f2022c1fb0c06 0x1145f241fb89ea 0x94c42e81030582)) (q (w 0x94c42e8ad50106 0x11608880830582 0x2042081c41b1019 0x12c4ae41118826) (w 0x21ec51c875884a7 0x30a469d84328583 0x12ac6c18383064a 0x58c13585870f36)))) (q (q (q (w 0x169c2f183f285ff 0x1e6c25582ff0706 0x161c564855d19c6 0x178c2d342ff82c6) (w 0xe0c02583f307ea 0x338c3cd84ab1052 0x58c2c3855d0ac2 0x1e6c1fa82528097)) (q (w 0x178c12582538ae6 0x25fc0b185871ad2 0x94c12440f581ea 0x25fc0b185870496) (w 0x94e07089ee8497 0x2b3c3cd85731052 0x92c4bf80f503de 0x25fa07ac2ff0096))) (q (q (w 0x22ac17f804b04a6 0x40a025c16301ea 0x17ec21a40f58996 0x207407a88148207) (w 0x292c0d140f58096 0x34c440889770996 0x142c27d870d1212 0x204c130880f0882)) (q (w 0x15742af857b1046 0x169c57f88210bf6 0x20542c3849f156e 0x12e07a804b103a) (w 0x205207ac8030775 0x207402587d1099a 0x92e233877083df 0x94e3aa80010ead)))))))) (q (q (q (q (q (q (q (w 0x9d41488bfb0061 0xbfe57287e68523 0x1e1a192ca7710e5 0x134c041432988ce) (w 0xcfe02587e71146 0xe6620783090609 0x15745e085a70bc2 0xeec207830917f2)) (q (w 0x7bc2c389a08767 0xfd615989188777 0x7bc06884130775 0x10b626588648777) (w 0x1bd2219ca770765 0x16c21aac20d06aa 0x2a5469888d70076 0x1574182443988ca))) (q (q (w 0x2aec17a841b1592 0x4453812d1152 0x29dc24f887d10d6 0xcfc1dd8ae5099a) (w 0x17ec5678304825b 0x2fe42ae85610726 0x1f5c6cd8ac90b4e 0x4b43ef8a770996)) (q (w 0xcfc0f7804b0b0e 0xeac1aa84a2825b 0x124106857d04d6 0x4b60f7804b025a) (w 0xcfc44684cd0fb9 0xb02025c12d0096 0x15ec2d588690826 0x287421a889b1132)))) (q (q (q (w 0x12c629860512e2 0x2cba096c8130f5e 0x204c09680490c0a 0x142c697412d8096) (w 0x1aac27889090a86 0x11041d783c514a6 0x7be2d5880f05ca 0x11940f7838d1289)) (q (w 0x12c2d38111075e 0x4b44078441102a 0x127c6bc804b0c0a 0x14bc14a8a770096) (w 0x10646df41ef8096 0x208402585ff07c6 0x20842ff811103de 0x169a088c04b03de))) (q (q (w 0x7be08881630166 0xebc3ad8abd0e39 0x16ac2208a391a62 0x1dec64087568583) (w 0x1fb2160c2c1067f 0xa5416088a909a6 0x2cbc024852f0b3e 0x142c37081ef0222)) (q (w 0x12c096855d04c2 0x2b1c2bc857b0b0a 0xc3c2414111886a 0xec062412d8a36) (w 0x12c3028110818b 0x106c3028a6c8097 0x23a088c58714a2 0x15c07386d11952))))) (q (q (q (q (w 0x89409889cd01c2 0x1243b38ac50502 0x232c359861f0c6a 0x157c2b084cb149a) (w 0x2cc21a88a902ca 0x81c00080d7075e 0x2194024889b170e 0xc7a059c04b0836)) (q (w 0x1814465839d1356 0x44444d8b870166 0x2ce445841b10ca 0x21942d38a091151) (w 0x2b0c02e862081c3 0x2cc070889b01cf 0x3862be8d548167 0x2192088c5871bc9))) (q (q (w 0x2cc3f6841b09b2 0x7be08888cb01c2 0xb06000890301ad 0xc7e4458a710ecd) (w 0x8e405987ed15ba 0x12c0f78049040e 0x7be21688a88167 0x2cc1aac41318a5)) (q (w 0x7920f7c1ef1196 0x12c41d9855d1762 0x8e45de805d0a56 0x103c07083c30096) (w 0x3d444d80b303de 0x2cc0f7804b0472 0x2cc53b88788167 0x3860e685088167)))) (q (q (q (w 0xf5a0e6c7a10091 0x7962bd83b90816 0x7be43584cb1239 0x1dfa1c9c4cb0eb5) (w 0x272c38a85c709e6 0x12c1408a3103ae 0x11041d78d330092 0xecc1c987528767)) (q (w 0x16640f785fb1586 0x40c2fd85a70af6 0x1d8404e82fc83df 0x7bc19488730882) (w 0x34cc2bd8049000a 0x40e02582390206 0xfaa0f7c9fd10e5 0x28a17ec0c305f6))) (q (q (w 0x9421c40038006 0x24244ad83b7078a 0x28e386871311be 0x132c48d80e710a1) (w 0x2b04473432990d2 0x21dc2c3857d1bca 0x4d21c9c869156e 0x247419486a311f2)) (q (w 0x9845fc886b0922 0x24244a88d310a16 0xa7438687130e2a 0x124103890d13f2) (w 0x2cc2d584650726 0x127c2cc88670206 0x21bc0258239010e 0x2adc43b8a6f0eaa)))))) (q (q (q (q (q (w 0x132c428413590d2 0x314c435843303de 0x161c43481350826 0x28a09ac58713fa) (w 0x119429983af0882 0x24cc69840a380fa 0x170429b853109de 0x40c05985ab0146)) (q (w 0x7be09a84410096 0x16644de80e710a5 0x39c1ce8a1081cf 0x1614220804b0166) (w 0x169a073c3c3156e 0x7bc07385fb120e 0xf0c55b85850b32 0x1444240e7826a))) (q (q (w 0xf0c55b85850206 0x27e2081c0e7026a 0x1d5c172809d14aa 0x22146f2804910fa) (w 0xa5408180b300fa 0x12c2c3844101ce 0x4d41e18ab70b0a 0x40e2a9804a81cf)) (q (w 0x39c43d80b3026a 0x986265889483df 0x17ec2d3888d123e 0x166407381ef000a) (w 0x30a42538c4881cf 0xd5407341ef959e 0x17ec0f781a2853b 0x2afc2c38bf9053a)))) (q (q (q (w 0x104c2af89770b4e 0x68e0738bbd0aba 0x1c741228aa311a9 0x21520f7c2a50cd2) (w 0x223444a83990996 0x15740d18c530bf6 0x39c2098bbd0b4e 0x2152073c1350786)) (q (w 0x3d444687dd09a6 0x4d6073804b0472 0x2ca0d1c0cf03cd 0x98402580050aa6) (w 0x166448f813510f6 0x40c43d4261911a 0x169c2fd80b3026a 0x3384024410384c2))) (q (q (w 0x40c4fe8868826b 0x1fbc12141038b0e 0x98611c8087047e 0x12214ec1a3183d) (w 0x9fc1e941bb8376 0x307a194c239010e 0x255214ec29d0196 0x215c435839d0882)) (q (w 0x132c3eb43939146 0xe4e1c98ae50fce 0x1e1c3bf84cb0eed 0x40c2c389fd0726) (w 0x39c025823901ea 0x21aa1c9c41318a6 0x29e43f3439994ee 0x8643ad43b3852a))))) (q (q (q (q (w 0x12c4d883b30996 0x161c2fd8ce10092 0x104c62983930166 0x13343eb43bb81ce) (w 0x371c43543d390ae 0x3d41e983bb0817 0x1e7402583b30472 0x104c62983930166)) (q (w 0x1bb443b439381ce 0x218c34587ea8767 0x8e468680f50726 0x379a07ac0e70096) (w 0x26a4024893f1362 0x31bc2c28889005a 0x39c02585870b32 0x2874600402d81ea))) (q (q (w 0x106448e88770fb2 0xb60738599005a 0x28742e186bb1379 0xf0c2c28c6f0002) (w 0x39c2c38599005a 0x2844059402d81ea 0x444442839d1a66 0x3d443384410096)) (q (w 0x1b52088c1030832 0x81c20c80f50b7e 0x39c08880491362 0x11cc3bc41118096) (w 0x2cc4d8807d0727 0x161c6f280050092 0x106408180e70096 0x39c17f40058222)))) (q (q (q (w 0x354217fc0050836 0x40c02583af0996 0xeec57287d88777 0x44420d80e714de) (w 0xb417f80050832 0xebc6a540058206 0x1448d89bd0882 0x40c02585990836)) (q (w 0x133414a4005805a 0x44642b80e70fae 0x2aec3ed84cd10f9 0x2cc18282f50816) (w 0x26fc2ae85fb0092 0x4443878ac90b4e 0x39c2c3849f052a 0x44662980f50206))) (q (q (w 0x12217fc6bb0fb5 0x2cc2fd8ce10fee 0x12c2c382ff00fa 0x314c07a810301ce) (w 0x132c088404b8222 0x12c1cc802d000a 0x12c192802d000a 0x16016800518a6)) (q (w 0x7940408cbf0249 0x25c04f8328805b 0x20608080488097 0x315a04bc00f0699) (w 0x2f6a059cbeb0aea 0x24d2073c019002a 0xbd457b40f58a1e 0x2a6054873a8203))))))) (q (q (q (q (q (q (w 0x39a04bc015012d 0x20e2081c44f08a2 0x4462ad8bc1175a 0x49646f8909066d) (w 0x79600284b510d9 0x18044538ae90efd 0x1444e850d0b4e 0x238c4fc875a85ff)) (q (w 0x29ca192c71d060b 0x298440b432981a2 0x1419484b50f02 0xca62c485a30b4e) (w 0xca419bc4b510fd 0x13ba194c295000a 0x25441948d310a6a 0x170438687151212))) (q (q (w 0xa542d584f30882 0xca425a88b28653 0x180414a800505fe 0x12d444642ff8b4e) (w 0x21aa194c005111e 0xa5419482ff03ca 0xebc22083c483cb 0x453d80d685ff)) (q (w 0xe661778d62869b 0x1f821ddcda7132d 0x14bc14a80050972 0x10643ec43c58fbe) (w 0x2fc6b88d9a87a7 0x41d787eb0882 0xf143f380050fc2 0x2fe64c83d30fba)))) (q (q (q (w 0x15f402482190e91 0xf4e05f80b913be 0x16ac205cca11855 0x1f841e987ed0a1a) (w 0x11041e287e7000a 0x2fc4ef43d38fba 0xf4e1e987d90af6 0x1f743a484490815)) (q (w 0x16ac00287e10a1a 0xf143f383d30fda 0xf4e2a78c2a878b 0xf143f580bf18f5) (w 0x17541c18a0e817f 0x9c21c1c58f08f6 0x24043ea83d70b3a 0xee41c18da70776))) (q (q (w 0x4cc2bf87db0b1e 0x1fa43c885f70b6a 0x116c26f4271817e 0x1fac22480b90707) (w 0xf165be8be48777 0x160c0588d010849 0x1f7c11d87e68817 0x1f5c18c855b19ba)) (q (w 0xa0441b83c513f6 0x1fac224840b0092 0x163c1dc83fd04da 0x197c24c85c68477) (w 0xa043d9866911c6 0x17b402487df0532 0x102e05c855b0b06 0x109c2f682991a25))))) (q (q (q (q (w 0xa0441b8bc707b6 0x2d4205826d0172 0x11242c783b90802 0xa3c662440f8fd6) (w 0xf6c21385ed0f8e 0x103c02480b1178e 0x1fa43c8823b0816 0x9c43f58449017e)) (q (w 0x163c20080b504da 0x17f45fe40b18772 0x2fc3f483bb0162 0x1eca058c7ed04e2) (w 0x2de43d8423b8532 0x1fb41dc80b11a22 0x1a82058c0bf0fd2 0x3334306813b09f2))) (q (q (w 0x153c2d680930132 0x6f437f826f0b8e 0x1c1c30f82070502 0x137a049c6fd11c6) (w 0x19b209dc44908ce 0xa0404986ff06d6 0x1db21b5c6fb11be 0x2c43ed83bb8276)) (q (w 0x1fa405c82710fd6 0x17e2058c7ed017e 0x1fa405c80010776 0x290c3934271817e) (w 0x284306440b8fce 0x1fc05e86ff153a 0x8f412185510aaa 0x91c15087e102aa)))) (q (q (q (w 0x1f5c0da867f0cae 0xe7c2f886a10672 0x1c9c22d846108d6 0x182424780850eda) (w 0x238c4a88b950816 0x1bf43828a651286 0x2e43e9859b0e0e 0x2fc3f487910fc6)) (q (w 0x1fe13887db0886 0xd946ae874b17f9 0x1e445d3892f0b02 0x2862fb80bf0fd2) (w 0xa641d68b7f0f65 0x29944a18b851462 0x3fc38386fd08b6 0x284024858f0b36))) (q (q (w 0x9c43ed807f0fd6 0x1fb405c80b10fb2 0x166a03fc0bf0fd2 0xeec34d40a18172) (w 0x1fa405c87db0b86 0x123a058c3c3017e 0x1c144a8844318ba 0x90c20887d68487)) (q (w 0x1fa405c859b0162 0xeec32a40b1817e 0x2fc3f480b90fb6 0x2c43ec840d0162) (w 0x1ec203fc74900fe 0x1e443e88a1312e2 0x170a058c0bf0fd2 0x117a121c7db0266)))))) (q (q (q (q (q (w 0x90c23c8b631a2a 0x2fc3f48dab05ee 0x2c63e880b118e6 0x36b2121c0ff0fb1) (w 0x20943548cd1106e 0xee42c880d1081a 0x1fa405c845b0486 0x90e3a4838f017e)) (q (w 0xe3c23c847b16c5 0x18ba121c7d10486 0x1fa4050870512a2 0x90c3ed80b1017e) (w 0x1fe3ee87ed00fe 0x1c144a88ca30911 0x2ab405f87e90142 0x1f6c32a807f0bae))) (q (q (w 0x2fc3f487dd0163 0x112c0d883f88487 0xebc3f584410b56 0x28437e82430002) (w 0x14bc18e80b90fb6 0x1fc05f87e90fba 0x308463a41b186d2 0x1044181831107fe)) (q (w 0x2f920d8c3a50362 0xcc402986bf0332 0x2fc3f484111842 0x11fc0d88381074a) (w 0x6c603f85d70362 0x173c5c8843f0091 0x15fc3ed899d0fa2 0x19542d48a25008a)))) (q (q (q (w 0x175c12885dd0fd6 0x2fc3f4852f063a 0x1c1c30f87d900fe 0x1afa121c6fb1212) (w 0x91e0dc8199019e 0x2d1c210819d06a5 0xa943e8859717ae 0x28437d82431212)) (q (w 0x11b45f18247092a 0x10241dc807f0fba 0x28605f87e90fb2 0x1fa40508b290789) (w 0x1fc0d885d7017e 0x2fc3f480b10fb2 0x196c4c640a18fba 0x11b43e7859a8163))) (q (q (w 0x1c144a88c02833b 0x2e423680a10b36 0x1fc05f87e90fba 0xc0c68f407f8eda) (w 0x2fc5fe87e88143 0x2fc3f4407f80fe 0x6c65968048817f 0x1de2108c2110091)) (q (w 0x3462121c87911b2 0x27d440742478c06 0x1e9c14c8bdf13ce 0x2d4a138c90911be) (w 0x95c272804905ae 0x1e9c622859b0256 0x2cdc1f180010406 0x90a188c00110d6))))) (q (q (q (q (w 0x21aa121c0011696 0x33c0dc43538992 0x4fe09f80488373 0x122117c22f0091) (w 0x8c402442338466 0xa2614480488463 0x122147c28f0091 0x8b402440af815e)) (q (w 0x2960528048845b 0x122055c0ab0091 0x1604024438f8afa 0xf162c180488777) (w 0x1220a1c1430091 0x89c024420d841a 0x83e1078048844f 0x1220a5c2170295))) (q (q (w 0x8ac02442298452 0xfe649280488457 0x122205c9170091 0x287c024440f94a2) (w 0x10b64df8048884f 0x122219cb110091 0x2bec02440298052 0x10e64388048886b)) (q (w 0x6aa21ecaf90091 0x1b6402441ab842e 0x117e3858048887f 0x122230c7450091) (w 0x2e8c024446b977e 0x12065e8804888ff 0x122241c9b50091 0x245402444918bca)))) (q (q (q (w 0x128e49780488933 0x1221c8c3910091 0x331402444a78f2e 0x13364ce80488963) (w 0x122218c4310091 0xb5c02444f99a4e 0x1416674804885af 0x1221acc3590091)) (q (w 0x34cc02440898112 0x142610b87be8a0f 0x122287cc0f0091 0x18e4024451399e2) (w 0x14c64db80488a57 0x12229bc7850091 0x2d2c0244405880a 0x150e33980488a83))) (q (q (w 0x1221e8c3d10091 0x6bc0244547996a 0x15366e78048835f 0x122212c4250091) (w 0x315c0244553957e 0x15e66f280488aab 0x202a2becd250091 0x85c36a4581842e)) (q (w 0x160e6538048842f 0x1222c3c97d0091 0x12b402440318062 0x14fe29f8048895b) (w 0x1222d1c84b0091 0x1fd40244287850e 0x16c640080488b5b 0x12213dc27b0091))))))))) (q (q (q (q (q (q (q (q (w 0x67c024425d84ba 0x5160a28048833f 0x1222dcc5d90091 0x13ac02445c38f32) (w 0x17463b7804889d7 0x122132c2650091 0xa4402445d59926 0xb4e16980488523)) (q (w 0x122059c0b30091 0x1443640498486 0x16ac37f424390ea 0x221c58588ce8bb3) (w 0x17861038ce48bbb 0x27722f1c2a50f65 0x18b4063829b0542 0x269a003c0070c26))) (q (q (w 0x21f204fc09f026e 0x29046b540c7899e 0x43bc45e58956 0x24c67345ed8266) (w 0x1212049c44904ae 0x2544049846306d6 0x166c37f870509ce 0x95c11c80870892)) (q (w 0x43bd40938502 0x443f436b8ef2 0x10a407e44e78486 0xad416281f28853) (w 0xff42b88cce83e7 0x1c421fec3090b26 0x27e21aec42306ba 0xb322fcc44918d2)))) (q (q (q (w 0x17fe43c89730bee 0x1de443980c11ba9 0x203c56188510ba2 0x142cf860110da) (w 0x2cf22e8c869070a 0x1b2446f89090092 0x17fa024c46718aa 0x175416686fb04e2)) (q (w 0x214459e86030622 0x1de439884670092 0x174443a8869070a 0x180421f840e8093) (w 0x2cf443a4271870a 0x124407427184e2 0x219c138820306da 0xc46267886a84e3))) (q (q (w 0x139402e8bb10329 0x21b405c85b904e2 0x21ac622859b09a2 0x9c63d3831110a2) (w 0x122452b8437035d 0x1de443c819508da 0x150402e88691012 0x1e9c12c80b90b72)) (q (w 0x332a05cc603070a 0x21a4404846d029a 0xddc3bc88790532 0x2e430183850a82) (w 0x122205cc70512a2 0x21a41c8843717e2 0x1c144a884a70b86 0x1e9c30182710172))))) (q (q (q (q (w 0x247463d40b9870a 0xc7459e81af90ea 0x17a416185f284e3 0x16ec23c85e88623) (w 0x26cc14a436d8b1e 0x90c43a852f081f 0x81c12b8240887f 0x35e00080d68a83)) (q (w 0x17465e08db70465 0x15a62ac85690465 0x250c0d48b5f0935 0xd461a882528937) (w 0x22122eac4d51109 0x10cc12e45e984f6 0x28dc41980b50646 0x35c2208467075e))) (q (q (w 0x133c44684cf0eb6 0x33e212ec31d166a 0xebc52689430d96 0x119c45280d70882) (w 0x14c212ec25d112e 0xf5409f8847014a 0xdbc0a2898f0fd2 0x1f14068852b08e2)) (q (w 0x83412e88870b2e 0x180c4664323903e 0x14c626388b087ab 0x1b2c4a18cb11149) (w 0x27423685f3890e 0x17dc1fa45ff8886 0xfd43fc88cc87eb 0x17fc46786a90ac2)))) (q (q (q (w 0x225c39e839f0ec6 0x271426387e88bff 0x17fc69e89531162 0x221c2cb87c501a2) (w 0x9022ffc25d103e 0x21ea0a8c151017a 0x17f40b446218882 0x18b6098866082d3)) (q (w 0x18144428005066d 0x221c43e85a7110e 0x1425c887e866f 0x221c19b89bd10fa) (w 0x2a4c0e28544866f 0x18be1088230838b 0x21f2026c3770099 0x21fc19b8639896e))) (q (q (w 0xaa615483368c77 0x270444482811385 0x9a441d838d09e2 0x9ec10185fd0f56) (w 0xaa443d87570c76 0x112437f427b910a 0x1d3414088208553 0x541d2810a8c77)) (q (w 0x42c1d381c08217 0x7062fe8c2e8217 0x834287816709b9 0x11942868cb8874f) (w 0x2fc03f8c8c89bb 0x2fe1ce874680ff 0x221a276c4ed0599 0x1732287c861162e)))))) (q (q (q (q (q (w 0x50c11646539776 0x8440a18d568cab 0xeec16b8231045a 0x26f44b546578002) (w 0x196e06783e310c2 0x182e269860b00fd 0x17362e68b6f0b9d 0x6a203ec07d01ad)) (q (w 0x304440741a98882 0xece53783b28cbf 0x222a334ca99101d 0x1bf2336c8790002) (w 0x2e3c2cd854f0c32 0x1cc400087328c33 0xcec1a284528ce3 0xf4e1e989f088a7))) (q (q (w 0x46e23a806f0235 0x21f444584c904f5 0x13242f48d9e88eb 0x17a643e83370b32) (w 0xb64332830b0795 0x2242a384910932 0xee420684350a9a 0x126626788968923)) (q (w 0x26a442a8673911a 0x2fac01981cd0ad2 0xee420680af078a 0x12462f48491086a) (w 0xb6414484290861 0xd641e2854d0962 0x115a33fc0af086a 0xf2c2118405070a)))) (q (q (q (w 0x33c07580431262 0x10d41b0840d015e 0xd2c44b435986b2 0x34e444a436189f2) (w 0x6340af888f096a 0x8b41b782c506c2 0x2ac0068033039a 0x12dc44741cd911a)) (q (w 0x174426788550612 0x1a427c86f3112e 0x8b401a828f0592 0x223a01ac0ab0bae) (w 0xd2c44b80050976 0xd40a1807f111a 0xb4a01ac1cd111a 0xcaa034c3bb0722))) (q (q (w 0x17ec27c41cd8d26 0xd860a1834a85a7 0x17ac29084c91129 0xdbc15e82c90b1e) (w 0x225c1b0822d095a 0x223401a889b05a6 0x1fa01ac0ab001a 0x238c0f74195832a)) (q (w 0x204c0a985c5040a 0xe3c213888f0466 0x16ac26d8897000a 0x100a0a9c5690a7e) (w 0x149c292831901ba 0x226c3e382c90bd6 0xc43ac844d02a6 0xe14147836f10aa))))) (q (q (q (q (w 0x14fc256856904ea 0xac014805900fe 0x2c3be80350a7a 0x2e43480ab001a) (w 0x2c49d84130ce5 0x1b02005c4910bd2 0xe141184035899e 0x19bc1bf41538776)) (q (w 0x26320f7c58f0be2 0x43c03280630412 0x1c3431e86350236 0x16ac15285c50e2e) (w 0x10bc40981ef1136 0x3f40e8846b083e 0xa241b782bd0592 0x22443d78275051e))) (q (q (w 0x133c42a40ed81da 0x8b433281471a3a 0x4fc1a5410f911a 0x1134076822d021e) (w 0x1fc43be87590e6a 0xc421888690cca 0x1bbc052821102a6 0x3b600585e90922)) (q (w 0x225c27c82c909d5 0x17a400586ef01da 0x154c25e88968017 0x43e12c807e81db) (w 0x115418a857102d5 0x3b44478593183e 0x33c00480130a5e 0x244c4d240ed8bae)))) (q (q (q (w 0x115418a842b0ae2 0x22a08dc5d70b26 0x305a045c053019e 0x24261885500a6) (w 0x3b444a811b111e 0x5ae0678553112e 0xc2c0f7c4c310a9 0x225408d888f02d6)) (q (w 0x154c44b80cf01da 0x1bcc6ae84cc81db 0x223a08dc3ff16b6 0x2460a416b8986) (w 0x2e5a104c0530616 0x8ce1c284a306ca 0x11ec04b805306b5 0x100c0ab801107fe))) (q (q (w 0x3b444d80cf0b1e 0x14942908616812f 0xdbc16482bd0bd6 0x134403f43618026) (w 0x1edc1e8834a86cb 0x135444a8a8319b2 0x15d404b885506c2 0x4c5ad84030abe)) (q (w 0x226c0ab80fb0b1e 0x225c00880cf01da 0xeec11940978aa6 0x5ae0b5885481db) (w 0x225c04b830b062a 0x12442f4800b0aa6 0x15742b982308017 0x12cc0f88072812f))))))) (q (q (q (q (q (q (w 0x24ea027c04f0626 0x154c44b800b1322 0x15d4118400b8bd2 0x23843c042338abe) (w 0xc2416f8c188627 0x14c5f285930332 0xd8603f870900b2 0x20321bfc5e90472)) (q (w 0x1fc26b84db0082 0x11ac158823687a3 0xd8456d80d10b0e 0xf4402c841100a6) (w 0x305a11bc5e906fe 0x3ac05580af050e 0x104456d859701a2 0xa3c0a242b18bd2))) (q (q (w 0xd866e18dda828b 0x164c60c8bb10879 0x2f941b080ab0612 0xac420880cb019e) (w 0xffa1bfc5e9046e 0x104418483838706 0xe0a1e8c07f04b2 0x29bc1e886ad12be)) (q (w 0x3ac05580af014a 0xac4592825906fe 0x1fc00585e90822 0xacc2354237846e) (w 0x8dc64642b181a2 0x2a654280a8846f 0x11ac07282c30235 0xe14241828701a2)))) (q (q (q (w 0xa1e2cb81150776 0x232a1bfcbdf08d5 0xe0e40e8787130e 0x54a1e8cc3d0eed) (w 0x6ea108c0a50422 0x6ee057840d06b2 0x10dc12c846d09bd 0x170c59287b9179e)) (q (w 0x1fc26b80830c06 0x290a20fc31d070a 0xa1c20f44238886 0x2c38483850376) (w 0x17a411b803100fe 0x514072829c850f 0x1ae45b687b700d2 0x3b422980e71aba))) (q (q (w 0x163c1c885f70946 0xe1408a81bb050e 0x1a62f482370062 0x79a08cc0890231) (w 0x8de1328d1d0156 0x10443db81450231 0x2ac08c428793aa 0x251c2f541198822)) (q (w 0x12b41b782c9058a 0x33c0f381430caa 0x17414381191a3a 0x163c13589d504ca) (w 0x50c4af8c16850f 0x104402e8da9139a 0x350a20fc31d04ca 0x4fc288836f1826))))) (q (q (q (q (w 0x224143841f0252 0x1a42f48287139a 0x10d601a86c2884f 0xc6415785bd0b65) (w 0xa340ab8cfd01fa 0x32c1e0843101d2 0x163c2138051086a 0x224143841f0bfa)) (q (w 0x2732146c5e900d2 0xa1c146814300ae 0x1d4a143c0690bd2 0x261c598428d94b2) (w 0x2b4c4f785ab166a 0x107c1438a6f1a86 0x2c03480890bd2 0x10f64f08d42884f))) (q (q (w 0x10f436144578d82 0x84420f8457099e 0x50c01880890406 0x15b42db8d08887b) (w 0x133407280d90ac6 0x83c1a744578a6e 0x63411781eb0ade 0x45430182cd087a)) (q (w 0x109c01883bb070a 0xd3e03482030bd2 0x84430182db0235 0x11b42ab4115822a) (w 0x16ac598811b8522 0x1ed4218429195a6 0xb2420284350782 0x3a408a80310522)))) (q (q (q (w 0x107c10180e301ba 0x17a402b80510112 0xd3c14380690016 0xecc3018456822b) (w 0x2242f48115086e 0x456143800b00d2 0xa1e42884430ea5 0x68e32a81a31a39)) (q (w 0x257c10486f307fd 0x68c05580d903ce 0xe1413580890822 0x7a41a340d98422) (w 0x4640d1828f0512 0x1a408a89d504ca 0x23946ba40698bd2 0x1cf423684fb022b))) (q (q (w 0x1e2445280310766 0x160c06c8083119e 0x216206cc089063a 0x218442b8005096a) (w 0x4642a98d5e8233 0x17a4005806901b2 0x3642a988c681b3 0x218206cc0690bd2)) (q (w 0x15e208cc8c71abe 0x261c19141a38b12 0x21d42d587890886 0xe7c4a242098112) (w 0x46c39e846d0a9e 0x229401886030f12 0x82404488750406 0x233c43087630886)))))) (q (q (q (q (q (w 0x36420f81a310ea 0x2c04480690bd2 0x46e052862e81b3 0x22920d1c3590cfd) (w 0x238440f420980d2 0x164075878901a2 0x34429542658822 0x1e24470881f0b2e)) (q (w 0x11242e2870d1212 0x1f1413a836f0ec6 0xa0c52f42918b56 0x207c2e2839b054a) (w 0x238c4a8848b0e7a 0x1d8c05a80d10c7a 0x3ac391871d0e42 0x134c43089bd04ca))) (q (q (w 0x21d4220878908da 0x16ac14881bb0052 0x22ec00585e90fe2 0xcca132c0ab00d2) (w 0x18c03b4291871a 0x914035817d0302 0x2e24532863d0c46 0x110c148848b0da6)) (q (w 0x3ac3b180b50e7a 0x81445d87f10822 0xe140dd887502a6 0x207c3c482a508da) (w 0x134c430407788fe 0xe14258802900ee 0x2ac13280310816 0x2c2f48009003a)))) (q (q (q (w 0x100a03bc06900fe 0x1f1443089bd12be 0x27220bec847019e 0x8ba0c0c2e5073e) (w 0x6040be855f0aea 0x1d8c04880a50886 0x21d40058513045a 0x8be03485e90346)) (q (w 0x24f42c9859702e1 0x257c04580730856 0x33c0c08861137a 0x2943b188470886) (w 0x21d43e2800b0122 0x68439e85e90346 0x1a44678077028e 0x211a039c0d90412))) (q (q (w 0x26f2045c0cb019e 0x1fc03980eb09a6 0x1cf411785e90116 0x36403488cf00ee) (w 0x10143e440738412 0x211c1e0843111ea 0x134c43089bd00a6 0x8bc0a381a500e6)) (q (w 0x233c03b808b00fe 0x1cf406c82090bd2 0x23843c4407380d2 0x207c0b8c70d1212) (w 0xc41bf85ab0b8a 0x1cc13a8385051e 0x21d469f808b0f8a 0x17a446780770346))))) (q (q (q (q (w 0x2c03480d90412 0x22c2039c5e90aa6 0x366463807788de 0xb4c14787c50be2) (w 0xbd44b488608303 0x36540378379097e 0x1b2c36488e30b8e 0x11243f883a11aea)) (q (w 0x1bc29088c680df 0x142c0f681f10e7a 0x11c0f9406f83a2 0x15b45ad8cd112be) (w 0xcf4164806f0bd6 0xdbc13a858f0116 0x1f1c3b183850062 0x116c45887c5051e))) (q (q (w 0x10c416987890f3e 0x60423c828901fa 0x16429f87c0808f 0x2ac00480eb0056) (w 0x68e260807e80df 0x14840f688c7031a 0x7ca0f6c4ad0bd6 0x5d424a85770bce)) (q (w 0x7b40a1822b044e 0x37416482c500e2 0x24055806f07ee 0x22c40c0847b008e) (w 0x1f1c1b782b10b1e 0x11e16987c5051e 0xb24602856b1949 0x11c292828f0f8e)))) (q (q (q (w 0xfec16987c506de 0xac2568c0480df 0x2ac03780eb0592 0x11c292828f0f8e) (w 0x1be16987c506de 0x1154164856d1809 0x10c4037808b067a 0xa2423c879f01fa)) (q (w 0x11c292828f0f8e 0x1be16987c506de 0x149403782c90bdd 0xa3c3e3836f008e) (w 0x2862023c2d30f8a 0x231c1ce8b130b52 0x1f1c13a858f0be2 0x1d8c22487c5051e))) (q (q (w 0x1be1c2803105a6 0x1c622d84491091 0x194417380950c19 0x16bc27b8a7f12c2) (w 0x285c51a86cb0a9e 0x704463839d017e 0x22ec3f8803700e2 0xde22d844903a2)) (q (w 0x7042568143151d 0x211c0558d5f118e 0x11e407e8431006e 0x10344de887500de) (w 0xc43b187c7008e 0xe14147828906de 0x1f142c7800b04ea 0x1a42f4807305a6)))))))) (q (q (q (q (q (q (w 0x11e32a8a8e806f 0x6941578377028d 0x1be2fe843101fa 0x229425c860b1161) (w 0x25c23c806f108e 0xb4c0728047045a 0x17c409f8a8e80e3 0x1f14072822d00e2)) (q (w 0x28f4463407185a6 0x26f40388d64812f 0x1a403985e905a6 0x128c0184071806e) (w 0xa7205fc4370882 0x1e7c3e38793028a 0x3b41c88b7508a6 0xc4205893f0946))) (q (q (w 0xb4c3e2858f0bae 0x2d9403f41438376 0x14c4af835a828f 0x1c408d87c510c2) (w 0xb4c034879f006e 0x357c2f4800900e6 0x17a403982d3118e 0x19540a3417580d2)) (q (w 0x5d419e81478156 0xb4c46387c50f3e 0x46c2f4806900e6 0x250c5794175806e) (w 0x25c07581818d96 0x241432d8931075a 0x22c08d8175108e 0x1c40a188c7028e)))) (q (q (q (w 0xdc0dd8875017e 0x1a403982d30016 0xd8c07e40978bd2 0x8dc0528431045a) (w 0x132c430817d0616 0x25c2af8403114a 0x231c0a3808b02ae 0xdc16980710b1e)) (q (w 0x25e2f4806900e6 0x22c423815700dd 0xfec0e6406f85a6 0x17c4075886108f2) (w 0x5140148033008e 0xb4c3e2822d00de 0x2ac05288468053 0xcc2014c2d30052))) (q (q (w 0x1f14430895f17d2 0x33c0ab80090022 0xeb40c084868023 0x11e1ff840308b6) (w 0xc54037c28b1161 0x163c008839f008e 0xa4067873d0286 0x6ec43a80bf00e2)) (q (w 0x25c071800b006e 0x1a42f4807305a6 0x10c11984028017 0xa4067800b01d6) (w 0x163c01b8071012e 0x2e2f4806900e6 0x35a008c023030d 0x348c005402985fe))))) (q (q (q (q (w 0x10e0fb815c806f 0x1104048803712c1 0xde618800b075e 0x44c1b981e10161) (w 0x1e2436581bf053e 0x31dc4a6894f11d6 0x33e465b8c391856 0xebc22088451176)) (q (w 0x11e46784650b56 0xdcc0f082351785 0x253c27981bf04c6 0x32dc61c8c2b129a) (w 0x11942d583af0882 0x1c626886c080d3 0x8c2034c09b00d1 0x20a039c55b0ade))) (q (q (w 0xecc18e81d709fa 0x67c6d189d51502 0x1442045cb3d075e 0x20c03f8097827e) (w 0x102058c4cf09a2 0x1dfc0eb881504ba 0xecc058886b075e 0x25c1a540b18016)) (q (w 0x22a04bc0b1112a 0x8b400580970a5e 0x2c60a985430102 0x207c21980b51065) (w 0x35c22083af03ae 0x20400588970f12 0x6cc57e82cc817f 0x141c16340fd8f8e)))) (q (q (q (w 0x2fe00580bf041a 0x224089cb6700fd 0x2fc283811b90ea 0x26c31e806a817f) (w 0x30461a8ab10d7a 0x6d414c82b3103e 0x22ec45680fd059a 0x1c42035c5fd08ce)) (q (w 0x17ac5e2842f070e 0x69415782731646 0x17f439e876300d6 0x1e2446388750882) (w 0x2042a18031112e 0x2c1f187f102a6 0x8b40948073080a 0x14643124143817e))) (q (q (w 0xea420b83f8828b 0x15245e2837d153e 0x1ac43a81450622 0x4fc22488a500fe) (w 0x1cf407e87630396 0xe442fe88ad0062 0x1fc444b8789118e 0x1cc202800b07c6)) (q (w 0x15d405f822d0252 0x1ae2838143041e 0x205405fc2590275 0x1344446875b0efe) (w 0x3f409f807f0287 0x834039820f0bfa 0xc4035800b0162 0x8b409484050722)))))) (q (q (q (w 0x207405f8786828b 0x2ff205fc8950ec2 0x2240454147827e 0x1ac00581450b7e) (w 0x1fc26b806a82af 0x55c03f80bf02ae 0x576521872a82af 0x5d643484670ef1)) (q (w 0x3f42fb81570061 0x8b40948073080a 0x2c4106820f0016 0x8b40a3814500d6) (w 0x27aa035c14500d6 0x9c40608851073a 0x4cc0f1880f054a 0x2c1f182ad0bda))) (q (q (w 0x90c25f81ae8163 0x224687811281fb 0xfc058840501fa 0x35c23f822d00d6) (w 0x21ca07ec0310016 0x2c407e88c71a1e 0xc406b847f007e 0x1ac202822d0016)) (w 0x163 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,3457015723696180486357195690514553264350076932),(2,2040039),(3,17614015394803177156301048845757890564),(5,704564),(7,119860593524869),(8,732877429989491827101696851973),(10,119860593524871),(12,119860593524883),(13,1335399),(20,1531277205459083332),(22,5152348599965978447694980693164194),(23,896314743211597958),(24,16912449588),(26,657599221734514761),(27,614063296584555773798313009204),(30,846844682090599971607034609671),(31,139649050722388),(32,824225259779063860),(33,96218610172039),(34,9372085500763611988040),(35,628948497970015792572106727509),(36,626461739440857064562397470772),(37,2535563669436711720926666868187157),(38,633899657944387576351117729954),(39,609136323133309965397677637767),(52,172884213733456389944582376280430496358418),(53,140200350220340),(55,136354877866057),(56,657599221734514729),(57,138001326964788),(59,136354877866097),(62,4685909891720541708343),(63,1376296),(64,1121499673254854708),(65,16107044936),(66,940937193163787259717503000632),(67,1491011),(68,14295572532),(69,9298239993616536363060),(70,232751467802138580158089740310),(73,309521583406448604964677025821),(75,5172638445672198872126807694245940),(79,4464494902046164852741),(80,7969961827575354916999),(81,943348697942427512466863464503),(82,10000425012),(84,131954817900625),(85,10000310324),(87,14295408692),(88,1080967274595057716),(89,604180029024738551820859768884),(92,626470505481358977810775334964),(93,14647106643980540108804),(95,72542264354737062150856745),(98,25692293347692855668432917),(99,117655865049161),(107,8322211925),(108,136355549855864),(109,30225949719762040749342724),(112,138554371571901),(115,131956026753228),(118,140204712763444),(119,16107118665),(122,38387564173825980926386238),(123,9445881516149314232496),(124,124825059254940277282226198),(127,4464548966684317646877),(128,77380661366797576711749703),(129,1139542661952872654),(130,1148557008704086178),(133,8892312547007516934279),(135,92367097372727),(136,5192928282312841019316481390469320),(137,16644374641),(138,14056927944257194131473),(140,136355549610104),(141,1116958685869539380),(143,14832672917),(144,1585320400450560031),(145,1585320400853270557),(146,124826276911211769093611602),(147,1148557009375518910),(149,1139537163924217958),(150,1085494518219399334),(151,15503483006),(153,139102516093015),(154,1153058410315055156),(157,37783396411919995790155805),(158,10773348927599370608644),(159,95119098552372),(161,819723859779051561),(164,92370050777141),(165,94569074032693),(168,93693817303195486557298695),(169,139100167503924),(172,15385147554160190070813),(174,12987327545152623050806),(180,1148550408882847919),(181,126457259958368),(183,819750800968704151),(184,115159334475379869035012151),(185,1035923583082487942),(186,116554608599124),(187,1035927981531652230),(196,1967626492090101650065965082468369),(202,96768030212136),(204,127008023060627),(206,38388007003771790615314463),(207,131953677246516),(209,11275214951),(211,115465033918169381509677135),(212,37783396461465091195731988),(213,138551150108725),(214,3579082729299831611423),(216,1121500773102043188),(217,102266259734690),(219,1711436584051941421),(220,1040449725718405255),(222,126035128795205474451865645),(224,9408965512754818957487),(225,17114259603),(226,5192928284428498146678623201370274),(233,34714589280603734820910517639747030789938330664976),(235,3579082729299630284831),(241,1139542655241158743),(242,1121515068699172936),(243,131951194325124),(244,1040442027324833961),(246,23386869879908244946244477530501334830469677375540),(247,109959283794016),(250,1144046260170244217),(253,139102583201892),(262,12282388532),(263,12550823988),(264,16979746868),(267,76170222796995589455650866),(268,562996686424023069),(273,93091014604860055328464916),(276,103914923008052),(278,103365100077108),(285,11437841579752894668822),(289,116556286443604),(291,139104395952301),(292,104465886920854),(293,819708464871432246),(296,1720444885033271358),(297,139102583947292),(304,6287809439160762819127105703559172),(308,1148550411634475177),(309,1966243),(310,9076798002144061571207),(311,11363739317949035880468),(317,140202094755926),(323,954873078675644488),(324,12685107252),(325,136347495751753),(326,13422764060),(327,12684992564),(330,16711024712),(331,1153061707843035311),(340,37783433413500032092930077),(342,139102583201888),(348,14021056788617746849869),(352,1531277205459083284),(355,1116992771199787093),(359,1107986124788383891),(360,262473514794756239832910438404),(362,421967748977118176718304515290640926556164),(363,81922609545268),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(369,981897982156275784),(373,11953940561512800755716),(376,112163609419908),(377,116561924366468),(379,140204712902839),(382,12617996332615961337863),(384,12027736546106405347334),(386,15385156583352630517813),(387,8523368657784785150085),(393,115460901847496871576870967),(395,103372529090547124091396151),(396,1035941177416278150),(397,1035945575865442438),(399,76774685319492786333327410),(402,14130777986340381007925),(403,1098999269854716051),(404,16711032928),(411,14362280022),(412,15053020595190753755202),(414,923326993851793540),(415,7895778489426351145013),(416,14462814841979846115358),(417,932334193106534532),(419,16108011641),(420,986377388634980484),(421,11275280480),(422,1531271707766267924),(424,39189333986519381820540962034229960721844146724917),(425,116556353642580),(426,16712081623),(429,972890232944377992),(430,9150589484786903531640),(432,571993587560353594931449725014),(434,11275280485),(437,139102583947294),(438,1153061708313092311),(439,103915527094324),(442,15237582624165011775561),(445,9445881502405955821775),(449,76775644802406543086329948),(450,16980090932),(452,1384611),(453,63477573991950504935607605853692813374),(455,16712114228),(457,7821991492239919349815),(460,569517707961699957207395778693),(465,9002984002601856082053),(467,4990042272347110913954846665138228),(469,127005875388551),(472,309514329740872988338164064278),(473,138552692973661),(475,1540282755446136851),(477,16980549684),(482,16443416628),(483,240188780772717486580787871764),(485,9076770979996407218326),(488,12987408617642497114184),(489,38387453493361539474432020),(490,1157561459850313848),(492,990910679573102740),(495,132504641413284),(496,9261364524272049627284),(498,3099179117818564100100),(503,73752592523266991143714902),(505,1144046262788145343),(506,1148557009576452269),(510,77077544396112542662516937),(511,999917878962077846),(514,135802303709236),(519,1121512862964834388),(522,140754200207561),(528,14094442976435948740702),(529,12987016787981435641873),(530,76170296588540364503285812),(532,14832582811),(533,76775866316508948531298454),(534,136905708208180),(537,140200014692404),(538,900800198816596089),(540,9408663730892552978484),(543,132505379209300),(549,15385147574503235821645),(553,14832795855),(556,9076770962401871954055),(558,119687567288493311217205314),(559,9002812841072843104308),(560,64986477986650878703484980),(568,1107986125593870486),(569,572004985190408223),(570,117656200880214),(575,139100503048244),(576,1148557009375043636),(585,1139531116745236680),(587,126457259958300),(588,136346220625993),(589,4649875535183940688171050070668623021823328276),(590,4665268683392963970630506680410141),(594,1080973873946501174),(595,9445872512247319035956),(596,1071983720075411639),(599,76171514096172176212852932),(622,38388006967746292936835159),(623,544988887534764088),(626,1040442026653720711),(627,9335088446873300566118),(628,1711436585126035507),(630,9445876983410950799533),(631,12987079838376689066064),(634,139096341905495),(639,7383638928809866882731962423148564),(640,1148557009375371469),(642,959382182840803380),(643,17114800180),(644,116558232870965),(647,846825948168123464490605592598),(650,33853944789817235360546820),(651,13503521126143398363182),(657,1148544913740849359),(660,1148550411634589886),(662,1144040762612105337),(664,1117019159478738985),(665,38388006967742993730805780),(668,131949516292169),(669,15436029982),(671,116009483796532),(672,11437526291494960676886),(673,117110606282804),(675,1112506219439128628),(678,14295523380),(682,9002812841072843063348),(690,124807321936022),(691,1139547611097391305),(700,136905708412980),(702,127005875314740),(704,761199605618606133),(706,138552828133500),(718,9408979023553701060770),(719,136903426236500),(720,1107986125593895081),(721,9002835359620735737908),(722,1148550411634450594),(723,17181909208),(726,117110270623796),(728,136903694671924),(729,9445881521099398504638),(732,1139543208755478580),(740,116011228913830),(742,77380587633871627583193260),(745,1139548161054703836),(746,1080981566433968201),(748,4686036011202275409976),(749,141299526451350),(750,9372062999811999072341),(752,93090424327065744735379485),(753,93696437038094278304456726),(754,5192905997880718358037614736834726),(760,9408924967162288111778),(761,5030334716634962284323409322647572),(764,38388006895683749955411997),(767,74957828417530803249389599),(771,1751936540138848260),(772,1585320401457291293),(774,1787965337157812228),(775,2535600815799467865425403315675189),(776,1751958533056086060),(777,1823994134176776196),(778,1148554809076801686),(779,131956832010361),(780,37783396461462342416760888),(781,38386973855493776128655380),(782,12581242467603137863709),(783,3547445),(784,963839045975851093),(785,3547409),(786,1117019159478968361),(787,3252501),(788,50478740939424735659728916),(789,81919253839900),(790,49872802159499779833765908),(792,1148522920622260386),(793,3514653),(794,3547421),(795,3383583),(796,117655865188438),(797,1135007165749575733),(798,3547423),(799,3252517),(801,3350821),(802,262474118076930293647676858374),(803,3252519),(804,252559716987521837668862312452),(805,3547433),(806,1769972931565568044),(807,6936816843473492813817582807203844),(808,1783483730447679532),(809,5192923331761572853442764531343492),(810,846769648611401780),(811,76471494827579022517133364),(812,14942340130748496445506),(815,9298113876332685008950),(816,37782326446705681499455508),(819,3383607),(820,954863183070994486),(822,1144053407936053374),(824,139102583947280),(826,3350841),(827,129661795582611912733114394),(828,32038784983802034472189980),(830,69825431593047),(832,3187007),(838,3252549),(840,3219781),(844,3285319),(846,15436029993),(847,1117024662405972009),(850,3318097),(851,3318111),(852,140200014921878),(854,1884323),(856,4686036004055584063548),(864,80273342496868),(865,900800198816596040),(866,954843394345042004),(867,1134987379439861884),(871,1080917242319282206),(872,1143994578694602878),(875,963850593599782998),(878,819735405523927094),(881,1135039055815188553),(884,1112515566226948150),(885,1035908187637710950),(887,80273342496864),(888,9408979022454189777058),(889,17047478477),(892,633902378470284644474674446456),(900,13422764073),(903,136905708183753),(904,1117012568181407864),(908,4686035998008270356542),(909,544758907138963734133501657220),(911,115758115607833857006813206),(914,138544975421456),(924,1035937872303890513),(935,1040449725517078711),(936,1116993323036344440),(948,74960817064825511073480744),(949,1108007568553976006),(953,65289927314015301590376580),(954,80273342496798),(967,631424382328659081766752018552),(974,140204444410069),(978,1040450275608510599),(982,9445818460256972906672),(985,11437526295343385714710),(987,17114325164),(989,69823436031058310629335175),(990,16913244367),(993,31133566511758590756855830),(997,11437373169657520111635),(1010,77380661429853468113625260),(1016,67),(1017,42540427933790804778730343865813475538),(1020,4612122914325856165917),(1021,12544348973407935283220),(1022,4686035998007800537108),(1023,1035932929870848134),(1027,4685909894469454905366),(1028,132504641413286),(1036,9335151512112028041378),(1042,140200014823574),(1045,93696437038111870624899103),(1047,9408663734191759048854),(1048,972895729294057607),(1050,572009935073116215),(1053,9445881516151260635312),(1054,860288146155643045),(1055,68623971425745345577507974570825662468),(1057,65289410674555409059086468),(1059,1116972980930379896),(1062,945896811412547764048678862926),(1070,139100905914530),(1089,633901773675207329297907171490),(1097,604180633598387393466497302676),(1104,9408947495606255190178),(1109,1071983717189468310),(1110,132503634845858),(1116,1148550411634221218),(1118,8043748802220925706402),(1119,208924121587804),(1120,1080932637562642525),(1129,12618036868861838114889),(1130,14093884498192558907423),(1131,1540282755446382614),(1132,14094852773211485429791),(1133,9408974517204623425708),(1134,1720444882952806462),(1135,3383639),(1136,14093884498192760234015),(1137,3416445),(1142,1108016365720461478),(1143,130857387319462),(1144,1153061708313116883),(1147,945879886450947027661186392086),(1148,12987079838376689000521),(1149,1540282755446104086),(1151,93694961032856553415680031),(1156,3383679),(1157,37783433305411993446514748),(1158,38388006895683748747452445),(1159,38388006873161902185701407),(1160,8523368653936427344008),(1161,9076883578784056991945),(1165,136903760969800),(1166,119305065365576),(1167,119305065463880),(1169,1148557009576755388),(1172,227799103071384261606796066828),(1173,141303955308668),(1174,2271904730338006202848682145497134),(1178,4685968444013859700798),(1179,1585320400316342301),(1180,136354877866025),(1181,119303454769224),(1183,141295700902008),(1184,36572293687334791633207316),(1185,3416405),(1188,1148550411634475184),(1189,11363739315200122454036),(1191,4686035998008136097852),(1192,3514721),(1193,9076622338665963864214),(1194,38388006895682650443800607),(1195,12986944728738600394823),(1196,8523368657784919367830),(1197,3449173),(1199,7933005284632488460420),(1200,29319919527918515348176916),(1201,29319919527918515213860884),(1202,626473529124141192270933729400),(1203,9445881522748867313852),(1206,15436030048),(1207,93091900048575593386975273),(1208,1148550411634270370),(1213,900801844728102964),(1216,1116974629257904180),(1217,1153060608666992819),(1218,139104663568468),(1219,4686022487209253724191),(1220,1080945831702069300),(1221,23690420280),(1223,136347495505961),(1228,1107986125593690175),(1229,122060220833975),(1231,7748722306208515335563014614532116),(1234,13422764128),(1235,544965795038658580),(1237,139652338819167),(1238,118211795378312),(1239,314474552489409743442361442333),(1248,1148557009375518882),(1250,100617059377302),(1251,117659959222405),(1253,3514709),(1254,132502493888648),(1255,100615448461398),(1257,22885113912),(1258,16107765881),(1259,1720444883154198590),(1260,116010759012502),(1261,1116961435118477405),(1262,1819512527466643500),(1263,140204444647640),(1265,138546787524711),(1266,12987079847173117173777),(1268,15237582613719651172374),(1270,85838345315539249942134796),(1275,127005875388591),(1276,14020097521897922011165),(1278,16712122581),(1279,2150128559605231334346751075393563),(1280,1116992766971650089),(1281,9445877012551230136485),(1282,1157562007659987028),(1283,118756382793749),(1290,1878069770264928316),(1292,4612235510914415722556),(1293,11363464596172743024676),(1297,11437260579666835972134),(1299,5172618633494152180603390147264674),(1300,3166850113202627131669033295454382120826470417),(1301,77380587633871624093409445),(1304,12544222866021097578525),(1305,1139547059529613432),(1306,4612172460519632535612),(1311,4021673968383801278492),(1312,1153054011731583152),(1313,1585329197751697425),(1314,16711868629),(1316,2271904729128305565936462770585606),(1323,140750106255527),(1325,1080973870121197640),(1326,9445881518900643741918),(1327,389300641935232441916208542080267184160785),(1330,3547447),(1332,38085074311364760144543774),(1333,140754200223957),(1335,116556621946973),(1338,2576106208444534829790038315163670),(1342,1711436584052219964),(1343,15385147560759206117436),(1344,131953610137654),(1347,1720444882952634419),(1348,4612235510914549719069),(1352,4685909894469455069254),(1357,9002984002601855647837),(1358,12544348966810663755796),(1360,74958086852117661686865951),(1362,9372080965826292457557),(1364,3579091736498750930966),(1365,972895730301067411),(1367,124826276812127629019258942),(1369,226505905651792),(1372,131954818097180),(1373,314474552673922235021151223861),(1377,17181909193),(1382,74356280534697629862477956),(1384,119311306784854),(1385,139651399532665),(1387,31133234447846165530722324),(1388,14093884498192089145375),(1389,14429905059),(1391,17614238573117500627372516487536672799),(1392,31133566520768538924982345),(1397,4686035992510107934751),(1398,140200014921894),(1399,8781551007874012880937),(1400,1035945576267300947),(1402,7859218307238809895077),(1408,1720444885033271343),(1409,131949516423209),(1410,16107118633),(1415,69520835587228885514117270),(1423,4686035992510107918365),(1424,126456051998774),(1426,100066833408054),(1427,1135007169977704471),(1428,139652943814862),(1432,13422764062),(1433,13422764145),(1434,109963377582134),(1435,954873080286322772),(1436,116561655308372),(1437,138554572243065),(1438,131955623403604),(1441,138551887888505),(1442,127004733988935),(1447,9335034403677772824780),(1450,9445881522749001294014),(1451,136905774579814),(1452,954832945628569655),(1454,1585320401255964703),(1458,136347495833641),(1459,16643924009),(1460,1585336894333083677),(1461,14093884489946423025695),(1467,117111478468741),(1469,119860593524832),(1470,1040453574143418569),(1472,93694961005834405560000519),(1473,38219787826193520468763713548881821830),(1475,9371513496330056687701),(1477,208924121587772),(1479,4464526443738177241144),(1481,1711436584052031547),(1483,1148557009576886460),(1484,9408979022454189424813),(1485,9408979020803647135934),(1486,9076798001594171465878),(1492,999917878961954963),(1493,77380587606845629893542076),(1495,141295700902000),(1496,8523364146485690171526),(1498,1071983720075550921),(1499,9408924972110828986569),(1500,108312969494662),(1505,33854018585804027250196524),(1508,118209782268051),(1509,819717261098623030),(1510,8523364151436378710183),(1514,1153024870982221999),(1516,1116985626119446648),(1518,15827729787694709129230),(1519,105015642783906),(1520,118211661512887),(1521,120960574890117),(1522,15436415097),(1524,9150670547930928717944),(1525,73752444949314404957192324),(1526,1022421581635739802),(1527,37783470270965980770877486),(1529,1144052852139499615),(1531,9076901588234025877654),(1534,16107503737),(1538,9445881521099197178046),(1540,1108003718115508390),(1542,106390158108042179981795401),(1547,7969948313477736104068),(1549,314466089897960452498068529174),(1550,8855410046163284967560),(1551,69823657410009289765077124),(1553,7969948317326429987014),(1558,1720444885033402462),(1560,1116958685869645905),(1561,1144046262788169902),(1562,12618009843415648755743),(1563,1071983719337238694),(1564,4686022487209388245054),(1565,954863736451006548),(1566,1585336894333091871),(1568,1148538315999994054),(1569,9408947495606859612358),(1570,116556353560660),(1573,126451958153257),(1577,16712081624),(1578,1585320401457192977),(1583,42540427918933105754469548990692835390),(1584,16711852215),(1586,4686035998008270037021),(1587,1148555360108077278),(1590,309521886228244376420044210193),(1592,1040435979809603750),(1595,3579091739247999860758),(1596,16711852221),(1598,37782510954696409709248534),(1600,4686035998005518393373),(1601,139653412798585),(1602,1135033563357347961),(1603,4612122919273994035229),(1605,819721659077828661),(1606,13423149177),(1608,38388006967745193425223765),(1610,3579091739247999885334),(1613,138553297944785),(1614,8486470664937690030214),(1615,4990042280206309504225034221305990),(1621,1148550411634393254),(1625,118210252169382),(1627,4686036004055785652309),(1630,9003002018649834406021),(1632,4686036005155297280085),(1635,9335169515514951745656),(1636,16712081609),(1637,113945944395045975534002214),(1640,9076770979996205637767),(1641,110512731136164),(1642,9445872513900345131181),(1643,12027736547755672788998),(1645,65289927088805083517845558),(1647,138553901154425),(1649,134702926586022),(1651,206716306645045),(1653,1711436585126027349),(1654,9076798001593970114583),(1655,3006791),(1658,1035941177416278183),(1661,17181909205),(1662,9076770979996205965462),(1663,16980582613),(1664,9002984002601856114836),(1665,2150098843603716459575852614696964),(1667,990910679572619397),(1669,1040453574143418566),(1670,16980582615),(1672,9408879927867479834831),(1675,819701865049923605),(1677,972894627567829125),(1680,824248351939559476),(1681,1116958684795887703),(1685,140204444647625),(1686,74962477438447873818656888),(1688,14093884498193632993367),(1694,1040432130780577942),(1695,1116958684795871317),(1696,1116958684124471319),(1697,15436677241),(1698,140204444647573),(1700,16712081621),(1702,7379517332450462810184),(1703,69516998200531961523093559),(1708,1157562008867946598),(1710,122610379292876),(1712,21103786620225480697445307646606786604),(1713,69521204585161854402232454),(1715,8892371099300633583799),(1718,38085074311364760010285086),(1720,279805582297442758076450619465),(1721,74960115971435126881706066),(1722,12987016787982040137745),(1726,60450977016729465528950815),(1727,900766659550552085),(1731,54981286076437),(1732,140754199248968),(1733,131952670613532),(1734,1153058409240379464),(1735,1143983580289343509),(1737,767586900635487151066496557109),(1739,8892303534860459884680),(1740,77078356138431724748464290),(1742,37783433413500033770684472),(1744,8121098336),(1745,16107118688),(1746,9076820523440800456902),(1749,140204712779959),(1751,135252212474006),(1753,14905446626656480772125),(1754,1022608294668062850242652594198),(1756,93091014622876103441031209),(1757,9150490380853069152296),(1759,1139528367697477686),(1762,17614339905927684190041041413173665798),(1766,34155954870293305093595158),(1768,1531274456545533971),(1769,42540468476322859470383818767812706438),(1773,65289410579971019784634500),(1774,8892303538159263228040),(1775,1035927977974112310),(1776,1035937877672796214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d842d584490705 0x27f207ec8cb112a 0x235440f4145880a 0x2b643c041478f12) (w 0x51e0a38005102e 0x112453781450ec5 0x51c3908951181a 0x5160058465097e)) (q (w 0x205c3c0849d0eb9 0x106c2164147800a 0x1d4c22484dc82af 0x2c202814702ae) (w 0x51c163811a828f 0x225a08dc00b028a 0x6b208dc11b0652 0xfc44d878d170e))) (q (q (w 0x2c07e811b1046 0x46e058806b045a 0x21d445284651921 0x150c44b88c7119e) (w 0x2c08d820d0102 0x2ff2040c0b100d6 0x16fc040808b0112 0x2052040c00b0162)) (q (w 0x2234454885700fa 0x225c12c84728117 0x211a058c77d1026 0x2bac59a411b886a) (w 0x2ce40a2cad31662 0x271c5f58875028f 0x2c03583e301be 0x55e10685750ac2)))) (q (q (q (w 0x1e243b18449130d 0x32340bec5ab103e 0x1074044807f0162 0xf8c01f815701d6) (w 0x8b4106800b00d6 0x55c0a285dc82af 0x834035800b07c6 0x4cc59b84f4828b)) (q (w 0x1e24060880682af 0xa640ab881f112e 0xfc2e782cd086e 0x51401880d70c06) (w 0x1584107820d115a 0x204116812900e6 0x22920a2c00b00d6 0x11e44b8875008e))) (q (q (w 0x32408d86551919 0x3ac023814708b2 0x54c2a18031083a 0x1ac20283e3028a) (w 0x224059411b8016 0x4fc02f40b3878a 0x1014106845908e2 0x51a09fc22d0056)) (q (w 0xac005806b0166 0x3a406e813f045a 0x5f446740b38236 0x4fc03580b3112e) (w 0x2ce08d80e901ba 0x194c028865717b1 0xc41dd82110c06 0x2c08d802b0166))))) (q (q (q (q (w 0x2ce0408073045a 0x16ac4d583b31871 0x10142bc80b28237 0x22443440b38102) (w 0x204c0588aeb00fe 0x2c6005889b0efa 0x238415280c10e3d 0x1c6209fc779101e)) (q (w 0x1a43a141458882 0x14ec272877500f2 0x1fc43c187890efe 0x2f0a034c00b0ffa) (w 0x6fc13183730942 0x253c5488069054e 0x11040a28cb71982 0x2240a6813f075e))) (q (q (w 0x14bc32a88090406 0x2c400583e31356 0x1ac04080b31992 0x194404d860c80d3) (w 0x7841318a3f0076 0x31dc03d84e1037e 0x32dc660894f1522 0x11041d787190ffa)) (q (w 0x1fc0a1817c80f3 0x2cc66480b100d2 0x1a6005806b0102 0x1e345c380c11929) (w 0x26ac0348823007e 0x2c11683e30162 0x1ac04080b31992 0x1042a1804680d3)))) (q (q (q (w 0xc742978069041a 0x2040598cc90016 0x2e46df406980d6 0x202432985051466) (w 0x15d410782bb14ae 0x16e423f8153059a 0xc406b83bb0c06 0xf8c0598cc900d2)) (q (w 0x8b409480730016 0x1f12034c08100d6 0x5c0068013086a 0xe143f289d480d7) (w 0xdbc1638069051e 0x2c03482c500d6 0x1ddc14381d680d7 0x3532039c855101a))) (q (q (w 0x141c0354081875e 0x2ce1c78d2a80d7 0x2c0f48347058d 0x4fe0598289051e) (w 0x1fc00584d7058d 0x2cc18e8083027e 0xe143f2836e827f 0x4bc3564143851e)) (q (w 0x4bc4568142825f 0x1a4144806b027e 0x50c034406b8bae 0x1a4144812f115a) (w 0x30463e412f8bae 0x5d43bc8a6f027f 0x9d40058869101e 0x14fa0a1c3850062)))))) (q (q (q (q (q (w 0xf141ec83db15ea 0xc426b80be828b 0x50c044807f070a 0x2c034806b025e) (w 0x171c27988a4817f 0x119c6ba86cb11c6 0x1e2439e88c70892 0x33ec05f88970ec6)) (q (w 0xc413a800b0286 0x1a4035812f070a 0x16ac2328c6c80d7 0x2fe43c873114de) (w 0x207c46789550f11 0xc422483a109ae 0x9642ec412f870a 0x4bc39e87410e56))) (q (q (w 0xe1401882750892 0x4bc6c58762825f 0x2fc0448cfb00fe 0xe1401882750016) (w 0x135c44b40bf8a5e 0x21a40448cfb00fe 0x243c3be40bf817e 0x226c4098759089a)) (q (w 0x1ac05f82750016 0x4be03483850062 0x171448580a31795 0x28e22085ab08ca) (w 0x194423180bb18ed 0x2fbc27b82c1004a 0x28d44a18a7f0b5e 0x290c1d086cb1432)))) (q (q (q (w 0x28c46188230e82 0x2fc1d7812f0882 0xc413a800b0fe2 0xdbc0e8806b070a) (w 0x28e034852f04d6 0x1d34044810f08e5 0x253c2248a6f0e86 0x2c1c2803104ea)) (q (w 0x1e34224813e817f 0x26ac05f88230ece 0xc413a800b07c6 0xe1401880b1070a) (w 0x233a058c06900d6 0x225c40f8763135e 0x9d400580b10f12 0x1ac03483850062))) (q (q (w 0x46c5ac880e8163 0x1e61f189ab00f2 0x21e43a081890f19 0x26ac53780791046) (w 0x1f0c045407987c6 0x1df4447844d0182 0x1e4409875910d2 0x1414a8cc919f6)) (q (w 0x1ac05180fd0162 0xe14018800b0fe2 0x1ae03482c900d2 0x2f7c0d880df0b61) (w 0x22e034806b051e 0x7b406f80331ac5 0xb1402384330b22 0x131c43080590592))))) (q (q (q (q (w 0xf8c004808b1162 0x2f7c1c280310016 0x34841b789f7051e 0x1fc035820d00d2) (w 0x15641c78d2c808f 0x1a414780470aaa 0x1d42023c06b041a 0x27142ac858b0b46)) (q (w 0x34841b780470b42 0x11e035820d00d2 0x14bc6a1831d0081 0x22e035819f0afa) (w 0x1fc26b84db0081 0x1ac023808b8116 0x22e045806a808f 0x31e402340a38516))) (q (q (w 0x1ef45c140b180d2 0x2bd4212845f074e 0x218448e8547028a 0xf0c1c2800b07c6) (w 0x2f7c2d68089078a 0x15341b789f7051e 0x1ac1068069008e 0x22c2044c0b10116)) (q (w 0xdbc4fb80b10146 0x83403480470a9a 0x11e044808b00d6 0x10cc01887fd119d) (w 0x1d4444b8a331302 0x24400583e30082 0xa5402380af0156 0x1ae61a878880d3)))) (q (q (q (w 0x207c16086ab11be 0xa540238091112e 0x226005831d00d2 0x22e0d1807f098a) (w 0x2e4018813b0ef1 0x21a440780a384b2 0x1a404589810c56 0x1fc0d182950106)) (q (w 0xc7402380af0016 0x2bc62289808117 0xc7402382950163 0x14ec5758c828173) (w 0x404480971642 0x273411480b901ae 0x2c14a808300d2 0xc7424f8047015e))) (q (q (w 0x22a2044c08b00ba 0x2294059841b03ca 0x11c05784bd096a 0x11a044c089063a) (w 0x129c216408b8162 0xe142dc80e50092 0x167c407800b0036 0x22c3028047015e)) (q (w 0x16ac4c387788037 0x262400d80310766 0x21a4044897b097e 0x2bc045859f101e) (w 0x351443c401b808e 0x2bc045838f0036 0x1b2c521401b808e 0x14cc25f88548093))))))) (q (q (q (q (q (q (w 0x20403c889b01ae 0x1fc407285b113be 0x22402380af0122 0x2c00d800101ae) (w 0x29bc30d4079871e 0x19f4469408181ae 0x1d641a686ab11be 0x11c05780910102)) (q (w 0xa5417c801b075e 0x226a045c00b00f2 0x25e1c780471a8a 0xf8c07289df1355) (w 0x234c1c780470016 0x25c16086ab11be 0xebc02380910116 0x1e414a800b0036))) (q (q (w 0x1e629688ce8037 0x22424f8d4310c1 0x130c14540898036 0x227200dc0890036) (w 0x6c101819302ca 0xd403f89d500a2 0x2ac18e84cf09b6 0x1cda044c047014a)) (q (w 0x110c54e89430092 0x11c048875b111a 0x132400580d7075e 0x353a024c0890106) (w 0x2bc447881714de 0xebc06b801b008e 0x22e005852f00d2 0x2c9204bc1651011)))) (q (q (q (w 0x250c37e859b04b2 0x274a058c07f0582 0x1d644098a9d04b2 0x24404b807f0162) (w 0x1a41d780d7008e 0x124045800b0a5e 0x14403f408b8112 0x2bc045807280a3)) (q (w 0x14bc03483af008e 0x1ce00580890092 0x1b7453781d70ee9 0x14bc03480730dde) (w 0x2bc05580890092 0x35c1d78047014a 0xdc48f40498016 0x2bc04b87bb118e))) (q (q (w 0x2ac423800b01ae 0x6c4588047014a 0xde0248113063a 0xebc01b80691ae5) (w 0x35c0248763089a 0x12444b800b063a 0x2042328956806f 0x25c4035881e80d3)) (q (w 0x46444b8069119e 0x1aac4a188df0d96 0x113401b8861069a 0x1243e287631162) (w 0x6c02380af0122 0xeaa01bc00b01ae 0xd4c1214049841a 0x11c05780370036))))) (q (q (q (q (w 0x90c044897a80d3 0xdc02380af0036 0x1fc051886880d7 0x1a44c4806b012e) (w 0x90c4368049101e 0x2c01b862b05ae 0xde00d8047015e 0x1b2c2268c3d0f01)) (q (w 0x21b4048834d1286 0xf8c05784e70062 0x2c023875d0b32 0xdc002801b111e) (w 0x2d5c07281348017 0xdc002800b1ab2 0xf1a005c0470036 0xb943c084670e72))) (q (q (w 0x113418e8005113a 0x14447800b013a 0x146c680050eba 0x17ec6c4401b8bf6) (w 0x296c30e83c8806f 0x2c5618d7f0ea6 0x11e14a852f0bf6 0xde1d780370882)) (q (w 0xdc00d84b90efd 0x2b846c38ad68093 0x2c02484670182 0x1a622080370036) (w 0x116c05a86150e99 0x1ae3ad8ae10f86 0x234c22d86150495 0x2b5c35580b511be)))) (q (q (q (w 0x1a4035809d153a 0x6c1d7800b0882 0x3040244069806e 0x234c22d86151026) (w 0x2b5c35580b511be 0x2c04e844d153a 0x1a401b801b075e 0x1d6a00dc0690eb2)) (q (w 0x1d4c3b3846515c2 0x110400d80050eba 0x13743b340378eb2 0xdc18e82950eba) (w 0x6c00287590882 0x6c58f889a806f 0x22a2024c0370016 0x27e445a82950972))) (q (q (w 0x6c00289cb0e2a 0xebc00580371462 0x13cc45440698092 0x1c544fc80690b8e) (w 0x11340248a311396 0xebc00580370502 0x14447401b8036 0x1261e181e4806f)) (q (w 0x17ec6ac84b51151 0x2a22034c0051586 0x4442a7875308b6 0x11042fd89df008e) (w 0x124034885510ca 0x162420980050016 0xa542cc801b066e 0x12623685f8808f)))))) (q (q (q (q (q (w 0x132c1ce87f90eb5 0x1fa034c0470016 0xd5419b406b8976 0x11a00dc5990036) (w 0x12e445740738996 0x6c023800500e6 0x1a400dc01b1146 0x11c25f801a80d3)) (q (w 0xf4a00dc069006e 0x1d941d98bf3013a 0x2c1e185d70a1a 0x343444c80051166) (w 0x6c2cc80d7066e 0xdc49585a6806f 0x166406b83370826 0x314c46440378036))) (q (q (w 0x104c6868037008f 0x166400d80d7066e 0x327466885da8037 0xb201bc3b901a2) (w 0x1c844a8848b086e 0xe7401b882116d6 0x232428686ad10c6 0x22cc4688a6b0c0a)) (q (w 0xee43c5879d17e6 0x343400d88771132 0x1c3c00284130b12 0x6c2c48d0d10ee) (w 0x18144f188c8805b 0x161420a80051166 0x12fc0234037805a 0x22cc20c803710c6)))) (q (q (q (w 0xb601680050b0a 0xb201bc7f30b95 0x2b0c428404799fe 0x90c3008069897e) (w 0x6c023802d0b32 0x16640238243081e 0x10fc439402d8036 0x90a023c5990036)) (q (w 0x6c2cc804700d2 0x12fc48d81e480d3 0x6c1218069140a 0x34c2023c0470b32) (w 0x2c25a888d064a 0x291419b850d005a 0x11a034c599008e 0x2424189407398c2))) (q (q (w 0xb400589f90e1a 0x1a40028073102e 0x223c03480050eba 0x11a034c00500d2) (w 0x2a42fc40739a92 0x1e1c236800b0ec2 0x1a414a831d00e6 0x1cc44a402d805a)) (q (w 0x232a016c069005a 0x10644ef802d1a92 0x171a034c0470af6 0x1052039c2810892) (w 0x2064328cd30596 0xb445a84c100d1 0x15ec20c89df000a 0x1a2044c07f008e))))) (q (q (q (q (w 0x1401688b5097e 0x11c2bd841913be 0x277c016803f0102 0x6c023857b0832) (w 0x378440f401b8112 0xf2c412802d92be 0x33c00d858f19a2 0xf5a023c6ad19b6)) (q (w 0x1bcc4af8b2905e2 0x11c13683cb19fa 0x26b43568cdb019e 0x113c08f810a808f) (w 0x52c02140699032 0x207a021c00b0342 0x6c02385971642 0x1b7456d8cda808f))) (q (q (w 0xf2c566802c8103 0x1e9402385590ac2 0x6c0408013019e 0x160403f402d935a) (w 0x350c45888a50976 0x156466883cb12be 0x4c00589ad0036 0x2182023c0cf0f4a)) (q (w 0x1e9400d806f80de 0x2260c8807e8103 0x20604087a51a85 0x16044e682a50c51) (w 0x2f9429d8c83068e 0x163c07580910016 0x4c4d6895f0796 0x12d4463408b819e)))) (q (q (q (w 0x2294075804300d2 0x1e24152890d119a 0x116c0058763112e 0xf2c2c788cf07fe) (w 0x33c00989ad12be 0x22c4452806b0036 0x1e9402380810116 0x376a021c02d0036)) (q (w 0x26b402183610d5a 0xd82023c41107c6 0x1a620883e30332 0x11ec291856b18cd) (w 0x9a41af8b7b00d7 0xdb43d788b91076 0x12ca040c5190bfa 0xacc2b5840702de))) (q (q (w 0x14a463388f1056a 0x163428c847b061e 0x16945bd408b8bfa 0x17f41b680810116) (w 0x1262040c7af0a32 0xf7c1a5408b800a 0x22c42a85450396 0x1ebc45c85fd0a32)) (q (w 0x223400288970f6e 0x25e06080f88117 0xdf42a480e10599 0xab43d788b90676) (w 0x17f428c808b0a52 0x11f400288970102 0x22c2f585bb0a52 0x2042fe85190b1a)))))))) (q (q (q (q (q (q (q (w 0x2edc1848da48117 0x34421c40a38b1a 0x3045ee866a814b 0x73a054c46711fe) (w 0x24343b140ab8402 0x2c236801b054a 0xb4409c825e8163 0x88411283cd0cea)) (q (w 0x3cc54388dd0672 0x27b408682a700c2 0x18d4484895b1452 0x1c4c1cd83950c3e) (w 0xa042fc87170e1a 0x17fc39e876313f2 0x22ec3f884410162 0x2c048846d0036))) (q (q (w 0x331c4b285ce8163 0x2e62818cd48167 0x36fa05fc02307c9 0x376a070c8110266) (w 0x1fa072c05d0822 0x159c42380f380e2 0xe241b240f983ce 0x3f600d88470d82)) (q (w 0xe2403f410b85b2 0x39426786c2821f 0x211c07e86c101e6 0x211c09986d70036) (w 0x3e2079c6c70036 0xd240798b4f01ca 0x1b1c07e8343067a 0xd0c19e834905c6)))) (q (q (q (w 0x1c42072c03501fa 0x3cc5a780e51a1a 0xd0c19e86c70692 0xdf41ae40e581fa) (w 0x28620880a081e7 0xff207cc2551b71 0x105c1d140fd88f6 0x44e15a81688223)) (q (w 0x35a08dc2b50381 0x112c06b411f9576 0x4d66d78952825f 0x24b2002c0051b75) (w 0x17d40e2413b89c6 0xde2bf8036827f 0x1fa003c7f1000d 0x7fc03f414383fa))) (q (q (w 0x5060a0807e828b 0x1fa0a3c1f700fd 0x7e403f41538406 0x17602e807e82af) (w 0x1fa02bc05700fd 0x56c03f405580aa 0x57e0af807e82b7 0x1fa0b2c16500fd)) (q (w 0x16c03f416382c6 0x5a60c5807e80b7 0x1fa0b0c16100fd 0x63403f416f831e) (w 0x1fe0c9807e82eb 0x5220b9c17902e5 0x5e402f414982f2 0x5e60a9807e80bf))))) (q (q (q (q (w 0xcba0c0c25b0015 0x62e208818980ba 0x63616d810b0d86 0x1b020c7c0e30329) (w 0x105c1974191896e 0x42c16d8169086a 0x12bc42341698252 0x3942df810b02d2)) (q (w 0x4a41a4833d05ba 0x5a62c68c428253 0xb6c0b481910dd5 0x1320c8c1e705be) (w 0x105c0c441938566 0x42c08782db086a 0xe4003419f80e2 0xd601a818c800f))) (q (q (w 0x242c4b0821b1315 0xe342d5846509de 0x1740c8832d0da2 0xb6c08584cf0d86) (w 0x1b5c1d780e50882 0x2c038810f006a 0x1bbc360819f0d8a 0xd400d8846806b)) (q (w 0xe60b18248806b 0x1c602b8bc90069 0x5e2072c14b0061 0x17403f402b8056) (w 0x2d0c01580e5028a 0xae45384d11676 0x13445a1805d02e9 0x2cec0a9802b114e)))) (q (q (q (w 0x2f7a015c8a709a2 0x3960448c710282 0xd2085c5971811 0x55c0d9418d82c2) (w 0x105c1cc4145828a 0x17419841578012 0x67e0b18aec8323 0xe2a0d1c2570015)) (q (w 0x92412782990ae6 0x16540b18db5016a 0x5d20d6c90911be 0x14402141af8282) (w 0x58406a82488363 0xf2c67e8b0e81ab 0xd20ddc5970772 0x178c40941c1814e))) (q (q (w 0x6ea0e2c0b501a2 0x1740ca41bb81a2 0x73e02b8d1a839b 0x33606681611049) (w 0xf2a0ebccd102ed 0x326c19541e1993e 0x24418804283cb 0x7143be40438772)) (q (w 0x241dc81b0838b 0x25b40b181788363 0x79e44684d11b46 0x52c0d9821301c9) (w 0x1fc0448143028e 0x58c4ec40e582c6 0x5120f4c0d10e9e 0x7b6085807f0426)))))) (q (q (q (q (q (w 0x1ebc5bd88bd1b2d 0x7ce1c08cf483e3 0x1c20f0c3b903c1 0x7ac0b941f782c6) (w 0x8540698bc9049a 0x93c41e807e81a7 0x56c0d941eb8492 0x20bc31882130492)) (q (w 0x32402f80ea83f3 0x25b444b405f806a 0x7fe24f81fd8036 0x225a101c16102f1) (w 0xb3a0f3c01b03ce 0x14402b80350192 0x223c2ca816303ce 0x6c44b84d103fe))) (q (q (w 0x68c41a41e7911a 0x6c44b81e71026 0x79e0b1807e8347 0xd40a18057035d) (w 0x15cc2ba8215144e 0x67c06681630ac2 0x7fe3268340819b 0x68c44d808b1b45)) (q (w 0xf9a0d1c01b112e 0x23b2104c3e906e2 0x3340cf81630a4a 0x68c0fe40cd8b1a) (w 0x7f60f580888347 0x21ea106c16100aa 0xc645fb420f8346 0x32742298bab1aba)))) (q (q (q (w 0xd9c127816102c6 0x91c28180ab1306 0x165c0a982cd17be 0x163c2ce416181a2) (w 0x16c0d785f08423 0x6be34e8d4302a6 0x352109c2110325 0x4b42f240d58566)) (q (w 0x321428c816506da 0xf0c2c2858f02a6 0x80a113c86309b6 0x14640b9405580aa) (w 0x1aa42b7811b0bd6 0x163c1598cb301a2 0x147c1bd854a8237 0x44e0d5811282e7))) (q (q (w 0x13b206fc0df03f1 0x4c40e641ab8526 0x52a0e6c94115a6 0x53403f816f00ae) (w 0x30dc569416f839a 0xb3442e851d02be 0x208c6c7816f0532 0x5be0a981ab0016)) (q (w 0x17402b818f17d5 0x6542bf83b9081a 0x63e0a9803f10f2 0x7360f3805103ed) (w 0x5be0a9818f02de 0xd455581f31751 0x14402b80e900e2 0x4d4501816080e3))))) (q (q (q (q (w 0x165c068815b10ba 0x2f7c15e8a2a81d3 0x32cc0ba856f0ac2 0xc7403880e9049e) (w 0x54c02280d10b2e 0x174088804680e3 0x5bc64140e98772 0x40c1f8803682c3)) (q (w 0x36ac17b83f503f2 0x40e1dc857f0b6a 0x3c00a80190069 0x562ac8a5c801f) (w 0x5c00680130069 0x14402b8034801b 0x71c0e581948027 0x7ac0a0818c802f))) (q (q (w 0x14610a80128033 0x163c44c82131025 0x84c406416f8bfa 0x6362fe858f10c6) (w 0x130c4598213102d 0x43c2fe858f031a 0x17843b2418d8c2e 0x48a0c7c2750422)) (q (w 0x2b7a091c75d0e72 0x182413b885705d2 0xa1c5ae826f079e 0x216c3bb8d7f0ea6) (w 0x250c09181550986 0x288c38289510dfa 0x1edc0da8a650532 0x1c1c30f818f059a)))) (q (q (q (w 0x5ac2fe825719ce 0x43c3f8800b031a 0x652087c61702a6 0x374a091c1f90032) (w 0x3540688c8708b6 0x205c3ae80d58566 0x1d4a0aac5fd0016 0x554261880d01aa)) (q (w 0x125a06ac5fd0016 0x2c06a82570432 0x3560b5810f0c2e 0x43e42884c310d9) (w 0x4c0ca40d581aa 0x378433081c30262 0x125c04e80930502 0x35c0a981a30882))) (q (q (w 0x35430b852f04f6 0x126a06ac00b021e 0x1bf41038257037a 0x86c160410f99ce) (w 0x238c53e87fa82ab 0xd20b5c4411286 0x30d43a1418d8196 0x1ccc4a88422831f)) (q (w 0x9020dec7050eae 0x4c40a6894b140e 0x174208819500fe 0x29940a9820704ae) (w 0x2c8467387070c3e 0x18b20f5c34701aa 0x1740ca8d170c76 0x83a0f9c8130cbe))))))) (q (q (q (q (q (q (w 0x35c12b8219031e 0x339c37d88df04f6 0x9ec06b800103e6 0x54c06a852f03d6) (w 0x34409141eb868e 0x48e2c8805d0386 0x622101c00d02a6 0x6545dc81c901be)) (q (w 0x54c02a805d0386 0x15407b82030636 0x342c8819301aa 0x7ac1a381530bfa) (w 0x354622886c81ab 0xd6c07340d58016 0x1742088c4101fa 0x4fc4b340df8612))) (q (q (w 0x14642c685f51b32 0x4c0a281e681cf 0x22ac63880c9056e 0x3f628c816311de) (w 0x129415981631965 0x290c397413f81aa 0x2544077885f050e 0x3be09f8ce70e0a)) (q (w 0x3be077853910a9 0x3ba08bc11709bd 0x289a077c0d501be 0x338c2e4857307ea) (w 0xacc0b1819f052e 0x6f4673413f8bee 0x21ec442813f1022 0x35400680d70b0a)))) (q (q (q (w 0x1b2c0ae413f81de 0x110468b863b02d6 0x34066820f103a 0x4fc2df80ef01aa) (w 0x63c1038216828b 0x95c10c85bf041e 0x51467386fb11be 0x3a077c0ef027e)) (q (w 0x14642fe836d00d6 0x25c40f98b3480d7 0x2704520806b0b0a 0x54c28c85fd001a) (w 0x319a09fc0d501de 0x170424285a908b6 0x1bf438288e312a2 0x1614220813f19ce))) (q (q (w 0x27041c684f100d6 0x22c4a485451482 0x3bc0a985fd0a32 0x1aa077c0d5001a) (w 0x54c2fe85191482 0x3be077800a80d7 0xedc324413f967a 0x119c04b82a105fa)) (q (w 0x1d520a2c8df11fe 0x1ac09f415d8126 0x344b8418981aa 0x64e06a813f031f) (w 0x344e0815d10ed 0x219c06a813f10d2 0x3bc0c9880f0312 0x33600680cc81df))))) (q (q (q (q (w 0x135c077c0ef0015 0x57610c875c827f 0x36720c4c2190e99 0x2c0a0c9c2790b5e) (w 0x194209fc0ef027e 0x67e130829b0542 0x4fc34e8127114d 0x1d320dec0ef09a2)) (q (w 0x116c07f859d009a 0x2ebc00681271736 0x14bc13d858f0bae 0x3bc12d80d7027e) (w 0x33442088226824f 0x208408d8cb317c2 0x175c5d780ef024e 0x4fc297827b0b1e))) (q (q (w 0x2040b7412781ae 0x35c13d800d024e 0x20614c813f0a5e 0x118401884810149) (w 0x175c06b827b001a 0x206040813f0a5e 0x296077825b0311 0x29426289710eb9)) (q (w 0x3bc006825b0432 0x206040800b027e 0x312a052c08505d5 0xa640de41278116) (w 0x374404f800682df 0x81c4b786fd1286 0x9642cd87070c3e 0x183c10e810e8313)))) (q (q (q (w 0x15040c4818709b6 0x64c6e8896f1a06 0x8e4043809f040e 0x1c1c30f864b14ca) (w 0x16fc22088bf1286 0x9642cd86fd11c6 0x110427f81a8813f 0x82c03d8240821f)) (q (w 0xae423b848480f7 0x14520c4c2eb066a 0x5ac53f85c7004a 0x2e3a0c9c44111c6) (w 0x67c16a868d014a 0x250c3838a65022e 0x238c2df8441117e 0x98c12c859b0dfa))) (q (q (w 0x42403a81d2814b 0x1b9433d810f050a 0x1904321863f0d4a 0x136c2208183027a) (w 0x14541e7407589a2 0x13a2084c4410352 0xb541208b8f0a2a 0x61c084807b000e)) (q (w 0x35b40ff81df00ea 0x188c3258a65014a 0x1c144a889430e0e 0x238c2df8441117e) (w 0x13440c98263013e 0x9642cd86fd09b6 0x1b7c04d810e800f 0x61a03ac6110cf2)))))) (q (q (q (q (q (w 0x42010c0270042 0x53c01083cf003e 0x64c131800700ea 0x22fc4a187070c96) (w 0x1bf447185bf0882 0x136c04f82590b36 0x30dc384400789a2 0x2543ae85190023)) (q (w 0x5441208607029a 0x1a3c34082ab022e 0x171c2a8835705d6 0x175c2e2816b14fe) (w 0x299411c8087027e 0x1bf447184410e0e 0x136c26282590b36 0x4200fc0ef09a2))) (q (q (w 0x1d741208519029a 0x1c1c532813f022e 0x131412c859b0882 0x1a9c0c4401181de) (w 0xaac34186890d22 0x33ac30c84e90022 0x175c00f8283037e 0x254437e88e31286)) (q (w 0x110412c859b0e0a 0x3bc26884db07c6 0x29fa008c1970336 0x186200fc16b004a) (w 0x7c0df81a9004a 0x175c1f180070022 0x166c37e813f0a5e 0x110404080ef04b2)))) (q (q (q (w 0x21406d400782de 0x14543e584e91702 0x14bc2eb81931ada 0x22fc3838a65027e) (w 0x30d447185bf0882 0x134426d86fb11be 0x250c1608029004a 0x3bc12c859b0dfa)) (q (w 0xc042a88b808023 0xbac10483e9025e 0x1a1434886990176 0x65c15586830d0e) (w 0x134401280110336 0xb0401484c509b6 0x1c13d83af186a 0x4fc29785d702de))) (q (q (w 0x1c1c5328239010e 0x1bec46f86fd1286 0x20407782590b36 0x4fc09380ee800f) (w 0xacc4104007800e 0x2edc2ae80e68023 0x4fc0068709114e 0x57200fc0ef09a2)) (q (w 0xacc02081bd04b6 0x14bc006881512e2 0x134426d84c5027e 0x1a74077402181de) (w 0x12c3788584804b 0x269c38483090aba 0x227c65584ab1436 0x34511814d02f6))))) (q (q (q (q (w 0x187c53284d1000e 0x3bc12c859b0e0e 0x9428c858d0042 0x2e4a003c00b027e) (w 0x7c40a402784f2 0x134443e80ef09a2 0x288c005401f81de 0x1c1c53281bd0532)) (q (w 0x9406b801f0b36 0x3bc003818502fe 0x75408b8a68803f 0x1c1c5328a230a82) (w 0x6dc0c9800b0b36 0x166c37e88e3117e 0x7c2df84410042 0x136c09f852f0bae))) (q (q (w 0x1c0c2817f09a2 0x4fc012808b01de 0x7e20880a2800f 0x3423d85a5001d) (w 0x862fe851906da 0x3bc010801f0e11 0x364a00fc13f004a 0x53457740218532)) (q (w 0x11f404b83811226 0x116c2b585bb0ef2 0x29940108529180a 0x2c67387070df6) (w 0x163407781810bfa 0x219c09f80250a32 0x1c4078007003e 0x4fc006802512e2)))) (q (q (q (w 0x7e20681ba800f 0x2ddc20189ad12bd 0x10241dc80d100ba 0x96227800e8043) (w 0x1c1a38b7d13a9 0x10614082a88053 0x9b40eb81af0319 0x6846a18409173a)) (q (w 0x1c1dc858f1142 0xa4035800d0052 0xc62025c0071336 0xdb4449407582e6) (w 0x1d428c8d11002a 0x2b42fe88a10402 0x100413680cb006a 0xee42c7840d0ed6))) (q (q (w 0x560068029000e 0x12c00a8b7d0d39 0x10340034015800e 0x11442fb80368053) (w 0xde1dc85b50a02 0x1cfa025c0ad0069 0x339c382895118aa 0xa401b88991042)) (q (w 0x11e4007845b000e 0x40a014c01508f6 0x1c280800d0bee 0x5423d8479001e) (w 0x34401c801e80eb 0x8e403a8011003f 0x4618e80070052 0x11ec23c80ed001d))))))))) (q (q (q (q (q (q (q (q (w 0x460088031002a 0x2302014c31d0949 0x5422d84df09aa 0xa412b85390022) (w 0xa40358dde8053 0x116c39284888063 0x254422d8c550b7e 0x4400a859b0e0a)) (q (w 0x1ac4b6803104ae 0xacc00f40118052 0x46008831d000e 0x7e00680fd1939) (w 0xee420680af1a01 0x11e40078029878a 0x44003801508f6 0x1746ee401189b6))) (q (q (w 0x2f8c1fd81e48063 0x174023807596ee 0x103401b886305da 0x11e400780070772) (w 0xde008801508f6 0x1744d680750069 0x10340d889d505da 0x11ec23c800f000e)) (q (w 0x11e01b85bf002a 0x5dc065801300fd 0xc4089801f03c2 0x163c003840d0362) (w 0x5423d8479001e 0x11c03581530b7e 0x169434e401f806e 0x11e400784d70106)))) (q (q (q (w 0x7c008801508f6 0x3c0038029001a 0x3e00a847b08f2 0x15cc20383870965) (w 0x3440b1810b13b2 0x4a008c30f0b26 0x560b181ed1792 0x2344006860302c1)) (q (w 0xa60ad885c803f 0x1c2018c00f15a5 0xde006800f0c06 0xdc6428c811661) (w 0x7344ea8b33092e 0xc459a89d502a6 0x7d40ac801e8063 0x1bf412b800f0ece))) (q (q (w 0x2cc200fc03119ce 0x25441468443187a 0x1d0a01bcce70e0a 0x1c64fc804791c2) (w 0x2ce40188037003d 0x358423480f4803f 0x3400a4031926a 0x29c3d28034802b)) (q (w 0x110443640378772 0x2a9443c40759166 0x2060a38bd480f7 0x3945e4805b0ed1) (w 0x191202dc00d02c6 0x6c40e0408583b6 0xee456883ef197a 0x21e1f18875130a))))) (q (q (q (q (w 0x233444b84371a7e 0x32f401b89388117 0x26141dc8ad107de 0x233421b83e310ea) (w 0x276c44b808b1a7e 0xb3201bc01b112e 0xa600682490052 0x2172045c00d0365)) (q (w 0x344214095801a 0x27e00688828137 0x307a051c00d1171 0x345ef40a5801a) (w 0x2be00686f0815b 0x206205dc00d0209 0x3469e40db801a 0x3b6006871a81cf))) (q (q (w 0x48a026c00d0099 0x340f640ef801a 0x39600680e481eb 0x7e207ec00d0421) (w 0x340104103801a 0x862ff8788801b 0xd2024c0490f11 0xee40d889ad0222)) (q (w 0x1742088875130a 0xb84152899e820b 0xc2402d818b103e 0x242445284b51162) (w 0x122c36586c91286 0x1e242368105006e 0x233c06f80d880b7 0x41404e8c3100b6)))) (q (q (q (w 0x46444b88c70ec6 0x426236878880b7 0x43e10382550445 0x16c08bcb67118d) (w 0x30c402488ce80b7 0x36408b88c701be 0x1d8c08c805b119a 0x5c44fc4049912e)) (q (w 0x3cc685405b919a 0x331c28d830f0a96 0x21e0a98875010e 0xe7c043809d0be5) (w 0x180c3c4873d08da 0x233c44b8763006e 0x233c02d804900d6 0x225c024876300d6))) (q (q (w 0x218440f806f131e 0x2b440218c9c80b7 0x8443a406b87c6 0x8e4430806b0043) (w 0x1be663824680d7 0x21e1028999150d 0x17c0758b291a0d 0x242404382250122)) (q (w 0x27e438b870d0c3e 0x33f40218897119e 0x165c1dc83e315a2 0xa044cd845b01a2) (w 0x17c2fe811a80bf 0x229409c806f119a 0xee4568804319fa 0x542cb876307c6)))))) (q (q (q (q (q (w 0x34403580e70092 0x218402d82390042 0x27740e881768043 0x3c407586130a12) (w 0x43405a80bd016e 0x18431b863314be 0x1974331806300ca 0x16e10382251252)) (q (w 0xb340a580090ffd 0x27439e805b04ea 0x180c08281ab0786 0x207c152890d119a) (w 0x1fc45d8845006e 0x1240a981950262 0x1e24467846d0ec6 0xde010841100ba))) (q (q (w 0x4d405883d51405 0x340ad80eb10ea 0x233c01b80d10b2e 0x1240a9807f032a) (w 0x84208805d0f12 0x75c2af8b98801b 0x3f41668a570f6e 0x1dca01bc5fd0b1e)) (q (w 0x44c0bb80090f1e 0x1fc00680ef006e 0x1044024815300ba 0x3644b89390042) (w 0x65403f81651761 0x211a01bc15300ba 0x6e41dc857f0222 0x4b4215405b8332)))) (q (q (q (w 0x8f411f814d016a 0x2294087865d0cce 0x233402d8875013a 0x280410382a5121a) (w 0x164c2088763103e 0xc2446781090f12 0x840068037112e 0x15c448940378092)) (q (w 0x1044068874f0856 0xdc02dc3090b26 0xde0248021001a 0x31042b88be91799) (w 0xc2401b81691956 0x842088049001a 0xe941818190801b 0x11b453a40218822))) (q (q (w 0xcec1d28c22806f 0xde15280368093 0xf82006c01b0019 0x180c014405f8ab6) (w 0x348c443402982a6 0x23643c44061801a 0x19612a847280c7 0x27a436489e50e79)) (q (w 0x1e2415288871a46 0x5345a283ec80d7 0x242412288dd0bbe 0x27a043c66711be) (w 0x2461658147058a 0x4a42e980a700bd 0x1fc0a581cb02ca 0x10dc5f18091000a))))) (q (q (q (q (w 0x35c4c2873d1aea 0x348c02e8a33082e 0x1b240068887119a 0x221c69188c7010e) (w 0x4643c482a5040e 0x164638077001a 0x2ec5cb80170b99 0x233c49f80770b6a)) (q (w 0x231c06b8985000a 0x233408c805d110e 0x39403b4005801a 0x174002805f903e) (w 0x13a002c119118e 0xeac186816d0ae6 0x3b43a880a7108e 0x13e2ca841717c6))) (q (q (w 0x1cf2002c1170009 0x27a403bc6c918aa 0x1fa043c8611a46 0x254014815b01ba) (w 0xa6415282cd103e 0x1e240a98603010e 0x52c4e381ce810f 0x280c0a540918356)) (q (w 0x65404881e702ae 0x175c043841700ba 0x28cc0a98603110e 0x12e44304087801a) (w 0x55c037814a812b 0x25402e80f7032a 0x21c46780af1162 0x345198153114a)))) (q (q (q (w 0x1943c4406f8c06 0x4dc04c822480cb 0x187c46f883f11f6 0x2aa436986c905f2) (w 0x1cf43b1839f18aa 0x1194297884510c2 0x1e22043c00d110e 0x1974333890911ee)) (q (w 0x256452825501f2 0x13c66383a51221 0x10a4123404f882e 0x8541de808f034a) (w 0x38c06e884701ce 0x24e4027805900a6 0x11940438095103e 0x14e0068a33110e))) (q (q (w 0x14c46780af1271 0x35c4c2800500de 0x160068887119a 0x1cf4224811500e5) (w 0x1e2427984670ec6 0x14e0068887114a 0x1512039caa1119d 0x54c28c88db002e)) (q (w 0x237c03b40178bfa 0x221c23388610a1e 0x11241d84077801a 0x221c3c484670ec6) (w 0x40a002c005001a 0x1e24060881f07ea 0x35c4668985016a 0x346a08886810f))))))) (q (q (q (q (q (q (w 0x2560d68ab2811f 0x12fc458808f103e 0x348c43088c7073a 0x344438087119e) (w 0x6b455788b08133 0x315401486c90532 0x1e24060873d103e 0x348c04388cf0132)) (q (w 0x218400280b5119a 0x1b2a014c00d110e 0xe742428d71142a 0x266006888713b6) (w 0xa6445284f30d61 0x22c40668039119e 0x26643088c70132 0x13400981c90329))) (q (q (w 0x164415981c30206 0x2d455088cf0bfa 0x3444380c1103e 0xb3c009404d82a6) (w 0x1340f381630b2a 0x30440f809902a6 0x221c014878908ce 0xa600280b5001a)) (q (w 0x207c02a80e501b1 0x1e2405380c1108e 0x28cc48e8b7701d6 0x3444388cd01ae) (w 0x13602e831d016a 0x164400c405380a6 0x207c03981c30206 0x54c0ca87890182)))) (q (q (q (w 0x1740268053118e 0x2d400688870052 0xa634f8019800a 0x131c45880b901cd) (w 0x315436489090842 0x35c4c286030e7a 0x14e4678465119a 0xa4047881f13b6)) (q (w 0x1405a801910c2 0x1932039c00d110e 0x19dc37381b504ce 0x4ec28b80e7076a) (w 0x23e41cb84c71162 0x9446168b0109de 0x1c3438a890912a2 0x14c2d580730b8a))) (q (q (w 0x22ec42288cf08ca 0x344438861016a 0xa4047881f0a5e 0x14c2039c0050032) (w 0x1aa4159856f0b66 0x23c40f80730bfa 0x1405a88610052 0xc9c42340298032)) (q (w 0x231c5b2801880e7 0x9240b38072811f 0x1ce12380db015a 0x2b415e85030155) (w 0x12ec6b388b08133 0x114403380990aca 0x30440f8073198e 0x2ddc45281490f12))))) (q (q (q (q (w 0x35c5198985123a 0x221c18e80b5119a 0x276c4a74067801a 0x19c0068887119e) (w 0xa400c8005011e 0x15bc2d989388053 0x30440f86a90566 0xa404785fd0f12)) (q (w 0x221c00280b50032 0xdd43644005801a 0x111c21d848d0cb2 0x661ce84651b66) (w 0x111c21d82a30061 0x119413b827d0032 0x22ec4228763073a 0x3444388c7000a))) (q (q (w 0x18a00cc861119e 0x303436488df1212 0x3444388c70032 0x233200cc861119e) (w 0x3504037402982fa 0xa40068887130a 0x218411c807d0032 0x660068887119e)) (q (w 0xe7425f80951161 0x233c2328861118e 0x140c62f4029910e 0x20414c80ad01b6) (w 0x35c4c28603059a 0xc60a98465119a 0xc4031c2810ec5 0x9d400c881f0052)))) (q (q (q (w 0x3444388cf000a 0x221c03288ce8033 0x62014c019001a 0xc643088c709b2) (w 0x3154263883f0d91 0x2d43a8873d003a 0x1194430884500a6 0xc4031852f119e)) (q (w 0x1400c8029103e 0x47200cc00d110e 0x2d5414c8245010a 0x1b4c2c68a650c7a) (w 0x373424582fb1162 0x21c69187891552 0x23346d5881f1176 0x218446384d9073a))) (q (q (w 0x35c4c28923086e 0x1d8c13e8277110e 0x1be46d5881f040e 0x1413a85d7127e) (w 0x64466800d1466 0x22c40608076803b 0x207c00e80af0f12 0x28cc4c286f91b56)) (q (w 0x221c46680d7127e 0x175c0028275001a 0x6600280630032 0x34467806b118d) (w 0x17a00ec019009a 0x231c00e801900ba 0xdc083808c803b 0x81c12a80c1054a)))))) (q (q (q (q (q (w 0x231c5b3801c8053 0x19ac4a88d74803b 0x53414c82450e7a 0x231c02e8175059a) (w 0x71c0e58923086e 0x207c5cb85b50b9a 0x24742fb80b31b56 0x35c4c28a33063a)) (q (w 0x3045b388cd110e 0x2cc6d5881f040e 0x261448e801d0bee 0x9d446680d71466) (w 0x231c00c831d000a 0x1e24030800d110e 0x1ba00ec00500c6 0x261400e8019009a))) (q (q (w 0x3444380d7119a 0xe6c03689fe8063 0x9f4014808d0152 0x1d8c39e80c1054a) (w 0xda445d88450f12 0x247400e86030166 0x640028275063a 0x35c46689851466)) (q (w 0x3444388cf08ca 0xa60188255040e 0x244c15f80dd0ac9 0x24e42ca87ad009e) (w 0x9d40598029103e 0x24740188985000a 0x6418e888701ae 0x34519801d0c06)))) (q (q (q (w 0x2bc3124019919a 0x261445280310032 0x3444388cd01ae 0x160028063003a) (w 0x58c127805103f9 0x29c025400d8b2a 0x76075820d0033 0x225a014c0c90025)) (q (w 0x2082002c01b000a 0x22ca00dc78b08e6 0x4cc3ab40318256 0x164c37440378eca) (w 0x223c00f887e8097 0x3c411404d800a 0x3c43f404f9022 0x544454051916a))) (q (q (w 0x3c44d4053831e 0x384410405f90f6 0x15041be8cec80c3 0x146c187814d0a96) (w 0x18e2c98005025a 0x21f2012c4510049 0x205a032c8a9001e 0x2142033c8b3008a)) (q (w 0x19b2035c85301ae 0x3c432406d800e 0x31c429406f90a6 0x144ea801500e7) (w 0x540f4820e802b 0x29940e24015911e 0x166c1df870712b2 0xc241ad805f03e2))))) (q (q (q (q (w 0xc7449d805d10f6 0x540028c8b000a 0x223c00289a5112a 0x546d08004802b) (w 0xc540a08034802b 0x4c0a184a902ea 0x2f24073857307e6 0x344008810b1966)) (q (w 0x46002800f02c6 0xfc06480130111 0x17e0b1818f001a 0x1a200ac1a30029) (w 0xc240dc818b05de 0x7dc075406980ba 0x2fc110407781a2 0xdc002407d843e))) (q (q (w 0x1bc26780648103 0x1a423a406f800a 0x1e2a037c00500de 0x87c1108023028a) (w 0x1bec10382570fe2 0x339c383861f14ca 0x218c002849f002a 0x21e26a8004810b)) (q (w 0x28c1668b270475 0x9d404388c9175e 0x1c1c5328239010a 0x218c468800519ce) (w 0x216002806f0266 0xe31386470005 0x1412b80c300f9 0xf4327407d840e)))) (q (q (q (w 0x8c37d88df14ca 0x95c1038221043e 0x1467387070c3e 0xaac2228026811b) (w 0x764046846708ba 0x1a1403e87b30a82 0x8845c580230006 0x81c12b87f1043e)) (q (w 0x238c383861f14ca 0x140498ce70dfa 0x37142a04003802a 0x299412b80c111fe) (w 0xf40028ce70e0e 0x2994103825708ce 0x339c37d88df0e0e 0x8e3a18005002a))) (q (q (w 0x9e413f80150126 0x1bc00281330006 0x1d7c042849f0786 0x5403780850126) (w 0x652013c005093e 0x5e0a98017007e 0x9fc13c875f0045 0xf0c00a80930006)) (q (w 0x2cea001c0050266 0x9c02e8003002e 0x127c002806f0266 0x17c59a40238786) (w 0x12940024027800a 0xf406681f4807b 0x1401183c3004e 0x39400b8a80804f)))))))) (q (q (q (q (q (w 0x8c1e1802700ba 0x222a00bc0050266 0x13c06680530022 0x460028023002e) (w 0x95c23980930e85 0x95c00d8017800a 0x127c00a80110472 0x1d34011c0050266)) (q (w 0x3401481e6804f 0x144ea8153004e 0x54008846518ca 0x31943a64027893e) (w 0x1194013805d01ca 0x8c24f80150022 0x20840b1802a804f 0x140998023004e))) (q (q (w 0x1bec48480468047 0x127c00a800519ce 0x127c00a80410022 0x442d5800504ae) (w 0x124c00c8892804f 0x10341dc81b100c6 0x1d9401b857f0c06 0x1c1c532802702a6)) (q (w 0x1455c800519ce 0xa403480808053 0x77409d4029804e 0x275c22381210057) (w 0xa945b58c3d1446 0x1dec532890912a2 0x339c38386fb0e0a 0x95c00a87f110a6)))) (q (q (q (w 0x224a01bc52f000a 0x15fc301849300c6 0x6c400c83b902a6 0x8c0148037081a) (w 0x288a01ec49f0022 0x24dc1528b6b0056 0xf4431878b0242 0x2994484895116d2)) (q (w 0x339c38386fb0e0a 0x14bc00282570fe2 0x440138029002a 0x21c4424029893e) (w 0xae014802310a6 0x123a01ec6e30009 0xf6c21b8c3d0d9e 0x2a6a01ec03d0afe))) (q (q (w 0xf443183d10afe 0x14673870512a2 0x10341dc81b10032 0x127c00a80290056) (w 0x652014c0270022 0xae0a986030122 0x222401584c90105 0x105c034805d10fa)) (q (w 0x8e40138029063a 0x8c00280110bae 0x127c19f8014804f 0x1d32014c0230022) (w 0x1dc015c7711902 0xa420681b10032 0x9c008849f002a 0x5e402b89ce8023))))) (q (q (q (q (w 0x17540b18023001a 0x9c002881110a6 0x2ee40ca40298046 0x207406581530026) (w 0xf6c01284d519fa 0x2084406857f07ba 0x6c4025801900ee 0x44014840d0772)) (q (w 0x46013849f000a 0x1a402e80e51021 0x4601180270022 0x95c003831f10f1) (w 0x4e0088005040e 0x1c2011c0170029 0x1bec48486fd11c6 0x540028ce7004b))) (q (q (w 0xda013c013093e 0x16141b582531056 0x339c3838a65004e 0x4c0028011093e) (w 0x175426a81e28053 0xa4013858500d6 0x1dea014c0050022 0x1d0c30189f90036)) (q (w 0x9d414c82a5059a 0x4c40a68a1b1446 0x8e40a9819500fe 0x1c1c30f8a6504ae) (w 0x1467386fd11c6 0x95c06b83928037 0x1401380110026 0x110c5218670806f)))) (q (w 0x20c673870512a2 0x1402e80130036 0xa418e849f002a 0xdc43380270b0a) (w 0x9c2c282530022 0x138022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,527400542511035291347857088552),(2,983093),(3,17114497145),(5,52),(6,127005875159080),(7,17114521721),(8,127007887630376),(9,1040449165358178344),(10,56081535901736),(11,38388006895679899986993192),(12,14295408774),(14,609131789181884584766555095080),(15,64987585124560023427915816),(16,1085485721589456936),(17,38388006918197898123845672),(18,13909417057455664717877),(21,6715186868708939579445),(22,65289927318523849020047414),(23,896314743211597958),(24,1035945570361876582),(26,9798992004),(28,1040435979809374248),(33,972895731307700359),(34,9372085500763611988040),(36,8892303537609641631942),(38,69521056948104436734402600),(39,819724409534857270),(40,1035897191648772182),(42,1085478023396909096),(43,9195003944),(45,9372031483962671571127),(46,13490004008),(48,963870384137904182),(50,69277353541718),(51,628943057766938548240678191158),(54,1139528367697019001),(57,117661166936150),(58,9298194957618987671645),(60,1144050660230627454),(61,9372081013107238641757),(63,96768164429864),(65,16107044936),(68,91270472073256),(69,12483674284),(73,309521583406448604964677025821),(75,124825059254940277282226207),(77,7969898763983076262020),(80,968387732828618887),(82,8523395679932774531204),(98,25692293347692855668432917),(105,74357424376948135702872105),(106,1148544363044741160),(107,8322211925),(114,1040432128363765800),(116,1098996520874221608),(122,8892299018064343662632),(127,4464548966684317646877),(128,77380661366797576711749703),(143,38387158345452511361024053),(146,124826276911211769093611602),(153,139102516093015),(154,1107986125325435030),(161,11879686184),(169,16174686248),(170,102762273727453680422559797),(171,8486466161338129383557),(173,100617059360808),(175,127005338427432),(177,127005875298344),(188,132502292332584),(197,968384434092408872),(199,140203907670199),(202,96768030212136),(204,127008023060627),(206,38388007003771790615314463),(211,115465033918169381509677135),(214,124830114095201073207369768),(216,972895731307307048),(220,1040449725718405255),(244,1040449724912951336),(247,109959283794016),(253,139102583201892),(263,1753184),(296,1720444885033271358),(352,1531277205459083284),(377,116561924366468),(386,15385156583352630517813),(387,8523368657784785150085),(395,103372529090547124091396151),(419,16108011641),(424,39189333986519381820540962034229960721844146724917),(429,972890232944377992),(437,139102583947294),(533,76775866316508948531298454),(569,572004985190408223),(587,126457259958300),(631,12987079838376689066064),(669,15436029982),(706,138552828133500),(784,963839045975851093),(796,117655865188438),(815,9298113876332685008950),(816,37782326446705681499455508),(820,954863183070994486),(846,15436029993),(889,17047478477),(900,13422764073),(1016,67),(1062,945896811412547764048678862926),(1131,1540282755446382614),(1135,3383639),(1137,3416445),(1151,93694961032856553415680031),(1185,3416405),(1201,29319919527918515213860884),(1206,15436030048),(1281,9445877012551230136485),(1316,2271904729128305565936462770585606),(1330,3547447),(1385,139651399532665),(1400,1035945576267300947),(1408,1720444885033271343),(1410,16107118633),(1424,126456051998774),(1428,139652943814862),(1433,13422764145),(1434,109963377582134),(1467,117111478468741),(1470,1040453574143418569),(1498,1071983720075550921),(1521,120960574890117),(1526,1022421581635739802),(1547,7969948313477736104068),(1549,314466089897960452498068529174),(1550,8855410046163284967560),(1553,7969948317326429987014),(1561,1144046262788169902),(1565,954863736451006548),(1586,4686035998008270037021),(1600,4686035998005518393373),(1601,139653412798585),(1614,8486470664937690030214),(1637,113945944395045975534002214),(1643,12027736547755672788998),(1647,138553901154425),(1651,206716306645045),(1655,3006791),(1675,819701865049923605),(1688,14093884498193632993367),(1697,15436677241),(1726,60450977016729465528950815),(1735,1143983580289343509),(1759,1139528367697477686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2ed41a280fb17d9 0xb146198c1d0116 0x57c15f81530286 0x305c0198089032a) (w 0xc241ad8c230316 0x7c208805d0332 0x1c24f80150026 0x1712009c0050022)) (q (w 0x174072401b82aa 0x1c4118ad3004f 0x1e00980050022 0x166c37d81ad1669) (w 0x1c23280050026 0x30ea014c49f002a 0x21cc006817900ae 0x1440781631666))) (q (q (w 0x6a006c0130022 0x6e220894311c6 0xc8414c80391019 0x235c2778251016a) (w 0x6c35b86cb0e3a 0x16142d580290882 0x47c23280110026 0x3424f8015000e)) (q (w 0x235a000c00d0002 0x250c46f82c1018a 0x166c0ce86fd0df6 0x2922006c465000a) (w 0x2c040d3803b0a6a 0x1c7446b84ef1a62 0x3400d86b70d96 0x11942c285ab0cbe)))) (q (q (q (w 0x36fc407811f075e 0x54000831d004e 0x1c0098011093e 0x204401380728003) (w 0x600980050002 0x11b43348d1712c5 0xcc4170838d0ee2 0xc24407804f0316)) (q (w 0x7c208805d03d2 0x44009800107c6 0x6002849f002a 0x4cc00080031165) (w 0x12dc3ad4003800a 0x83c66f80050126 0x1400081330006 0x14425b80648007))) (q (q (w 0xe00280010006 0x72003c01901d5 0x17420b81570136 0x46a180048023) (w 0x6659080048027 0x6464185910021 0x4c0018001000a 0x83c00b802a8007)) (q (w 0x4cc0008cdf0006 0x320424b4011800a 0x4e00280010f02 0x4c2618d7d0eed) (w 0x26c0034013800a 0x12f4041805502ae 0x105c02e8c650eba 0x83c2328013063a))))) (q (q (q (q (w 0x4400180050002 0x14000813319be 0x21fc26188528007 0x21fc31c8004800f) (w 0x1a001c0030002 0x237c18b40078002 0x208c1078ce70df6 0x400180d510f2)) (q (w 0x8c40b4011800a 0x166a009c0110002 0x1bec2e282c10436 0x76092870d0d56) (w 0x5c407865f075e 0xc00284650026 0x83c00885ab0b7e 0x95c239836a8027))) (q (q (w 0x44009858500c2 0x1982008c003000a 0x363c3b380138502 0x1ec0a981950262) (w 0x12f4107805d1196 0x1b445a807901ae 0xc06a859910f2 0x213200bc0050002)) (q (w 0xc8466b853519de 0x13bc69881a70076 0x1adc365871d11ae 0x47c232800d0036) (w 0x544368af100ea 0x4411c80030002 0x3600b85ab0b7e 0x11940018c650ea9)))) (q (q (q (w 0x110400e4015802e 0x142328015075e 0x83c00680170b56 0x12f42618044801b) (w 0x342c28031002b 0x400180d50022 0x14003800d800a 0x1d5c04e8012800f)) (q (w 0x22140a981950262 0x1884003805d097a 0x21fc0018867000a 0x1612003c001001a) (w 0x46001800706d6 0x1fc4008846d06a1 0x220443380d51116 0x1c43d85850002))) (q (q (w 0xc0068ce70e0a 0x540304011800a 0x21fc00385850022 0x1400180d5001a) (w 0x15fc07440038002 0x332c2cd40078006 0x20c0a9807f029a 0xc740028257097a)) (q (w 0x3623682a500ba 0x1d7400380ff10d9 0x4236800d1166 0x429d800504ae) (w 0x40028d43000a 0x1c012859a800f 0x4641800504ae 0x1e0028003001e)))))) (q (q (q (q (w 0x1c002800112d9 0x280a003c0010032 0xbc09a824d0586 0x3d40ca842b02b6) (w 0x3ac2cb81530042 0x3272006c0d100ba 0x15400640118362 0x3c0008411068e)) (q (w 0x360018007000a 0x7ba008c40d0021 0x34008804d003e 0xc1f18001000a) (w 0xdf45944001800e 0x2df41778be30656 0x66406940038612 0x165c0008059006a))) (q (q (w 0x1640cc8034800f 0x1bcc17980a0801b 0x33c0dc80a50856 0xc242c984110012) (w 0x2ddc003802c8013 0x8e420883b90086 0x1a74000400781a2 0xa9460d4011800a)) (q (w 0x22343bf80b508da 0xe34215881500ca 0x3400183070092 0x6641848009006a) (w 0xf8c12d80110b26 0x20c2688411001e 0xc74002800109ae 0x223c0ce886c8007)))) (q (q (q (w 0x16c0338781116a 0x20c0018239000e 0x412d84d7098a 0x1c2418e8005001e) (w 0x7ec001c0050002 0x1e000800509a2 0x14268800310f9 0xc1437e40098002)) (q (w 0x1c453825b0b36 0x1e000800509a2 0xa640a685fd0201 0x23fc233809707d6) (w 0x237c3838a650182 0x96c004859b0df6 0x134400388a90a32 0x140008b050d3a))) (q (w 0x1426888150efe 0x1c454818f0002 0x142688b050d3a 0x2c001820f0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h64 h76 h80 h92 h96 h114
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1223 96),Z2219,(R u96 Z3303 96)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,(R (R Z2432 u79 79) u112 112),Z3606⟩,⟨(R (R Z670 u69 69) u79 79),Z1788,Z2793,Z3861⟩,⟨Z997,(R u101 Z1995 101),(R u121 Z2979 121),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1311 u58 58),Z2299,Z3341⟩,⟨⟨(R Z480 u12 12),(R Z4143 u114 114),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1570,(R u52 Z2600 52),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u52 Z1824 52),Z2841,Z3885⟩,⟨(R u85 Z1060 85),Z2031,(R Z3101 u92 92),Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1365 u59 59),Z2341,Z3495⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,(R u96 Z1641 96),(R u52 Z2654 52),Z3737⟩,⟨Z921,(R u101 Z1892 101),Z2901,(R Z3917 u72 72)⟩,⟨Z1102,(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨Z258,Z4111,Z258,Z258⟩,(R (R Z1420 u12 12) u32 32),Z2386,Z3566⟩,⟨(R u76 Z600 76),Z1712,(R u37 (R u21 Z2710 21) 37),Z3814⟩,⟨Z970,(R u101 Z1936 101),(R u121 Z2934 121),(R Z3957 u78 78)⟩,⟨(R u21 Z1144 21),Z2169,Z3245,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1248 57),Z2251,Z3318⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1527 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3611⟩,⟨Z688,Z1799,(R Z2804 u114 114),Z3866⟩,⟨Z1016,(R u101 Z1999 101),(R u121 Z3028 121),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1331,(R u101 Z2311 101),Z3417⟩,⟨⟨Z495,(R Z4147 u114 114),Z495,Z495⟩,(R Z1574 u32 32),(R Z2641 u116 116),Z3694⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u116 116),Z2855,(R Z3901 u72 72)⟩,⟨(R u85 Z1065 85),(R (R Z2059 u72 72) u112 112),Z3105,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1388 u92 92),Z2345,Z3505⟩,⟨⟨(R u76 Z541 76),Z4163,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 (R u80 Z1648 80) 96),(R u52 Z2658 52),Z3758⟩,⟨(R Z933 u114 114),(R u101 Z1898 101),Z2909,(R Z3943 u78 78)⟩,⟨(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),Z3204,Z4014⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4115 u112 112),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1470,Z2390,Z3574⟩,⟨(R u80 (R u76 Z609 76) 80),Z1729,(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨Z980,Z1958,(R u121 Z2938 121),(R Z3961 u79 79)⟩,⟨(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3258,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1271 121),(R u76 Z2258 76),Z3323⟩,⟨⟨Z459,(R Z4135 u112 112),Z459,Z459⟩,(R u96 Z1539 96),Z2488,Z3633⟩,⟨(R Z697 u16 16),Z1809,Z2815,Z3875⟩,⟨(R (R Z1039 u92 92) u116 116),Z2017,(R u121 Z3038 121),Z3982⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4085 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1337 u92 92),(R u101 Z2320 101),Z3454⟩,⟨⟨Z505,Z4151,Z505,Z505⟩,(R u96 Z1584 96),(R Z2645 u116 116),Z3713⟩,⟨Z883,(R Z1869 u116 116),(R u52 Z2860 52),(R Z3907 u72 72)⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),(R u57 Z3117 57),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4103,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1392 u92 92),Z2372,Z3521⟩,⟨⟨(R u76 Z548 76),Z4167,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2662 52),Z3763⟩,⟨Z944,(R u37 Z1906 37),(R u57 Z2925 57),(R Z3948 u78 78)⟩,⟨Z1129,Z2156,Z3208,Z4018⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4119,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,(R u85 Z1493 85),Z2399,Z3583⟩,⟨Z621,(R Z1761 u114 114),Z2753,Z3833⟩,⟨Z984,(R u37 Z1969 37),(R u121 Z2942 121),(R Z3965 u79 79)⟩,⟨(R u85 Z1171 85),Z2203,Z3262,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1294,(R u76 Z2265 76),Z3331⟩,⟨⟨Z476,(R Z4139 u112 112),Z476,Z476⟩,Z1553,(R u52 Z2554 52),Z3647⟩,⟨(R Z747 u16 16),Z1814,Z2837,Z3880⟩,⟨(R u21 Z1045 21),Z2025,Z3052,Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1341,Z2330,Z3463⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,Z1597,(R u52 Z2650 52),Z3719⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),Z2888,(R Z3911 u72 72)⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4107,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1403,(R (R Z2381 u78 78) u112 112),Z3530⟩,⟨(R u80 (R u76 Z592 76) 80),(R u101 (R u65 Z1692 65) 101),(R u52 Z2666 52),Z3776⟩,⟨Z959,(R u37 Z1913 37),(R u121 Z2930 121),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u21 Z1140 21),Z2165,(R (R Z3232 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨Z406,Z4123,Z406,Z406⟩,Z1507,Z2420,Z3598⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1773,Z2770,Z3854⟩,⟨Z989,Z1983,(R u121 Z2973 121),(R Z3970 u79 79)⟩,⟨Z1215,Z2211,Z3295,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1226 96),Z2220,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1520,(R (R Z2433 u79 79) u112 112),Z3608⟩,⟨Z677,Z1796,Z2794,Z3862⟩,⟨(R u52 Z1005 52),(R u101 Z1996 101),(R u121 Z2982 121),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1312 u58 58),(R u101 Z2304 101),Z3399⟩,⟨⟨(R Z481 u12 12),(R Z4144 u114 114),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1571,(R u52 Z2601 52),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u52 Z1830 52),Z2849,Z3886⟩,⟨(R u85 Z1061 85),Z2034,(R (R Z3102 u92 92) u116 116),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1366 u59 59),Z2342,Z3496⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R u96 (R u80 Z1642 80) 96),(R u52 Z2655 52),Z3739⟩,⟨Z923,(R u101 Z1894 101),(R Z2906 u116 116),(R (R Z3940 u78 78) u79 79)⟩,⟨(R u85 Z1103 85),Z2117,(R (R Z3180 u58 58) u64 64),Z4011⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,(R u21 Z1449 21),Z2387,Z3569⟩,⟨(R u80 (R u76 Z602 76) 80),Z1723,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z971,(R u101 Z1937 101),(R u121 Z2935 121),(R Z3958 u78 78)⟩,⟨Z1154,Z2170,Z3246,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1251 57),Z2252,Z3319⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1530 96),(R (R Z2459 u16 16) u64 64),Z3613⟩,⟨Z690,Z1800,Z2806,Z3868⟩,⟨Z1018,(R u101 Z2000 101),(R u121 Z3029 121),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1332,(R u101 Z2313 101),Z3424⟩,⟨⟨(R u76 Z499 76),Z4148,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1577 u32 32),(R Z2642 u116 116),Z3707⟩,⟨(R u85 (R u65 Z868 65) 85),Z1866,Z2856,(R Z3902 u72 72)⟩,⟨(R u85 Z1066 85),(R (R Z2061 u72 72) u112 112),(R u57 Z3106 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1389 u92 92),Z2346,Z3515⟩,⟨⟨(R u76 Z542 76),Z4164,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u80 Z1652 80) 96),(R u52 Z2659 52),Z3759⟩,⟨(R Z934 u114 114),(R u101 Z1901 101),(R Z2910 u116 116),(R Z3944 u78 78)⟩,⟨(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3205,Z4015⟩⟩,⟨⟨⟨Z305,(R Z4116 u114 114),Z305,Z305⟩,(R u85 Z1475 85),Z2391,Z3578⟩,⟨(R (R u76 Z615 76) u92 92),Z1735,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨Z981,(R u37 Z1959 37),(R u121 Z2939 121),(R Z3962 u79 79)⟩,⟨(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3259,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1274 121),(R u76 Z2259 76),Z3325⟩,⟨⟨Z465,(R Z4136 u112 112),Z465,Z465⟩,(R u96 Z1541 96),Z2511,Z3635⟩,⟨Z736,Z1810,Z2823,Z3876⟩,⟨(R (R Z1040 u92 92) u116 116),Z2019,(R u121 Z3039 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1338 u92 92),(R u101 Z2322 101),Z3456⟩,⟨⟨(R Z510 u78 78),Z4152,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 Z1586 96),Z2646,Z3715⟩,⟨Z894,(R Z1870 u116 116),Z2862,(R Z3908 u72 72)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u57 Z3118 57),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4104,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1393,(R (R Z2377 u78 78) u112 112),Z3522⟩,⟨Z554,(R u37 (R u1 Z1672 1) 37),(R u52 Z2663 52),Z3764⟩,⟨Z945,(R u37 Z1907 37),(R u57 Z2926 57),(R Z3949 u78 78)⟩,⟨(R u21 Z1130 21),Z2158,Z3209,Z4020⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4120,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,Z1496,Z2401,Z3586⟩,⟨Z622,(R Z1763 u114 114),Z2764,Z3835⟩,⟨Z985,(R u37 Z1970 37),(R u121 Z2943 121),(R Z3967 u79 79)⟩,⟨Z1180,Z2204,Z3263,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1300,(R u76 Z2269 76),Z3333⟩,⟨⟨Z477,(R Z4140 u112 112),Z477,Z477⟩,Z1565,Z2560,Z3651⟩,⟨(R Z748 u16 16),Z1817,Z2838,Z3881⟩,⟨(R u21 Z1046 21),Z2026,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1353,Z2333,Z3465⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,(R Z1605 u79 79),(R u52 Z2651 52),Z3722⟩,⟨Z906,(R u101 Z1889 101),Z2889,(R Z3914 u72 72)⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R u121 Z3143 121),Z4007⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,Z1409,Z2382,Z3540⟩,⟨(R u76 Z595 76),(R u101 (R u65 Z1698 65) 101),(R u52 Z2667 52),Z3778⟩,⟨Z967,(R u101 Z1932 101),(R u121 Z2931 121),(R (R Z3953 u78 78) u114 114)⟩,⟨(R u21 Z1141 21),Z2166,(R (R Z3233 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4124 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1510,Z2425,Z3601⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1774,Z2771,Z3858⟩,⟨(R u52 Z993 52),(R u101 Z1985 101),(R u121 Z2975 121),(R Z3971 u79 79)⟩,⟨(R u96 Z1217 96),Z2214,(R u96 Z3297 96),(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1235,Z2221,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1521 u32 32),(R (R Z2456 u44 44) u64 64),Z3609⟩,⟨Z678,Z1797,Z2795,Z3863⟩,⟨(R u52 Z1007 52),(R u101 Z1997 101),(R u121 Z3026 121),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1313 u58 58),(R u101 Z2307 101),Z3412⟩,⟨⟨(R u76 Z488 76),(R Z4145 u114 114),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1572,(R u52 Z2604 52),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1853,Z2850,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u85 Z1062 85),Z2043,(R (R Z3103 u92 92) u116 116),Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1367 u59 59),Z2343,Z3500⟩,⟨⟨(R Z533 u12 12),Z4161,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 (R u80 Z1646 80) 96),(R u52 Z2656 52),Z3755⟩,⟨Z926,(R u101 Z1895 101),(R Z2907 u116 116),(R Z3941 u78 78)⟩,⟨(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4012⟩⟩,⟨⟨⟨Z262,Z4113,Z262,Z262⟩,(R u21 Z1452 21),Z2388,Z3570⟩,⟨(R u80 (R u76 Z604 76) 80),Z1726,(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z972,(R u101 Z1939 101),(R u121 Z2936 121),(R Z3959 u78 78)⟩,⟨(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3247,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1265 121),(R u76 Z2253 76),Z3321⟩,⟨⟨(R u65 Z450 65),(R (R Z4133 u112 112) u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨(R Z694 u16 16),Z1801,Z2811,Z3873⟩,⟨(R Z1036 u92 92),Z2011,(R u121 Z3036 121),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1335 u92 92),(R u101 Z2316 101),Z3427⟩,⟨⟨(R u76 Z500 76),Z4149,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1580 96),(R Z2643 u116 116),Z3708⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1867 u116 116),Z2858,(R Z3904 u72 72)⟩,⟨(R u85 Z1068 85),Z2064,(R u57 Z3111 57),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1390 u92 92),Z2348,Z3517⟩,⟨⟨(R u76 Z546 76),Z4165,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 (R Z1654 u92 92) 96),(R u52 Z2660 52),Z3760⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R Z2911 u116 116),(R Z3945 u78 78)⟩,⟨(R u85 Z1111 85),(R Z2142 u58 58),Z3206,Z4016⟩⟩,⟨⟨⟨Z308,Z4117,Z308,Z308⟩,(R u85 Z1481 85),Z2392,Z3579⟩,⟨Z618,Z1749,(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z982,(R u37 Z1960 37),(R u121 Z2940 121),(R Z3963 u79 79)⟩,⟨(R u85 Z1168 85),(R Z2196 u59 59),Z3260,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4057 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1277 121),Z2263,Z3327⟩,⟨⟨Z466,(R Z4137 u112 112),Z466,Z466⟩,Z1544,(R Z2537 u114 114),Z3639⟩,⟨Z737,Z1811,Z2824,Z3878⟩,⟨(R (R Z1041 u92 92) u116 116),Z2020,(R u121 Z3040 121),Z3984⟩⟩,⟨⟨⟨Z87,(R Z4087 u114 114),Z87,Z87⟩,Z1339,Z2325,Z3458⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u96 Z1588 96),(R u52 Z2648 52),Z3716⟩,⟨Z896,(R u37 Z1873 37),(R u52 Z2865 52),(R (R Z3909 u72 72) u112 112)⟩,⟨Z1076,(R u57 Z2076 57),(R u121 Z3132 121),Z4003⟩⟩,⟨⟨⟨Z177,(R Z4105 u112 112),Z177,Z177⟩,Z1396,(R (R Z2378 u78 78) u112 112),Z3524⟩,⟨Z558,(R u37 (R u1 Z1677 1) 37),(R u52 Z2664 52),Z3769⟩,⟨Z954,(R u37 Z1908 37),(R u57 Z2928 57),(R Z3950 u78 78)⟩,⟨(R u21 Z1131 21),Z2161,Z3210,Z4021⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4121,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1500,Z2402,Z3587⟩,⟨(R Z639 u5 5),Z1765,Z2767,Z3837⟩,⟨Z986,(R u37 Z1971 37),(R u121 Z2944 121),(R Z3968 u79 79)⟩,⟨Z1194,Z2205,Z3292,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4061,Z35,Z35⟩,Z1305,(R Z2270 u112 112),Z3337⟩,⟨⟨Z478,(R Z4141 u114 114),Z478,Z478⟩,Z1566,(R Z2566 u58 58),Z3661⟩,⟨(R Z749 u16 16),Z1818,Z2839,Z3882⟩,⟨(R u21 Z1053 21),Z2028,(R Z3099 u116 116),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1363 u59 59),Z2335,Z3467⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,(R u96 (R u80 Z1635 80) 96),(R u52 Z2652 52),Z3724⟩,⟨Z908,(R u101 Z1890 101),Z2893,(R Z3915 u72 72)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),(R u121 Z3144 121),Z4008⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4109,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1415 u12 12) u32 32),Z2383,Z3563⟩,⟨(R u80 (R u76 Z596 76) 80),(R u101 (R u65 Z1703 65) 101),(R u52 Z2672 52),Z3795⟩,⟨Z968,(R u101 Z1933 101),(R u121 Z2932 121),(R Z3954 u78 78)⟩,⟨(R u21 Z1142 21),Z2167,(R (R Z3234 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4125 u114 114),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1517,(R (R Z2430 u79 79) u112 112),Z3602⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1782,Z2774,Z3859⟩,⟨Z994,(R u101 Z1986 101),(R u121 Z2976 121),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u96 Z1219 96),Z2217,(R u96 Z3299 96),(R Z4042 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1239 57),Z2222,Z3317⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1524 u32 32),(R (R Z2457 u16 16) u44 44),Z3610⟩,⟨Z681,Z1798,(R Z2802 u114 114),Z3864⟩,⟨Z1010,(R u101 Z1998 101),(R u121 Z3027 121),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1319,(R u101 Z2310 101),Z3415⟩,⟨⟨(R u76 Z489 76),(R Z4146 u114 114),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1573,Z2639,Z3680⟩,⟨(R u21 (R u1 Z849 1) 21),Z1857,Z2852,(R Z3900 u72 72)⟩,⟨(R u85 Z1064 85),Z2049,(R (R Z3104 u92 92) u116 116),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1384,Z2344,Z3501⟩,⟨⟨(R Z534 u12 12),Z4162,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 Z1647 96),(R u52 Z2657 52),Z3756⟩,⟨(R Z932 u114 114),(R u101 Z1896 101),(R Z2908 u116 116),(R Z3942 u78 78)⟩,⟨(R u85 Z1106 85),(R Z2139 u44 44),(R (R Z3184 u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4114,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R u21 Z1461 21),Z2389,Z3572⟩,⟨(R u76 Z606 76),Z1727,(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨Z979,(R u101 Z1940 101),(R u121 Z2937 121),(R Z3960 u78 78)⟩,⟨(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3251,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1268 121),Z2257,Z3322⟩,⟨⟨Z455,(R Z4134 u112 112),Z455,Z455⟩,(R u96 Z1537 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3632⟩,⟨(R Z695 u16 16),Z1808,Z2814,Z3874⟩,⟨(R (R Z1037 u92 92) u116 116),Z2016,(R u121 Z3037 121),Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1336 u92 92),(R u101 Z2317 101),Z3447⟩,⟨⟨(R u76 Z501 76),Z4150,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1583 96),(R Z2644 u116 116),Z3710⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u116 116),Z2859,(R Z3906 u72 72)⟩,⟨(R u85 Z1069 85),(R u57 Z2067 57),(R u57 Z3112 57),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R Z1391 u92 92),Z2361,Z3519⟩,⟨⟨(R u76 Z547 76),Z4166,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1659,(R u52 Z2661 52),Z3762⟩,⟨Z941,Z1905,(R u57 Z2924 57),(R Z3947 u78 78)⟩,⟨Z1128,(R (R Z2143 u44 44) u58 58),Z3207,Z4017⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,(R u85 Z1487 85),Z2394,Z3582⟩,⟨Z619,Z1753,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z983,(R u37 Z1961 37),(R u121 Z2941 121),(R Z3964 u79 79)⟩,⟨(R u85 Z1170 85),Z2201,Z3261,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,(R u76 Z2264 76),Z3328⟩,⟨⟨Z469,(R Z4138 u112 112),Z469,Z469⟩,(R Z1551 u78 78),(R u52 Z2553 52),Z3645⟩,⟨Z743,Z1813,Z2829,Z3879⟩,⟨(R u21 Z1044 21),Z2022,(R u121 Z3041 121),Z3985⟩⟩,⟨⟨⟨Z88,(R Z4088 u114 114),Z88,Z88⟩,(R Z1340 u92 92),Z2329,Z3460⟩,⟨⟨Z524,Z4154,Z524,Z524⟩,Z1592,(R u52 Z2649 52),Z3718⟩,⟨Z897,(R u37 Z1875 37),(R u52 Z2871 52),(R (R Z3910 u72 72) u114 114)⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4106 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1398,(R (R Z2379 u78 78) u112 112),Z3525⟩,⟨(R Z564 u79 79),(R u37 (R u1 Z1678 1) 37),(R u52 Z2665 52),Z3774⟩,⟨Z956,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3951 u78 78)⟩,⟨(R u21 Z1133 21),Z2164,Z3211,Z4022⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4122,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1506,Z2408,Z3589⟩,⟨Z663,Z1770,Z2768,Z3840⟩,⟨Z988,(R u37 Z1974 37),(R u121 Z2945 121),(R Z3969 u79 79)⟩,⟨(R u96 Z1213 96),Z2209,(R u96 Z3294 96),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1310 u58 58),Z2276,Z3339⟩,⟨⟨Z479,(R Z4142 u114 114),Z479,Z479⟩,Z1569,Z2594,Z3663⟩,⟨Z830,(R u52 Z1821 52),Z2840,Z3883⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R (R Z3100 u92 92) u116 116),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1364 u59 59),Z2340,Z3491⟩,⟨⟨Z530,Z4158,Z530,Z530⟩,(R u96 (R u80 Z1640 80) 96),(R u52 Z2653 52),Z3735⟩,⟨Z920,(R u101 Z1891 101),Z2895,(R Z3916 u72 72)⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3158,Z4009⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4110,(R Z190 u72 72),(R Z190 u72 72)⟩,(R (R Z1419 u12 12) u32 32),Z2385,Z3564⟩,⟨(R u80 (R u76 Z598 76) 80),(R u101 (R u65 Z1704 65) 101),Z2700,Z3810⟩,⟨Z969,(R u101 Z1934 101),(R u121 Z2933 121),(R Z3955 u78 78)⟩,⟨(R u21 Z1143 21),Z2168,(R (R Z3236 u59 59) u64 64),(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1518,(R (R Z2431 u79 79) u112 112),Z3604⟩,⟨(R (R Z669 u69 69) u78 78),Z1785,Z2776,Z3860⟩,⟨(R u52 Z996 52),(R u101 Z1987 101),(R u121 Z2978 121),(R (R Z3973 u79 79) u114 114)⟩,⟨Z1221,Z2218,Z3301,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
