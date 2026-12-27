import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2379550 : Store4 := (node (node (node (node (node (lf 155655) (lf 855784546461073558) (lf 136905372803303) (lf 100067638165556)) (node (lf 5704425491) (lf 12027664488512367419398) (lf 811059) (lf 5704425491)) (node (lf 94569275629700) (lf 114912791199944) (lf 140203773386943) (lf 94569275629700)) (node (lf 3154436111) (lf 16846151899) (lf 3227975) (lf 3154436111))) (node (node (lf 10000375941) (lf 8389107765) (lf 8389501005) (lf 2031736)) (node (lf 47832446984211) (lf 40136939708425) (lf 8389566517) (lf 47832446984211)) (node (lf 100616656707719) (lf 48933972369477) (lf 3293443) (lf 100616656707719)) (node (lf 7583703081) (lf 6376087639) (lf 3359063) (lf 7583703081))) (node (node (lf 13356032135) (lf 12819325111) (lf 140203907735759) (lf 13356032135)) (node (lf 1777813) (lf 1794255) (lf 113643491687329514818043960) (lf 1777813)) (node (lf 128104447402149) (lf 103367511432038939215151174) (lf 3440927) (lf 128104447402149)) (node (lf 12148170899) (lf 13134604257418583752740) (lf 3424615) (lf 12148170899))) (node (node (lf 13691363460) (lf 46734143692805) (lf 132507192107185) (lf 13691363460)) (node (lf 1288063580033433614) (lf 7449747535) (lf 8389615725) (lf 1288063580033433614)) (node (lf 7315365933) (lf 48934106603593) (lf 3391797) (lf 7315365933)) (node (lf 99517749035156) (lf 8121032807) (lf 3539321) (lf 99517749035156)))) (node (node (node (lf 1204359) (lf 66524279119913) (lf 136904835915945) (lf 131953475846196)) (node (lf 46732801122309) (lf 113812943986823) (lf 2056403) (lf 46732801122309)) (node (lf 30239724216359) (lf 6107603027) (lf 140203706269886) (lf 30239724216359)) (node (lf 11879702695) (lf 68725718605909) (lf 3490121) (lf 11879702695))) (node (node (lf 7231862348606289805445) (lf 139100906021045) (lf 139104396091565) (lf 136354877866086)) (node (lf 47832446984199) (lf 99135754527527676485861384) (lf 8523817079) (lf 47832446984199)) (node (lf 127005875364007) (lf 102762974708232082422267924) (lf 3416479) (lf 127005875364007)) (node (lf 11879686313) (lf 140202699579599) (lf 3490135) (lf 11879686313))) (node (node (lf 4899020807) (lf 17114325167) (lf 140203773452463) (lf 4899020807)) (node (lf 483355) (lf 7315497029) (lf 2056315) (lf 483355)) (node (lf 1044928033423917192) (lf 103367511432038939215052822) (lf 3309863) (lf 1044928033423917192)) (node (lf 29140480991253) (lf 108203214782563847118798918) (lf 3178861) (lf 29140480991253))) (node (node (lf 3154239495) (lf 11953868503918762827780) (lf 1085498367919587504) (lf 3154239495)) (node (lf 1351717) (lf 14966989007) (lf 139105067180221) (lf 1351717)) (node (lf 15906250925) (lf 1549287205854937160) (lf 3359031) (lf 15906250925)) (node (lf 34638307581975) (lf 66527500755017) (lf 3416479) (lf 34638307581975)))) (node (node (node (lf 4630585349) (lf 12819341499) (lf 132506789159081) (lf 1638472)) (node (lf 12147925125) (lf 118211393151111) (lf 1728691) (lf 12147925125)) (node (lf 56627600613383) (lf 6107586579) (lf 8523817073) (lf 56627600613383)) (node (lf 16040452263) (lf 8389369941) (lf 3342667) (lf 16040452263))) (node (node (lf 4764917767) (lf 139100905971885) (lf 138554371571884) (lf 4764917767)) (node (lf 14429642887) (lf 8560262142083443769540) (lf 8523800679) (lf 14429642887)) (node (lf 1035923583082487942) (lf 990910679573217476) (lf 3358995) (lf 1035923583082487942)) (node (lf 1466419) (lf 139652943757518) (lf 3514795) (lf 1466419))) (node (node (lf 13490004103) (lf 1564861) (lf 1974385) (lf 13490004103)) (node (lf 14631256219) (lf 15906513101) (lf 8523833403) (lf 14631256219)) (node (lf 1433773) (lf 122609976631447) (lf 3522857) (lf 1433773)) (node (lf 93091568025198314593337364) (lf 131407277777063) (lf 3391859) (lf 93091568025198314593337364))) (node (node (lf 5436219401) (lf 116561655931012) (lf 958547) (lf 5436219401)) (node (lf 3557105701) (lf 16040714439) (lf 139105000063164) (lf 3557105701)) (node (lf 12684992653) (lf 16711885015) (lf 3522871) (lf 12684992653)) (node (lf 93696104703966975552176150) (lf 7584161865) (lf 3441023) (lf 93696104703966975552176150)))) (node (node (node (lf 78582687194285503361908741) (lf 4094124085) (lf 1117020816129196200) (lf 1736788)) (node (lf 954862087049461892) (lf 1035941177416278150) (lf 8121131093) (lf 954862087049461892)) (node (lf 10847144912193109417990) (lf 14295916691) (lf 3187075) (lf 10847144912193109417990)) (node (lf 8781505959783715618958) (lf 138553297944788) (lf 3424597) (lf 8781505959783715618958))) (node (node (lf 10134610055) (lf 69823216705591) (lf 69826438291503) (lf 10134610055)) (node (lf 1237141) (lf 8560262142083443753096) (lf 7986798647) (lf 1237141)) (node (lf 89464347826477860678582308) (lf 990910679573102740) (lf 3440925) (lf 89464347826477860678582308)) (node (lf 3959873587) (lf 7315677253) (lf 3506533) (lf 3959873587))) (node (node (lf 13490266249) (lf 1613893) (lf 7584211025) (lf 13490266249)) (node (lf 1279072875734843412) (lf 14832738445) (lf 16980598971) (lf 1279072875734843412)) (node (lf 1417261) (lf 972895731106496662) (lf 3522861) (lf 1417261)) (node (lf 103915996995749) (lf 1071984270166769830) (lf 3408249) (lf 103915996995749))) (node (node (lf 10403094675) (lf 56630687899719) (lf 1007715) (lf 10403094675)) (node (lf 99517413531813) (lf 1712209) (lf 2089087) (lf 99517413531813)) (node (lf 3288719399) (lf 6376104027) (lf 3178821) (lf 3288719399)) (node (lf 104465887019174) (lf 7047028777) (lf 1376296) (lf 104465887019174))))) (node (node (node (node (lf 141838207991812) (lf 31339772813353) (lf 132506789404873) (lf 109963242962996)) (node (lf 3556941829) (lf 12027736546106405347334) (lf 679987) (lf 3556941829)) (node (lf 98967322140804) (lf 131955422773452) (lf 140204511707358) (lf 98967322140804)) (node (lf 4228243471) (lf 14967070875) (lf 3375433) (lf 4228243471))) (node (node (lf 11074183301) (lf 8389107757) (lf 8389500973) (lf 2064508)) (node (lf 3691175943) (lf 99135754527527676485877828) (lf 958549) (lf 3691175943)) (node (lf 127005875314855) (lf 102762974726248130400632900) (lf 3326211) (lf 127005875314855)) (node (lf 11879702697) (lf 6376054863) (lf 3408215) (lf 11879702697))) (node (node (lf 7305658333200028598407) (lf 17114325179) (lf 140203907735727) (lf 7305658333200028598407)) (node (lf 1777801) (lf 14631420108) (lf 2040040) (lf 1777801)) (node (lf 128104447402121) (lf 103366625961301253300994070) (lf 3490079) (lf 128104447402121)) (node (lf 12550856883) (lf 13134604255219157598244) (lf 3457383) (lf 12550856883))) (node (node (lf 122887) (lf 4899512325) (lf 132507192074449) (lf 122887)) (node (lf 1288081174635429910) (lf 6375989319) (lf 8389501021) (lf 1288081174635429910)) (node (lf 90673421238059478307602444) (lf 66526426882133) (lf 3473717) (lf 90673421238059478307602444)) (node (lf 103366241058964) (lf 7047274569) (lf 3187075) (lf 103366241058964)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 128108608430249) (lf 136351522422836)) (node (lf 12147925139) (lf 127008023060679) (lf 2056371) (lf 12147925139)) (node (lf 56628003282983) (lf 5704933395) (lf 1148555359906676926) (lf 56628003282983)) (node (lf 12819243183) (lf 6241869909) (lf 3162443) (lf 12819243183))) (node (node (lf 1105927) (lf 12685058221) (lf 132507057627309) (lf 139653412798566)) (node (lf 12282159251) (lf 128106595147913) (lf 8121147495) (lf 12282159251)) (node (lf 127005338427527) (lf 102762974726246480931749908) (lf 3514795) (lf 127005338427527)) (node (lf 132503030833321) (lf 122610177982670) (lf 3539287) (lf 132503030833321))) (node (node (lf 4899020805) (lf 140200551866551) (lf 140203773255855) (lf 4899020805)) (node (lf 745499) (lf 7315628109) (lf 8523849851) (lf 745499)) (node (lf 1044931881915957384) (lf 103367511432038389123694614) (lf 3375401) (lf 1044931881915957384)) (node (lf 31339638464533) (lf 108203214782563847118798886) (lf 3342701) (lf 31339638464533))) (node (node (lf 113811198697607) (lf 117111747322053) (lf 1085498367919390896) (lf 113811198697607)) (node (lf 29140078370853) (lf 16040730831) (lf 139105067049149) (lf 29140078370853)) (node (lf 12684992677) (lf 119311441764553) (lf 3408183) (lf 12684992677)) (node (lf 93694038668630720082395158) (lf 66527500754985) (lf 3359103) (lf 93694038668630720082395158)))) (node (node (node (lf 2483200005) (lf 12685107379) (lf 136904835670185) (lf 126457259802696)) (node (lf 14295408773) (lf 127007486173319) (lf 137454121795762) (lf 14295408773)) (node (lf 56628540203047) (lf 12470404365078758055954) (lf 8389599345) (lf 56628540203047)) (node (lf 12819226767) (lf 139103053766869) (lf 3342675) (lf 12819226767))) (node (node (lf 4765048839) (lf 1135011022429913260) (lf 1957999) (lf 4765048839)) (node (lf 14429905047) (lf 7969930299079227113608) (lf 8523800663) (lf 14429905047)) (node (lf 1035927981531652230) (lf 990910679573217428) (lf 3490067) (lf 1035927981531652230)) (node (lf 3691421747) (lf 1859683) (lf 3375461) (lf 3691421747))) (node (node (lf 110512261111943) (lf 1564849) (lf 7584211053) (lf 110512261111943)) (node (lf 4093861909) (lf 14832738501) (lf 8255135803) (lf 4093861909)) (node (lf 1532077) (lf 122609976533143) (lf 3162411) (lf 1532077)) (node (lf 93091568007182266614972436) (lf 1071984270166999238) (lf 3539315) (lf 93091568007182266614972436))) (node (node (lf 1204243) (lf 116561924366468) (lf 958515) (lf 1204243)) (node (lf 2751766533) (lf 16040845519) (lf 139104999932092) (lf 2751766533)) (node (lf 15906349229) (lf 14564368585) (lf 3391803) (lf 15906349229)) (node (lf 93696104730989123407757334) (lf 7584161833) (lf 3539327) (lf 93696104730989123407757334)))) (node (node (node (lf 10000343173) (lf 8389107771) (lf 1941613) (lf 1753174)) (node (lf 1237015) (lf 1035945575865442438) (lf 8121131061) (lf 1237015)) (node (lf 100617059377319) (lf 14698602707) (lf 3195139) (lf 100617059377319)) (node (lf 1450033) (lf 138553297944780) (lf 3473749) (lf 1450033))) (node (node (lf 13355835527) (lf 4228309039) (lf 140203907735783) (lf 13355835527)) (node (lf 1237129) (lf 181425459019852) (lf 7986667575) (lf 1237129)) (node (lf 89464347826474012186542088) (lf 1761367) (lf 3490077) (lf 89464347826474012186542088)) (node (lf 3691405331) (lf 6644342821) (lf 3539301) (lf 3691405331))) (node (node (lf 106501) (lf 46734412161093) (lf 7584210993) (lf 106501)) (node (lf 1279072875734794252) (lf 8707854109071898083468) (lf 17114816731) (lf 1279072875734794252)) (node (lf 4094042157) (lf 999917878962077846) (lf 3457327) (lf 4094042157)) (node (lf 103915996881045) (lf 1071983720075411622) (lf 3449251) (lf 103915996881045))) (node (node (lf 7748434236364146507923) (lf 47833655336967) (lf 1007699) (lf 7748434236364146507923)) (node (lf 95119098552453) (lf 7583965257) (lf 8523735135) (lf 95119098552453)) (node (lf 4228259887) (lf 14967087323) (lf 3227973) (lf 4228259887)) (node (lf 104465887019158) (lf 66528037642281) (lf 126455112319016) (lf 104465887019158))))) (node (node (node (node (lf 1106053) (lf 66524279136309) (lf 132506789404841) (lf 1474612)) (node (lf 5704425477) (lf 118211393167559) (lf 111830139851395718072385586) (lf 5704425477)) (node (lf 98967590576260) (lf 1728595) (lf 140204511707326) (lf 98967590576260)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3408201) (lf 7449600047))) (node (node (lf 13221666949) (lf 12685107381) (lf 13429788193594314162220) (lf 2080894)) (node (lf 5838659591) (lf 99135754527523827993837576) (lf 958517) (lf 5838659591)) (node (lf 127004935774343) (lf 102762089264516544363790356) (lf 3350935) (lf 127004935774343)) (node (lf 132503030849705) (lf 8523604055) (lf 3424599) (lf 132503030849705))) (node (node (lf 1122313) (lf 12819292335) (lf 132507191861423) (lf 1122313)) (node (lf 118757323341960) (lf 1679437) (lf 2040024) (lf 118757323341960)) (node (lf 792726454291169416) (lf 103367511432038939215151126) (lf 3522847) (lf 792726454291169416)) (node (lf 12282388627) (lf 13134604257418583506980) (lf 3506535) (lf 12282388627))) (node (node (lf 385039) (lf 5704884293) (lf 132507192074417) (lf 385039)) (node (lf 1288081174635429902) (lf 7449731143) (lf 8389369917) (lf 1288081174635429902)) (node (lf 11879686309) (lf 66526426882121) (lf 3506485) (lf 11879686309)) (node (lf 1499191) (lf 7047274537) (lf 3219847) (lf 1499191)))) (node (node (node (lf 1089541) (lf 8254906427) (lf 136905372803273) (lf 1490998)) (node (lf 14295408787) (lf 118210990497927) (lf 1859795) (lf 14295408787)) (node (lf 30239321546759) (lf 6107619411) (lf 8523849849) (lf 30239321546759)) (node (lf 16040468655) (lf 68725718556749) (lf 3244363) (lf 16040468655))) (node (node (lf 4764803079) (lf 16980091061) (lf 139104127393965) (lf 139654083887216)) (node (lf 14429642899) (lf 119311039013061) (lf 8121147479) (lf 14429642899)) (node (lf 127005875298439) (lf 102762974726248130400518164) (lf 3547567) (lf 127005875298439)) (node (lf 16174686381) (lf 139652943790294) (lf 3178841) (lf 16174686381))) (node (node (lf 4899282953) (lf 140200551833775) (lf 1080995317645164718) (lf 4899282953)) (node (lf 12483518610) (lf 14027432133) (lf 8389615707) (lf 12483518610)) (node (lf 1044931881915941000) (lf 122610110882003) (lf 3408169) (lf 1044931881915941000)) (node (lf 93089501971846011145191444) (lf 108203214755541699262988326) (lf 3482023) (lf 93089501971846011145191444))) (node (node (lf 13825851535) (lf 117111478853765) (lf 1085498367650955440) (lf 13825851535)) (node (lf 3020234789) (lf 14027448463) (lf 139104127525053) (lf 3020234789)) (node (lf 11611185293) (lf 14564384981) (lf 3473719) (lf 11611185293)) (node (lf 93696104730989123407855654) (lf 57731273269289) (lf 3383707) (lf 93696104730989123407855654)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 1117024664621465800) (lf 131954818023496)) (node (lf 14295670933) (lf 127008023044231) (lf 8389599349) (lf 14295670933)) (node (lf 56628540137479) (lf 14430150867) (lf 211114689265776) (lf 56628540137479)) (node (lf 16040583343) (lf 139103053717709) (lf 3375445) (lf 16040583343))) (node (node (lf 11208302727) (lf 1564735) (lf 69826572574823) (lf 11208302727)) (node (lf 118209782145171) (lf 8560262138234951729288) (lf 8523800631) (lf 118209782145171)) (node (lf 1384489) (lf 972894631594852500) (lf 3522835) (lf 1384489)) (node (lf 3959857203) (lf 843875) (lf 3391845) (lf 3959857203))) (node (node (lf 11342520453) (lf 1548465) (lf 62129856946257) (lf 11342520453)) (node (lf 6241345557) (lf 15906480325) (lf 17114833147) (lf 6241345557)) (node (lf 1532079) (lf 999917878962176198) (lf 3244331) (lf 1532079)) (node (lf 93091568025196665124454420) (lf 1071984270166999206) (lf 3252619) (lf 93091568025196665124454420))) (node (node (lf 1543675923) (lf 1630279) (lf 974931) (lf 1543675923)) (node (lf 3557138469) (lf 14966972559) (lf 1139548160517701820) (lf 3557138469)) (node (lf 8707709976289488437388) (lf 16711885013) (lf 3473723) (lf 8707709976289488437388)) (node (lf 93696104730988573316399126) (lf 8121032777) (lf 3211649) (lf 93696104730988573316399126)))) (node (node (node (lf 11074084997) (lf 4094074925) (lf 8389533805) (lf 1884262)) (node (lf 3691175955) (lf 1646665) (lf 1024117) (lf 3691175955)) (node (lf 96218610196615) (lf 14430134419) (lf 3227907) (lf 96218610196615)) (node (lf 3288719401) (lf 138553297895628) (lf 3490133) (lf 3288719401))) (node (node (lf 11208417415) (lf 69823216672815) (lf 132507192058063) (lf 11208417415)) (node (lf 1777815) (lf 1695949) (lf 2039929) (lf 1777815)) (node (lf 89464347826477860678582280) (lf 52232775721031) (lf 3522845) (lf 89464347826477860678582280)) (node (lf 12282405043) (lf 7315431461) (lf 3359079) (lf 12282405043))) (node (node (lf 368653) (lf 5167980613) (lf 7584194609) (lf 368653)) (node (lf 4228079639) (lf 1695823) (lf 17114816699) (lf 4228079639)) (node (lf 7315267629) (lf 999917328870719638) (lf 3522863) (lf 7315267629)) (node (lf 103366241173668) (lf 1908841) (lf 3473785) (lf 103366241173668))) (node (node (lf 1220629) (lf 56630687948871) (lf 1007667) (lf 1220629)) (node (lf 99517145063557) (lf 132505178595529) (lf 115457101795695841518534718) (lf 99517145063557)) (node (lf 7449485359) (lf 14832853147) (lf 3293509) (lf 7449485359)) (node (lf 100617260679318) (lf 62129453998121) (lf 131952670539816) (lf 100617260679318))))) (node (node (node (node (lf 1204357) (lf 66524279136297) (lf 136904835915977) (lf 126455917625396)) (node (lf 5704687637) (lf 127007486189767) (lf 2056419) (lf 5704687637)) (node (lf 1368103) (lf 5839167571) (lf 140204511576254) (lf 1368103)) (node (lf 91277957943850287122137102) (lf 1810525) (lf 3457353) (lf 91277957943850287122137102))) (node (node (lf 13221798021) (lf 16980091067) (lf 139104396091597) (lf 131956831289446)) (node (lf 5838921751) (lf 99135754527527676485877768) (lf 7852433461) (lf 5838921751)) (node (lf 100617059360903) (lf 102762974726248130400632852) (lf 3391749) (lf 100617059360903)) (node (lf 16174686383) (lf 140202699612375) (lf 3473751) (lf 16174686383))) (node (node (lf 2751537159) (lf 17114325175) (lf 140203773452495) (lf 2751537159)) (node (lf 221203) (lf 6241755205) (lf 16712007896) (lf 221203)) (node (lf 1044931881915957412) (lf 103367511405016791359471638) (lf 3227943) (lf 1044931881915957412)) (node (lf 1482805) (lf 1892455) (lf 3539303) (lf 1482805))) (node (node (lf 647183) (lf 5704818693) (lf 1085498367919587536) (lf 647183)) (node (lf 1288081174635397134) (lf 14027448519) (lf 114852565098911132447113276) (lf 1288081174635397134)) (node (lf 12685025453) (lf 66526426865737) (lf 3522869) (lf 12685025453)) (node (lf 31339772698647) (lf 66528037642343) (lf 3391869) (lf 31339772698647)))) (node (node (node (lf 1409359877) (lf 94905178124558541550665754) (lf 136905372803241) (lf 136351656640566)) (node (lf 117110136283283) (lf 127008023109831) (lf 1859763) (lf 117110136283283)) (node (lf 56628540153895) (lf 5839151123) (lf 8523849841) (lf 56628540153895)) (node (lf 12819226791) (lf 6241820749) (lf 3293515) (lf 12819226791))) (node (node (lf 2617434119) (lf 16980091053) (lf 131957301805228) (lf 2617434119)) (node (lf 12282159239) (lf 128107132035269) (lf 8121147447) (lf 12282159239)) (node (lf 819750800968704134) (lf 121510330671253) (lf 3383707) (lf 819750800968704134)) (node (lf 16174686377) (lf 139652943790286) (lf 3318163) (lf 16174686377))) (node (node (lf 11342520455) (lf 1144019321196298414) (lf 1144045712428351662) (lf 11342520455)) (node (lf 14631002258) (lf 14832771277) (lf 8389615675) (lf 14631002258)) (node (lf 163831125229612) (lf 122609976631495) (lf 3457321) (lf 163831125229612)) (node (lf 93091568025198314593337380) (lf 108203214782563847118569510) (lf 3359091) (lf 93091568025198314593337380))) (node (node (lf 5435940873) (lf 112163609419908) (lf 1085497268139327664) (lf 5435940873)) (node (lf 29139809902597) (lf 14966972615) (lf 139105000063196) (lf 29139809902597)) (node (lf 15906218149) (lf 14564384969) (lf 3506487) (lf 15906218149)) (node (lf 93696104730989123407855638) (lf 8121098345) (lf 3408255) (lf 93696104730989123407855638)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 1080992019110232232) (lf 136352864600136)) (node (lf 117110136283269) (lf 963883583378350214) (lf 991349) (lf 117110136283269)) (node (lf 10846928735012546469894) (lf 14698586323) (lf 3162371) (lf 10846928735012546469894)) (node (lf 16040452239) (lf 121510666338508) (lf 3391829) (lf 16040452239))) (node (node (lf 13355786375) (lf 4228341815) (lf 62129856897071) (lf 13355786375)) (node (lf 118209782145159) (lf 8560262142083443769480) (lf 7986798679) (lf 118209782145159)) (node (lf 22542605918217) (lf 990909030104334484) (lf 3391773) (lf 22542605918217)) (node (lf 3557187603) (lf 1884387) (lf 3457381) (lf 3557187603))) (node (node (lf 13490004101) (lf 12752224432) (lf 62129856946225) (lf 13490004101)) (node (lf 6241624091) (lf 15906611405) (lf 16980599003) (lf 6241624091)) (node (lf 12483674284) (lf 999917878962176150) (lf 3309867) (lf 12483674284)) (node (lf 93091568025198314593222676) (lf 1044962122311188646) (lf 3375481) (lf 93091568025198314593222676))) (node (node (lf 82814444134824463330082835) (lf 56630151028807) (lf 974899) (lf 82814444134824463330082835)) (node (lf 3557072901) (lf 16040714383) (lf 139104060407996) (lf 3557072901)) (node (lf 1433647) (lf 16711885001) (lf 3547567) (lf 1433647)) (node (lf 105015642742935) (lf 8121032745) (lf 3342721) (lf 105015642742935)))) (node (node (node (lf 13221568645) (lf 68723570810925) (lf 7584194605) (lf 1966192)) (node (lf 5838659603) (lf 48933166964805) (lf 8389566549) (lf 5838659603)) (node (lf 127005338443943) (lf 1744981) (lf 3252619) (lf 127005338443943)) (node (lf 3288703017) (lf 1826911) (lf 3539285) (lf 3288703017))) (node (node (lf 13355901063) (lf 8523341879) (lf 132507192058031) (lf 13355901063)) (node (lf 1220745) (lf 1794253) (lf 8121032761) (lf 1220745)) (node (lf 89464347826477860678565896) (lf 48934106488855) (lf 3408159) (lf 89464347826477860678565896)) (node (lf 12550840499) (lf 13134604257418583752772) (lf 3408231) (lf 12550840499))) (node (node (lf 630797) (lf 5704851525) (lf 132507192107217) (lf 630797)) (node (lf 6375563287) (lf 5436465223) (lf 2072701) (lf 6375563287)) (node (lf 4094009381) (lf 1777753) (lf 3375413) (lf 4094009381)) (node (lf 103366241173652) (lf 7584161895) (lf 3506553) (lf 103366241173652))) (node (node (lf 3556941843) (lf 56630687883271) (lf 811091) (lf 3556941843)) (node (lf 99517413499013) (lf 132505178579145) (lf 140204578824415) (lf 99517413499013)) (node (lf 4228243495) (lf 14967070931) (lf 3162439) (lf 4228243495)) (node (lf 104465886920854) (lf 66527500509225) (lf 139649252048936) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18be30c83630c35 0xd12318c1bd03f5 0x9240ab4633860e 0x17a42da42438486) (w 0xd2423a83428c6b 0xd261d483548687 0x15a223ac5ed0b41 0x17a42f346378bda)) (q (w 0x18e624783d48bcf 0x9ba31dc4890a05 0xc5c1988333004a 0x1e603c80cc8c7b) (w 0x18fe23b84830689 0x190627784890665 0x29c321c1b303dd 0x191e26a84ee8c8b))) (q (q (w 0x19261838361064d 0xcd22f5c5ed0bd5 0xf22325c09704da 0xddc308464d876a) (w 0x14da328c6210c9f 0x135427945378bd2 0x195604a83328ca7 0x195e2d085ed0b29)) (q (w 0xca232cc22d0ca5 0x12641b183410cae 0x173c242465b860e 0xdcc30c45cf8a5e) (w 0xdbc30d465d8c22 0x17342d3465f8c22 0x18dc2af46618b86 0x131a332c1ed0cc7)))) (q (q (q (w 0x11fc1e146678826 0x19ae2f485968cd3 0xd62336c20503a5 0x176c2cc466f8516) (w 0x14e606d832b0a72 0x13c22ccc26b0661 0x12b432d467189aa 0xcae24c832a8cb7)) (q (w 0x7b2339c1a902ad 0x7b20c1c1830302 0x6cc33645698ad2 0xe1c20d84f48cdb) (w 0x75c23981cc89eb 0x75e24584f0839b 0x163a239c52b0a75 0x53c15d85570b5e))) (q (q (w 0x14ee09081fc8a57 0x2a2c7c1af04ad 0x8b42794675851a 0xc94238832c8cef) (w 0x814332866c864b 0x15842f485d8865b 0x19e618a83328ccb 0xcb60d984af0659)) (q (w 0x95a33dc12103fd 0x8b407c867d8486 0x1a0624083c28cff 0x1a0e15a82cd056d) (w 0x1592342c5e90ac1 0xca40e9859d0b62 0x16dc2e6859a8d0f 0x1a2e1e183290d13))))) (q (q (q (q (w 0x1672125c24b02ad 0x129c343459d8b62 0x1a360d7814c8d0f 0x16f2347c41b09ed) (w 0x1a4e2d986918bda 0xf3234ac49103f9 0x155c0a746938d26 0x102c092814a8aaf)) (q (w 0x1a66178844e8d2f 0x53234dc2d508cd 0x11ba34ec1a901f2 0x15aa34fc4290356) (w 0x6cc2b081ef0a52 0x12bc24d866d040a 0x5340b784688ac3 0x6bc0a546a18822))) (q (q (w 0x135428146a38822 0x1a9e2ea851c8d4b 0x55a354c0030aaa 0x1632355c2290462) (w 0x1a9e15d80030d4e 0x7b2356c1b3039d 0x149429146af8366 0x14960e0807a8a47)) (q (w 0x16d4191847f077d 0x16a22dac5290b2e 0x3c409c45a98b62 0x55a1f9c3f30d63) (w 0x5a423346b38386 0x12ec32246b588da 0x119c35a84308c8b 0x1ade26e81568d6b)))) (q (q (q (w 0xc8a2c4c5b10b11 0x147400146b984be 0x14bc2b4451d8a3e 0x63c0c482568a3f) (w 0x15a617c84668a5f 0x11a423682d10861 0x4a435981fa8d77 0x9c601382708d7b)) (q (w 0x154235fc1bd03b9 0x14b42b845518a5a 0x1b0608f81568ae3 0x53a296c52d0acd) (w 0x15540a745678d52 0x1aa624081ec8aab 0x55a2c6c58d0575 0xfc415146c3844a))) (q (q (w 0x18d42a643f184be 0x1b1e0b581de8d8b 0xc922c3c5cd0b0d 0xa294c5290b2e) (w 0x153a28bc5190a2e 0x135428245198b9a 0x7cc23b81ea8a9f 0x7ce0d981f083d7)) (q (w 0x11de07883f90275 0x152a364c377098d 0xc541ab46cb8bda 0x1b0e11586c28d9b) (w 0x4e2367c2590671 0x17b42d946d18aa2 0x1b5624083c08da7 0xb4423446d783a6)))))) (q (q (q (q (q (w 0x11fc1e446d988da 0xe4432446db868e 0x1b7e1c883268dbb 0x1b8606480cb0a55) (w 0x130a371c5db0be1 0x195c19346e58802 0x128c19446e78c66 0x6fc08081dc8dd3)) (q (w 0x17a42df415382a6 0xfc02081fc8dd7 0x192432b83468ddb 0xc1c25b827906c2) (w 0x7d4241834a8c93 0x29c1d2856d0b4e 0x1a241df434b847e 0x1bbe20d84f08b4f))) (q (q (w 0x1b8e27e86e30b81 0x165a2e1c5cd0b85 0x1b2c2de45978dd6 0x1b2e03286e08b7b) (w 0x31c03180650acd 0x1bae07180e70192 0x1bc6083809b03f9 0x77a2dbc5cd0b6d)) (q (w 0x1f4379c4f30916 0x1bd61918329070e 0x3a424586ef0789 0x175a37bc1e303be) (w 0x91c0fc46f988ea 0x1bf612c83c28df7 0x6e00d801d03c5 0x7dc37fc03d025d)))) (q (q (q (w 0x1b4c2d041f7831e 0x9e412f83470786 0x25419a46d3876a 0xf6c24385048e03) (w 0xaa617d82a88e07 0x141217dc3150e01 0x148c0014705831a 0x36c02e86e08a47)) (q (w 0x10ec09846e181b2 0x1c1e28281f90886 0x1412125c24d0495 0x35407147098866) (w 0x16542a083290646 0x16842d285ed0bb6 0xc1c1b0825f068a 0x6440fc40d58946))) (q (q (w 0x18c40c781fc8a83 0xed41e545a1837a 0x1b1e36381e08b4b 0xf32385c24b0c61) (w 0x12dc13c870d876a 0x1c4612386308e1f 0x782389c6b70a09 0x176c2e047158202)) (q (w 0xd8c18386de8b83 0x89c0ab45db892a 0x21c36f4717845e 0x5541194719894e) (w 0x122c282471b82a2 0x1b9e18386e68e3b 0xd0238fc01f0669 0x15dc2a2472184f2))))) (q (q (q (q (w 0x182c10386008a8b 0x824101860e8c03 0x110c35b46018c02 0xbea305c5090a0e) (w 0x126c33642fb86da 0x14e02986968c1f 0xcb2336c3e30e1d 0x127c36f432d8936)) (q (w 0xd2e25a834a8d2f 0x1b4a350c1ab0d41 0x148400146d3896e 0xe28d80028a43) (w 0x1da00cc5270031 0x14cc03b451b8a62 0x1de29a80768a4f 0x58a0a7c553029d))) (q (q (w 0x156c0c341638ab2 0x61e2ae81868a63 0x83a299c573041d 0x162c15d420f8aea) (w 0xaee2c882ba8a6b 0x1212189c5930625 0x174c24245538ba2 0x146e2f6851a890b)) (q (w 0x14ca00cc5e90031 0x17a42a945338bd2 0x14c62e685308aa7 0x149a2a1c5b10a85) (w 0x15dc29e45278b62 0x1de2bb80768a7b 0x61a0b1c57702c5 0x178c2bf41878aee)))) (q (q (q (w 0x53e2f1814e8ab3 0xa29ac5e30a69 0x17542a340038bca 0x156e2ea857a8a8f) (w 0x15f22aec5d50b01 0x16bc29045738b5e 0x15d635e81fe8a43 0x1b4a2bbc2bf0c79)) (q (w 0x3c436b457b87c6 0x15fe07883c48afb 0x18d40788681039d 0x2a2c0c4a50d0a) (w 0xf5a2c5c0af0156 0x15c40f743d78246 0x164e0b984f28b23 0x81432245af885e))) (q (q (w 0x19940e845b1847e 0x174612581fa8b9b 0xf0c0ae82c90a55 0x10ec23445d38782) (w 0x9ec28e45d5880a 0x9ee1a28343061e 0x1822187c0fd03c1 0xfbc31645e387de)) (q (w 0x12b41b186328bcb 0xf841f786268bd3 0x16be2d784ee8bdb 0x182632a83190015) (w 0x189e19882d50b5d 0x128c133805b0a71 0x6dc063851a8a73 0x38c36580e68a37))))))) (q (q (q (q (q (q (w 0xf52316c0e700ce 0xcda31ec43b0246 0x8c0ee465584b2 0x54e0a981bf0d03) (w 0x1a9a2bcc57904d1 0xf0a35ec30b0612 0x1f423f81e301d2 0x1b2e25183250646)) (q (w 0x1b2a369c16f085d 0x1b4a365c66b0c6a 0x4442b346d385ae 0x135428346d78216) (w 0x8c0b781008dbf 0x13cc24581dd03be 0x54c0ef470f89ee 0x12241ac4153837e))) (q (q (w 0x1c9608785a48e47 0xf32393c5190bb9 0xb5c2794729821e 0x1cb614283488e57) (w 0x7c22ccc3950b31 0x10a4338472f821a 0x14d42e484248e63 0x1cce14583548a6b)) (q (w 0x77a39ac15d0849 0x8ac3054737837a 0xf3239cc24704ae 0x5ec0f6473b8902) (w 0x108413285b48e7b 0x1cfe01883cc8843 0x1d060be81790b49 0x13041e085b70bb9)))) (q (q (q (w 0x1d0e24b84ab076a 0x1cfa3a2c22d0e6d 0x10ec236473f805e 0x1d261da83be8e8f) (w 0x14223a5c22d0d7d 0xa2c1e9474d8876 0xf023a7c43b0806 0x12ac38647518766)) (q (w 0x1d4e20d84ee8e1b 0x4ea3aac0270015 0x12ac2d240138026 0xcd4169839a8eaf) (w 0x8c611887308eb3 0x91c39c81ad0c15 0x1ce612282568e63 0x70404786c70e29))) (q (q (w 0xc2419147158c96 0x1d7625c87248eb7 0x4f23afc2430c15 0x90c38947618b7a) (w 0x4ea389c1ad034e 0xed408783c30d8a 0x1c9417283cc8d8b 0x43c25c83b507ca)) (q (w 0x100c21d86d885cb 0x1cca36cc43b0e26 0x13f2392c36b062a 0xb4c13747638866) (w 0x23c3b2c333066a 0x10a42784767800e 0xb0a3b4c1570d56 0x1dae199833505a6))))) (q (q (q (q (w 0x1db6281848707a5 0x7b43b7c5710b8d 0x147e28f854a8ee3 0x12e408787610799) (w 0x55a3b0c3e5076a 0x90a3b9c1ad034e 0x122c0f042318462 0x90c22485088eeb)) (q (w 0xb0a3bbc22b0d86 0x12e43944779850a 0x1a0c13982b48e53 0x1d860cd87608ef7) (w 0x1df615b801f0561 0x77a3bfc2730561 0x65422646818d02 0x1cae39586708f03))) (q (q (w 0xd6a377c2170ddd 0x2a05bc28d016e 0x110c2824783863a 0x109c1ca86468f0b) (w 0x1e2608a81f08f0f 0xb7e17082df0791 0xd52170c11b03f1 0x101431e478b874e)) (q (w 0x1e3624c86e68c7b 0xe623c7c3710989 0x1c4a1ccc39d057e 0xdc14c439d8876) (w 0x1e4e05983568f23 0x19c22fec3ef0bf9 0x110c38b825708c2 0x49c0ff44618a9e)))) (q (q (q (w 0x2cc34a8358824f 0x1e56028800a8d2b 0xd5c3cbc2ef0531 0x1e6e05385e88f33) (w 0x141a3cec6c70201 0x18e40fc479f873e 0x1e8e0e583c28f43 0x150235cc4a30d71)) (q (w 0xc541ac4195832a 0x1e96179844c8a83 0x1bea3d3c23108c1 0x4a4224871d8e3a) (w 0x1eae01e81308f53 0x1ada373c4b30dcd 0x92c2848507032a 0x1ebe12f868a8f5b))) (q (q (w 0x1b6e23a86910db5 0xca20c4c1890261 0xf7c1e047b18b4e 0x18dc2eb47b3876a) (w 0xcc401283328f6b 0x77c0e087548f6f 0xddc26247b983c6 0x1ef622185088f77)) (q (w 0x111c3dfc28707a5 0x1f0e21d85028f83 0xd5a3e2c08703a1 0x1df43bf47c7873e) (w 0x16462c885aa8eff 0x16ea3e4c6d10b75 0xbbc1ac47cb8a5a 0xbbc1d747cd86ae)))))) (q (q (q (q (q (w 0xdd426247cf86b2 0xccc16983348fa3 0x1d663ac83328fa7 0xd5a3eac28f0691) (w 0x15ba01fc355007e 0xf41ac47d78a86 0x140c3c085068fb3 0x1f6e1bb86668f03)) (q (w 0x16623eec04f0295 0x13022ccc31506d6 0x1f5c0f747df87fe 0x6cc0e847d781c6) (w 0x70418e807a8fc3 0x130203dc0ad0116 0x1f8e257820707ee 0x1f9624c83630981))) (q (q (w 0x1f9e16a82d309dd 0x1fa617482eb0a11 0x13ba3f5c059056d 0xaca3f6c3310912) (w 0xa2c1ec47ef80ae 0x1fce18e866e8fe3 0x130a3fac40d0d91 0xbf423647f7881e)) (q (w 0x106609a84188ff3 0xd6c02882e90565 0xa641aa47fb8162 0x1f4c1cd82c106f6) (w 0x1ffe3f4846a8ffb 0x19e2400c2490f09 0xd5a33cc09506da 0x7140fe48038636)))) (q (q (q (w 0x201e02c86a2900b 0x1d4e1df83870ea5 0x7fa404c1c90aa5 0x48c0fe480b848e) (w 0x203e04a81e0901b 0x1a5601a80370d29 0x1312408c2bf075d 0x2543a2481386be)) (q (w 0x205e1ee84c2902b 0xd6c1ab82950f05 0x19ce0d1867286af 0x1e0e08f81a50295) (w 0x96012832f04e5 0x19b413c81370549 0xb2c1bc82ba826f 0xc6404785248597))) (q (q (w 0xcbe31f81ee811f 0x1b1a292c31b0f15 0xcc1a3478b8122 0x175c2b8847503e2) (w 0x15ea40cc0a90bc2 0x19841a1457b860e 0x1312330c2790cda 0x914170481b8182)) (q (w 0x25e04b830e85c3 0x1422187c3730c95 0x12440f0481d873e 0x208621d854e903f) (w 0x2072411c0f9028d 0x1c9c09d481d8866 0x1c5618c8714904b 0x1fe2413c43b0d75))))) (q (q (q (q (w 0x81426047f98882 0x7e2415c3631053 0x14b40e7482d8386 0x85c347482f8bc2) (w 0x1b3e03e86ce9063 0x1fca419c2470a9d 0xbac22747f3815a 0x19ba175c46908de)) (q (w 0xb4c012483586de 0x1fce1b787f2804b 0x1d5a386c3e10e19 0x12b43f2475787c2) (w 0x1f8e24b87e28fcb 0x1b223c1c4050f05 0xe4c2bb4407880e 0x146e03f851a8aef))) (q (q (w 0x1d0a2bfc4a50afd 0x135439546c987c2 0x15ee1b0857a8e57 0x10822dac4a30b69) (w 0x12b43c64421893e 0x1b6e25b86da8e87 0x15f23c6c4bb1031 0x21429c457d894a)) (q (w 0x1b161f286c48a73 0xeb61d682c10761 0x1d9a1d8c3e50eb9 0x128c2bd475d8632) (w 0xe361c684208af7 0x1ea2210c3630e85 0x3e43a54743849a 0x3c425283c28ecf)))) (q (q (q (w 0x202419447a9876a 0x1d439f85669013 0x74c0e7817b0416 0x14b435781f10272) (w 0x12e40d985710aa2 0x56c0e7420b821e 0x1544296820b0272 0x4e2105c10f0366)) (q (w 0xf943a081850a3e 0x147e1d8810f0972 0x5439f80750a41 0x18dc0e983c303e2) (w 0x15342a586850c6a 0x12e41da81b3094a 0x1d0608783e501e2 0x14b4105800f03a5))) (q (q (w 0xc2c242420b8366 0x1cd42908269099a 0x4415082c908ae 0x16ec1e183c10ba6) (w 0x4ec09c802d0416 0x53c2b985c90e82 0xf3417284a50aae 0xed425c810f07ca)) (q (w 0xec407881b30a3e 0x134c1888484829f 0x9a435e84848623 0x163429a855b099e) (w 0xc242bc42698592 0x134c18884850a2e 0x115c0ae814f04d2 0xf0c1e082a10592)))))))) (q (q (q (q (q (q (q (w 0xb94252820b0b76 0x4ec01681390762 0x12e408783e5079a 0x3dc0e9415d876a) (w 0x16dc09b83c28417 0x16542cd86910b0e 0xed41b083070d72 0xb5427b41378946)) (q (w 0x74c3e583c284d3 0x1aa41e542a1894a 0x9ba0bec17d02f6 0x1c043e98309804e) (w 0x12dc3144311812a 0x9e41e44457895a 0x2b40054485876a 0xfdc2ff44cd8162))) (q (q (w 0x24002809889a7 0x12dc13c83468133 0x2840dd81f08a2f 0x1b0c12187bc8377) (w 0x1be43f2451f8456 0x1e74407455b8bd2 0xeb22bcc0950ae7 0xdb43fe45c98a0a)) (q (w 0x18922e9c0950cf2 0x19b428585c30696 0x174c30d85c904f2 0x47c0c8818f0c3a) (w 0x1b0c3398145020e 0x122c02a860d0c22 0x78c11681bf037a 0x1244187809501fa)))) (q (q (q (w 0xcda04bc005012e 0x9bc19b418f8736 0xfbc1fa86148697 0x51408e86c28b93) (w 0x704005804f04aa 0x78604b809503c2 0xeac15f837b0695 0xafc1be834a8ba7)) (q (w 0x23e18c808f01a2 0xaf4160826f031d 0xf041da861c831f 0x106c21786350f06) (w 0x19dc27883950b46 0x143413a86230686 0x64c3128043074a 0x2f408e84970486))) (q (q (w 0x55c02780a704ae 0x3e41fa800b0ce6 0x7040df860d01d2 0x77c39b81e30916) (w 0x18441af8097012a 0x18841b6861b06e6 0x112c1d5434b86ea 0x124c2828507062e)) (q (w 0x1ddc305841486fb 0x63c2e945ff8456 0x1224246837c831f 0x1b0c11685ff031e) (w 0x4743ee850d0c4a 0x78404781d90016 0xdb41b98097012a 0x188c36183750c42))))) (q (q (q (q (w 0x9441128673045a 0x1892047c0bd0696 0x2f40ff418f8a1a 0x187a0ecc2450236) (w 0x189428f81e18a26 0x1d64310837b0a1a 0x1d7411686670c46 0x70418c860903be)) (q (w 0x25c04780950012 0xd2e22181e08633 0x94412a86230332 0x147e11686c306fb) (w 0x6fc07c86730cf9 0xe428f81df03c6 0x25402780c5007a 0x25c18c800b011e))) (q (q (w 0x147e288861e8073 0x78c24883110d46 0xe4312803d03be 0x23c04a804f018a) (w 0x23e04b83190016 0x8b404bc50d0c45 0xe601c8625011e 0xe601c87d10c41)) (q (w 0xeba047c37b0755 0x152408b431186f6 0x1d603a873f0a42 0x1f7a08bc3b50f5d) (w 0xb4c13443198412 0x13dc26b839684d3 0x3c40e9454989e2 0x17fe25788288ba7)))) (q (q (q (w 0x51a304c2cf0565 0x13ba305c14b003a 0x2cc0fd46158916 0x1b32333c4910c53) (w 0xa641ad467d8166 0x46c35946a986ae 0x1a9a35ec1ff0ba2 0xdcc19c425b84b6)) (q (w 0xa5a366c26d0126 0x12443804297806e 0x16342ae82828df3 0x81c36885e08e03) (w 0x1c9c09e46d18fc6 0x43c35747278982 0x8e40b0814e8e6b 0x12c40d98735039e))) (q (q (w 0x152c34886370d0a 0x3c42a686350782 0x7ea0a7c3e5076a 0x7fa11cc1f90f56) (w 0x1f241e0454b8166 0x2b404680c48a9b 0x15e60de85788e83 0x7e237ec6fd066d)) (q (w 0x5841e0475d837a 0x1043ec415f82be 0x4de1f681368eef 0xfb635885bd0b49) (w 0x73a2dec663039d 0x16f23cec0f1094a 0x1d6a2dec0f1094a 0xf0a1c4c25f0712)))))) (q (q (q (q (q (w 0x1c32079c0f304ce 0x1472088c11104fe 0xce23adc555021a 0x24c062401f803e) (w 0x19a612f86688f57 0xa0c01680330279 0x4fc0bc8118827b 0xcc09d41198276)) (q (w 0xa0e116870e8067 0x1a04096808b0015 0x4b60de873703fa 0x1814141c2830c45) (w 0x19ac19383870bb6 0xd8c18387e50bb2 0x196431245db8932 0x14aa39bc6050c46))) (q (q (w 0x7ea3d7c27d0216 0xe4414147c9848e 0x18243084283870e 0x187421481170a92) (w 0x9406080bf0202 0x1c3c340812d01d2 0x187c116874b0e8a 0x9d428685110c46)) (q (w 0x11d438883410c4a 0xc9c21085950136 0x12b424c831f0506 0x18340de8363060e) (w 0x9140ab40258c0a 0x18260fd812d8482 0x962ed82070049 0x1832007c00f0025)))) (q (q (q (w 0x6742aa40138e8a 0x1f43cd8012833b 0x175c23a81c7004a 0x25a2edc0970fca) (w 0x1f42ed82070026 0x7322edc1c7004a 0x18120adc0eb02b6 0x58421247cb8bb6)) (q (w 0x586078857d039a 0x18d42f0852d0a22 0x12641938329058e 0x148c2e585d90cd6) (w 0x175c23a83410062 0xc1c25683630fca 0x99c0e981b70ab6 0xca42f0852d01e2))) (q (q (w 0x1f942ec866b060e 0x21c26f849906c6 0x1812212c0970f96 0x10962ed84250412) (w 0x15543d785470231 0x35c07241198276 0xfcc2ab818102fe 0x15f40b0815f08ba)) (q (w 0x73424081b509ca 0x14842e580f103a6 0x14b42a285510a46 0xca416386350bc2) (w 0x12642ec866b064e 0x175c23a83410062 0xc1c25683630fca 0x18920afc2090ab6))))) (q (q (q (q (w 0x139431184f309aa 0x8240db81d1042e 0xe2c08c4161870e 0x4fc0da815b02f2) (w 0x3bc00881d30276 0x58401882c702be 0x12b42eb84750682 0x176433583270652)) (q (w 0x1544296830706c6 0x8242ad87e50bc2 0x9621280250932 0x135428387a50a9d) (w 0x4660cf819c8063 0x21c012415b8a3a 0x586009860482bf 0x86c27341798c46))) (q (q (w 0x1fa4159419d899e 0xeac12c861105de 0x2f41c083230d72 0x1c1c33582830176) (w 0x18cc30f85a30e62 0x188c04d80af0a26 0x91c3a28711037a 0x57c312860d0c0a)) (q (w 0xc1c256833b0932 0x9403e842506c6 0x5fc0c080e4804b 0x1b5c0ad813881cb) (w 0x81c053855a82bf 0x1b0c0f14025804a 0xd1c01680328303 0x91c36f402d814a)))) (q (q (q (w 0xb2c0db85228067 0xca42be81d304ce 0xc1c1d180f1064e 0x1264078802d010e) (w 0x941b18307095a 0x19ac2f0852d0aa2 0x175c23a85d90c6a 0x149a0cfc2090fca)) (q (w 0x91c28341d38142 0xf3a141c60d0437 0x4409d42c7821e 0x460dd8523002e) (w 0x173a165c22d0de5 0x34c07041b98372 0x6e626781b881c3 0x189430687310c3d))) (q (q (w 0x109628983f38c0a 0x3841a3817b0279 0x14740348111014a 0x12b42c6852b0aba) (w 0x67c286842480d3 0x38609a8025073e 0x1b42212c2370a55 0x56e0ad85550212)) (q (w 0x175c1dc84230372 0x56a1dcc51d0fc6 0x88c273415b8a3a 0x6741e0815b08f2) (w 0x81c256802d0772 0x179c31a85e10aa2 0x1f8c2eb84750bb2 0x6761d0858c82b7))))))) (q (q (q (q (q (q (w 0x21428e8025071a 0x176433586970102 0xc1c1b181350fc6 0x4d401283a301c2) (w 0x139c1d080688447 0x1e341a3847d05c6 0xef40dc82230152 0x2140ad80ed0776)) (q (w 0x1a5c35c83230102 0x12b424c83070722 0x15441038135004a 0x179c33585e10a8a) (w 0x1a4423a85d9071a 0xd8c07087e30bae 0x1c441d2862480d3 0x183430281790172))) (q (q (w 0x1a409a819f004a 0xb8c1d0870081c3 0x2840dd8347021e 0xd8c25683070002) (w 0xe8c0ce4001840e 0xe8421240a184ca 0x3b4171813d02f6 0xb4088834703d6)) (q (w 0x157428e80a9021a 0x154410384ad0142 0x99413380010d22 0x176433586b90646) (w 0x175c23a83070932 0xd8c3f185e10ae2 0x609a802501c2 0x1a400083870e6d)))) (q (q (q (w 0x941d28135033e 0x110c3614001826a 0x3e411586be804b 0x1da016c1bd0f5a) (w 0x8143c64069818e 0x42fc40778366 0x209c22181328143 0xac34e86a30d76)) (q (w 0x184429180590822 0x19ac1c686b90576 0x9412b40e1835e 0x104434e82430d76) (w 0x1db2012c1af00b2 0x145c30e843b080a 0xd1c13a80250c22 0x29c07085a301db))) (q (q (w 0x187c0428081005a 0x2840e3830707e6 0x188c25683630a26 0x187c05380ec805b) (w 0x11d425681c707e6 0xd8c24c83270b2a 0x144c31140e1860e 0x28401680e101db)) (q (w 0x18f413f861c805b 0xd1c15d84870a46 0x31c02f860d0506 0x36406d882b01be) (w 0x187c29e84750bb2 0x167c2ca866b0a72 0x21c38c82210a26 0x12b424c83070c0a))))) (q (q (q (q (w 0xe841d1839f06c6 0x38632b851681bf 0xb405080df0c45 0x18941d183a1073e) (w 0x37e0438604805b 0x4f62f085710c89 0x77c33f81bf0ce5 0x163a0adc22d03c6)) (q (w 0x5120bdc22d0462 0x3e434e844d07a2 0x10bc28181510352 0x2fc1cb82c102f6) (w 0x19640ad867105ae 0x18320cec4d5045a 0xc9c33585d91056 0x2840ce860501be))) (q (q (w 0xc1c18f84d50436 0xe7c1b184ad0932 0xf02016c625005a 0xed41e1419f876a) (w 0x88e2cb84848373 0xb41c383910e6d 0xa0e20e83c484cb 0x3e407e858b0e15)) (q (w 0xd1e057867a85c7 0x55a1c6c3910059 0x18320d2c1a50356 0xe34311839f0066) (w 0x14741d1858c8357 0xca400b80d703a6 0x21c1c7860f03a2 0x17642ef852d0cd6)))) (q (q (q (w 0x81403b81b30bc2 0x126418381ab0bfe 0x994016837906c6 0xbcc1d540178c4a) (w 0x1af2016c6df0a9e 0xb8c0c040778496 0x2e40de86fb0236 0x181406bc60d0e22)) (q (w 0x97c30841ab8142 0x144c30f802503a7 0x1eca012c15b0c46 0x94191426588a6) (w 0x10842d1807d0cd6 0x12b424c83070c66 0x188a012c0a706c6 0xb8e1c386590722))) (q (q (w 0x5c0d580a1004a 0x104418140258c0a 0x1a20d5c2b50566 0xc0c15c4069836e) (w 0x6ac14d840b1042 0xafc194825903a6 0xb406f80bd0582 0x2c02a87190c46)) (q (w 0x19ac12383470156 0x18cc10285a30c1a 0xc1c19d809b0ab6 0x71c1b184ad0932) (w 0x95a0d5c0010bf2 0x5440d486230e2e 0x19ac12380770e32 0x18cc10285a30c1a)))))) (q (q (q (q (q (w 0xd8c25683070ab6 0x6de0d580010bf2 0x10441a082790c21 0x144c2ca861f08ea) (w 0xd8c25683070e32 0x95a0e9c0010bf2 0x5340e98623045e 0x2c30e805501f6)) (q (w 0x7fc0d481c50246 0x91c03b83470f92 0x1de0d580010bf2 0x1dc0d5c0a70c19) (w 0x5e0128017036e 0x95c39c824102ad 0x1d9c11681af004b 0x5e00b862480ef))) (q (q (w 0xf5a0dbc2670d4d 0x188a0e9c80d091e 0x5a181c60d0e8a 0xe9400b43798a1a) (w 0x41c02786a2871b 0x3540fa800b0c22 0x6c40e0861f0ae2 0x77c28885ab01fa)) (q (w 0x29c3cd823f03c6 0x14343118303045a 0x4b41a340d5895a 0x31c0db43038ece) (w 0x1bd407380e300ce 0xe3c1c585450cd6 0x8fc21085ab0b46 0xc0c30680a70f36)))) (q (q (q (w 0x2c311802b045a 0x1f4045809106f2 0xd8c24c830701aa 0x2861c680a1002e) (w 0x35608e804f0289 0x96a050c0a10c09 0x8740ea41b784c2 0x1a2c1e284810a6a)) (q (w 0x166c2db859f0a5a 0x10140e941d58652 0x53407481d483a7 0x9f430880590822) (w 0x26c0e9861d04f2 0x165413a84750bd2 0xca432d838f0716 0x144430f81af01be))) (q (q (w 0x5c1b18499060e 0xde41c680a1038e 0x5bc0ab41d58c1a 0x1c5c12b84f70482) (w 0x1044351814d0236 0x6bc12f861100b2 0x5c28886230c3e 0x18340ea838706f2)) (q (w 0x96e17e844e83ab 0x9040ab869f0d42 0x52c08d871704ae 0x9e430880590822) (w 0xd0413a81d30c3a 0x10842ca809b08ea 0x188c0d780df064e 0x126418385110c3e))))) (q (q (q (q (w 0x5c27c8363095a 0xde41c680a1038e 0x42fc860d03aa 0x17842b885b08003) (w 0xd8c24c85ff002e 0x1822000c0010142 0x1b0a00bc1bd0d8e 0x52a050c1bd05c2)) (q (w 0x102426141d5852e 0x9f6222846a84c3 0x38618380e10d71 0x128c37b86890de9) (w 0xb8625187b0852f 0x121415184330ad1 0x3e40ab430384f2 0xd1e0ef81e3037e))) (q (q (w 0xc8a1bcc5a70645 0x18821c5c4a30ea6 0x1fdc30f438d8002 0x143c06b8624871f) (w 0x3040bc40d7871e 0x35e1c680d7098a 0x56e26280c102b5 0xed4181841b06f1)) (q (w 0x161c2ca869104be 0xc0e18386b90b36 0xb5c1d0c37b072d 0x67632c8671033a) (w 0xe8e251825f0de9 0x188c24f83910605 0xd7c130864f0c3a 0xc0e25d840f098e)))) (q (q (q (w 0xee6311850f0c3d 0xeee06b838d0606 0xb8c1da825f06f1 0x1894308849f083a) (w 0x104c130861d0c46 0xeec30f88130986 0x35c1c68303060e 0x184411183a285c7)) (q (w 0x8b4130861d060e 0x12ec30e861f086a 0xb8c3fb826101ae 0x184206bc38d0fb6) (w 0xe343ed80d706c2 0x35c0ad862481af 0x1aea06bc38d05c6 0x35c302415b8886))) (q (q (w 0x168c335880881af 0x129c18385170af6 0x88e1da825f06c2 0x154c19481c90785) (w 0x726253866b0c6a 0x18e417881a503a9 0x48c40681d30386 0xae4173829a834b)) (q (w 0x1adc38441d3856a 0xb8e17f846e83ab 0x159a181c2610c39 0x16443194115822a) (w 0x6bc214802486f3 0xe8e3ed8610804b 0xe2a1ddc6510989 0x168c264866b0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x12dc18385170446 0xe2a111c3b504be 0x19ac31a81c90992 0x193421b80748393) (w 0x88c0e485bf0cda 0x12dc183825f076a 0xc0c09a808904f2 0x11543264075871e)) (q (w 0x7242c285bf07e2 0x1d412f83b505c2 0xc0c25b8279071e 0x35c00083bb060e) (w 0xe8c053822280eb 0x1d606b80750606 0xeea0e4c69102b9 0x3c408b4223897a))) (q (q (w 0x1341544117894e 0xca42cd85870553 0x1004308861f04be 0x21c2fc861d080e) (w 0x1d425383070986 0x37e0e380de85c3 0x37c11181170bf1 0x1d603a830705c2)) (q (w 0x16ec2d985510391 0x6cc1da80f10782 0x45e232871281bf 0x135428282f30dbd) (w 0x181412f82968393 0x8b43024297860e 0x88c40d829705c3 0x78c302407580ea)))) (q (q (q (w 0xe9411f8378852f 0x7e429782388607 0x734418857c8473 0xde621e83d88653) (w 0x1d21c5c4290485 0x135c2794075902e 0x20841c58670871f 0xeee21e846c8747)) (q (w 0xe32181c0a70605 0x6cc18143bd80ea 0x1d603a86208607 0x10ec410838b08d1) (w 0x16434e43c3873a 0x12b4102830287a3 0xf5e1fb85f88607 0x1d21ecc2090bf1))) (q (q (w 0x17f21f8c3bd07ae 0xc0c30643f387ee 0x16405d81a48607 0xc0c0d2c1230296) (w 0x187a181c1af0676 0xfc418183ef87de 0xc0e1de83dd00ea 0x1872200c6730295)) (q (w 0xf0c26943038606 0x153a1f9c3f307ba 0xf0c31244078892 0x18741ee83ef0787) (w 0xc0e03a83bd0606 0x6fc005808b03bd 0x1e0c0a6824f01fa 0x694308805900a6))))) (q (q (q (q (w 0xf7419d860504ae 0x6bc27c8303077a 0xef403a83ef07e2 0x180c02c840080a7) (w 0x8bc113822d0d82 0xf741f88053049f 0x14e30e8303077a 0xfc61f983f70bf5)) (q (w 0xf0c2f1819d0bc9 0x17b20cec3dd063e 0x5ee315860702f6 0xfc40bd824f0339) (w 0xef41ee830300a6 0x1d41de83f500ea 0x164360840080a7 0x170c079815c82f7))) (q (q (w 0x15ac2b686350a32 0x6cc07883b50946 0x676123846081e7 0x20c6c18d0899) (w 0x14e029807507c2 0x17e06d805f0dc1 0x101a03ac3e90001 0x93e38b822f0486)) (q (w 0x1f82143c28706f1 0xbf41dd4303840a 0xeee214815686f3 0x1cd21dec43d0f7d) (w 0xf940cf40f381e6 0xf0e25b8720833f 0x19f2075c0eb039d 0x100c14343f186da)))) (q (q (q (w 0xfce1f287a8850f 0x17fa0ddc4bb0375 0xdb43a044078936 0xc0e24d83028813) (w 0x82a1dec4030779 0x12dc242420b894a 0xc6624d8318881f 0xb1a209c4b90e69)) (q (w 0x128c1c442c78972 0xa0e24e82828713 0x382034c07f00d1 0xff415440e186c2) (w 0x5ee205817a8553 0x5f20a7c203029d 0x128c345417d8226 0xfb61f283ec87fb))) (q (q (w 0x57206fc3e501bd 0xf8c207415d81e2 0x103e101841287c7 0x53a09bc25f026d) (w 0x12e40be414f894a 0x37e25280de82fb 0x1ba20aec20302b9 0x14a42df441384be)) (q (w 0x13dc26c83ba8843 0x111423643bb89e6 0x198c207442385fa 0x1a4428c815c884b) (w 0x10de4098052886b 0x7ae0f5876f058d 0x1882163c76f0799 0x6a42174437886e)))))) (q (q (q (q (q (w 0x8a61148152887b 0x17ea1a3c6ab068d 0x14a226c3f707c2 0x18aa029c43706c6) (w 0xf8430e436387c2 0xfd41f08612886f 0x119624384f288ab 0x3c434286350651)) (q (w 0x11e612381c88653 0x191a23ec24f0ca5 0x412242c4d50b26 0x12760a3860b02de) (w 0x131e1c983950585 0x11ba0c5c18b02ad 0xcc2267c1af004a 0x8742ab44d385aa))) (q (q (w 0x12942e944e58432 0xaf415f83aa89cf 0x1474052827a8a2f 0xf6c17b8042814b) (w 0x24c00542938526 0x2a4397408d811a 0x3c436a879c8153 0x195217bc4ef0836)) (q (w 0x149e194858100fa 0x14a620d80f10781 0x14ae2c086cf0399 0x14d62fc83d701e2) (w 0x69620281af0349 0x139403f80830a41 0x151e0d9879c8a73 0x15ac069868509cd)))) (q (q (q (w 0x71c30086450fae 0x19122a9c0a70366 0x49a2adc5530b7a 0x9f2093c71704a2) (w 0x157638b84ed04aa 0x24055813103fd 0x13640e18215019e 0x15a60d3877304a6)) (q (w 0xb26164833f0c59 0x90c2d782bf0059 0x114c1e5402d890a 0x15b431a85c3077e) (w 0xafe1da83df0ad6 0x14dc31a87a300bd 0x1740b14485894a 0x20c290855702c7))) (q (q (w 0x16ec29e805f0396 0x116c229827f077e 0x12142df83cb079a 0xafc0fa81f1046e) (w 0x964136800b00e6 0x6641598107023a 0x1fa428482f505de 0x94412a81770896)) (q (w 0x129416e82170e2e 0x29c0d983b507be 0xf0407b86ea80e7 0x15ac2b786350a86) (w 0x51411a810703ea 0x5640b4816f04ae 0x1cc338841b085e 0xf7c25281b3014e))))) (q (q (q (q (w 0x5440804169876a 0x122c2488769061e 0x8b40f181df0452 0x20c10541f58072) (w 0xfb4229854c8453 0x9fe1da80f1094a 0xafe07480450291 0x5721e5c1910061)) (q (w 0x14642e184e70106 0x6cc2b5856d0d0a 0x146400843ed8406 0x20c10582a10ac6) (w 0xfb405481bb0006 0x6cc07883e5076a 0xe8a008c203021e 0xe2c12b41bb849e))) (q (q (w 0x944230420b8ce2 0xe8e0d7820b0717 0x1b2222dc7ff0755 0x1e4199446181e2) (w 0x1e626b8317070a 0x101a242c49103f1 0x133a09ec205027a 0x11a2267c41105fa)) (q (w 0x127620286c1093a 0xa1e3588107050d 0x1224199807d0651 0x11fc37e450989e6) (w 0x11d41974519860a 0x13042f085d70ae2 0x3e40ee432f895a 0x14b400784e68a6f)))) (q (q (q (w 0x37c0cf85bb0aa2 0x6cc25283e501e2 0x1bbc3ce40df821e 0x9fa2a6c1b301be) (w 0x37e08780df08ba 0x18842fc84610c39 0x674306427f8c0a 0x18142fc861d0022)) (q (w 0x6ec22b85f70bea 0x114426f85150c4a 0x149c24482f68023 0x176431a85e10a5a) (w 0xcdc12c857e833b 0x13cc27b84890836 0xca403e819d042e 0x18420cec5d90c6a))) (q (q (w 0x198c2d841bb86ca 0x58a17bc1b3039e 0x14740af841b0232 0x1fc0da81110c82) (w 0x1e742df807d0106 0x15442968535039a 0x17e407883d907ae 0x14a412c87ec8223)) (q (w 0xed408885bb07e6 0x1e82088c3d70bf2 0x46621f81290806 0xbdc30681110c3a) (w 0x3c410b871704a2 0x13041b2861106be 0x12cc1eb85f9033a 0x1ac021411187b2))))))) (q (q (q (q (q (q (w 0x2fc297860d0dda 0x16c4161808d0172 0x109c214833302ae 0x122c26c84d70ad6) (w 0x13cc28484f70912 0x674260835f0222 0xf641eb85f90966 0x17842a8847680d7)) (q (w 0xd9418c8107009a 0xbf417686110332 0x1dcc22282510aba 0x2fe25982270e2e) (w 0x183411f855305ed 0xe9407886210966 0x73c06984e68223 0x7f404d863f01c6))) (q (q (w 0x4b421484f10916 0x41c0cd8257046a 0x3c40268477027e 0x178429685450aa2) (w 0xef2094c5d708ea 0x106c294827f0766 0x18141ec83d70bf2 0x1d8a09fc621092e)) (q (w 0x1dcc11c846b046a 0x122c26484d9077a 0x4fc0afc4f1090e 0x12cc094861105fa) (w 0x125c08883a507ae 0x18142fc862107b2 0x175c2f585d90c6a 0xecc1de861c8253)))) (q (q (q (w 0x3c420d8529033e 0x184417e815f027f 0x18d42f5812906ca 0xf5c25985d90bae) (w 0xf6424b8111074a 0x4a630285f90c42 0x15440cd82870ad1 0x4fc09685bb04ae)) (q (w 0x193209fc5f90852 0x17040cf83f30592 0x17bc2f885450c6a 0x10cc0ac84fd0be6) (w 0x8e42358235025a 0x13641de87730c3a 0x13c4243848b0992 0xd9430882fd027e))) (q (q (w 0xe9408881290982 0x125c07883d70966 0x18142fc862107b2 0xe4c1ca82c3017e) (w 0x17e41ec849700d6 0x4600886050c42 0x9f2035c2f308d5 0x2fe11387170ee6)) (q (w 0x8c41c981c90585 0xcba088c7870cb2 0xe94053823f06ca 0x2540bc81f50c22) (w 0x125c1eb81c709be 0x188400881110c4a 0x81c04a80128223 0x17e431080110222))))) (q (q (q (q (w 0x4e04a81de8023 0x29c1d2823f065d 0x4a623885188223 0xfd4306823f0279) (w 0x4fe029865d03b2 0x26c08d812d0401 0x11d42d883450c1a 0xefc2dd85b30ae2)) (q (w 0x127430e8437076a 0x109c12c82c3088a 0x1e424883050836 0x4fc19986410672) (w 0x18140d78497095a 0xcec1d6815502a2 0x4fe1d18625074a 0xb0c0afc4110845))) (q (q (w 0x190403c8611084e 0xeb409f835f06ca 0x6bc19d81550746 0x4fe38b83ba80f3) (w 0x234049810501a9 0x4fc0a881af00f2 0x44203cc0390c42 0xbb42ae4111840a)) (q (w 0x46c096858f0332 0x58e2228151035e 0x4441b2815f0c21 0x189421b81630c1a) (w 0x55422283a3093a 0xb0c0d7849702a2 0x55630283950726 0xfd421b83790c21)))) (q (q (q (w 0x1bc4336415f87ba 0x9e423a86910686 0xaec18683c282c7 0x27c2e285230b52) (w 0x7f408386610e1a 0x9740248335017a 0xa8c153825904c6 0x1260b1858304f2)) (q (w 0x11ac21986e307c5 0xe94256804905f2 0x23405c853a8093 0x132426786110092) (w 0x13c430e84890916 0x4443068025034a 0x8d416e84970676 0x6bc10586250b1e))) (q (q (w 0xadc34c846c804b 0x104402c82fd06f2 0x941af83650c22 0x57c0aa87170416) (w 0x6bc1ca83930586 0x4403c80390c0a 0xcec01640118c42 0x156a012c62509aa)) (q (w 0x7243528235073e 0x6cc06f861d088e 0x11e43068207095a 0xb631085110c4a) (w 0x5440b780950301 0x18141168671085e 0x131c1ca83ef005a 0x187c2888625004a)))))) (q (q (q (q (q (w 0x1b22016c6210022 0x114c08382a7057e 0x9e41f1866d08b2 0x17e430f8611082a) (w 0x175c348861d005a 0xfbc26085df0b12 0x188424b84ad0022 0x19c421e82568093)) (q (w 0x8d402c837300e6 0x18341f784ad027a 0x187c288862508f2 0x17e41ca83870092) (w 0x11e43068205005a 0x14443128025098e 0x187431080110c3e 0x41c16386448093))) (q (q (w 0x5bc12b8145046a 0x19c419e842f0352 0x184402c807302d2 0xed4024835f06ca) (w 0xe1c1f784ad0c3a 0x81401685f9072a 0x9426384790c1a 0x4430f85110c4a)) (q (w 0x102c3f540498c42 0x4f41af83650c22 0x1a9411a82e905de 0xfbc02484470392) (w 0x9426384790c1a 0x4430f85110c4a 0x4601685f90c42 0x44012c0390c09)))) (q (q (q (w 0x463e8802d0bf2 0x1862016c44f08d5 0x1532008c0530022 0x1b342bc4049884a) (w 0x1e6201837880e7 0x37e00983730df1 0x27e13d809f0149 0x20b2052c11b100d)) (q (w 0xac2088c4010482 0x3120aac2b9006e 0xbfc161415f8b16 0x7a41e7416385fa) (w 0x1d720b4c6910db6 0xb142c641798246 0x14e43ce41818a3a 0x12c00c419989ce))) (q (q (w 0x3dc131808300b6 0xa8424183fc8033 0x12e07883f904be 0x1dca041c0570f55) (w 0x1d6a0cdc257042a 0x324299419d8212 0xf4c020812e834b 0x8bc27b412f87aa)) (q (w 0x11aa0e6c429036b 0x12341ed41d985e2 0x1ed435741e986aa 0xd641bf83ae83eb) (w 0xa3c1e9420186b6 0xbd4036420b888e 0x3ae10f80ea844f 0xd5210fc4910fa5))))) (q (q (q (q (w 0x30400b42318922 0x70c3b94017817a 0x9ee05e84c484bb 0x2cc1f8879706b1) (w 0xa8a13ec36d062a 0x130213bc2df04ee 0xdb41aa427f87d6 0xa9e1028642850f)) (q (w 0x6cc2af84350ac5 0xe1c34783be8577 0xb1619282bf88fe 0x91c10d848b03f5) (w 0xb260498334858f 0x6f4388803d0df5 0x1f4c1848334807b 0xc8a16fc1e305bb))) (q (q (w 0x128c33586350cd2 0x5940b782ea85db 0x43c0f942eb82a2 0xbbe359860883e7) (w 0xbce17882f306b5 0xbd607883b50541 0x1a32164c26d0591 0x43c34942f780b2)) (q (w 0xbe61f283b507e6 0x1e7417c82630575 0xb8a17cc4b90366 0x2b41ac42e38856) (w 0xaf4160839a815b 0x14140c682568613 0x97612e8256831b 0xa1a186c4db0a09)))) (q (q (q (w 0xdbc3c94287862a 0xca631d8348864b 0xaca197c73f0f11 0x1f9c159433780a2) (w 0x15c3ca433d869e 0xe4e15e881086f3 0x11041cac3a90d49 0xd7405e83548747)) (q (w 0xece14a8358875b 0x2d60e280b503f9 0x7a1ddc0930e3d 0x136c3c0401f8126) (w 0x142c24581f8877f 0x8440b3818a83f3 0xd64155879082cf 0xdcc041418b8f9a))) (q (q (w 0x6d621681b48107 0x1882108c193044d 0x8ac29b42278376 0x2b618e80ac8557) (w 0x9fa054c4bb0151 0x1284075427f8956 0xca61d4832881d7 0xbe20aec1b302b9)) (q (w 0x97c17642f98406 0xbd61f282f485db 0x5a2079c4b901e5 0x12e419741698972) (w 0x1261018048865f 0x208a19ec4890679 0x5e4120812d0ce6 0x1a6c35a41798246)))))))) (q (q (q (q (q (q (q (w 0xf561f9861c879f 0x6da09cc73d0271 0xc8c065806700c6 0x151433580e301ce) (w 0x2042d585a30c22 0xee437383450fea 0x127c183823f014e 0x12cc02986230722)) (q (w 0x2440f14067874a 0x12641b384c081c7 0xc8e2e1815c836f 0xd16343848107f9) (w 0x2ac1dcc1c50f91 0xaee13382ba87fb 0x126c35685390c1d 0x6f40fe4401840a))) (q (q (w 0x44609181108847 0x109615e84410d69 0xc92037c06f01cd 0x10143a343258cce) (w 0xb041df442f835e 0x8b40a98772877f 0x154409c4153835e 0x13c2084c1090ae2)) (q (w 0x88418140bf817e 0x181221ac0870273 0x7d4203443d8d86 0x111626d850683eb) (w 0xefa1d9c0b10765 0xaec17a43bf874e 0x11a215dc1b309ce 0x14c212dc46f04b6)))) (q (q (q (w 0x60c21c811302fa 0xcdc005417d847a 0x60e1b787f30516 0xa9c0f8817f0229) (w 0x4560d98205095e 0x200a11ec2f30651 0xa2415842f3874e 0x90c35b82148513)) (q (w 0x1b4c0f1421582ae 0x78e11686710cb2 0xd602080350565 0x10c211cc25d0471) (w 0xa2c3be425d85ae 0x6b417142f58806 0x10e60de8572866f 0x9143b9842b0059))) (q (q (w 0xb615e8241025a 0x202a11cc58f0471 0x10ae059827d0eee 0x38a227c7f30261) (w 0x3f42c540e381fe 0x6bc2088059029a 0x115e0b1846a88a7 0x186404a80830871)) (q (w 0x221cc3d70002 0xe40bc8619086e 0xf4201cc4390822 0x113c00541798822) (w 0xbf4139803487a3 0xa3405b82010726 0x38c009817907a2 0x108c2d082ef0d86))))) (q (q (q (q (w 0x6f401c861b0cbe 0x9740ca8456806b 0x1e2c12a86c3062e 0x18640098073061e) (w 0x186c00583d70002 0x2cc05780ab08a6 0x187c27c81bd006a 0x62201ac6050c22)) (q (w 0xe612b858f073a 0x1d6430d80010c31 0xe0405c80bd0166 0x1d0c383844d0912) (w 0x1bec01c86c30142 0x91c3988711007a 0x187c01a81bd0c4a 0x100c01640358c0a))) (q (q (w 0xb612382ff05c6 0x10a401688150a91 0x54c34082570202 0xd403b822d0e96) (w 0x184430f8605037a 0x9c1b98334806b 0x7f201cc1030046 0x840988335017a)) (q (w 0x5d4030800504da 0xb412284030072 0x12241208773025a 0xbf416140218916) (w 0x1dcc016802108de 0x10a427884d70482 0xbf40354021825a 0x842a44039875e)))) (q (q (q (w 0x10a41208773005a 0x4430d4021825a 0xd40e38020805b 0x442010c61f0c22) (w 0x84208825b00b2 0x184409687730852 0x1c5c12282410c3e 0x187c11c8021848a)) (q (w 0x15d4059802c807b 0x8401e8257035a 0x69c12b403d8c3e 0x1a44386861c80c3) (w 0x31403e81d10abe 0x6c40e2800b00ae 0x85c24d84e90926 0xd6413a83b707b2))) (q (q (w 0x1852035c36f0166 0x1ac01c81fb06f6 0x2cc0ff8127020e 0x69c01683250cce) (w 0x8430887170232 0x29401a861f007a 0x187c308803d0e2e 0xd6029861a8043)) (q (w 0xe6223828f0651 0xf607886850a55 0x12e025847f0689 0x12a035c7d10c31) (w 0x12e12f83f901e2 0xaa2039c1730861 0xfe41c885b50b0a 0x187c2fc841d04be)))))) (q (q (q (q (q (w 0x19441af82610dca 0x1ae03584c5097a 0x1f443c780350c31 0x66201ac06b0c46) (w 0x15c429681090152 0x1812035c0f10366 0x111c1ca407783be 0xe4263847c8143)) (q (w 0x14c36e8622814b 0x2de13681d28153 0x3de13380f70541 0xea41a482f10d49) (w 0x44620187f08203 0x181208cc2850ff5 0x70430241278c62 0x3fe07f860482f3))) (q (q (w 0x181207cc0f90c09 0x894302418983ba 0x6661158604832b 0x181204ac0950c09) (w 0x244302408b8116 0x3f607e86048123 0x8ca0dec1bd0c09 0x6fc30241c1838e)) (q (w 0x40e0e38102837f 0x1812082c1c70209 0x1c4430241d383b6 0x6e00d860483b7) (w 0x18120eec2fb0c09 0x71c38d41df8dea 0x8ae3658604844b 0x1812116c7150c09)))) (q (q (q (w 0x196430242338c96 0x96e3d386048483 0x181212ec70f0c09 0x19dc30242618f72) (w 0x1ee03d860484cf 0x262154c6790c09 0xb2c3024099838e 0x4e0098604838f)) (q (w 0x1812165c3470c09 0x37c30242ab8556 0xb7e16f860481bf 0x1812171c4230c09) (w 0x207c30242ef8eea 0x38e071860485f7 0x18120a9c1530c09 0x78c3024017802e))) (q (q (w 0xc3e0d987c483c7 0x148411b823b0aad 0x43c3b883b0846f 0x1fbc0c1423b8972) (w 0xb4427b41838516 0x7dc2854325859e 0x1f04223840b03d2 0xd54246848906b6)) (q (w 0xdac39641e98516 0xa0439441f7862a 0x7b424087288503 0x17842eb85710d22) (w 0x136c1d385028653 0x6cc10281f0868b 0x14e0298622868f 0xca608784b90651))))) (q (q (q (q (w 0x7c21a4c0dd0d5d 0x7c2086c10d0146 0x76a1a4c1b30692 0x1c1412b41db8b16) (w 0x13121b5c24302ae 0x59c2344017802e 0x540ae41678a9e 0x560d984e707e6)) (q (w 0xa220aec1e10c45 0x552144c2c305fa 0x188a0aac28905fe 0x90c2c74289831e) (w 0xe5612585048703 0xbe357802f054d 0xec620386650c1d 0x77a1dbc0fd052d))) (q (q (w 0x19ac12f822b057e 0xb041cb41df8c6a 0x23c10d42bf857a 0x133414685408583) (w 0x9411682330016 0xa22012c31506da 0xe6c310837b0a0e 0xbbc3e882e104a2)) (q (w 0x1d94002802704c2 0xb4c18a836d012a 0x186c01282a903ba 0x7761a58504804b) (w 0x1884311850d0c4a 0xb8421e82510f1e 0x244013829705de 0x8b62868620804f)))) (q (q (q (w 0xb8431182338f1e 0x1882130c091052e 0xa2c11842a98f1e 0x106c188819f0c3a) (w 0x184412e84f1057e 0x18dc31a85d7036e 0xf5c10381ef0ad6 0x1dc31081b10916)) (q (w 0x8cc31182e10f1e 0x98407480fd0bf2 0x26c27c823f096a 0x24406280b30c1a) (w 0x78a0cfc6190946 0x58c15941e384b6 0x6dc17685d88463 0xe9c118861106ce))) (q (q (w 0x144c30f875f06a6 0x17e425783d7040e 0x3fe07480ff01fa 0x77621e825103b9) (w 0x188407f829705de 0x78c31183910f1e 0x1864013819f0c4a 0x24406280b30c1a)) (q (w 0x3fe0a685f8804f 0x112414c80bb06b1 0x189412185050896 0x66421e86230466) (w 0x15c17d82ef05c2 0x244013801d0036 0xbbc07482ec8037 0x144c30f84430a0a))))))) (q (q (q (q (q (q (w 0x12bc10381b70bb2 0xffc05e81270c1a 0x18841af80910bf2 0x664121843d06e2) (w 0x1412013c6230722 0x514177814d8322 0x9c07e80550346 0x2440cc843d0486)) (q (w 0x18342ec87e2804f 0x2f41c8812705da 0x3a412185f907ae 0x9c14b80e3076e) (w 0x18841af80910c46 0x9e04881e306e2 0x18d411584f50789 0xf5c12f87e30bb2))) (q (q (w 0xedc24580e90bf2 0xb840b08077052e 0x9c14484990122 0xd7c32f83710c42) (w 0x9430d86190036 0x9e17080768037 0x3441c184450511 0x1ec03b819504a2)) (q (w 0x2c0458179004e 0x186c154801b0c36 0x1ee13981188037 0x6dc27d81e700dd) (w 0xf34037c2a50546 0x16142df85d90792 0x77c1da825f0a7e 0xd9c254849904ea)))) (q (q (q (w 0xe8413340d187d2 0x38e1ad87230726 0x183414a80d10c39 0x8d4071804105c6) (w 0x13e430c815304ae 0x1884308851f05c2 0x34414680e281a3 0x2c427c82330c46)) (q (w 0xb5c33840d18f1e 0xaca071c2e10482 0x78207ec2d505a2 0x1e3c31082b305fe) (w 0x1d3c30f411980a2 0x16dc0dc82830c3a 0x46412c832b0b36 0x1e3c310849901d2))) (q (q (w 0x188c24683050c32 0xf74062807d01c6 0xea416180510d06 0x2c41ac82f306b6) (w 0x6440cb80428233 0x62421e82510a0a 0x124439180510232 0xb0c07186230722)) (q (w 0xd64179835b0752 0x186406886250162 0xaac3f185f88233 0x144c30f819b0486) (w 0x1f4193866b0bb2 0x18441b381dd00ee 0x38c31183910232 0xea424883050586))))) (q (q (q (q (w 0x12641ad872306b2 0x34431282f3019e 0x1e3c31080090162 0x1840f040e38c32) (w 0x6243118165042a 0x1dca030c48b09aa 0x1840c6819b037e 0xdf421e406184ae)) (q (w 0xca40db411985c2 0x54e1f484af040e 0x54c2fc80f90289 0x18411a824304a6) (w 0xec308861d0232 0xa4414a80370082 0x33c0718275051a 0x18940ed82f30c1a))) (q (q (w 0x2c4002800901a2 0x186c00d878f0c42 0x1932004c0250c32 0x16242ec870d00de) (w 0x16e431a85450d22 0x6e431285bb0b66 0x17e407c824304be 0x3a411a849902a6)) (q (w 0xc441d64037895e 0x9c0e38491057e 0xa5c07c82430512 0x20940db402784a2) (w 0x81c026810f0077 0xdc13a80270bf2 0x94414b80e90c32 0x12341494027895e)))) (q (q (q (w 0x8440c983ad00da 0xde14a80b10086 0x17e4103804d0075 0xdc01dc107024a) (w 0xa5c07480270c3a 0x1e3c31084af04a2 0x76c14440278c32 0xfd401381610c1a)) (q (w 0x943c78621000a 0x197c30d835f0036 0x9e00480c30182 0x68c30f82cb01d9) (w 0x1f8c2fc8257035e 0x97c0dc86350bb2 0xa5c07483e90932 0x3a41778504806f))) (q (q (w 0x154430f813b0886 0x6dc39385e10342 0x1264103804d021e 0x602020c3e9095e) (w 0xb0c1c480850102 0xea429e859d00be 0x16ec2dc8277074e 0x6e42c285bf0f7a)) (q (w 0x97c1da82ed082a 0x35408e80e90296 0x143431280410bf2 0x95431181770722) (w 0xdc10b82e1087a 0x1264015861d07d2 0x2c4093860d095e 0x189201bc78f0c42)))))) (q (q (q (q (w 0x10c28681970e06 0xb8421e86230256 0x13624780768083 0xa4c1ed819700d9) (w 0x3a4026803b0086 0xfd42578041052e 0x49c3068037052a 0x197c06080c3004e)) (q (w 0x2c4004835f06de 0x9430c878f0c42 0x1ca2004c61b0036 0x122c03b401b8ede) (w 0xf5c07c8380804b 0x2430f86190002 0xdac07c8416804f 0xd426184c506ee))) (q (q (w 0xba41804037837e 0xee281846b0a2e 0x118c1c282db0585 0x33401d85010882) (w 0x95c1cc816f02da 0xdd41b5825b04e2 0x131401b840d022e 0x6fc0bc86210986)) (q (w 0x2419d80770922 0x8ea01bc297004a 0x10ec306861d040e 0x95c11a81b10866) (w 0xdac07c85f90ee6 0x1dc0de8025037e 0x37a020c297006e 0x11a4235803b055e)))) (q (q (w 0xdac0b780270082 0x2419d84510ee6 0x1dc0df8297004a 0x78c0ae4025806e) (w 0x22012c025006e 0xb7a01bc6230022 0x4e009849106ea 0x9430f850f0c49)) (q (w 0x443114037806e 0x1884012818e8083 0x1832021c0090082 0xd7c312861900ce) (w 0x10c00b8013098a 0x1892009c0250012 0xdc00987f5045a 0x4e0048041004a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,216055242866692),(4,704564),(7,89464347826474012186419205),(8,2072663),(9,12617678900),(10,7261984144513478249248478279933993),(12,229253073772549),(13,93997819861729392307134505),(15,990910679572619397),(16,9372085500763611988040),(19,77076843266687310513438772),(22,2072790),(23,767559398716689968332360032263),(24,9408979020254427988142),(25,140204712902839),(26,2040039),(28,1148544913069760719),(29,631424986791672484518025560240),(30,8458309563629885174679685457944617),(31,999917878962176135),(36,76473781926567000247017513),(37,26599504306807935148040212),(41,8322211925),(52,1950103722185113619),(53,1072091741170132560912480378921),(57,138554371571901),(58,544992185599828041),(60,1085494517682479280),(61,534855084556440409613953720452),(65,117111478468741),(69,10000425012),(70,14295408774),(71,122610379309262),(72,10000310324),(74,14295408692),(75,16912474233),(76,116558232870965),(79,983027758704023977209119711236),(80,1148557008704299215),(82,9408979015305686343893),(84,12544308435513730736148),(86,118761685827731),(90,118209782268051),(91,4706088545755149238312969694134405),(95,9335178533710866284751),(107,761165517469425716),(112,3800443658184346378262),(114,1288081173628903450),(117,93091900048575593386975273),(118,16912425073),(121,257522661147439920377804267561),(123,257521149990138378843968405509),(126,8744729581171271843976),(127,1044931881580167208),(128,9408979007059281985743),(129,92370050777141),(130,94569074032693),(132,8782575543664582236356120462827556),(134,93696104703966975552200711),(136,8892402627247341117606),(138,51510039263260711473697133034555457540),(147,104465886789684),(148,107602515472442520221933604),(150,12819292332),(151,71939646596776408078729384),(155,3800443658184346378281),(156,11363757365882650009620),(158,36573843362474464247210037),(159,139104395952302),(166,1148555356685066407),(167,10957937993564689965097),(170,72846340902935088521052295),(173,77078319244940824859238572),(174,16913399929),(175,972878134759194756),(177,132505782591689),(179,77078356138432274840223933),(180,8376907544552654404374835960995895),(189,1040442027324833961),(190,578539513006268212442194661313869657817135),(193,8523368657784785150148),(195,130870278536229392593764366),(197,70428415467721786926481545),(198,77078245453459832895422652),(202,12685107252),(204,12684992564),(206,17531453724441157293981700),(210,15385134030717192724530),(213,12214525975),(218,139102986543277),(220,13134604255219493142564),(221,109959283679319),(224,1135011022429847605),(228,140204712779966),(230,139104395952301),(233,103914923008052),(234,1148522370262466671),(235,139104060145843),(236,8892393607403165769904),(240,16107151481),(244,77077544396112542662516937),(245,18278994567678179608431527191204118550),(249,767558491468895913001538101270),(250,2454463747326441687233791936340006),(251,1148536116775346377),(252,9408911456361728368806),(256,9371918885175290282134),(261,9408884439714182652111),(263,128150638163960843855085594),(269,140204511576247),(271,972894631259168916),(273,2039880),(274,138551150108725),(275,136352864346199),(276,1387139475112869893),(283,2324537475457372700676),(284,1085493966785708215),(286,9408812373322776494230),(289,17114325164),(293,140200551833772),(295,140204712976573),(306,13134604260167832625188),(307,139104999931956),(308,139101979844796),(317,2039959),(318,8486470664937690030214),(319,113643491678315167663718441),(320,487338517581237759051095552266591724183558),(323,122060220833990),(324,17047715961),(336,257521149362949080337843781652),(339,93696215663658443332821014),(349,31132976053801051132076052),(351,14832795855),(352,9408965499009111802039),(354,484618587817152361137773860979996170420244),(355,140202632208534),(356,972894631594893445),(366,7969952822025300254868),(368,16980090932),(370,1612345296749518889),(373,9372031484513433788581),(377,1148538315999994006),(378,72846304000439192561197189),(379,1085495067035377828),(380,31132533394996425799409705),(385,11363739317949035880468),(388,16913244367),(390,140203706245310),(391,93091568137790504502222901),(392,139652943814862),(393,15052948535398095282194),(396,113643491687314119574593577),(401,128459289270446987613118468),(402,139102248345788),(406,36572293687334791633207316),(407,7261870192367526728186649626689543),(411,1085495067304075437),(414,5132001816271321206376814469521544),(417,12617996333166656798742),(418,140203706245335),(419,93696215663654594907783190),(420,93696104703966975753502747),(427,8523395679932774531204),(433,1144040757646008425),(444,13490077833),(453,140204713058493),(454,136346421878869),(455,139102986657980),(457,17047478477),(458,1148555359906357420),(460,16913244372),(462,140203907670193),(465,1148557009375387855),(472,36573843362456871457030164),(473,1040450275608510599),(476,140200014692499),(477,972894631594369157),(478,1085494518957596873),(479,1148549861811642583),(481,103366958029716727928602697),(485,77078356133929224565670055),(487,9298244511517264969925),(490,1603407915744927785),(491,11275280489),(497,1612349146651091017),(502,1400676112652476457),(503,16107118697),(504,122060220833975),(510,17114259603),(512,93091752470119403814682630),(515,13872496536165005320245),(516,118211795378312),(519,11437445230550093045801),(521,12544182333624451407892),(524,1117020816129196073),(528,13245176624473392578580),(530,9408974517204690796751),(533,631418941240133612250592772279),(535,1148550411634475177),(538,11363757365884663291957),(539,15436030057),(542,12685000756),(554,126457259958377),(557,5172611207969905646094855293092016),(562,139103456428220),(569,3514653),(570,3383639),(578,116011228913830),(611,139103053717710),(614,14429642884),(617,8744747601617900683469),(626,222105442885678),(627,11363446580124630458388),(651,14967029965),(653,1860031729637703699),(654,218254266122244),(655,16107167865),(656,222652312633348),(657,224851335888900),(658,1148538315999994054),(662,3547445),(670,3547421),(672,972895731307823254),(673,3514655),(674,3547423),(675,11363464596172743024681),(676,1139540462325563580),(677,118210252169382),(679,140204713033918),(680,3547433),(682,217707194990636),(684,3187015),(688,36572293687334791498874900),(691,2140029502323630850052),(696,3547447),(699,1139531116745236680),(708,3514697),(709,12282159236),(716,1139528917520589001),(722,13208400242012188368934),(724,3514711),(727,1139548160786137292),(731,3481957),(737,3481959),(740,131954818097257),(742,113945538413550667857018900),(743,124826092412252981700476978),(744,1148518522240204950),(746,9408924974859943280809),(758,131956831363177),(772,100617260728470),(775,11363739315200122454036),(787,626473226597632962875423891666),(788,118210252169394),(791,117661972242521),(794,3416421),(795,3383607),(797,140203706269907),(803,140204713017564),(804,287233222348656069942127542292),(806,13208400242012188368966),(809,140204712886460),(814,14563311688),(815,14563328072),(816,31133308239327159508058134),(817,2548021),(821,3416405),(822,1612345297286537254),(823,8523368657784919367830),(825,12483698857),(826,968384434159108228),(833,8560262140434176327816),(834,3416373),(838,1085495064887853192),(840,3383655),(842,972895729294057607),(843,12544348968460132958228),(850,140204713033950),(852,549710667369995835210221011076),(854,93091568025198314727579684),(855,93696104730989123407880230),(859,140204578291884),(866,287233221463072726320798793736),(870,120960574890117),(876,1148550411634450633),(877,1022571721747150195846537592854),(879,140204712902846),(885,10551960982614649782276),(895,819750800968704151),(900,140204511314031),(902,1612355193964904486),(907,16980091054),(910,1148548759615365286),(913,1130522268155822230),(914,1040453574143418569),(916,108202698242201285109932073),(917,140204712763580),(918,9408812373322977894601),(921,8523395679932775022793),(925,108203214755541697383784486),(932,13134604257418583793732),(934,1148550411634589886),(936,13135104161375536873508),(938,108312969494662),(939,1612355194434936870),(940,9298140916629932490900),(943,140203907596460),(944,53498767862509289081217032),(949,8043753310768959438996),(951,2941239),(953,16174760113),(955,972895731106242695),(956,981902929958609095),(957,70125667485961969869062276),(958,8560262142083443769477),(959,70125667485965818562945222),(960,9408965509455546138830),(962,1148555360107741359),(967,2040023),(972,569517707998579934010404946054),(974,11363464596172608782377),(975,140204511314015),(985,13134604260167631298596),(986,3088695),(987,990910679573217413),(989,2040009),(990,1148550411030347951),(993,1148555360108077278),(995,972895731106103391),(996,140200014921878),(998,972895731106570390),(999,76775017775289307506557078),(1000,2040021),(1002,9408879927867479834831),(1012,140201759989950),(1017,127008023060627),(1020,9408924972659309617328),(1024,140204511731887),(1026,100616455241875),(1027,132504641413286),(1029,140200014823574),(1037,2039957),(1038,140200484135007),(1047,113945538413550667857018916),(1049,140204713033911),(1050,1040449725517078678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2379550,get4 s2379550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2379550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x41ee815b0b91 0x4c0cc82e10012 0x4c12a843d0c42 0x18741c88136802f) (w 0x116a012c0350012 0x1e1428b84db0862 0x188a01bc7bd0886 0x17e430882e1004a)) (q (w 0xf7406b8013002e 0x5e00480170986 0x5ec31085ed0001 0x1eec0ca81990012) (w 0xe341fd8620804b 0x1eec30f80250bf2 0x1eec31040258012 0x1ef418683aa8083))) (q (q (w 0x2419d843d0886 0x66412183dd0ff2 0x9402080010ee6 0x4c0ca8009002e) (w 0x10f41218036802f 0xb840cc80090676 0x4c0ca87730026 0x94170815c804b)) (q (w 0x18643e886210026 0xb841444017802e 0x188400bc013002e 0xe4405380e0804b) (w 0x1f4430686190c3a 0x2401280350446 0x9600982e10c46 0x664096827b024d)))) (q (q (q (w 0x5c3108013004a 0x1041f580008027 0x25430c85f90012 0x25430c40178026) (w 0x14341b140258026 0x14c02080d7004e 0x104434681d3004a 0x4c04a80090c3e)) (q (w 0x9e00b8059078e 0x5c1ef80d70011 0x4c04a8619004e 0x9e40d8012802f) (w 0x201bc3a50785 0xf1c004861708aa 0x5e0138025002e 0x9c00b80750c41))) (q (q (w 0x14a00bc009004a 0x9e30f80090a26 0x201a00bc0170c39 0x9c00b83d7024a) (w 0x9e02785f8802f 0x2c1fa80170c21 0x1884009808b0122 0x206c0128009071a)) (q (w 0xd430e40138026 0xe7c16381aa802f 0x165404d84750786 0x21c1c886970c92) (w 0x5c1838013094e 0xda00bc22306c2 0x189430e8361060e 0x88c054859508ea))))) (q (q (q (q (w 0x21c00b84a7006a 0x1e3c30d40178026 0x9200bc017004b 0x13ba00bc01700a6) (w 0x5c30c40258c4e 0xde17c860c802f 0x183200bc7d1002d 0x2c05887771016)) (q (w 0xc4413783308083 0x15043e683930cea 0x2c0588041007e 0x6bc0a240418812) (w 0x32c18940438bf2 0x27406c85cf0a46 0x158413184e309c2 0x3a411a81b90782))) (q (q (w 0x6bc21981450a0a 0x144c2fc864d0c3e 0xdc34885b708e6 0x18942af85630aca) (w 0x143409c8221076a 0x1154311861d0c22 0x4c0d981e5095e 0x13600b8620806f)) (q (w 0x11aa027c1490bf1 0x137427f85f90ce6 0xb3416a803707aa 0xa2424d831f04b2) (w 0x4e42b185b70586 0x188c00985130c3e 0x1740898566806f 0x324063834900b6)))) (q (q (q (w 0xcc41c380d901b6 0x18dc2398275006e 0x157c2b287770a82 0x88409c82f30752) (w 0xac19d86230512 0x81425780c500fa 0xecc058861d0026 0x131c26986468057)) (q (w 0xde17983a90586 0xac01b85770f9d 0xfc020804d0162 0xac33a85408057) (w 0x2c015c4090162 0xfe1b78409006f 0x151a029c23f0c49 0xb3c235405b8442))) (q (q (w 0x90c161842d039a 0xd141ce854f0746 0x14b402d405d8876 0x81425783190bc2) (w 0x1daa02dc0350c42 0x186418a83b3011a 0x18841af83670072 0xe621d8345006a)) (q (w 0xea410584870f85 0x10bc20282d10586 0x10ec1a2839d0baa 0xd7437f83da80bf) (w 0x18ec1248247090e 0xea4147874d0f86 0x16c00440618876 0x16e12380098c1a)))))) (q (q (q (q (q (w 0x18a2004c0090bf1 0xcec28280090916 0x184401c805d0c46 0x17c03082c30db2) (w 0xe402d843b068a 0x18416186d90c22 0x17c1a286230bf2 0x2621d833b00ba)) (q (w 0xd941fa813d0025 0x186c11a80350c42 0xe6123860d0012 0xf5c09780f10ea1) (w 0x15ac31a82f70bf2 0x106c0b78013054e 0xe4308840308d2 0x1254256839d0876))) (q (q (w 0x90c11a802d0c46 0x29c12480350c42 0x91c30680090c36 0x11ac03982568073) (w 0xb41ce82bd05d2 0x2421d80390e9a 0x141426d874d0756 0xe6004843b0072)) (q (w 0xef402dc6830585 0x100c246837f06f2 0xed4172828080bb 0x1860d6817480bf) (w 0x19e1d78311071d 0x4a036c4110bf1 0x12bc153406f810e 0x1d6101854680e7)))) (q (q (q (w 0xb2203bc3a903d1 0x12bc1a3408186e6 0x22e10182ba810b 0xba048c4a7061d) (w 0xdbc0c1402f895e 0x2a610180f2812b 0x3da060c4af03e9 0xd3419e40898112)) (q (w 0x5610180148187 0x1aa063c4b102f9 0x6a42fc406b8976 0x33607d85f88197) (w 0x17e2067c1a30bf1 0x10142fc40d1835e 0x35e20585f881ab 0x17e202cc0590bf1))) (q (q (w 0x50c2fc405580aa 0x37e08d85f881b7 0x17e2070c11f0bf1 0x5042fc40e38246) (w 0x3de09085f881e7 0x17e207cc1470bf1 0x52c2fc40fb828a 0x46609a8130822f)) (q (w 0x45a081c1350205 0x16415a411b81a2 0x1adc1ca411d86de 0x91c11c411f8866) (w 0x48e123871c8243 0x2da092c23f00e5 0x2a05bc00506e6 0x15401380db100a))))) (q (q (q (q (w 0x49e102801281b7 0x15406280930c31 0x9c01540938166 0xc5413e80930257) (w 0x10434a808c8127 0x1f3426387b70666 0x4be18a860d0166 0x26c05981250c19)) (q (w 0x85c03a80e0824b 0x4441e98465027e 0x13f4144843301c3 0x100c14584a909f2) (w 0x100c14580e08223 0x117c38b84f681c3 0x188c070c0e1087e 0x1a142f981110996))) (q (q (w 0x15c41cf8311047e 0x4941aa860d0ad6 0x58c100831b0166 0xdbc27c82f505fa) (w 0xd5a088c51f0516 0x444266883500ba 0xdbc14587f30a3e 0x80403d800a80bb)) (q (w 0x13341b780ad0a82 0xe430f407b8726 0x15c404241118a26 0x18741ea810f0b76) (w 0x7ec1268118810b 0x2c3f981c5016a 0x31402b805900a2 0x149402d40518166)))) (q (q (q (w 0x10cc11a81ea816b 0x81c08783450a0e 0x2cc30e860d07d6 0x136c13a828b0136) (w 0x4c629282f3074e 0xbcc3bc823d0585 0x7c419f8728826b 0x43c25b86370d22)) (q (w 0x150404d8084826f 0x188417c8275053e 0xf1c00b82270c36 0x1832042c35f053a) (w 0x186c18a80850856 0xa741e38017044e 0x404263408586be 0x85c11086230ca6))) (q (q (w 0x2940764139862a 0xe409fc61f027b 0x4e4042861d0283 0x5c31082270c36) (w 0x1882042c35f053a 0x188a0a1c0350282 0x50c0a2c02d0222 0xac20a1c0350c42)) (q (w 0x9ac17f81550536 0x162c40541478586 0x11408c86c50c1a 0x1df415b82590886) (w 0x52630e82b1079e 0x18340d8858b0f91 0x16ec296806b0f3a 0xf9412c826d07aa))))))) (q (q (q (q (q (q (w 0x88404683350c3a 0x187c0a383170412 0x1ae311861b0a26 0x6cc03a81370abd) (w 0x1d5a09bc3e5076a 0x41c01e84330b7e 0x86c405837b0a0a 0x136c03580050b16)) (q (w 0x82411083e5028e 0x187412385130c3e 0x1fa4212406b8c46 0x4dc306824700d6) (w 0x186c10485130c3e 0x21430881430c3a 0xb4311822106be 0x11ba035c0170c42))) (q (q (w 0x1f2416b860d0ec2 0x1141a9821f0672 0xae43af808d04ea 0xbfc19b81550292) (w 0x9ac31185130c3e 0x7dc09882c30b32 0x5c310820900d6 0x3c425281430c3a)) (q (w 0x1161af80850c22 0x4342af869100bd 0x17e0d9807507da 0x2cc0c580830081) (w 0x16b42ac805f0c1a 0xd7c20c829d06d2 0x82425e83dd063e 0x187425583150676)))) (q (q (q (w 0x5041af8139008a 0x1c243ab404186be 0x202c3e481070916 0x16fc2c5805f848e) (w 0xf610486cd007a 0x136c3e480b90eb1 0xb02035c4890916 0x183401e806b0612)) (q (w 0x884088861d026e 0x186c01681bb0c46 0xf741af82090082 0xf6009804d008a) (w 0x10601a81110c41 0x252022c2cf09ed 0x188c1278269064a 0x4c403b82c30082))) (q (q (w 0x188431783670c22 0xf430c835f006a 0x4c043808a806b 0x53408c40418c3a) (w 0x1f24028848b0132 0x2cc00982471016 0xd9c30880410c1a 0xf430c835f0c5e)) (q (w 0x202a01ac04d006a 0x57201ec0af01ee 0x10600b8621005a 0x1694102876f0d5d) (w 0x8d412384330c1a 0x5ac0b7825708d2 0x45c07f8105020e 0x1b430e8437016e))))) (q (q (q (q (w 0x164020803901a2 0x186c3178227095a 0x5c31080350026 0xcdc058813480a3) (w 0x91c12182490266 0xa3409940838072 0x84c16186290d06 0x8943af81c1074e)) (q (w 0x20c12b838b02d6 0x1b43fc811701fe 0x34401c801300b2 0x2163bb81328107) (w 0xa7c0b581d50c99 0x158c34885b70372 0x3ec07486ad0abe 0x95c1c58225010a))) (q (q (w 0xfa425580d10936 0x81418a81390c3a 0xd9c30c80930c1a 0x14401a80830c22) (w 0x1884009803906be 0x33401b408b802e 0x90c124808501f6 0xc5406884090116)) (q (w 0x18441b386190126 0xd400b86210106 0xde01c835f00a2 0x1334042c7990a81) (w 0xc5401b8055004e 0x20c30883670c32 0x188401a835f0072 0xa6201bc051002e)))) (q (q (q (w 0x2b430c87cd027a 0x13340058367063a 0x16402a80270c22 0x5c310803506be) (w 0x22e01b861f00a2 0x184406b828b0169 0x1f5409f861906ce 0x5c310803506be)) (q (w 0x24e045803700a2 0x35c145807700b5 0xc6c30c83670c22 0xd41af8093062a) (w 0x22c02880170c42 0xa141a7878080b7 0x13bc07640778912 0x24e24480170c42))) (q (q (w 0x25624483510f01 0x24c1cc82cf0185 0xb0c07e809506b6 0x1de03b831b0c3e) (w 0xaf415f85af01d9 0x5c310848900ee 0x3b431040778c3e 0x83408a4093802e)) (q (w 0x107c28d85cf0ac2 0x3143d983210136 0x8c31b85b70542 0x157c2b183b5001a) (w 0x8140d98303020a 0x152c07d860d01d2 0x6340678191042e 0x126c12180310a9e)))))) (q (q (q (q (q (w 0x4c04383e70956 0x1dc04984d50e5a 0x188430c83670c22 0x22c02d861d002e) (w 0xd402880370c3e 0x994326409586be 0x157c2b186910b6e 0x3a430682750c1e)) (q (w 0xb3c0ba82470566 0x10b401882d305b2 0x54406581b5045e 0x24c1df82c3012a) (w 0xd9c30880770e5a 0xd41af8619010e 0x22c02880130936 0x16c30e83e70956))) (q (q (w 0x5c31080370c3e 0x40426380248063 0xc4076831509aa 0x188402880370c3e) (w 0x1882012c35f002e 0x9431280170a3e 0xa7401082888063 0x114401280170c42)) (q (w 0x1a5401540358062 0xcca015c315000a 0xac04680378622 0x186418a83f10f9a) (w 0x2cc01a861106ce 0x5c310802506be 0x133401b86a88057 0x23418a802506be)))) (q (q (q (w 0xde2638288806b 0x941af8035003e 0x188430883670c32 0xd7c1dd401f802e) (w 0x18841b38619062a 0x13343e64035802e 0x186418a801f006a 0x5c310861106ce)) (q (w 0x13ec3ab401f86be 0x3ec07a81070dd6 0x18741ea81b901a2 0x3d420040358936) (w 0x39c375806500c6 0xd41478287073e 0x4c12c875507ea 0x3411f80170c42))) (q (q (w 0xc419a84090016 0x26c18a802b0c1a 0x170c2b586350d0a 0x4942b785430ada) (w 0x18640468013018a 0xd7c00b862106ce 0xcca006c0250c4a 0xd7c00f800d006e)) (q (w 0x18640468315004a 0x5c310861106ce 0x1418a812a801b 0x7c1f6840e803f) (w 0x341d9861d047e 0x18441b38619062a 0x1834012862506be 0x5c31080130056))))) (q (q (q (q (w 0x14012807a801b 0x2c4006828d06b6 0x174312400586be 0x5c3108013004a) (w 0x34407f4035801a 0x186421b823f0152 0x15c15a826d0eaa 0x94312835f000e)) (q (w 0xc400b86210026 0x14006802b0c1a 0x1dea003c0350c3a 0x188c0248059007e) (w 0x94312823f0a1a 0x1884009802b0c1a 0xd430e800d002e 0x2c266831d0e46))) (q (q (w 0x161af8005000e 0xcb42b6800f0645 0x3c40a7823f081e 0x18941ee806d021e) (w 0x18341028031004a 0x5c31080130056 0x1e01a861d001a 0x1c3200dc01b081d)) (q (w 0x45c08381ed0ede 0xf841da801b01a2 0x12a400981b3040a 0x183401880250c4a) (w 0x187400b86210056 0x1c0028275006a 0xfac1da801a8063 0xac306803100b2)))) (q (q (q (w 0x3400b86210026 0x1413a80350c3a 0xac306823f000e 0x412002c0250c4a) (w 0x2dc08b804f0196 0xb414440078026 0x9400b8621000a 0x3618a8084800b)) (q (w 0x70c0ff80df02ad 0x25a00dc5d10496 0x5c310833b005a 0x189419d8144804b) (w 0xae00b8621004a 0xc600b87570c41 0x72c3a484e301b1 0xd04094825901ba))) (q (q (w 0xe7c04780290cc2 0xec283800b0882 0x5ac0b8848b038a 0x6c3e480db02e6) (w 0x8d424a84ad0676 0x344036803d07ba 0x9e410b80130412 0xd0c035879e806b)) (q (w 0xd401bc09b017a 0x8e4046861104f2 0x82430f803d00da 0x101c260860d0a26) (w 0x14f431a85a90bae 0x171c2df85c50d22 0x1864015861d0062 0x12b400283dd0002)))))))) (q (q (q (q (q (q (q (w 0xcec0168623092a 0x9431280170c42 0x6140bf82350026 0x3fc02a800a8077) (w 0x6c3e4816b038a 0xfe01e8279006e 0x197402c80b702bd 0x8e4046803f0c22)) (q (w 0x82430f803d01a2 0x101c260860d0a26 0x1a4430c85a90bae 0x10dc3ab80010b8a) (w 0x188c24a84ad000a 0x5c310833b005a 0x187400980250c4a 0x6140bf8235007f))) (q (q (w 0xb431181110076 0x189400b86210676 0x2bc3e4403b804a 0x48c28281190916) (w 0x1a4412380310866 0x9fc06085d70c1a 0xac30e810b07d6 0x188c24a80050412)) (q (w 0x5c310833b005a 0x4c0bb80250c4a 0x2f43e440498076 0x10cc282848b00d6) (w 0x9e40408610809f 0x26c05586db0016 0xc4083880b090a 0x18642eb8691009e)))) (q (q (q (w 0x12b400280010982 0xcec0168623092a 0x189401e80170c42 0x188421b8049004a) (w 0x302028c61d002e 0x4c0028113086e 0x91c02840578c3a 0x5c31080570c1a)) (q (w 0x14601d80250c4a 0x31403680b70b15 0x23402c83730082 0x1c41514057807a) (w 0x61c0148259054a 0x5c40e281070016 0x6c3e4880b02d6 0x17142c485a9006e))) (q (q (w 0xec00283e30b8e 0x9e4027803d011a 0x430c80570c22 0x187419d802d097e) (w 0x183412380650472 0x18840098051040a 0x1240128625002e 0x2ec1dc800a8053)) (q (w 0x183401e802900aa 0x18840098051040a 0x1240128625002e 0x1884016862303c2) (w 0x188c088833b002e 0xcec00b8621005a 0xc2014c0250c4a 0x202c24581070e12))))) (q (q (q (q (w 0x9431282470f92 0x82413f85d70d22 0xac30e80050026 0xcec0168623092a) (w 0x183201dc0170c42 0x154404d803b002a 0x176431a85e10a5a 0x82413f85d70d22)) (q (w 0xac30e80050026 0xcec0168623092a 0x3b200ac0170c42 0x5c310833b005a) (w 0x141405e806a8093 0x430c80310866 0x91c2eb869107d6 0x183401d80250c4a))) (q (q (w 0x17842b8801503e6 0x188c24a800504fe 0x1874104833b005a 0x188425680130056) (w 0x10cc0fc4031802e 0x9e41a186db073e 0x41c24280810c22 0x2bc055800b0062)) (q (w 0x7cc30682470076 0x18642b88475002a 0x9fc00085e10bae 0x12b4002820907d6) (w 0xcec0168623092a 0x9431280170c42 0x56015861d0026 0x2f406882dd01f5)))) (q (q (q (w 0x2c02a85130c3e 0x121402b808d0156 0x188c123803d1016 0x94312833b005a) (w 0x430c80150056 0x1a018c0170c42 0x1e02c804100da 0x8d40b4881d0685)) (q (w 0x9431284ad03de 0x17842b881b3024e 0x188420385d708ea 0x9e40098005002e) (w 0xee053802b0c3a 0xc430680070c22 0x188419d80010c32 0x41c00a802b002e))) (q (q (w 0x187c02c811a800f 0xf741f483e70c22 0x5c3108107000e 0x1e00a802b0c3a) (w 0xac00b84370c41 0x884074882e8063 0x3fc09381b3080e 0x15c068806d0c1a)) (q (w 0xc400086190082 0x1254002861100b2 0x188419d802d0c46 0x4c0128625002e) (w 0x73a018c0150056 0x175c29686910e76 0x47a020c4c10bc2 0x8e406f803f02d6)))))) (q (q (q (q (q (w 0x104102860d048e 0x1408b80ff01d2 0x9e40038495095a 0xac30e803107d2) (w 0x9431280150442 0x188401686230026 0x83a01fc33b002e 0x27c23d85550192)) (q (w 0x122c10d839f0786 0xd400c81590362 0xdc046801b0f92 0x1834123803d0472) (w 0x16a42eb84070982 0x1a442e1853d0c6a 0x19b42e385bf0b8a 0xa424a84ad000a))) (q (q (w 0x430c8279000e 0xac30e803107d2 0x9431280150442 0x188401686230026) (w 0x1832000c33b002e 0x15400583fd0076 0x1894000803f004e 0xc41f48015004a)) (q (w 0x5c310802b0c3a 0x54024861f01a2 0x1894004861c8003 0x59c02240078c3e) (w 0xe9c161842708ce 0x28426a87c30876 0x444311802d07de 0x5621b800987ba)))) (q (q (q (w 0x1dfa00bc0010c35 0x1c9200cc29d0cbe 0xa2438b801900ce 0x241458079087e) (w 0x11b4000861b086e 0x3441ee846f05aa 0x10dc145811c8003 0x4004c289005a)) (q (w 0x600a83dd07ee 0xfdc1ee80150011 0x38433180728013 0x26c1bd8267047e) (w 0x135c312866f0e66 0xbfc161802d0636 0xa24010860d05fa 0xab421b8451053a))) (q (q (w 0x600a80010012 0xfbc00083f50c21 0x1cac1d382c28003 0x4432f85248013) (w 0x1ed42034011805a 0x8d4306809b00e6 0x1436f821b06ba 0xb0a00ac02d09aa)) (q (w 0xa2c00880198e56 0xb412780a1053a 0x144c31185110c4a 0x2401940118c3e) (w 0x26016824f0142 0x97c03782c50825 0xdb4052401b800a 0x18d4127801b0c32))))) (q (q (q (q (w 0x1420385d90cd6 0x24306802d092e 0x400886110026 0x144c31185110c4a) (w 0xafc32940098c3e 0x8bc1788015062a 0x7241d482430d4a 0x1444312802d0026)) (q (w 0x430f85130c46 0x241df80190023 0x18942898623005a 0xcca00ac61f0a22) (w 0x186418a84c706da 0x85c0e8807d010e 0x101c2f0852d002a 0x126c00282050366))) (q (q (w 0x144c311802d0026 0x4600880010c3e 0x91c41983cb0a95 0x188c01680110c1a) (w 0x187c28886250a26 0xb9c0ec40098012 0xe8c26386528023 0x18641b680c4802b)) (q (w 0x40c0258023003a 0xbaa00cc0050412 0x75c0fe80e301e6 0x34412b812d0852) (w 0xb405980130032 0x152200cc4510042 0x7f407b80e304fa 0x10a403081d705b2)))) (q (q (q (w 0x34412b812d039a 0xdb4097401b8166 0x6c104804a803b 0xa7400980050032) (w 0x186403784510042 0x6601681e5003a 0x1fc0ce80470275 0x42410e82190802)) (q (w 0x154403a80f109ce 0x6e0d9852d0452 0x39418a836d0f8d 0x100404380d30c32) (w 0x49c24d83b10d5a 0x15c4092852d0a8a 0x8e00284070bc2 0x13942aa84d10349))) (q (q (w 0x3e406a861d018e 0x148401180e901ea 0x1cc083809d0a3a 0x34402980c1005e) (w 0x14b434882290036 0x17642eb85dd0ae2 0x49c0d984070bc2 0x13e425480190c1a)) (q (w 0xb40048001000a 0xc2c03440198026 0x1a441978003013a 0x2242f085d70ae2) (w 0x183409381b3080e 0x17d430c83b50242 0x1c28a8039002a 0x400280190c4a))))))) (q (q (q (q (w 0xb426f800908a2 0xba414340038026 0x13ac2638011017e 0xc541b6833309da) (w 0xc0c048807d0c32 0x49c20385e10a5a 0x85c009802d000a 0xc62003c717034e)) (q (w 0x6c406f82090b9a 0x1864304806f0a96 0x740598021048a 0x114400280070c1a) (w 0x1c5c10b80130936 0xe2c31284a9045e 0x240008003005a 0x15408380428007))) (q (q (w 0x26c26681f103e6 0x32003c0130366 0x1daa006c083003e 0xc541b682f30f9a) (w 0x4403786188023 0x73c03e80e9000e 0x17842b8852d0606 0x1409381b3080e)) (q (w 0xe430e84ab092a 0x17a003c013042e 0x1426085d70d22 0x97c21040118956) (w 0x186402f80870722 0x3fc036861104fa 0x82401e800b00aa 0x1dcc0ab816b0022)))) (q (q (q (w 0x1f2424581c31002 0x1c30683fd0166 0x187424a80050026 0xec2003c6230072) (w 0x3ac11b80ef001e 0x8140d9810f081e 0x178429685510ae2 0x3404e80a3080e)) (q (w 0x26c21a861906da 0x178429680390c3a 0x95a005c005080e 0x1cc0f9823501a2) (w 0x8142f085710016 0x18742558005080e 0x1832002c0130072 0x188c00380050242))) (w 0xc14480170072 0x2680090002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h48 h64 h76 h80 h81 h92 h96 h114 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R (R Z4133 u48 48) u112 112) u114 114)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2379550 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1393 u123 123),Z2678,Z4034⟩,⟨(R u14 Z466 14),(R Z1787 u33 33),(R u57 Z2927 57),(R u14 Z466 14)⟩,⟨(R (R Z932 u81 81) u114 114),(R (R Z2059 u72 72) u112 112),Z3257,(R (R Z932 u81 81) u114 114)⟩,⟨(R u21 Z1141 21),(R u101 Z2316 101),Z3645,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u14 Z1519 14),(R u50 Z2770 50),(R (R Z4138 u48 48) u112 112)⟩,⟨Z528,Z1822,(R u57 Z2953 57),Z528⟩,⟨Z970,Z2119,Z3325,Z970⟩,⟨(R u8 Z1201 8),(R u15 Z2395 15),Z3716,(R u8 Z1201 8)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1580 96),Z2840,(R u65 Z130 65)⟩,⟨(R u80 (R u76 Z604 76) 80),(R u101 Z1895 101),Z3076,(R u80 (R u76 Z604 76) 80)⟩,⟨Z1019,Z2191,Z3463,Z1019⟩,⟨(R u121 Z1271 121),(R u50 Z2563 50),Z3787,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z1727,Z2889,(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R (R u15 Z745 15) u16 16),(R u37 Z1961 37),(R u64 Z3160 64),(R (R u15 Z745 15) u16 16)⟩,⟨(R u21 Z1085 21),Z2225,Z3564,(R u21 Z1085 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u50 Z2649 50),Z3864,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1409,Z2682,Z4046⟩,⟨Z479,Z1798,(R u121 Z2940 121),Z479⟩,⟨Z941,(R u57 Z2070 57),(R (R Z3262 u123 123) u128 128),Z941⟩,⟨(R u85 Z1156 85),Z2335,Z3658,(R u85 Z1156 85)⟩⟩,⟨⟨Z87,Z1533,Z2794,Z4151⟩,⟨Z532,Z1844,(R u57 Z3000 57),Z532⟩,⟨Z980,Z2141,Z3331,Z980⟩,⟨(R u96 Z1219 96),Z2425,Z3722,(R u96 Z1219 96)⟩⟩,⟨⟨(R u8 Z148 8),(R u96 Z1588 96),Z2850,(R u8 Z148 8)⟩,⟨(R u15 (R u14 Z621 14) 15),(R u37 Z1911 37),Z3105,(R u15 (R u14 Z621 14) 15)⟩,⟨(R Z1039 u92 92),Z2195,Z3505,(R Z1039 u92 92)⟩,⟨Z1296,Z2615,Z3810,Z1296⟩⟩,⟨⟨(R u15 Z317 15),(R Z1734 u33 33),(R Z2907 u128 128),(R u15 Z317 15)⟩,⟨Z883,(R u101 Z1986 101),Z3193,Z883⟩,⟨(R u85 Z1106 85),(R (R Z2245 u12 12) u48 48),Z3572,(R u85 Z1106 85)⟩,⟨Z1358,Z2655,Z3875,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1475 85),Z2692,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u76 Z499 76),Z1809,(R u121 Z2944 121),(R u76 Z499 76)⟩,⟨Z946,(R u57 Z2083 57),(R u64 Z3269 64),Z946⟩,⟨(R u85 Z1168 85),(R u14 Z2348 14),Z3670,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,(R (R Z2804 u114 114) u117 117),(R u1 Z103 1)⟩,⟨(R u76 Z547 76),Z1865,(R u57 Z3010 57),(R u76 Z547 76)⟩,⟨(R Z985 u81 81),(R Z2164 u122 122),Z3401,(R Z985 u81 81)⟩,⟨Z1235,(R (R Z2433 u79 79) u112 112),Z3763,Z1235⟩⟩,⟨⟨(R u76 Z176 76),(R u96 (R u80 Z1635 80) 96),Z2859,(R u76 Z176 76)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u101 Z1934 101),(R u57 Z3118 57),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨(R u85 Z1060 85),Z2209,Z3515,(R u85 Z1060 85)⟩,⟨Z1311,Z2627,Z3835,Z1311⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z1762 u97 97) u114 114),(R u57 Z2917 57),(R u8 Z372 8)⟩,⟨(R u50 Z898 50),(R u101 Z1996 101),(R (R Z3206 u122 122) u128 128),(R u50 Z898 50)⟩,⟨(R u85 Z1110 85),(R u76 Z2259 76),Z3579,(R u85 Z1110 85)⟩,⟨Z1365,(R u50 Z2659 50),Z3883,Z1365⟩⟩⟩,⟨⟨⟨Z61,(R u14 Z1506 14),(R Z2697 u114 114),(R (R Z4115 u48 48) u112 112)⟩,⟨(R Z510 u78 78),(R Z1814 u97 97),(R u57 Z2949 57),(R Z510 u78 78)⟩,⟨(R Z962 u17 17),(R u121 Z2100 121),Z3318,(R Z962 u17 17)⟩,⟨Z1180,(R (R Z2378 u78 78) u112 112),Z3710,Z1180⟩⟩,⟨⟨(R u65 Z125 65),Z1566,Z2824,(R u65 Z125 65)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1870,(R u57 Z3014 57),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1011,(R Z2169 u122 122),Z3454,Z1011⟩,⟨(R u57 Z1248 57),(R u50 Z2547 50),Z3782,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z187 76),Z1712,(R u64 Z2867 64),(R u76 Z187 76)⟩,⟨(R (R u14 Z694 14) u16 16),(R u101 Z1940 101),(R u121 Z3138 121),(R (R u14 Z694 14) u16 16)⟩,⟨Z1076,(R Z2220 u123 123),Z3534,Z1076⟩,⟨Z1319,(R Z2645 u123 123),Z3859,Z1319⟩⟩,⟨⟨(R u65 Z437 65),Z1773,(R u57 Z2923 57),(R u65 Z437 65)⟩,⟨Z920,Z2011,Z3211,Z920⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3632,(R u21 Z1130 21)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u50 Z2663 50),(R (R Z4025 u48 48) u112 112),(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1396,Z2679,Z4038⟩,⟨(R u14 Z476 14),(R Z1788 u33 33),(R u57 Z2928 57),(R u14 Z476 14)⟩,⟨(R (R Z933 u81 81) u114 114),(R (R Z2061 u72 72) u112 112),(R (R Z3258 u123 123) u128 128),(R (R Z933 u81 81) u114 114)⟩,⟨(R u21 Z1143 21),(R u101 Z2317 101),Z3652,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u14 Z1520 14),(R u50 Z2771 50),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u15 Z529 15),Z1839,(R u57 (R u50 Z2954 50) 57),(R u15 Z529 15)⟩,⟨Z971,Z2138,Z3327,Z971⟩,⟨(R u96 Z1213 96),(R u15 Z2400 15),Z3718,(R u96 Z1213 96)⟩⟩,⟨⟨Z139,(R u96 Z1583 96),Z2841,Z139⟩,⟨(R u80 (R u76 Z609 76) 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1025,Z2192,Z3465,Z1025⟩,⟨(R u121 Z1274 121),(R u50 Z2565 50),Z3789,(R u121 Z1274 121)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R u50 Z1728 50),Z2891,(R u15 (R u8 Z305 8) 15)⟩,⟨(R (R u15 Z747 15) u16 16),(R u37 Z1969 37),(R u64 Z3172 64),(R (R u15 Z747 15) u16 16)⟩,⟨Z1102,Z2226,Z3568,Z1102⟩,⟨(R (R Z1340 u92 92) u122 122),(R u50 Z2650 50),Z3866,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),Z2683,Z4047⟩,⟨(R u76 Z488 76),Z1799,(R u121 Z2941 121),(R u76 Z488 76)⟩,⟨Z943,(R u57 Z2074 57),(R Z3263 u123 123),Z943⟩,⟨(R u85 Z1157 85),(R u14 Z2336 14),Z3661,(R u85 Z1157 85)⟩⟩,⟨⟨Z88,(R u96 Z1537 96),Z2795,Z4153⟩,⟨(R u76 Z541 76),Z1854,(R u57 Z3001 57),(R u76 Z541 76)⟩,⟨Z981,Z2142,Z3337,Z981⟩,⟨Z1221,(R (R Z2430 u79 79) u112 112),Z3724,Z1221⟩⟩,⟨⟨(R u8 Z154 8),Z1592,Z2852,(R u8 Z154 8)⟩,⟨(R u15 (R u14 Z622 14) 15),(R u37 Z1913 37),(R u57 Z3106 57),(R u15 (R u14 Z622 14) 15)⟩,⟨(R Z1040 u92 92),Z2196,Z3508,(R Z1040 u92 92)⟩,⟨Z1302,Z2616,Z3817,Z1302⟩⟩,⟨⟨Z345,Z1749,(R Z2909 u128 128),Z345⟩,⟨Z894,(R u101 Z1987 101),Z3194,Z894⟩,⟨(R u85 Z1107 85),Z2251,Z3574,(R u85 Z1107 85)⟩,⟨Z1362,Z2656,Z3880,Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1478 85),Z2693,Z4107⟩,⟨(R u76 Z500 76),Z1810,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u76 Z500 76)⟩,⟨Z954,(R Z2086 u33 33),(R u64 Z3275 64),Z954⟩,⟨(R u85 Z1169 85),Z2361,Z3706,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1551 u78 78),Z2806,(R u1 Z104 1)⟩,⟨(R u76 Z548 76),Z1866,(R u57 Z3011 57),(R u76 Z548 76)⟩,⟨(R Z988 u81 81),(R Z2166 u122 122),Z3408,(R Z988 u81 81)⟩,⟨(R u57 Z1239 57),Z2488,Z3775,(R u57 Z1239 57)⟩⟩,⟨⟨Z177,(R u96 (R u80 Z1640 80) 96),(R u64 Z2861 64),Z177⟩,⟨(R u14 Z677 14),(R u101 Z1936 101),(R u57 Z3124 57),(R u14 Z677 14)⟩,⟨(R u85 Z1062 85),Z2214,Z3517,(R u85 Z1062 85)⟩,⟨Z1312,(R Z2641 u123 123),Z3841,Z1312⟩⟩,⟨⟨Z406,(R (R Z1763 u97 97) u114 114),(R u57 Z2918 57),Z406⟩,⟨(R u50 Z899 50),(R u101 Z1998 101),(R (R Z3207 u122 122) u128 128),(R u50 Z899 50)⟩,⟨(R u85 Z1111 85),(R u76 Z2264 76),Z3591,(R u85 Z1111 85)⟩,⟨Z1366,(R u50 Z2660 50),Z3886,Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u14 Z1510 14),Z2753,(R (R Z4124 u48 48) u112 112)⟩,⟨Z512,(R Z1817 u97 97),(R u57 Z2950 57),Z512⟩,⟨Z967,(R u121 Z2102 121),Z3319,Z967⟩,⟨Z1182,(R (R Z2379 u78 78) u112 112),Z3712,Z1182⟩⟩,⟨⟨(R u65 Z127 65),(R u15 Z1570 15),Z2837,(R u65 Z127 65)⟩,⟨(R u80 (R u76 Z596 76) 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3015 57),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1013,Z2170,Z3456,Z1013⟩,⟨(R u57 Z1251 57),(R u50 Z2551 50),Z3783,(R u57 Z1251 57)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z1723,(R u64 Z2868 64),(R u14 (R u8 Z258 8) 14)⟩,⟨(R (R u14 Z697 14) u16 16),Z1957,(R u121 Z3143 121),(R (R u14 Z697 14) u16 16)⟩,⟨(R u21 Z1078 21),(R Z2221 u123 123),Z3540,(R u21 Z1078 21)⟩,⟨Z1331,(R Z2646 u123 123),Z3861,Z1331⟩⟩,⟨⟨Z455,Z1774,(R u57 Z2924 57),Z455⟩,⟨Z921,(R u8 Z2030 8),(R u64 Z3219 64),Z921⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),Z3635,(R u21 Z1131 21)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2665,Z4027,(R (R Z1390 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1398,Z2680,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u14 Z477 14),Z1796,(R u57 Z2929 57),(R u14 Z477 14)⟩,⟨(R (R Z934 u81 81) u114 114),Z2064,(R (R Z3259 u123 123) u128 128),(R (R Z934 u81 81) u114 114)⟩,⟨(R u21 Z1144 21),Z2325,Z3653,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1527 96),(R Z2777 u53 53),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u15 Z530 15),Z1842,(R u57 (R u50 Z2955 50) 57),(R u15 Z530 15)⟩,⟨Z972,Z2139,Z3328,Z972⟩,⟨Z1215,(R u15 Z2401 15),Z3719,Z1215⟩⟩,⟨⟨Z141,(R u96 Z1584 96),Z2842,Z141⟩,⟨(R (R u76 Z615 76) u92 92),Z1905,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1036 u92 92),Z2193,Z3467,(R Z1036 u92 92)⟩,⟨(R u121 Z1277 121),(R u50 Z2567 50),Z3791,(R u121 Z1277 121)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R u50 Z1729 50),Z2892,(R u15 (R u8 Z308 8) 15)⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1970 37),(R u64 Z3174 64),(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1103 85),Z2231,Z3569,(R u85 Z1103 85)⟩,⟨Z1341,(R u50 Z2651 50),Z3868,Z1341⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1462 21),Z2690,(R (R Z4056 u48 48) u112 112)⟩,⟨(R u76 Z489 76),Z1800,(R u121 Z2942 121),(R u76 Z489 76)⟩,⟨Z944,(R u57 Z2076 57),(R u64 Z3265 64),Z944⟩,⟨(R u85 Z1159 85),Z2346,Z3665,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1539 96),Z2799,Z4164⟩,⟨(R u76 Z542 76),Z1855,(R u57 Z3002 57),(R u76 Z542 76)⟩,⟨Z982,Z2143,Z3339,Z982⟩,⟨(R u96 Z1223 96),(R (R Z2431 u79 79) u112 112),Z3725,(R u96 Z1223 96)⟩⟩,⟨⟨(R u8 Z160 8),Z1597,(R Z2855 u117 117),(R u8 Z160 8)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u101 Z1932 101),(R u57 Z3111 57),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R Z1041 u92 92),Z2197,Z3509,(R Z1041 u92 92)⟩,⟨Z1309,Z2618,Z3830,Z1309⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z1753,(R Z2910 u128 128),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,⟨(R u50 Z896 50),(R u101 Z1988 101),Z3204,(R u50 Z896 50)⟩,⟨(R u85 Z1108 85),(R u76 Z2253 76),Z3577,(R u85 Z1108 85)⟩,⟨Z1363,Z2657,Z3881,Z1363⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,(R Z2694 u114 114),Z4110⟩,⟨(R u76 Z501 76),Z1811,(R u57 Z2947 57),(R u76 Z501 76)⟩,⟨Z956,(R u121 Z2093 121),(R u64 (R (R Z3288 u32 32) u48 48) 64),Z956⟩,⟨(R u85 Z1170 85),Z2372,Z3707,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,Z2811,(R u65 Z117 65)⟩,⟨Z554,Z1868,(R u57 Z3012 57),Z554⟩,⟨Z989,(R Z2167 u122 122),Z3410,Z989⟩,⟨(R u57 Z1242 57),(R u57 (R u50 Z2490 50) 57),Z3776,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z181 76),(R u96 (R u80 Z1646 80) 96),Z2862,(R u76 Z181 76)⟩,⟨(R u14 Z678 14),(R u101 Z1937 101),(R u121 Z3132 121),(R u14 Z678 14)⟩,⟨(R u85 Z1066 85),(R Z2217 u123 123),Z3521,(R u85 Z1066 85)⟩,⟨Z1313,(R Z2642 u123 123),Z3854,Z1313⟩⟩,⟨⟨(R u1 Z408 1),Z1765,(R u57 Z2921 57),(R u1 Z408 1)⟩,⟨(R u50 Z901 50),(R u101 Z1999 101),(R Z3209 u122 122),(R u50 Z901 50)⟩,⟨Z1128,(R u76 Z2265 76),Z3594,Z1128⟩,⟨Z1367,(R u50 Z2661 50),Z3888,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u14 Z1517 14),(R u50 Z2764 50),(R (R Z4134 u48 48) u112 112)⟩,⟨(R u15 Z524 15),Z1818,(R u57 (R u50 Z2951 50) 57),(R u15 Z524 15)⟩,⟨Z968,(R u121 Z2106 121),Z3321,Z968⟩,⟨(R u8 Z1188 8),(R (R Z2381 u78 78) u112 112),Z3713,(R u8 Z1188 8)⟩⟩,⟨⟨(R u65 Z128 65),Z1571,Z2838,(R u65 Z128 65)⟩,⟨(R u80 (R u76 Z598 76) 80),(R u101 Z1889 101),Z3052,(R u80 (R u76 Z598 76) 80)⟩,⟨Z1014,Z2175,Z3458,Z1014⟩,⟨(R u121 Z1265 121),(R u50 Z2560 50),Z3784,(R u121 Z1265 121)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u50 Z1724 50),(R u64 Z2874 64),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u15 Z736 15),Z1958,(R u121 Z3144 121),(R u15 Z736 15)⟩,⟨(R u21 Z1080 21),(R Z2222 u123 123),Z3543,(R u21 Z1080 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2647,Z3862,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z459,Z1782,(R u57 Z2925 57),Z459⟩,⟨Z923,Z2043,Z3237,Z923⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),Z3639,(R u21 Z1133 21)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2666,Z4030,(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1403,Z2681,Z4043⟩,⟨(R u14 Z478 14),Z1797,(R u121 Z2939 121),(R u14 Z478 14)⟩,⟨Z936,(R u57 Z2067 57),(R (R Z3260 u123 123) u128 128),Z936⟩,⟨Z1154,Z2329,Z3656,Z1154⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1530 96),Z2793,Z4150⟩,⟨(R u15 Z531 15),Z1843,(R u57 Z2956 57),(R u15 Z531 15)⟩,⟨Z979,Z2140,Z3330,Z979⟩,⟨(R u96 Z1217 96),Z2420,Z3721,(R u96 Z1217 96)⟩⟩,⟨⟨(R u8 Z147 8),(R u96 Z1586 96),Z2849,(R u8 Z147 8)⟩,⟨(R u15 (R u14 Z619 14) 15),(R u37 Z1910 37),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u15 (R u14 Z619 14) 15)⟩,⟨(R Z1037 u92 92),Z2194,Z3501,(R Z1037 u92 92)⟩,⟨Z1288,Z2594,Z3792,Z1288⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R u50 Z1732 50),(R Z2906 u128 128),(R u15 (R u8 Z309 8) 15)⟩,⟨(R (R u15 Z749 15) u16 16),(R u101 Z1985 101),Z3183,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1104 85),Z2237,Z3570,(R u85 Z1104 85)⟩,⟨Z1349,Z2652,Z3874,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1470,Z2691,Z4062⟩,⟨Z495,Z1808,(R u121 Z2943 121),Z495⟩,⟨Z945,(R u57 Z2080 57),(R u64 Z3266 64),Z945⟩,⟨(R u85 Z1166 85),(R u14 Z2347 14),Z3668,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1541 96),(R (R Z2802 u114 114) u117 117),(R u1 Z102 1)⟩,⟨(R u76 Z546 76),Z1856,(R u57 Z3003 57),(R u76 Z546 76)⟩,⟨(R Z983 u81 81),Z2161,Z3341,(R Z983 u81 81)⟩,⟨(R u96 Z1226 96),(R (R Z2432 u79 79) u112 112),Z3756,(R u96 Z1226 96)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1605 u79 79),(R Z2858 u117 117),(R u76 Z175 76)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u101 Z1933 101),(R u57 Z3112 57),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2207,Z3512,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1310,Z2619,Z3833,Z1310⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z1761 u97 97) u114 114),(R Z2911 u128 128),(R u8 Z360 8)⟩,⟨Z897,(R u101 Z1995 101),(R (R Z3205 u122 122) u128 128),Z897⟩,⟨(R u85 Z1109 85),(R u76 Z2258 76),Z3578,(R u85 Z1109 85)⟩,⟨Z1364,(R u50 Z2658 50),Z3882,Z1364⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R Z2696 u114 114),Z4111⟩,⟨Z505,(R Z1813 u97 97),(R u57 (R u50 Z2948 50) 57),Z505⟩,⟨(R Z957 u17 17),(R u121 Z2096 121),Z3317,(R Z957 u17 17)⟩,⟨(R u85 Z1171 85),(R (R Z2377 u78 78) u112 112),Z3708,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1565 15),Z2813,(R u65 Z118 65)⟩,⟨Z558,Z1869,(R u57 Z3013 57),Z558⟩,⟨Z992,(R Z2168 u122 122),Z3452,Z992⟩,⟨(R u57 Z1245 57),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3780,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z182 76),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2863,(R u76 Z182 76)⟩,⟨(R u14 Z681 14),(R u101 Z1939 101),(R u121 Z3137 121),(R u14 Z681 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2219 u123 123),Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1314,(R Z2644 u123 123),Z3858,Z1314⟩⟩,⟨⟨Z429,Z1771,(R u57 Z2922 57),Z429⟩,⟨(R u50 Z903 50),(R u101 Z2000 101),(R (R Z3210 u122 122) u128 128),(R u50 Z903 50)⟩,⟨Z1129,(R u76 Z2269 76),Z3620,Z1129⟩,⟨Z1384,(R u50 Z2662 50),Z3892,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1518,(R u50 Z2766 50),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u15 Z525 15),Z1820,(R u57 Z2952 57),(R u15 Z525 15)⟩,⟨Z969,Z2117,Z3322,Z969⟩,⟨(R u8 Z1194 8),Z2382,Z3715,(R u8 Z1194 8)⟩⟩,⟨⟨(R u65 Z129 65),(R u15 Z1572 15),Z2839,(R u65 Z129 65)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u101 Z1891 101),(R u64 Z3070 64),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1015,Z2179,Z3462,Z1015⟩,⟨(R u121 Z1268 121),(R u50 Z2562 50),Z3786,(R u121 Z1268 121)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R u50 Z1726 50),Z2888,(R u14 (R u8 Z262 8) 14)⟩,⟨(R u15 Z737 15),(R u37 Z1959 37),Z3158,(R u15 Z737 15)⟩,⟨(R u21 Z1081 21),Z2223,Z3563,(R u21 Z1081 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u50 Z2648 50),Z3863,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u14 Z465 14),Z1785,(R u57 Z2926 57),(R u14 Z465 14)⟩,⟨Z926,Z2049,Z3251,Z926⟩,⟨(R u21 Z1140 21),(R u101 Z2313 101),Z3642,(R u21 Z1140 21)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2667,Z4033,(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
