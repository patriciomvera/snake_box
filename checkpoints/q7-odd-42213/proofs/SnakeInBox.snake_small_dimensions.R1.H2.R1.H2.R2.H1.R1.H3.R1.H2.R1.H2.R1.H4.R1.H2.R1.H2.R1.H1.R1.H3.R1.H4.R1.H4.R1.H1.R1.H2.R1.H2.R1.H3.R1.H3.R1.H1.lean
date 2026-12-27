import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2743904 : Store4 := (node (node (node (node (node (lf 57349) (lf 140200551768223) (lf 110016824868412175078228012) (lf 123155906297886)) (node (lf 319523) (lf 13758931085) (lf 2056439) (lf 105565330604086)) (node (lf 7449485359) (lf 6376104027) (lf 9445872513900345131196) (lf 139653010145376)) (node (lf 12685107355) (lf 106993846205060452603936802) (lf 3211591) (lf 12685107355))) (node (node (lf 1204243) (lf 581699) (lf 62129856897103) (lf 1597603)) (node (lf 98967590576290) (lf 13893165199) (lf 8389566549) (lf 125357211287616)) (node (lf 62126769446959) (lf 139103322218715) (lf 9445881521099733975230) (lf 139654083887216)) (node (lf 68723570810909) (lf 61029808365639) (lf 3178861) (lf 68723570810909))) (node (node (lf 87421711769747) (lf 12027664488512300269574) (lf 140203773452463) (lf 16912769148)) (node (lf 57177356419108) (lf 16175079633) (lf 8523800631) (lf 1925187)) (node (lf 3557187603) (lf 69825498701911) (lf 3162371) (lf 3557187603)) (node (lf 139100905906333) (lf 57731273498665) (lf 704528) (lf 139100905906333))) (node (node (lf 1302559) (lf 1794255) (lf 1007733) (lf 16912449576)) (node (lf 3288703013) (lf 120960574963908) (lf 17114816699) (lf 138552693194836)) (node (lf 279253416822489110) (lf 140202833862815) (lf 3227941) (lf 279253416822489110)) (node (lf 34638576148511) (lf 876643) (lf 10469687324) (lf 34638576148511)))) (node (node (node (lf 9518817198302440767492) (lf 35738356260897) (lf 139104396091597) (lf 131951999451166)) (node (lf 1368227) (lf 8707854109071898083468) (lf 2056419) (lf 12214517814)) (node (lf 11879702695) (lf 14698569883) (lf 9445872510601273245884) (lf 138553766936676)) (node (lf 68723839311931) (lf 59930162274341) (lf 3195211) (lf 68723839311931))) (node (node (lf 29139004465171) (lf 1630403) (lf 69826438291535) (lf 1335382)) (node (lf 30239724216359) (lf 1712209) (lf 16980549861) (lf 131954281152576)) (node (lf 35737416605713) (lf 123709890928845) (lf 141304359002353) (lf 35737416605713)) (node (lf 106115557187765) (lf 4353927054535982596134) (lf 3285391) (lf 106115557187765))) (node (node (lf 120407194820755) (lf 15637995717) (lf 62129856946257) (lf 12214255656)) (node (lf 483363) (lf 6107619411) (lf 17114783927) (lf 16107724912)) (node (lf 12282388627) (lf 52232909938719) (lf 3260675) (lf 12282388627)) (node (lf 9298023808194401632412) (lf 7584161893) (lf 16107044880) (lf 9298023808194401632412))) (node (node (lf 52231030448159) (lf 1053962173398220994) (lf 1007715) (lf 12080144436)) (node (lf 7315365933) (lf 134155184283844) (lf 68727732019261) (lf 15435874390)) (node (lf 531458844581478422) (lf 1144036915530023070) (lf 3244331) (lf 531458844581478422)) (node (lf 69823216672815) (lf 1925347) (lf 131951865233436) (lf 69823216672815)))) (node (node (node (lf 2483200005) (lf 35738289143840) (lf 139104127590573) (lf 1335336)) (node (lf 29140078370853) (lf 7449747535) (lf 1859763) (lf 131953610063926)) (node (lf 11745419407) (lf 68725718605909) (lf 69826438225983) (lf 138553901154406)) (node (lf 35738221977645) (lf 4280131071041755185188) (lf 3293521) (lf 35738221977645))) (node (node (lf 46732801122309) (lf 55531042086981) (lf 110621361574202983892762670) (lf 15302156388)) (node (lf 56627600613383) (lf 62128917192721) (lf 16443547829) (lf 14228676692)) (node (lf 62125695639569) (lf 123709890863261) (lf 141304358904001) (lf 62125695639569)) (node (lf 139100906021021) (lf 9076870068535266394278) (lf 3187075) (lf 139100906021021))) (node (node (lf 1286173) (lf 1908933) (lf 508967238012370992) (lf 14227767336)) (node (lf 1532077) (lf 14698569875) (lf 8389615707) (lf 17047249022)) (node (lf 522450545680990244) (lf 69825364418591) (lf 3178773) (lf 522450545680990244)) (node (lf 35738356244511) (lf 132506789404901) (lf 10940022812) (lf 35738356244511))) (node (node (lf 35736342749213) (lf 7315529805) (lf 811059) (lf 123157382692916)) (node (lf 12684992677) (lf 52232641470535) (lf 563017031415988284) (lf 16912449622)) (node (lf 1581239) (lf 1153045214564942032) (lf 3178813) (lf 1581239)) (node (lf 140200686117047) (lf 62129722662989) (lf 10940039198) (lf 140200686117047)))) (node (node (node (lf 4765048839) (lf 17248559281) (lf 9298240007368015970476) (lf 12215148598)) (node (lf 55528088969221) (lf 16040730831) (lf 958565) (lf 13087801408)) (node (lf 1450033) (lf 68725718556701) (lf 572024230268092478) (lf 16913358972)) (node (lf 68723839311917) (lf 9003056068993060733092) (lf 3318163) (lf 68723839311917))) (node (node (lf 30238650327047) (lf 15369674949) (lf 140203907735759) (lf 1925283)) (node (lf 100067236438178) (lf 132506252353743) (lf 974935) (lf 15033983072)) (node (lf 105564995961004) (lf 139103053717661) (lf 141304224555201) (lf 105564995961004)) (node (lf 139101174472877) (lf 9076870067985174806694) (lf 327696) (lf 139101174472877))) (node (node (lf 121508719730843) (lf 1679555) (lf 8892402629997261095088) (lf 15435874344)) (node (lf 1925295) (lf 6241820693) (lf 17114833147) (lf 126458065109076)) (node (lf 12148170917) (lf 140202833862875) (lf 3277079) (lf 12148170917)) (node (lf 69823350956087) (lf 131957033582820) (lf 105563585773596) (lf 69823350956087))) (node (node (lf 53330676293661) (lf 14832771277) (lf 2056437) (lf 15772057652)) (node (lf 15906218125) (lf 712789) (lf 141304224522429) (lf 15033262176)) (node (lf 8254906427) (lf 140752589668560) (lf 3227973) (lf 8254906427)) (node (lf 140200551866527) (lf 68726792429645) (lf 105563719991326) (lf 140200551866527))))) (node (node (node (node (lf 286725) (lf 7084410014100092207262) (lf 139104396091621) (lf 125354929586206)) (node (lf 417827) (lf 15906611405) (lf 2023651) (lf 12214362166)) (node (lf 4228243495) (lf 14967087323) (lf 9445872513900345000124) (lf 126459138850916)) (node (lf 12819325083) (lf 15504023779) (lf 3293511) (lf 12819325083))) (node (node (lf 1543675923) (lf 680003) (lf 62129856897071) (lf 14227767331)) (node (lf 125355869642914) (lf 16040845519) (lf 8389566517) (lf 126456722931776)) (node (lf 35737416605737) (lf 123709890977949) (lf 9445881521099197104318) (lf 139654889193596)) (node (lf 68723570745373) (lf 56631493189671) (lf 3309933) (lf 68723570745373))) (node (node (lf 120407194837147) (lf 12027736546106338197510) (lf 8855513644349823500462) (lf 17046683683)) (node (lf 57177826205734) (lf 1728595) (lf 7986798647) (lf 1597547)) (node (lf 3959873587) (lf 69825498701903) (lf 3187075) (lf 3959873587)) (node (lf 7084401006900703232156) (lf 7584161895) (lf 15033171984) (lf 7084401006900703232156))) (node (node (lf 52229017165851) (lf 1925327) (lf 958515) (lf 17046683688)) (node (lf 7315267629) (lf 134155184283858) (lf 16846119099) (lf 139652204838996)) (node (lf 531458844581576742) (lf 140202699612319) (lf 3227943) (lf 531458844581576742)) (node (lf 69823216705591) (lf 1007723) (lf 123155772080156) (lf 69823216705591)))) (node (node (node (lf 1335443) (lf 35738356162593) (lf 139104396091565) (lf 138549069316126)) (node (lf 1466531) (lf 1695823) (lf 2056403) (lf 123157516910646)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 2089087) (lf 139653278580836)) (node (lf 33539064504349) (lf 4280131071041755430980) (lf 3293515) (lf 33539064504349))) (node (node (lf 46732801122323) (lf 1728707) (lf 69826438291503) (lf 15033172003)) (node (lf 56628003282983) (lf 62128917192783) (lf 16980549845) (lf 138551351017536)) (node (lf 62126769446957) (lf 139103322218709) (lf 141304359002337) (lf 62126769446957)) (node (lf 106115557187741) (lf 4353900032388126785574) (lf 3309935) (lf 106115557187741))) (node (node (lf 120409073901723) (lf 1908935) (lf 62129856946225) (lf 12885426216)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 16577781943) (lf 16912449603)) (node (lf 12550824083) (lf 69825364451359) (lf 3293443) (lf 12550824083)) (node (lf 9298023808193998979228) (lf 62129454227497) (lf 16912449552) (lf 9298023808193998979228))) (node (node (lf 122056462254222) (lf 1679437) (lf 1007699) (lf 13087703092)) (node (lf 11879686309) (lf 5839151175) (lf 68726792364093) (lf 876630)) (node (lf 1107989974220161190) (lf 1843297) (lf 3260715) (lf 1107989974220161190)) (node (lf 69823216672799) (lf 2056427) (lf 138548935098396) (lf 69823216672799)))) (node (node (node (lf 4630683653) (lf 35738289045536) (lf 130307497500845) (lf 12080021539)) (node (lf 55528357437477) (lf 7449731143) (lf 1728691) (lf 138550679928886)) (node (lf 16040452263) (lf 68725718605853) (lf 572024230805094494) (lf 16107044971)) (node (lf 35738221977629) (lf 9003074085041039229124) (lf 3178845) (lf 35738221977629))) (node (node (lf 10182981046450943836164) (lf 11953868503918561476612) (lf 140203907735783) (lf 15435874339)) (node (lf 56628540203047) (lf 12396644407632502292496) (lf 16443416757) (lf 704579)) (node (lf 62126769446929) (lf 139103322218653) (lf 141304358772929) (lf 62126769446929)) (node (lf 106115557138605) (lf 8781695141208057757862) (lf 3219847) (lf 106115557138605))) (node (node (lf 51129505521685) (lf 127557309087940) (lf 508966138500743216) (lf 704552)) (node (lf 1925293) (lf 981901281160872082) (lf 8389615675) (lf 14227783764)) (node (lf 522450545680990228) (lf 69825364353055) (lf 3227925) (lf 522450545680990228)) (node (lf 69823350956091) (lf 15638257893) (lf 10469310492) (lf 69823350956091))) (node (node (lf 35736342749201) (lf 6241755205) (lf 679987) (lf 125356405981236)) (node (lf 11611185293) (lf 52232641470487) (lf 563017030879117372) (lf 17046683734)) (node (lf 1581237) (lf 123709958095056) (lf 3277117) (lf 1581237)) (node (lf 140200686117039) (lf 62129722662957) (lf 10603528222) (lf 140200686117039)))) (node (node (node (lf 112711552966797) (lf 1153027620231151792) (lf 9298226494919463764140) (lf 12885426211)) (node (lf 55528894275589) (lf 14027448463) (lf 958549) (lf 116561118134336)) (node (lf 35737416622121) (lf 68725718491165) (lf 141304358985951) (lf 17046683755)) (node (lf 68723839311901) (lf 9003074083391570215076) (lf 3228003) (lf 68723839311901))) (node (node (lf 47832447049751) (lf 1630279) (lf 140203907735727) (lf 16107044899)) (node (lf 126455515504802) (lf 15101206733) (lf 974903) (lf 15301640259)) (node (lf 1466419) (lf 9298167940976811278492) (lf 141303419248833) (lf 1466419)) (node (lf 139101174472861) (lf 1908841) (lf 12080021520) (lf 139101174472861))) (node (node (lf 120956816408716) (lf 1794253) (lf 9445818464107209818288) (lf 876584)) (node (lf 1925307) (lf 51132995510293) (lf 16980599003) (lf 14227955796)) (node (lf 1098981675319574692) (lf 123710025195679) (lf 3326231) (lf 1098981675319574692)) (node (lf 35738356146207) (lf 1925227) (lf 10469531676) (lf 35738356146207))) (node (node (lf 53330676293649) (lf 15906513101) (lf 2007267) (lf 131953475846196)) (node (lf 8707709976289488437388) (lf 794711) (lf 139104664527069) (lf 15772418144)) (node (lf 4501284810151336230938) (lf 140752589652176) (lf 3260741) (lf 4501284810151336230938)) (node (lf 105015642808479) (lf 68726792429613) (lf 10603749406) (lf 105015642808479))))) (node (node (node (node (lf 155655) (lf 9371810785588751548590) (lf 132507057823949) (lf 10604077086)) (node (lf 811043) (lf 14832738445) (lf 2023635) (lf 13087719478)) (node (lf 7449468967) (lf 16846151899) (lf 9445872513899808129212) (lf 15772450916)) (node (lf 1548349) (lf 8634112179769926238370) (lf 3342663) (lf 1548349))) (node (node (lf 14161240211) (lf 811075) (lf 69826572574799) (lf 14228414548)) (node (lf 125356406513826) (lf 16040714383) (lf 7852564533) (lf 12885778496)) (node (lf 26941055115281) (lf 139103053766869) (lf 9445881518900173848766) (lf 26941055115281)) (node (lf 95507501207548606221221916) (lf 61029808136231) (lf 3342701) (lf 95507501207548606221221916))) (node (node (lf 120407060603027) (lf 15503843527) (lf 9372026984762365821102) (lf 17046986878)) (node (lf 57177826205732) (lf 6107603027) (lf 7986667575) (lf 1925315)) (node (lf 3691405331) (lf 69825498701855) (lf 3227907) (lf 3691405331)) (node (lf 9298023808194401697964) (lf 62129454243881) (lf 15301640208) (lf 9298023808194401697964))) (node (node (lf 34636831121431) (lf 1794243) (lf 974931) (lf 100067638165556)) (node (lf 4094009381) (lf 134154714497220) (lf 9372081034554964132026) (lf 15033172054)) (node (lf 531458844581576726) (lf 140202699514015) (lf 3162411) (lf 531458844581576726)) (node (lf 69823216705567) (lf 1941739) (lf 125354795368476) (lf 69823216705567)))) (node (node (node (lf 1597587) (lf 35738221944865) (lf 132507057627309) (lf 139648580960286)) (node (lf 1859747) (lf 5436465223) (lf 2056371) (lf 125356540198966)) (node (lf 11879702671) (lf 1810525) (lf 69827243663455) (lf 15772467302)) (node (lf 68723570860085) (lf 4280131071041755430948) (lf 3342667) (lf 68723570860085))) (node (node (lf 29139004465157) (lf 1859779) (lf 110620845065368920025317422) (lf 15033720928)) (node (lf 30239321546759) (lf 62127843434513) (lf 16980549813) (lf 139650862661696)) (node (lf 35737416572945) (lf 123709890928797) (lf 141304359002305) (lf 35737416572945)) (node (lf 139101174472891) (lf 4353927054535982366758) (lf 3342703) (lf 139101174472891))) (node (node (lf 981886983952629915) (lf 15638077637) (lf 508967238281003088) (lf 548904)) (node (lf 1433773) (lf 14698586323) (lf 2056315) (lf 16913031292)) (node (lf 1482805) (lf 69825364418639) (lf 3326211) (lf 1482805)) (node (lf 1564735) (lf 7047258153) (lf 17046683664) (lf 1564735))) (node (node (lf 122058542669978) (lf 5436448837) (lf 1007667) (lf 116560312827956)) (node (lf 12685025453) (lf 6376054807) (lf 563017031416119388) (lf 1925206)) (node (lf 12953510069) (lf 53332690051153) (lf 3309867) (lf 12953510069)) (node (lf 96114251527134608856825886) (lf 1941613) (lf 139648446742556) (lf 96114251527134608856825886)))) (node (node (node (lf 2617434119) (lf 35738154827808) (lf 139104127393965) (lf 12080930868)) (node (lf 29139809902597) (lf 7449862223) (lf 9224480056518695862450) (lf 139650191573046)) (node (lf 12819226767) (lf 68725987057693) (lf 572024230805094462) (lf 16108052592)) (node (lf 68723839311925) (lf 9003074085041039229092) (lf 3211615) (lf 68723839311925))) (node (node (lf 30238650327059) (lf 14295867589) (lf 132507192058063) (lf 15436374118)) (node (lf 88859811120685952352403462) (lf 15101206735) (lf 1040503) (lf 1597526)) (node (lf 132504104607919) (lf 139103053717709) (lf 141304224686305) (lf 132504104607919)) (node (lf 139101174472885) (lf 9076843046387410583718) (lf 10469212176) (lf 139101174472885))) (node (node (lf 51131384602653) (lf 12175328519692063703106) (lf 9445818464107210014928) (lf 15033172008)) (node (lf 1433763) (lf 1744981) (lf 8523833435) (lf 123159530176596)) (node (lf 522446697188851732) (lf 105784551419033653416149022) (lf 3277077) (lf 522446697188851732)) (node (lf 35738356211759) (lf 16175145191) (lf 98966515908636) (lf 35738356211759))) (node (node (lf 53330676293663) (lf 7315497029) (lf 4501537042519412064306) (lf 126455917625396)) (node (lf 15906218149) (lf 52232641372183) (lf 563013732344234044) (lf 125359358771296)) (node (lf 12886393012) (lf 140752589668572) (lf 3162431) (lf 12886393012)) (node (lf 140200686117023) (lf 68727060930637) (lf 98966650126366) (lf 140200686117023)))) (node (node (node (lf 13691617421) (lf 1597507) (lf 1957999) (lf 12886237248)) (node (lf 88255274378863047984037892) (lf 14966972615) (lf 958517) (lf 12885606464)) (node (lf 26941189333009) (lf 105180088500219139439820828) (lf 9445881521099734106334) (lf 17047576702)) (node (lf 33538661785629) (lf 9003074085041038983332) (lf 3309923) (lf 33538661785629))) (node (node (lf 47832446984199) (lf 56630687948871) (lf 132507191861423) (lf 16107462768)) (node (lf 26940786663461) (lf 16174948557) (lf 8523800679) (lf 15302418532)) (node (lf 3691421747) (lf 1826911) (lf 1157564759124345024) (lf 3691421747)) (node (lf 139100905971885) (lf 62129454243941) (lf 1597456) (lf 139100905971885))) (node (node (lf 120958896808090) (lf 1925325) (lf 9445818464106941382832) (lf 1925160)) (node (lf 1053944579064430754) (lf 4280059003001081724948) (lf 16980598971) (lf 15772319828)) (node (lf 1499191) (lf 140202833862863) (lf 3293473) (lf 1499191)) (node (lf 69823350956079) (lf 893035) (lf 13087506460) (lf 69823350956079))) (node (node (lf 10625756950164884652048) (lf 14832738501) (lf 2007251) (lf 138550545711156)) (node (lf 1433647) (lf 794709) (lf 139104127525053) (lf 131956428636256)) (node (lf 12819341499) (lf 1859683) (lf 3293509) (lf 12819341499)) (node (lf 140200551833775) (lf 110016382146554406048989228) (lf 116558836432926) (lf 140200551833775))))) (node (node (node (node (lf 286739) (lf 1581121) (lf 132507057823917) (lf 15771877406)) (node (lf 1351843) (lf 15906480269) (lf 2023603) (lf 116560447045686)) (node (lf 7449600047) (lf 14967070875) (lf 9335178535360133824700) (lf 131956697071716)) (node (lf 35738222026805) (lf 1876069) (lf 3162443) (lf 35738222026805))) (node (node (lf 115460667555987) (lf 1614019) (lf 69826572574767) (lf 704547)) (node (lf 1368103) (lf 8781650092566125265038) (lf 7852433461) (lf 15772155968)) (node (lf 62125695672361) (lf 121510733455517) (lf 9408965512754617893054) (lf 62125695672361)) (node (lf 95509714816837451367415836) (lf 4353927054535982596166) (lf 3211631) (lf 95509714816837451367415836))) (node (node (lf 102815008776339) (lf 126457663250626) (lf 1974385) (lf 12080021544)) (node (lf 385059) (lf 5704933395) (lf 17114783975) (lf 16107044931)) (node (lf 12148170899) (lf 69825364451415) (lf 3252619) (lf 12148170899)) (node (lf 9298023808194401697948) (lf 7047274537) (lf 1925136) (lf 9298023808194401697948))) (node (node (lf 52229017165847) (lf 1925339) (lf 974899) (lf 105565196386356)) (node (lf 7315234853) (lf 1098999269653364932) (lf 2072701) (lf 15301640278)) (node (lf 531454995955236886) (lf 1008928926708908190) (lf 3195179) (lf 531454995955236886)) (node (lf 34638307647519) (lf 1958123) (lf 15771861020) (lf 34638307647519)))) (node (node (node (lf 13020446866) (lf 35738289143856) (lf 139104127590605) (lf 327715)) (node (lf 1351717) (lf 6376005711) (lf 1859795) (lf 15772074038)) (node (lf 12819226791) (lf 68725987057755) (lf 69826975227999) (lf 131956831289446)) (node (lf 68723570860061) (lf 4280113054993776934948) (lf 3178833) (lf 68723570860061))) (node (node (lf 46732801187861) (lf 1613893) (lf 110621361578709332567638062) (lf 15301640227)) (node (lf 56628540153895) (lf 62127843418129) (lf 16443547861) (lf 14227767363)) (node (lf 62126769446953) (lf 139103322218701) (lf 141304358904033) (lf 62126769446953)) (node (lf 139100906021045) (lf 9076870068535266394310) (lf 3252619) (lf 139100906021045))) (node (node (lf 981886983952621714) (lf 1712325) (lf 508967238281003056) (lf 1597480)) (node (lf 1417379) (lf 14295916691) (lf 8523849851) (lf 17046683715)) (node (lf 270245118056103956) (lf 52232641437727) (lf 3350935) (lf 270245118056103956)) (node (lf 35738356244535) (lf 7584161833) (lf 86871887822876) (lf 35738356244535))) (node (node (lf 122058542669966) (lf 6241787981) (lf 811091) (lf 12080300084)) (node (lf 15906250925) (lf 5839052823) (lf 563017031416119356) (lf 16107044950)) (node (lf 1499317) (lf 141302345490653) (lf 3326251) (lf 1499317)) (node (lf 140200686117051) (lf 68727060930661) (lf 10603487262) (lf 140200686117051)))) (node (node (node (lf 4764917767) (lf 12953575601) (lf 8855504637150434525356) (lf 12214255651)) (node (lf 55528894308389) (lf 14966989007) (lf 1024117) (lf 12885450816)) (node (lf 16040452239) (lf 68725718556749) (lf 572024230804963390) (lf 16912449643)) (node (lf 35738221912093) (lf 8707908163813707907236) (lf 3293535) (lf 35738221912093))) (node (node (lf 47832446984211) (lf 15369609413) (lf 132507192058031) (lf 1335403)) (node (lf 127005875364007) (lf 16174948559) (lf 974951) (lf 15033172035)) (node (lf 132504104607917) (lf 121510330736797) (lf 141304224686273) (lf 132504104607917)) (node (lf 106115557073053) (lf 9076870068535266164902) (lf 1335312) (lf 106115557073053))) (node (node (lf 51131384569877) (lf 1695949) (lf 9445818464107210014896) (lf 15301640232)) (node (lf 1532079) (lf 6241820755) (lf 8523833403) (lf 125358553464916)) (node (lf 522450545680875540) (lf 105785658228184424664121374) (lf 3227927) (lf 522450545680875540)) (node (lf 35738356211743) (lf 16175145189) (lf 100066027552796) (lf 35738356211743))) (node (node (lf 35736342732817) (lf 7315628109) (lf 2023669) (lf 12080472116)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 141304224653533) (lf 126458870415456)) (node (lf 4228358203) (lf 1153045214564942032) (lf 3178821) (lf 4228358203)) (node (lf 140200551866551) (lf 68727060930605) (lf 100066161770526) (lf 140200551866551)))) (node (node (node (lf 13825851535) (lf 565315) (lf 69826572574823) (lf 1335363)) (node (lf 125906229502117) (lf 16040714439) (lf 8389566565) (lf 123158187999296)) (node (lf 62125695688745) (lf 123709890978005) (lf 9445881521099734106302) (lf 138554572243056)) (node (lf 68723570810925) (lf 1892455) (lf 3342691) (lf 68723570810925))) (node (node (lf 10256777031044682629126) (lf 56630687883271) (lf 140203773452495) (lf 16912449571)) (node (lf 468400752277372964) (lf 132506252353741) (lf 8523800663) (lf 15436636262)) (node (lf 3959857203) (lf 69825498701915) (lf 1157564758318907584) (lf 3959857203)) (node (lf 139100905971869) (lf 7047274597) (lf 14227767312) (lf 139100905971869))) (node (node (lf 120958896808076) (lf 1695939) (lf 9445818463007429755056) (lf 16107044904)) (node (lf 1417261) (lf 1098999269653364932) (lf 17114816731) (lf 131955623329876)) (node (lf 34638307581975) (lf 123710025097375) (lf 3178789) (lf 34638307581975)) (node (lf 69823350956063) (lf 909419) (lf 116558702215196) (lf 69823350956063))) (node (node (lf 303139) (lf 15906480325) (lf 2007219) (lf 139650057355316)) (node (lf 4228259887) (lf 1794139) (lf 9445872513900345131228) (lf 138553498501216)) (node (lf 12685107379) (lf 6913040483) (lf 3342661) (lf 12685107379)) (node (lf 140200551833759) (lf 110016824881924623630434348) (lf 10603905054) (lf 140200551833759))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9603881d70421 0x1c9e34482fb0d15 0x1ca636982fb0da9 0x1cae17e82f90dc9) (w 0x133c28b47298e52 0x1cbe26081eb0e5b 0x7be0f781f301b9 0x72398c53306f5)) (q (w 0x11e428242818502 0xd1439745058a12 0xe5c23d839c868b 0x7a40548162872f) (w 0x157c2b4809d0196 0x15042a285430a8e 0x7a1cec4c10012 0x107c28a4509822e))) (q (q (w 0x1214245851c8abf 0xd7c1ad82688e67 0xba423e82e08e6b 0xba624582e285c3) (w 0x59239bc4ab09fe 0x1cee01d8739827a 0x1cf625584d909fd 0x1b5a39fc4cf09e1)) (q (w 0x1d0636f86e10806 0x140a3a1c1730c95 0x16223a2c4d90a5a 0x136428147478b66) (w 0x1d2e29983748e93 0x19223a6c3c308a1 0x133c289474f82e2 0x1d4e11a82de8ea3)))) (q (q (q (w 0xb8a3aac4d90a01 0x76428b47578966 0xb7624d82dc8eb3 0x1b8a3adc4b50a29) (w 0x1d7631286dd03de 0x1d7e24e813d02a9 0xdea3b0c23505c1 0x118c0a747638582)) (q (w 0x100c282414f82ae 0x1d9625a851682af 0x9542b685990b15 0x153c2b747678196) (w 0x11c41c7456f8196 0x6fc25685028ed3 0x155e2d785568ed7 0x1db619c84ab05c5))) (q (q (w 0x14122adc54f0ab5 0x7dc06e476f8812 0x1dc6201845483ef 0xde22b6c56d0195) (w 0xccc3b5477386c2 0xc0c13e82688eeb 0x1dde1bc837b053a 0xe9a3bcc47f09fd)) (q (w 0x1df61bf877b883e 0xc543bfc1a109e1 0xcde19b8760862b 0x13923c0c30d09e1) (w 0x36406b83050a36 0x13040ec816281af 0x139611c8398860b 0x169a271c4e30929))))) (q (q (q (q (w 0x10b428dc2550e8e 0x1e1604780be8f07 0x14723c3c1df0425 0x16bc2a2478989b2) (w 0x10623c5c0090ad2 0x1e361c9839901ea 0x1e3e0d781bd01b9 0xe323c8c13d02a1)) (q (w 0x103c1c9479388d2 0x1e5e09e81628f2b 0x70406e47998982 0x60c10241b18362) (w 0x15320c1c06f00d6 0x51c01341c18a9e 0x153e26f84948a9b 0x1e6e1e58097017d))) (q (q (w 0x1e623cec4cf09d9 0xfbc348479983b2 0x3bc22a479f8d1a 0x131439d47a188ba) (w 0x11543d0841a8e77 0x138627080dc8f47 0x223d2c3f709dd 0x13b22a2c5470a8a)) (q (w 0x1e2c065454784ea 0x15a62b480ca8f17 0x3723d3c4690715 0x10441ca41a98352) (w 0x1eae23685168f53 0x15062a185410011 0x13822a1c1f10a3d 0xd8c29344e187d6)))) (q (q (q (w 0x1ebe02182688f5b 0x1ec626281d702d1 0x5823d9c4d90a3d 0x59a0b0c16908ce) (w 0xfbc2764169827a 0x149a3dbc49f0f6b 0x11b427847b983fe 0x9a3dec1530f77)) (q (w 0xb3c3dfc1490082 0x1d6626087588f83 0x54a3e1c04300b9 0x75c3cb47c5805e) (w 0xfdc0cf84ee8f8f 0x35e06b84948f93 0x1d1e12a87470b29 0x6a23e5c12d0429))) (q (q (w 0x3440e541a98366 0xa843d741b3838e 0x8a439a806f00da 0xe6413f8394838f) (w 0xa8611782e08397 0x77c28b47af8716 0x11c41c647cd86a2 0x115a3e8c1550f9f)) (q (w 0x144a3e9c45d04f6 0x110406e47d5883e 0x6d438c81a88faf 0x6ac0db80dc8353) (w 0x1f661bf83a88357 0x1f6e267831909e1 0x17a222c29f0889 0x10ac3b347dd81e6)))))) (q (q (q (q (q (w 0xe0c1d847df8852 0x1f8e1a8872e8fc3 0xdea3f2c47305ed 0x1fa619787e78576) (w 0x19ac33c87350be9 0x1fae15c83788e6b 0x13ba3f6c33106f5 0xfbc1c847ef87de)) (q (w 0x1fce18682e08fe3 0xc343fac4970e7d 0x1fe625a872c8fef 0x14023fdc2f90dd9) (w 0x107c36c47fd8806 0x107c3a847ff8dbe 0x1a2417c86869003 0x7060e080089007))) (q (q (w 0x1c1a402c4c70761 0x1bc2403c3cf079a 0x12fc3e6480985f2 0x7de0fe81f69017) (w 0x7f634d82f90d39 0x1722406c41f089d 0xeaa407c12f025a 0x133c3e6481186fe)) (q (w 0x138428f47cd897e 0x16fc09886de9027 0x205e17c8624902b 0xdd240cc32b05c5) (w 0x6b406e481b867a 0x66c2eb481d8372 0x1204292481f8d26 0x3cc05145238a46)))) (q (q (q (w 0x142615285088a4b 0x91a292c0870a49 0xf9c22142478452 0x8b611683848887) (w 0x2e2169c22b05a5 0x22405d40b98112 0xe161f284168177 0x106a20bc3e50831)) (q (w 0x21c051441987ca 0x28604380a08147 0x1112052c0870149 0xf74200441b87ce) (w 0xffe1ee83fe8803 0x2d21fec3dd07f9 0x88412040b58102 0x90e11082428483))) (q (q (w 0x8ca217c3df085d 0xf7c2184233843e 0x10b61ef842c8863 0x2721c0c3e10701) (w 0x12bc272409d80fe 0x139625487a8888b 0x1ec23d4c4b305c9 0x89c3bb47b18076)) (q (w 0x208626085168eef 0xe723efc3df0fbd 0x152c004439d80fe 0x262a480088a97) (w 0x32a2a4c5650195 0x15ac06545658ace 0x159e2c382548197 0x9522b5c58904a9))))) (q (q (q (q (w 0x163412a45878b16 0x16262cd838084ab 0xe022c5c59f0701 0x16c42ba43818b3a) (w 0x15262d885488aeb 0x15922b3c5b10acd 0x16cc2b545658b66 0x154e2d785528ad7)) (q (w 0x158a2b0c5af0ac1 0x16bc2bc45638b5e 0x16262d785888af3 0x222bdc5a90af5) (w 0x16a406540098b52 0x15762cc855c8197 0x160a2bec5990af9 0x16642c845838b32))) (q (q (w 0x16462cc85968b1b 0x161a2a5c5990a95 0x1b1400745878b32 0x97e12f800e8b2f) (w 0x3a115c22b001d 0x1b0c0074227844e 0x87610e800e8b33 0x3a114c229001d)) (q (w 0x994007425984b2 0x166e327800e84cb 0x3a2cec6bd001d 0x1a64007459f8d62) (w 0x16be366800e8b53 0x3a2d8c6d1001d 0x1ad400745b38d92 0x1a16342800e8c9f)))) (q (q (q (w 0x3a34cc6bf001d 0x19ac00746b18d72 0x16f62de800e8cd7 0x9a2007c5dd001d) (w 0x1884134400d801a 0x18e42cb42698c72 0x8b6046822c8b2f 0x8722ccc6370b31)) (q (w 0x2142c5421d8c3e 0xe0604283808b17 0x166a2c4c0850b11 0x18c42ce459b8c22) (w 0x167e312859e8b3b 0x16ba2d4c61d0b51 0x19142d845af8c82 0x16ce31e85b28b63))) (q (q (w 0x1a122eec6290c9d 0x18d434c46198c32 0x188631686b08c3b 0x16f2327c6150cd5) (w 0x174400745b78b6e 0x16f604b87d0801f 0x123c27a83ed0735 0x12bc17082e5061a)) (q (w 0x1a160eb873a8cd7 0x54234cc0970721 0x8aa358c0970ed2 0xcac35ac2e3059e) (w 0x4fc3c546b98956 0x53c0a980950282 0x1ac625286b08d7b 0x1fba35fc1930429))))))) (q (q (q (q (q (q (w 0xec0b246c38946 0x127c3f746c583ae 0x101415f84548d93 0x1b4607b85028d9b) (w 0x9fc2458769870a 0x1cdc25582e305c2 0x7ac39d47378656 0x1fbe09e81528fa3)) (q (w 0x64c411c1df0421 0xd3c1a48586904b 0x19ec20f86748693 0x6540cd85d4904f) (w 0x1da63b484fe9053 0xd741b8c2b906e1 0x1d5c16782269057 0x12940a8482d85c2))) (q (q (w 0x8bc173482f812e 0x1b0c236882e9063 0x20ce0c282148d87 0x13b22bbc5770465) (w 0x20d624f838d08d2 0x1e2e05580b10f15 0xea241bc4d90a41 0x20e61bf841f015e)) (q (w 0x85241dc0af0fb1 0xf7c227483d825e 0x1fc05f483f87ba 0x168c20048418102) (w 0x107422845a38b0e 0x69c06585729087 0x65e0cb82148197 0xdfc0d3c0af0755)))) (q (q (q (w 0x20e626088388ae7 0x16a2422c2830a05 0x2b40b34847801a 0x212e0fa821a9093) (w 0x1132426c1e50a2d 0x1c5a427c3dd07be 0x21461ee83e309de 0x692429c4cf0d91)) (q (w 0xf8c27641a58ae2 0x3fc08085148ae3 0x215e296875490ab 0x216628a841d08b5) (w 0xe4242dc5311095 0x78c0b1485d8026 0x7042bf485f8286 0x15fe10f80130466))) (q (q (w 0xeaa430c1ff106d 0x3fc0b1486388e2 0x15c61ee857081ff 0xfe413687a709d9) (w 0x219600b83aa84db 0x1264433c37f0719 0x219600a886490d3 0xe2a435c43308b9)) (q (w 0x26442e486d86fe 0xf8c1ef851290bb 0x21c6219852290df 0x2192439c4b30dc1) (w 0x2042432c4b706fe 0x74c1084811896e 0x21de3d384ee90eb 0x167243cc0110181))))) (q (q (q (q (w 0x12dc3ec487b801a 0x21ce256887290fb 0x31243fc0a70185 0x19040d44881811e) (w 0x21c11341a9836a 0x211e35388469107 0x1452442c08f0721 0x9f419d488789ae)) (q (w 0x10e43c4427d85ca 0x222620587548677 0x1d220dec4ad037a 0x5aa3a4c4ad0a52) (w 0x16b4216488b814e 0x223e26884f0911b 0x15b243ac18910e9 0x84a448c11b0246))) (q (q (w 0x12ec41d489383ba 0x225e29481bc912b 0x2266376800d0bb9 0x145c28c84bd0859) (w 0x6f40fb85208a33 0x14620dec4d90a52 0x1d9c2d381d309ae 0x11b43ac45198ad6)) (q (w 0x7bc409489b82ca 0x204e2988137026a 0xf0441d82930755 0x20ee05784c306fe) (w 0x140226ec4dd0a01 0x227606e878f0816 0xd0e1a1833f0b0d 0x227e38e800d0b61)))) (q (q (q (w 0x69a450c4c10a29 0x4d406e41a78986 0x342d948a3826e 0x130444d48a58e2a) (w 0x229e26884ec9137 0x2e244dc1d91135 0x22a61da83af0226 0x84a116c3e90459)) (q (w 0x2bc05f48ab83ae 0x22be21c87a2915b 0x22c620483350e79 0x902459c49302b5) (w 0xa341d348b58032 0xf541d748b78522 0x65427748b98866 0x22f611c80a29177))) (q (q (w 0x194445fc2f90ca5 0x230e0ec82109183 0xd7c462c2b506f1 0x1ac08a801e918f) (w 0x1ae130835b00da 0x91a08ac4bd1001 0xbe43284801853a 0x232e26487b29193)) (q (w 0x13fa466c33d0ec9 0xcac17048cf8a6a 0x234e20184fe91a3 0x21da46ac3ef10ed) (w 0x10cc4094877893e 0x101422f4813898e 0x236617d865291af 0x65446a48db8caa)))))) (q (q (q (q (q (w 0xf2432f48d5894a 0x14b43d948dd8cae 0x2386158845291bf 0x198a471c0b30fb1) (w 0xf0c40648e58e7e 0x23a626b851691cf 0x23ae203809f0729 0x1cb2476c3830729)) (q (w 0x22f417048ef897e 0x6ec19c8744917b 0x1f5625e87d491e3 0x1d6a479c23905bd) (w 0xb041bc475b899e 0x204041816291eb 0x4f425d816491ef 0x1b0e0ca86c291f3))) (q (q (w 0xe2a47dc43b0a45 0x89410f84990792 0x1abc17c86b291fb 0x23f61f788fc91ff) (w 0x1aca480c2f90d5d 0xeba481c6b705f6 0x131c21f83af848a 0x241e1e6838e920b)) (q (w 0x147626384330a39 0x1e1a484c2a906e5 0xd74291490b80e6 0x872487c439121b) (w 0x244e15c8911801a 0xb9248ac19302a5 0xcac35742e58472 0x245e24b849b0d96)))) (q (q (q (w 0x24661bc829b00dd 0x89410f8097120d 0x12bc172421f893a 0xe4c07a80a085cb) (w 0x19ae11c866a920f 0x193248dc1bb0a09 0x140a10fc6bb043e 0xafc489491d8376)) (q (w 0x247e1b085229227 0x10e4490c3650a45 0x12ac19c85069247 0x13640dc8500924b) (w 0x2062493c4110952 0x9f417149298956 0x24ae096821284fb 0x1d62489c6c11225))) (q (q (w 0x24be367892d899e 0x24c6154830d06e5 0x1d60eb80750425 0xe4a274c4e90715) (w 0x128c0a949338472 0x12a44694935827a 0x24de245850291a7 0xdca49cc32d05c5)) (q (w 0x107c3ad493b8576 0x24fe11c82e0927b 0x14bc34b892f0d95 0xdec19e853b0a6a) (w 0x24be160868306e6 0x8524a0c2cf05c5 0x100c26e494380ee 0x17ec01d82f689bb))))) (q (q (q (q (w 0x88c110835f0d66 0x1b044884223867a 0x244619488fe8bf7 0x244c2fd822306f1) (w 0x17ee18188f48447 0x88e2fd84bb0445 0x14ec341892f1222 0x244e085845a8bf7)) (q (w 0x66c2ed832d11fd 0x1b2c36784cf09e2 0xc3411185350a5e 0x17ec34b8911122e) (w 0x105a111c92f0d06 0xb3c17245db81f2 0x87435989010bf7 0x1a0e1af8372843b))) (q (q (w 0x187c47e86b90d95 0x88c10e86bb0d8e 0x12a43fe422391fe 0x1aee0ec820e8d2f) (w 0x148a365c4ab11e1 0x94a367c2970532 0xd741bc47fd848a 0x1e960cc87a491e3)) (q (w 0x114247ec1d902c9 0x6540a848ff825e 0x117c14c84569203 0x20860f588208533) (w 0xe4a111c2231205 0x241c1cc4903891e 0xdca488c47d091e 0xfb422949178582)))) (q (q (q (w 0x8843bd492f8a0e 0x14d40ab477b844a 0x100c29484fe928b 0x87a4a3c4a909b2) (w 0x5bc334421d843a 0x1afa10ec223043a 0xcf41b9421f825a 0x209603888249293)) (q (w 0x28219dc35d0675 0x11401340f381e6 0x1ee24a6c2d11297 0xae445747b98992) (w 0x167a457c52f04ae 0x91a4a7c6dd001a 0x952123c253053e 0xeda14fc2770602))) (q (q (w 0x1d9a4a8c433098e 0x7024a9c1e303d2 0x15324aac02b0062 0x7dc4654957859e) (w 0xc5626783149197 0x2723a9c3290ea5 0x152c2b0803d1092 0x110a04ec56d0ad2)) (q (w 0x90a08bc117054a 0x20c480428d851a 0x842152c4a300fe 0x21022b0c19b00e2) (w 0xb0422c4841825e 0x1f8605b87e09203 0x256604180810609 0x1392420c3cf1081)))))))) (q (q (q (q (q (q (q (w 0x131c3d9409f813e 0xf1c06044e58866 0x141a4adc07f0102 0x1f524aec3ed030a) (w 0xd04289495f867a 0x21c43194341899e 0x18ec4ad83610a5e 0x210432181cd0bde)) (q (w 0x183c4ac88f70f62 0x5bc30b84bb0102 0xea22f7c2fb0c56 0x17bc3134633878e) (w 0x17bc0b9861a8bdf 0xe341fc82328bdf 0x21403f8003071e 0x190e2f786130946))) (q (q (w 0x15ec32183cd0c1d 0x6840aa80330aaa 0x1fc00380030106 0x5442f786130946) (w 0x1fc04182e50c5e 0x188c2f786130946 0x184c25184750586 0x21604180850bde)) (q (w 0xa962f782a50c25 0x23dc0b3803b03d9 0x5c42a886170aea 0xc04180810066) (w 0x186c06480c7000e 0xa940aa81510342 0x1fc0418085099e 0xbe42f786130946)))) (q (q (q (w 0xa1c07c83848007 0x2060c28150800f 0x2062042c2fb0c55 0x31e255832b126e) (w 0x31a064c29706f5 0xbec3158151030a 0xc31f807f0106 0x184c24e82f90c46)) (q (w 0x2104307407f8bde 0x14e429a861b0c76 0x21403f80030c7e 0x1fe26587e08007) (w 0x20e26481f111bd 0xe31384b90005 0x117a042c3bf1021 0xe02063c409057e))) (q (q (w 0x8942c441ed844a 0x896112858a854b 0x249a161c2870bb5 0x14a427243818a5a) (w 0x1556297882a89cb 0x21922bac3bf10f9 0x12bc479457b877e 0x137625484dc8b13)) (q (w 0xa7a2c5c4bd0ef5 0xf1441c429f87ba 0xef61de877c8bb7 0x1a622f7c4c50d89) (w 0xefc434460f894a 0x185e13188ae8c27 0x168a18ac4a30629 0x13240de45a387ba))))) (q (q (q (q (w 0x16f625285bc837b 0x9b230dc4ad1139 0x120c1db426d893e 0xf0444a43b38766) (w 0xef625e83bc876f 0x1fba1a0c4bf0681 0x9bc1364623893a 0xf1c1e6870284db)) (q (w 0x18ae04b875e8c4f 0xdfc04b84a5071d 0x18ee00688828c5f 0x12ac19c82e90ed5) (w 0x190e1df862e8c7f 0x302003c00700bd 0x1a6604b80af0782 0x1e2204dc09b02a9))) (q (q (w 0x2bc0b346c58a56 0x1dee26488608ed7 0x1a2c37b83b70ca9 0x1f86382887a8efb) (w 0x14ec160832d06f5 0x20461e686628fdf 0x15ae2b5859506ad 0x165601b814502cd)) (q (w 0x1a5240cc1050861 0x1a22415c4b50976 0x1b2241cc4b90976 0xbec37847938f26) (w 0xee41f387d69083 0x3241ba47d7898e 0x218619985068193 0x219615a835d06ed)))) (q (q (q (w 0x20d42de82db0c1d 0x16f604b83cd07de 0x5940b18015007d 0x13541a3851290d3) (w 0xd1c1a6876690f7 0x14ac3bd487d8006 0x1f7e00187de9107 0x1e2a35ec0030d79)) (q (w 0xc2a0478b8006 0x2600180088a83 0x15120e0c0030381 0xc2a545458006) (w 0x15b6001856c8a97 0x15a22b7c0030add 0xc2a445698006 0x159600185648a93))) (q (q (w 0x1d9a28cc0030a31 0xc44847678006 0x32e00180ca9123 0x254a2bfc0030afd) (w 0xc4aa48958006 0xe001809c913b 0x1eaa04ec30306cd 0x25c329446788ce)) (q (w 0x9d41ff47ab8dce 0x12941bf862f071a 0x3431043ff812e 0x70412a462f8df6) (w 0x2cc0f48796915f 0x23de04b81548167 0x17a3bcc48d0ef1 0xc7207cc0f901ee)))))) (q (q (q (q (q (w 0x1132493c5670b26 0x24de2128513051e 0x1ef24a9c1010859 0x226218cc319005e) (w 0xf3432e47bd85f2 0xf9c160845492ab 0x12a4280495987ca 0x18ba4adc3e507d6)) (q (w 0xf4c499496185fa 0x24ce1f483e5095e 0xec24aac9550e0a 0x25c062496387a2) (w 0x1fee3fd86dc92cb 0xf941f584ad0a01 0x259e17c86dc8a03 0x30a4b4c0af02c5))) (q (q (w 0x4f44b4496b815e 0x133c2af4969896e 0x1f7e1a587de8abf 0x99c12e826312c1) (w 0x22b4347496d8dba 0xf5c4ac896c915b 0xf941eb839292db 0x8644b6823907d2)) (q (w 0xf5c4ac896092db 0x2566133826304ba 0x1b744ac853b12c1 0x98c12e896d095e) (w 0xcf41bc495984ce 0x258622885130552 0x22544b6c1710d1d 0xfd41fb82ab067e)))) (q (q (q (w 0x157c40684510a26 0x1b041ed841f099e 0xe6a155c4b7078a 0xfa41f2833f8472) (w 0x1324456439b895e 0xf141f383eb0a3e 0x256c0da80a08abf 0x258438a48ad81a6)) (q (w 0x18ba4adc719099e 0x22b438c895b0556 0x23c2af871d083e 0x46425b87fb0736) (w 0x85c133826304ba 0x1c144ac8715078a 0x1d9a10cc2190cba 0x2bc4b6425d87ee))) (q (q (w 0xf0408c8097017e 0x19e210cc2190cba 0x1b7210cc21902e6 0x131c28f42ab8656) (w 0x1c6449285e68737 0x3640d485008abf 0x2841ca41a98e32 0x25661658474915b)) (q (w 0x1c1246fc4c711bd 0x1b74499895512ca 0x19e432e86ed05f2 0x864386811902e6) (w 0x36406981388433 0xec44d42198432 0xfac25584fe9137 0x119c0b1493387ca))))) (q (q (q (q (w 0x64c0ca855e92ab 0x157e1f283eb030a 0xe3217ac2f502c1 0x15ba072c0e501d2) (w 0xc12074c1870322 0x218e25e80af10c6 0x256e268831109d9 0x181a4b0c3610a4d)) (q (w 0x13241b0868f03ae 0xfac0e6851f0a46 0xbd44aa496d87ce 0x2bc0ec84bd10c6) (w 0x16b62b785ac85eb 0x108c3b34955885e 0x25be26784ee8847 0x150a4b8c22f0fe5))) (q (q (w 0x150e1f383eb0992 0x58a4b9c13f02a1 0x15242d049758286 0x2c411f808492ef) (w 0x25e60e98886810b 0xfac25681bf10c1 0x11243ad486187ca 0x25ee0a284748893)) (q (w 0x25f62b480ad0a89 0x25824bfc12f041d 0xcac499496183fe 0xf9c1f589609267) (w 0x14cc2a149618992 0x664095820e8a87 0x13b4137844c8257 0x74c2b6426f87ea)))) (q (q (q (w 0x1dc108498183ba 0x14d428081850b8e 0x14e40d445018e2a 0xbe415541a98e32) (w 0xfac10781850a0e 0x4bc32e42ab87ca 0x1a9c38c84ad0556 0xd4444d42ab8352)) (q (w 0x1a3c0ec82aa86a3 0x14040d486a702de 0x1a3c0ec88610bce 0x6a4353871902de) (w 0x36400f41a98dda 0x142c06c818304c6 0x24b43f18607067a 0x6a4353816f0d1e))) (q (q (w 0x5aa06cc1730dda 0x524097818390fe 0x254048878a8353 0x1b041ed80c50186) (w 0x6a4265870d04c7 0x1a9c09786790042 0x116a0d4c65d0b2e 0xf941f385350582)) (q (w 0x74c0d442ab8432 0x1c641558715039a 0x6a635386fb01b2 0x6a4107855f12cd) (w 0x19741558715025e 0x1bec06c86790d4e 0x1bec06c81750e32 0x132c0b541a98dda))))))) (q (q (q (q (q (q (w 0x98c053870d0557 0x83c0e681d30186 0x140609685c684c7 0x165c010814904c6) (w 0x197406c8679032a 0x8637d81a90d4e 0x54029889d124d 0x84414a8301053e)) (q (w 0x24b431181650a2a 0x1a3c09e81d90f32 0x13bc39f82770042 0x1a9c0d484cf032a) (w 0x127425a86c107b6 0x8637d80d90cf2 0x6a629c89330ff5 0x98e29c83331235))) (q (q (w 0x1c1417c893f0db9 0x54432e830d012e 0x4f424e84cf09e2 0x36433c81a90e32) (w 0x17a14fc1710d1e 0xa0619682e10502 0x6842f3896701a6 0x6a438c829f030a)) (q (w 0x8437680d90cf2 0x24cc4b340218df6 0x29c28080c281b3 0x14ac06c41a98cba) (w 0x1f5c12583b081b3 0x171c096896b0e1a 0x36c31c83e701a6 0x25ac386424b87d2)))) (q (q (q (w 0x92c2e384c7025a 0x197434786a70352 0x5cc010871d02de 0x19e03382108353) (w 0x7340fa873b0c0d 0x13c2fd87048497 0xdbc38a805d0d86 0x1b74293852f0bce)) (q (w 0xbe40e6896d00e2 0xfac280820f042a 0x181c13380db07ce 0x1c640e2865d032a) (w 0x34c264896101b2 0x5d433c86a701b6 0x6a4010871d0df6 0x2bc01d8166809f))) (q (q (w 0xe6c1b0870d0c0e 0xf9c1f5824b0a46 0x1a3c09e85330972 0x19e4027865d0a86) (w 0x8438e86fb0352 0xf9c48040218dda 0xeec37d821907ca 0xf3c32e404f8042)) (q (w 0xbec010804f0e2a 0x13e23483a88043 0x1512069c41f0faa 0x41c1d440d9807a) (w 0x8437640db8206 0x40e09d888a8043 0x83c3cb80bd02a1 0x21a400485588353))))) (q (q (q (q (w 0x86603d892a838b 0x15b2125c0310a89 0x1142133c5870126 0x220a147c295051e) (w 0xc44447429f86c2 0xfec27743db8936 0xf9e25c887a87cb 0x1ec21f4c4d309dd)) (q (w 0x64c0a743eb815e 0x6641f24501812e 0x150e29a876287cb 0x157e1ea82c104a5) (w 0x165e20183d708bd 0xfa22e3c16f0d15 0x4bc41f45e78312 0x8f405587668c0f))) (q (q (w 0x197600880c48c73 0x11d233cc16f0d25 0x2542347c3e307c2 0x135c42646a787aa) (w 0x1b7607180c48d83 0xe72376c1e311d1 0xe7604b813d0122 0x1bee26b81770a2d)) (q (w 0x11d2382c58703d9 0x13240b541ed83da 0x1ab40b886948e1b 0x1c660b8868a8e2b) (w 0x15a238ec18d12e5 0x65a3c5c1d103b6 0x5e423a41978246 0x11b4276417982c6)))) (q (q (q (w 0x14ac29486fc8ff7 0x21361998762907f 0x218629a85370d3d 0x1a7a43dc5390e01) (w 0x1ab243fc52d0a56 0x53a43dc87f10f6 0xe6a43fc091033a 0x10cc4b148838866)) (q (w 0xeb2445c4c70706 0x107c0f6488f815e 0xf441c941ed8a1a 0x226e20880a08a1b) (w 0x84244ec12f08a5 0x143202bc05700a6 0x840f7450d8706 0x37601080dc83df))) (q (q (w 0x6c23bbc0210eed 0x843c641b18042 0x6ae01081aa8f1b 0x1e8a0e3c021038d) (w 0x840fb47a38042 0x2076010881c83ef 0x323c7c0210f1d 0x840de400d8042)) (q (w 0x186e010861a837b 0x204a451c0211145 0x8446548138042 0x86010863a9197) (w 0x18d20bcc14302f1 0x18c4322863d1116 0x46405f463b8112 0x171c33848e9811e)))))) (q (q (q (q (q (w 0x24ce0ea856c9203 0x15aa0d2c5490349 0x15ae44a876703c2 0xe124a8c46d09dd) (w 0x1d24283828701f2 0x6fc26c84ad00be 0x14cc29886fc81f3 0x2586006864e850f)) (q (w 0x166a203c4070729 0x80447d4963801a 0x1e8a4b6c78f12cf 0x6442b649738866) (w 0x66c2e94983830e 0x45e08b806e930b 0x1d224c3c41d0a45 0xd9a4b6c52912da))) (q (q (w 0xd9e41b87b30546 0x26261b183650c5d 0x262e295852f0e3d 0x136437e883f11a5) (w 0x263e2138514931b 0x264628a8953041d 0x83a1b8c53506e1 0x109c227499390aa)) (q (w 0x106e20d83b0932b 0x1aa4cbc35f06e1 0x14d4469406b8092 0x1e9e3d387b49333) (w 0x1da427f827b06f5 0x1ed642a899484f7 0x21f212ec3f504b9 0xcc4006499b87f6)))) (q (q (q (w 0xa44227499d8646 0x131c362499f88a6 0x8dc1cb49a1887e 0x7744c94397880a) (w 0xc5c18887669327 0x25de4bb83fc9347 0x5aa4d2c55d0ad9 0xafc1bd41fb83f6)) (q (w 0x16e021805a934f 0x8fe11f823d115d 0x23f2457c2b108a1 0x73c49948fd827a) (w 0x110410087b29267 0x61402f4201898e 0x6c60d885029353 0x129e09e84a711ed))) (q (q (w 0xe321cec0950739 0xe040f749ab812e 0x147c15188368703 0x21fc35e49ad89b2) (w 0x26c621a83b2935f 0x1d544d9c40b03dd 0x10d422e49b589ca 0xe4c44d8398936f)) (q (w 0x26cc22b43998952 0x226e409843309ca 0x228c11b82990041 0xa661ca839309b6) (w 0x26ce32a83cd0de9 0xa6246ec80711b9 0x12a434b84dd0912 0x204438542998806))))) (q (q (q (q (w 0x198c1e787209023 0x18441e7863a9373 0x237e22088de8c77 0x26ee37e83c90de9) (w 0x1c3e32c83cf0e1d 0x237a44dc3d51135 0x237e40e81b903de 0x1f5214cc3d70531)) (q (w 0xb042cb47d588d2 0x1bf414c86f48b2f 0x24661af8918937b 0x26c24dfc4dd1145) (w 0x8dc3ca49b1848a 0x26de15b89b68f2b 0xeba4e0c1f901b9 0xf0443343af886a))) (q (q (w 0x270e21e845490cf 0x1eca476c3d111d9 0x152c4c144438886 0x1dee4c4877a938b) (w 0x22b24c0c5871301 0x110a4c4c4ff0912 0x2dc0fd4443935a 0x1fe220807e816f)) (q (w 0x1ee20fdc4210845 0x54208bc1ff022e 0x132c05b44238122 0x9418482d2816f) (w 0xb4e1eb8396804b 0xcea184c3d51361 0x14d4063433b8a56 0xe5e2628594818f)))) (q (q (q (w 0x1e72220c4b50ea1 0x14d44264595892e 0x181e1e786068f3b 0x165a3dcc4c111f9) (w 0xf541d745978a6a 0x26e252809a875f 0x223a426c3c712d5 0x128c3e4488f8986)) (q (w 0x1fc624f87f08f93 0x1dea45dc4a31175 0x128c18c477b853e 0x2ce26080b28633) (w 0x8fa12ec3dd04b9 0x12f4069423f8442 0x7ee1ef81fa81a7 0x7b21ffc3c107fd))) (q (q (w 0x88431c41ed8a1e 0xe26280028443 0x94a18cc1a10631 0x186a11dc22f0476) (w 0x7344b441f983f2 0x1204246816a8a1f 0x8040fc84e48c37 0x1d52100c52909b2)) (q (w 0x16b42184639908a 0x16b6021806c8863 0xc244db81090171 0xd74462484587aa) (w 0xd741ac896091fb 0x195c1df865892d7 0xf1c37b46598c4e 0xf1c32f49b18caa))))))))) (q (q (q (q (q (q (q (q (w 0xf3c37e49c78786 0x7402f49c98caa 0xdd24e5c1bf0666 0x1a0a4e6c32106b6) (w 0x3c44564683856a 0x18024e7c38311da 0xefc31a42018402 0x10cc40249d18c62)) (q (w 0x2016044808d0c8a 0x274e31e83c90c61 0x275633d83c30ce9 0x1d9a4ebc3591149) (w 0x136c3b449d987ce 0xf4c11c839893b7 0x8d442343998706 0x277e0f889ac93bb))) (q (q (w 0x1cf248dc3391235 0x1b4625584d90da2 0x1c02449c11b1125 0x253a4f0c5350a52) (w 0x11124f1c321065e 0x3724f2c38307a6 0xccc2ef49e78216 0x6742b649e98656)) (q (w 0x83449749eb8316 0x4fc0a9492f830a 0x23de25288f693db 0x6c625583390361) (w 0xca4f7c1cd0e75 0x150610e85410aa2 0x27c60f480a90f2d 0x16e22bec57d0465)))) (q (q (q (w 0x21224f9c12f0266 0xbcc0f6403d807a 0x135c44381650a2e 0xf41ce854b03c6) (w 0xcac3b141ed827a 0x1f3c41742f38a6a 0x1bd41f684d7812e 0x1ac23e7c8d309fe)) (q (w 0x1bd2424c4ab1062 0x26ae1f684031356 0x26cc4fac2a10d61 0x22324fbc6550dea) (w 0xb42a5488d8ade 0x40c3cd49f98052 0x27e44f5479b905e 0x23b625488ec93d7))) (q (q (w 0x277a4fcc13d105d 0x240c17249df8992 0x12ac201823907ae 0x26e016809a9207) (w 0x15fe0a781410afd 0x12ac19282cd05bd 0x26d646f89b485bf 0x1daa4fdc29708b5)) (q (w 0xf444e749fd827a 0x183a4ffc403139f 0xb3424a48319062 0x2806045808d04d2) (w 0x8b40e1817f0929 0xc9416689470da2 0x136425584e506ce 0x102c076845a82ff))))) (q (q (q (q (w 0x140c0d8817e8387 0xd9c3d983250876 0x70a0bfc4d90956 0x34410141b1852e) (w 0xce448e40d1819a 0x122c3e741c38956 0x183a101c4ab1092 0xfb4418422d845e)) (q (w 0x61428185050916 0x1c62101c4ab0406 0x27aa14bc151027a 0x4f44f8875f007a) (w 0x1adc14b8367897e 0x5c4345849d0df2 0x1a2a24ac655012e 0xf5c4c447cf8f22))) (q (q (w 0x116a48ec1b90806 0xcd4317843d056e 0x143c37b443d864a 0x228c21e891c928f) (w 0x18b425581ad103a 0x111c31689bd0806 0x12ac17341ad870e 0xdc4151845a887b)) (q (w 0x7dc0bf43718572 0x22c431684c90ef6 0x25c36887cf02ff 0x6c43c446d18ce2) (w 0x6c621c84c91196 0x1a1649186850c01 0x1bda3bdc3590a39 0x11c41bf85ef0402)))) (q (q (q (w 0x12ac173822f0716 0x232c34584990c5a 0xfb431688970876 0xdfc3d742018e7a) (w 0xa7408787d70dee 0xb3439987b30c5e 0xfb41008485091e 0x6bc45884990e7a)) (q (w 0x18b444b878f0876 0x1bdc1f58600821f 0x115408583d51246 0x13f431782b708b6) (w 0x232c345810f064a 0x22c4316878f0876 0x22cc3d4410f912e 0xe2c1c6822f011e))) (q (q (w 0x211437b420186fe 0x1d541f684990402 0x225c21c88cb0956 0x18bc37a89b30c5a) (w 0x43c4588749064a 0x26cc32a81730d3e 0x6d44de410f8dea 0x8061c3862d088e)) (q (w 0x170a14ec36512cd 0x7d449143eb825a 0x5fc0d888888e93 0x18ba0bfc62d0956) (w 0xb7a3d7c325066a 0x1cf4207862f0472 0xb9216fc7010f5e 0xe0416f89ad090a)))))) (q (q (q (q (q (w 0xb7e34f87010c5a 0x61433884a50da1 0xe0625584d90a06 0xde2207c2690455) (w 0x1b4615c84a586be 0x20ba3e7c35d1341 0xfb442b81850afe 0x214321838d04ea)) (q (w 0x127417c837f012e 0x211608786708faf 0x2226491829d1381 0x21143ebc7d70ded) (w 0x195431684ab1136 0x7e244dc9b30dea 0x7e626c8923053a 0x126443380bd0ae9))) (q (q (w 0xa7619c86b4817b 0x1bdc08c83d5136d 0x15d60ec82f50426 0x18b4451c4ab0d69) (w 0xce424a85e29167 0x19540b986710406 0x1c0437a84991366 0x1a2a44dc2fb1136)) (q (w 0x178c0bf819313f2 0x21141c083390f5e 0x1a7c37a8655021e 0x15d411a862e821f) (w 0x1d5c34582e1059a 0x1954101867102de 0xfac35f417f8dea 0x80c0b786708407)))) (q (q (q (w 0x1ebc2f185750d16 0x1c0432a817f0672 0x1bd424c89b3021e 0x43e17d889b0d3e) (w 0x178c0bfc0770b85 0x43c45982038672 0x43e17d889b0d3e 0xbec08782010359)) (q (w 0x7e43928600835b 0x18b40d8868b030a 0x27fc4a3868483f3 0x6c434581f90ce2) (w 0x1d5419c87af0bc6 0x100c22384ab131a 0x1a7c32a862d021e 0x10f20d8c2fb035a))) (q (q (w 0x43c469848b0472 0x8060bf821483f3 0x10f62f1838187d6 0x11561dd82b708a9) (w 0x6140fc83390879 0xbec0d6869f0caa 0x26c421a845483f3 0x178c0c98380887b)) (q (w 0x7640b5868a8703 0x5fc109416b839a 0x2fc053816b08ab 0x19c40ad808f07d6) (w 0x1ebc2f1843d0702 0x55c240848d0672 0x6c438081f90d2e 0xbec32a81ad0d3e))))) (q (q (q (q (w 0x43e255810f0806 0x55e473841f0179 0x261a0b5c4ab1061 0x4c422941ad86ca) (w 0x34a0fcc2b10363 0x1f5c33840d3815e 0x195431681b511be 0x1ecc24282e68563)) (q (w 0x9fc1f6844f083a 0x136425587690e7a 0x1df213fc6fd025e 0x13242638601035a) (w 0x1ebc2f189ad00e2 0x83c0e6827f0672 0xac434f812f042a 0x272432a84ab0dea))) (q (q (w 0x61408782fb0dfa 0xbec380893f035b 0xb7c09788330406 0x1bf432a8701035a) (w 0xa5a0d6c10f05f6 0x122c4794203812e 0x12ac47383ed09fe 0xa5e05089e484ff)) (q (w 0x9fc158c1310b85 0x80c37a82970dee 0x6e40da8671093a 0x43c37e8185035a) (w 0x702173c2fb0caa 0x2fc014802d0162 0x9542d1809110fe 0x239c1f3845104e2)))) (q (q (q (w 0xf4c4564271883e 0x9c21c0c4ab0706 0xa2c1c086f70562 0x1bd417387af09fa) (w 0x178c338849d0406 0x139c0dd81b9036a 0x272432a86f90d6e 0x61408782fb0dfa)) (q (w 0x12143cd41b5835a 0x7340b786711092 0x1bd435d820f0d16 0x272449f8655025e) (w 0x6d434f81ad030a 0x6b617d810f0dfa 0x1a7c09781850401 0xce42f186550dfa))) (q (q (w 0x43c17d81b5035a 0x18044f789ac835b 0x277c42584c70d16 0x64c433869f0dee) (w 0xe1426b809701de 0x18020dac3ed0dea 0x1c420e81cd1242 0x64c35f844f041e)) (q (w 0x12740da82df025e 0x43c37e89c90caa 0x1ebc3aa828307da 0x136428183390bc6) (w 0xbec0d684ab0e02 0x19c40b9869e836b 0x26b4243815a8403 0x4bc0bf8213039a))))))) (q (q (q (q (q (q (w 0x19541c280f50402 0x1d54141810f0dfa 0x140c19c85e30f5e 0x19c40d684ab09b2) (w 0x1c430040f585f6 0x1e240e683650426 0x213437b84c70736 0x113c20e88cb0d16)) (q (w 0x104409784d90c5a 0x19540da80f505be 0xfb408786fd1392 0xce42f187af0eaa) (w 0x12ac38084d90a06 0x19c207ac2fb035a 0x122c0b581b582e6 0x12ac282850307da))) (q (q (w 0x272437a81ad0caa 0x2762101c10f05f6 0x20bc1f8844b027e 0xb7e093811f09ae) (w 0x259416f83670e31 0x1a7c37c86b7012e 0x1ebc0da828b0932 0x272432a86f50406)) (q (w 0x1a7c07a810f0dfa 0x73410d420385f6 0x107c13f85150232 0x104426682970dee) (w 0x12e425585050a06 0x6b408782fb0dfa 0x143c345427f81ea 0x9c408c81710436)))) (q (q (q (w 0x1ebc14583990dee 0x1adc273814d04fe 0x1bf44e486550df2 0x3d40d6810f05f6) (w 0x1a7c1018201070e 0x9fc37a420185f6 0xfb4338848b02d6 0xce448d863f0386)) (q (w 0x195434f82010bc6 0x5ae08782fb1392 0x5ac0e1c12f12c9 0xbec4e486550dfa) (w 0x76422a4201821e 0x195437e8203825e 0x19c42e3863f0bc6 0x5ac07a86f50402))) (q (q (w 0x1bda100c2fb021e 0xfb420888e7052e 0x1bf40b5812f01ea 0xbec0a682010caa) (w 0x9c437b427f821e 0x14143d7828b0732 0x1adc273814d04fe 0x3d40d689c90df2)) (q (w 0x43c37e816b025e 0x8041c382fb0caa 0x80e10185c68403 0x19c214bc88102b5) (w 0x5ac07a82010406 0xbec32a810f0dfa 0x141413f867081eb 0x3d42f183390c7e))))) (q (q (q (q (w 0x1db207ac1ad05f6 0xce400389250916 0xce407c410f8376 0x20bc2bf86b081f3) (w 0x1c492416b812e 0x181c38941ad8672 0x144c083842c8403 0x9fe40782148407)) (q (w 0x15602a80530c45 0x36214ec4ab0539 0xbc41d34037806e 0xbd44f040d988de) (w 0x3d432a868b05bf 0x218432c82fb0dee 0xb9e17982fb01ea 0x26c434582df10c1))) (q (q (w 0xbec37b80f50caa 0x233c245858885bf 0xb9c19584ab0806 0x10ac28a42df85be) (w 0x1684266854903ba 0x6442f183ff124a 0x5ac0c28193030e 0x2144d5886704ea)) (q (w 0x139c1bf80970c86 0xbec37c844705f2 0x1bd2173c4b9093a 0x195433882e71206) (w 0xbec07a886113c2 0xbec37b89b102de 0x88216fc2f305be 0x14ac13d42e792f2)))) (q (q (q (w 0x9ee19584ab09b2 0x195419586111145 0x5dc0b542f185f6 0x5b41108671110e) (w 0x1f641f383f307e2 0x107c0ab83bd0efa 0x1be417c869f10f6 0xbec07a80850dfa)) (q (w 0xbc416f89c70972 0x27dc4ae886682db 0x1bd424c84ab012e 0x5bc426868a86cf) (w 0x4bc1b383818ce2 0x14fc26c82f10dfa 0xbec37a816d040e 0x5aa1b3c0f505be))) (q (q (w 0x190c0c9886704ea 0xce42f18381012e 0x2140b6812f06ce 0x271c17c86f50932) (w 0xbec17882df0dfa 0xd343ea88b682db 0x107c25c827108a2 0x21ec0b986710562)) (q (w 0x1be435b84e70d3e 0x5fc35f427185f6 0x1e140ad42758ce2 0x171c3d480af0926) (w 0x178c138812f04ea 0x8e449f833909f2 0x271c255816d070e 0xb7c37e80f505e2)))))) (q (q (q (q (q (w 0x14e439b416d85f6 0x5ac33342718d52 0x8840b7888702ee 0x176c3ec83e70d02) (w 0xfcc1f88085077a 0x1a94350841f02ae 0x9c439b853910f6 0x271c17d84b905f2)) (q (w 0xb7c39b816c82ef 0x19ec150864284e3 0x1c8417a869102de 0x5dc19589c70e0e) (w 0xfcc1f882e684eb 0x239c1de87d907ce 0x4bc25c867f104e 0x191435a42a18402))) (q (q (w 0x1f641f382208563 0xac420f83bd03a6 0xfc42838185041e 0x8bc43683ed07e6) (w 0x12ac3ab88d10916 0xa84097852b0656 0x12e424c820112ca 0x5b429582df138e)) (q (w 0x1ad2100c2f1025e 0x14ac13a82010c62 0xbc4255817704e2 0x5de16f816d0656) (w 0x5b4100c32b127d 0x18d435c416d82ee 0x5b617d816d0dee 0x1b1a0bbc1ad0bc5)))) (q (q (q (w 0xd744eb41ad8b16 0x9c608c86ba8443 0x178c0da82fb0929 0x14dc17d86f5021e) (w 0x1a7c07a887b01ea 0x64c0bb410f85f6 0x25c09e8151030a 0x5de17d86f50932)) (q (w 0x83c07280710195 0x11c40a180a90426 0x32e2f787b103ae 0x1ad207cc0f90bc5) (w 0x56a0dac4ab09f2 0xfb4249822f110a 0x12ac283875705c2 0x149c0e6845484eb))) (q (q (w 0x9d43d7843f06ca 0x32c30080f9036a 0x1be427381770ce2 0x278437a84990c5a) (w 0x4bc0b684c709b2 0x43c07a8701107e 0x1bd2065c2fb0caa 0x20fc06589010386)) (q (w 0x195408780f50e02 0xfac10940cb85f6 0xa742f140f982fe 0x76407c862d02ef) (w 0x43c06582fb0caa 0x8bc15b87fc81f3 0x1bd44fb86b10f5e 0x5da0bfc3d50caa))))) (q (q (q (q (w 0x18b4338817f0326 0x3d4065850b0a7e 0x5b417d810f040e 0xbec07c868b02de) (w 0x183a065c2fb1366 0x122c11786b112ba 0xcac255892911a2 0x24a4167859b0b3a)) (q (w 0x185435c40f98196 0x280207cc0cb01f2 0x121441688a9048a 0x43e3ab848f0916) (w 0x28041dc82a306e5 0x92412686b90112 0x122c2478235021e 0x1d5c0b788d1090a))) (q (q (w 0x3e4195816d0956 0x150c46e40f98196 0x32e06580f90656 0x22aa07cc0230a81) (w 0x13dc07a410f80e2 0x8e41c98201127e 0x5b41e983830956 0x27ac41740cb8196)) (q (w 0x22ec35240f591ee 0x1ec3e5416d8cee 0xf841ef863282ef 0x6d6054897c82ff) (w 0x8061f783cb089d 0xec2126c4c111c5 0xc841ba42758172 0x1a6c065869c8543)))) (q (q (q (w 0x87e03b821e8563 0x6e620581b90a09 0x19b416fc2f90cdd 0xbc617c859e85cf) (w 0x2c31483398196 0xe0640b862886cf 0x1bca1ccc04f0a29 0xf3437343bd896a)) (q (w 0x1ef44a743e18ca6 0xfc623187fa87d7 0xfce279846109e9 0xffe0cc818910f9) (w 0x722205c19f0845 0x95202cc0590302 0x1f2c2db41c9861e 0x15bc2d284008823))) (q (q (w 0x134c268825c8803 0xbe406586d48847 0x22404683b4885b 0x19bc06582e6887b) (w 0x219c07180be88ab 0x65410744638126 0x120620188ec88df 0x56a24ac8290e7d)) (q (w 0x6140ca86150966 0x2c2cf80870116 0x135e13b892689a7 0x8021aac74706a9) (w 0x18f42cd84f3825e 0x2c1e983d50b3a 0x113c097861089eb 0x9dc4cd44f787de)))))))) (q (q (q (q (q (q (q (w 0x11040e981dd09de 0x20143ad84cf0e7e 0x27942ce84f70b66 0x18a417c859f09a6) (w 0x187c043800b09ea 0x184227ac4970c6e 0x27942ce84f7879a 0x13d4043800b0b3e)) (q (w 0x76415586188a1f 0x224045800b039a 0x13dc3ad863a8117 0x143a155c63509ea) (w 0x2c2d4862905f2 0xce42ee44f58c6a 0x107427a84f78c82 0xfe428d44f58016))) (q (q (w 0x83c27786c912a6 0xd341a389e50b3a 0xbe43fc859f09a6 0x125c31b861f010e) (w 0x133c31a808b0556 0x18a400583390c82 0xb8418683f28117 0x167c26983ef0557)) (q (w 0x92417c859d0c7a 0xec41dc83d307aa 0x190404585b1098e 0x18d427a86290672) (w 0x2c2d4808d0112 0x8fc187862c8117 0x28041d583970aaa 0x1864242848b015e)))) (q (q (q (w 0x1854259816f0eae 0x16cc2cd8099012e 0x8d41bf86c9071e 0x24fc170859d045e) (w 0x13bc2788277061a 0x8fe1dd86370016 0x18642db812d1099 0x22c2d4816f0b36)) (q (w 0x20bc30843ab8016 0x193c335859d0773 0x134c11f846d0756 0x12dc04382f90b3e) (w 0xce432084970116 0x193a11fc00b0b52 0x13c423683ab105e 0x134c170830d0b36))) (q (q (w 0x21c222859d05aa 0x190424b85a9011a 0x17a27ac00b0672 0xee4327450f865a) (w 0x16a416a84d30756 0x11142ce83390c82 0xeae005808d010e 0x18b21dcc0970c21)) (q (w 0x5142aa81c10392 0x280404280991076 0x1214245859b0c32 0x1854259875702de) (w 0x11b4278830d0772 0xfbc1fc85b30756 0x8bc11a886d071e 0x16744e8837f09ea))))) (q (q (q (q (w 0x21c16a844509a6 0xe7c31b861f011a 0xce432084970116 0x205c11f800b0b52) (w 0x7260b786148383 0x166c17a86430c32 0x19ac170859d045e 0x167c269873f061a)) (q (w 0x125c04383bb05f2 0x8fe00583390c82 0x21430c816b0391 0x9dc2ce859b05ea) (w 0xe7c4e884ef0e7e 0xb5426984cf092e 0x111400583390c82 0x205c11f808d010e))) (q (q (w 0x22c2d481c10c8a 0xe24155408b8016 0xcc449d416b845e 0xac01881c48383) (w 0xac12541c9827a 0x2c04585dc847f 0x21c1eb84448117 0x25a42cd424b811a)) (q (w 0xe261e386108557 0x9a2155c00b0555 0xde418f8329056a 0xca43f343ab86ea) (w 0xd741ac82690773 0x1d8a222c5330756 0x16cc245c3290a76 0xd6c1af811504d2)))) (q (q (q (w 0x134e045800b067a 0x1f2413783e70ad5 0x14ec31e841f022a 0x17c405984d30756) (w 0x19143f184cf0556 0x167c3168389088a 0x190431482f905f6 0x187c005849d06ce)) (q (w 0x22a059c08b0c6e 0x2cc005861902e2 0xaae17c85dc8167 0x18541b3c1730115) (w 0xbec31440b38166 0x2c11e85dc8713 0x92c1c043ab8166 0xeac1d684210b66))) (q (q (w 0x12dc059883b0c62 0x18642cd83c7015e 0x2ce005808b02e2 0x105c04680870395) (w 0x23404380cf072a 0xea445a83a6819f 0x167c4b888348397 0xf3c2de80970c1e)) (q (w 0xe061f7800b0b36 0xb821d3c30f114d 0x33c4e943ab865a 0xc7c1ba40cf8776) (w 0x2c059861c875b 0x11dc20d843c8167 0xeec1e180cf0c6a 0x3540468089088e)))))) (q (q (q (q (q (w 0xfb4257833e819f 0x21c36484ef0c62 0xd9c327849d011a 0x167c3208645099e) (w 0x236005833905f2 0x18d41c089e50c61 0x193c17c859f010e 0x2c19c864106ce)) (q (w 0x2154484874c810f 0x454137833d10fa 0x17441968087083e 0x2340cf81a1031a) (w 0x133c06782f90b3e 0x18b431b861f0c8a 0xd9c327849d0712 0x2c19c86410972))) (q (q (w 0xca418f8268810f 0x33e222862c811b 0x205c043808b0712 0x1eda043c00b0bba) (w 0xf1406940d5899e 0xcfe172859e81a7 0xfbc04b87f31069 0xbe42cf833f0b3a)) (q (w 0x22641158227079e 0x21c132825904be 0xcfc19c85ae867f 0x99412c825f1132) (w 0x167a19cc59b010e 0x8ac11382f90f52 0x96412f82651132 0xce619c864f010e)))) (q (q (q (w 0x1d9a19fc0f10fb9 0xc4c0c781a30f6a 0x14ac15043678636 0xa3c21284408543) (w 0xe2649982128703 0x165449b83670d91 0x20ba1b3c3ef099e 0x1cc10a43e78f76)) (q (w 0x24442c44417825a 0x13143b5441b8472 0x10f6097846e8843 0x111639087f10e45) (w 0x6d2237c329134d 0xcb445e44d3831a 0x85409685cc89eb 0xbec38045138cc6))) (q (q (w 0x1c8c0cd85128a7f 0x144e37186f30196 0x1c04196833f09e9 0x144c2f6833f85f6) (w 0x1bca27ac6e30de6 0x173219fc6e3067e 0x13d419f85ed00ee 0x13d629f86f2867f)) (q (w 0x1ab4289c1730cfd 0x143c2f6453f867e 0x5c434a87910342 0x125c04780a101e2) (w 0x53407980cb0e46 0x1ab427a853f0de6 0x1c2a078c6e3067e 0x1c5409e882f0cd6))))) (q (q (q (q (w 0x125c33186e301e2 0x25c22240f38e46 0x24fc4dc822f0e16 0x198c19687ef05c2) (w 0x684079433f8196 0x32c391833f0bda 0x3ce28982070dc6 0x116219fc19b1285)) (q (w 0x142414d853d04a2 0x8141af806f1232 0x33407680f7009a 0x56c44f80590302) (w 0x51c1968329063e 0x20b416787a912ae 0x3c4322816f0b62 0x1b8c25980f30196))) (q (q (w 0x125c078866a809b 0x19fc0658723032a 0x1b8c07986ad009a 0xf9c4b886b080b3) (w 0x65402c870b1022 0x125c331804d0cfe 0x32c07986ad0e46 0xb8a026c6f30dc6)) (q (w 0x11a42744059864e 0x3ce196837281e3 0x230a07bc4b31281 0x1cc49541818336) (w 0x946297886a840b 0x55a14dc4251345 0x4c42dd415787de 0x13a63fb8376888b)))) (q (q (q (w 0x235a284c35d12c1 0x20744df450f857a 0x6ac1404513826a 0xa0619f85d48357) (w 0x143229fc2fb0ce1 0x93c1704405880a 0xc7c15a8960849f 0x19bc29f82e704f2)) (q (w 0x1476298851c8a1b 0x228229fc2fb0cdd 0x115433e456b83b2 0x144e29b85128aeb) (w 0xdd2101c2030a2d 0x14cc286c3790a1a 0x162e19489608aff 0x25ba02dc32700b5))) (q (q (w 0x14c443845a5892e 0x16f629488b08b53 0x8622c5c31f0b15 0x13c45045c783b2) (w 0x13e26181d9083e 0x3b60be80ed13cd 0x128c3d2846d0815 0xef625c83bc82fb)) (q (w 0x15221d3c49f074d 0x1b822e8c1db03a2 0xb4427145db9012 0x1a6c0cd85de89c7) (w 0xaae155859e8be3 0x167e37982f90dc5 0x21e043824b0c79 0x16ca125c4b111d5))))))) (q (q (q (q (q (q (w 0xbe437743398672 0x181e19a85068b67 0x112c14a83010f05 0x83c3b285150202) (w 0x9dc2738851096a 0x65439f84cf1176 0x124013444b892e 0x8d41138963059e)) (q (w 0xc7c19489628c1f 0x187e17d86548c3b 0x166a318c2e10c3a 0x18ce2f985d30f82) (w 0x18c411381490c1d 0x27cc4a1460f8be6 0x1984319819b0b72 0x18c632f86530196))) (q (q (w 0x16da31ac12d067d 0x1f0432746378f82 0x18f60ca88290c77 0x1884113855f0671) (w 0x1f0431b807b0452 0x3c03b85b680f7 0x17541e689648453 0x157e09680770bca)) (q (w 0x82c1f380570a01 0x16d41e68097018a 0x17ec2af85c50b76 0x1ec24b816f0452) (w 0x5bc31e821500af 0x3ec08c82070116 0x8d417082850506 0x1f040d985fb014a)))) (q (q (q (w 0x11c06e84e702de 0x52405b82cf004e 0x13203dc2070116 0x9f4297830d0fea) (w 0xadc23d87a10d6a 0x1ec00683af086a 0x37402b827f07aa 0x18f405b8049008e)) (q (w 0xb3c0a480270f82 0x132c16a816f09ce 0x15c20882070116 0x81c045816f0c7a) (w 0x279411c8906804f 0x11e257838307a6 0x9f4297830d11c9 0x11ec24787a305c6))) (q (q (w 0x10d415b805107aa 0x95c1308631075e 0x128c0ca860f0c66 0x9c02386470ca6) (w 0x18427384cb02de 0xc12013c2070116 0x9dc28d404788da 0x125c3fa84ef1322)) (q (w 0x13c418084cf096a 0x1fe414a8497099e 0x33c3ae40498eb6 0x7bc31482f905f6) (w 0x38c277404d8a16 0x1c3a028c199041e 0x14b44ef4057938e 0x1ee298874880c3))))) (q (q (q (q (w 0xa82052c32b13c5 0x12a43ca40b786b2 0x38e26086ec819f 0x181a07dc3d70a1d) (w 0x12844ad41b38956 0x82e29689b483df 0xf2114c5370531 0x119406c403d898a)) (q (w 0x95e1ee840081b3 0x3c213ec4a30815 0xf7c44640f188c2 0xa1629a837084ff) (w 0x118a0bfc4b702fd 0x127c1f342998782 0xd9e1e483668543 0x7b20e4c21d0391))) (q (q (w 0xb0412841ed8982 0xf2629d88f486e3 0x10120b6c3dd02d9 0x137c3bd43e7846e) (w 0x5244a644018a5e 0xf2418187628293 0x1982205c53b080b 0x942208c709079a)) (q (w 0x4241d842519026 0xec6263848909c2 0x11d2230c2b9054d 0x1942231c68f0e0a) (w 0x1dca232c6d9078e 0xc04278447b8a5e 0xbe436b430189a2 0xa22270c6e70913)))) (q (q (q (w 0x17a00dc01b081a 0x2fa144c333037e 0xc8c1ba40ff81fe 0xdcc15c853c881b) (w 0x1dc49545018192 0xbe406586d88a1f 0x32c328451b8dd2 0xd8c2d6455f8cc2)) (q (w 0x16d64d482108b5b 0xde21d6c35b0759 0x13a2dbc37504f2 0xf14406404f815e) (w 0x10c191830a878b 0x137c1b185208087 0x1e444f5875e8617 0x14c44354607893a))) (q (q (w 0x1b842fd85ae8c1f 0x1046378841105f2 0x6142d78147052d 0x4bc2598077107a) (w 0x10440b986ab0e3e 0xcb435a42978cc2 0x12cc32082970bd6 0x76428742978b96)) (q (w 0x11ec19687230bd6 0x172c32082c10d6a 0x19840b986ab0cf2 0x1d5a14bc2970966) (w 0x1d82208c2cd063e 0x8142e546318652 0xa5c30581d70cc2 0x1bfc0b986ab0cf2)))))) (q (q (q (q (q (w 0x81214bc5db1082 0xefc436463383ae 0x252439743bf8932 0x22542ad88688c6f) (w 0x11cc16282c704aa 0x18f6160847a8ab7 0x1692320c53f0ce1 0x1432072c3fb01ca)) (q (w 0x1916297846f12d6 0x15fe338857f0ccd 0xacc2288107041d 0x159c090858f0502) (w 0xfcc26883f50846 0x125c334867709e2 0xa06099833e8243 0x1e9220dc32d0835))) (q (q (w 0x30a2c7c4cf093e 0xe9c2c385ab1032 0x4bc1f786690cee 0xf2c2ba826d0522) (w 0x3c42b385768b0f 0x1edc1f9809909a2 0x3c61f783cb106a 0x134408382670719)) (q (w 0xfa4364820f08d2 0x4bc1008291093e 0xf2c1f7889d04da 0xcdc284837284cf) (w 0x3c4186892705fe 0x19c413682910552 0x4bc100889d0b0e 0x99c414819b0a16)))) (q (q (q (w 0x19a41e583ef0cda 0x11a616f85750cee 0x1d9c187837b0ce1 0x265418682a904da) (w 0x179c49b80d5113a 0x14f4267858f096a 0x19a433b84690cfe 0x127c27383cb088e)) (q (w 0x4bc2ba820707de 0x19fc1868594861f 0x11a6338857f06e6 0xcf4234836d01e1) (w 0xaa41f786690cee 0xf2c2ba830f04da 0x9b417c80f086db 0x8bc3f840f18796))) (q (q (w 0x17540d283ab0126 0x214c1b389950df6 0x3c418687310cfe 0xaa41b6853f0ce2) (w 0xb9c10084530522 0x19a433b84b905f2 0xc3c33383ef0796 0x3c6222866f0aea)) (q (w 0x2f61f780bd0401 0xaa42bf880104a5 0x16ec09888e108a6 0xefc0ab822f0cfe) (w 0x111c1c3820707b2 0xe7c2ba83ef0796 0xeac338415781e2 0x7ec0f783a70cda))))) (q (q (q (q (w 0x66444e80bd04da 0x99c11788290312 0xf2c3348677077e 0x55c33380f107de) (w 0x127c1f240bd8aea 0x55e0b8866681e3 0x696337867f0f9a 0x17d40b880270ccd)) (q (w 0xb9c22a867d034a 0x14fc3228670834b 0x2f433d81fb85ce 0x2582129c1a50c8e) (w 0x10cc200852f0d9a 0xe4c141878c84cf 0xb9c257823905c2 0x99c320430f88aa))) (q (q (w 0x6941e98905061e 0x69612986730706 0x1432129c47f0a0d 0x19f4267867512be) (w 0x142c22a853d0cf6 0x209c1a04267840e 0xc3c1338670861f 0x99e22a867d0cde)) (q (w 0x69433a83c70c8d 0x1f640818474861f 0xc3424a410386fe 0xf5c2c4841b0683) (w 0xc3c06c81030ce6 0x7343a8866f092e 0x19d425b82670a2a 0x115433e84cf034a)))) (q (q (q (w 0xdca06cc2df0cda 0x23bc19e80f30682 0x19bc22a867d092e 0x14641f286728207) (w 0xc34189831b0b12 0x19dc2ea88290e7e 0x19f426784970cd2 0x40c288863b08aa)) (q (w 0x36421584290582 0x19bc33a87cd0bea 0x111c33684550cfa 0x3660d282df04ce) (w 0x36423b89390ba9 0xb7c336853f0ce2 0x36423b8752861f 0xb7c336853f0ce2))) (q (q (w 0x36439a891681b3 0xc3c0cd873f061a 0x99c29f86710f9a 0x19f424b866f034a) (w 0x20a409040d988aa 0xc342c5832d0516 0x2f605e86468243 0xb7c33685890ce6)) (q (w 0x19ec4ea81210cf6 0x19f4320836b034a 0x191416f866d08aa 0x36433f82df0cda) (w 0x185411540d98c82 0xb7c33680d9059e 0x7542a440d982ae 0x190416081028243)))))))))) (q (q (q (q (w 0xb9c06c866503b2 0x40e33381fb0cfe 0x122c33787e30e69 0x14ec28680d90cca) (w 0x7ec33f84550cfa 0x36617386410206 0x2f606c80bd0cf5 0xbe433685fb0c9d)) (q (w 0x2f433940d98cde 0x14d43b840bd81b2 0x3fe05480fe81b3 0x165a081c35d0fd5) (w 0x23f41f541578a26 0x3b422d41a5816e 0xd7421c82b90a46 0x1a5c190832f1132))) (q (q (w 0x136431489990806 0x7ee0b980bc81db 0x3ea133c1a10c45 0x9d216fc2d311d2) (w 0x131c219838307a2 0xb9e1ac874a84eb 0x27ec04e430f863e 0x204c28e81f509f6)) (q (w 0x1364272820b0866 0xb041ea8250813b 0xc8419788988417 0x9ce139854684a3) (w 0xd061ac835d1131 0x76405780471141 0xe0c1e8824a86db 0x131c26f85208497)))) (q (q (q (w 0xf2e0658488874f 0x2772193c3270f85 0xf9617182e1059a 0x88611088c51149) (w 0x1b7a021c35b0085 0x1bba20dc0cb05f2 0xc34150444585f6 0x13ac11682e088ab)) (q (w 0x156c23a422d861a 0x12263c0868288d3 0xdca24ac6311149 0x1c7a127c31f049e) (w 0x1bbc20d84d18fc6 0x1c84127835b0c12 0x1b7a127c31f05ce 0x882127c24f0b66))) (w 0x88637e82870772 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(3,8855504633851362640029),(4,1805979735667294212),(6,119860593524883),(7,10470178844),(13,72845898136035275568423069),(16,981897982156251301),(18,14228807835),(19,8523355129390428037185),(27,14647106643980540108804),(30,391843407506776071),(33,9224385467181551575197),(35,572024777003687974),(36,2576175538527417607266719249186876),(38,140200686117036),(39,38387564205356125113475113),(40,4612235521357964099629),(42,418865005472260125),(43,16108011625),(44,1098998719897551005),(45,986405427054092428),(48,1148557007093506231),(51,3505174142069481136151),(53,123709756268691),(58,436884901674221599),(61,1148550410023739551),(63,9408884439714383716527),(64,851244104804614180),(65,1148557009173881015),(66,463926292795170823),(67,15369674915),(69,1573027),(70,1013431426489106595),(77,454892702778236933),(78,5192928284428313634194192244154530),(79,9335097462319832539309),(80,12081004709),(81,15302230181),(82,1139534415615606868),(89,1884323),(90,10847144912193109417990),(91,140204712927451),(92,12215238823),(93,15436464295),(94,1474612),(99,9335137996365679403184),(100,140752589652175),(101,16980287575),(103,1139538264443338957),(104,864796144030818462),(105,4685981958111276490793),(106,572025879736918108),(107,5213203264276220065956782671282351),(108,76473450493253093336817872),(109,4353900032388126728239),(110,102266259734690),(113,69825297080375),(114,38388006981257641843245101),(116,15089914069593136472110),(118,77380661434357071298175062),(120,563017030409134125),(121,1013431976244936861),(122,2150185501824244315472405742198790),(123,120960574726291),(124,3099179117818564100100),(125,1153054011127603376),(127,35667148849124362691092516),(129,1153061708514468047),(135,292764215570325533),(138,572025879736934494),(139,77078245453459833969107103),(144,117571946960034927953240108),(149,563012080190865453),(164,120408805449875),(167,32988905898004),(171,9335137994716411863202),(176,34088551759894),(180,531454996156563478),(181,7858875980883658506277),(182,864790092891242603),(187,436884902009708561),(188,35667591764654508688728102),(190,4612194960922965811241),(191,58830784634918),(192,4686035980413466574877),(193,74355948493304299197431849),(203,292758717542432797),(210,9445881522747592048844),(211,3837386691973973729321),(212,2393611554967343553498634091118633),(213,68009936535588688484384925),(214,1080933736537448515),(216,4169450606598088368145),(217,9335178530960543686844),(218,2150098843603716459575852614696964),(220,9445872508950931841197),(222,77078356138423475190014114),(224,123709957972125),(225,4169432590549304909865),(226,19607857388480248734228881224939651076),(227,8301953676907440758941),(228,2393537284609615506236186824974342),(229,807172572984498698003656917070),(246,11601962843360800837048674933414710841563989295108),(247,68726725238869),(251,1148522920622260386),(252,4169450606599229218833),(253,1581108),(254,14228652096),(256,4612194985665198686249),(257,906210496653208166023113195598),(258,292768063391260689),(261,9408924972110761697442),(268,436884902143926289),(270,67),(271,292763115588919313),(272,77077876419489820180349024),(273,1491011),(274,224307217989731),(275,13221773458),(276,9335137994714264338594),(277,14161297554),(278,527400239504812636294072410153),(281,1459212463857246212),(285,127557308047429),(287,14647097636781151133702),(288,1468220762757849094),(289,1468229558850871302),(291,1076487869727113412),(293,1085494519158710445),(294,38387453524891685272084527),(295,8855450585706219307063),(296,1139534415615606870),(297,9335178530961013309619),(298,15053020595190753755202),(299,37480722248663321169739820),(300,13758644370),(302,309519165997544756919495245870),(303,13892862098),(305,1139540463197888669),(306,14698168466),(307,562980193548083220),(308,119860593524899),(310,563007134804615245),(311,37783433390990833404936269),(312,797206957395509303),(313,563017031415865413),(314,9408924972111030042798),(317,9408979020254294057173),(318,562979093835259945),(319,33854018585804027250196524),(320,563012080190595089),(322,76473450484242045187252400),(324,1139534412930850956),(326,1468229559052197894),(327,508963938873499696),(331,16912916604),(332,4280108551390592573478),(333,172884213875458018691234231915361341915180),(334,139102516428957),(335,1148557008301383839),(336,4612140932571314167849),(338,218259904036963),(341,1736850),(344,139101106503744),(353,138554573168781),(361,132506520756388),(366,414377900465750036),(367,77380144817416816774422566),(368,14765695172),(370,15369674962),(371,1148541614803345601),(372,138005085651157),(376,14228275287),(377,139104395993301),(378,38387232159450402621153321),(384,563013731471810620),(386,571992890495352870),(388,132506654990502),(389,9445881518898898518175),(391,1148541614736187585),(394,572025878662783005),(396,68725181423645),(403,986405429000265885),(411,14295867549),(412,1966226),(413,9408979023553701355727),(415,562985690770677777),(416,1148541615004549206),(417,122408425186410819356295234),(418,572025878662799391),(420,122407650373614628820762655),(424,572004985794387999),(426,2150173131189928875084353894891550),(435,314474553264290113420328976413),(438,4685968447310448222249),(440,9408924972660920426672),(448,4686036006805034360880),(450,1080994217999302828),(452,122105418783585388640698400),(459,47832447107091),(460,38387748699819012279222310),(461,9445881521099197178046),(462,21103644531929143198848045331077283846),(467,9445881510652762874046),(469,123709353918621),(470,1153045214363558047),(471,1108018014988288207),(472,631425288912419899384035377314),(473,1071984270166769830),(475,495452590638030889),(476,140752589594829),(478,2080887),(479,59380540940356),(482,4685981960860659482665),(484,132506252460225),(485,139103522553943),(493,68725584339004),(496,15301681238),(498,9003002017000097054784),(499,1099010815733571789),(500,563013732343971899),(501,119860996194508),(504,68726725247027),(505,68726725247036),(510,13429734148748914294828),(511,21104029996757999467943174895263260718),(512,1148550411634614491),(514,1153054010859282625),(515,73753367372096930460311716),(517,132506252435649),(518,1153045214564933789),(519,981900731069595794),(520,123709756711093),(523,292766963879632913),(524,1135037413527748780),(525,139104327958615),(528,3800421122591674408982),(529,37783470270965980770877486),(534,139103254085719),(535,13503584177088541343790),(536,311994441502579288907440308268),(542,4612194960923569856553),(544,69827377872990),(545,633902378470275652120437309614),(546,16107044961),(548,4686036006805369921598),(549,38388006918186353922916405),(554,8154023886062407295017),(560,72846562295392469364818062),(561,166077403523367881697326399971855178416178),(562,126458065133652),(563,69825297104947),(564,778599036778013940398855124580105593617021283212191957022),(567,1153054010859233485),(573,1148550411231821983),(576,1139543212379906212),(580,68009715021510475248468028),(581,1085491219550281921),(586,8855450585157806440560),(594,1153045213625311391),(595,3726625139097782788116),(616,76171181644895749757394975),(617,170158797070203461017491916287379673071620),(619,2211045119104011747347490360803356),(622,9445872508951535780027),(624,15302557796),(625,74357940935341589365407891),(626,1148557009375518910),(628,77379554490082911488811068),(633,4612194985665198825513),(634,17047486590),(635,10939940988),(640,76776087717974078922547392),(642,1153060608667254972),(647,292768063391244305),(649,9335137994714264248482),(653,16980426854),(657,1153061708313116862),(658,15302172813),(672,3099179116718851145732),(673,139104395993308),(674,1787965337157812228),(676,1751958533056086060),(677,1823994134176776196),(678,115460868882579),(679,77078097897519443577815218),(681,3252501),(682,1148550411231920335),(683,3252503),(686,3318049),(687,68175560081448),(688,562985691710218269),(689,3252519),(690,1769972931565568044),(692,1783483730447679532),(693,572024230267854903),(694,1819512527466643500),(695,1842030525603495980),(696,68727262240860),(697,35667149065325183895003177),(700,3252549),(701,56631627014151),(702,1824004033674256388),(705,3318087),(710,3318097),(712,3318111),(714,69827377856604),(715,1139543212245655728),(716,1196139),(717,1196072),(718,15302017124),(719,17047388286),(721,307042076661112988414421516332),(722,69827377856572),(724,9408924972110560370878),(726,1148538314254704797),(727,16912629884),(728,17046847614),(729,16107044949),(730,8117274534543876407328),(731,140752589668557),(734,1148557009375371469),(739,4685909879623900274705),(744,14352044306644888551455),(749,16913170556),(750,1196118),(759,391848905400533023),(760,7822284264151601283133),(765,15369674899),(771,262463237633904823839481896966),(775,77077913376038258994585776),(777,59380540940324),(779,77078319244940828349309135),(780,12215009334),(781,138001461469350),(782,1013431426489106472),(783,15033098280),(784,15033581664),(785,32989040254996),(787,126459138875433),(789,454893802491289620),(791,1008926177124515936),(792,15101239501),(793,292764215100563473),(794,562985690300915729),(795,68010194857533873150418975),(796,77380661434362020106969276),(798,140203907621023),(799,1153060607123431581),(801,463926291520200745),(814,468400752277233669),(833,123709823770783),(843,9445872513900143747260),(844,463926290647785513),(851,1148550411634393254),(856,3837377668281373466665),(858,134155184283810),(860,139103322153122),(861,571992890830938160),(862,19275956037725488262696618095085256710),(863,292763116058705949),(864,572022030170808351),(865,4612194980714980483113),(866,9408979023553500029150),(869,1148557007496159389),(870,77380144857964065217847501),(871,1153061706366836926),(872,1153054010859184287),(878,490949537008263204),(902,1148522370866495654),(908,123158255108150),(910,563013729055580196),(914,292766964819157021),(915,15033876534),(916,1835220),(917,1835093),(918,572025880072405054),(919,572025878461472799),(920,1148541614803255489),(921,1153061708313116883),(924,531458844581601302),(925,391847256133115935),(926,9445881522748330311893),(927,572025879938170940),(928,8744711522236567945300),(929,12147228712),(930,9408979022452780179644),(935,12952453160),(936,572025880072536158),(939,120960574963893),(940,572024229194113079),(941,69827377872958),(943,30240126828564),(945,140753663434972),(947,262470492037476332793191841836),(951,9445872508950931939516),(953,1153061707440586911),(954,9445872513899069612189),(955,1153045213625245893),(956,1153060608667254963),(959,4612235521359775965213),(963,571992890025443359),(965,14610298723676822274079),(966,623995533130310267332200071364),(967,1139514621721690274),(968,522450545815232548),(969,309520072839564499570345345060),(971,531458844581601318),(972,571992890495377446),(974,139104395993245),(975,8855464076159572877366),(976,9445818464106941382829),(977,633901471333153050184327495884),(978,4612235521361185349677),(979,309520072839564499570345607236),(980,117112082825397),(981,125350097362981),(982,77078245480485829578571935),(984,391848905400434719),(985,9445881522749001547966),(988,571992890495377430),(991,945856537733341331),(994,4280027464057848479773),(995,4353724365611360108575),(996,563017031214342189),(998,572025877991792671),(999,1148557008704381135),(1000,572004985123282975),(1001,9445818464106941358256),(1005,4686036008453026578461),(1007,2576140873485828577022894038941727),(1008,1026940575633997924),(1009,572025877991710751),(1010,4353854987593880854550),(1012,140754468741325),(1014,1153045213625295005),(1015,1085491219550183581),(1016,4612194982366663966756),(1018,69827377725500),(1019,121504558719036),(1020,69827377741886),(1023,8855473099851636269140),(1025,14228570166),(1027,131956697014313),(1029,572024228724351007),(1033,9408924972108614082722),(1034,1080980464439009321),(1037,140752589652063),(1038,1139516821281816738),(1039,9297978754048064987190),(1040,572024229194031135),(1041,571992890830749727),(1042,571992890360979485),(1045,17047142519),(1046,120960574726306),(1050,4612172464368527310884),(1051,9445881522749001416894),(1052,1491063),(1053,463926292258414633),(1054,508942496047636512),(1056,16912449633),(1057,1076422440328495152),(1059,981897982156210240),(1061,9445881489759759892639),(1062,56628540211241),(1063,62129588469840),(1067,9408979022453853921468),(1068,5192893616968061177324143782051902),(1069,9408924951217557602463),(1070,35062833733974056664997893),(1071,572022027821965350),(1073,38387232159441056772317225),(1074,1153061707440685263),(1075,4280131070491999150116),(1079,69826908086366),(1081,134702322122836),(1082,572025876515348512),(1083,4612172464368527114300),(1084,468396903785209861),(1086,2576128491667288936085707345477676),(1087,238715522013962260),(1089,9445881521099398504638),(1092,77380661380295180246335647),(1093,1148550411634647206),(1095,4058752127206894788649),(1096,14905446628855839596585),(1097,571992889958408224),(1099,1148557009375109293),(1100,119860593524822),(1102,4169450606598088564777),(1109,292764215570333727),(1111,4169459613798484017169),(1116,9408947495606859612358),(1117,563017030878896181),(1119,696360),(1120,1736744),(1122,140752589668559),(1123,140752589545631),(1124,14227791912),(1126,122604070322238),(1129,9445872513900143747292),(1130,37783101295547711215902773),(1132,794664),(1133,1835048),(1134,16107995241),(1135,9408979015304142626978),(1143,572025878461734974),(1144,1153061707440586959),(1146,140753663434974),(1147,454892702778335252),(1148,34088551882774),(1149,9445881516150320775343),(1151,4169459613797343305769),(1152,123151745204276),(1154,1148545463832297679),(1156,123709958094929),(1157,571992890025435153),(1158,9445881514501254799550),(1159,9445881516150522241214),(1161,77380144857966262831538351),(1162,4279937388216808874004),(1163,132506252460252),(1167,9445881514501254660255),(1171,2150173130585465956269840052797468),(1174,572025878461554743),(1175,42041906573280111658965842854001745953),(1176,123709957054545),(1177,14905446628856175190060),(1178,562982942461566996),(1182,572025879736934462),(1183,15369732309),(1184,134155184283795),(1186,9335137994716412084412),(1189,986403779061719187),(1192,563013732343971891),(1194,311994743918519647700338982956),(1196,36876591452319023966339091),(1201,119860593524776),(1204,463904850171043881),(1206,631425893485965129097560735903),(1209,5192928284126082183797983338430668),(1210,531458844850053158),(1211,277331515939669825596911108140),(1212,572022031244599355),(1213,36876591452319023630835731),(1215,508942496182009897),(1216,2576128490155799620174094575067180),(1217,14905446628856040955950),(1218,702630265709109288),(1219,1153061707239112815),(1221,1157565307067269232),(1223,4686022498755535159343),(1225,4686022498752313917487),(1226,4685981960860726591535),(1227,9335137992517053178015),(1230,1013431426018943123),(1231,508966138500735024),(1233,2535563671855448907461402672087084),(1234,1301598570319036460),(1235,1153054010859290829),(1239,19275956037725488262696616445012508678),(1245,1080989269927731296),(1249,77380144848956864553672879),(1250,2150098845719558045365482201071620),(1253,9335065923375525626013),(1254,1153060607929049247),(1255,73753367390112428682879156),(1261,633901773675297423283573186764),(1266,127008962683044),(1268,1139534415614607388),(1269,262463237855265752723526688774),(1270,522450546083667988),(1272,4686004449718382747689),(1274,66498778860209895488528425),(1276,454896551404675113),(1278,4353895502397200211990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc304832b09a1 0x17a2143c8c70192 0x1a0c186832d0efe 0x1bba268c71f093a) (w 0x133c26886090fc6 0x125414385390e3e 0x16cc36f82210e42 0x7ec22286fd049e)) (q (w 0x93e20d871e8443 0x1a420a0c14112b1 0x1692110c22102e2 0x12dc37442878342) (w 0x165437944958972 0xc0c1bd44d18de2 0xbe42ef430386f2 0x33420c44fb8bc2))) (q (q (w 0x1ba417c86d88a0f 0x100c289845e8a13 0x53a22fc53707a2 0x10b437240e781ce) (w 0x1b9c3d58866885b 0x25c460450d8ca6 0x143406583cb0c26 0x1b9a286c49d0a36)) (q (w 0x138c00643cb8796 0x144623688ba89c7 0x20d21d3c359074d 0x1412116c097045a) (w 0x6642b745058666 0x144628881528a27 0xeca28cc45513e9 0x1b0c37843b38546)))) (q (q (q (w 0x9cc119451d8d3a 0xfbc24f87928467 0x116628384588a7f 0x141e1f7849f0f4d) (w 0x5940b180150391 0x75421841c9827a 0x10fc486454783b2 0xbe406585fc887f)) (q (w 0x159e01a81b48ab7 0xfaa0d4c13d0351 0x6a22bac32f0656 0x15de25181950982) (w 0x88c07f803d01e9 0x3d604b813d02ba 0x574111819f09a5 0x131626280f489a7))) (q (q (w 0x14fa02cc2cd00b1 0x5ae1f7887702d6 0x19822bbc1d90aed 0x17822bfc64b130a) (w 0xce22c3c69d0336 0x3419c4589933a 0x163e26d83ea8b17 0x16ae19283350b15)) (q (w 0x162a0a5c14b09c5 0x63427844e38576 0x1cfc02981528b77 0x66c251813d0302) (w 0x175619689408303 0x258a090c1cf0241 0x17cc1d6848b0da2 0xc9412d89da8bcf))))) (q (q (q (q (w 0xdec1ae861c8beb 0xbe4328861386f2 0x236432a85330ca6 0x187417346158cc6) (w 0x198c15d82b512c6 0x22fc32888d90caa 0xd641ba46158c2a 0x184c15c861d12c6)) (q (w 0x1f8c2f3461388de 0x194c17c855f0ca2 0x5c4324853b0c2a 0x7231dc8db0bcf) (w 0x96c193805b036e 0x6de2af865280b7 0x174a12dc15d0e9d 0x11e42f982870086))) (q (q (w 0x195c17187e307de 0x20b449f82cd017a 0x1854308861d12c6 0x96c324863b0cbe) (w 0x236432a86310ca6 0x68424485f28c23 0x133c24b80bd0fc6 0x192446c86550c2a)) (q (w 0x1d0a244c65304b6 0xcb4341463b840e 0x12243f185d30be6 0x192430a86110c76) (w 0x236432a865304b6 0x166c07b80a084b7 0xe4c3c684130652 0x12bc11c89e50706)))) (q (q (q (w 0x15e1dd88dd00ae 0x3de16a825b036d 0xd5a0dbc2f90abd 0x187448b42398602) (w 0x18c44b1425b8caa 0x96e32a825b06b6 0x147a180c3d506e1 0x2f21abc43b1226)) (q (w 0x32c36d4147828e 0x14dc0dc43718e2e 0x10b446380a48373 0x273a209c2f90a6e) (w 0xf2c3a082290952 0x111c2738465079a 0x8a617c86510c4a 0x1082209c2fb0825))) (q (q (w 0x117c2fe86d90076 0xae426283cb0826 0xbec21680a513d2 0x1b6c05e813d0452) (w 0x5cc17c86510c4a 0x29629b842d0ec6 0x2f20adc15b0179 0x12cc05e4173895a)) (q (w 0x104e25880bc8453 0x2f20b7c16f0179 0x6bc05e415982b2 0x5d60a68174835f) (w 0x2f2050c14d0141 0x1d5c05e41bf837e 0x10ee3d480bc8843 0x2f222fc78f0179)))))) (q (q (q (q (q (w 0x6f405e446590e6 0x122644b80bc837b 0x2f2256c7750179 0x18fc05e44af8a9a) (w 0x12ce4b680bc8963 0x2f204fc09f0179 0x5344e745379396 0x5360a6816c8a9b)) (q (w 0x2f20b6c4110179 0xa5c05e42898512 0x2f612580bc852f 0x1f12125c08f02b5) (w 0x4c40624411827a 0x188c344455f879e 0x167a2cdc1a1005e 0xf2a308c35d0e5e))) (q (q (w 0x179c3148157094e 0x55e36981710d12 0x166a253c2750dd1 0x166e36981fb02e2) (w 0xbc2cd81570de1 0x17fa0abc6d303f6 0x167c46384cf1042 0xcc42ed83411132)) (q (w 0xcf40ab84fb0f3a 0xf2429d8763080a 0x18420abc1710d12 0x231c1bc85ff067a) (w 0x5c1204405856a 0x107c057888f02ce 0x160c1628475054a 0x6342b685690ece)))) (q (q (q (w 0x27c406a83f509e2 0x14cc2cf84d1099e 0xc342c4828b080a 0x176c13e86b30dd6) (w 0x20e40ab86ef079e 0x5c4344813d0936 0xb1636981fb0ca6 0x1a0c15a86370bfd)) (q (w 0x9ac1128468880b 0xd6c4d1889901aa 0x1d442b785ff084a 0xcf406980e30e5e) (w 0x34e26786b30dd6 0x118c12e82d70b75 0x109420f83ef07ea 0xbfc098845108a6))) (q (q (w 0xdcc2c582a90b82 0x27c420280d30382 0xf3c13e86b3099e 0x34e09e849b0dde) (w 0x219417382bb1131 0x34c2cf85330e62 0x194c0fd85db058a 0x1b4c0b886891072)) (q (w 0xaa40d840d382ae 0x98c1bd83ed0b82 0xf3c06985390666 0x34e32981570dde) (w 0x356064858f0a05 0x7ac0b185670e71 0x35412888c70bfe 0x1fa425481a50b3e))))) (q (q (q (q (w 0x62c04a87ab0a72 0x55443f86f1030a 0x13ec01783190822 0x20e4344813d01a6) (w 0x1bac0b881fb0ca6 0x34e369849b0d66 0x1454396829506a9 0x79c2b640d5899e)) (q (w 0x152c2ac803f03c2 0xbe42ff40098012 0xad427140e38bfa 0xa44136876682af) (w 0xfbc279889d020e 0x1d9c11885068363 0x7be1f781ef1346 0x1442118c1890a25))) (q (q (w 0x88435442638946 0x58c23881a68523 0x2961b580a4856b 0x17f44e688c70b15) (w 0x69437181fb0fa2 0x14e436980a50fd2 0x6961b58728814b 0xaee3fc87df0eb5)) (q (w 0x200c158c1710561 0x5c434942c58196 0x1a22162c2c50d56 0xac616286f10562) (w 0xbe437282d501a5 0xac416a81fd0562 0x211a0f4c1dd03d2 0xad2158c329063e)))) (q (q (q (w 0x223a15ac0af0986 0xb1615a81cd130e 0xe6056803902cd 0xff216bc0910db9) (w 0x128c27888bb04ee 0x2bc3cc42e7832a 0x178428286f08653 0xd560c28193032a)) (q (w 0xf1c1f084a70ddd 0x17fa1f0c653079e 0x1c42ff43fd8e4a 0x5c0a2803e880b) (w 0xf1c15a830502c2 0x15a413f8557015e 0x5c4344403f83b2 0x20215ac13d028b))) (q (q (w 0x204c445885b0f56 0x25a40b186e9014e 0x12ec329849d0c52 0xf444fc86e68103) (w 0x216c44c81850fa6 0x16a4409843306c6 0x1ec0fa85310c52 0xd8c16f8898884b)) (q (w 0x2440048017058a 0x188c0a888790046 0x14c435986eb030a 0x5a415a808100f6) (w 0xf1c34c86e7015e 0x1094374849d0976 0x2132011c65303f6 0x8c42d80818232))))))) (q (q (q (q (q (q (w 0x7ec32984250dd2 0x5c434e4023828a 0x21e40488008856b 0x4f424e862302a2) (w 0x614040821a8013 0x5a401c80350012 0x1bac05783c712d2 0x20609e85310d66)) (q (w 0x13bc3d583ed0a99 0x11e4266818502a2 0x13941cd821b0de2 0x20437488130866) (w 0x4f424e85310c52 0xf5422b40818ca6 0x272048c85d07da 0x1bc416a81b901a6))) (q (q (w 0x18a437584d30a82 0x23dc30380910a62 0x9d437387ab13f2 0x1ba401a80a90866) (w 0x25a401c816502c6 0x13410b81f307c2 0x4f43298081039a 0x1acc37581fb093a)) (q (w 0x1a2401185ff0a62 0x1bbc34e82b51072 0x175c0d086928047 0x17ec043822a809b) (w 0xb34207408185ca 0x125c2764087859e 0x2760fb851e8123 0x5a627c89c308bd)))) (q (q (q (w 0x243a0dcc2c101e5 0xc4c4c041f38a5e 0x7cc33187f50636 0x84432f8129039a) (w 0x15fc1408077067e 0xa2c326865b0c96 0x6dc06580f70ba6 0x140203bc5b90ca6)) (q (w 0x133c40585f306be 0xdca094c64b0a16 0x198c1ae855502ae 0x1dc19680f70252) (w 0x98432981b70196 0x194c065805680ef 0x194c3e681b680af 0x1dc1b5825a8253))) (q (q (w 0x3dc32581290be6 0x198c29786128253 0x235411441298252 0x21c117865705c6) (w 0x187431882e1127e 0x197c03b80f70c96 0x194c0db812900ae 0x127448a40578c3e)) (q (w 0x15e02b865280ef 0x1e4207bc53506ed 0xb1c4bd40e181c2 0xd2c1a982548253) (w 0x15e02b88c8836f 0x563cb80150e71 0x72a02bc0570ca5 0x72e2c085a7085e))))) (q (q (q (q (w 0x1dba10bc3210ae9 0xbe4069422b865e 0x162a12dc2d504ab 0x20406482f30bea) (w 0x32629c87e90656 0x326064825b0149 0x96c06484ab0149 0x25e40ee887c814b)) (q (w 0x107c49e811504de 0x16fa064c4cf0f4a 0xbe42e041158502 0x2940a241dd8b7e) (w 0x1842d5872884b7 0x81c011844704b6 0xb141b285fe84c3 0x2400b85ab0072))) (q (q (w 0x25a40b380290da6 0x4f43118411015e 0x1acc37582610d12 0xf3c223852d093a) (w 0x17840c282070046 0x18a446f851b0376 0xea420e80828013 0x26bc23886890162)) (q (w 0x1acc37581530c46 0x178440e80fd030a 0x237c24a851b0376 0x81c01183cf0c52) (w 0x24fc2864083893a 0xbc369873d07da 0x178424a80090106 0x14b431481bb11be)))) (q (q (q (w 0x212c01c85fe8013 0x1eac07780ff0c0e 0x1acc3758081070a 0xa0c36585e10a5a) (w 0x20e4344813d10ae 0x12ac3a285ab00c2 0x8c1e784470012 0x2612d8729040e)) (q (w 0x1eb429383651131 0x265c4d38898805f 0x136c28b81df0bfe 0xef437988d3099a) (w 0x96c34e853501da 0x17841af840480c3 0x1a74030833304a2 0x1a72041c33d04b6))) (q (q (w 0x3b4379825b1046 0x17fa058c1850a6a 0x94415c80b1094a 0x1e1c2ff40b18a6a) (w 0x1a7414289970232 0x3b4379840304b6 0xcf403040ef8a6a 0x3bc44c82bf01ee)) (q (w 0x14d405888d309b6 0xafc04180f680c3 0x1cc2e0408380c2 0x20c44c89970bfe) (w 0x1a7429a88d309b6 0x17fa041c06104b6 0x178403880b1918e 0x184041833304a2)))))) (q (q (q (q (q (w 0x18629a825b0d3a 0x942041c16f0d11 0x18429a89450da2 0x216408c878681df) (w 0x3bc2ff807103be 0x94426685e10572 0x1844a286970666 0x3b420186f3077a)) (q (w 0x18612d869d0a6a 0x77c02b82050b81 0x150a076c25b0d3a 0x18cc02b40ef84a2) (w 0xcec26486890b82 0xb0423d85ff01de 0x231c07685fe81ef 0x14d407b86f301de))) (q (q (w 0x3be0fd869c81db 0x1bd207bc0810e51 0x20434640fd8102 0x12e439c81fa8233) (w 0x7d4300803b039a 0x59e0f8868b0dca 0x1f4c30786cf0c5d 0x147c26f862d1026)) (q (w 0x14c421984c702ce 0x3f4394416787aa 0x6ee14a827e81fb 0x11b423381f18ad6) (w 0x4600880f8840b 0x3e62f080cb09f5 0x125c1fc8273077d 0x986020805c84a3)))) (q (q (q (w 0xc3410484490b29 0x826154837709d2 0x36616083d701b1 0x18e2115c5350455) (w 0x32c401427589b2 0xf4405942838d12 0x1cc4478808c850b 0xad619c853b044e)) (q (w 0xae413484010165 0xce411a8227056a 0xad6160833884d3 0xa1611382850671) (w 0xde43bb83b30119 0x22414280b306f6 0xad419c853b044e 0x186407a81fa8113))) (q (q (w 0x3c02b83cd02e2 0x12fc044859d0fde 0x166419c82690b62 0xbc4113808b0bba) (w 0x18a411340898bba 0x2ce17d8620811b 0x1772044c08d0112 0x9941f585af0196)) (q (w 0x23627b825f04b2 0x55a07ac2f906e1 0x13044f841578582 0x5361f1814c844f) (w 0x10c2132c4a30e39 0x12ec00a426987be 0x276264809c802b 0x932142c3dd12ed))))) (q (q (q (q (w 0x1264072424d8856 0xad61ef854681cb 0xd9a131c19504c5 0x21c21d42c5896a) (w 0xb3e2678992858f 0x14620b4c4fd02d1 0x12f4064422d845a 0xb960a1803e8193)) (q (w 0xbc635080810d35 0x1672190c4c71171 0x15c28c83cd0102 0x3c0d080810b3a) (w 0x2cc04680890756 0x97c163400f8bba 0x3c0fd808b04b2 0xe32007c2ab0112))) (q (q (w 0x5540a7847109d6 0x41410240898946 0x3c40b281610286 0x22e26781d90ad6) (w 0x24d2046c22902b5 0x13040b240b3832a 0x1694379420583b2 0xc4c12e42598de2)) (q (w 0xaae1f7822c84bf 0x172163c1df0895 0x252c3104313830a 0x18bc02c847f010e) (w 0x65428c432b866e 0xaac37e432f879a 0xcbc34f83cd02ce 0xcfe1e682aa82cf)))) (q (q (q (w 0xcbc34f86990e31 0x1bd402b81670dee 0x59e21686ff0102 0x5840bc80db12a9) (w 0xedc14c82ef05d6 0x36e1bf80af034e 0x3c3008041095d 0xc84053848f0f62)) (q (w 0x36c37b82450d4e 0x126428586f9079a 0x1b9425c80810dea 0x1a7c19584470516) (w 0x15c480816703f6 0x124c21d40db82ce 0x141c047822f02b6 0x6141f78229106a))) (q (q (w 0x92c1c8417982d6 0xb84210822f0926 0x5ac0c28179061a 0x36c37e89bb07de) (w 0x10b437f81670452 0x1ca404086f50932 0x1a7c4fc871881b7 0x2040d086f5065e)) (q (w 0x36c2f1842d0dfe 0x1bfc31a85c282cf 0x59c0fd869f085a 0x15c39480db0bc6) (w 0x16c184862e81b7 0x7ac34c86010dee 0xcdc0b888ef0d16 0xfe405385e310fa)))))))) (q (q (q (q (q (q (q (w 0x8b406082650342 0x314092811d0a32 0xf3404b85c30dfa 0x1be435b8057067e) (w 0x10b437f870103f6 0x1ca404086f501b6 0x271202dc69f0dca 0x9cc1c54035806a)) (q (w 0x50c082887d07f2 0x8140b0805108e2 0x7643fc875b05da 0x5ba062c4cf0932) (w 0x3f402d8729065e 0x312082c42d0dfe 0x1bfc082868b079a 0x1be435b80fd085a))) (q (q (w 0x1b9402d80db0e02 0x6344f6405b80ae 0x3f6134826e818b 0x48c448893312e9) (w 0x6244d2807c820b 0x6d4060411d8336 0x23dc0ce818b0052 0x4f404d89f9012e)) (q (w 0x117c13c83568137 0x1364204827509fe 0x34007412582e6 0x59e0b88686801b) (w 0x4e20bcc69b014a 0x1e841d8410d821a 0x10fc1d3858a8317 0x676081800c8337)))) (q (q (q (w 0x69e237830f0019 0x7ae18f835906ed 0x32005c00b001d 0x11bc1ba82b9063e) (w 0xd7c006420586f2 0xc7c0ab424b875a 0xd740d3426f86ea 0x9e61ae800c84eb)) (q (w 0x32137c26f06f1 0xee4137835d06b2 0x92c151836885d7 0x122c1bc83030f46) (w 0xbbe0a687168547 0x176a092c1250019 0x137c1f5430f81da 0xc7e29781f30a42))) (q (q (w 0x14bc0f9830b0019 0x4ce09988ae8643 0x98a06dc2fd01b5 0x12b2131c0c5050a) (w 0x93c37742fd89b2 0x2dc0ab837a8657 0xd4e29587cf042e 0x496297833b0249)) (q (w 0x1afa004c0090d39 0xfb41aa433b80e2 0x10740e6844f12fe 0x14ac09786c5106e) (w 0xfb43bc870c86af 0x1ecc089841d089e 0x85c295812f0886 0xf1c264835706ba))))) (q (q (q (q (w 0x1a7437780570a12 0x25fc20a83548227 0xd0408981cd03ee 0x1bbc005852b06ae) (w 0x15c28483c70d3a 0x44405d41138992 0x7de20b81dc8177 0x10419c4217832a)) (q (w 0x73410b85ff00da 0x17fa10bc6ef087a 0x13ec10b836103ee 0x44c2ed8319032a) (w 0xbe412a869d1006 0x4bc426805701b6 0x95428486ef0d3a 0x44e02b82f901b6))) (q (q (w 0x2a447c80350351 0x4f401c87c703ae 0xf4c06740358976 0x1cc0ee40398706) (w 0x176c0ca812f042a 0x36c12a83530d3a 0x33e089805705f2 0xf4c03f8905003d)) (q (w 0xd840ff806f003f 0x1b9c1c180cf0bfe 0x36c12a83530a3a 0x1fe089805705f2) (w 0x6a40e781b50185 0x188c015803102fa 0x65403f88031072 0x44c24d83530bb6)))) (q (q (q (w 0x4bc37586b3079e 0xbe406d82550d3a 0xbf2015c5b300ae 0xac04140318a56) (w 0x16b41f5407f85f2 0x17fc1c183d3120a 0x6c4049853e8107 0xd840e080830dce)) (q (w 0x7340e781d70bfe 0x1bac359897f07b6 0xbe412a869d079e 0x20e01885db00ae) (w 0x56411b854f0041 0xb0c01283950726 0x24142c4805f00ba 0xc4209838307a6))) (q (q (w 0x2a40614025898e 0x55c1a083788063 0x17629580b70fd2 0x142202fc12f1099) (w 0x4bc0418093909a 0x15c17c82550d3a 0x267c01881ee8107 0x1ba401286e707de)) (q (w 0x6140cc818900be 0x176c37586b30106 0x1a7409783cf00ba 0x1fc02b82f904aa) (w 0x772012c02b01b6 0x176c01285e10502 0xbe412a869d00ba 0xa4c47f402581b6)))))) (q (q (q (q (q (w 0x9601285b28057 0x12ec09e80ff0c0d 0x1fe4f4837a80bb 0x1c40b788ab0d0d) (w 0x1dcc2fe807f0676 0x5e409780b702ae 0x9436f86e10a56 0x186a038c0570e52)) (q (w 0x20e03781170176 0xe0c1e981c70769 0xad205bc5fd0dae 0x2dc1f784f3133e) (w 0x29c05786d9098e 0x7ec34d81cf025e 0x2de1478238814f 0xe940a08423089d))) (q (q (w 0x2d417b83a3047a 0x1f92002c0050596 0xcc2a281530032 0x432e86bc8033) (w 0x158c00280188003 0x19403480010186 0xf3c0ca833b107a 0x1e2c0ed84b9092e)) (q (w 0x1b6c0b785d10aa2 0x1a6a002c6870d5e 0x15c002801982e2 0x1a1c36980710dbe) (w 0xe0c00f4005804a 0x640b786c30dae 0x1b7c1b0808300de 0x1960be816e803f)))) (q (q (q (w 0x7ec04e84cd0f91 0x1074032869b0a66 0x2c06f83f7089e 0x1400f85fc80cb) (w 0x1c43438065039a 0x9436f83cf0e52 0x10f40b7400580ae 0x1a1c00c812f000a)) (q (w 0x9402b86df00e2 0x81c0ae8174800b 0x17c40e080a68033 0xd8410381cd0dbe) (w 0x90a00fc1d70bfa 0xc72015c28d0056 0x13c427783f5022a 0xac17b846b0592))) (q (q (w 0x2b40af801f016e 0xdac36f850b015e 0x160c090859303ae 0x7e36d89330b22) (w 0x30a032c26d0565 0x24c41f9401f803e 0x7c1fb819908a6 0x75c2fe83610032)) (q (w 0x1ca40388497079e 0x1b4c02b86df0972 0xa00cc005004a 0x131402e80010052) (w 0x16242ef81a104ce 0xe9c21f81570e62 0x79c0f089fd0db2 0xf3c35786db0076))))) (q (q (q (q (w 0xf429981cd092e 0x12e4002813d04fa 0x1c439486df0da6 0x6434d81fb00ae) (w 0xaa44214001804a 0x42fe8773123e 0x73400c869b0a66 0x15c36f8729079e)) (q (w 0x3f41a44001804a 0x161401582f7069e 0x2bc05682310ada 0x1ec423684730152) (w 0x660c4803b0bde 0x1040ad847d095d 0x157c19c808f028e 0x1b7c36d80a9023a))) (q (q (w 0x17f410385f1030a 0x84c10780190186 0x1abc36d812b087a 0x1b7c25c8497079e) (w 0x7d42db819a803f 0x1cec36c85fd06c2 0x1a6c29981fb12d2 0xdac2858001003e)) (q (w 0x1b4c02b872900e2 0x9440a8005004a 0x7ec340400180ae 0xbe41878000800b) (w 0x10cc123401f81b6 0x14bc18f8523046e 0x9600083d70582 0x3ec015c0eb0141)))) (q (q (q (w 0x5bc012834105a6 0x14bc17c81cd0dce 0x96264800101b6 0x1a60b784550ec5) (w 0x220c18083d50315 0x1be160852f0866 0x94034819502dd 0x4297801f0d12)) (q (w 0x8c06d82f900ae 0x7e00082f9088e 0x17fc48f84330125 0x429781cd03ae) (w 0x111c00f802300ae 0x7e00080db05f2 0x2012c13d04f9 0xcc41a0406981da))) (q (q (w 0x176c2c388f50ec6 0x7c103820f00d2 0x36c000852f05f2 0x417c84470046) (w 0x1a616d814e803f 0x1a82038c3f102c5 0x1a4358409383f6 0x1a60ca80970542)) (q (w 0x7c02b812d03b9 0x422382f90046 0x2760828388803f 0x132409283590379) (w 0x2bc3d886d2814f 0x16fc096833a816b 0x29c2fe82c100fe 0x7c02b800b053e))))))) (q (q (q (q (q (q (w 0x1fe00087290a5e 0x1b840ca84170b7d 0x5bc00f805700fe 0xc8415f877280ff) (w 0x7c03f85fd03fe 0x132400087290a5e 0x18f405a85fc80ff 0x1a1c000872900ae)) (q (w 0x4e203fc01f00fe 0xf54037810b0f42 0x1b6421982c10602 0x2c394852f00fe) (w 0x1be103801f0002 0x12c047840701b9 0x1b423b848300ba 0xd8c18585df11f6))) (q (q (w 0x17f403d800d0b5a 0x1b5c01d82df07ae 0x25a434c89fd039a 0x1abc36d800b03f6) (w 0x1bc34d80010a62 0x2bc1e384b7003e 0x4f401e403b80ae 0x1a6c36981fb0076)) (q (w 0x59c02b801f00de 0x7c037869b0db2 0x1bc34d87290416 0x60058001003e) (w 0x94a00fc3250019 0x40413f403b891a 0xb4c00d80a08097 0x109c14d401b846e)))) (q (q (q (w 0x1be00580dc80db 0x12ca03dc00b0d71 0x2c14e407f8016 0x29e00586b48143) (w 0x5a205ac00b0355 0x2c44440b78016 0xa401681c48017 0x11e417440bb827a)) (q (w 0x20417582a28187 0x13ba067c53b0582 0x36e267873f09ae 0x55206ec53305d5) (w 0x1c2206fc15113d6 0x47c4ca40eb8102 0x20438540fb8b46 0x3fe28d871081fb))) (q (q (w 0x4062f580cb0bc1 0x1d9a082c25b0d39 0x18c0bd40fb81f6 0x63409f86c103ca) (w 0x1b82031c4cf096a 0x414378410b82f2 0x167c0658722820b 0x12744a881528227)) (q (w 0x8e01186f2822b 0x45e0cf83fb0b49 0x45208ec2830d25 0x722073c19f01ce) (w 0x7643dc875900ce 0x38435d4067896a 0x42070c191093a 0x78c1328165002a))))) (q (q (q (q (w 0x19c0084115827a 0x6040598791002a 0x133c24e81d90f72 0x10743664011832a) (w 0x7e19a801e80cf 0x1a72059c1050dc9 0x3d43754105828a 0x486000859e81eb)) (q (w 0x2cc17c80cb0215 0x7a41cc4125885a 0xf1c25b842b0156 0x9bc1dc824a8157) (w 0x4fe00086e28273 0x3209cc5330271 0x1a0c06180870086 0x322021c32d0c62))) (q (q (w 0x81c0a6849d035a 0x1a72043c3c3088e 0x39c13140c381a6 0x10c2f240c9893a) (w 0x11b43e440d38c06 0xf3403440e784fa 0x1bc407680b280d3 0x2ec03b40ed80b6)) (q (w 0x5409e821d104a 0x614138401583b2 0x81203bc22b018e 0x2ee29d848b0496) (w 0x14bc1d6846f0339 0x51617d805a818f 0xd341a38055124d 0x1fe410883dd04ee)))) (q (q (q (w 0x65410e85a50fea 0x1442b7405583b2 0x77c41181b700c6 0x654267821d093a) (w 0x13c413b81df0ff2 0x133c45d849d032a 0x177c3ce86de80c7 0x15a0a7c6d5029b)) (q (w 0x26c2e74151843e 0x17fc065860a82a7 0x2600486f282ab 0x25c06f80ad0181) (w 0x20405083cb0bc2 0x4f402b821d093a 0x15c11382fb0de2 0x32c00440df81ea))) (q (q (w 0x47402b80df1082 0x402004c175040e 0x131407540df8086 0x3d43e8815501be) (w 0x81c059812500b6 0x37408940df80ae 0x2402d80b301be 0x2608e8175040e)) (q (w 0x15a059c0810dcd 0xd1401180b3067e 0x127408a80c481bf 0x22641458202818b) (w 0x6141fc83270686 0x1a644fc833f045a 0x87404083370dce 0x169c2b685e1099e)))))) (q (q (q (q (q (w 0xb5418a80c50aca 0x15c01286eb044e 0x1b9a06fc0df0bfe 0x3d602b80810556) (w 0x8e10380df0046 0x8a06fc0810c05 0x1fbc2f0402385f6 0x3d437386ef0136)) (q (w 0x16c02b821d0102 0x54a07ac6eb0046 0x88405d80df0fde 0x8c02d8057043a) (w 0x1c4a08ac0f50fa2 0x16c08a86050176 0x45607a87d10046 0x7b2069c08101a5))) (q (q (w 0x99c02e8029005a 0x4f401e821d093a 0x1f44069802980ae 0xb602d80570556) (w 0x213c186833d1211 0x454016857110de 0x3d4011805b093a 0x81413a80fc805b)) (q (w 0x17b201ec2210a76 0x4dc09a80b501ba 0x27e404d81850436 0x734110803d0a76) (w 0x16c02b821d0e76 0x5d401680f50046 0x69a01ec8390012 0x2ec306805d8206)))) (q (q (q (w 0x4e439040b58a76 0x17205ac0b50c12 0xf438d87130a66 0xb4011805b016a) (w 0xf641c800902ea 0xaac01680dd01f9 0x8c02d8057007a 0x8e004883902ea)) (q (w 0x13428c402d8e4e 0x15c01681190fde 0x1a440ba800909ce 0xaac08c402d8046) (w 0x15c0048023005a 0x1bba011c7290013 0xbe40a6402d81da 0x7640d48193005a))) (q (q (w 0x127441c85db024a 0x167c1b5880300ae 0xf600480010046 0x167c40180110185) (w 0xf400480010046 0xfac0338440809b 0xf2446383d7067a 0x14ec000859f0816)) (q (w 0x17f436f86d700bb 0xbe402a81fd0fa2 0x42cf8803009a 0x24011836b007a) (w 0x231c3f683ea80cf 0x13ec29d840b0582 0x17f40fe80670136 0x1f4402a86db0dbe))))) (q (q (q (q (w 0x167c01e804d05f2 0x15c10e802306d6 0xf600488030002 0x24bc15782ad01f5) (w 0x4a403e84cd09aa 0xf2c11280350952 0x1d7c3158095073a 0xccc2b4855d047e)) (q (w 0x13ec0c380e91306 0x176c05681a90426 0x1e640ec812f002a 0x1b4c00880e10652) (w 0xf410e86eb0186 0x8c2cf822706d6 0x20e400488030002 0x5d2008c057093a))) (q (q (w 0xa9200ac5db014a 0xd601b814113fa 0x87424e80950006 0xe2b4813d00ae) (w 0xbe422388150cb9 0x2402b8011007a 0xdc01a8032806f 0x133c10e80030ebe)) (q (w 0x9406285690aa6 0x4417c86db002a 0x4011859f044e 0x127441c80091006) (w 0xdc119400380ae 0xc04b862b0fe2 0x89c06285690af2 0x5426780250db6)))) (q (q (q (w 0x20e4401803d05f2 0x8c2cf8057093a 0xe00480110002 0x42cf84c50051) (w 0x4417c80150db6 0x24401803d0046 0x1702001c00300ae 0x41405085e102a2)) (q (w 0x1b4c378800302ba 0x4604083ca8013 0x2200ac5d5001d 0x242c0ee40238e56) (w 0x15c061812f0242 0x2416a836b005a 0x1ac1f540258046 0xccc341800f0072))) (q (q (w 0xabc16b82568053 0x107c1e2897911fe 0x48401485090156 0x4bc1b58001077a) (w 0xfaa014c38700ae 0xa40ee403386b6 0xb4061802501c6 0x2416a84fb06d6)) (q (w 0x15a012c0230de2 0xb401283cb0386 0xb5401180c306d6 0x772012c6f10012) (w 0x30c012803582a2 0x2600482d50046 0x240ca817700ad 0x5c400140238b82))))))))) (q (q (q (q (q (q (q (w 0x8e02d80230d3a 0x24059832f00ad 0x9600181710d3a 0xb3c03482d90191) (w 0x1b4c0ca87f5062e 0x1a740048057077a 0x42cf800302e2 0xe0412e4037804a)) (q (w 0x3540e98037025e 0xc4418b82cf00c6 0x167c1de82590fea 0x65401280010da6) (w 0x8c1b581710d3a 0x1bac0018057043a 0x514004c00909ce 0x262c48581128047))) (q (q (w 0x1c7c021876302aa 0x4b419680090196 0x2406585cb00ae 0x157a012c1010046) (w 0x32c02b80eb012e 0x32c01285cb0012 0x7ac00640258012 0xde297810308de)) (q (w 0x6542e2841701a5 0x9402b832f0102 0xc1c1b440258046 0x6e426583af006e) (w 0xa44351837d0582 0x190c021838f0626 0xbc404b8519067e 0xcb402b849d05f2)))) (q (q (q (w 0x5c435583ab045e 0x32c01280230006 0x5c42ec40378012 0x960018025006e) (w 0x32c35581510b95 0xc0b880250012 0x65c43a8284806f 0xb3c18d80c900a6)) (q (w 0x2425c82870fea 0x3201ec1a100ae 0x133429083590c62 0x15240f985a105ce) (w 0x7440e681db0246 0x31c06f85610676 0x132406582ef0a5e 0x5c4178803d01fa))) (q (q (w 0x684011851905f2 0x15c0048025006e 0x204383404d8006 0xdc0d08519009a) (w 0x97a026c02500ae 0x1fd4167838103a6 0x10f40d0821d050e 0x15c09780090972)) (q (w 0xd84013808280a7 0xcec06f805301fa 0xc21e812f039a 0x1340118519088e) (w 0x15c01280370342 0x1340b882f0809b 0xc01b81a10a32 0x9402b800905f2))))) (q (q (q (q (w 0xdac01a814e804b 0x1b8400482f9004a 0x8c00482f9004a 0xa448585fc806f) (w 0x9437080010dc6 0xdc097800905f2 0x3e40ee802300ae 0x2417c80250dc2)) (q (w 0x1b5a014c025006a 0x15c01b80290386 0xa600482f9004a 0x1a0c1b9801b0065) (w 0x133c278830d0582 0xa43e685fd032a 0xbe424e80010dc6 0x8c01284fb0012))) (q (q (w 0x1b8c0148387007a 0xbe401286df0002 0x4c2be40338012 0x1ac404482650ada) (w 0xb3c36d8097022e 0x22ec0ca84f104ee 0x9400086e3099e 0x127400484b905f2)) (q (w 0x60a009c02900ae 0xb2415284750276 0x74c06d84cb0ad2 0x10f41c08509039a) (w 0x4bc029808701ce 0xdac00986d70066 0x133c0ca82cf0046 0x12e4001821d0052)))) (q (q (q (w 0x43718057093a 0x2417c80250db6 0xc0b881fc8013 0x42001c009004a) (w 0x2602b8003079a 0x15c00183cd0165 0x25ca009c2fb0023 0x33c17840238a5e)) (q (w 0x18c401180fd0aee 0x20440386270582 0x2407582d50776 0x16c02b8003079a) (w 0x1f3407e40258026 0x9c06f86310046 0x20440386270582 0x9408c817105e2))) (q (q (w 0x3ac008801300b6 0xf341dd82d50012 0x694004c0570006 0x120401585968023) (w 0x4402d802d0836 0xf1c1e785db01fe 0x4e00480570006 0x17f200dc2bd0035)) (q (w 0x7f417c87e300ba 0x167c2bb80c30522 0x4c008805b1006 0x402b8003079e) (w 0xc1e684e10012 0xb1a011c00900ae 0x7f4000859f043a 0x24011801302e2)))))) (q (q (q (q (q (w 0x960018057078e 0x52423e83e71131 0x3c26583af0f7e 0x8c1c183cf0dde) (w 0x15c1e380090a12 0x9601285ff0006 0x1b4c012831909f5 0xfaa012c0090026)) (q (w 0xebc4ce81490036 0xbe436f800f0996 0x8c1c183cf004a 0x24008805b0a12) (w 0x460018057078e 0x4427d863503b9 0x15c011817103fa 0x2427080090026))) (q (q (w 0xe02b8003079a 0x2600181af09b9 0x2fc09d808f0119 0x12c13f80a9060a) (w 0x12402881850312 0x88c3ad83df05ea 0x125c0ec84cf02ba 0x644bf40118006)) (q (w 0x57411181d70256 0x21d40f8892c8027 0x1fda00cc4cf1126 0x97444e401b903e) (w 0x961b580f68047 0x1b4a013c00301dd 0x4fc02b83c705ea 0xc04081fb0d36)))) (q (q (q (w 0x1bc21b80d88053 0x2f414b85350012 0x23341b940098006 0x7ec34d81d90582) (w 0x20436a813f099e 0x20401286df0006 0x11841b7845c8057 0xc2405c81110212)) (q (w 0xce21a82b9048a 0xcc41918035801a 0xf4401286d50056 0xae04086df0db2) (w 0x2401585f10091 0x4fc01481d90db2 0x1b7c36a81fb0d36 0x9411180810db6))) (q (q (w 0xc0ad40098006 0xae00181468053 0x8a201bc00302e5 0xc209403d8006) (w 0x13600181be8097 0x10ea029c0030841 0xc23240558006 0x18e001848880bb)) (q (w 0x12c2033c003095d 0xc0fd40698006 0x1f6001807e80d7 0x14da03fc003013d) (w 0xc14440838006 0x2260018296810f 0x2f204ac00302dd 0xc0b640978006))))) (q (q (q (q (w 0x27e00180b68137 0x24a046c0030119 0xc00240938006 0xbe401280ec8007) (w 0x2417c86ef0012 0x9cc43c82dc800b 0x268c2b482bb0a8a 0x11cc0a18017007e)) (q (w 0xc140b080510252 0x218c21584290742 0x7f426781d906da 0xf1c0bf82f90b3e) (w 0x2bc25084c30002 0x204111806b002f 0x16004800500ae 0x9604482f900c1))) (q (q (w 0x1d6c0c481990375 0x16d201fc0490ff2 0x17fc1f580730066 0x740338041008a) (w 0x167c0ec848503ba 0x3c03581fd0002 0xc0c06b8372803b 0x344ce806f05a2)) (q (w 0x20400e83af0296 0xf4404b838309ce 0xac160804b07ce 0x161c3ed400f801e) (w 0x94250800f09f6 0x20403580010b3e 0x3dc00482f90dd2 0x1600485b3000a)))) (q (q (q (w 0x1600280811005 0xdb2004c13b0051 0x263a007c6d90ffe 0x76426080a9008e) (w 0x49c08f856c803b 0xe1c03582f0804b 0x106035869a8057 0x11627d850f03b9)) (q (w 0xf4c03f80478106 0x76400783830072 0x3dc22385db0216 0x3e0408057000a) (w 0x2314135840d07d5 0x14f41ff85f1067a 0x81c0ec897f125a 0x3c273802b003a))) (q (q (w 0x88c04086db0da6 0x3dc2858005088e 0x11c061400f80ae 0x1fc01c80c303b2) (w 0xe0c1e980810bb6 0x15c1e7804f0dd2 0xbe400280810186 0x82015c0f7001e)) (q (w 0x6dc17f82370162 0xfd412e8393072a 0x14f4036809107da 0xe0409581890462) (w 0x139c267875b0ff2 0x1ba41c183d30056 0x4bc027801d12fe 0x95437580c303b2))))))) (q (q (q (q (q (q (w 0x12c1e7800f05f2 0x1422382230102 0x1602b80f70a16 0x482000c0010de5) (w 0x2044018081000a 0xebc0064005812a 0x194c2e385c0801f 0x25402d869d0d12)) (q (w 0x28a00ec2fb00d6 0x27c05c808d019a 0x7c18482b70043 0x14242848705c6) (w 0xb3411a800e8057 0x3e02982e1091e 0xebc15b84910041 0xac007801f0612))) (q (q (w 0xf2c384400f800a 0x7402d4021800a 0xae00286e6803b 0x1f8201cc3c705e9) (w 0xf5431880a70066 0x1c0c002809b007a 0x24c383815d0072 0x7417c86d700ae)) (q (w 0x1a32015c0050056 0xae002802b012a 0x36a019c2f30ddd 0x15841a581b70462) (w 0xf7c3fc801d06d6 0x94418282e50eb6 0xf7c10e80af049a 0x7643fc875b052a)))) (q (q (q (w 0x133c24c83cd01e2 0x4ec04640478056 0x2a405f8305011e 0x12401f820d030a) (w 0xf7c07880470032 0x133c02b83cd0eb6 0x740ec80330112 0x6616a802b043a)) (q (w 0x1a22019c36b0059 0x3200cc019012a 0xcc00e404780ee 0xfc08d80308067) (w 0x81c10e81d9002e 0x15c1e686eb0066 0x5e00c86d30056 0x5c018c0951005))) (q (q (w 0x47200bc0270032 0x22200cc5f70f9a 0xfe1b58033824a 0xf5446389cd008d) (w 0xe41a880ff0bfa 0x22429a80cb05f2 0x25408e4047803a 0x11e00b80470093)) (q (w 0xf34496834d0021 0x29a008c0170056 0xf427380430036 0x5c0088019003a) (w 0x6e02b8047012a 0xe449682ed0115 0xc40158017097e 0x6e02b80470036))))) (q (q (q (q (w 0xc600d803f0039 0x30201cc06b0bf1 0x217c2b6854b0132 0x2bc072817f072e) (w 0xf341bf8085049a 0xae00b84bf0056 0x29a01fc06b0bb1 0x1a8c31883d5006a)) (q (w 0xd601e806b0136 0xd2023c06b0d49 0x15c00e80030056 0x25400d821d0062) (w 0xac03581fc8057 0x4402b401b8036 0x5c17c86df049e 0x25434840118036))) (q (q (w 0x6c148801b0022 0xec29280288023 0x442238087000e 0x74199804d006e) (w 0x1e2f080050112 0x15c097810f0d11 0x1e2ff80070022 0x5e19982610671)) (q (w 0x111c00e85e1009a 0x1e00380890022 0x1c02b850f0b81 0x206a003c68903b2) (w 0xfbc2ca87f9061a 0x139c29e81d90dce 0x81c0088447000e 0x1a24002801d0a16)))) (q (q (q (w 0x5a003c027012a 0x11400e8011088e 0x15c4bf81850196 0x441a880890ab6) (w 0xdac01981d9000e 0x8a00bc049003a 0x25fc10981890412 0xe04213833d068e)) (q (w 0xf3c097875b0ff2 0x1c00e81d900ae 0x4422382070a7a 0x6e285801709ce) (w 0x169440f80430031 0x88c00d879f1006 0x442238007003a 0x254002801709ce))) (q (q (w 0x6e00280930033 0x1f8c01f80430071 0x11c0018041058a 0x88c003801d05f2) (w 0x6400d8011002e 0xd8c03e4007812a 0x18c005801f001a 0x72a005c5bd0a52)) (q (w 0x1ab2008c565000e 0x63c1f4401780d6 0x6e00384f48033 0x7603485290655) (w 0x160c0b0857b0481 0x2740eb85731076 0x2c03c82990bfe 0x1bbc37585e10932)))))) (q (q (q (q (q (w 0x130c05783c10d3a 0x16c03580cb00ae 0xf54007400b8112 0x2c06586ef0dd2) (w 0x84044805d003a 0x4fa005c11d0036 0xbec373400f800e 0x73c008401d800a)) (q (w 0x8642e0401183aa 0xdfc05782990022 0x4602b83cd0dd6 0xc2405c810908b1) (w 0x10e400886e907aa 0xcdc006828b056e 0x139c01e869d00b2 0xbec0028839093e))) (q (q (w 0x46222800f003a 0x1e410a812d0b81 0x16c02b85e10b0e 0x2c00882fb0d3a) (w 0x1ac02d801b001e 0x52005c0950e4e 0x18d42e64011807a 0x1bcc08980110bda)) (q (w 0x1c005806b0d5a 0x9e4079401180ae 0x5604d863102ae 0x161c2f0863d07f9) (w 0x1a2401686ef0d3a 0x76035800b06d6 0x92422d810d054d 0x1ccc06880550832)))) (q (q (q (w 0x18f40f984390c2e 0xd740ab806b0a5e 0x1404d8631001a 0x17a431a85c8803f) (w 0x32c044801f0d52 0x2c00a806b003a 0x3c04a80570022 0xf415883e48017)) (q (w 0x5e00380168023 0xba00ec84d00ad 0x4cc1f6841d0366 0x170402b84d903f2) (w 0x8541098185039a 0x224050810100f2 0x15c26383cf025e 0xfbc0fc85c0803f))) (q (q (w 0x17fc00e86e9003e 0x4bc34486e700ea 0xbec0028057079e 0x6e00d800b00b6) (w 0x6a00ec3cf00ad 0x6e003813f012a 0x3429e88c70c19 0x18c408980cb0026)) (q (w 0x1a5437984990136 0x111c38d870b012a 0x6c103800b003a 0x4e0028057000e) (w 0x5aa00fc05f00ad 0x5400f868d103e 0x224002807b003a 0x12dc009809500f6))))) (q (q (q (q (w 0x4a00fc01b0016 0x9ea009c0951056 0xa042e24021800a 0x1c2011c0050bca) (w 0x9a41b980a9061a 0x207c0cc8189056a 0x8c0b583ef09e6 0x55c006828b06ba)) (q (w 0x7404d8631002a 0x22441c800700ae 0x2c04a84470042 0x3c009801f0036) (w 0x340a28026801b 0x4e00a8016801f 0xefc2b983d90475 0x15c00e8447073e))) (q (q (w 0x1942264015800a 0x4c401282690b1a 0x1c1f7801d023e 0x23c004401780ae) (w 0x2a408380bf02c6 0x5400b820104d2 0x55c0c281a30516 0x1ac04d816b0022)) (q (w 0x641b58047007a 0x12e40078013007e 0x2c1f78499003a 0x9c06580890126) (w 0x1c02b800d027e 0x2540014005800a 0xb54001c005001a 0x1c17c8000800b)))) (w 0x3000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h74 h75 h76 h80 h100 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u68 := (R (R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80) u108 108)
  have u28 := (R u92 Z1394 92)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1599,Z2778,Z3972⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u121 Z2935 121),Z4050⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),Z3206,Z4140⟩,⟨(R u85 Z1481 85),Z2511,Z3644,(R u85 Z1481 85)⟩⟩,⟨⟨Z406,(R u37 (R u1 Z1672 1) 37),Z2812,Z3992⟩,⟨(R (R Z930 u66 66) u84 84),(R u101 Z1997 101),(R u57 Z2952 57),Z4071⟩,⟨Z1191,Z2358,Z3260,Z4164⟩,⟨Z1519,Z2606,Z3810,Z1519⟩⟩,⟨⟨Z645,(R Z1787 u36 36),Z2850,Z4014⟩,⟨(R (R (R Z1013 u4 4) u28 28) u148 148),(R u100 Z2054 100),(R u57 Z3012 57),Z4092⟩,⟨(R u57 Z1245 57),Z2388,Z3317,(R u57 Z1245 57)⟩,⟨Z1546,Z2651,(R (R Z3908 u72 72) u107 107),Z1546⟩⟩,⟨⟨Z724,(R u101 Z1895 101),(R u57 Z2915 57),(R Z4032 u84 84)⟩,⟨(R u21 Z1077 21),(R (R Z2165 u74 74) u108 108),(R u121 Z3144 121),Z4122⟩,⟨(R (R Z1362 u28 28) u155 155),Z2418,Z3491,(R (R Z1362 u28 28) u155 155)⟩,⟨Z1565,(R u37 (R u21 Z2719 21) 37),(R Z3951 u107 107),Z1565⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1609,Z2793,Z3977⟩,⟨(R u85 (R u65 Z868 65) 85),Z1957,(R u121 Z2939 121),(R Z4055 u107 107)⟩,⟨(R u85 Z1156 85),(R u101 Z2320 101),Z3210,Z4146⟩,⟨Z1504,Z2560,Z3663,Z1504⟩⟩,⟨⟨Z465,(R u101 (R u65 Z1698 65) 101),Z2823,(R Z3998 u107 107)⟩,⟨Z941,Z2011,(R u121 Z2977 121),Z4075⟩,⟨Z1196,Z2366,Z3292,Z1196⟩,⟨Z1527,(R Z2616 u179 179),Z3823,Z1527⟩⟩,⟨⟨Z657,(R u100 Z1847 100),Z2862,(R Z4018 u84 84)⟩,⟨(R u21 Z1053 21),(R u57 Z2076 57),(R u121 Z3038 121),Z4096⟩,⟨(R u121 Z1277 121),Z2395,Z3323,(R u121 Z1277 121)⟩,⟨Z1550,(R u60 Z2658 60),(R Z3914 u72 72),Z1550⟩⟩,⟨⟨Z734,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4036⟩,⟨(R u21 Z1085 21),(R (R Z2169 u74 74) u108 108),Z3167,(R Z4126 u107 107)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z2434 u107 107),Z3521,(R (R Z1366 u28 28) u155 155)⟩,⟨Z1571,(R u101 (R u85 Z2745 85) 101),Z3957,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2797,(R Z3982 u84 84)⟩,⟨Z894,(R u37 Z1961 37),(R u121 Z2943 121),Z4061⟩,⟨(R u85 Z1167 85),Z2335,Z3231,Z4152⟩,⟨Z1511,(R Z2567 u178 178),Z3694,Z1511⟩⟩,⟨⟨Z479,Z1729,Z2832,Z4002⟩,⟨Z946,Z2031,(R u121 Z2981 121),Z4082⟩,⟨Z1201,Z2370,Z3299,Z1201⟩,⟨Z1536,Z2642,Z3866,Z1536⟩⟩,⟨⟨Z671,(R u100 (R u68 Z1860 68) 100),(R (R Z2884 u64 64) u184 184),(R Z4023 u84 84)⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),(R u57 Z3111 57),Z4102⟩,⟨(R (R Z1310 u28 28) u154 154),Z2401,Z3412,(R (R Z1310 u28 28) u154 154)⟩,⟨Z1556,Z2674,Z3942,Z1556⟩⟩,⟨⟨Z780,(R u37 Z1908 37),(R u57 Z2927 57),Z4041⟩,⟨(R u85 Z1107 85),Z2181,(R (R Z3181 u64 64) u190 190),(R Z4131 u107 107)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z2482 u108 108),Z3598,(R u92 (R u76 Z1426 76) 92)⟩,⟨Z1586,Z2765,Z3962,Z1586⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 Z1650 92),Z2803,Z3986⟩,⟨Z899,(R u101 Z1987 101),(R u60 (R u57 Z2948 57) 60),Z4066⟩,⟨Z1182,Z2348,(R (R Z3235 u64 64) u191 191),Z4159⟩,⟨Z1515,Z2591,Z3756,Z1515⟩⟩,⟨⟨Z529,(R u100 Z1752 100),Z2840,Z4008⟩,⟨(R (R Z983 u67 67) u84 84),Z2045,(R u60 (R u57 Z3002 57) 60),Z4086⟩,⟨(R (R Z1229 u72 72) u84 84),Z2374,Z3306,(R (R Z1229 u72 72) u84 84)⟩,⟨Z1541,Z2646,(R (R Z3900 u72 72) u84 84),Z1541⟩⟩,⟨⟨Z707,(R u101 Z1890 101),Z2908,(R Z4027 u84 84)⟩,⟨(R u85 Z1068 85),(R u44 Z2130 44),(R u121 Z3132 121),Z4117⟩,⟨(R u92 Z1316 92),Z2411,Z3427,(R u92 Z1316 92)⟩,⟨Z1560,(R (R Z2695 u84 84) u124 124),Z3946,Z1560⟩⟩,⟨⟨Z793,(R u101 Z1933 101),(R u121 Z2931 121),Z4045⟩,⟨(R u85 Z1112 85),(R u60 (R u44 Z2226 44) 60),Z3200,Z4135⟩,⟨(R u21 Z1462 21),(R (R Z2486 u80 80) u108 108),Z3635,(R u21 Z1462 21)⟩,⟨Z1595,Z2770,Z3966,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1600,Z2790,Z3973⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u121 Z2936 121),Z4051⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3207,Z4141⟩,⟨(R u85 Z1487 85),(R u121 Z2516 121),Z3649,(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 (R u1 Z1677 1) 37),Z2813,Z3995⟩,⟨(R (R Z932 u66 66) u84 84),(R u101 Z1998 101),(R u57 Z2953 57),Z4072⟩,⟨Z1193,Z2359,Z3261,Z4167⟩,⟨Z1520,Z2610,Z3816,Z1520⟩⟩,⟨⟨Z648,(R Z1788 u36 36),Z2855,Z4015⟩,⟨(R (R (R Z1014 u4 4) u28 28) u148 148),Z2064,(R u57 Z3014 57),Z4093⟩,⟨(R u57 Z1248 57),Z2390,Z3318,(R u57 Z1248 57)⟩,⟨Z1547,(R u60 Z2652 60),(R Z3909 u72 72),Z1547⟩⟩,⟨⟨Z728,(R u101 Z1896 101),(R u57 Z2918 57),(R Z4033 u84 84)⟩,⟨(R u21 Z1080 21),(R (R Z2166 u74 74) u108 108),(R u121 Z3150 121),Z4123⟩,⟨(R (R Z1363 u28 28) u155 155),Z2424,Z3501,(R (R Z1363 u28 28) u155 155)⟩,⟨Z1566,(R u37 (R u21 Z2720 21) 37),Z3952,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1614,Z2794,Z3979⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u121 Z2940 121),Z4056⟩,⟨(R u85 Z1157 85),Z2325,Z3211,Z4147⟩,⟨Z1506,(R Z2562 u178 178),Z3668,Z1506⟩⟩,⟨⟨Z469,(R u101 (R u65 Z1703 65) 101),Z2824,Z3999⟩,⟨Z943,Z2019,(R u121 Z2978 121),Z4077⟩,⟨Z1197,Z2367,Z3293,Z1197⟩,⟨Z1529,(R Z2618 u179 179),Z3824,Z1529⟩⟩,⟨⟨Z660,(R u100 (R u68 Z1854 68) 100),Z2863,(R Z4019 u84 84)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R u121 Z3040 121),Z4099⟩,⟨(R u121 Z1280 121),Z2398,Z3325,(R u121 Z1280 121)⟩,⟨Z1552,Z2660,(R Z3916 u72 72),Z1552⟩⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z1905,(R u57 Z2924 57),Z4037⟩,⟨(R u85 Z1103 85),(R u44 Z2172 44),Z3178,(R Z4127 u107 107)⟩,⟨(R Z1393 u75 75),Z2435,Z3522,(R Z1393 u75 75)⟩,⟨Z1572,(R u101 (R u85 Z2746 85) 101),Z3959,Z1572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2798,Z3983⟩,⟨Z896,(R u37 Z1970 37),(R u121 Z2944 121),Z4063⟩,⟨(R u85 Z1168 85),Z2339,(R (R Z3232 u64 64) u191 191),Z4154⟩,⟨Z1512,Z2588,Z3742,Z1512⟩⟩,⟨⟨(R Z481 u12 12),(R Z1734 u36 36),Z2837,Z4003⟩,⟨Z954,(R Z2033 u36 36),(R u121 Z2982 121),(R Z4083 u107 107)⟩,⟨Z1202,Z2371,Z3300,Z1202⟩,⟨Z1537,Z2643,Z3868,Z1537⟩⟩,⟨⟨Z684,(R (R u100 Z1865 100) u108 108),(R (R Z2885 u64 64) u184 184),(R (R Z4024 u84 84) u107 107)⟩,⟨(R u85 Z1064 85),(R Z2112 u107 107),(R u57 Z3112 57),(R Z4114 u107 107)⟩,⟨(R (R Z1311 u28 28) u154 154),Z2402,Z3415,(R (R Z1311 u28 28) u154 154)⟩,⟨Z1557,(R u100 Z2676 100),(R Z3943 u84 84),Z1557⟩⟩,⟨⟨Z785,(R u37 Z1910 37),(R u57 Z2928 57),Z4042⟩,⟨(R u85 Z1108 85),Z2183,(R (R Z3182 u64 64) u190 190),(R Z4132 u107 107)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R Z2483 u80 80) u108 108),Z3602,(R u92 (R u76 Z1432 76) 92)⟩,⟨Z1588,Z2766,(R Z3963 u84 84),Z1588⟩⟩⟩,⟨⟨⟨Z293,(R Z1656 u80 80),Z2804,Z3987⟩,⟨Z903,(R u101 Z1988 101),(R u60 (R u57 Z2949 57) 60),Z4068⟩,⟨Z1187,Z2349,Z3240,Z4160⟩,⟨Z1516,Z2592,Z3769,Z1516⟩⟩,⟨⟨Z531,Z1765,Z2841,Z4009⟩,⟨(R (R Z985 u67 67) u84 84),(R u100 Z2048 100),(R u60 (R u57 Z3003 57) 60),Z4087⟩,⟨Z1235,Z2379,Z3310,Z1235⟩,⟨Z1542,Z2647,(R Z3901 u72 72),Z1542⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R u101 Z1891 101),Z2909,(R Z4028 u84 84)⟩,⟨(R u85 Z1073 85),Z2135,(R u121 Z3137 121),Z4118⟩,⟨(R Z1339 u74 74),Z2412,Z3430,(R Z1339 u74 74)⟩,⟨Z1561,Z2700,Z3947,Z1561⟩⟩,⟨⟨Z797,(R u101 Z1934 101),(R u121 Z2932 121),Z4046⟩,⟨Z1128,(R u60 (R u44 Z2229 44) 60),Z3201,Z4136⟩,⟨(R Z1470 u157 157),(R (R Z2487 u80 80) u108 108),Z3637,(R Z1470 u157 157)⟩,⟨Z1596,Z2771,Z3967,Z1596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1601,Z2791,Z3975⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),(R u121 Z2937 121),Z4052⟩,⟨(R u21 Z1142 21),(R u101 Z2316 101),Z3208,Z4143⟩,⟨Z1500,Z2537,Z3651,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R u37 (R u1 Z1678 1) 37),Z2814,Z3996⟩,⟨(R (R Z933 u66 66) u84 84),(R u101 Z2000 101),(R u57 Z2955 57),Z4073⟩,⟨Z1194,Z2361,Z3262,Z1194⟩,⟨Z1521,Z2613,Z3817,Z1521⟩⟩,⟨⟨Z651,(R u100 Z1797 100),Z2856,Z4016⟩,⟨(R (R (R Z1015 u4 4) u28 28) u148 148),(R u57 Z2070 57),(R u57 Z3015 57),Z4094⟩,⟨(R u57 Z1251 57),Z2392,Z3321,(R u57 Z1251 57)⟩,⟨Z1548,Z2654,(R Z3910 u72 72),Z1548⟩⟩,⟨⟨Z730,(R u101 Z1898 101),(R u57 Z2921 57),Z4034⟩,⟨(R u21 Z1081 21),(R (R Z2167 u74 74) u108 108),Z3155,(R Z4124 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2428,Z3517,(R (R Z1364 u28 28) u155 155)⟩,⟨Z1569,(R u101 (R u85 Z2736 85) 101),Z3953,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1620,Z2795,Z3980⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u121 Z2941 121),Z4057⟩,⟨(R u85 Z1158 85),Z2329,Z3225,Z4149⟩,⟨Z1507,(R Z2563 u178 178),Z3670,Z1507⟩⟩,⟨⟨Z476,(R u101 (R u65 Z1704 65) 101),Z2829,Z4000⟩,⟨Z944,Z2021,(R u121 Z2979 121),Z4078⟩,⟨Z1199,Z2368,Z3294,Z1199⟩,⟨Z1530,(R Z2619 u179 179),Z3825,Z1530⟩⟩,⟨⟨(R Z668 u69 69),(R u100 Z1856 100),(R (R Z2880 u64 64) u184 184),(R Z4020 u84 84)⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3105,Z4100⟩,⟨Z1288,Z2399,Z3327,Z1288⟩,⟨Z1553,(R u60 Z2662 60),(R Z3917 u72 72),Z1553⟩⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R u37 Z1906 37),(R u57 Z2925 57),Z4039⟩,⟨(R u85 Z1104 85),(R u44 Z2177 44),(R (R Z3179 u64 64) u190 190),(R Z4128 u107 107)⟩,⟨(R u92 Z1421 92),Z2437,Z3524,(R u92 Z1421 92)⟩,⟨Z1577,Z2753,Z3960,Z1577⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2799,Z3984⟩,⟨Z897,(R u37 Z1972 37),(R u121 Z2945 121),Z4064⟩,⟨(R u85 Z1169 85),Z2345,(R (R Z3233 u64 64) u191 191),Z4155⟩,⟨Z1513,Z2589,Z3752,Z1513⟩⟩,⟨⟨Z524,(R u100 Z1749 100),Z2838,Z4004⟩,⟨Z962,(R u100 Z2042 100),(R u60 (R u57 Z3000 57) 60),(R Z4084 u107 107)⟩,⟨Z1217,Z2372,Z3304,Z1217⟩,⟨Z1539,Z2644,(R Z3896 u72 72),Z1539⟩⟩,⟨⟨Z687,(R u37 (R Z1888 u5 5) 37),Z2906,(R Z4025 u84 84)⟩,⟨(R u85 Z1065 85),Z2117,(R u57 Z3117 57),Z4115⟩,⟨(R (R Z1312 u28 28) u154 154),Z2404,Z3417,(R (R Z1312 u28 28) u154 154)⟩,⟨Z1558,(R u100 Z2679 100),Z3944,Z1558⟩⟩,⟨⟨Z787,(R u37 Z1911 37),(R (R u57 Z2929 57) u185 185),Z4043⟩,⟨(R u85 Z1109 85),Z2188,(R (R Z3184 u64 64) u190 190),Z4133⟩,⟨(R (R u92 (R Z1442 u84 84) 92) u124 124),(R (R Z2484 u80 80) u108 108),Z3606,(R (R u92 (R Z1442 u84 84) 92) u124 124)⟩,⟨Z1589,Z2767,Z3964,Z1589⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1659,Z2806,Z3988⟩,⟨Z906,(R u101 Z1995 101),(R u60 (R u57 Z2950 57) 60),(R Z4069 u107 107)⟩,⟨Z1188,Z2351,Z3258,Z4161⟩,⟨Z1517,Z2593,Z3773,Z1517⟩⟩,⟨⟨Z532,Z1782,Z2842,Z4010⟩,⟨Z990,(R u100 Z2049 100),(R u57 Z3010 57),Z4088⟩,⟨(R u57 Z1239 57),Z2382,(R Z3312 u124 124),(R u57 Z1239 57)⟩,⟨Z1544,Z2648,(R Z3905 u72 72),Z1544⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R u101 Z1892 101),Z2910,(R Z4029 u84 84)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2142 u170 170),(R u121 Z3138 121),Z4119⟩,⟨Z1341,Z2416,Z3473,Z1341⟩,⟨Z1562,(R u37 (R u21 Z2710 21) 37),Z3948,Z1562⟩⟩,⟨⟨(R Z799 u12 12),(R u101 Z1936 101),(R u121 Z2933 121),Z4048⟩,⟨Z1129,(R u60 (R u44 Z2235 44) 60),Z3204,Z4137⟩,⟨(R u85 Z1475 85),Z2488,Z3639,(R u85 Z1475 85)⟩,⟨Z1597,Z2776,Z3970,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1606,Z2792,Z3976⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u121 Z2938 121),Z4054⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),Z3209,Z4144⟩,⟨Z1501,Z2541,Z3661,Z1501⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R u101 (R u65 Z1692 65) 101),Z2815,(R Z3997 u107 107)⟩,⟨Z936,Z2009,(R u57 Z2956 57),Z4074⟩,⟨Z1195,Z2362,Z3263,Z1195⟩,⟨Z1525,(R Z2615 u179 179),Z3820,Z1525⟩⟩,⟨⟨Z656,(R (R Z1817 u67 67) u107 107),Z2859,(R Z4017 u84 84)⟩,⟨(R u21 Z1049 21),(R u57 Z2074 57),(R u121 Z3036 121),Z4095⟩,⟨(R u121 Z1271 121),Z2394,Z3322,(R u121 Z1271 121)⟩,⟨Z1549,(R u60 Z2656 60),(R Z3913 u72 72),Z1549⟩⟩,⟨⟨Z731,(R u101 Z1901 101),(R u57 Z2922 57),Z4035⟩,⟨(R u21 Z1083 21),(R Z2168 u74 74),Z3158,(R Z4125 u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z2430 u107 107),Z3519,(R (R Z1365 u28 28) u155 155)⟩,⟨Z1570,(R u101 (R u85 Z2742 85) 101),Z3956,Z1570⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2796,(R Z3981 u84 84)⟩,⟨Z883,(R u37 Z1960 37),(R u121 Z2942 121),Z4060⟩,⟨(R u85 Z1166 85),Z2332,Z3228,Z4150⟩,⟨Z1510,(R Z2565 u178 178),Z3689,Z1510⟩⟩,⟨⟨Z478,Z1712,Z2830,Z4001⟩,⟨Z945,Z2027,(R u121 Z2980 121),Z4081⟩,⟨Z1200,Z2369,Z3298,Z1200⟩,⟨Z1533,Z2641,Z3854,Z1533⟩⟩,⟨⟨(R Z670 u69 69),(R u100 (R u68 Z1857 68) 100),(R (R Z2881 u64 64) u184 184),(R Z4021 u84 84)⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),(R u57 Z3106 57),Z4101⟩,⟨(R (R Z1309 u28 28) u154 154),Z2400,Z3328,(R (R Z1309 u28 28) u154 154)⟩,⟨Z1554,(R u60 Z2665 60),Z3940,Z1554⟩⟩,⟨⟨(R (R Z775 u75 75) u80 80),(R u37 Z1907 37),(R u57 Z2926 57),(R Z4040 u107 107)⟩,⟨(R u85 Z1106 85),(R u44 Z2179 44),(R (R Z3180 u64 64) u190 190),(R Z4129 u107 107)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2464,Z3525,(R u92 (R u76 Z1423 76) 92)⟩,⟨Z1583,Z2764,Z3961,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 Z1637 92),Z2802,Z3985⟩,⟨Z898,(R u101 Z1986 101),(R u60 (R u57 Z2947 57) 60),Z4065⟩,⟨(R u85 Z1171 85),Z2346,(R (R Z3234 u64 64) u191 191),Z4158⟩,⟨Z1514,Z2590,Z3755,Z1514⟩⟩,⟨⟨Z528,(R u100 Z1750 100),Z2839,Z4007⟩,⟨Z980,(R u100 Z2043 100),(R u60 (R u57 Z3001 57) 60),Z4085⟩,⟨Z1223,Z2373,Z3305,Z1223⟩,⟨Z1540,Z2645,(R Z3899 u72 72),Z1540⟩⟩,⟨⟨Z690,(R u101 Z1889 101),Z2907,(R Z4026 u84 84)⟩,⟨(R u85 Z1066 85),(R u44 Z2118 44),(R u57 Z3118 57),Z4116⟩,⟨(R (R Z1314 u28 28) u154 154),Z2406,Z3425,(R (R Z1314 u28 28) u154 154)⟩,⟨Z1559,(R u100 Z2685 100),Z3945,Z1559⟩⟩,⟨⟨Z791,(R u37 Z1913 37),(R u121 Z2930 121),Z4044⟩,⟨(R u85 Z1111 85),(R Z2196 u171 171),Z3198,Z4134⟩,⟨(R u21 Z1449 21),(R Z2485 u80 80),Z3632,(R u21 Z1449 21)⟩,⟨Z1592,Z2768,Z3965,Z1592⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u37 (R u1 Z1666 1) 37),Z2811,Z3991⟩,⟨Z927,(R u101 Z1996 101),(R u57 Z2951 57),Z4070⟩,⟨Z1189,Z2356,Z3259,Z4163⟩,⟨Z1518,Z2594,Z3774,Z1518⟩⟩,⟨⟨(R Z534 u12 12),Z1785,Z2849,Z4013⟩,⟨(R (R Z1011 u28 28) u148 148),Z2051,(R u57 Z3011 57),Z4090⟩,⟨(R u57 Z1242 57),Z2385,(R Z3315 u124 124),(R u57 Z1242 57)⟩,⟨Z1545,(R u60 Z2649 60),(R Z3907 u72 72),Z1545⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R u101 Z1894 101),Z2911,(R Z4030 u84 84)⟩,⟨Z1076,(R Z2164 u108 108),(R u121 Z3143 121),Z4120⟩,⟨Z1358,Z2417,Z3488,Z1358⟩,⟨Z1563,(R u37 (R u21 Z2716 21) 37),Z3950,Z1563⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u121 Z2934 121),Z4049⟩,⟨(R u21 Z1131 21),Z2276,Z3205,Z4139⟩,⟨(R u85 Z1478 85),(R u57 Z2490 57),Z3641,(R u85 Z1478 85)⟩,⟨Z1598,Z2777,(R Z3971 u107 107),Z1598⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
