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
private def s2743904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560312827956) (lf 57349) (lf 57349)) (lf 35737416605737) (lf 1695823) (lf 1007667)) (node (node (lf 113811198713999) (lf 15435874390) (lf 113811198713999) (lf 113811198713999)) (lf 31339772813353) (lf 4501428942933745877018) (lf 68727732019261)) (node (lf 122058542669978) (lf 9298010295745849426076) (lf 6913040483) (lf 3195179)) (node (lf 22542605918217) (lf 1630403) (lf 68727060930605) (lf 15771861020))) (node (node (node (lf 1122437) (lf 125356540198966) (lf 1122437) (lf 1122437)) (lf 132503030833321) (lf 16040714383) (lf 2056371)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 12416622761) (lf 105180088500219139439820828) (lf 69826438225983)) (node (lf 1351843) (lf 69823216672815) (lf 56631493189671) (lf 3342667)) (node (lf 8560118009301034123400) (lf 56630687948871) (lf 8855504637150434525356) (lf 15771877406))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 3691405331) (lf 132506252353741) (lf 16980549813)) (node (lf 14295474309) (lf 33539064504349) (lf 9298167940976811278492) (lf 141304359002305)) (node (lf 125906229469349) (lf 140200551866527) (lf 7584161895) (lf 3342703)) (node (lf 7315234853) (lf 127557309087880) (lf 140203907735759) (lf 704547))) (node (node (node (lf 11342520455) (lf 16107724912) (lf 11342520455) (lf 11342520455)) (lf 1499191) (lf 522468140014780484) (lf 17114783927)) (node (lf 120407194820755) (lf 139101174472891) (lf 123710025097375) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 106115691421873) (lf 16175145129) (lf 131951059927056)) (node (lf 7449600047) (lf 7315529805) (lf 132507192074417) (lf 11274838056)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 35737416572945) (lf 6375989319) (lf 4501537042519412064306)) (node (node (lf 927837190414786694) (lf 16912449622) (lf 927837190414786694) (lf 927837190414786694)) (lf 3825655849) (lf 16846151899) (lf 563017031415988284)) (node (lf 35736342749201) (lf 35738356244511) (lf 4280131071041755430980) (lf 3326251)) (node (lf 3837174995301750325256) (lf 55531042086981) (lf 110016824881924623630434348) (lf 10940039198))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 132504104607913) (lf 62127843434513) (lf 9224480056518695862450)) (node (node (lf 1286291) (lf 138553901154406) (lf 1286291) (lf 1286291)) (lf 4228341811) (lf 139103053766869) (lf 572024230268092478)) (node (lf 1351717) (lf 96114251522628260181950494) (lf 4353900032388126785574) (lf 3178845)) (node (lf 1417379) (lf 15503843527) (lf 69826572574823) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 12282388627) (lf 16174948497) (lf 2023543)) (node (lf 47830836371475) (lf 35738221977629) (lf 69825498701911) (lf 141304224686305)) (node (lf 6641602578041397330052) (lf 140200551768223) (lf 62129454227497) (lf 85771570872336)) (node (lf 15906250925) (lf 1679555) (lf 140203773452463) (lf 15302156388))) (node (node (node (lf 11342585993) (lf 17047249022) (lf 11342585993) (lf 11342585993)) (lf 4353710855362368126998) (lf 1098999269653364932) (lf 8389615707)) (node (lf 33537319477275) (lf 106115557138605) (lf 1008928926708908190) (lf 3178761)) (node (lf 100616656707719) (lf 141300197728433) (lf 909419) (lf 10940022812)) (node (lf 16040468655) (lf 7315628109) (lf 9445818464107210014896) (lf 123156577386536)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 14966989007) (lf 2007251)) (node (node (lf 44533509398537) (lf 15033262176) (lf 44533509398537) (lf 44533509398537)) (lf 4362543145) (lf 1810525) (lf 139104127525053)) (node (lf 53328528777233) (lf 69823350956087) (lf 130307497435301) (lf 3195205)) (node (lf 97318121824393) (lf 13758931077) (lf 132507057823917) (lf 105563719991326))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 8855301943827497320616) (lf 16174948559) (lf 958517)) (node (node (lf 14295474323) (lf 16912449643) (lf 14295474323) (lf 14295474323)) (lf 12685107355) (lf 123709890928797) (lf 9445881521099734106334)) (node (lf 55528894308389) (lf 106115691372719) (lf 8781695141208057757862) (lf 3228003)) (node (lf 1532079) (lf 14027382981) (lf 69826572574767) (lf 12215148598))) (node (node (node (lf 22541129293831) (lf 15033983072) (lf 22541129293831) (lf 22541129293831)) (lf 4279914871868140961828) (lf 6107603027) (lf 974903)) (node (lf 47832446984199) (lf 68723839311901) (lf 69825364418639) (lf 1157564759124345056)) (node (lf 30239724216359) (lf 1581121) (lf 15638257893) (lf 98965710602256)) (node (lf 12684992653) (lf 1794255) (lf 9372022478413690945710) (lf 1925283))) (node (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 855785096552530086) (lf 52232641372183) (lf 17114833147)) (node (lf 52229017165851) (lf 139101174472877) (lf 141302345490653) (lf 3326231)) (node (lf 127005875364007) (lf 1153027620231151792) (lf 1958123) (lf 105563585773596)) (node (lf 12819226767) (lf 14027432077) (lf 9445818463007429755056) (lf 15771959336)))) (node (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 132504104607919) (lf 16040714439) (lf 2023635)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953526455) (lf 68725987057693) (lf 9445872513899808129212)) (node (lf 303139) (lf 34638576148511) (lf 9003056068993060733092) (lf 3162443)) (node (lf 6789194545579406164104) (lf 125908377247941) (lf 139104127590605) (lf 10603905054))) (node (node (node (lf 4764803079) (lf 125357211287616) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 132505178595473) (lf 7852564533)) (node (node (lf 1745053) (lf 138554572243056) (lf 1745053) (lf 1745053)) (lf 1548349) (lf 139103053717709) (lf 9445881518900173848766)) (node (lf 88255274378863047984037892) (lf 140200686117039) (lf 1908841) (lf 3309933)) (node (lf 1053944579064430754) (lf 127557309087940) (lf 110621361574202983892762670) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 522450545882341412) (lf 14698586323) (lf 7986798679)) (node (lf 32437673631771) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3162371)) (node (lf 56627600613383) (lf 292768064666533936) (lf 15638257833) (lf 116557896908816)) (node (lf 4228259887) (lf 1053962173398220994) (lf 508967238281003056) (lf 17046986878))) (node (node (node (lf 87420906365063) (lf 138552693194836) (lf 87420906365063) (lf 87420906365063)) (lf 1107989974287311014) (lf 794711) (lf 17114816699)) (node (lf 105014032031887) (lf 139100905971869) (lf 1153045214564942032) (lf 3211559)) (node (lf 8486322024707295297670) (lf 565315) (lf 68727060930661) (lf 10469687324)) (node (lf 35737416622121) (lf 15906611405) (lf 974931) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 12080300084) (lf 155655) (lf 155655)) (lf 26941055115281) (lf 5436465223) (lf 811091)) (node (node (lf 96217938911367) (lf 876630) (lf 96217938911367) (lf 96217938911367)) (lf 3825655861) (lf 14967087323) (lf 68726792364093)) (node (lf 122058542669966) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 26940786663433) (lf 1728707) (lf 68726792429645) (lf 131951865233436))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 369322658980085779) (lf 139653278580836) (lf 369322658980085779) (lf 369322658980085779)) (lf 12953526441) (lf 123709890978005) (lf 572024230805094494)) (node (lf 1368227) (lf 69823216672799) (lf 61029808136231) (lf 3178833)) (node (lf 8560118009301034107016) (lf 56630687883271) (lf 9298240007368015970476) (lf 131951999451166))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 12282405043) (lf 123709085556881) (lf 16443547861)) (node (lf 14295670941) (lf 68723570860085) (lf 9298154428528259072156) (lf 141304358904033)) (node (lf 125905424130181) (lf 105015642808479) (lf 62129454243881) (lf 3252619)) (node (lf 11879686309) (lf 127557309071496) (lf 140203907735727) (lf 1335382))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 34638307581975) (lf 14832804051) (lf 16577781943)) (node (lf 120409073901723) (lf 103916399665309) (lf 140202833862815) (lf 3260675)) (node (lf 100617059377319) (lf 141300197744825) (lf 1080992019110461608) (lf 139647641436176)) (node (lf 11879702695) (lf 5436448781) (lf 141303419314353) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 62126769446953) (lf 7449731143) (lf 2023669)) (node (node (lf 927837191354310790) (lf 17046683734) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737953542185) (lf 14967070875) (lf 563017030879117372)) (node (lf 53328528793617) (lf 69823350956091) (lf 4280131071041755430948) (lf 3178813)) (node (lf 3837174995301750308872) (lf 11953868503918561476612) (lf 110016824868412175078228012) (lf 92369580261406))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 132503030800529) (lf 62127843418129) (lf 1024117)) (node (node (lf 1482899) (lf 139653412798566) (lf 1482899) (lf 1482899)) (lf 8254906427) (lf 121510733455517) (lf 572022031244836926)) (node (lf 29140078370853) (lf 106115691405495) (lf 4353927054535982366758) (lf 3211615)) (node (lf 1532077) (lf 13893165191) (lf 62129856897103) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 704579) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 132506252353681) (lf 1040503)) (node (lf 47832446984211) (lf 68723839311925) (lf 69825498701855) (lf 141304224686273)) (node (lf 8412490009117514285188) (lf 9371810785588751548574) (lf 7047258153) (lf 86871082516496)) (node (lf 12684992677) (lf 1794253) (lf 140203773255855) (lf 15436374118))) (node (node (node (lf 1187977) (lf 14227783764) (lf 1187977) (lf 1187977)) (lf 4353683833214512447510) (lf 6376054855) (lf 8389615675)) (node (lf 51131384602653) (lf 106115557138589) (lf 1144036915530023070) (lf 3211543)) (node (lf 127005875314855) (lf 141300197695665) (lf 876643) (lf 92369446043676)) (node (lf 12819226791) (lf 14027432133) (lf 8892402629997261095088) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 16040730831) (lf 2007219)) (node (node (lf 97316511015049) (lf 15772418144) (lf 97316511015049) (lf 97316511015049)) (lf 106115288719541) (lf 68725718605909) (lf 9445872513900345131228)) (node (lf 53330676293661) (lf 35738356146207) (lf 9003074085041039229124) (lf 3211591)) (node (lf 128104984289447) (lf 15369674949) (lf 139104396091597) (lf 10603749406))) (node (node (node (lf 1105927) (lf 116561118134336) (lf 1105927) (lf 1105927)) (lf 8855234388183685070992) (lf 14027448465) (lf 8389566565)) (node (node (lf 14295670931) (lf 16913358972) (lf 14295670931) (lf 14295670931)) (lf 12819325083) (lf 139103322218701) (lf 9445881521099734106302)) (node (lf 55528088969221) (lf 106115691372703) (lf 9076843046387410583718) (lf 3309923)) (node (lf 1925295) (lf 15638077639) (lf 69826438291535) (lf 12885426211))) (node (node (node (lf 22541129293829) (lf 15301640259) (lf 22541129293829) (lf 22541129293829)) (lf 522450545882341426) (lf 5704933395) (lf 8523800679)) (node (lf 10256777031044682629126) (lf 33538661785629) (lf 69825364418591) (lf 1157564759124345024)) (node (lf 56628003282983) (lf 35738356260897) (lf 128108608659625) (lf 105562780467216)) (node (lf 15906349229) (lf 1925327) (lf 1974385) (lf 16107462768))) (node (node (node (lf 112710479093893) (lf 14227955796) (lf 112710479093893) (lf 112710479093893)) (lf 9076653869361651925158) (lf 4353854987594686316566) (lf 16980599003)) (node (lf 34636831121431) (lf 139101174472861) (lf 1153045214564942032) (lf 3293473)) (node (lf 127005875298439) (lf 1153027620231119024) (lf 1925347) (lf 10469531676)) (node (lf 16040583343) (lf 14832738501) (lf 1007733) (lf 131952670539816)))) (node (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 13893165199) (lf 2023603)) (node (node (lf 936845489248256140) (lf 126459138850916) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416639145) (lf 68725718556749) (lf 9335178535360133824700)) (node (lf 319523) (lf 69823216705591) (lf 9003074083391570215076) (lf 3195211)) (node (lf 8560118009301034123428) (lf 125908377182341) (lf 139104127590573) (lf 123155906297886))) (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 15101206733) (lf 7852433461)) (node (node (lf 1482885) (lf 139654083887216) (lf 1482885) (lf 1482885)) (lf 35738222026805) (lf 139103053717661) (lf 9408965512754617893054)) (node (lf 88255274414894044026257412) (lf 140200686117023) (lf 62129454243941) (lf 3342701)) (node (lf 1417261) (lf 114362498449544) (lf 140203907735783) (lf 1597603))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 12416622757) (lf 14295916691) (lf 7986798647)) (node (lf 50029859676187) (lf 95507501207548606221221916) (lf 140202833862875) (lf 3187075)) (node (lf 56628540203047) (lf 292768064666533920) (lf 16175145189) (lf 9664380944)) (node (lf 7449485359) (lf 1679437) (lf 508967238012370992) (lf 98967321215016))) (node (node (node (lf 113809185431687) (lf 139652204838996) (lf 113809185431687) (lf 113809185431687)) (lf 1107989974220161190) (lf 794709) (lf 16846119099)) (node (lf 122608365592719) (lf 139100905906333) (lf 140752589668560) (lf 3227943)) (node (lf 1384489) (lf 581699) (lf 62129722662989) (lf 123155772080156)) (node (lf 26941189333009) (lf 14832738445) (lf 974899) (lf 105565196386356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672361) (lf 6376005711) (lf 811059)) (node (node (lf 113810124955783) (lf 1925206) (lf 113810124955783) (lf 113810124955783)) (lf 35737953558569) (lf 16846135515) (lf 563017031416119388)) (node (lf 35736342749213) (lf 1564735) (lf 15504023779) (lf 3260715)) (node (lf 3837174995301750325284) (lf 1859779) (lf 68726792429613) (lf 138548935098396))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 1712209) (lf 1859763)) (node (node (lf 1269907) (lf 15772467302) (lf 1269907) (lf 1269907)) (lf 864792845495992488) (lf 139103322218715) (lf 572024230805094462)) (node (lf 1466531) (lf 69823216607263) (lf 4353927054535982596166) (lf 3211601)) (node (lf 10994736881380318609442) (lf 12027664488512300269574) (lf 9298226494919463764140) (lf 138549069316126))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 16175079633) (lf 16443547829)) (node (lf 954862087519223940) (lf 68723570860061) (lf 1826911) (lf 141304358904001)) (node (lf 125906229502117) (lf 140200551833775) (lf 7047274537) (lf 3187075)) (node (lf 12685025453) (lf 12175328519692063703106) (lf 132507191861423) (lf 15033172003))) (node (node (node (lf 11342520453) (lf 16913031292) (lf 11342520453) (lf 11342520453)) (lf 2287648496959042666518) (lf 14295916741) (lf 2056315)) (node (lf 981886983818403986) (lf 139100906021045) (lf 140202699612319) (lf 3293443)) (node (lf 96218610196615) (lf 141300197744817) (lf 1925227) (lf 86871887822876)) (node (lf 12819243183) (lf 6241755205) (lf 132506789224625) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 62125695639569) (lf 7449862223) (lf 2056437)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 4362543157) (lf 16846119067) (lf 4612235521360850026556)) (node (lf 53330676293663) (lf 35738356211759) (lf 4280113054993776934948) (lf 3277119)) (node (lf 101716168335525) (lf 14295867589) (lf 139104396091621) (lf 98966650126366))) (node (node (node (lf 1351813) (lf 139650191573046) (lf 1351813) (lf 1351813)) (lf 132504104607889) (lf 12396644407632502292496) (lf 958565)) (node (node (lf 1745043) (lf 16107044971) (lf 1745043) (lf 1745043)) (lf 4501284810151336230938) (lf 123709890928845) (lf 141304358756543)) (node (lf 55528357437477) (lf 106115691405471) (lf 9076870068535266394310) (lf 3293535)) (node (lf 1925293) (lf 15503777927) (lf 62129856897071) (lf 12080930868))) (node (node (node (lf 891803995215036551) (lf 1597526) (lf 891803995215036551) (lf 891803995215036551)) (lf 33538661834789) (lf 8855446076609906966672) (lf 974951)) (node (lf 30238650327047) (lf 35738221912093) (lf 69825364451415) (lf 141304224555201)) (node (lf 8412526040113556504708) (lf 9371810785588483047582) (lf 7584161833) (lf 10939924496)) (node (lf 11611185293) (lf 1925325) (lf 8855513644349823500462) (lf 1925155))) (node (node (node (lf 11342585993) (lf 123159530176596) (lf 11342585993) (lf 11342585993)) (lf 4353710855362368028694) (lf 6376054807) (lf 8523833435)) (node (lf 14832345229) (lf 139101174472885) (lf 1843297) (lf 3227927)) (node (lf 127004935774343) (lf 869299194305118384) (lf 1007723) (lf 98966515908636)) (node (lf 11745419407) (lf 14832771277) (lf 9445818464107209818288) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 14027448463) (lf 2056439)) (node (node (lf 792713258540826760) (lf 131956428636256) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416639157) (lf 68725718605853) (lf 9445872513900345131196)) (node (lf 10625756950164884652048) (lf 69823350956079) (lf 9003074085041039229092) (lf 3227975)) (node (lf 128105521225897) (lf 14295801989) (lf 139104396091565) (lf 13087522846))) (node (node (node (lf 1543577607) (lf 12885606464) (lf 1543577607) (lf 1543577607)) (lf 8855301943827497320592) (lf 132506252353743) (lf 8389566549)) (node (node (lf 1286277) (lf 17046683755) (lf 1286277) (lf 1286277)) (lf 16845889723) (lf 123709890863261) (lf 9445881521099733975230)) (node (lf 55528894341157) (lf 140200686117047) (lf 9076870068535266164902) (lf 3342691)) (node (lf 1532067) (lf 15637995657) (lf 69826438291503) (lf 12886237248))) (node (node (node (lf 1188959098322862084) (lf 15302418532) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 522448346657734692) (lf 6107619411) (lf 8523800663)) (node (lf 1507464) (lf 68723570810925) (lf 69825364353055) (lf 1157564758318907584)) (node (lf 30239321546759) (lf 35738356162593) (lf 16175145191) (lf 9664225296)) (node (lf 1433647) (lf 1794243) (lf 62129856946225) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 15772319828) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974287311026) (lf 6510272597) (lf 16980598971)) (node (lf 52229017165847) (lf 103915996946589) (lf 123709958095056) (lf 3178789)) (node (lf 6715398561535624495238) (lf 1153027620096901296) (lf 2056427) (lf 13087506460)) (node (lf 16040452239) (lf 15906480325) (lf 958515) (lf 138549740404776)))) (node (node (node (node (lf 306264566675865605) (lf 12214517814) (lf 306264566675865605) (lf 306264566675865605)) (lf 106114751766697) (lf 16040845519) (lf 2056419)) (node (node (lf 936845489248256136) (lf 15772450916) (lf 936845489248256136) (lf 936845489248256136)) (lf 106115288703145) (lf 68725718556701) (lf 9445872510601273245884)) (node (lf 417827) (lf 69823216705567) (lf 9003074085041038983332) (lf 3244363)) (node (lf 8560081976655523119240) (lf 8412670172895966150788) (lf 130307497500845) (lf 125354929586206))) (node (node (node (lf 4764917767) (lf 12885778496) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 16174948557) (lf 16980549861)) (node (node (lf 1745029) (lf 139654889193596) (lf 1745029) (lf 1745029)) (lf 35738222026781) (lf 139103053652125) (lf 141304359002353)) (node (lf 95119098552453) (lf 105015911309471) (lf 7047274597) (lf 3211631)) (node (lf 3288703013) (lf 1044949476048404616) (lf 132507192058063) (lf 14227767331))) (node (node (node (lf 11342520455) (lf 1925315) (lf 11342520455) (lf 11342520455)) (lf 12685058213) (lf 1744981) (lf 7986667575)) (node (lf 102815008792731) (lf 106115557187765) (lf 123710025195679) (lf 3195139)) (node (lf 88858040197222780681601030) (lf 292768064398032928) (lf 132506789388457) (lf 123154966773776)) (node (lf 4228243495) (lf 5436448837) (lf 508966138500743216) (lf 100066832859176))) (node (node (node (lf 96217938927759) (lf 15033172054) (lf 96217938927759) (lf 96217938927759)) (lf 1515577) (lf 1794139) (lf 9372081034554964132026)) (node (lf 104464276209806) (lf 7084401006900703232156) (lf 140752589652176) (lf 3309863)) (node (lf 26940786663461) (lf 811075) (lf 62129722662957) (lf 125354795368476)) (node (lf 62125695688745) (lf 15906480269) (lf 1007715) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 35737416605713) (lf 7449747535) (lf 679987)) (node (node (lf 113811198828687) (lf 16107044950) (lf 113811198828687) (lf 113811198828687)) (lf 4362543159) (lf 14832853147) (lf 563017031416119356)) (node (lf 53328528793629) (lf 35738356244535) (lf 1876069) (lf 3309867)) (node (lf 3837174991453258285064) (lf 1613893) (lf 110016382146554406048989228) (lf 139648446742556))) (node (node (node (lf 1155205) (lf 15772074038) (lf 1155205) (lf 1155205)) (lf 132503030833297) (lf 62128917192783) (lf 1728691)) (node (node (lf 1728659) (lf 131956831289446) (lf 1728659) (lf 1728659)) (lf 4228358203) (lf 123709890977949) (lf 572024230804963390)) (node (lf 1859747) (lf 96111964126363120197550110) (lf 4353927054535982596134) (lf 3293521)) (node (lf 1433773) (lf 12027736546106338197510) (lf 1957999) (lf 139648580960286))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 12550856883) (lf 15101206673) (lf 16443416757)) (node (lf 30238650327059) (lf 35738221977645) (lf 69825498701915) (lf 141304358772929)) (node (lf 125906229436549) (lf 140200551833759) (lf 7584161893) (lf 3219847)) (node (lf 11879686285) (lf 1695949) (lf 140203773452495) (lf 15033720928))) (node (node (node (lf 1122437) (lf 17046683715) (lf 1122437) (lf 1122437)) (lf 4353710855362368127014) (lf 14832804037) (lf 8523849851)) (node (lf 1286173) (lf 139100906021021) (lf 140202699514015) (lf 3350935)) (node (lf 127005338443943) (lf 106115557171377) (lf 893035) (lf 10469269532)) (node (lf 11879702671) (lf 7315497029) (lf 9445818464107210014928) (lf 11274993704)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 14027448519) (lf 2007267)) (node (node (lf 44532435656713) (lf 126458870415456) (lf 44532435656713) (lf 44532435656713)) (lf 3825639465) (lf 9224371956933029675162) (lf 563013732344234044)) (node (lf 35736342732817) (lf 35738356211743) (lf 130307766132901) (lf 3178821)) (node (lf 101716705222823) (lf 15369609413) (lf 132507057823949) (lf 100066161770526))) (node (node (node (lf 1613957) (lf 12885450816) (lf 1613957) (lf 1613957)) (lf 7084346957107568115856) (lf 15101206735) (lf 958549)) (node (node (lf 12147990675) (lf 16108052592) (lf 12147990675) (lf 12147990675)) (lf 12819341499) (lf 139103322218709) (lf 140204578824383)) (node (lf 29139809902597) (lf 140200686117051) (lf 9076870068535266394278) (lf 3318163)) (node (lf 1433763) (lf 1035941177349128326) (lf 69826572574799) (lf 12214255651))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 270246767524986916) (lf 1728595) (lf 974935)) (node (lf 47832447049751) (lf 68723839311917) (lf 69825364451359) (lf 141303419248833)) (node (lf 1368103) (lf 9371806279240076607646) (lf 132506789404901) (lf 92368640737296)) (node (lf 15906218149) (lf 1695939) (lf 9372026984762365821102) (lf 1335403))) (node (node (node (lf 1384585) (lf 125358553464916) (lf 1384585) (lf 1384585)) (lf 135802505322663) (lf 52232641470535) (lf 8523833403)) (node (lf 1302559) (lf 106115557073053) (lf 53332690051153) (lf 3277079)) (node (lf 100617059360903) (lf 1153027620231151800) (lf 1941739) (lf 100066027552796)) (node (lf 16040452263) (lf 15906513101) (lf 9445818464106941382832) (lf 11275165736)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783057) (lf 14966972615) (lf 2023651)) (node (node (lf 936828446616682632) (lf 138553498501216) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115288719529) (lf 68725987057749) (lf 9445872513900345000124)) (node (lf 1335331) (lf 69823350956063) (lf 8707908163813707907236) (lf 3293511)) (node (lf 128104984289417) (lf 15369543813) (lf 132507057627309) (lf 116558836432926))) (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 123709085573265) (lf 8389566517)) (node (node (lf 1482909) (lf 17047576702) (lf 1482909) (lf 1482909)) (lf 9224227824150620029082) (lf 139103322218653) (lf 9445881521099197104318)) (node (lf 55528894275589) (lf 106115691307167) (lf 9076870067985174806694) (lf 3178861)) (node (lf 1925307) (lf 15637979273) (lf 110620845065368920025317422) (lf 1597475))) (node (node (node (lf 9731907719) (lf 15435874371) (lf 9731907719) (lf 9731907719)) (lf 522450545680990244) (lf 5839151123) (lf 8523800631)) (node (lf 17044376608787) (lf 68723570810909) (lf 105784551419033653416149022) (lf 1157563658807279808)) (node (lf 56628540153895) (lf 35738221944865) (lf 132506789404841) (lf 13087408144)) (node (lf 3288719399) (lf 1925339) (lf 508967238281003088) (lf 16912769148))) (node (node (node (lf 918828892453707908) (lf 131955623329876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107986675685277862) (lf 712789) (lf 17114816731)) (node (lf 52231030448159) (lf 139100905971885) (lf 140752589668572) (lf 3227941)) (node (lf 8486285992611741450374) (lf 1597507) (lf 1941613) (lf 116558702215196)) (node (lf 1450033) (lf 13758931085) (lf 1007735) (lf 139649252048936)))) (node (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 14966972559) (lf 2056403)) (node (node (lf 936845489248239752) (lf 131956697071716) (lf 936845489248239752) (lf 936845489248239752)) (lf 12953526453) (lf 68725718491165) (lf 2089087)) (node (lf 811043) (lf 34638307647519) (lf 1892455) (lf 3293515)) (node (lf 8560118005452542083208) (lf 1630279) (lf 139104127393965) (lf 126454441230366))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 14027432081) (lf 16980549845)) (node (lf 1745077) (lf 68723839311931) (lf 8265136760400524181660) (lf 141304359002337)) (node (lf 125905692598437) (lf 140200551866551) (lf 57731273498665) (lf 3285391)) (node (lf 7315267629) (lf 127556637982856) (lf 132507192058031) (lf 14228414548))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 9002857885867424759972) (lf 6241820755) (lf 17114783975)) (node (lf 120407194837147) (lf 106115557187741) (lf 140202833862863) (lf 3227907)) (node (lf 88859811084653856798556166) (lf 292766964886405152) (lf 15638241449) (lf 15771762704)) (node (lf 7449468967) (lf 6241787981) (lf 132507192107217) (lf 105564391079976))) (node (node (node (lf 113810124972175) (lf 15301640278) (lf 113810124972175) (lf 113810124972175)) (lf 35737953558581) (lf 6376104027) (lf 2072701)) (node (lf 122056462254222) (lf 9298023808194401697948) (lf 1859683) (lf 3162411)) (node (lf 31338833174565) (lf 1614019) (lf 68727060930637) (lf 126454307012636)) (node (lf 62126769446959) (lf 8707854109071898083468) (lf 1007699) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22fe082830f06b5 0x230640e8479103d 0x230e435847910d9 0x11ec462c47710f9) (w 0x5a461c8c3118f 0x9e2464c05700c6 0x9d2138c2710c36 0x199c35342798486)) (q (w 0x233632b83231197 0xcbe19783390371 0x233e02f8067002d 0x1a62468c6c709f9) (w 0x147234cc69d0c1a 0x99a28bc5170c1e 0x4e40d2832102a2 0x1b6c37086f50e06))) (q (q (w 0x195c00286d90dbe 0x186c312852e8a3b 0x234e2d486a48d3b 0xf6403b807b0131) (w 0x235630082688133 0x235e27084dd07b1 0x33c46cc23904d1 0x18fc338869291b7)) (q (w 0x2ac05d801691bb 0x2386333868891bf 0x238e150829f0fbd 0xcb619683370371) (w 0x1a5a19bc5010a49 0x1c6a472c6710d82 0xa8c06a48e78e8e 0x23ae22284f291d3)))) (q (q (q (w 0x13da476c6710d2d 0xd240dc48ef8d8e 0x23ce2a085da91e3 0x9c2474c8e9106d) (w 0xd1c13a48f5868e 0x157c28948f78cc2 0x1f7c14d881491f3 0xa6415187dc91f7)) (q (w 0xa0c12a48fb91f6 0x23fe33386a291fb 0x1a52480c38d08d1 0xc4435349038ce2) (w 0x23b635f88ec920b 0x1182483c53d1119 0x192c35244618c5e 0x1db405f87769213))) (q (q (w 0x1bae37580d29217 0x21ea486c21d0371 0x243e3df8875065e 0x23f6318823911f9) (w 0x13f2488c22906e9 0x17d41274913888a 0x2fc3ed424f84b2 0x163434c42598fca)) (q (w 0x1fec15187da922b 0x2fc43d48e391c6 0x192c35349179026 0x203c05f88769233) (w 0x1c1c397871e9237 0x9da48ec1a5078a 0x1b9c384491f82d2 0x198413a4709834a))))) (q (q (q (q (w 0x248e0b482709243 0x1432492c24904e9 0x19d40dc49278c0a 0x1bb63a186ec9253) (w 0x2dc495c0b91001 0xa6c3fc490b9216 0xa543ee492d8fb6 0x1bc2496c92d0542)) (q (w 0x70c0dc46e78dce 0x24be2c986988de3 0x92400b4931897a 0x24d60b182709267) (w 0x67a19fc33f0371 0x1a6249bc1210246 0x19b435349398aee 0x24f62c685e69277))) (q (q (w 0x24fe30c862704ed 0x3f24a0c673091d 0x1c1c0d24943814a 0x251624884fc8e0f) (w 0x251e31f84af11d9 0x1aaa4a4c4e309f5 0x7ac1a7494b8b52 0x5b40d0434f855e)) (q (w 0x24cc13b494d8ab2 0x24ce0b58663075a 0x105c24183f307b1 0x1a4a4a7c4fb09fa) (w 0x16a429249518c26 0x5a4aac50112a7 0x6823cac7890f2a 0x1a224abc5610452)))) (q (q (q (w 0x93a4acc49905ae 0x1ac06a495b8262 0x257e188826692bb 0x25860f581e306d9) (w 0x14624afc65712bd 0x181c12949638726 0xf14473873c92cb 0xd724b4c5b712cf)) (q (w 0x19c4358496b862e 0x1c0c3a186de92db 0x73c2d1496f800a 0x18a24b8c5130a32) (w 0xbdc0dc49738cfa 0x8e4128497585ca 0x25e615c868692ef 0x99a4bdc5990a25))) (q (q (w 0x25fe13f897d8472 0xbec0dc49818cae 0x4c40c242e785ce 0x91c0dc49838a92) (w 0x261e3338684930b 0xdba4c0c3111301 0x15e441449898656 0x7242f3498b9042)) (q (w 0x197446d498d8bde 0x179c4c685a491b7 0x264633c81b8931f 0x124c9c5810d0d) (w 0x1a2236fc6e10dbe 0xf9c34246e18c6a 0x5c44c28274932b 0x90c12f49978246)))))) (q (q (q (q (q (w 0x59e0b381b89333 0x94a4b7c96f0349 0x1c0c0d2499b8c02 0x26762fe85088e07) (w 0x6e238ec71d0789 0xb8c0dc499f85ba 0x37c24742e385ea 0x260a17ac67709ca)) (q (w 0x166c28a49a18416 0x269630086a69347 0x1b6636d86d90009 0x1b6e0fb82b906d9) (w 0x26424d3c3350d65 0x37c1ec49918aea 0x1974187826c9353 0x26b633886b29357))) (q (q (w 0x99613685fb04c9 0x1462136c23904d5 0x15e434249af8736 0xd1c35d49b18c66) (w 0x26d630086889367 0xd0435d49b784a6 0x18e03180969373 0x25fa482c6571209)) (q (w 0xb5434349bb861e 0x239c39549bd8b02 0x19e44dc48e7878a 0x26e60f680888cf3) (w 0x1dc24dfc20906bd 0xba44cf49c185ae 0xbfc0d58302933f 0x40420d89a885ff)))) (q (q (q (w 0xc0e1c088d70206 0x26a628c83f50a29 0x270e26983170d4d 0x9544e2c6050a15) (w 0x17bc1f785e8938f 0x18840e1825e9393 0x1a8a4e5c1c90d2a 0x36c48e49cd8b52)) (q (w 0x71411940d981b2 0x36e1b9836f03d2 0x273e17688b3133d 0x274616f82ef0371) (w 0x149a4e9c4e30d69 0x1d1c38849d58a02 0x199c24e86888e23 0x97a4ecc63513af))) (q (q (w 0x276e0d582450296 0x24724eec4190b9d 0x14ba4efc5b30b6a 0x10c06a49e18a0a) (w 0x9d40f5817713c7 0x16a44ea49e584ee 0x27a626988cc93cf 0xdca4f5c60708e5)) (q (w 0xcc44e849ed8432 0x26224f7c37306ea 0x89410c81b913a2 0x17f4292498993de) (w 0x27ce21d84fc93e3 0x161434649f58966 0x5fc28549f78c66 0x14044f386330af2))))) (q (q (q (q (w 0x203446b878c82ff 0x89419648d78ffe 0x13ea4f3c36f06ea 0xb644fb49f9886a) (w 0x275e16b89d693ef 0x1e924fdc5790d0d 0x27f644488bd09a6 0x23224ffc02101a9)) (q (w 0xdca464c0d50156 0x8940dc4a0183c6 0xdbc1ba832b0662 0x28160b882729407) (w 0x6e2503c62b11c1 0x37415b4a098656 0x283632588ca9417 0xcd41394a0f89a6))) (q (q (w 0x444644a118cc2 0x2132464c23302ee 0x198c13c4a1388ee 0x26640e188c9142b) (w 0x278c0ba48c982f6 0xdbc36788c9142f 0x9f40bd896106da 0x237c0b7899e9193)) (q (w 0x1dbc3ba87811433 0x11dc4424a1b85d6 0x237c0b7899f143b 0x281c4164a1f9426) (w 0x286c15c849d143e 0x21d450c881a9437 0x237a50cc0bf1092 0x21944e7882b02de)))) (q (q (q (w 0xbb41448a191436 0x276445b4a198d8e 0xa2441382790cc2 0x267c4e788750f02) (w 0x9f450c837303c6 0x232405f82eb0572 0xe141ea897285d7 0x163434a48c98706)) (q (w 0x5ec0f58a1692e7 0x285e34a88b293b3 0x70c0dc85750ade 0x273e4e7899906ea) (w 0x217450cc9e311bd 0xdd40e181b91437 0x286c4cf4a1f9332 0x16a44384a1f943e))) (q (q (w 0x192c4a54a2190ee 0x22e445489fd1297 0x232450c49fd917a 0x9bc50f86cd1436) (w 0x276412183350656 0x9be13e82eb03d6 0xa2440d82431421 0x221a175c27d10f6)) (q (w 0x1b34367888902fe 0x70c0a2837510fe 0xcc40dc899f1332 0x5fe442827d0656) (w 0x209a464c6cf13f9 0x79437849d98512 0x5fe2a2817e8de3 0x222c0bf86631101))))))) (q (q (q (q (q (q (w 0x284413882770c92 0x273a0bfc27d0486 0xcc4195867f0d9a 0xc1446489ce8c93) (w 0x1924198832b0666 0x11dc50787968c93 0x2fc19983050c92 0x192423b82ea8c93)) (q (w 0x284413b8663017e 0x9c413e824302fe 0x16a447f417f84fa 0x207423b881a85d7) (w 0x183c312825e8c93 0x23260f483728c1f 0xcbc1b981e90d65 0x27f632f852e939f))) (q (q (w 0x206450cc0ab119d 0x286e13e828901aa 0x28061988a0104e5 0x5fe50d826f02fd) (w 0x9be306860b134d 0x287e2a6854b113d 0x10c46f8a131091 0x191c12180d504ee)) (q (w 0x286c13e817f0c16 0x283426987a082ff 0x284e182833311bf 0x222250dc17304ed) (w 0x19544e14a2388ee 0xcfe1a2833e944b 0xd1435981ef04e5 0x2812513c6610ce2)))) (q (q (q (w 0x11dc41a4a058cc6 0xc145064a299066 0x20c450c80d49457 0x5fe0bf827d0522) (w 0x28660a7830504e1 0x1d82516c5a90bb1 0x2382517c20b0412 0x78c1384a3185a2)) (q (w 0x28d628085289467 0x270e32a86671385 0x289e1218a2712e9 0x21da51bc9910d65) (w 0xf0251cc759041a 0xdca51dc4450aaa 0x11dc3df4a3d865a 0x29063e180bf147f))) (q (q (w 0x28cc1b9417f82fe 0x131427b4a338662 0xbc417081b89487 0x291e19a8274948b) (w 0x200406a80ad119d 0xa3c3ff827d08ee 0x5fc147880302fe 0x69c0d88300919f)) (q (w 0x29140f489ac8603 0x275e31b89d69493 0x292e14782890ff1 0x5fc467828f0f59) (w 0x233e1d68a3a82ff 0x1ae435a85c31321 0x293e12188f6949b 0x16ec33c88f11499))))) (q (q (q (q (w 0x8941ba46798cbe 0x187428d42e985d2 0x185435c48f18d26 0x7340a546b78d6e) (w 0x11c4dc414b8052 0x52e090814a8d73 0x174233ec5750cf9 0xe041d745d18ae2)) (q (w 0x17362b885cc875f 0x5d21cec37f0739 0x48c0bc41758246 0x5de091817682f3) (w 0x16822e7c5710b9d 0x15bc2d145a18ade 0x16962b785a48b47 0x5320a4c1210291))) (q (q (w 0xa54527414d8242 0x1bc609086f09373 0x162a4eec57113b9 0x159c2c4458b8ace) (w 0x161e2b385868b13 0x5820aec11b02b9 0x46c0af41618236 0x57e1bd83a48237)) (q (w 0xe2a1d2c37b074d 0x15a42dc438b86f2 0x16de2b485b6874f 0x4e2281c56b0a05) (w 0x46409d41398232 0x16e6030894c8277 0x268a4a6c64312c5 0x190c4d749638c7a)))) (q (q (q (w 0x26be32988d29347 0x26aa4d0c28b1341 0x18f447849ab819e 0x272e17b89ca91e3) (w 0x265a4a7c37f129d 0x6d44ed49978cc6 0x24ce1c0893293b7 0x1a9a526c28b12b5)) (q (w 0xda45244a4f8cae 0x277e2b489de9493 0x147204cc0110131 0x1b94002451d8232) (w 0x1b7636e80048dcb 0x692002c6e30009 0x1c040d246e38dfe 0x69638281a48dff))) (q (q (w 0xf12380c7190789 0x1c7c1e247058e36 0xf1639083c48e33 0x140a38dc7310a05) (w 0x1ccc281471f8e6a 0x1b8e3a286e28a07 0x1b72380c7450e01 0x1d1c37f46dd8e8e)) (q (w 0x1c163a387048dff 0x1bea37bc7430ded 0x1d0c38a46fb8e86 0x1c6e3a1871a8e2b) (w 0x692002c73f0009 0x1cbc37941a58e7e 0x1c5e39787168de7 0x1cb2390c72f0e4d)))))) (q (q (q (q (q (w 0x1cbc37247278e5e 0x1c6639787188dcb 0x5a396c85d002d 0xe0c00b43cf879e) (w 0xdfe1bf80168707 0x5a397c7b7002d 0xe0400b437786ee 0xe161c280168703)) (q (w 0x5a1e4c3c9002d 0x1f8c00b43d587aa 0x1cce42a80168e63 0x5a39ac849002d) (w 0x219400b473f9062 0x1d1643480168e87 0x5a3a3c861002d 0x206400b47b7909a))) (q (q (w 0x206642c80168fc7 0x5a418c851002d 0x1d5c00b47ff8ffe 0x5e3ba80168eaf) (w 0xf6200ac01507b1 0x2c1ec47758f76 0x4600883d88017 0x1cb21ecc7d10ee9)) (q (w 0x45c397472d8fa2 0xdde3dc83768e5f 0x1c7a1c2c1270709 0x47c281471f823e) (w 0x47e08f871a8a07 0x1cca38dc7a90e61 0x1efc39a47318f92 0x1cd63da873e8e67)))) (q (q (q (w 0x1d1239fc7d70e85 0x1f4c3a347438fb2 0x1d1e3e187b68e8b 0x20623bac7b10fc5) (w 0x1f1c41847b78f96 0x1f8e3d687fe8f77 0x5a3a6c74d0ead 0x19044e540178ed2)) (q (w 0x1ffe4cb82708eaf 0x26240cc3611491 0x4c44e34099800e 0x212618788da9063) (w 0x2136098892704a1 0x1e12428c05f119d 0x25ba42ac2c90596 0x4bc42cc23d0476))) (q (q (w 0xf0a42ec24f04a6 0x2186222855b0726 0xf0a426c6391099 0x21962ad8445072e) (w 0x27ea434c2c906bd 0x33c13448cf8c6e 0x18cc4fd4927861e 0x271e3318532932f)) (q (w 0x11042f349cb82d6 0x137c00849fb8b1e 0x74c34b4a4989b6 0x532529c5a114a3) (w 0x15642dc819f0386 0xa0c46d45b982da 0x8e41294a558646 0x248252cc28314af))))) (q (q (q (q (w 0xc5c1ad4a5b867e 0x21a252fc28d14bb 0x2f438d4869851a 0x15841e04a61815a) (w 0xb2452f4a63888a 0xa1c14687f894bf 0x203c2d4880894cb 0x29a6107835c94cf)) (q (w 0x201a535c287117d 0x20a2536c80f0a8e 0x22e2537c8210a8e 0x229a538c8a10a8e) (w 0x1db2539c53d0a8e 0xe0a53ac2cb05a2 0x1a4a49fc93f02d2 0x18b44504a5394a6))) (q (q (w 0x10d42794a778c56 0x201a53dc4df14f3 0x294a53ec62d0c62 0x2374338846907ea) (w 0x212253fc4af0c7e 0xb2445f4a8184fe 0x4c431c82509507 0x2a1e19c8372950b)) (q (w 0x282240cca451032 0xdd41b782170446 0x282619883728447 0x2a261118a45042e) (w 0x2a1240cc81906dd 0x1a92467c8cf0c02 0x187433285370b4e 0x2a3615c835e9517)))) (q (q (q (w 0x914547c02d04bd 0x7940dc89db93b6 0x2a461ba836f0eae 0x1a12387c70f0715) (w 0x2a4e319850b0bfa 0x1a6434b81c91251 0x54c0ac896e9253 0x2a5633886b492df)) (q (w 0x2a4617686411521 0x2752240c66d0901 0x9145054a9782ae 0x2a66105835e9417) (w 0x2a6e2b385690bb1 0x1ce638c87390b15 0x266254ec24104d1 0xfe42d04a9f8526))) (q (q (w 0x2a8e2d385da9543 0x1da552c04f0315 0x55c2944aa787ee 0x2aae1d583ba9553) (w 0x2402556c3f90d2d 0x5439a4aaf8972 0x9aa558c00b0022 0x443a14ab382aa)) (q (w 0xdc255ac8b70016 0xc743534ab78676 0x2aee2bc85089573 0x159c2b686871161) (w 0x2afe3338996957b 0x1a2216dc70b05b5 0x149a385c2c50cd6 0x1a92560c5ad02a6)))))))) (q (q (q (q (q (q (q (w 0x240a0ecc1d903b6 0x169c2f64ac38d82 0x15a43524ac58d4a 0x1b1455b4ac78ada) (w 0x2b2e1a38a949593 0x14a2566c56b0a15 0x26743424acf8c0a 0x142a568c58307ba)) (q (w 0xf741c54ad38a02 0x2b562dd85ee8717 0x266256bc5010a11 0x2b66149864105da) (w 0x2b6e2b685690d45 0x246256ec5fd0d45 0x1ada56fc30b0cde 0x191c43c4ae18b76))) (q (q (w 0x28d63268a348c8f 0x2b32571c5770d25 0xc2c1ad4acd8ace 0x26764ce868695cb) (w 0x2752573c03106fd 0x19043234ae98c9a 0x2bae0a781888c8f 0x2b9a576c17304f5)) (q (w 0x20fc5584ae78242 0x2bbe33786a49563 0x240a578c5c112d9 0x2bce32082f70b2a) (w 0x16da57ac14f04f5 0x1c5438e4af78e82 0x2be633486888e2b 0xd72572c2bf15c9)))) (q (q (q (w 0x194454b4afb862a 0x2c008874695fb 0x16da57fc885002a 0x2c0635386a90ca6) (w 0x1ad2194c70d0651 0x19c435e8af3067e 0xc2c3378b0095e7 0x1cf6382891d0e7a)) (q (w 0x1aa635585f70d51 0x1aae13486011209 0x89410c832f146d 0x102c2944a378d8a) (w 0x196c280853f152e 0x16ec4e44a9782ae 0x1b142dd8a370aaa 0x2c0e33a86949603))) (q (q (w 0x6e44ba85950d29 0x2c1e0088ae6960b 0x2ad645b80151569 0x2aa2584c6570d49) (w 0x15e42ee4aa98cb6 0x89410c81b89617 0x494090825e961b 0x540088744961f)) (q (w 0x195c3554b11915e 0x2c4e02d83c08d57 0xf02355c3110d55 0xee258ac05b0892) (w 0xee258bc3c1004a 0xc3c1ae4b19873a 0x2c760ab81849637 0x25258fc1f30b99))))) (q (q (q (q (w 0x17044c74b218386 0x86c03e809a931f 0x2c8e01f815e80fb 0x2c9620384030a49) (w 0x46a593c2cb0d0d 0x11dc3f34b2981a2 0x1da596c7e51657 0x7e04d809d003e)) (q (w 0x1384597c42f09f5 0x3fc0f880889663 0x7c61e884dd0202 0x1aca175c65305d5) (w 0x6c41a64b338b9a 0x3b403b434b8696 0x2740e3802707f6 0x105c1d74027812e))) (q (q (w 0x1a642578b2c81db 0x29140dc83750392 0xa0c3ee83310656 0x1ea43f88a910fb6) (w 0x17c38d434d84fa 0x2ec06a80ab165b 0x9f41468b358fb6 0x163415a8694966f)) (q (w 0x7943ab82330372 0x1ea43f882ed06ea 0x15444f24b398c7a 0x185430e86210a2a) (w 0xdd42cd81c30d2a 0xcc41958a450372 0x2ce43ed82830fba 0x1b341a6895d0c7a)))) (q (q (q (w 0x1ea43f88b370fbe 0x2a4596434d84fa 0x1f924f2c0b501aa 0x35402f8a6113ae) (w 0xcd43fb89e50ed6 0xa0c14687dd0fbe 0xd343fa8b3504fa 0x11dc3f2434d84fa)) (q (w 0x2cb613e8b3493af 0x198c0bb830112c1 0x17c38d824904ea 0x27944ff80d504e2) (w 0xa0c14687dd0fbe 0x9f433f8b2d0496 0x19844d64961869a 0xa0c51987dc93cb))) (q (q (w 0xdbc52282ed0fb6 0x1fd459b87df0d9a 0x1ea43f8834d12c2 0x131448c434d84fa) (w 0x2cb62c6869292c3 0xccc5198a4506dd 0xcd43308818966b 0x29145868a089033)) (q (w 0x286a501ca0305c2 0x18cc4ce4a1b8cc6 0x197c2dd8a36933b 0x2ce62c785f0966f) (w 0x1fa459dc4790fcd 0x151c3f9434d869a 0x1b0440c4b3d8fd6 0x2d0636089ac967f)))))) (q (q (q (q (q (w 0x27425a1c6cb1405 0xe0a4e7c2ef139e 0x15c06a4b4580be 0xba4197836e968f) (w 0x2d2e2a08a2c9693 0x14525a6c66f0d4d 0x14525a7c591028a 0x19544654b518a0a)) (q (w 0x2d5620e85cc96a7 0x2aea4e6c6531399 0xe4c2344abb8c66 0x2d66257869896af) (w 0x142a5adc4450be1 0x24225aec5010a76 0x111427d49098cce 0x244614e891096bf))) (q (q (w 0xdda5b0c2cb119d 0x170c35b4b63814a 0x2d9e16b8a5896cb 0x212a5b4c44709e9) (w 0x2db64238b6b88ee 0x212a5b7c477108d 0x2dce4278b7188f2 0x171c5bac3a90a59)) (q (w 0x152c2864b778cbe 0x197c2dd86b096f3 0x2df621284f496f7 0x2dba5bfc10912d5) (w 0x2d8e5b1884b017a 0x17045c0c4df0d6d 0x5400583769707 0x2e1e1648252970b)))) (q (q (q (w 0x18bc5c4c2870472 0x2e3620a81029717 0xdf41bc813116f1 0x2de642983798c62) (w 0x1a625c7c1cf0291 0x138c35b4b9185e6 0x2e5627386b69727 0x12ec34d4b978b82)) (q (w 0x2c5c58c4b998c7e 0x19c417886949633 0xd725cdc59b0c7a 0x199c4824b9d8412) (w 0x1e4c424884a973f 0x124427a484989c6 0x1a042844ba1884a 0x2e8e2c685148d03))) (q (q (w 0x2e9621284c509e5 0x1ac63588b1f0d69 0x2aba58fc3930a25 0x194446a4aaf8c7e) (w 0x19d424680e491ab 0x2e9e05f87fc891b 0xeb41df4ba98c62 0x2fc5c487fc9757)) (q (w 0x2ea63b988171752 0xac4072848b09ed 0x2ea441786cd0d2e 0x2dc442784af0c7e) (w 0x122e5b1800d091a 0x2dba246c63d1659 0x2e4423448b8916 0x13da245c48b08ee))))) (q (q (q (q (w 0x18c45c44b2d8d9a 0x122e245884a96c7 0x2e43fe8b670ee5 0x2db45b3c62b017e) (w 0x35414f80c496e3 0x2ea621d84f49713 0x218a5d6c5a91211 0x122e40b848b16e2)) (q (w 0xdca5b8c0111709 0xd7a5c2c19b03d6 0x16345814baf821e 0x2dc642d8b709607) (w 0x21925d8c1e50bd9 0x2fc423486580ce 0x138427a4b6b96d6 0x25ce31e89729767))) (q (q (w 0x123a5dac31106b1 0x1ada5dbc4db0cee 0x29625dcc4110826 0x2ef616b8bbb8c62) (w 0x12bc43184b10ee6 0x10bc27a4bbf96da 0x212a5e0c7fd177e 0x137c3c9886714aa)) (q (w 0x2f063fe8bc109c2 0x3f41648363105d 0xeec06a804914b2 0x13f43b9837700be) (w 0xe3405e80b9015a 0x122c26e8b710876 0x2f043fe8bbf0c62 0x27ca1b1c81716d6)))) (q (q (q (w 0x20bc5b88a598d8e 0x2954433884909b6 0x2efc14183630f26 0x205c5b58bc10ffa) (w 0x187c34943639096 0x18fc1f583ef08d2 0x2dc422c89409093 0x2d9e5b388169283)) (q (w 0x218c4a08bbf1751 0x122c5e0836316ce 0x205c5b587fd177e 0x19c1dd436396da) (w 0x205e16789928917 0x258a4a0c31104d1 0x82c2ed49938386 0x2db6165825096cf))) (q (q (w 0x2efe2f884130bd1 0x2dca527c323149d 0x2e3c289436386c6 0x2dce30886230a32) (w 0xf0a5c7c44509e9 0x44c4344bc1888a 0x12bc0be884f1787 0x215c43185450a52)) (q (w 0x14642bb85050d1a 0x93c30081290a2e 0x18c41be837b04a6 0x1dcc16484910c86) (w 0x190c32780b908d2 0xa6c3f08477108e 0xa6441782950ffa 0x1a36425827d06c6))))))) (q (q (q (q (q (q (w 0x1a345e2c0bd16e5 0xa5414d8477108e 0x352346c84b06c6 0x2f41bb4bc780be) (w 0x211c0568bc71793 0x1a345e5c84b08ee 0x82c16483588d1b 0xcd405c882f0ee6)) (q (w 0x16a41388867060a 0xa3c2948525029e 0x2e9c1b1837d06f6 0x193c29c88570fc2) (w 0x217c2a8855f1096 0x212c5b7868d0ab6 0x1a6c2bb85dc974f 0x213c25c88ec979b))) (q (q (w 0xae4165810d10c6 0xd1c1ac835d0f26 0x116413d8b71060a 0x4361b186610c4e) (w 0x1dcc3aa810f10d1 0x43423480b9004e 0xecc5e480490756 0x53c14c882f076a)) (q (w 0xa543fe827d0a52 0x14e41b1884b0c9e 0xece1be885706f6 0x21a42518113109d) (w 0x2e41f6877316e2 0xeec20a810d08d2 0xecc5e4805f009a 0x14940a785a910ce)))) (q (q (q (w 0x217c42b820b0a52 0xdec2ad8551015a 0x9f4346853906fa 0xa6c3f08299105e) (w 0x212c32782950ffa 0x4363218363174e 0x2dba1d9c30506b1 0x254a086c84b021a)) (q (w 0x2452346c37d06f6 0xde43f047558d92 0x1dce19a827086f3 0xf0a3c9c06f06f1) (w 0x1e4c429482f80de 0x189c13a4793821a 0x1e4e3c980d490af 0xd8c3c9829b06f1))) (q (q (w 0x11a2086c10d10a6 0x23721bcc4af0c7e 0x9da3c9c4af0d7e 0x2dac3fe485382d6) (w 0x824434410d821a 0x211c1c98b7892a7 0x1f84086884b08ee 0x2f2c14a87fd0536)) (q (w 0x7dc1ac410d86c6 0x2dbe26284f496d7 0x35252fc10514bd 0x137c5784b7180de) (w 0x2de637d816095e3 0x26ca0e6c1cd0291 0xb2c1ad49b38cc2 0x2c5c1fa839c974f))))) (q (q (q (q (w 0x10d44c74b178772 0x1cca4c7c6c3078e 0x21d4008800b002a 0x282e1a08a0a9793) (w 0x2f2e05580bb0e65 0x2f3e05480b50e65 0x97a0f4c1e90b9d 0x2432122c141048a)) (q (w 0x1141d7425f8422 0x1161dc83c30832 0xbe01784670739 0x24721cec65f0a59) (w 0x522486c31b0642 0xbe43b840318062 0x39615980e485f3 0xace217843b0021))) (q (q (w 0x2c424f2c33f13c9 0x9c2588c8af0016 0x94a5e8c6b90532 0x39407f485990b2) (w 0x2566333895881cb 0x4e2480c4ad1201 0x1b9437b80d11566 0x173209cc7070e06)) (q (w 0x2802210c1f50842 0x27444e78ab38c42 0xa6419a86c706de 0x100c1d249cf8cc2) (w 0x2f4e082835a8807 0x11dc3de4bd585a2 0x27825ebc7c1017e 0x13c06a49e182e2)))) (q (q (q (w 0x12cc2d0869497b3 0x2f760a2896297b7 0x2f7e2dd865f1359 0x2f862bb82b90d35) (w 0x1a8a5f1c4c51399 0x149a264c6670992 0xb741224be58a8a 0x27b2122c29d0c8a)) (q (w 0x2d24174899f065e 0x95c16b8766933f 0x18dc08c811d0172 0x11dc3de8bd70f56) (w 0x24e615c893884af 0x46408e828d04a9 0xdba4f6cbd70f56 0x11e43e24b498546))) (q (q (w 0x2fa620884fc97cf 0xfd43d98011165a 0x1cbc3b383790592 0x2e4056861f0ce6) (w 0xae45ac8697017a 0x18fc5eb87ab0f9a 0x2d5c529472f895e 0x104427584590ce6)) (q (w 0x13f440c8a031092 0x45c14c8b2d166a 0x45e257863f0f9a 0x11e43e2872f04a1) (w 0x95c3ea8119023a 0x1eac31884770f7a 0x18c44f6411997ae 0x1b343d98bd70f56)))))) (q (q (q (q (q (w 0x2f9c08c82570faa 0x47633189e08233 0x2d0208bc6cd022d 0x2f9a397c661066a) (w 0xa343d787b3022e 0x11dc3de81190506 0x2f5c3d582570faa 0x14f451a41178f82)) (q (w 0x95e03383be8233 0x1d9e2c984410be1 0x168a3d5c44b09f5 0xdf428147af87f2) (w 0x47e1be811e8a07 0xba1bec37d0e3d 0x1b045cd402f87e6 0x1ece35e8bde8e3f))) (q (q (w 0x29ea3dec0bf1795 0x14f457447c18d86 0x1f363218b568f8b 0x2c0a3eac3ed1091) (w 0x194c34648198c7a 0x212629d89548d1b 0x263a493c65d124d 0x18dc4ac495587a6)) (q (w 0x16e600385b892b3 0x1ce24c7c6bf14fd 0x198457947398ace 0x27b632f8b0093c3) (w 0x2e124cfc6c5133d 0x1b345444a038422 0x29ee2a38aba946b 0x2a2a418c6391061)))) (q (q (q (w 0x19045824a7f8c2a 0x2a2e3198ad09513 0x14c629886170a69 0x2bf229ac2910699) (w 0x194c4244abb8a7e 0x132632a84c89093 0x27b2030c0610b71 0xf7c54545b9879a)) (q (w 0x15142a5889a93db 0x2b4609888fc9517 0x140409886390a19 0x2bce00a8b0695d3) (w 0x95257ec53d15d1 0x4c431c8b018472 0x2c1635f896c9607 0x2c1e2ca82270be1))) (q (q (w 0x13f259ac15704d5 0x19845654b85888e 0x223c55d87e89597 0xbdc34c4b9b903e) (w 0x12c427e42f78b2a 0x67a5e5c6cf088a 0x3125ebc05d02d2 0x1362062c00d000e)) (q (w 0x9aa395c7050e56 0x4ea5efc0cb0482 0x194440e4be78dea 0x15e45ae4beb8c9e) (w 0x1d2c088876497db 0x41c085874897df 0x2fa427b410797de 0xccc14b82708217))))) (q (q (q (q (w 0x75c0ef85da8e93 0x10bc26f84f897d3 0x274e19d89d297df 0x152c5f8c5791061) (w 0x34a5fac28f17e7 0xee13482670076 0x142c1f3857d1239 0x1a8a5fbc1170a1a)) (q (w 0x1a925fcc66d099a 0x2dc41a648d591aa 0x24725fdc27d02fe 0x2ff608b84cd09a2) (w 0x3625ffc6bf1595 0x45c4ef40d9822e 0x217608b885c93bf 0x1b624b7c11712dd))) (q (q (w 0x45c00246d9822e 0x1b7608b86dc800b 0x1b9236fc1170dbd 0x45c38346e5822e) (w 0x1c2608b87088e0f 0x1b8a381c1170e05 0x45c37f46e3822e 0x69608b81a48dff)) (q (w 0x247239ec1170e79 0x45c486491d822e 0x216608b8858921b 0x269208bc1170271) (w 0x5a40d041398bf6 0x1bf408d45fb80ba 0xa2c1a646fd8dca 0x1a7634e8276934b)))) (q (q (q (w 0x14140b585530a5d 0x21fc09887e69803 0x142c1f385889807 0x4c431c850115d2) (w 0x73c0e185ea8b13 0x1b6636c86e88bd7 0x572602c06901a9 0x1aa2603c7030df6)) (q (w 0x443dd4c0989a2 0x302e44980150016 0x30360ad832112f9 0x2542607c13104a9) (w 0x156429749518c42 0x59a30dc6250c36 0x1ca425041678246 0x10142eb4c118e02))) (q (q (w 0xbf2609c5af0d46 0x9420d8c1a70362 0x16da60ac631026a 0x58c4c245b783b6) (w 0x26da4c2c27114b6 0x18ec5c34c17893a 0x214e33188529833 0x2bfa60dc3950915)) (q (w 0x11142f34c1d88ee 0x1a5260fc56f0ae2 0x30862b785750c7a 0x302a600c6631801) (w 0x154458f4c2388f6 0x15cc2b78643163f 0x15d431f8694984b 0xb5c3c04c278ade))))))))) (q (q (q (q (q (q (q (q (w 0xccc46f88b69853 0x237e4428305066a 0x209c05c8c291775 0x21d461388b311be) (w 0xd861b28361143a 0x14ba1b2c65112f9 0x12c29648df8a9e 0x309e2b985710a5e)) (q (w 0xd84614c0bf1019 0x30ae50e887486c3 0x11dc43a436186c2 0x99a617c0bf185b) (w 0x55c0c44c3182ae 0x193411c8c309867 0xa0c46c4c31851e 0x30d602e80d491b3))) (q (q (w 0x144a469c66711a5 0x15cc2b783930c86 0x30e626789de986f 0x30dc605847b10e9) (w 0xf341eb83d3183e 0x2fc43a4c3b8ab6 0x276458e4c3d88f6 0x30f40184b1d904e)) (q (w 0x178c60585130a2a 0x15bc0d68c3b0d9e 0xf341eb83d30ae6 0x156c60f8c229877) (w 0x30f61eb83d3079a 0x21d461e86cf1845 0xf4c1e68c3b0c86 0x2f640c44c2387ae)))) (q (q (q (w 0x30ee3f888af0a86 0x53c0ab8271104d 0x308c1b081f71876 0x30ee1b587f1113a) (w 0x12fc490869b0da1 0x191405f8243016e 0x5fc4ec828f101a 0x15d41b4836b1876)) (q (w 0xd842b783d7079a 0xda644e8c230fe2 0x12fe50382b906dd 0x1094368c4c509f5) (w 0x27662ed86a31243 0x243461dc299104d 0x15fc2c08427098e 0x234c51685db0d46))) (q (q (w 0x216c2b285a90cce 0x146a213c64d0a86 0x15cc2b784c78726 0x12bc46e48d38c86) (w 0x1acc3308b1c987b 0x2c762a185710aea 0xae4406828f049d 0x4a43f88c2105da)) (q (w 0x13bc21384be9843 0x19342a186a30bb6 0x22ba213c6670b52 0x12fe459866713b2) (w 0x22cc25f84271815 0x2c7445b85a91842 0x193461588d30252 0xf5c1e983cd03ee))))) (q (q (q (q (w 0x308c457854306c2 0xda61b487f1113a 0x30ca213c5811239 0xf5c57f44bf8512) (w 0xf3661783cd07a6 0x6cc5e3817704e1 0x6121ebc51f06c2 0xf5c41381570502)) (q (w 0x7dc1e6880d0262 0xf5e3f883690a7e 0x4c40c281571875 0x9f43f8853f03ee) (w 0x20321b4c36907ae 0xda61eb8369053e 0x11e444243d78546 0xda41eb8b7089df))) (q (q (w 0xf5e32f86b286d3 0x234e2ac85550465 0x27664598b990f01 0xc628a80310a25) (w 0x1cb258ec4570c11 0x197c5a04925924a 0x30860bf834c9683 0x1f444ff80ab0701)) (q (w 0xed406a4c23853e 0x3f40498088876b 0x27fc06a8381014a 0xd841e981b30fa2) (w 0x3094568889c8127 0x221423b8875184b 0xa8c14c87f1104e 0x2294611880d0126)))) (q (q (q (w 0x27a4459409386d2 0xf5c5ac8827116e 0x15d41b583670532 0x22941b0856f0ae2) (w 0x1b3c60f436786d2 0x354037806b0466 0xd9c0d981ad076a 0x24e44280930f42)) (q (w 0x221404984791125 0xe02049c885185a 0xeb40494367815a 0x14c2049c369114a) (w 0x1bc035817511a6 0x15c40d6866301aa 0xda445280930366 0x2f4492436b978e))) (q (q (w 0x14dc296819302ea 0x6cc2b88bc706d6 0xda445283610ae6 0x309441340938126) (w 0xa8c14c880d0fe2 0xda44528093053e 0x156411840939856 0x24c0d981ad0aaa)) (q (w 0xda6082896a86c3 0xdae0c8818f01a9 0x15cc2b883610a5e 0xf0c1ca8366876b) (w 0x8c4035844906cf 0x309c29683b5045e 0x1f442b881ad06c2 0x21d404985730366)))))) (q (q (q (q (q (w 0x2fc15243b5943a 0x6b4117806b01aa 0xed404986630366 0x2ed22b9ca1d10ea) (w 0xa84459880d0596 0x7dc60f80d50d92 0x224c049883f050e 0xd9a469c06f08f2)) (q (w 0xeb44698235088e 0x22dc0d987d1035a 0x24c33188270cbe 0x21d41b084791126) (w 0x22142b9806f143a 0x111c11a4367876a 0x1bc1b38a3b0782 0x11e444983610ae6))) (q (q (w 0x24c0d981ad110a 0xd9e06786aa86c3 0x15bc2ba863f0d25 0x15ce09c8266876b) (w 0x2762355c2c71829 0x15d415c82c90596 0xa1c5da47d18ade 0x2496238826491a7)) (q (w 0x276603782a101a9 0x209a50ec02d0299 0x67c14d8b599776 0x21d43e88c37143a) (w 0x6b4442847700de 0x24c41f89d9101a 0xaec163870893b3 0x305603583c0943b)))) (q (q (q (w 0x308e11d823d12dd 0x194c0ab8acf12bd 0xf4c1d78c14959f 0x2ba46144c1586c2) (w 0xe1c6168c37113a 0x221460a805b1782 0x8c411788930896 0x1fc42a281b3035a)) (q (w 0x24c1b088a513b2 0x1baa4ecc88508f2 0x15236ec2410dba 0x1bdc38146d98db2) (w 0x19a424986848dd7 0x1c9438887050716 0x6c1ee8b25085a 0x159428585090bba))) (q (q (w 0x229428081f710b6 0x157c44e857906c2 0xd84452864d0a72 0xe2e459862b011a) (w 0x8c235dc4e30d75 0x1afc45782350716 0x24c0d981ad0bc6 0x1bde277889313b2)) (q (w 0x138c413830f0f41 0xc1435986b70cc2 0xd62388c5710aea 0x244c258878105a2) (w 0x11dc43a8c3d1166 0x15bc0d981ad0462 0x20fc388888503ee 0xe2c11a47118126))))) (q (q (q (q (w 0x21d42b08c3d115e 0x15bc0d981ad08ee 0x1c4444988850126 0x13bc44986f713b2) (w 0xa34617880c89df 0x24c41f84ef0def 0xb2c50b44ef910a 0x22762b785750572)) (q (w 0x221404986f7107d 0x12dc23a88928def 0x22cc3c088750d32 0xae416582c90fa2) (w 0x7dc2b7830506b2 0x20fc1e6880d110a 0x27642f186f70126 0x2e43c0447584f6))) (q (q (w 0x20fc44981130fa3 0x23844594a178126 0x285c27e8491095e 0x24c41f81f706be) (w 0x30ac37b84ef116e 0x179423a860b113a 0xf3440686310bc6 0x11d6049883f13b2)) (q (w 0x27640ca819701a9 0x6b423a8231032b 0x1a6a0cbc0930366 0x18fc05c847585fa) (w 0x24942b9489d895e 0x55c1888653159e 0x209c0ca87f10ae7 0x22944ec8539032e)))) (q (q (q (w 0x22dc049883f06c2 0x65637b888509de 0x1e044598a771461 0x156c24884b1095e) (w 0x11dc449887509fa 0x178c2f2819788f2 0x27640d981ad0462 0x13bc45b8093107e)) (q (w 0x2fc23a44ef910a 0x8d41c584af0172 0x224c43a8561115e 0x184c277847908ee) (w 0x6b44ec8885032a 0x15bc0db81b30aea 0x278c1d741958126 0x11e444984470782))) (q (q (w 0x64c11a836107a6 0x6b4118818f0322 0x63e0ca81b30126 0x6b4118836b0329) (w 0x221211ac0930366 0x112458a85e3032e 0x20fc0d6822f046a 0x6cc0bb804b0126)) (q (w 0xeba0cbc19506c2 0x11e44498a630096 0x8d41b083d3110a 0x65e0ca81970322) (w 0x646021819102ed 0x307c0c985350e21 0x11e40c788930d86 0x654049883f110a))))))) (q (q (q (q (q (q (w 0x1d02049c197116e 0x16b448e418f8e12 0x65633386868327 0x93a0cbc1dd1239) (w 0x5f429341b38252 0x15f42bd891c846b 0x15d433089a686c3 0x4a428d436b8ae2)) (q (w 0xf4e01681488717 0x2bba23ac6e30e6d 0x90430444ef8616 0x1c0c0aa86de8bc7) (w 0x1bde10583588bcb 0x1a1a35dc3470d75 0xed2388c66b0586 0x15d435d43b5895e))) (q (q (w 0xdaa35dc6610ae2 0x1bfc37c436b8d8e 0x1a141ef85d68e83 0x1d0408d43df8afe) (w 0xc2c38347418b62 0x27c44d74925862a 0x134c1b349a78b52 0x6b444e8c2c86cf)) (q (w 0xf342b781b70aea 0x1aa20d6c8b31126 0x6b444241b78e82 0x1e0460b8874835b) (w 0x1d0631880a9015a 0x1cb244ec66304f5 0x2034165872d8e82 0x4ac42e4741879a)))) (q (q (q (w 0x18c442d8565049e 0xcc1ac8315135f 0x8040ec885c93b3 0x15943a0803313b2) (w 0x18c4165866710b6 0x1fc432583cd101a 0x2f443a45658536 0x159405a8781182e)) (q (w 0xf3440686310596 0x27640ec89ae8acb 0x1fc44ff87410066 0x192c16585650cce) (w 0x20fc0d683cd101a 0x27fc02e872c8e83 0xb2c2b2874101aa 0xf340d6880d107e))) (q (q (w 0x20fc0d682cb16b2 0x30aa0d6c3cd101a 0x2e422b2c6cd076a 0x1cb23a0c6cd096e) (w 0x1cb613889ff13c6 0x24c509836d0572 0xf3440685651166 0x203242dc8850532)) (q (w 0x216c41383cd1776 0x1e0405c8c2c90b7 0x1594459885b05ae 0x6b444283cd101a) (w 0xed461641ad9126 0x224c5fd81ac876b 0xed635f83b4835b 0xc1419d88db0f41))))) (q (q (q (q (w 0x1b0c22585ec879b 0x82c10488af0ebe 0x1596049856f0ae2 0x11dc08287d110e9) (w 0xb2c3d0856506be 0x4241ad4565851a 0x1cb460283050ebe 0x1fc414d82cb051a)) (q (w 0x1e841da88b30aca 0x1596406883f0d76 0x22cc2b7c2cb1775 0x20fc2b28827076a) (w 0x20340d688b71126 0xa0c1e643b5985e 0x55c067826a879b 0xf5c27188a50f42))) (q (q (w 0x15c42ba83cd0d6e 0x8e414186c70c9e 0xdca2b2c36b104e 0x15943f882a3079a) (w 0xed41b586c7104e 0x224c0498c2f101a 0x11e444281ad116e 0x6b62fe85268127)) (q (w 0x1b7a1b5c5a9139a 0x78429343b581a2 0x24c44243cd83ba 0x159611b8af48127) (w 0xd644be817d04a1 0x15d632888d88ae3 0x3fa35dc1311601 0xa0c136472d8092)))) (q (q (q (w 0x1c64096870684db 0x103420285da825b 0x1d7e2718bfe880b 0x1e06317849315f1) (w 0xbe23d0c5850d0d 0x193c5fc42f985da 0x1a6c33286a28fa3 0x203633586868fe3)) (q (w 0x1772413c5d71159 0xb24127483f841e 0x93a43ac13110b7 0x1e82442c2c7026a) (w 0x1b2448947a1859e 0x22964dc879a9127 0x22be2aa84450771 0x1634459c55b0be1))) (q (q (w 0x2296452881e916f 0x1dca4d7c20d0859 0x1b341ba47738532 0x82c54d49d985da) (w 0xe840a9891c93e3 0x285e5bc87029427 0x252a518c299148d 0x5cc2994a199432)) (q (w 0xcc409181b8948f 0x24c13a82770656 0x15b42b586089537 0x7ee0fd8702959f) (w 0x93a574c29f13b1 0x2ae257ac12b058e 0x6fc0c54ab98cde 0x2c062d886a895f3)))))) (q (q (q (q (q (w 0x14725a6c31b1699 0x147609882390256 0x1a9a5acc0790099 0xe725bcc66f054e) (w 0xe762a785bb0a0a 0x140a5c8c6611461 0x198413d45038e32 0xcd43da833e97f3)) (q (w 0x7f43814bff8126 0x2ffc5fc4c15840a 0x7ee10181fa97ff 0x80e2c6855b0a2d) (w 0x61a60fc299103d 0x1c0c0fd81d70db2 0x1c0a0c3c10d0dbe 0x175a0ebc3090626))) (q (q (w 0x61c0c241fb935e 0x1a120c3c10d12de 0x1af444a49af8c02 0x6cc4784c258d7e) (w 0x6ce2c689150572 0x20da613c4b71225 0x732614c6c90d96 0x73628d80298052)) (q (w 0x19844e986211461 0x28c6366889893a7 0x30ae36086bf106d 0x28c66158a311089) (w 0xb4e09582d3049d 0x237a616c5bb07ad 0x237e32f85050b76 0x30be33083350d69)))) (q (q (q (w 0x2842619c1570a55 0x3240514c378532 0x3ac1ae40a381ae 0x32c54e40c9976a) (w 0x2a762cd814881af 0xcba5dac20b0bb9 0x24c0dc432f8126 0x26604980988373)) (q (w 0xcb24a7c093129d 0x24c3ff432d8126 0xb9e04982e68fff 0x25c2171c09305c5) (w 0x24c4e849718126 0xc0e049830293a3 0x279a4f7c09313dd 0x24c33c49e78126))) (q (q (w 0x1bc604986f08cf3 0x28f219fc093067d 0x24c5224a3d8126 0x25d60498974948b) (w 0x296a513c093144d 0x24c0054a5b8126 0x2a460498a908017 0x24a2111c0930445)) (q (w 0x24c00849298126 0x5604980148023 0x2782524c0931491 0x24c51b49e18126) (w 0x2a260498a88946f 0x267a586c0931619 0x24c59b499f8126 0x2d0e0498b42966f))))) (q (q (q (q (w 0x262259fc093167d 0x24c51a49898126 0x273e04989ce946b 0x97a4f2c09313c9) (w 0x24c159425f8126 0x2bce0498af28567 0x26120b3c09302cd 0x70409d40938126)) (q (w 0x1f4c46f87ca930b 0x30ee09187c90fb2 0x30f609481f70309 0x229640288a51131) (w 0x1c1a61fc00b0fc5 0x30dc3ba4c41861a 0xb6e37182da986f 0x243448e83190e55))) (q (q (w 0x310e30086868e57 0x3116317849d0d1d 0xbb43208b0f1521 0x2c00a87749523) (w 0x5400887b6988f 0x15845e04c498016 0x4461f4c4b80de 0x8741974c4d802a)) (q (w 0x1452627c36f06ea 0x48c61b4c518b22 0x4c0928009001e 0x23dc31086b4986f) (w 0x1c6a629c661068e 0xdca62ac00b002a 0xb8462bc32f04be 0x31663608c4f05e2)))) (q (q (q (w 0x24a4122867517b5 0x2444108875704be 0x91632082ed13b2 0xdd41b7832b04bd) (w 0x291412f8a088eaf 0x2d923abc75705c2 0x39408149118692 0xb2c3474085810a)) (q (w 0x2766300825081cb 0x282615d82c70e0d 0x1a225edc2d10ed5 0x1bc53149d993b2) (w 0x1086210810294c7 0x1ada1a4c3490d6d 0x15845ad4c5b8b4e 0x4c004879496b7))) (q (q (w 0xb7c1778c568f2b 0x2cfa16fc6c7189e 0xcf40dc42ef986e 0x1074274433d8686) (w 0x24a1a1ca95135a 0x20c0264093867e 0x139c599416582ca 0x23d4629862102d6)) (q (w 0x13a6330834711ee 0x302a599c1cb0d31 0x17ba59fc4e509ce 0x1232627c4450ac2) (w 0x30963388895184a 0x3152629c24910a5 0x446234c558022 0x315e19581b8988f)))))))) (q (q (q (q (q (q (q (w 0x156442986251395 0x916366824498bb 0x317e0908ad90fad 0x2d241ba821d0659) (w 0xb8412f8a3c9693 0x2d263668b4905e2 0x91262bc33118ad 0xd7a122c641161e)) (q (w 0x16c43524b0f837a 0x23ec5a4881498c3 0x1a942ea83589693 0xb2c34389bd124a) (w 0x16dc1ac4c638cce 0x1b2453c4c658d4a 0x2626367898894f3 0x2d22633c1d906b1))) (q (q (w 0x16c42ec4b498f62 0x48c3a4879498d3 0x24cc62e4749801e 0x57437d871c8f2b) (w 0x1c764ee852e82bb 0x125e24e84970ef5 0x186c13881f313b9 0x186e0b58c5d10a6)) (q (w 0x24ce21d83910775 0x282e0dc89911415 0x29e262ec44b09f9 0x3840f84c6b89c2) (w 0x7c6364848c81c3 0x13f2636c05d0e85 0x31be529869307de 0x149a638c1d918d1)))) (q (q (q (w 0x109a2d6c5ad02b6 0x72c1ba44278afe 0x16145fe4c73947a 0x129c25a80148b0b) (w 0x31de2fe8bf698eb 0x31e63b682f30ff5 0x31ee2ee84070bb1 0x31f62e3865f1609)) (q (w 0x163e2c7838f0a2d 0xeba633c31518cd 0x31fe1df83c3081e 0x24720bcc1e302f1) (w 0x161a640c49b0926 0x253c625447588ea 0x13a2641c44514c6 0x13a614d8093034e))) (q (q (w 0x17c2642c44109f9 0x27441ba4c87887a 0x9bc0b18b549913 0x184c3068a11185e) (w 0x14de312853684df 0x84e10f82130371 0x87e11c827f1281 0x31024a0ca011489)) (q (w 0xc5c4a54a11860e 0x3106173869696ab 0xa0411c863b181d 0x1476097851c9917) (w 0x142a494c1e51251 0x1c7c1974c8d8262 0x1acc20e8a94991f 0xae41274c918ce2))))) (q (q (q (q (w 0x3256169885c9927 0x24e612789391061 0xcba64bc5bd0a61 0x72c0a44c998b2a) (w 0x32762de85ee9937 0xdbc1ba899318ad 0x315c464811c9327 0x14144c982f1148a)) (q (w 0x16c42d78c769193 0x264e55c86a90d4e 0x18f42898a9d0a31 0x1ecc64c85e8953b) (w 0x14622f4cb370b76 0x2bca63bc397028e 0x19cc586838f177e 0x2232579c5150a26))) (q (q (w 0xd325dfc7e90a96 0x18f45d14c99851e 0x2cf650f8b3c9747 0x327e49b825f0341) (w 0x25cc40c861d15e5 0x30ea579c58d0c7a 0x2d0261dc7a90a9a 0x1bc49b4b418b92)) (q (w 0x203c2a687da926f 0x328e15189369943 0x229a652cc570ffd 0x327a653c7ed0a9a) (w 0x59e151806f02ce 0x17a264fc71d0a65 0xcbc5a045e98aaa 0x2bca5a0ca4505e2)))) (q (q (q (w 0x17f44e64af38ab6 0x22de22288b69953 0x2bce44a8af31119 0x32ae44f85411135) (w 0x325a656c8191619 0xe3c4bd4c978752 0x32762188c9c92f7 0x2dd234ec6630d39)) (q (w 0x14fc5694b758b7a 0x2d462a78b5095a7 0x8c22e6c5cd1359 0x32be04f809703ce) (w 0x2b2a658c6e51411 0x1c644924acb967e 0x1a4c30e80308e33 0x32ce18a885c967f))) (q (q (w 0x173265ac3ef14a5 0xabc17e45cd9922 0x32d665a8692996f 0x2cce2cd8b3312c5) (w 0x64a2e4c5c90239 0x10844d941938b56 0x1c41ff4421868e 0x16641c784bd087e)) (q (w 0x26ce0958250897b 0xcf4127859b0715 0xac5534cb98c7a 0x6460f18190954f) (w 0x248a5e7c0b9179d 0x156c2c749238536 0x325e2aa8c968b1f 0x2bc25ebc29b17ad)))))) (q (q (q (q (q (w 0x1b243b34af18d7e 0x2f7e32e8bde8ecf 0x23fa2fdc29b0bf5 0x18ac4c34cbb8c96) (w 0x309e3648c26930f 0x2bd206bc65d01ad 0x15344f84af58516 0x32f614d8b7093e3)) (q (w 0x31da10fc657043d 0x1b2445b4c778c8a 0x2dd62aa8b74916f 0x1b6225fc545097d) (w 0x196c61946d9821a 0x26f631b89bc9867 0x282a051c4570145 0xa7412242e385c6))) (q (q (w 0xa7613082ee848b 0x392177c637164d 0x3407040e58c6e 0x16b632d85ac81c3) (w 0x1d5a505c12118e5 0x4c6524757852e 0x59e2ac8166964f 0x305a565c75f1595)) (q (w 0x195c6064c178c6e 0x2d265a487dc981b 0x9ba006c00d0109 0x159c2134085852e) (w 0xd862b3836084df 0x64a1b5c65306d5 0x14fc2c441938ad2 0x14fe1428572884f)))) (q (q (q (w 0x23522b9c27f14ad 0xdec50945898c96 0x1476140851c86f7 0x45a46acacd17ed) (w 0xa2c5b041178cba 0x91617682449427 0x2c9a14ec2990539 0xb5c60b4b278532)) (q (w 0x361e8800c96c3 0x2a225fbc63718c5 0xc1461843418682 0x19cc2528c6e9513) (w 0x1854310827a98c7 0x14c420a85ce98e7 0x5b402681650782 0x17c1e04165875a))) (q (q (w 0x2ab65568902997f 0x4020c7c18f074d 0xa645a140df81be 0x330601783ba874f) (w 0x258c28d83b701a9 0x1bc42cd86950c3a 0xdd41b7832b18ae 0x2802195c63d0532)) (q (w 0x2cba1dbc6170c4a 0x5461f496389be 0x137c500c4db1492 0x1fa42a2888e987f) (w 0x15042a287f29987 0x1fa42a68894998b 0x1fdc2a288aa998f 0x129426e84f69993))))) (q (q (q (q (w 0x2ece2178bb29997 0x333630b862504e9 0x14145a881cb0061 0x33461d68380999f) (w 0x334e403853d1011 0x223a66ac29b0125 0x16ec4fe4907920e 0x27f609181270fb2)) (q (w 0x1e0a539ca731955 0x1f22655c77d0a8e 0x202266bc7d30a8e 0x24e266cc80f0a82) (w 0x4dc42c49398262 0x221631c8885049e 0x1be466dc03702c1 0xaec16381dd0dfe))) (q (q (w 0x29361058a4d06ba 0x2a72529c67314a5 0xe4c66ec94d005a 0x13d266fc5050aa2) (w 0x16c5ac4ce1886e 0x339619a8c9099c7 0x18fc3388a5111b9 0x203c418889e94a3)) (q (w 0x5cc1d68ce299cf 0x2bee0fc8afa99c7 0x33a636486bd1131 0x3182675c54b1061) (w 0x337c3be4ced862a 0x138403f810299bf 0x12942598bc899df 0x14142a8894c99e3)))) (q (q (q (w 0x16641cc851a99e7 0x24a41ba4cf58c7e 0x694194492986de 0x33de0f281b88653) (w 0x50e28281431345 0x33e625784b70eed 0x143428583e717f9 0x1814126813918c2)) (q (w 0xe044e5424d8c02 0x8ec126450d870a 0x120267dc24f04aa 0x2d62240c4cd08aa) (w 0xd5c5e6405980b2 0x8ec12943578572 0xe4c22383c296b3 0x33f621b8bc8979b))) (q (q (w 0x2c3e1638b0f049d 0x2472607c639181d 0xb1c2b94cff87b6 0x11b456f81b68ae7) (w 0xc4410f898101a2 0x2ca44c041b78ae6 0x12ec6204573843e 0x541bf4b298c7e)) (q (w 0xe6c1cc83d90022 0x4c409581168733 0x24a636689288737 0x8e41cd4c4185e6) (w 0x236a1cdc26106c6 0x10cc2114d01860a 0xbf2681c07f0752 0x9404b4d058562))))))) (q (q (q (q (q (q (w 0x1bec2b940258056 0x5444be402b8e06 0x82c5e145738642 0x15dc2128bb492fb) (w 0xd625e1c69309fa 0x33b2659caf51966 0xa6c30d4d078c02 0x82c107874e8c37)) (q (w 0x314e14d8c529a13 0x1eea685c29901a9 0x5a686c0ad017a 0x25a687c77516c6) (w 0x15640b24d1180f2 0x34565b188289a27 0xfae1f584130021 0x2e45dd82c90ef5))) (q (q (w 0x154c2888a029a2f 0x1164631869306f2 0x42c52284eb0ce6 0x2d243668b2d1252) (w 0x299414187b1102a 0x12bc1a6827d0c7e 0x12bc48947b19496 0x271454249298d92)) (q (w 0x2232501c131138b 0x292e2bb858d191a 0x2d263f4895b1119 0x33ea57bc70915ed) (w 0x260c0c58a4d06a6 0xb1c32a810d0262 0x18f45a843538416 0x2d4611c8a84949b)))) (q (q (q (w 0x2aaa646c66119c9 0x11642344ce580be 0x1d1267dc63f0952 0x8e459a4d19815a) (w 0x328e65187a89a37 0x34762548a5119a9 0x255e151806f12ad 0x1634667c54f199d)) (q (w 0x119e233851a9a3f 0x34862ca81c50bd9 0x348e40a82c90edd 0xd32690c4111a41) (w 0x323440f4d258502 0x94411c8c1e9a4f 0x23f440f4c1f84fa 0x1fa409882991a53))) (q (q (w 0x2d0c4bb881e9a57 0x11a2696c7c70572 0x4c46964d2f8c3e 0x207c52a879a9a5b) (w 0x20143e38b4313ce 0x16342ad8b3e9a63 0x10c42f64b3f85e2 0x12a425c8c0b0b8a)) (q (w 0x34d6544888e9a67 0x29145868d33167d 0x16343e3863f05c2 0x141c2e987c715e6) (w 0x29e420e85ec85c3 0xf4c28d4a79886a 0x2794690896c967f 0x1e6a690c5c10cc2))))) (q (q (q (q (w 0x2dea699cb971502 0xbb45794b7b89b6 0x2bce28387c70ba6 0x1d7269bc4e71221) (w 0x7dc10485ed0872 0x34ee19d8b969a73 0x34f625484b91815 0x302c69fc39319f5)) (q (w 0x226469e88dd0b32 0xe4c6728d0c9a83 0x1f1c6478d411772 0xde2647c8371132) (w 0xf6400580150706 0x2cb426d8a490732 0x33963c98599095e 0x2edc05f80b91a09))) (q (q (w 0x18fc25788ed08b2 0x441bf846891db 0x2f405687d507b2 0x31bc27e8c630c3e) (w 0x1f325dbc4af0c7e 0x13f43ea8b1108b2 0x12bc08547d5895e 0x12bc0858bb69a0b)) (q (w 0x350e1ec83829a83 0x10d46a2c4e109f5 0x31f626f8c7c9a8f 0x142c2bb8c931585) (w 0x352631885010262 0x7a6a5c0bf1009 0x353e0d38d4d8436 0x237415c85771389)))) (q (q (q (w 0x19c4098863f0d2e 0x223c64c8d48938b 0x18fc2f48d4b1a93 0x2efc44687e90f8e) (w 0x2e5c69b83408bd3 0x5f43e243418ce2 0x32723e2c62d15a6 0x24e46a54b978aaa)) (q (w 0x34ac6968d30993b 0x18b43f480bf100a 0x11e42f48899111a 0x34ae64c8d4a8bd3) (w 0x1fa22f4c4790bd2 0x352a696c88d193a 0x34c625d877b10ea 0x22345df87e91a5a))) (q (q (w 0x11e42f488370a6a 0x26c0e8801e8bd3 0x32dc15880fc8137 0x40c3a541d185fa) (w 0xbf620a84110872 0xb8212ec25d11e1 0xb8623c85e915e6 0xae41a08a6b0f35)) (q (w 0xd063e38d21103e 0x201468f8d351a65 0x1dec690881f0682 0x309448184bb1a7a) (w 0x17a42c685d30c7e 0xb8441b87e90f8e 0x86c0dc434188f2 0x14d41c981b28437)))))) (q (q (q (q (q (w 0x17a423c82e1106e 0xbf403e875c8367 0xd7c1ac810f060a 0x1714512879b1a72) (w 0x9743bd8aa70732 0x201406182f712ea 0x123433286730366 0x1fa43e385e90b1a)) (q (w 0x226417088370a6a 0x6ce15c84790682 0x7dc69c84131165 0xbde3bd886904bb) (w 0x1fc04d81c503a1 0x4143ae879b0872 0x163440282f7021e 0x7463bd88370fd2))) (q (q (w 0xbde29c84310bcd 0x43c3ae84391a9d 0xda43cd808706be 0x7444ba85c51a72) (w 0x12ec25c8d3d0ef6 0x17a42c682b90366 0x20dc29a87e90f8e 0x11e41a0889905c2)) (q (w 0x74612e835e8367 0x97666185bd05ed 0x353c0dc855b160d 0x1d743cd843900fe) (w 0xb240e8810f020a 0x7463bd87c70b1a 0xc14188827b103d 0x1d7421c8d4c85ef)))) (q (q (q (w 0x21c17b835d021e 0x28940c2879b029e 0x5140dc85c51a72 0x74440284670252) (w 0x12e469e877b04ba 0x187431086650976 0x25cc40c89150c2a 0x14d41a088990366)) (q (w 0x1f1c3f482e1106e 0x18fc2f4858d08f2 0x62c66d8184810f 0x2d2c2d487c48367) (w 0x97664c893883a3 0x31e2170c2991465 0x71411842f785f2 0xbe62738c5a8463))) (q (q (w 0x252c4e682ab064d 0x85c14c83728557 0xc9e3328ae285fb 0x1a5a1a0c20d0bb9) (w 0xdaa20ac63f1a5e 0x172c1a4443982ae 0x694386434992ea 0x2d046a48804834b)) (q (w 0x119e3f487c705da 0x171644689c51a95 0x197c3cd82f91735 0x1dec64881050cc2) (w 0xc142e284bb1a7a 0x14d4105835f06b2 0x22343168467106e 0x225466387e90c7e))))) (q (q (q (q (w 0xbe615c808708f2 0x2fc15c8bbb1009 0x4143cd8acb103e 0x1fa444a820b151a) (w 0x16640438c8f0a6a 0x11e444c82f911ba 0x27945dd881e88cf 0x30c40285d90b4e)) (q (w 0x29442bb84670ef6 0xae466387c711ba 0x226417c8c8f0416 0x11e43f48087112a) (w 0x26c1d98bb888cf 0xd4415c81b10462 0x1fa444a820b0a6a 0x1e6c03f84e70692))) (q (q (w 0x1dec08781050eba 0x119c25d84b91a7a 0x323c29a820b151a 0x1fa43e3889905f2) (w 0xbe60438479112a 0x315c4e68a05111d 0x8ec2be881f17fa 0xf9c11b86010472)) (q (w 0x21345428a03183e 0x1f1c448884f0262 0xc9c5a5434983aa 0xe4c59f4327939a) (w 0x2d2c2bb86930c3a 0x52467943b38c7e 0xc1417e43e7817a 0x134c52a894b103e)))) (q (q (q (w 0x149c302825285fb 0xcb41b98c1f02fa 0x8343ae82fd0f36 0x223c2d483b303ee) (w 0x193c1a4888d07ce 0xbb440286311932 0xbe417887c7148a 0x21c66388950572)) (q (w 0x1ce217ec4790fd2 0x1f442ed83e105a6 0xc2196c5a91696 0x18fc28280318aa2) (w 0x204219809a87c3 0xcb40fb820d0eba 0x1a4420083e1111e 0x223417e84b91a7a))) (q (q (w 0x20143188c990692 0xbc41768a450ef6 0x1f1c427867f05e6 0x11e444a8cc70fd2) (w 0x20617c82b9010e 0x1fa429a8c9d1119 0xc9c268832c85fb 0x154459943498cfe)) (q (w 0xd24447850507ce 0x14d4427863f100a 0xbf428387e90416 0x225417c8081106e) (w 0x2fc23c8087198e 0xf9c1d9888e85fb 0xbec4028939111a 0x331c17e877b0186)))))))))) (q (q (q (q (q (q (w 0x20dc105853505f2 0x1fa404388950102 0x8c404d42f988f2 0x2fc08181b10822) (w 0x1e6c03f8359060a 0xd7c08781050eba 0x20dc10585350572 0x34f43bd87e9112a)) (q (w 0x20417c84bb0972 0x3242040c08708f2 0x197c40f879b1a02 0x20dc4478c8d156e) (w 0x4c40e482c915a6 0x15dc44685a11406 0xc145ca879a8137 0x17641ac81050b4e))) (q (q (w 0x323c10582c910d2 0x331c3f486310136 0xfe42bb8087112a 0x12ec3bd8d3d1206) (w 0x18fc44c86710d2e 0x352a04dc4790102 0x20da04dc09b08f2 0x26c14882891a4e)) (q (w 0x226433886971a7a 0x20423c87e90c7e 0x1fa412e8d4a8137 0x21c23c8cc7111a) (w 0x54c3e888d48363 0x29fa0e4c5a90a02 0xa641d48273060a 0x185431081c9111e)))) (q (q (q (w 0x207c41885770d2a 0x53c4ad88fd0582 0x18b4427863f1306 0x72609884010c9e) (w 0x207c118c29906e9 0x4c40e481f711fa 0x6c469e8d4b106e 0x225466387e9111a)) (q (w 0x11e404d8081010e 0x7dc18283708363 0x223c2d483b30d4a 0x1a5c2cd866507ce) (w 0x2254327863f0d32 0x26c040808708f2 0xea412b8a9c8393 0x95e28283930aa2))) (q (q (w 0x8c41b88a89103d 0x95c447832d03ee 0x92c0e48d3d0802 0x331c3f4884f0cfe) (w 0x2040438479112a 0x6c46a585070136 0x22320d8c479106e 0x30c402825d0392)) (q (w 0x20dc0d8877b0976 0x21c23c8cc70fd2 0x1dec25d825c8363 0x1fa40d8895b0592) (w 0x352c0438479198e 0x223a0e4c479111a 0x15dc2cd8b4b07ce 0x22540d8820b0136))))) (q (q (q (q (w 0x11e412581c90fd2 0xcb44474231810e 0x1a6469e840104ae 0x213c33f824b0462) (w 0x82c04d8081198e 0x1fa404388950362 0x352c0e4850708f2 0x8c4402408788f2)) (q (w 0x1dec25d80c30d32 0x34ac0408479010e 0xe8419b408188f2 0x2b6c45a40878b56) (w 0x6c64f888ac8137 0xdac4a581dd0555 0xe4c05f8cdc8393 0x95e2a883c28463))) (q (q (w 0x217212ec0b90f0d 0xb244348b0f03f2 0x1d1440780330c62 0x2b408680bd017e) (w 0x5cc02642ab915a 0xbee05c878285f3 0x255a17ec4250bad 0x3ac5dd43b38246)) (q (w 0xf8605e8d1881d7 0xf9e0bd88fb16e1 0xf0a233c0b90ee1 0x139e1c9806f0abe) (w 0x209a065c0cb0769 0x25ea1dac5670ad2 0x2441af45a18c46 0x180c23785248123)))) (q (q (q (w 0xe4c66883be88df 0x50e0a1806f015a 0x1ed429c85471072 0x33cc09081428b8b) (w 0x17162e288408b97 0xebc00885a1155d 0x139c67d83bf081e 0x16861c9863f00de)) (q (w 0x17ec5eb82210299 0x17a600583828443 0x185c666818d04f5 0x324c34d418d8c4a) (w 0x1e2a2fdc61d0c7e 0x180e3ed876b1506 0x1b8c18a85b50d49 0x109c5cc87370cca))) (q (q (w 0xb2415d82c70ef6 0x1404525895b0572 0x11e444885d30cfe 0x1dea213c64f0c62) (w 0x4a42fd84bb10b6 0xe4c2ad82030a26 0x2014213888d0b1a 0x14d467487e90c7e)) (q (w 0x2fc23c80811852 0x24a423c888f1986 0x109e6828ce48407 0x54c33782050349) (w 0xdac4e683270392 0x42c4768ab0834b 0x12bc3c98a510b32 0x17ee3388bc28393)))))) (q (q (q (w 0x1fcc3f588490fed 0x1c36277837a8c2b 0x12bc05f89391011 0x34fc5db47b59136) (w 0x1b3408589f518aa 0x1afc63747c5895e 0x209e257863f0ce2 0x21364428d0704a5)) (q (w 0x1dac12c885b8592 0x1fdc30a83a30172 0x11dc3f5862d104e 0x1fbc1a687e10c9e) (w 0x1fa43e287df0fe6 0x252a30ac20308f2 0x1afc13d87f7060a 0x13f402587dd098a))) (q (w 0xb241dd8bbb09ea 0xe0c159876b00be 0x2e43ed86190c4e 0x2fc3e680ad19f6) (w 0x1f143ef86150726 0x80c3f987a9017a 0x185623c87e9095e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,119860593524869),(6,999912927401312391),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,62871669684270893469147278),(18,936857034120347781),(19,995409876590117000),(20,98967322140813),(21,172881056735802090361200954206733092618280),(23,15302631621),(24,604186074318050047897455919272),(29,5638802049658628497813698349613074),(34,1076487869727113412),(44,7305671852796144656519),(48,8523422683936004055175),(49,936828446616682629),(62,8892267488468435869836),(64,9445872499604613038167),(66,633902378175100719843279036585),(67,35667481111223211886567503),(72,24483146194172589144940553),(73,9408668240540165546146),(76,4422080338314117699579800034803847),(77,139645896450142),(81,391840657452539923),(98,116560313417863),(100,314464879902148613501845110813),(101,14647106643980540108804),(107,391847256200241171),(108,2150128559605231334346751075393563),(109,633897844481704544926036197520),(111,999919526551478429),(112,1013430323353116816),(114,563009333223759925),(117,418865005472260125),(118,126458804101254),(131,711654512695975969),(133,140752589652175),(134,67),(139,9683563503006389360226722564636575695824484450308),(140,56631627399206),(141,10847144907794660253702),(142,8781695141208258961583),(143,218259904036963),(150,17614319690372888063741565640026431525),(156,69825297104947),(157,10773348927599370608644),(161,8560329707623531487394),(164,810742502202318980),(165,125355601207437),(166,1026919682631049348),(174,17614096554156082120619037040904036358),(175,1468220762757849094),(176,10847144912193109417990),(178,628946084066479732033795981447),(179,1040437629278322857),(186,819750800968704134),(187,1035923583082487942),(188,1035927981732978822),(191,15099961385),(195,144297005627654919562082713571980572934148),(198,1022421581300048037),(199,311994441502579288907440308268),(200,126455716831369),(201,279808000370424893023302664236),(202,572025879938302012),(203,2150158270771006118244577152696359),(210,191585055323866786004600531120887694464325255101227038),(214,4538430527368699109414),(216,131948576514089),(217,5963285945831437142467741565132836),(219,21103847472406052252360484705580523560),(220,102266259734690),(228,633902378470199082679293968448),(230,604186074244249544311061151885),(232,4685981960860659916841),(235,14610298723676822274079),(236,572024230804594735),(244,1144046262788145329),(248,9335178533710396661980),(253,55829868007631132777986213818562650153),(257,9335137995265362165847),(265,837766848812695697),(269,8892168410377017901201),(271,571992890495377430),(272,596757225045630496304264175748),(273,77378373745326616365777041),(280,9335097462319832801448),(282,292187098568775839151062065189),(290,1139534413736353961),(294,778596043439939530926515207961326157545338219166609858604),(295,32989107363876),(299,1040457421964214408),(300,92364614303784),(302,139652271947804),(303,869296994543542434),(306,279253966913847318),(310,531454996156563478),(311,309519165997544756919495245870),(312,104465954168998),(316,1107989974287311029),(334,140204712665271),(341,594275598289240448230928678941),(345,123709689569415),(361,252230719211118621),(365,262462633392378466706752110620),(367,77077322904561673680732317),(368,140750441865391),(369,77075699505508196780597405),(371,1139514621251829917),(372,9445818439364708311213),(373,572025879736934494),(375,563017030878896181),(378,9408830389920510238877),(379,1139514613868953628),(380,8523287575394876719239),(381,131955690438684),(382,941314451910262888),(383,1135012671898681500),(384,1135011022027219100),(385,8301953676907440758941),(403,5192923329947298166853689141870640),(404,311992928758686608703401328670),(405,77380587539267994372202658),(406,95044010363627624148350701133866339544845908481220637),(407,1148524020670759074),(411,4353927054535982620742),(414,860288145685758111),(415,1148522920622260386),(416,4169450606598088368145),(417,633902378470275643323538981022),(420,12857055422161852096099840084992131061491554399360681125421085),(421,1144019871287656606),(422,11274756136),(423,9371806280889343991966),(425,95043279612811681122021065756520622067831424904765481),(427,42041906573280111658965842854001745953),(432,279807395833728110513388732462),(433,1491011),(434,279253966913970214),(435,4685864843627693793311),(436,4685765759487552249885),(437,4685981958661636603942),(443,80273342496835),(444,1139534415078768836),(445,17614360255194815450199064448174727207),(446,224307217989731),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,9003074083391570214949),(460,1031444175731146949),(461,144294180105450492389471091393669242175492),(462,1148550411634647238),(466,1468229558850871302),(467,1139543209829392546),(471,126457663250566),(473,132504104542371),(474,131948576833616),(475,9445755388969925140655),(482,15053020595190753755202),(484,923326993851793540),(486,4353900032388126728239),(487,932334193106534532),(489,98967590600869),(490,986377388634980484),(491,9445881521099197178046),(492,119860593524899),(495,37783433390990833404936269),(496,131955690618992),(499,11341922358),(501,1076480171736342663),(513,1468229559052197894),(514,508963938873499696),(522,9445872497405590012092),(528,77078245453459833969107103),(531,77380661434350473959874753),(540,38387564205356127059632169),(560,50583239802948),(563,117110873784348),(567,35667370430758769226604627),(570,277331515939669825596911108140),(576,572007736318550042),(581,114362498449541),(582,9445872513900143747292),(587,1008892086827327573),(606,1139536613564719249),(607,463901001410486280),(611,9003074083391570354340),(612,572025879535558743),(627,125908377272489),(628,77380661375778386278105247),(631,572022031244599355),(641,262474119626695511910847709250),(646,574474000446768720772995268740),(651,1062977070777794724),(654,21103644531929143198848045331077283846),(664,1071984270166769830),(666,11274821689),(667,9076870067983295602854),(671,38387232159450402621153321),(690,1107989974219120679),(695,68723839262773),(696,19608465858292478390265315173784240169),(697,38387748456597691010768937),(698,34088551882774),(706,172884213794315999365151217887529065201710),(707,13429734148748914294828),(708,4685968424769855873046),(709,13429788191944442740780),(711,132506520756388),(720,9335097462869789941929),(721,1135039063399170220),(722,1135037413527748780),(726,4169432591651031146543),(731,13503521126143398363185),(732,9408924972109419520162),(738,72544072532012089383657536),(740,9408884439714383716527),(741,1044962122512638121),(742,633902378470275652120437309614),(743,1144046262788145326),(744,1144045712428351662),(753,36876591452319023630835731),(754,17613609726801645310645872814238875652),(756,65894242622850079749456006),(757,8892402627796626940069),(765,42540468506037651764304531173369454633),(769,445709194857034437960996937768),(775,1022420481855627428),(778,76473044552258288213483560),(781,1144046262251085993),(803,134702322122836),(804,14228570166),(828,633902378027486230457500319903),(830,1144052860663316666),(832,309522188570411273565680205885),(838,572019282063188035),(844,1153060608667254972),(846,8781695141205239062694),(852,69826371108926),(853,3726535067654991265837),(856,633902378359595187678180262094),(859,1153061708313116862),(860,113260906021007),(861,4280099519452997394473),(872,140752589553759),(876,81073589989720068),(877,869299194035675185),(878,212945636062480596847296561156),(879,1787965337157812228),(880,563017029805318204),(881,1751958533056086060),(882,1823994134176776196),(883,3350807),(885,1319612968828518444),(886,3252503),(888,105015844151461),(889,3318049),(891,4169256928723025199145),(893,3252519),(894,252559716987521837668862312452),(895,1769972931565568044),(896,14352044320389790793794),(897,1783483730447679532),(898,14499618272979467206722),(899,1819512527466643500),(900,1842030525603495980),(901,563013731270221853),(902,11601985140022611025475217706398609060122295869479),(903,1747442840008957956),(904,563013732343963701),(906,12064648055249806393410),(907,3318087),(908,2576128490155799620174094575067180),(909,756685010740740136),(910,5152341178370962201361576002699430),(911,1148557008569901229),(912,3318097),(915,3318111),(917,144295676237479092629783422816950273032236),(918,999908529354784903),(919,1148557009173881015),(920,1026900988382969956),(921,954843394345042004),(922,864771401797632064),(924,307042076661112988414421516332),(926,172882053737945906179786646018786895183916),(927,1134987379439861884),(928,1139540463197888669),(929,1143994578694602878),(930,1080944183911415920),(931,80273342496854),(932,869295344739180574),(934,657604719426961424),(938,9335137994716412084412),(939,9445872482560169549986),(943,1148557008301383839),(947,9335137996365679403184),(953,140200686051494),(954,819735405523927094),(960,68725584339004),(969,1148557009039925461),(970,8523224525001905684612),(976,4612235521360380043309),(981,1153054010859307153),(983,1135039063399309484),(984,42208120910081845462372609562461544501),(985,1148557009375518910),(986,42540427884268366950526201971480133673),(987,1035908187637710950),(989,1008886589873487968),(990,12147802196),(992,1148550411231920335),(998,125908847075538),(1000,69826371084375),(1002,633901773527673929448258388080),(1009,810728206269186100),(1016,5132053815797784654234915712122974),(1023,1040435979876753580),(1030,563013732343971899),(1035,4612235521361185349677),(1036,9445872508951535780027),(1043,9408979020254294057173),(1047,127557309071529),(1048,3984965149811605413929),(1055,4169450606598088564753),(1060,572019281996062790),(1062,1416257952659979366082581759699859523508805638),(1064,132506655137927),(1065,1040432681274720425),(1066,1134992872366907445),(1067,1108001519562064055),(1068,19275956037725488373408608834446999556),(1069,1416257952659979366082581759699857324284026886),(1070,19275956037725488373408608834447286278),(1072,1085493419378909320),(1074,132506520920197),(1076,292763116058705949),(1082,3726535067654991192093),(1090,2150185501824687082371669408727046),(1097,139104395993308),(1102,1040435979809603750),(1106,8264708851355110244382),(1111,1085494518890414276),(1115,1139543212245655728),(1119,2398346976349900759069),(1120,15033876534),(1121,1835220),(1122,15033172053),(1123,1835093),(1124,5192923326320926995790571121336482),(1125,572025880072405054),(1126,572025878461472799),(1127,37783101282014371540017193),(1128,1148541614803255489),(1129,571992890830938160),(1130,157909795706376601273423300837851877720100),(1131,8302039248048467902494),(1132,531458844581601302),(1133,3210012722792375951391),(1135,1148550411634647206),(1136,572025879938170940),(1137,101709120962600),(1138,9408979022452780179644),(1139,12950091770787864870978),(1140,1008899234391130176),(1141,1153054010859307228),(1143,1148541614937571521),(1145,508967237945262128),(1146,1148519072331514015),(1147,1148519072331612319),(1148,9003074083391570215081),(1149,101709120978984),(1150,3691421732),(1151,572025880072536158),(1152,1099002018432434381),(1153,9445881522748867313852),(1154,572024229194113079),(1155,1035953273654026336),(1156,69827377872958),(1157,5637570588),(1158,2576128490155799620174094440783916),(1159,7822288786995836600404),(1160,9445881516150320652447),(1161,140753663434972),(1163,139646433132596),(1164,69827176415294),(1165,131948912214068),(1166,262470492037476332793191841836),(1167,9076626847213796270215),(1168,140752588628049),(1169,104465886945415),(1170,14905541226988472623148),(1171,3210026233591258038303),(1172,139104395993301),(1173,98966583279668),(1174,101708449873960),(1175,9445872508950931939516),(1176,9445872508949925167261),(1177,1013422629388877957),(1178,855785096552505513),(1179,127555698237603),(1180,633901772789241148366196744233),(1181,572022030171070526),(1182,77380587593335931865440464),(1183,63777626210742465494925444),(1184,5192923330550765231743238342590626),(1185,104464276152462),(1186,140752589553757),(1187,1148557008301629628),(1188,1153061707440586911),(1189,572019281996005438),(1190,1044961022799683748),(1191,1153045213625245893),(1192,1153060608667254963),(1193,2398315442904628437009),(1194,77078319244940828349309135),(1195,132504104542374),(1196,572025878662783005),(1197,454896551471783977),(1198,1507473),(1199,4685765759488022167590),(1200,122604070322238),(1201,140754602959055),(1202,522463190534520885),(1203,13540387581146570522690),(1204,2271904730338006202848682145497134),(1205,4685765759487552258079),(1206,9445881522749001547998),(1207,2150190453584585897409895756611588),(1208,623995533130310267332200071364),(1209,9445872513900143747260),(1210,1139514621721690274),(1211,4279914871868275204132),(1212,851249057237991532),(1213,9335151507164830122189),(1214,4169401045559898611741),(1215,4353724369459785146406),(1216,571992890495377446),(1218,10773389486384832880644),(1219,69827377856604),(1220,72846082535910472508784797),(1221,8855464076159572877366),(1222,9445818464106941382829),(1223,77078356133923176916361426),(1224,1148555905367113890),(1225,11601985148190550966955947994867929396000946683935),(1226,4612235521359776161861),(1227,563017031214735420),(1228,9002857885867559002276),(1229,554006529867972661),(1230,4612172464368527114300),(1231,9408924951217289207970),(1232,4169419059958408093734),(1233,8560320698775009263749),(1234,92363339276341),(1235,38387748713329811161399358),(1236,9003056068993060806820),(1237,3210026233591257939999),(1238,9445881522749001547966),(1239,563013732344234035),(1240,563017031214735452),(1241,35061062630343810759368745),(1242,563013731270230067),(1243,4612208486565724749877),(1244,140200014946463),(1245,4353724365611360108575),(1246,563017031214342189),(1247,2398346976348961243153),(1248,7084252354570109820981),(1249,572025877991792671),(1250,348491518001401018500682598973781785878569),(1251,8560329705973257527462),(1252,9445818464106941358256),(1253,8560329705973257527465),(1254,572024230469492830),(1255,9408852893623184015517),(1256,869298643609600157),(1257,9445881507352281538719),(1258,4353927054535982620710),(1259,116559507546152),(1260,37783211921946417150992420),(1261,73752887558569537844977832),(1262,1144046262788087982),(1263,314470321470415540720478142508),(1264,77078356138423475190014114),(1265,12349399175),(1267,77380144655277889709949087),(1268,572025877991710751),(1269,4353854987593880854550),(1270,563007134804615245),(1271,77378373727311667630719133),(1273,140752589652173),(1274,140754468741325),(1275,4612235513113438691357),(1276,1153054010859307215),(1277,77380144857964065217847501),(1278,1085495069048594558),(1279,1507461),(1280,77077323039681759478710324),(1283,69827377725500),(1284,14905446628856040955950),(1285,9445602261634255200415),(1286,69827377741886),(1287,572025877991768095),(1288,14905446628856175190060),(1289,4612194980714980483113),(1290,1040435979876753589),(1291,262474118076966323544475885574),(1292,55617339782623201728380967),(1293,1040432681274720391),(1294,15089914069593136472110),(1295,131956697014313),(1296,8855473099851636269140),(1297,16912449621),(1298,572024228724351007),(1299,633902378470018916152197423266),(1300,14228652096),(1301,105011884302430),(1302,4685981960860727042096),(1303,1080943079768596521),(1304,1157564200911634496),(1305,1153027619828457647),(1306,76472859994754360032903313),(1307,77078097884015240020369570),(1308,8855391997672062066729),(1309,1085494518890414216),(1310,77378373727307819071586463),(1311,14228414551),(1312,1482915),(1313,140752589652063),(1314,1139516821281816738),(1315,74357498236005667501957255),(1316,1148541615004549255),(1318,9335137998565105508516),(1319,572024229194031135),(1321,633901773675297423283573186764),(1322,572004985123282975),(1323,522450545882357813),(1324,1148541614803230913),(1325,9408668240540568223906),(1326,4685765761687112384543),(1327,571992890360979485),(1328,117109263745064),(1329,132506252263593),(1330,100067638255673),(1331,8855473082259450224692),(1332,4169256928722756567057),(1333,292766964819157021),(1334,1080989266974941236),(1335,1080989267109158966),(1336,1135039062794535017),(1337,131956832239721),(1338,810733703222796349),(1339,16913301621),(1340,633901773564598942793538855088),(1341,563012082607079492),(1342,15302295669),(1344,391848905400557599),(1346,3726512549656854413353),(1347,9445881489759491457199),(1349,126459138875433),(1351,9002857885867424759941),(1352,77380587534764394476380328),(1353,4612172464368527310884),(1354,9445881522749001416894),(1355,463926292258414633),(1356,4169256927623245013024),(1357,9076667380160534036652),(1358,626467786025566774630070681732),(1359,9002880406064719110308),(1360,1080994217999442092),(1361,1076422440328495152),(1362,5054876281347210813476),(1364,3837386691973973729321),(1365,936862535100989575),(1366,77380661434362020106969276),(1369,77380513828852892930859183),(1370,1144034165945630846),(1372,572022030170808351),(1373,495452590638030889),(1374,138546250604604),(1375,572025879736918076),(1376,35667481111223211684913193),(1377,9408979022453853921468),(1378,5192893616968061177324143782051902),(1379,69826908086334),(1380,9408924951217557602463),(1382,522476387627212836),(1383,531488534885449778),(1384,55529028624425),(1385,4280131070491999150116),(1386,77380661380308928101482672),(1387,4280131071041889673284),(1388,1139516820879220900),(1390,572022031244877918),(1391,69825297129531),(1392,9445881516150925017278),(1394,4686035980413735206944),(1395,108312969494662),(1396,1139534413736353968),(1397,6161680925769783910408),(1398,9076838520244908998791),(1399,572022031244574779),(1400,9408979023553701355727),(1402,35737685041193),(1403,277332120402588641210264829996),(1404,32947065759492297493610504),(1405,4685765759487485222944),(1406,463926291520200745),(1407,119860593524822),(1408,572019281391763503),(1409,454894352381419561),(1410,9408979023553500029150),(1412,572024230267830327),(1413,4612194982366664065072),(1414,1085473625552068770),(1416,1080983771162443888),(1417,1044949476047986823),(1418,1085495066833854599),(1419,8744801651410431770822),(1420,8560316187478465282246),(1421,2398328961401165709343),(1422,36876591452319023966339091),(1423,9003074084491283415253),(1424,6383316623166144610440),(1425,1468220762757849127),(1426,4353900032388126875727),(1427,1040437629076996243),(1428,77380587633854580723564701),(1429,11274985512),(1430,1139534415682830529),(1431,140752589668559),(1432,140752589545631),(1434,35667111960142563879755798),(1435,9408924972108614082722),(1436,77380144830940816776732848),(1437,11275083816),(1438,131956697530473),(1440,9408979015304142626978),(1441,9335137974922451017890),(1442,950348591616041092),(1443,12349218951),(1444,68917036616036402820743221),(1445,572019282331623472),(1446,572022030170808375),(1447,73753367372096930460377261),(1448,3726512549656988655657),(1449,572025878461734974),(1450,4685981958111276572703),(1451,1099004217925476562),(1452,522450546083692597),(1453,9445818463006959730857),(1454,4280153591239049781284),(1455,140753663434974),(1456,562996686424023069),(1457,35737819324445),(1458,9445881516150320775343),(1459,4169459613797343305769),(1460,123709958094993),(1461,797172872333721656),(1462,37783211800347027987382308),(1463,123709823778911),(1464,1507497),(1465,70126147096801536703266948),(1466,1108018014988288207),(1467,1148545463832297679),(1468,572022030170824763),(1469,77380661420846272550281435),(1470,123709958094929),(1471,4685765759487552249873),(1472,9445881514501254799550),(1473,9445881516150522241214),(1474,140752589652113),(1475,4279937389866277814301),(1476,7822288767752638365828),(1477,382841706145816605),(1478,999914030134444191),(1479,132506252460252),(1480,140200686051506),(1481,9445881514501254660255),(1483,1153054011261837488),(1486,2398355983548215984145),(1487,572025878461554743),(1488,123709957054545),(1489,9335137996365948010660),(1490,1153045214429700177),(1491,4611978786491785977888),(1492,123709958095053),(1493,1044962120297414791),(1494,572025879736934462),(1495,2398346976349430980625),(1496,77380144857966262831538351),(1497,123709823770783),(1498,4169450606598088564777),(1500,1153061706366836926),(1501,4026982453),(1502,68723168157725),(1504,1085495068646211720),(1505,42540427933790804225251401629472137257),(1506,70126147105816983369056424),(1507,1507463),(1508,981901280825409620),(1509,1085491219550183581),(1510,8560320698225253294216),(1511,10537189460),(1512,7600927857562304512143),(1513,2398355985748245864477),(1514,4611978786491785797661),(1515,1044935730206638215),(1516,1507337),(1517,6198808639032118452264),(1518,9335097462319832539309),(1519,391843957598109715),(1520,9335178535359059173437),(1521,1004372544080191591),(1522,4353927053985890770982),(1523,14315123789751604518916),(1524,508963937866604583),(1525,1491063),(1526,4612208498113482891300),(1527,1153061707440685263),(1528,37783101295547710410498089),(1529,4612194980714376503337),(1530,563012082606710825),(1531,8194407954428539141388107432525877),(1532,1148522370866495654),(1533,1843257),(1534,2576128491667288936085707345477676),(1535,9408663734191759081536),(1536,1071983720276615337),(1537,1026913079789002789),(1538,12349415569),(1539,262460819745340580137078677510),(1540,572017631654699070),(1541,1008926177124515936),(1542,4685936896273862271023),(1543,454894352247177257),(1544,2150173130585465956269840052797468),(1545,38387896309805347112812623),(1546,14610330271413866733609),(1547,4612068857384821760029),(1548,3136239257296285614109),(1549,117111948624005),(1550,119860593524821),(1552,15100870713),(1553,2150190453584401461496005454520324),(1555,139104395993245),(1557,1157565308946088000),(1558,9445881521099398504638),(1559,9445881521098123124919),(1560,463904850171043881),(1561,4058752127206894788649),(1562,12349415559),(1563,140200685887542),(1564,2576140873485828577022894038941727),(1565,6198840164781950550116),(1566,6530890553210060480550),(1567,9408852910117267865652),(1568,626471412655424642681155109021),(1569,563013732343971891),(1570,563009332753956893),(1571,981897982156128310),(1572,1035947774888738918),(1573,132506252247209),(1574,981897982156111924),(1575,9445818464106471358633),(1576,73753367372096930460311716),(1577,127005875314835),(1578,981897982156013608),(1579,869299743725289634),(1580,9408978994412817555618),(1582,1153054010859290769),(1583,869295345544487036),(1584,4686022498755535159343),(1585,77380587606847829990711515),(1586,498194489141433155398324351000794326597688),(1587,38387896309778955612127279),(1588,4685981960860726591535),(1589,9335137992517053178015),(1590,9371707178055021658238),(1592,38387896309805347112812591),(1593,138001461469350),(1594,1013431426018943123),(1595,1044961022799421573),(1597,508966138500735024),(1598,1148557008704381135),(1599,1044961570541600902),(1600,2535563671855448907461402672087084),(1601,140753663434921),(1602,1153054010859290829),(1603,9445818463007429730480),(1604,77378373727307819205804189),(1605,454910295300022313),(1606,9445881522746383933623),(1610,19275956037725488373408608834245861382),(1611,132506654990502),(1612,11274756149),(1613,851279296895164548),(1615,628947897750361596845895303334),(1616,1080962877890568244),(1617,127556302168104),(1618,8523265057949247439010),(1619,1080990365681262694),(1620,572019281996046430),(1621,1080989265364328476),(1622,633901773564567400001813487778),(1623,594274090083926928477748560008),(1624,2150098845719558045365482201071620),(1625,172882718351874466439072571169696284745734),(1626,633901773896676373164203933905),(1627,7084410015749225414812),(1628,344403809059678968895434483677964825722933),(1629,69827377872990),(1630,1499305),(1631,127557309087879),(1632,1026942225035608200),(1634,131952670482535),(1636,1144040760464621673),(1637,1153060607929049247),(1639,604187585659801015770146046120),(1641,1035953270701236276),(1642,1148518521837527202),(1643,131956697489513),(1644,1080990366486569012),(1647,626467483203608879636438351900),(1648,1013431976714690705),(1649,1040432129908023431),(1651,594280134270032894888849637417),(1653,486444288851746857),(1654,4686022498755535183919),(1655,1013423728363823249),(1656,9335065932723455115348),(1657,127008962683044),(1658,9335083949870810767524),(1659,860289795288826018),(1660,1139534415614607388),(1661,139102919499972),(1662,68010121088617062100770900),(1663,507587455961990950708201242668),(1665,8781690632659352674449),(1666,1153060607929000143),(1668,756683909819277361),(1669,12953510024),(1670,123159597596768),(1671,55011880834215846563291189),(1672,7674561686727914750087),(1673,76775645023108766505173127),(1674,8855256872089779871773),(1675,8265100664523429699637),(1677,35667111960142564081082390),(1678,633902378470154040083937042594),(1681,7084369465202650300469),(1682,92362802389045),(1684,1008906378532003876),(1685,1008923425794424889),(1688,5132004293662482769221814839607337),(1693,9445881516149314166943),(1694,9335061429123894853728),(1696,9445872508401713160405),(1697,65894242622850078675615876),(1698,1153045213625311391),(1699,1153054010859184287),(1701,123159597285428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201457782a712b5 0x15f42bd80bf06f6 0x74442489d50fa2 0x22544488a310b52) (w 0x193c23c80811a56 0x1f1630a8203198a 0x4c45a48be115a5 0x352c446862d0c7e)) (q (w 0x1b5433886151a56 0x11e444687c506a2 0x1f1469880810406 0x11e430a8d2b111a) (w 0x13446548b248f8b 0x16a4327832d0bb6 0x175c2128098865b 0x1a6c2bb85990b36))) (q (q (w 0x7f43ae8c950572 0x16a419681f7041a 0x141c448884f0cfe 0x26631880330ef6) (w 0x32541e6c6050799 0x82c164825306b2 0x17c31880991462 0x201430f877b0066)) (q (w 0x2fc5ab80b90f76 0x213c327863f017a 0x33ec05684791122 0x106c04e40998726) (w 0x1d7403584330776 0x201419681f7041a 0x213c33f8a31017e 0x10cc013441b88f2)))) (q (q (q (w 0x1e6c3ae807f00d6 0x20144348105021e 0x1dec20d820b017e 0xe4c04c84bb1a7a) (w 0x331469587c50a0e 0x80c44a80810c2a 0x116417a402788f2 0x2663668d408103)) (q (w 0x256c3fd42f59082 0xdec05f8aef054e 0x15ec42489d50fa2 0x20e42d481d10afa) (w 0x35043668a31107a 0x331423c864f05ea 0x24e448d42a79842 0x32fa20dc477113e))) (q (q (w 0x21243f1839f0566 0x2fc48b80ad18c6 0x17ec31f8477017a 0x12bc20d863f1272) (w 0x228c1a4877c8b37 0x2fc41380b9100e 0x18fc20d820b0b36 0x158c61084af198a)) (q (w 0x185401382a7021a 0x21d417d43498406 0x308444f80bf101e 0xacc1d7441b854e) (w 0x33ec1e183bf085e 0x2bf40c58387009e 0x15ec386459b8262 0x21244ea87d10afa))))) (q (q (q (q (w 0x193c4098a671696 0x166c05f81b10416 0x1afc6108203198a 0x166e30a820b004e) (w 0xcb4386c0b90ef9 0x2fc403477d8416 0x166c451877d0f8b 0xa9c1a486bf0836)) (q (w 0x1854662867f021a 0x80c2b180271842 0xc9c5d285da854f 0x34143ea43278b52) (w 0x7221a4c8410d9a 0x42c55a41c9884e 0x181411a83268837 0x16a4318824f04a6))) (q (q (w 0xf8c1ee801c846b 0x28c592891d030e 0x60c30085fd0cde 0x27340d2815902fa) (w 0x131404d843906d6 0x1f442eb842509e6 0x8142d4810d0c9e 0x8d417b832703fa)) (q (w 0x15dc2cc81c90836 0x18fc20a86930572 0x33ec6108cc50c9e 0x12bc3e6861f0726) (w 0x2743a9401d8692 0xeec0fb820d0092 0x1dc402f82b3065a 0x2fc05c87350ff6)))) (q (q (q (w 0x743668a31017a 0x11e433f810d0692 0x33ec2838c21198a 0x12bc3e6845b0726) (w 0x26e0858b10803b 0x187c257863f1785 0x331404d84af0f9a 0x185400e839319f6)) (q (w 0x18fc34985990406 0x9c25787cd0c3e 0xd5409c409b854e 0x131415582531966) (w 0xcc15982c909ea 0x2e431887450f06 0x22b448d88bb017a 0x4343e6845b1842))) (q (q (w 0x94c1e6885c8147 0x1d0c164803306b2 0x2bd408680bd04ba 0x1a6c0e583d28307) (w 0x60c5a585770a36 0x18fc12586310362 0x60e1058393198a 0x166467a8c9b0d35)) (q (w 0xacc1dd83ab0022 0x2f405f87e300be 0x187c1c98cfb0c7e 0x12bc3e6845b0c46) (w 0x11dc0518183030f 0xe4c67d8c210c9e 0x1f3422d86230c3e 0x26c35f801d095e)))))) (q (q (q (q (q (w 0x80c30a8027054e 0x1fb436687b4803b 0x223c6108203194e 0x2022013c479003a) (w 0x1dfc43a809b817e 0x226c013883b0172 0x744478c210fda 0x42c624402788f2)) (q (w 0x18fc36686930b32 0x1f3430f839319f6 0x7444784af004e 0x32e413d40a388f2) (w 0x2eec025879f1046 0x21a416483bb020a 0xe0c3bf805f0566 0x1f2c05e81870172))) (q (q (w 0x18641c98cfb1842 0x1f3422d86230c4e 0x28c41d820b095e 0x223c3f688a7004e) (w 0x7623c8203003a 0x9e037847911d1 0x774603813511a9 0x1f444a58ab90746)) (q (w 0x134c52a884913aa 0x1404316864f0b52 0x9e013801c8147 0x10ac2eb41839252) (w 0x16448e83610ea6 0x94c39a81350582 0x8e42d680ad04aa 0x1e4465e881508ce)))) (q (q (q (w 0x1f44051839f029e 0x193c043884913aa 0x18b441e80bd02f6 0xf9a02cc5a90a02) (w 0x20e442080590506 0x1fea02cc099108a 0x2644138059017e 0x29cc013810d003a)) (q (w 0x15ec0ae40278306 0x343202cc5d717d2 0x207c2b080bd0442 0x11e405f88051a2e) (w 0x11e468b8d4a8147 0x60e1648bd282bb 0xc141a28b290ef6 0x11e468b41878686))) (q (q (w 0x13a40c3879a834b 0x1f1c33886611a3a 0x27542358a18830f 0x61c44c85a91092) (w 0x11e444a864f051a 0x248c68641878536 0x80e05c877a8393 0xc141a3879b0306)) (q (w 0xa340c386d50392 0x57440f80bf100a 0x11e4483888d0146 0x28e0138351003a) (w 0x57605c8b630f0d 0x5760ae80bf1025 0x11b44a58d1505f5 0x60e1888261043e))))) (q (q (q (q (w 0x246c424846b1295 0x5740c187c50622 0x9c23b8929104e 0x24a405141838146) (w 0x3540568c6c830f 0x20b414d81c993fe 0x60c051801d104e 0x6f45a54221830e)) (q (w 0xe8c1b088d5180e 0x212404389d50fa2 0x193c41488250b52 0xc5465e85010c5a) (w 0x16211ac17b0616 0x1f441d184c516fa 0x21244a5808713aa 0x193c41488250b52))) (q (q (w 0x12bc11a817b197a 0x16465e882080b3 0x740c181870442 0x9e051810d004e) (w 0x28c013892914e5 0x166346885e804f 0x9c051c55f0b41 0xa6c6024027803a)) (q (w 0x28c04c4183905a 0x223c00e883b1252 0x209a051c02708f2 0x7dc46941879252) (w 0x2d8c05c877e8443 0x208a051c0a3004e 0x9c00e80a3197a 0x343200ec0270136)))) (q (q (q (w 0x4c46948299178e 0x22346a584790fd2 0x9e23c883708f2 0xa8c05f80611a19) (w 0x9c23c8837003a 0x2d241648202804f 0x11e40138535100a 0x2f4286409b817e)) (q (w 0x1f1c14d8c5300c2 0x69440f40618ab2 0x9c00e880500c2 0x9e05f84790136) (w 0x26441c8ad10ff5 0x30ac4e24061804e 0x15f4182824c8137 0x8dc11d817304f6))) (q (q (w 0x303c675824f0e6a 0x26c42280bd015a 0x4c403088150cc6 0x1f7c41e88390ff6) (w 0x11e4494809905ea 0x308400e810d095e 0x18653e864f004e 0x2e430185fb19cd)) (q (w 0x15dc4948cb51292 0x18fc33887930d7e 0x9a04dcc21095e 0x2b4440940a39252) (w 0x343a0d2c7f71146 0x35405680b900be 0x2d1c3a8420384c2 0x1db4056810f0fc6))))))) (q (q (q (q (q (q (w 0x203c10580b906ba 0xc4405e82030fb6 0xa9404d80a3034a 0xd440138c2104c2) (w 0x21d43c3409b80c2 0x1fdc45188130172 0x216a0d2c8271842 0x1fcc530876b0066)) (q (w 0x2e408687ef0fd6 0x93c1a987828407 0x8d60d8813110ea 0x3254126c31506b1) (w 0x337c10580330592 0x6c411a889f0e62 0x147c05680b90406 0x26c05181a5021a))) (q (q (w 0x193c6108061017a 0x6c600e802714fa 0x9ec5d985cf0a6d 0x1d44087835d060a) (w 0xda43c68ce30106 0x5cc02f83ad009a 0x198c056890b0fc6 0x1f6c40787f90416)) (q (w 0x209c0d280bd0362 0x3084030809b0146 0x9c00e84af08ee 0x594056873480c3) (w 0x15644228a550f22 0x743fd80bd00de 0x264413861b102a 0x184013801d1252)))) (q (q (q (w 0x26e0c380268107 0x77c5dd82c70055 0x11b45638adf0d52 0x193c188821f1302) (w 0x2b468987e28057 0x5741b3802b0f1a 0x1bc05e809b0146 0x5ec00e851f050e)) (q (w 0x20b2015c08300c2 0xcc426415d8c36 0x209441087751a46 0x1fe43d883511052) (w 0x57405680b90c36 0xac05e809b1252 0x29f408680610106 0x2fc013801d0c9e))) (q (q (w 0x186240891c8057 0x20e25788931679 0x29bc11c8b871955 0x209c2e2861b051a) (w 0x2e40518a6d0132 0xac00e8a7d0106 0x2c6a013c0bf004e 0x1414118402b820a)) (q (w 0x9c00e85510b96 0x9e49d8992803b 0x20e3fb83110fb9 0x4dc37f82bb04a1) (w 0x18e408d86fd0df2 0x35c13480d10d56 0x26613f823912fe 0x26e40582ef1079))))) (q (q (q (q (w 0x28e2b5856917c9 0xf1c21e85d10bd5 0x5442f240d1834e 0x137425184f481af) (w 0x4de5e284688237 0x13d20aec4e119c1 0x22820b2c4e1171a 0x61e44b887910c2)) (q (w 0x6962bc85490bb1 0x14bc296804b02e9 0x28f416e8b0c8363 0x25c2101c2e913ce) (w 0x13da118c60b0c2e 0x7441a4235894a 0xa5c49a427f9066 0x221c0f8887e854f))) (q (q (w 0xb7608789528557 0x2004174c4771005 0xbde26d8c2e85eb 0x7417dc4770e65) (w 0x2400787c3064f 0x152c15543438026 0x154446442ab8a9a 0x16a41b0888110fe)) (q (w 0x176c2ee85b10b5e 0x13143cc84251572 0x11f427b8ccb09fa 0xbdc445884b094a) (w 0x2d0c443820d0ce6 0x1d6c36687570fce 0x192c15587c3146a 0x19cc17b888b094a)))) (q (q (q (w 0xa6436687570fce 0x198c4a042ab8f86 0x15dc510869912a2 0x13f421285dd0bb6) (w 0x21dc51a854d1472 0x1d5c3f283a70532 0x11dc00e87bf10f6 0x19cc17b84a50556)) (q (w 0x28fc3e142ab8d9a 0x51462b836e868b 0xa4e56c829305da 0x222a1a4c1ad0d49) (w 0x28cc52243538c96 0x1f0c36682990656 0xc4438435588ee 0x1a44522832d076e))) (q (q (w 0x21ac43b8a3905e2 0x20041d38a350656 0x21ec67c87bf0fca 0x43414e82990cfe) (w 0x141c61084af0d9a 0xa4a018c3550c7a 0x1b3433f803118be 0x105c5528cc08063)) (q (w 0x300c106829389f6 0x200c443875b085e 0x11dc61087e715fe 0x4c4149429d93ea) (w 0x1f944378a39085e 0xe9c51a829d1792 0xaac4fa82f51842 0x1b340188a91095e)))))) (q (q (q (q (q (w 0xc625783450532 0x1f941d3854d10ed 0xe9c44342938f7e 0x11dc3f387c30a9a) (w 0x2dc425780310526 0x30745e440318532 0xdfc1c183790527 0x42c1ec80150016)) (q (w 0x1b345e389f50062 0x23ca018c2990556 0x26ba14ec5a9041a 0x17cc34742ab8bea) (w 0x12ac04042f18d16 0xe4c2af85168103 0xb3c15f8bfc8657 0xe7402588de865b))) (q (q (w 0xe64256846886ab 0xe7614c898886c3 0x1d321dbc2d51365 0x1cec2c543d3937e) (w 0xb4448543e38e12 0x1ffc0f9869c87cf 0x2c320d3c1a702e2 0x9d613a8373048e)) (q (w 0x1056335866904dd 0x143220bc9d106dd 0x5ac0cf8bd700ca 0x21b220dcc530536) (w 0x2db2213c477003a 0x93a233c62b051a 0x15dc5ab86230716 0x190c34486870922)))) (q (q (q (w 0x2f1c63f438b8726 0xa6c2af83930286 0x49c299414380de 0x7417a446b8246) (w 0x16a43db44ab9006 0x6a41d981670fa6 0x6d400780090026 0x1436165835889d3)) (q (w 0x238228bc58d1499 0xb2c1f3453794ea 0xa3405f87ac8ad7 0x166e1f48c108b17) (w 0x162226bc8e709ad 0x82c0d245898622 0x1cc43e9871b0b5b 0x4c2a885550ab2))) (q (q (w 0x1ea22e2c00f0012 0xe1c1058425105e 0x15e44ce85d90bae 0x1a1c1f485848bcb) (w 0x238465d830b062a 0x1d144fe89090cce 0x15ac67987310bca 0x17143e184770e66)) (q (w 0x48400780090026 0x161631587cf0f72 0xa6c0fb88d30ee9 0x1ea40378937033a) (w 0x1cc466b854b13fa 0x4c399856b19e6 0x48c090800f0012 0x1dd22e2c5850a72))))) (q (q (q (q (w 0x24dc14d89090622 0x152c66b87a913fa 0x3c00480130a0e 0x22743ba45e58a72) (w 0x49400983050622 0x17ae091800f0012 0x17d613e89370a69 0xa840fb850d0fc5)) (q (w 0x30ec0378937033a 0x3c00480131212 0x17d42f281230242 0x16163e585850a72) (w 0x1cd43e184770b89 0x1f2c00780090026 0x1f5c19387468b8b 0x4c2d385c50bcb))) (q (q (w 0x259a2e2c00f0012 0x1a1c4cb85b70b06 0x1334679873106b2 0x2834399856b09a2) (w 0x1f3c3dc812108ee 0x1f2c2f585850c56 0x3c19387d70cce 0xa1c2c2c0090026)) (q (w 0x14d42c245b78f86 0x1dd22c2c7cb0ab2 0x161429786630b6e 0x48c00780090026) (w 0x16163e587c3024e 0x1c6c50987bd0f59 0x156423b87310fa6 0x197c29785510aaa)))) (q (q (q (w 0xc9c3eb85850e86 0x48c3e585c50f86 0x240098735024e 0x15843a24585801e) (w 0x1cc409889970f52 0x94c12786010716 0x2400980bf0fc6 0x11dc399856b001e)) (q (w 0x1cd419387d70c56 0x16de00780090026 0x1ea43ba829b126d 0x2400981310472) (w 0x1cc4129824f001e 0x15ac3de894d0fc6 0x4842db84770e66 0xc9c3eb862b024e))) (q (q (w 0x3c00480130e6a 0x16dc2c58a3e8b6f 0x24009800f0e6a 0x19c435e89728b17) (w 0x17162d984d68b6f 0x1d1a2f5c4b51751 0x3c00480130b16 0x4842ad894c8b17)) (q (w 0xb5c00b45f5824e 0x180e618871a8bf7 0x162c29c85451945 0x242427486028c2b) (w 0x162c00780090026 0x12b421783d889d3 0x180e27b84fb0946 0xf6430dc4ad13e5)))))))) (q (q (q (q (q (q (q (w 0x1b1c30184df09b6 0x12b436789128cdf 0xbac1ec87450d17 0x4c26284dd09c2) (w 0x1a362c5800f0012 0x26f41ef87d10e55 0x1b3c3e985a905d6 0x1e24606868d0c06)) (q (w 0x1f644f4866709d2 0x1ccc3e386150cde 0x1f5c3e1847708f2 0x4c31882830686) (w 0x1f3c3dc800f0012 0x6a454d44e98b16 0x1dd42c58299024a 0x4960048013001e))) (q (q (w 0x32644ad8bcf0bf5 0x2419387d70e36 0x1d222fdc00f0026 0xecc3e982eb09a6) (w 0x11dc19387d70bf6 0x4c00487750f86 0x162c61b87d9001e 0x2d5c3d7851a8767)) (q (w 0xecc3e485f50726 0x6a4092860b0c32 0x1ccc19381270242 0x4c00487c308ee) (w 0xece2748125801e 0x1efc274c4770e8d 0x1eb2301c0bf0bf7 0x180c3d6468d9482)))) (q (q (q (w 0x3c00980090766 0x180e5b887a88767 0x2b72347c4790f85 0x55c61985270812) (w 0x49430185b30c9a 0x49630a83b30d1a 0x4943a1866f0bf5 0x242c5868f0f8e)) (q (w 0x1d1a092c00f0026 0x4c00780090742 0x17d41a245fb8766 0x17ec29585ab0e8a) (w 0x19341d98a970f92 0xa8c38d854502ae 0x162c09282990eea 0x496004800f0026))) (q (q (w 0x168c09381211351 0x49c09081a90a2a 0x149c59185248767 0x59c5fa871a8b57) (w 0x6a42c581250f96 0x4c0078009036a 0x14e41d98cd682cf 0xece25184f6836b)) (q (w 0x4c00481250f6d 0x15dc4c345fb801e 0x182c38e846a8c07 0x14e42a081b50f96) (w 0x6bc09381230ba6 0x15dc32184c6835f 0x4844cb86870f92 0x29043f18631024e))))) (q (q (q (q (w 0x1ccc3eb87d90cce 0x4c004832708ee 0x33cc3e44127801e 0x1ccc09087cb02ce) (w 0x1f5c52087e308ee 0x24009800f064e 0x7645be88f282cf 0xbac1ef84c517fa)) (q (w 0x1da425881670b52 0x49c16a82d70586 0x199c0d784770e66 0x1f1c3e787b90fb2) (w 0x29043f186310d1e 0x2419387d70c9e 0xf62093c00f0026 0x1f1a0b3c4ad0946))) (q (q (w 0x162c34781af8cde 0x243a38a3f024e 0x173a093c00f0026 0x6d6299852d03de) (w 0x10e2235c6671361 0x266c1c544398a86 0x18dc5e7801705ae 0x2fcc398438b8e66)) (q (w 0xf3c57f84770716 0x5fc09383d50792 0xe2c193873e8717 0xf541e483cf15fe) (w 0x11e4605438b824e 0xf3c1ea8aff0716 0x25c21c5c1270792 0xe14321855f064e)))) (q (q (q (w 0x19a424f8192898f 0x265c17885d7026a 0x15e431c8b5d0e22 0x1b1c042461585ae) (w 0x156430a87b6810b 0xeec1df8017084a 0x1cfc2a3806f0172 0x131c39884690c7e)) (q (w 0xe041bf83770ba6 0xf3c1ea8aff0706 0xe2c38d81270792 0xc9c05c84c0898f) (w 0xf241e783d515fe 0x1cc2193c4c7024e 0x109429c855f0c2a 0x5c03783bb077e))) (q (q (w 0xc9c1bc84b10e7e 0xe0c1c0837f06ee 0x49c263838b0e36 0x156403783be864f) (w 0xe041bf83270f6e 0xc9e1c5871b024e 0xf241e783d51839 0xc9e1938733024e)) (q (w 0x2bfc23b80bf0e65 0x49c1e483cf07aa 0x2472193c3270fc6 0x125416282d918e2) (w 0x182c48f42c5893e 0x321bbc29b0c26 0x1afc11a400d89c2 0x52401183bc846b)))))) (q (q (q (q (q (w 0x25c428981cf07de 0x10142d78cba8047 0x9bc16c868686f3 0xb144cb438b8e12) (w 0x15e433389871826 0x2ac05d8746858b 0x200c05f88c2877b 0x1d1a263cbfb051a)) (q (w 0x344230ac05d00ca 0x26d4542405b80b6 0x824084835e8cdf 0x6241d186d88d1b) (w 0x1fdc664896f0a52 0x22ac3278867116a 0xe4c5b987cc8747 0x85e10b89d08a53))) (q (q (w 0x1432347c65d1669 0x18dc5f6450d8416 0x1a764bb88128d23 0x32120fac1f50b9d) (w 0x14144e346ab895a 0x119e11c84668d7b 0x248c62580ad15cd 0xd6c10783051176)) (q (w 0x60c3b1882d06be 0x4a412789168dab 0x1b5636a887a8db3 0x1b540e482a10d39) (w 0x18ac09484791132 0x222c00e88bd05a2 0x2a6445d469d90f6 0x17c3a146d58fee)))) (q (q (q (w 0x1be6056886510c2 0x8243b1806b013d 0x1be40a5835f03ee 0x52e36a87f7088a) (w 0x52c36ac4791131 0x52e00e88bd05a2 0x52a233c4671025 0x52e43d888b0d3a)) (q (w 0x21ea233c2a108cd 0x52c3c3869d8172 0x52403c8b208297 0x2b405f87430052) (w 0x1d8c3d3806b005a 0x1a743c3810f020a 0x722014c14b10f6 0x43c3b1818308ce))) (q (q (w 0x7445e81290f0e 0x21ec0a580290172 0xa3448b40299116 0xa8c0e440298052) (w 0xa6014884510f6 0x1b62016c6d51115 0x245c05c878705ae 0x22f4014802d1842)) (q (w 0xa643d888b003a 0x2eec4168299178d 0x2e43a1878705ae 0x7445e8917015a) (w 0xb445d7402d90f6 0x7445e8c2100f3 0x2bb20a5c7f70412 0xe8c18281838cc6))))) (q (q (q (q (w 0x8f441681f906b2 0x4bc11b86050476 0x2eec019814b192a 0x1d0c3c3824f04a6) (w 0x2b405c8af50596 0x18ac0168845122e 0x219c45a801d117a 0x222c61087f710f6)) (q (w 0x52e2fe8680805b 0xeba0e4c4b109e9 0x95e003806704ae 0x2b521d1c1091739) (w 0x165c64344678d86 0xf1c1e884c08d03 0x110c21b8c4c8d3b 0x36e06d86b28dab))) (q (q (w 0x1b6621a84411899 0x1d420e8c57903a1 0x128c2ed86d5041a 0x131427d84f7084a) (w 0x20044078a6705d6 0x2044404854508ee 0x1b4465d46f98956 0x179c2d384ab1022)) (q (w 0x15dc4a289868da3 0x1f6c37c84450da2 0xdc2368c4ab1022 0x199c484830512f2) (w 0x17bc2bb85a70c56 0x8a425588110be2 0x202237cc4450da2 0x1bf62558811175a)))) (q (q (q (w 0x131426981010f19 0xdbc12f82b111fe 0x238a12fc7ad06e6 0x97c158c17b06a2) (w 0x203c53386fd060a 0x204440486530df2 0x2dc212fc6d10956 0xaa41bd42b18562)) (q (w 0x13fc29285270c12 0xaa62bb85810a26 0xe4c15481fb1695 0x190c31586670ca6) (w 0x1c1439281d1100e 0x1f4417584d108de 0xac43ed890907be 0x299c66c84771002))) (q (q (w 0x18ac12f86cf101e 0x1ff425588110cce 0x13b440486531016 0x7ee5dc84fa83a3) (w 0x313212fca871911 0xaa624184ad09be 0x85e4f782170445 0x32b2111c43d1671)) (q (w 0x24aa10cc219148a 0x1e43b642b188ee 0x1b4623c880486f7 0xd8632183611899) (w 0xfb4251842f1899 0x1b4640186d105ea 0x200a37cca7514d5 0xc4458446fd88f2))))))) (q (q (q (q (q (q (w 0x1d442bc883e8e0b 0x10943e68447100e 0x2042388c5410da2 0xbac409471b8956) (w 0x1b2c10c471d898a 0x1c960338b448433 0x1ce1c8807307fd 0x13da395c2a31869)) (q (w 0x1db239ac4fb0da2 0x1b1c39a46f98df2 0x1d0e2568c4c8e77 0x144a0cac62b0329) (w 0x19dc358418d831a 0x1d263628ae08d63 0x2c223a1c4a30e85 0x196c18885a9035a))) (q (q (w 0x173e0f985ce8ea7 0xbe602f83ad05f1 0x1b6e5a586db0329 0xabe15781c519ed) (w 0x18dc40b8601076d 0x10fe21f805a8eaf 0x37413d86b901f9 0x7341ff40dd848e)) (q (w 0x736327835281fb 0xd4e18983090dc5 0x1ae6431801d108d 0x1d8e33183ad148d) (w 0x1d8c63b80b30e7d 0x288c43c47698a0a 0x1da62a887690efb 0x5c408e81f304f5)))) (q (q (q (w 0x2dd400a411d8cc6 0x146428a83f50b46 0x19ec15a8a1504b6 0x6ac05386290cea) (w 0x191412185050cc6 0xf445bb867c8357 0x20cc168877683e7 0x1a1c3428497056b)) (q (w 0x6d41d884f30c56 0x121424486770da6 0x18a433281f3002a 0x2bc05980a70ed2) (w 0x15dc0e98591153e 0x2f7428c851507ea 0x198c0b881b9028a 0x4c32282430a0a))) (q (q (w 0x16442e740af8356 0x6e412d86af0a2a 0x47413d82770c52 0x4c3228243014e) (w 0x14bc4e384190356 0x29e3318505015e 0x1cca057c5050ec5 0x29c05780b389d2)) (q (w 0x5c623b887a815f 0x31dc05741ab9116 0x17d43e940af8a0a 0x19145a741b5824e) (w 0x14644d1837e83e7 0x5cc1c0814704b7 0x1914282852f0a5a 0x198c05781b5014e))))) (q (q (q (q (w 0xfd619387448763 0x51e322825b028e 0x18a40a284650a31 0x9ec4ee86af067e) (w 0x51c0b989c7023a 0x29c32282430a0a 0xec433180af036a 0x144c2ef83b8823b)) (q (w 0x1d8c63b83930702 0x2bc0da83b1023a 0x29e05386450a0a 0x221a057c1270fa5) (w 0x12e434d411d88ee 0x90c14a8a1a824f 0x51405d83f4828b 0x29e05580a70a9e))) (q (q (w 0x51614c833506d9 0xff41fb83f101f9 0x634195414787f6 0x6361c986430aba) (w 0x1754206847f12d1 0xd6448c86a503b6 0xfa433f8abd0c96 0xb2c470866705de)) (q (w 0x2f41e741db8c56 0x12b462a425b815a 0x11e43f4432b8946 0x1f6c165899c86db) (w 0x1fac59e80bf0af2 0xec63f983870726 0x14e42a88b0b0fd5 0xec41dd83bf084a)))) (q (q (q (w 0xdb21d8c7f31a12 0x338c02f83b110a2 0x1f9c00e87f5075a 0xec63c587e514c2) (w 0x6841f8c2470de1 0xa6c037885304e2 0x1e21fbc5590836 0x5ec29a43fd8412)) (q (w 0x1e8c2aa8b148837 0xd7c104820b0e96 0x18943b14489875a 0x28bc182855504f6) (w 0x5cc331835f06b6 0x123a244c48919c6 0xbc0c180f901f6 0x1874312862307d6))) (q (q (w 0x32fc29886bd077e 0x17c0b983ad0ec6 0x242c03c8750805f 0xc1413d823704a6) (w 0xbc2aa8a2f06b2 0xbe40b9866319c6 0x15443ce402f8c56 0x1d2c2238875197e)) (q (w 0x1d94089810f0f36 0x122405c802f0f1a 0x1d32017c56b075a 0x1ac0568017021e) (w 0x28ec60540f980ce 0xf241ea83f50226 0x2f412d80170702 0x3e605c80f9015a)))))) (q (q (q (q (q (w 0xdfc1fa8555077d 0x10f41e140fb8702 0x3ea17cc38d0227 0xd442c580bd015a) (w 0x2b405e83d281f7 0x2fc017856b01f2 0x162c22e841b01de 0x1ac07d40f986a2)) (q (w 0x2fc077802f01f2 0xfda017c45d0836 0xbc1d880f982d6 0xd442c580ef08ba) (w 0x3ee300895e805f 0x1a1c63283e912cd 0x199c325862b140e 0x18ac333868908fe))) (q (q (w 0xec64848a0d081a 0x11dc23c81af121d 0x6be34f832f0f86 0xb3c1ac81bf0d0d) (w 0x2d4c0f088fe837f 0xf4e6628ca6865f 0x34ea1f5c6c11919 0x12bc67843f78d8a)) (q (w 0x8d626d82348837 0x25ea153c331054d 0x1b3c64143318c7a 0x12262af85ca887b) (w 0x2d3217bc67705ed 0x156c111448f8cae 0x49e31f81268447 0x310224bc2810ae5)))) (q (q (q (w 0xa2c43a44e9896e 0x21e32c80868a2b 0xf8a237c5f908dd 0x18dc1db43e38ace) (w 0x52e2f9814a876f 0x2bda28cc28b0ead 0x1b2453c452d8ad2 0x122624485a08ae7)) (q (w 0x80a051c64d0145 0xa045a842038d9e 0x168631b89d88b23 0x2a122d1c653134d) (w 0x190c09b45cb8516 0x173e319866e826f 0xb120edc28d03b5 0xa041cd42c58a8e))) (q (q (w 0x26632e80988737 0x22a013cacd004d 0x79e04f809703ce 0x222c40e88d31069) (w 0x17ce22284668bbf 0x26a2fac6cf16bd 0x19dc5bd409b8ace 0x120c48945f98d86)) (q (w 0x191636786298bea 0x196625384dd09f1 0xcfa32ec3c70985 0x119a337c1af0b16) (w 0x78c2974467966e 0x187632f861d1322 0xfd2211c4350845 0x140c304467b8016))))) (q (q (q (q (w 0x12844c34503959e 0x199c315826f0716 0xe2e3808729078a 0x261c0ca82d91821) (w 0x19f6361894885b3 0x13340ca8ced04dd 0x1a16327866709a2 0x11fe334847f0d11)) (q (w 0x21fc357c47710dd 0x1d42cb83fe8de3 0x10fe038843e80eb 0x1b4a2cbc4a709ed) (w 0x1cce08584f5086a 0x21c23a2c10f1739 0x1d2e4408477003a 0x2eb4185868505d5))) (q (q (w 0x1fd400e87e48d0b 0x7740f0852a8e9b 0x37e27280de8a57 0x13ea1d9c4dd0765) (w 0x27a3abc4f707da 0x1974275476987f6 0x1d4e0ab87528cbb 0xfcc58c47878a86)) (q (w 0x188447b47898772 0x1e7e4a78bc08c43 0x1f322a1c5431459 0xdca3d3c4590946) (w 0x8ca3d7c2290546 0xdbc0e280db1566 0x1ad206dc33506e6 0x225a3d8c67709ca)))) (q (q (q (w 0x15541d747b588f2 0x33cc1c980228f6f 0x1df2011c6430a0a 0xc3c1d147b9817e) (w 0x18b429e8ad68f8b 0x1f265b788cc8f8f 0xea3e5c55b1981 0x114c1e2890d0dce)) (q (w 0x19f201dc60708a2 0x1bf440246e7888a 0x277c06c84808f9f 0x32ec19789f70b06) (w 0x137c4098667130e 0x131446b870b0802 0x1a2c3b684910e86 0xbd45e589130e6a))) (q (q (w 0x1ff440586cf1006 0x202432684ab1022 0x30fc39a40d98aaa 0x1fea197c6c30d56) (w 0xd62240c8050e76 0xdec21685db03c2 0x7fc27387231842 0x15fc20a88070e02)) (q (w 0x1a2417886690af2 0x201431587fd1016 0x1b443a1840103ff 0xba440080e70922) (w 0x201439a86c3101e 0x160e36188ea86f7 0x1e239dccbd14c9 0x2da43a847d3841e))))))))) (q (q (q (q (q (q (q (q (w 0x1cec29a47d58fa6 0x30429445358faa 0x30843e745298962 0x1c04387473b82f6) (w 0x4cc334814b0e1f 0x152454989b105e2 0x4b4285414b8af2 0xd642fe866903c2)) (q (w 0x101c319880d132e 0x2ed44f6820b034a 0x1cec1f385490af2 0xba438d880b0ffa) (w 0x7861d68b12825b 0x2afc1628b7905b5 0x1db422381c885b7 0x20043fe880b058a))) (q (q (w 0x1c6c32784c5100a 0x52a1f3c20d0ea2 0x52e2a489ed08ee 0x204c16280b90ed9) (w 0x20140a5849111a2 0x177420384250dfa 0x202c32782f5034a 0x1fec2bc85490ffa)) (q (w 0x52e401871b025a 0x30543fc80cb04d5 0x204c33582b9028a 0xaac178813302fa) (w 0x202c54989871362 0x7dc2bc85490ffa 0x1fec401864f0296 0x4ce39d871b025a)))) (q (q (q (w 0x234447784db0da9 0x204c1f382da828b 0x124437e8805028a 0xba4401864f0266) (w 0x8340fe82050ea2 0x202c09687fb0296 0x6e2096c71b0ffa 0xcf413d80dd02de)) (q (w 0x89c10d40dd89d6 0x51631987a08267 0x1d44248844b09e9 0x242c16883fd140e) (w 0x5ec61087350da6 0xd4440984ab1022 0x189c0c187e28297 0xd8418280bd015a))) (q (q (w 0x131427084dd141a 0x204c4e1878d0296 0x11dc40084ab1022 0x2b40b987e28297) (w 0xa6419989ff04e2 0x5cc515827082df 0xa6440980ad0fc6 0x5bc3c684d3017a)) (q (w 0x11dc400814b0ff6 0x201425588111006 0x894652414b9026 0xc1414c86cf06e6) (w 0x1eb44e18a0f0ff6 0x5f64018813100a 0x1e340b7802f0ff5 0x201c096880f02fa))))) (q (q (q (q (w 0xbd425588110296 0x1eb407c414b8dfa 0x52e0a587db01f3 0xbd437e832f1009) (w 0x1f6c096880f02df 0xbda0bec14b01f2 0x27ec62641838d8e 0x6962dd85f90d86)) (q (w 0x4dc28983f912e1 0x12ac17a86430726 0x8140d287ce840b 0x3e40a5855116ee) (w 0x3e60be88070a0a 0x21940688c4b0291 0x3462ad858f071e 0x199c4048be30e69))) (q (q (w 0x12ac369880f1022 0x13220a5c3510d3e 0x52c402417d94ce 0x12ac408880302fa) (w 0x63424886028297 0x151466987db0f9a 0x12ac40880f91012 0x27542b2860882fb)) (q (w 0x124429b418d8a02 0x156c3e68529034b 0x11bc65e818d100e 0x23fc401862b02fa) (w 0x19340a586a5060a 0x204433380f91012 0x5f617488010956 0x13140e481a509e9)))) (q (q (q (w 0x12ac408862b16a6 0x1e84403418d9006 0x125424f87cd0e7a 0x1db453a88e10922) (w 0x199c31587fd1016 0x3720d2c4ab1022 0xe3421f861300ea 0x5943f188d71202)) (q (w 0x2c406081c90236 0xc1435081a50962 0x16d42d98445031a 0x1eb44e1878d02fa) (w 0x2044401869f1012 0x52c2e988010956 0x242a058c0f905d2 0x182c48040c185d2))) (q (q (w 0x200437e88050162 0x235c5c740b185d2 0xb4447084910162 0x1bf440289c30182) (w 0x18ac40180f90296 0x7fa058c4ab1022 0x1d0c258840114ea 0xddc48040c18922)) (q (w 0x2b43f185351492 0x201c09687db1216 0x2c440980bd0f9a 0x200425588110f9e) (w 0x1c44060880f05d2 0x3e4404880f19b2 0x12ac40887cf09da 0x200419782e91002)))))) (q (q (q (q (q (w 0x1f3c058881305d2 0x24b405e893e8163 0x116c13087ad0fb6 0x30617488010162) (w 0x4143c684e30841 0x29d4342835f1026 0xa4410582b10eda 0x200c30f88090ffa)) (q (w 0x203c05884ab1022 0xeea060c0c101f2 0x1eb41cf872508ca 0x116406086d908b6) (w 0x37617488010162 0xc14197818d1025 0x201c08c814f04f6 0x18643d6872510c2))) (q (q (w 0x30436c845b0c4e 0x3e440480dd08b2 0x1f3c17488010162 0xdcc0c882708163) (w 0x306199829901aa 0x74406c855b100d 0x18ac07c816f1026 0x2c43fd80311022)) (q (w 0x36640186fd100a 0x1b1c16f821701b5 0x31343a18a5881bb 0x466363873509be) (w 0x52e05882990ff5 0x299c3e883df0e1d 0x21400d88130cce 0xe1c2348b5d010e)))) (q (q (q (w 0x18ac3fe880b14f6 0x2024280880319b2 0xc4408857901f2 0x4b43ed80b10ff6) (w 0xba440087cd100e 0x36440786fd100a 0x2160a58b708037 0x315c08c86db1025)) (q (w 0x201c07e85770b3a 0x20243d687db025a 0x2c43fd80311022 0x52c07c80d9101e) (w 0xe3421d86230c22 0x1d0c00d8459189a 0xba440086fd100a 0x1c7427a401b810a))) (q (q (w 0x204407c88090232 0x203c05887fb0062 0xf44174880101b2 0x1bf4402801b085e) (w 0x61400c89848297 0x1bd40ec81dd0312 0x16043858701123a 0x2eb44c3876d07be)) (q (w 0x12c43338a670fa2 0x4640a588130922 0x2143ed8c21025a 0x200c00d83d10802) (w 0x203c66c82e91002 0xc4408862b01b2 0x1ff440586fd100a 0x1fec07c88090c9a))))) (q (q (q (q (w 0xc34371401b8162 0x8e2a88022810b 0x632058c6c50f5d 0x1fe418887cf088a) (w 0x5bc40982f50036 0x27a446b40d98ff6 0x6c3fc868b1006 0x12ac40886cf0e6a)) (q (w 0x1f3c06c816f1026 0x2fec3e740d985ea 0x23bc0858a0081f3 0x1f3a08cc7cf0d8e) (w 0x14d43fd412d987e 0x3644078119025a 0x242c36884ab1022 0x10ec3e7880308ee))) (q (q (w 0xaa446841198f9e 0x4b63e786c70e6a 0x6c3fc80b90df1 0x204440184771002) (w 0x1fec271878d0956 0x11dc4008119025a 0x2f320a5c7cf1006 0x14e46508a6d00da)) (q (w 0x14d2036c0d90f9e 0x1db453a806d06f6 0x4b43fd814b0392 0x200c23b880109da) (w 0x203c25588110f9e 0x722036c11901b2 0x424534412d89c6 0x138c27a414b861e)))) (q (q (q (w 0x1db4258814b0f1a 0x3e400d87f90fa6 0x1f3c40184771002 0x36440784ab1022) (w 0x1b603687510232 0x1b43fd811911a1 0x137c24040f98f9e 0x13b403680f90e86)) (q (w 0x1f3c40184771002 0xf44358406d9026 0x202c162890a81f3 0x6c3fc86510ffa) (w 0x46603680d9101e 0x200433f872b0045 0x8e38d80d908ee 0x59605680bd0fc5))) (q (q (w 0x200c23b88010046 0x8c08c88068047 0x200c23b87fb0e36 0x13442c082d88047) (w 0x202c4018bfd0fa2 0xf7c3e784ed0ffa 0x2424190831b0cce 0x203c3158cd911fe)) (q (w 0x194403680d914ce 0x8c174801b0ff2 0x131439a40238e36 0xd4418886d3141a) (w 0x1fe438d867f0046 0x1b434f87cf0036 0xeb40b2402381b2 0x46617480231002))))))) (q (q (q (q (q (q (w 0x30cc3ed88e316e1 0x12ac40889090622 0x8c1cf801b0ff2 0x33640368a671012) (w 0x2c3200dc0d90232 0x914011c21913b6 0xa7c32082ed15d2 0xbb4320802280db)) (q (w 0x8e17683750452 0x27e206cc6c91279 0xa7c4cf411989be 0x28dc2f0804482cb) (w 0xcd4330829906e6 0x5f610c88b682df 0x63611a89630525 0x10d435b82af0bd9))) (q (q (w 0x12cc57f84df0b82 0x7c42c68973094a 0x6a0c8c6710f86 0x30f4111416582ca) (w 0x153c0d841a58b1e 0x6c632f85bb0a0a 0x23ba0e4c29904e9 0x76625181d189b6)) (q (w 0x119a0eec4090a49 0x2bfa0f8c4450aaa 0x26520ffc4a50966 0x137c57f420587ca) (w 0x3ec584421789b6 0x7ca10dc31102ae 0x1ad20f9c5050a9e 0x1aba113c65f0cee)))) (q (q (q (w 0x2ef43c14245803a 0x7423b887684eb 0xaae24885ce8553 0xfd201dc03b0c11) (w 0x2e413a42af8152 0xaa445c847710ee 0x2f1c1fa4275910e 0x6c14f80bb0156)) (q (w 0x2f1c1f0427584ea 0x8f611e8b1c8563 0xb6602580430775 0x221c23b82b110ed) (w 0x9d613a88290532 0x2202158c2d70329 0x1a0216dc64f0c9a 0x1edc49942df844a))) (q (q (w 0xf1c00380671782 0x15545e042e98722 0x111460d83af0042 0x22ba010c395000e) (w 0x261c44542ed8752 0x3b42fa42f59112 0xe5401082ed000e 0x1e22283950916)) (q (w 0x8627d848309f9 0x191427e839d0985 0xc400484450d9e 0x1e13a82e9000e) (w 0xe7431484c31225 0x1dda174c6cf0062 0xba2176c77908ee 0xf640e442e9868a))))) (q (q (q (q (w 0x198419a82f71706 0x304275431b8d9e 0xe0445786cf0bea 0xf64008801506fe) (w 0x10c13840c18636 0xae414c836e8087 0x18ac50683050d12 0x2f1c12d432f8cce)) (q (w 0x131419787d70532 0xb448984fb0922 0x117422286cf0062 0xba418d80c1087a) (w 0x1c13a86cf0c52 0x220423b8870805b 0xb7c04985d08183 0x15843ca82a7189e))) (q (q (w 0xf1c36782970452 0xfcc2dc816e8127 0x1b3c2fa891309d6 0xd141e583c7088a) (w 0x894593817682df 0xb841b982710792 0x24c3678299178e 0x186c1a2816f0666)) (q (w 0x9d43678007005a 0xb6061801a800f 0x153c2c682190be1 0x70412740938d96) (w 0x5be00388c28187 0x8661a183a704e9 0x21fa112c42710f9 0x2ecc6234245848a)))) (q (q (q (w 0xb7e30082ee854f 0x13f2113c4db044d 0x12dc34c42e18886 0xc6e019888485d3) (w 0x14c216fc2df04a5 0xaec2e5432f883a 0x284c44443438476 0x11143cf4345906a)) (q (w 0xc44186818e86c3 0xdde2e38b80831f 0xdee23b801d0f2d 0x15c21c8c0c701ad) (w 0xa4a142c239050a 0xa121cac4b3095e 0xe7631b82cb0cae 0xe721d3cd251605))) (q (q (w 0xe5c12b439d8622 0xf6605c876a84af 0x17a21f0c4bb0ef1 0xf9621d842f0566) (w 0x1fd21f3c00b1a85 0x1de21f9c7df17b6 0x1da1fcc83505a2 0x25e04e8097038e)) (q (w 0x129c0e3c0110cf5 0x71a203c4b518ea 0x19cc14941c7802a 0xf9e00883e68813) (w 0x71a22dc5af04dd 0x71a232c4a90972 0xb0c34444678876 0x12061878ba688df)))))) (q (q (q (q (q (w 0x42c245c4db038d 0x122a170c2e109ee 0x122e27e84f70886 0x4d62be813516b9) (w 0x1fca042c3070109 0x111c222874f0fa6 0x351c62a44ab869a 0x12e63c583b30d16)) (q (w 0x294a264c72d075d 0x2fc00d43cb8796 0xf2e25483ca8a27 0xcaa292ca8f0035) (w 0x14a627d84fd09be 0x1b1c3f384770fca 0x14d63fb8b3b0fd2 0x10bc62a832b03a1))) (q (q (w 0x2cec3f487f70876 0x14d629a8b2b0fca 0xcac62a84db09ed 0x14a63558529086a) (w 0x1d343f289e90971 0x1b3c29a87e708ee 0x12e62e980070fba 0x298229bc74d0fcd)) (q (w 0x9841a888fb178e 0x1dac5de88e28a93 0xd4453080b9178e 0x117429b85490fba) (w 0x152623b874c8a6f 0x2e3a26cc47f09b1 0x1faa2b2c7e90656 0x6c0688a610636)))) (q (q (q (w 0x2e405f802f07e6 0x1a2c3ef8083062a 0x13743fb8c55141a 0x1f842b284c509c6) (w 0x24a43fa87ef069a 0xe4c09b40838fd2 0xc6e2aa85f2826f 0x1fac3218505163d)) (q (w 0x1f9a2b2c5770af2 0xb2c52b457193d2 0x1f7c1a680b70036 0x22fa2dcc5710a6a) (w 0xd342dc876b07e6 0x15c429a87df0cfe 0x2a043f345b98c6a 0x15c429a87df04b2))) (q (q (w 0xb2c01642598b72 0x14d63ef867f07e6 0x15c62e18bb10d65 0x6a2dcc637136d) (w 0x8dc12940b7816e 0x22c400e88728b83 0x894598841a8b87 0x171e23c84770d96)) (q (w 0x1e5c43880cf0d1d 0xe9c12285c70126 0x11e4112841b086a 0xa243df801b0472) (w 0x8a049c4770fca 0x1efc3658093053e 0x1b2c112891308ee 0x24e14f801a8047))))) (q (q (q (q (w 0x24c4038807d05cd 0x1b2463586591792 0x39c67c87bf0896 0xa262218cfc80fb) (w 0x71c038805b179d 0x1f40738cf902ba 0x33e45b484dd0512 0x3412d405b81ce)) (q (w 0x2fc434801a801b 0x1f6221875b021e 0x1de403e800d15fd 0x12bc27a87c308fa) (w 0x24a4443820b098a 0x2e426684cf0f32 0x144a006c4cd106a 0x222405c877905ae))) (q (q (w 0x1334444862b08fe 0x12bc596800c80fb 0x6a006c4c500fa 0x2ac00d407d84f2) (w 0x2fe320801a8157 0x6a0aec2a10035 0x90c00d4279852a 0xa26172801a8487)) (q (w 0xa920a0c1410035 0x92c0a442958496 0x536125814c8293 0x6a14fc24b05fd) (w 0x26e400d42a19332 0xb964ba801a854b 0x6a173ca270035 0x92c18042ff8c1e)))) (q (q (q (w 0xe9e323801a8603 0x6a221c9e10035 0x1ef400d447f933e 0x172e1258b728b8f) (w 0x6a062c24b0189 0xb8c00d40bb8176 0x17461258a9c85c7 0x32da2f0c24b199d)) (q (w 0x80c00d45e98496 0x17ce1258c9a8407 0x51a04dc24b0135 0x92c07e41478496) (w 0x29e053801a81fb 0x6a068c24b01a1 0x1b400d46038f72 0xef61de801a80db))) (q (q (w 0x4da00dc1f30035 0x17c1de41378496 0x8340c541f381aa 0x24c0f9424b8a9a) (w 0xb5c5dd881c8c1f 0x2a402f87468c23 0x6aa309c0b501aa 0xf02319c4df119a)) (q (w 0x111436789130f96 0x2eec16080d68c83 0x62444480310c92 0x284097812b16c2) (w 0x1d1c2a6824b041a 0x27fc3f3804f0eb6 0x2dc45fd80d512ba 0x220c443860f018a)))))))) (q (q (q (q (q (q (w 0x184c176886b1096 0x5f46458244809f 0x207421e84b90f86 0x28643585d3000e) (w 0xbb40508bbd0ef9 0x174c003881d0c26 0x1b432e40d7809e 0x18a406b847f0406)) (q (w 0x13c2fa86cf1226 0x1842027c7c30c26 0x1b602780930532 0x24c03680a11111) (w 0x293c3cc406d809e 0x2bfc0d58b310cce 0x309c25a877d042e 0x18a4262806d05da))) (q (q (w 0x20742fa86cf1226 0x18ca036c04f0532 0x2cc427d8799098a 0xf40af40a1885e) (w 0x16a40ab8c3304d6 0x1c5c2288609023e 0xb0c3838703123a 0x125c235857f0d12)) (q (w 0x1b1c0d582f50cce 0x124420384010142 0x1df41db884b1106 0x2fac03688870a9a) (w 0x207411c827d0c5e 0x24c15187e70532 0x1e62050c86b009e 0x35e5d9842f0f92)))) (q (q (q (w 0x11ac1ed837d0075 0x16bc26e8c8115fe 0x233447f87090f32 0x220c2628439091e) (w 0x11ba01dc6671096 0x15fc281826f08be 0x17742d785a90af2 0x1d6c23e820d0bb6)) (q (w 0x13d45b481c7084a 0x125c06b803b0bd6 0x15341db884b0cce 0xee11c862f110e) (w 0x2fbc0e8843b15fd 0xec0d586c711a2 0x24c13e877d0142 0x20745f582a30fce))) (q (q (w 0x1b4435804f0532 0x1d6c21283408077 0x1d045c284fd0aee 0x153401d86cd096e) (w 0xa8c3f3806d110e 0x102434b403b809e 0xe4446c406d8216 0x2cc43cc832304ce)) (q (w 0x6340d5806d03fe 0x300c36689f50c7a 0x222415c82c1025e 0x2d8452b825505a6) (w 0x207411c803b05da 0xa6404987e717d6 0x220c027827d0546 0xee435862f1096))))) (q (q (q (q (w 0x1a94465840d09ad 0xc7c383404f8cce 0x1b9437780d30632 0x18ec4354005800a) (w 0x7ea036c0b904a6 0x28626f83350d8e 0xa6413889e304b5 0x1de206bc7c30076)) (q (w 0x1244258868905ae 0x5f605c877882bf 0x220c600887f058a 0xec01888891096) (w 0x16a444085a70c96 0xac40be41d1800e 0x16c42d7884b04de 0x80e1618b5883f7))) (q (q (w 0x16a444080a703f6 0x222401d80070c56 0x11a20fdc87d0062 0xc1406b839910ae) (w 0x7ec23e800d1196 0xa6432180a702be 0x7443f386670076 0xc4444862b0c96)) (q (w 0x1c2d488810cc6 0x20c4016400d90fa 0x21fc16285790ef2 0x220c0e887e7001a) (w 0x192c01d80071096 0x3643e80311112 0x135c18e83250715 0x2b40208746805b)))) (q (q (q (w 0xa64685810313fe 0x133c26a802c8083 0xc1426280410f32 0x3448488ff07be) (w 0x212c44186670c96 0xc4444862b000e 0x3643e803b08ba 0x12b42458cd501b5)) (q (w 0xdcc17b81c5038e 0xcd436380a106de 0x32016c2990cc2 0x18543f38c210a9a) (w 0xb444580d5015a 0x1f0c01d80070ba6 0x1e62006c29910fa 0x119a016c79708ee))) (q (q (w 0x17dc0d64041885e 0x16043758984814f 0xb4437040d78af2 0x57e13c807c81b7) (w 0x188c05e85f30a35 0x18dc16f41ad88d2 0x7ee16b85b883a3 0x92e367822916b5)) (q (w 0x1712162c2751081 0x281c4848a0d092a 0xb7c24f8a0685bf 0x2ecc5e442df85a2) (w 0x256c3f240d181a2 0x2834188881b197a 0x34414682cb10de 0x1b3c26284dd1066)))))) (q (q (q (q (w 0x224c48984f510f2 0x34628f869f088a 0x2b7c4a587d1032d 0x14ec09a836b010e) (w 0x1b3441980878c72 0x131443582eb0efa 0x1041ed84fd09ea 0x2ecc4238873038e)) (q (w 0x147c0688a2110ee 0x20cc10788f281a3 0x2da459684250eb2 0x21dc28f8a2109ea) (w 0x1f1c1ee85d6826b 0x21ac41980870af6 0x211c4398b310d9a 0x21e429d851f1442))) (q (q (w 0x4d2043c87705d6 0x21c20d80d109ba 0x21e43b82eb10f2 0x87c2b18cbd0c91) (w 0xcdc1cf84710f12 0x2cc4366886b1066 0x194c09a841b085e 0x21dc29d851f1442)) (q (w 0x3464378087098a 0x13d209ac46b10ed 0x15e409a849105fa 0x21c26280d110f2) (w 0x288443b886f0a76 0x181455440878a3e 0x10f401140d184ce 0x17c5c4402389da)))) (q (q (q (w 0x2ec27485c70156 0x2ee3df80bf0126 0x1e5c6658b31038d 0x63443d80bb14aa) (w 0x1b34435802313ea 0x2ee27688c28047 0x4d65068c391211 0x19240c6c03104fd)) (q (w 0x1cfa0cbc427003a 0xa641388173015a 0x27fc4f181771056 0x210c415829904e2) (w 0x20720b9c19710f2 0x636444887d031a 0x65c4158cbd02e6 0x117401d4173831a))) (w 0x28a40b9847710fa 0xc54190817308ba 0xb9c30503aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614015394803177156301048845757890564),(3,123708011634800),(5,119860593524869),(6,106115153789014),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1085494519158644788),(14,16980287575),(15,62871669684270893469147278),(16,140752589643984),(17,9335065927774376722487),(18,936857034120347781),(19,172883050861813886856789872507386627129375),(20,139649050722388),(21,2398328961401165701149),(22,14228373534),(23,8523355129390428037185),(24,139103321989303),(29,123709286785110),(32,131956496613585),(33,855785096552194183),(34,1076487869727113412),(39,172884213976857684286674505240431135539230),(44,1080933736537448515),(45,76472860080309007312625748),(48,172881056532977998254357296043803621556250),(49,936828446616682629),(54,5792664981701860433970),(57,8707854109071897763973),(58,72845898136035275568423069),(60,4611978783192714027025),(62,1107989974287310900),(64,1148538315798208669),(65,72845639872590700931186728),(66,14352044306644888641580),(67,4868342873544214524105004889571381),(72,24483146194172589144940553),(73,12953526324),(75,62871669594184056575164548),(76,144296673280162957671179105701973771796520),(77,864759856120029237),(80,1148541613930717367),(81,58830784634918),(83,554003234286264358),(85,1204276),(87,1966243),(88,1148550409084190889),(89,116558031536260),(91,1286196),(93,1736801),(95,16980549684),(96,15436775526),(97,490925348490747949),(98,116558702633013),(100,314464879902148613501845110813),(101,14647106643980540108804),(104,2393581855891491147623942169370662),(107,2535581007852476854415173825634308),(108,76473450493253093336817872),(109,4612235508165166768157),(110,5172623587974355446208614662160541),(111,1148538314254704797),(112,1013430323353116816),(114,563009333223759925),(117,418865005472260125),(118,126458804101254),(124,77380661402831324217852123),(125,4686026973214279131174),(126,40546241087151246336802813209816137781),(131,711654512695975969),(133,140752589652175),(134,67),(137,1085495067304034440),(139,9683563503006389360226722564636575695824484450308),(140,1153061708514468047),(141,1013430326977495199),(142,16107044949),(143,218259904036963),(146,1335399),(147,9335178530960543686844),(150,9408852904619977990301),(153,1085469776657268881),(154,2576175535806227546357594954498079),(155,8560320695476474413109),(156,69825297104947),(157,10773348927599370608644),(160,125905424130100),(161,1031441424938508450),(162,563017030409134125),(163,73752924623204365634740277),(164,774711505958502453),(165,4169256925424154566673),(166,1026915284114505781),(174,12416524340),(175,135252682399796),(176,10847144912193109417990),(178,1148550409083961396),(179,1013431426489106595),(183,116561186054256),(184,139652204838999),(185,572025328839942191),(186,819750800968704134),(187,1035923583082487942),(188,1035927981732978822),(190,14294892572),(191,15099961385),(193,1148541614736023735),(195,76171218578922891765350484),(199,2251609940124150302693580440264748),(200,77380661434357071298175062),(201,279808000370424893023302664236),(202,69827377856572),(210,633898146344278563017076318246),(211,1044962119492493487),(213,17047388286),(214,4949492320208670982637319609450549),(215,140200686117036),(216,77077913371533558110601384),(217,5963285945831437142467741565132836),(218,15369674915),(219,21103847472406052252360484705580523560),(220,102266259734690),(223,37783433390964441904250925),(227,131956026753228),(228,77380329338894158101143714),(230,2080887),(232,4612172442925298810933),(235,14610298723676822274079),(236,1148541614736187585),(237,38388006918186353922916405),(238,35667370430758769427996751),(240,1044962121102794887),(243,62871743390167550533894278),(244,1144046262788145329),(248,9408924972110761697442),(249,12348735540),(250,1144046262788145295),(253,563000534714720285),(255,1139534415615606870),(257,563013729055604789),(258,563017031415865413),(265,837766848812695697),(267,1148541615004549206),(268,139101174423664),(269,38387453520367191903887401),(271,571992890495377430),(272,797206957395509303),(273,1153054011127603376),(274,16980377696),(275,9445881510652964200638),(280,76171440408285519812329668),(282,140204712927451),(286,36876591452319023966363667),(289,12282388532),(290,16980410468),(293,1085497267669442729),(294,4685765761687112515631),(295,32989107363876),(299,1031438677703188613),(300,756673460566294559),(301,117111881220230),(302,139652271947804),(303,77380661164109754017267869),(306,279253966913847318),(310,531454996156563478),(311,309519165997544756919495245870),(312,104465954168998),(314,16107708528),(316,12416639028),(319,139101106503744),(322,292188910518474554870438731817),(324,139100906020916),(329,119860996194508),(330,864792845495894069),(334,4685981958110336851985),(335,1135012671898484789),(336,9002857885867558862900),(338,140200014766132),(339,68010194902612204447850550),(340,139104327958615),(341,66797763674623240762204201),(343,131951932522628),(344,572025879400980509),(345,123709689569415),(346,7822284264151601283133),(354,16107044928),(361,252230719211118621),(364,114362363994247),(365,1884279),(366,292763115588919313),(367,172884213733461341402471083840784918888477),(368,9445881515600766533777),(369,77075441242078467832651828),(370,1139514621251829812),(371,633902378470018916152197267508),(372,9445872506202488275101),(373,572025879736934494),(374,14228357148),(375,563017030878896181),(376,68726725247036),(380,1085495067840979080),(381,954843394345042007),(383,1022420481855488052),(384,1135011021691519029),(385,8301953676907440758941),(397,1148550411634614448),(403,80273342496881),(404,311992928758686608703401328670),(405,8302030245798761267240),(406,21104029996757999467943174895263260718),(407,8560329704324594188454),(408,1139538264443338957),(414,860288145685758111),(415,1148522920622260386),(416,4169450606598088368145),(417,454899300452180009),(418,76169410694408231476174889),(420,38387748699819012279222310),(421,1144019871287656606),(422,11274756136),(423,9371806280889343991966),(425,14352044306644888551455),(426,1148550411634647175),(427,42041906573280111658965842854001745953),(432,9445818460807936663688),(433,1491011),(434,279253966913970214),(435,4685864843627693793311),(436,4685765759487552249885),(438,123156577312808),(443,9445881510652964102334),(444,4686036006805034360880),(445,139098824826910),(446,224307217989731),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(458,1139534415615705294),(461,17614035657403322253988199937570127876),(462,4686035980413466746921),(465,2398355983548215975953),(466,1468229558850871302),(467,134698496589876),(471,126457663250566),(472,21104030011616605038728964089338888248),(473,1153045214363558047),(474,131948576833616),(475,4611938249146934599721),(478,8993292340),(482,15053020595190753755202),(484,923326993851793540),(485,77380587606847829990662357),(486,4353900032385777819695),(487,932334193106534532),(489,131956831748201),(490,986377388634980484),(491,9445881521099197178046),(492,117109262975004),(495,37783433390990833404936269),(496,1139532216054497308),(497,37480722248663321169739820),(498,8302016733900568805522),(499,981900731069595794),(501,1148557007093506231),(504,860288146155643045),(505,9298023796647515365416),(506,131951194325124),(507,1148550410023739551),(508,864776898751414333),(510,4611978783192244264977),(513,1468229559052197894),(514,508963938873499696),(515,1080987620459790493),(522,37783470270965980770877486),(523,77378373754333815016538269),(525,1139534415615606868),(528,77078245453459833969107103),(529,72846562295392469364818062),(531,139103254085719),(543,923325345322639495),(545,77078356138423475189858356),(557,2576175538829833561149505236582446),(560,50583239802948),(562,1139542661952872654),(570,277331515939669825596911108140),(576,37781330191918563210821663),(580,1139538264443232425),(582,9445872513900143747292),(587,4686004449718382747689),(597,68009788849019162907181085),(606,1139536613564719249),(607,463901001410486280),(611,5771894841),(612,8486502186286723621018),(620,7099155359951196504190871119822878),(627,125908377272489),(631,572022031244599355),(646,37783101119885884466307113),(649,1744948),(650,454899300049428509),(651,1139543212379906212),(652,4612194960922965811241),(654,21103644531929143198848045331077283846),(658,9002857885867223064628),(660,77380661380305078602498088),(661,4353900032386247680047),(662,33854018585804027250196524),(664,1071984270166769830),(666,7859177758896089964584),(667,117110941745192),(671,38387232159450402621153321),(673,4685981960860659482665),(676,92367298945064),(690,69823325152393699567444008),(693,68725114413117),(695,68723839262773),(696,633902378359595188228338614447),(697,76473450484242045187252400),(698,34088551882774),(705,1148550411231936732),(706,12886237286),(707,13429734148748914294828),(708,4685968426419123314710),(709,1573027),(711,132506520756388),(712,454896551404675113),(715,1153045214564933789),(717,2211045119104011747347490360803356),(720,4612100382582213353508),(721,4685981958661636407358),(722,1135037413527748780),(725,807172572984498698003656917070),(726,4612194985665198825513),(731,1148557009375502524),(732,563000534983180341),(736,806208109000720437),(737,68176902283348),(739,8993275956),(740,9408884439714383716527),(741,70126147096801535897665589),(742,633902378470275652120437309614),(743,37782658519624205864443945),(744,626467786025566774629265080373),(751,9371810780634237337648),(752,604187585659801015770145947701),(753,36876591452319023630835731),(754,734167012603887740),(756,7084410015748688412725),(757,123709957972125),(762,132506252460225),(764,1148550411634614491),(765,1884323),(769,16912449588),(775,12952715316),(781,140752589594829),(782,631425288912419899384035377314),(784,1148555906038292639),(800,1085491218543550600),(802,132506252435649),(804,14228570166),(823,140200551833772),(828,633902378027486230457500319903),(830,1148550411231821983),(837,1085491219550281921),(838,2398346976348961234961),(840,4612194981816908029988),(846,1135030266232430748),(852,69826371108926),(853,1153054010859233485),(859,1153061708313116862),(860,68175560081475),(861,4280099519452997394473),(862,8560329707622524969126),(878,212945636062480596847296561156),(879,1787965337157812228),(881,1751958533056086060),(882,1823994134176776196),(883,140203907621023),(886,3252503),(888,15302557796),(889,3318049),(891,4169256928723025199145),(893,3252519),(895,1769972931565568044),(897,1783483730447679532),(898,572024230267854903),(899,1819512527466643500),(900,1842030525603495980),(901,563013731270221853),(902,125358620573724),(906,12064648055249806393410),(907,3318087),(908,2576128490155799620174094575067180),(911,1148557008569901229),(912,3318097),(914,116009349562505),(915,3318111),(919,1148557009173881015),(920,1026900988382969956),(921,76776087717974078922547392),(924,307042076661112988414421516332),(927,1134987379439861884),(930,2398355983548215959569),(931,80273342496854),(932,9408924972110560370878),(933,16980426854),(937,38387564205356125113475113),(938,9335137994716412084412),(939,140752589668557),(943,1148557008301383839),(945,1044962122311065735),(947,9335137996365679403184),(948,8154397742013869072520),(953,140200686051494),(954,819735405523927094),(958,16913170556),(960,68725584339004),(963,4685981958109330333737),(969,1148557009039925461),(979,125909182669013),(981,1153054010859307153),(984,9445881518898898518175),(985,1148557009375518910),(986,138553498501207),(989,1008886589873487968),(992,1148550411231920335),(994,2398328961400695939089),(995,59380540940356),(998,125908847075538),(1001,4612194960923167006737),(1016,5132053815797784654234915712122974),(1035,4612235521361185349677),(1036,9445872508951535780027),(1048,3984965149811605413929),(1064,132506655137927),(1066,1134992872366907445),(1068,19275956037725488373408608834446999556),(1070,19275956037725488373408608834447286278),(1074,132506520920197),(1076,292763116058705949),(1097,139104395993308),(1106,8264708851355110244382),(1115,1139543212245655728),(1120,15033876534),(1121,1835220),(1122,15033172053),(1123,1835093),(1127,37783101282014371540017193),(1128,1148541614803255489),(1129,571992890830938160),(1133,3210012722792375951391),(1135,1148550411634647206),(1136,572025879938170940),(1138,9408979022452780179644),(1146,1148519072331514015),(1148,9003074083391570215081),(1149,101709120978984),(1150,3691421732),(1153,9445881522748867313852),(1154,572024229194113079),(1156,69827377872958),(1160,9445881516150320652447),(1161,140753663434972),(1166,262470492037476332793191841836),(1168,140752588628049),(1170,14905541226988472623148),(1171,3210026233591258038303),(1172,139104395993301),(1175,9445872508950931939516),(1185,104464276152462),(1187,1148557008301629628),(1188,1153061707440586911),(1189,572019281996005438),(1191,1153045213625245893),(1192,1153060608667254963),(1194,77078319244940828349309135),(1195,132504104542374),(1196,572025878662783005),(1197,454896551471783977),(1198,1507473),(1199,4685765759488022167590),(1200,122604070322238),(1202,522463190534520885),(1205,4685765759487552258079),(1206,9445881522749001547998),(1208,623995533130310267332200071364),(1209,9445872513900143747260),(1211,4279914871868275204132),(1214,4169401045559898611741),(1216,571992890495377446),(1219,69827377856604),(1221,8855464076159572877366),(1222,9445818464106941382829),(1223,77078356133923176916361426),(1227,563017031214735420),(1229,554006529867972661),(1232,4169419059958408093734),(1234,92363339276341),(1237,3210026233591257939999),(1238,9445881522749001547966),(1245,4353724365611360108575),(1246,563017031214342189),(1248,7084252354570109820981),(1249,572025877991792671),(1252,9445818464106941358256),(1253,8560329705973257527465),(1254,572024230469492830),(1255,9408852893623184015517),(1257,9445881507352281538719),(1259,116559507546152),(1268,572025877991710751),(1269,4353854987593880854550),(1270,563007134804615245),(1274,140754468741325),(1277,77380144857964065217847501),(1279,1507461),(1283,69827377725500),(1284,14905446628856040955950),(1285,9445602261634255200415),(1286,69827377741886),(1287,572025877991768095),(1288,14905446628856175190060),(1289,4612194980714980483113),(1291,262474118076966323544475885574),(1294,15089914069593136472110),(1295,131956697014313),(1296,8855473099851636269140),(1298,572024228724351007),(1300,14228652096),(1308,8855391997672062066729),(1309,1085494518890414216),(1313,140752589652063),(1314,1139516821281816738),(1316,1148541615004549255),(1322,572004985123282975),(1325,9408668240540568223906),(1326,4685765761687112384543),(1327,571992890360979485),(1328,117109263745064),(1329,132506252263593),(1332,4169256928722756567057),(1333,292766964819157021),(1336,1135039062794535017),(1339,16913301621),(1344,391848905400557599),(1349,126459138875433),(1354,9445881522749001416894),(1356,4169256927623245013024),(1360,1080994217999442092),(1361,1076422440328495152),(1365,936862535100989575),(1366,77380661434362020106969276),(1372,572022030170808351),(1373,495452590638030889),(1375,572025879736918076),(1376,35667481111223211684913193),(1377,9408979022453853921468),(1378,5192893616968061177324143782051902),(1380,9408924951217557602463),(1383,531488534885449778),(1384,55529028624425),(1394,4686035980413735206944),(1397,6161680925769783910408),(1399,572022031244574779),(1400,9408979023553701355727),(1402,35737685041193),(1404,32947065759492297493610504),(1405,4685765759487485222944),(1407,119860593524822),(1408,572019281391763503),(1409,454894352381419561),(1410,9408979023553500029150),(1419,8744801651410431770822),(1421,2398328961401165709343),(1431,140752589668559),(1432,140752589545631),(1435,9408924972108614082722),(1440,9408979015304142626978),(1448,3726512549656988655657),(1450,4685981958111276572703),(1453,9445818463006959730857),(1455,140753663434974),(1456,562996686424023069),(1457,35737819324445),(1458,9445881516150320775343),(1459,4169459613797343305769),(1460,123709958094993),(1461,797172872333721656),(1463,123709823778911),(1466,1108018014988288207),(1467,1148545463832297679),(1471,4685765759487552249873),(1473,9445881516150522241214),(1475,4279937389866277814301),(1477,382841706145816605),(1480,140200686051506),(1481,9445881514501254660255),(1483,1153054011261837488),(1487,572025878461554743),(1488,123709957054545),(1489,9335137996365948010660),(1493,1044962120297414791),(1494,572025879736934462),(1497,123709823770783),(1498,4169450606598088564777),(1501,4026982453),(1502,68723168157725),(1507,1507463),(1509,1085491219550183581),(1511,10537189460),(1512,7600927857562304512143),(1514,4611978786491785797661),(1516,1507337),(1519,391843957598109715),(1523,14315123789751604518916),(1524,508963937866604583),(1525,1491063),(1528,37783101295547710410498089),(1531,8194407954428539141388107432525877),(1532,1148522370866495654),(1533,1843257),(1534,2576128491667288936085707345477676),(1535,9408663734191759081536),(1537,1026913079789002789),(1540,572017631654699070),(1543,454894352247177257),(1544,2150173130585465956269840052797468),(1547,4612068857384821760029),(1548,3136239257296285614109),(1552,15100870713),(1553,2150190453584401461496005454520324),(1555,139104395993245),(1558,9445881521099398504638),(1560,463904850171043881),(1569,563013732343971891),(1570,563009332753956893),(1573,132506252247209),(1576,73753367372096930460311716),(1580,9408978994412817555618),(1582,1153054010859290769),(1584,4686022498755535159343),(1587,38387896309778955612127279),(1588,4685981960860726591535),(1589,9335137992517053178015),(1593,138001461469350),(1597,508966138500735024),(1598,1148557008704381135),(1599,1044961570541600902),(1600,2535563671855448907461402672087084),(1602,1153054010859290829),(1610,19275956037725488373408608834245861382),(1611,132506654990502),(1612,11274756149),(1615,628947897750361596845895303334),(1623,594274090083926928477748560008),(1624,2150098845719558045365482201071620),(1629,69827377872990),(1632,1026942225035608200),(1637,1153060607929049247),(1655,1013423728363823249),(1660,1139534415614607388),(1663,507587455961990950708201242668),(1665,8781690632659352674449),(1669,12953510024),(1670,123159597596768),(1677,35667111960142564081082390),(1698,1153045213625311391),(1699,1153054010859184287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3460ab865b01a1 0x3360aa80cd04d5 0x42a0c6c12b15f1 0x65e1e383d10986) (w 0x2222107c03b1185 0x99e16582c907c2 0x1a2417783e90b0d 0x2602135c2cb0c6e)) (q (w 0xba444442f582ae 0xae416482cb0ef2 0xbde164877885d3 0x1f2053c193014d) (w 0x1c7c601407d860a 0x31645de888885fb 0xbf412a43198f86 0xc645dd82d71112))) (q (q (w 0x18c411c82830ef2 0x83c0d785130172 0xc6622e820e85fb 0xc7e05c8bbd0ef1) (w 0x2eea18cc31910d6 0x1b041b783218572 0x222c17e83191112 0x4143cc42fd8c1e)) (q (w 0xf1c21b80968633 0x83e10788348647 0x99401e824101a5 0x55c2a280d112be) (w 0xc44381852d0dda 0x153c5a8887e807b 0x2b2457f82b91392 0x1d2459b85bb09ca)))) (q (q (q (w 0xfdc19d86c50f86 0x1f0c190816481a7 0x2ef406f87788483 0x614094858f15fe) (w 0x2b242db81f71112 0x1514568887f0482 0xfdc069888102ae 0xcec05887e71932)) (q (w 0x722058c7c302ca 0x2c440e80d38cc2 0x2c636287c30676 0x1b143e1833501a5) (w 0x12069c887106a 0x12fc3ad83b700a6 0x16dc0fb822d1112 0x21fc5dd82b906e2))) (q (q (w 0x9b40668ad1018e 0x212c44181571862 0x1614182390d8a 0x1a1c60185770bc1) (w 0x183433282b904a2 0x1ecc1eb83711112 0x144408b370b76 0x8e431886c50f86)) (q (w 0x21fa002c7e70506 0x30c444081b1181e 0x1f9c00283050672 0xbf411c82830546) (w 0x1e6434f87c302ca 0x34c5f5881d0162 0x96a002c887106a 0x2b439283bb0756))))) (q (q (q (q (w 0x20d2058c1b50726 0x74444b40d384ce 0x1d5c42a835b020e 0xcfc65784eb0da6) (w 0x269413d8305067a 0xa5406a40df86a2 0x20aa06fc35101be 0x18c45dd82531886)) (q (w 0x1dbc16b882a820f 0x2f7c295839a82cb 0x55c06882c10363 0x4bc44488a90f0a) (w 0x55c0d880d08393 0xc7c16182d70efe 0x23f40978acf0392 0xa540b285370472))) (q (q (w 0xb6c3188c99089e 0x210c507879081a3 0xc1419e8845106a 0x6c613d8bff0532) (w 0x3540d880d1020d 0x37c64c86270c32 0x2e42bb859d0b32 0x144c0a3846301fa)) (q (w 0x2c41f383af05b2 0x14e42ad8551073e 0x190c27383c30776 0x188c31386190726) (w 0x2b40da872508b2 0x3461f684c08163 0x222206fc40f0015 0x181456040fd8f6a)))) (q (q (q (w 0xb5c169825310ba 0x223c44a877b1122 0x41e64c86310fd2 0x4bc3028ac110b1) (w 0x51e12782530256 0x51c16b84790ef1 0x12642dc41b18c62 0x6c43c141c985ae)) (q (w 0xed40e4877f0ed6 0xb6c64c8425020e 0x156c2a8803301fa 0x4dc05c83830a72) (w 0xf940868463017a 0x2b422c81b50162 0xfbc20783e681fb 0x190c2af88f9077e))) (q (q (w 0x1c9422c86230726 0x4de05880ad036a 0xefc2e5833101bd 0x6b409340df8c46) (w 0x190c1f3846507de 0x1a6a093c4590c3e 0xa20d6c643035a 0x20d42ed86c10b52)) (q (w 0x1d6c088820d10d2 0x8943f388870ef2 0x146c22e801d0e96 0x6b425d86230c86) (w 0xa743ad41118c3e 0x743a587e7110e 0x146c088896d0052 0x188c30c864308ba)))))) (q (q (q (q (q (w 0x221c1a0875a8053 0x15dc088c01d0fce 0x104c21984110052 0x14e42ad8551024e) (w 0x1c941c980fd01be 0x6d405883e5084a 0x144c09b80ad08b2 0x2b0c2d4888a8053)) (q (w 0x83415c80d30bb6 0x221c3ad8577028e 0x743a581110fce 0xfb41da844d0d3a) (w 0x18c416d8c99084a 0x1de40e488888163 0x41c44b40d390fa 0x37e23280d308f2))) (q (q (w 0xcc05883bb0756 0x71a058c2db1932 0x1e9c25682b31556 0xfd402f87cd0726) (w 0x3f601480bd015a 0x2c406f84331555 0x17c019810d05b6 0x15445d540b19932)) (q (w 0x2c61e980b081bf 0x1da083c2a312b9 0x84c0ce8095027e 0x3e407f834b056e) (w 0x189408386d7053e 0x25c42418487090a 0x12c024844d0462 0xefc34e83ed01a2)))) (q (q (q (w 0x157c0a1848909ce 0x37c28981b50162 0x2b41fa80fd00be 0x2e43e68643017a) (w 0xe02024c3930052 0x1de1e183b900be 0x1e6c40f810f0901 0x61c3bd875d106e)) (q (w 0x2c623c80d2812b 0x132406a827d012a 0x1174283814312ae 0x112422280b90a26) (w 0x4425484870906 0x2f403b843107da 0xa43e681b5015a 0x1242ad83bf0096))) (q (q (w 0x12e1c9805f01be 0x1dea04acc990161 0x326404a818703f6 0x17c00884a90096) (w 0x124405c845d0a0e 0x10c422287cd07da 0x2b405e855b00ee 0xa42898049036a)) (q (w 0x1bc2e8404b8726 0xf541c283bf0982 0xfb4222804b0702 0x2f4024855b00ee) (w 0xa428980b90f9a 0xa61c981b5015a 0x952024c33f0d65 0x25a025c1811846))))) (q (q (q (q (w 0x2e405e805700f6 0x10dc1e387a904b6 0x1ee3618b8280af 0x281c24f84950e31) (w 0x81c182807b0fee 0x43c03c835b0fe6 0x1fbc3ef83f30fa6 0x1dac20087e1069a)) (q (w 0x1f9c2a4801d0a6e 0x1cca02bc0570e9e 0x199c512878b09c2 0x13d203cc7df0d3e) (w 0x1fdc26f87c10082 0x15c258853700f2 0xf443f38549003a 0x1f9c4e1854880af))) (q (q (w 0x15c276808280f3 0x14dc3ef80790f16 0x1fdc361852880f3 0x17045fc407980f2) (w 0x1f74530851305b2 0x1e2c0e38259071a 0x13d435684e309b6 0x18ac29a832b09fa)) (q (w 0x14dc02b8079069a 0x1fb2041c7e70a92 0x13cc2b284c505d6 0x20c3fb86d3032a) (w 0x1fcc29a832b003a 0x152429b805700f2 0x12ac1ec40578fce 0x152429b87df00ae)))) (q (q (q (w 0x2ae202bc36d0fce 0x18c45c340798996 0x15e02b87e68107 0x2c0204ac49d01b5) (w 0x1b2427c4097862a 0x3460de89768163 0xf12069c4530bc5 0x16aa06dc4cf09aa)) (q (w 0x1a9437f85fd0e26 0x275a06fc65315de 0x24202bc7e700ae 0x12941ca408f811e) (w 0x3e6259892e8123 0x117407ec4770075 0x24a41e581c681ff 0x27d425780290216))) (q (q (w 0x3fc01141078d9a 0x18fc0114107820e 0x15a011c0ff020e 0x2a8434b40ff8546) (w 0xc545fe41078d2a 0x2eb417583df09de 0x42e33388170b52 0x1d62088c31103b5)) (q (w 0x11dc3ad41278fa6 0xc440e41378eb2 0x169c397413f8046 0x181440e81590a4e) (w 0x220c1298bbb192a 0x29140ea82b91096 0xb6c3a582f30ef2 0x153414787c31682))))))) (q (q (q (q (q (q (w 0x50e3188351000a 0x5ec0148c0311f9 0x11941f5881d028f 0x174c0a1863f11ca) (w 0x4fc4618351000a 0x5662638a5c8287 0x1e646358c8515fd 0x199433986a7062e)) (q (w 0x6440e6888b091a 0x60609f88350d92 0x7fc3bc84e10631 0x4fc41a8181096e) (w 0x56441a4187898a 0x1b240c8888b027e 0x35143cc41598572 0x1b240ff843502b2))) (q (q (w 0x7dc4b5879882b3 0x20d4263857318d6 0x644445858d027e 0x13140c0419d8d92) (w 0x67457f84410162 0x1b240ac848d0ce6 0x11040c380b082b3 0x4243ad40b182b2)) (q (w 0x15cc63581330f32 0x19cc33a80b115fe 0x20d436487c3091a 0x2c60ac858d027e) (w 0x1de40828b310f31 0x56405884b703fe 0x2c6364813f106a 0x4ce0f982791039)))) (q (q (q (w 0x1b243aa8d4703fd 0x7dc4b541598162 0x1e640828317158a 0x19943bc843502b2) (w 0x1d544b984b703fe 0x163444581cd0162 0x20d426386c90322 0x309c3bc40b1827e)) (q (w 0x20d40fb84c706d2 0x16f43a54159827e 0x60629c853d0bde 0x61e3648159172d) (w 0x2d7c613841f003d 0x158402b83a30eb6 0x56418b83c70b2a 0x20d426386c9086a))) (q (q (w 0x1eac3ad401f827e 0x20d426386c90746 0x10745ad8057027e 0x56418b801f0bda) (w 0x4fc41a86c9086a 0x16ac1c48714803f 0x15dc35287c70cda 0x7c2f785f10b4e)) (q (w 0x6040c3874b0a02 0x212c441831702b2 0x21fc09f88350d92 0x7e21a84010162) (w 0x1b242f3841914c5 0x312a0acc561086a 0x15dc3168509070e 0x566058887f02b2))))) (q (q (q (q (w 0x272c0a7895f1039 0xea42de85311116 0x13fc280874b18fa 0x21fc2b081590c0a) (w 0x4fc41a84c70162 0x6060ff889282b3 0x14f43e2815900ad 0x1eac3a5881d0eb6)) (q (w 0x2bc426f8c7d0cc2 0x131c33e87990302 0x1114058887f0d92 0x7c494886a82b3) (w 0x7340c08b310f32 0x7e36481591116 0x20d20acc2fd1039 0x68c02b41818c1e))) (q (q (w 0x5060a08056830f 0xffa049c093178d 0xa446141918aee 0x11dc04985c6833b) (w 0x144c46140938c1e 0x17602e80568347 0x20820d6ccc109f9 0x67c02b41b18052)) (q (w 0x6d65de8896833f 0x1c140dec40d0a59 0x4e630081390393 0x2f1a0eac17318c1) (w 0x11dc1de41db84f2 0xbb20edc1db0b8e 0xa820fdc779003a 0x156c06c41cf839e)))) (q (q (q (w 0x1b2407c40d9888a 0x81e3388aac81f3 0x83640e801d0c91 0x84e01880230ee9) (w 0xfd2116c54f0bf5 0x8b41fa4231888a 0xcbc0b3422d86fe 0x17ec27e84fb129e)) (q (w 0x1b3c1bf8123045a 0x24a0b3c23107ea 0x308400387751606 0x1cc42d2824b00ae) (w 0xc9c1fa821302ce 0x162c1c6837f0352 0x59e3a382fb06fe 0x1eea0d4c7c306fd))) (q (q (w 0x59e0d4816708f2 0xa4c39f801d0e8d 0x17941e783c907aa 0x84e2b080568353) (w 0x170a116c4770d71 0x1114020423188ee 0x90632b84968083 0x143204dc56d0135)) (q (w 0xa34041424b8516 0x12633080488107 0x52a12cc56708e9 0x15a40c7414b850e) (w 0x96e2d8845a831f 0x35a0e8c2cb03a1 0xa0435d40d78ace 0x9b63338c6684cf)))))) (q (q (q (q (q (w 0x15a10ec21d00ad 0x84402b413d827a 0x8a611480568423 0x15a13ec55d00ad) (w 0x157c02b42818aa6 0xa762ab80568517 0x15a14fc55900ad 0x8ac02b4297852e)) (q (w 0x85610a80568457 0x15a034c06900ad 0x19402b406f80de 0xa6e14d805680cb) (w 0x15a0b1c16300ad 0x5ac02b416d82da 0x5a60b4805682d7 0x15a0aec15d00ad))) (q (q (w 0x66402b419b8336 0x15e0d080568333 0x5da0bac17b02e9 0x5ec0a4417782f6) (w 0x6860bd822e8293 0xa52117c17b0465 0x194c085417b82f6 0x84c03783be8217)) (q (w 0x20e401488328467 0x3fc14e819a852b 0x48c09285850bf6 0x4862c582290242) (w 0xfd409083810465 0xa3c4ad412182ce 0xb5c01487310242 0x5e0d480b9002e)))) (q (q (q (w 0x144a090c1eb02e9 0x2ce0598017802e 0x93c30286830a15 0x16e2091c63704aa) (w 0x77c09c41258922 0x5141348265047e 0x4e633383110e0a 0x67a0b3c06f00ad)) (q (w 0x2ca0d4c29b00de 0x84c1e041df82d2 0x65444541eb80de 0x125413742339112) (w 0x2b4021801684ab 0x2ca00bc29901aa 0x2ca021c0d50086 0x5a132c0d500ba))) (q (q (w 0x3440e4017817a 0x9a61468283106a 0x352151c06901a9 0xb2c4ad42b380de) (w 0x2e446142b7851e 0xa3c16b895a8583 0x1dec014888d112e 0x230c28982250582)) (q (w 0xbae1648c1685b3 0x2292179c28d0a25 0x144a17dc28d050e 0x6a218ac9971336) (w 0x93c40f812902d2 0x22541098d0d1776 0x29dc1688315049f 0x89444b8029111a))))) (q (q (q (q (w 0x1dec34f82fb0a26 0x231443682d90582 0xeb40b6853085f7 0x19bc1218272862b) (w 0x15c0fb81c310d2 0x207c0b5829b0352 0xb44037810514d6 0xa7c32f8225112e)) (q (w 0x5a402b41a98ef6 0xbcc1af8d0d03ee 0x662179c29b00de 0x5a4434812903ee) (w 0x1bc68685130d22 0x225414d8029111a 0x29ac40f82f30426 0x225c16881a9111e))) (q (q (w 0xb643bd8105044a 0x6a646182c105f6 0x34340b4c1690ee5 0x225c16b8bbb103e) (w 0x230c049877b044a 0x6a441b82d90582 0xb062bc82b08353 0x174168c0ff01a9)) (q (w 0xbce07f82b285b3 0x17e461805f1a19 0x230c05c81b50ef5 0x6d641b8093044a) (w 0x15c0cf821d0299 0x6d4685881e85f7 0x93a02fc83700be 0xb2c14681950af2)))) (q (q (q (w 0x230c2138897056e 0x223402f81a91132 0x44a02fc1a310fa 0x17a089c38f0ab6) (w 0x31c658405f833a 0x61c0bc819e818f 0x9dc1f8805682f3 0x58c0dc405784e2)) (q (w 0x296c19f824704e2 0x68e1248b9082c7 0x6d60b582810d79 0xd920cfc057033d) (w 0xfb42b84247829e 0x164c103869305ca 0x662103c0bf0ce2 0x72c0a641998252))) (q (q (w 0x4400a80b2829b 0xc440d400b8016 0x1872008c8330046 0x68c0214015931a) (w 0xc614b8335017a 0x91a0e5c0ff06e9 0x89c0e34247860a 0x3fc1b9424f86ee)) (q (w 0x46608c800a84e3 0x76635581d90015 0x4c004800f0165 0x10d4251800a8013) (w 0x3e27d86ab09ee 0x2b414c80bd04c9 0xecc270800a8027 0x66c1a7827084cb)))))))) (q (q (q (q (q (q (q (w 0x8a407f81cb0026 0x3c3558265053a 0x13dc25180408633 0x76626f81d88643) (w 0xc9e0c180a1038d 0x2a190c32109f5 0x186c19084df09b6 0x17403280b28657)) (q (w 0x15c09e81de865f 0x4f6124832e80af 0x1a61158069030d 0x2a0efc09b1161) (w 0xa6c06a4207840e 0x138c31084208457 0x1afc25b82e0866f 0x7ce0ae81f285c3))) (q (q (w 0xa4a19cc01f0ef9 0x1b0c03d86b50cee 0x1ec3d8800a867b 0x15c0c3407b8d86) (w 0x6bc20b405782c6 0x1b1c12f821d0422 0x11ec0d4416381fe 0x80c12c81d08353)) (q (w 0x846037822a835f 0x1b6324823900d9 0x52c17682e1026d 0x1e6410886491716) (w 0x221c11a80411292 0x1b20a5c6bf08ee 0xb2c17582ed0422 0xa3423b814b0efa)))) (q (q (q (w 0x52e1b081ea80db 0x1b0c109844500de 0x1b651488c300da 0x1e5c54082111035) (w 0x1afc11a80411292 0xf3419441eb90d6 0x206a10ec20304a6 0x7ac10888790ade)) (q (w 0x1b441981eb9186 0xbb41fc8c4480db 0x1d2c2a088868457 0x8540c3425988ee) (w 0x1bc0ae80d4842b 0x6a2036c06d04bf 0x31fa170c06d01fa 0x68c0b480b3072e))) (q (q (w 0x1dda145c28b00de 0x2bc0b18329977a 0xb841a8801110f2 0x206a0b1c8c300da) (w 0x1b417081630516 0x6b40cb83ae8517 0x374363806f02d2 0x10414b80af0cc2)) (q (w 0x440b1881b0306 0xb841a8828b1186 0x2be036809300da 0x1bc0c3812911f9) (w 0x1bc0d1805681bb 0x37202bc2970cc2 0x2bc114821301fe 0x376170881b00da))))) (q (q (q (q (w 0x84c03783610c81 0x2402b80dc82c7 0x1b405782130452 0x13f202bc06d0126) (w 0x31f404882350082 0x2bc4103406d8d7e 0xb840f540af8d86 0x374168883281bb)) (q (w 0x37612f82e100de 0x21a20a1c1431069 0x15dc1744169820a 0x169c18285d90dee) (w 0x1afc1058b05152a 0x15dc4a88bf8832f 0x26b40f785a70bb2 0x24435f820b0b9a))) (q (q (w 0x1514330819709be 0x221c06e828f0182 0x167c17441ad906a 0x6b4182833f0dee) (w 0x2435f8197042e 0x151441a8887051e 0x65e33080dd0182 0x9ba0bbc1ed02ed)) (q (w 0x124420380e50802 0xc24346813716d2 0x92c165828f0626 0x14641658883043a) (w 0x221c14785450496 0x1764038819081cb 0xc243468193026e 0x1e6402083db071e)))) (q (q (q (w 0x138c26d8217080e 0xbb43c080e509be 0xb2c28c824b10fe 0x65c3be834516c2) (w 0x82c086869f0c92 0x11dc44380fd106a 0xb6c0d480c10a8a 0x39631780dd051e)) (q (w 0x98425f817b17b1 0x221c41a820b01ca 0x11dc0d480fd0182 0x31c14240e581ba) (w 0x26ec18781510aea 0x194411c828f019a 0x14142a88330818f 0x85c03881e6819b))) (q (q (w 0x4dc2238b6900d6 0xd7c1768109080e 0x15445bb876305d6 0xb2c105828f01de) (w 0x21fc28288350efa 0x6a407e806d068a 0x1c607280dd08ee 0x2941e082570165)) (q (w 0x1d8c044844700d6 0x40c2a885c916ee 0x1e6427183470202 0xd1443f850500e2) (w 0x11dc0d480fd00da 0x1922038c0e501ba 0x1df416580711776 0x3f441a80e500da)))))) (q (q (q (q (q (w 0x1b608e84770352 0x41a038cc7b0859 0x2fc1738903039e 0x4ca052c6bf0ce2) (w 0x13ea05fc47700da 0x8d44fa8041042e 0x1b405b40e58d7e 0x29e0ab80a6820f)) (q (w 0x22042a881e10779 0x4dc43f8447014e 0x15fc2bc85810e16 0x127404a87d30f02) (w 0x41c3bc83f90456 0x212c03680e50efa 0x2fc23b80fd106a 0x3740d4817f0a9a))) (q (q (w 0x102c5b3406d8c5e 0x1b6036811c812b 0x13f2053c9ff0085 0x144403b40bf99f2) (w 0xa8429286950a1e 0x9e405280ab05ce 0x10433886bf0486 0x2c6c40d4077846a)) (q (w 0x5a408283a700ee 0x1044a48797017e 0x1afc008820b046a 0x1b443b800910f2) (w 0x1de06e88c302fe 0x1084639804702ed 0x1d8c05940478206 0x29628280b50aa2)))) (q (q (q (w 0x14142a883030a65 0x63a072c79710de 0x3942bc85ad18f6 0x53c0ab88710cbe) (w 0x24c41983070416 0x41e20284d881cb 0x148c11e84150bb1 0x58423985210742)) (q (w 0x27aa001c00308ae 0xfe36f8253007e 0xfa000c00110b9 0x11ca001c6fb0006) (w 0x62402a803912ca 0x3cc07b80010006 0x15341658a990d1a 0x75c189864f0c56))) (q (q (w 0x21cc0af83530dd2 0xc1440d817f108e 0x8bc1fd81e68007 0x71418088d100ce) (w 0xdbc5e380410166 0xc9c050829906e6 0x24c0c181a3139e 0x3bc00188330d8e)) (q (w 0x230c43b80dd0012 0x198443580770cfe 0xe182806d1036 0x22401cc12516d1) (w 0x15443b185c916ee 0xb2c509886f0a0a 0xfe15284e302fe 0xfc41986c713a5))))) (q (q (q (q (w 0x21dc27180470206 0x15628c81da807f 0x24c02486651379 0x169c02a88330d8e) (w 0x240dd85810bb2 0xc01f87968093 0x1dc40d8049060a 0x1b443b854d1186)) (q (w 0x92c0ed400381ba 0x18c01f808a8093 0x71418083fb045e 0x3141b9836f11a2) (w 0x28414c80410086 0xcd40d189cf064e 0x20cc36380930306 0x12201fc67f0012))) (q (q (w 0x206c01f820b0006 0x37443b88c300ee 0x17ac072400380da 0xd441828877056a) (w 0xfe187879709c6 0x10e20180950749 0x15fc5b481270941 0x115434486870922)) (q (w 0x41c02184730bfe 0x55c0aa8263007e 0x5fc27688770d3e 0x1ca4187879709c6) (w 0x28443938717010a 0x27b4216403f90e6 0x4ec0288c7b0bba 0x62400c86e501ae)))) (q (q (q (w 0x1c8c01f8bdf030a 0x21cc0428a110dea 0x5fc2768877108e 0xbc201fc30d060e) (w 0x160416785dd1742 0x1e5c271856f007e 0x1dc315854d061e 0x37443b864f1186)) (q (w 0xfe001806d10d6 0x10446884070651 0x346c438822706ee 0xc3638305019e) (w 0x230c0bf886b0c9e 0x20cc04980dd00ee 0x2a8a021c06d007e 0x1e5c4a48b93084a))) (q (q (w 0xfc41986c70086 0x21dc461854d060a 0xad201fc06d01ba 0xd441258359016e) (w 0x1d5c127404390ee 0x21c43cb84e30676 0x1b1c0498c3111b6 0x1dc01f80431066)) (q (w 0x21ac06e88c302fe 0xa4a001c00300da 0x13ec010841f07f6 0x1b1c04e809f11a2) (w 0x28e4419806b088e 0x230c00181f70416 0xe06e806d10ee 0xa010c08517cd))))))) (q (q (q (q (q (q (w 0xfe0d484770672 0x1adc1c785bb0089 0x156c22286c3067a 0x70c0a440438006) (w 0x85c2c78223008b 0x21fc432815f0086 0x1b0c23b830501ba 0x10e33080030352)) (q (w 0x5fc0ed82ab1225 0xc6c2aa80148093 0x111436185bb185a 0x124165815e802b) (w 0xfc40e86610086 0x37400186c3060a 0x174c00281a908ee 0x1df201fc00308ee))) (q (q (w 0x2c401080438ade 0x2aec0c2887f0032 0x16ec06084bf02ae 0x220c3cc8b930b4e) (w 0xc3618305061e 0xfc00280dd02fe 0xc0d484770ba6 0x151400a80c08043)) (q (w 0xfe00180dd0012 0x1406e8af503b5 0x11dc01f80210ba6 0x12600183050352) (w 0x7043be82e30455 0x21fc0c280b10256 0x169c0608abb02ae 0x138c5c989110cf2)))) (q (q (q (w 0x124324830f0f32 0x840dd800501fa 0x11dc361817f007e 0x37400483050352) (w 0x482010c0030ba6 0xeda01fc8df06aa 0x7c00140498472 0x244c25a821680ab)) (q (w 0x1543be83f916be 0x11dc010835106b2 0x6a40bf80030d86 0x11dc2e9800501ba) (w 0x1da410b40218006 0x7dc0358c5d0f56 0x4dc22586c308ee 0x6a401080dd0412))) (q (q (w 0x174c23b80050006 0x136c22140218006 0x2f5202ac661015e 0x9e405b877700fa) (w 0x26ac43540638f2e 0x8240b4406782ae 0x111462e80bf0eb2 0x15457887970836)) (q (w 0x8406e80090ebe 0x198400188c30d86 0x4a42c7886e80ab 0x137c2d085cf0526) (w 0x31743d584910906 0x1b0c165868d0eb2 0x15443c80031186 0x18c01080dd0522))))) (q (q (q (q (w 0x15443c866101de 0x15601080dd0522 0xd1c03d84411291 0x1b0c01080550f2e) (w 0x15633080031186 0xa4437380670f2d 0x206c00188c301ba 0xd82031c02100aa)) (q (w 0xfc58b81a100d6 0x540f285e7131a 0x16ec222831b0aaa 0x1b0c02a806310e2) (w 0xc06e80091186 0x24a00ac3510042 0x1cc0a4403f851e 0x4a462881b880ab))) (q (q (w 0x182c30b88fd01c6 0x13943d88b650202 0x156c3cb83f70016 0xc1443780cf034a) (w 0x18c461882671a36 0xc36280090126 0x8400a8833007e 0x3740ab85450c9a)) (q (w 0x206a01fc02110d6 0x174c438803f000e 0x8400a88330006 0x20cc46181f11186) (w 0x240018021002a 0xa3414188148007 0x2b405e80b2802b 0x84c03782f88043)))) (q (q (q (w 0x2702031c00b007f 0x5ac47a40678596 0x163c03a805480db 0x240dc4055871e) (w 0x2600482e480e7 0x1d606a80ad065d 0x4b203bc4ad0015 0xa0429740418082)) (q (w 0x1a1a03dc50502d6 0x1f633388e10b36 0x5ac13b813d033d 0x21614d8663053a) (w 0xcaa044c2d90041 0xa6c03a408b8d8e 0xa6c036833680eb 0x256367816280db))) (q (q (w 0xccc5e88943014d 0xa4450409d8532 0x1ce40fe8c68813f 0x29e1b083c08143) (w 0x1ea056c0291145 0x1d2c454407b8cc6 0x1e1400e8778815f 0x1e5c02d87588163)) (q (w 0x4fc41a405b8eee 0x286050891c817f 0x2ae418e80f10559 0x199c32582c30476) (w 0x460088878818b 0x75205fc0bf1111 0x18c41298c950c02 0x6ac00e88bc819f)))))) (q (q (q (q (q (w 0x18c4621825281af 0x16002888a81bb 0x16a071c20d1055 0x9fc421405b803a) (w 0xb5406180dc81cb 0x18c406888d28187 0x27ea068c2c7051a 0x1c42ee40dd8b4e)) (q (w 0x2fc43e407187c6 0x3c6008886c81df 0x3ce41a82191039 0x3de43781b51035) (w 0x6aa020c0810081 0x7400840818006 0x3f611280ef08ee 0x16d40a981730691))) (q (q (w 0x772080c5450c9a 0x1c1406f86a90bfa 0x99206fc3111106 0x2ca081c3210c36) (w 0xc43d4107887e 0x18c402c810a8243 0x15042e983510136 0x2554251807680b3)) (q (w 0x1de10980290b06 0x6ba01dc03b1069 0x26f204dc6310186 0x37a061c3b70c02) (w 0x74206fc64b01a2 0x7c077410b8af2 0x442092c05f1112 0x10bc1e04127821a)))) (q (q (q (w 0x7d402641298752 0x2a405983ad062a 0x1bc4c0814f016a 0x17e4031404d8252) (w 0x2074088888b0006 0x25409488350422 0x220414e810d00de 0x53418c4063910e)) (q (w 0x8a436780bd0396 0x221c0318124812b 0xae4110406380be 0xea07cc0f90ece) (w 0xb0417787790172 0x132088c6670af2 0x2d8c3bc806f053e 0x4440778211103a))) (q (q (w 0x21fc02f85d30d3e 0x5b45fc881c81df 0x2e40108bbb0bd2 0x251c31382b903a6) (w 0x42c4448793131e 0x21fc13485d306a2 0x17c077888b0006 0xc407f81588223)) (q (w 0x222c0018111106a 0xc6031888101de 0x327a077c2cb157d 0xa6c331816b034e) (w 0x132088c5050502 0x2d8c3bc869f00de 0x1a7c088881d0502 0xc403185d31102))))) (q (q (q (q (w 0x18e014803a809b 0x13444580290005 0xc602f803100c6 0x21408d89c30f1d) (w 0x28ec01f83a90016 0xc402f806f088a 0x134042882a809b 0x20a2026c031003a)) (q (w 0x1922026c04d00ea 0x134031c877010a 0x2052026c03108ee 0x1a7c02f8085012a) (w 0x20a40098840812b 0x11dc0268063012a 0x214401040138062 0x1a2c132800e809b))) (q (q (w 0x13402f40638d9e 0x22e409382c4812b 0x4c018801d012a 0x1bc1b08a3a812b) (w 0x17c093877d0d92 0x91c0cd4111853a 0x1b3c3cb8a0b04e2 0x28a44f480ff0452)) (q (w 0x21dc14e811101e2 0x11dc0098283012a 0x262a009c03100be 0x174c165819500ea) (w 0x25403a882a812b 0x25a04ac031003a 0x2644c08be91242 0x49c53888a10462)))) (q (q (q (w 0xd4436980950622 0x742e9869f021a 0x67a04ac03100be 0x1bc088c66302d6) (w 0x5b417d4127853e 0x49c40a80bd0042 0x2f647d806f053e 0x174c34f86d30205)) (q (w 0xc402f801d0112 0xb0405c87648253 0x74094879d0f4a 0x25405e8a550062) (w 0x25a04ac0130062 0xc4410f809908da 0x434077821101c6 0x25e018847710e6))) (q (q (w 0x25c04cc2f31451 0x11dc009809510de 0x1aac00540138062 0x20b42fc86c312aa) (w 0x256090829d010a 0x924128832f0331 0x7dc1828273046e 0x1d84084835f06b6)) (q (w 0x5ac03682a30f46 0x20a432f82cb0536 0x18c404a88bb1172 0x134090406d851a) (w 0xc402f801308ee 0x742b788b8812b 0x25401884770242 0x4c090801d00da))))))))) (q (q (q (q (q (q (q (q (w 0x1b6018805f08ee 0xa34071810b1041 0x25e42a8bba812b 0xd4408186d30082) (w 0x25e05c80968083 0x84404a85d30081 0x4c090801d00da 0x106018805f08ee)) (q (w 0x1043ce810b0f49 0x84404a8239124e 0x48400e828d00da 0x10601884770026) (w 0x1b602088fb024d 0x1b440a808b1059 0x17c23b80130242 0x972036c0410062))) (q (q (w 0x48406b8bbb05ae 0x2e403340bd88ee 0x7442180679776 0x2f402f808b0062) (w 0x4c090804100da 0x1dc2009c03108ee 0x4a020c0b9177a 0x7a40b3406d8052)) (q (w 0x5ac03d8419010a 0x141c32480f70536 0x10a03dc0030502 0x1bc51d83610d92) (w 0x11dc009807b0502 0x10e018805f00da 0x21cc43d8631036d 0x10c43b801300f6)))) (q (q (q (w 0xc4036800308ee 0x2ba009c06d0132 0x84400988230ade 0xc4044883a8063) (w 0x442009c0130182 0x1bc14f881d0536 0xc628f801308f2 0xc2021c0b90161)) (q (w 0x4c23c817d16c6 0xbcc41a40318a3e 0x147c00984790062 0x1b65e380208063) (w 0xc428f80bb0025 0x7404b80408027 0x1ee04b88428063 0x2f2018c01d0062))) (q (q (w 0x11e4018805f0116 0x10a042c31f0063 0x20d4042809996c6 0x3fc17e40858062) (w 0x462018c031010a 0x21636183b30d56 0x1bc01888fb01a9 0x292407683c08163)) (q (w 0x11e402f8077088a 0x2544148213007e 0x740188013105a 0x1d4058806f0052) (w 0x2c603a80e280ef 0x207205ec47900bd 0xc403b80d580ea 0x13340758c108063))))) (q (q (q (q (w 0xd6c2b383e909a2 0x4340ca8a07141a 0x10403bc3110596 0xc423c801508ba) (w 0x1e3c08d82a68083 0xfc22284911386 0x2541658829140e 0x11e402f8041102a)) (q (w 0xc604480290062 0x22400e807b01c5 0x352018c0750062 0x20d201fc0310ade) (w 0xc401f80418112 0xc40208099007f 0x5c2018c03f0162 0xfe009803100ae))) (q (q (w 0x192423b80771451 0x5401f803108f2 0x252c23885a2802b 0xbb461388770083) (w 0xc4411c821f0106 0x1d65148479044a 0x21dc36484450295 0x89403a85390a82)) (q (w 0x2bc23b80e308f2 0xc400980150efa 0x844179803f00de 0x542b7820e802b) (w 0x6fc384403f8062 0xc5c52e80db018a 0xa34333810d0c62 0x84440e406f8596)))) (q (q (q (w 0x37a01fc015007e 0x9642d4898102b6 0x222c461801f110e 0x54440886b00ae) (w 0xc401f877d0026 0x4c10880e28027 0xc400a820f007e 0xc5c0378a0c8027)) (q (w 0x18c4165868907d2 0x21da00ac66705de 0x21b400fc777184e 0xfe05a82ae8063) (w 0x4c14781f90499 0x1be16e801280af 0x1d63cc801d0f49 0x21fc05c82f70b21))) (q (q (w 0x25a03dc0290026 0x1174072807b003a 0x2b44122407b81c6 0x11e444480130052) (w 0x2c0c04f408981c6 0x4c147835101fa 0x1ee071807b0112 0x1ea044c02910fd)) (q (w 0xadc0d8406780ce 0x1ec0098067102a 0xa3c318820280cf 0xa43ce40958026) (w 0x26623c831e812f 0x25a058c1470025 0xa3c13a80631606 0x295404c805f0026)))))) (q (q (q (q (q (w 0xa438640638162 0xa3c5f88bbd0163 0x2b2031c0630026 0x9d4367800f03b2) (w 0x17c009828f1606 0x1ec03380630132 0x18c04580ac801f 0x4c147800f17e2)) (q (w 0x1ec033809900be 0x256a031c8c1001f 0x18c0d88bcb02ca 0x1ec33f8013051e) (w 0x18e007882900ce 0x3c0318bf10361 0x3e009828f00f6 0x49444340639186))) (q (q (w 0x19c23b801e80cf 0x3f418882850592 0x4c3188beb0efa 0x18c0d584ed0c92) (w 0xea00fc00f0006 0x3c03186490ade 0x37465d407b803e 0x2cc42ad84c50526)) (q (w 0xc0d586450bea 0x21dc437808b8d9e 0x1dc5148a550f2e 0xa3c324807b08ee) (w 0x7c00181ab0026 0x2c0c007806309da 0x3c3248013051e 0x10ac21480a0803f)))) (q (q (q (w 0x454332866d06ae 0xdf4063863d01a6 0x2b44097851d048a 0x282425b86f311fa) (w 0xd7417682bb143a 0x2d8c3be8155050a 0xbd44c083110416 0xec435856f01a2)) (q (w 0x13b400f810d1106 0xc03181ab0482 0x18c45f5800f0c92 0xbb203bc013051e) (w 0xa145e382c9007e 0x3c4011831102f6 0x2fac00986310efa 0x8e00181ab09da))) (q (q (w 0x32c11e8d1b023d 0x434318812f022e 0x1c0c11c8013051e 0x12404a866711fa) (w 0x11dc43985d30046 0x6ac120801f00ee 0x3c324800300c6 0x2b44009828f17d6)) (q (w 0x3e00780130c92 0x1de200fc02910d5 0x98407980b90a2a 0x9140098889001e) (w 0x7e4358889003e 0x1a8c37d85d50365 0x20c43008703139a 0x3c1308c0f05a6))))) (q (q (q (q (w 0x4c098828f0c96 0x1e42658027064a 0x4c43188883021a 0x5a011c0130c96) (w 0x20d401180750666 0x91405c877912fa 0x222400780130052 0x10c435401780be)) (q (w 0x5c445814312fa 0x2224009805f003e 0x2e4435401790d6 0x8401980ce803f) (w 0x4c147810d0c96 0x13b4033886b1106 0x2fc00f87790592 0x5a403a4021802e))) (q (q (w 0x1de4010888b0ebe 0x2fc033820b003e 0x4c435801709da 0x231c00bc889001e) (w 0x2d54052874a803f 0x2045b484c50152 0x2dfc09b8021896e 0x82c1478081001e)) (q (w 0x13b403380130076 0x7c00b845d05da 0x2dbc3f840239112 0x150c5b38577084a) (w 0x12dc009820b0b52 0x33407082928067 0xfe25b8bb3014a 0x10ac047818d07c5)))) (q (q (q (w 0xcc2778b670572 0x30408085a90a86 0x734040800f007e 0x82c276828f0006) (w 0x23431e85070026 0xfe26e82928067 0x12dc5b484bd1766 0xb4019813708ba)) (q (w 0x13b4033803b0046 0x222400b845d05da 0x13145b44023803e 0xc5c5bf8027026e) (w 0xbb425b8081021a 0xc0e6820b0262 0x4c147863108ba 0x18040ea8a168093))) (q (q (w 0x14c57a8c0f0096 0x2041a18261021a 0x82c098818b006e 0x18c400181cd1342) (w 0x8c1228013051e 0x7c01d84ed00ce 0x222400b845d1106 0x41c149404b801e)) (q (w 0x2ecc05a84dd0152 0x12c09b84b716d2 0x8c1228049005a 0x117401d888905da) (w 0x7c2768067002e 0x13741ed82928047 0x4dc2768b6900e2 0x33bc39081ff0093))))))) (q (q (q (q (q (q (w 0xb409b8305124a 0x145457a86f700ae 0xb2452f806f0476 0x19c10580231832) (w 0x20400f84ed0076 0xa3c444801708ba 0x230a00bc8830026 0xadc009401f82fa)) (q (w 0x20d4011c0170112 0x3c00f84ed001a 0x9b415b809a8097 0x21ac1658a070936) (w 0x5c009828f039a 0x3c276800d106a 0x12c001801f0356 0x82c1bc826e80a7))) (q (q (w 0x54027830b00a6 0x281c249849b04da 0x21ac0d581cd0466 0x20d4165804b0006) (w 0x43400f84ed001a 0x220c0078013051e 0x1200ac0170cfe 0x3400a801712b2)) (q (w 0x222002c00f106a 0xa3c0118005119e 0x5c00a82d70026 0x1460b886a800b) (w 0xa3c00b801505ae 0x3605e80058026 0x10c00982b70161 0x5e23c8004802b)))) (q (q (q (w 0x1dc400fc29900d9 0x5600780150172 0x4c4218515013d 0x1c00a8005003a) (w 0x26a011c00d001e 0x193c503826d093e 0xb5c009828f000a 0x9ac30080828087)) (q (w 0xc4c10086e30e6e 0x25c5ea81690612 0x2b400e81df010a 0x11dc00382950086) (w 0x8c16b800d12b6 0x4c1478005002a 0xa444f404b801e 0x8c16b895b0096))) (q (q (w 0x8e00a8013051e 0x210a025c5150025 0x3c04f804b003e 0x12e00a8005003a) (w 0x9b41bc830b04a9 0xb5c08682b1140e 0xa3c002864f0496 0x11a027c0130416)) (q (w 0x13c05684e3005e 0x82c1828169012e 0x256c2e9800f0496 0x12c16b8023001a) (w 0x8e009828f002a 0x256c011801f0529 0x11dc007804b05ae 0x54009828f000a))))) (q (q (q (q (w 0x4dc03580a6802b 0xc42ad844500de 0x5443b86c909da 0x5443c800508ee) (w 0x7e006800508ee 0x5400985150061 0x7c437800508ee 0x5443c800d09da)) (q (w 0x1e5a00fc00508ee 0x21ec147803316fe 0x11dc00a88790006 0x4c00f820b000a) (w 0x8402d4023801a 0x3c0fd8023026e 0x11dc00a8879003e 0x122010c00d000a))) (q (q (w 0x24457a87070e42 0xb4182830b19de 0x297c09b80570dee 0xa3c010806f0592) (w 0x21e4439800310f6 0x82c0028477002a 0x141c0068013003e 0x7543008c0e8043)) (q (w 0x3c1308087142e 0x21ec009828f0c9e 0x13b42e988730006 0x54002847710de) (w 0x134c18b80268047 0x21ec318864f021a 0x21bc098801f0006 0x5400284770042)))) (q (q (q (w 0xb1c01140278026 0x62c01b834312b6 0x21bc4d0820b0262 0x4c00f828f0042) (w 0x11dc00a8027005a 0xfa00fc00d000a 0x11145d984f500aa 0x1a2424882ef0aee)) (q (w 0x270c3cb82cb0cce 0x18c4001887b003e 0xbb400284770026 0x141c021800d002a) (w 0x21dc001887b003e 0x860028477002a 0xb2c34481310245 0x54001887b0cce))) (q (q (w 0xa3c318800508ee 0x2baa011c01f0026 0x8dc372827b00a2 0x115408f8609047a) (w 0x1f408a86630e06 0x1bcc06083050616 0x92c54c83790002 0x13c5fb80590186)) (q (w 0x8c43780210416 0x270c136800d09da 0x43400f86670596 0xa3c318864f001e) (w 0x21cc001887b0026 0x60028477002a 0x5400080111185 0x28a2006c00508ee)))))) (q (q (q (q (q (w 0x3c00a800102de 0x2ae412d8cba803f 0xac400f810d09a6 0x199c16b8689092a) (w 0x11dc00a800310f6 0x3431880050c9e 0x2ecc4ae809c803f 0x1a24248801f0f2e)) (q (w 0x2f1c5e782ed05ae 0x3c51482990c62 0xc43d800d0cce 0x400a801700be) (w 0x222000c00508ee 0x11e400980010a96 0x287c0268a8a800b 0x17c00980010052))) (q (q (w 0x3605d8005800a 0x219428b8045116d 0x3402f80670552 0x15142a6877d015e) (w 0x3e00280130002 0x11dc4f4808b0f2d 0xe7401d82c51452 0x3402f86490356)) (q (w 0x4c000854d001e 0x152c37880050006 0x5600280130002 0x221c43280a90165) (w 0x5428287630a9a 0x14006805f0182 0x429c80130a8a 0x5c5b082ec802f)))) (q (q (q (w 0x4c007828f10d6 0x11dc5e74017800a 0x542828763002e 0x4c2a280050182) (w 0x4da00fc0010a72 0xa3c00f82ed07fa 0x153400a80071452 0x1400780130002)) (q (w 0xe200fc00d00be 0x1ac089800b09ba 0x2dd44e18797003e 0xb2c00b847710ee) (w 0x1c51485050cc6 0x3402f81ab0182 0x15142a6828f001e 0x1400180130002))) (q (q (w 0x152c00286f1002a 0x2062000c0130002 0x7ca002c0010512 0x7245cf40078002) (w 0x363338afb15ca 0x5e2007c00102b9 0x672009c0b300ca 0x40c0401589da)) (q (w 0x17410a8008802f 0x145c5d1801305fe 0x40a080ab04fa 0x7e00080b68013) (w 0x17415a8b6b030d 0x2405580130c06 0x147c0a0827d02ba 0x20cc0908311050e))))) (q (q (q (q (w 0x4014801f0126 0x2f5429f82de8027 0x862a28311050e 0x169c01080d90c05) (w 0x7c3bb80130436 0x21cc1b18121050e 0x24c419801510da 0x1d62009c0010052)) (q (w 0xad41ad810f00d2 0x2405b86030eee 0x24c419814102ba 0x362004c0010052) (w 0x1b2400280730b7e 0x16000801b0c06 0xc44222896109e9 0x48433380931066))) (q (q (w 0x21dc000802910da 0x17ba00dc029002a 0x7b40f1842309e2 0x21441d48c9702ea) (w 0x129c00585bd086a 0x54436801b096a 0xa443b88710a9e 0x6c15a83b08037)) (q (w 0x21c42a78009000a 0x48414380130622 0x21dc43680931066 0x541b1802910e6) (w 0x405540058002 0x4e00080928013 0x144a00dc0010c05 0x41de40218002)))) (q (q (q (w 0x9e00085c68047 0x322000c00103b5 0x1a016c2870622 0x492017c00508ee) (w 0x221c0028477002a 0x118200ac00508ee 0xf46408135040a 0x257c0df8607047e)) (q (w 0xc4410d85b50b66 0x11dc0d58a290cce 0x55c31a80030146 0xd8c009803182fe) (w 0x54017819d0052 0x240594015800a 0x6f2004cbc713fe 0x283448482bf059e))) (q (q (w 0x2144011402f8762 0x67400284771102 0x16002811d002a 0x1600280290c91) (w 0x564388a210435 0x195c0a880fb18c1 0x4c14a40338622 0x3c15940378a0e)) (q (w 0x111c0f080268073 0x9c3a28136804f 0x542a8801f05da 0x6742e980110622) (w 0x460148039000a 0x2cbc1ed85970525 0x1b4c19682b5098a 0xd4418886f7173e)))))))) (q (q (q (q (q (w 0x4433f80370066 0xd8c014887310d6 0x67434f80050ba6 0x78401140118072) (w 0xbb43a28137088e 0xec188803b003e 0x1d4c44085510052 0xa401d80390a9a)) (q (w 0x6740088477000a 0x462708d02800b 0x1c1438477006d 0x160ce800502fe) (w 0x202001c0031115 0xa43248029000a 0x8443540058002 0x2282003c479118e))) (q (q (w 0x17a00ac005048a 0x1443f4007800e 0x9e2a2853e8047 0xa623b802110dd) (w 0x19a011c0050046 0x3e4005403789da 0xde01b80068017 0x257c00c80350db9)) (q (w 0x54407a8189030a 0xbc006813903f2 0x1c1888031173e 0x199c0a28351021a) (w 0xe42a58883006e 0x84435864b0046 0x660008648801b 0x3600b8021001a)))) (q (q (q (w 0x3600684c7002d 0x4e00980211451 0x13b4017c0fd0035 0x2cc4665800a8063) (w 0xd9c05787970aaa 0x1b2400e8477004e 0x38a005c0070036 0x3400580358002)) (q (w 0x2e7c23681388017 0x8c0068655004e 0xe400580210032 0x2e0038bfb0026) (w 0x3423b802110ed 0x363c3800b8016 0x207200cc01f0ef1 0x3c011c20b0056))) (q (q (w 0x1d6a013c0190016 0xc5c0058a690546 0x640138023020a 0x33fa011c7990016) (w 0x1aa40e3866d0b5e 0x2ecc26284dd120a 0x2c2e9800709ea 0x9419140278622)) (q (w 0x7fc1d4807f0776 0x1d6c0358447004e 0x177c3a282cd057a 0x3444188810066) (w 0x1a7c004800f0416 0x6c086800b06a2 0xc4400c80e70046 0x290a006c81d000e))))) (q (q (q (q (w 0x15e44c38a0d0922 0x19fc369831110fe 0xd4400585d3001a 0x207400280070d3e) (w 0x600b84c70002 0xa1c2c483110081 0x2c2d485470002 0xd400a80070062)) (q (w 0x9c008841a801b 0x1d1416682bd026e 0x10942d3801f05da 0x8c41168bb50bb2) (w 0x82c00e800d015e 0x2400786f70066 0xd9c00d837b08ee 0x540058547000e))) (q (q (w 0x2618882870002 0x400585af1811 0xaf40748060801b 0x15ec00f82ed005a) (w 0x6c004801d0afa 0x82c01986f706ba 0xa1c188800d0072 0x400a8231045a)) (q (w 0x1c276802f0016 0xa40004007806a 0x15ac55f4005800a 0x1400084770016) (w 0x484000c013000e 0x11dc00140058042 0x280210002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4039,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1193,Z1958,(R u57 Z2925 57)⟩,⟨⟨Z336,(R Z4126 u107 107),Z336,Z336⟩,Z1396,(R Z2299 u173 173),Z3167⟩,⟨(R (R Z773 u75 75) u80 80),Z1551,(R u57 Z2490 57),Z3519⟩,⟨Z992,(R u101 (R u65 Z1698 65) 101),Z2768,Z3956⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4057,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1221,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,(R u76 Z1434 76),Z2351,Z3231⟩,⟨(R u85 (R u65 Z862 65) 85),Z1571,Z2610,Z3670⟩,⟨Z1040,Z1782,Z2802,Z3976⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1251 57),Z2051,(R u121 Z2979 121)⟩,⟨(R u74 Z503 74),Z1506,Z2379,Z3294⟩,⟨Z924,Z1595,(R u60 Z2652 60),Z3825⟩,⟨(R u21 Z1083 21),(R (R u100 Z1869 100) u108 108),Z2840,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4096,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1341,(R (R Z2142 u10 10) u170 170),(R u121 Z3038 121)⟩,⟨Z657,Z1530,Z2417,Z3322⟩,⟨Z962,Z1634,(R u100 Z2692 100),Z3914⟩,⟨(R u21 Z1144 21),(R u37 Z1908 37),Z2892,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1199,(R u37 Z1969 37),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z349 u69 69),(R Z4131 u107 107),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u60 Z1403 60),(R u101 Z2316 101),(R (R Z3181 u64 64) u190 190)⟩,⟨Z785,Z1556,(R Z2562 u178 178),Z3525⟩,⟨(R Z1014 u148 148),Z1729,Z2777,Z3962⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1226,Z2021,(R u121 Z2945 121)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4152,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R u21 Z1458 21),Z2361,(R (R Z3235 u64 64) u191 191)⟩,⟨Z883,Z1579,(R Z2618 u179 179),Z3742⟩,⟨(R u85 Z1061 85),(R u100 Z1797 100),Z2811,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1277 121),(R u100 Z2056 100),Z2999⟩,⟨Z525,Z1512,Z2388,Z3304⟩,⟨Z930,Z1599,Z2660,Z3896⟩,⟨(R u85 Z1106 85),(R u101 Z1890 101),Z2850,Z4002⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4102,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1364 u155 155),(R Z2164 u108 108),(R u57 Z3111 57)⟩,⟨Z674,Z1537,(R Z2430 u107 107),Z3351⟩,⟨Z970,Z1647,(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨(R u85 Z1159 85),(R u37 Z1913 37),Z2907,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1213,(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,(R u60 Z1412 60),Z2329,Z3204⟩,⟨Z792,Z1560,Z2586,Z3633⟩,⟨Z1021,(R u100 Z1751 100),Z2792,Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1230,(R u100 Z2043 100),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u74 Z492 74),Z4158,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u85 Z1481 85),Z2368,Z3258⟩,⟨Z898,Z1584,Z2643,Z3769⟩,⟨(R u85 Z1066 85),(R u100 Z1845 100),Z2815,Z3986⟩⟩,⟨⟨⟨Z147,Z4086,Z147,Z147⟩,(R Z1310 u154 154),(R u57 Z2070 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z532,Z1516,Z2399,(R Z3311 u124 124)⟩,⟨Z941,Z1606,(R u100 Z2676 100),Z3901⟩,⟨(R u85 Z1110 85),(R u101 Z1895 101),Z2858,Z4008⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,(R Z1388 u75 75),Z2188,(R u121 Z3132 121)⟩,⟨Z728,Z1541,Z2464,Z3430⟩,⟨Z980,(R Z1656 u80 80),(R u101 (R u85 Z2742 85) 101),Z3946⟩,⟨(R u85 Z1169 85),(R u101 Z1935 101),Z2911,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4052,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1217,(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R u76 Z1426 76),Z2345,Z3208⟩,⟨(R u21 (R u1 Z836 1) 21),Z1565,Z2591,Z3661⟩,⟨Z1036,Z1755,Z2796,(R Z3971 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4071,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),Z2047,(R u57 Z2955 57)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4163,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1500,Z2372,Z3262⟩,⟨Z906,Z1588,Z2647,Z3816⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u100 Z1865 100) u108 108),Z2832,Z3991⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R (R Z1314 u10 10) u154 154),(R u121 Z2096 121),(R u57 Z3013 57)⟩,⟨Z621,Z1520,Z2406,Z3317⟩,⟨Z946,(R (R Z1628 u64 64) u160 160),(R u100 Z2683 100),Z3907⟩,⟨(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨Z331,Z4122,Z331,Z331⟩,(R Z1392 u75 75),(R u60 (R u44 Z2229 44) 60),(R u121 Z3144 121)⟩,⟨Z764,Z1545,(R Z2485 u80 80),Z3500⟩,⟨Z988,(R u37 (R u1 Z1666 1) 37),Z2764,(R Z3951 u107 107)⟩,⟨Z1187,(R u101 Z1939 101),(R u57 Z2921 57),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4040 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1194,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z343,(R Z4127 u107 107),Z343,Z343⟩,(R u60 Z1398 60),(R u101 Z2304 101),Z3178⟩,⟨(R (R Z775 u75 75) u80 80),Z1552,Z2511,Z3521⟩,⟨Z995,(R u101 (R u65 Z1703 65) 101),Z2770,Z3957⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,Z2009,(R u121 Z2942 121)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4147,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u76 Z1437 76),Z2356,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1572,Z2613,Z3689⟩,⟨Z1041,Z1785,Z2803,Z3977⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1265 121),Z2052,(R u121 Z2980 121)⟩,⟨(R u74 Z504 74),Z1507,Z2380,Z3298⟩,⟨Z925,Z1596,Z2654,Z3854⟩,⟨(R u85 Z1103 85),(R (R u100 Z1870 100) u108 108),Z2841,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4099,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1358,(R u74 Z2150 74),(R u121 Z3040 121)⟩,⟨Z660,Z1532,Z2418,Z3323⟩,⟨Z967,Z1639,(R Z2695 u124 124),Z3917⟩,⟨(R u85 Z1156 85),(R u37 Z1909 37),Z2903,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1200,(R u37 Z1970 37),(R u121 Z2930 121)⟩,⟨⟨(R Z352 u69 69),(R Z4132 u107 107),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1405,(R u101 Z2317 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z786,Z1557,(R Z2563 u178 178),Z3598⟩,⟨(R Z1015 u148 148),(R Z1734 u36 36),Z2778,Z3963⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1227,Z2027,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4153,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,(R u21 Z1462 21),Z2362,(R (R Z3236 u64 64) u191 191)⟩,⟨Z894,Z1580,(R Z2619 u179 179),Z3752⟩,⟨(R u85 Z1062 85),(R u100 Z1798 100),Z2812,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2057,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z528,Z1513,Z2392,Z3305⟩,⟨Z932,Z1602,(R u60 Z2662 60),Z3897⟩,⟨(R u85 Z1107 85),(R u101 Z1891 101),Z2852,Z4004⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4114 u107 107),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R Z1365 u155 155),(R u44 Z2175 44),(R u57 Z3112 57)⟩,⟨Z687,Z1538,(R Z2434 u107 107),Z3424⟩,⟨Z971,Z1650,(R u37 (R u21 Z2719 21) 37),Z3943⟩,⟨(R u85 Z1166 85),(R u101 Z1932 101),Z2908,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨⟨Z385,Z4136,Z385,Z385⟩,Z1421,Z2335,Z3205⟩,⟨Z793,Z1561,Z2588,Z3644⟩,⟨Z1022,(R u100 Z1752 100),Z2793,Z3967⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1231,(R u100 Z2044 100),(R u57 Z2951 57)⟩,⟨⟨(R u74 Z495 74),Z4159,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u85 Z1487 85),Z2369,Z3259⟩,⟨Z899,Z1585,Z2644,Z3773⟩,⟨(R u85 Z1068 85),(R u100 Z1850 100),Z2823,Z3987⟩⟩,⟨⟨⟨Z153,Z4087,Z153,Z153⟩,(R (R Z1311 u10 10) u154 154),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨(R Z534 u12 12),Z1517,Z2401,(R Z3312 u124 124)⟩,⟨Z943,Z1609,Z2677,Z3903⟩,⟨(R u85 Z1111 85),(R u101 Z1896 101),Z2859,Z4010⟩⟩,⟨⟨⟨Z291,Z4118,Z291,Z291⟩,Z1389,(R Z2196 u171 171),(R u121 Z3137 121)⟩,⟨Z730,Z1542,(R Z2482 u108 108),Z3473⟩,⟨Z982,(R Z1657 u80 80),(R u101 (R u85 Z2745 85) 101),Z3947⟩,⟨(R u85 Z1170 85),(R u101 Z1936 101),(R u57 Z2915 57),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨(R Z403 u80 80),Z4141,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u76 Z1428 76),Z2346,Z3209⟩,⟨(R u21 (R u1 Z842 1) 21),Z1566,Z2592,Z3663⟩,⟨Z1037,Z1758,Z2797,Z3972⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R u100 Z2048 100),(R u57 Z2956 57)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4164,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,Z1501,Z2374,Z3263⟩,⟨Z908,Z1589,Z2648,Z3817⟩,⟨Z1076,(R (R u100 Z1866 100) u108 108),Z2837,Z3992⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u74 Z1328 74),(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨Z622,Z1521,Z2411,Z3318⟩,⟨Z954,(R (R Z1629 u64 64) u160 160),(R u100 Z2685 100),(R Z3908 u107 107)⟩,⟨(R u21 Z1133 21),Z1905,(R (R Z2884 u64 64) u184 184),Z4017⟩⟩,⟨⟨⟨Z333,Z4123,Z333,Z333⟩,(R Z1393 u75 75),(R u60 (R u44 Z2235 44) 60),(R u121 Z3150 121)⟩,⟨Z770,Z1546,(R (R Z2486 u80 80) u108 108),Z3501⟩,⟨Z989,(R u37 (R u1 Z1672 1) 37),Z2765,Z3952⟩,⟨Z1188,(R u101 Z1940 101),(R u57 Z2922 57),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1195,(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨Z344,(R Z4128 u107 107),Z344,Z344⟩,Z1399,(R u101 Z2310 101),(R (R Z3179 u64 64) u190 190)⟩,⟨Z780,Z1553,(R u121 Z2516 121),Z3522⟩,⟨(R Z1011 u148 148),(R u101 (R u65 Z1704 65) 101),Z2771,Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,Z2011,(R u121 Z2943 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4149,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1442 u124 124),Z2358,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1573,(R Z2615 u179 179),Z3690⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1787 u36 36),Z2804,Z3979⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),(R u100 Z2054 100),(R u121 Z2981 121)⟩,⟨(R u74 Z510 74),Z1510,Z2382,Z3299⟩,⟨Z927,Z1597,(R u60 Z2656 60),Z3866⟩,⟨(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),Z2842,Z3999⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4100,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1362 u155 155),(R u74 Z2152 74),Z3105⟩,⟨(R Z669 u69 69),Z1533,Z2424,Z3325⟩,⟨Z968,Z1641,Z2700,Z3940⟩,⟨(R u85 Z1157 85),(R u37 Z1910 37),Z2904,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,(R u60 Z1407 60),(R u101 Z2322 101),(R Z3183 u190 190)⟩,⟨Z787,Z1558,(R Z2565 u178 178),Z3610⟩,⟨Z1017,(R u100 Z1749 100),Z2790,Z3964⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4064,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1228,(R Z2033 u36 36),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4154,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,(R Z1470 u157 157),Z2366,Z3247⟩,⟨Z896,Z1582,Z2641,Z3755⟩,⟨(R u85 Z1064 85),(R u100 Z1801 100),Z2813,Z3984⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4084 u107 107),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1293,Z2061,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z529,Z1514,Z2394,Z3306⟩,⟨Z934,Z1604,(R u60 Z2665 60),Z3899⟩,⟨(R u85 Z1108 85),(R u101 Z1892 101),Z2855,Z4006⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4115,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1366 u155 155),(R u44 Z2177 44),(R u57 Z3117 57)⟩,⟨(R u74 Z715 74),Z1539,Z2435,Z3425⟩,⟨Z972,(R Z1653 u80 80),(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨(R u85 Z1167 85),(R u101 Z1933 101),Z2909,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨⟨(R Z400 u80 80),Z4137,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u76 Z1423 76),Z2339,Z3206⟩,⟨(R Z799 u12 12),Z1562,Z2589,Z3645⟩,⟨Z1033,(R u100 Z1753 100),Z2794,Z3968⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4069 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1232,Z2045,(R u57 Z2952 57)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4160,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,(R u85 Z1488 85),Z2370,Z3260⟩,⟨Z901,Z1586,Z2645,Z3774⟩,⟨(R u85 Z1069 85),(R u100 Z1854 100),Z2824,Z3988⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4088,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R Z1312 u10 10) u154 154),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z1518,Z2402,(R Z3315 u124 124)⟩,⟨Z944,Z1614,(R u100 Z2679 100),Z3904⟩,⟨Z1129,(R u101 Z1898 101),Z2863,Z4013⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,(R Z1390 u75 75),(R u44 Z2224 44),(R u121 Z3138 121)⟩,⟨Z731,Z1543,(R (R Z2483 u80 80) u108 108),Z3488⟩,⟨Z983,(R Z1658 u80 80),(R u101 (R u85 Z2746 85) 101),Z3948⟩,⟨(R u85 Z1171 85),(R u101 Z1937 101),(R u57 Z2918 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z4055 u107 107),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1219,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨(R Z404 u80 80),Z4143,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1431,Z2348,Z3210⟩,⟨(R u21 (R u1 Z847 1) 21),Z1569,Z2593,Z3665⟩,⟨Z1038,Z1763,Z2798,Z3973⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4073,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R u100 Z2049 100),(R u121 Z2977 121)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4167,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,Z1503,Z2375,Z3292⟩,⟨Z921,Z1591,(R u60 Z2649 60),Z3820⟩,⟨(R u21 Z1077 21),(R u100 Z1867 100),Z2838,Z3995⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4094,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u74 Z1331 74),Z2117,(R u57 Z3015 57)⟩,⟨Z647,Z1527,Z2412,Z3319⟩,⟨Z957,(R (R Z1631 u64 64) u160 160),Z2686,Z3909⟩,⟨(R u21 Z1140 21),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),Z4018⟩⟩,⟨⟨⟨Z334,(R Z4124 u107 107),Z334,Z334⟩,Z1394,Z2276,Z3155⟩,⟨(R (R Z771 u75 75) u80 80),Z1547,(R (R Z2487 u80 80) u108 108),Z3505⟩,⟨Z990,(R u37 (R u1 Z1678 1) 37),Z2766,Z3953⟩,⟨Z1189,(R u101 Z1941 101),(R u57 Z2923 57),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1196,(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨Z346,(R Z4129 u107 107),Z346,Z346⟩,(R u60 Z1401 60),(R u101 Z2311 101),(R (R Z3180 u64 64) u190 190)⟩,⟨Z781,Z1554,Z2541,Z3524⟩,⟨(R Z1013 u148 148),Z1712,Z2776,Z3960⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4060,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1224,Z2019,(R u121 Z2944 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4150,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u21 Z1449 21),Z2359,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1574,(R Z2616 u179 179),Z3694⟩,⟨(R u85 Z1060 85),(R Z1788 u36 36),Z2806,Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1274 121),(R u100 Z2055 100),(R u121 Z2982 121)⟩,⟨Z524,Z1511,Z2385,Z3300⟩,⟨Z929,Z1598,(R u60 Z2658 60),Z3868⟩,⟨(R u85 Z1105 85),(R u101 Z1889 101),Z2849,Z4000⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4101,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1363 u155 155),(R u74 Z2161 74),(R u57 Z3106 57)⟩,⟨Z671,Z1536,Z2428,Z3328⟩,⟨Z969,Z1643,(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨(R u85 Z1158 85),(R u37 Z1911 37),Z2906,(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨⟨Z371,Z4134,Z371,Z371⟩,(R u60 Z1409 60),Z2325,(R (R Z3184 u64 64) u190 190)⟩,⟨Z791,Z1559,Z2580,Z3632⟩,⟨Z1020,(R u100 Z1750 100),Z2791,Z3965⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4065,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1229,(R u100 Z2042 100),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u74 Z491 74),Z4155,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u85 Z1475 85),Z2367,Z3252⟩,⟨Z897,Z1583,Z2642,Z3756⟩,⟨(R u85 Z1065 85),(R Z1817 u107 107),Z2814,Z3985⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R (R Z1309 u10 10) u154 154),Z2064,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z531,Z1515,Z2398,Z3310⟩,⟨Z936,Z1605,Z2674,Z3900⟩,⟨(R u85 Z1109 85),(R u101 Z1894 101),Z2856,Z4007⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4116,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1385,Z2181,(R u57 Z3118 57)⟩,⟨Z724,Z1540,Z2437,Z3427⟩,⟨Z979,(R Z1655 u80 80),(R u101 (R u85 Z2736 85) 101),Z3945⟩,⟨(R u85 Z1168 85),(R u101 Z1934 101),Z2910,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1216,(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨(R Z401 u80 80),Z4139,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1425,Z2341,Z3207⟩,⟨Z830,Z1563,Z2590,Z3649⟩,⟨Z1034,(R u100 Z1754 100),Z2795,Z3970⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2046,(R u57 Z2953 57)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4161,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,Z1496,Z2371,Z3261⟩,⟨Z903,Z1587,Z2646,Z3810⟩,⟨(R u85 Z1073 85),(R u100 Z1860 100),Z2829,Z3990⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4089,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1313 u10 10) u154 154),(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨Z619,Z1519,Z2404,(R Z3316 u124 124)⟩,⟨Z945,Z1620,Z2680,Z3905⟩,⟨(R u21 Z1130 21),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1391 u75 75),(R u60 (R u44 Z2226 44) 60),(R u121 Z3143 121)⟩,⟨Z734,Z1544,(R (R Z2484 u80 80) u108 108),Z3491⟩,⟨Z985,Z1659,Z2753,Z3950⟩,⟨Z1182,(R u101 Z1938 101),(R u57 Z2919 57),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨(R Z405 u80 80),Z4144,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u76 Z1432 76),Z2349,Z3211⟩,⟨(R u21 (R u1 Z849 1) 21),Z1570,Z2594,Z3668⟩,⟨Z1039,Z1765,Z2799,Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),(R u100 Z2050 100),(R u121 Z2978 121)⟩,⟨(R u76 (R u74 Z501 74) 76),Z1504,Z2377,Z3293⟩,⟨Z922,Z1592,Z2651,Z3823⟩,⟨(R u21 Z1080 21),(R (R u100 Z1868 100) u108 108),Z2839,Z3996⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4095,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1336,(R u44 Z2118 44),(R u121 Z3036 121)⟩,⟨Z648,Z1529,Z2416,Z3321⟩,⟨Z959,(R (R Z1632 u64 64) u160 160),(R u100 Z2689 100),Z3913⟩,⟨(R u21 Z1142 21),(R u37 Z1907 37),Z2888,Z4019⟩⟩,⟨⟨⟨Z335,(R Z4125 u107 107),Z335,Z335⟩,Z1395,(R u37 Z2278 37),Z3158⟩,⟨(R (R Z772 u75 75) u80 80),Z1549,Z2488,Z3517⟩,⟨Z991,(R u101 (R u65 Z1692 65) 101),Z2767,Z3954⟩,⟨Z1191,Z1957,(R u57 Z2924 57),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
