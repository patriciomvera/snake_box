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
private def s2743904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107462768) (lf 57349) (lf 57349)) (lf 7449468967) (lf 5436448781) (lf 508967238012370992)) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (lf 9002857885867424759956) (lf 1098999269653250196) (lf 17114783975)) (node (lf 12819095707) (lf 68723570810909) (lf 1008928926708908190) (lf 3227907)) (node (lf 127005338443943) (lf 17248559295) (lf 16175145189) (lf 131951059927056))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 6375989319) (lf 1007735)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 1107989974220161190) (lf 16846151899) (lf 17114816699)) (node (lf 1843393) (lf 7084401006900703232156) (lf 59930430971941) (lf 3162411)) (node (lf 3837174995301750325256) (lf 55531042086981) (lf 62129722662957) (lf 126454307012636))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 62128917192721) (lf 2056419)) (node (node (lf 117110136283269) (lf 15033262176) (lf 117110136283269) (lf 117110136283269)) (lf 12953526455) (lf 121510733455517) (lf 9445872513900345000124)) (node (lf 55528088969221) (lf 69823216672815) (lf 9003074083391570215076) (lf 3293515)) (node (lf 1417379) (lf 15503843527) (lf 139104127393965) (lf 125354929586206))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 12550824083) (lf 5839167571) (lf 16980549861)) (node (node (lf 87421711769747) (lf 16108052592) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 69825498701903) (lf 9445881518900173848766)) (node (lf 8412490009117514285188) (lf 140200551768223) (lf 62129454243941) (lf 3219847)) (node (lf 3984766962290204639244) (lf 127557309071496) (lf 132507192058063) (lf 1335363)))) (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 14027432133) (lf 132507192107185)) (node (node (lf 14027202705) (lf 15436636262) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 5839052823) (lf 958521)) (node (lf 15100797085) (lf 103916399665309) (lf 1843297) (lf 3326211)) (node (lf 127005875364007) (lf 17248559289) (lf 1080992019110461608) (lf 10469269532))) (node (node (node (lf 2508919334607006007301) (lf 100067638165556) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 62125695672361) (lf 14966989007) (lf 811059)) (node (node (lf 14295408787) (lf 138552693194836) (lf 14295408787) (lf 14295408787)) (lf 3825655861) (lf 68725987057755) (lf 68726792364093)) (node (lf 319523) (lf 35738356244511) (lf 4280113054993776934948) (lf 3309867)) (node (lf 97318121824393) (lf 13758931077) (lf 68726792429613) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 8855301943827497320592) (lf 14027448465) (lf 1859763)) (node (node (lf 30238650327047) (lf 139653010145376) (lf 30238650327047) (lf 30238650327047)) (lf 12416622761) (lf 139103322218701) (lf 2089087)) (node (lf 88255274378863047984037892) (lf 106115691405495) (lf 4353927054535982596134) (lf 3318163)) (node (lf 1532079) (lf 1035941177349128326) (lf 1957999) (lf 131951999451166))) (node (node (node (lf 11342585993) (lf 125357211287616) (lf 11342585993) (lf 11342585993)) (lf 4279914871868140961828) (lf 14295916691) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 17047576702) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026781) (lf 52232909938719) (lf 141304359002305)) (node (lf 30239724216359) (lf 1581121) (lf 62129454243881) (lf 10939924496)) (node (lf 12684992677) (lf 1794253) (lf 132507191861423) (lf 704547)))) (node (node (node (node (lf 1335431) (lf 11274838056) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 3025491222364862709779) (lf 16107724912) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4353683833214512447510) (lf 794711) (lf 8389615707)) (node (lf 12953313425) (lf 106115557138589) (lf 15101305041) (lf 3293455)) (node (lf 8486285992611741450374) (lf 581699) (lf 1007723) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 16040714439) (lf 2056437)) (node (node (lf 10537312389) (lf 15435874390) (lf 10537312389) (lf 10537312389)) (lf 35737953542185) (lf 68725987057749) (lf 563017030879117372)) (node (lf 1368227) (lf 69823350956087) (lf 130307497681061) (lf 3342661)) (node (lf 8560118009301034123428) (lf 125908377247941) (lf 139104396091621) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 16174948557) (lf 958565)) (node (node (lf 1220745) (lf 131956697071716) (lf 1220745) (lf 1220745)) (lf 8254906427) (lf 121510330736797) (lf 572024230268092478)) (node (lf 125905692598437) (lf 140200686117039) (lf 131407277777063) (lf 3342701)) (node (lf 1053944579064430754) (lf 15638077637) (lf 69826572574799) (lf 11275624488))) (node (node (node (lf 112710479093893) (lf 131954281152576) (lf 112710479093893) (lf 112710479093893)) (lf 4279914871868140847124) (lf 121510330785941) (lf 974935)) (node (lf 33537051025429) (lf 68723570860061) (lf 69825364418591) (lf 141304224686305)) (node (lf 56627600613383) (lf 292768064666533936) (lf 7047258153) (lf 9664225296)) (node (lf 15906218125) (lf 1925327) (lf 140203773255855) (lf 15301640227)))) (node (node (node (node (lf 873787397950718084) (lf 123156577386536) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 945853788618653843) (lf 17047249022) (lf 945853788618653843) (lf 945853788618653843)) (lf 9076653869361651925158) (lf 14967087323) (lf 17114833147)) (node (lf 15100780689) (lf 103915996946589) (lf 6913040483) (lf 3227941)) (node (lf 26940786663433) (lf 1630403) (lf 2056427) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849705) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 14295408773) (lf 16912449622) (lf 14295408773) (lf 14295408773)) (lf 106115288719541) (lf 123709890978005) (lf 141304224522429)) (node (lf 29140078370853) (lf 34638576148511) (lf 9003074085041039229124) (lf 3342663)) (node (lf 8560118009301034107016) (lf 56630687948871) (lf 139104396091565) (lf 13087522846))) (node (node (node (lf 9731907719) (lf 131953610063926) (lf 9731907719) (lf 9731907719)) (lf 12550840499) (lf 16174948497) (lf 8389566549)) (node (node (lf 12349243528) (lf 131956831289446) (lf 12349243528) (lf 12349243528)) (lf 12685107355) (lf 1826911) (lf 9445881521099734106334)) (node (lf 125906229502117) (lf 140200551866527) (lf 9076843046387410583718) (lf 3309935)) (node (lf 7315267629) (lf 114362498449544) (lf 110620845065368920025317422) (lf 12215148598))) (node (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 134702859460773) (lf 990909030104334484) (lf 8523800631)) (node (lf 14832345237) (lf 35738221912093) (lf 123710025097375) (lf 1157564758318907584)) (node (lf 88859811084653856798556166) (lf 35738154893360) (lf 128108608659625) (lf 123154966773776)) (node (lf 4228259887) (lf 1679437) (lf 1974385) (lf 1925155))))) (node (node (node (node (node (lf 286725) (lf 16912449571) (lf 286725) (lf 286725)) (lf 4228243471) (lf 6241755205) (lf 508966138500743216)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002839869819446395028) (lf 5839151175) (lf 17114783927)) (node (lf 12819095695) (lf 68723570745373) (lf 1144037465621479582) (lf 3252619)) (node (lf 100616656707719) (lf 12953559217) (lf 132506789388457) (lf 138548129792016))) (node (node (node (lf 4630618117) (lf 131952670539816) (lf 4630618117) (lf 4630618117)) (lf 62126769446959) (lf 7449731143) (lf 974899)) (node (node (lf 10182981046450943836164) (lf 14227955796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1515577) (lf 14698569883) (lf 16846119099)) (node (lf 1008911880251736208) (lf 9298023808194401632412) (lf 59930162274341) (lf 3195179)) (node (lf 3837174995301750308872) (lf 11953868503918561476612) (lf 68727060930637) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 132504104607913) (lf 12396644407632502292496) (lf 2056403)) (node (node (lf 30238650327059) (lf 15772418144) (lf 30238650327059) (lf 30238650327059)) (lf 12416639145) (lf 123709890928845) (lf 9445872513899808129212)) (node (lf 55528894341157) (lf 69823216672799) (lf 9003074085041038983332) (lf 3342667)) (node (lf 1532077) (lf 13893165191) (lf 8855504637150434525356) (lf 126454441230366))) (node (node (node (lf 9731907717) (lf 116561118134336) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 6107619411) (lf 16980549845)) (node (node (lf 120407194837147) (lf 16912449643) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 53332689936415) (lf 9408965512754617893054)) (node (lf 8412526037914533249156) (lf 7084410014100092207262) (lf 7047274597) (lf 85771570872336)) (node (lf 11879686309) (lf 12175328519692063703106) (lf 132507192058031) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 14832771277) (lf 141303419363537)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 2287648496959042666518) (lf 52232641372183) (lf 860217)) (node (lf 1302673) (lf 139100906021045) (lf 53332622934096) (lf 3350935)) (node (lf 127005338427527) (lf 9445602264933595545776) (lf 893035) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 16040730831) (lf 679987)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558569) (lf 53332555816989) (lf 563017031416119388)) (node (lf 417827) (lf 69823350956091) (lf 4280131071041755185188) (lf 3326251)) (node (lf 128104984289447) (lf 15369674949) (lf 110016382146554406048989228) (lf 10603487262))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 132506252353743) (lf 1728691)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 12953526441) (lf 123709890863261) (lf 572024230805094494)) (node (lf 88255274414894044026257412) (lf 140200686117051) (lf 4353900032388126785574) (lf 3178861)) (node (lf 1925295) (lf 14027382981) (lf 69826572574823) (lf 138549069316126))) (node (node (node (lf 1187977) (lf 126456722931776) (lf 1187977) (lf 1187977)) (lf 4279914871868140961812) (lf 14698569875) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 138554572243056) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 69825364451359) (lf 141304358904033)) (node (lf 56628003282983) (lf 35738356260913) (lf 7047274537) (lf 92368640737296)) (node (lf 11611185293) (lf 1925325) (lf 140203773452495) (lf 1335382)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 4353710855362368028694) (lf 794709) (lf 8389615675)) (node (lf 1286289) (lf 139101174472885) (lf 17248821469) (lf 3178773)) (node (lf 8486322024707295297670) (lf 680003) (lf 1941739) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 12080300084) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 16040845519) (lf 2007267)) (node (node (lf 12147990677) (lf 876630) (lf 12147990677) (lf 12147990677)) (lf 4362543157) (lf 68725987057693) (lf 563013732344234044)) (node (lf 1466531) (lf 35738356146207) (lf 130307766132933) (lf 3211591)) (node (lf 8560081976655523119240) (lf 125908377182341) (lf 132507057823949) (lf 100066161770526))) (node (node (node (lf 891803995215036551) (lf 126456051843126) (lf 891803995215036551) (lf 891803995215036551)) (lf 3959873587) (lf 132506252353741) (lf 958549)) (node (node (lf 1515669) (lf 138553766936676) (lf 1515669) (lf 1515669)) (lf 4501284810151336230938) (lf 139103053717661) (lf 572022031244836926)) (node (lf 99517145063557) (lf 140200686117023) (lf 9076870068535266394310) (lf 3211631)) (node (lf 1417261) (lf 14027366537) (lf 69826572574767) (lf 12080021539))) (node (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447589) (lf 117112149942421) (lf 974903)) (node (lf 51131384569877) (lf 35738221977645) (lf 140202833862875) (lf 141304224686273)) (node (lf 56628540203047) (lf 35738289143864) (lf 7584161833) (lf 13087408144)) (node (lf 8707709976289488437388) (lf 1794243) (lf 8855513644349823500462) (lf 15302156388)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 14227783764) (lf 1220629) (lf 1220629)) (lf 1107989974287311026) (lf 16846135515) (lf 16980599003)) (node (lf 15101075613) (lf 139100905971885) (lf 15504023779) (lf 3211559)) (node (lf 3837174995301750325284) (lf 1728707) (lf 1941613) (lf 10469687324))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 1712209) (lf 2023651)) (node (node (lf 14295670933) (lf 17046683734) (lf 14295670933) (lf 14295670933)) (lf 101717107974313) (lf 139103322218715) (lf 139104127525053)) (node (lf 55528357437477) (lf 69823216705591) (lf 9003074085041039229092) (lf 3162443)) (node (lf 368675) (lf 56630687883271) (lf 132507057627309) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 138550679928886) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 132506252353681) (lf 8389566517)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 53332690034719) (lf 9445881521099734106302)) (node (lf 125905692565637) (lf 105015642808479) (lf 9076870068535266164902) (lf 3342703)) (node (lf 4094009381) (lf 1044949476048404616) (lf 110621361578709332567638062) (lf 12885426211))) (node (node (node (lf 9961593105864873598982) (lf 704579) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 134702322458773) (lf 1098999269653364884) (lf 7986798679)) (node (lf 14832607389) (lf 68723839311917) (lf 140202833862815) (lf 1157563658807279808)) (node (lf 88859811120685952352403462) (lf 12953575613) (lf 16175145191) (lf 125353990062096)) (node (lf 7449485359) (lf 5436448837) (lf 62129856946225) (lf 1335403))))) (node (node (node (node (node (lf 286727) (lf 16912769148) (lf 286727) (lf 286727)) (lf 7449600047) (lf 7315497029) (lf 141303419363565)) (node (node (lf 927837191354318991) (lf 15302418532) (lf 927837191354318991) (lf 927837191354318991)) (lf 9002857884217955877012) (lf 6376054855) (lf 16577781943)) (node (lf 999903581552459918) (lf 106115557187765) (lf 1144037465621381278) (lf 3260675)) (node (lf 127005875314855) (lf 17248559293) (lf 15638241449) (lf 139647641436176))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 7449862223) (lf 1007715)) (node (node (lf 10537312403) (lf 15772319828) (lf 10537312403) (lf 10537312403)) (lf 35737953558581) (lf 9224371956933029675162) (lf 9372081034554964132026)) (node (lf 1335331) (lf 1564735) (lf 4280131071041755430980) (lf 3244331)) (node (lf 92919941079177) (lf 14295867589) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 7084346957107568115856) (lf 15101206735) (lf 2056371)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 106115288703145) (lf 139103322218709) (lf 9335178535360133824700)) (node (lf 55528894275589) (lf 69823216607263) (lf 1892455) (lf 3293521)) (node (lf 1925293) (lf 15503777927) (lf 9298240007368015970476) (lf 10604077086))) (node (node (node (lf 11342520453) (lf 12885606464) (lf 11342520453) (lf 11342520453)) (lf 33538661834789) (lf 5839151123) (lf 16980549813)) (node (node (lf 120407060603027) (lf 16913358972) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 69825498701855) (lf 141304359002353)) (node (lf 8412526040113556504708) (lf 9371810785588751483038) (lf 57731273498665) (lf 86871082516496)) (node (lf 12685025453) (lf 1695949) (lf 140203907735759) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 11879702671) (lf 15906513101) (lf 141303419347177)) (node (node (lf 1204243) (lf 1925315) (lf 1204243) (lf 1204243)) (lf 4353710855362368127014) (lf 4353854987594686316566) (lf 2056315)) (node (lf 1581215) (lf 139100906021021) (lf 15101321437) (lf 3178761)) (node (lf 127005875298439) (lf 1597507) (lf 909419) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 14027448463) (lf 4501537042519412064306)) (node (node (lf 117108525670547) (lf 15033172054) (lf 117108525670547) (lf 117108525670547)) (lf 4362543159) (lf 68725718605909) (lf 563017031416119356)) (node (lf 811043) (lf 35738356211759) (lf 130307766132963) (lf 3277119)) (node (lf 128104447385737) (lf 14295801989) (lf 110016824881924623630434348) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 12214517814) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 132505178595473) (lf 9224480056518695862450)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 864792845495992488) (lf 139103322218653) (lf 572024230805094462)) (node (lf 99517413531813) (lf 106115691372719) (lf 4353927054535982366758) (lf 3195245)) (node (lf 1532067) (lf 15637995717) (lf 62129856897103) (lf 139648580960286))) (node (node (node (lf 1384585) (lf 12885778496) (lf 1384585) (lf 1384585)) (lf 4279896855820162596884) (lf 981901281160872082) (lf 1040503)) (node (node (lf 981886983952629915) (lf 139654083887216) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 69825364418639) (lf 141304358904001)) (node (lf 30239321546759) (lf 35738356228145) (lf 7584161893) (lf 98965710602256)) (node (lf 15906218149) (lf 1695939) (lf 140203773452463) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 14832738445) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 105015777091751) (lf 6376104027) (lf 8523833435)) (node (lf 1581213) (lf 139101174472877) (lf 1153045214564942032) (lf 3277079)) (node (lf 1384489) (lf 811075) (lf 1958123) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 14966972559) (lf 2007251)) (node (node (lf 14295474325) (lf 1925206) (lf 14295474325) (lf 14295474325)) (lf 3825639465) (lf 68725718556701) (lf 139105067180221)) (node (lf 1859747) (lf 69823350956079) (lf 130307766132901) (lf 3227975)) (node (lf 8560118005452542083208) (lf 8412670172895966150788) (lf 132507057823917) (lf 105563719991326))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 16175079633) (lf 958517)) (node (node (lf 12416360585) (lf 139653278580836) (lf 12416360585) (lf 12416360585)) (lf 12819341499) (lf 8265136760400524181660) (lf 4686022498755334094910)) (node (lf 125906229469349) (lf 105015911309471) (lf 9076870068535266394278) (lf 3244399)) (node (lf 3288703013) (lf 15637979273) (lf 69826438291535) (lf 12080930868))) (node (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716973625493) (lf 121510330671253) (lf 8523800679)) (node (lf 10537361557) (lf 35738221977629) (lf 123710025195679) (lf 141304224555201)) (node (lf 56628540137479) (lf 35738289143856) (lf 132506789404901) (lf 116557896908816)) (node (lf 1433647) (lf 1925339) (lf 9372026984762365821102) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 26941189333009) (lf 6376005711) (lf 1007733)) (node (node (lf 29139004465171) (lf 123159530176596) (lf 29139004465171) (lf 29139004465171)) (lf 1107986675685277862) (lf 14832853147) (lf 16980598971)) (node (lf 1581201) (lf 139100905971869) (lf 8634112179769926238370) (lf 3227943)) (node (lf 3837138962656239321096) (lf 1859779) (lf 68727060930661) (lf 123155772080156))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 106114751766697) (lf 62128917192783) (lf 2023635)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 12416639157) (lf 123709890977949) (lf 9445872513900345131228)) (node (lf 29139809902597) (lf 69823216705567) (lf 8707908163813707907236) (lf 3195211)) (node (lf 10994736881380318609442) (lf 12027664488512300269574) (lf 139104127590605) (lf 10603905054))) (node (node (node (lf 11342520455) (lf 139650191573046) (lf 11342520455) (lf 11342520455)) (lf 12550856883) (lf 8855446076609906966672) (lf 7852564533)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 69825498701911) (lf 9445881521099733975230)) (node (lf 125906229436549) (lf 140200551833775) (lf 9076870067985174806694) (lf 3252619)) (node (lf 7315234853) (lf 127556637982856) (lf 110621361574202983892762670) (lf 12886237248))) (node (node (node (lf 87420906365063) (lf 1597526) (lf 87420906365063) (lf 87420906365063)) (lf 6936804533563976614036) (lf 1098995421161226388) (lf 7986798647)) (node (lf 1302559) (lf 68723839311901) (lf 140202699612319) (lf 3162371)) (node (lf 100617059377319) (lf 12953575609) (lf 132506789404841) (lf 126453501706256)) (node (lf 4228243495) (lf 6241787981) (lf 508967238281003088) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4058562945784431820814) (lf 7315628109) (lf 132507192107217)) (node (node (lf 216182128902242312) (lf 15435874371) (lf 216182128902242312) (lf 216182128902242312)) (lf 9002857885867424645268) (lf 6376054807) (lf 974953)) (node (lf 1302685) (lf 139101174472891) (lf 1144036915530023070) (lf 3293443)) (node (lf 127004935774343) (lf 12953526449) (lf 16175145129) (lf 86871887822876))) (node (node (node (lf 4630683653) (lf 139649252048936) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 14027448519) (lf 1007667)) (node (node (lf 12147925139) (lf 131955623329876) (lf 12147925139) (lf 12147925139)) (lf 31339772813353) (lf 1810525) (lf 2072701)) (node (lf 303139) (lf 35738356244535) (lf 4280131071041755430948) (lf 3260715)) (node (lf 128104447402149) (lf 15369609413) (lf 68726792429645) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 8855301943827497320616) (lf 16174948559) (lf 1859795)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 12953526453) (lf 123709890928797) (lf 9445872510601273245884)) (node (lf 88253503491431971867082756) (lf 96111964126363120197550110) (lf 4353927054535982596166) (lf 3342673)) (node (lf 1433763) (lf 127007486173319) (lf 9298226494919463764140) (lf 15771877406))) (node (node (node (lf 1122437) (lf 123158187999296) (lf 1122437) (lf 1122437)) (lf 2213861519564692815892) (lf 14698586323) (lf 16443547861)) (node (node (lf 120407194820755) (lf 17046683755) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 69825364451415) (lf 141304359002337)) (node (lf 1368103) (lf 9371806279240076607646) (lf 7584161895) (lf 9663963152)) (node (lf 15906250925) (lf 1679555) (lf 140203907735727) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 14832738501) (lf 141303419347153)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 4353710855362368126998) (lf 712789) (lf 8523849851)) (node (lf 1843359) (lf 106115557138605) (lf 17248821471) (lf 3211529)) (node (lf 6715398561535624495238) (lf 565315) (lf 876643) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 35737416572945) (lf 14966972615) (lf 2023669)) (node (node (lf 117110136283283) (lf 15301640278) (lf 117110136283283) (lf 117110136283283)) (lf 3825655849) (lf 68725718605853) (lf 563017031415988284)) (node (lf 1351843) (lf 35738356211743) (lf 130307497681093) (lf 3178821)) (node (lf 6789194545579406164104) (lf 15369543813) (lf 110016824868412175078228012) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 15101206733) (lf 1024117)) (node (node (lf 10256777031044682629126) (lf 15772450916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228358203) (lf 139103053717709) (lf 572024230804963390)) (node (lf 95119098552453) (lf 140200686117047) (lf 131407277777095) (lf 3309933)) (node (lf 1925307) (lf 13356277897) (lf 62129856897071) (lf 11274616867))) (node (node (node (lf 24740957921293) (lf 15772155968) (lf 24740957921293) (lf 24740957921293)) (lf 4279914870218672078868) (lf 1744981) (lf 974951)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 52232641437727) (lf 141304358772929)) (node (lf 56628540153895) (lf 292768064666533936) (lf 62129454227497) (lf 105562780467216)) (node (lf 15906349229) (lf 1794255) (lf 131407143362735) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 11274993704) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 8707854109071898083468) (lf 9445818464107209818288)) (node (node (lf 14161240211) (lf 17046683715) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 4501428942933745877018) (lf 8523833403)) (node (lf 1843357) (lf 139101174472861) (lf 1859683) (lf 3178789)) (node (lf 26940786663461) (lf 1614019) (lf 1925347) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 106114751783081) (lf 16040714383) (lf 2007219)) (node (node (lf 12147925125) (lf 16107044950) (lf 12147925125) (lf 12147925125)) (lf 4362543145) (lf 68725718491165) (lf 141304224653533)) (node (lf 1351717) (lf 69823350956063) (lf 130307497435301) (lf 3293511)) (node (lf 8560118009301034123400) (lf 1630279) (lf 139104396091597) (lf 10603749406))) (node (node (node (lf 1188959098322862084) (lf 15772074038) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12282405043) (lf 15101206673) (lf 8389566565)) (node (node (lf 1515657) (lf 15772467302) (lf 1515657) (lf 1515657)) (lf 12685107379) (lf 9298167940976811278492) (lf 140204578824383)) (node (lf 125905424130181) (lf 140200551866551) (lf 8781695141208057757862) (lf 3285391)) (node (lf 4094042157) (lf 127557309087940) (lf 69826438291503) (lf 12214255651))) (node (node (node (lf 918828892453732493) (lf 14227767363) (lf 918828892453732493) (lf 918828892453732493)) (lf 103915996881045) (lf 1098999269653364932) (lf 8523800663)) (node (lf 12684861589) (lf 68723839311925) (lf 140202833862863) (lf 1157564759124345024)) (node (lf 88858040197222780681601030) (lf 35738289111088) (lf 15638257893) (lf 9664380944)) (node (lf 3288719399) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 15436374118)))) (node (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 7449747535) (lf 958515)) (node (node (lf 29139004465157) (lf 125358553464916) (lf 29139004465157) (lf 29139004465157)) (lf 1107989974287311014) (lf 14967070931) (lf 17114816731)) (node (lf 1843345) (lf 139100905906333) (lf 1876069) (lf 3309863)) (node (lf 3837174991453258285064) (lf 1613893) (lf 62129722662989) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (lf 132503030833321) (lf 62128917192781) (lf 2023603)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719529) (lf 139103053766869) (lf 9445872513900345131196)) (node (lf 55528894308389) (lf 34638307647519) (lf 9003056068993060733092) (lf 3244363)) (node (lf 1433773) (lf 12027736546106338197510) (lf 139104127590573) (lf 123155906297886))) (node (node (node (lf 1122439) (lf 12885450816) (lf 1122439) (lf 1122439)) (lf 12282388627) (lf 1728595) (lf 7852433461)) (node (node (lf 50029859676187) (lf 16107044971) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 53332690001951) (lf 9445881521099197104318)) (node (lf 6641602578041397330052) (lf 140200551833759) (lf 1908841) (lf 3187075)) (node (lf 7315365933) (lf 127557309087880) (lf 140203907735783) (lf 1597475))) (node (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 9002857885867424759972) (lf 9003002017000365523092) (lf 7986667575)) (node (lf 423372451913875470) (lf 33538661785629) (lf 140202699514015) (lf 3187075)) (node (lf 96218610196615) (lf 12953575601) (lf 15638257833) (lf 15771762704)) (node (lf 3154436111) (lf 7315529805) (lf 508967238281003056) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2032478c32f06e5 0x219a479c2b7055a 0x213a47ac8650922 0x227247bc84d0922) (w 0x22b247cc89b0922 0x23f624988fb891e 0x18fc14f48f991f2 0x18dc1434297852e)) (q (w 0x95c14d427d84fa 0xa7e34786ce850f 0x74247fc6790686 0x1b0a1a5c34b06a2) (w 0xa02361c6c70c62 0x240618886c7858e 0x150a481c4e511fd 0xa3229ec53d0c66))) (q (q (w 0x5240de834102d2 0x1bfc38187170e4a 0x19e400386fd0e02 0x18fc32485548a87) (w 0x241e2e586cc920b 0xfdc03c807f0115 0x18f432186d880f3 0x22e04980e880ff)) (q (w 0x189c147409381ea 0xfda484c6cf01eb 0x11e227ac4f909ea 0x11ea23cc4810c6a) (w 0x198c35e84818c86 0x242e126828e89f3 0x1a6435e490d8196 0x1a3c357490f8cc6)))) (q (q (q (w 0x244e1d6847c9223 0xb1c40749158182 0x14642a349178592 0x1a6437486c09233) (w 0x247605d847a9237 0x1efa39ec7610e79 0x145248fc121021a 0x1a64360492188aa)) (q (w 0xc4c332891a9247 0x1a6418d86c0924b 0x159c30049278dce 0x24ae48f88669253) (w 0x484496c10f0f69 0xa6a498c92b125f 0x14e2499c68306be 0xb0c42249358b0a))) (q (q (w 0xb2c4064937901e 0x9b249bc9370582 0x1a3c36549398552 0x24f61d284769277) (w 0x247249fc6990d7d 0x233c0e849418cd6 0x250e097814d02aa 0x248a4a2c3310d9d)) (q (w 0x158c45e49478dce 0x252e33686cc9293 0x253608681070f25 0x1ed44a7c1150f0d) (w 0x2ec3cc494d929a 0x18fc14049518f1e 0x255611e81d092a7 0x24e632a824d1271))))) (q (q (q (q (w 0x80e10181ff0519 0xdda4abc3a508f1 0x187c1334959864a 0x2ec405426784e2) (w 0x16c43614271902a 0x20ac165880a8c3f 0x198c4184917922e 0x210c05d88aa92b7)) (q (w 0x256e332895a92bb 0x229a4afc66d0d9d 0x24a24b0c83f0176 0x1d243a049638b96) (w 0x25960de83e30e52 0xa024b3c1830539 0xe2a4b4c0af04b6 0xc4c360496b8486))) (q (q (w 0x25be17286c092db 0x1cae0de870b0e55 0x6d24b8c6830535 0x60c14b497380a2) (w 0x25de12f829a92eb 0x1b024bcc6290a51 0x20ca4bdc31d0cca 0x20c24bec8170592)) (q (w 0x25464a880b3016a 0x25fe269866308f5 0x20a24c0c1070f5d 0x20324c1c80b0586) (w 0x260e4c182c9057a 0x10261ee840907bd 0xdda4c2c1e303a1 0xc7414049878662)))) (q (q (q (w 0x262e0be82969313 0x20aa1abc35703a1 0x263e41a898d8242 0x22744c8c12110c5) (w 0x265609088649327 0x14642944997915a 0x45c08a88669333 0x267608387be9337)) (q (w 0x4c40da499f822e 0x166c36149a1825e 0x269634a86ce9347 0xa724d3c5b10c21) (w 0x26624d4c63d0c96 0xbd41b749ab8ac6 0x26be341829c935b 0x6f24d8c2b31359))) (q (q (w 0x13144a347298e52 0x172c36949b38cc6 0x15fc0c381b6936b 0x26e6266897a936f) (w 0x18424ddc4310bed 0x78c12449bd8822 0xa5c0db81b506ba 0x270631b86bc937f)) (q (w 0x14644e1c5cb0a8d 0x16e411f861a938b 0x1eb43dc8018938f 0x95c33289888f73) (w 0x161c12181b69313 0x12cc18086ae9393 0x273626889569397 0x1aba4e7c21906f1)))))) (q (q (q (q (q (w 0xcc414649d1894e 0x8d41bc49d38cf2 0x275e1d5853e93ab 0x1d4a4ecc6a30c99) (w 0x176439ec3e30e7a 0x277609b819a93b7 0x1b624efc33706ed 0x1d7438049e18d32)) (q (w 0x17124f1c0070e4a 0x279629c853f03da 0x279e185831b03a1 0x149a4f4c24d04d1) (w 0x16f429c49eb8c4a 0x27be126828c93db 0x27ce33c89f1854a 0xc36186831f03a1))) (q (q (w 0x262384c70b0e11 0x7a40e8470b84b6 0xa1c141828106aa 0x97432649f584ae) (w 0x15bc09f819a93ef 0x27ee12e81d093f3 0x27ca4fec68f0d55 0xd0c36749f38662)) (q (w 0x21442ce885893ff 0x280e17b826a9403 0x184c21385bb07ed 0x1842502c3990c32) (w 0x2432503c61903ce 0x8c41bb490d8cfe 0x184450385c69413 0x283635081d09417)))) (q (q (q (w 0x1a507c5a50d59 0xe2a380c7030e02 0x171a381c2110412 0x28463098619081a) (w 0xa6a509c4050d55 0x2856098818913f6 0x74250bc25704fd 0x278c0de4a198302)) (q (w 0x286e313826a93c7 0x1492392c7250379 0x1cfc1f14a1d8c4a 0x287e18281d08e7f) (w 0xc6618c830903a1 0x1a7c27e80e30949 0x288611889f881c7 0x14ea511c1e90501))) (q (q (w 0x189c3674a258b7e 0x1bfc37e8006944f 0x1bfe2cc8a0c8dfb 0x1a7c506c4fd0dc5) (w 0x28ae12e82e29453 0x28b633f832f0525 0xa2a517c6990db5 0xa42145c2930c46)) (q (w 0xecc29f4293849a 0x28ce2ce86aa9463 0x189c3574a358cae 0x193251cc26b146f) (w 0x26251dc46904be 0x97c0568a3d81c2 0x19e44a24a3f88d2 0x2906269847a928b))))) (q (q (q (q (w 0x1932521c0a104d5 0xdd216fc2e105be 0x8bc1bc42e1846a 0x2916180879286eb) (w 0xc8a50fc30f143d 0xe7c23c4a4783d2 0x17fa525c5251493 0xcdc3674a4d8b36)) (q (w 0x18a42934a4f89e2 0x184a529c26d14a3 0x9fa52ac619081a 0x79c35f864503c6) (w 0x29662e586ca94af 0x296e0df81c306c9 0x186a52ec5ed03a1 0x287a2a8c6170aa2))) (q (q (w 0x152252fc31311ca 0x12d43574a618a32 0x299632c8a638d1e 0x70c12c816104fd) (w 0x29a6028829c94cf 0x17d2535c13704f9 0x175c4b24a6d8862 0xdc0b045d58baa)) (q (w 0x29c628d855494df 0x26a414d82110321 0x172c5304a738c96 0x29de2e5854894eb) (w 0x151a47fc4f111fd 0x13d43d84a798c4a 0x1ab227ac82f107a 0x16742954a7b8b3a)))) (q (q (q (w 0x29fe253847894fb 0xa0c14082d5148d 0x2a060c48298948f 0x129c541c64f1221) (w 0x2a1e336829e950b 0x2a26341834f0531 0xa1a545c39f0a51 0x194c4544a8d8d0a)) (q (w 0x16c435f4a8f8c9e 0x2a4e33689b49523 0x15624c2c20b1309 0x2ec23e4a95809a) (w 0x2a662e5893a952f 0x2a6e426848f1095 0x9fa54ec6410db5 0xa0a54fc6330c92))) (q (q (w 0x1b6a550c6330c92 0x115430c4aa3841e 0x1c240034aa58b02 0x2a9e34085548e13) (w 0x2aa62b9857111a1 0x22e2555c18d0539 0x19dc5274aad891e 0x2ac616a8364955f)) (q (w 0x5821abc35d06ad 0x9f406c86690056 0x7241914ab38502 0x19a40ae8282956b) (w 0x1b6c1098298956f 0xd76341869906ba 0x95c14382110539 0x13402484389573))))))) (q (q (q (q (q (q (w 0xfdc04c85e90032 0x12ec288850d01da 0x1262d886bd0992 0x364141802b02c2) (w 0x2aee0e88117021e 0x18e434e8ab903a1 0x2afe2478862957b 0x26ea560c6851501)) (q (w 0xf5c0e482d5151a 0x186c2d885370646 0x7a422a8aa50b02 0xa040f4802b02c2) (w 0x45c12b80d90506 0x2b0e2478864954b 0x2ac61438ab91561 0x2ec562cac310c5))) (q (q (w 0x1b244378aa5158f 0x2b263358ac4954b 0x8641198871154a 0x1dbc1578845032a) (w 0x48415b82a3023e 0x12ec52686bc954b 0x21c4076856b0b96 0x1a14024809910d6)) (q (w 0x74455c86390c7a 0x43c43788610616 0x3640158161022e 0xa0414181e9032a) (w 0x18f404c404984ae 0xb5416c8287149b 0x7a408b80490646 0x12612b82810506)))) (q (q (q (w 0x2aec27889b510e1 0x1a14191886b10ca 0x26a419282d50c72 0x640258297053a) (w 0xa040f4802b0092 0x21bc0ca80d90506 0x1ed408b886104ae 0xf7a024c66d021e)) (q (w 0x2b1c02449b5878a 0xadc15788450546 0xadc5648aa50242 0x288c14140498242) (w 0xd5c12b8ac71447 0x2b244378683050e 0x2114151804910ea 0x12609082b7055e))) (q (q (w 0x2a960b38325052d 0x8cc2e5819d0da6 0x299443986f110e2 0x11ec43588630ad6) (w 0xb94558863d0d0a 0x95c1418281026e 0x1ed4278866d0d92 0x2ac452d8ab29577)) (q (w 0x1e4c55d862f050e 0x43c08b851300aa 0x1b2412b819501b2 0x17fa559c11f0ede) (w 0x2ec55f4abb8b96 0x29aa559c8651566 0x1acc0ce8a6b85ca 0x21a443184b50b3a))))) (q (q (q (q (w 0x154334866b0f26 0x193c06c8a23022e 0x59c1198ac70ae6 0xa1c14e876f06ae) (w 0x1a0c4398871023e 0x2acc43a86e70dd6 0xa8c15b825710de 0x1e02024c0490242)) (q (w 0x21120cec231045e 0x2442559c2b7055e 0x2aca55fc4b505fa 0xa62024c1210092) (w 0xd5c1434ac7864a 0x2b2e28c854a9593 0x293e33b868f149d 0xa0455c89f51561))) (q (q (w 0x1a0c56449f584ae 0xd3c34182869563 0x20604084389593 0x2b3612b835d13cd) (w 0x582567c6ff0db5 0x2b46141847d0756 0x2b4e22a857b07bd 0x2ec56ac48f0fcd)) (q (w 0x2b5e09781330506 0x2b5c3358a650fcd 0xc4c18888050f16 0x4cc544880905ca) (w 0x2b52532c7eb0262 0x4bc5328a170cd6 0xabc3ec4a658fd6 0x1243ee82a314ca)))) (q (q (q (w 0x131423d4049856e 0x16cc1d3853894cb 0xc5418381d09513 0x2b661a7829a95af) (w 0x12415a82b71319 0x2b6e32286da8093 0x2b763b7823310e1 0x2b7e15a82af1051)) (q (w 0x1e42570c3c515a5 0x1bfa571c85b05fa 0x2b9637086dd0bce 0x2b9e46d82fd0f41) (w 0x16e42d88a6f0505 0x247423c84f90c96 0x170a537c0bb098a 0x10441418a230a6e))) (q (q (w 0x247423c84f90c96 0x13e248ec0bb098a 0x2ec262891d0b26 0x95c499491d94de) (w 0x1f2c065885a94df 0x1af4320854095d3 0x1b7c31c86e095d7 0x1a962cc86a48dbf)) (q (w 0xf222fbc5950bed 0x16542f943c98732 0x14761ce851c8be7 0xed2236c39b08d9) (w 0x4c40c743b5872e 0x64e0988192831f 0x17d20c8c1310321 0x164c2e145f58b2a)))))) (q (q (q (q (q (w 0x17162c985c48b87 0x5822e3c5930b8d 0x4bc0af4161825e 0x58e097816282bf) (w 0x26ea0b2c12f02c9 0xae456446e18b2a 0x29be15e8a6e9377 0x29b24c2c12f1309)) (q (w 0x2cc4804a6d8b2a 0x16be2c585ae9203 0x16aa2d6c58b0b59 0x4a40bb45ab8b16) (w 0x5ee094817a82ef 0xef20bcc12902f1 0xe441df43bd8722 0x51e0938146877f))) (q (q (w 0xe8a2edc58d0bb5 0x16342ee43a3871e 0x17662c685d88bbb 0x52a0a4c1270291) (w 0x1994493414b824e 0x26de03089b6924f 0x28924ebc66713ad 0x199c5184a258cc2)) (q (w 0x2a5e3358a969463 0x2882564c675120d 0x32c5164a218562 0x2bae3308aea945b) (w 0x285252bc31b14ad 0x7145024a158d0a 0x299e0e68a66940b 0x29ca53ac56114e9)))) (q (q (q (w 0x19e43674a738c7a 0x17562c685d495db 0x150a03cc01300f1 0x1c1c0034543824e) (w 0x1e38280068e0f 0x6f2382c7210379 0x1c9c0de47218e46 0x1c8e39d83e2837b)) (q (w 0xf8a393c74107c5 0x1d7c38243e38e86 0x1c8e3af87228e0b 0x1c8239dc7610e99) (w 0x1d7438c47218ec2 0x1c763ae871c8e33 0x1a39ac75d0e69 0x1d5c0de40078eae))) (q (q (w 0x1c463a48710837b 0x1d1239bc7490e6d 0x1d2438347418e92 0x1c9e3a487268e0f) (w 0x623a1c88d0031 0xe6c00c43ed87da 0xe5e1cb80188737 0x623a2c7df0031)) (q (w 0xe6400c438d871a 0xe761ce80188733 0x621f3c3e70031 0x204c00c43f387e6) (w 0x1d3644280188e93 0x623abc8790031 0x225400c475d90c2 0x1d8644c80188ebf))))) (q (q (q (q (w 0x623efc8910031 0x212400c481390fa 0x218644480189093 0x6243cc8810031) (w 0x1dcc00c482f905e 0x663cb80188ee7 0xfda00bc01707ed 0x341fb47978fc6)) (q (w 0x4e00983f6801b 0x1d0a1fbc7fd0f2d 0x4d428e47438ffa 0x1d1609287448a3b) (w 0xe721c6c7e10719 0x1f443a4439d826a 0x1d363f9874c8e93 0x1d723abc7e70ead))) (q (q (w 0x20143af475d8fba 0x1d8640487608ebf 0x204a3cbc8010fbd 0x1f6442447df8fd6) (w 0x1ff63fb88608fc7 0x20ba409c7ef10f1 0x1da43b9482f8faa 0x663c580188ed3)) (q (w 0xa5a3b9c66514ad 0x19d453a478b942a 0x1e600480789093 0xe6a430c13f14a5) (w 0x179443cc013001a 0x150243ec46900fe 0x129c32386b30b36 0x2206333847908fa)))) (q (q (q (w 0x14aa442c32f1219 0x25e41344889827e 0x13dc43c488d827e 0x119c2c985b710fa) (w 0x131423d84f908d2 0x17c57048798cc6 0x11a41d6839a90fb 0x131423d84791123)) (q (w 0xbdc3d348958cc6 0x93c4f1489985ea 0x9ac09e897984a2 0xeac1f04a1584ce) (w 0x582529c4550b02 0x295e1418a230056 0xf82446c65d1119 0x29d62c08455075e))) (q (q (w 0x29ea570c2f506f1 0x32c1474aef8cb6 0x195c53d4af1865e 0x2bce342855894f7) (w 0x114c3084af5830a 0x13dc0094af78b66 0x7bc3604af989e6 0x190c57ec5c315f7)) (q (w 0x11ec23c8aff8822 0x2c0626284f90cc6 0x592581c20b0491 0x15fc4db81b503c6) (w 0xaa448649b7830e 0x9341354b058686 0xd5c4b84b078552 0x2c2e19b83729613)))))))) (q (q (q (q (q (q (q (w 0xacc5704b0d8566 0x2a405c874895c3 0x11542c383de961f 0x2c3617a8b0c9623) (w 0x2c4e3298651113d 0x2c5615682b31051 0x2c5e2be85df0c25 0x2c6627784e90e4d)) (q (w 0x2c6e41f85cb1071 0x2c7642c824d15e1 0x23c258fc23506ed 0x54c1414b21855a) (w 0x2c9633282571647 0x2c9e41f856d106d 0x2ca6428856d10b1 0x2cae469856d11d5))) (q (q (w 0x2cb62b1856d11b1 0x2cbe17b82fd0f1d 0x2cc64d481830735 0x234a57ecafd0d79) (w 0x1452599c64f0ca2 0xe5a59ac4f70896 0x2cde23c894108d2 0x2ce63288655106d)) (q (w 0x2cee23b841115f9 0x1314331890f0d32 0x2cfe1cf8524967b 0x23c2442c2a51109) (w 0xbd44784b4185fa 0x177c0c285549687 0x4fc32e8268968b 0x2d261cf847e968f)))) (q (q (q (w 0x2bbc5a5c627168d 0x15742e486cc95df 0xde25a6c6410d1a 0xcc13f4b4f85ca) (w 0x299e533825916a3 0x1aaa397c72f0745 0x2d4e32b85270c4a 0x170a5aac1370a51)) (q (w 0x2d662098b5783da 0x18fc35f86c104fe 0x5c44f14b5b8c72 0x1a6436e4b5d82d6) (w 0xcc0f6816096bf 0x1b04322827f0502 0x299c1404b618d86 0x5bc2a44a6784b2))) (q (q (w 0x17f25b1c5190b96 0x5bc5304b658b3e 0x2da6118837896cf 0x2dae2c5858d0bfd) (w 0x2db609481270335 0x1d3e393874f0b5d 0x285a5b7c255051d 0x104c2e14b718572)) (q (w 0x2dd634e86c096e7 0x152a5bbc2f906f1 0x2dee28c8b7982de 0x2df61a184e50da5) (w 0x2dfe05780c10719 0x2d8a5c0c3c307b1 0x2fc23d4b638cf2 0x2e1633284d31707))))) (q (q (q (q (w 0x24f25c3c4130d81 0x30423d4b89899e 0x4c00b875c9717 0x189c1464b8d801a) (w 0x2e460b68290971f 0x23a400680130ec1 0x2e563748b5e9727 0x1b3a5cbc2b90535)) (q (w 0x149c3f8433d867a 0x14925ccc127025a 0x220c4498b9b8b3a 0x238a5cec38f072a) (w 0x2e7e2c585910d5a 0x1aaa5d0c68f14f5 0x1a4c3574ba38b22 0x19ac48a4ba585e2))) (q (q (w 0x173c0b58548922b 0x7e40fd86cc974f 0x2eae374893e9753 0x2eb636685c90c2d) (w 0x7e40fb8b8f1751 0xe8c3848730971f 0xa02013c38f004e 0x2d7a5d7c2570572)) (q (w 0x163c2934bb186be 0x2ece314854a8b1f 0x2e8a5dac1f90519 0x28743554ba38b16) (w 0x152a5dbc5a707f6 0x7dc5304bb9808a 0x14642934bbb83f6 0x2eba5dfc651177b)))) (q (q (q (w 0x2ee25e0c6650626 0x177c30c4bb98086 0x2f1628c85249787 0xae43328313142d) (w 0x100c203852a978f 0xa1432286c09793 0x16442c686ca9797 0xcac34b895e979b)) (q (w 0x2f2e3328bca979f 0x2ee25e8c66b1151 0x2b2a5e9c66f0a32 0xb941b94acb8cde) (w 0x2f5e2cd86bc97ab 0xdca2c7c58b0b1d 0x28743564bd98656 0x2e5e12b8b9697b7))) (q (q (w 0xdca5eec037072d 0x5825efc2eb0652 0x940cf4be18b72 0x5c009874c97c7) (w 0x177c37d4be5801a 0x29825f3c6dd0dc6 0x19945e84be98cde 0xa840b381a097a3)) (q (w 0xc4c4028a5e97d7 0x2f760978bdc94bf 0x14aa5c6c86f1719 0x1ec0434bed826e) (w 0x21e34b86cc80f7 0x135a5f7c4d30f0d 0x27825f8c47d081e 0x16e449f4bf38bca)))))) (q (q (q (q (q (w 0x2fde332831b17eb 0x248a5fcca6703a1 0x2fee33289238dca 0x17625fec1670541) (w 0x1cd439f4bff8eb6 0x2cfe59f847e9803 0x300e2bd85df0aa9 0x1ca25ecc2eb17b1)) (q (w 0xdda602c21b044a 0x6242aa4c07866a 0x19cc5b34c098bc6 0x30363728bf69817) (w 0x5c00680130fbd 0x19043714c0f916a 0x2bc5118ad09823 0x2b4648a866b04b6))) (q (q (w 0x1b945fb83570db9 0x279c5fc4c138d32 0x1b4c31086d097f3 0xa3c31389448c43) (w 0x8ec1a58ace8da3 0x152a369c6ed0482 0x14642b28b670846 0x2952567c16f0cfa)) (q (w 0x177c369857b0bbe 0x172436a4b678dda 0x305634e86be8dab 0x7444f385b90d7d) (w 0x30660098bdc982f 0x2e4e47480171725 0x2de260dc6790d99 0x7b450b4c1d8cfa)))) (q (q (q (w 0x30862ce8602983f 0x308e120823b03a1 0x3096099812f04fd 0xa0a613cbf70695) (w 0x19e43684c298c8a 0x30ae05783988da3 0xf7a616c6910d55 0xcc43684c2f80b6)) (q (w 0x154c109818e8da3 0x11641ef4c318ab2 0x165c28e4c3380b6 0xf7c01683d68a3b) (w 0x30d61978376805b 0x29825a8cb510501 0x17945054c378b92 0x16dc267890e9873))) (q (q (w 0x2a061ad8a809877 0xa1261ec64b0509 0x2f8413f4c3f88ea 0x18e431f86bf16a2) (w 0x2eee5dd83769883 0xa32621c0470779 0x311633e832d02e6 0x151a623c1750521)) (q (w 0x154a624c41f0836 0x2d12625c5df0af6 0x17242a44b458afa 0x313e17b86ac989b) (w 0x205a628c3ab02c1 0x315640a8c53891e 0x123c40a84c51281 0x3166198837298af))))) (q (q (q (q (w 0x315e31e8c57102d 0xf2254cc6751531 0x16742ff4c5b885e 0x317e247881498bb) (w 0x3152630c683145d 0x314c1384c638cd6 0x20845848a2318a7 0x202c63182570fa2)) (q (w 0x2054253894098cb 0xbf431e8abf1222 0x27d45318270957f 0xbf46328827157e) (w 0x203c3e888210c9e 0x318c08b878d0242 0x314c4fa4abf9016 0x202c63187d11042))) (q (q (w 0x1af2629c1210d92 0x315c6294c658de2 0x314e55f88251016 0x1a645668c1f0d7d) (w 0x314c41386e71612 0x95c6318abf104a 0x203c47982b31016 0xa8c3e888210242)) (q (w 0x2afe262847891e7 0x2aaa60fc5b10d79 0x16745ed4aab8d0a 0x2f6e32b8bda98a7) (w 0x315e34085df0da5 0x2a524e8c2e513a1 0x124440b4a958096 0x23cc633c81918c7)))) (q (q (q (w 0xa7402580d891e7 0x197417b8c5298d3 0x31ae2cd852498a7 0x31b640d856d1045) (w 0x2b5c1c586091755 0x28ba304ca2f0bce 0x153c2f94c6f8dd2 0x31c622086028a9f)) (q (w 0x2a4a639c05f0735 0x2d6a63ac33709ca 0x24444134c419882 0x31461d68c5098ef) (w 0x2aea63cca2302c1 0x19ac1404c7b8ace 0x31fe1728a8298fb 0x32062da81590a75))) (q (q (w 0xa7a641c51b0a75 0x314423c429f8cee 0x18266138608990b 0x321e18b84d31235) (w 0x2e6a52cc67514b1 0xeac23b4b9b8cae 0x321664282829913 0x322e14b82090321)) (q (w 0x186a646c4c50d85 0x15842934c8f88aa 0x1a3c4a54c918a32 0x934339828e9297) (w 0x325617b8aee9927 0x325e23b803508f5 0x9f4140825b17b9 0x326e278848c9933))))))) (q (q (q (q (q (q (w 0x11e264ec5e70dbd 0x149264fc0bd075a 0xe541c786510ada 0x328e247887a9943) (w 0x16746504ca590ee 0x32a62478876994f 0x21fc655c49110f5 0x32be1e08552995b)) (q (w 0x14a2658c6810bd6 0x55413e4cb38ae2 0x177c36c4cb58592 0xe4464d4cb78d02) (w 0x1b7a1c9c0cb0726 0x32e62f28c9b89ee 0x32ee00b800d0719 0x28465ec2f504d5))) (q (q (w 0x194c156824d197f 0x330e1d5847c9983 0x194c44984c510ed 0x4340754cc58c9e) (w 0x4fc65940eb822a 0x32ce32a8395071e 0x220a661c6671985 0x7b40af4cc79966)) (q (w 0x22061d588809993 0x362665c3170d85 0x333e1658ccd80da 0x2de2668c5eb0ab9) (w 0x1b025bcc3950722 0x19c1cd4cd3862e 0x96c0a9838c99ab 0x9f266bc28104fa)))) (q (q (q (w 0x1b7a66cc155058a 0x13fc36f4cdb89f6 0x1b1266fc5e519bb 0x1afa670c66309a6) (w 0x16fc3308699062a 0x33963318a6499c7 0x339e23d840f08f9 0xdda5f8cbf108f5)) (q (w 0x1a3c4a24ce9845e 0x220c32b8b9c99d7 0x33b62618478973b 0x14ea677c4110b85) (w 0x136428a4cf18b62 0xa941354cf38876 0x9aa67ac24d0cb6 0x1ae41404cf78136))) (q (q (w 0x2ec54b84790c96 0x2e263318b8899f3 0x290207ac67301e9 0x362520c663016a) (w 0x127423d43898712 0xf141ee4cfb8946 0xe4c08787b699fb 0x307a1c9c6e7112e)) (q (w 0x190c3604c1f8cc2 0x34062e5894a99ff 0x1e52681c12110bd 0x43c3db81171682) (w 0x211c090885f055a 0x323c10786109a0b 0x1bc430f85b113ce 0x1f8422a8d051126))))) (q (q (q (q (w 0xeac23c4c8f9116 0x323a683c0bb1a0b 0x2de44084c8f8b02 0x19cc2bd8587110e) (w 0x342e3398b789a13 0x8241058a9d0aa9 0x177c5038619048a 0x277c44b86eb0d02)) (q (w 0x1edc42f8771045e 0x20440878121023e 0xabc6858887153b 0x22444a04d0b9022) (w 0x21f443d848f10ee 0x2ec06c48918fc2 0xb240368ca51a1b 0x11544238d091a16))) (q (q (w 0x1b444883e09a13 0x158c2b888871022 0x220c22a8d090abe 0x11a423d4891991e) (w 0x32ee0098cba991f 0x32ea60ac5b11829 0x82c30b4cbb9116 0x221c2bd8a9c9a13)) (q (w 0xabc339851116f2 0x211c44188110ae2 0x244444b4a9d9122 0x32ec3ca85e505fa) (w 0x131c26188931416 0x129c44584c50972 0x18423a8cd696f3 0xb1450f8b1107ae)))) (q (q (q (w 0x32ec42f85e90862 0x12e42618b791416 0x328c43b84c50cd6 0x331444587e10b0e) (w 0x224454e85130a22 0x330c2348cd49123 0xeac1eb804d16fe 0x160422a87e114a6)) (q (w 0x2de60338a74953b 0x22464488a9d1949 0xeac65d84451701 0x21dc68384b90986) (w 0x171254ec05f1946 0x57401c854103e2 0x2a5c32384690736 0x130c1d580bb098a))) (q (q (w 0x2a7465286691a0e 0x330a5bfc7e11122 0x335e6548cd588d2 0x19c1c680a710f6) (w 0x2c0254eca9d16fe 0x21ec65388930726 0x2ec441888f0ce6 0x32944488a9d108e)) (q (w 0x224637a896c8727 0xdc24b6c6611521 0x198c6434a918662 0x13cc34f84a4953b) (w 0x321e2c3881096ff 0x342e214842b0dbd 0xf7a687c3c107ad 0xbd45904d1180da)))))) (q (q (q (q (q (w 0x1e5442f87b71a27 0x20b408b8121021e 0xa3a1c9c8470726 0x43c28348478686) (w 0x283e17d8a0e9a2b 0xe3268bc331051d 0x2e744494d198152 0x346e1188600973b)) (q (w 0x295a68cc0b91a31 0x111c30c4a5780da 0x186c21586129a3b 0x34861e083de9a3f) (w 0x185a1c9c3931959 0xc945f54d239a16 0x3496323853897d7 0x191c29f8cc90a71))) (q (q (w 0x335c1c64cc98c6a 0x21ec06a806700be 0x335e22a83e081ab 0x15ac2a5819715c1) (w 0x4dc29f851b110e 0x199c1ca839104ce 0x2d404d879505ea 0x21dc333867108fa)) (q (w 0x20b41618811091e 0xe4c160885f057a 0xf82693c87b0546 0x124443f8d29888a) (w 0x2e423c84131976 0x191c2338cc90a72 0x123c43b86671a4e 0xe4c15e82c301aa)))) (q (q (q (w 0x6140da40d590f6 0x2e45988cc89a4f 0x322423c8d0708d2 0x199c06a83930fc2) (w 0x17c66a83ec81ab 0xf8465d806701a2 0x35428884b90986 0x2a466a40d58fc2)) (q (w 0x123c06a88768a23 0x26b206ac87b195a 0x2d442f87950462 0x225c23e8325069e) (w 0x59c2e589a9052e 0xe4415a854b0a8e 0x29ca4d4c393072a 0x2ec54b80d900be))) (q (q (w 0xe4c3f089a9105a 0x19c42af88871022 0x223c2bb858510f6 0x21ec65480d50b02) (w 0x26a43338ca49353 0x26b64ac86e29353 0x1a0c32589590541 0x2b843ca4a738726)) (q (w 0x225c539847d016a 0x152c2a381670b96 0x15dc44788870462 0x157c1ca83910b02) (w 0xb0442f82a301aa 0xaf441682c31022 0xe4c4d4887b0ce2 0x35643d8ca90cce))))) (q (q (q (q (w 0x1af24d4c6f10c3d 0x198434c85b10dca 0x32a6659881094e7 0x32a2659c34f052d) (w 0x6144084ca980da 0xe4c2b18571110e 0x32ee03683e0910f 0x15c4447881108aa)) (q (w 0x21fc06a88830ada 0x32a44414cd59956 0x32ac43f8cd701aa 0x3544418ca7111e) (w 0x8bc643888e9953 0x1dc43ca8ae1194e 0x48408f811710be 0x3544418cab10fe))) (q (q (w 0x157c66a488f9952 0x329e17a8b0a990f 0x48408b885f0f2a 0x11da654ccab10fe) (w 0x243a66ac4c50cc6 0x225c695c4c50dce 0x1edc2478ca910ee 0xe3c292859b021e)) (q (w 0x1944655887f072a 0x223c44980d51106 0x340a447c87b190e 0x32ac43f888f0566) (w 0x32a60c2829c911f 0x32ae05d866b0505 0x328c43b8d0396aa 0x20b412b82bd190e)))) (q (q (q (w 0x3544418651111e 0x3561c98395071e 0x129c66289111125 0x27d431e894114ca) (w 0xb945588121112e 0x2ec3358a230502 0xe4c12b888b0fc2 0x2c2c44b4395994a)) (q (w 0xa74125826a911f 0x221c4468810912f 0x221e1c9838f0306 0x225c1c98683111d) (w 0x1e5415982f5110e 0x45c04d87b710be 0x17c06c810f0242 0xe4c1d588830caa))) (q (q (w 0x8bc57047b781aa 0x204442f87951107 0x1b409081170ee2 0x1edc68c80d900d6) (w 0x20b443d848f10ee 0xeac6634395872a 0x35443d848f10ee 0xaf441682c31022)) (q (w 0x3566568393072a 0x2f021cac21906e1 0x19a414147718176 0x29c141479584ae) (w 0x3623dbc66902aa 0x13dc5f9485f94ae 0x223e38e817a910f 0x2620f5c1eb02bd))))))))) (q (q (q (q (q (q (q (q (w 0x225e23580e581ca 0x295e15d81550f29 0x30e25f9c2f706e5 0x30e637583e50896) (w 0x4c00680170ead 0x2dc3ab4c87914a 0x2c43ab4ca3814e 0x23c4f140b1814a)) (q (w 0xa346228291064e 0x32b610785f4994b 0x33160aa825904fd 0x6da4aac23712a9) (w 0xa62663c1810472 0x1341e44d198d0a 0x34b61eb83e10862 0xd601a84750769))) (q (q (w 0x27da697c6810aa5 0x1a042ad49f78d0a 0xdc0af4d318bbe 0x34d618e87929a67) (w 0x4a040c4490101 0x318269bc445089e 0xb540e84c6186ae 0x1b0435e81ef1a73)) (q (w 0x34f616082969a77 0x272a4bcc97904d5 0x130c49e4d3f8d1e 0x3345c88148927b) (w 0x1ca439287070e32 0x106e20d83be8293 0x1ffc3f8859d1731 0x350e53b87f49a83)))) (q (q (q (w 0x4a42c085770ffe 0x1fa26a2c55f025a 0xe7c54b87e508c2 0x49c6a287f10a52) (w 0x1a3c2af862d08be 0x4ac327866d025a 0x29de53b87fe88c3 0x2c8e33580c11645)) (q (w 0x288c0d383570531 0x95c3fc81250506 0xdca0d3c2bb0d06 0xedc1ec4d4585fa) (w 0x14a4337854b073e 0x15ec22c87f10fea 0x1543ff87670b02 0x2db40cf8231045e))) (q (q (w 0x157c09681270252 0x8c45b64d47856e 0x193c6a34d498ffe 0x16142c38d409a8f) (w 0x193c2af8d470f9e 0x35044dd87da9a83 0x1fa2230c461100e 0x259c3a24d418922)) (q (w 0x1a0c0d380a7016e 0x1184401866504ae 0x1cec38741a78576 0x14a420280570b5a) (w 0x2fe2387c7f11732 0x2b341ae8bf712da 0x95c3fc81250dca 0x1fb239dc6990cca))))) (q (q (q (q (w 0x2e666a087f18242 0x2fde3fa8c4d0c2d 0x49c00280030e1d 0x2fda001c1bb025a) (w 0x194c00185b10aea 0x1d9c22d891d0fca 0x2db40cf8219045e 0x1bc439d88070cda)) (q (w 0x49c09281290bf2 0x200c332855f025a 0x1f6c6a087ed08c2 0x157c6a481951732) (w 0xe15e8b990fb6 0x157c09681291a85 0x69c40387ff0cda 0x2c92002c0030f9e))) (q (q (w 0x120ddc2bb016e 0x60c2c3829d0d0a 0xaec12b80a70e8a 0x200c00187cf0376) (w 0x2c2c3d5470f88c2 0x161c00286851502 0x1c3c14082e513ce 0x1f3c15d81a7100e)) (q (w 0x95c3fc81250006 0x1f6c23088030cca 0x6b406c40039732 0x199412b8283000b) (w 0x1fb402487cf0546 0xc23088031a82 0x1fd42c38a76835b 0x1d140c1829d0d0a)))) (q (q (q (w 0x201c33681ad014e 0x1243e781a70376 0x35043f680030546 0x4a42af84611006) (w 0x1f92001c257025a 0x4b63f480bb091e 0x18bc15d825710bd 0x34e2096c12d14ae)) (q (w 0x19413e81b903ca 0x69e3fc812502a6 0xc8c0f2806d0371 0x199450f831905aa) (w 0x1fe4092828304fa 0x95c1438ab90006 0x2620d6c2bb025a 0xd2416d89f50c6a))) (q (q (w 0x6b40a68ab103a2 0x1fe409281a70e8a 0x60c1438ab90006 0xaec0968257053a) (w 0x29c05b8744824b 0x4b414e8183024a 0x2d4a092c2bb04ae 0x115430a412d8b3a)) (q (w 0x6b60c48a70834f 0x1d140338d290019 0x2a5c31e846918d2 0x321462884b90986) (w 0x19ac05d8cab1446 0x123c3f687e5057a 0x95c3fc87e90922 0xa0a001c1250006)))))) (q (q (q (q (q (w 0x43c3d541258c96 0xab414842db8196 0x4a416d81210fb6 0x1f5c3f4867f0256) (w 0x4843ed40038006 0xb6e0ac8a248253 0x11861a180f515d9 0x1c3e2ef8681145d)) (q (w 0xe0018d410fd9 0x1cee2cd82e50d89 0x1fc23a2c46915a1 0xc043c447678922) (w 0x4ac04d80b504de 0xc3e9865b024e 0x1f6c08a878884df 0xc3e982f70602))) (q (q (w 0xa8c1378ccc8f57 0xc3e9865b04d2 0x1f3a137c12b024e 0x1eac134826f056a) (w 0x1f4c32d81270256 0x3472137c7e50006 0xf142ac47ab8bca 0x123c13747cf830e)) (q (w 0x1f5e17a826884df 0x29223f8c2e51345 0x179c56b47f58136 0x1ffe24887ec8ff3) (w 0x198c2628cff14c9 0x1e2417a8128900f 0x1f4c1728807016a 0x12443f682690006)))) (q (q (q (w 0x9bc40181270256 0x1f4c32a848f0fca 0x1f5c3c441298006 0x4ac37a87db022e) (w 0x19541378803024e 0x1ffc09480030fa6 0x4a634281ac824f 0x4ae341834f18dd)) (q (w 0x49c15987670fb5 0xe3f480030fa6 0xf72093c5631595 0x10ac2fb41ad80ce) (w 0x186a137c6130c36 0xa5a3b3c5b708a6 0x103c01a47898702 0x103e3748ce2806b))) (q (q (w 0x328a387c6e50e1d 0x1bac59a47d38176 0x1f6e2b18be88faf 0x2d123f2c56317a5) (w 0x199c64447e98d02 0x1ffe3308c148fdb 0x2e2a401c6651121 0x15f466348918cd6)) (q (w 0x268e3348cc4923b 0x2df23dbc2c90f6d 0x15a45b14a498cf2 0x27162b089c494cb) (w 0x2222538c67f15e1 0x158c5df48898cba 0x1d1600a874494ef 0x34fa540c3f11871))))) (q (q (q (q (w 0x1bac43c4acb8cb6 0x26de00489b690f3 0x2d6a568c6e71679 0x2ec59b4aed8c5e) (w 0x1d3e2c5874e95e3 0x2d9a592c6831825 0x19e45c74b358d02 0x2cf63178c40966f)) (q (w 0x309a5a2c66516c1 0x19ac67c4b5b8dda 0x2d8e1568c9296c3 0x21825b3c56d1735) (w 0x18e45a648618cba 0x2db63328c16969b 0x2eda5bec5651331 0x1a045f34b8b8cae))) (q (q (w 0x18263768608971f 0x14125ccca231909 0x156a281c50307de 0x23ca282c5570c76) (w 0x96c3db4557856e 0x1ede2b28c0a8ab7 0x26da4e2c6751389 0x1954583406180c2)) (q (w 0x2c1e1f58b34936f 0x182259ac3fd1715 0x19ac5cc46098cca 0x15ac2b888ca9717) (w 0x2e6e09f89389733 0x14a25dbc14d178d 0x2efe28c813f0cba 0x25ea5e9c0171831)))) (q (q (q (w 0x198c26980bf0902 0x2f9e2b18bbe92f7 0xb3c0478bb913c5 0x66c136826903f2) (w 0x19f412689ef0522 0x9a24f1c00302de 0x9344f1819b03ae 0x7413649e382de)) (q (w 0xa241c9824d13c6 0x159432e89e3833e 0x163409f851902de 0x16842ed4be98f6e) (w 0xc3aa858d0e4a 0x2fe60a2826c97ef 0x2ec2605c6e713c1 0x1edc40c4bb18d06))) (q (q (w 0x2f92609c84f117e 0x1a0c3264be5919e 0xc6c3614c158d32 0x60c0da4c178b72) (w 0x15c44134c1980ba 0x11ec0608c2a984f 0x31c12a82909857 0x310638b814a9873)) (q (w 0x31363358c791955 0x19406c4c798176 0x324e16380bb190b 0xfcc1cb84d708fd) (w 0x137c45d4ca387ce 0x13743e644df89ca 0x217226ec4df0f7a 0x213226fc66d0ce6))))))) (q (q (q (q (q (q (w 0x3242662c6710ce6 0x5fc0d74cc78b3a 0x27ae4f58a7a99c7 0x6da67cc05d01b1) (w 0xb1c1c18cff80da 0x255467181d09a3b 0x2fc465183f500ba 0xc44099864b04b6)) (q (w 0xa0c1878313060a 0xb1c05d866b04fa 0x69406c4ca39926 0x338e65182c70176) (w 0xe5a694c4911171 0x192c12d847d19f2 0xb1c05d866b0502 0x324e651812f1926))) (q (q (w 0x18f426c86dd09b9 0x1468e4cf98c86 0x2ec6518ce31926 0x165452e4005858e) (w 0x324e340855d14bb 0xa3c1468043019d 0x10142d089649947 0x338e00185290a4e)) (q (w 0x347634a84e70d95 0x259207ac0f50d99 0x34e600184e709da 0x1af269fc6e71761) (w 0x11fa6a0cafd0b7e 0x17526a1c6330c8e 0xc50a45d58006 0x2d760018b5c942b)))) (q (q (q (w 0x1a37ec0030df9 0xc38440078006 0x1c0600187008e13 0x1ca2383c0030e0d) (w 0xc39547298006 0x1c9600187248e57 0x1c82382c0030e09 0xc0de47218006)) (q (w 0x25960018964837b 0x9a602c0031809 0xc65240278006 0x25e60018978994b) (w 0x1402001c0030291 0x188c51341498932 0x1740c181b68c47 0x1c1c38f8178944f))) (q (q (w 0x351e15888f28e3f 0x1d526a4c7070e51 0x241414e47558e02 0x22bc09f88169a97) (w 0x353e0b381ae9a9b 0x2efc29384050b59 0x16b609f865d0a32 0x5da386c6fd0e19)) (q (w 0x204a0bbc7250e3a 0x230c00b800d0026 0x354e38483e29aa3 0xdcc1bc83271809) (w 0x1b0c34d84d49aab 0x4fc13644d58d7e 0x1fe63fc8c6e9aaf 0x356634885a712c9))))) (q (q (q (q (w 0x356e0db802b0361 0x23724e0c6451381 0x15526aec66d0cde 0x357e324863f0afe) (w 0xa6a50cc1311431 0x10742fe4d618582 0xc8220ec5d10d96 0x9a26b1c1bf0392)) (q (w 0x285a6b2c6550286 0x7ec2ec4d678576 0x2c240be89fa8bb3 0x28451c49fb852e) (w 0xaf455b4d69896a 0xd5c3714ab7816e 0x197e32f8cbe9ad7 0x11e2654c6851951))) (q (q (w 0x2c8a65fc3ad0172 0x123c6074b238576 0x165422a86109adb 0x15d42aa4d6f8b26) (w 0x35ce3258a969ae3 0x2ec6bac48f1149 0x35e60b7828c9aef 0x35e26bdc16f0341)) (q (w 0x35e615a866f049a 0x241a485c2a91215 0x199c29c49078d1e 0x35f62cb85930756) (w 0x259262ec5cb18b9 0xabc6bd4d7f8b4a 0xfc41fa8c0e9af7 0x4844614d8187d6)))) (q (q (q (w 0x31c26c0cd810922 0x16146be4d838b3a 0x22d26c2c48f114a 0x4840024d878922) (w 0x362e34086da9b13 0x36364728ce10f45 0x34ce29d8d330a71 0x31ba4bbc9770e85)) (q (w 0x2dc3a14c6f8d02 0x1244794d8f814e 0x364e05483989b23 0x7142bd857f048d) (w 0x230a6cacd810396 0x22d46cbc491023e 0x43c52787c69b33 0x1bac47288e91b37))) (q (q (w 0x12444618d6f0de2 0x3626cecd8110de 0x367445a4d9f8152 0x72c0e28d990492) (w 0x1b426cacd951b02 0xaf463c4d998196 0x198c35e4c7984ae 0x14ea6cec5930b32)) (q (w 0x73c0e588cf1286 0xa322cbc5970b26 0xbcc6b249438c46 0xbd417b8d8c9acb) (w 0x36362c9859905ca 0x165a548c2ad1521 0xa2a2cbc8cf0cd2 0x77c2934da18916)))))) (q (q (q (q (q (w 0x47c12441db83b6 0x124c4618cd71b47 0x71468688a5076a 0x54c6c083eb0396) (w 0x147c03682c9036a 0x36341bc43b58b2e 0x86445a848f114a 0x21bc1da883d0566)) (q (w 0x158462e43b59b02 0x229603583de87d7 0x19d40b78bb313a5 0xef438487389767) (w 0x7c12a848b0846 0x66c14586cd007a 0x33ac6bd89d31766 0x15ac347816f0662))) (q (q (w 0xf241ef4c5d8cea 0x36541f8800900c6 0xfc41e488a480c7 0x31e441e48a59b2a) (w 0x35d46be88cf177e 0x229402d8cd7073e 0x317442b88b500c6 0x116c30886f111ca)) (q (w 0x222c2c985951186 0x71412382450432 0x20842b585570396 0x21bc6ca88d7076a) (w 0x18e45a84911b02 0x165422d86eb0c21 0x1c3402b488b8b26 0x222c6c388c280af)))) (q (q (q (w 0x914123806311d2 0x36040e581c5076a 0x1a4425686aa80c7 0x215c19787c6876b) (w 0x1b6c36f868309f6 0x12b62ca8599064a 0x72c0e2811f0489 0x365c124470d9b02)) (q (w 0x36844a1488b838a 0x5bc19886751766 0x7146cb8244914b 0x2ece45a8d810396) (w 0x124446185871b45 0x71403188b51766 0x222a031cd810396 0x165a445c1cb1b02))) (q (q (w 0x1e8c570883d1092 0x21bc0b382190226 0x6ac6ca88d71b02 0x2384124824700c6) (w 0x91e6c081cb038a 0x230c58880510791 0x36541f888b50922 0x18c5d981a9048e)) (q (w 0x35bc0d5870c8353 0x124444588c30dd6 0x6a44748063116a 0x6a634186d880c7) (w 0x176c0d5c72b0eb5 0xfc63758d6e848f 0x25922cbc13704d1 0x1a3c356470d8b9e))))) (q (q (q (q (w 0x222e19889069093 0x152246bc13704cd 0x1ae44a04907832e 0x25925d9c27d0c96) (w 0x29fa5dfc5a10b3e 0x19d44454c5d873e 0x35be09b85409117 0x9a26bec03302bd)) (q (w 0x94c1464d81849e 0x3636382874a9b0f 0x36560b883bb024d 0x1c026cbc32b010d) (w 0xdc26d0c72502da 0x12543554da38462 0xbbc3564da58d22 0x13146ce4da78d26))) (q (q (w 0xbec11683709b3b 0x166437381a89b53 0x1c8438d41a98b2a 0x36b619283729b57) (w 0x168c35583fd0bf9 0x36be34186e287fb 0x5e22cbc597035d 0xcac3944db19b56)) (q (w 0x29e45644db3866a 0x13c46cc4ac98b96 0x1bc422a86169b33 0x239403185930b2a) (w 0x36de11a89de9b6b 0x43c08f87c70efe 0x230c4378db511c2 0x36e634282a09b6b)))) (q (q (q (w 0x230c6da8d9b10dd 0x366e4618121116a 0x3b43a18a4d12ed 0x45c02e806506ca) (w 0x73c0e580d9021e 0x1b246bb825707ea 0x21bc15688b510ae 0x3b60908d910546)) (q (w 0x21ba1b2cd9d1ae9 0x3b441e82b30242 0x1542076c8c31b36 0x23843bf86eb08b6) (w 0x6840c88231045e 0x164c0e580550096 0x72e410816700c6 0x199435e850d0351))) (q (q (w 0x6a637385990b26 0xa721b2c6e706c9 0x35dc34180d90396 0x333412b82bd10de) (w 0x1e8a0e5cd77057a 0x43c08b87c71682 0x23940e5885707eb 0x3b447488c306ca)) (q (w 0x69413e41cb90de 0x363c0d480d90646 0x71414e81170306 0x215c3418257039e) (w 0x72c1518d91055a 0x3b447488c310de 0x1b8a0d2c8c30242 0xdcc19284ad0a1e)))))))) (q (q (q (q (q (q (q (w 0x1a0c1b288e505ee 0x21bc15985950b32 0xfd447241a9907a 0xacc0d4885706ca) (w 0x3b447488c310de 0x230c09081a5107a 0x69c47041a5916a 0x18c2c985950ae6)) (q (w 0x18e0d2855f1186 0x23842b68d85119d 0x18c41088c307e2 0x6942af80ed11d2) (w 0x1522031c491116a 0x3b62e58a590c4a 0x15220d2c0cd0e01 0x22d20d3c1fd040a))) (q (q (w 0x92c5fe406380c6 0x71605c80d88353 0xdc44f7819704d1 0x328c00387148397) (w 0x4fc28c89e2839f 0xfc612f8a3c86cb 0xa4a1fac16713dd 0x4ec39442938552)) (q (w 0x13ec69f445b8e4e 0x14362d486ac895b 0x34722a8c3131a69 0x1a4c35645938ce2) (w 0x16662fe88de8b2b 0x180a3a1c16f1459 0xbd4133477f846a 0x50c13347a3827e)))) (q (q (q (w 0xbec28647c785e6 0x208615e8a8c8a1b 0x186a41eca6f0f7d 0x21be2d888578b02) (w 0x22d605982bd1311 0x26ba41ec83d109d 0xbac2ca48c3857a 0x23861608cb2919f)) (q (w 0x2592472c23116d5 0x2b62474c3b902d6 0x18c55e49778582 0x278e0c685589313) (w 0xd241a6813103a1 0x28f6031829b053a 0x1b0c5e5859b17d9 0x7600e8be2949b))) (q (q (w 0x230a55ec2bd10b5 0x15ec6984ad984ae 0x43c08f87649683 0x2f04090884e96d7) (w 0x2f8e10e87249797 0x2ff609c82f304cd 0x188219ec6970679 0x4e42a14ca38ba6)) (q (w 0x14a2a1c13f049a 0x146c697407d80fa 0x25da68ec5750bbe 0x1a0c15049778d06) (w 0xd3c3ee83569a5f 0x87c3924d3180c6 0x89c5f14d358452 0x16c42c0853c844f))))) (q (q (q (q (w 0x34fe160884e97c7 0x89c0fb8057033d 0x15e06a87010e4a 0x1c92113c2ef1b01) (w 0x3fa177c3290666 0x66a07fc1fd03fe 0x15e06a8b5d00ae 0x18b20ffc22516ed)) (q (w 0x9f25aec28d05a2 0x297c13e4b77858e 0x1b944624a5f858e 0x235c5754d758dce) (w 0x235e2d8861f05ca 0x219a6bbc10f0f0d 0x7aa6c0c6f10de6 0x2322018c5410062))) (q (q (w 0x1b9c43341eb8dea 0x7ac43a4d858dd2 0xbfc13341eb9b0a 0x177c6c54d8f8272) (w 0x146c2ef8d709b37 0xd3c36e4d718d02 0x5bc2a64d9d8d06 0x36c06280909b6b)) (q (w 0x1a042f68c0a8123 0x36e2ba8538818b 0x57a5b7c0c716dd 0x8c43014dbb8b7e) (w 0x36e28d80da9b7b 0x7421a5c0630695 0x18c03c41d180c6 0x1e2e031878a80f3)))) (q (q (q (w 0xc32508c0631421 0x18c18c430d80c6 0x279603189e48633 0x282a50fc063143d) (w 0x18c4c24a0b80c6 0xd5e0318356930b 0x279a56bc06315ad 0x18c4fa49e780c6)) (q (w 0x2b360318acc93eb 0x2c22558c0631561 0x18c0064b0980c6 0x4e0318012801b) (w 0x2be200bc063002d 0x18c5924af980c6 0x1b4e03186d2964b 0x18225b6c06316d9))) (q (q (w 0x18c611460980c6 0x2d6e0318b5a9847 0x34ea62bc06318ad 0x18c6304d3b80c6) (w 0x2556031895498c3 0x2f4a69bc0631a6d 0x18c6b54bd380c6 0x28660318a189ad7)) (q (w 0x27ea3fcc0630ff1 0x94c5ae406380c6 0x20046b887f693f7 0x2d7609887f31012) (w 0x35c608a81210f39 0x232269acd350c01 0x20ba41ec835107a 0x19a44804dbf801a)))))) (q (q (q (q (q (w 0x95c15e82809203 0x370645e884f0cd2 0x1aca6e1c32d0e51 0x29ae2ce8b5314d6) (w 0x1aca6e2c6270d59 0x1d7a329c653096a 0x4c3fe4dc7802e 0x23126e4c00d002e)) (q (w 0x29826e5c6ef0dda 0x161c66b4dcd82ce 0x4c6df4dcf80da 0x16d429d4dbf802e) (w 0x2b926e8c58302a2 0x1d22572c6831a62 0x253a698c00d002e 0xd8464e494f821a))) (q (q (w 0x254a6eac9e71ba7 0xbdc35949538c5e 0x376631382689baf 0x371a6edc5df1415) (w 0x1e326e3c00d0026 0x37643574ddd85fa 0x2c460368b109bb3 0x377e099812f0505)) (q (w 0x1e726f0c5c90dbd 0x1e326bbc99f1aee 0x37545fd49819302 0xcbc5ea4dd58dca) (w 0x1fbc0a68ab09bc7 0x230e0c188c29bcb 0x379e11c823f03a1 0x1e4a6f4c5870366)))) (q (q (q (w 0x37b60908deb822e 0x359e33481551acd 0xd561ad835503a1 0xf2421784310db1) (w 0x28bc21985009bdf 0xd5c0314df196be 0x37ce2e4891880c7 0x3400b80130031)) (q (w 0x4c44d787d89beb 0x1a4424b49af8266 0x230e12b88c2892f 0x9fa6fbc21912b1) (w 0x95c5588de50636 0x379633282c90fde 0x37e627e84ff1aa1 0x37ee22a85870c31))) (q (q (w 0x307a6fec5870f55 0x37fe34c88c51aea 0x1d8a700c25f1951 0x184a3b1c117023e) (w 0x380e2be85df047e 0x742698c0131a61 0x95c6544e058692 0x32a43248af49c0f)) (q (w 0x8d45704e098afe 0x38362cd85269c17 0x2f044634e0f826e 0xd347024e11909e) (w 0x5fc02e81ae9c0b 0x385658587ae9c27 0x9a270bc5d30d99 0x17641b841dd83ba))))) (q (q (q (q (w 0x2ea41b84e198d9a 0x38762e985fe9c37 0xd5a70fca6d0aa9 0x1a0c14c81af03ca) (w 0x12d4258879c9c43 0xa5c10a8a6c9c47 0x6147048ca91abe 0x288c51e89f49abf)) (q (w 0x178c2aa4a3d84ae 0x161c11c81b89c13 0x8e40bf81b69c4b 0x38a62f486169c4f) (w 0x29e2715c6f1183d 0x28940e84a798b96 0x2c442c38972944b 0x2a7c512497380da))) (q (q (w 0x6e410489e71346 0x5540368585036a 0x287650e8a329347 0xc66059831904f9) (w 0xfa42068d150a29 0x289657e86bd07ca 0x742519cba91c39 0xa0413e8259029a)) (q (w 0x173c0b985489c5b 0x35fe2d18d7e9c5f 0x5a718c5a91a71 0x338a25ec4bd0996) (w 0xc5c41544cb8c4a 0x1a046054e338f1e 0xe9c29e4e358bd6 0xcd470d453d8b66)))) (q (q (q (w 0x38de1118e1c9c37 0xf741f084270791 0x38ee10481929c73 0x259271ec1670521) (w 0xafc6594e3f8ba2 0x36366c685aa9967 0x354a720c4510c35 0x35226a9c3bb0772)) (q (w 0x29b457a4e4382ea 0x391e22086009c8b 0x346412e8a5d1209 0x9341528d1694bb) (w 0x349e2bf8d269a2f 0x28ba6e1c3271b85 0x392634085ed06c2 0x1b02725c3371525))) (q (q (w 0x4f42a14e4d861a 0x393e1e085588a87 0xd2a728c13f0a4d 0x10cc5af440f881e) (w 0x36aa219c6990db6 0x99a6d5c1790286 0x363c50a4e5385ca 0x99c3f888609cab)) (q (w 0x395e2f085048fe3 0x188a72cc5b90695 0x57a563c24b158e 0x178430c4e5b83d2) (w 0x174c2e884ca9cbb 0x132e19e86210d9e 0x198429c8dbb0a7d 0x1c3c72c86128ba3))))))) (q (q (q (q (q (q (w 0x14fa6ddcc570bbe 0x2f4a72fc3af02ba 0x1a6c61183a71a3e 0x22f25e9c53b0a72) (w 0x23ca68fc8190ae2 0x19846784e61856a 0x1f442b887f319e3 0x398e2af812f026a)) (q (w 0x33fa636caa918d9 0x97468c4cff830a 0x26844aa81b69ccb 0x1ffc3208bd292ab) (w 0x2f4e2d8866112da 0x2d72613cc2711a9 0x31ba5aec7d10ae6 0x15b445e4c6f8bda))) (q (q (w 0x1b44d04e67918a 0x20dc2b8880a9343 0x20742b988d89cd3 0x387e70f85589cd7) (w 0x31ba736c57b1b75 0x31be56b83150696 0x38125e9c58117a5 0x189452c4bb7976e)) (q (w 0x21be22a886e9cdf 0x39c64628bd31179 0x15cc0ca8e631001 0x23442b388ca9cc7) (w 0x39d63ff8c229ce7 0x346272bc3c11cad 0x39de6f382d705aa 0x27b2701c5b91c05)))) (q (q (q (w 0x111c72e49ed874e 0x11442db861a9cbb 0x39ee2dc81d09cf3 0x190434e8c090d86) (w 0xd640e84e7d8d82 0x352e3428d4a9cff 0x3182657c5e1195d 0xc36186831f0bce)) (q (w 0x184218fc5651779 0xcac2ea4bbd8bd2 0x320a367c6cf0d96 0x17b46304c838aea) (w 0x3a062f98a2e8bdb 0x2ec271fc5d31c7d 0x1c9c6d94bb19bf2 0x1af43208d329b67))) (q (q (w 0x3a0e2068afc9bf3 0xc82740c4331d01 0x32c4274e8585aa 0x3a0e74186bc9d0f) (w 0xbbe199888f05dd 0xbba386c5cd0e19 0x28840d182f3007e 0x4fc118837906ee)) (q (w 0x128c23642ef8ade 0x9744fb82e3012e 0x2c605a80b0812f 0x2ada171c2571645) (w 0xb0c4ba446d84ae 0x25d615d8e06911f 0x395a29ec5810a79 0xb0c60c49f78af6))))) (q (q (q (q (w 0x221e37388869443 0x30e23b3c6f10ecd 0xb0c5134ab78cfe 0x2c8e336893a944f) (w 0x2dba4fec64f13f9 0xac45fe4b6f8cfe 0x23962b988e497fb 0x397a60cc6791a2d)) (q (w 0x1bc44374c398cd2 0x30263428c0890df 0x2fe2657c57b195d 0x15ac6bd4bf98cba) (w 0x35ae3418d6a9a2f 0x2426bdc67d1b69 0x195c53e409188ca 0x29f632d8c4e88cb))) (q (q (w 0x268a627c65b1bad 0x19f471749a38592 0x36ee3768dba9b6b 0xc326ebcc251c59) (w 0x12b45d8430d8dca 0x2ec63358c2a895b 0x35a2615c2a717d1 0x19e44a14d698cb6)) (q (w 0x35fe2c58d7e9c0f 0x354a5dfc58b177d 0x19d40764d538722 0x1c362c6870c81db) (w 0x16b24facddf13e9 0xaac6aa45ad8aca 0x229615588a49aab 0x23a207ac66d01e9)))) (q (q (q (w 0xa9c2a143918722 0x23a63288a6a8a87 0x338a367c6750d9d 0x19f46524a6b8b1e) (w 0xe33f8002994b 0x35a2158c2b11929 0x15b44744c958602 0x2d7c0628d3a91d3)) (q (w 0xe7c1db83d6818b 0x38b61ac8b6c99c7 0x1b04361869d1cf5 0x111c2f486189c5f) (w 0x397e1928d789caf 0x1842725c4f11c95 0x12ec5124d2d9a5a 0x17c1ef4a258d36))) (q (q (w 0x77e0ef85fe9cf7 0x1a647248e2d0e1d 0x2e1c49f4e898dca 0x13fc2f58080970f) (w 0x3a362b4819a9d17 0x63a0d5c1ab0bb9 0x15ec4fb8e5d0412 0x353e10c8d4e9d1f)) (q (w 0x299a748c23d0b85 0x35ea749c6650616 0xb541b14e958b96 0x375a74bcd631d02) (w 0x158c40e4dd793ce 0x22fa74ccb991036 0x208a74dc8190ad6 0x231274ec5670ad6)))))) (q (q (q (q (q (w 0x1f4274fc8190ae6 0x7a46994e639cc6 0xe62750c51b1906 0x380c1ab4ea3878a) (w 0x1fa2701c6e50e1e 0x23723f4ce03026a 0x22fa701c8d50ac6 0x3a243df49499292)) (q (w 0x375e3328dd69d13 0x19944f38b7503a1 0x1fcc2b187f696eb 0x20242ef8aa69d4b) (w 0x39ca553c131026a 0x18cc3604b2d965a 0x15b43d24e738c82 0x15b43f94ea78f3e))) (q (q (w 0x4fc3f84ea99002 0x99c0a289788fe3 0x5ea3e3c65d0f8e 0x1a6c35e417b807e) (w 0x17440198abe9d57 0x146c2bb83ab13ae 0x3abe1d28b8c9d5b 0x3ac6056846912fd)) (q (w 0x10ca02dc05b00f9 0x134c665407d869e 0x3ace01984789997 0x198c34c8afb121d) (w 0x20fc43088d095f7 0x6341e2805a9d6b 0x301e10d8c0680b7 0x3ade37886e51191)))) (q (q (q (w 0x385a75cc57110c1 0x3ab43cf4ebb866a 0x12ec2648c869d7b 0x146c2bb89d69d7f) (w 0x16f41d885409d83 0x7b40b24ec38cc6 0x7426adc1b11ab6 0x133c6fa4ec58416)) (q (w 0x55c5184ec7897e 0x101469c41578a36 0x188c70b85290a4e 0x996313862904ca) (w 0x2bd2311ce450aa9 0x188a70bc39d0732 0x6143428135038e 0x192c59d89c0838f))) (q (q (w 0xbe439446238c8a 0xbfc3944e4585d2 0x190c6324ec985da 0x312765c5b71712) (w 0x1a6434086e709f6 0x355e32e8d56818b 0x393633184d31c99 0x25fc23c8aff09f1)) (q (w 0xe5a57fc4d30cc6 0xec41fb8013002e 0x4e40014ecd8766 0xa241c9824d027e) (w 0x3b3e192890c8007 0x2bfe2698d0515fd 0x392634c8e491c99 0x134c57d85ed1c99))))) (q (q (q (q (w 0x17b63ce87ef0d32 0x3b461f283e90a01 0x28a769c2d90641 0x28e06a86fd0e26) (w 0x1bf61a0816913dd 0x3aea389c23115c1 0xb0c6af4ebb8c4e 0x8c411a876a9abf)) (q (w 0x3b540ce88229dab 0x380276bc11f15c2 0x2c7c3bc4e018586 0x3b664478113064a) (w 0x37d276dc09d0e0d 0x6342ae8053086e 0x6402f83c5074a 0x191c55f81170d0a))) (q (q (w 0x32fc672846708d2 0x10dc0294df5898a 0x4c21bc3c70aba 0x1a140c6805f074a) (w 0x2a405c88129dbb 0x296e52d8b029dbf 0x1f245b58e0b1aed 0xbd43ce4b03821e)) (q (w 0x3b8604d80b5136e 0x21125c8c0cd1721 0x2c541548ee38242 0x35dc3468aae9dcb) (w 0x3b9e17282f50d82 0xb0c73e8e7719fd 0x1314331857d030a 0x2d1a67fc6850de2)))) (q (q (q (w 0x39de09f8a5194a2 0x307c35e88bd0b36 0x2d2604d8b489cfb 0x3ba633187f1111a) (w 0x166c2d88e511179 0x22343fa82669ca3 0x22f468f87f5827e 0x1cac5ff4eeb9032)) (q (w 0x27404f870697ff 0x2d1c0d489f89ddb 0x3bb67768ec88353 0x2d1a641c6611905) (w 0x2b7c4864eef849a 0xe0c7144adf84c6 0x1f2714cad70d76 0x17c5c0407d8d06))) (q (q (w 0x3bce17a8b469de3 0x2db448a81bf02c1 0xa0474986450c96 0xc4c1638bd304fa) (w 0x330a5b6c663000a 0x16c41d585811a4a 0x5841424d258cc6 0x3a4e31e863f122a)) (q (w 0x9a5fcc09f17f1 0x946133802784a2 0x198c25f846708ed 0x2eac72c838a9deb) (w 0x1aec69185009cb3 0x3892691c6df097e 0x325c23d816501a2 0x179c31e8d2314e6)))))))))) (q (q (q (q (q (q (w 0xdec18a8ad70ff2 0x198c12182cb1cb2 0x348e2bd8aa6992f 0x2726165806d1391) (w 0x119c252808b08f5 0xe2a045c6630d36 0x3a8277bc2430596 0x356a750c5b10aea)) (q (w 0x286416586130b62 0x26c3f84a198afa 0x2d265a488889df3 0x3bee12182c50715) (w 0xd9a61fcc3f0a81 0x1fe277ec1bf0386 0x19323fcc3150696 0x4cc09a83f708ce))) (q (q (w 0x305612e8c149dff 0x147419082d70c99 0x12fc2338a7315f6 0x1a64331870f1be2) (w 0x16e40f2861685af 0x211417a87909e03 0x1b0472682d69e07 0x37c451784bf0bce)) (q (w 0x3c0216bc6990cc6 0xa9c4794e4d8852 0x6fc0e183629e03 0x1a641b08d3a86c7) (w 0x198c2698cd286c3 0x2bf4208847899a7 0x3c1634c8663121e 0x9f43228b570d7d)))) (q (q (q (w 0x3c2603e884e9e0f 0x198c77486431cf9 0x3c2e1cf88889cfb 0x3c36321859b08fe) (w 0x39f417286c10d86 0x39f633187f10136 0xa8c134824d1a7d 0x24e45c88eec9a7f)) (q (w 0x3c3e33b824d0dfa 0x230443f82a31a7e 0x4fc160884f0caa 0x38346324f119032) (w 0x3ba45a386430c52 0x383609f84c50cc6 0xb946468f0d0d81 0x198c3f8809b1c1a))) (q (q (w 0x27a44274e0d898a 0x3c3632184769dd3 0x38a63f784471c51 0x2b7e427834315bd) (w 0x1b52789c685195d 0x308c14d8617064a 0x18e4322868d0d3a 0x3c4c45f46d58d7e)) (q (w 0x166c728831f0a2e 0x19dc22386d5027e 0x2b7c2788d1f0fde 0x206445e8b39123e) (w 0x15c470646d5906a 0x16c42c08df895bf 0x111c30b4df9862a 0x12fc2678d510bd2))))) (q (q (q (q (w 0x397e72f88be9e27 0x2b5c6118f131bf1 0x16c43f78663060e 0x147c2fc87ef1ce2) (w 0x11fc04d88d6860f 0x35f423f48d78cc6 0xd5c16b4df98a82 0x30ec3f78683095a)) (q (w 0x4fc57d8ee905af 0x39344f044ad906a 0x39362f2868318c2 0x3ba666f88850f7d) (w 0x209c789c4f31241 0x3c4c46a4f15898a 0x36442628f151c1a 0x13cc65b4f139672))) (q (q (w 0x3c4c6138e991e2b 0x2b7c69846b58d6a 0x1f5a56fcd9117ca 0x36447064f13898a) (w 0x3c4c46a8c27104e 0x2ce42db86b515be 0x23546138e0c8d6b 0x3644262890f104e)) (q (w 0x383235ac6b51672 0xb1c59e4adf8cba 0x2d6c25f8d510866 0x30ec3f78313124a) (w 0x29c474488be967b 0xe7c29286290a32 0x1fbc33180bb08fe 0x213c15b8c278ca2)))) (q (q (q (w 0x1fbc60685e718c2 0x292a744c90f0b36 0x324c45f85190176 0x28bc6a8842f0422) (w 0x18f4323846700fe 0x1944487859b1d12 0x279c2f3830b1876 0x1efa525c7ef181a)) (q (w 0x15ec66f88bf0e86 0x111c30b86110416 0x292c25f86bb1aa2 0x279c2f38c61109e) (w 0xadc6068c3b0fde 0x4dc61e8a969497 0x14642928527073e 0x12c1ef4c3d8176))) (q (q (w 0x22fc5a0857b1d1e 0x3a4c4f0842f187a 0x24fc2cd86510176 0x179463084470cc6) (w 0x22f468f87ef181a 0x30ec5fd84bf1aa2 0x206459e88671496 0x2db2525c8bd1a3e)) (q (w 0x2f2a59ec7ef0176 0x2ec3634b6d8176 0x17e41898e708d8f 0x374a5e5c51f0fde) (w 0x11343bc4bfb89fe 0x113610c822f0c2e 0x1f4441380bb10f1 0x21e43eb8efe987b)))))) (q (q (q (q (q (w 0xdba649c4c50cc6 0x1e143e6822f065e 0x10441728c9310ea 0x47c087863d0c86) (w 0x250455f880709f2 0xdbe6c884c50176 0xdc6554c3d987a 0x217415e8c791ba7)) (q (w 0x190c32584111926 0x250455f84f90c7a 0x2afa738c4c50176 0x95c15e8c791ba6) (w 0x192c5c54dd38176 0x325a5c5c4c519ca 0x2f1264bc7ef021a 0x17a450c88bf1292))) (q (q (w 0x166c2db839f1aa2 0x194427c84790116 0x6fc08a8243117a 0x43464b85030392) (w 0x7262c38e568117 0x384a27ccad71c5d 0x22c76f80b902ca 0x13e40df82430596)) (q (w 0x22e00286630fde 0x12fc6a882430391 0x1b8430c4503899e 0x1b42238e5d07be) (w 0x140c56b8e590b0e 0x35443f786630596 0x140e12184cf097e 0x354428c8467167d)))) (q (q (q (w 0xd843878cdf117e 0x198c5388ee10f7e 0x166c61d86510fde 0x1b8612682b3121e) (w 0xb540b282111bd1 0x1c3c0368cbf1a76 0x1b0457d87ef1292 0x213c37086630d32)) (q (w 0x219c45e883505ae 0x1b448e421195f6 0x7246a846e19292 0xab43708c2708ce) (w 0x37945ba884f0472 0x243c2cd82110592 0x219c45e87ef15f6 0x161c30941c99876))) (q (q (w 0xd646f381d10b72 0x29c43df8bfb19be 0x23242f287ef049a 0x39345fa42118566) (w 0xb5e3f7866305ae 0xf04036844707bd 0x213a1acc55f1292 0x219c41a82d70422)) (q (w 0x8e46fe42119192 0x84405d82c91bae 0x1fbc0e484bf1aa2 0x35420e4c8c91876) (w 0x326a108c4bf099e 0xb1413f46e186a2 0xb1609781330626 0x247643c8af91b25))))) (q (q (q (w 0x247443a88850f99 0x2c446e78cbf074a 0x28662628921021e 0xc8423382d916fd) (w 0x30ec4a38afb1b7e 0x13143318843022e 0xf2250cca19167f 0x247442e8cff1442)) (q (w 0x32fc4e383a502ca 0x161c4908b111b9e 0x28662628a1908aa 0x179c5c984671281) (w 0x8e42c38dfb0ece 0x1d9e2628c1716ea 0x2a406989730731 0x141c0b2846708f6))) (q (q (w 0x2e4e0878b11197e 0x1314490842f1621 0x37c431e8b8897eb 0x2bec1f4834b021a) (w 0x1a643f7866315fa 0x297a613c8671192 0x3a441c54a5f8176 0xeac77a4c979756)) (w 0x84448785bd1aa2 0xcff9192 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,144294180105450492389471091393669242175492),(2,1008923427472842921),(3,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,3837174991453258162181),(19,25390246427783931290099718),(22,127557309087877),(24,604186074244249544311061151885),(26,125359158239381),(36,15099961385),(43,144297005627654919562082713571980572934148),(45,1040432129908023431),(48,8523422683936004055175),(49,9408668240540165546146),(60,4422080338314117699579800034803847),(61,5476443726140886604736308961148934),(62,9445881522746383933623),(63,1153061708313116883),(64,8781650092015765151889),(67,572022031244574779),(69,42540427911503047777942664998724903008),(72,3209958665851207057427),(73,102265185853589),(75,5071206585475893837494702375919799),(81,3099179116718851145732),(88,86321663098964),(98,631425893596686128687860695199),(106,67),(109,9003096605238333579460),(113,9408830389920510238877),(114,8080619758073603588243),(117,119859720708242),(118,4685981958661636603942),(122,4685968424769855873046),(127,423364206113579034),(146,9002961468658854166676),(147,56631627399206),(148,8781695141208258961583),(149,1148557009173881015),(150,4612194982366664163364),(163,10773132750418941878276),(164,1008928926910234782),(165,10773348927599370608644),(171,8560329707623531487365),(175,810742502202318980),(176,1026915284316102788),(177,1026919682362613892),(178,1026919682631049348),(187,262460819745340580137078677510),(188,10847144907794660253702),(189,10847144912193109417993),(199,819750800968704134),(200,1035923583082487942),(201,1035927981531652230),(206,1080943079768596521),(210,119989097627488584571437060),(211,4353900032388126728239),(212,40877614981331067168538460625484251177),(213,311994441502579288907440308268),(214,127556637982853),(221,1139511323186765957),(222,1806001728584532012),(226,117110337503365),(227,76775645027646452603887779),(228,348491185451032967396647962663733271724119),(229,19608465858292478390265315173784240169),(231,160627567726430197933219007417690433306628),(232,102266259734690),(237,4280113054993776877613),(238,35062870429279082273718317),(239,4169459613796068098093),(245,1157564200911634496),(255,292764765124894749),(257,4353683833214512521231),(264,9335061429123894853728),(275,4612208468423514431524),(291,311994743918519647700338982956),(296,1703910594448895943285271798513670),(306,778596043439939530926515207961326157545338219166609858604),(307,270246767524872212),(311,633902075796053850299794063534),(312,756686656652083240),(318,846777897163456660),(323,1107989974287311029),(325,279253966913847318),(329,531454996156563478),(331,104465954168998),(335,572025878461734974),(344,4612194980714980483113),(354,9335151485721131688099),(363,348491518001453015310457721156655354642528),(365,9335097462319832539309),(367,9076897086833086128283),(368,508942496182009873),(369,959367338091946117),(375,18777495628450219571323019452924370975),(387,42540427911503350009366032462638284896),(390,77078356138405333248000157),(396,6789217066326187851933),(399,4280131070491999150116),(414,572022030170808351),(421,1148524020670759074),(426,860288145685758111),(427,1148522920622260386),(428,72846193355999146658308192),(430,77380661434325732129390767),(432,633902378470266633923448815775),(433,864796144030818462),(434,19275956131821928971878849371556880422),(439,348491185451025536431091433650612188143657),(442,292766964886347793),(452,141300197392520),(454,80273342496835),(456,17614360255194815450199064448174727207),(457,1491011),(458,797172872333721656),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,1459212463857246212),(474,563013732344225877),(478,1468220762757849094),(479,1468229558850871302),(484,126457663250566),(497,15053020595190753755202),(499,923326993851793540),(501,4686036006804967432240),(502,932334193106534532),(504,7748456757111532191891),(505,986377388634980484),(506,6161743979463638966325),(507,119860593524899),(510,37783433390990833404936269),(516,127557107761288),(519,9408979014204631015586),(525,1468229559052197894),(526,38387896309805347112812623),(537,9445881522749001294014),(539,74357461319989074437668999),(550,42540184515162581573765914115487178793),(557,17614319690372888063741565640026431525),(560,4685896363877215756310),(562,4612194982366663966756),(566,125906363785349),(572,120960574849172),(576,1130537661654278292),(587,4612109407376003186714),(598,1569466270613122298664832214751614921836585994643965411369),(606,1013431426018943123),(613,11601985148190550966955947994867929396000946683935),(618,5192923329947888899567644306800796),(622,139648580722783),(623,17047142519),(634,8302039248048467902494),(636,633901773675301922483341738146),(641,5192923329040751799488653531881568),(642,1071984270166769830),(646,4612235521360380043309),(648,15369674899),(654,15436906723),(670,132506520756388),(673,21103644531929143198848045331077283846),(679,8855513643798457016494),(680,1139514621720789020),(683,11274821689),(685,125906229469331),(711,522476387627212836),(713,69826371084375),(714,563013732343971899),(715,30575814025617216488791555724208939058),(716,8854932610720404930640),(725,13429734148748914294828),(726,901257829432699492432431382569),(727,13429788191944442740780),(737,1080994217999302828),(738,1135039063399170220),(739,1135037413527748780),(744,626467786025566774630070681732),(746,314470321470415540720478142508),(748,13503521126143398363185),(749,13503584177088541343790),(750,13503584176538181550126),(758,5192928284427944667781470796644380),(761,1080995317645164718),(762,1144046262788145326),(763,1144045712428351662),(772,631425893670518123384370798754),(783,9445872508951536042172),(784,69826371108926),(785,633901773675297423283573137587),(809,563009332753956893),(815,3136239257296285614109),(850,1144052860663316666),(858,348491185451032967698879404062641816059957),(865,1153060608667254972),(867,9002970480806381134002),(871,2576168108166656024956687278940204),(872,4685896368825085386774),(873,77078097884015240020369570),(874,1569464773213351006266793445729702053839610754957627359319),(879,1153061708313116862),(880,77380661366794279317938351),(894,38387748456597691010768937),(895,1148555905367113890),(896,1787965337157812228),(897,9445602263833815408807),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,945855437886095507),(902,279808000370424893023302664236),(903,1148557009375518910),(904,3318031),(905,508942495577874461),(908,3252517),(910,3252519),(911,252559716987521837668862312452),(912,1769972931565568044),(913,14352044320389790793794),(914,1783483730447679532),(915,14942340130748496445506),(916,1819512527466643500),(917,1842030525603495980),(919,1747442840008957956),(922,3252551),(923,3318087),(925,9335178535359059173437),(926,13540387581146570522690),(927,14610298737421724516418),(928,3318097),(929,31133049881310292506648607),(930,959367887847751827),(932,756685010740740136),(934,1026900988382969956),(935,307042076661112988414421516332),(938,1652857348336697348),(939,954843394345042004),(942,864771401797632064),(943,1134987379439861884),(944,1143994578694602878),(945,15099723792),(947,42540427911502140677686516416653836414),(948,657604719426961424),(952,1139527816666603701),(953,9445872477612233072813),(959,4169450606598088564753),(964,1157531219455828134),(965,1040435979876753580),(970,8449437548707872800916),(971,1080944183911415920),(977,30527775274229687845625876),(981,9445881516150992003248),(987,495452590638030889),(988,711649014467035166),(995,17614319630947836578788715796292075526),(999,9076843046387410346119),(1001,99515802632276),(1003,1148550411231920335),(1005,60480052568102),(1007,80273342496854),(1009,819735405523927094),(1010,56631627014151),(1012,9408979020804250853545),(1014,125908847075538),(1016,5192923322689463487415883728756756),(1018,544757996422839463842226282537),(1020,77078356160951919358484642),(1022,1035908187637710950),(1023,9445872508951535780027),(1025,9335178524913699397813),(1027,9445872500154369015956),(1033,1008886589873487968),(1040,127006345191605),(1047,810728206269186100),(1054,8264708851355110244382),(1059,38387748456597690809311254),(1060,572025879938302012),(1067,9445818463007228428464),(1071,9003038029852519579796),(1072,32644834507256671550906388),(1079,1139543212245655728),(1084,77078356138425126470566036),(1086,132506655137927),(1088,69218862224584631659692092),(1089,292763115588919313),(1090,391848905400557599),(1091,9408979023553701355727),(1092,3984965149812410720297),(1093,4686036006804967137335),(1094,31435797858561011640344617),(1095,104465886945415),(1096,990909030104211589),(1098,9335065928322052685958),(1099,986386185466314899),(1100,1134992872366907445),(1106,38387232159450402621153321),(1114,139100503318685),(1121,1148518522441506951),(1127,563013732344012859),(1131,42540427911503349861792089219883532341),(1136,140200686051494),(1138,62129588150313),(1140,55617266090229096805867612),(1144,292766964886462495),(1145,11274756136),(1146,15033958464),(1147,15033876534),(1148,1835220),(1149,15033172053),(1150,1835093),(1151,572025877991710751),(1152,1031430429688086685),(1153,572025878662799391),(1154,1071984270166614182),(1155,292187098568775839151062065189),(1156,38387748627738325342937110),(1157,531458844581601302),(1158,3210012722792375951391),(1159,9445881522748330311893),(1160,572025879938170940),(1161,1098995421160833157),(1162,117112082702469),(1163,101709120962600),(1164,4353927054535982620742),(1165,9408979022452780179644),(1166,42374274412029026562539959852098404484),(1167,12952797214),(1168,1153054010859307228),(1169,9408979022454189686972),(1170,1148557007965921461),(1171,9408979012007419617453),(1172,508967237945262128),(1173,123151745286174),(1174,123707943551006),(1175,15100018718),(1176,6442975262),(1177,1148519072331612319),(1178,9003074083391570215081),(1179,101709120978984),(1180,30240126828564),(1181,572025880072536158),(1182,1099002018432434381),(1183,9445881522748867313852),(1184,120960574963893),(1185,38387748627738325342937126),(1186,572024229194113079),(1187,9408979022453115945148),(1188,1035953273654026336),(1189,69827377872958),(1190,4295213084),(1191,12952256540),(1192,81919253839900),(1193,1112492474403037332),(1194,70124818818631641123307656),(1195,120960574922900),(1196,105007722987568),(1197,139104663273524),(1198,1143996227424780340),(1199,69827176415294),(1200,1080945831702069300),(1201,572019281995890736),(1202,262470492037476332793191841836),(1203,9076626847213796270215),(1204,9002970478057333629075),(1205,77380144655278989490192553),(1206,9445872513900143747260),(1207,9445872513900344999997),(1208,1148522370933645490),(1209,8892344054610574737543),(1210,127005875413161),(1211,140200686051506),(1212,157908631861047200754963323571790759903236),(1213,1153060607123431581),(1214,101710597357608),(1215,1139527817807241364),(1216,92361661333532),(1217,101708449873960),(1218,105015844151461),(1219,571992890562502704),(1220,76473819184913246393303202),(1221,855785096552505513),(1222,123707138244660),(1223,98962489475124),(1224,123709285892160),(1225,116554675683392),(1226,15100198976),(1227,6443155520),(1228,4280113056093489889316),(1229,10536878144),(1230,123155839189022),(1231,10536878110),(1232,127555698237603),(1233,1139536611954204834),(1234,572022030171070526),(1235,77380587593335931865440464),(1236,9335137994716412084412),(1237,522474188402360356),(1238,631424986976139917548539281456),(1239,140200081907766),(1240,292768064196706333),(1241,1148557008301629628),(1242,1044962121102721159),(1243,32989040254996),(1244,9445872513899069612189),(1245,140200686051509),(1246,77380144857964063808397509),(1247,42374010718411283306694617917121757320),(1248,1153060608667254963),(1249,38387748713329811161628742),(1250,572019281996062790),(1251,77380587593332631719485609),(1252,132504104542374),(1253,4612235521360111509533),(1254,117111746961556),(1255,97311141625912),(1256,995399429887311988),(1257,4685765759488022167590),(1258,508942496047759377),(1259,1044961022799683748),(1260,74357940935341590908985522),(1261,2271904730338006202848682145497134),(1262,6087893949474945703974),(1263,571992890562445343),(1264,9445881522749001547998),(1265,74357498236005667501957255),(1266,623995533130310267332200071364),(1267,1139514621721690274),(1268,4279914871868275204132),(1269,309520072839564499570345345060),(1270,9335151507164830122189),(1271,4353710855362368151590),(1272,4353724369459785146406),(1273,571992890495377446),(1274,628947897897755379609068019860),(1275,132506654990502),(1276,34155880898646882927321126),(1277,292188911736049735178127859750),(1278,69827377856604),(1279,4686022498754260033567),(1280,8855464076159572877366),(1281,37783211800347027987382292),(1282,633898146676441616215547707565),(1283,9445818464106941382829),(1284,508942496181977129),(1285,633901471333153050184327495884),(1286,77078245480485829578571935),(1287,4612235521361185349677),(1288,633901471333153050184327233708),(1289,4612235521359776161861),(1290,157908631861047200754963323571792169304070),(1291,9002857885867559002276),(1292,23386847569632150088820496018018386401466036240471),(1293,4538421492678432038932),(1294,309520072839564499570345607236),(1295,869298644079460514),(1296,1044935730206638215),(1297,9002839869819446468756),(1298,633902076238811741263754961115),(1299,1044935730676441223),(1300,9408947493956786569375),(1301,9224227824150620070042),(1302,3210026233591257939999),(1303,9445881522749001547966),(1304,8560320698775009263749),(1305,38387896309805347112812591),(1306,563017031214735452),(1307,563013731270230067),(1308,37783211921946417150992404),(1309,75566940623001156706558099),(1310,628947897897719350262158868628),(1311,959367336615452819),(1312,139102516822173),(1313,35061984985563544215240733),(1314,7084252354570109820981),(1315,5111771392894879038909064716451988),(1316,572017632325591071),(1317,348491518001453016519789396156455582433367),(1318,42540427859497475283016244316735316036),(1319,572025877991792671),(1320,2353026940507877233847274756710436),(1321,1085493419378909320),(1322,9445818464106941358256),(1323,1031424932129874068),(1324,572024230469492830),(1325,76775644847480476873769104),(1326,5172588922931881048809895034667170),(1327,7859182269645832093820),(1328,4353927054535982620710),(1329,4686036008453026578461),(1330,4685981958111746252841),(1331,73752887558569537844977832),(1332,9076694401758298259591),(1333,157909795706376601273423300837851877720100),(1334,1144046262788087982),(1335,140200014946463),(1336,3210026233591258038303),(1337,1148557009375502556),(1338,1085493419378278533),(1339,59380540940324),(1340,38387933203293494263472198),(1341,563017031214735420),(1342,563017030878896181),(1343,117111142907997),(1344,77078319244940828349309135),(1345,69827377725500),(1346,121504558719036),(1347,69827377741886),(1348,9003096603039176081613),(1349,7268539639779721756708),(1350,1040435979876753589),(1351,16913170549),(1352,571992890830938160),(1353,572019281996005438),(1354,9076843046387410083975),(1355,117112082825397),(1356,572025879736934494),(1357,14228570166),(1358,1148557007496159389),(1359,1022420481855627428),(1360,1022418282630906004),(1361,77380661420849018577494191),(1362,101167351193639),(1363,1085495069048594558),(1364,131956697014313),(1365,1040432681274720391),(1366,16912449621),(1367,572024228724351007),(1368,9408668240540769550498),(1369,105565330546729),(1370,9298023808193663434908),(1371,391843957598109715),(1372,1107986675685302447),(1373,4685981960860727042096),(1374,1135008823070654518),(1375,1139534415078654100),(1376,8523251547150365376687),(1377,12885598272),(1378,14228652096),(1379,74355727132368819156926515),(1380,38387748713329811161399358),(1381,572025878662783005),(1382,633902378470018916152197423266),(1383,463926292258414633),(1384,77078356133923176916361426),(1385,1085494518890414216),(1386,14228414551),(1387,1139516821281816738),(1388,140200014946470),(1389,9445881518900173586611),(1390,8855301925678172479529),(1391,42540427911502140677227105266612740137),(1392,35737685065757),(1393,9297978754048064987190),(1394,633902378027445676620377243712),(1395,9298194926832661831741),(1396,9297978755151536250903),(1397,77380587570812985120686244),(1398,633901773785977887723682726069),(1399,37783101282014371540017193),(1400,8117526758669507674244),(1401,8560329705973257527462),(1402,8560329705973257527465),(1403,77380144857964065217847501),(1404,1148541615004549255),(1405,9445881522747256512685),(1406,633901773896676373164203933900),(1407,9445872508400705970324),(1408,77380587588826834210037908),(1409,8855450518077663780894),(1410,572004985123282975),(1411,9408924972109419520162),(1412,9408668240540568223906),(1413,571992890830946335),(1414,571992890360979485),(1415,959359089606967336),(1416,132506252263593),(1417,15302557813),(1418,100067638255673),(1419,77380661380311127124476073),(1420,122407650373614628820762655),(1421,8855473082259450224692),(1422,4868228950718144921320380650922015),(1423,508942496181977105),(1424,35738154885151),(1425,69827377872990),(1426,77078356138423475190014114),(1427,1080989266974941236),(1428,1080989267109158966),(1429,1135039062794535017),(1430,131956832239721),(1431,810733703222796349),(1432,63777626210742465494925444),(1433,16913301621),(1434,563007134804615245),(1435,571987942693019695),(1436,15302295669),(1437,42540427933790804778730348264128422098),(1438,633901773564544892999128490080),(1439,42540427911502140677686522464705691700),(1440,1148550411634393254),(1441,2398328961401501245469),(1442,633901773084911518939671339176),(1443,3726512549656854413353),(1444,40545916528978666817126298683936415765),(1445,4538353938684021481513),(1446,75868618468384028733915198),(1447,103908211359792),(1448,9002857885867424759941),(1449,4612172464368527310884),(1450,6087948019062310453316),(1451,1080994217999302821),(1452,1080994217999442085),(1453,77078356138407532808282274),(1454,6198840164781950550116),(1455,9445881522749001416894),(1456,9482765981703577469109),(1457,292768064330965014),(1458,4169459613798752714829),(1459,563012082607079492),(1460,508942496047759401),(1461,15099740176),(1462,9335011874132682604598),(1463,391847256200241171),(1464,9002880406064719110308),(1465,1080994217999442092),(1466,77380587498728999716487330),(1467,869298094323564692),(1468,132506520920197),(1469,35667149065325183895003177),(1470,4280108551392136077348),(1471,9408852908469007302810),(1472,936862535100989575),(1473,9003002017000365400221),(1474,1139527817807437981),(1475,77380661434362020106969276),(1476,139102516822221),(1477,76472860084826352446144660),(1478,981897982156210240),(1479,631425591586592153365460287678),(1480,35666521664332205174104071),(1481,23204059511612393836265661535997580713816459911330),(1482,9408979023552426025150),(1483,1107991623957405877),(1484,126459138875433),(1485,454893802491289620),(1486,1135032458007085123),(1487,138546250604604),(1488,572025879736918076),(1489,68727262240860),(1490,563013731270221853),(1491,35667481111223211684913193),(1492,572024230804594735),(1493,9408979022453853921468),(1494,5192893616968061177324143782051902),(1495,9002880406064719110292),(1496,66498779337645340180627590),(1497,636377652609917823842971320468),(1498,35665377961693286708404262),(1499,76471679394125893476884642),(1500,4353900032388126400519),(1501,292185285143143903719556841519),(1502,77380144848956864553672879),(1503,279807395833728110513388732462),(1504,1139516820879220884),(1505,77380661380308928101482672),(1506,4280131071041889673284),(1507,1139516820879220900),(1508,4280113054993441464356),(1509,633901773564567417044579295328),(1510,69826908086366),(1511,69825297129531),(1512,134702322122836),(1513,77380587593330981445533858),(1514,103908211408952),(1515,9445872513900345000045),(1516,572025876515348536),(1517,4612172464368527114300),(1518,108312969494662),(1519,562985691509096479),(1520,76473450488747290592059524),(1521,1139543212245418148),(1522,1026940575633997924),(1523,463926291520200745),(1524,3800484173536549052457),(1525,4989925902353725552847532828467208),(1526,6087948021261535060036),(1527,9335047913923273801756),(1528,623995532539951397781544075412),(1529,562985691710423093),(1530,77380587593328783764611241),(1531,980486596373007170792585642030),(1532,3726494533608875991045),(1533,9445881516149314019487),(1534,292763115857453076),(1535,277332120402588641210264829996),(1536,12064648055249806393410),(1537,9408947495606859612326),(1538,14905446628855839596585),(1539,571992890562437161),(1540,8892375605650314944687),(1541,9408979023553500029150),(1542,1148557009375109293),(1543,119860593524822),(1544,9408947493957323702462),(1545,69521499588933697965695072),(1546,77078356151936474907369655),(1547,9445872508950931742893),(1548,571992890495377430),(1549,572024230267830327),(1550,3837386691973973729321),(1551,9445872513900143747292),(1552,4612194982366664065072),(1553,1085473625552068770),(1554,1098981675520925859),(1555,42540427909027167699371904444429762624),(1556,9261364504478491115668),(1557,463926290647785513),(1558,563013732344234075),(1559,1044949476047986823),(1560,609136625549358428175966994566),(1561,1085495066833854599),(1562,292764765796040735),(1563,8818075149170713075750),(1564,1044961022799421573),(1565,9445881522748665798861),(1566,42540427911502140677623466021803245623),(1567,40546241087151246373718810008516706468),(1568,14315123789751604518916),(1569,1468220762757849127),(1570,3800322043949963690031),(1571,35667111960142563879600135),(1572,4353900032388126875727),(1573,9408947495606859612358),(1574,564565040003244952883033178244),(1575,563009333223759925),(1576,959375034069352613),(1577,37783101295547711215902773),(1578,14228455464),(1579,9408924972108614082722),(1580,571992890830946359),(1581,126458804101254),(1582,117107921231941),(1583,116559507546152),(1584,77380661434355418943291554),(1585,11275083816),(1586,76473782561672966145056988),(1587,15033761832),(1588,9076626847213796098183),(1589,8744279165676485886020),(1590,131956697530473),(1591,9408979015304142626978),(1592,4169450606599229276177),(1593,950348591616041092),(1594,4685981958111477899295),(1595,76772988214551450273415208),(1596,8412674664949647474820),(1597,572019282331623472),(1598,7859159753297432559764),(1599,103912372674652),(1600,73753367372096930460377261),(1601,9335137998565105508516),(1602,101166412365957),(1603,981901280825409620),(1604,1099004217925476562),(1605,69520245219352135804977286),(1606,9445872506202488479932),(1607,1098999269652856979),(1608,4280153591239049781284),(1609,5172640922157994970015456103596180),(1610,562996686424023069),(1611,2854842515467963988270695225006359169360920745),(1612,73751743860435318383739014),(1613,9445881514501254799550),(1614,9445881516150320775343),(1615,120960574529669),(1616,62129655554115),(1617,572019281391763503),(1618,1182079702824743913664042263677468453510365188),(1619,4685765759487887794205),(1620,1040432681274720425),(1621,959367887847833764),(1622,1144046262788145329),(1623,1108018014988288207),(1624,1148545463832297679),(1625,1148524020133863590),(1626,1031427680908943508),(1627,9445881521099398504670),(1628,9445881516150522241214),(1629,127557309071529),(1630,35061247097784547854753812),(1631,14765695109),(1632,382841706145816605),(1633,125908377288852),(1634,1491063),(1635,4612208498113482891300),(1636,70126147096801536703266948),(1637,9445872506201683009693),(1638,12349415572),(1639,12953395348),(1640,77078097838972647616594086),(1641,9445872513898264404125),(1642,1139534415078768836),(1643,1085495068646211720),(1644,8449478083853298245780),(1645,9445881514501254660255),(1646,9445881514500046700703),(1647,9445881516149314142367),(1648,9335178530960543547549),(1649,127557308047429),(1650,1139534415078768788),(1651,1098995421161300116),(1652,292768064397975569),(1653,572025878461554743),(1654,1013427027905642644),(1655,1080994217999245484),(1656,9335137996365948010660),(1657,1153045214429700177),(1658,4611978785392207241236),(1659,5497652184511328722994),(1660,9445683329724874235999),(1661,1098998719897100436),(1662,1044962120297414791),(1663,633901773121823035230971215968),(1664,572025879736934462),(1665,4320608862222723721168876315885636),(1666,125908847075476),(1667,125908847075509),(1668,77380144857966262831538351),(1669,1153061706366836926),(1670,117110337872008),(1671,1044962121103302852),(1672,127557309087913),(1673,292764215905869853),(1674,1144038015377293518),(1675,463901001410486280),(1676,8523251547150365376678),(1677,4169459613797343305769),(1678,1148550411634647238),(1679,1026943871617933408),(1680,1044962121103302792),(1681,132506654630014),(1682,1139543212245557396),(1683,8523224525001905701000),(1684,16912449633),(1685,1148557009039925461),(1686,77380144848956866030076100),(1687,1148522370866495654),(1688,981897982156013608),(1689,604186074354943536044875022504),(1690,980482667327186425950868291625),(1691,123709689569415),(1692,2576128491667288936085707345477676),(1694,106115624263846),(1695,554655475096464546622381400100),(1696,633901773896676373163666931885),(1697,1022438075987951764),(1698,562985691710423069),(1699,92363339276341),(1700,262463237744553761983627837444),(1701,8781695141205239062694),(1702,1026913079789002789),(1703,6789163017631221293095),(1704,1008926177124515936),(1705,262474421489161483201370275844),(1706,14905446628855973863465),(1707,3726494533608876089364),(1708,20771682440423528494610438377968091180),(1709,586853704731351957705168593062),(1710,17047535735),(1711,1144046262251085993),(1712,1107991623957405874),(1713,864795044384989340),(1714,3726535067654991265837),(1715,1031427681043259561),(1716,4612068857384821760029),(1717,77078245444448234050519202),(1718,119860593524821),(1719,9003074083391570214949),(1720,12952797212),(1721,117111143178419),(1722,1157565308946219104),(1723,6442696732),(1724,463904850171043881),(1725,4058752127206894788649),(1726,810742502202318997),(1727,309519165997544756919495245870),(1728,1157564208629153856),(1729,37783101295547713161920529),(1730,1157565308946088000),(1731,4353710857011702718502),(1732,117110941851817),(1733,9445881521099197178046),(1734,277331515939669825596911108140),(1735,2066274051777483743252),(1736,15100870713),(1738,463926292795170823),(1739,572022031244599355),(1740,4685864843627693793311),(1741,9445881521099398504638),(1742,9445881521098123124919),(1743,117110337593480),(1744,17613609726801645310645872814238875652),(1745,4169256928723025199145),(1746,563013732344258651),(1747,563013732343963701),(1748,4612194960923569881133),(1749,17614340000011127101951973209923690502),(1750,105007723020344),(1751,9408965508355497377975),(1752,262474118076930293647676858374),(1753,2576128490155799620174094575067180),(1754,4169432591651031146543),(1755,4685981937218005229585),(1756,1040435979809603750),(1757,77078356138428975969476770),(1758,4169450606598088564777),(1759,981897982156111924),(1760,67706782689423851701141558),(1761,14905446628856175190060),(1762,563013732343971891),(1763,1135026966690889852),(1764,1035947774888738918),(1765,1157565304919687264),(1766,6161744005855139651685),(1767,132506252247209),(1768,9003096601389706879145),(1769,76472970819349933284827304),(1770,631425893485965129097560735903),(1771,76471347307691621823561876),(1772,37783211921946417150992420),(1773,5192928284126082183797983338430668),(1774,6198808639032118452264),(1775,1098979476296196244),(1776,1153061707239112815),(1777,851216067459473439),(1781,123707943551004),(1782,15100018716),(1783,77380661420849021262028934),(1785,8818075149170713075782),(1786,76473081499814375541866524),(1787,105015239254072),(1788,332154806985943009991273135773549839351976),(1791,77078356084381381655658592),(1792,127005875314835),(1793,1144040764491153513),(1794,869299743725289634),(1795,4685896367175817945126),(1796,74357830281905344559308966),(1797,508942495577776145),(1798,348491185451025536428287181737398691602473),(1799,8744499848655498158178),(1800,67706967156864590407270454),(1802,50780714166934608386916392),(1803,574474000446768720772995268740),(1804,498194489141433155398324351000794326597688),(1805,38387896309778955612127279),(1806,4685981960860726591535),(1807,628947897750361596845895303334),(1808,42372976196676532995588376372647837832),(1809,1008892086827327573),(1810,8892159402078050222216),(1811,72846340749790159054110855),(1812,5192923329040751799485354997162080),(1813,9335178533710396661980),(1814,42540468506039465743199196474737180831),(1816,172884213794315999365151217887529065201710),(1817,9334903780586948034588),(1818,9408979015306290381007),(1819,4685981960860726730799),(1820,1044961570541600902),(1821,1035927981732978822),(1822,6161743976165036933142),(1823,2576145827664243249198766473297964),(1824,9445818463007429730480),(1825,17614360195764928077432756408097587204),(1826,14905446628856040898589),(1827,4169459613798484017169),(1828,633902378470208083278056120477),(1829,4685981958110806810655),(1830,633902378470253115977607078050),(1831,9076843046387410657446),(1832,42041724014263727280436792449269407785),(1833,851211119455666196),(1834,157908631861047200754963323570142096556038),(1835,9445818460806728515759),(1837,851279296895164548),(1838,9445818460808339382448),(1839,69521499629426508502048809),(1840,11274756149),(1841,139099496538217),(1842,8523251548799699968166),(1843,1080989269927731296),(1844,1026919682362122292),(1845,1080990365681262694),(1846,77380661434357071432130722),(1847,572019281996046430),(1848,42540427911503047814804610354888294454),(1849,1153060608063275196),(1850,633901773564567400001813487778),(1851,287234733948715482647372406825),(1852,9445872508951737245872),(1853,127557309087879),(1854,23386847569631485373410528337745658267560476844073),(1855,9408699760789754757279),(1856,633902378470275652120437309614),(1857,633901773896676373164203933905),(1858,7084410015749225414812),(1859,8264961052936457412631),(1861,9408879922918536241297),(1862,34155954685620428516671524),(1866,38387564205356125449019433),(1867,2854842515468004553090506548517137812328530076),(1868,126459139391593),(1869,1035951070872674400),(1870,131952670482535),(1871,1080987067146379360),(1872,626471413245770012427306827944),(1873,1040440926202380420),(1874,126459139350633),(1875,1080989265364328476),(1876,131956697489513),(1877,9445872510601273245915),(1878,76473081517835373134643368),(1879,8043739796120914100288),(1880,139102516387987),(1881,990909029164556421),(1882,4868342859940109474929456229720084),(1883,1157564208629399648),(1884,3984951614273510252564),(1885,4686004481605025292335),(1886,5132021626031958939984251690188828),(1887,9335065932723455115348),(1888,127008962683044),(1889,9335083949870810767524),(1890,860289795288826018),(1891,9335047913926496059420),(1892,14905446626656480772125),(1893,76473561187224485581463757),(1894,1031444175731146949),(1895,7047048080114646949919),(1896,123160269267102),(1897,7084401003601631346843),(1898,756683909819277361),(1899,8855450557660082380829),(1900,4543712888355261388550103343046712),(1901,122406174444905658178387972),(1902,69823804992967981533683847),(1903,1008923424519667808),(1904,67707704882483759451398197),(1905,123707272462390),(1906,1013409983796551733),(1907,42540427918928266582788851458499911733),(1908,348491517758022004966518189593086218657845),(1909,4624944053268959855460650962059317),(1910,262463237855265752723526688774),(1911,3726512549656988655657),(1912,114363102429319),(1913,30527775274229688449703965),(1914,139102919499972),(1915,9445818439365111021737),(1916,5192923322691123707918055683563561),(1917,77380144655278989490167977),(1918,1144019320927789214),(1919,75566940622994009411387555),(1920,92362802389045),(1921,7084369465202650300469),(1922,633902378470248623924932419732),(1923,348491185511909907977139583277326526734484),(1924,633902378470176554784209502262),(1925,7268503610982702424105),(1926,1130537661654278340),(1927,172881056431513951615776305285054211588125),(1928,37222298845119743319640846712349040669),(1930,77380661420846272550281435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac6618ef11dbd 0x33fc2198d0b0c7a 0x219c46487ef081e 0x1b7c21a8216881f) (w 0x85e56b83830be2 0x10d626280bb1e09 0x3441ec83c50735 0x3b4a67fc4690172)) (q (w 0x119c5bf89411482 0x2dfe33184c5128e 0x3a122f8c5f10dc1 0x10ac685807f1282) (w 0x1b8627b8515022e 0x17bc0c583c70ab9 0x61c12481ae8317 0x34c6b181651d2e))) (q (q (w 0x34431e839b023e 0x2b4405a80b90152 0x2bec4a3810f1e0a 0x1f52124c4c50cc6) (w 0x9243d687dd110a 0x17be08784350512 0x3a144b889af0491 0x3c1405a80d30bde)) (q (w 0x2bec4a384350c46 0x12b2124c4c50cc6 0x1b0417288350cba 0x21aa256c6630d32) (w 0x17dc30b45ef8242 0xfde1fb839a8bef 0x3dc7428d631d01 0x1314331894715f6)))) (q (q (q (w 0x34ee27b8e348c47 0xd925bacc1716e9 0x9445a3436582de 0x10142cd8bab05ca) (w 0x4fc6ca8be70a4e 0x305e32a848f0a32 0x39fa6c9ca4b1069 0x2f926f2ccdf17f6)) (q (w 0x1e826f3c4ff09fa 0xb9417a86c109a6 0x37a6331881d168e 0xb9417a8bef0d81) (w 0x2fbe33187af168e 0xd847638ef31a61 0x2fbc72484ff09fa 0x37a465b870f1a46))) (q (q (w 0x30ec34c86c90cc6 0x1f046f38cb686c3 0x93453883611196 0x35521b0cc3b0d32) (w 0x166c5284bef9c8a 0x198c360890f05ca 0x31e2528c699027e 0x398460b4cb7997e)) (q (w 0x39b46c98c17917e 0x22f440c87ef0cc6 0x2fec7164d239a3e 0x1f6a5fdc69919be) (w 0x337e328831f032e 0x8646aac57b1cb9 0xcc44528377117e 0x3c4471486d49bcf))))) (q (q (q (q (w 0x39f426982110f3a 0x20643318b3d106a 0x232445e86511a3e 0x20d236ac4911a46) (w 0x1b5473082af16da 0x213a36ac4911032 0x1e7416b82f51dde 0x364c25684d30422)) (q (w 0x219c45e88191496 0x379c1d28d5085af 0x2504427847908ce 0x32fc41a8c790176) (w 0x12b645e88191cfa 0x2c2c3bc810b0f7d 0x292e57082f5045e 0x31e415e806701b1))) (q (q (w 0x213c52588350176 0x134c108879d1bce 0xb5c4648819095a 0x155c45e86511a3e) (w 0xb5e24886d510ce 0x198c575827708fd 0xb5c5e58306895b 0x2c843df43078922)) (q (w 0x393442782e517f6 0x397c77446d58fde 0x213c36a88351d42 0x37fc49f82111c9a) (w 0xb5c2d885f90cc6 0xc1c43388190fde 0xeac46b46d58922 0x124418388670aae)))) (q (q (q (w 0x235e16b8c1f0c86 0x292e2f4844d06f1 0x20d44f384ad1d9a 0x307c321869b11ae) (w 0x20643f782d70b62 0x124418388670aae 0x10ac42b44ad85ca 0x2b8442bc219089a)) (q (w 0x20642d888350f3a 0x111c30848d790ce 0x292c4f34aeb8abe 0x12b4269821111ae) (w 0x1fbc16b85b105ca 0xc1c43385571032 0x215c1bc44ad8922 0x3a6c2f08aea90af))) (q (q (w 0x16c417a885691af 0xa8442748578f3a 0xddc19283311497 0x17a4226819b02ce) (w 0x30fc09b815903a2 0x84446b8857106a 0x18e4320864509a6 0x12b44b687ff0c3e)) (q (w 0x219c2ab86d51192 0x12443f78819060e 0xb5e33182d70b62 0x5ee0d1817b0335) (w 0x337a183c0bb08f1 0x1fc2226cc7b0b96 0x12b63318e611692 0xd1a2a8c5511c65)))))) (q (q (q (q (q (w 0xb465498a5905a2 0x1b1a1a3c68d17ad 0x8cc30145e99ae6 0x1b0242bc4410dab) (w 0x4a46bc6631e1a 0x5bc0764aeb8316 0x2d2661287d4967b 0x1cb25e5c3250865)) (q (w 0x305c41a41bd837a 0x20643f7831318de 0x2f5e2ab8b688e5b 0x198c45e872d10ce) (w 0x12444628e9f1032 0x2d3a396c2e505ae 0x1cb420785570462 0x124446288191192))) (q (q (w 0x2b0445f472d85ae 0x213c69c8e0514b2 0x189c126824f0b42 0x39dc69f84050496) (w 0x21fc09f888d168e 0x2fee0fa87ef1182 0xd1e52c834718f5 0x190432183ab1bf1)) (q (w 0x198c63d859b0d7a 0x32fc0af8ec0982f 0x44608887be983f 0x3096119811d0ef1) (w 0x22f460f88bf182e 0x20d432a8e6117f6 0xc543f78ad70626 0x3a7c46282e50e5a)))) (q (q (q (w 0x348e248881905ae 0x27404f81710e11 0x1d3c09c8d8f0336 0x164c30083ff07c6) (w 0x34ca3a7c5cb18f6 0x34fe331851b0aee 0x35ce45f8c250e9d 0x84435d84191a7e)) (q (w 0x39845fd88bd1a46 0x2b5c3ce88350caa 0x1a9c18b83150626 0x20643f788c110fe) (w 0xb5c24888c51d3e 0x2062396c72d05ca 0x13b43a74bd797ae 0x219a5fdc6a7068e))) (q (q (w 0x2314172872d17ae 0x10ca396c49105ae 0x1a0442787bf1d9e 0x219c45f807d021a) (w 0x39dc09f82f5063e 0x1efa691c59b117a 0x103a66ec32519ba 0x206432a8d230e26)) (q (w 0x24fc16b88c51d3e 0x1b04269879d0422 0x1cb433188c90d32 0x297c4334d238922) (w 0xa1252fc8350d4e 0xc94219863f0176 0x7b452f823106ee 0x231440c85c3037e))))) (q (q (q (q (w 0x84449f841305ae 0x1cb433186990d82 0x337252fc491106a 0x52a66ec37111e2) (w 0x1c940cd8719003e 0x52e2e7816f1a2e 0x52c45f89591b15 0x213c66e82f905d2)) (q (w 0x23042ff85c918c2 0x16fc11886990fde 0x348c52f851f081e 0xb5c4628e9f1032) (w 0x1e74108893f0b36 0x232434c86c109a6 0x52e248872d0cc6 0xadc1578f0910cd))) (q (q (w 0x1a6436082110296 0x124440c86631192 0x1b1c41a414b8e5a 0x166c3218645095a) (w 0x206433186c30d82 0x124474f88bd0e5a 0x167c013440f85ae 0x39dc5a3888d04ce)) (q (w 0x68c4fc803f091e 0x3bb2013c13f0ca2 0x29aa38cc8611c3a 0x172c28c816b0b26) (w 0xa641928b4c92b3 0x256445f82c10782 0x166c35f86390c8a 0x3c3c176884f0e32)))) (q (q (q (w 0x68c0b3803f004e 0x230443f866313f2 0x4fc20c86710ca2 0x1b1a38cc867184a) (w 0x198c05d82c71e0e 0x133c1088719106a 0x3a7c40c88bd081e 0x52c39682d7118a)) (q (w 0x1de2207c49110ce 0x296411984f10222 0x1a3460f88bf182e 0x198c36186c10b7e) (w 0xb5c24888c51032 0x1742088c14b0e5a 0xeac2bb83c1035a 0x10646b981ad8a36))) (q (q (w 0x1a9c13181110422 0x3a7c40c88c110fe 0x52c16b8491118a 0x14dc54b47198a3e) (w 0x9f4322864b0d7e 0x198c05d82c70d8e 0x103c38c8867106a 0x103e24888670e5a)) (q (w 0x190c25681111179 0x25ec669859b106a 0x103c3ce84d31996 0x124474f881910ce) (w 0x190c256411185ae 0x134c36186c10b36 0x198c01382f50f3a 0x231408882310e5a))))))) (q (q (q (q (q (q (w 0xb5c2488e9f1032 0x2ec1fd8a4c881f 0x1b0434689451a72 0xaf442744ad8cc6) (w 0xba471b8dbd095a 0x2f5c5a2859b05f2 0x1cb4460887f0d86 0x206446281110296)) (q (w 0x1e7416b8e9f0ca2 0x22f4207883512f6 0x8c44c344ad8922 0x251640c88c50e33) (w 0x170c0f682bd142d 0x2ec15e8a3c8b87 0x170c35f863912b3 0x12b42678945109e))) (q (q (w 0x198c45e840f106a 0x52c364872d0fde 0x103e24882d70222 0x22fc60f81ad0421) (w 0x52c2cd85bf18f6 0x206446281110462 0xb5c2488263081e 0x6b43a788be895b)) (q (w 0x12b436182110832 0x230443f86a704c6 0x8c40a5872d1d3e 0x206416b88c50222) (w 0x6b6207851f0922 0x261c2e1c0bb1b81 0x52c39681ad106a 0xb5c46281110462)))) (q (q (q (w 0x103c28f84911032 0x1b0c25688348223 0x4443ce84d312f6 0x219a088c72d0922) (w 0xadc157883516da 0x124440c81111cc2 0xdcc1168dc28223 0x944446414b86f2)) (q (w 0x24620d6c13f168e 0x239a128c5cd0772 0x239446f440f979a 0x2a4c0fe82d0895b) (w 0x32fc2e842d181da 0xf822e6c3ab1a0e 0x2d423c472d8aee 0x1ea41d584d311bf))) (q (q (w 0x261e0c68052928b 0x164a526c19d06f1 0x389c5784a5f8b96 0xb240368587197e) (w 0x2d363d887ad16ea 0x3625b6c0a90ec1 0x20fc4b08bcd8592 0x258406c4bd780da)) (q (w 0x305e0ca898300da 0xb0c60fc0b501b1 0x318642c806d0f4a 0x332e17a809f136d) (w 0xeac036858507c1 0x31e06381a499a7 0x6962c5858d0b31 0x34822ccc09d136d))))) (q (q (q (q (w 0x191c4f64cdd8892 0x348e192888e9a43 0xc4c5db86f31df5 0xeac75183dc976f) (w 0x55e0ab806d0a22 0x1f742af856d10d2 0x3b0409781569a7f 0x34fe69f887082af)) (q (w 0x2ec6b9c2c91999 0x21ac2b188689b27 0x4c6908b889b83 0x3bd41ee84270792) (w 0xeac331806d19a6 0x288411f81649713 0x341cd4a27944e 0x1b1404d8e529a43))) (q (q (w 0x350e32086631a86 0x39926f3c3cf08f9 0x21a24aac9550692 0x21a26f4c8710ada) (w 0x4844c7880f1c1a 0x37c659c8d911b02 0x213c45e83651069 0xd9646088bf1032)) (q (w 0x12446c08df105ad 0x1ed41a18e0685af 0x21ac1b7816f021e 0x1eba1b7c80f108a) (w 0x37e6405878d1686 0x38341268a710f81 0x1d0c3d84dfb8de2 0x1d0e6fc8dfb1072)))) (q (q (q (w 0x20344288adf1051 0x43c3a14dfd8de2 0x2ce41b28dfd022e 0xd962ab8e990922) (w 0x213c3a1c8a51d6d 0x124445f81111032 0xf0c2834dff9d32 0x225443c84671cf6)) (q (w 0x115405d8941021e 0x21e637884c51242 0x12440888dff1b01 0x3644090836e9bff) (w 0x1bc4262892109b2 0xb5e74c82d71bfe 0x1bc46c88c591879 0x2c2c3d9436f86d2))) (q (q (w 0x201c172836f1ce2 0x1bc46c880bb021e 0xb5e6ff82d706ca 0x3a6c42787431b01) (w 0x124445f81111032 0x319432187ec86cb 0xb5c26286630b62 0x175c36642d786ca)) (q (w 0x1d2c3468705066a 0xbcc3ce85ad19c2 0x6b417282f505ce 0x3654728831f080a) (w 0x1a9c28c813f17ce 0x124446085f9091e 0x34921b2c6710caa 0x1e7417a82670136)))))) (q (q (q (q (q (w 0x14e409b8d4309a6 0x16c41d5858117c6 0x198c41a8365117a 0x36042ab8eb71032) (w 0x31421b2c4910222 0x2ec6558b611446 0xdbe12b8663057a 0x22fc0888e9b06ca)) (q (w 0x2e2a1b2c2d70922 0x248a2d6c2bd0176 0x1dea35ac8270d6a 0x1d0e378876d15be) (w 0xd942488e991be1 0xeac2c08d2c95bf 0x16b456f4b8b8b62 0x1bc422a8b8b05ae))) (q (q (w 0x198c35a4adf86ca 0x1ad640586f1098a 0x36440878ee71c29 0x1244331880b0d6a) (w 0xa6a35ac4c50de2 0x201c31c864501a6 0xddc17283250d82 0x47c3a1822f06f2)) (q (w 0x1ad437884c50cc6 0x198c76546b59b22 0x16b435a4807898a 0x11545c58e9915be) (w 0xb5e16b83650de2 0x5ac34b82290379 0x3b452c834705a2 0x1b845bf8b8c82d7)))) (q (q (q (w 0x34ac4a38afb0b7a 0x2c020dec4c50cc6 0x2d3c4a342d18176 0x365c1c843658462) (w 0x2b7e05c8cc88b5b 0xb445808ef91071 0x188a5bfc8cb098a 0x2b4478284350c7a)) (q (w 0x9aa21ac4c50dce 0xbd43e3c7c71d76 0x2f8e08787ae9717 0x208c21a88271c96) (w 0x124440c8121101e 0x3b5c3c64c3d85ae 0xeac68388df1016 0xb5c090880f187a))) (q (q (w 0x30f62488819098a 0xabc41a836f109d 0xb3c0d64c659cc2 0x1dc41c88835010e) (w 0x29842c985a10b3e 0x172c22689c51826 0x2304247886703d6 0x4446328d95118a)) (q (w 0xb5c74e86710922 0x1cec18f4d25987a 0x1944331813f1dd6 0x1c045fb4d2d917a) (w 0x2adc0cd8bc5003e 0x345c6da89fb073e 0x304c23c845f02de 0xdbc05d8941109e))))) (q (q (q (q (w 0x146443f8d2d106a 0x194463282511b2a 0x231411886711d3a 0x1be434c86c9187a) (w 0x124445e8d2506d2 0x6b25fbc11105ae 0x2f9c17a831f080a 0x1c1c5f74405827e)) (q (w 0x36d455b819b003e 0xdbc427816f1a2e 0x134c3ce8405106a 0x3654692823117ee) (w 0x123c45e86510a32 0x2314460887f1d3a 0x30f40888c6505ae 0x39bc624436f8922))) (q (q (w 0x19c43a7860109da 0x10ec03c474f8b96 0x166c2de85bf0bfa 0x1de472a82e50d8a) (w 0x1d3c10c8233043e 0x230443f86a70b96 0x195401d879d0a3e 0x16fe31481a680f3)) (q (w 0xbd413583711caa 0x195403c81eb0462 0x190c3ce803b00be 0x237c40988350136) (w 0x32fc6838d051912 0x230443f86710cc6 0xeac77a85110922 0x20d4612874e80f3)))) (q (q (q (w 0x1a9c43381eb0bd2 0x1244460887f0cc6 0x2fde570883497df 0x192c32389dd187d) (w 0x2fdc2e18a9702de 0x1ae43ce8bef0462 0xeac03c84d30d6e 0x198c632836f0a3e)) (q (w 0x23140888c3d1d3a 0x38a03cc49105ae 0x48443840e388ce 0x170e090886886df) (w 0x1fc409082d11055 0x3a74580809b0b86 0x20aa2e1cd91098a 0x374c04382cf035a))) (q (q (w 0x29842c988450722 0x167c6ca89c514ca 0x21a42e5844d0b42 0x170c37a81eb10da) (w 0x1244338848f06de 0x2582167cd911d3a 0x26c24788d10fe2 0xedc69b8e7a8723)) (q (w 0x2a451289c5105e 0x123c65f82d112ba 0xd9458084c50cc6 0xe4404d86630fe2) (w 0x1e7a2e1c4c51602 0x2d441b88d517f6 0x170c46682d1086a 0x198c58083910462)))))))) (q (q (q (q (q (q (q (w 0x16246c884c51d3a 0x1e4167836901aa 0x1e92168c2d7187a 0x2f9c202839f11be) (w 0x21646ca8dd3107e 0x23444768651114a 0x36442628e9d091e 0x34dc1e44391859e)) (q (w 0x3bd41f083dd088a 0x2f9c0d1839f00aa 0x167c2d64405827e 0x271453085930b42) (w 0x19c44218b1b18f6 0x1b122d6c4ad0462 0xe7c5e2859b169e 0x2ec4a08abf0c86))) (q (q (w 0x8c46c884c50cc6 0x3a7432884050b5a 0x1e43738d9105ae 0x1e7a202cc3d0462) (w 0x8c43a785ad822e 0xf0c5f245c3919a 0x119c69b83a51cf6 0x2ec4a08af1157e)) (q (w 0x235465f85c3106e 0x1b9c1c884050fe6 0x1a9c06a82cf05a2 0x36442628c3d1d3a) (w 0xb3e16b858900f2 0x172c1a38cf30c01 0xf8402683d685a3 0x6f609081bc809b)))) (q (q (q (w 0xb421a3c12110e9 0x99c1358629120e 0xa21c8c5cb0caa 0x259402b840107f6) (w 0x189434b80911892 0x5c40cb81990c4e 0x2cf40768a5902d6 0x10ec28a84d9081e)) (q (w 0x35433885930bfa 0xb4410f82290b96 0x6f41a383910aa2 0x235c35e82e50b36) (w 0x364474e86710cc6 0x26c3f686430756 0xa61b784c51a0a 0x1d3c119811f0edd))) (q (q (w 0x341c46f882b0f26 0xa437a81eb10da 0x124435380d506de 0xeac28f8d911d3a) (w 0x3b5c3d24029898a 0x188a02bc96111be 0x36fa048c36904c6 0x34140488d070dc2)) (q (w 0x7bc1b4863d1dea 0x1af42de83ab11ae 0x13143f686430cc6 0x257476b89448123) (w 0x15c11882d10122 0xeac6828e9d091e 0x198c16b8c3d0052 0x2461678079098a))))) (q (q (q (q (w 0x15e68283ab00ad 0xdc413585bf1429 0x25143b082f50076 0x5ae5fe80d5197e) (w 0x150436281e91af9 0x12b40b58c7b0b36 0x3a7433182630caa 0x5ae118809b0756)) (q (w 0x16f47618e5b0d89 0x34dc1ec83c30026 0x32fc683882f00be 0x190c1d58ef50cc6) (w 0x13143f684690c8e 0x123c02b816b032f 0x190c6828d910ce2 0x13143f684690c8e))) (q (q (w 0xb3c04886e70052 0xa616b8c3d00f2 0x39ac40e86f516fd 0xa445f8d9105ae) (w 0xf0c6e440578922 0x119c1d28d371cf6 0x1fdc6728abf112a 0x1e8c05d883880f3)) (q (w 0x1e404d80b50f42 0x1624465805710d6 0x22fc6c882d7103a 0x22fa02bc4910052) (w 0x1e624880290242 0x65c46f8ae10f41 0x21ac11884c50756 0x207446c805700f2)))) (q (q (q (w 0x124416b8029117e 0x3604281808a8053 0x3b7a02bc49110ce 0x2a4c06c8325111e) (w 0x1efc58284f1109e 0x20d41658c27021a 0x15c4628867000a 0x348c54940798922)) (q (w 0x24c458284f1109e 0x1e40f580d91dbe 0x219c00288350596 0x1b42488057118a) (w 0x59c10b8c9680f3 0x9341478291064a 0x22e3f7807d109e 0x7f40bb814314d5))) (q (q (w 0x164c549833d0776 0x13c458289c514c2 0x146432886710b96 0x1f4743808a8123) (w 0x65433880911192 0x106446288bd1182 0x14c21683d88117 0x11d476f81830786)) (q (w 0x22c154884f199e 0xb2c331810d0f7e 0x133c0368005106a 0x24aa045c4910422) (w 0x106404581eb0122 0x15c46280790422 0x22f44338005106a 0x65424888c11292)))))) (q (q (q (q (q (w 0x2e4a02bc0d50052 0x21e44e3842f123a 0x201c4908b11197e 0x4843ee858708aa) (w 0x12446c084c50cc6 0x22e02b802900f3 0x19c412880911259 0x21a4438886d032a)) (q (w 0x340a048c12110ea 0x2504183864b073e 0x146404889171056 0x48443484350ca2) (w 0x131406a8029032a 0x15e0458b2d00ae 0x3894108815315e1 0x161c0368e571c4e))) (q (q (w 0xb2405d8dd70472 0x2f3c6a4408b8fde 0x121c6bb8d6517f2 0x9340b9817516de) (w 0xcc44f98c19160a 0x3b7a048c2b31182 0x161c65f80d9144e 0x3620b5c2c300da)) (q (w 0x84422383e108ea 0x213c161816b02eb 0x161c03688350122 0x22f41b481c90116) (w 0x2d54712408b8922 0xb245b08dd7073e 0x1fbc04888350176 0x124475b85190ca2)))) (q (q (q (w 0x34340b5409180da 0x24442782c302ea 0x22f4045858700da 0x1c1c0a5408b8922) (w 0xbd466589b7013a 0x23047708aff0f3a 0xdca048c2ad118a 0x2ecc655416b85ea)) (q (w 0x2d841cf8529026e 0x2440668c4682eb 0x19c41568491049a 0x6f605d8bcc8333) (w 0x1b40458199106a 0x31c62341998922 0xc9c6e187250e0e 0x26dc04e8373018f))) (q (q (w 0x41c3ce82f51996 0x9346b28a710f7e 0x19c415684911182 0x2ec164817483d3) (w 0x36d40cc81e9106a 0x231445e85190ca2 0x3432045c4910116 0x3b7c06c41758586)) (q (w 0xb0c036888f0333 0x5ac60f879c83d3 0x20d415981e9064a 0x22c42782c302ea) (w 0xa4248894900da 0x1f32045c0d500ae 0xcc41978175821e 0x47c58f878483d3))))) (q (q (q (q (w 0x2fd450c421791da 0x2fd43b342cf8de2 0x1d9c50c42d18de2 0xcc41978bf50f5a) (w 0xb3a16bc6f106d2 0xf2400882cf85a2 0x1bc40148bf51622 0xc1e773837285a3)) (q (w 0xb441838d991699 0x198c378810f05ae 0x13141b480290922 0x243458142d1855a) (w 0xab40f48216860f 0xab4248830683d3 0x121454942178662 0xcc45eb8307938a))) (q (q (w 0x1dec17282e08723 0xb24325811f0502 0x20dc46880bb1282 0x7a419882170722) (w 0x198c24782d1086a 0x131402b83690052 0x1a0c77f42178116 0x1f6440486991876)) (q (w 0x1bc43318bf5059e 0x248462d8b1085a3 0x4443c8b9285c3 0x2c4417089c70786) (w 0x198c2c384551242 0xa41c8c6f1098a 0xda401482d10d92 0xb4610b808b00ae)))) (q (q (q (w 0x100665f8b6d1129 0xacc0b581170f51 0x250431e8a3c880b 0x1314331884312ba) (w 0x1002207c2c31012 0x103c2028325111e 0x123c21a880910ba 0x131402b83690052)) (q (w 0x100616882170116 0x29ac0bb81d518f5 0x29842c983bb177e 0x21542e589c504a2) (w 0x1464328867110b2 0x43c6cf87b88777 0x32fc1dd82c3111e 0xcac19a833700da))) (q (q (w 0xeee2628195064a 0x305c63082b302d5 0xc1e1dd848f060e 0x1e7c3bd8e0b106d) (w 0x36408b811f0176 0x234442882c300da 0x85c1688401060e 0x22c06a80570052)) (q (w 0xe4457c82e080af 0x2cb437888071242 0xa404584c500ae 0x111c228800c80af) (w 0x85e2c28b888117 0x31ea02bc02900ae 0x77611682f303ba 0x15c24885ef117d))))))) (q (q (q (q (q (q (w 0x926373824885a3 0x22fc01488dd059e 0xda402b87f70922 0x45c3d042e185a2) (w 0xc1c65387c2860f 0xb8416882b3021e 0xb4602b8491117e 0x1b416881bd1071)) (q (w 0xa410b80570052 0x3b7c64788128053 0x15c0c6878880af 0x3bac787884f0582) (w 0x198c730813f197e 0x22f4460887f0052 0x44408a879d1032 0x192c4a041bd8922))) (q (q (w 0x6f441a83130d8e 0x3bb20dec4910cc6 0x2b1c6ab80f101fe 0x9c0d18167007e) (w 0x4743bc823313f2 0x2c1442782c10d0a 0x230443f802909e2 0x398448f813f0922)) (q (w 0x44437988c51032 0x32c42340278922 0x384412582af123e 0x9c41a80bb0d8e) (w 0x4543ce81bd0d72 0x22f433886630d4e 0x7ac08884911032 0x9e24888670222)))) (q (q (q (w 0x333a01fc3491455 0xb2c00280611dbe 0x9c24888670052 0x3c617a8d76804f) (w 0x4fc126826914e2 0x3fe24888bd0ca2 0x192c1cf8bed0509 0x1b144a084790b36)) (q (w 0x26b20d1c0bb0cc6 0x68c10885eb09fe 0x20d461a87bf169e 0x22f4328855701fe) (w 0x8c401486810d32 0x9c08888c91aea 0xbba07fc4911032 0x6a20dec8bd1182))) (q (q (w 0x6f43df835f01e2 0x3c64278231117a 0x95c15e8b4f0501 0x213c07888350176) (w 0x155c2a2866301fe 0x35d411880290d02 0x206401381111192 0x42c3bc40f18922)) (q (w 0x1e7207fc377045e 0x1efa0d4c7bf020e 0x20641988d9901fe 0x9c07884910aae) (w 0xe7c2238d0e81ff 0x22f4775888d0422 0x4a0dec57b1032 0x119c1cd83a5195e))))) (q (q (q (q (w 0x3ac446f8cbf0c8e 0xbd43ce84d31482 0x155c3f78835037a 0x44407886c90df2) (w 0x213c342802706d2 0x2564014849101fe 0x198c07f884f0d0a 0x1b2424887ef0052)) (q (w 0x2f2c14740f181e2 0x24478280cd0422 0x1a041b4887f0392 0x19c4770824d1192) (w 0xa42488027106a 0x33471e409181e2 0x52c10c87070366 0x1b40488d7515c2))) (q (q (w 0x3c4460887f0afe 0x27466580291192 0x9341348137136e 0x194401382f50ce2) (w 0x2462488835117a 0x204c12580650b2d 0x2b844478d190432 0x614700816b064a)) (q (w 0xbd4048884f0586 0x22f432880f1004e 0x24624888350052 0x9c1268a711339) (w 0x1244048879d106a 0x3b6465f881281ff 0x213c2f68e011aea 0x2443ce84d301fe)))) (q (q (q (w 0x124407880271192 0xbd462c40918052 0xf741e0821081ff 0x18470b8bdd197e) (w 0x1fbc1618e011a4e 0x6a2030c06d0afe 0x1844278d9901fe 0x9c01488350122)) (q (w 0x3c46c9849101e2 0x213c4ba883480c3 0x3c403082ad0566 0x9e0148491004e) (w 0x354430586071d55 0x61c20483df0a0a 0x84465f8057078a 0x157c331835900da))) (q (q (w 0x12440138e671a3e 0x3c3c6bb40278052 0x26c58081eb160a 0x12441268939168e) (w 0x20ac09f886d01aa 0x15e013812110d2 0x3b72030cd8514a1 0x2afc44a864708ce)) (q (w 0xc94132409199ca 0x93c0c682a10b42 0x3ae4133875d0496 0x24404d80a91aae) (w 0x1a140308875197e 0x20ac09f8057108a 0x203c3ee886d10d2 0x12446f8812106de)))))) (q (q (q (q (q (w 0x364401480d5098a 0x15e59c8671004e 0xda46c88361167d 0x3ad2030c6e70d92) (w 0x26c05a8df906ca 0x166c0308b01021e 0x198c69586e71a76 0x1866c884c50a8a)) (q (w 0x37ec1178c3509e9 0x47c4038df90e86 0x1bc44908117021e 0x2ce46c88057098a) (w 0x29c45814091804e 0x3c66c88843049a 0x2c0c0a5c10f0f61 0x24407881a99b32))) (q (q (w 0x3644014849100c2 0x37f2030c057004e 0x15c0138d910d6a 0x26bc67f409180c2) (w 0x3a0c580847301a6 0x198c34c86e715a2 0x3b5c6fa40f1898a 0x2d43d187a8837b)) (q (w 0x210c42e81bd0136 0x3c46c8882711aa 0x223439d888881e3 0x339455f8643073e) (w 0x10da0dec4c50cc6 0x20340e4c18d00be 0x21420f5cd310e92 0x6f45f2874d0392)))) (q (q (q (w 0x11a423383a503d6 0x339455f863d0c8e 0x6f62628cbf1b22 0x2c3c3c6803b1715) (w 0x35440f881b1046 0x2c0a0e4c0b50136 0x7ae6ab8627155e 0xbd472a833506e1)) (q (w 0x1d3475e82310076 0x72425681eb11a2 0x6f404d80a9016a 0x24407880d50922) (w 0x364402b8cbf00c2 0x9c2628b390ce2 0x277c0a541bd8052 0x6f4405883f0462))) (q (q (w 0x15c030809101e2 0x15e01380291b22 0x20ac43a8b051259 0x4841248d5f108a) (w 0x15c013802900f2 0x92455382ce80c3 0x1e601380290d92 0x141c1b9869b12dd)) (q (w 0x43c588842f05ae 0x131433186f11242 0x15fc03c82ad004e 0x7a2048c3690052) (w 0x15fc03c80910352 0x9c0148491055a 0x246030836900ae 0x2e4c36081cd0641))))) (q (q (q (q (w 0x10bc28389c70d36 0x43c08b84551622 0x131433186f11242 0x6a66af885c81e3) (w 0x191c31e857f0f9d 0x22540e387e2837b 0x15fc6728469037a 0x3c0c01d87c6838f)) (q (w 0x216442a88510fc6 0x357c4148ee506d2 0x71c04d80a9016a 0x32fc03c80f10352) (w 0x1841b480910afe 0x19c459c80d500ae 0x15e01384c50052 0xe9444a818b1719))) (q (q (w 0x21a432881a313ce 0x2ec55f80290fba 0x200c23386470c7a 0x15c26289410c86) (w 0x324c68a4061804e 0x13143788921195e 0xa12048cabf074a 0x279a0c5c6c516ae)) (q (w 0x1f420d1c89515d6 0xb940d1880116d2 0x1841d280910316 0x190c325864708ce) (w 0x2ec4a08abf0c7a 0x15c26280290cc6 0x27fa030c0271b22 0xb246ef409189e2)))) (q (q (q (w 0x198c67281bd112a 0x393c77f418b8176 0x6f41d288950262 0x2afc31e86430c8e) (w 0x68e2bf866319ca 0xa402b818b00c1 0xe645694057804e 0x21f444a80a901a2)) (q (w 0x131465f8e6318da 0x48403c80f080c3 0x9c02b80610abe 0x32f475340798052) (w 0x357c1598b29049a 0x2c9c09082491a7e 0x68c04d80b500f2 0x15c0148b3900c2))) (q (q (w 0x62c0304079804e 0xa4013805700f2 0x15e04780a2804f 0x1860ae83b30a81) (w 0x1e62e686b70221 0x198c1d585391d5a 0xa42bb81570a36 0x65c03c408f804e)) (q (w 0x146c33183ab0a72 0x9c014857702ae 0x132a013c08f04c6 0xb9c1344029934a) (w 0x1c7c38d81450e42 0x3346b2865d02f2 0x9344f88b6f051e 0x28140e84079854a))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c3508c090aa6 0x177c62b8d8b0c82 0x712047c34f0dda 0x29f443640a380ce) (w 0xcdc31040d19076 0x14e42d984d681e3 0x330c23c864708ce 0x8c440641118756)) (q (w 0x62e271850a82f3 0xb4a0cbc1691b41 0x2b7c23b40dd81ba 0x294c46941a388f2) (w 0x17fa0d4c8c71152 0x63a0dec59d0ade 0x71e2aa855300a2 0x1a6c22a87ed1d05))) (q (q (w 0x72633184670976 0x156c0f4cd9106f1 0xb9416c80e90642 0x18bc3608e831a82) (w 0x35c1ee41eb86d2 0x14c42978aa10792 0x1934190851b0a5a 0x1b0435e8e831a82)) (q (w 0x84634d83e907de 0x123c3328ae11065 0x96c0078210842f 0xb64190809301d2) (w 0x1a6c1f486c11a82 0xfa40f582170946 0x1e6c1b484bb0d36 0x24e22a848f022e)))) (q (q (q (w 0x20cc45d82b313bd 0x123c16a830b16be 0x7a64d181e881d3 0x350417280e90642) (w 0x18f431a86c11d06 0x22dc11a8093094a 0xda408b87eb0f7a 0x123c087869b07d2)) (q (w 0x265425d851508aa 0x145422b8777091e 0x2192049c48f0976 0x20c2074c863004e) (w 0x8d40f4879915c2 0x3a0c17281171326 0x1dd4284869b0d82 0x115c0e488a70fce))) (q (q (w 0x24c25d851508aa 0x1e64705899283d3 0x229c3ba8509022e 0x7240f4845512b6) (w 0x24c25d851508ae 0x72615f898a8127 0x7a63e688f110b9 0x20c40f5c48f1065)) (q (w 0x9c24787568423 0x2c00887eb042f 0x19b445d4249802a 0x205c2b888ae849f) (w 0xb3e6b68c8684cb 0xb462e582331251 0xb4e358861d0d65 0x34e2071c4c101c5))))) (q (q (q (q (w 0x1db216bc2fb05d6 0x192c67342d980d6 0x12a41f142e18c6e 0xc1e1ba876885df) (w 0x3a21acc4930ead 0x1d442d7435f9586 0x10fc5b243618e56 0xbf44a8828086cb)) (q (w 0x352a1c8c26305ca 0x6fc0c4878b042a 0xeee12e8c228767 0xf8e34986911afd) (w 0x6d451080651c2d 0xfa670082c3030a 0x100624780271139 0x26c3238d6f04cd))) (q (q (w 0x129c2cd8d051912 0xeac33386af0d5a 0x20cc0138210880b 0xc7c0ec819a8813) (w 0xbdc1b8440f8276 0x10d62d88c82885b 0x1f544a8866b0509 0x4cc17282f705fa)) (q (w 0x540058757025e 0x32ac3ea44378022 0x4bc09982a30566 0x3d619880f4887f) (w 0x20043a482310379 0x15dc2bd857f0e9a 0x11d6008800b002a 0x8c421d8cbb0fa1)))) (q (q (q (w 0x2f6c2ff85fd073e 0x101c71844858b3a 0x2c8c19583350d5a 0x2a9c4a5868f1222) (w 0x3b043a684850f2e 0x1fac2478757086e 0x44005801508ea 0x193c3fd87e1025e)) (q (w 0x86454887e288eb 0x1b44d081b30586 0x15c455387d1090b 0x10dc760874d1d52) (w 0x4400580150eae 0x11d42af8131025e 0x252c19887e28947 0x1f4455389a10586))) (q (q (w 0x5428f85711d52 0x12962af80110016 0xc941988db90fc5 0x440058133002a) (w 0x26842ab44ad8262 0x10b441744cb8546 0x26840d982c90432 0x544a58b5d00da)) (q (w 0x4c409780110016 0x11d42af84cb094a 0x123c251442d8fee 0x2c00a875d0fd6) (w 0x1f7a23ac7f70022 0x11d4251c805042e 0x4400580150b92 0x17642d3873c88eb)))))) (q (q (q (q (q (w 0x1d341b886ad14f6 0x10dc27684e71d82 0x4bc2478a870eae 0x10b432787fb0fc2) (w 0x201434787f7095a 0x2c00a8011042e 0x12963f582ad085b 0x1fdc2bf85570859)) (q (w 0x1a1425287e2885b 0x2c00a842d0aaa 0x1fac09a81310022 0x129c169442d8fee) (w 0x1f543e984a588f2 0x1d5c21b82b10b3a 0x123c3a688010e92 0x15dc2bd857f079a))) (q (q (w 0x1d8434085550aba 0x1fac10b8805085a 0x4d409887f708ea 0x4400580150eba) (w 0x1f442c387968563 0x10143a6813f14f6 0x20bc13582670c4e 0x2c00a809b0176)) (q (w 0x12a43f7442d8022 0x152c55b87d71aa6 0x18f4321816f1dfe 0x19ac63c89410fc6) (w 0x1d240a0813f0faa 0x29ec29487970b0e 0x1d341cf83a50a32 0x101c2538d0508f2)))) (q (q (q (w 0x2c00a86ad0d5e 0x11d62af87fb0022 0x1f8c53881070f59 0x19ac14282bd0646) (w 0x4bc09981c11956 0x4410b875d039a 0xb4a0e0c00b002a 0x20042ce8c5318ba)) (q (w 0x1d345a387d10b0e 0x189c0e0882f1102 0x1d5c21b842d08ea 0x19bc097855f091e) (w 0x85c402864f0562 0x4400580150eba 0x7045a3882e839b 0x129c3a486af0c4e))) (q (q (w 0x10dc71c847900da 0x4bc4eb874d08de 0xac43ae8545026a 0x4410b88050c9e) (w 0x6ca23ac00b002a 0x2d1c3e8806d139e 0x10dc09881c1105e 0x85c402875d08de)) (q (w 0x4d409789d70e9a 0x706008800b002a 0x1f443f182c31341 0x2c00a813f049a) (w 0xbbc3f744ad8022 0x2b3c12a87d70e12 0x1f8c77f8d950282 0xaf431e86430e92))))) (q (q (q (q (w 0x32ac33589410592 0x1abc25384ad0faa 0x169c3cb81c10c4e 0xe945e285290b3a) (w 0x3a9428c8475073e 0x11bc4eb84370e9a 0x1f8409a812f0266 0x193c15885450ff6)) (q (w 0x543ae8217100a 0x2b540e680110016 0x9ac25682668383 0x1f4c4eb882f0e9a) (w 0x26c2478757086e 0x4d409781cd0382 0x1d7410b88050c9e 0x706008800b002a))) (q (q (w 0x1f520e6c43f15a9 0x2f9c3f1825598f2 0x1e5c2c38749114a 0x11e43a6839f14f6) (w 0x244421684a71102 0x157c2478757086e 0x1a3c0e6864f025e 0x540088217100a)) (q (w 0x6b412a42ef8016 0x1d244528d950fc6 0x1ab448884070e9a 0x1a3c32785451d4a) (w 0x85c402846f086e 0x121400580150022 0x4bc23789d7086e 0x85c40281350262)))) (q (q (q (w 0x73400580150022 0x7044048ad505de 0x44158875d039a 0x1292098c00b002a) (w 0x259209ac39f0a46 0x4c43ef41ad8842 0x2e008800b002a 0x1fac24881210fdd)) (q (w 0x2a12098c00b0023 0x123c3ef41c185ca 0xc4c3328b48839b 0xcec04342558faa) (w 0x152462185468563 0xcee7308aee85df 0x11e2216c4a91859 0xb1c6554437898e))) (q (q (w 0x17d2099c12f0266 0x10fe2ac85530426 0x2cf223ac68f1469 0x286c20244858ad2) (w 0x26c05880190602 0x10163ab865b1986 0x3ae45a9809b14fd 0x10143a6859d027e)) (q (w 0xe5c2b9848f0eae 0xf9c1f68c0f0736 0x1016024813107e6 0x303c20282170ebd) (w 0x4c41f983e707da 0x10142488d50880b 0xf9c1f683f3181e 0x85c4f244058262))))))) (q (q (q (q (q (q (w 0x12961ce86670b0a 0x50c34884b70e19 0x369c53d82d30bfa 0xc042ce865d1922) (w 0x10ec2bf87fd095b 0x237c1ec83dd0032 0x198c3af856d00da 0x17e4252874d08ee)) (q (w 0xe6c1cc8397071a 0xf9c1f683f3181e 0x129620287490262 0x131c00c830105a5) (w 0x4545c644cb894e 0x167426584d7189e 0x199c331874d0ebe 0x4c41f383ed07e6))) (q (q (w 0x135a265c4a5094e 0xfcc6078217016a 0x129409883e707da 0x1614256874c842f) (w 0xf641ee843b0abe 0x131c3af801900da 0xe3423e821719aa 0x1d241cd8399072e)) (q (w 0x4c426584a5080a 0x15fc03683dc842f 0xe641cb82170ffa 0x85e20287490262) (w 0x85c0e6c1cd0ead 0x123c54b8756842f 0xfcc607839b072e 0x20bc09883e707da)))) (q (q (q (w 0x17142a04217842e 0xc0c5198964871b 0x101625b84af05e2 0xb0c31b862f12cd) (w 0x6fc1a88322894b 0x60c0d7432385aa 0x1b9c04944ad8576 0x57c01583da8127)) (q (w 0x279429c81ed081a 0xf6e6e183768057 0x29ea265c0b908f9 0x1a3c4fe841d080a) (w 0x12d447444058b3a 0x1bac6f744b59136 0x12d445b88f91622 0x18c40be83190f36))) (q (q (w 0x9f414188b91c42 0xb8c0a980650376 0x95c15187eb0012 0x25d452b88af0d06) (w 0xab442682b31066 0x2dc3ef42e38aae 0x2dc17144b5814e 0x217a05bc2b31066)) (q (w 0x23e405d866b14ae 0xacc41982570546 0xb8e2ab82ad109a 0x55413c827710bd) (w 0x9e605d8c7c84ef 0x138e4578a8b1b9d 0x22e436285130d7d 0x8d464883eb0b36))))) (q (q (q (q (w 0xa7431c84e3116e 0x9ec3bb87df0306 0x9dc666811f014e 0x22bc4ba88b10a32) (w 0xa8c09b815502a6 0xacc41982570aae 0x22ec17182ad109a 0x12d213bc68b0d12)) (q (w 0x95c13f827d094a 0x25cc52d84ac84f7 0x47c05387df111e 0x1b408782a3199a) (w 0x6ec53188b8895b 0x1e6c13d82e5095a 0x9dc655889b022e 0x155c15183690d12))) (q (q (w 0x2134159883304ae 0x6ee45d82e3055a 0x2dc3ef80a71999 0x213441981bb1186) (w 0xa8c2ab82ad0566 0x17403287de816f 0x14640d38bba8377 0x9ee51b8b4684ef)) (q (w 0x3a32171c0371d65 0x102c22e44ad8462 0x139e32d8cc689c7 0x13d626884c10019) (w 0xb8c26184b90019 0x148e28d8af28a07 0xb4a294c7550bb5 0x3332296c3030b4a)))) (q (q (q (w 0x223c6e78bdd0152 0xdcc11a832511da 0x1e1442e82c306f2 0x7a2297c8ab023e) (w 0xa2401388ef05fa 0x1244464852f021e 0x22ec01388ef05fa 0x47c3c241e99156)) (q (w 0x14be4138379045e 0x14bc298c4911191 0x7a401388ef05fa 0x23220f4c8ab1176) (w 0x1ea445d8491022e 0x257466641e983d2 0x7a415185570566 0x7a645d8531068e))) (q (q (w 0xde21a3c5311175 0xbf41ba452f85fa 0x132e1d684ca8a63 0x11ea2a8c4911175) (w 0x2d421b455d8982 0x11a4057847a886f 0x1cb41e445938cd6 0xdca2cbc00900ce)) (q (w 0x2f0a2d7c331054a 0x16ec72045bf8dd6 0xf941f784d68b87 0xec61d88cec8b9b) (w 0x32422ecc369131d 0x19442d08c7b03aa 0xeee1dd838a8bdb 0x182e11d8ad71ce9)))))) (q (q (q (q (q (w 0x20d2311c52f0f1d 0x16cc06d46898922 0xf4e1e9847881b7 0x102c25c84451b7d) (w 0x1a2e41986890422 0x20ca350cb2f1641 0xcc460d46b18922 0x1db42ce877e8d6b)) (q (w 0x10ec3f68457106e 0x2d9a22bc5670d16 0x102442046b78a32 0x1bd6220850a8dc3) (w 0x2f4a384cbb9188d 0x1b0238dc6f315ae 0x3c2302c6c50c0a 0x1bcc30540f189ca))) (q (q (w 0x1c7e0338c728c17 0x1c61d48071082d 0x135a1d4c21913bd 0x41c3c7472d822a) (w 0x1d0e2618dbe8e77 0x3b65498aa501d9 0x30ea3a4c64f1091 0x12e43a1474f8dca)) (q (w 0x1d461988ce88e87 0x17fa2fac2150be9 0xf144c347558ac2 0x191414c476780be) (w 0x3b123b4c6830dc6 0x300a0f2c2d503ca 0x105a3b7c6330c5e 0x19c412740318062)))) (q (q (q (w 0x10b632b842c849f 0x23aa010c0210745 0xca4382477f8352 0x9c43b47898666) (w 0xf144f147a39126 0x32bc6e347ad8d0a 0x11fc20985c50936 0x2bc51d853902b2)) (q (w 0x1a141d58ec108d2 0x1eb461c875f0cd2 0x2ab445447c78a36 0x1f1e2bb87c70f9f) (w 0x15523e8c46b13b1 0xa0414a83570bea 0x1f6612b8685012e 0x62409482150541))) (q (q (w 0x2a243ec41298d0a 0xa8421882d5002e 0x95c28d868515e6 0x190c0e180150cd2) (w 0x856235809508d2 0x95c16a82950501 0x17146578016852b 0xb5629f853b0822)) (q (w 0x25c546830b04e6 0x70c334851b0d0a 0x25e23584690c86 0x25c14a82150aa9) (w 0x19a428d8685012a 0x2a3413a82d4812f 0x1a7435182dd0e16 0x70c04b864d05be))))) (q (q (q (q (w 0x19a412b851b0d0a 0xfbc65886a4812f 0x218c17e87988387 0x1ab43558e23042b) (w 0x10fc1e585150c9e 0x126c250869f0dee 0x193434681c3002e 0x2ac05780950f8e)) (q (w 0x7bc2da828516e2 0x14fc29d84110b36 0x6240e8815905b6 0x19a412b851b0d0a) (w 0x17d2055c097002a 0x9d436b853b0b6a 0xa8414e864d03a2 0x19a412b80950252))) (q (q (w 0x2bcc2188097002a 0x1a1428d80ab0aaa 0x14ec0f78284812b 0x742055c66902b2) (w 0x25c04a80ab0252 0x5612b851b002a 0x540e6851b0f59 0x25e247889c812b)) (q (w 0x22ec057c48f1155 0x146c61c80948387 0x9ce3348c80812b 0x9d629f8a31072d) (w 0x154c0c6839902ba 0x54334851b0aaa 0xa5634280950262 0x57416ac2170f2d)))) (q (q (q (w 0x14fa13ac66904ea 0x19340ac80ab08e6 0xa8453686d706ae 0x9d40c68af30252) (w 0x5433482570a36 0xa5434280950262 0x14e430383d68157 0x1eb461c83ab0732)) (q (w 0x25409882950156 0x5600a86690a36 0x25612b82bd0539 0x1b12055c48f116d) (w 0x5645b84129899e 0x9d63348e05143e 0xa5612b82bd1555 0x15d414a846d05a9))) (q (q (w 0x2ae413a4015802a 0xae40988685151a 0x288c58489f4852b 0x1a1415e82db84ae) (w 0xa5614a81310cd2 0x5614a80a70029 0x334214ac19d15b9 0xb760c68685078e)) (q (w 0x17ec212849513b5 0xdc44af86cd03f6 0x101c3538b9f0cda 0xbdc488868f14fa) (w 0x39c04c42df8c9e 0xe5c69884690152 0xfb21e3c3ad074a 0x34c21e5c0a90172)))))))) (q (q (q (q (q (w 0x206221fc4b90986 0x11e421f846b8922 0xe5c12f83c688e7 0x2c3c3d78473075a) (w 0xbf476a8378878f 0x23cc4c0810b08e7 0x205c01388250f5e 0x12864fb849b9046)) (q (w 0x167440582f717b5 0xeac40d8c6d18f2 0x206a29dc823073e 0x10ec2af85771842) (w 0x3b5429d83d907ba 0x21f4235453b9046 0xf1402d805f0a76 0x205c01388250012))) (q (q (w 0x205440b84a1078e 0x12861b4800b0f5e 0x6dc29dc25d1309 0xb0c0368ca9052e) (w 0x155a1f4c57f07d2 0x29bc4ac45b5832a 0x40c14b45f58cd6 0xa6a081c18d0ece)) (q (w 0x2a412f80990202 0xbdc183410188d2 0xf9c2fa8dbf0216 0x1a143dc83ed07e6) (w 0x2fcc3d846078146 0x97c14d8101064a 0x26c50141018e8a 0x36412582570f62)))) (q (q (q (w 0x181c02f8aab0206 0x654342864f0202 0x1f242bd8c328203 0xde411782310eca) (w 0x19243d64103878a 0x674192857b0542 0x634342837906e6 0x1ec202dc10300b6)) (q (w 0x40e17e82f70e76 0x15ec1ee405b80b6 0x6761cc839705aa 0x30240418dad0209) (w 0x126424e847d0c66 0x15ec1f0808b08ce 0x2e408583ad0b6a 0x42c2da8a4d197e))) (q (q (w 0x32fc08785cd0107 0x181e07e81030d4e 0x19361d2845107c1 0x29342bd8caf002e) (w 0x39c0878bf10c66 0x2a412f80990216 0x1a9c303819d08d2 0x1a142da80fd0206)) (q (w 0x40406b83690016 0x17d407e800f147e 0xda400586850b6a 0x20c1e083dc81af) (w 0x15ec18383ad00ce 0x16c08180d7149a 0x1a142da80fd0bea 0x16e08583690016))))) (q (q (q (w 0x19c53a81070221 0x7b44f2815f0172 0xeac0d185390826 0x199c28d85771d82) (w 0x35e0c283e88107 0x2fc437584a718ed 0x18cc3238a0b08f6 0x178422380ef0af6)) (q (w 0xf941f7849b195e 0xbdc1e38b0f1302 0x202c40b818d0cb6 0x16c06b84a10106) (w 0x1a9c23786850bea 0x16e1b4800b01fa 0x1cf2041c62713a5 0x2a0c3568e19080e))) (w 0x1254347866d0c9e 0x1094327868f0d5e 0x73c94b150e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144294180105450492389471091393669242175492),(2,1008923427472842921),(3,1805979735667294212),(5,1573027),(6,119860593524869),(8,1581219),(9,119860593524871),(10,127008962437301),(11,119860593524883),(12,702641815212294172),(14,3837174991453258162181),(16,1459212463857246217),(19,16980287575),(20,1416257952659979366083489745467263343189590047),(21,343045172178530189379176481680781819052197),(22,127557309087877),(24,40546241087151246336802813209816236200),(26,125359158239381),(31,9224241334949502181530),(36,15099961385),(38,127557309071495),(43,3099179117818564100100),(45,8523355129390428037185),(48,73753182891143744342892677),(49,9408668240540165546146),(56,8707854109071897763973),(60,1315888263386586928308278557191955302624641064),(61,5476443726140886604736308961148934),(62,9445881522746383933623),(63,1153061708313116883),(64,8781650092015765151889),(65,4686026973214279131174),(67,572022031244574779),(69,132505782591621),(71,631423777865825845540898136226),(72,4686022498753790271519),(73,1148557008301703387),(74,135252212621478),(75,123159530176599),(81,14295695493),(85,16107044949),(87,139652204838999),(88,86321663098964),(91,5771894841),(98,631425893596686128687860695199),(99,88307766517937954893491978486943696528852559486664708),(104,7084360440965059412075),(106,67),(107,127005875314850),(109,9003096602489420095684),(110,36874525164759746403885085),(113,1148538315798208669),(114,8080619758073603588243),(115,21104030011616605038728964089338888248),(116,139101106503744),(117,119859720708242),(118,55617339782623201795563614),(120,572017632325672991),(122,4685968426419123314710),(127,4685765759488022192157),(146,9002961468658854166676),(147,56631627399206),(148,76473782561670215822319804),(149,1148557009173881015),(150,4612194982366664163364),(152,163),(153,117110941851811),(154,64380760693730304969900069),(163,10773132750418941878276),(164,1008928926910234782),(165,123707138146334),(171,1044962122512638121),(175,810742502202318980),(176,1026915284316102788),(177,1026919682362613892),(178,1026919682631049348),(181,292768064398073885),(186,139653077254174),(187,262460819745340580137078677510),(188,6715371509694444519473),(189,5963285945831437142467741565132836),(197,436899746759172127),(199,819750800968704134),(200,1035923583082487942),(201,1035927981531652230),(203,2150098843603716459575852614696964),(204,8265100712906706698336),(209,604184865318402917431044898984),(210,131948576833616),(211,4353900032388126728239),(212,76171218578922891765350484),(213,311994441502579288907440308268),(214,2150170653798176453410861072367660),(221,92918531563606),(222,4612194985665198686249),(224,121508719485053),(225,17047388286),(226,117110337503365),(227,609138438975003871658447847592),(228,869299193969500329),(229,19608465858292478390265315173784240169),(230,116558031536260),(231,160627567726430197933219007417690433306628),(232,102266259734690),(237,4280113054993776877613),(238,2576153255908831078222301525065773),(239,4169459613796068098093),(242,105016045478050),(244,139649050722388),(245,12080291892),(255,292764765124894749),(257,4353683833214512521231),(264,14228553780),(266,7822284264151601283133),(267,80273342496881),(275,4612208468423514431524),(291,311994743918519647700338982956),(292,2072739),(295,2080887),(296,35667481111223211886567503),(298,1139516820946182196),(306,125355600715862),(307,270246767524872212),(311,633902075796053850299794063534),(312,756686656652083240),(313,8892375604550803300525),(314,69218124476438118428688546),(315,35667149065325183559467055),(316,959370087072440498),(317,309520072396770560015002411049),(318,846777897163456660),(323,1107989974287311029),(325,279253966913847318),(329,531454996156563478),(330,1080969473349263401),(331,104465954168998),(335,572025878461734974),(344,572022031244550199),(354,9335151485721131688099),(359,119860996194508),(360,4685981958110336851985),(361,68726725247036),(362,131951194325124),(363,21104029996757999467943174895263260718),(364,98965240840208),(365,609140250887782074883392159892),(366,9408879933364500881543),(367,314474552673782611336531214389),(368,117111747141780),(369,120960574595205),(375,807172572984498698003656917070),(390,77078356138405333248000157),(396,6789217066326187851933),(399,4280131070491999150116),(401,9408974489714014150812),(413,50779496618795139982598185),(414,572022030170808351),(419,17047486590),(421,1148524020670759074),(426,860288145685758111),(427,1148522920622260386),(428,954843394345042017),(430,77380661434325732129390767),(431,16980115520),(432,307042076882518952194490089516),(433,864796144030818462),(434,4169459613798752854093),(439,131956495745088),(442,292766964886347793),(452,141300197392520),(454,5111771407403391015998046680219812),(456,604170356437490911234453151805),(457,1491011),(458,797172872333721656),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,1459212463857246212),(468,797206957395476511),(472,1031448024021835924),(473,1044962119492493487),(474,563013732344225877),(477,5192893603971444587754762314080418),(478,1468220762757849094),(479,1468229558850871302),(484,126457663250566),(485,959380530956247174),(489,990909030036832393),(493,122105418783585938866307116),(497,37783470270965980770877486),(499,923326993851793540),(501,4686036006804967432240),(502,932334193106534532),(504,7748456757111532191891),(505,986377388634980484),(506,6161743979463638966325),(507,65894242622850078675615876),(510,37783433390990833404936269),(512,139103254085719),(514,2576175540341064609140986591330333),(516,16980017204),(519,287233524986002377671017046054),(525,1468229559052197894),(526,38387896309805347112812623),(534,563009333828001883),(537,9445881522749001294014),(538,1139543212379906212),(539,123709353918621),(543,8302030245798761267240),(550,4685981960860659916841),(555,37388858054694326246545332785098793012),(557,17614319690372888063741565640026431525),(560,4685896363877215756310),(562,4612194982366663966756),(565,123156577312808),(566,125906363785349),(569,50780197649119733879341085),(570,572025879736918108),(572,120960574849172),(576,1130537661654278292),(578,4685981958111276490793),(587,4612109407376003186714),(593,734167012603887740),(594,134702456709255),(598,34155954726157223209517092),(602,99515802632278),(606,1013431426018943123),(613,134154714497157),(618,5192923329947888899567644306800796),(622,139648580722783),(623,17047142519),(625,8855446083207178076304),(627,4612194981816908029988),(634,995412629462950021),(636,633901773675301922483341738146),(641,1013427027972497541),(642,1071984270166769830),(646,4612235521360380043309),(648,15369674899),(654,15436906723),(657,8560329707622524969126),(660,2555860942179479882243254735912964),(662,563012082002665501),(663,562985691307704349),(664,4611978783192244264977),(669,860288146155643045),(670,132506520756388),(673,21103644531929143198848045331077283846),(679,8855513643798457016494),(680,17046683745),(683,11274821689),(685,125906229469331),(686,9002997513400737833108),(711,522476387627212836),(713,120960574726291),(714,563013732343971899),(715,8449545647744521633925),(716,270246217769000979),(725,13429734148748914294828),(726,125359425880092),(727,571992890830938165),(735,77077913376038260135559344),(737,9445818460806594298029),(738,1135039063399170220),(739,1135037413527748780),(742,1135030266232430748),(744,626467786025566774630070681732),(746,314470321470415540720478142508),(748,106114952462388),(749,13503584177088541343790),(750,13503584176538181550126),(756,9002970482455984177333),(758,572019281996062765),(759,126458937524288),(760,9445881507353221144751),(761,1080995317645164718),(763,5192925804921273132636621099106478),(770,76473782561672966346342588),(772,631425893670518123384370798754),(773,9335137994714264248482),(783,9445872508951536042172),(784,69826371108926),(785,54407417829795001549619248),(806,1085495067840979080),(809,563009332753956893),(815,3136239257296285614109),(836,123157382619188),(837,121510062096436),(848,6641530496801147641887),(856,12080390196),(858,572024230267854903),(859,563012082741321796),(865,1153060608667254972),(867,9002970480806381134002),(871,2576168108166656024956687278940204),(872,4685896368825085386774),(873,77078097884015240020369570),(874,4169450606598088368145),(879,1153061708313116862),(880,12080611380),(890,508960090515800081),(894,38387748456597691010768937),(895,1148555905367113890),(896,1787965337157812228),(897,9445602263833815408807),(898,1751958533056086060),(899,1823994134176776196),(900,292185285143130387972402593799),(901,945855437886095507),(902,279808000370424893023302664236),(903,1148557009375518910),(904,3318031),(905,508942495577874461),(908,4685981937218005426217),(909,9335137994714264223906),(910,3252519),(911,116009349562505),(912,1769972931565568044),(913,14352044320389790793794),(914,1783483730447679532),(915,14942340130748496445506),(916,1819512527466643500),(917,1842030525603495980),(918,9298167940976811278529),(919,1747442840008957956),(922,3252551),(923,3318087),(927,14610298737421724516418),(928,3318097),(929,8302030245798761365556),(932,69827377856572),(934,1026900988382969956),(935,1148557009375371469),(936,4685765759488022093841),(938,4169459615997910360112),(939,954843394345042004),(942,864771401797632064),(943,1134987379439861884),(944,1143994578694602878),(945,15099723792),(948,77077802650515278864507046),(951,1148552611329007782),(952,1139527816666603701),(953,9445872477612233072813),(959,76167344708617620161298516),(964,14352044306644888551455),(965,1040435979876753580),(970,8449437548707872800916),(977,68175560081475),(981,9445881516150992003248),(982,1044962122311065735),(987,495452590638030889),(999,16913170556),(1000,74357940935341589365407891),(1001,99515802632276),(1003,1148550411231920335),(1005,60480052568102),(1007,80273342496854),(1009,819735405523927094),(1010,56631627014151),(1012,9408979020804250853545),(1014,125908847075538),(1016,5192923322689463487415883728756756),(1018,544757996422839463842226282537),(1020,77078356160951919358484642),(1022,1035908187637710950),(1023,9445872508951535780027),(1027,1139543211977121997),(1033,1008886589873487968),(1040,127006345191605),(1047,810728206269186100),(1054,8264708851355110244382),(1067,4169450606599229218833),(1072,32644834507256671550906388),(1079,1139543212245655728),(1086,132506655137927),(1089,292763115588919313),(1090,391848905400557599),(1091,9408979023553701355727),(1092,3984965149812410720297),(1093,4686036006804967137335),(1095,104465886945415),(1096,990909030104211589),(1098,9335065928322052685958),(1099,986386185466314899),(1100,1134992872366907445),(1106,38387232159450402621153321),(1114,139100503318685),(1127,563013732344012859),(1131,9445872497405590012092),(1135,120960574849181),(1136,140200686051494),(1138,62129588150313),(1140,55617266090229096805867612),(1144,292766964886462495),(1145,11274756136),(1146,15033958464),(1147,15033876534),(1148,1835220),(1149,15033172053),(1150,1835093),(1151,572025877991710751),(1152,1031430429688086685),(1153,572025878662799391),(1154,1071984270166614182),(1156,38387748627738325342937110),(1157,531458844581601302),(1158,3210012722792375951391),(1159,9445881522748330311893),(1160,572025879938170940),(1161,1098995421160833157),(1162,117112082702469),(1163,101709120962600),(1164,4353927054535982620742),(1165,9408979022452780179644),(1167,12952797214),(1168,1153054010859307228),(1169,9408979022454189686972),(1170,1148557007965921461),(1171,9408979012007419617453),(1172,508967237945262128),(1174,123707943551006),(1175,15100018718),(1176,6442975262),(1177,1148519072331612319),(1178,9003074083391570215081),(1179,101709120978984),(1180,30240126828564),(1181,572025880072536158),(1182,1099002018432434381),(1183,9445881522748867313852),(1184,120960574963893),(1185,38387748627738325342937126),(1187,9408979022453115945148),(1188,1035953273654026336),(1189,69827377872958),(1190,4295213084),(1191,12952256540),(1192,81919253839900),(1193,1112492474403037332),(1194,574474000815771167788012716168),(1195,120960574922900),(1201,572019281995890736),(1202,262470492037476332793191841836),(1204,9002970478057333629075),(1205,77380144655278989490192553),(1206,9445872513900143747260),(1208,1148522370933645490),(1211,140200686051506),(1212,157908631861047200754963323571790759903236),(1213,1153060607123431581),(1214,101710597357608),(1215,1139527817807241364),(1217,101708449873960),(1220,76473819184913246393303202),(1222,123707138244660),(1223,98962489475124),(1224,123709285892160),(1225,116554675683392),(1226,15100198976),(1227,6443155520),(1228,4280113056093489889316),(1229,10536878144),(1231,10536878110),(1235,77380587593335931865440464),(1236,9335137994716412084412),(1237,522474188402360356),(1240,292768064196706333),(1241,1148557008301629628),(1242,1044962121102721159),(1243,32989040254996),(1244,9445872513899069612189),(1245,140200686051509),(1246,77380144857964063808397509),(1247,42374010718411283306694617917121757320),(1248,1153060608667254963),(1249,38387748713329811161628742),(1252,132504104542374),(1253,4612235521360111509533),(1254,117111746961556),(1255,97311141625912),(1256,995399429887311988),(1257,4685765759488022167590),(1258,508942496047759377),(1261,2271904730338006202848682145497134),(1263,571992890562445343),(1264,9445881522749001547998),(1266,623995533130310267332200071364),(1267,1139514621721690274),(1268,4279914871868275204132),(1269,309520072839564499570345345060),(1270,9335151507164830122189),(1271,4353710855362368151590),(1272,4353724369459785146406),(1273,571992890495377446),(1275,132506654990502),(1277,292188911736049735178127859750),(1278,69827377856604),(1280,8855464076159572877366),(1283,9445818464106941382829),(1284,508942496181977129),(1285,633901471333153050184327495884),(1286,77078245480485829578571935),(1287,4612235521361185349677),(1288,633901471333153050184327233708),(1289,4612235521359776161861),(1290,157908631861047200754963323571792169304070),(1291,9002857885867559002276),(1293,4538421492678432038932),(1294,309520072839564499570345607236),(1295,869298644079460514),(1297,9002839869819446468756),(1300,9408947493956786569375),(1302,3210026233591257939999),(1303,9445881522749001547966),(1305,38387896309805347112812591),(1308,37783211921946417150992404),(1312,139102516822173),(1313,35061984985563544215240733),(1314,7084252354570109820981),(1315,5111771392894879038909064716451988),(1316,572017632325591071),(1317,74357202903426512999678006),(1319,572025877991792671),(1321,1085493419378909320),(1322,9445818464106941358256),(1323,1031424932129874068),(1324,572024230469492830),(1326,5172588922931881048809895034667170),(1327,572019281995980887),(1328,4353927054535982620710),(1329,4686036008453026578461),(1331,73752887558569537844977832),(1332,9076694401758298259591),(1336,3210026233591258038303),(1337,1148557009375502556),(1339,59380540940324),(1340,38387933203293494263472198),(1341,563017031214735420),(1342,563017030878896181),(1344,77078319244940828349309135),(1345,69827377725500),(1347,69827377741886),(1351,16913170549),(1352,571992890830938160),(1353,572019281996005438),(1354,9076843046387410083975),(1355,117112082825397),(1356,572025879736934494),(1357,14228570166),(1358,1148557007496159389),(1359,1022420481855627428),(1361,77380661420849018577494191),(1364,131956697014313),(1365,1040432681274720391),(1367,572024228724351007),(1368,9408668240540769550498),(1369,105565330546729),(1370,9298023808193663434908),(1371,391843957598109715),(1373,4685981960860727042096),(1374,1135008823070654518),(1376,8523251547150365376687),(1378,14228652096),(1380,38387748713329811161399358),(1381,572025878662783005),(1382,633902378470018916152197423266),(1383,463926292258414633),(1384,77078356133923176916361426),(1385,1085494518890414216),(1387,1139516821281816738),(1388,140200014946470),(1389,9445881518900173586611),(1392,35737685065757),(1393,9297978754048064987190),(1394,633902378027445676620377243712),(1395,9298194926832661831741),(1396,9297978755151536250903),(1398,633901773785977887723682726069),(1399,37783101282014371540017193),(1400,8117526758669507674244),(1402,8560329705973257527465),(1403,77380144857964065217847501),(1404,1148541615004549255),(1405,9445881522747256512685),(1406,633901773896676373164203933900),(1408,77380587588826834210037908),(1410,572004985123282975),(1411,9408924972109419520162),(1412,9408668240540568223906),(1413,571992890830946335),(1414,571992890360979485),(1416,132506252263593),(1417,15302557813),(1418,100067638255673),(1419,77380661380311127124476073),(1420,122407650373614628820762655),(1422,4868228950718144921320380650922015),(1423,508942496181977105),(1424,35738154885151),(1425,69827377872990),(1426,77078356138423475190014114),(1428,1080989267109158966),(1429,1135039062794535017),(1430,131956832239721),(1431,810733703222796349),(1432,63777626210742465494925444),(1433,16913301621),(1434,563007134804615245),(1435,571987942693019695),(1437,42540427933790804778730348264128422098),(1440,1148550411634393254),(1441,2398328961401501245469),(1442,633901773084911518939671339176),(1445,4538353938684021481513),(1448,9002857885867424759941),(1449,4612172464368527310884),(1452,1080994217999442085),(1453,77078356138407532808282274),(1455,9445881522749001416894),(1457,292768064330965014),(1459,563012082607079492),(1460,508942496047759401),(1461,15099740176),(1465,1080994217999442092),(1466,77380587593326032837787810),(1467,869298094323564692),(1468,132506520920197),(1469,35667149065325183895003177),(1470,4280108551392136077348),(1472,936862535100989575),(1473,9003002017000365400221),(1474,1139527817807437981),(1475,77380661434362020106969276),(1476,9335097462869789941929),(1478,981897982156210240),(1479,631425591586592153365460287678),(1480,35666521664332205174104071),(1482,9408979023552426025150),(1483,1107991623957405877),(1484,126459138875433),(1485,454893802491289620),(1486,1135032458007085123),(1488,572025879736918076),(1489,68727262240860),(1490,563013731270221853),(1491,35667481111223211684913193),(1492,572024230804594735),(1493,9408979022453853921468),(1494,5192893616968061177324143782051902),(1495,9002880406064719110292),(1496,66498779337645340180627590),(1498,35665377961693286708404262),(1499,76473450290564168848580770),(1502,77380144848956864553672879),(1503,279807395833728110513388732462),(1504,1139516820879220884),(1505,77380661380308928101482672),(1506,4280131071041889673284),(1507,1139516820879220900),(1508,4280113054993441464356),(1512,134702322122836),(1513,77380587593330981445533858),(1514,103908211408952),(1516,572025876515348536),(1517,4612172464368527114300),(1519,562985691509096479),(1520,76473450488747290592059524),(1521,123706332741662),(1522,1026940575633997924),(1523,463926291520200745),(1524,3800484173536549052457),(1525,4989925902353725552847532828467208),(1528,623995532539951397781544075412),(1529,562985691710423093),(1532,3726494533608875991045),(1535,277332120402588641210264829996),(1536,12064648055249806393410),(1538,14905446628855839596585),(1539,571992890562437161),(1540,8892375605650314944687),(1541,9408979023553500029150),(1542,1148557009375109293),(1543,119860593524822),(1544,9408947493957323702462),(1546,77078356151936474907369655),(1548,571992890495377430),(1549,572024230267830327),(1550,3837386691973973729321),(1551,117110337675400),(1553,1085473625552068770),(1556,9261364504478491115668),(1557,463926290647785513),(1559,1044949476047986823),(1560,609136625549358428175966994566),(1562,292764765796040735),(1563,8818075149170713075750),(1568,14315123789751604518916),(1570,3800322043949963690031),(1573,9408947495606859612358),(1574,564565040003244952883033178244),(1576,959375034069352613),(1578,14228455464),(1579,9408924972108614082722),(1581,126458804101254),(1583,116559507546152),(1585,11275083816),(1587,15033761832),(1588,9076626847213796098183),(1589,8744279165676485886020),(1590,131956697530473),(1591,9408979015304142626978),(1592,4169450606599229276177),(1594,4685981958111477899295),(1597,572019282331623472),(1599,103912372674652),(1602,101166412365957),(1605,69520245219352135804977286),(1606,9445872506202488479932),(1607,1098999269652856979),(1608,4280153591239049781284),(1610,562996686424023069),(1612,73751743860435318383739014),(1613,9445881514501254799550),(1614,9445881516150320775343),(1615,120960574529669),(1616,62129655554115),(1617,572019281391763503),(1618,1182079702824743913664042263677468453510365188),(1619,4685765759487887794205),(1621,959367887847833764),(1622,1144046262788145329),(1623,1108018014988288207),(1624,1148545463832297679),(1625,1148524020133863590),(1626,1031427680908943508),(1627,8412706206639847809192),(1628,9445881516150522241214),(1630,35061247097784547854753812),(1631,14765695109),(1632,382841706145816605),(1633,125908377288852),(1634,1491063),(1636,70126147096801536703266948),(1638,12349415572),(1641,125908377272489),(1643,1085495068646211720),(1644,8449478083853298245780),(1645,9445881514501254660255),(1646,1044962121035686024),(1647,4058770141607484596265),(1648,9335178530960543547549),(1649,127557308047429),(1650,1139534415078768788),(1652,292768064397975569),(1653,572025878461554743),(1655,1080994217999245484),(1656,9335137996365948010660),(1658,4611978785392207241236),(1659,5497652184511328722994),(1660,9445683329724874235999),(1661,1098998719897100436),(1662,1044962120297414791),(1664,572025879736934462),(1666,125908847075476),(1667,125908847075509),(1668,77380144857966262831538351),(1669,1153061706366836926),(1672,127557309087913),(1673,292764215905869853),(1675,463901001410486280),(1676,8523251547150365376678),(1677,4169459613797343305769),(1678,1148550411634647238),(1680,65894242622850079749456006),(1684,16912449633),(1685,1148557009039925461),(1687,1148522370866495654),(1688,981897982156013608),(1689,604186074354943536044875022504),(1690,980482667327186425950868291625),(1691,123709689569415),(1692,2576128491667288936085707345477676),(1693,1148557008704381135),(1694,106115624263846),(1698,562985691710423069),(1699,92363339276341),(1702,1026913079789002789),(1703,6789163017631221293095),(1704,1008926177124515936),(1706,1153054011261837488),(1707,3726494533608876089364),(1708,20771682440423528494610438377968091180),(1709,586853704731351957705168593062),(1710,17047535735),(1712,1107991623957405874),(1713,864795044384989340),(1714,3726535067654991265837),(1715,1031427681043259561),(1716,4612068857384821760029),(1717,77078245444448234050519202),(1720,12952797212),(1721,12148088980),(1723,6442696732),(1724,463904850171043881),(1725,4058752127206894788649),(1729,37783101295547713161920529),(1731,4353710857011702718502),(1732,117110941851817),(1733,9445881521099197178046),(1734,277331515939669825596911108140),(1735,2066274051777483743252),(1736,15100870713),(1738,463926292795170823),(1739,572022031244599355),(1740,4685864843627693793311),(1741,9445881521099398504638),(1742,9445881521098123124919),(1745,4169256928723025199145),(1746,563013732344258651),(1748,4612194960923569881133),(1749,17614340000011127101951973209923690502),(1750,105007723020344),(1751,9408965508355497377975),(1752,262474118076930293647676858374),(1753,2576128490155799620174094575067180),(1754,4169432591651031146543),(1755,4685981937218005229585),(1757,77078356138428975969476770),(1758,4169450606598088564777),(1759,981897982156111924),(1760,1035953271506542656),(1761,14905446628856175190060),(1762,563013732343971891),(1763,1135026966690889852),(1765,1157565304919687264),(1766,6161744005855139651685),(1767,132506252247209),(1768,9003096601389706879145),(1770,631425893485965129097560735903),(1772,37783211921946417150992420),(1773,5192928284126082183797983338430668),(1774,6198808639032118452264),(1775,1098979476296196244),(1776,1153061707239112815),(1777,851216067459473439),(1778,77380661380295180246335647),(1779,9002970490152967897225),(1780,1080989267780247616),(1781,123707943551004),(1782,15100018716),(1783,77380661420849021262028934),(1785,8818075149170713075782),(1787,105015239254072),(1793,1144040764491153513),(1794,869299743725289634),(1795,4685896367175817945126),(1796,74357830281905344559308966),(1797,508942495577776145),(1799,8744499848655498158178),(1805,38387896309778955612127279),(1806,4685981960860726591535),(1807,628947897750361596845895303334),(1813,9335178533710396661980),(1820,1044961570541600902),(1821,1035927981732978822),(1823,2576145827664243249198766473297964),(1825,17614360195764928077432756408097587204),(1827,4169459613798484017169),(1829,4685981958110806810655),(1834,157908631861047200754963323570142096556038),(1837,851279296895164548),(1840,11274756149),(1843,1080989269927731296),(1844,1026919682362122292),(1845,1080990365681262694),(1849,1153060608063275196),(1852,9445872508951737245872),(1853,127557309087879),(1856,633902378470275652120437309614),(1857,633901773896676373164203933905),(1858,7084410015749225414812),(1861,9408879922918536241297),(1866,38387564205356125449019433),(1870,131952670482535),(1871,1080987067146379360),(1879,8043739796120914100288),(1880,139102516387987),(1887,9335065932723455115348),(1888,127008962683044),(1892,14905446626656480772125),(1896,123160269267102),(1901,122406174444905658178387972),(1903,1008923424519667808),(1905,123707272462390),(1910,262463237855265752723526688774),(1911,3726512549656988655657),(1914,139102919499972),(1915,9445818439365111021737),(1918,1144019320927789214),(1920,92362802389045),(1925,7268503610982702424105),(1930,77380661420846272550281435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab2008c0110695 0x40617d837103b2 0x40e14f82051275 0xb12088ce9d1cd5) (w 0x1ba403e418d8cca 0x6762628ebe80fb 0x25a20ecc6ef0be1 0x13cc04942c58cd6)) (q (w 0x7261a681c88127 0x1b1a183c66113d9 0x6345db43c78cd6 0x55e2c28156831b) (w 0xac2030c66900c1 0x198c09442b18cf2 0x9d61a682748253 0x2f4a1dac6590769))) (q (q (w 0x1bcc27c43e98de6 0x125615386fc87df 0x32da24dc67f1721 0x19ec12844a19a0e) (w 0x13e633585e884a3 0xd82047c683011d 0x16345ff43618b16 0x55e0ab8b888b6b)) (q (w 0xcea207c565081d 0xa9c777433b832a 0x17c632d8dd88bd3 0x1d422fac6751591) (w 0x377c16d46078556 0x68e33381a285b7 0x1c2213dc65704f5 0xacc16f469d8cfa)))) (q (q (q (w 0x1a8e65989be85bf 0xa202c56d0809 0x19fc03c4003854e 0xa62c7802880f3) (w 0x1f02063c67b018d 0x16fa153c7c30ac6 0x162c068467b88aa 0x36e1d380da81a3)) (q (w 0x3c52352c5091aed 0x225a355c6eb0d3e 0x2c1ab46c784be 0x26f450546d78022) (w 0x1bfc10485548ddf 0xb5237bc6810c82 0x6fc55a46fd801a 0x22f45f388be8dff))) (q (q (w 0x1cee247889e8e13 0x16ec20b473d915e 0x2ed40cd407380e6 0x15dc1d7853e882f) (w 0x14fe3788c8c875f 0x2282056c0ad191d 0x1d16458848f004e 0x192412e8dd103a1)) (q (w 0x209401388148ea3 0x65e0a081968ecf 0x147c3db85c91415 0x1ee62b48aba8f2f) (w 0x1f1e23384b90fd9 0x231a063cc45018d 0x3bb449c47d98922 0x1f76154865513d2))))) (q (q (q (q (w 0xaa3f0c6ed1785 0x199c28d8ec10756 0x1fce08f87828057 0xa8c412832f19d2) (w 0x1fde1638873157a 0x1fee23384b91281 0x200626180bb12ad 0x43c3e582c90fed)) (q (w 0x200e10582448fef 0x185c30c85330b8d 0x1fc1b1847d1006 0x13dc2f2811f0dbe) (w 0x231a299c44b0dd6 0x282447547f78fee 0x2ec144832f0a66 0x1fec4008dc70cd6))) (q (q (w 0x3f44398d91104a 0x216c34182da8a67 0x231c05d866b0a66 0x43c46345338fee) (w 0x231c09085328fef 0x33a2299c7f70f96 0x47c4398783066e 0x364429988ef0242)) (q (w 0x1fdc3e588c7104a 0x1f3c69480bb1ae6 0x1fde3188c288a67 0x33a2401c3431211) (w 0xe1436e4805865e 0x20261e183de870b 0x207632885631789 0x167414181371921)))) (q (q (q (w 0x212600a88b0908f 0x36242ac18512a9 0x1ac441a485f9306 0xf4e34583d290f3) (w 0x1bb44158dc319d1 0x20ec6ca87970e0e 0x50409d82af105a 0xa24618883916fa)) (q (w 0x202c20488410c9e 0x8bc5f58ce88d17 0x20a44bb882b056e 0x18bc31986370d16) (w 0xe7c1d283d5079e 0x154419847908f6 0x20dc046880b05b2 0xf4c03685111cd2))) (q (q (w 0x17c41784690152 0x1a221e7c83100ce 0xadc1178623098e 0x20a412f89771056) (w 0xb6441984091082 0x19c02f882f1016 0xf3e1e7806d1062 0x59c3b78de71681)) (q (w 0x15468b81a11072 0x50429441a1855e 0x67c6ca87b7159e 0x1f820a0c2af02de) (w 0x20ac0a088390af6 0x20b410c822f043a 0x68436485f91066 0x20dc73483d3079e)))))) (q (q (q (q (q (w 0x23423480a90a22 0x17c16c880b105e 0x20c402a806d00ce 0x16a40ed8748811b) (w 0x202c6c883748283 0x2cbc41883a51b9e 0x10246df848f1082 0x45c27984f71066)) (q (w 0x20d408f876d131e 0x20c40468a528343 0x334c6c88622811b 0x16741f188370446) (w 0x193c41686af05a6 0x1bac49041db906a 0x11dc1e686a2843b 0x214252818300a6))) (q (q (w 0x2a40df8b31105e 0x32fc036885f00c6 0xab458a810f023e 0x14e0ca87d50546) (w 0x1db2042c2350a5d 0xb660428223823e 0x1674349870d0ea9 0x20dc41c81d314f6)) (q (w 0x35c03184b7095e 0x1db40ed8cd3046a 0x14c08f8419088a 0xb641518557162a) (w 0x1424077882d0faa 0x195c50740538bf2 0x364443c40638d1e 0x8141bb41d3832a)))) (q (q (q (w 0x10b439387590bba 0x16740e9882d1076 0x1b8459a841f0462 0x1c8c39742d98ade) (w 0x81422d8526879f 0x29ec1b886250d22 0x6f420f86570b2a 0x16746de8b350462)) (q (w 0x45c41a43d38ade 0x8c40de8dbd05b2 0x16741e98b2f0d92 0x20ec41681d30ade) (w 0x4243d842d98dc2 0x369441a8a87066e 0x387459a89650952 0x10743c784751b7a))) (q (q (w 0x18c33688cf080a 0x20ec16c88430d1e 0x167432b856f105a 0x30ba031c2310dc2) (w 0xe7c23242d9878a 0x18c358898e87ab 0x167466f81bc80c7 0x8cc638898e87c7)) (q (w 0x15bc1b4811d0eda 0x20d220fc6e10b3a 0xed42168831086e 0x36f41f18b350e1a) (w 0xe7c59782eb05f6 0x20b441d881d07a6 0x18c2ce81d30ade 0x18e370841f1056))))) (q (q (q (q (w 0x282a0e9c4311415 0x14321dac3e50bca 0x18dc3a843d38cae 0x52e527814a87c7) (w 0x263c20488411086 0x107e35888351066 0x1b7a06bc7d501ad 0x1ac441a86eb0342)) (q (w 0x202c031883f0bbe 0x36fa216c41f01ae 0x177c35586eb15ee 0x14e420989e488b7) (w 0x84433383ab0346 0x116c43c42118812 0x107c2bb8cb10422 0x10b441b851b01ae))) (q (q (w 0xadc67482228423 0xd3c415880b10f2 0x107c06b8211064a 0xedc6f986ee81af) (w 0x21040a588328423 0x52e35888350812 0xdd2111cd390d9d 0x2a042c3880b0aae)) (q (w 0x45c3b68743165e 0x20c408f808d043a 0x2cbc0ed408d9082 0x129c3a184c70832) (w 0x2544597805283b7 0x202c4c18ccd022e 0xa243f6883700c6 0x210443c814b1086)))) (q (q (q (w 0x20fc0f588310812 0x20e441f845703b6 0x210443c850901ae 0x14e0f588310812) (w 0x102402981a10119 0x14240a5884303d6 0x2e4642405390f2 0x1f5440589831662)) (q (w 0x20c402984690512 0x14c43b6405383d6 0xadc08b878f023e 0x21e4204884100a6) (w 0x7241f1829a80a7 0x20d4029898c80c7 0xcb438240538d62 0xae2bb802a811b))) (q (q (w 0x45c3d886a10dc1 0x21e40298829021e 0x12c0c940539056 0x54406bc1b10372) (w 0x14a0a5c23f0b06 0x14e43c85090bb2 0x22b20a8c32f163d 0x299c61141938926)) (q (w 0x90c18986650c16 0x72609081928343 0x192c4b6891502c1 0x9e413e8efd0c8a) (w 0x72444d80bb0ee2 0x6841c58b5b021a 0x1fac16386f30626 0x76e30f8b448393))))))) (q (q (q (q (q (q (w 0x72400284931135 0x23e20e4c121115a 0x23e20f5c121000a 0x19bc42443e39986) (w 0x1bc44d34409998a 0x105e0b48416883f 0x112c36f81e50c2d 0x132460784f70bca)) (q (w 0x38ac2d8896d0976 0x26da216c6990fd6 0x15d40e344578602 0x116e34085df0a36) (w 0x151a23aca1f00a5 0x132460744218842 0x2dc1b944a58976 0x143618980528953))) (q (q (w 0x303a201c4031425 0x306a294c4f309ee 0x20e198816f0106 0x9ca29cc5cd0291) (w 0x1cea139c51b0aea 0xaf416d4575804e 0x22f22ecc6350c7a 0x29e452c45dd8922)) (q (w 0x95c15e8caa8c17 0x11e42338eae8c47 0x2f4489468988f6 0x5cc59b8206817b) (w 0x5ce1a082030bae 0x80e013848f114d 0x9ea103c491116d 0x3c2c23c427b894e)))) (q (q (q (w 0x390a1a0c4a70d52 0x19cc485829103fa 0x23120fec24d0552 0x255a2ebc2070242) (w 0xf0c1eb468b8986 0x1a8624888c48d27 0x9f2351c2071189 0xc4c5d5892516b2)) (q (w 0x1ac610188ea8d53 0xf62367c2b900a5 0xa6a370c0510096 0xc043a4429b8776) (w 0x19c433788b08777 0x1c3612085c28ddf 0xdfe1bf83871915 0xe1e3cd848f0f31))) (q (q (w 0x1c8e15c82571899 0x171a393c04b052d 0x16ec2fb472f837e 0xd24702834d1846) (w 0x123c45045f787ca 0xc4c0ed473b9162 0x76e37982b9031a 0xe6a3a1c2bf12d5)) (q (w 0x19ac23d859305c6 0x23e463f83c68ea3 0x1e623aac05304ae 0x36403681150942) (w 0x129c25884b312a2 0x48402982b90eaa 0x1c8a250c0530a66 0x123c44e80bb0146))))) (q (q (q (q (w 0x2ec66144b18572 0x2e5c247863d113a 0x12c63f784b104ea 0x22b42588d89012d) (w 0x128602981210942 0x2322258c0971159 0x26ec09085511376 0x17da250c0530942)) (q (w 0xd3c22885c30af6 0x15443b884d48aa3 0xe2c07c81610b72 0x6840ed8b5107d2) (w 0x6341898bc71782 0x128412a86f30cca 0x175c02982b904ae 0xdc23e40f98242))) (q (q (w 0x11f2019c1630066 0x1d2017c3ad005e 0xcc0f9802f023a 0xd246118e050aa2) (w 0x1afc1a6871b0c86 0x38142dc86c309a6 0x23e2017c8f90de6 0xbc33180338242)) (q (w 0x175c07c82630242 0x9bc0368854805f 0x16e401782bf0b0e 0x175c3798e051846) (w 0x92456b834d0692 0x1004456402f869a 0x3ac007837e806f 0x18e401f83ef093a)))) (q (q (q (w 0xe2c14d8c230c5e 0x1bcc01787430582 0x9043c5400f8bae 0xfe37982c10716) (w 0x3a03ac2c10715 0x3e2eb802f007e 0x30240c486490541 0x1d201fc57b0d0a)) (q (w 0x175c379800f0476 0x353418f400f805e 0x315203ac817115e 0x9c2ba8a77027e) (w 0x1d632a874500ea 0x303a075cad7007e 0xf4424888f91dea 0x184c30b844708a2))) (q (q (w 0x15d44574163806e 0x205c5a586ca8313 0x17240c484911176 0x43401b84dd02c6) (w 0xfc6ae80eb0b36 0xb9401786f30242 0x175c0078ad70476 0x358201fc0f91cc2)) (q (w 0x16c4699863b0c92 0x98c01f85810cc2 0x3c18a802f01f2 0x5f44e4402f8bae) (w 0x175c0078ad7005e 0x1f4400b400f8492 0xfe3138a7c805f 0x2d4c430809b0681)))))) (q (q (q (q (q (w 0x2b410b40eb827e 0x133436140ad993e 0x63617d872a82c7 0x1fd201fc03f04d5) (w 0xd3456041db84f6 0x167432b89ea83e7 0x9063978614842f 0x327c3238caf09e9)) (q (w 0x7bc2e340bd817a 0x95625986b28493 0x9be2ce86571439 0x370c06680250e0d) (w 0x2adc134826b1aca 0xa241c989f10522 0x33633f82a5049a 0x1eea13dc5eb1935))) (q (q (w 0x72a152c48f004e 0xb3a0e5c24d0556 0x72a15cc4c9098a 0xc4e32d82f70cf2) (w 0x3a2a18fc4670ab9 0x4d410b43418782 0xc4a09ac59d17b6 0x2a544da43138662)) (q (w 0xd36269879a8693 0x113c2228d371a41 0xfa600683f686ff 0x4921f7cddd1049) (w 0x30644880c105c6 0x1e6a092c3ef101d 0x1bf2171c86505fa 0xfa21f7c0170026)))) (q (q (q (w 0x133c1f743e98026 0x98401743f7897e 0x98622783ee805f 0xfee44483fb0c05) (w 0x2022227c32f17e5 0x12b223ec3ef1a6e 0xc9c04644a182de 0x12b61d68e38811b)) (q (w 0x14a264c4d3193d 0x18f41c243118622 0xe161d58cc309f2 0x1336321869f17e1) (w 0x32fa26ac0b51399 0x2d4402944f589ea 0x318c09088188aa3 0x15d624787668abb))) (q (q (w 0x19ea0d1c3ab0345 0x2fc02945b98af6 0x179c68486da817f 0x17de42380528b87) (w 0x14a33dc65b1471 0x96c02940b38166 0x4942db853e84b7 0x33dc170467f85ca)) (q (w 0x34c34542e18496 0x32dc02982e112e2 0x9c2170c8f30a3e 0xec4356809b1436) (w 0x1d2c170881b0b56 0xde4192822b0f12 0x207c08f876b06e6 0x2c8440683f90bf2))))) (q (q (q (q (w 0x19fc4798b0b104e 0x228a138c81506d2 0x14a170c8e3004e 0x36643dd42c7858e) (w 0x5360a6805287f3 0x14a13fc27f00a5 0xa1c02942838506 0xa061408052850f)) (q (w 0x14a182c30500a5 0x2ec029430f861e 0xa1614280528177 0x14a13ec27d00a5) (w 0x199402940a7814e 0x19ae33580528ccb 0x14a334c66900a5 0x54c02942c98592))) (q (q (w 0xaee15d805282a7 0x14a15ec2bd00a5 0x98c190425784ae 0x96612c80528643) (w 0x14a184c30900a5 0x554029430b8616 0x5660ac805282ab 0xb320aec15d00a5)) (q (w 0x98c0af42cd84c6 0x596131816482bf 0x14a18ec31d00a5 0x2504029431b8636) (w 0x1ab649380528cff 0x14a359ca1700a5 0x1dcc02946c3952e 0x1c6e51180528dfb)))) (q (q (q (w 0x14a391ca4700a5 0x2b34029472f93ce 0x1d5655880528e87 0x14a3acca9f00a5) (w 0x299c0294767970a 0x1dce57680528edb 0x14a3c4caf100a5 0x2f04029478b97a2)) (q (w 0x1e5e59280528f1f 0x14a3d8cc0d00a5 0x245402947d1975e 0x20264dc80528fab) (w 0x14a304c60900a5 0x3364029480b9a0e 0x205665a8052901b 0x14a40dcc9900a5))) (q (q (w 0x1f4c02947718ee2 0x1c2e38580528fa7 0x14a414c2631991 0x1e54029482b94ae) (w 0x156e2ad80528f2b 0x14a416cbb100a5 0x25ec0294005800a 0x11b62368052905f)) (q (w 0x14a418c2631ac5 0x22d402948339312 0x20de56c8052906b 0x14a41cc8e900a5) (w 0x2404029483b9baa 0x21066b38052907f 0x14a421c95300a5 0x98c2e843198632)))))))) (q (q (q (q (q (q (q (w 0xf1e1e380528ba3 0x356a423c2631d09 0x13e4029484984c6 0x186030805289f3) (w 0x14a42acb7500a5 0x208402943918722 0x4ce09980529043 0x14a42fcb7700a5)) (q (w 0x164c029427984f2 0x21e61318e5a8b27 0x14a162c2c500a5 0x98c068427584ea) (w 0xb6e16d805281a3 0x14a018c2630061 0x540294095812a 0x1fee3fd8052802b))) (q (q (w 0x14a299c53300a5 0x98c01547f78fee 0x188e31180528057 0x14a204c40900a5) (w 0x12d402941c98392 0x7ae0f58052896b 0x14a2ecc5d900a5 0x68402947518ea2)) (q (w 0x200640080528343 0x14a139c27300a5 0x30402946a98d52 0x22065c180528183) (w 0x68a029c38500a5 0x4dc14241a384c6 0xe161268a4284c7 0xeba444c45b1161)))) (q (q (q (w 0xcfc39443af8a36 0x1c1c38a80cf0672 0x2a0c45d4007800e 0x1c1e1b48996819f) (w 0x1c563dd848f0f79 0x982446c0850ef5 0xc241424261888a 0xbac0c6430984b2)) (q (w 0x224615e8286831b 0x191c05c88790a81 0xfa23bc47708f2 0xc0433d403f8cb6) (w 0x224e2eb887090f3 0x307244bc4a71221 0x264245ac28d0c52 0x142447c48c386d2))) (q (q (w 0x230e46188f8919b 0x233e18082b50be1 0x23a626184b91719 0x2406317863f0505) (w 0x22d60b7867d1169 0x22d41928de11af5 0x5b40648290920f 0xbd41a688b89213)) (q (w 0x101c2d5434d85ee 0xbdc32d86af14fa 0x48432583e28b57 0x303a488c2c70502) (w 0x2ec3fd83b103b2 0x202c29c805283b3 0x43405d8667099a 0x76428683110646))))) (q (q (q (q (w 0x199c48887eb08ea 0x192c66140538176 0x76605d86670502 0x265a191c865058e) (w 0xb9402980cf0966 0x143445c83110f36 0x362029c8650646 0x1fac2888cc30e3e)) (q (w 0x22e04583e0819f 0xbdc3cd81631171 0x1e6a0b1c2e505ea 0xcbc3de431185ea) (w 0x99444488b68647 0xec640b85730ad6 0x26c05a84570f35 0x14e659087bc899b))) (q (q (w 0xcdc14386831175 0x23c41b9884d064a 0xdd43bb4287816e 0xb9402980b70216) (w 0x17120ecc7bd03b2 0x6ec06c48898d76 0x2ec0ec88170ab6 0x20546f1884c83b3)) (q (w 0x14c05b80bb1056 0xa1c029482b83b2 0x244e172891183b2 0xb8c45c8ce507c5) (w 0x20143bb43e386d2 0x14a48ac0b70226 0x244448a80bb07c6 0xa043258257109a)))) (q (q (q (w 0x76441588171226 0x76633480bb00a6 0x20143bb805901b1 0x95c12d884d0fbe) (w 0x9f4140881702ba 0x16605b8669102a 0x20141f1c11f0eed 0x353c1bb4815816e)) (q (w 0x2134125832f051a 0x554420805d04fe 0x12d405b84090cd2 0x20540c9427f80b2) (w 0x22dc378896c8813 0x124c4ef88ad0462 0x5643aa88331176 0x205c204884d0d66))) (q (q (w 0x2cc17188b904fe 0x226c33487eb00b2 0xb9405b836903b2 0x76408788f880b3) (w 0x1dda02cc0590f7a 0x160c45b427f8216 0x102610c82350372 0x9fa25ac0b706f1)) (q (w 0x55402c84b50812 0xa1a0ddc55b0376 0x6ee0dd87bd00b2 0x1ddc143c10b0f79) (w 0xde41b9822f065e 0x12d605b83748813 0x12d43bb811f0325 0x226c02c81bb102e)))))) (q (q (q (q (q (w 0xcc432405983b2 0x1660ec80590327 0x23e3f5857b011d 0x160440b8d4d119d) (w 0x373447041bb8b0e 0x1b6c3f685c9115e 0x14040a4869f093e 0x22c41a7810d0066)) (q (w 0x1eac341808f0dde 0x1c3460744b58dda 0x12d46ce8ae50d3e 0x12cc07c81bb0f56) (w 0x1fac1c187f91172 0x1a0c09087070dda 0x219408a879b116e 0xa6e160829a8377))) (q (q (w 0x158c40b8063115d 0x22c416081bb0ad6 0xd3c341808f0536 0x1fac43288b70dda) (w 0x7409c800680c7 0x93432a89b704d2 0x35343ee401d8552 0xd44146845b02d2)) (q (w 0x331443d88b3064a 0x21341268817055e 0x22e434689ca811f 0x2424047870f1b16) (w 0x33143768655049a 0x177c4268817055e 0x6fc3ac81c6811f 0x184c508824903da)))) (q (q (q (w 0x72402c8b070af6 0x1a042ef808f058e 0x1ef437687eb18ae 0x4543cd8997021a) (w 0xf1c019408f90ca 0xc94146824b0377 0x1db20e3c2c70716 0x71c61186d30c5e)) (q (w 0x205c15786ed0fd6 0x35620e3c2c700b2 0x11d435782d303ea 0x2b3c2e481c705ca) (w 0x12cc2078ba514c2 0x16445c88af1666 0x1fac45982c70392 0x205c0b782af10f6))) (q (q (w 0x4e409e8006838f 0x242419f80c30fba 0x71c1268d790526 0x22cc04788b102de) (w 0x331408687bd10f6 0x219408a879b132e 0x23e4268817055e 0x362c52a869f181d)) (q (w 0xd4411d85e70782 0x9941d888b11a3a 0x205c047855f0ad6 0x952047c8650dda) (w 0x36ec0e3c8b90602 0x1fac58b857d0b36 0x7ac32a82430dda 0xa4c06180068477))))) (q (q (q (q (w 0x149c0b3814313de 0x1954309859b1092 0x2fe434e85870552 0x22cc45785630a32) (w 0x4343de86ed10f6 0xaa412682430596 0x1e6c11d88b103d6 0x9264328997022a)) (q (w 0x184c2cd85b1038d 0x265c37682490b06 0x195412181150f36 0x27a20e3c86503d6) (w 0x4409b8ef705ca 0x1bb42c1814b01ae 0xaa432a82430596 0x1e6c11d884d03d6))) (q (q (w 0x59c4e44011822a 0x179c00888af0fb6 0x8ec45881c70b92 0x265c08a879b011e) (w 0x2194031884d198a 0x2d46614011916e 0x22c41de8e9480c7 0xfdc76087370832)) (q (w 0x22e401d81371d92 0x13343ef826d136e 0x1fb4265879b0136 0x93445980631986) (w 0x17e428886670caa 0x1cd421d8d34811f 0xedc02283bd07b2 0xac42a6829309c2)))) (q (q (q (w 0x35e2e5816f090a 0xf8420583c1181d 0x22c42bb81a307ba 0x23c233871f01ae) (w 0x205c3f588b3092a 0x23e28883ab1e02 0x35e06c83890599 0x56c2a081f10071)) (q (w 0x37bc6b580d68297 0x119c090872c82b7 0x213404788ba838f 0x71c44a8027006e) (w 0x56c662855f0bae 0x191c0a5863d0c86 0xf2c1cc8d050cce 0xf64218842f0786))) (q (q (w 0xf842c0857707ca 0xeac288871f19a6 0xb34051408f8262 0xf641e18399011e) (w 0x144438f8cd30756 0xbdc541408f8262 0x205c40788270aea 0x236c31489c2838f)) (q (w 0x4dc2f882690efe 0x9c24885c50a82 0x1954333846f0a3e 0xffc0ee836083e3) (w 0x365c3148c7b066a 0x8c46d18a831a36 0x22dc43285cb0a8e 0x195428f81f11162))))))) (q (q (q (q (q (q (w 0xd3443241dd8dde 0x226426388c683e3 0x233c3c9423b85ee 0x219c43984370493) (w 0x17142a081370476 0x7740f880270922 0xe320eec4a70cce 0x77445d81e9004e)) (q (w 0x199c2378e61038e 0xedc2c0855f094e 0x52c0ad8d0507ca 0xf2c1cc86670c8e) (w 0x15dc21883c3085e 0x334c1d583d907c2 0x18f432185110e3e 0x9c2e6415b8262))) (q (q (w 0xb040678121022a 0xf2c682808f02b6 0x4c438f83d90786 0xa12047c3ab0a22) (w 0x23c0ae80611112 0xf2c1cc8d050296 0x192c33383e50786 0xf842c083d90c8e)) (q (w 0xeac28881310e3e 0x12845718b6880c3 0x23c5738b68811f 0x4dc47a8c670d46) (w 0x3642a082a3058e 0x200426884cf0826 0x199c04a880b0176 0x160466986470c7a)))) (q (q (q (w 0xf24370846707d2 0xf641f0857700c2 0x1444098871f0756 0x35ec67c884e811f) (w 0x1b7c0f485cb0c16 0x1574086837d0292 0x11bc66280d7059a 0x21ca04ac47101b2)) (q (w 0xa2416089370492 0x1e8446788da819f 0x33c16680950aba 0x11c406c84a71126) (w 0x36b41504095826e 0x2541b48899059a 0xa8c0af81bf0be6 0x130c20980d90a82))) (q (q (w 0x18f423884d1099e 0xedc2c0855f0c96 0x15dc1e486e10b2e 0x1c7c1d583d907c2) (w 0xfa4333808f0262 0x191c288846700c2 0x34c534409599a6 0x5e442c40cf8792)) (q (w 0x226406789b706f2 0x216a067c09b1a8e 0x19544db826b1b8a 0x1e44180885a81af) (w 0x5bc06582928297 0xc043d0878d129a 0xa4a0adc6ef099a 0x236c086816f15d2))))) (q (q (q (q (w 0x56c45c8873104a 0x34c14e80d70296 0x18f43778e610136 0x166c2de80cf0c96) (w 0x254682803111be 0xfa41e486e1011e 0xf642c0857700c2 0xeac3338cd307c2)) (q (w 0x119c323864b0c7a 0xc628881310e3e 0x1bea030c40b09ad 0x109c006408f8702) (w 0x33e3ec88b8812b 0x15044b28137044d 0x16942d185cf09b6 0x180c300850b0b36))) (q (q (w 0x205c45887bd0466 0x39845d180d50922 0xbdc1ba40d78caa 0x398406b88931046) (w 0x35c248877681af 0x1b6404786e281af 0x166c2e5854103d2 0x1de411986030c02)) (q (w 0x35c40c88bf118a 0xac2af8107019e 0x1124213842913ca 0xfa420c84470856) (w 0x11bc253840b00c2 0x190c31e83ab0cce 0xc41bf843b0c8e 0xae28884670262)))) (q (q (q (w 0x9ac50a8629174d 0x1e7446083011b1e 0x195440c88bf118a 0x2e9c4bc408f9cc2) (w 0x9ac09c813d0c52 0x12443cd40d784ce 0x4e632a80d70602 0x56e18084b30cf5)) (q (w 0x1e843c681390f49 0x10ec04781a502b6 0xec06786ef1cc2 0x26c2af85810aee) (w 0x34140d188df0736 0x3541d5802b197e 0x119c098803106fe 0x109c1f4402b8a22))) (q (q (w 0x161449a83dd081a 0x119c32383ab0cce 0xc428881310e3e 0x20a41838094819f) (w 0x4a204ac64707ba 0xfa41fb840d08ee 0x4e623386430cce 0x57633384770d89)) (q (w 0x180437485cb03d1 0x1ddc1198ae110ca 0x1d1440b88b70f36 0x199c2a0846f004e) (w 0x190c0ae84d30c8e 0x22dc168877682bb 0x7a40138745102e 0x11bc2a0815d13c2)))))) (q (q (q (q (q (w 0x576323863d0cce 0x205c45b86d50eed 0x5742cd8179804e 0x4e421584490852) (w 0x2542af85810aee 0x10ec38f83ab0056 0x144423381310062 0xa544b1402b819e)) (q (w 0x206445f88c51192 0x9c030883f0922 0x20c42640958876 0x22ec05b82bd0b96) (w 0x76440b88b1116e 0x1dda04ac09500a6 0x1bec013881719d2 0x1bea09cc3690aae))) (q (q (w 0x14c0138061107e 0x1b6437183250272 0x10a41ee8577012a 0x111c2158449084e) (w 0xac405840b07d2 0x1c7c018837f019e 0x18f4321864b08ce 0xae28883ab0262)) (q (w 0x18045d585cb1175 0x35c11982e503e2 0x205c45b87770b36 0x1734013874502f2) (w 0x10ec20581a508ba 0xc632a86ef1cc2 0x22b43cd815b1171 0x124404788c680a7)))) (q (q (q (w 0xf0c030c3f700a6 0x398401d803107b2 0x2e041f740318dde 0xeac3e384c31a6e) (w 0x144416a805f0fda 0x23e333802b0996 0xc403084491701 0xec04d80d50dde)) (q (w 0x33f2018ce6100be 0x444018403b8aee 0x34c04481b68063 0x1734205805108ba) (w 0x16140ab8cd307ba 0xec66186c30062 0x144416a808f00be 0x18c3f686670996))) (q (q (w 0xe62018c3ab0056 0xee1f083d700be 0x1863cd89b110c9 0x12443ce89b11261) (w 0x34c0db821900c2 0x18607e8105064a 0x48a029c49100a5 0x18c36189c900c2)) (q (w 0x126422c84551986 0x111c2058013093a 0x144433384cb0076 0x14401587ed0262) (w 0xc42c083dd009e 0x14a027c3ab00be 0x21e43ce40539cc2 0x13c73080530352))))) (q (q (q (q (w 0x147c02f8013097e 0x330c04d806308de 0x11543f6840b094e 0x132c2c0803b088e) (w 0xc409885110cce 0x13e1d5802b0d86 0xf7426b806d0ba1 0x13c1cc83f3073a)) (q (w 0x160401d840b08aa 0x18c3f684cb0062 0x4c4288802b0d86 0xda015c3ab0cce) (w 0x111c3494031898a 0x1144026404f8026 0x119c1f4404f809e 0x18ec608405388d2))) (q (q (w 0xd5c36d406189fe 0x1ae45de872e80c7 0x9d436782968113 0x2563758cb8811f) (w 0x2a0c25b84af1b65 0x8ac1928095104e 0x21429783731046 0x23cc40f880f024a)) (q (w 0x15743c684191022 0x1dac40b8575004e 0x15d2067c117023e 0x203c5f18817149e) (w 0x2d413840d38aba 0x13cc3d78d310d16 0x34c413821d09f6 0x193c237855d101e)))) (q (q (q (w 0x33c21f88170aea 0x47c239878c819f 0x157440788f3022e 0x205c2ba80cf1046) (w 0x139419e40cf88d6 0x35e32a8cbc81a7 0x5da067c0cf102d 0xcd46514047808e)) (q (w 0x4160ea89e881fb 0x1c84312873305dd 0x21e33a80870d9a 0x242a067c0cf18bd) (w 0x205a021c9ef0086 0x176c17740cf819e 0x1b12088c7330ea6 0x496346862518d6))) (q (q (w 0x33a09cc4bb0571 0x2f8435f41578596 0x6744a3415b92da 0xc8c1bb415d9a76) (w 0x176433f4177821e 0x20c436041798176 0x24320cec6991d02 0x2dcc36041a38672)) (q (w 0xcd469c41a58d7e 0x340454c83fd1b2e 0x6a63478a0f0b96 0xb7a0e3c841019d) (w 0x123c3bb41d98662 0x1b9c35e41dd8eea 0xfdc47c41f18d32 0x442fc812100fa))))))))) (q (q (q (q (q (q (q (q (w 0x13fc3de422786d2 0x1141fb8909120e 0xa4404e889b003a 0x26dc1c2816f1af2) (w 0x22cc113884d049a 0x1ba415a865510f6 0xda400885730bf2 0x1d1418b879b05ca)) (q (w 0x341200ec7eb18de 0x172409540458136 0x18a442681710a92 0x22cc13589b71caa) (w 0x2b5c0fa82e510f6 0x1bbc3a283170f36 0x15cc15a87eb18de 0x4ae32a83690022))) (q (q (w 0x243c2cd804500e9 0x7409580a11136 0xc5c637879b0dde 0x7637481950fd6) (w 0x1f7408689090f79 0x22cc0158d4d082e 0x2a743cd819510f6 0x1f4662884d049a)) (q (w 0x74331891b07ee 0x442b982b50bf2 0x7609088f906d2 0x283437184ff181d) (w 0x1d605b8b0a808b 0x1d4095c10f0f79 0x187c45d82e502e3 0x7d637884c514e6)))) (q (q (q (w 0x13143a785290439 0xcc405b8bd4844f 0x1d1211dc12110ca 0xe7c607881d195e) (w 0x235c2cd86390d36 0x8ec29f8e730d82 0x198c26288af100e 0x213411388bb0de2)) (q (w 0x7d6090886503ea 0x48443282e500e9 0x4ac378842d1176 0x16415e884c80eb) (w 0xcdc1d48bac844f 0x1a34225810f0f7a 0x1d44d4896d094a 0x10b42d888bb049e))) (q (q (w 0x48443280b70de2 0x8ee08b879a80eb 0x219410c80b713bd 0x17843a242498242) (w 0x9562af85630c32 0x9c637882491aa9 0x161c0678ce907c5 0x48443280b7066e)) (q (w 0xbbc1d08c0084eb 0x166c366881d0d2a 0x9d430c861b0b92 0x95413887450a32) (w 0x21ec45983370492 0x22bc09088650de2 0x926225841900ea 0x1bc430884311621))))) (q (q (q (q (w 0x373a12ac5870896 0x166c3288525073e 0x95603a88af04aa 0x2bd40b389d31099) (w 0xf042f085051176 0x145c28c87451a76 0x22bc2c382550c52 0x48443280b700ea)) (q (w 0x161c1e48d1084ab 0x1a0c21987e9111e 0xc9445d884d019e 0x5ac58588f106ea) (w 0x115437880b705ea 0x47c3bb81170f36 0x7c4332810f0f7a 0x24c2528c0f0b6e))) (q (q (w 0x201412a80ce84e3 0x1d1442687770ac6 0x221c69d8683023e 0x2dc08787bd04e2) (w 0x22ea12ac075115e 0x1b020b8c25502e2 0x5c417282f50cca 0x145408785070d36)) (q (w 0x1e6c22a86f1094a 0x5e20b8c255022e 0x226c01881f5194e 0x5c408787bd0492) (w 0x1e6c12a88bb049e 0x2dc1b48509022e 0x9260a48d9c82e3 0x33c45c82331b05)))) (q (q (q (w 0x19ac05d80050d52 0x164457856d0bf2 0x4743bb88f9058e 0x22ec0088121132e) (w 0x2b04458424f90ca 0x22e423a8e050bee 0x95c3b887d10e36 0x16445786510fd6)) (q (w 0x95605d866b058e 0xa4061813b032d 0xd0c0698e071006 0x3314157824f09ca) (w 0x4343de8255109a 0x22bc328887b1166 0xcc0028265019e 0x219416380590a12))) (q (q (w 0x65e08687bc8277 0x213445d88b91206 0x22dc07c80110392 0x265c1b488650276) (w 0x1824354413b86d2 0x6e406741c98cca 0x199428682808373 0x9563fb86da849f)) (q (w 0xa0a0aac155019d 0xa0212dc0a704b6 0x4ea132c6310c8a 0x4ec04b82718922) (w 0x744551838a812f 0x1edc45f42758696 0x17242ef8271109e 0x5640a680cf0bba)))))) (q (q (q (q (q (w 0x99412c86ed04ea 0x6ec12b82c71086 0x4ec42f812f0242 0x185c1e884f88523) (w 0x7b404b82910c26 0x210c3768c2304ea 0x4bc09082c704ca 0xa460dd825910be)) (q (w 0xa5625383d508fd 0xa5409642a19072 0x31b42ee86a111f2 0x4b609b8159029a) (w 0x123c44e8c5109f1 0xa56248813b032a 0x18dc3258291025a 0x217c0dd813b0242))) (q (q (w 0x1ba429981eb019e 0xb1c132884304ea 0x6ec12c885f025e 0x724096853283d7) (w 0x210c09d81eb02b2 0x217c0978121058e 0xa440dd864b0c6e 0x4ec01388c2825b)) (q (w 0x6ee09d8533091e 0x31b432582a10bb9 0x23e43358005078e 0x1a8c42f8137058e) (w 0x1efa0ddc13b0376 0x33a0e4c84f11fe 0x6ec4068159052a 0x566090885f0276)))) (q (q (q (w 0x6ee09d81c91191 0x1efc427868f0121 0x17e407c82711192 0x564086813b0ce2) (w 0x1f5447c4091825a 0xd9c38189c902b6 0x93c1c5864b04b2 0x199437981a10f1e)) (q (w 0x99408680910a66 0x4b442f812f058e 0x4ea048c12102b2 0xac47c412d891e) (w 0x11d42f38a1102b3 0x484048850d061e 0x24418281311846 0x127c33f88f882b7))) (q (q (w 0x68668581490a02 0x171c29a890104a9 0x327476881a10c2e 0xc3c23a834b0bce) (w 0x56c09080910a1a 0x1f9a0adc2c7021a 0x308c0ad41a18266 0x4b40d08091060a)) (q (w 0x56e01588bc825b 0x15cc0d0c491026a 0x143429982e50d42 0x4b404b8005019e) (w 0x4b609d81210122 0x143429982710375 0x244090810d025a 0x14cc36481ba825b))))) (q (q (q (q (w 0x6ee09080910a1a 0xb940028e9f0341 0x23246e586ed0276 0x14cc090812d0376) (w 0x48447c80910a1a 0x16086813b0922 0x231401585f71179 0x7cc3358271117e)) (q (w 0xb1c04b813308ea 0x14cc327800504ae 0x3e2048c0910a1a 0x48400280910bf2) (w 0x24605d88f8800b 0x33a002c0050242 0x95c555405d80ba 0x3e659d86bc812f))) (q (q (w 0xb4a096c02b10a1 0x33a099c3010966 0x242c002413b836a 0x1efc06583250ce2) (w 0xd3c42788ad06a6 0x1f846858d508343 0x1a7c3f78c5714aa 0x177c34081a10db6)) (q (w 0x27c20d0c57b0dda 0x56c47c41b5864a 0xbdc156837282b7 0x1b6c6fb8a548377) (w 0x7ae21285b48393 0x303a0f9c3ff06c1 0x1afc36084990826 0x1a643328b5f0866)))) (q (q (q (w 0x93e17282e31172 0x95624c84cf181d 0x1eea02bc02500ad 0x9962478259949e) (w 0x193c2d384031039 0x9d60f686b284e3 0xa4622a8581083d 0x2a6a14ac699170d)) (q (w 0xe5a150c84d004e 0x124440942b18262 0x1d7c01387de8573 0xf9c1f982cf058f) (w 0x33a165c4a307da 0x123c3d142cd8b0e 0xb8624782e085a3 0x25a130c45504c1))) (q (q (w 0x19e424a4097857a 0x9462b0825085df 0x1762068c59101a1 0x19ac4404305800a) (w 0x30633580c0860f 0x40a149c6730525 0x4bc3a841038cee 0x6ae2c681aa825f)) (q (w 0x35a187c2ab0941 0x19cc02140d78566 0x18e34180628087 0xe4218bc58b1b19) (w 0x19440a0432385ee 0xcd62c689da8283 0x54219cc38f079d 0xbdc01f4151855a))))))) (q (q (q (q (q (q (w 0x5e60028178807f 0x1b0a1a5c66d0809 0xab4402434d80a6 0x33632e80cc86a3) (w 0x2221a9c68f1c35 0x187409240898d76 0x3e633180f8824b 0x33a2001c13d0005)) (q (w 0x19f40b9413d856e 0xaae155871882e7 0x1a1b0c59f07f5 0x3ac0ed400781aa) (w 0x8f611e80ce81d7 0x33a11fc23f019d 0x534067414f829e 0x8de11b80ce829b))) (q (q (w 0x33a121c243019d 0x15e406743678b06 0xdfe2c280ce86fb 0x33a1c0c57d019d) (w 0xafc06743838afe 0x8e611c80ce857f 0x33a034c069019d 0x194067406d80da)) (q (w 0x54e0a980ce80cb 0x33a161c2c3019d 0x5f406742bb8576 0x5fe0bf80ce82fb) (w 0x33a0c0c181019d 0x6140674187830e 0x60e0c180ce830b 0x33a164c2c9019d)))) (q (q (q (w 0x6bc06741b18362 0x6de0db80ce835f 0x63a067c1b3019d 0x6540c8418f832a) (w 0x5860ca81608323 0x9120afc19502bd 0x6542c441b3832a 0x6a633a81a8832b)) (q (w 0x6da122c2c706b1 0x1b41ee42c78486 0xac4314359859a 0x60c3ae438590d2) (w 0x1a046254389908a 0xd3c376829a871b 0xbdc3f1875d0d06 0xad40ed8c2b05ca))) (q (q (w 0x1d3436183590ac6 0x1ff424987570056 0xe7415882d5071a 0xa6e1cc839b0596) (w 0xe3e3418adb0531 0xd6214dc29b1025 0xac416a81310732 0x15c4015874c86b3)) (q (w 0xe4415a81da8723 0xc04015874d06b2 0xb2c15884370032 0x9e200cc7df0572) (w 0xd3213cc257057a 0x1400583e707da 0x2e0e682b10032 0x177c09883990aa5))))) (q (q (q (q (w 0xe043b0839d05aa 0x1d84340801985aa 0xac638d8160839b 0x6da15cc2bf058d) (w 0x1b409d42c780da 0x53c70242cb8586 0x53e15f813b1a32 0xa5a15fc66b0509)) (q (w 0x62a16ac17d0416 0xbdc67a418b887a 0x2600484ac869b 0xd6603682cd07bd) (w 0xe461988679051d 0xb7a075c59d01d5 0x60c14b4397866e 0xe6e15989968733))) (q (q (w 0x2fc4e6831f1aa1 0xc94525439d8cd6 0x266c17b8373089e 0x39414d43a180a2) (w 0xdc46387ef0742 0x1efc029839d09ea 0xc7c31b862f01c6 0xa6e05a89cd1aa2)) (q (w 0x15621d0c2f71335 0x3ac1c183ab830e 0x6e21d8c38d118a 0x221410c884f0586) (w 0xe84166899b06f2 0x1adc4cc88c5026e 0x19441d888bf0e12 0x394409805f117a)))) (q (q (q (w 0x18dc46f839f0536 0x1efc18f862f0c66 0x14c6a884c101c6 0x22b401b88c7073a) (w 0x13d401580b5139a 0x15c41d5894880bf 0x394409805f0abe 0x13d401588bd0536)) (q (w 0x18dc319862f00a6 0x2d44e68d51063e 0x396159899a80bf 0x267a02fc39d00be) (w 0x364161884f089e 0x2d4036899b01ca 0x76a072c037118e 0xa6e2b882b505ee))) (q (q (w 0xad40d080eb1189 0xe7614d88670ae2 0x3ae2b882b501d5 0x22f4072829b1335) (w 0x39601b88c70056 0xa2c4fd81a7048d 0x1edc20784890906 0x91e28c816f183a)) (q (w 0x2c3df80e10e15 0x59c73d8647145a 0x2d042bd838d017a 0x91c45f83c10d02) (w 0x194436488c10ae2 0x22b4338802b117a 0x17e405a866b0832 0x219c156805f088e)))))) (q (q (q (q (q (w 0x1e2205ec0e5000a 0xf0c1d6881b01f6 0xb24166835907c2 0x111c33580b500da) (w 0x31a407d812e81c3 0x188c15e827904ae 0x38405e884f0d06 0x39402f80b50fde)) (q (w 0xa1432586c280bf 0x2d4c1378137073e 0x4d4172859d0cd6 0x192c131852a817b) (w 0x129c46f8307073e 0x167409a82e5017a 0x19ac02f88c51cce 0x194401b88c701ca))) (q (q (w 0x23e401580b5117a 0xdc1ce88c680bf 0xf5a05ec02b117a 0xe94228804f0792) (w 0x12643fa404f9aa2 0x1594027869f1b3a 0x231437682b50602 0x22fc14d886701d6)) (q (w 0x13e01588bd118e 0xd3c0278d0b0769 0x219c37685e9109e 0x22f4075829b118a) (w 0x231c18080bd0056 0x13e01b805f0f3a 0xac45e82b50fe9 0x3863228976817b)))) (q (q (q (w 0x2f407085cd0491 0x372c2f4884f021a 0x22f414d833b10ce 0xdc463802b0602) (w 0x13c2af805f0f3a 0x1bfc0c88298809f 0x95c13c8c690e46 0x2ec0028683057a)) (q (w 0x2b3c12340bd8cd6 0x15ec45f80bd109e 0xbf445e8135118a 0x19c4463802b0c9e) (w 0x1b2446088ad006e 0x17c15b80bb0f3a 0x157c027800510ce 0x146460e884e81cb))) (q (q (w 0x15c401b88bf017a 0xdc41928b8e8323 0x20b410c869f0932 0xb6430a8d5100a6) (w 0x166c0c885df19ba 0xe7c1d283b717b6 0x1ac22c83e107be 0x4d429888c50ef2)) (q (w 0xac17e88bd0ae2 0xadc0728037118e 0x13c00280bb10ce 0x23e402f879d0fde) (w 0x1ae17a8d68809f 0xacc072c0bb01b1 0xab441e41918546 0x286c05d42478566))))) (q (q (q (q (w 0x92609a8a7b0136 0x213c09b81830595 0x26c76f89b704ce 0x213c161893284c7) (w 0x99e13589b70496 0x9be42782c301b1 0x4dc1b88219019d 0x27a46b280c702ce)) (q (w 0x274137824d019a 0x21fc1318267013e 0x92446282cd1182 0x22f459982fd115a) (w 0x1b401b88c70056 0x39616480e484cf 0x1b24036824704ce 0x2274027805f0f3a))) (q (q (w 0x12c2133c7bf11f6 0x99c2a289490056 0x9be03680d884cf 0xc1e1e281870a09) (w 0x132c67d80990031 0x1554482864717e2 0xc1c34086c90ede 0xeb404540998bbe)) (q (w 0x28a45f884690032 0x9bc16489f1064a 0xc1c03686810d92 0x6604c81670bbe) (w 0x19346a881b51451 0x64319866b195e 0xc1c76f809902ce 0xdc463805b109e)))) (q (q (q (w 0x177c47e889d00da 0x1a043df805f1cce 0x22fc343804f0abe 0x334335408b84ce) (w 0x3b7c04c801902ce 0x92446285df060e 0xe0c17e805b109e 0x2ccc0458671118e)) (q (w 0xac4568037117a 0x99c45f824711f2 0x1e7436488c10f7e 0xa6200cc04f00be) (w 0x78c57086d704ae 0xb0c16581b70432 0x1b4590884f030a 0x1a0401b88c705fa))) (q (q (w 0x6da045c79d0706 0xde476f82190306 0xb0c036819101b2 0x4dc10c81ae819b) (w 0x2ec273818315c2 0xac45e806d1dbe 0xb3446281350586 0x2524590884f019a)) (q (w 0x231c17e808b117e 0xac45e879d006e 0x36403481228117 0x33603281c480d3) (w 0x17c00c804f0115 0x22e1668e788033 0x238200cc01911f1 0x4dc10b41238306)))))))) (q (q (q (q (q (q (w 0x23140158e67117a 0x4d20c8c037118e 0x26c09a41b58152 0x153c6d741c5936e) (w 0x11740df83e107b2 0x173420a814900ee 0xeb401c811d01c2 0x48c76f800b197e)) (q (w 0x714427834f021a 0x23147338191036a 0xdc463830100da 0xac45e80050f3a) (w 0x7b461b86128073 0x6dc0dc816502ce 0xb3445f89490012 0xe40d086ed0486))) (q (q (w 0x19c4015806d117a 0x1402f88ad11f2 0x64433804f02ae 0x11ec4e882808033) (w 0xc046b840398cd6 0xad42b8804f83b6 0xdc463800500da 0x219c47c802b117a)) (q (w 0x22b447f891e80bf 0x644648037118e 0x61415c407790ce 0x157c2b88e671292) (w 0x9740a740e1917a 0x8f411b816503a2 0xe0c0c281b70276 0xae40c181988293)))) (q (q (q (w 0x22fc54c88c5059a 0x231c00287ef0292 0x1efc27882c1006e 0x213c00c88c9021a) (w 0x23e4015805f00ee 0x13a0a7c867115a 0x213c070814f056a 0x231c45e805f00ee)) (q (w 0x1447c80370056 0xb34131404f90ce 0x1d242ce80d9118a 0xa6c16182f70566) (w 0x232447c8401118e 0x22b445e804f0032 0xaf404880d880bf 0x149202fc15900be))) (q (q (w 0x80469c85a70806 0xa2c080862904a6 0x2a1c4a584870722 0x1a3c3288331055a) (w 0x27a42908a7c80ef 0x1dc2b880e505ee 0x23e401b88c70d1e 0x56445e8651115a)) (q (w 0x21fc02f884f055a 0x13c00c88c91182 0xaf4158862280bf 0x19c33580bb04ae) (w 0x17c02788f90536 0xdc463815b0a3e 0x213c2b8807680cf 0x56c01b88c700ce))))) (q (q (q (q (w 0x6446488c110fe 0x17a027c8ad009e 0x4ea027c04f00da 0x6da02fc1b91c76) (w 0x19e14b829d0a76 0x97414b817d03a1 0x6e203bcb0906ae 0x5543ca4091847e)) (q (w 0x39612f897681c3 0x361a0a7c1ab07f9 0x56e1128c051b86 0x148a0c8c407062d) (w 0x4ea0ccc18506fa 0x60c02e806780ce 0x24ec0d381ac8343 0x14642ea86cd1232))) (q (q (w 0x149a0d3c68f0cea 0x6b632d85a90286 0x1af4397840b0b85 0x199434c85b7052a) (w 0x80609b81ae836b 0x8de16685df060d 0x12c0e8814d0371 0x43477e404b82fe)) (q (w 0x38220bfc3150716 0x2a0c0c3810302 0x360068013002e 0x1bda009c20d0365) (w 0x177c2df8017940e 0x12e02581b0841b 0x8f622985bb0c2d 0x2a123c4f30019)))) (q (q (q (w 0x97602e825380ca 0x79e0f381ed0371 0x1aca131c25f04b9 0x29c16d4267829a) (w 0xaec18d8266814f 0x71c0d242678cca 0x1a64332874304ce 0x238a14ac2bb0262)) (q (w 0x6d400642b181a2 0x12c12981b8836b 0x2cc18c83090472 0xb24334825b06ce) (w 0xb2402c404b82aa 0x94e0b887ce8167 0x6215cc2351c8d 0x45c1c340198926))) (q (q (w 0xc941ae8e808583 0xe1c32f816b0496 0xacc34182c3022e 0x4640ee43078dce) (w 0x2a6c6608151070e 0x22dc08787bd060e 0x1ac1604119891e 0xacc08c806b8f9e)) (q (w 0xacc0b8806a8233 0x2b1447c8119091e 0x2fe476d8dc280d7 0x46617a837301ae) (w 0x77411a808b114d 0x86421982cf023e 0xbd40b58379064a 0x212c3418117070e)))))) (q (q (q (q (q (w 0x24c08787bb110a 0x22e159889b0dce 0xacc042811f0ee9 0x104429b85c6860f) (w 0x86430d81b903da 0xb343758cd715c2 0xe1c18388a708aa 0x22a403682c3022e)) (q (w 0x43c3dd408b8116 0x22c425888503db 0x218c045c89b11f2 0x534048406b80d6) (w 0x6941b1824e8123 0x1ef447882e50ee6 0xa544048a9b021e 0x2dc37386990cca))) (q (q (w 0x53605982c9158a 0x16741c382e30ca5 0x22bc2fc814d0f9e 0x53608b848f0166) (w 0x5c466b821107bd 0x22dc16684550dd6 0x1b405988af029a 0x1bbc458848f158a)) (q (w 0x846035848f0032 0x22ba127c2390371 0x123c39d85630166 0x772108c06b0422) (w 0x43c08f87bb02a2 0x229c108884b10c6 0xce20a8c21111f2 0xa561288691096e)))) (q (q (q (w 0x20dc06c81830fa5 0x1ac03681510592 0x14402f41518422 0x26ac44f40518276) (w 0x14409b81551626 0x115466b8359073e 0xb3410888a111f2 0x1ac164806d02a2)) (q (w 0x1b4164809100ee 0xb3410887e700d6 0x48400c405182a2 0x23e4090805080d7) (w 0xbb42cc870080a3 0x4ca03bc9650e7e 0x1b5c52e40918b3a 0xb0c16581b703c6))) (q (q (w 0x4ce0c2838300da 0x934159865f0581 0x14400c81331536 0x8f20a8cac50262) (w 0x1b640318529047e 0x1a040c285550c82 0x18e37583810bbe 0x732035c06b02a1)) (q (w 0x60465881d1005e 0x55433480db075e 0x1a04364851b04e6 0x22da017c2370702) (w 0x64247806b029a 0x1bac44381b4829b 0xbe098802e82a3 0x123c56280b70391))))) (q (q (q (q (w 0x34229820d0dd6 0x1bac0a8802f1502 0x5342ef83810d56 0x1ac02886810262) (w 0xbe03580050032 0x1ae1a781851a79 0x4ce02881310265 0xbc4c9802f0115)) (q (w 0x1eea045c8f90a12 0x57406282e511e2 0x4c43328d3b0272 0xab447c808b00a2) (w 0x31601781331096 0xcbc0628d451151 0x45c08783870f76 0x4cc42588f9055a))) (q (q (w 0x1443140c5805e 0xbe045802f018a 0x58a045c01d10c9 0xc942ff8da30b36) (w 0x8c46058b5f0b92 0x270469740c58dce 0x84c2e485ff0b36 0x1b9c1188e81145e)) (q (w 0x1a0c06284f70272 0xbc15a873b0ad6 0x58a099c865116e 0xc941ab8da30b82) (w 0x1b9c06285290266 0x219445b82b50262 0x1a0c017873b0ad6 0x1f3c64a82c0818b)))) (q (q (q (w 0x123c0908a9b018a 0x5dc01782b50032 0x48445b88650462 0xbc15a848f0032) (w 0x19842de81f0818b 0xe1c05087f08267 0xb3c0998117115e 0x1b9c2b982b50126)) (q (w 0x34ec017848f0272 0x8c415a83788143 0x28443287cf05ee 0xbc24780190242) (w 0x692050c0ab018a 0x19943a1893f04ea 0x194a062c6e70d32 0x3143e782e30b3a))) (q (q (w 0x16445781170f36 0x284098884d057a 0x16624780190242 0x484432823102ed) (w 0x640248059091e 0x108c68d4059805e 0x16602c80aa8143 0xabc12684170fb9)) (q (w 0x45c3cc41338ce6 0x14d429b803a8273 0x1d0c35985510d7e 0x95c15e80c5014e) (w 0x98434c86e70d06 0x3b8126 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,1581108),(3,2150148362716445149295238034014212),(4,1044961571682451589),(5,9798992004),(6,14631420108),(7,1144053406526529648),(8,140195249438784),(9,7084346956006177234985),(10,127008962437172),(11,42540468501084985392467753092034994338),(12,17114595413),(14,9408978994406239936553),(16,1459212463857246217),(19,16980287575),(20,172883050861813886856789872507386627129375),(21,1876181),(22,127557309087877),(23,17114497064),(24,139103053717600),(25,1736897),(26,125359158239381),(27,16980377696),(28,4320673236011461069780877308756020),(29,5172640920344384807588889833521204),(31,4612172442925030350868),(33,279253966913970183),(34,631424986976139907661324083286),(35,262464748901864310168371920935),(36,15099961385),(37,8892362056913650090024),(38,127557309071495),(39,1835104),(40,140203169316904),(41,117112150016204),(43,3099219652964123844614),(44,140203840405589),(45,8523355129390428037185),(46,9195020328),(47,574473698252265853157117050920),(48,9408911459111648346271),(49,631422266339584894192486891560),(50,9195003944),(51,74357498024312843367677992),(52,67706930276892741576327208),(53,1148544911525994536),(54,1122344),(56,8707854109071897763973),(57,72845898136035275568423069),(58,1139543212245655638),(59,1182062010135729149805757042325336450314321924),(60,144296673280162957671179105701973771796520),(61,5476443726140886604736308961148934),(62,1148557007093506231),(63,1153061708313116883),(64,8781650092015765151889),(65,38387453520367191903887401),(66,4612194960923167006737),(67,21103725760616665366321801553984733228),(68,5132046386948660105942762339450932),(69,9408978935580891455529),(70,14352044306644888641580),(71,8449478081103512485940),(72,4612194980717127966749),(73,140204712927451),(74,1148550411231813822),(75,127005875036212),(76,347129889829859646064650741569490443730984),(80,34155991687212011436384297),(81,14295695493),(83,74357940782199960312635444),(85,16107044949),(86,9003002016996808245361),(87,139652204838999),(88,86321663098964),(89,125899853168680),(91,5771894841),(93,14295408692),(94,631425590848641303079366852649),(95,117108525670452),(96,990909028358987828),(99,1182079706313987707294388861906935219560267780),(102,117110337478696),(103,8560081975006121230376),(104,105561505751093),(105,572022030372134943),(106,67),(107,292763116192899092),(109,1099010815733571789),(110,36874525164759746403885085),(112,8449437548705657290792),(113,1148538315798208669),(114,140200686051475),(115,21104030011616605038728964089338888248),(116,139101106503744),(117,7858875987482875699241),(118,55617339782623201795563614),(120,572017632325672991),(122,4685968426419123314710),(124,633901773896658352168087757010),(126,572019281391788079),(127,4685765759488022192157),(128,37783433390964441904250925),(129,572025878461734959),(130,35061062630344910472355885),(136,65134727669258640914445609775531671598),(140,144296506416724676044474446702648722956294),(145,1148524020133584936),(146,626471412470813048267707555908),(147,56631627399206),(148,9335178530960543686844),(149,15100198942),(150,117110202990646),(151,8117526749872475127860),(152,163),(153,2150192929464553828238399742648326),(154,64380760693736904388812860),(156,123709285892124),(157,8560118003803140194344),(158,35738288988177),(160,4686036001857030864941),(163,10773132750418941878276),(164,4685801177438910023809953220173864),(165,9297978754047796494389),(167,1405117108963969702188357307325834837925150764),(168,631425893670518140978838388788),(169,90718635196456),(170,125905154768936),(171,12953526312),(172,1876192),(173,8194385665763478749768640075472934),(175,774709854475821097),(176,1026915284114505769),(178,1026915284114505781),(181,292768064398073885),(184,1139543211976081473),(185,4685936896273862246447),(186,139653077254174),(188,120960574742580),(189,5963285945831437142467741565132836),(190,100617059360808),(191,633902076238582026893346078893),(193,100616522227752),(194,127005875298344),(195,127004801294376),(196,16980410468),(197,508960090381475871),(198,15089999660526313381934),(199,819750800901324841),(200,33853944789828779494457388),(201,14227783744),(202,1080992019110461481),(203,12952715294),(204,1040457421293019176),(206,2854842515468004562997050579441383273061908533),(208,9076843020546001133608),(209,3209999211993493839903),(210,633901773896676373164203671724),(211,172884213733463819398723349341585698930732),(212,21104030021522241120941442157502808129),(213,38085258954455229361668140),(214,4612154448320548741165),(215,6789194543930004275240),(216,8560118009300832780328),(217,7084346957107567919145),(219,8560118009300832550952),(220,8560118009300698333224),(221,562985691710414901),(222,4612194985665198686249),(224,121508719485053),(225,17047388286),(226,527400239836867544817705869365),(227,1031427681042202664),(228,42540468498610616581878997418280230968),(229,292188910518474554870438731817),(231,160627567726430197933219007417690433306628),(232,102266259734690),(233,5192920853160968408155732638793927),(236,38388006918186353922859061),(237,527400239504812618151795007529),(238,14228258832),(239,4169459613796068098093),(242,105016045478050),(243,8744801627218558124072),(244,139649050722388),(245,33854018585813373099032620),(246,123709285892126),(248,9408979022453854183644),(249,37480722248666069948809260),(250,9335137992516583211094),(254,17614360195764928077464281604348329988),(255,292764765124894749),(256,6789194543928124440613),(257,139104327958615),(259,16107044961),(262,5192928283823850728894325843427490),(266,7822284264151601283133),(267,4612194982366663901220),(270,1148550411231936732),(273,1416263395516112242652503687298147957785083948),(275,125899853185076),(283,1148550411633877032),(284,132503030849576),(285,15100198940),(288,5111763979158803083382923770331311),(289,132504104607784),(290,657599221734539361),(291,1148541615004565708),(292,527400239947588543308628459576),(295,72846340749790158718566440),(296,508963389520404559),(297,8892344070000716988481),(298,9335056925524267483222),(299,12282388532),(300,64078898182728516469686337),(301,1098979475155214388),(302,9799016488),(304,15101280465),(305,100617327550504),(306,7822131125821352108097),(307,1139511322648936488),(311,12349243432),(312,563017030543646797),(313,1085494519158644788),(315,35667149065325183559467055),(316,117110606323764),(317,9445881510652964102334),(318,846777896022474804),(319,10671013904),(320,9002857885867223187508),(321,9002839868169239298100),(322,9002857882567748780084),(323,9731489822),(325,279253966913847318),(328,1139543212849668321),(329,30240126844950),(330,1393964012610184678996107055398455236737867780),(331,104465954168998),(333,7858875980883390013481),(335,572025878461734974),(336,16980033590),(338,139098824826910),(339,1035953269224841246),(341,572019279445549097),(344,138551350878261),(348,4169459613798484156433),(349,101717106917416),(350,12416639028),(351,7859159749997756579892),(352,15101231132),(353,12416639016),(354,959370087072161844),(355,1044936280432230440),(356,12415565864),(357,1044935730005311528),(358,16175145000),(359,119860996194508),(360,8322211907),(361,68726725247036),(362,828762948629815336),(363,21104029996757999467943174895263260718),(364,1044962121102794887),(365,74357940782199960312643636),(366,9408879933364500881543),(367,38388006918186353922916405),(368,8322375767),(369,864776898751414333),(375,571987392802971689),(386,116010758864948),(389,139100906020916),(390,77078356138405333248000157),(391,4169428067157797052452),(392,702608825232367669),(393,4686035980413466746921),(395,33853944789819433645621292),(398,139100905775156),(399,1098998719897116820),(400,7084401006900166230069),(401,73751264200020963558432829),(410,277332120254960645426268094510),(414,572022030170808351),(416,1148544912465322129),(419,17047486590),(420,9076843046387410665607),(421,38388006967747942472499229),(422,562985691240636436),(424,292764215100563473),(425,38388006990243397869436975),(426,860288145685758111),(428,132505111412776),(431,16980115520),(432,34155991781786502891438121),(433,864796144030818462),(434,4169459613798752854093),(435,132506789388328),(439,131956495745088),(442,292766964886347793),(446,128108608659496),(447,15638241320),(448,132506789404712),(449,15638257704),(450,105559827841088),(451,14228357148),(452,58034601211620937035071528),(455,77380661366775036320866470),(457,1491011),(458,797172872333721656),(459,38388006918186353922842655),(460,855785096552177704),(461,52782329962549),(465,1459212463857246212),(468,797206957395476511),(473,1044962119492493487),(477,572025879400980509),(478,1468220762757849094),(479,1468229558850871302),(484,126457663250566),(489,563017030409134125),(493,122105418783585938866307116),(497,15100198928),(501,4686036006804967432240),(504,7748456757111532191891),(506,6161743979463638966325),(508,524934333912740868483287810103),(513,563017031415865413),(516,3173132747642929340457),(519,35062649252997781944344614),(525,1468229559052197894),(526,38387896309805347112812623),(528,35667370430758769427996751),(537,9445881522749001294014),(538,1139543212379906212),(550,4685981960860659916841),(551,4611978783193183985695),(555,562980193548083220),(560,4685896363877215756310),(562,4612194982366663966756),(566,125906363392052),(570,869298643609600052),(572,120960574849172),(574,72544109479557728331432071),(576,1130537661654278292),(587,4612109407376003186714),(589,3209985700644520271879),(596,47283362578492),(606,1013431426018943123),(612,139102516387973),(618,14295867549),(622,139648580722783),(623,17047142519),(625,8855446083207178076304),(641,1013427027972497541),(654,15436906723),(660,1148541615004549206),(662,563012082002665501),(664,4611978783192244264977),(665,16912449588),(668,711616024487100471),(670,132506520756388),(673,21103644531929143198848045331077283846),(680,9002857885867223064628),(711,522476387627212836),(713,120960574447668),(714,563013732343971899),(725,901258132033129809411611992108),(726,125359425880092),(727,571992890830938165),(730,33854018585804027250196524),(732,1148550411634614448),(739,1135037413527748780),(742,1135030266232430748),(747,16107708528),(749,13503584177088541343790),(756,454896551404675113),(758,572019281996062765),(759,126458937524288),(762,4685981958661636407358),(770,76473782561672966346342588),(771,571992890495279121),(784,69826371108926),(785,117110270623796),(806,1085495067840979080),(820,16443547700),(821,16443416628),(831,120960574963764),(836,73752592523264795073478720),(837,123709353992340),(846,31435871780643096209276935),(850,15099740188),(853,1148550411634614491),(854,9408979012007419551796),(856,131949717749847),(857,9002857885867558862900),(858,572024230267854903),(865,117112082825268),(867,986388934245384339),(872,4685896368825085386774),(875,140200551833772),(879,1153061708313116862),(887,1884279),(890,508960090515800081),(894,9445872477611964604468),(896,1787965337157812228),(898,1751958533056086060),(899,12952797270),(903,1148557009375518910),(904,3318031),(905,508942495577874461),(906,14228373534),(908,4685981937218005426217),(909,9002839868169843277876),(910,3252519),(912,1769972931565568044),(914,1783483730447679532),(915,855785096552194183),(916,1819512527466643500),(917,1842030525603495980),(919,1139514621251829812),(923,3318087),(925,15436775526),(926,15302557796),(928,3318097),(930,16980426854),(932,69827377856572),(935,1148557009375371469),(940,1022420481855488052),(945,15099723792),(947,1139527817807241268),(948,77077802650515278864507046),(964,8117526748222268145716),(965,134698496589876),(971,77078356138423475189858356),(982,1044962122311065735),(984,1148557009375043636),(987,495452590638030889),(988,4685981960860659482665),(999,16913170556),(1001,81922609545268),(1002,117112082309172),(1003,1148550411231920335),(1006,262463237633904823839481896966),(1007,80273342496854),(1010,56631627014151),(1017,138553565610000),(1018,544757996422839463842226282537),(1021,123709756710964),(1023,9445872508951535780027),(1024,123709353992244),(1038,59380540940356),(1040,127006345191476),(1047,1153060607123234868),(1050,139100503121972),(1053,631425893485965129096285642804),(1059,7084410015748688412725),(1066,77380587593326032367927348),(1067,4169450606599229218833),(1072,32644834507256671550906388),(1079,1139543212245655728),(1086,132506655137927),(1089,292763115588919313),(1090,391848905400557599),(1093,4686036006804967137335),(1094,564544183855834512169514762269),(1096,135252682399796),(1097,16107044928),(1098,9335065928322052685958),(1099,995365345026801724),(1100,1134992872366907445),(1106,38387232159450402621153321),(1114,31435871654545605244936233),(1126,1736801),(1135,120960574849181),(1138,62129588150313),(1140,8302030245798761463872),(1144,292766964886462495),(1147,15033876534),(1148,1835220),(1150,1835093),(1151,572025877991710751),(1153,572025878662799391),(1155,5192928275054083547759193950183465),(1156,35665377961693286171402247),(1158,3210012722792375951391),(1163,101709120962600),(1165,9408979022452780179644),(1167,12952797214),(1169,9408979022454189686972),(1172,508967237945262128),(1174,123707943551006),(1175,15100018718),(1176,6442975262),(1179,101709120978984),(1182,1099002018432434381),(1185,38387748627738325342937126),(1187,9408979022453115945148),(1189,69827377872958),(1191,12952256540),(1192,81919253839900),(1202,262470492037476332793191841836),(1214,101710597357608),(1215,1139527817807241364),(1224,123709285892160),(1225,116554675683392),(1226,15100198976),(1227,6443155520),(1229,10536878144),(1241,1148557008301629628),(1243,32989040254996),(1254,117111746961556),(1255,97311141625912),(1257,4685765759488022167590),(1258,508942496047759377),(1263,571992890562445343),(1268,4279914871868275204132),(1272,4353724369459785146406),(1273,571992890495377446),(1275,132506654990502),(1278,69827377856604),(1280,8855464076159572877366),(1283,9445818464106941382829),(1284,508942496181977129),(1300,9408947493956786569375),(1302,3210026233591257939999),(1303,9445881522749001547966),(1305,38387896309805347112812591),(1312,139102516822173),(1314,7084252354570109820981),(1316,572017632325591071),(1319,572025877991792671),(1324,572024230469492830),(1327,572019281995980887),(1329,4686036008453026578461),(1336,3210026233591258038303),(1337,1148557009375502556),(1341,563017031214735420),(1344,77078319244940828349309135),(1345,69827377725500),(1347,69827377741886),(1351,16913170549),(1352,571992890830938160),(1353,572019281996005438),(1356,572025879736934494),(1357,14228570166),(1364,131956697014313),(1367,572024228724351007),(1369,105565330546729),(1378,14228652096),(1381,572025878662783005),(1383,463926292258414633),(1384,77078356133923176916361426),(1385,1085494518890414216),(1392,35737685065757),(1393,9297978754048064987190),(1396,9297978755151536250903),(1399,37783101282014371540017193),(1404,1148541615004549255),(1405,9445881522747256512685),(1406,633901773896676373164203933900),(1408,77380587588826834210037908),(1410,572004985123282975),(1413,571992890830946335),(1414,571992890360979485),(1420,122407650373614628820762655),(1422,4868228950718144921320380650922015),(1423,508942496181977105),(1424,35738154885151),(1425,69827377872990),(1428,1080989267109158966),(1429,1135039062794535017),(1430,131956832239721),(1433,16913301621),(1434,563007134804615245),(1441,2398328961401501245469),(1455,9445881522749001416894),(1457,292768064330965014),(1459,563012082607079492),(1460,508942496047759401),(1461,15099740176),(1468,132506520920197),(1469,35667149065325183895003177),(1482,9408979023552426025150),(1484,126459138875433),(1485,454893802491289620),(1486,1135032458007085123),(1488,572025879736918076),(1492,572024230804594735),(1493,9408979022453853921468),(1503,279807395833728110513388732462),(1508,4280113054993441464356),(1516,572025876515348536),(1519,562985691509096479),(1522,1026940575633997924),(1523,463926291520200745),(1524,3800484173536549052457),(1529,562985691710423093),(1532,3726494533608875991045),(1539,571992890562437161),(1543,119860593524822),(1546,77078356151936474907369655),(1548,571992890495377430),(1551,117110337675400),(1562,292764765796040735),(1568,14315123789751604518916),(1581,126458804101254),(1591,9408979015304142626978),(1594,4685981958111477899295),(1610,562996686424023069),(1616,62129655554115),(1618,1182079702824743913664042263677468453510365188),(1619,4685765759487887794205),(1622,1144046262788145329),(1623,1108018014988288207),(1624,1148545463832297679),(1631,14765695109),(1632,382841706145816605),(1634,1491063),(1643,1085495068646211720),(1645,9445881514501254660255),(1648,9335178530960543547549),(1649,127557308047429),(1652,292768064397975569),(1653,572025878461554743),(1655,1080994217999245484),(1656,9335137996365948010660),(1664,572025879736934462),(1673,292764215905869853),(1675,463901001410486280),(1684,16912449633),(1685,1148557009039925461),(1687,1148522370866495654),(1692,2576128491667288936085707345477676),(1698,562985691710423069),(1707,3726494533608876089364),(1710,17047535735),(1714,3726535067654991265837),(1716,4612068857384821760029),(1723,6442696732),(1735,2066274051777483743252),(1739,572022031244599355),(1740,4685864843627693793311),(1741,9445881521099398504638),(1745,4169256928723025199145),(1748,4612194960923569881133),(1749,17614340000011127101951973209923690502),(1750,105007723020344),(1752,262474118076930293647676858374),(1754,4169432591651031146543),(1755,4685981937218005229585),(1760,1035953271506542656),(1773,5192928284126082183797983338430668),(1778,77380661380295180246335647),(1780,1080989267780247616),(1781,123707943551004),(1782,15100018716),(1793,1144040764491153513),(1795,4685896367175817945126),(1797,508942495577776145),(1799,8744499848655498158178),(1807,628947897750361596845895303334),(1823,2576145827664243249198766473297964),(1829,4685981958110806810655),(1853,127557309087879),(1857,633901773896676373164203933905),(1880,139102516387987),(1888,127008962683044),(1896,123160269267102),(1905,123707272462390),(1910,262463237855265752723526688774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c01d8c351095 0x43c3dd813915c2 0x22a44c883690462 0x12402c88a70262) (w 0x2da201dc02f11f2 0x212c024889105ee 0x229c0178993064a 0x1a0c01d88f90a12)) (q (w 0x2da201dc0591096 0xec1bb40c585f6 0x23e402489910462 0xee02c802f114e) (w 0x28620d80a1077d 0x7b20a6cb350885 0xec02c88f9065e 0xce01988628077))) (q (q (w 0x2c6201dc0590076 0x28424684ef029e 0x5b40c687290e72 0x189c315816902de) (w 0xbac0658a71145a 0xec1bb89928143 0xbc47c80490a12 0x8c44c9403b80b2)) (q (w 0x229c47c85090076 0x211201dc02f00b2 0x2346204059800a 0x1e01e8006811b) (w 0x6424782530075 0x53e0f1815e807b 0x5a0aec04906f1 0x177c6cd85b90af6)))) (q (q (q (w 0x224200bc4550dd6 0x2134341815d05ee 0x123c0178325007a 0x123c2fc80110032) (w 0xd343e7403d8076 0x7c6528075011a 0x66c0208629115e 0x5bc48385490f6e)) (q (w 0x17242ef873b1a2e 0x22cc3de84fb19b6 0xec3758325065e 0x12433982890726) (w 0x17e401e8011005e 0xf601d8019091e 0x4c42b580170e75 0x420aec03b005e))) (q (q (w 0xde20b1c5f902e2 0x1240b187cf05f6 0xf42fc8011005e 0xc9400c848f02ba) (w 0x6402483770076 0x123c2fc8011005e 0x14434403d8076 0x58e08f81dc82bb)) (q (w 0x6401e802f045e 0xec2fc848f0022 0xf60ad83da8033 0x1a0c0a884f30f2d) (w 0x5bc516889a82a3 0x5de17b81ca82b7 0x47c09c88830ee9 0x64017813102a2))))) (q (q (q (q (w 0x1e620a8c03b11f2 0x47c3ba81170a62 0xadc0a888a911f2 0x1eea0a8c019005e) (w 0xbc15b810f02b6 0x640a8884b11f2 0x281c08f81b282a3 0x16e42bd80170416)) (q (w 0x54445085df08aa 0xbc09888f90dd6 0x5e1b480190076 0x2642017c07102bd) (w 0x5e47c8019002e 0x6615982a91089 0xfa01dc4bf0019 0x2e4005403f8136))) (q (q (w 0xb34036864c80e3 0x29120a8c00d0173 0x7ec2da415b85ee 0x14f4039802e82bf) (w 0x78c0b2402f874e 0x4c40e84073836e 0x6ce09884748303 0x22520dac1310e5d)) (q (w 0x4c441d41cd8262 0x78e098835483a3 0xc320fdc13118dd 0x4c442a420b8262) (w 0x79609881e48423 0x23a109c1310f11 0x4c4044408f8262 0x8f60988de48113)))) (q (q (q (w 0x522025c1310095 0x4c410641498262 0x18e0988062841b 0x93404e809f039d) (w 0x3240618700813f 0x73e261800c8263 0x1202003c007033d 0xdf42aa419f8c62)) (q (w 0x248a11fc51b030a 0x131c10e420b8416 0x2eac0f381a484a7 0x69634c838303f6) (w 0xdec31e8ed11729 0x1a6448d80f915fa 0x7862d081e081f3 0x3360bf80cd02c9))) (q (q (w 0xd8430084ab1c7d 0x15bc11984410dea 0x14c1e18e7a82cb 0x19a0bfc2cd0172) (w 0x6140f3c29d04c6 0x7ee16186850702 0x82a038c0a900e1 0x60c038420b89a6)) (q (w 0x1a61618069052e 0x68606c81a100e1 0x37e27480df092d 0x98e1348eed04d9) (w 0x2352136c02b11a5 0x281c36b42758056 0x36c2157c0950bca 0x75c0ef43078086)))))) (q (q (q (q (q (w 0x77e342823e83af 0x1e6a11fc74511b5 0x1522184c7a7004e 0x23ba023c547008e) (w 0x22ea186c1c3004e 0xa8442d40118022 0x3a607488728543 0xacc32a81051521)) (q (w 0xbdc2d7410585e6 0xc6628c81ac862b 0xea0c8c32b0321 0xc1c4f9403b899e) (w 0x3c42643078662 0x664425400f90ca 0x17ac0304199913e 0x3b0446940619962))) (q (q (w 0x19544f485e9026e 0xce617088b28637 0x264219dc0170385 0xdc4cb848f004e) (w 0x18843128420869f 0xcc445986b5010e 0x18f4423819c810f 0x1d3c345893d01ee)) (q (w 0x7bc13085150a52 0x7c44a380930dce 0x9c33180311176 0x22aa049c33b006e) (w 0x4243d240f7802e 0x1f5c123419d8f92 0x131c08487cd04a6 0x12e410e41f18d16)))) (q (q (q (w 0x1e1c54084fb001a 0xb3401581f10f52 0x73a0cec68b033a 0xcac0d341cf8972) (w 0x12a418c84af096e 0x7c617b85631506 0xac10e8a81039d 0x4243cf41cf859a)) (q (w 0x4c4392421d8f82 0x167401f8134848f 0xb0c0f3403f85ee 0x22c42af81850d0a) (w 0x94e2b688ae83cf 0x3435581d91175 0x48456988650782 0x79c06a804f109a))) (q (q (w 0x7d445c80b900da 0x26520fac1e7009e 0x13c42688bb03b2 0x79c0fa801701aa) (w 0x22e40b8899683eb 0x22dc0fa8171809e 0xc6606a81d883eb 0xf7a0fac1f51161)) (q (w 0x8ea1aac3c1088a 0xac44d89951982 0x94c0f3804f109a 0x329c3de41e783ea) (w 0x43c3cd88bb03eb 0x484432811700c6 0x5c355815080c7 0x18c42681d91176))))) (q (q (q (q (w 0x1b4090835510ca 0x22dc458838101aa 0x13c1cd88b702e2 0x329c04f80d680c7) (w 0xcc4021824d01aa 0x329c095409f8566 0x13c1cd89970476 0x76604f823a82a3)) (q (w 0x211c0c38d2f1099 0x26c05a8071136e 0x2c0432582e503de 0x34ac3738ad11366) (w 0x17e41b4803f1172 0x22ec00b88af0736 0x22c44cb804f02a2 0x2e820a8c06303ce))) (q (q (w 0xecc70f418785ee 0xdf41618685030a 0x19b40ec41e78a36 0x22c436481e7109a) (w 0x18e0a880630bf2 0x18c45d802b002d 0x18e0278151132a 0x5460878a4f0f65)) (q (w 0x766031804f03f6 0x9c0ec81fb10b5 0x293c3e441d980c6 0x76447581e7821e) (w 0x766031804f004e 0x76445381fb1535 0x3b8a0ecc063091e 0x13c1b7804f03f6)))) (q (q (q (w 0x2ba460c41d983b2 0xc640138289021e 0x24ba0f7c063009e 0x484439823b91fe) (w 0x9c0ec804f03de 0x43c15241ef80c6 0xc643e781391a26 0x94e031804f091e)) (q (w 0x264a18cc1211589 0x123c0ec81ef04a6 0x43c3e041d980c6 0xb7c2ce833703df) (w 0x13c06a82f70e92 0x1e0c6db87ca84a7 0x9c129811f021e 0x94e1598063009e))) (q (q (w 0x19e342818500cd 0x3b8c16fc38300da 0x13a1aac04f126e 0x94c4984357821e) (w 0x18c1298355160a 0xea43dd425383b2 0xb0c0c2810f036e 0xd561c1806d0566)) (q (w 0x306403c848701f9 0x61c1aa82a10662 0x13c24788a301aa 0x94c44f899300c6) (w 0x1e6031848f03b2 0x34229820d0391 0x1bac34085df1502 0xe040fd885d0d56))))))) (q (q (q (q (q (q (w 0x97410041878566 0xa64125825f04d2 0xde41b98219064a 0x1a0417b82c3030a) (w 0x61c47688eb10b2 0x1f320c3c2b30caa 0x34355830d089e 0x1b456980b90782)) (q (w 0xd5c159848f01ee 0x1e407b8027030e 0x726031804f091e 0x72458e83570f91) (w 0x9c33881870512 0x13c247807901ee 0xfa0c3c2b300c6 0xacc15088511652))) (q (q (w 0x22644e741c98bf2 0x1b41c18117036e 0x9c0c282c30566 0x1f020dbc48f01ee) (w 0x2cac2b6810f089e 0x7242fc82b3004e 0x76624780f7036e 0x26c05a8899136d)) (q (w 0x1f0401f87ca8403 0x9340ec8a7106ae 0xacc0c381b70392 0x123c03c80f7004e) (w 0xb7a0c3c063009e 0x13c7718187126e 0x1aac00641b7830e 0x2b4c05c88750782)))) (q (q (q (w 0x123c07b806d0242 0x8360908de883b3 0x21cc0e2811702b5 0x18c027802710d2) (w 0x83402788930242 0x3dc0c381b703b2 0x18c027848f00f2 0xb1a0c3c02b00f3)) (q (w 0x77c21881fb195a 0x2a6c0cc82c3030a 0x66600b837d0a3e 0x43c1c38d130f75) (w 0x1e40cc848f022e 0x18c0278187091e 0x18c24781871326 0xabc57c83c880f3))) (q (q (w 0x2e437581cf07be 0x61e0368455059a 0x23740c389d511b1 0x43c3be87c3149e) (w 0x13c39d8745023e 0x1e411f82f70566 0x43c3e1419980c6 0x1e40cc8853110a)) (q (w 0x1e42f78063009e 0xb0c0334063809e 0x12440368383109a 0x18a033c54500c6) (w 0x6662a280798922 0x1954134805704d5 0xc1c0fb837680af 0x10c459805705ce))))) (q (q (q (q (w 0x2d8c07f810513a6 0x934159846f0a8a 0x9fa02bc0670662 0x1c3c45b8ae1046a) (w 0xbd41598dad1176 0x3fe03382f50a72 0x29043238cb100a5 0xe0c07f879b09aa)) (q (w 0x15b40e240ff9176 0x184514800c836f 0x2640b389f1064a 0xe0c03386730a12) (w 0x1c42ef80b90d02 0x151403180ef046e 0x1845a187bc80c3 0x6dc45b88bb0566))) (q (q (w 0x22bc07f88b905ee 0x1ef2030c0670056 0x1843cd810711e2 0xacc07f88b905ee) (w 0x1514031849100ce 0x1514031849100ae 0x198c37481a480af 0x22e418081b680c3)) (q (w 0x22ec00885f900c2 0x1e6c015806d115e 0x15c4328157022a 0x1862a280630922) (w 0x22ea033c1e90371 0x664426886500d6 0x2192030c05700c2 0x253a035c19900ae)))) (q (q (q (w 0x1842a280631206 0x15140318acb00d6 0x3340dc409980c2 0x3360ab82430de6) (w 0x10c70385d31b55 0xd0c52480d30052 0x15b408687bd09ba 0x22cc45c80cd0bae)) (q (w 0xac0368383115e 0xa24154809900d6 0x151403180d50caa 0x664030866d0d92) (w 0x1b40a4884c80c3 0x18449b88650056 0x18a02bc0570332 0x15e02b8545119a))) (q (q (w 0x115c5fc809d03f9 0x24b40d180cb1bda 0x37041c28519035a 0xaa423780d510da) (w 0x872030c02b049a 0xac32a819d0492 0x6ec0ea80c680d7 0x94035809d06f2)) (q (w 0x26dc44289e90562 0xaa406a86550402 0x1e403082f7049a 0x2f92030c057004e) (w 0x73c05c8a8109e6 0x157c7018563165a 0x15c248804f00c2 0x18601380790056)))))) (q (q (q (q (q (w 0x1ae3e5849106ad 0x9c0308873110a 0x1e6090804e80c3 0x33a030c49100c2) (w 0xb346528167139e 0x27a445b8137004a 0x35417b803f069a 0x146434e88b300da)) (q (w 0x158c12688651aca 0x184458802b115e 0x9615480570caa 0x9346b280d50231) (w 0xb9409240998552 0xe7c197862d0952 0x290446f87bd08be 0x26418484d3020e))) (q (q (w 0x219401288b90cc6 0x158c28c869d1166 0xaa432a802b115e 0x184458824d0dde) (w 0xfd40d7402580ae 0x180c36f8219064a 0x1dc1b2859f0b92 0x142c0c584d909b6)) (q (w 0x198c37480f9094e 0x50c22080911172 0x2fe43ee8777026e 0x1ef44cb8121023a) (w 0x4343cd85f91b6a 0xda40ab81150022 0x158c28c869d004a 0x22ec45988b1115e)))) (q (q (q (w 0x934015806d00c2 0x15c37780d50552 0xb4c0a28294804b 0x14645b3821714f6) (w 0x37b40ad88710b3a 0x1244027899b030e 0x21144398dc1070a 0x15c435886d10ea)) (q (w 0xac013802508de 0x2be462d83de80c3 0x124402781cf08aa 0x72442c82cd0172) (w 0x9c012805710ba 0x1de030806d0056 0x1ea411a81870f49 0x19a048c1170ec6))) (q (q (w 0x1b423782cd030e 0x143c3b440678586 0xee42a58167071e 0x1cac2e4875b0bb6) (w 0x2f7c1158519008e 0x1f243c088d111da 0x26401f888c8133 0x864158809100ce)) (q (w 0xdcc1bc832503f2 0xacc0158027004a 0xb0c08f806305ee 0x184248804f021e) (w 0x19e03b80570dde 0x19c70181871659 0x15c03b8491009e 0x682033c02b004e))))) (q (q (q (q (w 0x1e0a03bc2c300da 0x45c08f87a71c16 0xb344758491009e 0xa84477868300ee) (w 0x9c012806100ce 0x19e248804e80c3 0x18603080918242 0x305204cc6630415)) (q (w 0x29cc57d83210a3a 0x10cc12a860500a6 0xdcc1928b5f145e 0x1b9404c879b05ea) (w 0x219415986830e9e 0x1a2063c6990cc6 0x8d419287770216 0x1e6c17a8ae106e6))) (q (q (w 0x22e40498509183e 0x157c16688b7007e 0xac0368077115e 0x1a0c02b88650566) (w 0x18442682c31176 0x138c1ec403f804a 0x1f42e640698792 0xeb465f811d00d2)) (q (w 0x1f7c12e85f9022a 0x48c09080e50022 0x22ec426803f06d2 0x9602b802500c2) (w 0x24b401fc33117e5 0x124402788ff0032 0x5444224019804a 0x94248804f0032)))) (q (q (q (w 0x2c1403540198122 0x9400c80270542 0xe2403982ca8033 0xb3400480d90152) (w 0x24bc2788a9910e2 0x1b401582c30512 0x94248804f00c6 0x88a00cc01900ae)) (q (w 0x8ac19585a7095e 0xdcc3a48a830442 0xacc34780d506f2 0x1f143c387650f82) (w 0x43c0ad8019149e 0x18c0278117023e 0x244012802b0922 0x1e9c65387ca8033))) (q (q (w 0x12440278117021e 0x6401288730566 0x1e6a00cc091004e 0x7c458587bd020e) (w 0xacc17b802b115e 0x22c4459802501aa 0x1e6a030c0570032 0x219438381151596)) (q (w 0x18600c802500c2 0x2c607844702fd 0x3ac4520831f116e 0x172c05a84c9139a) (w 0x27c08280870612 0x5cc2b186630dde 0x22bc4588025049a 0x18445c82a90056)))))))) (q (q (q (q (q (q (q (w 0x91a031c0570032 0x2fe406984610286 0x1e6c3de84dd0fba 0x21944cb8115021a) (w 0x14640b9869d00c6 0x93401588af0ac6 0x1b2437780d50552 0x15c45888b3004a)) (q (w 0x2a412240638032 0x28c06c804f0306 0x1ef4192810f052e 0xacc17a8ca70952) (w 0x1b460f879b004a 0x18403182a10586 0xb0c07640698032 0x265c007810d09ba))) (q (q (w 0x22bc2b1806910ca 0x22e403182a10056 0x1b2400c88b100c2 0x2ba00cc057004a) (w 0x9602b801900a2 0x186549848b0be9 0x123c562810f04b1 0x9400c8491009e)) (q (w 0xe1c653871480c7 0x124401b8117021e 0x18c3e78ac50566 0x9604880250032) (w 0x45c08781f5070d 0x14445d82b311f2 0x64c00c802500ae 0x227200cc019004a)))) (q (q (q (w 0x220c00c40258272 0x1a5c17680dc806f 0xa3c09980c30a86 0x35412683431212) (w 0x14600c82b50cda 0xad446d8be911a5 0x9c3e540578032 0x2fa40c440638f7a)) (q (w 0x6415a8057047e 0x1ddc089830880af 0xcbc1a88a7102d6 0x1a61268019056a) (w 0x22bc08383110bd1 0x2262035c02b0032 0x1ac013831b020e 0x6415a802b00ae))) (q (q (w 0x11bc074806900c6 0x45418440578542 0x22ea028c33900a2 0x124445c80698116) (w 0x1461b4801900a2 0x10c0b680070525 0x2fe413182ff013a 0x1e6c09f85e91736)) (q (w 0x195401581070312 0x93400c82b501aa 0x6417784911172 0x1e02880630672) (w 0x1c694802700d1 0x15c1b482a10032 0x22ba003c05700f2 0xbdc2f480438056))))) (q (q (q (q (w 0x1c248801910ca 0x4aa028c50911ee 0x19544328177065e 0x2746bb40578032) (w 0xcb419389e90006 0x5dc53882f7069a 0x93400c82b50caa 0x1ae6f5804e80d3)) (q (w 0x115c099809d0005 0x24340d1833f00d6 0x1a4126849b01aa 0x344028804f00ae) (w 0x33140038019056a 0x34402b8069125a 0x1440278007198a 0x211414d812c8007))) (q (q (w 0xe00380190006 0x4402180eb0031 0x1461b481971206 0x14202bc02b0f81) (w 0xac10e40518922 0xc028807880d3 0x1ae47b8051800e 0x4b408d814b03b5)) (q (w 0x1a9c00c82b500d6 0xe0288003000e 0x5c445b400791f2 0x144247813880a3) (w 0xd3c19881cb05ea 0x6432a8cc50f9e 0x1c0e185091536 0x2652035c003002e)))) (q (q (q (w 0x1c0e18a9b062a 0x1ce0358003002e 0x1cc247803f1325 0x1c28481c300d6) (w 0x2a6c00b8019056a 0x1c644ca403f8006 0x1c0e1803f00d7 0xad40018a9b002e)) (q (w 0x2c140f6403f8032 0xfc24780170386 0xe0018a9b000e 0x57a003c02b1135) (w 0xbcc1cf841917ce 0x14c06980f113be 0x135403187f511be 0x19b408384d31482))) (q (q (w 0x18a01fc019056a 0xdc58687770216 0xa24007803f0f36 0x62436488b90006) (w 0x13c44d88b9000e 0xc9438780c6800f 0x2643cd82f506e6 0x1c45d8011003a)) (q (w 0xc00c82b5116e 0x1be2003c89b1172 0x13540cf8afd022a 0xac33180b509a6) (w 0x1c742fd817a801f 0x189c3928a590d96 0xa246ab8d8f10c2 0x4fc15a866d0006)))))) (q (q (q (q (q (w 0x3cc0f0401d8032 0x1bd40b2823300de 0xd1400e811d0eee 0x35406984e50052) (w 0x219409f86551166 0x7600c866d0e26 0x219400e810d00c5 0x624007879b0e26)) (q (w 0x13c45c80190056 0x8fa007c6c90bf2 0xe7c0c482dd17ce 0x11e4015864700a6) (w 0x6452084d5015a 0xc2426980b50cc6 0x226c00788bb0006 0x62200ec0071172))) (q (q (w 0x1c4c00e40298056 0x1c00788bb0116 0x1e44d88b90032 0x2b843cd400f822e) (w 0x26540288231001e 0x1e00c80070a12 0x11bc160400f91fa 0x58a00ec00f000e)) (q (w 0x3c4ca801d006e 0xdd2003c00708de 0x1c17b8019056a 0x760898776801f) (w 0x2192007c79b001e 0x3e007879b022a 0x1c021829b0031 0x1c5658010807f)))) (q (q (q (w 0x464328707001e 0xfc0088aef0085 0x3c1808019056a 0x35a444d4011800e) (w 0x1c00783010022 0x19c003c019056a 0x461848117001f 0x3c14d802b0b59)) (q (w 0x1a008c0110032 0x37b4007403f8922 0xdc3f940118022 0x44003802710e6) (w 0xc5a031c00f0242 0xd4c25b81ff17b2 0x1c33883bb1506 0x1be1808019056a))) (q (q (w 0x26c279868b0019 0x189c34680d70dba 0x1c1404a874b0b56 0xca41928333044a) (w 0x43c02b8d4515c2 0x1a0c01382b10dd6 0x4841c2806f04ea 0xc0400781db091e)) (q (w 0xad4003801100c6 0x2342001c0030032 0xc040ed80030056 0x4400c82b500c6) (w 0x44031830116d2 0xe12001c019056a 0xc040ed80030242 0xad4003848f00c6))))) (q (q (q (q (w 0xe00780110032 0x9401b8b0d16d5 0xc28480171156 0x3e0078007091e) (w 0x3c001803f1325 0xa2001c007091e 0x1e00c80030ae2 0x6400185710085)) (q (w 0x376a008c491001f 0x247c1c240258dd6 0x9413a831311fe 0x21f422a80710d16) (w 0x157c0158aa91732 0x15c4003826d08de 0x13c00780190006 0x293c13a40298022))) (q (q (w 0x1c402b868b004a 0x2e6443e845500b6 0x4841c2802b1552 0x440278029025a) (w 0x11bc003826d001e 0x6400185710abe 0x21ba007c8cd000f 0x80c5bc8435029e)) (q (w 0x8fc007804f00a2 0xc2b585730f9e 0xba008c0070032 0xc62012c5b308a2) (w 0x13c54d81c30626 0x5c00c8011001e 0xc2b8873d000e 0xe5a014c0070032)))) (q (q (q (w 0x2b1400b81c301aa 0x3c02780110242 0xc00c856b000e 0x18d406d8c0e805f) (w 0x32bc05283f10d8e 0x22dc5bc800b0d0a 0xa428d87ad0ae6 0x1c007804f0e76)) (q (w 0xc2af80190ad6 0xe1a017c02f0f7a 0xad444d802f192a 0xbe00380190022) (w 0x12f43638025059d 0x2c3428caf0162 0xbc24788a716f2 0xa428d87ad0ae6))) (q (q (w 0x1c007804f0e76 0xc2af80190ad6 0xe1c29881dc804b 0x48456282b5004a) (w 0x13c00380110032 0x293c3dd810b001e 0x484562802f091e 0x44007804f0386)) (q (w 0x1c39e8007002e 0xe00c80030ae2 0x1e001831d19c1 0xc743b3864b057d) (w 0x1a007c003017e 0xc05f84d3033e 0xc18587fe800f 0x6600180b28023))))))) (q (q (q (q (q (q (w 0x66c1258137057d 0x57c2da816913a6 0x39c08082e505d6 0xe4c4a5858d114a) (w 0x193c198868f0512 0x2846d140258006 0xa241c9832f1b52 0x118c25780de8053)) (q (w 0xde25b89fc805f 0x1c9a01fc003044d 0xaec0d8813b03ca 0xb22021c0030306) (w 0x19402f40578006 0x14240ac405b8016 0xc002886480bf 0x17412781b480c7))) (q (q (w 0x10d4678805b0eb2 0x554334825b06ce 0x229444d40658006 0x218c07b804b0ad6) (w 0x12e001802b000a 0x17410a83950371 0x19412d805b0a66 0x19a40aa83670592)) (q (w 0x3dc19882ad0a8a 0xac025800510c6 0xab46a2405b8006 0xa4429940658662) (w 0x16c04185c900ca 0x3dc156804b0f32 0x14431805f113a 0xa42025c0030056)))) (q (q (q (w 0x1bc400881810bc6 0x16e00182730a66 0x17c01581171139 0x19410a80e680cb) (w 0x12c19888a100b6 0x1443180f7055a 0xac45188a7113a 0x12e001805f0726)) (q (w 0xa0202dc0030505 0xc142405f8006 0x1be001827c80cb 0x51a039c003017d) (w 0xc33540778006 0x1f6001866880f3 0x2542041c00304ad 0xc33f40878006))) (q (q (w 0x24600189168117 0x25f2049c0030d59 0xc35940998006 0x27600181b28137) (w 0x1bf204fc0030d85 0xc38d40a18006 0x29600181b48147 0x1ec2054c0030f15)) (q (w 0xc3ea40ad8006 0x2c60018550815f 0x11b2059c003105d 0xc00240b58006) (w 0x2fe0018834800b 0x842061c00303a1 0xc41040c78006 0x33600185928197))))) (q (q (q (q (w 0xb6a067c0030589 0xc00a40d18006 0x35e0018532802b 0xc1206cc0030c45) (w 0xc09740db8006 0x37e001880081bb 0x1f4a072c0030ff5 0xc15e40e98006)) (q (w 0x3b6001821281d7 0x30205dc0030175 0xc04740c18006 0x2260018088811f) (w 0x25a077c00302a9 0xc0a940978006 0x3ce001817881e3 0x71a07cc00304b5))) (q (q (w 0xc07040ff8006 0x406001827881c3 0x99a053c003014d 0xc01c41058006) (w 0x2f600180bc8073 0x572083c003057d 0xc02c410d8006 0xe001808c80b3)) (q (w 0x1d2046c48f0031 0x7aa03ac0d7091e 0x2a1c4a582eb05f6 0xb8c53140e781ce) (w 0x1d432c8117070e 0xac00280170386 0x2ac0ac804b091e 0x83c0c0404b8096)))) (q (q (q (w 0x44148886f0142 0xac54d40118de2 0x92c032404b8096 0x8a410f872880cb) (w 0x147c002838480eb 0x6e410c83768143 0x28402b806d0662 0x2ae046837f01de)) (q (w 0x1eec0858ce903b9 0x5644c883311b32 0x44e015889b0156 0x12c089848f00d5) (w 0x282025c0ab02b2 0x12400c82ad091e 0x22ea00cc1590096 0x6419d404b802e))) (q (q (w 0x660158a9b0056 0x229c07483670085 0x38407f80ef0056 0x2a021c0190586) (w 0x3bc03e80b501f2 0x10a035c0190586 0xb540d74043811a 0xb0c077806b00ba)) (q (w 0x3fc052801902fa 0x2a3c0d4405d8032 0x21dc45180f70ace 0x6400a88a11136) (w 0xac021805d1152 0x5f40474043811a 0x3fc0158863013a 0x10e04680430032)))))) (q (q (q (q (q (w 0x24a43dc81d703e5 0x147c5b48c071b2e 0x546ae85690462 0xadc01580170032) (w 0xfa00bc5cb0086 0x23e201fc0190512 0x3ac453802b0022 0x642008c0190056)) (q (w 0xdcc541821b044a 0x1f3c19183790e92 0x3dc15b80eb0022 0x20c015807d0a3e) (w 0xfc24780190086 0x5c32781a88023 0x3dc02180110ad2 0xac45188771142))) (q (q (w 0x123c01f8019002a 0xfc24780a1007e 0x22c440e88ae8023 0x1834307839f0692) (w 0x37431e86470b36 0x3c4bf800708f2 0x4426980730166 0x3e657800c800f)) (q (w 0x27dc00d803b01d9 0x22c4098857b05b2 0x5bc22c86d10e4a 0xbe4174821b02ce) (w 0x2c2c4ef89430eee 0xab4459833106a2 0x5404c826e802b 0x2a1c06b80070612)))) (q (q (q (w 0x1ef426e83310176 0x1b244268865116e 0x226c456866d0726 0x56303827e800f) (w 0x2ec13740178132 0x226c00b80150033 0x1e0038865109a 0x1e406780b10015)) (q (w 0x5e078805a802b 0x9fa00dc0eb0031 0x2c2c1bc87bd045e 0x2dc08082e50036) (w 0x60c05280148037 0x4140f1829702fa 0x226a00ac2c30106 0x1e43280070036))) (q (q (w 0x3f411680c91b61 0x11840698c751286 0xcc427282ab13be 0x1ddc4598287055a) (w 0x213419882ad163e 0x219402780070cda 0x35c00a87bc8037 0xb945b48ba11616)) (q (w 0x4445780b70202 0x1c00d88651136 0x2a003c00511fa 0x22c06680530786) (w 0x5605c8cbf06b2 0x1a00dc1d30019 0xb3416340078922 0xd6c14b402b80ae))))) (q (q (q (q (w 0xe6201fc2c302fa 0x6fc0b040438586 0x39ec044818f020e 0x27dc1e0844700a7) (w 0x18fc23d80af0076 0x3a02ec0110c7a 0x11e43238467074a 0xb4029400f8116)) (q (w 0xf0465784470c92 0x174007803b13ee 0x9c06b400f8022 0x14e07d80c0805b) (w 0x234a02ec0a302c1 0x13a035c0110312 0x444574007800e 0x43452781ee80fb))) (q (q (w 0x1ac03e8011000e 0x1c284805080fb 0x39c13889648113 0x2a1c5d4842509d6) (w 0x2f6419b89df1296 0x1f4347866d07a6 0x35445980070256 0x732044c0630112)) (q (w 0xf04006407180e2 0x22405b80628117 0x23608b80068113 0xa943c38d450f95) (w 0x23e04483311b32 0x2663d98a4f0541 0x3cc08081c101ad 0x383c04d409d804e)))) (q (q (q (w 0x189417286f10d7e 0x2c2c3e780a90d1a 0x2743dd8a4f155e 0x1c247808f0132) (w 0x23e044807d0ca2 0x3a204dc10f000d 0x2940f1805f0086 0x20c3e780a9020a)) (q (w 0x26c047403f807e 0xe2021c057011a 0x23fc02c808301b6 0x2ec087868f0f6a) (w 0x141af8ac501ae 0x19440218039800e 0x10e02b808900fa 0x11541ac80df0115))) (q (q (w 0x4407282a70117 0x1c01380d7149e 0x27624783f9011b 0x23439d82df1535) (w 0x236003810f013a 0x2b146e080e50115 0x10c2b18005011a 0x22403e800700ae)) (q (w 0xd3c06b40438022 0xda046c5090117 0x36640f640378b4e 0x1c06b8027091e) (w 0x2fc087808e813b 0x35c04e82a101d6 0x224003807d0ae2 0x33ac27680248143))))))))) (q (q (q (q (q (q (q (w 0x96044807d0ae2 0x2ec012809b0131 0x10c05080eb0112 0x1c08b808e804b) (w 0x15c40038025021e 0x123c0f6807d0086 0x10c0508a4f000e 0x23400340258112)) (q (w 0x1ed2050c025011f 0x143c940ab800a 0x2c6002886c815f 0x224003823b00b1) (w 0x69a059c0250142 0x3ca05ac5190282 0xcd420c812111d2 0xcf4591802f016a))) (q (q (w 0x35400384f10206 0x19dc2b880370162 0x2bc497807d0112 0x10c00380b3022e) (w 0x2b12017c0a1004a 0x940178037800a 0x4402e805a804b 0x37c00d8358805f)) (q (w 0x124166845501ca 0x144c00a401b8022 0xb4353801b08aa 0xab404c40158092) (w 0x94003810f0112 0x9400a80888037 0x5f40154015800e 0xd402f402b8472)))) (q (q (q (w 0x35c37880c7014a 0xb6008848f0152 0x1c08782650111 0x1b466b802b005a) (w 0x1241518089059a 0x5400d8083000e 0x5401b401b804a 0x79c35840158036)) (q (w 0x6e00a8089000e 0x960798323112d 0x5600a801b1125 0x540038b1f07c5) (w 0x6e04d87bd066e 0x6a015cae31741 0x340400a401b816e 0x17b46cb8046805b))) (q (q (w 0x19b42e5851904ee 0xdb41f54035802a 0x1da016c015005a 0x18a01bc7050e2e) (w 0xcc4030401b8036 0x15b400d82ad01ea 0x1c04680150b96 0x2efc226404380d6)) (q (w 0xd41288a5f1b2e 0xb84168867704ee 0x542e5806b0ada 0xa9201ac01b0086) (w 0xd4024803f1c96 0x123c06b802701d6 0x10c1508015000e 0xd6003808d0036))))) (q (q (q (q (w 0x22c00d82ad0139 0xa7201fc0070a12 0x20c1618043830a 0x8fc01f82a10d0a) (w 0xc940654047806a 0xd411f823106ee 0x11c00a803f0542 0x3a400b800a808f)) (q (w 0xa8c0248097014e 0x1a140478369008e 0x8fc01f82a10106 0x1c24780a9006a) (w 0x36c44e9400b8036 0x149401b86290002 0x174c69c84031792 0x2a1c17582fb0b1a))) (q (q (w 0x15b44fe87491296 0x193c347801b0b3a 0xcc400580151116 0x541988a0900fa) (w 0x2b8c0848098802f 0xe4c00b8a010e92 0x542fc801b000e 0x5e008800b0d4e)) (q (w 0x1ea01ac08700dd 0xe8c01080010046 0xa7c1b586030886 0xb5c39887470e22) (w 0x163c5e4818d0e52 0x1c247850908ca 0x293c17d82eb0c9e 0x2c2ce868f1466)))) (q (q (q (w 0x542b6801b0cee 0x409b80348003 0x1d2420e82e505fa 0x16742b689fd1942) (w 0x19dc00a82c300fa 0x2c347801b091e 0x3ac01a4001802e 0x1c9438e817b026e)) (q (w 0x301c5ce88e50352 0xde417282fd05d6 0x42b98231018a 0x123c00a80170512) (w 0x2c32786a70036 0x4408680018022 0x6c0488038802f 0x2aa010c00b0c9e))) (q (q (w 0xd2c47f80af0212 0x6c00380b100b2 0x5c00a800b0726 0x40401940238002) (w 0x5400b8ba105ca 0x123c00080230016 0x45c01540018036 0x2c353801510a2)) (q (w 0x4400082ad000e 0x227c03c8024802f 0x2c327801b091e 0x5c04180010546) (w 0xc8c5d040238022 0x6c247801500f2 0x8c00b80830546 0x10a00ac0010016)))))) (q (q (q (q (q (w 0xb400a873b0d0a 0x2c00b80830046 0x1c00080490546 0x1c02480208017) (w 0x62000c00b0002 0x1e000833b00ae 0xec00684fd0185 0x1d3c37280ad047a)) (q (w 0x1c8400081108017 0x5e1788594802b 0xef200cc001068d 0x2b3c39b828b0fca) (w 0x1ef401e832f16f6 0x22cc328800b081e 0x5bc2b28865116e 0x1401380070cfa))) (q (q (w 0x15ec007400b81ae 0x1c45b88b10176 0x14559800b004e 0x6403580d70152) (w 0x3da005c2a1000e 0x1244457400f8002 0xc9c00a401b8022 0x4f400e4015865a)) (q (w 0x14640b7840f002a 0x5600385711166 0x39ec0c782090481 0x22c42bd89f70782) (w 0x106422385e5002a 0x219418f84d5001a 0x195c55986a700f2 0x1c0088cc500e6)))) (q (q (q (w 0x81c007801b0922 0x1c1718408802b 0x2acc00a849110ca 0x13c00c800f0016) (w 0x2e47b8005000e 0x1405d80eb01a1 0x64007868300f2 0x14c017400b8016)) (q (w 0x1e1200ac101017a 0x2c8429887cd0216 0xc3408b87a905fa 0x36443a88bb10ba) (w 0x2c02481e9000a 0x14e200dc0070002 0x14443282e3021e 0x140058509109a))) (q (q (w 0x185c0098438803b 0xd8c04f85c7079a 0x2542f28a8100fe 0x14375811f021e) (w 0x37c00684f704c2 0x4e008800701ca 0x1f24298810b0f01 0x21643d282fd1642)) (q (w 0x9c06b801310e2 0x45c0028049003a 0x4e003801b0016 0x1b5c05e851304f5) (w 0xbc05180310a06 0x20c07580d901e6 0x45c05d80790026 0x1c005801b0a12))))) (q (q (q (q (w 0x23a4344400b801e 0x7a406c401380f2 0xf200dc0011156 0x2b3c02083bd0e6e) (w 0x5bc2078d1716f6 0x22bc32888b3056e 0x11200ec011000e 0xae42cd85c90252)) (q (w 0x9fc003869910ae 0xde41bb82e5064a 0xadc2b9823101ae 0x32010c0070d02) (w 0x38c26a87770682 0x9242ce82e310ae 0x1ef400e88b10042 0x21344578651186a))) (q (q (w 0xadc2b9823106d2 0x12440088007198a 0x6600c800b009e 0x40200ec573000d) (w 0x8c4010c37905ca 0x6400382b70016 0x2ec07580148033 0x56003808300f2)) (q (w 0x66000801901ed 0x1944186802902e9 0x235400d885d1176 0x124005801d11ce) (w 0x4400380010032 0x3a0c677804c8047 0x34ac03886990126 0x4403c86e7098a)))) (q (q (q (w 0x45c1718134804b 0x4400e88af0176 0x1a429680028057 0x3b409388b5094e) (w 0x241ef847d076e 0xc3c0148055003e 0x8c400e816f1a2e 0x23942fc8545032a)) (q (w 0x98406f80490cde 0x44000800701ca 0x214457181348007 0x7405d81170006) (w 0x15140ca80251666 0xac00380110bf2 0x6541b4802501ae 0x4400385f90a8a))) (q (q (w 0x6540118025002a 0x2c2fc85450cde 0xe00880070032 0x2600d84df0045) (w 0x4437380bb1601 0x1f04040877a802b 0xa41e085eb010a 0x7442888cb0f3e)) (q (w 0x6e00080070022 0x2b8c17e80290d49 0x3427b801b0492 0x7407280df022e) (w 0x239400080070092 0x35c1b48cc50056 0x1c2fc80151666 0x2c11880210022))))))) (q (q (q (w 0x2400180190092 0x18a001c00f000e 0x338a004c00300ce 0x151440e8b7b032a) (w 0x44003801d0bf2 0x1d040a685fc801b 0x87c11980750356 0x1c000859d003a)) (q (w 0xa3409b8064801f 0x6ac0b482050336 0x1064006800f037a 0x4c13082e50606) (w 0x1405d80e50492 0x5c28480b100f2 0x240248117015e 0x1674328801d0ce2))) (q (q (w 0x9c06b810d0016 0x1c00180f700c6 0x922002c0110002 0x2c00e810105ca) (w 0xc02c8049021a 0x240028011000e 0x1944031802701ae 0x4407b8003021a)) (w 0x1623780038002 0x14000848f0095 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h44 h60 h64 h75 h76 h80 h100 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u37 Z1909 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z335,Z4086,Z335,Z335⟩,Z1337,(R Z2169 u108 108),(R u121 Z3036 121)⟩,⟨(R u80 Z753 80),Z1519,(R Z2430 u107 107),Z3321⟩,⟨Z969,(R u80 Z1642 80),(R u100 Z2685 100),Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R Z1393 u75 75),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨(R u80 (R u76 Z822 76) 80),Z1547,Z2554,Z3517⟩,⟨(R Z1014 u148 148),Z1729,Z2766,Z3954⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,Z2031,(R u121 Z2939 121)⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,(R u76 Z1426 76),Z2362,Z3207⟩,⟨Z899,Z1571,Z2592,Z3668⟩,⟨(R u85 Z1061 85),(R u100 Z1797 100),Z2799,Z3973⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4066,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R u121 Z2977 121)⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,(R u85 Z1493 85),Z2390,Z3262⟩,⟨Z932,Z1599,Z2648,Z3868⟩,⟨(R Z1102 u150 150),(R (R u100 Z1870 100) u108 108),Z2838,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2889⟩,⟨⟨(R u80 Z399 80),Z4090,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1341,(R u44 Z2179 44),(R u60 (R u44 Z3068 44) 60)⟩,⟨(R u80 Z807 80),Z1532,Z2435,Z3327⟩,⟨Z980,(R u80 Z1651 80),(R Z2695 u124 124),Z3941⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4034,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1195,(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z489 76),Z4122,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u60 Z1398 60),Z2332,Z3178⟩,⟨(R u21 (R u1 Z842 1) 21),Z1556,(R Z2565 u178 178),Z3524⟩,⟨Z1021,(R u100 Z1751 100),Z2771,Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1232,(R u100 Z2044 100),(R u121 Z2943 121)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R u76 Z1434 76),Z2369,Z3211⟩,⟨Z906,Z1580,(R Z2616 u179 179),Z3756⟩,⟨(R u85 Z1066 85),(R Z1817 u107 107),Z2806,Z3977⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4071,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1310 u154 154),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),Z4161,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1503,Z2395,Z3294⟩,⟨Z941,Z1606,Z2654,Z3899⟩,⟨(R u85 Z1107 85),(R u101 Z1891 101),Z2842,(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),(R u101 Z1937 101),Z2906⟩,⟨⟨(R Z429 u137 137),Z4096,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1365 u155 155),(R u60 (R u44 Z2229 44) 60),(R u57 Z3111 57)⟩,⟨(R u80 Z811 80),Z1538,(R u80 Z2476 80),Z3388⟩,⟨Z985,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z496 76),(R Z4126 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1405,Z2341,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1560,Z2574,Z3641⟩,⟨Z1037,Z1755,Z2790,Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),(R u100 Z2049 100),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4144,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u21 Z1462 21),Z2373,(R (R Z3235 u64 64) u191 191)⟩,⟨Z922,Z1588,Z2627,Z3817⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z1856 100),Z2814,Z3982⟩⟩,⟨⟨⟨Z291,Z4075,Z291,Z291⟩,(R Z1314 u154 154),Z2150,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z677,Z1510,Z2401,Z3304⟩,⟨Z946,(R (R Z1628 u64 64) u160 160),(R u60 Z2662 60),Z3904⟩,⟨(R u85 Z1112 85),(R u101 Z1896 101),Z2852,Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4025,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,Z1958,Z2910⟩,⟨⟨(R Z455 u75 75),Z4102,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1389,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨(R u80 Z818 80),Z1543,(R u57 Z2490 57),Z3491⟩,⟨Z995,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3950⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z1215,Z2009,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z500 76),(R Z4131 u107 107),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1421,Z2356,Z3200⟩,⟨Z894,Z1565,Z2588,Z3651⟩,⟨Z1041,Z1782,Z2794,Z3968⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4061,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1268 121),(R u100 Z2056 100),(R u57 Z2952 57)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4150,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R u85 Z1481 85),Z2382,Z3258⟩,⟨Z927,Z1595,Z2644,Z3824⟩,⟨(R u21 Z1080 21),(R (R u100 Z1866 100) u108 108),Z2829,Z3986⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1332,(R Z2165 u108 108),(R u57 Z3012 57)⟩,⟨(R u80 Z710 80),Z1514,Z2417,(R Z3315 u124 124)⟩,⟨Z959,(R (R (R Z1632 u16 16) u64 64) u160 160),Z2677,Z3909⟩,⟨(R u21 Z1131 21),Z1905,Z2859,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4013,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1143 21),(R u37 Z1910 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1338,(R u44 Z2172 44),(R u121 Z3038 121)⟩,⟨(R u80 Z758 80),Z1520,(R Z2431 u107 107),Z3322⟩,⟨Z970,(R u80 Z1646 80),Z2686,Z3916⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1191,(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨(R Z481 u12 12),Z4118,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1394,(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨(R u80 Z827 80),Z1550,Z2560,Z3519⟩,⟨(R Z1015 u148 148),(R Z1734 u36 36),Z2767,Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1226,(R Z2033 u36 36),(R u121 Z2940 121)⟩,⟨⟨Z524,Z4136,Z524,Z524⟩,(R u76 Z1428 76),Z2366,Z3208⟩,⟨Z901,Z1572,Z2593,Z3670⟩,⟨(R u85 Z1062 85),(R u100 Z1798 100),Z2802,Z3974⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4068,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1288,(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,Z1496,Z2391,Z3263⟩,⟨Z933,Z1600,(R u60 Z2649 60),Z3896⟩,⟨(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),Z2839,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z2893⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R Z1362 u155 155),Z2188,(R u60 (R u44 Z3072 44) 60)⟩,⟨(R u80 (R u76 Z808 76) 80),Z1533,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3328⟩,⟨Z981,Z1654,(R u37 (R u21 Z2710 21) 37),Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,Z1399,Z2333,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1557,(R Z2567 u178 178),Z3525⟩,⟨Z1022,(R u100 Z1752 100),Z2776,Z3961⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2045,(R u121 Z2944 121)⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u76 Z1437 76),Z2370,(R (R Z3232 u64 64) u191 191)⟩,⟨Z908,Z1583,(R Z2618 u179 179),Z3810⟩,⟨(R u85 Z1068 85),(R u100 Z1845 100),Z2811,Z3979⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4072,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R Z1311 u154 154),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4163,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1504,Z2398,Z3298⟩,⟨Z943,Z1608,(R u60 Z2656 60),Z3900⟩,⟨(R u85 Z1108 85),(R u101 Z1892 101),Z2849,(R Z3998 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u101 Z1939 101),Z2907⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1366 u155 155),(R u60 (R u44 Z2235 44) 60),(R u57 Z3112 57)⟩,⟨(R u80 (R u76 Z814 76) 80),Z1539,(R u80 Z2477 80),Z3412⟩,⟨Z988,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4040 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z497 76),(R Z4127 u107 107),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u60 Z1407 60),Z2345,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1561,Z2579,Z3644⟩,⟨Z1038,Z1758,Z2791,Z3965⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4058,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u57 Z1248 57),Z2051,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4146,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,(R Z1470 u157 157),Z2374,(R (R Z3236 u64 64) u191 191)⟩,⟨Z923,Z1589,Z2641,Z3820⟩,⟨Z1076,(R u100 Z1857 100),Z2815,Z3983⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,Z1325,Z2152,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z690,Z1511,Z2411,Z3305⟩,⟨Z954,(R (R (R Z1629 u16 16) u64 64) u160 160),(R u60 Z2665 60),Z3905⟩,⟨Z1128,(R u101 Z1898 101),Z2855,Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z1187,(R u37 Z1959 37),Z2911⟩,⟨⟨Z459,(R Z4114 u107 107),Z459,Z459⟩,(R Z1390 u75 75),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨(R u80 Z819 80),Z1544,(R u121 Z2516 121),Z3500⟩,⟨(R Z1011 u148 148),(R u101 (R u65 Z1703 65) 101),Z2753,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1217,Z2011,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z501 76),(R Z4132 u107 107),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1422,Z2358,Z3204⟩,⟨Z896,Z1566,Z2589,Z3661⟩,⟨(R u21 Z1045 21),Z1785,Z2795,Z3970⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4063,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1271 121),Z2057,(R u57 Z2953 57)⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,(R u85 Z1487 85),Z2386,Z3259⟩,⟨Z928,Z1596,Z2645,Z3825⟩,⟨(R u21 Z1081 21),(R u100 Z1867 100),Z2830,Z3987⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4083 u107 107),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1334,(R Z2166 u108 108),(R u57 Z3013 57)⟩,⟨(R u80 Z713 80),Z1515,Z2418,(R Z3316 u124 124)⟩,⟨Z962,(R u80 Z1635 80),(R u100 Z2679 100),Z3910⟩,⟨(R u21 Z1133 21),(R u37 Z1906 37),Z2863,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4014,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1144 21),(R u37 Z1911 37),Z2887⟩,⟨⟨(R Z350 u69 69),Z4088,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1339,(R u44 Z2175 44),(R u121 Z3040 121)⟩,⟨(R Z776 u75 75),Z1527,(R Z2433 u107 107),Z3323⟩,⟨Z971,(R u80 Z1648 80),(R u100 Z2689 100),Z3917⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z486 76),Z4119,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1395,Z2325,Z3155⟩,⟨Z830,Z1553,(R Z2562 u178 178),Z3521⟩,⟨Z1018,(R u100 Z1749 100),Z2768,Z3957⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1229,(R u100 Z2042 100),(R u121 Z2941 121)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,Z1431,Z2367,Z3209⟩,⟨Z903,Z1573,Z2594,Z3694⟩,⟨(R u85 Z1064 85),(R u100 Z1801 100),Z2803,Z3975⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4069 u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1293,(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,Z1500,Z2392,Z3292⟩,⟨Z934,Z1603,Z2651,Z3897⟩,⟨(R u85 Z1104 85),(R u101 Z1889 101),Z2840,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1158 85),(R u101 Z1934 101),Z2896⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,(R Z1363 u155 155),(R Z2196 u171 171),Z3105⟩,⟨(R u80 (R u76 Z809 76) 80),Z1536,(R u80 Z2465 80),Z3351⟩,⟨Z982,Z1659,(R u37 (R u21 Z2716 21) 37),Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u101 Z1988 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z492,(R Z4124 u107 107),Z492,Z492⟩,(R u60 Z1401 60),Z2335,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1558,Z2568,Z3610⟩,⟨Z1031,(R u100 Z1753 100),Z2777,Z3962⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1239 57),Z2047,(R u121 Z2945 121)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R Z1442 u124 124),Z2371,(R (R Z3233 u64 64) u191 191)⟩,⟨Z920,Z1584,(R Z2619 u179 179),Z3811⟩,⟨(R u85 Z1069 85),(R u100 Z1847 100),Z2812,Z3980⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4073,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R Z1312 u154 154),(R Z2112 u107 107),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1506,Z2399,Z3299⟩,⟨Z944,Z1611,(R u60 Z2658 60),Z3901⟩,⟨(R u85 Z1109 85),(R u101 Z1894 101),Z2850,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),(R u101 Z1940 101),Z2908⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1372,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨(R u80 (R u76 Z815 76) 80),Z1541,(R Z2482 u108 108),Z3427⟩,⟨Z989,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,(R u101 Z1999 101),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z498 76),(R Z4128 u107 107),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u60 Z1409 60),Z2348,Z3193⟩,⟨(R u85 (R u65 Z875 65) 85),Z1562,Z2580,Z3645⟩,⟨Z1039,Z1763,Z2792,Z3966⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u57 Z1251 57),(R u100 Z2054 100),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u76 Z605 76),Z4147,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u85 Z1475 85),Z2377,(R Z3237 u191 191)⟩,⟨Z924,Z1591,Z2642,Z3821⟩,⟨(R u21 Z1077 21),(R u100 Z1860 100),Z2823,Z3984⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1328,Z2161,(R u57 Z3010 57)⟩,⟨(R u80 Z698 80),Z1512,Z2412,Z3306⟩,⟨Z956,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2674,Z3907⟩,⟨Z1129,(R u101 Z1901 101),Z2856,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1188,(R u37 Z1960 37),(R u57 Z2915 57)⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,(R Z1391 u75 75),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨(R u80 (R u76 Z820 76) 80),Z1545,Z2537,Z3501⟩,⟨(R Z1012 u148 148),(R u101 (R u65 Z1704 65) 101),Z2764,Z3952⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1219,Z2019,(R u121 Z2937 121)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R u76 Z1423 76),Z2359,Z3205⟩,⟨Z897,Z1569,Z2590,Z3663⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1787 u36 36),Z2796,(R Z3971 u107 107)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4064,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1274 121),Z2061,(R u57 Z2955 57)⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,(R u85 Z1488 85),Z2388,Z3260⟩,⟨Z929,Z1597,Z2646,Z3854⟩,⟨(R u21 Z1083 21),(R (R u100 Z1868 100) u108 108),Z2832,Z3988⟩⟩,⟨⟨⟨Z331,(R Z4084 u107 107),Z331,Z331⟩,Z1335,(R Z2167 u108 108),(R u57 Z3014 57)⟩,⟨Z724,Z1516,Z2424,Z3317⟩,⟨Z967,(R u80 Z1638 80),Z2680,Z3911⟩,⟨(R u21 Z1140 21),(R u37 Z1907 37),(R (R Z2880 u64 64) u184 184),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1154 u151 151),(R u37 Z1913 37),Z2888⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4089,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1340,(R u44 Z2177 44),(R u60 (R u44 Z3060 44) 60)⟩,⟨(R u80 (R u76 Z804 76) 80),Z1530,(R Z2434 u107 107),Z3325⟩,⟨Z972,(R u80 Z1649 80),(R u100 Z2692 100),Z3940⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z488 76),Z4120,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1396,Z2329,Z3158⟩,⟨(R u21 (R u1 Z836 1) 21),Z1554,(R Z2563 u178 178),Z3522⟩,⟨Z1019,(R u100 Z1750 100),Z2770,Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1230,(R u100 Z2043 100),(R u121 Z2942 121)⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R u76 Z1432 76),Z2368,Z3210⟩,⟨Z904,Z1574,(R Z2615 u179 179),Z3696⟩,⟨(R u85 Z1065 85),Z1810,Z2804,Z3976⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4070,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1309 u154 154),(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨⟨Z657,Z4160,Z657,Z657⟩,Z1501,Z2394,Z3293⟩,⟨Z936,Z1605,(R u60 Z2652 60),Z3898⟩,⟨(R u85 Z1106 85),(R u101 Z1890 101),Z2841,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),(R u101 Z1936 101),Z2899⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1364 u155 155),(R u60 (R u44 Z2226 44) 60),(R u57 Z3106 57)⟩,⟨(R u80 (R u76 Z810 76) 80),Z1537,(R u80 Z2471 80),Z3352⟩,⟨Z983,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1199,(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨⟨Z495,(R Z4125 u107 107),Z495,Z495⟩,(R u60 Z1403 60),Z2339,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1559,Z2573,Z3632⟩,⟨Z1036,(R u100 Z1754 100),Z2778,Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),(R u100 Z2048 100),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z534 u12 12),Z4143,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1449 21),Z2372,(R (R Z3234 u64 64) u191 191)⟩,⟨Z921,Z1586,Z2626,Z3816⟩,⟨(R u85 Z1073 85),(R u100 Z1848 100),Z2813,Z3981⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,(R Z1313 u154 154),Z2117,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1507,Z2400,Z3300⟩,⟨Z945,(R (R Z1627 u16 16) u160 160),Z2660,Z3903⟩,⟨(R u85 Z1111 85),(R u101 Z1895 101),Z2851,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z1957,Z2909⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1388 u75 75),(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨(R u80 (R u76 Z816 76) 80),Z1542,Z2488,Z3488⟩,⟨Z990,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1213,(R u101 Z2000 101),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z499 76),(R Z4129 u107 107),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u60 Z1412 60),Z2349,Z3198⟩,⟨Z883,Z1563,Z2586,Z3649⟩,⟨Z1040,Z1765,Z2793,Z3967⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4060,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u121 Z1265 121),(R u100 Z2055 100),(R u57 Z2951 57)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4149,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,(R u85 Z1478 85),Z2379,Z3252⟩,⟨Z925,Z1592,Z2643,Z3823⟩,⟨(R u21 Z1078 21),(R (R u100 Z1865 100) u108 108),Z2824,Z3985⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4081,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1331,(R Z2164 u108 108),(R u57 Z3011 57)⟩,⟨(R u80 Z709 80),Z1513,Z2416,(R Z3312 u124 124)⟩,⟨Z957,(R (R (R Z1631 u16 16) u64 64) u160 160),(R u100 Z2676 100),(R Z3908 u107 107)⟩,⟨(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),Z2858,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨Z476,Z4116,Z476,Z476⟩,(R Z1392 u75 75),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨(R u80 (R u76 Z821 76) 80),Z1546,Z2541,Z3505⟩,⟨(R Z1013 u148 148),Z1712,Z2765,Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1221,Z2025,(R u121 Z2938 121)⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,Z1425,Z2361,Z3206⟩,⟨Z898,Z1570,Z2591,Z3665⟩,⟨(R u85 Z1060 85),(R Z1788 u36 36),Z2797,Z3972⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4065,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u121 Z1277 121),Z2064,(R u57 Z2956 57)⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,(R u85 Z1490 85),Z2389,Z3261⟩,⟨Z930,Z1598,Z2647,Z3866⟩,⟨(R u21 Z1085 21),(R (R u100 Z1869 100) u108 108),Z2837,Z3990⟩⟩,⟨⟨⟨Z333,Z4085,Z333,Z333⟩,Z1336,Z2168,(R u57 Z3015 57)⟩,⟨(R (R Z748 u16 16) u143 143),Z1517,Z2428,Z3318⟩,⟨Z968,(R u80 Z1640 80),(R u100 Z2683 100),Z3913⟩,⟨(R u21 Z1141 21),(R u37 Z1908 37),(R (R Z2881 u64 64) u184 184),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
